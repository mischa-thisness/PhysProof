module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
public meta import PhysProof.Linter

/-! Statement Coupling Checker — Where an author calls it, checks that a statement mentions the listed definitions and that each hypothesis in round brackets enters the proof, through up to five calls. A pass doesn't show it is needed. -/

public meta section

open Lean Meta Elab Command

namespace PhysProof.Metatheory.StatementCoupling

private def headForallBinders (ty : Expr) (n : Nat) : Array (Name × BinderInfo) := Id.run do
  let mut acc : Array (Name × BinderInfo) := #[]
  let mut e := ty
  for _ in [:n] do
    match e.consumeMData with
    | .forallE bn _ body bi =>
      acc := acc.push (bn, bi)
      e := body
    | _ => break
  return acc

private def lambdaBoundedTelescopePastLetsAux {α : Type} (fuel : Nat) (e : Expr) (n : Nat)
    (acc : Array Expr) (k : Array Expr → Expr → MetaM α) : MetaM α :=
  match fuel with
  | 0 => k acc e
  | fuel + 1 =>
    if n == 0 then
      k acc e
    else
      match e.consumeMData with
      | .lam bn ty body bi =>
        withLocalDecl bn bi ty fun fvar =>
          lambdaBoundedTelescopePastLetsAux fuel (body.instantiate1 fvar) (n - 1) (acc.push fvar) k
      | .letE bn ty val body nonDep =>
        withLetDecl bn ty val (nondep := nonDep) fun fvar =>
          lambdaBoundedTelescopePastLetsAux fuel (body.instantiate1 fvar) n acc fun xs inner =>
            k xs (Expr.letE bn ty val (inner.abstract #[fvar]) nonDep)
      | _ =>
        k acc e

private def returnsProp (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ concl => do
    pure (← withReducible (whnf concl)).isProp

private def expandStatementConstants (seedExprs : Array Expr) (maxDepth : Nat := 2) :
    MetaM (Std.HashSet Name) := do
  let env := (← getEnv).setExporting false
  let mut acc : Std.HashSet Name := {}
  let mut frontier : Array Name := #[]
  for e in seedExprs do
    for c in e.getUsedConstants do
      if !acc.contains c then
        acc := acc.insert c
        frontier := frontier.push c
  for _ in [:maxDepth] do
    let mut nextFrontier : Array Name := #[]
    for c in frontier do
      if let some (.defnInfo val) := env.find? c then
        if ← returnsProp val.type then
          for u in val.value.getUsedConstants do
            if !acc.contains u then
              acc := acc.insert u
              nextFrontier := nextFrontier.push u
    frontier := nextFrontier
    if frontier.isEmpty then break
  return acc

def collectStatementConstants (ty : Expr) (maxDepth : Nat := 2) : MetaM (Std.HashSet Name) :=
  expandStatementConstants #[ty] maxDepth

private abbrev DeadSlotCache := Std.HashMap (Name × Nat) (Std.HashSet Nat)

private def exprMentionsTarget (fv : FVarId) (aliasMap : Std.HashMap FVarId (Array Expr))
    (e : Expr) : Bool := Id.run do
  if !e.hasFVar then return false
  if e.containsFVar fv then return true
  let mut q : Array Expr := #[e]
  let mut seenE : Std.HashSet Expr := {}
  let mut seenV : Std.HashSet FVarId := {}
  while !q.isEmpty do
    let cur := q.back!
    q := q.pop
    if !cur.hasFVar || seenE.contains cur then continue
    seenE := seenE.insert cur
    match cur with
    | .fvar id =>
      if id == fv then return true
      if !seenV.contains id then
        seenV := seenV.insert id
        if let some deps := aliasMap[id]? then
          for dep in deps do
            q := q.push dep
    | .app f a =>
      q := q.push f
      q := q.push a
    | .lam _ ty b _ | .forallE _ ty b _ =>
      q := q.push ty
      q := q.push b
    | .letE _ ty v b _ =>
      q := q.push ty
      q := q.push v
      q := q.push b
    | .mdata _ s | .proj _ _ s =>
      q := q.push s
    | _ => pure ()
  return false

private def walkExprLive (fv : FVarId) (root : Expr)
    (getSlots : Name → StateT DeadSlotCache MetaM (Std.HashSet Nat)) :
    StateT DeadSlotCache MetaM (Bool × Array Name) := do
  if !PhysProof.Linter.usedEssentially root fv then
    return (false, #[])
  let mut visited : Std.HashSet Expr := {}
  let mut visitedFVars : Std.HashSet FVarId := {}
  let mut aliasMap : Std.HashMap FVarId (Array Expr) := {}
  let mut aliasCounter : Nat := 0
  let mut stack : Array Expr := #[root]
  let mut live := false
  let mut deadSeen : Std.HashSet Name := {}
  let mut deadCallees : Array Name := #[]
  while !stack.isEmpty && !live do
    let e := stack.back!
    stack := stack.pop
    if !e.hasFVar || visited.contains e then continue
    visited := visited.insert e
    match e with
    | .fvar id =>
      if id == fv then
        live := true
      else if !visitedFVars.contains id then
        visitedFVars := visitedFVars.insert id
        if let some deps := aliasMap[id]? then
          for dep in deps do
            stack := stack.push dep
    | .mdata _ s | .proj _ _ s =>
      stack := stack.push s
    | .lam _ ty b _ | .forallE _ ty b _ =>
      stack := stack.push ty
      let fresh := FVarId.mk (.num `_sc_b aliasCounter)
      aliasCounter := aliasCounter + 1
      stack := stack.push (b.instantiate1 (.fvar fresh))
    | .letE _ ty v b _ =>
      let fresh := FVarId.mk (.num `_sc_l aliasCounter)
      aliasCounter := aliasCounter + 1
      aliasMap := aliasMap.insert fresh #[ty, v]
      stack := stack.push (b.instantiate1 (.fvar fresh))
    | .app _ _ =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      if let .const callee _ := fn then
        let deadSlots ← getSlots callee
        for idx in [:args.size] do
          let arg := args[idx]!
          if deadSlots.contains idx then
            if exprMentionsTarget fv aliasMap arg && !deadSeen.contains callee then
              deadSeen := deadSeen.insert callee
              deadCallees := deadCallees.push callee
          else
            stack := stack.push arg
      else if fn.isLambda then
        let mut cur := fn
        let mut subst : Array Expr := #[]
        let mut k := 0
        while k < args.size do
          match cur.consumeMData with
          | .lam _ ty b _ =>
            let fresh := FVarId.mk (.num `_sc_r aliasCounter)
            aliasCounter := aliasCounter + 1
            let instTy := ty.instantiateRev subst
            aliasMap := aliasMap.insert fresh #[instTy, args[k]!]
            subst := subst.push (.fvar fresh)
            cur := b
            k := k + 1
          | _ => break
        let bodyInst := cur.instantiateRev subst
        if k < args.size then
          stack := stack.push (mkAppN bodyInst (args.extract k args.size))
        else
          stack := stack.push bodyInst
      else
        stack := stack.push fn
        for arg in args do
          stack := stack.push arg
    | _ => pure ()
  return (live, deadCallees.qsort Name.lt)

private def declTypeAndValue? (env : Environment) (declName : Name) : Option (Expr × Expr) :=
  match env.find? declName with
  | some (.thmInfo val) => some (val.type, val.value)
  | some (.defnInfo val) => some (val.type, val.value)
  | _ => none

private def computeDeadPropSlots (depth : Nat) (declName : Name) :
    StateT DeadSlotCache MetaM (Std.HashSet Nat) := do
  let key := (declName, depth)
  if let some cached := (← get)[key]? then
    return cached
  let env := (← getEnv).setExporting false
  let some (ty, valExpr) := declTypeAndValue? env declName | return {}
  if valExpr.hasSorry then return {}
  let k := ty.getNumHeadForalls
  if k == 0 then
    modify (·.insert key {})
    return {}
  let getSubSlots : Name → StateT DeadSlotCache MetaM (Std.HashSet Nat) :=
    match depth with
    | 0 => fun _ => pure {}
    | d + 1 => fun callee =>
      if callee == declName then pure {} else computeDeadPropSlots d callee
  let cache0 ← get
  let (dead, cache1) ←
    lambdaBoundedTelescopePastLetsAux (k + 64) valExpr k #[] fun xs0 body0 => do
      let remTy ← instantiateForall ty xs0
      forallBoundedTelescope remTy (some (k - xs0.size)) fun xsRem concl => do
        let xs := xs0 ++ xsRem
        let body := if xsRem.isEmpty then body0 else mkAppN body0 xsRem
        let mut usedInBody : Array Bool := Array.replicate xs.size false
        let mut st := cache0
        for i in [:xs.size] do
          let ((usedLive, _), st') ← (walkExprLive xs[i]!.fvarId! body getSubSlots).run st
          st := st'
          usedInBody := usedInBody.set! i usedLive
        let mut liveBinder : Array Bool := Array.replicate xs.size false
        for rev in [:xs.size] do
          let i := xs.size - 1 - rev
          let fv := xs[i]!.fvarId!
          let mut isL := PhysProof.Linter.usedEssentially concl fv || usedInBody[i]!
          if !isL then
            for j in [i + 1 : xs.size] do
              if liveBinder[j]! then
                let ld ← xs[j]!.fvarId!.getDecl
                if PhysProof.Linter.usedEssentially ld.type fv then
                  isL := true
                  break
          liveBinder := liveBinder.set! i isL
        let mut deadSet : Std.HashSet Nat := {}
        for i in [:xs.size] do
          let d ← xs[i]!.fvarId!.getDecl
          if (← isProp d.type) && !liveBinder[i]! then
            deadSet := deadSet.insert i
        return (deadSet, st)
  set (cache1.insert key dead)
  return dead

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure UnusedHypFinding where
  hypName : Name
  forwardedVia : Array Name
  deriving Repr, Inhabited

private def reachesSorry (env : Environment) (root : Name) : Bool := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let v? := ci.value? (allowOpaque := true)
    if ci.type.hasSorry || (v?.map (·.hasSorry)).getD false then
      return true
    for d in ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[]) do
      if !seen.contains d then
        stack := stack.push d
  return false

private def analyzeDeclCoupling (declName : Name) (maxDepth : Nat := 4)
    (stmtDepth : Nat := 2) : MetaM (Std.HashSet Name × Array UnusedHypFinding) := do
  let env := (← getEnv).setExporting false
  let some (ty, valExpr) := declTypeAndValue? env declName
    | throwError "assert_statement_coupled failed for '{declName}': declaration has no theorem or definition body"
  if valExpr.hasSorry || reachesSorry env declName then
    throwError "assert_statement_coupled failed for '{declName}': declaration directly or transitively depends on a sorried proof"
  let k := ty.getNumHeadForalls
  if k == 0 then
    let consts ← expandStatementConstants #[ty] stmtDepth
    return (consts, #[])
  let tyBinders := headForallBinders ty k
  lambdaBoundedTelescopePastLetsAux (k + 64) valExpr k #[] fun xs0 body0 => do
    let remTy ← instantiateForall ty xs0
    forallBoundedTelescope remTy (some (k - xs0.size)) fun xsRem concl => do
      let xs := xs0 ++ xsRem
      let body := if xsRem.isEmpty then body0 else mkAppN body0 xsRem
      let mut usedInBody : Array Bool := Array.replicate xs.size false
      let mut deadCalleesArr : Array (Array Name) := Array.replicate xs.size #[]
      let mut cache : DeadSlotCache := {}
      for i in [:xs.size] do
        let getSlots := fun callee =>
          if callee == declName then pure {} else computeDeadPropSlots maxDepth callee
        let ((usedLive, callees), cache') ← (walkExprLive xs[i]!.fvarId! body getSlots).run cache
        cache := cache'
        usedInBody := usedInBody.set! i usedLive
        deadCalleesArr := deadCalleesArr.set! i callees
      let mut liveBinder : Array Bool := Array.replicate xs.size false
      for rev in [:xs.size] do
        let i := xs.size - 1 - rev
        let fv := xs[i]!.fvarId!
        let mut isL := PhysProof.Linter.usedEssentially concl fv || usedInBody[i]!
        if !isL then
          for j in [i + 1 : xs.size] do
            if liveBinder[j]! then
              let ld ← xs[j]!.fvarId!.getDecl
              if PhysProof.Linter.usedEssentially ld.type fv then
                isL := true
                break
        liveBinder := liveBinder.set! i isL
      let mut seedExprs : Array Expr := #[concl]
      let mut findings : Array UnusedHypFinding := #[]
      for i in [:xs.size] do
        let d ← xs[i]!.fvarId!.getDecl
        if liveBinder[i]! then
          seedExprs := seedExprs.push d.type
        let (bn, bi) := tyBinders[i]!
        if bi.isExplicit && !liveBinder[i]! then
          if ← isProp d.type then
            let cleanName := bn.eraseMacroScopes
            let label :=
              if bn.hasMacroScopes || cleanName.isAnonymous then
                Name.mkSimple s!"arg#{i + 1}"
              else
                cleanName
            findings := findings.push { hypName := label, forwardedVia := deadCalleesArr[i]! }
      let consts ← expandStatementConstants seedExprs stmtDepth
      return (consts, findings)

def findDeadExplicitPropHyps (declName : Name) (maxDepth : Nat := 4) :
    MetaM (Array UnusedHypFinding) := do
  return (← analyzeDeclCoupling declName maxDepth 0).2

private def formatFinding (f : UnusedHypFinding) : String :=
  if f.forwardedVia.isEmpty then
    s!"`{f.hypName}` (direct)"
  else
    let via := ", ".intercalate (f.forwardedVia.toList.map Name.toString)
    s!"`{f.hypName}` (forwarded to dead slot in {via})"

def checkStatementCoupling (declName : Name) (requiredSyms : Array Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  if (env.find? declName).isNone then
    throwError "assert_statement_coupled failed: unknown declaration '{declName}'"
  let (stmtConsts, deadHyps) ← analyzeDeclCoupling declName 4 2
  let missing := requiredSyms.filter (!stmtConsts.contains ·)
  if !missing.isEmpty || !deadHyps.isEmpty then
    let mut parts : Array String := #[]
    if !missing.isEmpty then
      let mStr := ", ".intercalate (missing.toList.map Name.toString)
      parts := parts.push s!"missing required domain constant(s) in statement cone: {mStr}"
    if !deadHyps.isEmpty then
      let hStr := ", ".intercalate (deadHyps.toList.map formatFinding)
      parts := parts.push s!"unused explicit Prop hypothesis/hypotheses: {hStr}"
    let detail := "; ".intercalate parts.toList
    throwError "assert_statement_coupled failed for '{declName}': {detail}"

end PhysProof.Metatheory.StatementCoupling

elab "assert_statement_coupled " decl:ident " [" syms:ident,* "]" : command => do
  if (← getEnv).header.isModule then
    throwError "assert_statement_coupled needs a file without the `module` keyword: a module does not see the proofs that it imports"
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let mut req : Array Name := #[]
  for s in syms.getElems do
    req := req.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s)
  liftTermElabM <| PhysProof.Metatheory.StatementCoupling.checkStatementCoupling declName req

run_elab withoutModifyingEnv do
  let natTy := mkConst ``Nat
  let zero := mkNatLit 0
  let eqReflZero := mkApp2 (mkConst ``Eq.refl [1]) natTy zero
  let eqZeroZero := mkApp3 (mkConst ``Eq [1]) natTy zero zero
  let mkDirectDead (declName hypName : Name) : MetaM Unit := do
    let ty ← withLocalDeclD `n natTy fun n => do
      let gt ← mkAppM ``LT.lt #[zero, n]
      withLocalDeclD hypName gt fun h => mkForallFVars #[n, h] eqZeroZero
    let val ← withLocalDeclD `n natTy fun n => do
      let gt ← mkAppM ``LT.lt #[zero, n]
      withLocalDeclD hypName gt fun h => mkLambdaFVars #[n, h] eqReflZero
    addDecl <| .thmDecl { name := declName, levelParams := [], type := ty, value := val }
  mkDirectDead `_scSelfTestNamed `h_dead
  let r1 ← PhysProof.Metatheory.StatementCoupling.findDeadExplicitPropHyps `_scSelfTestNamed 4
  unless r1.size == 1 && r1[0]!.hypName == `h_dead && r1[0]!.forwardedVia.isEmpty do
    throwError "StatementCoupling self-test failed for named direct unused Prop hypothesis"
  mkDirectDead `_scSelfTestUnderscore `_h_dead
  let r2 ← PhysProof.Metatheory.StatementCoupling.findDeadExplicitPropHyps `_scSelfTestUnderscore 4
  unless r2.size == 1 && r2[0]!.hypName == `_h_dead && r2[0]!.forwardedVia.isEmpty do
    throwError "StatementCoupling self-test failed for underscore direct unused Prop hypothesis"
  mkDirectDead `_scSelfTestAnon `a
  let anonTy ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    mkForallFVars #[n] (Expr.forallE Name.anonymous gt eqZeroZero .default)
  let anonVal ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDeclD `h gt fun h => mkLambdaFVars #[n, h] eqReflZero
  addDecl <| .thmDecl { name := `_scSelfTestAnonArrow, levelParams := [], type := anonTy, value := anonVal }
  let r3 ← PhysProof.Metatheory.StatementCoupling.findDeadExplicitPropHyps `_scSelfTestAnonArrow 4
  unless r3.size == 1 && r3[0]!.hypName == Name.mkSimple "arg#2" && r3[0]!.forwardedVia.isEmpty do
    throwError "StatementCoupling self-test failed for anonymous-arrow direct unused Prop hypothesis"
  let fwdTy ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDeclD `h_fwd gt fun h => mkForallFVars #[n, h] eqZeroZero
  let fwdVal ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDeclD `h_fwd gt fun h =>
      mkLambdaFVars #[n, h] (mkApp2 (mkConst `_scSelfTestAnonArrow) n h)
  addDecl <| .thmDecl { name := `_scSelfTestForwarded, levelParams := [], type := fwdTy, value := fwdVal }
  let r4 ← PhysProof.Metatheory.StatementCoupling.findDeadExplicitPropHyps `_scSelfTestForwarded 4
  unless r4.size == 1 && r4[0]!.hypName == `h_fwd && r4[0]!.forwardedVia == #[`_scSelfTestAnonArrow] do
    throwError "StatementCoupling self-test failed for direct forwarded unused Prop hypothesis"
  let haveVal ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDeclD `h_fwd gt fun h => do
      let innerLam ← withLocalDeclD `h1 gt fun h1 =>
        mkLambdaFVars #[h1] (mkApp2 (mkConst `_scSelfTestAnonArrow) n h1)
      mkLambdaFVars #[n, h] (mkApp innerLam h)
  addDecl <| .thmDecl { name := `_scSelfTestHaveAlias, levelParams := [], type := fwdTy, value := haveVal }
  let r5 ← PhysProof.Metatheory.StatementCoupling.findDeadExplicitPropHyps `_scSelfTestHaveAlias 4
  unless r5.size == 1 && r5[0]!.hypName == `h_fwd && r5[0]!.forwardedVia == #[`_scSelfTestAnonArrow] do
    throwError "StatementCoupling self-test failed for have-aliased forwarded unused Prop hypothesis"
  let letVal ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDeclD `h_fwd gt fun h => do
      let bodyWithBVar := mkApp2 (mkConst `_scSelfTestAnonArrow) n (Expr.bvar 0)
      let letExpr := Expr.letE `h1 gt h bodyWithBVar false
      mkLambdaFVars #[n, h] letExpr
  addDecl <| .thmDecl { name := `_scSelfTestLetAlias, levelParams := [], type := fwdTy, value := letVal }
  let r6 ← PhysProof.Metatheory.StatementCoupling.findDeadExplicitPropHyps `_scSelfTestLetAlias 4
  unless r6.size == 1 && r6[0]!.hypName == `h_fwd && r6[0]!.forwardedVia == #[`_scSelfTestAnonArrow] do
    throwError "StatementCoupling self-test failed for let-aliased forwarded unused Prop hypothesis"
  let wrapVal ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDeclD `h_fwd gt fun h => do
      let innerLam ← withLocalDeclD `x gt fun x =>
        mkLambdaFVars #[x] (Expr.letE `_ gt x (mkApp2 (mkConst `_scSelfTestAnonArrow) n h) false)
      mkLambdaFVars #[n, h] (mkApp innerLam h)
  addDecl <| .thmDecl { name := `_scSelfTestDeadWrap, levelParams := [], type := fwdTy, value := wrapVal }
  let r7 ← PhysProof.Metatheory.StatementCoupling.findDeadExplicitPropHyps `_scSelfTestDeadWrap 4
  unless r7.size == 1 && r7[0]!.hypName == `h_fwd && r7[0]!.forwardedVia == #[`_scSelfTestAnonArrow] do
    throwError "StatementCoupling self-test failed for dead-binding-wrapper unused Prop hypothesis"
  let decoyTy ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDecl `h_imp .implicit gt fun h => mkForallFVars #[n, h] eqZeroZero
  let decoyVal ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDecl `h_imp .implicit gt fun h => mkLambdaFVars #[n, h] eqReflZero
  addDecl <| .thmDecl { name := `_scSelfTestDecoyImplicit, levelParams := [], type := decoyTy, value := decoyVal }
  let rejectedDecoy ← try
    PhysProof.Metatheory.StatementCoupling.checkStatementCoupling `_scSelfTestDecoyImplicit #[``LT.lt]
    pure false
  catch _ =>
    pure true
  unless rejectedDecoy do
    throwError "StatementCoupling self-test failed to reject required constant appearing only in an unused implicit Prop binder"
  let gapVal ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDeclD `h_fwd gt fun h => do mkLambdaFVars #[n, h] (← mkSorry eqZeroZero true)
  withOptions (·.setBool `warn.sorry false) do
    addDecl <| .thmDecl { name := `_scSelfTestGap, levelParams := [], type := fwdTy, value := gapVal }
  let gapUserVal ← withLocalDeclD `n natTy fun n => do
    let gt ← mkAppM ``LT.lt #[zero, n]
    withLocalDeclD `h_fwd gt fun h => mkLambdaFVars #[n, h] (mkApp2 (mkConst `_scSelfTestGap) n h)
  addDecl <| .thmDecl { name := `_scSelfTestGapUser, levelParams := [], type := fwdTy, value := gapUserVal }
  for gapName in [`_scSelfTestGap, `_scSelfTestGapUser] do
    let rejected ← try
      PhysProof.Metatheory.StatementCoupling.checkStatementCoupling gapName #[]
      pure false
    catch _ =>
      pure true
    unless rejected do
      throwError "StatementCoupling self-test failed to reject a proof with a gap: {gapName}"
  let mut callee := `_scSelfTestAnonArrow
  for i in [1:7] do
    let next := Name.num `_scSelfTestChain i
    let val ← withLocalDeclD `n natTy fun n => do
      let gt ← mkAppM ``LT.lt #[zero, n]
      withLocalDeclD `h_fwd gt fun h => mkLambdaFVars #[n, h] (mkApp2 (mkConst callee) n h)
    addDecl <| .thmDecl { name := next, levelParams := [], type := fwdTy, value := val }
    let found ← PhysProof.Metatheory.StatementCoupling.findDeadExplicitPropHyps next 4
    unless found.size == (if i ≤ 5 then 1 else 0) do
      throwError "StatementCoupling self-test failed: a hypothesis passed on {i} times was found {found.size} times; the documented reach is five calls"
    callee := next

end
