module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
public meta import PhysProof.Linter

/-! Statement Coupling and Forwarded Hypothesis Gate — Fails compilation if a theorem omits required domain constants from its statement cone or drops an explicit Prop hypothesis directly or via forwarding. -/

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

def collectStatementConstants (ty : Expr) (maxDepth : Nat := 2) : MetaM (Std.HashSet Name) := do
  let env := (← getEnv).setExporting false
  let mut acc : Std.HashSet Name := {}
  let mut frontier : Array Name := #[]
  for c in ty.getUsedConstants do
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

private abbrev DeadSlotCache := Std.HashMap (Name × Nat) (Std.HashSet Nat)

private def walkExprLive (fv : FVarId) (root : Expr)
    (getSlots : Name → StateT DeadSlotCache MetaM (Std.HashSet Nat)) :
    StateT DeadSlotCache MetaM (Bool × Array Name) := do
  if !PhysProof.Linter.usedEssentially root fv then
    return (false, #[])
  let mut visited : Std.HashSet Expr := {}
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
      if id == fv then live := true
    | .mdata _ s | .proj _ _ s =>
      stack := stack.push s
    | .lam _ ty b _ | .forallE _ ty b _ =>
      stack := stack.push ty
      stack := stack.push b
    | .letE _ ty v b _ =>
      stack := stack.push b
      if b.hasLooseBVar 0 then
        stack := stack.push ty
        stack := stack.push v
    | .app _ _ =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      if let .const callee _ := fn then
        let deadSlots ← getSlots callee
        for idx in [:args.size] do
          let arg := args[idx]!
          if deadSlots.contains idx then
            if PhysProof.Linter.usedEssentially arg fv && !deadSeen.contains callee then
              deadSeen := deadSeen.insert callee
              deadCallees := deadCallees.push callee
          else
            stack := stack.push arg
      else if fn.isLambda then
        let mut cur := fn
        let mut tys : Array Expr := #[]
        let mut k := 0
        while k < args.size do
          match cur.consumeMData with
          | .lam _ ty b _ =>
            tys := tys.push ty
            cur := b
            k := k + 1
          | _ => break
        stack := stack.push cur
        for i in [k : args.size] do
          stack := stack.push args[i]!
        let mut lamLive : Array Bool := Array.replicate k false
        for rev in [:k] do
          let j := k - 1 - rev
          let mut isL := cur.hasLooseBVar (k - 1 - j)
          if !isL then
            for j' in [j + 1 : k] do
              if lamLive[j']! && tys[j']!.hasLooseBVar (j' - 1 - j) then
                isL := true
                break
          lamLive := lamLive.set! j isL
        for j in [:k] do
          if lamLive[j]! then
            stack := stack.push tys[j]!
            stack := stack.push args[j]!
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
        let mut deadSet : Std.HashSet Nat := {}
        let mut st := cache0
        for i in [:xs.size] do
          let x := xs[i]!
          let d ← x.fvarId!.getDecl
          if ← isProp d.type then
            let mut usedInSig := PhysProof.Linter.usedEssentially concl x.fvarId!
            if !usedInSig then
              for j in [i + 1 : xs.size] do
                let ld ← xs[j]!.fvarId!.getDecl
                if PhysProof.Linter.usedEssentially ld.type x.fvarId! then
                  usedInSig := true
                  break
            if !usedInSig then
              let ((usedLive, _), st') ← (walkExprLive x.fvarId! body getSubSlots).run st
              st := st'
              if !usedLive then
                deadSet := deadSet.insert i
        return (deadSet, st)
  set (cache1.insert key dead)
  return dead

structure UnusedHypFinding where
  hypName : Name
  forwardedVia : Array Name
  deriving Repr

def findDeadExplicitPropHyps (declName : Name) (maxDepth : Nat := 4) :
    MetaM (Array UnusedHypFinding) := do
  let env := (← getEnv).setExporting false
  let some (ty, valExpr) := declTypeAndValue? env declName
    | throwError "assert_statement_coupled failed for '{declName}': declaration has no theorem or definition body"
  if valExpr.hasSorry then
    throwError "assert_statement_coupled failed for '{declName}': declaration body contains sorry"
  let k := ty.getNumHeadForalls
  if k == 0 then return #[]
  let tyBinders := headForallBinders ty k
  lambdaBoundedTelescopePastLetsAux (k + 64) valExpr k #[] fun xs0 body0 => do
    let remTy ← instantiateForall ty xs0
    forallBoundedTelescope remTy (some (k - xs0.size)) fun xsRem concl => do
      let xs := xs0 ++ xsRem
      let body := if xsRem.isEmpty then body0 else mkAppN body0 xsRem
      let mut findings : Array UnusedHypFinding := #[]
      let mut cache : DeadSlotCache := {}
      for i in [:xs.size] do
        let (bn, bi) := tyBinders[i]!
        if bi.isExplicit then
          let x := xs[i]!
          let d ← x.fvarId!.getDecl
          if ← isProp d.type then
            let mut usedInSig := PhysProof.Linter.usedEssentially concl x.fvarId!
            if !usedInSig then
              for j in [i + 1 : xs.size] do
                let ld ← xs[j]!.fvarId!.getDecl
                if PhysProof.Linter.usedEssentially ld.type x.fvarId! then
                  usedInSig := true
                  break
            if !usedInSig then
              let getSlots := fun callee =>
                if callee == declName then pure {} else computeDeadPropSlots maxDepth callee
              let ((usedLive, callees), cache') ← (walkExprLive x.fvarId! body getSlots).run cache
              cache := cache'
              if !usedLive then
                let cleanName := bn.eraseMacroScopes
                let label :=
                  if bn.hasMacroScopes || cleanName.isAnonymous then
                    Name.mkSimple s!"arg#{i + 1}"
                  else
                    cleanName
                findings := findings.push { hypName := label, forwardedVia := callees }
      return findings

private def formatFinding (f : UnusedHypFinding) : String :=
  if f.forwardedVia.isEmpty then
    s!"`{f.hypName}` (direct)"
  else
    let via := ", ".intercalate (f.forwardedVia.toList.map Name.toString)
    s!"`{f.hypName}` (forwarded to dead slot in {via})"

def checkStatementCoupling (declName : Name) (requiredSyms : Array Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let some info := env.find? declName
    | throwError "assert_statement_coupled failed: unknown declaration '{declName}'"
  let stmtConsts ← collectStatementConstants info.type 2
  let missing := requiredSyms.filter (!stmtConsts.contains ·)
  let deadHyps ← findDeadExplicitPropHyps declName 4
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
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let mut req : Array Name := #[]
  for s in syms.getElems do
    req := req.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s)
  liftTermElabM <| PhysProof.Metatheory.StatementCoupling.checkStatementCoupling declName req

end
