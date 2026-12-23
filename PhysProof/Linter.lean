/-
Original PhysProof linters are dedicated to the public domain under CC0-1.0 (see LICENSE).
The `checkUnivs` adapter below is ported from Batteries under Apache-2.0 (see LICENSES/Apache-2.0.txt).
-/

module

public meta import Mathlib.Tactic.Linter.Lint
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectLevelParams
public meta import Lean.Util.ForEachExpr
public meta import PhysProof.Util.PhysTagAttribute
public meta import PhysProof.Util.ProjectScope

/-! PhysProof Compile-Time Linters — Nine `@[env_linter]` honesty checks plus unsuppressable `@[nolint]` and underscore/anonymous hypothesis confinement. -/

public meta section

namespace PhysProof.Linter

open Lean Meta

private def isPhysProofDecl (env : Environment) (declName : Name) : Bool :=
  PhysProof.ProjectScope.isPhysProofModuleDecl env declName

run_elab withoutModifyingEnv do
  let rootName := `linterSelfTestRootDecl
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 0)
  let val := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 0)
  addDecl <| .thmDecl { name := rootName, levelParams := [], type := ty, value := val }
  unless isPhysProofDecl (← getEnv) rootName do
    throwError "Linter scope missed a root-namespace declaration of a project module"
  if isPhysProofDecl (← getEnv) ``Nat.add_comm then
    throwError "Linter scope claimed a core declaration"

private def isRealOrderExpr (e : Expr) : MetaM Bool := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  if args.size == 4 && args[0]!.isConstOf `Real then
    if fn.isConstOf ``LT.lt || fn.isConstOf ``GT.gt then
      return (← withReducible (whnf args[1]!)).isConstOf `Real.instLT
    if fn.isConstOf ``LE.le || fn.isConstOf ``GE.ge then
      return (← withReducible (whnf args[1]!)).isConstOf `Real.instLE
  return false

private partial def forallTelescopeSafe {α : Type} (ty : Expr) (k : Array Expr → Expr → MetaM α) :
    MetaM α := do
  forallTelescope ty fun xs body => do
    let bodyRed ← withReducible (whnf body)
    if ← isRealOrderExpr bodyRed then
      k xs bodyRed
    else if bodyRed.isForall then
      forallTelescopeSafe bodyRed fun ys concl =>
        k (xs ++ ys) concl
    else
      forallTelescopeReducing body fun ys concl =>
        k (xs ++ ys) concl

private partial def isTrueExpr (e : Expr) : MetaM Bool := do
  let er ← withReducible (whnf e)
  if er.isConstOf ``True then
    return true
  if let some (lhs, rhs) := er.app2? ``And then
    return (← isTrueExpr lhs) && (← isTrueExpr rhs)
  if ← isRealOrderExpr er then
    return false
  if (← whnf er).isConstOf ``True then
    return true
  return false

private partial def hasTrueExistsBodyAux (forDef : Bool) (ty : Expr) : MetaM Bool := do
  let tyr ← withReducible (whnf ty)
  if let some (dom, pred) := tyr.app2? ``Exists then
    if forDef && dom.hasFVar then
      let nonempTy ← mkAppM ``Nonempty #[dom]
      if (← synthInstance? nonempTy).isNone then
        return false
    let pred ← if pred.isLambda then pure pred else withReducible (whnf pred)
    if pred.isLambda then
      return ← lambdaTelescope pred fun _ body => do
        if ← isTrueExpr body then return true
        hasTrueExistsBodyAux forDef body
  if let some (lhs, rhs) := tyr.app2? ``And then
    let lhsVac ← do if ← isTrueExpr lhs then pure true else hasTrueExistsBodyAux forDef lhs
    if lhsVac then
      let rhsVac ← do if ← isTrueExpr rhs then pure true else hasTrueExistsBodyAux forDef rhs
      return rhsVac
  return false

private def hasTrueExistsBody (ty : Expr) : MetaM Bool :=
  hasTrueExistsBodyAux false ty

private partial def hasReflExistsBodyAux (forDef : Bool) (ty : Expr) : MetaM Bool := do
  let tyr ← withReducible (whnf ty)
  if let some (dom, pred) := tyr.app2? ``Exists then
    if forDef && dom.hasFVar then
      let nonempTy ← mkAppM ``Nonempty #[dom]
      if (← synthInstance? nonempTy).isNone then
        return false
    let pred ← if pred.isLambda then pure pred else withReducible (whnf pred)
    if pred.isLambda then
      return ← lambdaTelescope pred fun _ body => do
        let br ← withReducible (whnf body)
        if let some (_, lhs, rhs) := br.eq? then
          if lhs == rhs then return true
        hasReflExistsBodyAux forDef br
  if let some (lhs, rhs) := tyr.app2? ``And then
    let lhsRefl ← do
      if ← isTrueExpr lhs then pure true
      else if let some (_, a, b) := (← withReducible (whnf lhs)).eq? then
        if a == b then pure true else hasReflExistsBodyAux forDef lhs
      else hasReflExistsBodyAux forDef lhs
    if lhsRefl then
      if ← isTrueExpr rhs then return true
      if let some (_, a, b) := (← withReducible (whnf rhs)).eq? then
        if a == b then return true
      return ← hasReflExistsBodyAux forDef rhs
  return false

private def hasReflExistsBody (ty : Expr) : MetaM Bool :=
  hasReflExistsBodyAux false ty

run_elab do
  let genuine ← Lean.Elab.Term.elabType
    (← `(∃ b : Bool, (if b then (1 : Nat) else 2) = 1))
  if ← hasTrueExistsBody genuine then
    throwError "Boolean-dependent existential incorrectly classified as vacuous"
  let emptyBody ← Lean.Elab.Term.elabType (← `(∃ _ : Nat, True))
  unless ← hasTrueExistsBody emptyBody do
    throwError "Literal True existential was missed"
  let nestedBody ← Lean.Elab.Term.elabType (← `(∃ (_ : Nat) (_ : Nat), True))
  unless ← hasTrueExistsBody nestedBody do
    throwError "Nested True existential was missed"
  let andTrue ← Lean.Elab.Term.elabType (← `(True ∧ True))
  unless ← isTrueExpr andTrue do
    throwError "Conjunction `True ∧ True` was missed"
  let reducibleBody ← Lean.Elab.Term.elabType (← `(∃ n : Nat, (fun _ : Nat => True) n))
  unless ← hasTrueExistsBody reducibleBody do
    throwError "Reducible True existential was missed"
  let reflExists ← Lean.Elab.Term.elabType (← `(∃ n : Nat, n = n))
  unless ← hasReflExistsBody reflExists do
    throwError "Reflexive existential `∃ n, n = n` was missed"
  let nonReflExists ← Lean.Elab.Term.elabType (← `(∃ n : Nat, n + 1 = 2))
  if ← hasReflExistsBody nonReflExists then
    throwError "Non-reflexive existential `∃ n, n + 1 = 2` was falsely flagged"

private def isNolintedFieldProjection (declName : Name) : MetaM Bool := do
  let env ← getEnv
  if let Name.str parent field := declName then
    if let some si := getStructureInfo? env parent then
      if si.fieldNames.contains (Name.mkSimple field) then
        return !(← Batteries.Tactic.Lint.shouldBeLinted `vacuousDecl parent)
  return false

private def checkVacuousConclusion (declName : Name) : MetaM (Option MessageData) := do
  unless isPhysProofDecl (← getEnv) declName do return none
  if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
  if ← isNolintedFieldProjection declName then return none
  let env ← getEnv
  let info ← getConstInfo declName
  if ← isProp info.type then
    let rawEq? ← forallTelescope info.type fun _ rawTy => do
      if let some (_, lhs, rhs) := rawTy.consumeMData.eq? then
        if lhs == rhs && (← Batteries.Tactic.Lint.shouldBeLinted `synTaut declName) then
          return some m!"syntactic reflexivity tautology `a = a` — conclusion holds by `rfl` \
            without mathematical content."
      return none
    if rawEq?.isSome then return rawEq?
    return ← forallTelescopeSafe info.type fun xs ty => do
      if ← isTrueExpr ty then
        return some m!"declaration has conclusion `True` — this proves nothing. \
          Use a real mathematical statement or mark as `sorry`."
      if ← hasTrueExistsBody ty then
        return some m!"existential with `True` body — witness exists trivially. \
          Strengthen the existential body to a real property."
      if ← hasReflExistsBody ty then
        return some m!"existential with reflexive tautology `x = x` body — witness exists trivially. \
          Strengthen the existential body to a real property."
      let tyr ← withReducible (whnf ty)
      for x in xs do
        let d ← x.fvarId!.getDecl
        if ← isProp d.type then
          let dtyr ← withReducible (whnf d.type)
          if dtyr.isConstOf ``False then
            return some m!"syntactic ex-falso tautology `False → P` — hypothesis `{d.userName}` \
              is `False`."
          if d.binderInfo.isExplicit && dtyr == tyr then
            return some m!"syntactic identity tautology `P → P` — conclusion repeats explicit \
              hypothesis `{d.userName}`."
      return none
  if let .defnInfo val := info then
    if !env.isProjectionFn declName && !env.isConstructor declName then
      let returnsProp ← forallTelescopeReducing val.type fun _ ty => do
        pure (← withReducible (whnf ty)).isProp
      if returnsProp then
        return ← lambdaTelescope val.value fun _ body => do
          let br ← withReducible (whnf body)
          if let some (_, lhs, rhs) := br.consumeMData.eq? then
            if lhs == rhs then
              return some m!"Prop definition has reflexive tautology `a = a` body — predicate holds vacuously."
          if ← isTrueExpr body then
            return some m!"Prop definition has body `True` — predicate holds vacuously."
          if ← hasTrueExistsBodyAux true body then
            return some m!"Prop definition has existential `True` body — predicate holds vacuously."
          if ← hasReflExistsBodyAux true body then
            return some m!"Prop definition has existential reflexive `x = x` body — predicate holds vacuously."
          return none
  if isStructure env declName then
    if let some structInfo := getStructureInfo? env declName then
      for fieldName in structInfo.fieldNames do
        let fullName := declName ++ fieldName
        if let some fieldInfo := env.find? fullName then
          let fieldConclusion ← forallTelescopeReducing fieldInfo.type fun _ ty => do
            isTrueExpr ty
          if fieldConclusion then
            return some m!"structure field '{fieldName}' has type `True` — \
              this is a placeholder axiom with no mathematical content"
  return none

/-- Linter that flags vacuous declarations and syntactic tautologies in PhysProof.

A "vacuous" declaration is one whose conclusion has no mathematical content:
- `True` as conclusion (proves nothing)
- `∃ x, True` or `∃ x, x = x` (trivially satisfiable)
- Syntactic tautologies: `a = a`, explicit `P → P`, and `False → P`
- Structure fields of type `True` (placeholder axioms)

Use `@[nolint vacuousDecl]` to suppress for known exceptions (confined by
`assert_nolint_and_underscore_hyps_confined`). -/
@[env_linter] public def vacuousDecl : Batteries.Tactic.Lint.Linter where
  test := checkVacuousConclusion
  noErrorsFound := "No vacuous declarations found in PhysProof."
  errorsFound := "VACUOUS DECLARATIONS FOUND. These declarations have conclusions \
    with no mathematical content."

run_elab withoutModifyingEnv do
  let mkTestThm (name : Name) (ty val : Expr) : MetaM Unit :=
    addDecl <| .thmDecl { name := name, levelParams := [], type := ty, value := val }
  let elabClosed (stx : TSyntax `term) (exp? : Option Expr := none) : Lean.Elab.TermElabM Expr := do
    let e ← Lean.Elab.Term.elabTerm stx exp?
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let eqReflTy ← elabClosed (← `(∀ n : Nat, n = n))
  let eqReflVal ← elabClosed (← `(fun (n : Nat) => (rfl : n = n))) (some eqReflTy)
  mkTestThm `vacuousSelfTestEqRefl eqReflTy eqReflVal
  unless (← checkVacuousConclusion `vacuousSelfTestEqRefl).isSome do
    throwError "vacuousDecl missed `a = a`"
  let idTy ← elabClosed (← `(∀ P : Prop, P → P))
  let idVal ← elabClosed (← `(fun (_ : Prop) (h : _) => h)) (some idTy)
  mkTestThm `vacuousSelfTestImpId idTy idVal
  unless (← checkVacuousConclusion `vacuousSelfTestImpId).isSome do
    throwError "vacuousDecl missed `P → P`"
  let exfTy ← elabClosed (← `(False → (0 : Nat) = 1))
  let exfVal ← elabClosed (← `(fun h => False.elim h)) (some exfTy)
  mkTestThm `vacuousSelfTestFalseImp exfTy exfVal
  unless (← checkVacuousConclusion `vacuousSelfTestFalseImp).isSome do
    throwError "vacuousDecl missed `False → P`"
  let exReflTy ← elabClosed (← `(∃ n : Nat, n = n))
  let exReflVal ← elabClosed (← `(⟨0, rfl⟩)) (some exReflTy)
  mkTestThm `vacuousSelfTestExistsRefl exReflTy exReflVal
  unless (← checkVacuousConclusion `vacuousSelfTestExistsRefl).isSome do
    throwError "vacuousDecl missed `∃ x, x = x`"

private def isSorrySourceConst (env : Environment) (c : Name) : Bool :=
  PhysProof.ProjectScope.isProjectDecl env c

private partial def constReachesSorry (env : Environment) (c : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if let some b := (← get)[c]? then return b
  modify (·.insert c false)
  let r ← match env.find? c with
    | none => pure false
    | some ci =>
      let v? := ci.value? (allowOpaque := true)
      if ci.type.hasSorry || (v?.map (·.hasSorry)).getD false then
        pure true
      else
        let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
        used.anyM fun d =>
          if isSorrySourceConst env d then constReachesSorry env d else pure false
  modify (·.insert c r)
  return r

public def exprReachesSorry (env : Environment) (e : Expr) : Bool :=
  e.hasSorry ||
    Id.run ((e.getUsedConstants.anyM fun d =>
      if isSorrySourceConst env d then constReachesSorry env d else pure false).run' {})

public def constReachesSorryAx (env : Environment) (n : Name) : Bool :=
  Id.run ((constReachesSorry env n).run' {})

private def checkSorryInDef (declName : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  unless isPhysProofDecl env declName do return none
  if PhysProof.ProjectScope.isCompilerInternalAux env declName then return none
  let info ← getConstInfo declName
  match info with
  | .defnInfo val =>
    if exprReachesSorry env val.type || exprReachesSorry env val.value then
      return some m!"definition rests on `sorry` (in its body, or through a sorried \
        theorem or definition it uses) — this creates silent axiom contagion. \
        Downstream code inheriting this value gets an invisible sorry dependency. \
        Consider using `axiom` or `opaque` instead, or add `@[nolint sorryInDef]` if this is a known placeholder."
    return none
  | .opaqueInfo val =>
    if exprReachesSorry env val.type || exprReachesSorry env val.value then
      return some m!"opaque declaration rests on `sorry` (in its type or value) — \
        this creates silent axiom contagion invisible to theorem sorry counts."
    return none
  | .inductInfo val =>
    if exprReachesSorry env val.type then
      return some m!"inductive/structure header rests on `sorry`."
    return none
  | .ctorInfo val =>
    if exprReachesSorry env val.type then
      return some m!"constructor field type rests on `sorry`."
    return none
  | _ => return none

/-- Linter that flags `sorry` in definition bodies (not theorem proofs).

A `sorry` in a `theorem` proof is honest — it's visible to the sorry scanner
and doesn't affect downstream types. A `sorry` in a `def`, `instance`, or
`abbrev` body is DANGEROUS: downstream code inherits the sorry'd VALUE,
creating silent axiom contagion invisible to sorry counting.

This is the #1 source of "false-done" entries in the sorry-db: a theorem
that typechecks and has no `sorry` in its proof, but depends on a sorry'd
definition upstream.

Since 2026-12 the check follows the transitive closure, so a definition that
uses a sorried theorem is flagged too (see `checkSorryInDef`).

Use `@[nolint sorryInDef]` to suppress for known cases (e.g., placeholder
definitions awaiting upstream infrastructure). The root gate
`assert_sorry_def_carriers_confined` pins the full set of carriers, suppressed or
not, so a suppression cannot hide a new one. -/
@[env_linter] public def sorryInDef : Batteries.Tactic.Lint.Linter where
  test := checkSorryInDef
  noErrorsFound := "No sorry'd definitions found in PhysProof."
  errorsFound := "SORRY IN DEFINITIONS FOUND. These definitions rest on sorry, in \
    their bodies or through what they use, causing silent axiom contagion downstream."

public def findBarePropFields (declName : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some (.inductInfo indVal) := env.find? declName | return #[]
  let some structInfo := getStructureInfo? env declName | return #[]
  let nPeel := indVal.numParams + 1
  let mut bareFields : Array Name := #[]
  for fieldName in structInfo.fieldNames do
    let fullName := declName ++ fieldName
    if let some fieldInfo := env.find? fullName then
      let isBare ← forallBoundedTelescope fieldInfo.type (some nPeel) fun xs body => do
        if xs.size < nPeel then return false
        return (← whnf body).isProp
      if isBare then
        bareFields := bareFields.push fieldName
  return bareFields

private def checkBarePropField (declName : Name) : MetaM (Option MessageData) := do
  unless isPhysProofDecl (← getEnv) declName do return none
  if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
  let env ← getEnv
  unless isStructure env declName do return none
  let bareFields ← findBarePropFields declName
  if bareFields.isEmpty then return none
  let fieldList := bareFields.map (fun n => m!"`{n}`") |>.toList
  return some m!"structure has {bareFields.size} bare `Prop` field(s): \
    {MessageData.joinSep fieldList ", "}. \
    These carry no mathematical content and can be instantiated with `True`. \
    Replace with specific propositions (e.g., `smooth : ContDiff ℝ ⊤ f`)."

/-- Build-gated linter for bare `Prop` structure fields.

Uses `findBarePropFields` to peel `indVal.numParams + 1` projection binders and flag
fields whose declared type whnf-reduces to bare `Prop` (`Sort 0`), while permitting
predicates (`T → Prop`), relations (`T → T → Prop`), and sets (`Set T`).
Use `@[nolint barePropField]` to suppress documented exceptions. -/
@[env_linter] public def barePropField : Batteries.Tactic.Lint.Linter where
  test := checkBarePropField
  noErrorsFound := "No structures with bare Prop fields found in PhysProof."
  errorsFound := "BARE PROP FIELDS FOUND. These structure fields have type `Prop` \
    with no mathematical content."

/-
Adapted from Batteries `Batteries/Tactic/Lint/Misc.lean` at
`bf597c77bf9b8e66720d724928207f5911533113`.
Copyright (c) 2020 Floris van Doorn. All rights reserved.
Released under the Apache 2.0 license, reproduced in `LICENSES/Apache-2.0.txt`.
Authors: Floris van Doorn, Robert Y. Lewis, Arthur Paulino, Gabriel Ebner.
-/

private def univParamsGrouped (e : Expr) (nm₀ : Name) : Std.HashSet (Array Name) :=
  runST fun σ => do
    let res ← ST.mkRef (σ := σ) {}
    e.forEach fun
      | .sort u =>
        res.modify (·.insert (CollectLevelParams.visitLevel u {}).params)
      | .const n us => do
        if let .str n s .. := n then
          if n == nm₀ && s.startsWith "proof_" then
            return
        res.modify <| us.foldl (·.insert <| CollectLevelParams.visitLevel · {} |>.params)
      | _ => pure ()
    res.get

private partial def badParams (l : Array (Array Name)) : Array Name :=
  let goodLevels := l.filterMap fun
    | #[u] => some u
    | _ => none
  if goodLevels.isEmpty then
    l.flatten.toList.eraseDups.toArray
  else
    badParams <| l.map (·.filter (!goodLevels.contains ·))

/-- A linter for checking that there are no bad `max u v` universe levels.
Checks whether all universe levels `u` in the type of `d` are "good".
This means that `u` either occurs in a `level` of `d` by itself, or (recursively)
with only other good levels.
When this fails, usually this means that there is a level `max u v`, where neither `u` nor `v`
occur by themselves in a level. It is ok if *one* of `u` or `v` never occurs alone. For example,
`(α : Type u) (β : Type (max u v))` is a occasionally useful method of saying that `β` lives in
a higher universe level than `α`.
-/
@[env_linter] public def checkUnivs : Batteries.Tactic.Lint.Linter where
  noErrorsFound :=
    "All declarations have good universe levels."
  errorsFound := "THE STATEMENTS OF THE FOLLOWING DECLARATIONS HAVE BAD UNIVERSE LEVELS. \
    This usually means that there is a `max u v` in the type where neither `u` nor `v` \
    occur by themselves. Solution: Find the type (or type bundled with data) that has this \
    universe argument and provide the universe level explicitly. If this happens in an implicit \
    argument of the declaration, a better solution is to move this argument to a `variables` \
    command (then it's not necessary to provide the universe level).\n\n\
    It is possible that this linter gives a false positive on definitions where the value of the \
    definition has the universes occur separately, and the definition will usually be used with \
    explicit universe arguments. In this case, feel free to add `@[nolint checkUnivs]`."
  isFast := true
  test declName := do
    if [(`PhysProof.LocalAlgebraNet), (`PhysProof.HKTheory),
        (`TrianglePattern.TriangleFamily),
        (`BanachStarCategory), (`CStarCategory)].contains declName then return none
    if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
    let bad := badParams (univParamsGrouped (← getConstInfo declName).type declName).toArray
    if bad.isEmpty then return none
    return m!"universes {bad} only occur together."

run_elab do
  let u := Level.param `u
  let v := Level.param `v
  let grouped := univParamsGrouped (.sort (.max u v)) `legacyUniverseRegression
  let bad := badParams grouped.toArray
  unless bad.size == 2 && bad.contains `u && bad.contains `v do
    throwError "Legacy universe gate missed two universes occurring only together"
  let good := univParamsGrouped
    (.forallE `x (.sort u) (.sort (.max u v)) .default) `legacyUniverseRegression
  unless (badParams good.toArray).isEmpty do
    throwError "Legacy universe gate rejected a universe paired with a good parameter"

private partial def sortLevelHasBump : Level → Bool
  | .zero => false
  | .param _ | .mvar _ => false
  | .succ inner => inner != .zero && !(match inner with | .param _ => true | _ => false) &&
      (inner.getOffset ≥ 1 || sortLevelHasBump inner)
  | .max a b | .imax a b => sortLevelHasBump a || sortLevelHasBump b

private partial def exprHasUniverseBumpWitness (concl : Expr) : MetaM Bool := do
  let cr ← withReducible (whnf concl)
  if let some (dom, pred) := cr.app2? ``Exists then
    let domWhnf ← whnf dom
    if let .sort v := domWhnf then
      if (!v.isZero && v.getOffset ≥ 2) || sortLevelHasBump v then
        return true
    let pred ← if pred.isLambda then pure pred else withReducible (whnf pred)
    if pred.isLambda then
      return ← lambdaTelescope pred fun _ body => exprHasUniverseBumpWitness body
  if let some (lhs, rhs) := cr.app2? ``And then
    if ← exprHasUniverseBumpWitness lhs then return true
    return ← exprHasUniverseBumpWitness rhs
  return false

private def hasUniverseBumpTypeWitness (ty : Expr) : MetaM Bool := do
  forallTelescopeSafe ty fun _ concl => exprHasUniverseBumpWitness concl

run_elab do
  let u := Level.param `u
  let bumpedSort := Expr.sort (.succ (.succ u))
  let bumpedPred := Expr.lam `T bumpedSort (mkConst ``True) .default
  let bumpedExists := mkApp2 (mkConst ``Exists [.succ (.succ (.succ u))]) bumpedSort bumpedPred
  unless ← hasUniverseBumpTypeWitness bumpedExists do
    throwError "universeBumpWitness missed `∃ (T : Type (u + 1)), ...`"
  let baseTypeExists ← Lean.Elab.Term.elabType (← `(∃ (T : Type), Nonempty T))
  if ← hasUniverseBumpTypeWitness baseTypeExists then
    throwError "universeBumpWitness falsely flagged ground `∃ (T : Type), Nonempty T`"
  let valueExists ← Lean.Elab.Term.elabType (← `(∃ (n : Nat), n = n))
  if ← hasUniverseBumpTypeWitness valueExists then
    throwError "universeBumpWitness falsely flagged value existential `∃ (n : Nat), n = n`"
  let nestedBumped :=
    mkApp2 (mkConst ``Exists [1, .succ (.succ (.succ u))]) (mkConst ``Nat)
      (Expr.lam `n (mkConst ``Nat) bumpedExists .default)
  unless ← hasUniverseBumpTypeWitness nestedBumped do
    throwError "universeBumpWitness missed 2nd-binder `∃ (n : Nat) (T : Type (u + 1)), ...`"

/-- Linter that flags existential quantifications over bumped type universes
(`∃ (T : Type (u + 1)), ...`), the specification hazard caught in Stacks Tag 0780.
Use `@[nolint universeBumpWitness]` when a universe bump is genuinely intended. -/
@[env_linter] public def universeBumpWitness : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "No universe-bumped existential type witnesses found in PhysProof."
  errorsFound := "UNIVERSE-BUMPED EXISTENTIAL TYPE WITNESSES FOUND. Quantifying over \
    `∃ (T : Type (u + 1)), ...` can admit trivial `ULift`, `PUnit`, or self-indexing \
    witnesses (cf. Stacks Tag 0780). Verify that `T` is genuinely constrained or add \
    `@[nolint universeBumpWitness]`."
  test declName := do
    unless isPhysProofDecl (← getEnv) declName do return none
    if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
    let info ← getConstInfo declName
    unless ← isProp info.type do return none
    if ← hasUniverseBumpTypeWitness info.type then
      return some m!"conclusion quantifies existentially over a bumped type universe \
        (`Type (u + 1)` or higher); check for degenerate `ULift`/`PUnit` witnesses."
    return none

private def peelLams (e : Expr) (maxK : Nat) : Array Expr × Expr := Id.run do
  let mut tys : Array Expr := #[]
  let mut cur := e
  for _ in [:maxK] do
    match cur.consumeMData with
    | .lam _ ty b _ =>
      tys := tys.push ty
      cur := b
    | _ => break
  return (tys, cur)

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

private partial def lambdaBoundedTelescopePastLets {α : Type} (e : Expr) (n : Nat)
    (acc : Array Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  if n == 0 then
    k acc e
  else
    match e.consumeMData with
    | .lam bn ty body bi =>
      withLocalDecl bn bi ty fun fvar =>
        lambdaBoundedTelescopePastLets (body.instantiate1 fvar) (n - 1) (acc.push fvar) k
    | .letE bn ty val body nonDep =>
      withLetDecl bn ty val (nondep := nonDep) fun fvar =>
        lambdaBoundedTelescopePastLets (body.instantiate1 fvar) n acc fun xs inner =>
          k xs (Expr.letE bn ty val (inner.abstract #[fvar]) nonDep)
    | _ =>
      k acc e

private partial def hasDeadBindingAux (e : Expr) : StateM (Std.HashSet Expr) Bool := do
  if (← get).contains e then return false
  modify (·.insert e)
  match e with
  | .letE _ ty v b _ =>
    if !b.hasLooseBVar 0 then return true
    if ← hasDeadBindingAux ty then return true
    if ← hasDeadBindingAux v then return true
    hasDeadBindingAux b
  | .app f a =>
    let fn := e.getAppFn.consumeMData
    if fn.isLambda then
      let args := e.getAppArgs
      let (tys, remBody) := peelLams fn args.size
      let k := tys.size
      for j in [:k] do
        if !remBody.hasLooseBVar (k - 1 - j) then return true
      if ← hasDeadBindingAux remBody then return true
      for ty in tys do
        if ← hasDeadBindingAux ty then return true
      for arg in args do
        if ← hasDeadBindingAux arg then return true
      return false
    else
      if ← hasDeadBindingAux f then return true
      hasDeadBindingAux a
  | .lam _ ty b _ | .forallE _ ty b _ =>
    if ← hasDeadBindingAux ty then return true
    hasDeadBindingAux b
  | .proj _ _ s | .mdata _ s => hasDeadBindingAux s
  | _ => return false

private def hasDeadBinding (e : Expr) : Bool :=
  (hasDeadBindingAux e).run' {}

private partial def hasEssentialBVarAux (depth : Nat) (e : Expr) :
    StateM (Std.HashMap (Expr × Nat) Bool) Bool := do
  if e.looseBVarRange ≤ depth then return false
  let key := (e, depth)
  if let some cached := (← get)[key]? then return cached
  let res ← match e with
    | .bvar idx => pure (idx == depth)
    | .letE _ ty v b _ => do
      if ← hasEssentialBVarAux (depth + 1) b then pure true
      else if b.hasLooseBVar 0 then
        if ← hasEssentialBVarAux 0 b then
          if ← hasEssentialBVarAux depth v then pure true
          else hasEssentialBVarAux depth ty
        else pure false
      else pure false
    | .app f a => do
      let fn := e.getAppFn.consumeMData
      if fn.isLambda then
        let args := e.getAppArgs
        let (tys, remBody) := peelLams fn args.size
        let k := tys.size
        if ← hasEssentialBVarAux (depth + k) remBody then pure true
        else
          let mut found := false
          for i in [k : args.size] do
            if ← hasEssentialBVarAux depth args[i]! then
              found := true
              break
          if found then pure true
          else
            let mut live : Array Bool := Array.replicate k false
            for rev in [:k] do
              let j := k - 1 - rev
              let mut isLive := false
              if remBody.hasLooseBVar (k - 1 - j) then
                if ← hasEssentialBVarAux (k - 1 - j) remBody then
                  isLive := true
              if !isLive then
                for j' in [j + 1 : k] do
                  if live[j']! then
                    let ty' := tys[j']!
                    if ty'.hasLooseBVar (j' - 1 - j) then
                      if ← hasEssentialBVarAux (j' - 1 - j) ty' then
                        isLive := true
                        break
              live := live.set! j isLive
            for j in [:k] do
              if live[j]! then
                if ← hasEssentialBVarAux depth args[j]! then
                  found := true
                  break
                if ← hasEssentialBVarAux (depth + j) tys[j]! then
                  found := true
                  break
            pure found
      else
        if ← hasEssentialBVarAux depth f then pure true
        else hasEssentialBVarAux depth a
    | .lam _ ty b _ | .forallE _ ty b _ => do
      if ← hasEssentialBVarAux depth ty then pure true
      else hasEssentialBVarAux (depth + 1) b
    | .proj _ _ s | .mdata _ s => hasEssentialBVarAux depth s
    | _ => pure false
  modify (·.insert key res)
  return res

private partial def collectEssentialFVarsAux (e : Expr) :
    StateM (Std.HashSet Expr × Std.HashSet FVarId × Std.HashMap (Expr × Nat) Bool) Unit := do
  if !e.hasFVar then return
  if (← get).1.contains e then return
  modify fun (vis, used, bmap) => (vis.insert e, used, bmap)
  match e with
  | .fvar id => modify fun (vis, used, bmap) => (vis, used.insert id, bmap)
  | .letE _ ty v b _ =>
    collectEssentialFVarsAux b
    if b.hasLooseBVar 0 then
      let (live, bmap') := (hasEssentialBVarAux 0 b).run (← get).2.2
      modify fun (vis, used, _) => (vis, used, bmap')
      if live then
        collectEssentialFVarsAux ty
        collectEssentialFVarsAux v
  | .app f a =>
    let fn := e.getAppFn.consumeMData
    if fn.isLambda then
      let args := e.getAppArgs
      let (tys, remBody) := peelLams fn args.size
      let k := tys.size
      collectEssentialFVarsAux remBody
      for i in [k : args.size] do
        collectEssentialFVarsAux args[i]!
      let mut live : Array Bool := Array.replicate k false
      for rev in [:k] do
        let j := k - 1 - rev
        let mut isLive := false
        if remBody.hasLooseBVar (k - 1 - j) then
          let (l, bmap') := (hasEssentialBVarAux (k - 1 - j) remBody).run (← get).2.2
          modify fun (vis, used, _) => (vis, used, bmap')
          if l then isLive := true
        if !isLive then
          for j' in [j + 1 : k] do
            if live[j']! then
              let ty' := tys[j']!
              if ty'.hasLooseBVar (j' - 1 - j) then
                let (l, bmap') := (hasEssentialBVarAux (j' - 1 - j) ty').run (← get).2.2
                modify fun (vis, used, _) => (vis, used, bmap')
                if l then
                  isLive := true
                  break
        live := live.set! j isLive
      for j in [:k] do
        if live[j]! then
          collectEssentialFVarsAux tys[j]!
          collectEssentialFVarsAux args[j]!
    else
      collectEssentialFVarsAux f
      collectEssentialFVarsAux a
  | .lam _ ty b _ | .forallE _ ty b _ =>
    collectEssentialFVarsAux ty
    collectEssentialFVarsAux b
  | .proj _ _ s | .mdata _ s => collectEssentialFVarsAux s
  | _ => return

public def collectEssentialFVars (e : Expr) : Std.HashSet FVarId :=
  ((collectEssentialFVarsAux e).run ({}, {}, {})).2.2.1

public def usedEssentially (e : Expr) (fvar : FVarId) : Bool :=
  if hasDeadBinding e then (collectEssentialFVars e).contains fvar else e.containsFVar fvar

public def findUnusedExplicitPropHyps (ty val : Expr) : MetaM (Array Name) := do
  if val.hasSorry then return #[]
  let k := ty.getNumHeadForalls
  let tyBinders := headForallBinders ty k
  lambdaBoundedTelescopePastLets val k #[] fun xs0 body0 => do
    let remTy ← instantiateForall ty xs0
    forallBoundedTelescope remTy (some (k - xs0.size)) fun xsRem concl => do
      let xs := xs0 ++ xsRem
      let body := if xsRem.isEmpty then body0 else mkAppN body0 xsRem
      let dead := hasDeadBinding body
      let essBody := if dead then collectEssentialFVars body else {}
      let mut unused : Array Name := #[]
      for i in [:xs.size] do
        let (bn, bi) := tyBinders[i]!
        let cleanName := bn.eraseMacroScopes
        if bi.isExplicit && !bn.hasMacroScopes && !cleanName.isAnonymous &&
            !cleanName.toString.startsWith "_" then
          let x := xs[i]!
          let decl ← x.fvarId!.getDecl
          if ← isProp decl.type then
            let usedInBody :=
              (if dead then essBody.contains x.fvarId! else body.containsFVar x.fvarId!) ||
              usedEssentially concl x.fvarId!
            let mut usedInLaterBinder := false
            for j in [i + 1 : xs.size] do
              let laterDecl ← xs[j]!.fvarId!.getDecl
              if usedEssentially laterDecl.type x.fvarId! then
                usedInLaterBinder := true
            if !usedInBody && !usedInLaterBinder then
              unused := unused.push cleanName
      return unused

run_elab do
  let unusedTerm ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    withLocalDeclD `hpos (← mkAppM ``GT.gt #[n, mkNatLit 0]) fun hpos => do
      mkLambdaFVars #[n, hpos] (← mkEqRefl n)
  let unusedTy ← inferType unusedTerm
  let flagged ← findUnusedExplicitPropHyps unusedTy unusedTerm
  unless flagged == #[`hpos] do
    throwError s!"unusedPhysicsHyp regression failed: expected #[hpos], got {flagged}"
  let usedTerm ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    withLocalDeclD `hpos (← mkAppM ``GT.gt #[n, mkNatLit 0]) fun hpos => do
      mkLambdaFVars #[n, hpos] hpos
  let flaggedUsed ← findUnusedExplicitPropHyps (← inferType usedTerm) usedTerm
  unless flaggedUsed.isEmpty do
    throwError s!"unusedPhysicsHyp falsely flagged used hypothesis: {flaggedUsed}"
  let underscoreTerm ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    withLocalDeclD `_hpos (← mkAppM ``GT.gt #[n, mkNatLit 0]) fun hpos => do
      mkLambdaFVars #[n, hpos] (← mkEqRefl n)
  let flaggedUnderscore ← findUnusedExplicitPropHyps (← inferType underscoreTerm) underscoreTerm
  unless flaggedUnderscore.isEmpty do
    throwError s!"unusedPhysicsHyp falsely flagged underscore-prefixed hypothesis: {flaggedUnderscore}"
  let anonTerm ← Lean.Elab.Term.elabTerm
    (← `(fun (n : Nat) (_ : n > 0) => (rfl : n = n))) none
  let flaggedAnon ← findUnusedExplicitPropHyps (← inferType anonTerm) anonTerm
  unless flaggedAnon.isEmpty do
    throwError s!"unusedPhysicsHyp falsely flagged an anonymous `_` binder: {flaggedAnon}"
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let lt ← mkAppM ``LT.lt #[mkNatLit 0, n]
    withLocalDeclD `h₁ lt fun h₁ => withLocalDeclD `h₂ lt fun h₂ => do
      let a := mkApp3 (mkConst ``Fin.mk) n (mkNatLit 0) h₁
      let b := mkApp3 (mkConst ``Fin.mk) n (mkNatLit 0) h₂
      let stmtTy ← mkForallFVars #[n, h₁, h₂] (← mkEq a b)
      let stmtVal ← mkLambdaFVars #[n, h₁, h₂] (← mkEqRefl a)
      let stmtFlagged ← findUnusedExplicitPropHyps stmtTy stmtVal
      unless stmtFlagged.isEmpty do
        throwError s!"unusedPhysicsHyp falsely flagged a hypothesis used in the conclusion: {stmtFlagged}"
  withoutModifyingEnv do
    let defSpecName := `_unusedPhysicsHyp_test_wrappedSpec
    let specVal ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      withLocalDeclD `k (mkConst ``Nat) fun k => do
        let gt ← mkAppM ``GT.gt #[k, n]
        withLocalDeclD `hk gt fun hk => do
          let body ← mkEq k k
          let inner ← mkForallFVars #[k, hk] body
          mkLambdaFVars #[n] inner
    let specTy ← inferType specVal
    addAndCompile <| Declaration.defnDecl {
      name := defSpecName, levelParams := [], type := specTy, value := specVal,
      hints := .regular 0, safety := .safe
    }
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let wrappedConcl := mkApp (mkConst defSpecName) n
      let outerTy ← mkForallFVars #[n] wrappedConcl
      let outerVal ← withLocalDeclD `k (mkConst ``Nat) fun k => do
        let gt ← mkAppM ``GT.gt #[k, n]
        withLocalDeclD `hk gt fun hk => do
          mkLambdaFVars #[n, k, hk] (← mkEqRefl k)
      let wrappedFlagged ← findUnusedExplicitPropHyps outerTy outerVal
      unless wrappedFlagged.isEmpty do
        throwError
          s!"unusedPhysicsHyp misclassified inner def-wrapped binder: {wrappedFlagged}"
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let gt ← mkAppM ``GT.gt #[n, mkNatLit 0]
    withLocalDeclD `hpos gt fun hpos => do
      let reflN ← mkEqRefl n
      let deadLetBody := Expr.letE `_ gt hpos reflN true
      let deadLetTerm ← mkLambdaFVars #[n, hpos] deadLetBody
      let deadLetFlagged ← findUnusedExplicitPropHyps (← inferType deadLetTerm) deadLetTerm
      unless deadLetFlagged == #[`hpos] do
        throwError s!"unusedPhysicsHyp missed dead `letE`: got {deadLetFlagged}"
      let deadBetaBody := Expr.app (Expr.lam `_ gt reflN .default) hpos
      let deadBetaTerm ← mkLambdaFVars #[n, hpos] deadBetaBody
      let deadBetaFlagged ← findUnusedExplicitPropHyps (← inferType deadBetaTerm) deadBetaTerm
      unless deadBetaFlagged == #[`hpos] do
        throwError s!"unusedPhysicsHyp missed dead beta-redex `have _ := hpos`: got {deadBetaFlagged}"
      let chainedDeadBody :=
        Expr.letE `h1 gt hpos (Expr.letE `_ gt (.bvar 0) reflN true) true
      let chainedDeadTerm ← mkLambdaFVars #[n, hpos] chainedDeadBody
      let chainedDeadFlagged ←
        findUnusedExplicitPropHyps (← inferType chainedDeadTerm) chainedDeadTerm
      unless chainedDeadFlagged == #[`hpos] do
        throwError s!"unusedPhysicsHyp missed chained dead `have`: got {chainedDeadFlagged}"
      let liveLetBody := Expr.letE `h1 gt hpos (.bvar 0) true
      let liveLetTerm ← mkLambdaFVars #[n, hpos] liveLetBody
      let liveLetFlagged ← findUnusedExplicitPropHyps (← inferType liveLetTerm) liveLetTerm
      unless liveLetFlagged.isEmpty do
        throwError s!"unusedPhysicsHyp falsely flagged live `have h1 := hpos`: {liveLetFlagged}"
      let multiArgBody :=
        mkApp2
          (Expr.lam `x (mkConst ``Nat)
            (Expr.lam `_ gt (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (.bvar 1)) .default)
            .default)
          n hpos
      let multiArgTerm ← mkLambdaFVars #[n, hpos] multiArgBody
      let multiArgFlagged ← findUnusedExplicitPropHyps (← inferType multiArgTerm) multiArgTerm
      unless multiArgFlagged == #[`hpos] do
        throwError s!"unusedPhysicsHyp missed multi-arg dead beta-redex: got {multiArgFlagged}"
      let splitTy ← mkForallFVars #[n, hpos] (← mkEq n n)
      let letBeforeLamTerm :=
        Expr.lam `n (mkConst ``Nat)
          (Expr.letE `k (mkConst ``Nat) (.bvar 0)
            (Expr.lam `hpos (mkApp4 (mkConst ``GT.gt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (.bvar 1) (mkNatLit 0))
              (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (.bvar 1)) .default) false) .default
      let lblFlagged ← findUnusedExplicitPropHyps splitTy letBeforeLamTerm
      unless lblFlagged == #[`hpos] do
        throwError s!"unusedPhysicsHyp missed `let`-before-`intro` unused hyp: got {lblFlagged}"
      let splitVal ← withLocalDeclD `_hpos gt fun hpos_ => mkLambdaFVars #[n, hpos_] reflN
      let splitFlagged ← findUnusedExplicitPropHyps splitTy splitVal
      unless splitFlagged == #[`hpos] do
        throwError s!"unusedPhysicsHyp missed `val.type` vs `val.value` `_hpos` split: got {splitFlagged}"

/-- Linter that flags completed (`sorry`-free) theorems in `PhysProof.*` with explicit
`Prop` hypotheses that never appear in the proof term or conclusion type. In formalizations
of physics and algebraic geometry (cf. the unused `_hs`, `_ht` of Stacks Tag 0780 upstream),
an unused domain hypothesis in a finished theorem is a strong signal that the conclusion
was weakened or discharged via a degenerate witness. Prefix intentionally unused hypotheses
with `_` or add `@[nolint unusedPhysicsHyp]`. -/
@[env_linter] public def unusedPhysicsHyp : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "No unused explicit Prop hypotheses found in completed PhysProof theorems."
  errorsFound := "UNUSED EXPLICIT PROP HYPOTHESES FOUND IN COMPLETED THEOREMS. \
    Verify that the conclusion was not discharged via a degenerate witness ignoring \
    domain assumptions (cf. Stacks Tag 0780), or prefix intentionally unused \
    hypotheses with `_`."
  test declName := do
    unless isPhysProofDecl (← getEnv) declName do return none
    if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
    let info ← getConstInfo declName
    match info with
    | .thmInfo val =>
      let unused ← findUnusedExplicitPropHyps val.type val.value
      if unused.isEmpty then return none
      let names := unused.map (fun n => m!"`{n}`") |>.toList
      return some m!"completed theorem does not use explicit Prop hypothesis/hypotheses: \
        {MessageData.joinSep names ", "}"
    | _ => return none

private def isIntOrFinTypeExpr (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``Int || fn.isConstOf ``Fin

private def exprHasIntOrFinBeq (e : Expr) : Bool :=
  runST fun σ => do
    let hit ← ST.mkRef (σ := σ) false
    e.forEach fun cur => do
      if ← hit.get then return
      let cur := cur.consumeMData
      match cur with
      | .const n _ =>
        if n == `Int.instLinearOrderPackage || n == `Fin.instLinearOrderPackage ||
            n == `instBEqInt || n == `Int.instBEq || n == `Fin.instBEq then
          hit.set true
      | .app .. =>
        let fn := cur.getAppFn.consumeMData
        let args := cur.getAppArgs
        if (fn.isConstOf ``BEq.beq || fn.isConstOf ``instBEqOfDecidableEq) &&
            args.size ≥ 1 && isIntOrFinTypeExpr args[0]! then
          hit.set true
      | _ => pure ()
    hit.get

private def isOverlappingMultiMatch (c : Name) (ci : ConstantInfo) : Bool := Id.run do
  let leaf := match c.components.reverse with | l :: _ => l.toString | [] => ""
  if leaf.startsWith "_sparseCasesOn" then return true
  if leaf == "splitter" then
    let u := ci.type.getUsedConstants
    if u.contains ``False || u.contains ``Not then return true
  if !leaf.startsWith "match_" then return false
  let mut cur := ci.type.consumeMData
  let mut motiveArity : Nat := 0
  while cur.isForall do
    match cur with
    | .forallE bn ty body _ =>
      if bn == `motive then
        motiveArity := ty.getNumHeadForalls
        cur := body
        break
      cur := body
    | _ => break
  if motiveArity < 2 then return false
  if let some val := ci.value? (allowOpaque := true) then
    for u in val.getUsedConstants do
      if u == ``Nat.hasNotBit then return true
      match u.components.reverse with
      | l :: _ => if l.toString.startsWith "_sparseCasesOn" then return true
      | [] => pure ()
  for _ in [:motiveArity] do
    match cur with
    | .forallE _ _ body _ => cur := body
    | _ => return false
  while cur.isForall do
    match cur with
    | .forallE _ branchTy body _ =>
      let mut b := branchTy
      while b.isForall do
        match b with
        | .forallE _ _ b' _ => b := b'
        | _ => break
      let args := b.getAppArgs
      if args.size == motiveArity && args.all (fun a => a.consumeMData.isBVar) then
        return true
      cur := body
    | _ => break
  return false

private def scanTierZeroBodyHazards (env : Environment) (declName : Name) :
    Bool × Bool := Id.run do
  let checked := (env.setExporting false).checked.get
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[declName]
  let mut hasIntFinBeq := false
  let mut hasOverlapMatch := false
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    if c == `Int.instLinearOrderPackage || c == `Fin.instLinearOrderPackage ||
        c == `instBEqInt || c == `Int.instBEq || c == `Fin.instBEq then
      hasIntFinBeq := true
    let some ci := checked.find? c | continue
    if !hasIntFinBeq && exprHasIntOrFinBeq ci.type then
      hasIntFinBeq := true
    if !hasOverlapMatch && isOverlappingMultiMatch c ci then
      hasOverlapMatch := true
    if let some val := ci.value? (allowOpaque := true) then
      if !hasIntFinBeq && exprHasIntOrFinBeq val then
        hasIntFinBeq := true
      if PhysProof.ProjectScope.isProjectDecl env c || c == declName then
        for u in val.getUsedConstants do
          if !visited.contains u then
            stack := stack.push u
    if PhysProof.ProjectScope.isProjectDecl env c || c == declName then
      for u in ci.type.getUsedConstants do
        if !visited.contains u then
          stack := stack.push u
  return (hasIntFinBeq, hasOverlapMatch)

private def checkTierZeroHygiene (declName : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  unless isPhysProofDecl env declName do return none
  if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
  unless (PhysProof.Tag.allTierEntries env).any
      (fun e => e.declName == declName && e.tier == .zeroAxiom) do
    return none
  let (hasIntFinBeq, hasOverlapMatch) := scanTierZeroBodyHazards env declName
  let r ← auditZeroAxiomCone declName
  let mut issues : List MessageData := []
  if hasIntFinBeq then
    issues := issues ++
      [m!"uses `BEq.beq` / `LinearOrderPackage` on `Int` or `Fin` \
        (use `PhysProof.ZeroAxiomKit.intEq` / `finEq`)"]
  if hasOverlapMatch then
    issues := issues ++
      [m!"uses overlapping multi-column `match` \
        (use nested single-scrutinee constructor match)"]
  if !r.isTheorem then
    issues := issues ++ [m!"target is not a theorem"]
  if !r.isPropTarget then
    issues := issues ++ [m!"target type is not a `Prop`"]
  if !r.axioms.isEmpty then
    issues := issues ++
      [m!"depends on axiom(s) {r.axioms} (zero_axiom requires 0 axioms; \
        avoid `propext` and use nested single-scrutinee constructor match / \
        `PhysProof.ZeroAxiomKit`)"]
  if !r.quots.isEmpty then
    issues := issues ++
      [m!"depends on `Quot` declaration(s) {r.quots} (zero_axiom requires 0 quots)"]
  if !r.opaques.isEmpty then
    issues := issues ++
      [m!"depends on `opaque` declaration(s) {r.opaques} (zero_axiom requires 0 opaques)"]
  if !r.unsafeOrPartial.isEmpty then
    issues := issues ++
      [m!"depends on non-safe/partial declaration(s) {r.unsafeOrPartial}"]
  if !r.missing.isEmpty then
    issues := issues ++
      [m!"references missing kernel constant(s) {r.missing}"]
  if issues.isEmpty then return none
  return some (MessageData.joinSep issues "; ")

/-- Linter that enforces `CIC_0` (`zero_axiom`) hygiene on every declaration tagged
`@[phys_tier zero_axiom]`: rejects `BEq.beq` on `Int`/`Fin` (suggesting
`PhysProof.ZeroAxiomKit.intEq` / `finEq`), overlapping multi-column `match`
discriminators (suggesting nested single-scrutinee constructor match), and any
transitive `propext`/axiom, `Quot`, or `opaque` dependency. -/
@[env_linter] public def tierZeroHygiene : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "All @[phys_tier zero_axiom] declarations satisfy CIC_0 hygiene."
  errorsFound := "TIER ZERO (CIC_0) HYGIENE VIOLATIONS FOUND. Declarations tagged \
    `@[phys_tier zero_axiom]` must avoid `BEq.beq` on `Int`/`Fin` (use \
    `PhysProof.ZeroAxiomKit.intEq` / `finEq`), overlapping multi-column `match` \
    (use nested single-scrutinee constructor match), and all axioms, `Quot`, and `opaque`s."
  test := checkTierZeroHygiene

private def isStaticAnonBinder (bn : Name) : Bool :=
  bn.isAnonymous || bn.hasMacroScopes

private partial def hasCandidateUnderscoreOrAnon (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE bn _ body bi =>
    let clean := bn.eraseMacroScopes
    let isCand := bi.isExplicit && (
      (!bn.hasMacroScopes && !clean.isAnonymous && clean.toString.startsWith "_") ||
      isStaticAnonBinder bn
    )
    isCand || hasCandidateUnderscoreOrAnon body
  | .letE _ _ _ body _ => hasCandidateUnderscoreOrAnon body
  | _ => false

public def pinnedNolintDecls : Array (String × Array String) := #[
  ("PhysProof.CA_deterministic", #["synTaut"]),
  ("PhysProof.CompactSimpleLieGroup", #["vacuousDecl"]),
  ("PhysProof.ConstructorTheory.Constructor", #["vacuousDecl"]),
  ("PhysProof.GaussianMeasure", #["vacuousDecl"]),
  ("PhysProof.LieAlgValued1Form", #["vacuousDecl"]),
  ("PhysProof.LieAlgValued2Form", #["vacuousDecl"]),
  ("PhysProof.LieGroupRep", #["vacuousDecl"]),
  ("PhysProof.Metatheory.SheafOfSorries.SheafOfSorriesAgenda", #["barePropField"]),
  ("PhysProof.PrefixFreeSet", #["vacuousDecl"]),
  ("PhysProof.Pregeometry.NegativeTwentyQuestions", #["vacuousDecl"]),
  ("PhysProof.Pregeometry.TwoComplex", #["checkUnivs"]),
  ("PhysProof.QuantumDarwinism.QDarwinismSetup", #["checkUnivs"]),
  ("PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr.closedN_const", #["vacuousDecl"]),
  ("PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr.closedN_sort", #["vacuousDecl"]),
  ("PhysProof.ThirdParty.DeepMind.Lean4Lean.VLevel.wf_zero", #["vacuousDecl"]),
  ("PhysProof.bf_tape_is_CA_configuration", #["synTaut"])
]

public def pinnedUnusedAnonPropHypDecls : Array String := #[
  "PhysProof.FredenhagenNet.collar_empty",
  "PhysProof.FreeScalarCPTWightman.cpt_intertwine",
  "PhysProof.HolographicEntropy.bousso_covariant_entropy_bound_unconditional",
  "PhysProof.UnitaryBundleLift.hasDerivWithinAt_exp_neg_smul",
  "PhysProof.band_omnibus",
  "PhysProof.raw_validation_omnibus",
  "PhysProof.refutation_omnibus",
  "PhysProof.validation_omnibus",
  "PhysProof.ym_cluster_decomposition",
  "PhysProof.ym_euclidean_covariance",
  "PhysProof.ym_reflection_positive",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.son_simple_axiom",
  "_private.PhysProof.Geometry.FiberBundle.HolonomyIdentification.0.PhysProof.UnitaryBundleLift.Identification.expCurve_coeff",
  "_private.PhysProof.Physics.GUT.SymmetryBreaking.0.PhysProof.inclSM_mem_stabilizer"
]

public def pinnedUnderscorePropHypDecls : Array String := #[
  "Papers.arxiv_2607_07692.dynkinBchExpr_deg",
  "PhysProof.Analysis.perronFrobenius_gap",
  "PhysProof.Analysis.positiveSelfAdjoint_sqrtExists",
  "PhysProof.Axioms.stepFun_tendsto_continuous_of_finite_borel_measure",
  "PhysProof.BoundedSelfAdjoint.cfcApply_neg",
  "PhysProof.BoundedTransformLift.integral_diagMeasure_gramSqrt",
  "PhysProof.BoundedTransformLift.sqrt_mul_truncGram_le_one",
  "PhysProof.ClusterExpansion.cluster_expansion_exponentialDecay",
  "PhysProof.ClusterExpansion.kpGeometricParameter_lt_one",
  "PhysProof.ClusterExpansion.kpMargin_pos",
  "PhysProof.ClusterExpansion.kpMargin_resilient",
  "PhysProof.Cognition.mixedCMC_two_step_relay",
  "PhysProof.Constructive.LimitKernelWeakStarProperty.bound_pos",
  "PhysProof.Constructive.LimitKernelWeakStarProperty.gap_pos",
  "PhysProof.Constructive.RenormalizationGroupStatementAudit.halvingSteps_invSq",
  "PhysProof.Constructive.os1VanishingRate_nonneg",
  "PhysProof.Constructive.thermodynamic_limit_exists_unconditional",
  "PhysProof.Constructive.thermodynamic_limit_preserves_OS_unconditional",
  "PhysProof.Constructive.thermodynamic_limit_preserves_gap_unconditional",
  "PhysProof.Constructive.transferMatrix_positive",
  "PhysProof.Constructive.transferMatrix_positive_unconditional",
  "PhysProof.CoulombAtom.sorted_potential_stability",
  "PhysProof.FreeScalarRemoteBoxApproximationObstruction.eventually_remote_box_error_floor",
  "PhysProof.FreeScalarRemoteBoxGrowingBudget.eventually_remote_box_error_floor_of_weighted_budget",
  "PhysProof.GaugeLieAlgebra.gellMann_isospin_doublet_in_cartan",
  "PhysProof.GaugeLieAlgebra.gellMann_isospin_subspace_closed",
  "PhysProof.GaugeLieAlgebra.gellMann_uspin_doublet_in_cartan",
  "PhysProof.GaugeLieAlgebra.gellMann_vspin_doublet_in_cartan",
  "PhysProof.GaussianCharFunctionHolds.placeholder_unconditional",
  "PhysProof.MassShellLorentz.energy_sq",
  "PhysProof.MatrixHorizontalLift.restScheduleDeriv_restsAtEnds",
  "PhysProof.MatrixHorizontalLift.restSchedule_hasDerivAt",
  "PhysProof.Metatheory.Lean4LeanAdapter.closedN'_through_adapter",
  "PhysProof.Metatheory.Lean4LeanAdapter.isType_through_adapter",
  "PhysProof.Metatheory.Lean4LeanAdapter.weakN_through_adapter",
  "PhysProof.MetrologyDetectionChannel.response_gain_bounds",
  "PhysProof.OSSchwartz.IsOSReflectionPositive.self_smul_eq_zero",
  "PhysProof.OSReconstructionWithMassGapProperty.gap_pos",
  "PhysProof.OS_massGap_implies_Wightman_massGap",
  "PhysProof.Pregeometry.kleitman_rothschild_statement",
  "PhysProof.Pregeometry.malament_theorem",
  "PhysProof.ProjectionValuedMeasure.cauchySeq_stepApprox_fixed",
  "PhysProof.ProjectionValuedMeasure.lintegral_simpleFun_scalarPVMMeasure",
  "PhysProof.QuantumDarwinism.born_rule_equal_coefficients",
  "PhysProof.QuantumDarwinism.casBroadcast_holevo",
  "PhysProof.QuantumDarwinism.envariance_equal_coefficients",
  "PhysProof.QuantumDarwinism.generic_quantum_darwinism",
  "PhysProof.QuantumDarwinism.no_broadcast_superposition",
  "PhysProof.QuantumDarwinism.synergy_I_univ",
  "PhysProof.SpecialUnitaryGroup.connected",
  "PhysProof.SpecialUnitaryGroup.liealgebra_dim",
  "PhysProof.SpecialUnitaryGroup.simply_connected",
  "PhysProof.SpectralCorrelationDecay.norm_sub_vacuum_le",
  "PhysProof.SpectralCorrelationDecay.norm_sub_vacuum_pow_nat_le",
  "PhysProof.UnboundedOperator.AnalyticOrbit.expOrbit_term_deriv_norm_le",
  "PhysProof.UnboundedOperator.essRange_gapSymbol",
  "PhysProof.UnitaryBundleLift.NormedTransportAtlas.PathChain.eval_rmul",
  "PhysProof.UnitaryBundleLift.norm_dysonSecondRev_le",
  "PhysProof.UnitaryBundleLift.norm_dysonSecond_le",
  "PhysProof.UnitaryBundleLift.norm_transport_sub_one_le'",
  "PhysProof.UnitaryBundleLift.prodErr_le_of_le",
  "PhysProof.UnitaryBundleLift.prodErr_le_of_le'",
  "PhysProof.UnitaryBundleLift.squareBound_le",
  "PhysProof.UnitaryBundleLift.transport_const_eq_exp",
  "PhysProof.WilsonBlockResampling.integrable_balanceIntegrand",
  "PhysProof.WilsonCovarianceComparison.abs_covarianceIntegrand_le",
  "PhysProof.WilsonStrongCouplingDecay.four_prefactor_le",
  "PhysProof.WilsonStrongCouplingDecayGeneral.small_coupling_half_of_le_threshold",
  "PhysProof.WilsonStrongCouplingDecayGeneral.small_coupling_of_lt_threshold",
  "PhysProof.antiSelfDual_is_yangMills",
  "PhysProof.atoms_form_crystals",
  "PhysProof.bargmann_hall_wightman_extension_axiom",
  "PhysProof.bianchi_identity",
  "PhysProof.bisectNth_converges_to_ith_of_sturm_enum",
  "PhysProof.born_rule_preserved",
  "PhysProof.card_filter_lt_mu_eq",
  "PhysProof.concentrationBadSetN_measure_bound",
  "PhysProof.connectedCorrelation_excited_subspace",
  "PhysProof.continuous_iInf_sphere_of_jointly_continuous",
  "PhysProof.continuous_iSup_sphere_of_jointly_continuous",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_K_empty",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_affine",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_affine_subcase",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_k0",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_n1",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_zero",
  "PhysProof.coordSubalgebra_separatesPoints_of_pos",
  "PhysProof.cpt_preserves_mass_gap",
  "PhysProof.cpt_preserves_mass_gap_of_conjPVM_fixed",
  "PhysProof.cpt_preserves_mass_gap_of_pvm_commutes",
  "PhysProof.cpt_translation_inner_product",
  "PhysProof.encodeBitmap_byte0_div4_pos",
  "PhysProof.exists_yarotsky_precision",
  "PhysProof.finite_lattice_gap_decidable",
  "PhysProof.first_variation_by_parts",
  "PhysProof.first_variation_formula",
  "PhysProof.fourthHaarMoment_ne_zero",
  "PhysProof.fourthHaarMoment_pos",
  "PhysProof.gaussian_quadForm_integral_le",
  "PhysProof.givensRotation_det",
  "PhysProof.gribov_hypothesis_is_necessary",
  "PhysProof.haarKurtosis_ne_gaussian",
  "PhysProof.hamilton_eulerLagrange_equiv",
  "PhysProof.hermitian_middle_eigenvalues_sum_continuous",
  "PhysProof.highest_weight_classification",
  "PhysProof.hille_yosida_reverse",
  "PhysProof.hydrogen_hamiltonian_selfadjoint",
  "PhysProof.hydrogen_hamiltonian_selfadjoint_unconditional",
  "PhysProof.jost_point_total_reflection_axiom",
  "PhysProof.kernel_eval_ae_zero",
  "PhysProof.lattice_massGap_pos",
  "PhysProof.logSobolev_implies_spectral_gap",
  "PhysProof.mathlib_debt_spectralMeasure_vanishes_off_spectrum",
  "PhysProof.maxwellBianchi",
  "PhysProof.multivariate_UAT_relu_mlp_certified",
  "PhysProof.multivariate_continuous_to_shallow_relu_uat_axiom",
  "PhysProof.neural_certified_gap_detection",
  "PhysProof.neural_extends_bf_gap_detection_unconditional",
  "PhysProof.os_reconstruction_with_mass_gap",
  "PhysProof.polyEvalBound_pointwise",
  "PhysProof.relu_squaring_of_yarotsky_k0",
  "PhysProof.relu_squaring_of_yarotsky_k1",
  "PhysProof.rotation_symmetry_implies_angular_momentum_conservation",
  "PhysProof.scanBody_wideTape_extract",
  "PhysProof.selfDual_is_yangMills",
  "PhysProof.spectral_gap_hierarchy_unconditional",
  "PhysProof.spectral_gap_implies_exponential_decay",
  "PhysProof.ssh_has_band_gap",
  "PhysProof.stones_theorem_bijection_nontrivial_axiom",
  "PhysProof.superk_epi0_excludes_minimalSU5_region",
  "PhysProof.superk_nuK_excludes_minimalSU5_region",
  "PhysProof.transferMatrix_eigenvalue_gap",
  "PhysProof.transferMatrix_largestEigenvalue_pos",
  "PhysProof.transferMatrix_secondEigenvalue_pos",
  "PhysProof.truncation_eigenvalue_upper_bound",
  "PhysProof.uniformPLApprox_at_last_inner_knot",
  "PhysProof.uniformPLApprox_eq_active_sum_on_subinterval",
  "PhysProof.universal_approximation_certified",
  "PhysProof.universal_approximation_certified_unconditional",
  "PhysProof.universal_approximation_certified_unconditional.universal_approximation_certified_unconditional_general",
  "PhysProof.wilsonAction_continuum_limit",
  "TopologicalGroup.isCartanSubalgebra_complexifiedTorusSubalgebra",
  "TrianglePattern.triangleFamily_sameRole_commonRole_heq",
  "_private.PhysProof.Algebra.LieGroup.MatrixLieGroup.0.PhysProof.SpecialUnitaryGroup.su_n_simply_connected_axiom",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.givens_mul_preserves_col0",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.psu_simple_axiom",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.so3_conjugate_to_givens12",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.so3_pi_from_half_turn",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.so_connected",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.son_simple_axiom",
  "_private.PhysProof.Algebra.LieGroup.SpecialOrthogonalGroup.0.PhysProof.SpecialOrthogonalGroup.surj_of_trace_neg1_case11",
  "_private.PhysProof.Algebra.LieGroup.SpecialOrthogonalGroup.0.PhysProof.SpecialOrthogonalGroup.surj_of_trace_neg1_case22",
  "_private.PhysProof.Analysis.Measure.MinlosConcentration.0.PhysProof.joint_kernel_bound_finite",
  "_private.PhysProof.Analysis.Measure.MinlosConcentration.0.PhysProof.tail_bound_uniform",
  "_private.PhysProof.Analysis.Measure.MinlosSupport.0.PhysProof.cexp_neg_sq_integrable_prob'",
  "_private.PhysProof.Analysis.Measure.MinlosSupport.0.PhysProof.exp_neg_sq_integrable_prob'",
  "_private.PhysProof.Analysis.Measure.MinlosSupport.0.PhysProof.mul_exp_neg_le_one'",
  "_private.PhysProof.Analysis.PerronFrobenius.0.PhysProof.Analysis.eigenvalue_le_norm",
  "_private.PhysProof.Analysis.PerronFrobenius.0.PhysProof.Analysis.norm_sub_smul_sq_le",
  "_private.PhysProof.Analysis.SpectralGap.CorrelationDecay.0.PhysProof.eq_zero_of_le_mul_exp_neg_div",
  "_private.PhysProof.Foundations.ItFromBit.GapCorrectnessStructure.0.PhysProof.scanBody_prefix_step",
  "_private.PhysProof.Physics.Classical.Hamiltonian.0.PhysProof.exists_subgradient",
  "_private.PhysProof.Physics.Classical.Hamiltonian.0.PhysProof.legendreTransform_bddAbove",
  "_private.PhysProof.Physics.CondensedMatter.BandGap.0.PhysProof.ssh1_eigenvalue_ge_t",
  "_private.PhysProof.Physics.CondensedMatter.BandGap.0.PhysProof.ssh1_eigenvalue_not_in_Ioo",
  "_private.PhysProof.Physics.CondensedMatter.BandGap.0.PhysProof.ssh_entry_01",
  "_private.PhysProof.Physics.CondensedMatter.BandGap.0.PhysProof.ssh_entry_12",
  "_private.PhysProof.Physics.QFT.Axioms.PoincareGroup.0.PhysProof.orthochronous_mul",
  "_private.PhysProof.Targets.MassGapFromLattice.0.PhysProof.transferMatrix_contraction_axiom",
  "_private.PhysProof.Targets.SpectralGapUndecidability.0.PhysProof.finite_lattice_gap_decidable_axiom",
  "_private.PhysProof.ThirdParty.DeepMind.GaugePiThree.NullhomotopicSubgroup.0.Papers.arxiv_2502_16151.exists_smooth_nullhomotopy_of_collar",
  "_private.PhysProof.ThirdParty.DeepMind.PaperLib.Analysis.UnboundedOperator.SelfAdjointExtensions.0.LinearPMap.cayleyGraph_singleValued",
  "_private.PhysProof.ThirdParty.DeepMind.PaperLib.Geometry.Lorentzian.LocalConeChart.0.Lorentzian.flatCone_perturbation_bounds",
  "_private.PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumEntropy.SandwichedRenyi.0.Matrix.beigi_right_bound",
  "fourthHaarMoment_pos"
]

private def checkNolintAndUnderscoreHypsConfined : MetaM Unit := do
  let env ← getEnv
  let mut nolints : Array (String × Array String) := #[]
  let mut cands : Array (Name × TheoremVal) := #[]
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if modName.getRoot == `PhysProof then
      let mdata := env.header.moduleData[idx]!
      for ci in mdata.constants do
        let n := ci.name
        if let some arr := Batteries.Tactic.Lint.nolintAttr.getParam? env n then
          if !arr.isEmpty then
            nolints := nolints.push (n.toString, (arr.map Name.toString).qsort (· < ·))
        if let .thmInfo val := ci then
          if hasCandidateUnderscoreOrAnon val.type then
            cands := cands.push (n, val)
  for (n, ci) in env.constants.map₂ do
    if let some arr := Batteries.Tactic.Lint.nolintAttr.getParam? env n then
      if !arr.isEmpty then
        nolints := nolints.push (n.toString, (arr.map Name.toString).qsort (· < ·))
    if let .thmInfo val := ci then
      if hasCandidateUnderscoreOrAnon val.type then
        cands := cands.push (n, val)
  let mut forbiddenNolints : Array String := #[]
  for (ns, ls) in nolints do
    if ls.contains "unusedPhysicsHyp" || ls.contains "universeBumpWitness" ||
        ls.contains "tierZeroHygiene" || ls.contains "unusedPhysicsDataBinder" ||
        ls.contains "partialDomainJunk" then
      forbiddenNolints := forbiddenNolints.push s!"{ns} -> {ls}"
  unless forbiddenNolints.isEmpty do
    throwError "assert_nolint_and_underscore_hyps_confined failed: forbidden @[nolint] on \
      unusedPhysicsHyp/universeBumpWitness/tierZeroHygiene: {forbiddenNolints.toList}"
  let sortedNolints := nolints.qsort (fun a b => a.1 < b.1)
  let sortedPinnedNolints :=
    (pinnedNolintDecls.map fun (ns, ls) => (ns, ls.qsort (· < ·))).qsort (fun a b => a.1 < b.1)
  unless sortedNolints == sortedPinnedNolints do
    let unpinnedNolints := sortedNolints.filter (fun p => !sortedPinnedNolints.contains p)
    let staleNolints := sortedPinnedNolints.filter (fun p => !sortedNolints.contains p)
    throwError "assert_nolint_and_underscore_hyps_confined failed: @[nolint] mismatch \
      (found {sortedNolints.size}, pinned {sortedPinnedNolints.size}) — \
      unpinned: {unpinnedNolints.toList}; stale: {staleNolints.toList}"
  let mut underscoreFound : Array String := #[]
  let mut anonUnusedFound : Array String := #[]
  for (n, val) in cands do
    if ← Batteries.Tactic.Lint.isAutoDecl n then continue
    if val.value.hasSorry then continue
    let k := val.type.getNumHeadForalls
    let tyBinders := headForallBinders val.type k
    let (hasU, hasA) ← forallBoundedTelescope val.type (some k) fun xs _ => do
      let mut uFound := false
      let mut aFound := false
      for i in [:xs.size] do
        let (bn, bi) := tyBinders[i]!
        if bi.isExplicit then
          let d ← xs[i]!.fvarId!.getDecl
          let clean := bn.eraseMacroScopes
          if !bn.hasMacroScopes && !clean.isAnonymous && clean.toString.startsWith "_" then
            if ← isProp d.type then uFound := true
          else if isStaticAnonBinder bn then
            if ← isProp d.type then aFound := true
      return (uFound, aFound)
    if hasU then underscoreFound := underscoreFound.push n.toString
    if hasA then
      let isUnusedA ← lambdaBoundedTelescopePastLets val.value k #[] fun xs body => do
        let concl ← instantiateForall val.type xs
        let dead := hasDeadBinding body
        let essBody := if dead then collectEssentialFVars body else {}
        for i in [:xs.size] do
          let (bn, bi) := tyBinders[i]!
          if bi.isExplicit && isStaticAnonBinder bn then
            let x := xs[i]!
            let d ← x.fvarId!.getDecl
            if ← isProp d.type then
              let usedInBody :=
                (if dead then essBody.contains x.fvarId! else body.containsFVar x.fvarId!) ||
                usedEssentially concl x.fvarId!
              let mut usedInLater := false
              for j in [i + 1 : xs.size] do
                let ld ← xs[j]!.fvarId!.getDecl
                if usedEssentially ld.type x.fvarId! then usedInLater := true
              if !usedInBody && !usedInLater then
                return true
        return false
      if isUnusedA then anonUnusedFound := anonUnusedFound.push n.toString
  let sortedUnder := underscoreFound.qsort (· < ·)
  let sortedPinnedUnder := pinnedUnderscorePropHypDecls.qsort (· < ·)
  unless sortedUnder == sortedPinnedUnder do
    let unpinnedUnder := sortedUnder.filter (fun s => !sortedPinnedUnder.contains s)
    let staleUnder := sortedPinnedUnder.filter (fun s => !sortedUnder.contains s)
    throwError "assert_nolint_and_underscore_hyps_confined failed: `_`-prefixed explicit Prop \
      hypothesis mismatch (found {sortedUnder.size}, pinned {sortedPinnedUnder.size}) — \
      unpinned: {unpinnedUnder.toList}; stale: {staleUnder.toList}"
  let sortedAnon := anonUnusedFound.qsort (· < ·)
  let sortedPinnedAnon := pinnedUnusedAnonPropHypDecls.qsort (· < ·)
  unless sortedAnon == sortedPinnedAnon do
    let unpinnedAnon := sortedAnon.filter (fun s => !sortedPinnedAnon.contains s)
    let staleAnon := sortedPinnedAnon.filter (fun s => !sortedAnon.contains s)
    throwError "assert_nolint_and_underscore_hyps_confined failed: unused static anonymous \
      `(_ : P)` hypothesis mismatch (found {sortedAnon.size}, pinned {sortedPinnedAnon.size}) — \
      unpinned: {unpinnedAnon.toList}; stale: {staleAnon.toList}"

elab "assert_nolint_and_underscore_hyps_confined" : command =>
  Elab.Command.liftTermElabM checkNolintAndUnderscoreHypsConfined

private def isPhantomUnitType (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf `PhysProof.PhysQty ||
    fn.isConstOf `PhysProof.Coord ||
    fn.isConstOf `PhysProof.Quantity

private def exprUsesPhantomDimIndex (e : Expr) (fv : FVarId) : Bool :=
  runST fun σ => do
    let hit ← ST.mkRef (σ := σ) false
    e.forEach fun cur => do
      if ← hit.get then return
      if isPhantomUnitType cur && cur.getAppArgs.any (·.containsFVar fv) then
        hit.set true
    hit.get

public def findUnusedExplicitDataBinders (ty : Expr) (val? : Option Expr) :
    MetaM (Array Name) := do
  if let some val := val? then
    if val.hasSorry then return #[]
  let k := ty.getNumHeadForalls
  let tyBinders := headForallBinders ty k
  let runCheck := fun (xs : Array Expr) (body? : Option Expr) (concl : Expr) => do
    let n := xs.size
    let dead := match body? with | some b => hasDeadBinding b | none => false
    let essBody := match body? with
      | some b => if dead then collectEssentialFVars b else {}
      | none => {}
    let mut live : Array Bool := Array.replicate n false
    let mut decls : Array LocalDecl := #[]
    for i in [:n] do
      decls := decls.push (← xs[i]!.fvarId!.getDecl)
    for i in [:n] do
      let fv := xs[i]!.fvarId!
      let inBody := match body? with
        | some b => if dead then essBody.contains fv else b.containsFVar fv
        | none => false
      if inBody || usedEssentially concl fv then
        live := live.set! i true
    for rev in [:n] do
      let j := n - 1 - rev
      if live[j]! then
        let tyJ := decls[j]!.type
        for i in [:j] do
          if !live[i]! && usedEssentially tyJ xs[i]!.fvarId! then
            live := live.set! i true
    let mut unused : Array Name := #[]
    for i in [:n] do
      if live[i]! then continue
      let (bn, bi) := tyBinders[i]!
      let cleanName := bn.eraseMacroScopes
      if !bi.isExplicit || bn.hasMacroScopes || cleanName.isAnonymous ||
          cleanName.toString.startsWith "_" then
        continue
      let d := decls[i]!
      if ← isProp d.type then continue
      let dTyWhnf ← withReducible (whnf d.type)
      let fv := xs[i]!.fvarId!
      if dTyWhnf.isSort then
        let mut hasDepInst := false
        for j in [i + 1 : n] do
          if decls[j]!.binderInfo.isInstImplicit && decls[j]!.type.containsFVar fv then
            hasDepInst := true
        if !hasDepInst then continue
      if dTyWhnf.isConstOf `PhysProof.Dimension then
        let mut isPhantomDim := exprUsesPhantomDimIndex concl fv
        if !isPhantomDim then
          if let some b := body? then
            isPhantomDim := exprUsesPhantomDimIndex b fv
        if !isPhantomDim then
          for j in [i + 1 : n] do
            if exprUsesPhantomDimIndex decls[j]!.type fv then
              isPhantomDim := true
        if isPhantomDim then continue
      unused := unused.push cleanName
    return unused
  match val? with
  | some val =>
    lambdaBoundedTelescopePastLets val k #[] fun xs0 body0 => do
      let remTy ← instantiateForall ty xs0
      forallBoundedTelescope remTy (some (k - xs0.size)) fun xsRem concl => do
        let xs := xs0 ++ xsRem
        let body := if xsRem.isEmpty then body0 else mkAppN body0 xsRem
        runCheck xs (some body) concl
  | none =>
    forallBoundedTelescope ty (some k) fun xs concl =>
      runCheck xs none concl

private def checkUnusedPhysicsDataBinder (declName : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  unless isPhysProofDecl env declName do return none
  if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
  if PhysProof.ProjectScope.isCompilerInternalAux env declName then return none
  if env.isProjectionFn declName || env.isConstructor declName || isStructure env declName then
    return none
  if ← Meta.isInstance declName then return none
  let info ← getConstInfo declName
  let unused ← match info with
    | .thmInfo val => findUnusedExplicitDataBinders val.type (some val.value)
    | .defnInfo val => findUnusedExplicitDataBinders val.type (some val.value)
    | .axiomInfo val => findUnusedExplicitDataBinders val.type none
    | _ => pure #[]
  if unused.isEmpty then return none
  let names := unused.map (fun n => m!"`{n}`") |>.toList
  return some m!"explicit non-Prop data/type binder(s) never used in body or conclusion: \
    {MessageData.joinSep names ", "}"

/-- Linter that flags explicit non-`Prop` data or type parameters never used in
a declaration's body or conclusion (via backward binder liveness), while
exempting pure `Type u` universe carriers (no dependent instance binders) and
phantom `Dimension` unit indices of `PhysQty`/`Coord`/`Quantity`. -/
@[env_linter] public def unusedPhysicsDataBinder : Batteries.Tactic.Lint.Linter where
  test := checkUnusedPhysicsDataBinder
  noErrorsFound := "No unused explicit data/type binders found in PhysProof."
  errorsFound := "UNUSED EXPLICIT DATA/TYPE BINDERS FOUND. Bind physical objects \
    genuinely into the specification or remove the vacuous parameter."

run_elab withoutModifyingEnv do
  let unusedData ← withLocalDeclD `x (mkConst ``Nat) fun x =>
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      mkLambdaFVars #[x, n] (← mkEqRefl n)
  let flaggedData ← findUnusedExplicitDataBinders (← inferType unusedData) (some unusedData)
  unless flaggedData == #[`x] do
    throwError s!"unusedPhysicsDataBinder missed unused data binder: {flaggedData}"
  let pureUniv ← withLocalDeclD `α (mkSort 1) fun α =>
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      mkLambdaFVars #[α, n] n
  let flaggedUniv ← findUnusedExplicitDataBinders (← inferType pureUniv) (some pureUniv)
  unless flaggedUniv.isEmpty do
    throwError s!"unusedPhysicsDataBinder falsely flagged pure universe carrier: {flaggedUniv}"
  let unusedGrpTy ← withLocalDeclD `G (mkSort 1) fun G =>
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``Nonempty [1]) G) fun inst =>
      withLocalDeclD `n (mkConst ``Nat) fun n => do
        mkForallFVars #[G, inst, n] (← mkEq n n)
  let flaggedGrp ← findUnusedExplicitDataBinders unusedGrpTy none
  unless flaggedGrp == #[`G] do
    throwError s!"unusedPhysicsDataBinder missed ignored type with instance: {flaggedGrp}"

set_option genInjectivity false in
set_option genSizeOfSpec false in
private inductive GuardFact where
  | lt (a b : Expr)
  | le (a b : Expr)
  | ne (a b : Expr)
  | eq (a b : Expr)

private def isTypeIn (names : List Name) (ty : Expr) : Bool :=
  match ty.consumeMData.getAppFn with
  | .const n _ => ty.consumeMData.getAppNumArgs == 0 && names.contains n
  | _ => false

private def isNonnegType : Expr → Bool := isTypeIn [``Nat, `NNReal, `NNRat]

private def isOrderedNumType : Expr → Bool :=
  isTypeIn [``Nat, ``Int, ``Rat, `Real, `NNReal, `NNRat]

private def isFloorDivType : Expr → Bool := isTypeIn [``Nat, ``Int]

private def natLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.consumeMData.rawNatLit?
  else if e.isAppOfArity ``Zero.zero 2 then some 0
  else if e.isAppOfArity ``One.one 2 then some 1
  else none

private def isNumCast (e : Expr) : Bool :=
  e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``Int.cast 3 || e.isAppOfArity `Rat.cast 3 ||
    e.isAppOfArity `Complex.ofReal 1 || e.isAppOfArity `NNReal.toReal 1

private partial def numeralSign? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if let some n := natLit? e then some n
  else if e.isAppOfArity ``OfScientific.ofScientific 5 then natLit? e.getAppArgs[2]!
  else if isNumCast e then numeralSign? e.appArg!
  else none

private def isZeroLit (e : Expr) : Bool := numeralSign? e == some 0

private partial def collectGuardFacts (h : Expr) : Array GuardFact :=
  let h := h.cleanupAnnotations
  let args := h.getAppArgs
  let ne := fun (ty a b : Expr) =>
    if isNonnegType ty then
      if isZeroLit b then #[.ne a b, .lt b a]
      else if isZeroLit a then #[.ne a b, .lt a b]
      else #[.ne a b]
    else #[.ne a b]
  if h.isAppOfArity ``And 2 then collectGuardFacts args[0]! ++ collectGuardFacts args[1]!
  else if h.isAppOfArity ``LT.lt 4 then #[.lt args[2]! args[3]!]
  else if h.isAppOfArity ``GT.gt 4 then #[.lt args[3]! args[2]!]
  else if h.isAppOfArity ``LE.le 4 then #[.le args[2]! args[3]!]
  else if h.isAppOfArity ``GE.ge 4 then #[.le args[3]! args[2]!]
  else if h.isAppOfArity ``Ne 3 then ne args[0]! args[1]! args[2]!
  else if h.isAppOfArity ``Eq 3 then #[.eq args[1]! args[2]!]
  else if h.isAppOfArity `NeZero 3 then ne args[0]! args[2]! (mkRawNatLit 0)
  else if h.isAppOfArity `Fact 1 then collectGuardFacts args[0]!
  else if h.isAppOfArity ``Not 1 then
    let p := args[0]!.cleanupAnnotations
    let ty := p.getAppArgs[0]?.getD p
    if p.isAppOfArity ``Eq 3 then ne ty p.getAppArgs[1]! p.getAppArgs[2]!
    else if isOrderedNumType ty then
      match collectGuardFacts p with
      | #[.lt a b] => #[.le b a]
      | #[.le a b] => #[.lt b a]
      | _ => #[]
    else #[]
  else if h.isAppOfArity ``Membership.mem 5 then
    let s := args[3]!.consumeMData
    let x := args[4]!
    let b := s.getAppArgs
    match s.getAppFn.constName?, b.size with
    | some `Set.Ioi, 3 => #[.lt b[2]! x]
    | some `Set.Ici, 3 => #[.le b[2]! x]
    | some `Set.Iio, 3 => #[.lt x b[2]!]
    | some `Set.Iic, 3 => #[.le x b[2]!]
    | some `Set.Ioo, 4 => #[.lt b[2]! x, .lt x b[3]!]
    | some `Set.Ioc, 4 => #[.lt b[2]! x, .le x b[3]!]
    | some `Set.Ico, 4 => #[.le b[2]! x, .lt x b[3]!]
    | some `Set.Icc, 4 => #[.le b[2]! x, .le x b[3]!]
    | _, _ => #[]
  else #[]

private def sameExpr (a b : Expr) : Bool := a.consumeMData == b.consumeMData

private partial def isKnownNonneg (facts : Array GuardFact) (e : Expr) (fuel : Nat := 2) : Bool :=
  let e := e.consumeMData
  let args := e.getAppArgs
  let rec' := fun x => isKnownNonneg facts x fuel
  if (numeralSign? e).isSome then true
  else if e.isConstOf `Real.pi || e.isAppOfArity `Real.exp 1 || e.isAppOfArity `Real.sqrt 1 ||
      e.isAppOfArity `Real.cosh 1 || e.isAppOfArity `abs 4 || e.isAppOfArity `Norm.norm 3 ||
      e.isAppOfArity `NNReal.toReal 1 || e.isAppOfArity `ENNReal.toReal 1 ||
      e.isAppOfArity ``Nat.cast 3 then true
  else if isNumCast e then rec' e.appArg!
  else if (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HDiv.hDiv 6 ||
      e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HPow.hPow 6) && isNonnegType args[0]! then true
  else if e.isAppOfArity ``HPow.hPow 6 &&
      ((isOrderedNumType args[0]! && (natLit? args[5]!).any (· % 2 == 0)) ||
        (isOrderedNumType args[1]! && rec' args[4]!)) then true
  else if e.isAppOfArity ``HMul.hMul 6 && isOrderedNumType args[0]! && sameExpr args[4]! args[5]! then true
  else if (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HDiv.hDiv 6) &&
      rec' args[4]! && rec' args[5]! then true
  else if e.isAppOfArity ``Inv.inv 3 && rec' args[2]! then true
  else
    let isDiff := e.isAppOfArity ``HSub.hSub 6
    facts.any fun
      | .lt a b | .le a b =>
        (isDiff && sameExpr a args[5]! && sameExpr b args[4]!) ||
          (sameExpr b e && (isZeroLit a || (fuel > 0 && isKnownNonneg facts a (fuel - 1))))
      | .eq a b =>
        fuel > 0 && ((sameExpr a e && isKnownNonneg facts b (fuel - 1)) ||
          (sameExpr b e && isKnownNonneg facts a (fuel - 1)))
      | .ne .. => false

private partial def isKnownPos (facts : Array GuardFact) (e : Expr) (fuel : Nat := 2) : Bool :=
  let e := e.consumeMData
  let args := e.getAppArgs
  let rec' := fun x => isKnownPos facts x fuel
  if let some n := numeralSign? e then n > 0
  else if e.isConstOf `Real.pi || e.isAppOfArity `Real.exp 1 || e.isAppOfArity `Real.cosh 1 ||
      e.isAppOfArity `Nat.factorial 1 || e.isAppOfArity ``Nat.succ 1 then true
  else if isNumCast e && rec' e.appArg! then true
  else if e.isAppOfArity ``HPow.hPow 6 && isOrderedNumType args[1]! && rec' args[4]! then true
  else if e.isAppOfArity ``HMul.hMul 6 && rec' args[4]! && rec' args[5]! then true
  else if e.isAppOfArity ``HDiv.hDiv 6 && !isFloorDivType args[0]! && rec' args[4]! && rec' args[5]! then true
  else if e.isAppOfArity ``Inv.inv 3 && rec' args[2]! then true
  else if e.isAppOfArity ``HAdd.hAdd 6 &&
      ((rec' args[4]! && (isNonnegType args[0]! || isKnownNonneg facts args[5]! fuel)) ||
        (rec' args[5]! && (isNonnegType args[0]! || isKnownNonneg facts args[4]! fuel))) then true
  else
    let isDiff := e.isAppOfArity ``HSub.hSub 6
    facts.any fun
      | .lt a b =>
        (isDiff && sameExpr a args[5]! && sameExpr b args[4]!) ||
          (sameExpr b e && (isZeroLit a || (fuel > 0 && isKnownNonneg facts a (fuel - 1))))
      | .le a b => sameExpr b e && fuel > 0 && isKnownPos facts a (fuel - 1)
      | .eq a b =>
        fuel > 0 && ((sameExpr a e && isKnownPos facts b (fuel - 1)) ||
          (sameExpr b e && isKnownPos facts a (fuel - 1)))
      | .ne .. => false

private partial def isKnownNonzero (charZero : Bool) (facts : Array GuardFact) (e : Expr) (fuel : Nat := 2) : Bool :=
  let e := e.consumeMData
  let args := e.getAppArgs
  let rec' := fun x => isKnownNonzero charZero facts x fuel
  if natLit? e == some 1 || (charZero && (isKnownPos facts e fuel || e.isConstOf `Complex.I)) then true
  else if e.isAppOfArity ``Neg.neg 3 && rec' args[2]! then true
  else if e.isAppOfArity ``Inv.inv 3 && rec' args[2]! then true
  else if charZero && isNumCast e && rec' e.appArg! then true
  else if e.isAppOfArity ``HMul.hMul 6 && rec' args[4]! && rec' args[5]! then true
  else if e.isAppOfArity ``HDiv.hDiv 6 && !isFloorDivType args[0]! && rec' args[4]! && rec' args[5]! then true
  else if e.isAppOfArity ``HPow.hPow 6 && rec' args[4]! &&
      (!(isTypeIn [`Real] args[0]! && isTypeIn [`Real] args[1]!) || (natLit? args[5]!).isSome) then true
  else
    let isDiff := e.isAppOfArity ``HSub.hSub 6 && !isNonnegType args[0]!
    let differ := fun a b => isDiff &&
      ((sameExpr a args[4]! && sameExpr b args[5]!) || (sameExpr a args[5]! && sameExpr b args[4]!))
    facts.any fun
      | .ne a b | .lt a b => differ a b || (sameExpr a e && isZeroLit b) || (sameExpr b e && isZeroLit a)
      | .eq a b =>
        fuel > 0 && ((sameExpr a e && isKnownNonzero charZero facts b (fuel - 1)) ||
          (sameExpr b e && isKnownNonzero charZero facts a (fuel - 1)))
      | .le .. => false

private def isNatSubGuarded (facts : Array GuardFact) (a b : Expr) : Bool :=
  let a := a.consumeMData
  let b := b.consumeMData
  let isSumWith := fun (s x : Expr) => s.consumeMData.isAppOfArity ``HAdd.hAdd 6 &&
    (sameExpr s.consumeMData.getAppArgs[4]! x || sameExpr s.consumeMData.getAppArgs[5]! x)
  let atLeast := fun (s : Expr) (k : Nat) =>
    (natLit? s).any (k ≤ ·) ||
      (s.isAppOfArity ``HAdd.hAdd 6 &&
        ((natLit? s.getAppArgs[4]!).any (k ≤ ·) || (natLit? s.getAppArgs[5]!).any (k ≤ ·)))
  sameExpr a b || isZeroLit b || isSumWith a b ||
    (a.isAppOfArity ``Nat.succ 1 && sameExpr a.appArg! b) ||
    (natLit? b).any (fun k => atLeast a k || (k == 1 && isKnownPos facts a)) ||
    facts.any fun
      | .le x y => sameExpr y a && (sameExpr x b || (natLit? b).any (atLeast x))
      | .lt x y => sameExpr y a && (sameExpr x b || (natLit? b).any fun k => atLeast x (k - 1))
      | .eq x y => (sameExpr x a && isSumWith y b) || (sameExpr y a && isSumWith x b)
      | .ne .. => false

private def divisionStructures : List Name :=
  [`Field, `Semifield, `DivisionRing, `DivisionSemiring, `GroupWithZero, `CommGroupWithZero, `RCLike,
   `NormedField, `NormedDivisionRing, `NontriviallyNormedField, `DenselyNormedField]

private def hasJunkDivision? (ty inst : Expr) : Option Bool :=
  if isOrderedNumType ty || isTypeIn [`Complex] ty then some true
  else
    let used := inst.getUsedConstants.map Name.getPrefix
    if used.contains `RCLike then some true
    else if used.any divisionStructures.contains then some false
    else none

private def guardFactsOf (xs : Array Expr) : MetaM (Array GuardFact) := do
  let mut facts := #[]
  for x in xs do
    let ty ← inferType x
    if ← isProp ty then
      facts := facts ++ collectGuardFacts ty
  return facts

private partial def scanSpecPartialJunk (facts : Array GuardFact) (e : Expr) (acc : Array String) :
    MetaM (Array String) := do
  let e := e.consumeMData
  match e with
  | .const n _ =>
    return if n == `Real.log then acc.push "Real.log" else if n == `Real.sqrt then acc.push "Real.sqrt" else acc
  | .forallE bn ty body bi | .lam bn ty body bi =>
    withLocalDecl bn bi ty fun fvar => do
      let acc ← scanSpecPartialJunk facts ty acc
      scanSpecPartialJunk (facts ++ (← guardFactsOf #[fvar])) (body.instantiate1 fvar) acc
  | .letE bn ty val body nonDep =>
    withLetDecl bn ty val (nondep := nonDep) fun fvar => do
      let acc ← scanSpecPartialJunk facts ty acc
      let acc ← scanSpecPartialJunk facts val acc
      scanSpecPartialJunk (facts ++ (← guardFactsOf #[fvar])) (body.instantiate1 fvar) acc
  | .app .. =>
    let args := e.getAppArgs
    let fn := e.getAppFn.consumeMData
    if fn.isLambda then
      return ← scanSpecPartialJunk facts e.headBeta acc
    if e.isAppOfArity ``And 2 then
      let acc ← scanSpecPartialJunk (facts ++ collectGuardFacts args[1]!) args[0]! acc
      return ← scanSpecPartialJunk (facts ++ collectGuardFacts args[0]!) args[1]! acc
    if e.isAppOfArity ``Exists 2 && args[1]!.isLambda then
      return ← lambdaTelescope args[1]! fun ys body => do
        scanSpecPartialJunk (facts ++ (← guardFactsOf ys)) body acc
    let isDite := e.isAppOfArity ``dite 5
    if isDite || e.isAppOfArity ``ite 5 then
      let cond := args[1]!
      let mut acc ← scanSpecPartialJunk facts cond acc
      for (branch, fact) in [(args[3]!, cond), (args[4]!, mkApp (mkConst ``Not) cond)] do
        let facts := facts ++ collectGuardFacts fact
        acc ← if isDite && branch.isLambda then
            lambdaBoundedTelescope branch 1 fun _ b => scanSpecPartialJunk facts b acc
          else scanSpecPartialJunk facts branch acc
      return acc
    let mut acc := acc
    if e.isAppOfArity `Real.log 1 then
      if !isKnownPos facts args[0]! then acc := acc.push "Real.log"
    else if e.isAppOfArity `Real.sqrt 1 then
      if !isKnownNonneg facts args[0]! then acc := acc.push "Real.sqrt"
    else if e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``Div.div 4 then
      let instIdx := if e.isAppOfArity ``HDiv.hDiv 6 then 3 else 1
      if let some charZero := hasJunkDivision? args[0]! args[instIdx]! then
        if !isKnownNonzero charZero facts e.appArg! then acc := acc.push "div"
    else if e.isAppOfArity ``Inv.inv 3 then
      if let some charZero := hasJunkDivision? args[0]! args[1]! then
        if !isKnownNonzero charZero facts args[2]! then acc := acc.push "inv"
    else if e.isAppOfArity ``Nat.sub 2 ||
        (e.isAppOfArity ``HSub.hSub 6 && args[0]!.consumeMData.isConstOf ``Nat) then
      if !isNatSubGuarded facts e.appFn!.appArg! e.appArg! then acc := acc.push "Nat.sub"
    unless fn.isConst do
      acc ← scanSpecPartialJunk facts fn acc
    for a in args do
      acc ← scanSpecPartialJunk facts a acc
    return acc
  | .proj _ _ s => scanSpecPartialJunk facts s acc
  | _ => return acc

private partial def withOuterFactsAndConcl {α : Type} (ty : Expr) (facts : Array GuardFact)
    (k : Array GuardFact → Expr → MetaM α) : MetaM α := do
  forallTelescope ty fun xs concl => do
    let facts := facts ++ (← guardFactsOf xs)
    let conclRed ← withReducible (whnf concl)
    if conclRed.isForall then
      withOuterFactsAndConcl conclRed facts k
    else
      k facts concl

private def exprMentionsPartialOp (e : Expr) : Bool :=
  e.getUsedConstants.any fun c =>
    c == `Real.log || c == `Real.sqrt ||
    c == ``HDiv.hDiv || c == ``Div.div || c == ``Inv.inv ||
    c == ``Nat.sub || c == ``HSub.hSub

private def statementPartialJunk (ty : Expr) : MetaM (Array String) := do
  if !exprMentionsPartialOp ty then return #[]
  withOuterFactsAndConcl ty #[] fun facts concl => scanSpecPartialJunk facts concl #[]

private def constructorPartialJunk (val : InductiveVal) : MetaM (Array String) := do
  let mut acc := #[]
  for c in val.ctors do
    let ty := (← getConstInfo c).type
    if !exprMentionsPartialOp ty then continue
    acc ← forallTelescope ty fun xs res => do
      let facts ← guardFactsOf xs
      let mut acc := acc
      for x in xs.toList.drop val.numParams do
        let fieldTy ← inferType x
        if ← isProp fieldTy then
          acc ← scanSpecPartialJunk facts fieldTy acc
      scanSpecPartialJunk facts res acc
  return acc

private def partialDomainKinds (info : ConstantInfo) : MetaM (List String) := do
  let env ← getEnv
  let declName := info.name
  if ← Batteries.Tactic.Lint.isAutoDecl declName then return []
  if PhysProof.ProjectScope.isCompilerInternalAux env declName then return []
  if env.isProjectionFn declName || env.isConstructor declName then return []
  if ← Meta.isInstance declName then return []
  let hits ← match info with
    | .thmInfo val => statementPartialJunk val.type
    | .axiomInfo val => statementPartialJunk val.type
    | .inductInfo val => constructorPartialJunk val
    | .defnInfo val =>
      if !exprMentionsPartialOp val.value then pure #[]
      else
        let returnsProp ← forallTelescopeReducing val.type fun _ ty => do
          pure (← withReducible (whnf ty)).isProp
        if returnsProp then
          lambdaTelescope val.value fun xs body => do
            scanSpecPartialJunk (← guardFactsOf xs) body #[]
        else
          pure #[]
    | _ => pure #[]
  return hits.toList.eraseDups

private def checkPartialDomainJunk (declName : Name) : MetaM (Option MessageData) := do
  unless isPhysProofDecl (← getEnv) declName do return none
  let kinds ← partialDomainKinds (← getConstInfo declName)
  if kinds.isEmpty then return none
  let names := kinds.map (fun s => m!"`{s}`")
  return some m!"spec contains unguarded partial op(s): {MessageData.joinSep names ", "}"

/-- Spec-scoped linter flagging unguarded totalized partial operations
(`Real.log`, `Real.sqrt`, `/`, `⁻¹`, `Nat.sub`) in theorem and axiom conclusions,
`Prop` definitions, and the laws stored in structures and inductive propositions.
It does not look at proofs, at theorem hypotheses, or inside definitions of data.
Over `ℂ`, squares, and positive numbers raised to a complex power, do not count as positive.
A real power with a fractional exponent counts as nonzero only for a positive base, since
`(-1) ^ (1 / 2) = 0`. Division in a plain group is exact and never flagged.
`#list_partial_domain_junk` prints the findings, and `#ratchet_partial_domain_junk "file"`
requires exactly the ones listed in `file`, a path relative to the current file. -/
@[env_linter] public def partialDomainJunk : Batteries.Tactic.Lint.Linter where
  test := checkPartialDomainJunk
  noErrorsFound := "No unguarded partial operations found in PhysProof specs."
  errorsFound := "UNGUARDED PARTIAL OPS IN SPECS FOUND. Guard `Real.log`, `Real.sqrt`, `/`, \
    `⁻¹`, and `Nat.sub` in theorem conclusions, `Prop` specs and structure laws, or \
    rewrite subtraction additively."

elab "assert_partial_domain_junk" kinds:(ppSpace str)* " : " stmt:term : command =>
  Elab.Command.liftTermElabM do
    let ty ← instantiateMVars (← Elab.Term.elabTermAndSynthesize stmt (some (mkSort .zero)))
    let found := (← statementPartialJunk ty).toList.eraseDups
    let want := (kinds.map (·.getString)).toList
    unless found.length == want.length && want.all found.contains do
      throwError "partialDomainJunk found {found} but {want} was expected in{indentExpr ty}"

assert_partial_domain_junk "Nat.sub" : ∀ a b : Nat, a - b = 0
assert_partial_domain_junk "Nat.sub" : ∀ n : Nat, 1 ≤ n → n - 2 = 0
assert_partial_domain_junk "Nat.sub" : ∀ a b : Nat, a ≤ b → a - b = 0
assert_partial_domain_junk "div" : ∀ n k : Nat, n / k = 0
assert_partial_domain_junk "div" : ∀ n : Nat, 0 < n → n / (n / 2) = 0
assert_partial_domain_junk "div" : ∀ i j : Int, i / j = 0
assert_partial_domain_junk "div" : ∀ n : Nat, (fun k : Nat => n / k = 0) n
assert_partial_domain_junk : ∀ a b : Nat, b ≤ a → a - b = 0
assert_partial_domain_junk : ∀ n : Nat, 0 < n → n - 1 = 0
assert_partial_domain_junk : ∀ n : Nat, n ≠ 0 → n - 1 = 0
assert_partial_domain_junk : ∀ n : Nat, ¬ n = 0 → n - 1 = 0
assert_partial_domain_junk : ∀ n : Nat, 3 ≤ n → n - 2 = 0
assert_partial_domain_junk : ∀ n : Nat, 1 < n → n - 2 = 0
assert_partial_domain_junk : ∀ n : Nat, n + 2 - 1 = n + 1
assert_partial_domain_junk : ∀ n k : Nat, n / (k + 1) = 0
assert_partial_domain_junk : ∀ n k : Nat, n / k = 0 ∧ k ≠ 0
assert_partial_domain_junk : ∀ n k : Nat, (if 0 < k then n / k else 0) = 0
assert_partial_domain_junk "div" : ∀ n k : Nat, (if 0 < k then 0 else n / k) = 0

run_cmd withoutModifyingEnv do
  let bad := mkIdent `partialDomainJunkBadLaw
  let good := mkIdent `partialDomainJunkGoodLaw
  let ind := mkIdent `partialDomainJunkBadInductive
  Elab.Command.elabCommand (← `(command| structure $bad (a b : Nat) : Prop where law : a - b = 0))
  Elab.Command.elabCommand (← `(command| structure $good where
    (a b : Nat)
    law : a - b = 0
    le : b ≤ a))
  Elab.Command.elabCommand (← `(command| inductive $ind : Nat → Nat → Prop where | mk (a b : Nat) (h : a - b = 0) : $ind a b))
  Elab.Command.liftTermElabM do
    for (id, want) in [(bad, ["Nat.sub"]), (good, []), (ind, ["Nat.sub"])] do
      let found ← partialDomainKinds (← getConstInfo (← resolveGlobalConstNoOverload id))
      unless found == want do
        throwError "partialDomainJunk found {found} but {want} was expected in {id.getId}"

private def partialDomainFindings : MetaM (Array String × MessageData) := do
  let env ← getEnv
  let mut lines : Array String := #[]
  let mut noTP : Nat := 0
  let mut counts : Array (String × Nat) :=
    #[("Nat.sub", 0), ("div", 0), ("inv", 0), ("Real.sqrt", 0), ("Real.log", 0)]
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if modName.getRoot == `PhysProof then
      for ci in env.header.moduleData[idx]!.constants do
        let kinds ← partialDomainKinds ci
        if kinds.isEmpty then continue
        lines := lines.push s!"{ci.name}: {", ".intercalate (kinds.mergeSort (· ≤ ·))}"
        if !(`ThirdParty ∈ modName.components) then noTP := noTP + 1
        counts := counts.map fun (k, n) => (k, if kinds.contains k then n + 1 else n)
  let totals := " ".intercalate (counts.toList.map fun (k, n) => s!"{k}={n}")
  return (lines.qsort (· < ·), m!"partialDomainJunk: total={lines.size} noTP={noTP} {totals}")

elab "#list_partial_domain_junk" : command => Elab.Command.liftTermElabM do
  let (lines, totals) ← partialDomainFindings
  logInfo m!"{totals}\n{"\n".intercalate lines.toList}"

elab "#ratchet_partial_domain_junk" file:(ppSpace str) : command => Elab.Command.liftTermElabM do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "cannot resolve the folder of {← getFileName}"
  let pinned := ((← IO.FS.readFile (dir / file.getString)).splitOn "\n").filter fun l =>
    !l.trimAscii.isEmpty && !l.startsWith "#"
  let (found, totals) ← partialDomainFindings
  let pinnedSet := Std.HashSet.ofList pinned
  let foundSet := Std.HashSet.ofList found.toList
  let new := found.toList.filter (!pinnedSet.contains ·)
  let stale := pinned.filter (!foundSet.contains ·)
  unless new.isEmpty && stale.isEmpty do
    throwError "#ratchet_partial_domain_junk does not match {file.getString}.\n\
      New, to be guarded: {"\n  ".intercalate ("" :: new)}\n\
      No longer found, to be removed from the list: {"\n  ".intercalate ("" :: stale)}"
  logInfo totals

private def globalUserSimpAllCeiling : Nat := 3912
private def globalUserSimpNoTPCeiling : Nat := 1380
private def globalSimpAllCeiling : Nat := 6014
private def scopedSimpFloor : Nat := 0
private def globalMathlibInstAllCeiling : Nat := 602
private def globalMathlibInstNoTPCeiling : Nat := 368

private def checkSimpAndMathlibInstRatchet : MetaM Unit := do
  let env ← getEnv
  let mut globalSimpAll : Nat := 0
  let mut globalUserSimpAll : Nat := 0
  let mut globalUserSimpNoTP : Nat := 0
  let mut scopedSimp : Nat := 0
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if modName.getRoot == `PhysProof then
      let isTP := (`ThirdParty ∈ modName.components)
      let entries := Lean.Meta.simpExtension.ext.getModuleEntries env idx
      for e in entries do
        match e with
        | .global (.thm t) =>
          globalSimpAll := globalSimpAll + 1
          let isUser := match t.origin with
            | .decl dn _ _ =>
              !(PhysProof.ProjectScope.isCompilerInternalAux env dn) && !(dn.toString.contains "._")
            | _ => false
          if isUser then
            globalUserSimpAll := globalUserSimpAll + 1
            if !isTP then globalUserSimpNoTP := globalUserSimpNoTP + 1
        | .scoped _ (.thm _) =>
          scopedSimp := scopedSimp + 1
        | _ => pure ()
  let mut mathlibAll : Nat := 0
  let mut mathlibNoTP : Nat := 0
  let mut scopedInst : Nat := 0
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if modName.getRoot == `PhysProof then
      let isTP := (`ThirdParty ∈ modName.components)
      let entries := Lean.Meta.instanceExtension.ext.getModuleEntries env idx
      for e in entries do
        match e with
        | .scoped _ _ => scopedInst := scopedInst + 1
        | .global ie =>
          let some instName := ie.globalName? | continue
          let some ci := env.find? instName | continue
          if PhysProof.ProjectScope.isCompilerInternalAux env instName then continue
          if (env.getProjectionFnInfo? instName).isSome then continue
          let head := Id.run do
            let mut t := ci.type.consumeMData
            while t.isForall do
              t := t.bindingBody!.consumeMData
            t.getAppFn.constName?.getD Name.anonymous
          let headRoot := match env.getModuleIdxFor? head with
            | some hidx =>
              (env.header.moduleNames[hidx.toNat]?.map (fun m => m.getRoot.toString)).getD "local"
            | none => "local"
          if headRoot == "Mathlib" then
            mathlibAll := mathlibAll + 1
            if !isTP then mathlibNoTP := mathlibNoTP + 1
  if globalUserSimpAll > globalUserSimpAllCeiling ||
      globalUserSimpNoTP > globalUserSimpNoTPCeiling ||
      globalSimpAll > globalSimpAllCeiling ||
      scopedSimp < scopedSimpFloor ||
      mathlibAll > globalMathlibInstAllCeiling ||
      mathlibNoTP > globalMathlibInstNoTPCeiling then
    throwError s!"#ratchet_simp_and_mathlib_instances exceeded ceiling: \
      userSimpAll={globalUserSimpAll} (≤{globalUserSimpAllCeiling}), \
      userSimpNoTP={globalUserSimpNoTP} (≤{globalUserSimpNoTPCeiling}), \
      simpAll={globalSimpAll} (≤{globalSimpAllCeiling}), \
      mathlibInstAll={mathlibAll} (≤{globalMathlibInstAllCeiling}), \
      mathlibInstNoTP={mathlibNoTP} (≤{globalMathlibInstNoTPCeiling})"
  logInfo m!"simp_and_instances: userSimpAll={globalUserSimpAll} userSimpNoTP={globalUserSimpNoTP} simpAll={globalSimpAll} scopedSimp={scopedSimp} mathlibInstAll={mathlibAll} mathlibInstNoTP={mathlibNoTP} scopedInst={scopedInst}"

elab "#ratchet_simp_and_mathlib_instances" : command =>
  Elab.Command.liftTermElabM checkSimpAndMathlibInstRatchet

end PhysProof.Linter

end
