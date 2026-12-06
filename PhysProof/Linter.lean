/-
Original PhysProof linters are dedicated to the public domain under CC0-1.0 (see LICENSE).
The `checkUnivs` adapter below is ported from Batteries under Apache-2.0 (see LICENSES/Apache-2.0.txt).
-/

import Mathlib.Tactic.Linter.Lint
import Lean.Util.CollectLevelParams
import Lean.Util.ForEachExpr
import PhysProof.Util.ProjectScope

/-! PhysProof Compile-Time Linters — Six custom `@[env_linter]` honesty checks (`vacuousDecl`, `sorryInDef`, `barePropField`, `checkUnivs`, `universeBumpWitness`, `unusedPhysicsHyp`). -/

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

private def isNolintedFieldProjection (declName : Name) : MetaM Bool := do
  let env ← getEnv
  if let Name.str parent _ := declName then
    if isStructure env parent then
      return !(← Batteries.Tactic.Lint.shouldBeLinted `vacuousDecl parent)
  return false

private def checkVacuousConclusion (declName : Name) : MetaM (Option MessageData) := do
  unless isPhysProofDecl (← getEnv) declName do return none
  if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
  if ← isNolintedFieldProjection declName then return none
  let env ← getEnv
  let info ← getConstInfo declName
  if ← isProp info.type then
    return ← forallTelescopeSafe info.type fun _ ty => do
      if ← isTrueExpr ty then
        return some m!"declaration has conclusion `True` — this proves nothing. \
          Use a real mathematical statement or mark as `sorry`."
      if ← hasTrueExistsBody ty then
        return some m!"existential with `True` body — witness exists trivially. \
          Strengthen the existential body to a real property."
      return none
  if let .defnInfo val := info then
    if !env.isProjectionFn declName && !env.isConstructor declName then
      let returnsProp ← forallTelescopeReducing val.type fun _ ty => do
        pure (← withReducible (whnf ty)).isProp
      if returnsProp then
        return ← lambdaTelescope val.value fun _ body => do
          if ← isTrueExpr body then
            return some m!"Prop definition has body `True` — predicate holds vacuously."
          if ← hasTrueExistsBodyAux true body then
            return some m!"Prop definition has existential `True` body — predicate holds vacuously."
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

/-- Linter that flags vacuous declarations in PhysProof.

A "vacuous" declaration is one whose conclusion has no mathematical content:
- `True` as conclusion (proves nothing)
- `∃ x, True` (trivially satisfiable)
- Structure fields of type `True` (placeholder axioms)

Use `@[nolint vacuousDecl]` to suppress for known exceptions. -/
@[env_linter] public def vacuousDecl : Batteries.Tactic.Lint.Linter where
  test := checkVacuousConclusion
  noErrorsFound := "No vacuous declarations found in PhysProof."
  errorsFound := "VACUOUS DECLARATIONS FOUND. These declarations have conclusions \
    with no mathematical content."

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
  unless isPhysProofDecl (← getEnv) declName do return none
  if ← Batteries.Tactic.Lint.isAutoDecl declName then return none
  let env ← getEnv
  let info ← getConstInfo declName
  match info with
  | .defnInfo val =>
    if exprReachesSorry env val.type || exprReachesSorry env val.value then
      return some m!"definition rests on `sorry` (in its body, or through a sorried \
        theorem or definition it uses) — this creates silent axiom contagion. \
        Downstream code inheriting this value gets an invisible sorry dependency. \
        Consider using `axiom` or `opaque` instead, or add `@[nolint sorryInDef]` if this is a known placeholder."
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

private def hasUniverseBumpTypeWitness (ty : Expr) : MetaM Bool := do
  forallTelescopeSafe ty fun _ concl => do
    if let some (dom, _) := concl.app2? ``Exists then
      let domWhnf ← whnf dom
      if let .sort v := domWhnf then
        return !v.isZero && v.getOffset ≥ 2
    return false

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

public def findUnusedExplicitPropHyps (ty val : Expr) : MetaM (Array Name) := do
  if val.hasSorry then return #[]
  lambdaBoundedTelescope val ty.getNumHeadForalls fun xs body => do
    let concl ← instantiateForall ty xs
    let mut unused : Array Name := #[]
    for i in [:xs.size] do
      let x := xs[i]!
      let decl ← x.fvarId!.getDecl
      let cleanName := decl.userName.eraseMacroScopes
      if decl.binderInfo.isExplicit && !decl.userName.hasMacroScopes && !cleanName.isAnonymous &&
          !cleanName.toString.startsWith "_" then
        if ← isProp decl.type then
          let usedInBody := body.containsFVar x.fvarId! || concl.containsFVar x.fvarId!
          let mut usedInLaterBinder := false
          for j in [i + 1 : xs.size] do
            let laterDecl ← xs[j]!.fvarId!.getDecl
            if laterDecl.type.containsFVar x.fvarId! then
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

end PhysProof.Linter
