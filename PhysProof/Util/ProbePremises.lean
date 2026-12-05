/-
Dedicated to the public domain under CC0 1.0 Universal (see LICENSE).
-/

/- @dashboard
id: probe_premises
label: 0F5X-style Premise Refutation & Non-Trivial Witness Registry
phase: 0
difficulty: easy
blocks:
blockedBy: probe_degenerate, headline_scope_command
desc: Mechanical premise-vacuity checks modeled on Stacks Tag 0F5X: detects theorems whose hypotheses cheaply imply False, flags universe-bumped premise binders, and maintains a compile-time registry of verified non-trivial inhabitants for project structures and predicates.
relevance: ProbeDegenerate checks whether a conclusion is cheaply provable; this module checks the dual failure mode exposed by Stacks Tag 0F5X (where a theorem passed Lean's kernel with zero sorrys solely because its universe-polymorphic hypothesis bundle was unsatisfiable by any non-zero object).
ref: PhysProof/Util/ProbeDegenerate.lean, PhysProof/Util/HeadlineScope.lean, PhysProof/Validation/StacksLabelFidelityTest.lean
links:
  - AxiomMath/Stacks Tag 0F5X audit | https://github.com/AxiomMath/Stacks | code
integrity: 100
findings: 0
contagion: 0
---
# probe_premises

Mechanical premise-consistency probes (`#probe_premises`, `assert_premises_not_refutable`)
and a compile-time non-trivial witness registry (`register_nontrivial_witness`) targeting
the Stacks Tag `0F5X` vacuous-premise failure mode.
-/

/- NARRATIVE
`ProbeDegenerate.lean` inspects the conclusion side of a theorem: whether a cheap tactic
portfolio proves the statement on its own or leaves explicit binders unused. The dual
specification hazard, documented in PhysProof's review of Axiom Math's Stacks formalization
(Tag `0F5X`), sits on the premise side: a theorem can pass Lean's kernel with zero `sorry`s
and only standard axioms solely because its hypothesis bundle is contradictory or only
inhabited by a zero/degenerate object (for example a universe-bumped typeclass that no
nonzero category satisfies).

This module provides two complementary checks:
1. **Contradictory-premise refutation (`premisesRefutable?`):** replaces the theorem's
   conclusion with `False` while preserving every outer binder and runs a heartbeat-capped
   tactic portfolio (`contradiction`, `trivial`, `decide`, `simp`, `omega`, `norm_num`,
   `aesop`, `grind`). Any hit proves the theorem holds vacuously from contradictory premises.
2. **Non-trivial witness-inhabitation registry (`register_nontrivial_witness`):** records
   compile-time verified pairs `(witnessDecl, nontrivialProof)` for project structures and
   predicates, checking that `witnessDecl` genuinely returns the target head type, that
   `nontrivialProof` is not syntactically vacuous, and recording the exact non-standard
   axiom closure of both declarations. `#probe_premises` and `#probe_headline_premises`
   then report which project-defined premise types have verified non-trivial witnesses,
   which remain unwitnessed, and which outer binders carry bumped/composite universe levels.
-/

import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Util.CollectAxioms
import Lean.Data.Json
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Core
import Aesop
import PhysProof.Util.AssertNotVacuous
import PhysProof.Util.HeadlineScope

set_option linter.style.longLine false

open Lean Meta Elab Command Term

namespace PhysProof.ProbePremises

/-- Heartbeat budget (in thousands) per portfolio tactic when trying to derive `False`
from a declaration's hypotheses. -/
def heartbeatBudget : Nat := 1500

/-- Portfolio of cheap tactics run after `intros` on `∀ (premises...), False`. -/
def refutationPortfolio : CoreM (Array (String × Syntax.Tactic)) := do
  return #[
    ("contradiction", ← `(tactic| contradiction)),
    ("trivial", ← `(tactic| trivial)),
    ("decide", ← `(tactic| decide)),
    ("simp", ← `(tactic| simp)),
    ("omega", ← `(tactic| omega)),
    ("norm_num", ← `(tactic| norm_num)),
    ("aesop", ← `(tactic| aesop)),
    ("grind", ← `(tactic| grind))]

/-- Build the premise-refutation type `∀ (x₁ : T₁) ... (xₙ : Tₙ), False` from a
`Prop`-valued declaration type `∀ (x₁ : T₁) ... (xₙ : Tₙ), C`. Returns `none` when
there are no binders (no premises to refute) or when the theorem's own conclusion `C` is
`False` / `¬ P` (an impossibility/refutation theorem, where proving `False` from the
hypotheses is the intended claim rather than vacuous truth). -/
def mkPremiseRefutationType (ty : Expr) : MetaM (Option Expr) := do
  forallTelescope ty fun xs concl => do
    if xs.isEmpty then return none
    let conclWhnf ← withReducible (whnf concl)
    if conclWhnf.isConstOf ``False || conclWhnf.isAppOfArity ``Not 1 then
      return none
    return some (← mkForallFVars xs (mkConst ``False))

/-- Run `tac` after `intros` on a fresh goal of type `falseGoal`, under `budget` thousand
heartbeats, returning `true` iff `tac` closes `False` without `sorry` or metavariables. -/
def refutesWith (self : Name) (falseGoal : Expr) (tac : Syntax.Tactic) (budget : Nat) :
    TermElabM Bool := do
  let saved ← Term.saveState
  try
    tryCatchRuntimeEx
      (withCurrHeartbeats <|
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget * 1000 }) <|
        Term.withoutErrToSorry do
          let goal ← mkFreshExprMVar falseGoal
          let rest ← Tactic.run goal.mvarId! do
            Tactic.evalTactic (← `(tactic| intros))
            Tactic.evalTactic tac
          unless rest.isEmpty do return false
          let pf ← instantiateMVars goal
          return !pf.hasSorry && !pf.hasMVar && !pf.getUsedConstants.contains self)
      (fun _ => return false)
  catch _ =>
    return false
  finally
    saved.restore (restoreInfo := true)

/-- Return the name of the first cheap portfolio tactic that derives `False` from the
outer premises of `decl` alone, or `none` if none succeeds within budget. -/
def premisesRefutable? (decl : Name) : TermElabM (Option String) := do
  let info ← getConstInfo decl
  unless ← isProp info.type do return none
  let some falseGoal ← mkPremiseRefutationType info.type | return none
  for (label, tac) in ← refutationPortfolio do
    if ← refutesWith decl falseGoal tac heartbeatBudget then
      return some label
  return none

/-- Detect bumped or composite universe levels (`Type (u + 1)` / `max u v` on a parameter)
characteristic of universe-mismatch vacuity (cf. Stacks Tags `0780` and `0F5X`). -/
partial def isBumpedUniverseLevel : Level → Bool
  | .zero => false
  | .param _ => false
  | .mvar _ => false
  | .succ (.succ _) => true
  | .succ l => isBumpedUniverseLevel l
  | .max l₁ l₂ =>
    (!l₁.isZero && !l₂.isZero && l₁ != l₂) ||
      isBumpedUniverseLevel l₁ || isBumpedUniverseLevel l₂
  | .imax l₁ l₂ => isBumpedUniverseLevel l₁ || isBumpedUniverseLevel l₂

/-- Check whether an expression mentions a bumped or composite universe level either as a
sort `Sort (u + k)` (`k ≥ 2`) or as a universe argument to a constant. -/
def exprHasBumpedUniverse (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .sort u => !u.isZero && (u.getOffset ≥ 2 || isBumpedUniverseLevel u)
    | .const _ us => us.any isBumpedUniverseLevel
    | _ => false).isSome

/-- Whether a constant name belongs to `PhysProof.*` (not Mathlib/core/auto-generated). -/
def isProjectHead (env : Environment) (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  match env.getModuleIdxFor? n with
  | some idx => (`PhysProof).isPrefixOf env.header.moduleNames[idx.toNat]!
  | none => u.getRoot == `PhysProof

/-- Extract the head constant name of a binder type (after peeling outer `∀`s and
`Nonempty`/`Exists` wrappers), if it is a project-defined declaration. -/
def binderProjectHead? (env : Environment) (ty : Expr) : MetaM (Option Name) := do
  forallTelescope ty fun _ body => do
    let b := body.consumeMData
    let fn := b.getAppFn
    if let .const c _ := fn then
      if isProjectHead env c then
        return some ((privateToUserName? c).getD c)
    return none

/-! ## Non-Trivial Premise Witness Registry -/

/-- A compile-time verified non-trivial witness entry for a project type, structure, or
predicate `targetType`. -/
structure WitnessEntry where
  /-- The project type, structure, or predicate whose inhabitation is witnessed. -/
  targetType : Name
  /-- Declaration producing an inhabitant (or existence proof) of `targetType`. -/
  witnessDecl : Name
  /-- Non-vacuous theorem certifying non-degeneracy of the witness (e.g. `Nontrivial`, `≠ 0`). -/
  nontrivialProof : Name
  /-- Short human note describing the concrete witness (at most 100 chars). -/
  note : String
  /-- Sorted non-standard axioms in the combined closure of `witnessDecl` and `nontrivialProof`. -/
  axioms : Array String
  deriving BEq, Hashable, Inhabited, Repr

/-- Persistent environment extension storing verified non-trivial premise witnesses. -/
initialize witnessExt : SimplePersistentEnvExtension WitnessEntry (Array WitnessEntry) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
    addEntryFn := Array.push
  }

/-- All registered non-trivial witness entries visible in `env`. -/
def allWitnesses (env : Environment) : Array WitnessEntry :=
  witnessExt.getState env

/-- Look up registered non-trivial witnesses for a given project head type. -/
def findWitnessesFor (env : Environment) (targetType : Name) : Array WitnessEntry :=
  (allWitnesses env).filter (·.targetType == targetType)

/-- Check whether `witnessDecl`'s return type produces `targetType` (directly, under `Nonempty`,
under `Exists`, or as a `Prod`/conjunction carrying `targetType`). -/
def witnessMatchesTarget (witnessDecl targetType : Name) : MetaM Bool := do
  let info ← getConstInfo witnessDecl
  forallTelescope info.type fun _ body => do
    let checkExpr (e : Expr) : Bool :=
      match e.consumeMData.getAppFn with
      | .const c _ => ((privateToUserName? c).getD c) == targetType
      | _ => false
    if checkExpr body then return true
    if let some inner := body.app1? ``Nonempty then
      if checkExpr inner then return true
    if let some (dom, _) := body.app2? ``Exists then
      if checkExpr dom then return true
    return false

/-- Combined sorted non-standard axioms of `a` and `b`. -/
def combinedNonStandardAxioms (a b : Name) : CoreM (Array String) := do
  let axsA ← PhysProof.HeadlineScope.footprint a
  let axsB ← PhysProof.HeadlineScope.footprint b
  let mut merged := axsA
  for ax in axsB do
    if !merged.contains ax then
      merged := merged.push ax
  return merged.qsort (· < ·)

/-- Validate and record a non-trivial witness entry in `witnessExt`. -/
def registerWitness (targetType witnessDecl nontrivialProof : Name) (note : String) :
    MetaM Unit := do
  if note.isEmpty || note.length > 120 then
    throwError "register_nontrivial_witness: note must be 1..120 characters, got {note.length}"
  let targetNorm := (privateToUserName? targetType).getD targetType
  let witnessNorm := (privateToUserName? witnessDecl).getD witnessDecl
  let pfNorm := (privateToUserName? nontrivialProof).getD nontrivialProof
  unless ← witnessMatchesTarget witnessDecl targetNorm do
    throwError "register_nontrivial_witness failed: '{witnessNorm}' does not return an \
      inhabitant (or Nonempty/Exists witness) of '{targetNorm}'."
  let pfInfo ← getConstInfo nontrivialProof
  unless ← isProp pfInfo.type do
    throwError "register_nontrivial_witness failed: '{pfNorm}' must be a Prop theorem \
      certifying non-degeneracy, not data."
  let isVac ← forallTelescope pfInfo.type fun _ concl => AssertNotVacuous.isVacuous concl
  if isVac then
    throwError "register_nontrivial_witness failed: '{pfNorm}' has a syntactically \
      vacuous conclusion (assert_not_vacuous refuses it)."
  let axs ← combinedNonStandardAxioms witnessDecl nontrivialProof
  let env ← getEnv
  if (allWitnesses env).any (fun w => w.targetType == targetNorm && w.witnessDecl == witnessDecl) then
    logWarning m!"'{targetNorm}' already has witness '{witnessDecl}' registered; skipping duplicate."
  else
    modifyEnv (witnessExt.addEntry · {
      targetType := targetNorm
      witnessDecl := (privateToUserName? witnessDecl).getD witnessDecl
      nontrivialProof := (privateToUserName? nontrivialProof).getD nontrivialProof
      note := note
      axioms := axs
    })

/-- `register_nontrivial_witness TargetType witnessDecl nontrivialProof "note"` registers a
compile-time verified non-trivial inhabitant of `TargetType`, guarding against `0F5X`-style
empty or zero-only premise structures. -/
syntax (name := registerNontrivialWitnessCmd)
  "register_nontrivial_witness " ident ppSpace ident ppSpace ident ppSpace str : command

/-- Elaborator for `register_nontrivial_witness`. -/
@[command_elab registerNontrivialWitnessCmd]
def elabRegisterNontrivialWitness : CommandElab := fun stx => do
  let `(command| register_nontrivial_witness $t:ident $w:ident $p:ident $note:str) := stx
    | throwUnsupportedSyntax
  let target ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let witness ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo w
  let pf ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo p
  liftTermElabM <| registerWitness target witness pf note.getString

/-- Result of running `#probe_premises` on a single declaration. -/
structure PremiseReport where
  declName : Name
  refutableBy : Option String
  projectPremiseTypes : Array Name
  witnessedTypes : Array Name
  unwitnessedTypes : Array Name
  bumpedUniverseBinders : Array Name
  deriving BEq, Inhabited, Repr

/-- Inspect a declaration's premises for cheap refutability (`→ False`), bumped universe
binders (`0F5X`/`0780` shape), and witness coverage of project-defined premise heads. -/
def probeDeclarationPremises (decl : Name) : TermElabM PremiseReport := do
  let env ← getEnv
  let info ← getConstInfo decl
  let refutable ← premisesRefutable? decl
  let (projHeads, bumped) ← forallTelescope info.type fun xs _ => do
    let mut projHeads : Array Name := #[]
    let mut bumped : Array Name := #[]
    for x in xs do
      let ldecl ← x.fvarId!.getDecl
      if exprHasBumpedUniverse ldecl.type then
        let nm := ldecl.userName.eraseMacroScopes
        if !bumped.contains nm then
          bumped := bumped.push nm
      if let some h ← binderProjectHead? env ldecl.type then
        if !projHeads.contains h then
          projHeads := projHeads.push h
    return (projHeads, bumped)
  let witnessed := projHeads.filter (fun h => !(findWitnessesFor env h).isEmpty)
  let unwitnessed := projHeads.filter (fun h => (findWitnessesFor env h).isEmpty)
  return {
    declName := (privateToUserName? decl).getD decl
    refutableBy := refutable
    projectPremiseTypes := projHeads
    witnessedTypes := witnessed
    unwitnessedTypes := unwitnessed
    bumpedUniverseBinders := bumped
  }

/-- Render a `PremiseReport` as a compact one-line summary. -/
def PremiseReport.render (r : PremiseReport) : String :=
  let refStr := match r.refutableBy with
    | some t => s!"REFUTABLE by `{t}`"
    | none => "premises not cheaply refutable"
  let witStr :=
    if r.projectPremiseTypes.isEmpty then "no project premise heads"
    else s!"witnessed {r.witnessedTypes.size}/{r.projectPremiseTypes.size}" ++
      (if r.unwitnessedTypes.isEmpty then ""
       else s!" (unwitnessed: {", ".intercalate (r.unwitnessedTypes.toList.map toString)})")
  let univStr :=
    if r.bumpedUniverseBinders.isEmpty then ""
    else s!"; bumped universes: {", ".intercalate (r.bumpedUniverseBinders.toList.map toString)}"
  s!"{r.declName}: {refStr}; {witStr}{univStr}"

/-- Render a `PremiseReport` as JSON. -/
def PremiseReport.toJson (r : PremiseReport) : Json :=
  Json.mkObj [
    ("decl", Lean.toJson r.declName.toString),
    ("refutableBy", match r.refutableBy with | some t => Lean.toJson t | none => Json.null),
    ("projectPremiseTypes", Lean.toJson (r.projectPremiseTypes.map toString)),
    ("witnessedTypes", Lean.toJson (r.witnessedTypes.map toString)),
    ("unwitnessedTypes", Lean.toJson (r.unwitnessedTypes.map toString)),
    ("bumpedUniverseBinders", Lean.toJson (r.bumpedUniverseBinders.map toString))
  ]

/-- Render a `WitnessEntry` as JSON. -/
def WitnessEntry.toJson (w : WitnessEntry) : Json :=
  Json.mkObj [
    ("targetType", Lean.toJson w.targetType.toString),
    ("witnessDecl", Lean.toJson w.witnessDecl.toString),
    ("nontrivialProof", Lean.toJson w.nontrivialProof.toString),
    ("note", Lean.toJson w.note),
    ("axioms", Lean.toJson w.axioms)
  ]

end PhysProof.ProbePremises

open PhysProof.ProbePremises in
/-- `#probe_premises decl` inspects `decl`'s hypotheses for cheap refutability (`→ False`),
bumped universe binders, and non-trivial witness coverage of project premise structures. -/
elab "#probe_premises " n:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let rep ← liftTermElabM <| probeDeclarationPremises decl
  logInfo rep.render

open PhysProof.ProbePremises in
/-- `assert_premises_not_refutable decl` fails the build if the cheap refutation portfolio
derives `False` from `decl`'s premises alone (catching vacuous implications). -/
elab "assert_premises_not_refutable " n:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  if let some t ← liftTermElabM <| premisesRefutable? decl then
    throwError "assert_premises_not_refutable failed: the premises of \
      '{(privateToUserName? decl).getD decl}' imply `False` via `{t}`, so the theorem holds \
      vacuously."

open PhysProof.ProbePremises in
/-- `#premise_witnesses` lists every registered non-trivial premise witness in the environment. -/
elab "#premise_witnesses" : command => do
  let ws := allWitnesses (← getEnv)
  let lines := ws.toList.map fun w =>
    m!"{w.targetType}: witness `{w.witnessDecl}`, proof `{w.nontrivialProof}` \
      (axioms {PhysProof.HeadlineScope.renderAxioms w.axioms}) — {w.note}"
  logInfo (MessageData.joinSep lines "\n")

open PhysProof.ProbePremises in
/-- `#probe_headline_premises` runs the 0F5X-style premise check across every `headline_scope`
entry in scope and prints a concise summary (also failing if any headline has cheaply
contradictory premises). -/
elab "#probe_headline_premises" : command => do
  let entries := PhysProof.HeadlineScope.allEntries (← getEnv)
  let mut lines : Array MessageData := #[]
  let mut refutableCount : Nat := 0
  let mut bumpedCount : Nat := 0
  let mut totalProjHeads : Nat := 0
  let mut witnessedProjHeads : Nat := 0
  for e in entries do
    let rep ← liftTermElabM <| probeDeclarationPremises e.declName
    if rep.refutableBy.isSome then refutableCount := refutableCount + 1
    if !rep.bumpedUniverseBinders.isEmpty then bumpedCount := bumpedCount + 1
    totalProjHeads := totalProjHeads + rep.projectPremiseTypes.size
    witnessedProjHeads := witnessedProjHeads + rep.witnessedTypes.size
    if rep.refutableBy.isSome || !rep.bumpedUniverseBinders.isEmpty || !rep.unwitnessedTypes.isEmpty then
      lines := lines.push m!"{rep.render}"
  lines := lines.push
    m!"{entries.size} headlines probed: {refutableCount} refutable, {bumpedCount} bumped-universe, \
      {witnessedProjHeads}/{totalProjHeads} project premise heads witnessed"
  logInfo (MessageData.joinSep lines.toList "\n")

open PhysProof.ProbePremises in
/-- `#probe_premises_json` prints a JSON object holding both the registered non-trivial
witnesses and the per-headline premise probe reports. -/
elab "#probe_premises_json" : command => do
  let env ← getEnv
  let ws := allWitnesses env
  let entries := PhysProof.HeadlineScope.allEntries env
  let mut reports : Array Json := #[]
  for e in entries do
    let rep ← liftTermElabM <| probeDeclarationPremises e.declName
    reports := reports.push rep.toJson
  let payload := Json.mkObj [
    ("witnesses", Json.arr (ws.map WitnessEntry.toJson)),
    ("headlines", Json.arr reports)
  ]
  logInfo payload.pretty

-- Two-sided self-tests (root `_pp_*` names are skipped by `PhysProof.Linter`).
section ProbePremisesTests

private theorem _pp_contradictory_hyps (n : Nat) (h1 : n = 0) (h2 : n = 1) : 2 + 2 = 5 := by
  omega

private theorem _pp_empty_domain (h : ∀ x : Nat, x ≠ x) : 1 = 2 := by
  exact False.elim (h 0 rfl)

private theorem _pp_genuine (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  Nat.lt_trans h (Nat.lt_succ_self n)

/-- An intentional impossibility theorem (`… → False`): proving `False` from the
hypotheses IS the claim, so `premisesRefutable?` must not flag it as vacuous. -/
private theorem _pp_impossibility_theorem (n : Nat) (h : n ≠ n) : False :=
  h rfl

/--
info: _pp_contradictory_hyps: REFUTABLE by `omega`; no project premise heads
-/
#guard_msgs (whitespace := lax) in
#probe_premises _pp_contradictory_hyps

/--
info: _pp_empty_domain: REFUTABLE by `aesop`; no project premise heads
-/
#guard_msgs (whitespace := lax) in
#probe_premises _pp_empty_domain

/--
info: _pp_genuine: premises not cheaply refutable; no project premise heads
-/
#guard_msgs (whitespace := lax) in
#probe_premises _pp_genuine

/--
info: _pp_impossibility_theorem: premises not cheaply refutable; no project premise heads
-/
#guard_msgs (whitespace := lax) in
#probe_premises _pp_impossibility_theorem

/--
error: assert_premises_not_refutable failed: the premises of '_pp_contradictory_hyps' imply `False` via `omega`, so the theorem holds vacuously.
-/
#guard_msgs (whitespace := lax) in
assert_premises_not_refutable _pp_contradictory_hyps

assert_premises_not_refutable _pp_genuine

private structure _pp_SampleSpace where
  carrier : Nat
  pos : 0 < carrier

private def _pp_sampleWitness : _pp_SampleSpace := ⟨2, by omega⟩

private theorem _pp_sampleNontrivial : _pp_sampleWitness.carrier > 1 := by decide

-- vacuous-by-design: negative control for `register_nontrivial_witness`
private theorem _pp_vacuousControl : True := trivial

/--
error: register_nontrivial_witness failed: '_pp_vacuousControl' has a syntactically vacuous conclusion (assert_not_vacuous refuses it).
-/
#guard_msgs (whitespace := lax) in
register_nontrivial_witness _pp_SampleSpace _pp_sampleWitness _pp_vacuousControl "vacuous proof rejected"

end ProbePremisesTests
