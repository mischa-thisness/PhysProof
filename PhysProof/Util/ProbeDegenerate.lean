/-
Copyright (c) 2026 PhysProof Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- @dashboard
id: probe_degenerate
label: probe_degenerate and assert_not_degenerate commands
phase: 0
difficulty: easy
blocks:
blockedBy: assert_not_vacuous
desc: Computed statement-shape signals for one declaration. `#probe_degenerate` opens a fresh goal of the declaration's type and tries a heartbeat-capped portfolio of cheap tactics without the declaration's own proof, and lists the explicit binders that neither the conclusion, the proof, nor a used later binder mentions. `assert_not_degenerate` fails the build when the portfolio closes the statement.
relevance: assert_not_vacuous reads the conclusion's syntax only, so a statement equivalent to `∃ D, 0 < D`, or one proved from stub witnesses that `decide` or `simp` can rebuild, passes it. These commands are the semantic half of that check, and headline_scope records their output on every ledger line.
diffRationale: Pure build infrastructure. Two commands and two MetaM/TermElabM functions; no physics content, no axioms, no sorry.
ref: PhysProof/Util/AssertNotVacuous.lean, PhysProof/Util/HeadlineScope.lean
links:
  - de Moura & Ullrich, The Lean 4 Theorem Prover and Programming Language, CADE 28 (2021) | https://doi.org/10.1007/978-3-030-79876-5_37 | paper
integrity: 100
findings: 0
contagion: 0
---
# probe_degenerate

Computed signals that a statement says less than it looks: a cheap tactic closes it, or an
explicit binder is never used.
-/

import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Core
import Aesop

/-!
# `#probe_degenerate` and `assert_not_degenerate`

One-line answer: these commands say whether a cheap, heartbeat-capped tactic portfolio proves
a declaration's statement on its own, and which explicit binders the declaration never uses.

```
#probe_degenerate PhysProof.some_headline
assert_not_degenerate PhysProof.some_headline
```

## Main definitions

* `PhysProof.ProbeDegenerate.portfolio`: the tactics tried, in order.
* `PhysProof.ProbeDegenerate.cheapProof?`: the name of the first portfolio tactic that closes
  a fresh goal of the declaration's type, or `none`.
* `PhysProof.ProbeDegenerate.unusedExplicitBinders`: the explicit binders (an `_` prefix does
  not exempt one) that neither the conclusion, the proof term, nor the type of a used later
  binder mentions.
* `#probe_degenerate decl`: reports both. `assert_not_degenerate decl`: fails the build when
  `cheapProof?` returns a tactic.
* `#probe_unconditional`: runs both on every `_unconditional` project theorem in scope and lists
  the flagged ones. Its output is pinned in `PhysProof.lean`, so the computed signals cover
  every `_unconditional` theorem and not only the headline ledger.

## How the probe works

The probe states a fresh goal whose type is the declaration's type, runs `intros`, and then
tries each portfolio tactic in turn, each under its own heartbeat budget (`heartbeatBudget`,
2000 thousand). Every attempt starts from the same
saved state and is rolled back afterwards, messages included. An attempt counts only when it
leaves no goal, its proof term has no `sorry` and no metavariable, and the term does not
mention the declaration itself. So the declaration's own proof is not available to it, even if
the declaration is tagged `@[simp]`.

The portfolio: `assumption`, `trivial`, `decide`, `simp`, `exact ⟨1, by norm_num⟩`,
`positivity`, `aesop`, `grind`. `assumption`, `aesop` and `grind` may use the intro'd
hypotheses, which is the point: a conclusion that one of its own hypotheses already states is
degenerate in exactly the sense this command reports.

## Where it breaks

* **A closed probe is a signal, not a verdict.** A small, true lemma about numerals is also
  cheaply provable. The command says that the statement carries no content beyond what the
  portfolio can rebuild; whether that is a defect depends on what the name claims.
* **An open probe proves nothing.** A statement can be empty for reasons no tactic in the
  portfolio sees within its budget.
* **Unused binders are read from the elaborated terms.** A binder the proof mentions only
  through a lemma it applies counts as used. A proof that is not syntactically a `fun` over the
  binders is applied to them, so every binder counts as used by it.
-/

open Lean Meta Elab Command Term

namespace PhysProof.ProbeDegenerate

/-- The heartbeat budget, in thousands, for each portfolio tactic. A constant rather than an
option: an option registered here could not be read by the self-tests below, which run in this
module. -/
def heartbeatBudget : Nat := 2000

/-- The tactics the probe tries, in order, each with the name it is reported under. Each runs
after `intros`. -/
def portfolio : CoreM (Array (String × Syntax.Tactic)) := do
  return #[
    ("assumption", ← `(tactic| assumption)),
    ("trivial", ← `(tactic| trivial)),
    ("decide", ← `(tactic| decide)),
    ("simp", ← `(tactic| simp)),
    ("exact ⟨1, by norm_num⟩", ← `(tactic| exact ⟨1, by norm_num⟩)),
    ("positivity", ← `(tactic| positivity)),
    ("aesop", ← `(tactic| aesop)),
    ("grind", ← `(tactic| grind))]

/-- Run `tac` after `intros` on a fresh goal of type `type`, under a budget of `budget`
thousand heartbeats. Returns `true` when the tactic closes the goal with a proof that has no
`sorry`, no metavariable and no reference to `self`. The state is always rolled back. -/
def closesWith (self : Name) (type : Expr) (tac : Syntax.Tactic) (budget : Nat) :
    TermElabM Bool := do
  let saved ← Term.saveState
  try
    tryCatchRuntimeEx
      (withCurrHeartbeats <|
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget * 1000 }) <|
        Term.withoutErrToSorry do
          let goal ← mkFreshExprMVar type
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

/-- The name of the first portfolio tactic that proves the type of `decl` on its own, or
`none` when none does within the budget. -/
def cheapProof? (decl : Name) : TermElabM (Option String) := do
  let info ← getConstInfo decl
  unless ← isProp info.type do return none
  let budget := heartbeatBudget
  for (label, tac) in ← portfolio do
    if ← closesWith decl info.type tac budget then
      return some label
  return none

/-- The explicit binders of `decl` that are not used, by user-facing name. A binder is used when
its conclusion or its proof term mentions it, or when the type of a later binder that is used
mentions it. So a type parameter that only its own instance binders mention, and that nothing
else touches, is unused. An `_` prefix does not exempt a binder. -/
def unusedExplicitBinders (decl : Name) : MetaM (Array Name) := do
  let info ← getConstInfo decl
  let value? := info.value? (allowOpaque := true)
  forallTelescope info.type fun xs concl => do
    let body? := value?.map (·.beta xs)
    -- Walk the binders from last to first, so `used[j]` is known for every later `j`.
    let mut used : Array Bool := Array.replicate xs.size false
    for k in [:xs.size] do
      let i := xs.size - 1 - k
      let fv := xs[i]!.fvarId!
      let mut u := concl.containsFVar fv || body?.any (·.containsFVar fv)
      for j in [i + 1:xs.size] do
        if !u && used[j]! && (← inferType xs[j]!).containsFVar fv then
          u := true
      used := used.set! i u
    let mut unused := #[]
    for i in [:xs.size] do
      let ldecl ← xs[i]!.fvarId!.getDecl
      if ldecl.binderInfo.isExplicit && !used[i]! then
        unused := unused.push ldecl.userName.eraseMacroScopes
    return unused

/-- Render a binder list for a message. -/
def renderBinders (ns : Array Name) : String :=
  if ns.isEmpty then "none" else ", ".intercalate (ns.toList.map toString)

end PhysProof.ProbeDegenerate

open PhysProof.ProbeDegenerate in
/-- `#probe_degenerate decl` reports the first portfolio tactic that proves the statement of
`decl` without its own proof (or that none does), and the explicit binders `decl` never uses.
See the module docstring for the portfolio and what each signal means. -/
elab "#probe_degenerate " n:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let cheap ← liftTermElabM <| cheapProof? decl
  let unused ← liftTermElabM <| unusedExplicitBinders decl
  let cheapMsg := match cheap with
    | some t => s!"closed by `{t}` without its own proof"
    | none => "no portfolio tactic closes it"
  let unusedMsg := renderBinders unused
  logInfo m!"{privateToUserName decl}: {cheapMsg}; unused explicit binders: {unusedMsg}"

open PhysProof.ProbeDegenerate in
/-- `assert_not_degenerate decl` fails the build when a tactic in the probe portfolio proves
the statement of `decl` on its own, without the declaration's proof. It is the semantic
companion of `assert_not_vacuous`, which reads the conclusion's syntax only. -/
elab "assert_not_degenerate " n:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  if let some t ← liftTermElabM <| cheapProof? decl then
    throwError "assert_not_degenerate failed: the statement of '{privateToUserName decl}' is \
      closed by `{t}` without its own proof, so it carries no content beyond what that tactic \
      rebuilds."

namespace PhysProof.ProbeDegenerate

/-- Whether `n` names a project theorem whose last name component ends in `_unconditional`:
the declarations the project presents as its axiom-free headline companions. -/
def isUnconditionalName (n : Name) : Bool :=
  n.getRoot == `PhysProof && !n.isInternalDetail &&
    match n with
    | .str _ s => s.endsWith "_unconditional"
    | _ => false

/-- Every `_unconditional` project theorem in the environment, sorted by name. -/
def unconditionalTheorems : CoreM (Array Name) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n info =>
    if info matches .thmInfo _ && isUnconditionalName n then acc.push n else acc
  return names.qsort (·.toString < ·.toString)

end PhysProof.ProbeDegenerate

open PhysProof.ProbeDegenerate in
/-- `#probe_unconditional` runs the `#probe_degenerate` checks on every `_unconditional` project
theorem in scope and lists the ones with a signal: the tactic that proves the statement without
its own proof, and the unused explicit binders. It means something only where the whole library
is imported, so it belongs in `PhysProof.lean`, where its output is pinned under `#guard_msgs`.
The last line counts the theorems probed. -/
elab "#probe_unconditional" : command => do
  let names ← liftCoreM unconditionalTheorems
  let mut lines : Array MessageData := #[]
  for decl in names do
    let cheap ← liftTermElabM <| cheapProof? decl
    let unused ← liftTermElabM <| unusedExplicitBinders decl
    if cheap.isNone && unused.isEmpty then continue
    let parts := (match cheap with | some t => [s!"closed by `{t}`"] | none => []) ++
      (if unused.isEmpty then [] else [s!"unused {renderBinders unused}"])
    lines := lines.push m!"{decl}: {"; ".intercalate parts}"
  lines := lines.push m!"{lines.size} of {names.size} _unconditional theorems flagged"
  logInfo (MessageData.joinSep lines.toList "
")

-- Self-tests. The `_pd_*` fixtures sit at the root namespace with `_`-prefixed names, so
-- `PhysProof.Linter` skips them, as it does the `_anv_*` fixtures of `assert_not_vacuous`.
section ProbeDegenerateTests

/-- Equivalent to "a positive natural exists": the portfolio must close it. -/
-- vacuous-by-design: negative test vector for `assert_not_degenerate`
private theorem _pd_floor_witness : ∃ D : Nat, 0 < D := ⟨1, Nat.one_pos⟩

/-- Restates its own hypothesis; `_h2` is never used. -/
-- vacuous-by-design: negative test vector for `#probe_degenerate`
private theorem _pd_restates (n : Nat) (h : 0 < n) (_h2 : n ≠ 7) : 0 < n := h

/-- A type parameter that only its own instance binder mentions: `_G` is unused. -/
-- vacuous-by-design: negative test vector for `#probe_degenerate`
private theorem _pd_unused_type (_G : Type) [Inhabited _G] (n : Nat) : n * n = n ^ 2 :=
  (Nat.pow_two n).symm

/-- A statement the portfolio cannot close: its witness is specific, so no tactic in it finds
one. The positive control for `assert_not_degenerate`. -/
private theorem _pd_real : ∃ n : Nat, n * n = 144 := ⟨12, rfl⟩

/--
info: _pd_floor_witness: closed by `exact ⟨1, by norm_num⟩` without its own proof; unused
explicit binders: none
-/
#guard_msgs (whitespace := lax) in
#probe_degenerate _pd_floor_witness

/--
info: _pd_restates: closed by `assumption` without its own proof; unused explicit binders: _h2
-/
#guard_msgs (whitespace := lax) in
#probe_degenerate _pd_restates

/--
info: _pd_unused_type: closed by `grind` without its own proof; unused explicit binders: _G
-/
#guard_msgs (whitespace := lax) in
#probe_degenerate _pd_unused_type

/--
info: _pd_real: no portfolio tactic closes it; unused explicit binders: none
-/
#guard_msgs (whitespace := lax) in
#probe_degenerate _pd_real

/--
error: assert_not_degenerate failed: the statement of '_pd_floor_witness' is closed by
`exact ⟨1, by norm_num⟩` without its own proof, so it carries no content beyond what that
tactic rebuilds.
-/
#guard_msgs (whitespace := lax) in
assert_not_degenerate _pd_floor_witness

assert_not_degenerate _pd_real

end ProbeDegenerateTests
