/- @dashboard
id: headline_scope_command
label: headline_scope command
phase: 0
difficulty: easy
blocks:
blockedBy: assert_pure_kernel
desc: A build-gated command that records, for one declaration, a graded relation to the source result its name points at, and pins the exact set of non-standard axioms its proof rests on. The axiom set is checked by the kernel's own closure at compile time; the grade is a reviewed claim and is labelled as one.
relevance: assert_pure_kernel and assert_not_axiom fail when a named bad axiom appears. Neither fails when an axiom is retired, and neither says how much of a source result a statement covers. This command pins the footprint in both directions, so a headline cannot gain or lose an axiom without the ledger line changing in the same commit, and it refuses the grade "whole" on any declaration that rests on a project axiom or on sorry.
diffRationale: Pure build infrastructure. One command, one listing command, one environment extension; no physics content, no axioms, no sorry.
ref: PhysProof/Util/AssertPureKernel.lean, PhysProof/Util/AssertNotAxiom.lean, Lean.collectAxioms; META/claude-project/stacks-axiommath-review-2026-11-07.md (option A2)
links:
  - de Moura & Ullrich, The Lean 4 Theorem Prover and Programming Language, CADE 28 (2021) | https://doi.org/10.1007/978-3-030-79876-5_37 | paper
  - AxiomMath/Stacks (source of the graded-reference idea) | https://github.com/AxiomMath/Stacks | code
integrity: 100
findings: 0
contagion: 0
---
# headline_scope

A build-gated command that pins a declaration's exact axiom footprint and records a graded
relation to its named source result.
-/

/- NARRATIVE
Axiom Math's Lean formalization of the Stacks Project tags a declaration with the item of
the source text it realizes and, for EGA and SGA references, with a short grade saying
whether it realizes the whole item or a named part. PhysProof's review of that library
(2026-11-07) proposed the same idea for PhysProof's own headline theorems, with two changes.
First, the vocabulary is closed, and it includes the cases a physics library needs:
conditional on a hypothesis or axiom, a toy model, a statement whose proof is sorry.
Second, the part a machine can check is checked. The command reads the kernel's axiom
closure of the declaration with Lean.collectAxioms, removes the three standard axioms, and
compares what is left with the list written in the ledger line, as sets. A missing axiom
and an extra axiom both stop the build. The grades "whole" and "more_general" are refused
unless that list is empty, and "statement_only" is refused unless sorryAx is in it. The
grade itself, and the detail naming the restriction or hypothesis, stay a reviewer's claim:
nothing in Lean can check that a statement is what its name says, and this file does not
pretend otherwise.
-/

/- PLAIN
Think of the **nutrition label** on a food package. One half of the label is measured by a
machine: the exact list of ingredients, checked each time the product is made, so nothing can
be added or dropped without the label being reprinted. The other half is a claim a person
signs: "whole grain", "contains a portion of", "serving suggestion". This command prints
both halves for one theorem and keeps them visibly apart. It also refuses the boldest claim,
"the whole result", on any product whose measured ingredient list is not empty.
confidence: 80
breaks: The measured half is the proof's axiom closure, not the meaning of the statement; a theorem with an empty axiom list can still state far less than its name suggests, and only the signed half speaks to that.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <rect x="14" y="8" width="52" height="64" rx="4" stroke="var(--text2)"/>
  <line x1="14" y1="40" x2="66" y2="40" stroke="var(--text2)" stroke-dasharray="3 3"/>
  <line x1="21" y1="17" x2="45" y2="17" stroke="var(--green)"/>
  <line x1="21" y1="24" x2="39" y2="24" stroke="var(--green)"/>
  <line x1="21" y1="31" x2="42" y2="31" stroke="var(--green)"/>
  <polyline points="52,22 56,26 62,17" stroke="var(--green)"/>
  <line x1="21" y1="49" x2="47" y2="49" stroke="var(--amber)"/>
  <line x1="21" y1="56" x2="41" y2="56" stroke="var(--amber)"/>
  <path d="M51 62 q3 -6 6 0 t6 0" stroke="var(--amber)"/>
</svg>
-/

/- REFERENCES
PAPER: de Moura & Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 28 (2021)
  url: https://doi.org/10.1007/978-3-030-79876-5_37
  doi: 10.1007/978-3-030-79876-5_37
  "Meta-programming facilities (CommandElabM, environment extensions) used here"

CODE: Axiom Math, "Stacks Project in Lean" (2026)
  url: https://github.com/AxiomMath/Stacks
  "StacksCore/Tactic/EgaSgaAttribute.lean grades a reference as whole or a named part; the idea adapted here. No code is copied."

REFERENCE: Mathlib.Util.AssertNoSorry (David Renshaw, 2023)
  "The assert_no_sorry command the PhysProof guard family is modelled on; all use Lean.collectAxioms"
-/

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Data.Json
import PhysProof.Util.AssertNotVacuous
import PhysProof.Util.ProbeDegenerate

/-!
# The `headline_scope` command

One-line answer: `headline_scope` writes one ledger line for a declaration, in which the build
checks the proof's exact axiom footprint and a reviewer supplies the scope grade.

```
headline_scope PhysProof.some_headline
  (pillar := "yang-mills")
  (source := "Author, result, where it is stated")
  (grade := special_case "finite spectrum")
  (axioms := ["PhysProof.some_project_axiom"])
```

## Main definitions

* `PhysProof.HeadlineScope.Grade`: the closed vocabulary of eight scope grades (table below).
* `PhysProof.HeadlineScope.Entry` and `headlineScopeExt`: one recorded line, and the
  persistent environment extension that holds every line.
* `PhysProof.HeadlineScope.footprint`: the sorted logical names of the non-standard axioms
  in a declaration's kernel closure.
* `PhysProof.HeadlineScope.Signals`: three statement-shape signals computed for every line
  (unused explicit binders, syntactic vacuity, a cheap tactic that closes the statement).
* `headline_scope`: the command. `#headline_scopes` lists every visible line,
  `#headline_scopes_json` prints the same lines as JSON, `#headline_scope_flags` lists only the
  lines with a statement-shape signal, and `assert_headline_scope_count n` pins how many lines
  there are.

The grades, judged on the Lean statement against the named source result:

| grade | meaning |
|---|---|
| `whole` | states the source result at the source's generality |
| `more_general` | states a strict generalization that implies the source result |
| `clauses "…"` | states the named clauses of a multi-part source result |
| `special_case "…"` | states the named restricted instance |
| `conditional_on "…"` | the source result's content enters as the named hypothesis or axiom |
| `toy_model "…"` | a statement about a stand-in object, not the object the source is about |
| `statement_only` | the proof is `sorry` |
| `refutes "…"` | a kernel refutation of the named claim |

## Main results

This module proves no theorem. What it makes the build check for each line:

* The declaration exists under the name written.
* The set of non-standard axioms in its kernel closure (everything `Lean.collectAxioms`
  returns except `propext`, `Classical.choice` and `Quot.sound`) equals the `axioms` list
  exactly. A missing axiom and an extra axiom both fail. Private axioms are compared by their
  logical name, with Lean's `_private.<module>.<index>` prefix removed. `sorryAx` counts as
  non-standard and must be listed if present. So does `native_decide`, which Lean 4.36
  records as a per-declaration axiom named `<decl>._native.native_decide.ax_…`.
* `whole` and `more_general` need an empty `axioms` list. `statement_only` needs `sorryAx`
  in it. Every grade except `whole`, `more_general` and `statement_only` needs a detail
  string, and no detail may exceed `maxDetailLength` characters.
* A declaration gets at most one line.

What it computes and records for each line, from the statement and not from the reviewer:

* `unusedExplicitBinders`: the explicit binders, `_`-prefixed ones included, that neither the
  conclusion, the proof term, nor the type of a used later binder mentions
  (`PhysProof.ProbeDegenerate.unusedExplicitBinders`).
* `syntacticallyVacuous`: the conclusion is one of the forms `assert_not_vacuous` refuses
  (`PhysProof.AssertNotVacuous.isVacuous`).
* `cheaplyProvable`: the first tactic of the `#probe_degenerate` portfolio that proves the
  statement in a fresh goal, without the declaration's own proof, within a heartbeat budget.

`whole`, `more_general` and `clauses` are refused when `syntacticallyVacuous` holds or
`cheaplyProvable` names a tactic: a statement a cheap tactic rebuilds on its own carries no
content that could be the source result or a named clause of it. Unused binders are reported,
not refused, because a binder can be unused for an honest reason (a parameter kept for a
uniform signature); the reviewer reads them next to the grade.

## Why this matters

`assert_pure_kernel` and `assert_not_axiom` fail when a named bad axiom appears. Neither
fails when an axiom is retired, and neither says how much of a source result a statement
covers. An exact footprint means a headline cannot gain or lose an axiom without its ledger
line changing in the same commit. The grade puts the claim a name makes into a fixed
vocabulary, next to the one fact about it that a machine can check.

## Where it breaks

* **The grade is checked only from below.** The grade and its detail are a reviewer's
  reading of the statement against the named source. The computed signals can refuse a grade
  that claims content for a statement that has none a cheap tactic cannot rebuild, but nothing
  in Lean can check that a statement is what its name says. The file that uses this command
  must say who read what, and when.
* **The signals are one-sided.** An open probe and an empty unused-binder list do not show
  that a statement has content; see the "Where it breaks" section of
  `PhysProof/Util/ProbeDegenerate.lean`.
* **An empty axiom list measures the proof, not the statement.** A theorem that rests only
  on the standard axioms can still state far less than its name suggests.
* **The footprint is the closure at the point the line is elaborated.** It is as current as
  the build of the module that holds the line.
* **Axiom names are compared as strings.** Two axioms whose logical names agree after the
  private prefix is removed would be indistinguishable; fully qualified names make this
  unlikely, and it has not been observed.
-/

open Lean Elab Command

namespace PhysProof.HeadlineScope

/-- The closed vocabulary of scope grades. A grade describes the Lean statement against the
source result its name points at; it says nothing about the proof's axioms, which
`headline_scope` checks separately. -/
inductive Grade where
  /-- States the source result at the source's generality. -/
  | whole
  /-- States a strict generalization that implies the source result. -/
  | moreGeneral
  /-- States some named clauses of a multi-part source result. -/
  | clauses
  /-- States a restricted instance; the detail names the restriction. -/
  | specialCase
  /-- The source result's content enters as a hypothesis or an axiom; the detail names it. -/
  | conditionalOn
  /-- A statement about a stand-in object, not the object the source result is about. -/
  | toyModel
  /-- The proof is `sorry`. -/
  | statementOnly
  /-- A kernel refutation of a claim made by the source. -/
  | refutes
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

namespace Grade

/-- The keyword written in a ledger line for a grade. -/
def keyword : Grade → String
  | .whole => "whole"
  | .moreGeneral => "more_general"
  | .clauses => "clauses"
  | .specialCase => "special_case"
  | .conditionalOn => "conditional_on"
  | .toyModel => "toy_model"
  | .statementOnly => "statement_only"
  | .refutes => "refutes"

/-- Parse a ledger keyword into a grade. -/
def parse (s : String) : Except String Grade :=
  match s with
  | "whole" => .ok .whole
  | "more_general" => .ok .moreGeneral
  | "clauses" => .ok .clauses
  | "special_case" => .ok .specialCase
  | "conditional_on" => .ok .conditionalOn
  | "toy_model" => .ok .toyModel
  | "statement_only" => .ok .statementOnly
  | "refutes" => .ok .refutes
  | other => .error s!"unknown grade '{other}' (expected whole, more_general, clauses, \
      special_case, conditional_on, toy_model, statement_only or refutes)"

/-- Grades that claim the full source result, and so may not rest on any non-standard axiom. -/
def claimsFullResult : Grade → Bool
  | .whole | .moreGeneral => true
  | _ => false

/-- Grades that must name what they are restricted to, conditional on, or about. -/
def needsDetail : Grade → Bool
  | .whole | .moreGeneral | .statementOnly => false
  | _ => true

/-- Grades that claim the statement carries some of the source result's content, and so are
refused for a statement that is syntactically vacuous or that a cheap tactic proves. -/
def claimsContent : Grade → Bool
  | .whole | .moreGeneral | .clauses => true
  | _ => false

end Grade

/-- The longest detail string a ledger line accepts. The detail names a clause, restriction,
hypothesis or axiom; it is not an explanation. -/
def maxDetailLength : Nat := 60

/-- The longest source string a ledger line accepts. -/
def maxSourceLength : Nat := 200

/-- The statement-shape signals `headline_scope` computes for a declaration. None of them
reads the reviewer's grade. -/
structure Signals where
  /-- Explicit binders that the conclusion, the proof and every used later binder omit. -/
  unusedExplicitBinders : Array Name := #[]
  /-- The conclusion is one of the forms `assert_not_vacuous` refuses. -/
  syntacticallyVacuous : Bool := false
  /-- The first `#probe_degenerate` portfolio tactic that proves the statement on its own. -/
  cheaplyProvable : Option String := none
  deriving BEq, Inhabited, Repr

namespace Signals

/-- Whether any signal is set. -/
def any (s : Signals) : Bool :=
  !s.unusedExplicitBinders.isEmpty || s.syntacticallyVacuous || s.cheaplyProvable.isSome

/-- The signals as a short phrase for a listing, or `"none"`. -/
def render (s : Signals) : String :=
  let parts := (if s.syntacticallyVacuous then ["syntactically vacuous"] else []) ++
    (match s.cheaplyProvable with | some t => [s!"closed by `{t}`"] | none => []) ++
    (if s.unusedExplicitBinders.isEmpty then [] else
      [s!"unused {ProbeDegenerate.renderBinders s.unusedExplicitBinders}"])
  if parts.isEmpty then "none" else "; ".intercalate parts

end Signals

/-- Compute the statement-shape signals of `decl`. -/
def computeSignals (decl : Name) : Term.TermElabM Signals := do
  let info ← getConstInfo decl
  let unused ← ProbeDegenerate.unusedExplicitBinders decl
  let vac ← Meta.forallTelescope info.type fun _ concl => AssertNotVacuous.isVacuous concl
  let cheap ← ProbeDegenerate.cheapProof? decl
  return { unusedExplicitBinders := unused, syntacticallyVacuous := vac, cheaplyProvable := cheap }

/-- One ledger line, as recorded in the environment. -/
structure Entry where
  /-- The declaration the line is about. -/
  declName : Name
  /-- The pillar key, as in `docs/pillar-criteria.json`. -/
  pillar : String
  /-- The source result the declaration's name points at. -/
  source : String
  /-- The reviewed scope grade. -/
  grade : Grade
  /-- What the grade is restricted to, conditional on, or about. -/
  detail : String
  /-- The logical names of the non-standard axioms in the kernel closure, sorted. This field is
  machine-checked at the point the line is elaborated. -/
  axioms : Array String
  /-- The statement-shape signals, computed at the point the line is elaborated. -/
  signals : Signals := {}
  deriving BEq, Inhabited, Repr

/-- Persistent environment extension holding every `headline_scope` line. -/
initialize headlineScopeExt : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
    addEntryFn := Array.push
  }

/-- Every `headline_scope` line visible in `env`, imported modules included. -/
def allEntries (env : Environment) : Array Entry :=
  headlineScopeExt.getState env

/-- The three axioms of Lean's standard classical foundation. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The logical name of an axiom: Lean's private-name prefix `_private.<module>.<index>` is
removed, so a `private axiom` declared in another module compares by the name it was given. -/
def logicalName (n : Name) : String :=
  (privateToUserName n).toString

/-- The sorted logical names of the non-standard axioms `decl` transitively depends on. -/
def footprint (decl : Name) : CoreM (Array String) := do
  let axs ← collectAxioms decl
  let extra := axs.filter (fun a => !standardAxioms.contains a)
  return (extra.map logicalName).qsort (· < ·)

/-- Render an axiom list the way a ledger line writes it, ready to paste. -/
def renderAxioms (axs : Array String) : String :=
  "[" ++ ", ".intercalate (axs.toList.map (fun a => "\"" ++ a ++ "\"")) ++ "]"

/-- Validate one ledger line against the kernel and record it. -/
def addEntry (decl : Name) (pillar source : String) (grade : Grade) (detail : String)
    (expected : Array String) (signals : Signals) : CoreM Unit := do
  if pillar.isEmpty then
    throwError "headline_scope '{decl}': the pillar key is empty"
  if source.isEmpty then
    throwError "headline_scope '{decl}': the source is empty; name the result the declaration's \
      name points at"
  if source.length > maxSourceLength then
    throwError "headline_scope '{decl}': the source is {source.length} characters; name the \
      result in at most {maxSourceLength}"
  if grade.needsDetail && detail.isEmpty then
    throwError "headline_scope '{decl}': grade '{grade.keyword}' needs a detail string naming \
      the clause, restriction, hypothesis, axiom or stand-in object"
  if detail.length > maxDetailLength then
    throwError "headline_scope '{decl}': the detail \"{detail}\" is {detail.length} characters; \
      name the clause, restriction, hypothesis or axiom in at most {maxDetailLength}"
  let sorted := expected.qsort (· < ·)
  for i in [1:sorted.size] do
    if sorted[i]! == sorted[i - 1]! then
      throwError "headline_scope '{decl}': axiom \"{sorted[i]!}\" is listed twice"
  let actual ← footprint decl
  unless actual == sorted do
    let missing := actual.filter (fun a => !sorted.contains a)
    let stale := sorted.filter (fun a => !actual.contains a)
    throwError "headline_scope failed: the axiom footprint of '{decl}' is not the one written.\n  \
      kernel closure (non-standard axioms): {renderAxioms actual}\n  \
      written in the ledger line:           {renderAxioms sorted}\n  \
      in the closure but not written:       {renderAxioms missing}\n  \
      written but not in the closure:       {renderAxioms stale}\n\
      Update the line, and re-read its grade: a changed footprint can change what the theorem \
      is conditional on."
  if grade.claimsFullResult && !actual.isEmpty then
    throwError "headline_scope failed: '{decl}' is graded '{grade.keyword}', which claims the \
      full source result, but its proof rests on {renderAxioms actual}. Grade it \
      'conditional_on' and name what it is conditional on."
  if grade.claimsContent && signals.syntacticallyVacuous then
    throwError "headline_scope failed: '{decl}' is graded '{grade.keyword}', which claims \
      content of the source result, but its conclusion is syntactically vacuous (the forms \
      assert_not_vacuous refuses). Grade it 'toy_model' and name what it is about."
  if grade.claimsContent then
    if let some t := signals.cheaplyProvable then
      throwError "headline_scope failed: '{decl}' is graded '{grade.keyword}', which claims \
        content of the source result, but `{t}` proves its statement without its own proof \
        (#probe_degenerate). Grade it 'toy_model' and name what it is about."
  if grade == .statementOnly && !actual.contains "sorryAx" then
    throwError "headline_scope failed: '{decl}' is graded 'statement_only', but its closure \
      does not contain sorryAx"
  let env ← getEnv
  if (allEntries env).any (fun e => e.declName == decl) then
    throwError "headline_scope '{decl}': this declaration already has a ledger line; a \
      declaration gets exactly one"
  let entry : Entry :=
    { declName := decl, pillar := pillar, source := source, grade := grade, detail := detail,
      axioms := actual, signals := signals }
  modifyEnv (headlineScopeExt.addEntry · entry)

/-- A value on the right of `:=` in a `headline_scope` argument: a string, a grade keyword
with an optional detail string, or a bracketed list of strings. -/
declare_syntax_cat headlineScopeVal
@[inherit_doc Lean.Parser.Category.headlineScopeVal]
syntax str : headlineScopeVal
@[inherit_doc Lean.Parser.Category.headlineScopeVal]
syntax ident (ppSpace str)? : headlineScopeVal
@[inherit_doc Lean.Parser.Category.headlineScopeVal]
syntax "[" str,* "]" : headlineScopeVal

/-- One named argument of `headline_scope`: `(pillar := …)`, `(source := …)`, `(grade := …)`
or `(axioms := …)`. -/
syntax headlineScopeArg := "(" ident " := " headlineScopeVal ")"

/-- `headline_scope decl (pillar := "…") (source := "…") (grade := g "detail")
(axioms := ["…", …])` records a graded relation between `decl` and the source result its
name points at, and fails the build unless the non-standard axioms in the kernel closure of
`decl` are exactly the ones listed. See the module docstring for what is and is not checked. -/
syntax (name := headlineScopeCmd) "headline_scope " ident (ppSpace headlineScopeArg)* : command

/-- Elaborator for `headline_scope`. -/
@[command_elab headlineScopeCmd]
def elabHeadlineScope : CommandElab := fun stx => do
  let `(command| headline_scope $d:ident $args:headlineScopeArg*) := stx
    | throwUnsupportedSyntax
  let mut pillar? : Option String := none
  let mut source? : Option String := none
  let mut grade? : Option (Grade × String) := none
  let mut axioms? : Option (Array String) := none
  for arg in args do
    let `(headlineScopeArg| ($key:ident := $val:headlineScopeVal)) := arg
      | throwUnsupportedSyntax
    let keyName := key.getId.toString
    let unreadable : CommandElabM Unit :=
      throwErrorAt key "headline_scope: cannot read argument '{keyName}' (expected \
        pillar := \"…\", source := \"…\", grade := <grade> \"detail\", axioms := [\"…\", …])"
    if keyName == "pillar" then
      let `(headlineScopeVal| $s:str) := val | unreadable
      if pillar?.isSome then throwErrorAt key "pillar is given twice"
      pillar? := some s.getString
    else if keyName == "source" then
      let `(headlineScopeVal| $s:str) := val | unreadable
      if source?.isSome then throwErrorAt key "source is given twice"
      source? := some s.getString
    else if keyName == "grade" then
      let `(headlineScopeVal| $g:ident $[$c:str]?) := val | unreadable
      if grade?.isSome then throwErrorAt key "grade is given twice"
      match Grade.parse g.getId.toString with
      | .ok grade => grade? := some (grade, (c.map (·.getString)).getD "")
      | .error e => throwErrorAt g e
    else if keyName == "axioms" then
      let `(headlineScopeVal| [$xs:str,*]) := val | unreadable
      if axioms?.isSome then throwErrorAt key "axioms is given twice"
      axioms? := some (xs.getElems.map (·.getString))
    else
      unreadable
  let some pillar := pillar? | throwError "headline_scope: missing (pillar := \"…\")"
  let some source := source? | throwError "headline_scope: missing (source := \"…\")"
  let some (grade, detail) := grade? | throwError "headline_scope: missing (grade := …)"
  let some expected := axioms?
    | throwError "headline_scope: missing (axioms := […]); write (axioms := []) for a \
        declaration that rests only on propext, Classical.choice and Quot.sound"
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let signals ← liftTermElabM <| computeSignals decl
  liftCoreM <| addEntry decl pillar source grade detail expected signals

/-- `#headline_scopes` lists every `headline_scope` line visible in the current file, imported
modules included, one line per declaration. -/
elab "#headline_scopes" : command => do
  let entries := allEntries (← getEnv)
  let lines := entries.toList.map fun e =>
    let detail := if e.detail.isEmpty then "" else s!" \"{e.detail}\""
    m!"[{e.pillar}] {e.declName}: {e.grade.keyword}{detail}; axioms {renderAxioms e.axioms}; \
      signals: {e.signals.render}"
  logInfo (MessageData.joinSep lines "\n")

/-- One ledger line as JSON, for reports. -/
def Entry.toReportJson (e : Entry) : Json :=
  Json.mkObj [
    ("decl", toJson e.declName.toString),
    ("pillar", toJson e.pillar),
    ("source", toJson e.source),
    ("grade", toJson e.grade.keyword),
    ("detail", toJson e.detail),
    ("axioms", toJson e.axioms),
    ("unusedExplicitBinders", toJson (e.signals.unusedExplicitBinders.map (·.toString))),
    ("syntacticallyVacuous", toJson e.signals.syntacticallyVacuous),
    ("cheaplyProvable", match e.signals.cheaplyProvable with
      | some t => toJson t
      | none => Json.null)]

/-- `#headline_scopes_json` prints every visible `headline_scope` line, with its computed
signals, as one JSON array, for a report to read. -/
elab "#headline_scopes_json" : command => do
  let entries := allEntries (← getEnv)
  logInfo (Json.arr (entries.map Entry.toReportJson)).pretty

/-- `#headline_scope_flags` lists only the visible lines that have a statement-shape signal,
one per line. Pinned under `#guard_msgs`, it makes a headline gaining or losing a signal a
build change. -/
elab "#headline_scope_flags" : command => do
  let entries := (allEntries (← getEnv)).filter (·.signals.any)
  let lines := entries.toList.map fun e =>
    m!"{e.declName} ({e.grade.keyword}): {e.signals.render}"
  logInfo (MessageData.joinSep lines "\n")

/-- `assert_headline_scope_count n` fails unless exactly `n` `headline_scope` lines are visible.
It keeps a ledger from growing or shrinking without the count next to it changing. -/
elab "assert_headline_scope_count " n:num : command => do
  let found := (allEntries (← getEnv)).size
  unless found == n.getNat do
    throwError "assert_headline_scope_count failed: {found} headline_scope line(s) are visible, \
      not {n.getNat}"

end PhysProof.HeadlineScope
