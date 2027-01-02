module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Lean.Data.Json
public meta import PhysProof.Util.AssertNotVacuous
public meta import PhysProof.Util.ProbeDegenerate
public meta import PhysProof.Util.ProjectScope

/-! The `headline_scope` command — `headline_scope` writes one ledger line for a declaration, in which the build checks the proof's exact axiom footprint and a reviewer supplies. -/

public meta section

open Lean Elab Command

namespace PhysProof.HeadlineScope

inductive Grade where
  | whole
  | moreGeneral
  | clauses
  | specialCase
  | conditionalOn
  | toyModel
  | statementOnly
  | refutes
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

namespace Grade

def keyword : Grade → String
  | .whole => "whole"
  | .moreGeneral => "more_general"
  | .clauses => "clauses"
  | .specialCase => "special_case"
  | .conditionalOn => "conditional_on"
  | .toyModel => "toy_model"
  | .statementOnly => "statement_only"
  | .refutes => "refutes"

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

def claimsFullResult : Grade → Bool
  | .whole | .moreGeneral => true
  | _ => false

def needsDetail : Grade → Bool
  | .whole | .moreGeneral | .statementOnly => false
  | _ => true

def claimsContent : Grade → Bool
  | .whole | .moreGeneral | .clauses => true
  | _ => false

end Grade

def maxDetailLength : Nat := 60

def maxSourceLength : Nat := 200

def maxNotVerifiedLength : Nat := 160

structure Signals where
  unusedExplicitBinders : Array Name := #[]
  syntacticallyVacuous : Bool := false
  cheaplyProvable : Option String := none
  deriving BEq, Inhabited, Repr

namespace Signals

def any (s : Signals) : Bool :=
  !s.unusedExplicitBinders.isEmpty || s.syntacticallyVacuous || s.cheaplyProvable.isSome

def render (s : Signals) : String :=
  let parts := (if s.syntacticallyVacuous then ["syntactically vacuous"] else []) ++
    (match s.cheaplyProvable with | some t => [s!"closed by `{t}`"] | none => []) ++
    (if s.unusedExplicitBinders.isEmpty then [] else
      [s!"unused {ProbeDegenerate.renderBinders s.unusedExplicitBinders}"])
  if parts.isEmpty then "none" else "; ".intercalate parts

end Signals

def computeSignals (decl : Name) : Term.TermElabM Signals := do
  let info ← getConstInfo decl
  let unused ← ProbeDegenerate.unusedExplicitBinders decl
  let vac ← Meta.forallTelescope info.type fun _ concl => AssertNotVacuous.isVacuous concl
  let cheap ← ProbeDegenerate.cheapProof? decl
  return { unusedExplicitBinders := unused, syntacticallyVacuous := vac, cheaplyProvable := cheap }

set_option genInjectivity false
set_option genSizeOfSpec false

inductive GeneralityAxis where
  | unrestricted
  | parameterizedRegime
  | specialCaseOrSampled
  | refutationCounterexample
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

inductive CanonicalObjectAxis where
  | canonicalLaw
  | algebraicSubstructure
  | toySurrogate
  | pureMathNa
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

inductive HypothesisLoadAxis where
  | standardAxiomsOnly
  | conditionalProjectAxioms
  | sorryStatementOnly
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

inductive EmpiricalLeafAxis where
  | nonEmpirical
  | e3SummaryOrSampled
  | e35ReducedHash
  | e4ExhaustiveKernel
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

inductive TargetBindingAxis where
  | directHeadline
  | auxiliaryOrBridge
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

structure ScopeVector where
  generality : GeneralityAxis
  canonicalObject : CanonicalObjectAxis
  hypothesisLoad : HypothesisLoadAxis
  empiricalLeaf : EmpiricalLeafAxis
  targetBinding : TargetBindingAxis
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

def ScopeVector.derive (pillar : String) (grade : Grade) (axioms : Array String) : ScopeVector :=
  let gen : GeneralityAxis :=
    match grade with
    | .whole | .moreGeneral => .unrestricted
    | .clauses | .conditionalOn => .parameterizedRegime
    | .specialCase | .toyModel | .statementOnly => .specialCaseOrSampled
    | .refutes => .refutationCounterexample
  let isPureMath := pillar == "number-theory-zeta" || pillar == "operator-spectral"
  let canon : CanonicalObjectAxis :=
    match grade with
    | .toyModel => .toySurrogate
    | .clauses | .specialCase => .algebraicSubstructure
    | _ => if isPureMath then .pureMathNa else .canonicalLaw
  let hyp : HypothesisLoadAxis :=
    if axioms.contains "sorryAx" || grade == .statementOnly then .sorryStatementOnly
    else if !axioms.isEmpty || grade == .conditionalOn then .conditionalProjectAxioms
    else .standardAxiomsOnly
  let emp : EmpiricalLeafAxis :=
    if pillar == "empirical-data" then .e3SummaryOrSampled else .nonEmpirical
  { generality := gen, canonicalObject := canon, hypothesisLoad := hyp,
    empiricalLeaf := emp, targetBinding := .directHeadline }

def ScopeVector.toJson (sv : ScopeVector) : Json :=
  let gStr : String := match sv.generality with
    | .unrestricted => "unrestricted"
    | .parameterizedRegime => "parameterized_regime"
    | .specialCaseOrSampled => "special_case_or_sampled"
    | .refutationCounterexample => "refutation_counterexample"
  let cStr : String := match sv.canonicalObject with
    | .canonicalLaw => "canonical_law"
    | .algebraicSubstructure => "algebraic_substructure"
    | .toySurrogate => "toy_surrogate"
    | .pureMathNa => "pure_math_na"
  let hStr : String := match sv.hypothesisLoad with
    | .standardAxiomsOnly => "standard_axioms_only"
    | .conditionalProjectAxioms => "conditional_project_axioms"
    | .sorryStatementOnly => "sorry_statement_only"
  let eStr : String := match sv.empiricalLeaf with
    | .nonEmpirical => "non_empirical"
    | .e3SummaryOrSampled => "e3_summary_or_sampled"
    | .e35ReducedHash => "e35_reduced_hash"
    | .e4ExhaustiveKernel => "e4_exhaustive_kernel"
  let tStr : String := match sv.targetBinding with
    | .directHeadline => "direct_headline"
    | .auxiliaryOrBridge => "auxiliary_or_bridge"
  Json.mkObj [
    ("generality_and_bound", Lean.toJson gStr),
    ("canonical_object_fidelity", Lean.toJson cStr),
    ("hypothesis_and_axiom_load", Lean.toJson hStr),
    ("empirical_grade_and_leaf_ratio", Lean.toJson eStr),
    ("target_declaration_binding", Lean.toJson tStr)
  ]

structure Entry where
  declName : Name
  pillar : String
  source : String
  grade : Grade
  detail : String
  notVerified : String := ""
  axioms : Array String
  signals : Signals := {}
  scopeVector : ScopeVector := ScopeVector.derive "" .whole #[]
  deriving BEq, Inhabited, Repr

initialize headlineScopeExt : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
    addEntryFn := Array.push
  }

def allEntries (env : Environment) : Array Entry :=
  headlineScopeExt.getState env

abbrev standardAxioms : List Name := PhysProof.ProjectScope.standardAxioms

def logicalName (n : Name) : String :=
  (privateToUserName n).toString

def footprint (decl : Name) : CoreM (Array String) := do
  let axs ← collectAxioms decl
  let extra := axs.filter (fun a => !standardAxioms.contains a)
  return (extra.map logicalName).qsort (· < ·)

def renderAxioms (axs : Array String) : String :=
  "[" ++ ", ".intercalate (axs.toList.map (fun a => "\"" ++ a ++ "\"")) ++ "]"

def addEntry (decl : Name) (pillar source : String) (grade : Grade) (detail : String)
    (expected : Array String) (signals : Signals) (notVerified : String := "") : CoreM Unit := do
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
  if notVerified.length > maxNotVerifiedLength then
    throwError "headline_scope '{decl}': the not_verified clause is {notVerified.length} \
      characters; state what is not verified in at most {maxNotVerifiedLength}"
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
      notVerified := notVerified, axioms := actual, signals := signals,
      scopeVector := ScopeVector.derive pillar grade actual }
  modifyEnv (headlineScopeExt.addEntry · entry)

declare_syntax_cat headlineScopeVal
@[inherit_doc Lean.Parser.Category.headlineScopeVal]
syntax str : headlineScopeVal
@[inherit_doc Lean.Parser.Category.headlineScopeVal]
syntax ident (ppSpace str)? : headlineScopeVal
@[inherit_doc Lean.Parser.Category.headlineScopeVal]
syntax "[" str,* "]" : headlineScopeVal

syntax headlineScopeArg := "(" ident " := " headlineScopeVal ")"

syntax (name := headlineScopeCmd) "headline_scope " ident (ppSpace headlineScopeArg)* : command

@[command_elab headlineScopeCmd]
def elabHeadlineScope : CommandElab := fun stx => do
  let `(command| headline_scope $d:ident $args:headlineScopeArg*) := stx
    | throwUnsupportedSyntax
  let mut pillar? : Option String := none
  let mut source? : Option String := none
  let mut grade? : Option (Grade × String) := none
  let mut axioms? : Option (Array String) := none
  let mut notVerified? : Option String := none
  for arg in args do
    let `(headlineScopeArg| ($key:ident := $val:headlineScopeVal)) := arg
      | throwUnsupportedSyntax
    let keyName := key.getId.toString
    let unreadable : CommandElabM Unit :=
      throwErrorAt key "headline_scope: cannot read argument '{keyName}' (expected \
        pillar := \"…\", source := \"…\", grade := <grade> \"detail\", axioms := [\"…\", …], \
        optional not_verified := \"…\")"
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
    else if keyName == "not_verified" then
      let `(headlineScopeVal| $s:str) := val | unreadable
      if notVerified?.isSome then throwErrorAt key "not_verified is given twice"
      notVerified? := some s.getString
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
  liftCoreM <| addEntry decl pillar source grade detail expected signals (notVerified?.getD "")

elab "#headline_scopes" : command => do
  let entries := allEntries (← getEnv)
  let lines := entries.toList.map fun e =>
    let detail := if e.detail.isEmpty then "" else s!" \"{e.detail}\""
    let notVer := if e.notVerified.isEmpty then "" else s!"; not_verified: \"{e.notVerified}\""
    m!"[{e.pillar}] {e.declName}: {e.grade.keyword}{detail}; axioms {renderAxioms e.axioms}{notVer}; \
      signals: {e.signals.render}"
  logInfo (MessageData.joinSep lines "\n")

def Entry.toReportJson (e : Entry) : Json :=
  Json.mkObj [
    ("decl", toJson e.declName.toString),
    ("pillar", toJson e.pillar),
    ("source", toJson e.source),
    ("grade", toJson e.grade.keyword),
    ("detail", toJson e.detail),
    ("notVerified", toJson e.notVerified),
    ("axioms", toJson e.axioms),
    ("scopeVector", e.scopeVector.toJson),
    ("unusedExplicitBinders", toJson (e.signals.unusedExplicitBinders.map (·.toString))),
    ("syntacticallyVacuous", toJson e.signals.syntacticallyVacuous),
    ("cheaplyProvable", match e.signals.cheaplyProvable with
      | some t => toJson t
      | none => Json.null)]

elab "#headline_scopes_json" : command => do
  let entries := allEntries (← getEnv)
  logInfo (Json.arr (entries.map Entry.toReportJson)).pretty

elab "#headline_scope_flags" : command => do
  let entries := (allEntries (← getEnv)).filter (·.signals.any)
  let lines := entries.toList.map fun e =>
    m!"{e.declName} ({e.grade.keyword}): {e.signals.render}"
  logInfo (MessageData.joinSep lines "\n")

elab "assert_headline_scope_count " n:num : command => do
  let found := (allEntries (← getEnv)).size
  unless found == n.getNat do
    throwError "assert_headline_scope_count failed: {found} headline_scope line(s) are visible, \
      not {n.getNat}"

end PhysProof.HeadlineScope

end
