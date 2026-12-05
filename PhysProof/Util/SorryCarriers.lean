/-
Copyright (c) 2026 PhysProof Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean.Elab.Command
import PhysProof.Linter
import PhysProof.Util.ProjectScope

/-!
# Two-sided gates on `sorry` contagion and on jointly unsatisfiable sorry pairs

`assert_axiom_cooccurrence_confined` (`AxiomCooccurrence.lean`) and
`assert_axiom_carriers_confined` (`AxiomCarriers.lean`) pin the reach of an *axiom*,
using `Lean.collectAxioms`. They cannot see two situations the audit of 2026-11 found
around the horizontal-lift markers in `Geometry/FiberBundle/Connection.lean`:

* A **jointly unsatisfiable pair of sorried theorems.** `horizontalLift_exists_unconditional`
  and `horizontalLift_unique` are `sorry`s, so both show up in `#print axioms` only as
  `sorryAx`; yet `HorizontalLiftChoice.live_pair_unsat` proves (without `sorry`) that the
  two statements cannot both hold. Any declaration that uses both proves nothing, exactly
  as it did over the deleted s840 axiom pair. An axiom-closure sweep cannot tell which
  declarations those are, because every sorried theorem contributes the same `sorryAx`.
* **Definitions built from sorried theorems.** `parallelTransport` is data obtained by
  `.choose` from the existence marker, and `holonomy` and `holonomyGroup` sit on it.

The commands here answer both by following the constant-dependency closure on the project
side (`PhysProof.Linter.constReachesSorryAx` and `constUsesBoth` below; Mathlib and core
cannot import project code, so the traversal stops there). Like the axiom gates they are
**two-sided**: a new carrier fails the build, and so does a listed name that stopped being
one, so the lists cannot rot into suppression lists.

**Placement.** Like every whole-environment command, these only mean something in the root
module `PhysProof.lean`, which imports the whole library. Elsewhere they check the importing
file's closure only.

**What passing means.** The listed declarations are, mechanically and today, the complete
set. It says nothing about whether the open markers can be repaired; that is the restatement
recorded in `Connection.lean` (decision `s920-horizontal-lift-restatement`).
-/

open Lean Elab Command

namespace PhysProof.SorryCarriers

/-- Package roots whose modules hold project (or vendored) code. Constants outside these
cannot reference project constants, so the closure traversal does not descend into them.
A constant without a module index belongs to the file being elaborated. -/
private def sourceRoots : List Name := [`PhysProof, `ClassicalInfo, `QuantumInfo]

private def isSourceConst (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => sourceRoots.contains m.getRoot
    | none => true
  | none => true

/-- Does `c` reference `a`, resp. `b`, anywhere in the project side of its constant
closure (type and value, theorems included)? Memoised across one sweep. -/
private partial def constUsesBoth (env : Environment) (a b : Name) (c : Name) :
    StateM (Std.HashMap Name (Bool × Bool)) (Bool × Bool) := do
  if let some r := (← get)[c]? then return r
  modify (·.insert c (false, false))
  let r ← match env.find? c with
    | none => pure (false, false)
    | some ci =>
      let v? := ci.value? (allowOpaque := true)
      let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
      used.foldlM (init := (false, false)) fun (ra, rb) d => do
        if ra && rb then return (ra, rb)
        let ra := ra || d == a
        let rb := rb || d == b
        if isSourceConst env d && d != a && d != b then
          let (da, db) ← constUsesBoth env a b d
          return (ra || da, rb || db)
        return (ra, rb)
  modify (·.insert c r)
  return r

/-- Leaf names Lean mints for structures and inductives; same list as
`AxiomCarriers.generatedLeafNames`. -/
private def generatedLeafNames : List Name :=
  [`rec, `recOn, `casesOn, `brecOn, `below, `ibelow, `binductionOn,
   `noConfusion, `noConfusionType, `ctorIdx, `toCtorIdx, `mk, `inj, `injEq,
   `sizeOf_spec, `eq_def, `congr_simp, `ofNat]

/-- A project declaration a person wrote: declared in a `PhysProof` module (decided by
module, as `AxiomCarriers.isReportableCarrier` does since 2026-12, audit SEC-7; the name
test it replaced missed declarations outside `namespace PhysProof`) and not a compiler
artefact, a piece of structure boilerplate or a projection. The vendored libraries are out
of scope here, as they are for the `sorryInDef` linter. -/
private def isReportable (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  PhysProof.ProjectScope.isPhysProofModuleDecl env n
    && !u.isInternalDetail
    && !u.components.any (· == `_native)
    && !(match u.components.reverse with
        | leaf :: _ => generatedLeafNames.contains leaf
        | [] => false)
    && !(env.getProjectionFnInfo? n).isSome

/-- Match a listed ident against a swept name by user-facing name, so `private`
declarations can be listed (safe because the gates are two-sided). -/
private def matchesListed (listed carrier : Name) : Bool :=
  carrier == listed || privateToUserName carrier == listed

private def renderNames (ns : Array Name) (cap : Nat := 20) : String :=
  let shown := ns.toList.take cap
  let body := String.intercalate "\n  - " (shown.map toString)
  if ns.size > cap then s!"\n  - {body}\n  … and {ns.size - cap} more"
  else if ns.isEmpty then "" else s!"\n  - {body}"

/-- Every reportable project definition (`def`/`abbrev`/`instance`, i.e. `defnInfo`)
whose value or type reaches `sorryAx`. Returns `(definitions scanned, carriers)`. -/
def sorryDefCarriers (env : Environment) : Nat × Array Name := Id.run do
  let mut scanned := 0
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .defnInfo _ := ci then
      if isReportable env n then
        scanned := scanned + 1
        if PhysProof.Linter.constReachesSorryAx env n then out := out.push n
  return (scanned, out.qsort Name.lt)

/-- Every reportable project declaration whose constant closure uses both `a` and `b`.
Returns `(declarations scanned, carriers)`. -/
def cooccurrenceCarriers (env : Environment) (a b : Name) : Nat × Array Name := Id.run do
  let mut cache : Std.HashMap Name (Bool × Bool) := {}
  let mut scanned := 0
  let mut out : Array Name := #[]
  for (n, _) in env.constants.toList do
    if isReportable env n && n != a && n != b then
      scanned := scanned + 1
      let ((ua, ub), cache') := (constUsesBoth env a b n).run cache
      cache := cache'
      if ua && ub then out := out.push n
  return (scanned, out.qsort Name.lt)

/-- Shared two-sided comparison. -/
private def checkConfined (cmd what : String) (scanned : Nat) (carriers : Array Name)
    (listed : Array Name) : CommandElabM Unit := do
  let unexpected := carriers.filter (fun c => !listed.any (matchesListed · c))
  if !unexpected.isEmpty then
    throwError "{cmd} failed (NEW carrier): {unexpected.size} declaration(s) of {scanned} \
      scanned {what} without being listed.{renderNames unexpected}"
  let stale := listed.filter (fun l => !carriers.any (matchesListed l ·))
  if !stale.isEmpty then
    throwError "{cmd} failed (STALE entry): {stale.size} listed declaration(s) no longer \
      {what}. If that is a genuine repair, remove them from the list.{renderNames stale}"

end PhysProof.SorryCarriers

open PhysProof.SorryCarriers in
/-- `assert_sorry_def_carriers_confined to d₁ … dₙ` — the exact set of project
*definitions* whose value rests on `sorryAx` (directly or through any sorried theorem or
definition they use) is `{d₁, …, dₙ}`. Fails on a new carrier and on a stale entry.
The `sorryInDef` linter flags the same set per declaration; this pins it as a whole, so a
`@[nolint sorryInDef]` cannot quietly absorb a new carrier. Root module only. -/
elab "assert_sorry_def_carriers_confined" " to " ds:ident* : command => do
  let (scanned, carriers) := sorryDefCarriers (← getEnv)
  checkConfined "assert_sorry_def_carriers_confined" "rest on sorryAx" scanned carriers
    (ds.map (·.getId))

open PhysProof.SorryCarriers in
/-- `assert_const_cooccurrence_confined A B to d₁ … dₙ` — the exact set of project
declarations whose constant closure uses BOTH `A` and `B` is `{d₁, …, dₙ}`. For a pair of
sorried theorems recorded as jointly unsatisfiable, these are the declarations that prove
nothing. Fails on a new carrier and on a stale entry; `A` and `B` are resolved as global
constants, so renaming or deleting either breaks the build here. Root module only. -/
elab "assert_const_cooccurrence_confined " a:ident b:ident " to " ds:ident* : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let (scanned, carriers) := cooccurrenceCarriers (← getEnv) na nb
  checkConfined "assert_const_cooccurrence_confined" s!"use both '{na}' and '{nb}'"
    scanned carriers (ds.map (·.getId))

open PhysProof.SorryCarriers in
/-- `#sorry_def_carriers` — report the definitions `assert_sorry_def_carriers_confined`
pins, without failing. -/
elab "#sorry_def_carriers" : command => do
  let (scanned, carriers) := sorryDefCarriers (← getEnv)
  logInfo m!"{carriers.size} of {scanned} project definitions rest on sorryAx:\
    {renderNames carriers 200}"

open PhysProof.SorryCarriers in
/-- `#const_cooccurrence A B` — report the declarations
`assert_const_cooccurrence_confined A B` pins, without failing. -/
elab "#const_cooccurrence " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let (scanned, carriers) := cooccurrenceCarriers (← getEnv) na nb
  logInfo m!"{carriers.size} of {scanned} project declarations use both '{na}' and \
    '{nb}':{renderNames carriers 200}"
