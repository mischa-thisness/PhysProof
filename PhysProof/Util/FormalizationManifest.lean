/-
Dedicated to the public domain under CC0 1.0 Universal (see LICENSE).
-/

/- @dashboard
id: formalization_manifest
label: Live Lean Environment Exporter for formalization.yaml & Tag Dossiers
phase: 0
difficulty: easy
blocks:
blockedBy: phys_tag_attribute, headline_scope_command, probe_premises, live_axiom_inventory
desc: Whole-environment Lean Meta exporter (#formalization_env_json) emitting kernel-verified counts of modules, declarations, live axioms, native_decide auxiliaries, sorry carriers, headline scopes, PP-XXXX tags, lit_refs, premise-witness checks, pretty-printed signatures, and direct constant dependency edges.
relevance: Powers live generation of formalization.yaml (mathlib-initiative v0.4) and Gerby-style per-tag dossiers on physproof.thisness.us directly from the compiled Lean Environment with zero stale sidecar stores.
ref: PhysProof/Util/PhysTagAttribute.lean, PhysProof/Util/HeadlineScope.lean, PhysProof/Util/ProbePremises.lean, PhysProof/Axioms/LiveAxiomInventory.lean
integrity: 100
findings: 0
contagion: 0
---
# Formalization Manifest Exporter

Exports live compiled Lean environment metadata as structured JSON for
`formalization.yaml` (schema v0.4) and Gerby-style per-tag dossiers.
-/

import Lean.Elab.Command
import Lean.Data.Json
import Lean.Meta.Basic
import Lean.PrettyPrinter
import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.HeadlineScope
import PhysProof.Util.ProbePremises
import PhysProof.Util.SorryCarriers
import PhysProof.Util.AssertNativeCount
import PhysProof.Axioms.LiveAxiomInventory

set_option linter.style.longLine false

open Lean Meta Elab Command

namespace PhysProof.Manifest

/-- Whether a constant belongs to a `PhysProof` module (excluding Mathlib/core/vendored). -/
def isPhysProofModuleConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (`PhysProof).isPrefixOf env.header.moduleNames[idx.toNat]!
  | none => ((privateToUserName? n).getD n).getRoot == `PhysProof

/-- Whether a constant is a user-authored reportable declaration (not compiler boilerplate). -/
def isReportableDecl (env : Environment) (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  isPhysProofModuleConst env n
    && !u.isInternalDetail
    && !u.components.any (· == `_native)
    && !(env.getProjectionFnInfo? n).isSome
    && !(match u.components.reverse with
      | leaf :: _ =>
        [`rec, `recOn, `casesOn, `brecOn, `below, `ibelow, `binductionOn,
         `noConfusion, `noConfusionType, `ctorIdx, `toCtorIdx, `mk, `inj, `injEq,
         `sizeOf_spec, `eq_def, `congr_simp, `ofNat].contains leaf
      | [] => false)

/-- Classify a `ConstantInfo` into a short kind tag. -/
def constKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- Direct project-side reportable constants referenced by `decl` in its type or body. -/
def directProjectDeps (env : Environment) (decl : Name) : Array String := Id.run do
  let some ci := env.find? decl | return #[]
  let mut used := ci.type.getUsedConstants
  if let some val := ci.value? (allowOpaque := true) then
    used := used ++ val.getUsedConstants
  let selfUser := (privateToUserName? decl).getD decl
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for d in used do
    if isReportableDecl env d then
      let du := (privateToUserName? d).getD d
      let ds := du.toString
      if du != selfUser && !seen.contains ds then
        seen := seen.insert ds
        out := out.push ds
  return out.qsort (· < ·)

/-- Build a reverse-dependency map restricted to the set of `targetDecls` in a single pass over
the project constants in `env`. -/
def reverseDepsFor (env : Environment) (targets : Array Name) : Std.HashMap Name (Array String) :=
  Id.run do
    let targetSet : Std.HashSet Name := targets.foldl (fun s n => s.insert n) {}
    let mut rev : Std.HashMap Name (Array String) := {}
    for (n, ci) in env.constants do
      if isReportableDecl env n then
        let nu := (privateToUserName? n).getD n
        let ns := nu.toString
        let mut used := ci.type.getUsedConstants
        if let some val := ci.value? (allowOpaque := true) then
          used := used ++ val.getUsedConstants
        let mut hit : Std.HashSet Name := {}
        for d in used do
          if d != n && targetSet.contains d && !hit.contains d then
            hit := hit.insert d
            let cur := rev[d]?.getD #[]
            rev := rev.insert d (cur.push ns)
    return rev

/-- Pretty-print the type of `decl` with concise notation, falling back to `toString`. -/
def ppDeclSignature (decl : Name) : MetaM String := do
  let some ci := (← getEnv).find? decl | return ""
  try
    let fmt ← withOptions (fun o => o.setBool `pp.unicode.fun true) <|
      Meta.ppExpr ci.type
    return fmt.pretty 100
  catch _ =>
    return toString ci.type

/-- Collect full live environment JSON for `formalization.yaml` and tag dossiers. -/
def buildEnvManifestJson : TermElabM Json := do
  let env ← getEnv
  -- 1. Module counts
  let modNames := env.header.moduleNames
  let physMods := modNames.filter (fun m => (`PhysProof).isPrefixOf m)
  let vendoredMods := modNames.filter (fun m =>
    (`ClassicalInfo).isPrefixOf m || (`QuantumInfo).isPrefixOf m)

  -- 2. Single scan of project constants for counts, sorrys, and native_decide auxiliaries
  let mut totalProjectDecls : Nat := 0
  let mut directSorryTheorems : Array Json := #[]
  let mut directSorryDefs : Array Json := #[]
  let mut nativeAxioms : Array Json := #[]
  for (n, ci) in env.constants do
    if PhysProof.NativeCount.isGeneratedNativeAxiom env n && isPhysProofModuleConst env n then
      nativeAxioms := nativeAxioms.push <| Json.mkObj [
        ("name", toJson ((privateToUserName? n).getD n).toString),
        ("module", toJson (PhysProof.Tag.declModuleName env n))
      ]
    if isReportableDecl env n then
      totalProjectDecls := totalProjectDecls + 1
      let hasDirectSorry :=
        ci.type.hasSorry || ((ci.value? (allowOpaque := true)).map (·.hasSorry)).getD false
      if hasDirectSorry then
        let entry := Json.mkObj [
          ("decl", toJson ((privateToUserName? n).getD n).toString),
          ("module", toJson (PhysProof.Tag.declModuleName env n)),
          ("kind", toJson (constKind ci))
        ]
        match ci with
        | .thmInfo _ => directSorryTheorems := directSorryTheorems.push entry
        | .defnInfo _ => directSorryDefs := directSorryDefs.push entry
        | _ => pure ()

  -- 3. Live axioms (via LiveAxiomInventory) & transitive sorry-def carriers
  let liveAxs := PhysProof.Axioms.collectEnvPhysProofAxioms env
  let liveAxJson := liveAxs.map fun (full, short) =>
    Json.mkObj [
      ("name", toJson full.toString),
      ("shortName", toJson short),
      ("module", toJson (PhysProof.Tag.declModuleName env full))
    ]
  let (defsScanned, sorryDefNames) := PhysProof.SorryCarriers.sorryDefCarriers env

  -- 4. Headline scopes + premise probes
  let hsEntries := PhysProof.HeadlineScope.allEntries env
  let mut hsMap : Std.HashMap Name Json := {}
  let mut hsJsonArr : Array Json := #[]
  for e in hsEntries do
    let prem ← PhysProof.ProbePremises.probeDeclarationPremises e.declName
    let sig ← ppDeclSignature e.declName
    let baseObj := Json.mkObj [
      ("decl", toJson e.declName.toString),
      ("module", toJson (PhysProof.Tag.declModuleName env e.declName)),
      ("pillar", toJson e.pillar),
      ("source", toJson e.source),
      ("grade", toJson e.grade.keyword),
      ("detail", toJson e.detail),
      ("axioms", toJson e.axioms),
      ("signature", toJson sig),
      ("signals", Json.mkObj [
        ("unusedExplicitBinders", toJson (e.signals.unusedExplicitBinders.map toString)),
        ("syntacticallyVacuous", toJson e.signals.syntacticallyVacuous),
        ("cheaplyProvable", match e.signals.cheaplyProvable with | some t => toJson t | none => Json.null)
      ]),
      ("premiseProbe", prem.toJson)
    ]
    hsMap := hsMap.insert e.declName baseObj
    hsJsonArr := hsJsonArr.push baseObj

  -- 5. Tags, litRefs, tiers, and direct/reverse declaration dependency edges
  let tags := PhysProof.Tag.allTags env
  let litRefs := PhysProof.Tag.allLitRefs env
  let tiers := PhysProof.Tag.allTierEntries env
  let revMap := reverseDepsFor env (tags.map (·.declName))
  let mut tagDossiers : Array Json := #[]
  for t in tags do
    let base : Json ← t.toReportJson env
    let ci? := env.find? t.declName
    let kindStr := match ci? with | some ci => constKind ci | none => "unknown"
    let sig ← ppDeclSignature t.declName
    let deps := directProjectDeps env t.declName
    let revAll := (revMap[t.declName]?.getD #[]).qsort (· < ·)
    let matchingRefs := (litRefs.filter (·.declName == t.declName)).map (PhysProof.Tag.LitRef.toReportJson env)
    let isPropDecl ← match ci? with
      | some ci => Meta.isProp ci.type
      | none => pure false
    let premJson ← if isPropDecl then
        let rep ← PhysProof.ProbePremises.probeDeclarationPremises t.declName
        pure rep.toJson
      else
        pure Json.null
    let hsJson := hsMap[t.declName]?.getD Json.null
    let extraFields : List (String × Json) := [
      ("kind", toJson kindStr),
      ("signature", toJson sig),
      ("directDeps", toJson (deps.extract 0 (min deps.size 32))),
      ("directDepsCount", toJson deps.size),
      ("usedBy", toJson (revAll.extract 0 (min revAll.size 24))),
      ("usedByCount", toJson revAll.size),
      ("litRefs", Json.arr matchingRefs),
      ("headlineScope", hsJson),
      ("premiseProbe", premJson)
    ]
    let merged := match base with
      | Json.obj kv =>
        let orig := kv.toList
        Json.mkObj (orig ++ extraFields)
      | _ => Json.mkObj extraFields
    tagDossiers := tagDossiers.push merged

  let witnesses := PhysProof.ProbePremises.allWitnesses env
  let kpCount := (tiers.filter (·.tier == .kernelPure)).size
  let frCount := (tiers.filter (·.tier == .frontier)).size

  return Json.mkObj [
    ("leanVersion", toJson Lean.versionString),
    ("modules", Json.mkObj [
      ("physproof", toJson physMods.size),
      ("vendored", toJson vendoredMods.size)
    ]),
    ("declarations", Json.mkObj [
      ("reportableProjectDecls", toJson totalProjectDecls),
      ("defsScannedForSorry", toJson defsScanned),
      ("directSorryTheoremsCount", toJson directSorryTheorems.size),
      ("directSorryDefsCount", toJson directSorryDefs.size),
      ("transitiveSorryDefCarriersCount", toJson sorryDefNames.size),
      ("directSorryTheorems", Json.arr directSorryTheorems),
      ("directSorryDefs", Json.arr directSorryDefs),
      ("transitiveSorryDefCarriers", toJson (sorryDefNames.map toString))
    ]),
    ("axioms", Json.mkObj [
      ("liveProjectAxiomsCount", toJson liveAxs.size),
      ("nativeDecideAuxCount", toJson nativeAxioms.size),
      ("liveProjectAxioms", Json.arr liveAxJson),
      ("nativeDecideAux", Json.arr nativeAxioms)
    ]),
    ("tiers", Json.mkObj [
      ("kernelPureCount", toJson kpCount),
      ("frontierCount", toJson frCount),
      ("entries", Json.arr (tiers.map (PhysProof.Tag.TierEntry.toReportJson env)))
    ]),
    ("headlineScopes", Json.arr hsJsonArr),
    ("tagDossiers", Json.arr tagDossiers),
    ("litRefs", Json.arr (litRefs.map (PhysProof.Tag.LitRef.toReportJson env))),
    ("witnesses", Json.arr (witnesses.map PhysProof.ProbePremises.WitnessEntry.toJson))
  ]

end PhysProof.Manifest

/-- `#formalization_env_json` prints a comprehensive JSON snapshot of the live compiled
`PhysProof` environment (modules, declarations, axioms, sorrys, headline scopes, PP-XXXX tag
dossiers with pretty-printed signatures and direct dependency edges, lit_refs, and 0F5X premise
witness checks). Run after `import PhysProof`. -/
elab "#formalization_env_json" : command => do
  let j ← liftTermElabM <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <|
      PhysProof.Manifest.buildEnvManifestJson
  logInfo j.pretty
