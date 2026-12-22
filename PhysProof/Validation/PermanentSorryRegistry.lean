module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Permanent Sorry Registry — Permanent-by-design and honest-gap sorry module registry with compile-time validation. -/

@[expose] public section

namespace PhysProof.Validation

meta def permanentSorryModules : List Lean.Name := [
  `PhysProof.Foundations.Awareness.Sun,
  `PhysProof.Foundations.Cognition.AwarenessBridge,
  `PhysProof.Foundations.InformationThermodynamics.GaiaSimulation,
  `PhysProof.Foundations.Metatheory.ChiangTest,
  `PhysProof.Foundations.Metatheory.CompressionIntelligence,
  `PhysProof.Foundations.Metatheory.GlobalWorkspace,
  `PhysProof.Foundations.Metatheory.HonestGaps,
  `PhysProof.Foundations.Metatheory.LanguageOfThought,
  `PhysProof.Foundations.Metatheory.PvsNPCompiled,
  `PhysProof.Foundations.Metatheory.SheafOfSorries,
  `PhysProof.Foundations.Metatheory.TaoICM,
  `PhysProof.Foundations.Metatheory.TegmarkIPAM
]

end PhysProof.Validation

end

public meta section

namespace PhysProof.Validation

open Lean Elab Command

elab "assert_permanent_sorry_registry_valid" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut seen : Std.HashSet Name := {}
  let mut dups : Array Name := #[]
  let mut missing : Array Name := #[]
  for m in permanentSorryModules do
    if seen.contains m then
      dups := dups.push m
    else
      seen := seen.insert m
    unless mods.contains m do
      missing := missing.push m
  unless dups.isEmpty do
    throwError "assert_permanent_sorry_registry_valid failed: duplicate module(s): {dups.toList}"
  unless missing.isEmpty do
    throwError "assert_permanent_sorry_registry_valid failed: module(s) not in \
      imported environment: {missing.toList}"
  let mut withSorry : Std.HashSet Name := {}
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if let some m := mods[idx.toNat]? then
        if seen.contains m then
          let valSorry := ((ci.value? (allowOpaque := true)).map (·.hasSorry)).getD false
          let axSorry ←
            if env.header.isModule && !valSorry && !ci.type.hasSorry then
              match ci with
              | .axiomInfo _ | .thmInfo _ =>
                pure ((← liftCoreM <| Lean.collectAxioms n).contains ``sorryAx)
              | _ => pure false
            else pure false
          if ci.type.hasSorry || valSorry || axSorry then
            withSorry := withSorry.insert m
  let discharged := permanentSorryModules.filter (fun m => !withSorry.contains m)
  unless discharged.isEmpty do
    throwError "assert_permanent_sorry_registry_valid failed: registered permanent-sorry module(s) \
      no longer carry any direct `sorry`: {discharged}"

end PhysProof.Validation

end
