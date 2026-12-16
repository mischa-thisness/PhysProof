import Lean.Util.CollectAxioms
import PhysProof.Axioms.MathLibDebt
import PhysProof.Axioms.DegenerateStatements
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.AssertNativeCount
import PhysProof.Util.ProjectScope

/-! Complete Live Axiom Inventory — Kernel-checked partition of all 79 live project axioms (13 Mathlib debt, 54 frontier research, 12 unlisted), 0 vendored axioms, and 24 confined native-evaluation axioms. -/

namespace PhysProof.Axioms

def constructiveQftUnlistedAxioms : List String :=
  [ "OSHamiltonian_axiom",
    "mathlib_debt_limit_cluster_decomposition",
    "mathlib_debt_limit_temperedness"
  ]

def lieGutUnlistedAxioms : List String :=
  [ "compact_simple_classification"
  ]

def gaugePrivateUnlistedAxioms : List String :=
  [ "gribov_no_global_gauge_axiom"
  ]

def metatheoryUnlistedAxioms : List String :=
  [ "IsDefEq.uniq",
    "typeCheck_sound",
    "correspondence_falsifier_specified_to_H1",
    "correspondence_falsifier_axiom_discharged_to_H2"
  ]

def foundationsUnlistedAxioms : List String :=
  [ "order_plus_number_eq_geometry",
    "bekenstein_constrains_causet_size",
    "strong_qd_implies_approx_sbs"
  ]

def unlistedLiveAxiomItems : List String :=
  [
    "OSHamiltonian_axiom",
    "mathlib_debt_limit_cluster_decomposition",
    "mathlib_debt_limit_temperedness",
    "compact_simple_classification",
    "gribov_no_global_gauge_axiom",
    "IsDefEq.uniq",
    "typeCheck_sound",
    "correspondence_falsifier_specified_to_H1",
    "correspondence_falsifier_axiom_discharged_to_H2",
    "order_plus_number_eq_geometry",
    "bekenstein_constrains_causet_size",
    "strong_qd_implies_approx_sbs"
  ]

def unlistedLiveAxiomCount : ℕ := unlistedLiveAxiomItems.length

abbrev frontierResearchAxiomNames : List String := frontierResearchItems

def retiredFrontierResearchItems : List String :=
  [ "MyrheimMeyer2dHolds.placeholder",
    "Spin10SpinorAnomalyFreeHolds.placeholder",
    "WilsonActionClassicalLimitHolds.placeholder",
    "IsPerfectHaPPY.placeholder",
    "HasCauchySurfaceP.placeholder" ]

def activeFrontierResearchItems : List String :=
  frontierResearchItems.filter (fun name => !retiredFrontierResearchItems.contains name)

def allLiveAxiomItems : List String :=
  activeMathlibDebtItems ++ activeFrontierResearchItems ++ unlistedLiveAxiomItems

def allLiveAxiomCount : ℕ := allLiveAxiomItems.length

theorem unlistedLiveAxiomItems_eq_categories :
    unlistedLiveAxiomItems =
      constructiveQftUnlistedAxioms ++
      lieGutUnlistedAxioms ++
      gaugePrivateUnlistedAxioms ++
      metatheoryUnlistedAxioms ++
      foundationsUnlistedAxioms := by
  decide

theorem unlistedLiveAxiomCount_eq : unlistedLiveAxiomCount = 12 := by
  decide

theorem unlistedLiveAxiomItems_category_lengths :
    constructiveQftUnlistedAxioms.length = 3 ∧
    lieGutUnlistedAxioms.length = 1 ∧
    gaugePrivateUnlistedAxioms.length = 1 ∧
    metatheoryUnlistedAxioms.length = 4 ∧
    foundationsUnlistedAxioms.length = 3 := by
  decide

theorem unlistedLiveAxiomItems_nodup : unlistedLiveAxiomItems.Nodup := by
  decide

theorem activeMathlibDebtItems_nodup : activeMathlibDebtItems.Nodup := by
  decide

theorem frontierResearchAxiomNames_nodup : frontierResearchAxiomNames.Nodup := by
  decide

theorem retiredFrontierResearchItems_nodup : retiredFrontierResearchItems.Nodup := by
  decide

theorem activeFrontierResearchItems_length : activeFrontierResearchItems.length = 54 := by
  decide

theorem retiredFrontierResearchItems_length : retiredFrontierResearchItems.length = 5 := by
  decide

theorem retiredFrontierResearchItems_sub_frontier :
    ∀ x ∈ retiredFrontierResearchItems, x ∈ frontierResearchAxiomNames := by
  decide

theorem frontierResearchItems_partition (x : String) :
    x ∈ frontierResearchAxiomNames ↔
      (x ∈ activeFrontierResearchItems ∨ x ∈ retiredFrontierResearchItems) := by
  constructor
  · intro hx
    by_cases hr : x ∈ retiredFrontierResearchItems
    · exact Or.inr hr
    · left
      simp [activeFrontierResearchItems, hx, hr]
  · rintro (ha | hr)
    · simp only [activeFrontierResearchItems, List.mem_filter] at ha
      exact ha.1
    · exact retiredFrontierResearchItems_sub_frontier x hr

theorem active_retired_frontier_disjoint :
    List.Disjoint activeFrontierResearchItems retiredFrontierResearchItems := by
  rw [List.Disjoint]; decide

theorem disjoint_unlisted_activeMathlibDebt :
    List.Disjoint unlistedLiveAxiomItems activeMathlibDebtItems := by
  rw [List.Disjoint]; decide

theorem disjoint_unlisted_mathlibDebtAll :
    List.Disjoint unlistedLiveAxiomItems mathlibDebtItems := by
  rw [List.Disjoint]; decide

theorem disjoint_unlisted_frontierResearch :
    List.Disjoint unlistedLiveAxiomItems frontierResearchAxiomNames := by
  rw [List.Disjoint]; decide

theorem disjoint_unlisted_activeFrontierResearch :
    List.Disjoint unlistedLiveAxiomItems activeFrontierResearchItems := by
  rw [List.Disjoint]; decide

theorem disjoint_activeMathlibDebt_frontierResearch :
    List.Disjoint activeMathlibDebtItems frontierResearchAxiomNames := by
  rw [List.Disjoint]; decide

theorem allLiveAxiomCount_eq : allLiveAxiomCount = 79 := by
  decide

theorem allLiveAxiomItems_nodup : allLiveAxiomItems.Nodup := by
  decide

theorem degenerateStatementItems_subset_allLive :
    ∀ x ∈ degenerateStatementItems, x ∈ allLiveAxiomItems := by
  decide

theorem degenerateStatementItems_stratum_counts :
    degenerateStatementItems.length = 9 ∧
    (degenerateStatementItems.filter (· ∈ activeMathlibDebtItems)).length = 4 ∧
    (degenerateStatementItems.filter (· ∈ activeFrontierResearchItems)).length = 0 ∧
    (degenerateStatementItems.filter (· ∈ unlistedLiveAxiomItems)).length = 5 := by
  decide

example : "gribov_no_global_gauge_axiom" ∈ unlistedLiveAxiomItems := by decide
example : "OSHamiltonian_axiom" ∈ unlistedLiveAxiomItems := by decide
example : "riemann_hypothesis_axiom" ∈ activeFrontierResearchItems := by decide
example : "MyrheimMeyer2dHolds.placeholder" ∉ activeFrontierResearchItems := by decide
example :
    activeMathlibDebtItems.length +
      activeFrontierResearchItems.length +
      unlistedLiveAxiomItems.length = allLiveAxiomCount := by
  decide

end PhysProof.Axioms

namespace PhysProof.Axioms
assert_no_sorry unlistedLiveAxiomItems
assert_no_sorry allLiveAxiomItems
assert_no_sorry unlistedLiveAxiomItems_eq_categories
assert_no_sorry unlistedLiveAxiomCount_eq
assert_no_sorry unlistedLiveAxiomItems_category_lengths
assert_no_sorry unlistedLiveAxiomItems_nodup
assert_no_sorry activeMathlibDebtItems_nodup
assert_no_sorry frontierResearchAxiomNames_nodup
assert_no_sorry activeFrontierResearchItems_length
assert_no_sorry frontierResearchItems_partition
assert_no_sorry active_retired_frontier_disjoint
assert_no_sorry disjoint_unlisted_activeMathlibDebt
assert_no_sorry disjoint_unlisted_mathlibDebtAll
assert_no_sorry disjoint_unlisted_frontierResearch
assert_no_sorry disjoint_unlisted_activeFrontierResearch
assert_no_sorry disjoint_activeMathlibDebt_frontierResearch
assert_no_sorry allLiveAxiomCount_eq
assert_no_sorry allLiveAxiomItems_nodup
assert_no_sorry degenerateStatementItems_subset_allLive
assert_no_sorry degenerateStatementItems_stratum_counts

assert_pure_kernel unlistedLiveAxiomItems_eq_categories
assert_pure_kernel unlistedLiveAxiomCount_eq
assert_pure_kernel unlistedLiveAxiomItems_category_lengths
assert_pure_kernel unlistedLiveAxiomItems_nodup
assert_pure_kernel activeMathlibDebtItems_nodup
assert_pure_kernel frontierResearchAxiomNames_nodup
assert_pure_kernel activeFrontierResearchItems_length
assert_pure_kernel frontierResearchItems_partition
assert_pure_kernel active_retired_frontier_disjoint
assert_pure_kernel disjoint_unlisted_activeMathlibDebt
assert_pure_kernel disjoint_unlisted_mathlibDebtAll
assert_pure_kernel disjoint_unlisted_frontierResearch
assert_pure_kernel disjoint_unlisted_activeFrontierResearch
assert_pure_kernel disjoint_activeMathlibDebt_frontierResearch
assert_pure_kernel allLiveAxiomCount_eq
assert_pure_kernel allLiveAxiomItems_nodup
assert_pure_kernel degenerateStatementItems_subset_allLive
assert_pure_kernel degenerateStatementItems_stratum_counts

def canonShortAxiomName (n : Lean.Name) : String :=
  let u := (Lean.privateToUserName? n).getD n |>.eraseMacroScopes
  match u with
  | .str (.str _ parent) "placeholder" => s!"{parent}.placeholder"
  | .str (.str _ "IsDefEq") child => s!"IsDefEq.{child}"
  | .str _ s => s
  | _ => u.toString

def collectEnvPhysProofAxioms (env : Lean.Environment) : Array (Lean.Name × String) := Id.run do
  let env := env.setExporting false
  let mut acc : Array (Lean.Name × String) := #[]
  for (name, cinfo) in env.checked.get.constants do
    if let .axiomInfo _ := cinfo then
      if !PhysProof.NativeCount.isGeneratedNativeAxiom env name then
        if PhysProof.ProjectScope.isPhysProofModuleDecl env name then
          let u := (Lean.privateToUserName? name).getD name
          acc := acc.push (u, canonShortAxiomName name)
  return acc

elab "assert_imported_axioms_in_live_inventory" : command => do
  let env ← Lean.getEnv
  let envAxioms := collectEnvPhysProofAxioms env
  let retiredAll := retiredMathlibDebtItems ++ retiredFrontierResearchItems
  let mut retiredFound : Array String := #[]
  let mut unlistedInEnv : Array String := #[]
  for (fullName, shortName) in envAxioms do
    if retiredAll.contains shortName then
      retiredFound := retiredFound.push s!"{shortName} ({fullName})"
    if !allLiveAxiomItems.contains shortName then
      unlistedInEnv := unlistedInEnv.push s!"{shortName} ({fullName})"
  unless retiredFound.isEmpty do
    Lean.throwError
      m!"assert_imported_axioms_in_live_inventory failed: retired axiom(s) still declared as \
       `axiom` in environment: {retiredFound.toList}"
  unless unlistedInEnv.isEmpty do
    Lean.throwError
      m!"assert_imported_axioms_in_live_inventory failed: `PhysProof.*` axiom(s) in \
       environment missing from `allLiveAxiomItems`: {unlistedInEnv.toList}"

private def verifyFullLiveAxiomInventorySync : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let envAxioms := collectEnvPhysProofAxioms env
  let envShorts := envAxioms.map Prod.snd
  let retiredAll := retiredMathlibDebtItems ++ retiredFrontierResearchItems
  let mut retiredFound : Array String := #[]
  let mut missingFromInventory : Array String := #[]
  for (fullName, shortName) in envAxioms do
    if retiredAll.contains shortName then
      retiredFound := retiredFound.push s!"{shortName} ({fullName})"
    if !allLiveAxiomItems.contains shortName then
      missingFromInventory := missingFromInventory.push s!"{shortName} ({fullName})"
  let staleDebt := activeMathlibDebtItems.filter fun s => !envShorts.contains s
  let staleFrontier := activeFrontierResearchItems.filter fun s => !envShorts.contains s
  let staleUnlisted := unlistedLiveAxiomItems.filter fun s => !envShorts.contains s
  let mut dupEnv : Array String := #[]
  let sortedEnv := envShorts.qsort (· < ·)
  for i in [:sortedEnv.size] do
    if i + 1 < sortedEnv.size && sortedEnv[i]! == sortedEnv[i + 1]! then
      dupEnv := dupEnv.push sortedEnv[i]!
  unless retiredFound.isEmpty do
    Lean.throwError
      m!"LiveAxiomInventory sync failed: retired entry/entries still declared as `axiom`: \
       {retiredFound.toList}"
  unless missingFromInventory.isEmpty do
    Lean.throwError
      m!"LiveAxiomInventory sync failed: environment `PhysProof.*` axiom(s) missing from \
       `allLiveAxiomItems`: {missingFromInventory.toList}"
  unless staleDebt.isEmpty && staleFrontier.isEmpty && staleUnlisted.isEmpty do
    Lean.throwError
      m!"LiveAxiomInventory sync failed: inventory entries not found as live `axiom`s in \
       environment — activeMathlibDebtItems: {staleDebt}, \
       activeFrontierResearchItems: {staleFrontier}, \
       unlistedLiveAxiomItems: {staleUnlisted}"
  unless dupEnv.isEmpty && envAxioms.size == allLiveAxiomItems.length do
    Lean.throwError
      m!"LiveAxiomInventory sync failed: expected {allLiveAxiomItems.length} distinct \
       `PhysProof.*` axioms, found {envAxioms.size} (duplicates: {dupEnv.toList})"

elab "assert_live_axiom_inventory_matches_env" : command =>
  verifyFullLiveAxiomInventorySync

elab "assert_live_axiom_inventory_synced" : command =>
  verifyFullLiveAxiomInventorySync

def vendoredLiveAxiomItems : List String := []

def collectEnvVendoredAxioms (env : Lean.Environment) : Array String := Id.run do
  let env := env.setExporting false
  let mut acc : Array String := #[]
  for (name, cinfo) in env.checked.get.constants do
    if let .axiomInfo _ := cinfo then
      if !PhysProof.NativeCount.isGeneratedNativeAxiom env name then
        if PhysProof.ProjectScope.isVendoredModuleDecl env name then
          acc := acc.push ((Lean.privateToUserName? name).getD name).toString
  return acc.qsort (· < ·)

elab "assert_vendored_axiom_inventory_matches_env" : command => do
  let found := collectEnvVendoredAxioms (← Lean.getEnv)
  let unlisted := found.filter fun s => !vendoredLiveAxiomItems.contains s
  let stale := vendoredLiveAxiomItems.filter fun s => !found.contains s
  unless unlisted.isEmpty do
    Lean.throwError
      m!"assert_vendored_axiom_inventory_matches_env failed: vendored axiom(s) missing from \
       `vendoredLiveAxiomItems`: {unlisted.toList}"
  unless stale.isEmpty do
    Lean.throwError
      m!"assert_vendored_axiom_inventory_matches_env failed: `vendoredLiveAxiomItems` lists \
       name(s) that are not axioms of a vendored module in this environment: {stale}"

private partial def constReachesSorryKenv (findConst : Lean.Name → Option Lean.ConstantInfo)
    (c : Lean.Name) : StateM (Std.HashMap Lean.Name Bool) Bool := do
  if c == ``sorryAx then
    return true
  if let some b := (← get)[c]? then
    return b
  modify (·.insert c false)
  let r ←
    match findConst c with
    | none => pure false
    | some ci =>
      let v? := ci.value? (allowOpaque := true)
      if ci.type.hasSorry || (v?.map (·.hasSorry)).getD false then
        pure true
      else
        let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
        used.anyM (constReachesSorryKenv findConst)
  modify (·.insert c r)
  return r

private def constantInfoReachesSorryKenv (findConst : Lean.Name → Option Lean.ConstantInfo)
    (ci : Lean.ConstantInfo) : StateM (Std.HashMap Lean.Name Bool) Bool := do
  if ci.name == ``sorryAx then
    return true
  let v? := ci.value? (allowOpaque := true)
  if ci.type.hasSorry || (v?.map (·.hasSorry)).getD false then
    return true
  let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
  used.anyM (constReachesSorryKenv findConst)

private def checkVendoredRootZeroSorry (root : Lean.Name) (cmdName label : String) :
    Lean.Elab.Command.CommandElabM Unit := do
  let origEnv ← Lean.getEnv
  if origEnv.header.isModule then
    Lean.throwError
      m!"{cmdName} failed: cannot verify `{root}` ({label}) from inside a `module` file without \
       private `.olean.private` visibility"
  let env := origEnv.setExporting false
  let kenv := env.checked.get
  let targetMods := env.header.moduleNames.map (fun m => m.getRoot == root)
  let mainInRoot := env.header.mainModule.getRoot == root
  let sorryDecls : Array Lean.Name := Id.run <|
    (StateT.run' (s := ({} : Std.HashMap Lean.Name Bool)) do
      let mut sorrySet : Lean.NameSet := {}
      let mut out : Array Lean.Name := #[]
      for (name, ci) in kenv.constants do
        let inRoot :=
          match env.getModuleIdxFor? name with
          | some idx => targetMods[idx.toNat]?.getD false
          | none => mainInRoot
        if inRoot then
          if ← constReachesSorryKenv kenv.find? name then
            if !sorrySet.contains name then
              sorrySet := sorrySet.insert name
              out := out.push name
          else if ← constantInfoReachesSorryKenv kenv.find? ci then
            if !sorrySet.contains name then
              sorrySet := sorrySet.insert name
              out := out.push name
      for idx in [:env.header.moduleNames.size] do
        if targetMods[idx]! then
          let mdata := env.header.moduleData[idx]!
          for ci in mdata.constants do
            let alreadyCovered :=
              match env.getModuleIdxFor? ci.name with
              | some ownerIdx => ownerIdx.toNat == idx && (kenv.find? ci.name).isSome
              | none => false
            if !alreadyCovered then
              if ← constantInfoReachesSorryKenv kenv.find? ci then
                if !sorrySet.contains ci.name then
                  sorrySet := sorrySet.insert ci.name
                  out := out.push ci.name
      return out)
  unless sorryDecls.isEmpty do
    let sorted := sorryDecls.qsort (fun a b => a.toString < b.toString)
    Lean.throwError
      m!"{cmdName} failed: `{root}` ({label}) must remain 0-sorry, found: {sorted.toList}"

elab "assert_vendored_elliptic_pde_zero_sorry" : command =>
  checkVendoredRootZeroSorry `EllipticPdes "assert_vendored_elliptic_pde_zero_sorry"
    "`vendor/elliptic-pde/`"

elab "assert_vendored_openai_pi_exponent_zero_sorry" : command =>
  checkVendoredRootZeroSorry `OAI "assert_vendored_openai_pi_exponent_zero_sorry"
    "`vendor/openai-pi-exponent/`, `vendor/openai-math/`"

def pinnedNativeAxiomCounts : Array (Lean.Name × Nat) := #[
  (`PhysProof.Foundations.ItFromBit.GapCorrectnessComputation, 2),
  (`PhysProof.Foundations.ItFromBit.GapCorrectnessFrames, 5),
  (`PhysProof.Foundations.ItFromBit.GapCorrectnessStructureNative, 7),
  (`PhysProof.Foundations.ItFromBit.GapCorrectnessStructurePhase6, 1),
  (`PhysProof.Foundations.ItFromBit.GapCorrectnessStructurePhases14, 1),
  (`PhysProof.Foundations.ItFromBit.GapCorrectnessStructureScanBody, 8)
]

private def isBvDecideNativeAxiom (n : Lean.Name) : Bool :=
  match n.components.reverse with
  | _ :: tactic :: native :: _ => native == `_native && tactic == `bv_decide
  | _ => false

private def isGeneratedNativeAxiomShape (env : Lean.Environment) (n : Lean.Name)
    (ci : Lean.ConstantInfo) : Bool :=
  match ci with
  | .axiomInfo _ =>
    PhysProof.NativeCount.isGeneratedNativeAxiom env n ||
      match n.components.reverse with
      | ax :: tactic :: native :: _ =>
        native == `_native && PhysProof.NativeCount.isAxSuffix ax &&
          (tactic == `native_decide || tactic == `decide || tactic == `bv_decide)
      | _ => false
  | _ => false

private def directCompilerTrustConsts : List Lean.Name :=
  [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

private def exprUsesDirectCompilerTrust (e : Lean.Expr) : Bool :=
  e.getUsedConstants.any fun c => directCompilerTrustConsts.contains c

private partial def constReachesDirectTrustKenv
    (findConst : Lean.Name → Option Lean.ConstantInfo) (c : Lean.Name) :
    StateM (Std.HashMap Lean.Name Bool) Bool := do
  if directCompilerTrustConsts.contains c then
    return true
  if let some b := (← get)[c]? then
    return b
  modify (·.insert c false)
  let r ←
    match findConst c with
    | none => pure false
    | some ci =>
      let v? := ci.value? (allowOpaque := true)
      if exprUsesDirectCompilerTrust ci.type ||
          (v?.map exprUsesDirectCompilerTrust).getD false then
        pure true
      else
        let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
        used.anyM (constReachesDirectTrustKenv findConst)
  modify (·.insert c r)
  return r

private def constantInfoReachesDirectTrustKenv
    (findConst : Lean.Name → Option Lean.ConstantInfo)
    (ci : Lean.ConstantInfo) : StateM (Std.HashMap Lean.Name Bool) Bool := do
  if directCompilerTrustConsts.contains ci.name then
    return true
  let v? := ci.value? (allowOpaque := true)
  if exprUsesDirectCompilerTrust ci.type ||
      (v?.map exprUsesDirectCompilerTrust).getD false then
    return true
  let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
  used.anyM (constReachesDirectTrustKenv findConst)

private structure NativeAxiomScan where
  nativeByMod : Std.HashMap Lean.Name Nat := {}
  nativeTotal : Nat := 0
  bvNativeFound : Array Lean.Name := #[]
  directTrustFound : Array Lean.Name := #[]

private def scanProjectNativeAxioms (env : Lean.Environment) : NativeAxiomScan := Id.run <|
  (StateT.run' (s := ({} : Std.HashMap Lean.Name Bool)) do
    let env := env.setExporting false
    let kenv := env.checked.get
    let mut nativeByMod : Std.HashMap Lean.Name Nat := {}
    let mut nativeTotal : Nat := 0
    let mut bvNativeFound : Array Lean.Name := #[]
    let mut directTrustFound : Array Lean.Name := #[]
    let mut seen : Lean.NameSet := {}
    for (n, ci) in kenv.constants do
      let modName :=
        match env.getModuleIdxFor? n with
        | some idx => env.header.moduleNames[idx.toNat]!
        | none => env.header.mainModule
      if PhysProof.ProjectScope.projectModuleRoots.contains modName.getRoot then
        seen := seen.insert n
        if ← constReachesDirectTrustKenv kenv.find? n then
          directTrustFound := directTrustFound.push n
        if isGeneratedNativeAxiomShape env n ci then
          nativeTotal := nativeTotal + 1
          nativeByMod := nativeByMod.insert modName ((nativeByMod[modName]?.getD 0) + 1)
          if isBvDecideNativeAxiom n then
            bvNativeFound := bvNativeFound.push n
    for idx in [:env.header.moduleNames.size] do
      let modName := env.header.moduleNames[idx]!
      if PhysProof.ProjectScope.projectModuleRoots.contains modName.getRoot then
        let mdata := env.header.moduleData[idx]!
        for ci in mdata.constants do
          let alreadyCovered :=
            seen.contains ci.name &&
              match env.getModuleIdxFor? ci.name with
              | some ownerIdx => ownerIdx.toNat == idx
              | none => false
          if !alreadyCovered then
            if ← constantInfoReachesDirectTrustKenv kenv.find? ci then
              directTrustFound := directTrustFound.push ci.name
            if isGeneratedNativeAxiomShape env ci.name ci then
              nativeTotal := nativeTotal + 1
              nativeByMod := nativeByMod.insert modName ((nativeByMod[modName]?.getD 0) + 1)
              if isBvDecideNativeAxiom ci.name then
                bvNativeFound := bvNativeFound.push ci.name
    return { nativeByMod, nativeTotal, bvNativeFound, directTrustFound })

elab "assert_native_axioms_confined" : command => do
  let env ← Lean.getEnv
  if env.header.isModule then
    Lean.throwError
      "assert_native_axioms_confined failed: cannot run inside a `module` file without \
       private visibility"
  let scan := scanProjectNativeAxioms env
  unless scan.bvNativeFound.isEmpty do
    Lean.throwError
      m!"assert_native_axioms_confined failed: forbidden `bv_decide` native axiom(s) found: \
       {scan.bvNativeFound.toList}"
  unless scan.directTrustFound.isEmpty do
    Lean.throwError
      m!"assert_native_axioms_confined failed: forbidden direct compiler-trust constant \
       reference (`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`) in: \
       {scan.directTrustFound.toList}"
  let foundPairs := scan.nativeByMod.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let pinnedPairs := pinnedNativeAxiomCounts.qsort (fun a b => a.1.toString < b.1.toString)
  let pinnedTotal := pinnedPairs.foldl (fun acc p => acc + p.2) 0
  unless foundPairs == pinnedPairs && scan.nativeTotal == pinnedTotal do
    Lean.throwError
      m!"assert_native_axioms_confined failed: generated native axioms \
       (total={scan.nativeTotal}, pinned={pinnedTotal}) drifted — found: {foundPairs.toList}; \
       pinned: {pinnedPairs.toList}"

elab "assert_shard_zero_native_axioms" : command => do
  let env ← Lean.getEnv
  if env.header.isModule then
    Lean.throwError
      "assert_shard_zero_native_axioms failed: cannot run inside a `module` file without \
       private visibility"
  let scan := scanProjectNativeAxioms env
  unless scan.bvNativeFound.isEmpty do
    Lean.throwError
      m!"assert_shard_zero_native_axioms failed: forbidden `bv_decide` native axiom(s) found: \
       {scan.bvNativeFound.toList}"
  unless scan.directTrustFound.isEmpty do
    Lean.throwError
      m!"assert_shard_zero_native_axioms failed: forbidden direct compiler-trust constant \
       reference (`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`) in: \
       {scan.directTrustFound.toList}"
  unless scan.nativeTotal == 0 do
    let foundPairs := scan.nativeByMod.toArray.qsort (fun a b => a.1.toString < b.1.toString)
    Lean.throwError
      m!"assert_shard_zero_native_axioms failed: sharded verification root must have 0 \
       generated native axioms, found {scan.nativeTotal} across: {foundPairs.toList}"

assert_imported_axioms_in_live_inventory

end PhysProof.Axioms
