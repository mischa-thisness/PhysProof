import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Util.AssertNoSorry
import PhysProof.Mathlib.IteratedTensor
import PhysProof.Mathlib.SymMapDescent
import PhysProof.Util.AssertNotAxiom
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ProjectScope

/-! In-House Build Queue (a.k.a. Mathlib-Debt Registry) — Registry of in-house build-queue axioms (Yang-Mills charter). Name preserved for #print axioms continuity. -/

noncomputable section

open scoped TensorProduct

namespace PhysProof.Axioms

def mathlibDebtItems : List String :=
  [
    "SymmetricPower_normedAddCommGroup_innerProductSpace",
    "ExteriorPower_normedAddCommGroup_innerProductSpace",
    "wightman_forward_tube_analyticity_axiom",
    "wightman_reconstruction_antiunitary_axiom",
    "borchers_wightman_hk_net",
    "borchers_wightman_hk_gap_transfer",
    "os_reconstruction_with_mass_gap_and_nontriviality_axiom",
    "transferMatrix_spectral_square_root_exists",
    "cubitt_perez_wolf_encoding",
    "cubitt_perez_wolf_encoding_computable",
    "cubitt_perez_wolf_encoding_halting",
    "constructive_yang_mills_existence_axiom",
    "mathlib_debt_limit_kernel_weak_star",
    "pathVelocity_coords",
    "pathVelocity_const_coords",
    "LieAlgValued1FormIsSmooth.placeholder",
    "LieAlgValued2FormIsSmooth.placeholder",
    "LieGroupRepIsSmooth.placeholder",
    "clebschGordan_equivariant_iso_inhabited_axiom",
    "finite_lattice_gap_decidable_axiom",
    "freeScalarField_separable_axiom",
    "freeScalarField_poincareRep_axiom",
    "freeScalarField_poincareRep_mul_axiom",
    "freeScalarField_poincareRep_one_axiom",
    "freeScalarField_poincareRep_unitary_axiom",
    "freeScalarField_vacuum_invariant_axiom",
    "freeScalarField_vacuum_unique_axiom",
    "freeScalarField_energyMomentumOp_axiom",
    "freeScalarField_momentum_selfAdjoint_axiom",
    "freeScalarField_spectralMeasureH_axiom",
    "freeScalarField_jointSpectralMeasure_axiom",
    "freeScalarField_spectralCondition_axiom",
    "freeScalarField_poincareRep_domain_axiom",
    "freeScalarField_covariance_axiom",
    "freeScalarField_translations_generated_axiom",
    "freeScalarField_locality_axiom",
    "baez_huerta_commutative_axiom",
    "spectralPVM_exists_axiom",
    "cameron_martin_withDensity_axiom",
    "son_simple_axiom",
    "psu_simple_axiom",
    "uniq_through_adapter",
    "minlos_extension_axiom",
  ]

def mathlibDebtCount : ℕ := mathlibDebtItems.length

def frontierResearchItems : List String :=
  [
    "BarrettCraneAmplitudeHolds.placeholder",
    "EPRLAmplitudeHolds.placeholder",
    "SpinfoamPartitionFunctionHolds.placeholder",
    "SpinfoamReggeLimitHolds.placeholder",
    "BDActionContinuumLimitHolds.placeholder",
    "CdtPhaseStructureHolds.placeholder",
    "CdtSpectralDimensionReductionHolds.placeholder",
    "SpontaneousDimensionalReductionHolds.placeholder",
    "SprinklingExpectedCountHolds.placeholder",
    "BitCountDeterminesDimensionHolds.placeholder",
    "BondIsBekenstein.placeholder",
    "HauptvermutungHolds.placeholder",
    "CheegerMullerSchraderHolds.placeholder",
    "VolumeOperatorSelfAdjointHolds.placeholder",
    "CausallyConvexM.placeholder",
    "HasCauchySurfaceP.placeholder",
    "IsGloballyHyperbolicP.placeholder",
    "ContinuumLimitImpliesPoincareHolds.placeholder",
    "WilsonActionClassicalLimitHolds.placeholder",
    "WickTwoPointCompatible.placeholder",
    "IsPerfectHaPPY.placeholder",
    "MalamentTheoremHolds.placeholder",
    "KleitmanRothschildHolds.placeholder",
    "MyrheimMeyerDimensionHolds.placeholder",
    "MyrheimMeyer2dHolds.placeholder",
    "RideoutSorkinClassificationHolds.placeholder",
    "ReggeParallelsWilsonHolds.placeholder",
    "SpinNetworkFromTriangulationHolds.placeholder",
    "SpinNetworkHolonomyHolds.placeholder",
    "SpinfoamBoundaryHolds.placeholder",
    "SpinfoamCompositionHolds.placeholder",
    "SpinfoamCosmologicalConstantHolds.placeholder",
    "MeraEntanglementAreaLawHolds.placeholder",
    "LawWithoutLawHolds.placeholder",
    "PreservesOrientationM.placeholder",
    "ItFromBitHandlesContinuousSymmetriesHolds.placeholder",
    "ElitzurTheoremHolds.placeholder",
    "FmsMechanismHolds.placeholder",
    "PatiSalamSpinIsomorphismHolds.placeholder",
    "Spin10SpinorAnomalyFreeHolds.placeholder",
    "BekensteinVerificationBoundHolds.placeholder",
    "ConnesTraceFormulaHolds.placeholder",
    "MontgomeryPairCorrelationHolds.placeholder",
    "HolographicPrincipleHolds.placeholder",
    "BoussoBoundHolds.placeholder",
    "CasiniBoundHolds.placeholder",
    "EntanglementIsGeometryHolds.placeholder",
    "VerlindeEntropicGravityHolds.placeholder",
    "HartleHawkingNoBoundaryHolds.placeholder",
    "PageWoottersMechanismHolds.placeholder",
    "WdwVsStoneHolds.placeholder",
    "PregeometryThesisHolds.placeholder",
    "BitsToGeometryHolds.placeholder",
    "GeometryToGravityHolds.placeholder",
    "GravityToMatterHolds.placeholder",
    "BootstrapHolds.placeholder",
    "UniverseBitCountBoundHolds.placeholder",
    "ConstructorRetainsAbility.placeholder",
    "riemann_hypothesis_axiom",
  ]

def frontierResearchCount : ℕ := frontierResearchItems.length

universe u

theorem symMap_descent_injective
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (n : ℕ) (a : ⨂[ℂ] (_ : Fin n), h) :
    PhysProof.symMap ℂ h n a = 0 →
    ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a :
        Sym[ℂ] (Fin n) h) = 0 :=
  PhysProof.symMap_descent_injective_addCon h n a

theorem elemMap_injective
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (a : ⨂[ℂ] (_ : Fin n), h) :
    PhysProof.elemMap ℂ h n a = 0 → a = 0 := by
  intro ha
  have : PhysProof.elemMap ℂ h n a = PhysProof.elemMap ℂ h n 0 := by
    rw [ha, map_zero]
  exact PhysProof.elemMap_injective ℂ h n this

theorem antiExtLift_injective
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (x : ⋀[ℂ]^n h) :
    PhysProof.antiExtLift ℂ h n x = 0 → x = 0 := by
  intro hx
  rw [_root_.PhysProof.antiExtLift_eq_elemMap_comp_toTensorPower] at hx
  simp only [LinearMap.coe_comp, Function.comp_apply] at hx
  have h1 : exteriorPower.toTensorPower ℂ h n x = 0 :=
    elemMap_injective h (exteriorPower.toTensorPower ℂ h n x) hx
  have h2 : exteriorPower.toTensorPower ℂ h n x = exteriorPower.toTensorPower ℂ h n 0 := by
    rw [h1, map_zero]
  exact _root_.PhysProof.toTensorPower_injective ℂ h n h2

theorem exterior_gramDet_quadForm_definite
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    {α : Type*} [Fintype α] (f : α → Fin n → h) (c : α → ℂ)
    (hQ : (∑ i : α, ∑ j : α, starRingEnd ℂ (c i) * c j *
              Matrix.det
                (Matrix.of (fun p q : Fin n => @inner ℂ h _ (f i p) (f j q)))) = 0) :
    ∑ i : α, c i • exteriorPower.ιMulti ℂ n (f i) = 0 := by
  classical
  apply antiExtLift_injective h
  rw [map_sum]
  simp_rw [map_smul, PhysProof.antiExtLift_ιMulti]
  set Y : PhysProof.IterTensor ℂ h n :=
    ∑ i : α, c i • PhysProof.antiTensor ℂ h n (f i)
  suffices hYY : @inner ℂ _ _ Y Y = 0 by
    exact inner_self_eq_zero.mp hYY
  have hYY_eq :
      @inner ℂ _ _ Y Y =
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ) *
          ∑ i : α, ∑ j : α, starRingEnd ℂ (c i) * c j *
            Matrix.det
              (Matrix.of
                (fun p q : Fin n => @inner ℂ h _ (f i p) (f j q))) := by
    change @inner ℂ _ _ (∑ i : α, c i • PhysProof.antiTensor ℂ h n (f i))
        (∑ j : α, c j • PhysProof.antiTensor ℂ h n (f j)) = _
    rw [sum_inner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right]
    rw [PhysProof.inner_antiTensor_antiTensor_eq_factorial_det]
    ring
  rw [hYY_eq, hQ, mul_zero]

theorem stepFun_tendsto_continuous_of_finite_borel_measure
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (f : ℝ → ℂ) (hf_cont : Continuous f) (_hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) :
    ∀ᵐ t ∂μ, Filter.Tendsto
      (fun n : ℕ => f ((⌊t * (2 : ℝ)^n⌋ : ℝ) / (2 : ℝ)^n))
      Filter.atTop (nhds (f t)) := by
  refine MeasureTheory.ae_of_all _ (fun t => ?_)
  refine (hf_cont.tendsto t).comp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 : ℝ) / 2^N < ε := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1/ε) h2
    refine ⟨N, ?_⟩
    have h2pow_pos : (0 : ℝ) < 2^N := pow_pos (by norm_num) N
    rw [div_lt_iff₀ h2pow_pos]
    rw [div_lt_iff₀ hε] at hN
    linarith
  refine ⟨N, fun n hn => ?_⟩
  have h2n_pos : (0 : ℝ) < (2 : ℝ)^n := pow_pos (by norm_num) n
  have hfloor_le : ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) ≤ t * (2:ℝ)^n := Int.floor_le _
  have hlt_floor : t * (2:ℝ)^n < ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hge : ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) / (2:ℝ)^n ≤ t := by
    rw [div_le_iff₀ h2n_pos]; exact hfloor_le
  have hlt : t - ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) / (2:ℝ)^n < 1 / (2:ℝ)^n := by
    have hkey : t * (2:ℝ)^n - ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) < 1 := by linarith
    have : (t - ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) / (2:ℝ)^n) * (2:ℝ)^n < 1 := by
      have heq : (t - ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) / (2:ℝ)^n) * (2:ℝ)^n
            = t * (2:ℝ)^n - ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) := by
        field_simp
      rw [heq]; exact hkey
    have : t - ((⌊t * (2:ℝ)^n⌋ : ℝ) : ℝ) / (2:ℝ)^n < 1 / (2:ℝ)^n := by
      rw [lt_div_iff₀ h2n_pos]; exact this
    exact this
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hpow_mono : (1:ℝ) / 2^n ≤ 1 / 2^N := by
    rw [one_div, one_div]
    exact inv_anti₀ (pow_pos (by norm_num) N) (pow_le_pow_right₀ (by norm_num) hn)
  linarith

noncomputable def reducedPlanckJouleSeconds : ℝ :=
  ((662607015 / 100000000) * (10 : ℝ) ^ (-34 : ℤ)) / (2 * Real.pi)

theorem reducedPlanckJouleSeconds_pos : 0 < reducedPlanckJouleSeconds := by
  unfold reducedPlanckJouleSeconds
  positivity

noncomputable def piHbarHalfJouleSeconds : ℝ :=
  (16565175375 / 10000000000) * (10 : ℝ) ^ (-34 : ℤ)

theorem pi_mul_reducedPlanck_div_two :
    Real.pi * reducedPlanckJouleSeconds / 2 = piHbarHalfJouleSeconds := by
  unfold reducedPlanckJouleSeconds piHbarHalfJouleSeconds
  field_simp [Real.pi_ne_zero]
  ring

theorem margolus_levitin_bare_positivity_yields_false
    (h : ∀ E τ : ℝ, 0 < E → 0 < τ → E * τ ≥ piHbarHalfJouleSeconds) : False := by
  have hE : (0:ℝ) < (10:ℝ) ^ (-20 : ℤ) := by positivity
  have hb := h ((10:ℝ) ^ (-20 : ℤ)) ((10:ℝ) ^ (-20 : ℤ)) hE hE
  rw [piHbarHalfJouleSeconds] at hb
  norm_num at hb

assert_no_sorry margolus_levitin_bare_positivity_yields_false
assert_pure_kernel margolus_levitin_bare_positivity_yields_false

def activeMathlibDebtItems : List String :=
  [
    "wightman_forward_tube_analyticity_axiom",
    "wightman_reconstruction_antiunitary_axiom",
    "borchers_wightman_hk_net",
    "borchers_wightman_hk_gap_transfer",
    "os_reconstruction_with_mass_gap_and_nontriviality_axiom",
    "transferMatrix_spectral_square_root_exists",
    "cubitt_perez_wolf_encoding",
    "cubitt_perez_wolf_encoding_computable",
    "cubitt_perez_wolf_encoding_halting",
    "constructive_yang_mills_existence_axiom",
    "LieAlgValued1FormIsSmooth.placeholder",
    "LieAlgValued2FormIsSmooth.placeholder",
    "uniq_through_adapter"
  ]

def retiredMathlibDebtItems : List String :=
  [
    "SymmetricPower_normedAddCommGroup_innerProductSpace",
    "ExteriorPower_normedAddCommGroup_innerProductSpace",
    "mathlib_debt_limit_kernel_weak_star",
    "pathVelocity_coords",
    "pathVelocity_const_coords",
    "LieGroupRepIsSmooth.placeholder",
    "finite_lattice_gap_decidable_axiom",
    "freeScalarField_separable_axiom",
    "freeScalarField_poincareRep_axiom",
    "freeScalarField_poincareRep_mul_axiom",
    "freeScalarField_poincareRep_one_axiom",
    "freeScalarField_poincareRep_unitary_axiom",
    "freeScalarField_vacuum_invariant_axiom",
    "freeScalarField_vacuum_unique_axiom",
    "freeScalarField_energyMomentumOp_axiom",
    "freeScalarField_momentum_selfAdjoint_axiom",
    "freeScalarField_spectralMeasureH_axiom",
    "freeScalarField_jointSpectralMeasure_axiom",
    "freeScalarField_spectralCondition_axiom",
    "freeScalarField_poincareRep_domain_axiom",
    "freeScalarField_covariance_axiom",
    "freeScalarField_translations_generated_axiom",
    "freeScalarField_locality_axiom",
    "clebschGordan_equivariant_iso_inhabited_axiom",
    "baez_huerta_commutative_axiom",
    "spectralPVM_exists_axiom",
    "cameron_martin_withDensity_axiom",
    "son_simple_axiom",
    "psu_simple_axiom",
    "minlos_extension_axiom"
  ]

def activeMathlibDebtCount : ℕ := activeMathlibDebtItems.length

def retiredMathlibDebtCount : ℕ := retiredMathlibDebtItems.length

theorem activeMathlibDebtCount_eq : activeMathlibDebtCount = 13 := rfl

theorem retiredMathlibDebtItems_length : retiredMathlibDebtItems.length = 30 := rfl

theorem retiredMathlibDebtCount_eq : retiredMathlibDebtCount = 30 := rfl

theorem mathlibDebtCount_eq : mathlibDebtCount = 43 := rfl

theorem active_add_retired_eq_mathlibDebtCount :
    activeMathlibDebtItems.length + retiredMathlibDebtItems.length = mathlibDebtCount := rfl

theorem active_retired_list_disjoint :
    ∀ s ∈ activeMathlibDebtItems, s ∉ retiredMathlibDebtItems := by decide

theorem active_retired_disjoint :
    List.Disjoint activeMathlibDebtItems retiredMathlibDebtItems :=
  fun s ha hr => active_retired_list_disjoint s ha hr

theorem activeMathlibDebtItems_subset :
    activeMathlibDebtItems ⊆ mathlibDebtItems := by decide

theorem retiredMathlibDebtItems_subset :
    retiredMathlibDebtItems ⊆ mathlibDebtItems := by decide

theorem mathlibDebtItems_subset_active_append_retired :
    mathlibDebtItems ⊆ activeMathlibDebtItems ++ retiredMathlibDebtItems := by decide

theorem mem_mathlibDebtItems_iff_active_or_retired (s : String) :
    s ∈ mathlibDebtItems ↔ s ∈ activeMathlibDebtItems ∨ s ∈ retiredMathlibDebtItems :=
  ⟨fun h => List.mem_append.mp (mathlibDebtItems_subset_active_append_retired h),
   fun h => h.elim (fun ha => activeMathlibDebtItems_subset ha)
     (fun hr => retiredMathlibDebtItems_subset hr)⟩

example : activeMathlibDebtCount = 13 := activeMathlibDebtCount_eq
example : retiredMathlibDebtItems.length = 30 := retiredMathlibDebtItems_length
example : activeMathlibDebtItems.length + retiredMathlibDebtItems.length = mathlibDebtCount :=
  active_add_retired_eq_mathlibDebtCount

assert_pure_kernel activeMathlibDebtItems
assert_pure_kernel retiredMathlibDebtItems
assert_pure_kernel activeMathlibDebtCount
assert_pure_kernel retiredMathlibDebtCount
assert_pure_kernel activeMathlibDebtCount_eq
assert_pure_kernel retiredMathlibDebtItems_length
assert_pure_kernel retiredMathlibDebtCount_eq
assert_pure_kernel mathlibDebtCount_eq
assert_pure_kernel active_add_retired_eq_mathlibDebtCount
assert_pure_kernel active_retired_list_disjoint
assert_pure_kernel active_retired_disjoint
assert_pure_kernel activeMathlibDebtItems_subset
assert_pure_kernel retiredMathlibDebtItems_subset
assert_pure_kernel mathlibDebtItems_subset_active_append_retired
assert_pure_kernel mem_mathlibDebtItems_iff_active_or_retired

run_elab do
  let env ← Lean.getEnv
  let mut localOrImportedAxioms : Array Lean.Name := #[]
  let mut retiredStillAxiom : Array Lean.Name := #[]
  for (name, cinfo) in env.constants do
    if let .axiomInfo _ := cinfo then
      if PhysProof.ProjectScope.isPhysProofModuleDecl env name then
        let u := (Lean.privateToUserName? name).getD name
        let short := match u.eraseMacroScopes with
          | .str (.str _ parent) "placeholder" => s!"{parent}.placeholder"
          | .str (.str _ "IsDefEq") child => s!"IsDefEq.{child}"
          | .str _ s => s
          | _ => u.toString
        if retiredMathlibDebtItems.contains short then
          retiredStillAxiom := retiredStillAxiom.push u
        if env.getModuleIdxFor? name == none || !activeMathlibDebtItems.contains short then
          localOrImportedAxioms := localOrImportedAxioms.push u
  unless retiredStillAxiom.isEmpty do
    throwError m!"MathLibDebt env check failed: retired entries still declared as \
      axioms: {retiredStillAxiom.toList}"
  unless localOrImportedAxioms.isEmpty do
    throwError m!"MathLibDebt env check failed: unexpected local/L0-imported \
      PhysProof axioms: {localOrImportedAxioms.toList}"

end PhysProof.Axioms
