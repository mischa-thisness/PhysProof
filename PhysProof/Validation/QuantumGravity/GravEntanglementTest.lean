import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.QuantumGravity.BekensteinTest
import PhysProof.Validation.FundamentalConstantsTest
import Mathlib.Util.AssertNoSorry

/-! Gravitationally-Induced Entanglement (BMV) — proposed witness — The Bose-Marletto-Vedral (BMV) tabletop proposal — two ~10^-14 kg masses held in spatial superposition. -/

set_option linter.style.longLine false

namespace PhysProof

def bmv_test_mass : Measurement where
  experimentName := "BMV test mass (PROPOSAL — not yet performed)"
  source := "Bose et al., PRL 119, 240401 (2017) — PROPOSAL"
  doi := "10.1103/PhysRevLett.119.240401"
  year := 2017
  value := 1
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.mass_

def bmv_superposition_separation : Measurement where
  experimentName := "BMV superposition separation (PROPOSAL)"
  source := "Bose et al., PRL 119, 240401 (2017) — PROPOSAL"
  doi := "10.1103/PhysRevLett.119.240401"
  year := 2017
  value := 250
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.length_

def bmv_required_coherence_time : Measurement where
  experimentName := "BMV required coherence time (PROPOSAL)"
  source := "Bose et al., PRL 119, 240401 (2017) — PROPOSAL"
  doi := "10.1103/PhysRevLett.119.240401"
  year := 2017
  value := 2
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.time_

def bmv_accumulated_entangling_phase : Measurement where
  experimentName := "BMV accumulated entangling phase (PROPOSAL)"
  source := "Bose et al., PRL 119, 240401 (2017) — PROPOSAL"
  doi := "10.1103/PhysRevLett.119.240401"
  year := 2017
  value := 1
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem bmv_accumulated_entangling_phase_value :
    (bmv_accumulated_entangling_phase.value : ℝ) = 1 := by
  simp [bmv_accumulated_entangling_phase]

theorem bmv_parameters_nonneg :
    (0 : ℝ) ≤ (bmv_test_mass.value : ℝ) ∧
    (0 : ℝ) ≤ (bmv_superposition_separation.value : ℝ) ∧
    (0 : ℝ) ≤ (bmv_required_coherence_time.value : ℝ) ∧
    (0 : ℝ) ≤ (bmv_accumulated_entangling_phase.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [bmv_test_mass]
  · simp [bmv_superposition_separation]
  · simp [bmv_required_coherence_time]
  · simp [bmv_accumulated_entangling_phase]

inductive BMVDetectabilityTest : Type

noncomputable instance : TestablePrediction BMVDetectabilityTest where
  theoreticalBound := Set.Icc (1 / 10) 10
  measurement := bmv_accumulated_entangling_phase

theorem bmvDetectabilityTest_consistent :
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) := by
  change bmv_accumulated_entangling_phase.consistentWith (Set.Icc (1 / 10) 10)
  apply Measurement.consistentWith_Icc
  · norm_num [bmv_accumulated_entangling_phase]
  · norm_num [bmv_accumulated_entangling_phase]

inductive BMVTestMassTest : Type

noncomputable instance : TestablePrediction BMVTestMassTest where
  theoreticalBound := Set.Icc (0 : ℝ) 100
  measurement := bmv_test_mass

theorem bmvTestMassTest_consistent :
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) := by
  change bmv_test_mass.consistentWith (Set.Icc 0 100)
  apply Measurement.consistentWith_Icc
  · norm_num [bmv_test_mass]
  · norm_num [bmv_test_mass]

inductive BMVSeparationTest : Type

noncomputable instance : TestablePrediction BMVSeparationTest where
  theoreticalBound := Set.Icc (10 : ℝ) 1000
  measurement := bmv_superposition_separation

theorem bmvSeparationTest_consistent :
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) := by
  change bmv_superposition_separation.consistentWith (Set.Icc 10 1000)
  apply Measurement.consistentWith_Icc
  · norm_num [bmv_superposition_separation]
  · norm_num [bmv_superposition_separation]

inductive BMVCoherenceTimeTest : Type

noncomputable instance : TestablePrediction BMVCoherenceTimeTest where
  theoreticalBound := Set.Icc (0 : ℝ) 10
  measurement := bmv_required_coherence_time

theorem bmvCoherenceTimeTest_consistent :
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) := by
  change bmv_required_coherence_time.consistentWith (Set.Icc 0 10)
  apply Measurement.consistentWith_Icc
  · norm_num [bmv_required_coherence_time]
  · norm_num [bmv_required_coherence_time]

theorem naive_gie_witness_refuted_by_semiclassical
    {GIE NonClassical : Prop}
    (hSemiclassicalCounterexample : GIE ∧ ¬ NonClassical) :
    ¬ (GIE → NonClassical) :=
  fun hNaive => hSemiclassicalCounterexample.2 (hNaive hSemiclassicalCounterexample.1)

theorem bmv_witness_requires_locc
    {GIE NonClassical LOCC : Prop}
    (hInference : LOCC → GIE → NonClassical)
    (hLOCC : LOCC) (hGIE : GIE) :
    NonClassical :=
  hInference hLOCC hGIE

noncomputable def bmvNewtonianPhase_derived : ℚ :=
  (gravitational_constant_scaled.value / 10 ^ 11) *
    (bmv_test_mass.value / 10 ^ 14) ^ 2 *
    bmv_required_coherence_time.value /
    ((1054571817 / 10 ^ 43) * (bmv_superposition_separation.value / 10 ^ 6))

theorem bmvNewtonianPhase_derived_eq :
    bmvNewtonianPhase_derived = 533944000 / 1054571817 := by
  unfold bmvNewtonianPhase_derived
  simp only [gravitational_constant_scaled, bmv_test_mass,
    bmv_required_coherence_time, bmv_superposition_separation]
  norm_num

theorem bmv_phase_derived_in_detectable_band :
    bmvNewtonianPhase_derived ∈ Set.Icc (1 / 10 : ℚ) 10 := by
  rw [bmvNewtonianPhase_derived_eq, Set.mem_Icc]
  constructor <;> norm_num

theorem bmv_phase_derived_matches_order :
    |bmvNewtonianPhase_derived - (bmv_accumulated_entangling_phase.value : ℚ)| ≤ 1 / 2 := by
  rw [bmvNewtonianPhase_derived_eq]
  simp only [bmv_accumulated_entangling_phase]
  rw [abs_le]
  constructor <;> norm_num

noncomputable def bmvDifferentialPhase_derived : ℚ :=
  (gravitational_constant_scaled.value / 10 ^ 11) *
    (bmv_test_mass.value / 10 ^ 14) ^ 2 * (5 / 2) /
    (1054571817 / 10 ^ 43) *
    (1 / (450 / 10 ^ 6 - bmv_superposition_separation.value / 10 ^ 6) +
     1 / (450 / 10 ^ 6 + bmv_superposition_separation.value / 10 ^ 6) -
     2 / (450 / 10 ^ 6))

theorem bmvDifferentialPhase_derived_eq :
    bmvDifferentialPhase_derived = 20857187500 / 66438024471 := by
  unfold bmvDifferentialPhase_derived
  simp only [gravitational_constant_scaled, bmv_test_mass,
    bmv_superposition_separation]
  norm_num

theorem bmv_differential_phase_in_detectable_band :
    bmvDifferentialPhase_derived ∈ Set.Icc (1 / 10 : ℚ) 10 := by
  rw [bmvDifferentialPhase_derived_eq, Set.mem_Icc]
  constructor <;> norm_num

theorem bmv_falsifier_no_entanglement (T : Prop) (measuredPhase : ℝ)
    (hPredict : T → measuredPhase ≥ (1 / 10))
    (hNullResult : measuredPhase < (1 / 10)) :
    ¬ T :=
  fun ht => absurd (hPredict ht) (not_le.mpr hNullResult)

theorem bmv_newtonian_phase_matches_derived :
    (bmvNewtonianPhase_derived : ℝ) ∈ Set.Icc (1 / 10 : ℝ) 10 ∧
    |(bmvNewtonianPhase_derived : ℝ) - (bmv_accumulated_entangling_phase.value : ℝ)| ≤ 1 / 2 ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) := by
  refine ⟨?_, ?_, bmvDetectabilityTest_consistent⟩
  · rw [bmvNewtonianPhase_derived_eq, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · rw [bmvNewtonianPhase_derived_eq]
    simp only [bmv_accumulated_entangling_phase]
    push_cast
    rw [abs_le]
    constructor <;> norm_num

theorem bmv_differential_phase_matches_derived :
    (bmvDifferentialPhase_derived : ℝ) ∈ Set.Icc (1 / 10 : ℝ) 10 ∧
    (0 : ℝ) < (bmvDifferentialPhase_derived : ℝ) ∧
    (bmvDifferentialPhase_derived : ℝ) < (bmvNewtonianPhase_derived : ℝ) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) := by
  refine ⟨?_, ?_, ?_, bmvTestMassTest_consistent,
    bmvSeparationTest_consistent, bmvCoherenceTimeTest_consistent⟩
  · rw [bmvDifferentialPhase_derived_eq, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · rw [bmvDifferentialPhase_derived_eq]
    push_cast
    norm_num
  · rw [bmvDifferentialPhase_derived_eq, bmvNewtonianPhase_derived_eq]
    push_cast
    norm_num

noncomputable def grav_ent_w5_bmvBranchPhaseRL_derived : ℚ :=
  (gravitational_constant_scaled.value / 10 ^ 11) *
    (bmv_test_mass.value / 10 ^ 14) ^ 2 * (5 / 2) /
    (1054571817 / 10 ^ 43) *
    (1 / (450 / 10 ^ 6 - bmv_superposition_separation.value / 10 ^ 6) -
     1 / (450 / 10 ^ 6))

noncomputable def grav_ent_w5_bmvPhaseLinearInTime (t_sec : ℝ) : ℝ :=
  (bmvNewtonianPhase_derived : ℝ) * (t_sec / (bmv_required_coherence_time.value : ℝ))

theorem grav_ent_w5_bmv_branch_rl_phase_matches_derived :
    grav_ent_w5_bmvBranchPhaseRL_derived = 4171437500 / 9491146353 ∧
    (grav_ent_w5_bmvBranchPhaseRL_derived : ℝ) ∈ Set.Icc (1 / 10 : ℝ) 10 ∧
    (bmvDifferentialPhase_derived : ℝ) < (grav_ent_w5_bmvBranchPhaseRL_derived : ℝ) ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) := by
  have hRL : grav_ent_w5_bmvBranchPhaseRL_derived = 4171437500 / 9491146353 := by
    unfold grav_ent_w5_bmvBranchPhaseRL_derived
    simp only [gravitational_constant_scaled, bmv_test_mass, bmv_superposition_separation]
    norm_num
  refine ⟨hRL, ?_, ?_, bmvDetectabilityTest_consistent, bmvSeparationTest_consistent⟩
  · rw [hRL, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · rw [bmvDifferentialPhase_derived_eq, hRL]
    push_cast
    norm_num

theorem grav_ent_w5_bmv_coherence_scaling_matches_derived :
    grav_ent_w5_bmvPhaseLinearInTime (bmv_required_coherence_time.value : ℝ) =
      (bmvNewtonianPhase_derived : ℝ) ∧
    (∀ t_sec ∈ Set.Icc (1 : ℝ) 10,
      grav_ent_w5_bmvPhaseLinearInTime t_sec ∈ Set.Icc (1 / 10 : ℝ) 10) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) := by
  refine ⟨?_, ?_, bmvCoherenceTimeTest_consistent, bmvTestMassTest_consistent⟩
  · unfold grav_ent_w5_bmvPhaseLinearInTime
    simp [bmv_required_coherence_time]
  · intro t_sec ht
    rw [Set.mem_Icc] at ht ⊢
    unfold grav_ent_w5_bmvPhaseLinearInTime
    rw [bmvNewtonianPhase_derived_eq]
    simp only [bmv_required_coherence_time]
    push_cast
    constructor <;> linarith [ht.1, ht.2]

example : grav_ent_w5_bmvBranchPhaseRL_derived = 4171437500 / 9491146353 :=
  grav_ent_w5_bmv_branch_rl_phase_matches_derived.1

assert_pure_kernel bmv_newtonian_phase_matches_derived
assert_pure_kernel bmv_differential_phase_matches_derived
assert_pure_kernel grav_ent_w5_bmv_branch_rl_phase_matches_derived
assert_pure_kernel grav_ent_w5_bmv_coherence_scaling_matches_derived

noncomputable def grav_ent_s988_bmvBranchPhaseLR_derived : ℚ :=
  (gravitational_constant_scaled.value / 10 ^ 11) *
    (bmv_test_mass.value / 10 ^ 14) ^ 2 * (5 / 2) /
    (1054571817 / 10 ^ 43) *
    (1 / (450 / 10 ^ 6 + bmv_superposition_separation.value / 10 ^ 6) -
     1 / (450 / 10 ^ 6))

noncomputable def grav_ent_s988_bmvPhaseMassSep (m_14 d_um : ℝ) : ℝ :=
  (bmvNewtonianPhase_derived : ℝ) * m_14 ^ 2 *
    ((bmv_superposition_separation.value : ℝ) / d_um)

theorem grav_ent_s988_bmv_branch_lr_decomposition_matches_derived :
    grav_ent_s988_bmvBranchPhaseLR_derived = -8342875000 / 66438024471 ∧
    grav_ent_s988_bmvBranchPhaseLR_derived =
      -(2 / 7) * grav_ent_w5_bmvBranchPhaseRL_derived ∧
    grav_ent_w5_bmvBranchPhaseRL_derived + grav_ent_s988_bmvBranchPhaseLR_derived =
      bmvDifferentialPhase_derived ∧
    bmvDifferentialPhase_derived =
      (5 / 7) * grav_ent_w5_bmvBranchPhaseRL_derived ∧
    (|(grav_ent_s988_bmvBranchPhaseLR_derived : ℝ)|) ∈ Set.Icc (1 / 10 : ℝ) 10 ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) := by
  have hLR : grav_ent_s988_bmvBranchPhaseLR_derived = -8342875000 / 66438024471 := by
    unfold grav_ent_s988_bmvBranchPhaseLR_derived
    simp only [gravitational_constant_scaled, bmv_test_mass, bmv_superposition_separation]
    norm_num
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  refine ⟨hLR, ?_, ?_, ?_, ?_, bmvDetectabilityTest_consistent, bmvSeparationTest_consistent⟩
  · rw [hLR, hRL]; norm_num
  · rw [hRL, hLR, bmvDifferentialPhase_derived_eq]; norm_num
  · rw [bmvDifferentialPhase_derived_eq, hRL]; norm_num
  · rw [hLR, Set.mem_Icc]
    push_cast
    rw [abs_of_neg (by norm_num)]
    constructor <;> norm_num

theorem grav_ent_s988_bmv_mass_separation_scaling_matches_derived :
    grav_ent_s988_bmvPhaseMassSep
      (bmv_test_mass.value : ℝ) (bmv_superposition_separation.value : ℝ) =
      (bmvNewtonianPhase_derived : ℝ) ∧
    (∀ c m_14 d_um : ℝ,
      grav_ent_s988_bmvPhaseMassSep (c * m_14) d_um =
        c ^ 2 * grav_ent_s988_bmvPhaseMassSep m_14 d_um) ∧
    (∀ d_um ∈ Set.Icc (100 : ℝ) 1000,
      grav_ent_s988_bmvPhaseMassSep (bmv_test_mass.value : ℝ) d_um ∈
        Set.Icc (1 / 10 : ℝ) 10) ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) := by
  refine ⟨?_, ?_, ?_, bmvDetectabilityTest_consistent, bmvTestMassTest_consistent,
    bmvSeparationTest_consistent, bmvCoherenceTimeTest_consistent⟩
  · unfold grav_ent_s988_bmvPhaseMassSep
    simp [bmv_test_mass, bmv_superposition_separation]
  · intro c m_14 d_um
    unfold grav_ent_s988_bmvPhaseMassSep
    ring
  · intro d_um hd
    rw [Set.mem_Icc] at hd ⊢
    have hd_pos : (0 : ℝ) < d_um := by linarith [hd.1]
    unfold grav_ent_s988_bmvPhaseMassSep
    rw [bmvNewtonianPhase_derived_eq]
    simp only [bmv_test_mass, bmv_superposition_separation]
    push_cast
    rw [show (533944000 / 1054571817 : ℝ) * 1 ^ 2 * (250 / d_um) =
        (533944000 * 250 / 1054571817 : ℝ) / d_um by ring]
    constructor
    · rw [le_div_iff₀ hd_pos]; linarith [hd.2]
    · rw [div_le_iff₀ hd_pos]; linarith [hd.1]

assert_pure_kernel grav_ent_s988_bmv_branch_lr_decomposition_matches_derived
assert_pure_kernel grav_ent_s988_bmv_mass_separation_scaling_matches_derived

noncomputable def grav_ent_s992_branchPhaseRL (prefactor d_um dx_um : ℝ) : ℝ :=
  prefactor * (1 / (d_um - dx_um) - 1 / d_um)

noncomputable def grav_ent_s992_branchPhaseLR (prefactor d_um dx_um : ℝ) : ℝ :=
  prefactor * (1 / (d_um + dx_um) - 1 / d_um)

theorem grav_ent_s992_three_branch_second_difference_identity_matches_derived :
    (∀ prefactor d_um dx_um : ℝ,
      grav_ent_s992_branchPhaseRL prefactor d_um dx_um +
        grav_ent_s992_branchPhaseLR prefactor d_um dx_um =
      prefactor * (1 / (d_um - dx_um) + 1 / (d_um + dx_um) - 2 / d_um)) ∧
    (∀ d_um dx_um : ℝ,
      (d_um + dx_um) * d_um + (d_um - dx_um) * d_um -
        2 * (d_um - dx_um) * (d_um + dx_um) = 2 * dx_um ^ 2) ∧
    bmvDifferentialPhase_derived =
      (625 / 1008) * bmvNewtonianPhase_derived ∧
    grav_ent_w5_bmvBranchPhaseRL_derived =
      (125 / 144) * bmvNewtonianPhase_derived ∧
    ((bmvDifferentialPhase_derived / bmvNewtonianPhase_derived : ℚ) : ℝ) ∈
      Set.Icc (620 / 1000 : ℝ) (621 / 1000) ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) := by
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  refine ⟨?_, fun d_um dx_um => by ring, ?_, ?_, ?_,
    bmvDetectabilityTest_consistent, bmvSeparationTest_consistent⟩
  · intro prefactor d_um dx_um
    unfold grav_ent_s992_branchPhaseRL grav_ent_s992_branchPhaseLR
    ring
  · rw [bmvDifferentialPhase_derived_eq, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [hRL, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [bmvDifferentialPhase_derived_eq, bmvNewtonianPhase_derived_eq, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem grav_ent_s992_branch_magnitude_ratio_and_visibility_contrast_matches_derived :
    (-grav_ent_s988_bmvBranchPhaseLR_derived) / grav_ent_w5_bmvBranchPhaseRL_derived = 2 / 7 ∧
    bmvDifferentialPhase_derived / grav_ent_w5_bmvBranchPhaseRL_derived = 5 / 7 ∧
    grav_ent_w5_bmvBranchPhaseRL_derived + (-grav_ent_s988_bmvBranchPhaseLR_derived) =
      (125 / 112) * bmvNewtonianPhase_derived ∧
    ((grav_ent_w5_bmvBranchPhaseRL_derived + (-grav_ent_s988_bmvBranchPhaseLR_derived) : ℚ) : ℝ) ∈
      Set.Icc (565 / 1000 : ℝ) (566 / 1000) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) := by
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  have hLR := grav_ent_s988_bmv_branch_lr_decomposition_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, bmvTestMassTest_consistent, bmvCoherenceTimeTest_consistent⟩
  · rw [hRL, hLR]
    norm_num
  · rw [bmvDifferentialPhase_derived_eq, hRL]
    norm_num
  · rw [hRL, hLR, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [hRL, hLR, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

assert_pure_kernel grav_ent_s992_three_branch_second_difference_identity_matches_derived
assert_pure_kernel grav_ent_s992_branch_magnitude_ratio_and_visibility_contrast_matches_derived

theorem grav_ent_s997_newtonian_phase_mass_coherence_scaling_and_ratio_matches_derived :
    (∀ prefactor d_um dx_um : ℝ,
      grav_ent_s992_branchPhaseRL prefactor d_um dx_um -
        grav_ent_s992_branchPhaseLR prefactor d_um dx_um =
        prefactor * (1 / (d_um - dx_um) - 1 / (d_um + dx_um))) ∧
    (∀ c prefactor d_um dx_um : ℝ,
      grav_ent_s992_branchPhaseRL (c * prefactor) d_um dx_um +
        grav_ent_s992_branchPhaseLR (c * prefactor) d_um dx_um =
      c *
        (grav_ent_s992_branchPhaseRL prefactor d_um dx_um +
          grav_ent_s992_branchPhaseLR prefactor d_um dx_um)) ∧
    bmvDifferentialPhase_derived / bmvNewtonianPhase_derived = 625 / 1008 ∧
    ((bmvDifferentialPhase_derived / bmvNewtonianPhase_derived : ℚ) : ℝ) ∈
      Set.Icc (620 / 1000 : ℝ) (621 / 1000) ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, bmvDetectabilityTest_consistent, bmvTestMassTest_consistent⟩
  · intro prefactor d_um dx_um
    unfold grav_ent_s992_branchPhaseRL grav_ent_s992_branchPhaseLR
    ring
  · intro c prefactor d_um dx_um
    unfold grav_ent_s992_branchPhaseRL grav_ent_s992_branchPhaseLR
    ring
  · rw [bmvDifferentialPhase_derived_eq, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [bmvDifferentialPhase_derived_eq, bmvNewtonianPhase_derived_eq, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem grav_ent_s997_outer_branch_suppression_and_coherence_interval_matches_derived :
    grav_ent_w5_bmvBranchPhaseRL_derived / bmvNewtonianPhase_derived = 125 / 144 ∧
    (-grav_ent_s988_bmvBranchPhaseLR_derived) / bmvNewtonianPhase_derived = 125 / 504 ∧
    ((-grav_ent_s988_bmvBranchPhaseLR_derived) / bmvNewtonianPhase_derived : ℚ) ∈
      Set.Icc (248 / 1000 : ℚ) (249 / 1000) ∧
    (∀ τ ∈ bmv_required_coherence_time.interval,
      (τ / 2) * (bmvDifferentialPhase_derived : ℝ) ∈
        Set.Icc (235 / 1000 : ℝ) (393 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) := by
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  have hLR := grav_ent_s988_bmv_branch_lr_decomposition_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, bmvSeparationTest_consistent, bmvCoherenceTimeTest_consistent⟩
  · rw [hRL, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [hLR, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [hLR, bmvNewtonianPhase_derived_eq, Set.mem_Icc]
    constructor <;> norm_num
  · intro τ hτ
    rw [Measurement.interval, Set.mem_Icc] at hτ
    simp only [bmv_required_coherence_time] at hτ
    rw [bmvDifferentialPhase_derived_eq, Set.mem_Icc]
    push_cast at hτ ⊢
    constructor <;> linarith [hτ.1, hτ.2]

assert_pure_kernel grav_ent_s997_newtonian_phase_mass_coherence_scaling_and_ratio_matches_derived
assert_pure_kernel grav_ent_s997_outer_branch_suppression_and_coherence_interval_matches_derived

theorem grav_ent_s1001_branch_distance_weighted_balance_and_separation_interval_matches_derived :
    (∀ p₁ p₂ d_um dx_um : ℝ,
      grav_ent_s992_branchPhaseRL (p₁ + p₂) d_um dx_um =
        grav_ent_s992_branchPhaseRL p₁ d_um dx_um +
          grav_ent_s992_branchPhaseRL p₂ d_um dx_um ∧
      grav_ent_s992_branchPhaseLR (p₁ + p₂) d_um dx_um =
        grav_ent_s992_branchPhaseLR p₁ d_um dx_um +
          grav_ent_s992_branchPhaseLR p₂ d_um dx_um) ∧
    2 * grav_ent_w5_bmvBranchPhaseRL_derived +
      7 * grav_ent_s988_bmvBranchPhaseLR_derived = 0 ∧
    (bmvNewtonianPhase_derived + bmvDifferentialPhase_derived) /
      bmvNewtonianPhase_derived = 1633 / 1008 ∧
    ((bmvNewtonianPhase_derived + bmvDifferentialPhase_derived) / 2 : ℚ) ∈
      Set.Icc (410 / 1000 : ℚ) (411 / 1000) ∧
    (∀ dx ∈ bmv_superposition_separation.interval,
      450 - dx ∈ Set.Icc (150 : ℝ) 250 ∧
      450 + dx ∈ Set.Icc (650 : ℝ) 750) ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) := by
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  have hLR := grav_ent_s988_bmv_branch_lr_decomposition_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, ?_, bmvDetectabilityTest_consistent, bmvSeparationTest_consistent⟩
  · intro p₁ p₂ d_um dx_um
    unfold grav_ent_s992_branchPhaseRL grav_ent_s992_branchPhaseLR
    exact ⟨by ring, by ring⟩
  · rw [hRL, hLR]
    norm_num
  · rw [bmvNewtonianPhase_derived_eq, bmvDifferentialPhase_derived_eq]
    norm_num
  · rw [bmvNewtonianPhase_derived_eq, bmvDifferentialPhase_derived_eq, Set.mem_Icc]
    constructor <;> norm_num
  · intro dx hdx
    rw [Measurement.interval, Set.mem_Icc] at hdx
    simp only [bmv_superposition_separation] at hdx
    push_cast at hdx
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc]
      constructor <;> linarith [hdx.1, hdx.2]
    · rw [Set.mem_Icc]
      constructor <;> linarith [hdx.1, hdx.2]

theorem grav_ent_s1001_newtonian_differential_deficit_and_mass_interval_matches_derived :
    grav_ent_w5_bmvBranchPhaseRL_derived - bmvDifferentialPhase_derived =
      -grav_ent_s988_bmvBranchPhaseLR_derived ∧
    (bmvNewtonianPhase_derived - bmvDifferentialPhase_derived) /
      bmvNewtonianPhase_derived = 383 / 1008 ∧
    ((bmvNewtonianPhase_derived - bmvDifferentialPhase_derived) /
      bmvNewtonianPhase_derived : ℚ) ∈
      Set.Icc (379 / 1000 : ℚ) (380 / 1000) ∧
    (∀ m ∈ bmv_test_mass.interval,
      m * (bmvDifferentialPhase_derived : ℝ) ∈
        Set.Icc (156 / 1000 : ℝ) (471 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) := by
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  have hLR := grav_ent_s988_bmv_branch_lr_decomposition_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, bmvTestMassTest_consistent, bmvCoherenceTimeTest_consistent⟩
  · rw [hRL, hLR, bmvDifferentialPhase_derived_eq]
    norm_num
  · rw [bmvNewtonianPhase_derived_eq, bmvDifferentialPhase_derived_eq]
    norm_num
  · rw [bmvNewtonianPhase_derived_eq, bmvDifferentialPhase_derived_eq, Set.mem_Icc]
    constructor <;> norm_num
  · intro m hm
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp only [bmv_test_mass] at hm
    rw [bmvDifferentialPhase_derived_eq, Set.mem_Icc]
    push_cast at hm ⊢
    constructor <;> linarith [hm.1, hm.2]

assert_pure_kernel grav_ent_s1001_branch_distance_weighted_balance_and_separation_interval_matches_derived
assert_pure_kernel grav_ent_s1001_newtonian_differential_deficit_and_mass_interval_matches_derived

theorem grav_ent_s1005_branch_swap_reflection_and_weighted_phase_combination_matches_derived :
    (∀ prefactor d_um dx_um : ℝ,
      grav_ent_s992_branchPhaseRL prefactor d_um (-dx_um) =
        grav_ent_s992_branchPhaseLR prefactor d_um dx_um ∧
      grav_ent_s992_branchPhaseLR prefactor d_um (-dx_um) =
        grav_ent_s992_branchPhaseRL prefactor d_um dx_um) ∧
    (∀ prefactor d_um dx_um : ℝ,
      grav_ent_s992_branchPhaseRL prefactor d_um (-dx_um) +
        grav_ent_s992_branchPhaseLR prefactor d_um (-dx_um) =
      grav_ent_s992_branchPhaseRL prefactor d_um dx_um +
        grav_ent_s992_branchPhaseLR prefactor d_um dx_um) ∧
    7 * bmvDifferentialPhase_derived -
      5 * grav_ent_w5_bmvBranchPhaseRL_derived = 0 ∧
    2 * bmvDifferentialPhase_derived +
      5 * grav_ent_s988_bmvBranchPhaseLR_derived = 0 ∧
    (-grav_ent_s988_bmvBranchPhaseLR_derived) / bmvDifferentialPhase_derived = 2 / 5 ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) := by
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  have hLR := grav_ent_s988_bmv_branch_lr_decomposition_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, ?_, bmvDetectabilityTest_consistent, bmvSeparationTest_consistent⟩
  · intro prefactor d_um dx_um
    unfold grav_ent_s992_branchPhaseRL grav_ent_s992_branchPhaseLR
    exact ⟨by ring, by ring⟩
  · intro prefactor d_um dx_um
    unfold grav_ent_s992_branchPhaseRL grav_ent_s992_branchPhaseLR
    ring
  · rw [bmvDifferentialPhase_derived_eq, hRL]
    norm_num
  · rw [bmvDifferentialPhase_derived_eq, hLR]
    norm_num
  · rw [bmvDifferentialPhase_derived_eq, hLR]
    norm_num

theorem grav_ent_s1005_branch_sum_to_differential_ratio_and_joint_interval_matches_derived :
    (grav_ent_w5_bmvBranchPhaseRL_derived - grav_ent_s988_bmvBranchPhaseLR_derived) /
      bmvDifferentialPhase_derived = 9 / 5 ∧
    (bmvNewtonianPhase_derived - grav_ent_w5_bmvBranchPhaseRL_derived) /
      bmvNewtonianPhase_derived = 19 / 144 ∧
    ((bmvNewtonianPhase_derived - grav_ent_w5_bmvBranchPhaseRL_derived) /
      bmvNewtonianPhase_derived : ℚ) ∈
      Set.Icc (131 / 1000 : ℚ) (132 / 1000) ∧
    (∀ m ∈ bmv_test_mass.interval, ∀ τ ∈ bmv_required_coherence_time.interval,
      m + τ ∈ Set.Icc (2 : ℝ) 4 ∧
      2 * m + τ ∈ Set.Icc (25 / 10 : ℝ) (55 / 10)) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) := by
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  have hLR := grav_ent_s988_bmv_branch_lr_decomposition_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, bmvTestMassTest_consistent, bmvCoherenceTimeTest_consistent⟩
  · rw [hRL, hLR, bmvDifferentialPhase_derived_eq]
    norm_num
  · rw [bmvNewtonianPhase_derived_eq, hRL]
    norm_num
  · rw [bmvNewtonianPhase_derived_eq, hRL, Set.mem_Icc]
    constructor <;> norm_num
  · intro m hm τ hτ
    rw [Measurement.interval, Set.mem_Icc] at hm hτ
    simp only [bmv_test_mass] at hm
    simp only [bmv_required_coherence_time] at hτ
    push_cast at hm hτ
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc]
      constructor <;> linarith [hm.1, hm.2, hτ.1, hτ.2]
    · rw [Set.mem_Icc]
      constructor <;> linarith [hm.1, hm.2, hτ.1, hτ.2]

assert_pure_kernel grav_ent_s1005_branch_swap_reflection_and_weighted_phase_combination_matches_derived
assert_pure_kernel grav_ent_s1005_branch_sum_to_differential_ratio_and_joint_interval_matches_derived

theorem grav_ent_s1009_branch_convex_matches_derived :
    (∀ w p₁ p₂ d_um dx_um : ℝ,
      grav_ent_s992_branchPhaseRL (w * p₁ + (1 - w) * p₂) d_um dx_um =
        w * grav_ent_s992_branchPhaseRL p₁ d_um dx_um +
          (1 - w) * grav_ent_s992_branchPhaseRL p₂ d_um dx_um ∧
      grav_ent_s992_branchPhaseLR (w * p₁ + (1 - w) * p₂) d_um dx_um =
        w * grav_ent_s992_branchPhaseLR p₁ d_um dx_um +
          (1 - w) * grav_ent_s992_branchPhaseLR p₂ d_um dx_um) ∧
    144 * grav_ent_w5_bmvBranchPhaseRL_derived =
      125 * bmvNewtonianPhase_derived ∧
    504 * grav_ent_s988_bmvBranchPhaseLR_derived =
      -125 * bmvNewtonianPhase_derived ∧
    1008 * bmvDifferentialPhase_derived =
      625 * bmvNewtonianPhase_derived ∧
    (grav_ent_w5_bmvBranchPhaseRL_derived + bmvDifferentialPhase_derived) /
      bmvNewtonianPhase_derived = 125 / 84 ∧
    ((grav_ent_w5_bmvBranchPhaseRL_derived + bmvDifferentialPhase_derived) /
      bmvNewtonianPhase_derived : ℚ) ∈
      Set.Icc (1488 / 1000 : ℚ) (1489 / 1000) ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) := by
  have hRL := grav_ent_w5_bmv_branch_rl_phase_matches_derived.1
  have hLR := grav_ent_s988_bmv_branch_lr_decomposition_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, bmvDetectabilityTest_consistent, bmvSeparationTest_consistent⟩
  · intro w p₁ p₂ d_um dx_um
    unfold grav_ent_s992_branchPhaseRL grav_ent_s992_branchPhaseLR
    exact ⟨by ring, by ring⟩
  · rw [hRL, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [hLR, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [bmvDifferentialPhase_derived_eq, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [hRL, bmvDifferentialPhase_derived_eq, bmvNewtonianPhase_derived_eq]
    norm_num
  · rw [hRL, bmvDifferentialPhase_derived_eq, bmvNewtonianPhase_derived_eq, Set.mem_Icc]
    constructor <;> norm_num

theorem grav_ent_s1009_mass_polar_matches_derived :
    (∀ m₁ m₂ d_um : ℝ,
      grav_ent_s988_bmvPhaseMassSep (m₁ + m₂) d_um +
        grav_ent_s988_bmvPhaseMassSep (m₁ - m₂) d_um =
      2 * (grav_ent_s988_bmvPhaseMassSep m₁ d_um +
        grav_ent_s988_bmvPhaseMassSep m₂ d_um)) ∧
    (∀ τ₂ τ₁ : ℝ,
      grav_ent_w5_bmvPhaseLinearInTime τ₂ -
        grav_ent_w5_bmvPhaseLinearInTime τ₁ =
      grav_ent_w5_bmvPhaseLinearInTime (τ₂ - τ₁)) ∧
    (bmvNewtonianPhase_derived + grav_ent_s988_bmvBranchPhaseLR_derived) /
      bmvNewtonianPhase_derived = 379 / 504 ∧
    ((bmvNewtonianPhase_derived + grav_ent_s988_bmvBranchPhaseLR_derived) /
      bmvNewtonianPhase_derived : ℚ) ∈
      Set.Icc (751 / 1000 : ℚ) (752 / 1000) ∧
    (∀ m ∈ bmv_test_mass.interval, ∀ dx ∈ bmv_superposition_separation.interval,
      dx - 100 * m ∈ Set.Icc (50 : ℝ) 250) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) := by
  have hLR := grav_ent_s988_bmv_branch_lr_decomposition_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, ?_, bmvTestMassTest_consistent, bmvCoherenceTimeTest_consistent⟩
  · intro m₁ m₂ d_um
    unfold grav_ent_s988_bmvPhaseMassSep
    ring
  · intro τ₂ τ₁
    unfold grav_ent_w5_bmvPhaseLinearInTime
    ring
  · rw [bmvNewtonianPhase_derived_eq, hLR]
    norm_num
  · rw [bmvNewtonianPhase_derived_eq, hLR, Set.mem_Icc]
    constructor <;> norm_num
  · intro m hm dx hdx
    rw [Measurement.interval, Set.mem_Icc] at hm hdx
    simp only [bmv_test_mass] at hm
    simp only [bmv_superposition_separation] at hdx
    rw [Set.mem_Icc]
    push_cast at hm hdx
    constructor <;> linarith [hm.1, hm.2, hdx.1, hdx.2]

assert_pure_kernel grav_ent_s1009_branch_convex_matches_derived
assert_pure_kernel grav_ent_s1009_mass_polar_matches_derived

assert_no_sorry bmvNewtonianPhase_derived_eq
assert_no_sorry bmv_phase_derived_in_detectable_band
assert_no_sorry bmv_phase_derived_matches_order
assert_no_sorry bmvDifferentialPhase_derived_eq
assert_no_sorry bmv_differential_phase_in_detectable_band
assert_no_sorry bmvDetectabilityTest_consistent
assert_no_sorry bmvTestMassTest_consistent
assert_no_sorry bmvSeparationTest_consistent
assert_no_sorry bmvCoherenceTimeTest_consistent
assert_no_sorry naive_gie_witness_refuted_by_semiclassical
assert_no_sorry bmv_witness_requires_locc
assert_no_sorry bmv_falsifier_no_entanglement

end PhysProof
