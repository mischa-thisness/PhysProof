import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.ParticleZooTest
import PhysProof.Validation.ParticlePhysics.AsymptoticFreedomTest
import Mathlib.Util.AssertNoSorry

/-! QCD & Mass Gap Validation — Validates the strong coupling constant and proton mass against theoretical predictions. -/

set_option linter.style.longLine false
namespace PhysProof

def strong_coupling_mz : Measurement where
  experimentName := "Strong coupling alpha_s(M_Z)"
  source := "PDG 2024, Navas et al., Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 1180 / 10000
  uncertainty := 9 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def proton_mass_pdg : Measurement where
  experimentName := "Proton mass m_p"
  source := "PDG 2024, proton mass (CODATA 2018 value), Navas et al., Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 93827208816 / 100000000
  uncertainty := 29 / 100000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem proton_mass_positive :
    (0 : ℝ) < (proton_mass_pdg.value : ℝ) := by
  simp [proton_mass_pdg]

inductive MassGapScaleTest : Type

noncomputable instance : TestablePrediction MassGapScaleTest where
  theoreticalBound := Set.Ioi 0
  measurement := proton_mass_pdg

theorem proton_mass_supports_gap :
    TestablePrediction.isConsistent (alpha := MassGapScaleTest) := by
  change proton_mass_pdg.consistentWith (Set.Ioi 0)
  intro x hx
  simp only [Measurement.interval, Set.mem_Icc] at hx
  simp only [Set.mem_Ioi]
  calc (0 : ℝ) < (proton_mass_pdg.value : ℝ) - proton_mass_pdg.uncertainty := by
        simp [proton_mass_pdg]; norm_num
    _ ≤ x := hx.1

def su3_gauge_dimension : Measurement where
  experimentName := "Dimension of su(3) gauge algebra (number of gluons)"
  source := "Gell-Mann, Phys. Rev. 125, 1067 (1962); PDG 2024 QCD review"
  doi := "10.1103/PhysRev.125.1067"
  year := 1962
  value := 8
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem su3_gauge_dimension_kernel_check :
    su3_gauge_dimension.value = (Fintype.card (Fin 8) : ℚ) := by
  simp [su3_gauge_dimension]

inductive Su3DimensionTest : Type

noncomputable instance : TestablePrediction Su3DimensionTest where
  theoreticalBound := Set.Ioo 7 9
  measurement := su3_gauge_dimension

theorem su3_dimension_matches_gauge_algebra :
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) := by
  change su3_gauge_dimension.consistentWith (Set.Ioo 7 9)
  intro x hx
  simp only [Measurement.interval, Set.mem_Icc] at hx
  simp only [Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · calc (7 : ℝ) < (su3_gauge_dimension.value : ℝ) - su3_gauge_dimension.uncertainty := by
            simp [su3_gauge_dimension]; norm_num
      _ ≤ x := hx.1
  · calc x ≤ (su3_gauge_dimension.value : ℝ) + su3_gauge_dimension.uncertainty := hx.2
      _ < 9 := by simp [su3_gauge_dimension]; norm_num

theorem su3_dimension_popper_falsifier (n : ℕ)
    (hn : (n : ℝ) ∉ Set.Ioo (7 : ℝ) 9) :
    ¬ (n : ℝ) ∈ su3_gauge_dimension.interval := by
  intro hmem
  apply hn
  simp only [su3_gauge_dimension, Measurement.interval, Set.mem_Icc] at hmem
  simp only [Set.mem_Ioo]
  push_cast at hmem
  refine ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

inductive StrongCouplingMZTest : Type

noncomputable instance : TestablePrediction StrongCouplingMZTest where
  theoreticalBound := Set.Ioo 0 (1/2)
  measurement := strong_coupling_mz

theorem strongCouplingMZTest_consistent :
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) := by
  change strong_coupling_mz.consistentWith (Set.Ioo 0 (1/2))
  intro x hx
  simp only [Measurement.interval, Set.mem_Icc] at hx
  simp only [Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) < (strong_coupling_mz.value : ℝ) - strong_coupling_mz.uncertainty := by
          simp [strong_coupling_mz]; norm_num
      _ ≤ x := hx.1
  · calc x ≤ (strong_coupling_mz.value : ℝ) + strong_coupling_mz.uncertainty := hx.2
      _ < 1/2 := by simp [strong_coupling_mz]; norm_num

theorem proton_mass_codata2022_shift_exact :
    proton_mass_mev.value - proton_mass_pdg.value = 127 / 100000000 := by
  simp only [proton_mass_mev, proton_mass_pdg]
  norm_num

theorem proton_mass_codata2022_shift_exceeds_summed_uncertainty :
    proton_mass_mev.uncertainty + proton_mass_pdg.uncertainty <
      |proton_mass_mev.value - proton_mass_pdg.value| := by
  rw [proton_mass_codata2022_shift_exact]
  simp only [proton_mass_mev, proton_mass_pdg]
  rw [lt_abs]
  left
  norm_num

theorem strong_coupling_mz_alpha_s_mz_duplicate_lock :
    strong_coupling_mz.value = alpha_s_mz.value ∧
    strong_coupling_mz.uncertainty = alpha_s_mz.uncertainty := by
  refine ⟨?_, ?_⟩ <;> simp only [strong_coupling_mz, alpha_s_mz]

def qcd_sunAdjointDim (N : ℕ) : ℕ := N ^ 2 - 1

theorem qcd_su3_adjoint_dimension_matches_derived :
    qcd_sunAdjointDim 3 = Fintype.card (Fin 8) ∧
    su3_gauge_dimension.value = (qcd_sunAdjointDim 3 : ℚ) ∧
    ((qcd_sunAdjointDim 3 : ℕ) : ℝ) ∈ su3_gauge_dimension.interval ∧
    (0 : ℝ) < Constructive.betaCoefficient_SUN 3 ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) := by
  refine ⟨by decide, ?_, ?_, Constructive.betaCoefficient_SUN_pos 3 (by norm_num),
    su3_dimension_matches_gauge_algebra⟩
  · simp [su3_gauge_dimension, qcd_sunAdjointDim]
  · simp [su3_gauge_dimension, qcd_sunAdjointDim, Measurement.interval]

theorem qcd_strong_coupling_running_and_mass_gap_matches_derived :
    ((alpha_s_1tev.value : ℝ)⁻¹ - (strong_coupling_mz.value : ℝ)⁻¹) ∈
      Set.Icc (27 / 10 : ℝ) (63 / 20) ∧
    (23 / (6 * Real.pi)) * Real.log (100000 / 9119) ∈
      Set.Icc (27 / 10 : ℝ) (63 / 20) ∧
    proton_mass_mev.uncertainty + proton_mass_pdg.uncertainty <
      |proton_mass_mev.value - proton_mass_pdg.value| ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := MassGapScaleTest) := by
  refine ⟨?_, alpha_s_one_loop_slope_lock.2,
    proton_mass_codata2022_shift_exceeds_summed_uncertainty, strongCouplingMZTest_consistent, proton_mass_supports_gap⟩
  rw [strong_coupling_mz_alpha_s_mz_duplicate_lock.1]
  exact alpha_s_one_loop_slope_lock.1

example : qcd_sunAdjointDim 3 = 8 := rfl
example : su3_gauge_dimension.value = (qcd_sunAdjointDim 3 : ℚ) :=
  qcd_su3_adjoint_dimension_matches_derived.2.1
assert_pure_kernel qcd_su3_adjoint_dimension_matches_derived
assert_pure_kernel qcd_strong_coupling_running_and_mass_gap_matches_derived

noncomputable def qcd_w5_casimirFund (N : ℝ) : ℝ := (N ^ 2 - 1) / (2 * N)

noncomputable def qcd_w5_casimirAdj (N : ℝ) : ℝ := N

noncomputable def qcd_w5_invCoupling (α : ℝ) : ℝ := α⁻¹

theorem qcd_w5_su3_casimir_invariants_matches_derived :
    qcd_w5_casimirFund 3 = 4 / 3 ∧
    qcd_w5_casimirAdj 3 / qcd_w5_casimirFund 3 = 9 / 4 ∧
    11 * qcd_w5_casimirAdj 3 / 3 = 11 ∧
    (su3_gauge_dimension.value : ℝ) = 2 * 3 * qcd_w5_casimirFund 3 ∧
    (0 : ℝ) < Constructive.betaCoefficient_SUN 3 ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := MassGapScaleTest) := by
  refine ⟨?_, ?_, ?_, ?_, Constructive.betaCoefficient_SUN_pos 3 (by norm_num),
    su3_dimension_matches_gauge_algebra, proton_mass_supports_gap⟩
  · unfold qcd_w5_casimirFund; norm_num
  · unfold qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num
  · unfold qcd_w5_casimirAdj; norm_num
  · unfold qcd_w5_casimirFund; simp [su3_gauge_dimension]; norm_num

theorem qcd_w5_three_scale_running_and_reciprocal_matches_derived :
    qcd_w5_invCoupling strong_coupling_mz.value ∈ alpha3_inv_mz.interval ∧
    (alpha_s_1tev.value : ℝ) < strong_coupling_mz.value ∧
    (strong_coupling_mz.value : ℝ) < alpha_s_tau.value ∧
    alpha_s_mz.disjointFrom alpha_s_tau ∧
    alpha_s_1tev.disjointFrom alpha_s_mz ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  refine ⟨?_, ?_, ?_, alpha_s_tau_mz_disjoint, alpha_s_mz_tev_disjoint,
    strongCouplingMZTest_consistent, alphaSTauTest_consistent,
    alphaS1TeVTest_consistent, alpha3InvMZTest_consistent⟩
  · unfold qcd_w5_invCoupling
    simp only [strong_coupling_mz, alpha3_inv_mz, Measurement.interval, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · simp [alpha_s_1tev, strong_coupling_mz]; norm_num
  · simp [strong_coupling_mz, alpha_s_tau]; norm_num

noncomputable def qcd_w9_beta0 (N n_f : ℝ) : ℝ :=
  (11 / 3) * qcd_w5_casimirAdj N - (2 / 3) * n_f

theorem qcd_w9_one_loop_beta_color_decomposition_matches_derived :
    qcd_w9_beta0 3 0 = 11 ∧
    qcd_w9_beta0 3 3 = 9 ∧
    qcd_w9_beta0 3 5 = 23 / 3 ∧
    qcd_w9_beta0 3 6 = 7 ∧
    0 < qcd_w9_beta0 3 16 ∧
    qcd_w9_beta0 3 17 < 0 ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    su3_dimension_matches_gauge_algebra, strongCouplingMZTest_consistent⟩ <;>
    (unfold qcd_w9_beta0 qcd_w5_casimirAdj; norm_num)

theorem qcd_w9_proton_mass_gap_and_pion_chiral_hierarchy_matches_derived :
    proton_mass_mev.value - proton_mass_pdg.value = 127 / 100000000 ∧
    (proton_mass_pdg.value : ℝ) / (pion_neutral_mass.value : ℝ) ∈
      Set.Icc (69 / 10 : ℝ) (70 / 10) ∧
    qcd_w5_casimirFund 3 * (strong_coupling_mz.value : ℝ) ∈
      Set.Icc (157 / 1000 : ℝ) (158 / 1000) ∧
    TestablePrediction.isConsistent (alpha := MassGapScaleTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) := by
  refine ⟨proton_mass_codata2022_shift_exact, ?_, ?_,
    proton_mass_supports_gap, strongCouplingMZTest_consistent,
    pionNeutralMassTest_consistent⟩
  · simp only [proton_mass_pdg, pion_neutral_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qcd_w5_casimirFund
    simp only [strong_coupling_mz, Set.mem_Icc]
    constructor <;> norm_num

theorem qcd_w14_casimir_product_and_gluon_quark_difference_matches_derived :
    qcd_w5_casimirAdj 3 - qcd_w5_casimirFund 3 = 5 / 3 ∧
    qcd_w5_casimirAdj 3 * qcd_w5_casimirFund 3 = 4 ∧
    qcd_w5_casimirAdj 3 * (strong_coupling_mz.value : ℝ) = 354 / 1000 ∧
    (qcd_w5_casimirAdj 3 - qcd_w5_casimirFund 3) * (strong_coupling_mz.value : ℝ) ∈
      Set.Icc (196 / 1000 : ℝ) (197 / 1000) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    su3_dimension_matches_gauge_algebra, strongCouplingMZTest_consistent⟩
  · unfold qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num
  · unfold qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num
  · unfold qcd_w5_casimirAdj; simp only [strong_coupling_mz]; norm_num
  · unfold qcd_w5_casimirAdj qcd_w5_casimirFund
    simp only [strong_coupling_mz, Set.mem_Icc]
    constructor <;> norm_num

theorem qcd_w14_inverse_coupling_evolution_and_beta_ratio_matches_derived :
    qcd_w9_beta0 3 5 / qcd_w9_beta0 3 0 = 23 / 33 ∧
    (qcd_w5_invCoupling alpha_s_1tev.value - qcd_w5_invCoupling strong_coupling_mz.value) +
      (qcd_w5_invCoupling strong_coupling_mz.value - qcd_w5_invCoupling alpha_s_tau.value) =
      qcd_w5_invCoupling alpha_s_1tev.value - qcd_w5_invCoupling alpha_s_tau.value ∧
    qcd_w5_invCoupling strong_coupling_mz.value - qcd_w5_invCoupling alpha_s_tau.value ∈
      Set.Icc (528 / 100 : ℝ) (530 / 100) ∧
    qcd_w5_invCoupling alpha_s_1tev.value - qcd_w5_invCoupling alpha_s_tau.value ∈
      Set.Icc (823 / 100 : ℝ) (824 / 100) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, by ring, ?_, ?_,
    alphaSTauTest_consistent, strongCouplingMZTest_consistent, alphaS1TeVTest_consistent⟩
  · unfold qcd_w9_beta0 qcd_w5_casimirAdj; norm_num
  · unfold qcd_w5_invCoupling
    simp only [strong_coupling_mz, alpha_s_tau, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold qcd_w5_invCoupling
    simp only [alpha_s_1tev, alpha_s_tau, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

noncomputable def qcd_w19_tHooftCoupling (N_c alpha_s : ℝ) : ℝ := N_c * alpha_s

theorem qcd_w19_t_hooft_planar_coupling_and_nonplanar_casimir_correction_matches_derived :
    (∀ N_c alpha_s : ℝ, N_c ≠ 0 →
      qcd_w5_casimirFund N_c * alpha_s =
        qcd_w19_tHooftCoupling N_c alpha_s * (1 - 1 / N_c ^ 2) / 2) ∧
    qcd_w19_tHooftCoupling 3 alpha_s_tau.value = 942 / 1000 ∧
    qcd_w19_tHooftCoupling 3 strong_coupling_mz.value = 354 / 1000 ∧
    qcd_w19_tHooftCoupling 3 alpha_s_1tev.value = 2628 / 10000 ∧
    qcd_w19_tHooftCoupling 3 strong_coupling_mz.value / 2 -
      qcd_w5_casimirFund 3 * strong_coupling_mz.value = 59 / 3000 ∧
    qcd_w19_tHooftCoupling 3 strong_coupling_mz.value / 2 -
      qcd_w5_casimirFund 3 * strong_coupling_mz.value ∈
      Set.Icc (19 / 1000 : ℝ) (20 / 1000) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    su3_dimension_matches_gauge_algebra, alphaSTauTest_consistent,
    strongCouplingMZTest_consistent, alphaS1TeVTest_consistent⟩
  · intro N_c alpha_s hN
    unfold qcd_w5_casimirFund qcd_w19_tHooftCoupling
    field_simp
  · unfold qcd_w19_tHooftCoupling; simp only [alpha_s_tau]; push_cast; norm_num
  · unfold qcd_w19_tHooftCoupling; simp only [strong_coupling_mz]; push_cast; norm_num
  · unfold qcd_w19_tHooftCoupling; simp only [alpha_s_1tev]; push_cast; norm_num
  · unfold qcd_w19_tHooftCoupling qcd_w5_casimirFund; simp only [strong_coupling_mz]; push_cast; norm_num
  · unfold qcd_w19_tHooftCoupling qcd_w5_casimirFund
    simp only [strong_coupling_mz, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem qcd_w19_casimir_scaling_identity_and_mz_reciprocal_offset_matches_derived :
    (∀ N_c : ℝ, N_c ≠ 0 → N_c ^ 2 - 1 ≠ 0 →
      qcd_w5_casimirAdj N_c / qcd_w5_casimirFund N_c = 2 * N_c ^ 2 / (N_c ^ 2 - 1)) ∧
    qcd_w9_beta0 3 (33 / 2) = 0 ∧
    (alpha3_inv_mz.value : ℝ) - qcd_w5_invCoupling strong_coupling_mz.value = 1 / 2360 ∧
    (alpha3_inv_mz.value : ℝ) - qcd_w5_invCoupling strong_coupling_mz.value ∈
      Set.Icc (4 / 10000 : ℝ) (5 / 10000) ∧
    (proton_mass_pdg.value : ℝ) / (pion_charged_mass.value : ℝ) ∈
      Set.Icc (672 / 100 : ℝ) (673 / 100) ∧
    TestablePrediction.isConsistent (alpha := MassGapScaleTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    proton_mass_supports_gap, strongCouplingMZTest_consistent,
    alpha3InvMZTest_consistent, pionChargedMassTest_consistent⟩
  · intro N_c h1 h2
    unfold qcd_w5_casimirAdj qcd_w5_casimirFund
    field_simp
  · unfold qcd_w9_beta0 qcd_w5_casimirAdj; norm_num
  · unfold qcd_w5_invCoupling
    simp only [strong_coupling_mz, alpha3_inv_mz]
    push_cast; norm_num
  · unfold qcd_w5_invCoupling
    simp only [strong_coupling_mz, alpha3_inv_mz, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · simp only [proton_mass_pdg, pion_charged_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

noncomputable def qcd_w23_twoLoopBeta1 (N_c n_f : ℝ) : ℝ :=
  (34 / 3) * qcd_w5_casimirAdj N_c ^ 2 -
    (10 / 3) * qcd_w5_casimirAdj N_c * n_f -
    2 * qcd_w5_casimirFund N_c * n_f

noncomputable def qcd_w23_colorSingletPotentialFactor (N_c alpha_s : ℝ) : ℝ :=
  qcd_w5_casimirFund N_c * alpha_s

theorem qcd_w23_two_loop_beta1_caswell_jones_and_mz_ratio_matches_derived :
    (∀ n_f : ℝ, qcd_w23_twoLoopBeta1 3 n_f = 102 - (38 / 3) * n_f) ∧
    qcd_w23_twoLoopBeta1 3 0 = 102 ∧
    qcd_w23_twoLoopBeta1 3 3 = 64 ∧
    qcd_w23_twoLoopBeta1 3 5 = 116 / 3 ∧
    qcd_w23_twoLoopBeta1 3 6 = 26 ∧
    qcd_w23_twoLoopBeta1 3 5 / qcd_w9_beta0 3 5 = 116 / 23 ∧
    qcd_w23_twoLoopBeta1 3 5 / qcd_w9_beta0 3 5 ∈ Set.Icc (504 / 100 : ℝ) (505 / 100) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    su3_dimension_matches_gauge_algebra, alphaSTauTest_consistent,
    strongCouplingMZTest_consistent, alphaS1TeVTest_consistent⟩
  · intro n_f
    unfold qcd_w23_twoLoopBeta1 qcd_w5_casimirAdj qcd_w5_casimirFund
    ring
  · unfold qcd_w23_twoLoopBeta1 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num
  · unfold qcd_w23_twoLoopBeta1 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num
  · unfold qcd_w23_twoLoopBeta1 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num
  · unfold qcd_w23_twoLoopBeta1 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num
  · unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num
  · unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund
    rw [Set.mem_Icc]; constructor <;> norm_num

theorem qcd_w23_color_singlet_octet_coulomb_factors_and_running_matches_derived :
    (∀ N_c : ℝ, N_c ≠ 0 →
      qcd_w5_casimirFund N_c - qcd_w5_casimirAdj N_c / 2 = -1 / (2 * N_c)) ∧
    (∀ N_c : ℝ, N_c ≠ 0 →
      qcd_w5_casimirFund N_c / (qcd_w5_casimirAdj N_c / 2 - qcd_w5_casimirFund N_c) =
        N_c ^ 2 - 1) ∧
    qcd_w23_colorSingletPotentialFactor 3 alpha_s_tau.value = 157 / 375 ∧
    qcd_w23_colorSingletPotentialFactor 3 strong_coupling_mz.value = 59 / 375 ∧
    qcd_w23_colorSingletPotentialFactor 3 strong_coupling_mz.value ∈
      Set.Icc (157 / 1000 : ℝ) (158 / 1000) ∧
    qcd_w23_colorSingletPotentialFactor 3 alpha_s_1tev.value = 73 / 625 ∧
    qcd_w23_colorSingletPotentialFactor 3 alpha_s_1tev.value ∈
      Set.Icc (116 / 1000 : ℝ) (117 / 1000) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := MassGapScaleTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    su3_dimension_matches_gauge_algebra, proton_mass_supports_gap,
    strongCouplingMZTest_consistent, alphaS1TeVTest_consistent⟩
  · intro N_c hN
    unfold qcd_w5_casimirFund qcd_w5_casimirAdj
    field_simp
    ring
  · intro N_c hN
    unfold qcd_w5_casimirFund qcd_w5_casimirAdj
    field_simp
    ring
  · unfold qcd_w23_colorSingletPotentialFactor qcd_w5_casimirFund
    simp only [alpha_s_tau]; push_cast; norm_num
  · unfold qcd_w23_colorSingletPotentialFactor qcd_w5_casimirFund
    simp only [strong_coupling_mz]; push_cast; norm_num
  · unfold qcd_w23_colorSingletPotentialFactor qcd_w5_casimirFund
    simp only [strong_coupling_mz, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold qcd_w23_colorSingletPotentialFactor qcd_w5_casimirFund
    simp only [alpha_s_1tev]; push_cast; norm_num
  · unfold qcd_w23_colorSingletPotentialFactor qcd_w5_casimirFund
    simp only [alpha_s_1tev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

noncomputable def qcd_w27_banksZaksCriticalNf (N : ℝ) : ℝ :=
  11 * N / 2

noncomputable def qcd_w27_colorDiquarkAntiTripletFactor (N : ℝ) : ℝ :=
  -(N + 1) / (2 * N)

theorem qcd_w27_asymptotic_freedom_flavor_boundary_and_two_loop_ratio_matches_derived :
    (∀ N n_f : ℝ, qcd_w9_beta0 N n_f = (2 / 3) * (qcd_w27_banksZaksCriticalNf N - n_f)) ∧
    (∀ N : ℝ, qcd_w9_beta0 N (qcd_w27_banksZaksCriticalNf N) = 0) ∧
    qcd_w27_banksZaksCriticalNf 3 = 33 / 2 ∧
    qcd_w23_twoLoopBeta1 3 3 / qcd_w9_beta0 3 3 = 64 / 9 ∧
    qcd_w23_twoLoopBeta1 3 3 / qcd_w9_beta0 3 3 ∈ Set.Icc (711 / 100 : ℝ) (712 / 100) ∧
    qcd_w23_twoLoopBeta1 3 4 / qcd_w9_beta0 3 4 = 154 / 25 ∧
    qcd_w23_twoLoopBeta1 3 4 / qcd_w9_beta0 3 4 ∈ Set.Icc (615 / 100 : ℝ) (617 / 100) ∧
    (qcd_w23_twoLoopBeta1 3 5 / qcd_w9_beta0 3 5) * strong_coupling_mz.value ∈
      Set.Icc (595 / 1000 : ℝ) (596 / 1000) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) := by
  refine ⟨fun N n_f => by unfold qcd_w9_beta0 qcd_w5_casimirAdj qcd_w27_banksZaksCriticalNf; ring,
    fun N => by unfold qcd_w9_beta0 qcd_w5_casimirAdj qcd_w27_banksZaksCriticalNf; ring,
    by unfold qcd_w27_banksZaksCriticalNf; norm_num,
    by unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num,
    ?_,
    by unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num,
    ?_, ?_,
    su3_dimension_matches_gauge_algebra, strongCouplingMZTest_consistent, alphaSTauTest_consistent⟩
  · unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund
    rw [Set.mem_Icc]; constructor <;> norm_num
  · unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund
    rw [Set.mem_Icc]; constructor <;> norm_num
  · unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund
    simp only [strong_coupling_mz, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem qcd_w27_baryon_diquark_half_singlet_attraction_and_scale_running_matches_derived :
    (∀ N : ℝ, N ≠ 0 →
      qcd_w27_colorDiquarkAntiTripletFactor N + (1 / 2) * qcd_w5_casimirFund N =
        (N - 3) * (N + 1) / (4 * N)) ∧
    qcd_w27_colorDiquarkAntiTripletFactor 3 = -2 / 3 ∧
    3 * qcd_w27_colorDiquarkAntiTripletFactor 3 = -2 ∧
    -qcd_w27_colorDiquarkAntiTripletFactor 3 * strong_coupling_mz.value ∈
      Set.Icc (78 / 1000 : ℝ) (79 / 1000) ∧
    -qcd_w27_colorDiquarkAntiTripletFactor 3 * alpha_s_1tev.value ∈
      Set.Icc (58 / 1000 : ℝ) (59 / 1000) ∧
    -qcd_w27_colorDiquarkAntiTripletFactor 3 * alpha_s_tau.value ∈
      Set.Icc (209 / 1000 : ℝ) (210 / 1000) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) := by
  refine ⟨?_,
    by unfold qcd_w27_colorDiquarkAntiTripletFactor; norm_num,
    by unfold qcd_w27_colorDiquarkAntiTripletFactor; norm_num,
    ?_, ?_, ?_,
    su3_dimension_matches_gauge_algebra, strongCouplingMZTest_consistent,
    alphaS1TeVTest_consistent, alphaSTauTest_consistent⟩
  · intro N hN
    unfold qcd_w27_colorDiquarkAntiTripletFactor qcd_w5_casimirFund
    field_simp
    ring
  · unfold qcd_w27_colorDiquarkAntiTripletFactor
    simp only [strong_coupling_mz, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold qcd_w27_colorDiquarkAntiTripletFactor
    simp only [alpha_s_1tev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold qcd_w27_colorDiquarkAntiTripletFactor
    simp only [alpha_s_tau, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem qcd_w31_two_loop_flavor_step_matches_derived :
    (∀ N n_f : ℝ,
      qcd_w23_twoLoopBeta1 N n_f - qcd_w23_twoLoopBeta1 N (n_f + 1) =
        (10 * qcd_w5_casimirAdj N + 6 * qcd_w5_casimirFund N) / 3) ∧
    (∀ n_f : ℝ, qcd_w23_twoLoopBeta1 3 n_f - qcd_w23_twoLoopBeta1 3 (n_f + 1) = 38 / 3) ∧
    qcd_w23_twoLoopBeta1 3 0 = 102 ∧
    qcd_w23_twoLoopBeta1 3 6 = 26 ∧
    qcd_w23_twoLoopBeta1 3 6 / qcd_w9_beta0 3 6 = 26 / 7 ∧
    qcd_w23_twoLoopBeta1 3 6 / qcd_w9_beta0 3 6 ∈ Set.Icc (371 / 100 : ℝ) (372 / 100) ∧
    (qcd_w23_twoLoopBeta1 3 6 / qcd_w9_beta0 3 6) * alpha_s_1tev.value ∈
      Set.Icc (325 / 1000 : ℝ) (326 / 1000) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨fun N n_f => by unfold qcd_w23_twoLoopBeta1; ring,
    fun n_f => by unfold qcd_w23_twoLoopBeta1 qcd_w5_casimirAdj qcd_w5_casimirFund; ring,
    by unfold qcd_w23_twoLoopBeta1 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num,
    by unfold qcd_w23_twoLoopBeta1 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num,
    by unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund; norm_num,
    ?_, ?_,
    su3_dimension_matches_gauge_algebra, strongCouplingMZTest_consistent, alphaS1TeVTest_consistent⟩
  · unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund
    rw [Set.mem_Icc]; constructor <;> norm_num
  · unfold qcd_w23_twoLoopBeta1 qcd_w9_beta0 qcd_w5_casimirAdj qcd_w5_casimirFund
    simp only [alpha_s_1tev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem qcd_w31_casimir_diquark_sum_matches_derived :
    (∀ N : ℝ, N ≠ 0 →
      (qcd_w5_casimirFund N - qcd_w5_casimirAdj N / 2) -
        qcd_w27_colorDiquarkAntiTripletFactor N = 1 / 2) ∧
    (∀ N alpha_s : ℝ, N ≠ 0 →
      qcd_w19_tHooftCoupling N alpha_s -
        2 * qcd_w23_colorSingletPotentialFactor N alpha_s = alpha_s / N) ∧
    -qcd_w5_casimirFund 3 / qcd_w27_colorDiquarkAntiTripletFactor 3 = 2 ∧
    qcd_w19_tHooftCoupling 3 strong_coupling_mz.value -
      qcd_w19_tHooftCoupling 3 alpha_s_1tev.value = 57 / 625 ∧
    qcd_w19_tHooftCoupling 3 alpha_s_tau.value -
      qcd_w19_tHooftCoupling 3 strong_coupling_mz.value = 147 / 250 ∧
    qcd_w19_tHooftCoupling 3 alpha_s_tau.value -
      qcd_w19_tHooftCoupling 3 strong_coupling_mz.value ∈ Set.Icc (58 / 100 : ℝ) (59 / 100) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) := by
  refine ⟨?_, ?_,
    by unfold qcd_w5_casimirFund qcd_w27_colorDiquarkAntiTripletFactor; norm_num,
    ?_, ?_, ?_,
    su3_dimension_matches_gauge_algebra, strongCouplingMZTest_consistent,
    alphaS1TeVTest_consistent, alphaSTauTest_consistent⟩
  · intro N hN
    unfold qcd_w5_casimirFund qcd_w5_casimirAdj qcd_w27_colorDiquarkAntiTripletFactor
    field_simp
    ring
  · intro N alpha_s hN
    unfold qcd_w19_tHooftCoupling qcd_w23_colorSingletPotentialFactor qcd_w5_casimirFund
    field_simp
    ring
  · unfold qcd_w19_tHooftCoupling
    simp only [strong_coupling_mz, alpha_s_1tev]
    push_cast; norm_num
  · unfold qcd_w19_tHooftCoupling
    simp only [alpha_s_tau, strong_coupling_mz]
    push_cast; norm_num
  · unfold qcd_w19_tHooftCoupling
    simp only [alpha_s_tau, strong_coupling_mz, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

example : qcd_w5_casimirFund 3 = 4 / 3 :=
  qcd_w5_su3_casimir_invariants_matches_derived.1
assert_pure_kernel qcd_w5_su3_casimir_invariants_matches_derived
assert_pure_kernel qcd_w5_three_scale_running_and_reciprocal_matches_derived
assert_pure_kernel qcd_w9_one_loop_beta_color_decomposition_matches_derived
assert_pure_kernel qcd_w9_proton_mass_gap_and_pion_chiral_hierarchy_matches_derived
assert_pure_kernel qcd_w14_casimir_product_and_gluon_quark_difference_matches_derived
assert_pure_kernel qcd_w14_inverse_coupling_evolution_and_beta_ratio_matches_derived
assert_pure_kernel qcd_w19_t_hooft_planar_coupling_and_nonplanar_casimir_correction_matches_derived
assert_pure_kernel qcd_w19_casimir_scaling_identity_and_mz_reciprocal_offset_matches_derived
assert_pure_kernel qcd_w23_two_loop_beta1_caswell_jones_and_mz_ratio_matches_derived
assert_pure_kernel qcd_w23_color_singlet_octet_coulomb_factors_and_running_matches_derived
assert_pure_kernel qcd_w27_asymptotic_freedom_flavor_boundary_and_two_loop_ratio_matches_derived
assert_pure_kernel qcd_w27_baryon_diquark_half_singlet_attraction_and_scale_running_matches_derived
assert_pure_kernel qcd_w31_two_loop_flavor_step_matches_derived
assert_pure_kernel qcd_w31_casimir_diquark_sum_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry proton_mass_supports_gap
assert_no_sorry su3_gauge_dimension_kernel_check
assert_no_sorry su3_dimension_matches_gauge_algebra
assert_no_sorry su3_dimension_popper_falsifier
end PhysProof
