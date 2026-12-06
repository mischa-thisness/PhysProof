import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.GUT.CouplingUnification
import Mathlib.Util.AssertNoSorry

/-! GUT & Symmetry Breaking Validation — Validates GUT candidates against proton decay limits and the weak mixing angle. -/

set_option linter.style.longLine false
namespace PhysProof

def proton_lifetime_limit : Measurement where
  experimentName := "Proton lifetime p -> e+ pi0 (Super-K)"
  source := "Takenaka et al., Phys. Rev. D 102, 112011 (2020)"
  doi := "10.1103/PhysRevD.102.112011"
  year := 2020
  value := 24 * 10^33
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.time_

def proton_lifetime_nuK_limit : Measurement where
  experimentName := "Proton lifetime p -> nubar K+ (Super-K)"
  source := "Super-Kamiokande, Phys. Rev. D 90, 072005 (2014)"
  doi := "10.1103/PhysRevD.90.072005"
  year := 2014
  value := 59 * 10 ^ 32
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.time_

def weak_mixing_angle_pdg : Measurement where
  experimentName := "Weak mixing angle sin^2 theta_W(M_Z)"
  source := "PDG 2020 MS-bar scheme"
  doi := "10.1093/ptep/ptaa104"
  year := 2020
  value := 23121 / 100000
  uncertainty := 4 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem su5_minimal_falsified :
    ¬ ((10 : ℝ)^31 ≥ (proton_lifetime_limit.value : ℝ) - proton_lifetime_limit.uncertainty) := by
  simp [proton_lifetime_limit]
  norm_num

inductive ProtonStabilityTest : Type

noncomputable instance : TestablePrediction ProtonStabilityTest where
  theoreticalBound := Set.Ici (10 ^ 34 : ℝ)
  measurement := proton_lifetime_limit

theorem protonStabilityTest_consistent :
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) := by
  change Set.Icc ((proton_lifetime_limit.value : ℝ) - proton_lifetime_limit.uncertainty)
      ((proton_lifetime_limit.value : ℝ) + proton_lifetime_limit.uncertainty) ⊆
      Set.Ici (10 ^ 34 : ℝ)
  rw [Set.Icc_subset_Ici_iff proton_lifetime_limit.interval_nonempty]
  norm_num [proton_lifetime_limit]

theorem su5_prediction_not_in_stability_band :
    (10 : ℝ) ^ 31 ∉ TestablePrediction.theoreticalBound (alpha := ProtonStabilityTest) := by
  change (10 : ℝ) ^ 31 ∉ Set.Ici (10 ^ 34 : ℝ)
  simp only [Set.mem_Ici, not_le]
  norm_num

theorem proton_stability_floor_from_gut_scale :
    protonLifetime_from_gut (2 * 10 ^ 16) (1 / 25) (938 / 1000)
        * (6582 / 10 ^ 28) / 31560000 ≥ (10 : ℝ) ^ 34 := by
  simp only [protonLifetime_from_gut]
  norm_num

theorem proton_stability_floor_crossing_bracket :
    protonLifetime_from_gut (48 * 10 ^ 14) (1 / 25) (938 / 1000)
        * (6582 / 10 ^ 28) / 31560000 < (10 : ℝ) ^ 34 ∧
    (10 : ℝ) ^ 34 ≤ protonLifetime_from_gut (5 * 10 ^ 15) (1 / 25) (938 / 1000)
        * (6582 / 10 ^ 28) / 31560000 := by
  constructor <;> (simp only [protonLifetime_from_gut]; norm_num)

theorem minimal_susy_su5_refuted_by_superk :
    ¬ ((10 : ℝ) ^ 31 ≥ (proton_lifetime_nuK_limit.value : ℝ)
        - proton_lifetime_nuK_limit.uncertainty) := by
  simp [proton_lifetime_nuK_limit]
  norm_num

theorem superK_excludes_5e33_lifetimes :
    ¬ proton_lifetime_limit.consistentWith (Set.Iic (5 * 10 ^ 33 : ℝ)) := by
  intro hc
  have h := hc (Measurement.value_mem_interval proton_lifetime_limit)
  simp only [Set.mem_Iic] at h
  norm_num [proton_lifetime_limit] at h

noncomputable def minimalSU5_lifetime_years (M_X α_GUT : ℝ) : ℝ :=
  protonLifetime_from_gut M_X α_GUT (938 / 1000) * (6582 / 10 ^ 28) / 31560000

theorem minimalSU5_lifetime_bracket_at_1e15 :
    4 * 10 ^ 31 < minimalSU5_lifetime_years (10 ^ 15) (1 / 40) ∧
    minimalSU5_lifetime_years (10 ^ 15) (1 / 40) < 5 * 10 ^ 31 := by
  constructor <;>
    (simp only [minimalSU5_lifetime_years, protonLifetime_from_gut]; norm_num)

theorem superk_nuK_excludes_minimalSU5_region
    (M_X : ℝ) (hM : 0 < M_X) (hcap : M_X ≤ 106 * 10 ^ 13)
    (κ : ℝ) (_hκlo : 1 / 100 ≤ κ) (hκhi : κ ≤ 100) :
    κ * minimalSU5_lifetime_years M_X (1 / 40) < 59 * 10 ^ 32 := by
  have hc : (0 : ℝ) < (6582 / 10 ^ 28) / (31560000 * ((1 / 40 : ℝ) ^ 2 * (938 / 1000) ^ 5)) := by
    norm_num
  have hrw : ∀ M : ℝ, minimalSU5_lifetime_years M (1 / 40)
      = M ^ 4 * ((6582 / 10 ^ 28) / (31560000 * ((1 / 40 : ℝ) ^ 2 * (938 / 1000) ^ 5))) := by
    intro M
    simp only [minimalSU5_lifetime_years, protonLifetime_from_gut]
    ring
  rw [hrw]
  have hpow : M_X ^ 4 ≤ (106 * 10 ^ 13 : ℝ) ^ 4 := by
    apply pow_le_pow_left₀ hM.le hcap
  calc κ * (M_X ^ 4 * ((6582 / 10 ^ 28) / (31560000 * ((1 / 40 : ℝ) ^ 2 * (938 / 1000) ^ 5))))
      ≤ 100 * ((106 * 10 ^ 13 : ℝ) ^ 4
          * ((6582 / 10 ^ 28) / (31560000 * ((1 / 40 : ℝ) ^ 2 * (938 / 1000) ^ 5)))) := by
        apply mul_le_mul hκhi (mul_le_mul_of_nonneg_right hpow hc.le) (by positivity)
          (by norm_num)
    _ < 59 * 10 ^ 32 := by norm_num

theorem superk_nuK_exclusion_edge_bracket :
    100 * minimalSU5_lifetime_years (106 * 10 ^ 13) (1 / 40) < 59 * 10 ^ 32 ∧
    59 * 10 ^ 32 < 100 * minimalSU5_lifetime_years (107 * 10 ^ 13) (1 / 40) := by
  constructor <;>
    (simp only [minimalSU5_lifetime_years, protonLifetime_from_gut]; norm_num)

theorem superk_epi0_excludes_minimalSU5_region
    (M_X : ℝ) (hM : 0 < M_X) (hcap : M_X ≤ 14 * 10 ^ 14)
    (κ : ℝ) (_hκlo : 1 / 100 ≤ κ) (hκhi : κ ≤ 100) :
    κ * minimalSU5_lifetime_years M_X (1 / 40) < 24 * 10 ^ 33 := by
  have hc : (0 : ℝ) < (6582 / 10 ^ 28) / (31560000 * ((1 / 40 : ℝ) ^ 2 * (938 / 1000) ^ 5)) := by
    norm_num
  have hrw : ∀ M : ℝ, minimalSU5_lifetime_years M (1 / 40)
      = M ^ 4 * ((6582 / 10 ^ 28) / (31560000 * ((1 / 40 : ℝ) ^ 2 * (938 / 1000) ^ 5))) := by
    intro M
    simp only [minimalSU5_lifetime_years, protonLifetime_from_gut]
    ring
  rw [hrw]
  have hpow : M_X ^ 4 ≤ (14 * 10 ^ 14 : ℝ) ^ 4 := by
    apply pow_le_pow_left₀ hM.le hcap
  calc κ * (M_X ^ 4 * ((6582 / 10 ^ 28) / (31560000 * ((1 / 40 : ℝ) ^ 2 * (938 / 1000) ^ 5))))
      ≤ 100 * ((14 * 10 ^ 14 : ℝ) ^ 4
          * ((6582 / 10 ^ 28) / (31560000 * ((1 / 40 : ℝ) ^ 2 * (938 / 1000) ^ 5)))) := by
        apply mul_le_mul hκhi (mul_le_mul_of_nonneg_right hpow hc.le) (by positivity)
          (by norm_num)
    _ < 24 * 10 ^ 33 := by norm_num

inductive WeakMixingAngleTest : Type

noncomputable instance : TestablePrediction WeakMixingAngleTest where
  theoreticalBound := Set.Icc (22/100) (24/100)
  measurement := weak_mixing_angle_pdg

theorem weakMixingAngleTest_consistent :
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  change weak_mixing_angle_pdg.consistentWith (Set.Icc (22/100) (24/100))
  apply Measurement.consistentWith_Icc
  · norm_num [weak_mixing_angle_pdg]
  · norm_num [weak_mixing_angle_pdg]

theorem weak_mixing_angle_matches_derived :
    weinbergAngle_running 59.0 29.57 ∈
        Set.Icc ((231 : ℝ) / 1000) ((2315 : ℝ) / 10000) ∧
      weak_mixing_angle_pdg.consistentWith
        (Set.Icc ((231 : ℝ) / 1000) ((2315 : ℝ) / 10000)) ∧
      Set.Icc ((231 : ℝ) / 1000) ((2315 : ℝ) / 10000) ⊆
        Set.Icc (22 / 100 : ℝ) (24 / 100) := by
  refine ⟨weinbergAngle_running_MZ_band, ?_, ?_⟩
  · apply Measurement.consistentWith_Icc
    · norm_num [weak_mixing_angle_pdg]
    · norm_num [weak_mixing_angle_pdg]
  · intro x hx
    rw [Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem weinberg_GUT_value_excluded_from_MZ_band (α_inv : ℝ) (hα : α_inv > 0) :
    weinbergAngle_running α_inv α_inv ∉ Set.Icc ((22 : ℝ) / 100) ((24 : ℝ) / 100) := by
  rw [weinbergAngle_at_GUT α_inv hα]
  simp only [Set.mem_Icc, not_and, not_le]
  intro _
  norm_num

theorem weinberg_GUT_literal_excluded_from_MZ_band :
    (weinbergAngle_GUT : ℝ) = weinbergAngle_running 1 1 ∧
    (weinbergAngle_GUT : ℝ) ∉ Set.Icc ((22 : ℝ) / 100) ((24 : ℝ) / 100) :=
  ⟨(weinbergAngle_running_eq_GUT 1 one_pos).symm,
   by rw [← weinbergAngle_running_eq_GUT 1 one_pos]
      exact weinberg_GUT_value_excluded_from_MZ_band 1 one_pos⟩

theorem gut_val_proton_stability_floor_matches_derived :
    protonLifetime_from_gut (2 * 10 ^ 16) (1 / 25) (938 / 1000)
        * (6582 / 10 ^ 28) / 31560000 ≥ (10 : ℝ) ^ 34 ∧
    (protonLifetime_from_gut (48 * 10 ^ 14) (1 / 25) (938 / 1000)
        * (6582 / 10 ^ 28) / 31560000 < (10 : ℝ) ^ 34 ∧
     (10 : ℝ) ^ 34 ≤ protonLifetime_from_gut (5 * 10 ^ 15) (1 / 25) (938 / 1000)
        * (6582 / 10 ^ 28) / 31560000) ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) :=
  ⟨proton_stability_floor_from_gut_scale,
   proton_stability_floor_crossing_bracket,
   protonStabilityTest_consistent⟩

assert_pure_kernel gut_val_proton_stability_floor_matches_derived

theorem gut_val_minimal_su5_exclusion_matches_derived :
    (4 * 10 ^ 31 < minimalSU5_lifetime_years (10 ^ 15) (1 / 40) ∧
     minimalSU5_lifetime_years (10 ^ 15) (1 / 40) < 5 * 10 ^ 31) ∧
    (100 * minimalSU5_lifetime_years (106 * 10 ^ 13) (1 / 40) < 59 * 10 ^ 32 ∧
     59 * 10 ^ 32 < 100 * minimalSU5_lifetime_years (107 * 10 ^ 13) (1 / 40)) ∧
    (10 : ℝ) ^ 31 ∉ TestablePrediction.theoreticalBound (alpha := ProtonStabilityTest) :=
  ⟨minimalSU5_lifetime_bracket_at_1e15,
   superk_nuK_exclusion_edge_bracket,
   su5_prediction_not_in_stability_band⟩

assert_pure_kernel gut_val_minimal_su5_exclusion_matches_derived

example :
    4 * 10 ^ 31 < minimalSU5_lifetime_years (10 ^ 15) (1 / 40) ∧
    minimalSU5_lifetime_years (10 ^ 15) (1 / 40) < 5 * 10 ^ 31 :=
  gut_val_minimal_su5_exclusion_matches_derived.1

theorem gut_w7_sm_mssm_unification_asymmetry_matches_derived :
    (∀ M : ℝ, ¬ unification_condition betaCoeff_SM measuredCouplings M) ∧
    (|(measuredCouplings.α1_inv - measuredCouplings.α2_inv) /
        ((betaCoeff_MSSM.b2 : ℝ) - (betaCoeff_MSSM.b1 : ℝ)) -
      (measuredCouplings.α2_inv - measuredCouplings.α3_inv) /
        ((betaCoeff_MSSM.b3 : ℝ) - (betaCoeff_MSSM.b2 : ℝ))| <
      (1 / 200) * ((measuredCouplings.α2_inv - measuredCouplings.α3_inv) /
        ((betaCoeff_MSSM.b3 : ℝ) - (betaCoeff_MSSM.b2 : ℝ)))) ∧
    ((1 / 4) * ((measuredCouplings.α2_inv - measuredCouplings.α3_inv) /
        ((betaCoeff_SM.b3 : ℝ) - (betaCoeff_SM.b2 : ℝ))) <
      |(measuredCouplings.α1_inv - measuredCouplings.α2_inv) /
        ((betaCoeff_SM.b2 : ℝ) - (betaCoeff_SM.b1 : ℝ)) -
      (measuredCouplings.α2_inv - measuredCouplings.α3_inv) /
        ((betaCoeff_SM.b3 : ℝ) - (betaCoeff_SM.b2 : ℝ))|) ∧
    ((weinbergAngle_GUT : ℝ) = weinbergAngle_running 1 1 ∧
      (weinbergAngle_GUT : ℝ) ∉ Set.Icc ((22 : ℝ) / 100) ((24 : ℝ) / 100)) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) :=
  ⟨sm_couplings_do_not_unify,
   mssm_crossing_scales_agree,
   sm_crossing_scales_disagree,
   weinberg_GUT_literal_excluded_from_MZ_band,
   weakMixingAngleTest_consistent⟩

assert_pure_kernel gut_w7_sm_mssm_unification_asymmetry_matches_derived

theorem gut_w7_parametric_su5_and_susy_kaon_exclusion_matches_derived :
    (∀ M_X α_GUT m_p : ℝ, ∀ (hM : 0 < M_X) (hα : 0 < α_GUT) (hm : 0 < m_p),
      protonLifetime_scaling M_X α_GUT m_p hM hα hm =
        protonLifetime_from_gut M_X α_GUT m_p) ∧
    (∀ M_X : ℝ, 0 < M_X → M_X ≤ 106 * 10 ^ 13 →
      ∀ κ : ℝ, 1 / 100 ≤ κ → κ ≤ 100 →
        κ * minimalSU5_lifetime_years M_X (1 / 40) < 59 * 10 ^ 32) ∧
    (∀ M_X : ℝ, 0 < M_X → M_X ≤ 14 * 10 ^ 14 →
      ∀ κ : ℝ, 1 / 100 ≤ κ → κ ≤ 100 →
        κ * minimalSU5_lifetime_years M_X (1 / 40) < 24 * 10 ^ 33) ∧
    ¬ ((10 : ℝ) ^ 31 ≥ (proton_lifetime_nuK_limit.value : ℝ)
        - proton_lifetime_nuK_limit.uncertainty) ∧
    ¬ proton_lifetime_limit.consistentWith (Set.Iic (5 * 10 ^ 33 : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) :=
  ⟨protonLifetime_scaling_eq_from_gut,
   superk_nuK_excludes_minimalSU5_region,
   superk_epi0_excludes_minimalSU5_region,
   minimal_susy_su5_refuted_by_superk,
   superK_excludes_5e33_lifetimes,
   protonStabilityTest_consistent⟩

assert_pure_kernel gut_w7_parametric_su5_and_susy_kaon_exclusion_matches_derived

example :
    ∀ M : ℝ, ¬ unification_condition betaCoeff_SM measuredCouplings M :=
  gut_w7_sm_mssm_unification_asymmetry_matches_derived.1

theorem gut_s990_quartic_scale_doubling_and_kaon_margin_matches_derived :
    (∀ M_X α_GUT : ℝ,
      minimalSU5_lifetime_years (2 * M_X) α_GUT =
        16 * minimalSU5_lifetime_years M_X α_GUT) ∧
    proton_lifetime_limit.value / proton_lifetime_nuK_limit.value = 240 / 59 ∧
    proton_lifetime_limit.value - proton_lifetime_nuK_limit.value = 181 * 10 ^ 32 ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) := by
  refine ⟨?_, ?_, ?_, protonStabilityTest_consistent⟩
  · intro M_X α_GUT
    simp only [minimalSU5_lifetime_years, protonLifetime_from_gut]
    ring
  · norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit]
  · norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit]

assert_pure_kernel gut_s990_quartic_scale_doubling_and_kaon_margin_matches_derived

theorem gut_s990_weinberg_complement_and_pdg_margin_matches_derived :
    (∀ α_inv : ℝ, α_inv > 0 → 1 - weinbergAngle_running α_inv α_inv = 5 / 8) ∧
    (weak_mixing_angle_pdg.value - weak_mixing_angle_pdg.uncertainty) - 231 / 1000 =
      17 / 100000 ∧
    2315 / 10000 - (weak_mixing_angle_pdg.value + weak_mixing_angle_pdg.uncertainty) =
      25 / 100000 ∧
    weinbergAngle_running 59.0 29.57 ∈ Set.Icc ((231 : ℝ) / 1000) ((2315 : ℝ) / 10000) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨?_, ?_, ?_, weinbergAngle_running_MZ_band, weakMixingAngleTest_consistent⟩
  · intro α_inv hα
    rw [weinbergAngle_at_GUT α_inv hα]
    norm_num
  · norm_num [weak_mixing_angle_pdg]
  · norm_num [weak_mixing_angle_pdg]

assert_pure_kernel gut_s990_weinberg_complement_and_pdg_margin_matches_derived

theorem gut_s994_sm_vs_mssm_beta_slope_ratios_and_weinberg_gap_matches_derived :
    (betaCoeff_SM.b1 - betaCoeff_SM.b2) / (betaCoeff_SM.b2 - betaCoeff_SM.b3) = 218 / 115 ∧
    (betaCoeff_MSSM.b1 - betaCoeff_MSSM.b2) / (betaCoeff_MSSM.b2 - betaCoeff_MSSM.b3) = 7 / 5 ∧
    ((betaCoeff_SM.b1 - betaCoeff_SM.b2) / (betaCoeff_SM.b2 - betaCoeff_SM.b3)) -
      ((betaCoeff_MSSM.b1 - betaCoeff_MSSM.b2) / (betaCoeff_MSSM.b2 - betaCoeff_MSSM.b3)) =
      57 / 115 ∧
    weinbergAngle_GUT - weak_mixing_angle_pdg.value = 14379 / 100000 ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨by norm_num [betaCoeff_SM],
          by norm_num [betaCoeff_MSSM],
          by norm_num [betaCoeff_SM, betaCoeff_MSSM],
          by norm_num [weinbergAngle_GUT, weak_mixing_angle_pdg],
          weakMixingAngleTest_consistent⟩

assert_pure_kernel gut_s994_sm_vs_mssm_beta_slope_ratios_and_weinberg_gap_matches_derived

theorem gut_s994_inverse_quadratic_alpha_gut_scaling_and_superk_decade_gap_matches_derived :
    (∀ M_X α_GUT : ℝ, α_GUT ≠ 0 →
      minimalSU5_lifetime_years M_X (α_GUT / 2) =
        4 * minimalSU5_lifetime_years M_X α_GUT) ∧
    (∀ M_X α_GUT : ℝ, α_GUT ≠ 0 →
      minimalSU5_lifetime_years (2 * M_X) (α_GUT / 2) =
        64 * minimalSU5_lifetime_years M_X α_GUT) ∧
    proton_lifetime_limit.value / (10 ^ 31 : ℚ) = 2400 ∧
    proton_lifetime_nuK_limit.value / (10 ^ 31 : ℚ) = 590 ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) := by
  refine ⟨?_, ?_,
          by norm_num [proton_lifetime_limit],
          by norm_num [proton_lifetime_nuK_limit],
          protonStabilityTest_consistent⟩
  · intro M_X α_GUT hα
    simp only [minimalSU5_lifetime_years, protonLifetime_from_gut]
    field_simp [hα]
    ring
  · intro M_X α_GUT hα
    simp only [minimalSU5_lifetime_years, protonLifetime_from_gut]
    field_simp [hα]
    ring

assert_pure_kernel gut_s994_inverse_quadratic_alpha_gut_scaling_and_superk_decade_gap_matches_derived

theorem gut_s998_proton_mass_fifth_power_scaling_and_superk_channel_sum_matches_derived :
    (∀ c M_X α_GUT m_p : ℝ, c ≠ 0 →
      protonLifetime_from_gut M_X α_GUT (c * m_p) =
        c⁻¹ ^ 5 * protonLifetime_from_gut M_X α_GUT m_p) ∧
    (∀ c M_X α_GUT m_p : ℝ, c ≠ 0 →
      protonLifetime_from_gut (c * M_X) α_GUT (c * m_p) =
        c⁻¹ * protonLifetime_from_gut M_X α_GUT m_p) ∧
    proton_lifetime_limit.value + proton_lifetime_nuK_limit.value = 299 * 10 ^ 32 ∧
    proton_lifetime_limit.value - proton_lifetime_nuK_limit.value = 181 * 10 ^ 32 ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) := by
  refine ⟨?_, ?_,
          by norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit],
          by norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit],
          protonStabilityTest_consistent⟩
  · intro c M_X α_GUT m_p hc
    unfold protonLifetime_from_gut
    field_simp [hc]
  · intro c M_X α_GUT m_p hc
    unfold protonLifetime_from_gut
    field_simp [hc]

assert_pure_kernel gut_s998_proton_mass_fifth_power_scaling_and_superk_channel_sum_matches_derived

theorem gut_s998_complement_weinberg_angle_and_mz_running_complement_matches_derived :
    (∀ α1_inv α2_inv : ℝ, 5 * α1_inv + 3 * α2_inv ≠ 0 →
      1 - weinbergAngle_running α1_inv α2_inv =
        5 * α1_inv / (5 * α1_inv + 3 * α2_inv)) ∧
    (∀ α_inv : ℝ, α_inv ≠ 0 →
      1 - weinbergAngle_running α_inv α_inv = 5 / 8) ∧
    1 - weinbergAngle_GUT = 5 / 8 ∧
    1 - weak_mixing_angle_pdg.value = 76879 / 100000 ∧
    (1 - weak_mixing_angle_pdg.value) - (1 - weinbergAngle_GUT) = 14379 / 100000 ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨?_, ?_,
          by norm_num [weinbergAngle_GUT],
          by norm_num [weak_mixing_angle_pdg],
          by norm_num [weak_mixing_angle_pdg, weinbergAngle_GUT],
          weakMixingAngleTest_consistent⟩
  · intro α1_inv α2_inv hsum
    unfold weinbergAngle_running
    field_simp [hsum]
    ring
  · intro α_inv hα
    unfold weinbergAngle_running
    have h8 : 5 * α_inv + 3 * α_inv = 8 * α_inv := by ring
    rw [h8, mul_div_mul_right 3 8 hα]
    norm_num

assert_pure_kernel gut_s998_complement_weinberg_angle_and_mz_running_complement_matches_derived

theorem gut_s1002_joint_scale_coupling_invariance_and_superk_harmonic_bounds_matches_derived :
    (∀ c M_X α_GUT m_p : ℝ, c ≠ 0 →
      protonLifetime_from_gut (c * M_X) (c ^ 2 * α_GUT) m_p =
        protonLifetime_from_gut M_X α_GUT m_p) ∧
    (∀ c M_X α_GUT m_p : ℝ, c ≠ 0 →
      protonLifetime_from_gut (c ^ 5 * M_X) α_GUT (c ^ 4 * m_p) =
        protonLifetime_from_gut M_X α_GUT m_p) ∧
    (proton_lifetime_limit.value + proton_lifetime_nuK_limit.value) /
      (proton_lifetime_limit.value - proton_lifetime_nuK_limit.value) = 299 / 181 ∧
    4 * proton_lifetime_nuK_limit.value < proton_lifetime_limit.value ∧
    proton_lifetime_limit.value < 5 * proton_lifetime_nuK_limit.value ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) := by
  refine ⟨?_, ?_,
          by norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit],
          by norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit],
          by norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit],
          protonStabilityTest_consistent⟩
  · intro c M_X α_GUT m_p hc
    unfold protonLifetime_from_gut
    field_simp [hc]
  · intro c M_X α_GUT m_p hc
    unfold protonLifetime_from_gut
    field_simp [hc]

assert_pure_kernel gut_s1002_joint_scale_coupling_invariance_and_superk_harmonic_bounds_matches_derived

theorem gut_s1002_weinberg_tangent_squared_ratio_and_pdg_window_slacks_matches_derived :
    (∀ α1_inv α2_inv : ℝ, 5 * α1_inv + 3 * α2_inv ≠ 0 → α1_inv ≠ 0 →
      weinbergAngle_running α1_inv α2_inv / (1 - weinbergAngle_running α1_inv α2_inv) =
        (3 / 5) * (α2_inv / α1_inv)) ∧
    weinbergAngle_GUT / (1 - weinbergAngle_GUT) = 3 / 5 ∧
    weak_mixing_angle_pdg.value / (1 - weak_mixing_angle_pdg.value) = 23121 / 76879 ∧
    (weak_mixing_angle_pdg.value - weak_mixing_angle_pdg.uncertainty) - 231 / 1000 = 17 / 100000 ∧
    232 / 1000 - (weak_mixing_angle_pdg.value + weak_mixing_angle_pdg.uncertainty) = 3 / 4000 ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨?_,
          by norm_num [weinbergAngle_GUT],
          by norm_num [weak_mixing_angle_pdg],
          by norm_num [weak_mixing_angle_pdg],
          by norm_num [weak_mixing_angle_pdg],
          weakMixingAngleTest_consistent⟩
  intro α1_inv α2_inv hsum hα1
  unfold weinbergAngle_running
  field_simp [hsum, hα1]
  ring

assert_pure_kernel gut_s1002_weinberg_tangent_squared_ratio_and_pdg_window_slacks_matches_derived

theorem gut_s1006_reciprocal_coupling_proton_scaling_and_superk_floor_excess_matches_derived :
    (∀ c M_X α_GUT m_p : ℝ, c ≠ 0 →
      protonLifetime_from_gut M_X (α_GUT / c) m_p =
        c ^ 2 * protonLifetime_from_gut M_X α_GUT m_p) ∧
    (∀ c M_X α_GUT m_p : ℝ, c ≠ 0 →
      protonLifetime_from_gut M_X α_GUT (m_p / c) =
        c ^ 5 * protonLifetime_from_gut M_X α_GUT m_p) ∧
    proton_lifetime_limit.value - 10 ^ 34 = 14 * 10 ^ 33 ∧
    10 ^ 34 - proton_lifetime_nuK_limit.value = 41 * 10 ^ 32 ∧
    (proton_lifetime_limit.value - 10 ^ 34) /
      (10 ^ 34 - proton_lifetime_nuK_limit.value) = 140 / 41 ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) := by
  refine ⟨?_, ?_,
          by norm_num [proton_lifetime_limit],
          by norm_num [proton_lifetime_nuK_limit],
          by norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit],
          protonStabilityTest_consistent⟩
  · intro c M_X α_GUT m_p hc
    unfold protonLifetime_from_gut
    field_simp [hc]
  · intro c M_X α_GUT m_p hc
    unfold protonLifetime_from_gut
    field_simp [hc]

assert_pure_kernel gut_s1006_reciprocal_coupling_proton_scaling_and_superk_floor_excess_matches_derived

theorem gut_s1006_sm_mssm_beta_shifts_and_weinberg_cotangent_ratio_matches_derived :
    (∀ α1_inv α2_inv : ℝ, 5 * α1_inv + 3 * α2_inv ≠ 0 → α2_inv ≠ 0 →
      (1 - weinbergAngle_running α1_inv α2_inv) / weinbergAngle_running α1_inv α2_inv =
        (5 / 3) * (α1_inv / α2_inv)) ∧
    (1 - weinbergAngle_GUT) / weinbergAngle_GUT = 5 / 3 ∧
    (1 - weak_mixing_angle_pdg.value) / weak_mixing_angle_pdg.value = 76879 / 23121 ∧
    betaCoeff_SM.b1 - betaCoeff_MSSM.b1 = 5 / 2 ∧
    betaCoeff_SM.b2 - betaCoeff_MSSM.b2 = 25 / 6 ∧
    betaCoeff_SM.b3 - betaCoeff_MSSM.b3 = 4 ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨?_,
          by norm_num [weinbergAngle_GUT],
          by norm_num [weak_mixing_angle_pdg],
          by norm_num [betaCoeff_MSSM, betaCoeff_SM],
          by norm_num [betaCoeff_MSSM, betaCoeff_SM],
          by norm_num [betaCoeff_MSSM, betaCoeff_SM],
          weakMixingAngleTest_consistent⟩
  intro α1_inv α2_inv hsum hα2
  unfold weinbergAngle_running
  field_simp [hsum, hα2]
  ring

assert_pure_kernel gut_s1006_sm_mssm_beta_shifts_and_weinberg_cotangent_ratio_matches_derived

theorem gut_s1010_joint_mass_scale_matches_derived :
    (∀ c M_X α_GUT m_p : ℝ, c ≠ 0 →
      protonLifetime_from_gut (c * M_X) (c * α_GUT) (c * m_p) =
        c⁻¹ ^ 3 * protonLifetime_from_gut M_X α_GUT m_p) ∧
    (∀ c M_X α_GUT m_p : ℝ, c ≠ 0 →
      protonLifetime_from_gut (M_X / c) α_GUT m_p =
        c⁻¹ ^ 4 * protonLifetime_from_gut M_X α_GUT m_p) ∧
    (proton_lifetime_limit.value + proton_lifetime_nuK_limit.value) / 2 =
      299 * 10 ^ 32 / 2 ∧
    (proton_lifetime_limit.value - proton_lifetime_nuK_limit.value) / 2 =
      181 * 10 ^ 32 / 2 ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) := by
  refine ⟨?_, ?_,
          by norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit],
          by norm_num [proton_lifetime_limit, proton_lifetime_nuK_limit],
          protonStabilityTest_consistent⟩
  · intro c M_X α_GUT m_p hc
    unfold protonLifetime_from_gut
    field_simp [hc]
  · intro c M_X α_GUT m_p hc
    unfold protonLifetime_from_gut
    field_simp [hc]

assert_pure_kernel gut_s1010_joint_mass_scale_matches_derived

theorem gut_s1010_weinberg_product_matches_derived :
    (∀ α1_inv α2_inv : ℝ, 5 * α1_inv + 3 * α2_inv ≠ 0 →
      weinbergAngle_running α1_inv α2_inv * (1 - weinbergAngle_running α1_inv α2_inv) =
        15 * α1_inv * α2_inv / (5 * α1_inv + 3 * α2_inv) ^ 2) ∧
    weinbergAngle_GUT * (1 - weinbergAngle_GUT) = 15 / 64 ∧
    ((weak_mixing_angle_pdg.value - weak_mixing_angle_pdg.uncertainty) - 231 / 1000) +
      (232 / 1000 - (weak_mixing_angle_pdg.value + weak_mixing_angle_pdg.uncertainty)) =
      23 / 25000 ∧
    (232 / 1000 - (weak_mixing_angle_pdg.value + weak_mixing_angle_pdg.uncertainty)) /
      ((weak_mixing_angle_pdg.value - weak_mixing_angle_pdg.uncertainty) - 231 / 1000) =
      75 / 17 ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨?_,
          by norm_num [weinbergAngle_GUT],
          by norm_num [weak_mixing_angle_pdg],
          by norm_num [weak_mixing_angle_pdg],
          weakMixingAngleTest_consistent⟩
  intro α1_inv α2_inv hsum
  unfold weinbergAngle_running
  field_simp [hsum]
  ring

assert_pure_kernel gut_s1010_weinberg_product_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry su5_minimal_falsified
end PhysProof
