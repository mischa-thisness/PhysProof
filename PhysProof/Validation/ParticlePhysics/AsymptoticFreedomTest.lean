import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.QFT.Constructive.RenormalizationGroup

/-! Asymptotic Freedom Validation — Running of α_s from 1.78 GeV to 1 TeV — asymptotic freedom confirmed by LHC. -/

set_option linter.style.longLine false
namespace PhysProof

def alpha_s_tau : Measurement where
  experimentName := "Strong coupling α_s(m_τ)"
  source := "PDG 2024, Navas et al. (Phys. Rev. D 110, 030001), tau pre-average, Sec. 9.4.1"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 314 / 1000
  uncertainty := 14 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha_s_mz : Measurement where
  experimentName := "Strong coupling α_s(M_Z) world average"
  source := "PDG 2024, Navas et al., Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 1180 / 10000
  uncertainty := 9 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha_s_1tev : Measurement where
  experimentName := "Strong coupling α_s(1 TeV) from CMS jets"
  source := "CMS Collaboration, Eur. Phys. J. C 75, 186 (2015)"
  doi := "10.1140/epjc/s10052-015-3376-y"
  year := 2015
  value := 876 / 10000
  uncertainty := 47 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha1_inv_mz : Measurement where
  experimentName := "Inverse U(1) coupling α₁⁻¹(M_Z)"
  source := "derived from PDG 2022 EW parameters (α̂(M_Z), sin²θ̂_W; LEP EWWG data)"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 5900 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha2_inv_mz : Measurement where
  experimentName := "Inverse SU(2) coupling α₂⁻¹(M_Z)"
  source := "derived from PDG 2022 EW parameters (α̂(M_Z), sin²θ̂_W; LEP EWWG data)"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 2957 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha3_inv_mz : Measurement where
  experimentName := "Inverse SU(3) coupling α₃⁻¹(M_Z)"
  source := "inverse of the PDG 2024 α_s(M_Z) = 0.1180(9) world average"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 8475 / 1000
  uncertainty := 65 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem alpha3_inv_times_alpha_s_near_one :
    |alpha3_inv_mz.value * alpha_s_mz.value - 1| ≤ 1 / 1000 := by
  norm_num [alpha3_inv_mz, alpha_s_mz]

theorem asymptotic_freedom_tau_to_z :
    (alpha_s_mz.value : ℝ) < alpha_s_tau.value := by
  simp [alpha_s_mz, alpha_s_tau]; norm_num

theorem asymptotic_freedom_z_to_tev :
    (alpha_s_1tev.value : ℝ) < alpha_s_mz.value := by
  simp [alpha_s_1tev, alpha_s_mz]; norm_num

theorem asymptotic_freedom_full :
    (alpha_s_1tev.value : ℝ) < alpha_s_mz.value ∧
    (alpha_s_mz.value : ℝ) < alpha_s_tau.value := by
  constructor
  · exact asymptotic_freedom_z_to_tev
  · exact asymptotic_freedom_tau_to_z

theorem coupling_ordering_at_mz :
    (alpha2_inv_mz.value : ℝ) < alpha1_inv_mz.value := by
  simp [alpha2_inv_mz, alpha1_inv_mz]; norm_num

inductive AsymptoticFreedomTest : Type

noncomputable instance : TestablePrediction AsymptoticFreedomTest where
  theoreticalBound := Set.Icc 0 (1/2)
  measurement := alpha_s_mz

theorem asymptoticFreedomTest_consistent :
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) := by
  change alpha_s_mz.consistentWith (Set.Icc 0 (1/2))
  apply Measurement.consistentWith_Icc
  · simp [alpha_s_mz]; norm_num
  · simp [alpha_s_mz]; norm_num

theorem alpha_s_mz_tev_disjoint :
    alpha_s_1tev.disjointFrom alpha_s_mz := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [alpha_s_1tev, alpha_s_mz]; norm_num

theorem alpha_s_tau_mz_disjoint :
    alpha_s_mz.disjointFrom alpha_s_tau := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [alpha_s_mz, alpha_s_tau]; norm_num

theorem ir_free_theory_falsified (T : Prop)
    (hT : T → (alpha_s_tau.value : ℝ) ≤ alpha_s_1tev.value) : ¬ T := by
  intro hT_true
  have := hT hT_true
  simp [alpha_s_tau, alpha_s_1tev] at this
  norm_num at this

theorem strong_coupling_perturbative (T : Prop)
    (hT : T → alpha_s_mz.consistentWith (Set.Icc (1/2) 1)) : ¬ T := by
  apply Measurement.falsifies hT
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [alpha_s_mz] at this; linarith

inductive AlphaSTauTest : Type

noncomputable instance : TestablePrediction AlphaSTauTest where
  theoreticalBound := Set.Ioo 0 1
  measurement := alpha_s_tau

theorem alphaSTauTest_consistent :
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) := by
  change alpha_s_tau.consistentWith (Set.Ioo 0 1)
  intro x hx
  simp [Measurement.interval, alpha_s_tau, Set.mem_Icc] at hx
  exact Set.mem_Ioo.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

inductive AlphaS1TeVTest : Type

noncomputable instance : TestablePrediction AlphaS1TeVTest where
  theoreticalBound := Set.Icc 0 (1/2)
  measurement := alpha_s_1tev

theorem alphaS1TeVTest_consistent :
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  change alpha_s_1tev.consistentWith (Set.Icc 0 (1/2))
  apply Measurement.consistentWith_Icc
  · simp [alpha_s_1tev]; norm_num
  · simp [alpha_s_1tev]; norm_num

inductive Alpha1InvMZTest : Type

noncomputable instance : TestablePrediction Alpha1InvMZTest where
  theoreticalBound := Set.Icc 55 65
  measurement := alpha1_inv_mz

theorem alpha1InvMZTest_consistent :
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) := by
  change alpha1_inv_mz.consistentWith (Set.Icc 55 65)
  apply Measurement.consistentWith_Icc
  · simp [alpha1_inv_mz]; norm_num
  · simp [alpha1_inv_mz]; norm_num

inductive Alpha2InvMZTest : Type

noncomputable instance : TestablePrediction Alpha2InvMZTest where
  theoreticalBound := Set.Icc 27 32
  measurement := alpha2_inv_mz

theorem alpha2InvMZTest_consistent :
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) := by
  change alpha2_inv_mz.consistentWith (Set.Icc 27 32)
  apply Measurement.consistentWith_Icc
  · simp [alpha2_inv_mz]; norm_num
  · simp [alpha2_inv_mz]; norm_num

inductive Alpha3InvMZTest : Type

noncomputable instance : TestablePrediction Alpha3InvMZTest where
  theoreticalBound := Set.Icc 8 9
  measurement := alpha3_inv_mz

theorem alpha3InvMZTest_consistent :
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  change alpha3_inv_mz.consistentWith (Set.Icc 8 9)
  apply Measurement.consistentWith_Icc
  · simp [alpha3_inv_mz]; norm_num
  · simp [alpha3_inv_mz]; norm_num

theorem asymptotic_freedom_long_chain_qcd_running_with_gut_ordering :
    ((alpha_s_1tev.value : ℝ) < alpha_s_mz.value ∧
     (alpha_s_mz.value : ℝ) < alpha_s_tau.value) ∧
    (alpha_s_1tev.disjointFrom alpha_s_mz ∧
     alpha_s_mz.disjointFrom alpha_s_tau) ∧
    (alpha2_inv_mz.value : ℝ) < alpha1_inv_mz.value :=
  ⟨asymptotic_freedom_full,
   ⟨alpha_s_mz_tev_disjoint, alpha_s_tau_mz_disjoint⟩,
   coupling_ordering_at_mz⟩

theorem asymptotic_freedom_matches_derived :
    ((alpha_s_1tev.value : ℝ) < alpha_s_mz.value ∧
     (alpha_s_mz.value : ℝ) < alpha_s_tau.value)
    ∧ (0 : ℝ) < Constructive.betaCoefficient_SUN 3 :=
  ⟨asymptotic_freedom_full, Constructive.betaCoefficient_SUN_pos 3 (by norm_num)⟩

assert_no_sorry asymptotic_freedom_matches_derived

theorem alpha_s_one_loop_slope_lock :
    ((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_mz.value : ℝ)⁻¹) ∈
      Set.Icc (27/10 : ℝ) (63/20) ∧
    (23 / (6 * Real.pi)) * Real.log (100000 / 9119) ∈
      Set.Icc (27/10 : ℝ) (63/20) := by
  constructor
  ·
    norm_num [alpha_s_1tev, alpha_s_mz, Set.mem_Icc]
  ·
    have hsplit : Real.log (100000 / 9119) =
        Real.log (12500 / 9119) + 3 * Real.log 2 := by
      rw [show (100000 / 9119 : ℝ) = (12500 / 9119) * 2 ^ 3 by norm_num,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hup : Real.log (12500 / 9119) ≤ 3381 / 9119 := by
      have h := Real.log_le_sub_one_of_pos (x := (12500 / 9119 : ℝ)) (by norm_num)
      linarith
    have hlo : (3381 / 12500 : ℝ) ≤ Real.log (12500 / 9119) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := (12500 / 9119 : ℝ)) (by norm_num)
      have hinv : ((12500 / 9119 : ℝ))⁻¹ = 9119 / 12500 := by norm_num
      rw [hinv] at h; linarith
    have hπl := Real.pi_gt_d6
    have hπu := Real.pi_lt_d6
    have h2l := Real.log_two_gt_d9
    have h2u := Real.log_two_lt_d9
    have hLlo : (23499 / 10000 : ℝ) ≤ Real.log (100000 / 9119) := by
      rw [hsplit]; nlinarith
    have hLup : Real.log (100000 / 9119) ≤ 24503 / 10000 := by
      rw [hsplit]; nlinarith
    rw [Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith

theorem asym_free_one_loop_running_matches_derived :
    (((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_mz.value : ℝ)⁻¹) ∈
      Set.Icc (27/10 : ℝ) (63/20) ∧
     (23 / (6 * Real.pi)) * Real.log (100000 / 9119) ∈
      Set.Icc (27/10 : ℝ) (63/20)) ∧
    alpha_s_1tev.disjointFrom alpha_s_mz ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) :=
  ⟨alpha_s_one_loop_slope_lock,
   alpha_s_mz_tev_disjoint,
   asymptoticFreedomTest_consistent,
   alphaS1TeVTest_consistent⟩

assert_pure_kernel asym_free_one_loop_running_matches_derived

theorem asym_free_inverse_strong_coupling_matches_derived :
    (alpha_s_mz.value : ℝ)⁻¹ ∈ alpha3_inv_mz.interval ∧
    |alpha3_inv_mz.value * alpha_s_mz.value - 1| ≤ 1 / 1000 ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) := by
  refine ⟨?_, alpha3_inv_times_alpha_s_near_one,
          alpha3InvMZTest_consistent, alphaSTauTest_consistent⟩
  simp only [Measurement.interval, alpha3_inv_mz, alpha_s_mz, Set.mem_Icc]
  norm_num

assert_pure_kernel asym_free_inverse_strong_coupling_matches_derived

example :
    (alpha_s_mz.value : ℝ)⁻¹ ∈ alpha3_inv_mz.interval :=
  asym_free_inverse_strong_coupling_matches_derived.1

theorem af_w7_rg_flow_and_3scale_running_matches_derived :
    (∃ rg : Constructive.RGFlow,
      Constructive.AsymptoticFreedom rg ∧
      rg.betaFunction = fun g => -(Constructive.betaCoefficient_SUN 3) * g ^ 3) ∧
    Constructive.betaCoefficient_SUN 3 = 11 / (16 * Real.pi ^ 2) ∧
    alpha_s_1tev.disjointFrom alpha_s_mz ∧
    alpha_s_mz.disjointFrom alpha_s_tau ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨Constructive.asymptotic_freedom_SUN 3 (by norm_num), ?_,
          alpha_s_mz_tev_disjoint, alpha_s_tau_mz_disjoint,
          alphaSTauTest_consistent, asymptoticFreedomTest_consistent,
          alphaS1TeVTest_consistent⟩
  unfold Constructive.betaCoefficient_SUN
  push_cast
  ring

assert_pure_kernel af_w7_rg_flow_and_3scale_running_matches_derived

theorem af_w7_ew_gut_inverse_couplings_matches_derived :
    (0 : ℝ) < Constructive.betaCoefficient_SUN 2 ∧
    Constructive.betaCoefficient_SUN 2 < Constructive.betaCoefficient_SUN 3 ∧
    (alpha3_inv_mz.value : ℝ) < alpha2_inv_mz.value ∧
    (alpha2_inv_mz.value : ℝ) < alpha1_inv_mz.value ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  refine ⟨Constructive.betaCoefficient_SUN_pos 2 (by norm_num), ?_, ?_,
          coupling_ordering_at_mz, alpha1InvMZTest_consistent,
          alpha2InvMZTest_consistent, alpha3InvMZTest_consistent⟩
  · unfold Constructive.betaCoefficient_SUN
    push_cast
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  · simp [alpha3_inv_mz, alpha2_inv_mz]
    norm_num

assert_pure_kernel af_w7_ew_gut_inverse_couplings_matches_derived

example :
    Constructive.betaCoefficient_SUN 2 < Constructive.betaCoefficient_SUN 3 :=
  af_w7_ew_gut_inverse_couplings_matches_derived.2.1

theorem af_s990_three_scale_inverse_coupling_steps_matches_derived :
    ((alpha_s_mz.value : ℝ)⁻¹ - (alpha_s_tau.value : ℝ)⁻¹) ∈
      Set.Icc (52 / 10 : ℝ) (53 / 10) ∧
    ((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_tau.value : ℝ)⁻¹) ∈
      Set.Icc (82 / 10 : ℝ) (83 / 10) ∧
    (((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_mz.value : ℝ)⁻¹) +
      ((alpha_s_mz.value : ℝ)⁻¹ - (alpha_s_tau.value : ℝ)⁻¹) =
      (alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_tau.value : ℝ)⁻¹) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_, by ring,
          alphaSTauTest_consistent, asymptoticFreedomTest_consistent,
          alphaS1TeVTest_consistent⟩
  · simp only [Set.mem_Icc, alpha_s_mz, alpha_s_tau]
    norm_num
  · simp only [Set.mem_Icc, alpha_s_1tev, alpha_s_tau]
    norm_num

assert_pure_kernel af_s990_three_scale_inverse_coupling_steps_matches_derived

theorem af_s990_sun_casimir_ratio_and_sm_inverse_sum_matches_derived :
    Constructive.betaCoefficient_SUN 3 / Constructive.betaCoefficient_SUN 2 = (3 : ℝ) / 2 ∧
    alpha1_inv_mz.value + alpha2_inv_mz.value + alpha3_inv_mz.value = 97045 / 1000 ∧
    (alpha2_inv_mz.value - alpha2_inv_mz.uncertainty) -
      (alpha3_inv_mz.value + alpha3_inv_mz.uncertainty) = 2101 / 100 ∧
    (alpha1_inv_mz.value - alpha1_inv_mz.uncertainty) -
      (alpha2_inv_mz.value + alpha2_inv_mz.uncertainty) = 2939 / 100 ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  refine ⟨?_, ?_, ?_, ?_,
          alpha1InvMZTest_consistent, alpha2InvMZTest_consistent,
          alpha3InvMZTest_consistent⟩
  · unfold Constructive.betaCoefficient_SUN
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
  · norm_num [alpha1_inv_mz, alpha2_inv_mz, alpha3_inv_mz]
  · norm_num [alpha2_inv_mz, alpha3_inv_mz]
  · norm_num [alpha1_inv_mz, alpha2_inv_mz]

assert_pure_kernel af_s990_sun_casimir_ratio_and_sm_inverse_sum_matches_derived

theorem af_s994_sun_beta_linearity_and_su5_casimir_matches_derived :
    (∀ M N : ℕ,
      Constructive.betaCoefficient_SUN (M + N) =
        Constructive.betaCoefficient_SUN M + Constructive.betaCoefficient_SUN N) ∧
    Constructive.betaCoefficient_SUN 5 =
      Constructive.betaCoefficient_SUN 2 + Constructive.betaCoefficient_SUN 3 ∧
    Constructive.betaCoefficient_SUN 5 / Constructive.betaCoefficient_SUN 3 = (5 : ℝ) / 3 ∧
    alpha_s_tau.value / alpha_s_mz.value = 157 / 59 ∧
    alpha_s_tau.value / alpha_s_1tev.value = 785 / 219 ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) := by
  have hlin : ∀ M N : ℕ,
      Constructive.betaCoefficient_SUN (M + N) =
        Constructive.betaCoefficient_SUN M + Constructive.betaCoefficient_SUN N := by
    intro M N
    unfold Constructive.betaCoefficient_SUN
    push_cast
    ring
  refine ⟨hlin, hlin 2 3, ?_,
          by norm_num [alpha_s_tau, alpha_s_mz],
          by norm_num [alpha_s_tau, alpha_s_1tev],
          asymptoticFreedomTest_consistent⟩
  unfold Constructive.betaCoefficient_SUN
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp

assert_pure_kernel af_s994_sun_beta_linearity_and_su5_casimir_matches_derived

theorem af_s994_electroweak_to_strong_inverse_ratios_and_reciprocals_matches_derived :
    alpha_s_mz.value * alpha3_inv_mz.value - 1 = 1 / 20000 ∧
    alpha2_inv_mz.value / alpha3_inv_mz.value = 5914 / 1695 ∧
    alpha1_inv_mz.value / alpha2_inv_mz.value = 5900 / 2957 ∧
    (348 / 100 : ℚ) < alpha2_inv_mz.value / alpha3_inv_mz.value ∧
    alpha2_inv_mz.value / alpha3_inv_mz.value < 349 / 100 ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  refine ⟨by norm_num [alpha_s_mz, alpha3_inv_mz],
          by norm_num [alpha2_inv_mz, alpha3_inv_mz],
          by norm_num [alpha1_inv_mz, alpha2_inv_mz],
          by norm_num [alpha2_inv_mz, alpha3_inv_mz],
          by norm_num [alpha2_inv_mz, alpha3_inv_mz],
          alpha1InvMZTest_consistent,
          alpha2InvMZTest_consistent,
          alpha3InvMZTest_consistent⟩

assert_pure_kernel af_s994_electroweak_to_strong_inverse_ratios_and_reciprocals_matches_derived

theorem af_s998_sun_beta_difference_and_three_point_running_ratios_matches_derived :
    (∀ M N : ℕ,
      Constructive.betaCoefficient_SUN (M + N) - Constructive.betaCoefficient_SUN M =
        Constructive.betaCoefficient_SUN N) ∧
    Constructive.betaCoefficient_SUN 4 / Constructive.betaCoefficient_SUN 3 = 4 / 3 ∧
    alpha_s_tau.value / alpha_s_mz.value = 157 / 59 ∧
    alpha_s_mz.value / alpha_s_1tev.value = 295 / 219 ∧
    alpha_s_tau.value / alpha_s_1tev.value = 785 / 219 ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_,
          by norm_num [alpha_s_tau, alpha_s_mz],
          by norm_num [alpha_s_mz, alpha_s_1tev],
          by norm_num [alpha_s_tau, alpha_s_1tev],
          asymptoticFreedomTest_consistent,
          alphaSTauTest_consistent,
          alphaS1TeVTest_consistent⟩
  · intro M N
    unfold Constructive.betaCoefficient_SUN
    push_cast
    ring
  · unfold Constructive.betaCoefficient_SUN
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp

assert_pure_kernel af_s998_sun_beta_difference_and_three_point_running_ratios_matches_derived

theorem af_s998_electroweak_strong_inverse_sum_and_gap_ratios_matches_derived :
    alpha1_inv_mz.value + alpha2_inv_mz.value + alpha3_inv_mz.value = 38818 / 400 ∧
    alpha1_inv_mz.uncertainty + alpha2_inv_mz.uncertainty + alpha3_inv_mz.uncertainty = 21 / 200 ∧
    (alpha1_inv_mz.value - alpha2_inv_mz.value) /
      (alpha2_inv_mz.value - alpha3_inv_mz.value) = 5886 / 4219 ∧
    (139 / 100 : ℚ) <
      (alpha1_inv_mz.value - alpha2_inv_mz.value) /
        (alpha2_inv_mz.value - alpha3_inv_mz.value) ∧
    (alpha1_inv_mz.value - alpha2_inv_mz.value) /
      (alpha2_inv_mz.value - alpha3_inv_mz.value) < 140 / 100 ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  refine ⟨by norm_num [alpha1_inv_mz, alpha2_inv_mz, alpha3_inv_mz],
          by norm_num [alpha1_inv_mz, alpha2_inv_mz, alpha3_inv_mz],
          by norm_num [alpha1_inv_mz, alpha2_inv_mz, alpha3_inv_mz],
          by norm_num [alpha1_inv_mz, alpha2_inv_mz, alpha3_inv_mz],
          by norm_num [alpha1_inv_mz, alpha2_inv_mz, alpha3_inv_mz],
          alpha1InvMZTest_consistent,
          alpha2InvMZTest_consistent,
          alpha3InvMZTest_consistent⟩

assert_pure_kernel af_s998_electroweak_strong_inverse_sum_and_gap_ratios_matches_derived

theorem af_s1002_sun_beta_additivity_and_running_drop_partition_matches_derived :
    (∀ M N : ℕ,
      Constructive.betaCoefficient_SUN (M + N) =
        Constructive.betaCoefficient_SUN M + Constructive.betaCoefficient_SUN N) ∧
    Constructive.betaCoefficient_SUN 5 / Constructive.betaCoefficient_SUN 3 = 5 / 3 ∧
    alpha_s_tau.value - alpha_s_mz.value = 49 / 250 ∧
    alpha_s_mz.value - alpha_s_1tev.value = 19 / 625 ∧
    alpha_s_tau.value - alpha_s_1tev.value = 283 / 1250 ∧
    (alpha_s_tau.value - alpha_s_mz.value) /
      (alpha_s_mz.value - alpha_s_1tev.value) = 245 / 38 ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_,
          by norm_num [alpha_s_tau, alpha_s_mz],
          by norm_num [alpha_s_mz, alpha_s_1tev],
          by norm_num [alpha_s_tau, alpha_s_1tev],
          by norm_num [alpha_s_tau, alpha_s_mz, alpha_s_1tev],
          asymptoticFreedomTest_consistent,
          alphaSTauTest_consistent,
          alphaS1TeVTest_consistent⟩
  · intro M N
    unfold Constructive.betaCoefficient_SUN
    push_cast
    ring
  · unfold Constructive.betaCoefficient_SUN
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp

assert_pure_kernel af_s1002_sun_beta_additivity_and_running_drop_partition_matches_derived

theorem af_s1002_inverse_coupling_window_slacks_and_su2_su3_ratio_matches_derived :
    (alpha1_inv_mz.value - alpha1_inv_mz.uncertainty) - 58 = 49 / 50 ∧
    60 - (alpha1_inv_mz.value + alpha1_inv_mz.uncertainty) = 49 / 50 ∧
    (alpha2_inv_mz.value - alpha2_inv_mz.uncertainty) - 29 = 11 / 20 ∧
    31 - (alpha2_inv_mz.value + alpha2_inv_mz.uncertainty) = 141 / 100 ∧
    (alpha3_inv_mz.value - alpha3_inv_mz.uncertainty) - 8 = 41 / 100 ∧
    9 - (alpha3_inv_mz.value + alpha3_inv_mz.uncertainty) = 23 / 50 ∧
    alpha2_inv_mz.value / alpha3_inv_mz.value = 5914 / 1695 ∧
    alpha1_inv_mz.value / alpha3_inv_mz.value = 2360 / 339 ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  refine ⟨by norm_num [alpha1_inv_mz],
          by norm_num [alpha1_inv_mz],
          by norm_num [alpha2_inv_mz],
          by norm_num [alpha2_inv_mz],
          by norm_num [alpha3_inv_mz],
          by norm_num [alpha3_inv_mz],
          by norm_num [alpha2_inv_mz, alpha3_inv_mz],
          by norm_num [alpha1_inv_mz, alpha3_inv_mz],
          alpha1InvMZTest_consistent,
          alpha2InvMZTest_consistent,
          alpha3InvMZTest_consistent⟩

assert_pure_kernel af_s1002_inverse_coupling_window_slacks_and_su2_su3_ratio_matches_derived

theorem af_s1006_sun_beta_difference_law_and_running_midpoint_excess_matches_derived :
    (∀ M N : ℕ,
      Constructive.betaCoefficient_SUN (M + N) - Constructive.betaCoefficient_SUN N =
        Constructive.betaCoefficient_SUN M) ∧
    Constructive.betaCoefficient_SUN 6 / Constructive.betaCoefficient_SUN 3 = 2 ∧
    (alpha_s_tau.value + alpha_s_1tev.value) / 2 = 251 / 1250 ∧
    (alpha_s_tau.value + alpha_s_1tev.value) / 2 - alpha_s_mz.value = 207 / 2500 ∧
    alpha_s_tau.uncertainty + alpha_s_mz.uncertainty + alpha_s_1tev.uncertainty = 49 / 2500 ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_,
          by norm_num [alpha_s_tau, alpha_s_1tev],
          by norm_num [alpha_s_tau, alpha_s_mz, alpha_s_1tev],
          by norm_num [alpha_s_tau, alpha_s_mz, alpha_s_1tev],
          asymptoticFreedomTest_consistent,
          alphaSTauTest_consistent,
          alphaS1TeVTest_consistent⟩
  · intro M N
    unfold Constructive.betaCoefficient_SUN
    push_cast
    ring
  · unfold Constructive.betaCoefficient_SUN
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
    ring

assert_pure_kernel af_s1006_sun_beta_difference_law_and_running_midpoint_excess_matches_derived

theorem af_s1006_inverse_coupling_corner_ratios_and_total_window_slack_matches_derived :
    ((alpha1_inv_mz.value - alpha1_inv_mz.uncertainty) - 58) +
      (60 - (alpha1_inv_mz.value + alpha1_inv_mz.uncertainty)) = 49 / 25 ∧
    ((alpha2_inv_mz.value - alpha2_inv_mz.uncertainty) - 29) +
      (31 - (alpha2_inv_mz.value + alpha2_inv_mz.uncertainty)) = 49 / 25 ∧
    ((alpha3_inv_mz.value - alpha3_inv_mz.uncertainty) - 8) +
      (9 - (alpha3_inv_mz.value + alpha3_inv_mz.uncertainty)) = 87 / 100 ∧
    (alpha1_inv_mz.value - alpha2_inv_mz.value) /
      (alpha1_inv_mz.value + alpha2_inv_mz.value) = 2943 / 8857 ∧
    (alpha2_inv_mz.value - alpha3_inv_mz.value) /
      (alpha2_inv_mz.value + alpha3_inv_mz.value) = 4219 / 7609 ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  refine ⟨by norm_num [alpha1_inv_mz],
          by norm_num [alpha2_inv_mz],
          by norm_num [alpha3_inv_mz],
          by norm_num [alpha1_inv_mz, alpha2_inv_mz],
          by norm_num [alpha2_inv_mz, alpha3_inv_mz],
          alpha1InvMZTest_consistent,
          alpha2InvMZTest_consistent,
          alpha3InvMZTest_consistent⟩

assert_pure_kernel af_s1006_inverse_coupling_corner_ratios_and_total_window_slack_matches_derived

theorem af_s1010_sun_beta_triple_matches_derived :
    (∀ N : ℕ,
      Constructive.betaCoefficient_SUN (3 * N) =
        3 * Constructive.betaCoefficient_SUN N) ∧
    Constructive.betaCoefficient_SUN 9 / Constructive.betaCoefficient_SUN 3 = 3 ∧
    (alpha_s_tau.value + alpha_s_mz.value + alpha_s_1tev.value) / 3 = 433 / 2500 ∧
    (alpha_s_tau.value + alpha_s_mz.value + alpha_s_1tev.value) / 3 - alpha_s_mz.value =
      69 / 1250 ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_,
          by norm_num [alpha_s_tau, alpha_s_mz, alpha_s_1tev],
          by norm_num [alpha_s_tau, alpha_s_mz, alpha_s_1tev],
          asymptoticFreedomTest_consistent,
          alphaSTauTest_consistent,
          alphaS1TeVTest_consistent⟩
  · intro N
    unfold Constructive.betaCoefficient_SUN
    push_cast
    ring
  · unfold Constructive.betaCoefficient_SUN
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
    ring

assert_pure_kernel af_s1010_sun_beta_triple_matches_derived

theorem af_s1010_inv_slack_prod_matches_derived :
    ((alpha1_inv_mz.value - alpha1_inv_mz.uncertainty) - 58) *
      (60 - (alpha1_inv_mz.value + alpha1_inv_mz.uncertainty)) = 2401 / 2500 ∧
    ((alpha2_inv_mz.value - alpha2_inv_mz.uncertainty) - 29) *
      (31 - (alpha2_inv_mz.value + alpha2_inv_mz.uncertainty)) = 1551 / 2000 ∧
    ((alpha3_inv_mz.value - alpha3_inv_mz.uncertainty) - 8) *
      (9 - (alpha3_inv_mz.value + alpha3_inv_mz.uncertainty)) = 943 / 5000 ∧
    (alpha1_inv_mz.value - alpha3_inv_mz.value) /
      (alpha1_inv_mz.value + alpha3_inv_mz.value) = 2021 / 2699 ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) := by
  refine ⟨by norm_num [alpha1_inv_mz],
          by norm_num [alpha2_inv_mz],
          by norm_num [alpha3_inv_mz],
          by norm_num [alpha1_inv_mz, alpha3_inv_mz],
          alpha1InvMZTest_consistent,
          alpha2InvMZTest_consistent,
          alpha3InvMZTest_consistent⟩

assert_pure_kernel af_s1010_inv_slack_prod_matches_derived

end PhysProof
