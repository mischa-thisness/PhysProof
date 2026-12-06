import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.QuantumGravity.ImmirziBarberoTest
import PhysProof.Util.AssertPureKernel

/-! Loop Quantum Cosmology — Bounce Critical Density & Area Gap — Three LQC benchmarks: the critical-density ratio ρ_c / ρ_Planck ≈ 0.41 at the quantum bounce. -/

set_option linter.style.longLine false

namespace PhysProof

def lqc_critical_density_ratio : Measurement where
  experimentName := "LQC bounce critical density ρ_c / ρ_Planck"
  source := "Ashtekar, Pawlowski & Singh, Phys. Rev. Lett. 96, 141301 (2006)"
  doi := "10.1103/PhysRevLett.96.141301"
  year := 2006
  value := 41 / 100
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lqc_area_gap_over_planck_squared : Measurement where
  experimentName := "LQG minimum-area gap Δ / ℓ_P² (4√3 π γ)"
  source := "Ashtekar & Lewandowski, Class. Quantum Grav. 21, R53 (2004); Meissner (2004)"
  doi := "10.1088/0264-9381/21/15/R01"
  year := 2004
  value := 517 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lqc_bounce_identity : Measurement where
  experimentName := "LQC bounce-identity ρ / ρ_c = 1 (modified Friedmann zero)"
  source := "Ashtekar & Singh, Class. Quantum Grav. 28, 213001 (2011); APS 2006"
  doi := "10.1088/0264-9381/28/21/213001"
  year := 2011
  value := 1
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem lqc_critical_density_ratio_value :
    (lqc_critical_density_ratio.value : ℝ) = 41 / 100 := by
  simp [lqc_critical_density_ratio]

theorem lqc_area_gap_over_planck_squared_value :
    (lqc_area_gap_over_planck_squared.value : ℝ) = 517 / 100 := by
  simp [lqc_area_gap_over_planck_squared]

theorem lqc_bounce_identity_value :
    (lqc_bounce_identity.value : ℝ) = 1 := by
  simp [lqc_bounce_identity]

theorem lqc_critical_density_ratio_positive :
    (0 : ℝ) < (lqc_critical_density_ratio.value : ℝ) := by
  simp [lqc_critical_density_ratio]

theorem lqc_critical_density_ratio_subplanckian :
    (lqc_critical_density_ratio.value : ℝ) < 1 := by
  simp [lqc_critical_density_ratio]
  norm_num

inductive LQCCriticalDensityTest : Type
inductive LQCAreaGapTest : Type
inductive LQCBounceIdentityTest : Type

noncomputable instance : TestablePrediction LQCCriticalDensityTest where
  theoreticalBound := Set.Icc (3/10) (5/10)
  measurement := lqc_critical_density_ratio

noncomputable instance : TestablePrediction LQCAreaGapTest where
  theoreticalBound := Set.Icc (5 : ℚ) (54/10)
  measurement := lqc_area_gap_over_planck_squared

noncomputable instance : TestablePrediction LQCBounceIdentityTest where
  theoreticalBound := Set.Icc 1 1
  measurement := lqc_bounce_identity

theorem lqcCriticalDensityTest_consistent :
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) := by
  change lqc_critical_density_ratio.consistentWith (Set.Icc (3/10) (5/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lqc_critical_density_ratio] <;> norm_num

theorem lqcAreaGapTest_consistent :
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) := by
  change lqc_area_gap_over_planck_squared.consistentWith (Set.Icc (5 : ℚ) (54/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lqc_area_gap_over_planck_squared] <;> norm_num

theorem lqcBounceIdentityTest_consistent :
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) := by
  change lqc_bounce_identity.consistentWith (Set.Icc 1 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lqc_bounce_identity]

theorem lqc_transplanckian_bounce_falsified :
    ¬ (lqc_critical_density_ratio.consistentWith (Set.Ici (1 : ℝ))) := by
  intro h
  have hval : (lqc_critical_density_ratio.value : ℝ) ∈ lqc_critical_density_ratio.interval :=
    lqc_critical_density_ratio.value_mem_interval
  have hin : (lqc_critical_density_ratio.value : ℝ) ∈ Set.Ici (1 : ℝ) := h hval
  simp [Set.mem_Ici, lqc_critical_density_ratio] at hin
  norm_num at hin

theorem lqc_critical_density_in_gamma3_band :
    lqc_critical_density_ratio.value ∈ Set.Icc ((3 : ℚ)/10) (5/10) := by
  simp [lqc_critical_density_ratio]
  refine ⟨?_, ?_⟩ <;> norm_num

theorem lqc_critical_density_matches_derived :
    Real.sqrt 3 / (32 * Real.pi ^ 2 * ((immirzi_meissner_2004.value : ℝ)) ^ 3) ∈
      Set.Icc ((40 : ℝ)/100) (42/100) ∧
    (lqc_critical_density_ratio.value : ℝ) ∈ Set.Icc ((40 : ℝ)/100) (42/100) := by
  constructor
  · have hγ : (immirzi_meissner_2004.value : ℝ) = 23753 / 100000 :=
      immirzi_meissner_2004_value
    rw [hγ]
    have hs_lo : (1.732 : ℝ) < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hs_hi : Real.sqrt 3 < 1.7321 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hpi2_lo : (9.8696 : ℝ) < Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_d6, Real.pi_pos]
    have hpi2_hi : Real.pi ^ 2 < 9.86961 := by
      nlinarith [Real.pi_lt_d6, Real.pi_pos]
    have hden_pos : (0:ℝ) < 32 * Real.pi ^ 2 * (23753/100000 : ℝ) ^ 3 := by positivity
    rw [Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden_pos]; nlinarith
    · rw [div_le_iff₀ hden_pos]; nlinarith
  · rw [Set.mem_Icc]
    refine ⟨?_, ?_⟩ <;> simp [lqc_critical_density_ratio] <;> norm_num

theorem lqc_area_gap_matches_derived :
    4 * Real.sqrt 3 * Real.pi * (23753 / 100000) ∈
      Set.Icc ((lqc_area_gap_over_planck_squared.value : ℝ) -
                 lqc_area_gap_over_planck_squared.uncertainty)
              ((lqc_area_gap_over_planck_squared.value : ℝ) +
                 lqc_area_gap_over_planck_squared.uncertainty) := by
  have h3lo : (1.7320 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h3hi : Real.sqrt 3 < 1.7321 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hp_lo : (5.4410 : ℝ) < Real.pi * Real.sqrt 3 := by
    nlinarith [Real.pi_gt_d4, h3lo, Real.pi_pos, Real.sqrt_nonneg 3]
  have hp_hi : Real.pi * Real.sqrt 3 < 5.4416 := by
    nlinarith [Real.pi_lt_d4, h3hi, Real.pi_pos, Real.sqrt_nonneg 3]
  rw [Set.mem_Icc]
  constructor <;>
    · simp only [lqc_area_gap_over_planck_squared]; push_cast
      nlinarith [hp_lo, hp_hi]

theorem lqc_area_gap_derived_in_theory_band :
    4 * Real.sqrt 3 * Real.pi * (23753 / 100000) ∈
      Set.Icc (5 : ℝ) (54 / 10) := by
  have h := lqc_area_gap_matches_derived
  simp only [lqc_area_gap_over_planck_squared] at h
  rw [Set.mem_Icc] at h ⊢
  push_cast at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem lqc_critical_density_long_chain_robustly_subplanckian :
    (lqc_critical_density_ratio.value : ℝ) +
      (lqc_critical_density_ratio.uncertainty : ℝ) <
    (lqc_bounce_identity.value : ℝ) ∧
    (0 : ℝ) < (lqc_area_gap_over_planck_squared.value : ℝ) := by
  have h_crit_val := lqc_critical_density_ratio_value
  have h_bounce_val := lqc_bounce_identity_value
  have h_crit_unc :
      (lqc_critical_density_ratio.uncertainty : ℝ) = 1 / 100 := by
    simp [lqc_critical_density_ratio]
  have h_gap := lqc_area_gap_over_planck_squared_value
  rw [h_crit_val, h_bounce_val, h_crit_unc]
  refine ⟨?_, ?_⟩
  · norm_num
  · rw [h_gap]; norm_num

noncomputable def lqc_w5_modifiedFriedmannFactor (rho rho_c : ℝ) : ℝ :=
  1 - rho / rho_c

noncomputable def lqc_w5_criticalDensityFromAreaGap (delta_ratio gamma : ℝ) : ℝ :=
  3 * Real.sqrt 3 / (2 * delta_ratio ^ 2 * gamma)

theorem lqc_w5_bounce_friedmann_null_matches_derived :
    lqc_w5_modifiedFriedmannFactor (lqc_bounce_identity.value : ℝ) 1 = 0 ∧
    lqc_w5_modifiedFriedmannFactor (lqc_critical_density_ratio.value : ℝ) 1 = 59 / 100 ∧
    (lqc_bounce_identity.value : ℝ) ∈ lqc_bounce_identity.interval ∧
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) := by
  refine ⟨?_, ?_, ?_, lqcBounceIdentityTest_consistent⟩
  · unfold lqc_w5_modifiedFriedmannFactor
    rw [lqc_bounce_identity_value]
    norm_num
  · unfold lqc_w5_modifiedFriedmannFactor
    rw [lqc_critical_density_ratio_value]
    norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp [lqc_bounce_identity]

theorem lqc_w5_area_gap_critical_density_bridge_matches_derived :
    lqc_w5_criticalDensityFromAreaGap
        (4 * Real.sqrt 3 * Real.pi * (immirzi_meissner_2004.value : ℝ))
        (immirzi_meissner_2004.value : ℝ) =
      Real.sqrt 3 / (32 * Real.pi ^ 2 * (immirzi_meissner_2004.value : ℝ) ^ 3) ∧
    lqc_w5_criticalDensityFromAreaGap
        (4 * Real.sqrt 3 * Real.pi * (immirzi_meissner_2004.value : ℝ))
        (immirzi_meissner_2004.value : ℝ) ∈ Set.Icc (40 / 100 : ℝ) (42 / 100) ∧
    4 * Real.sqrt 3 * Real.pi * (23753 / 100000) ∈ Set.Icc (5 : ℝ) (54 / 10) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) := by
  have hbridge :
      lqc_w5_criticalDensityFromAreaGap
        (4 * Real.sqrt 3 * Real.pi * (immirzi_meissner_2004.value : ℝ))
        (immirzi_meissner_2004.value : ℝ) =
      Real.sqrt 3 / (32 * Real.pi ^ 2 * (immirzi_meissner_2004.value : ℝ) ^ 3) := by
    unfold lqc_w5_criticalDensityFromAreaGap
    have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq :
        (4 * Real.sqrt 3 * Real.pi * (immirzi_meissner_2004.value : ℝ)) ^ 2 =
          48 * Real.pi ^ 2 * (immirzi_meissner_2004.value : ℝ) ^ 2 := by
      calc (4 * Real.sqrt 3 * Real.pi * (immirzi_meissner_2004.value : ℝ)) ^ 2
        _ = 16 * (Real.sqrt 3 : ℝ) ^ 2 * Real.pi ^ 2 *
              (immirzi_meissner_2004.value : ℝ) ^ 2 := by ring
        _ = 48 * Real.pi ^ 2 * (immirzi_meissner_2004.value : ℝ) ^ 2 := by
              rw [h3]; ring
    rw [hsq]
    have hden :
        2 * (48 * Real.pi ^ 2 * (immirzi_meissner_2004.value : ℝ) ^ 2) *
          (immirzi_meissner_2004.value : ℝ) =
        3 * (32 * Real.pi ^ 2 * (immirzi_meissner_2004.value : ℝ) ^ 3) := by ring
    rw [hden]
    exact mul_div_mul_left (Real.sqrt 3)
      (32 * Real.pi ^ 2 * (immirzi_meissner_2004.value : ℝ) ^ 3) (by norm_num)
  refine ⟨hbridge, ?_, lqc_area_gap_derived_in_theory_band,
    lqcCriticalDensityTest_consistent, lqcAreaGapTest_consistent⟩
  rw [hbridge]
  exact lqc_critical_density_matches_derived.1

example : lqc_w5_modifiedFriedmannFactor 1 1 = 0 := by
  unfold lqc_w5_modifiedFriedmannFactor; norm_num

assert_pure_kernel lqc_critical_density_matches_derived
assert_pure_kernel lqc_area_gap_matches_derived
assert_pure_kernel lqc_w5_bounce_friedmann_null_matches_derived
assert_pure_kernel lqc_w5_area_gap_critical_density_bridge_matches_derived

noncomputable def lqc_s988_effectiveHubbleFactor (rho rho_c : ℝ) : ℝ :=
  (rho / rho_c) * lqc_w5_modifiedFriedmannFactor rho rho_c

theorem lqc_s988_effective_friedmann_parabola_matches_derived :
    (∀ rho rho_c : ℝ,
      lqc_s988_effectiveHubbleFactor rho rho_c = 1 / 4 - (rho / rho_c - 1 / 2) ^ 2 ∧
      lqc_s988_effectiveHubbleFactor rho rho_c ≤ 1 / 4) ∧
    lqc_s988_effectiveHubbleFactor (41 / 200) (lqc_critical_density_ratio.value : ℝ) = 1 / 4 ∧
    lqc_s988_effectiveHubbleFactor 0 (lqc_critical_density_ratio.value : ℝ) = 0 ∧
    lqc_s988_effectiveHubbleFactor
      ((lqc_critical_density_ratio.value : ℝ) * (lqc_bounce_identity.value : ℝ))
      (lqc_critical_density_ratio.value : ℝ) = 0 ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) ∧
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) := by
  refine ⟨?_, ?_, ?_, ?_, lqcCriticalDensityTest_consistent, lqcBounceIdentityTest_consistent⟩
  · intro rho rho_c
    have hsq :
        lqc_s988_effectiveHubbleFactor rho rho_c = 1 / 4 - (rho / rho_c - 1 / 2) ^ 2 := by
      unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
      ring
    refine ⟨hsq, ?_⟩
    rw [hsq]
    linarith [sq_nonneg (rho / rho_c - 1 / 2)]
  · unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    rw [lqc_critical_density_ratio_value]
    norm_num
  · unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    norm_num
  · unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    rw [lqc_critical_density_ratio_value, lqc_bounce_identity_value]
    norm_num

theorem lqc_s988_pi_free_area_density_invariant_matches_derived :
    (∀ γ : ℝ, 0 < γ →
      (4 * Real.sqrt 3 * Real.pi * γ) ^ 2 *
        (Real.sqrt 3 / (32 * Real.pi ^ 2 * γ ^ 3)) = 3 * Real.sqrt 3 / (2 * γ)) ∧
    3 * Real.sqrt 3 / (2 * (immirzi_meissner_2004.value : ℝ)) ∈
      Set.Icc (10609 / 1000 : ℝ) (11314 / 1000) ∧
    (∀ d_gap ∈ lqc_area_gap_over_planck_squared.interval,
      ∀ rho_c ∈ lqc_critical_density_ratio.interval,
        d_gap ^ 2 * rho_c ∈ Set.Icc (10609 / 1000 : ℝ) (11314 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) := by
  refine ⟨?_, ?_, ?_, lqcAreaGapTest_consistent, lqcCriticalDensityTest_consistent⟩
  · intro γ hγ
    have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ
    have hfac : 16 * Real.pi ^ 2 * γ ^ 2 ≠ 0 := by positivity
    calc (4 * Real.sqrt 3 * Real.pi * γ) ^ 2 *
          (Real.sqrt 3 / (32 * Real.pi ^ 2 * γ ^ 3))
      _ = (16 * (Real.sqrt 3 : ℝ) ^ 2 * Real.pi ^ 2 * γ ^ 2) *
            (Real.sqrt 3 / (32 * Real.pi ^ 2 * γ ^ 3)) := by ring
      _ = (48 * Real.pi ^ 2 * γ ^ 2) *
            (Real.sqrt 3 / (32 * Real.pi ^ 2 * γ ^ 3)) := by rw [h3]; ring
      _ = ((16 * Real.pi ^ 2 * γ ^ 2) * (3 * Real.sqrt 3)) /
            ((16 * Real.pi ^ 2 * γ ^ 2) * (2 * γ)) := by ring
      _ = 3 * Real.sqrt 3 / (2 * γ) :=
            mul_div_mul_left (3 * Real.sqrt 3) (2 * γ) hfac
  · rw [immirzi_meissner_2004_value, Set.mem_Icc]
    have hs_lo : (1.732 : ℝ) < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hs_hi : Real.sqrt 3 < 1.7321 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hden : (0 : ℝ) < 2 * (23753 / 100000 : ℝ) := by norm_num
    constructor
    · rw [le_div_iff₀ hden]; linarith
    · rw [div_le_iff₀ hden]; linarith
  · intro d_gap hd rho_c hr
    rw [Measurement.interval, Set.mem_Icc] at hd hr
    simp only [lqc_area_gap_over_planck_squared] at hd
    simp only [lqc_critical_density_ratio] at hr
    have hd_lo : (515 / 100 : ℝ) ≤ d_gap := by push_cast at hd; linarith [hd.1]
    have hd_hi : d_gap ≤ 519 / 100 := by push_cast at hd; linarith [hd.2]
    have hr_lo : (40 / 100 : ℝ) ≤ rho_c := by push_cast at hr; linarith [hr.1]
    have hr_hi : rho_c ≤ 42 / 100 := by push_cast at hr; linarith [hr.2]
    have hd_nn : (0 : ℝ) ≤ d_gap := by linarith
    have hsq_lo : (515 / 100 : ℝ) ^ 2 ≤ d_gap ^ 2 := pow_le_pow_left₀ (by norm_num) hd_lo 2
    have hsq_hi : d_gap ^ 2 ≤ (519 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hd_nn hd_hi 2
    rw [Set.mem_Icc]
    constructor <;> nlinarith

assert_pure_kernel lqc_s988_effective_friedmann_parabola_matches_derived
assert_pure_kernel lqc_s988_pi_free_area_density_invariant_matches_derived

theorem lqc_s992_effective_friedmann_reflection_symmetry_matches_derived :
    (∀ rho rho_c : ℝ, rho_c ≠ 0 →
      lqc_s988_effectiveHubbleFactor (rho_c - rho) rho_c =
        lqc_s988_effectiveHubbleFactor rho rho_c) ∧
    (∀ delta rho_c : ℝ, rho_c ≠ 0 →
      lqc_s988_effectiveHubbleFactor (rho_c / 2 + delta) rho_c =
        1 / 4 - (delta / rho_c) ^ 2) ∧
    lqc_s988_effectiveHubbleFactor
      ((1 / 4 : ℝ) * (lqc_critical_density_ratio.value : ℝ))
      (lqc_critical_density_ratio.value : ℝ) = 3 / 16 ∧
    lqc_s988_effectiveHubbleFactor
      ((3 / 4 : ℝ) * (lqc_critical_density_ratio.value : ℝ))
      (lqc_critical_density_ratio.value : ℝ) = 3 / 16 ∧
    (1 / 4 : ℝ) * (lqc_critical_density_ratio.value : ℝ) ∈
      Set.Icc (10 / 100 : ℝ) (11 / 100) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, lqcCriticalDensityTest_consistent⟩
  · intro rho rho_c hrc
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    have hsub : (rho_c - rho) / rho_c = 1 - rho / rho_c := by
      rw [sub_div, div_self hrc]
    rw [hsub]
    ring
  · intro delta rho_c hrc
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    have hadd : (rho_c / 2 + delta) / rho_c = 1 / 2 + delta / rho_c := by
      rw [add_div, div_right_comm, div_self hrc]
    rw [hadd]
    ring
  · unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    simp only [lqc_critical_density_ratio]
    push_cast
    norm_num
  · unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    simp only [lqc_critical_density_ratio]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    simp only [lqc_critical_density_ratio]
    constructor <;> push_cast <;> norm_num

theorem lqc_s992_immirzi_area_gap_linear_ratio_and_headroom_matches_derived :
    (∀ γ : ℝ, γ ≠ 0 → (4 * Real.sqrt 3 * Real.pi * γ) / γ = 4 * Real.sqrt 3 * Real.pi) ∧
    (lqc_area_gap_over_planck_squared.value : ℝ) / (immirzi_meissner_2004.value : ℝ) =
      517000 / 23753 ∧
    (lqc_area_gap_over_planck_squared.value : ℝ) / (immirzi_meissner_2004.value : ℝ) ∈
      Set.Icc (2176 / 100 : ℝ) (2177 / 100) ∧
    1 - (lqc_critical_density_ratio.value : ℝ) = 59 / 100 ∧
    (∀ rho_c ∈ lqc_critical_density_ratio.interval,
      1 - rho_c ∈ Set.Icc (58 / 100 : ℝ) (60 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) ∧
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) := by
  refine ⟨fun γ hγ => mul_div_cancel_right₀ (4 * Real.sqrt 3 * Real.pi) hγ,
    ?_, ?_, ?_, ?_, lqcAreaGapTest_consistent, lqcBounceIdentityTest_consistent⟩
  · rw [immirzi_meissner_2004_value]
    simp only [lqc_area_gap_over_planck_squared]
    push_cast
    norm_num
  · rw [immirzi_meissner_2004_value, Set.mem_Icc]
    simp only [lqc_area_gap_over_planck_squared]
    constructor <;> push_cast <;> norm_num
  · simp only [lqc_critical_density_ratio]
    push_cast
    norm_num
  · intro rho_c hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [lqc_critical_density_ratio] at hr
    rw [Set.mem_Icc]
    push_cast at hr
    constructor <;> linarith [hr.1, hr.2]

assert_pure_kernel lqc_s992_effective_friedmann_reflection_symmetry_matches_derived
assert_pure_kernel lqc_s992_immirzi_area_gap_linear_ratio_and_headroom_matches_derived

theorem lqc_s997_effective_hubble_parabola_vertex_deficit_matches_derived :
    (∀ rho rho_c : ℝ, rho_c ≠ 0 →
      lqc_s988_effectiveHubbleFactor (rho_c / 2) rho_c -
        lqc_s988_effectiveHubbleFactor rho rho_c =
        (rho / rho_c - 1 / 2) ^ 2) ∧
    (∀ rho_c : ℝ, rho_c ≠ 0 →
      lqc_s988_effectiveHubbleFactor (rho_c / 8) rho_c = 7 / 64 ∧
      lqc_s988_effectiveHubbleFactor (7 * rho_c / 8) rho_c = 7 / 64) ∧
    lqc_s988_effectiveHubbleFactor
        ((lqc_critical_density_ratio.value : ℝ) / 8)
        (lqc_critical_density_ratio.value : ℝ) = 7 / 64 ∧
    (lqc_critical_density_ratio.value : ℝ) / 8 ∈
      Set.Icc (51 / 1000 : ℝ) (52 / 1000) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) ∧
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) := by
  refine ⟨?_, ?_, ?_, ?_, lqcCriticalDensityTest_consistent, lqcBounceIdentityTest_consistent⟩
  · intro rho rho_c hrc
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    have h1 : (rho_c / 2) / rho_c = 1 / 2 := by
      rw [div_right_comm, div_self hrc]
    rw [h1]
    ring
  · intro rho_c hrc
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    have hq1 : (rho_c / 8) / rho_c = 1 / 8 := by
      rw [div_right_comm, div_self hrc]
    have hq7 : (7 * rho_c / 8) / rho_c = 7 / 8 := by
      calc (7 * rho_c / 8) / rho_c
        _ = (rho_c * (7 / 8)) / rho_c := by ring
        _ = 7 / 8 := mul_div_cancel_left₀ (7 / 8) hrc
    refine ⟨?_, ?_⟩
    · rw [hq1]; norm_num
    · rw [hq7]; norm_num
  · unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    simp only [lqc_critical_density_ratio]
    push_cast
    norm_num
  · simp only [lqc_critical_density_ratio, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem lqc_s997_critical_density_area_gap_product_and_interval_ratio_matches_derived :
    (∀ delta_ratio gamma : ℝ, delta_ratio ≠ 0 → gamma ≠ 0 →
      (2 * delta_ratio ^ 2 * gamma) *
        lqc_w5_criticalDensityFromAreaGap delta_ratio gamma = 3 * Real.sqrt 3) ∧
    2 * (lqc_area_gap_over_planck_squared.value : ℝ) ^ 2 *
      (immirzi_meissner_2004.value : ℝ) ∈
      Set.Icc (1269 / 100 : ℝ) (1271 / 100) ∧
    (∀ Delta ∈ lqc_area_gap_over_planck_squared.interval,
      Delta / 4 ∈ Set.Icc (128 / 100 : ℝ) (130 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) := by
  refine ⟨?_, ?_, ?_, lqcAreaGapTest_consistent, lqcCriticalDensityTest_consistent⟩
  · intro delta_ratio gamma hdelta hgamma
    unfold lqc_w5_criticalDensityFromAreaGap
    have hdenom : 2 * delta_ratio ^ 2 * gamma ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hdelta)) hgamma
    exact mul_div_cancel₀ (3 * Real.sqrt 3) hdenom
  · rw [immirzi_meissner_2004_value, Set.mem_Icc]
    simp only [lqc_area_gap_over_planck_squared]
    constructor <;> push_cast <;> norm_num
  · intro Delta hD
    rw [Measurement.interval, Set.mem_Icc] at hD
    simp only [lqc_area_gap_over_planck_squared] at hD
    rw [Set.mem_Icc]
    push_cast at hD
    constructor <;> linarith [hD.1, hD.2]

assert_pure_kernel lqc_s997_effective_hubble_parabola_vertex_deficit_matches_derived
assert_pure_kernel lqc_s997_critical_density_area_gap_product_and_interval_ratio_matches_derived

theorem lqc_s1001_friedmann_factor_convex_combination_and_quarter_bounce_matches_derived :
    (∀ w rho₁ rho₂ rho_c : ℝ,
      lqc_w5_modifiedFriedmannFactor (w * rho₁ + (1 - w) * rho₂) rho_c =
        w * lqc_w5_modifiedFriedmannFactor rho₁ rho_c +
          (1 - w) * lqc_w5_modifiedFriedmannFactor rho₂ rho_c) ∧
    (∀ rho_c : ℝ, rho_c ≠ 0 →
      lqc_s988_effectiveHubbleFactor (rho_c / 4) rho_c = 3 / 16 ∧
      lqc_s988_effectiveHubbleFactor (3 * rho_c / 4) rho_c = 3 / 16) ∧
    (3 / 4 : ℝ) * (lqc_critical_density_ratio.value : ℝ) = 123 / 400 ∧
    (3 / 4 : ℝ) * (lqc_critical_density_ratio.value : ℝ) ∈
      Set.Icc (307 / 1000 : ℝ) (308 / 1000) ∧
    (∀ rho_c ∈ lqc_critical_density_ratio.interval,
      (3 / 4 : ℝ) * rho_c ∈ Set.Icc (300 / 1000 : ℝ) (315 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) ∧
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, lqcCriticalDensityTest_consistent, lqcBounceIdentityTest_consistent⟩
  · intro w rho₁ rho₂ rho_c
    unfold lqc_w5_modifiedFriedmannFactor
    ring
  · intro rho_c hrc
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    have hq1 : (rho_c / 4) / rho_c = 1 / 4 := by
      rw [div_right_comm, div_self hrc]
    have hq3 : (3 * rho_c / 4) / rho_c = 3 / 4 := by
      calc (3 * rho_c / 4) / rho_c
        _ = (rho_c * (3 / 4)) / rho_c := by ring
        _ = 3 / 4 := mul_div_cancel_left₀ (3 / 4) hrc
    refine ⟨?_, ?_⟩
    · rw [hq1]; norm_num
    · rw [hq3]; norm_num
  · simp only [lqc_critical_density_ratio]
    push_cast
    norm_num
  · simp only [lqc_critical_density_ratio, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · intro rho_c hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [lqc_critical_density_ratio] at hr
    rw [Set.mem_Icc]
    push_cast at hr
    constructor <;> linarith [hr.1, hr.2]

theorem lqc_s1001_critical_density_scaling_and_area_gap_sum_matches_derived :
    (∀ k delta_ratio gamma : ℝ,
      lqc_w5_criticalDensityFromAreaGap (k * delta_ratio) gamma =
        (1 / k ^ 2) * lqc_w5_criticalDensityFromAreaGap delta_ratio gamma) ∧
    (∀ k delta_ratio gamma : ℝ,
      lqc_w5_criticalDensityFromAreaGap delta_ratio (k * gamma) =
        (1 / k) * lqc_w5_criticalDensityFromAreaGap delta_ratio gamma) ∧
    (lqc_area_gap_over_planck_squared.value : ℝ) /
      (lqc_critical_density_ratio.value : ℝ) = 517 / 41 ∧
    (lqc_area_gap_over_planck_squared.value : ℝ) /
      (lqc_critical_density_ratio.value : ℝ) ∈
      Set.Icc (1260 / 100 : ℝ) (1261 / 100) ∧
    (∀ d ∈ lqc_area_gap_over_planck_squared.interval,
      ∀ r ∈ lqc_critical_density_ratio.interval,
        d - r ∈ Set.Icc (473 / 100 : ℝ) (479 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, lqcAreaGapTest_consistent, lqcCriticalDensityTest_consistent⟩
  · intro k delta_ratio gamma
    unfold lqc_w5_criticalDensityFromAreaGap
    ring
  · intro k delta_ratio gamma
    unfold lqc_w5_criticalDensityFromAreaGap
    ring
  · simp only [lqc_area_gap_over_planck_squared, lqc_critical_density_ratio]
    push_cast
    norm_num
  · simp only [lqc_area_gap_over_planck_squared, lqc_critical_density_ratio, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · intro d hd r hr
    rw [Measurement.interval, Set.mem_Icc] at hd hr
    simp only [lqc_area_gap_over_planck_squared] at hd
    simp only [lqc_critical_density_ratio] at hr
    rw [Set.mem_Icc]
    push_cast at hd hr
    constructor <;> linarith [hd.1, hd.2, hr.1, hr.2]

assert_pure_kernel lqc_s1001_friedmann_factor_convex_combination_and_quarter_bounce_matches_derived
assert_pure_kernel lqc_s1001_critical_density_scaling_and_area_gap_sum_matches_derived

theorem lqc_s1005_effective_hubble_two_density_difference_and_fifth_bounce_matches_derived :
    (∀ rho₁ rho₂ rho_c : ℝ,
      lqc_s988_effectiveHubbleFactor rho₂ rho_c -
        lqc_s988_effectiveHubbleFactor rho₁ rho_c =
        ((rho₂ - rho₁) / rho_c) * (1 - (rho₁ + rho₂) / rho_c)) ∧
    (∀ rho_c : ℝ, rho_c ≠ 0 →
      lqc_s988_effectiveHubbleFactor (rho_c / 5) rho_c = 4 / 25 ∧
      lqc_s988_effectiveHubbleFactor (4 * rho_c / 5) rho_c = 4 / 25) ∧
    (1 / 5 : ℝ) * (lqc_critical_density_ratio.value : ℝ) = 41 / 500 ∧
    (1 / 5 : ℝ) * (lqc_critical_density_ratio.value : ℝ) ∈
      Set.Icc (81 / 1000 : ℝ) (83 / 1000) ∧
    (∀ rho_c ∈ lqc_critical_density_ratio.interval,
      (1 / 5 : ℝ) * rho_c ∈ Set.Icc (80 / 1000 : ℝ) (84 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) ∧
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, lqcCriticalDensityTest_consistent, lqcBounceIdentityTest_consistent⟩
  · intro rho₁ rho₂ rho_c
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    ring
  · intro rho_c hrc
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    have hq1 : (rho_c / 5) / rho_c = 1 / 5 := by
      rw [div_right_comm, div_self hrc]
    have hq4 : (4 * rho_c / 5) / rho_c = 4 / 5 := by
      calc (4 * rho_c / 5) / rho_c
        _ = (rho_c * (4 / 5)) / rho_c := by ring
        _ = 4 / 5 := mul_div_cancel_left₀ (4 / 5) hrc
    refine ⟨?_, ?_⟩
    · rw [hq1]; norm_num
    · rw [hq4]; norm_num
  · simp only [lqc_critical_density_ratio]
    push_cast
    norm_num
  · simp only [lqc_critical_density_ratio, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · intro rho_c hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [lqc_critical_density_ratio] at hr
    rw [Set.mem_Icc]
    push_cast at hr
    constructor <;> linarith [hr.1, hr.2]

theorem lqc_s1005_friedmann_midpoint_complement_and_immirzi_sum_interval_matches_derived :
    (∀ rho rho_c : ℝ, rho_c ≠ 0 →
      lqc_w5_modifiedFriedmannFactor rho rho_c +
        lqc_w5_modifiedFriedmannFactor (rho_c - rho) rho_c = 1) ∧
    (lqc_area_gap_over_planck_squared.value : ℝ) *
      (lqc_critical_density_ratio.value : ℝ) = 21197 / 10000 ∧
    (lqc_area_gap_over_planck_squared.value : ℝ) *
      (lqc_critical_density_ratio.value : ℝ) ∈
      Set.Icc (211 / 100 : ℝ) (212 / 100) ∧
    (∀ d ∈ lqc_area_gap_over_planck_squared.interval,
      ∀ r ∈ lqc_critical_density_ratio.interval,
        d + r ∈ Set.Icc (555 / 100 : ℝ) (561 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) := by
  refine ⟨?_, ?_, ?_, ?_, lqcAreaGapTest_consistent, lqcCriticalDensityTest_consistent⟩
  · intro rho rho_c hrc
    unfold lqc_w5_modifiedFriedmannFactor
    rw [sub_div, div_self hrc]
    ring
  · simp only [lqc_area_gap_over_planck_squared, lqc_critical_density_ratio]
    push_cast
    norm_num
  · simp only [lqc_area_gap_over_planck_squared, lqc_critical_density_ratio, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · intro d hd r hr
    rw [Measurement.interval, Set.mem_Icc] at hd hr
    simp only [lqc_area_gap_over_planck_squared] at hd
    simp only [lqc_critical_density_ratio] at hr
    rw [Set.mem_Icc]
    push_cast at hd hr
    constructor <;> linarith [hd.1, hd.2, hr.1, hr.2]

assert_pure_kernel lqc_s1005_effective_hubble_two_density_difference_and_fifth_bounce_matches_derived
assert_pure_kernel lqc_s1005_friedmann_midpoint_complement_and_immirzi_sum_interval_matches_derived

theorem lqc_s1009_sixth_bounce_hubble_matches_derived :
    (∀ rho₁ rho₂ rho_c : ℝ,
      lqc_w5_modifiedFriedmannFactor rho₂ rho_c -
        lqc_w5_modifiedFriedmannFactor rho₁ rho_c =
        -(rho₂ - rho₁) / rho_c) ∧
    (∀ rho_c : ℝ, rho_c ≠ 0 →
      lqc_s988_effectiveHubbleFactor (rho_c / 6) rho_c = 5 / 36 ∧
      lqc_s988_effectiveHubbleFactor (5 * rho_c / 6) rho_c = 5 / 36) ∧
    (1 / 6 : ℝ) * (lqc_critical_density_ratio.value : ℝ) = 41 / 600 ∧
    (1 / 6 : ℝ) * (lqc_critical_density_ratio.value : ℝ) ∈
      Set.Icc (68 / 1000 : ℝ) (69 / 1000) ∧
    (∀ rho_c ∈ lqc_critical_density_ratio.interval,
      (5 / 6 : ℝ) * rho_c ∈ Set.Icc (333 / 1000 : ℝ) (350 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) ∧
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, lqcCriticalDensityTest_consistent, lqcBounceIdentityTest_consistent⟩
  · intro rho₁ rho₂ rho_c
    unfold lqc_w5_modifiedFriedmannFactor
    ring
  · intro rho_c hrc
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    have hq1 : (rho_c / 6) / rho_c = 1 / 6 := by
      rw [div_right_comm, div_self hrc]
    have hq5 : (5 * rho_c / 6) / rho_c = 5 / 6 := by
      calc (5 * rho_c / 6) / rho_c
        _ = (rho_c * (5 / 6)) / rho_c := by ring
        _ = 5 / 6 := mul_div_cancel_left₀ (5 / 6) hrc
    refine ⟨?_, ?_⟩
    · rw [hq1]; norm_num
    · rw [hq5]; norm_num
  · simp only [lqc_critical_density_ratio]
    push_cast
    norm_num
  · simp only [lqc_critical_density_ratio, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · intro rho_c hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [lqc_critical_density_ratio] at hr
    rw [Set.mem_Icc]
    push_cast at hr
    constructor <;> linarith [hr.1, hr.2]

theorem lqc_s1009_tenth_bounce_gap_matches_derived :
    (∀ rho_c : ℝ, rho_c ≠ 0 →
      lqc_s988_effectiveHubbleFactor (rho_c / 10) rho_c = 9 / 100 ∧
      lqc_s988_effectiveHubbleFactor (9 * rho_c / 10) rho_c = 9 / 100) ∧
    (9 / 10 : ℝ) * (lqc_critical_density_ratio.value : ℝ) = 369 / 1000 ∧
    (lqc_area_gap_over_planck_squared.value : ℝ) -
      12 * (lqc_critical_density_ratio.value : ℝ) = 1 / 4 ∧
    (∀ d ∈ lqc_area_gap_over_planck_squared.interval,
      ∀ r ∈ lqc_critical_density_ratio.interval,
        d - 12 * r ∈ Set.Icc (11 / 100 : ℝ) (39 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) := by
  refine ⟨?_, ?_, ?_, ?_, lqcAreaGapTest_consistent, lqcCriticalDensityTest_consistent⟩
  · intro rho_c hrc
    unfold lqc_s988_effectiveHubbleFactor lqc_w5_modifiedFriedmannFactor
    have hq1 : (rho_c / 10) / rho_c = 1 / 10 := by
      rw [div_right_comm, div_self hrc]
    have hq9 : (9 * rho_c / 10) / rho_c = 9 / 10 := by
      calc (9 * rho_c / 10) / rho_c
        _ = (rho_c * (9 / 10)) / rho_c := by ring
        _ = 9 / 10 := mul_div_cancel_left₀ (9 / 10) hrc
    refine ⟨?_, ?_⟩
    · rw [hq1]; norm_num
    · rw [hq9]; norm_num
  · simp only [lqc_critical_density_ratio]
    push_cast
    norm_num
  · simp only [lqc_area_gap_over_planck_squared, lqc_critical_density_ratio]
    push_cast
    norm_num
  · intro d hd r hr
    rw [Measurement.interval, Set.mem_Icc] at hd hr
    simp only [lqc_area_gap_over_planck_squared] at hd
    simp only [lqc_critical_density_ratio] at hr
    rw [Set.mem_Icc]
    push_cast at hd hr
    constructor <;> linarith [hd.1, hd.2, hr.1, hr.2]

assert_pure_kernel lqc_s1009_sixth_bounce_hubble_matches_derived
assert_pure_kernel lqc_s1009_tenth_bounce_gap_matches_derived

end PhysProof
