import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.CondensedMatter.JosephsonRelation
import PhysProof.Util.AssertPureKernel

/-! Aharonov-Bohm Effect — A charged particle picks up the phase Δφ = eΦ/ℏ when it encircles a confined flux Φ. The datum is the flux period of an ion rotor in units of h/e. -/

set_option linter.style.longLine false
namespace PhysProof

def aharonov_bohm_flux_period_ratio : Measurement where
  experimentName := "Aharonov-Bohm oscillation period in units of h/e, ion rotor in a Paul trap (Noguchi 2014)"
  source := "Noguchi, Shikano, Toyoda & Urabe, Nature Communications 5, 3868 (2014)"
  doi := "10.1038/ncomms4868"
  year := 2014
  value := 99 / 100
  uncertainty := 7 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem aharonov_bohm_flux_period_ratio_value :
    (aharonov_bohm_flux_period_ratio.value : ℝ) = 99 / 100 := by
  simp [aharonov_bohm_flux_period_ratio]

inductive AharonovBohmTest : Type

noncomputable instance : TestablePrediction AharonovBohmTest where
  theoreticalBound := Set.Icc (9 / 10) (11 / 10)
  measurement := aharonov_bohm_flux_period_ratio

theorem aharonovBohmTest_consistent :
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  change aharonov_bohm_flux_period_ratio.consistentWith (Set.Icc (9 / 10) (11 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [aharonov_bohm_flux_period_ratio] <;> norm_num

theorem aharonov_bohm_half_period_falsified :
    ¬ (aharonov_bohm_flux_period_ratio.consistentWith (Set.Icc 0 (1 / 2))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  norm_num [aharonov_bohm_flux_period_ratio] at this

theorem ab_phase_one_fluxon (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (e / ℏ) * fluxQuantumNatural (2 * e) ℏ = Real.pi := by
  rw [fluxQuantumNatural]
  field_simp

theorem ab_phase_n_fluxons (n : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) = (n : ℝ) * Real.pi := by
  rw [fluxQuantumNatural]
  field_simp

theorem ab_phase_even_fluxons_trivial (n : ℤ) (hn : Even n) :
    ∃ k : ℤ, (n : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := hn
  exact ⟨k, by rw [hk]; push_cast; ring1⟩

theorem ab_phase_odd_fluxons_pi (n : ℤ) (hn : Odd n) :
    ∃ k : ℤ, (n : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) + Real.pi := by
  obtain ⟨k, hk⟩ := hn
  exact ⟨k, by rw [hk]; push_cast; ring1⟩

theorem ab_one_fluxon_phase_ratio_matches_derived (e ℏ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    ((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / Real.pi = 1 ∧
    (2 * Real.pi / (e / ℏ)) / fluxQuantumNatural e ℏ ∈
      aharonov_bohm_flux_period_ratio.interval ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hne : fluxQuantumNatural e ℏ ≠ 0 := by
    unfold fluxQuantumNatural
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) he
  have hperiod : 2 * Real.pi / (e / ℏ) = fluxQuantumNatural e ℏ := by
    unfold fluxQuantumNatural
    exact div_div_eq_mul_div _ _ _
  refine ⟨?_, ?_, aharonovBohmTest_consistent⟩
  · rw [ab_phase_one_fluxon e ℏ he hℏ, div_self Real.pi_ne_zero]
  · rw [hperiod, div_self hne]
    simp only [Measurement.interval, Set.mem_Icc, aharonov_bohm_flux_period_ratio]
    constructor <;> norm_num

theorem ab_fluxon_parity_dichotomy_matches_derived (n : ℤ) (e ℏ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) =
      (n : ℝ) * Real.pi ∧
    (Even n → ∃ k : ℤ,
      (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) =
        (k : ℝ) * (2 * Real.pi)) ∧
    (Odd n → ∃ k : ℤ,
      (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) =
        (k : ℝ) * (2 * Real.pi) + Real.pi) := by
  have hnflux := ab_phase_n_fluxons n e ℏ he hℏ
  refine ⟨hnflux, ?_, ?_⟩
  · intro heven
    rw [hnflux]
    exact ab_phase_even_fluxons_trivial n heven
  · intro hodd
    rw [hnflux]
    exact ab_phase_odd_fluxons_pi n hodd

theorem ab_test_w6_singlevalued_condensate_phase_matches_derived (e ℏ Φ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0)
    (hcond : Complex.exp (Complex.I * (((2 * e / ℏ) * Φ : ℝ) : ℂ)) = 1) :
    ∃ n : ℤ,
      Φ = (n : ℝ) * fluxQuantumNatural (2 * e) ℏ ∧
      (e / ℏ) * Φ = (n : ℝ) * Real.pi := by
  have h2e : 2 * e / ℏ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero he) hℏ
  obtain ⟨n, hn⟩ := flux_quantized (2 * e / ℏ) Φ h2e hcond
  rw [flux_quantum_cooper_pair e ℏ he hℏ] at hn
  refine ⟨n, hn, ?_⟩
  rw [hn, ab_phase_n_fluxons n e ℏ he hℏ]

theorem ab_test_w6_cooper_vs_single_charge_ratio_matches_derived (e ℏ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxQuantumNatural (2 * e) ℏ / fluxQuantumNatural e ℏ = 1 / 2 ∧
    2 * (((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / (2 * Real.pi)) = 1 ∧
    fluxQuantumFemtoWeber ∈ Set.Icc ((206 : ℝ) / 100) ((208 : ℝ) / 100) ∧
    ¬ aharonov_bohm_flux_period_ratio.consistentWith (Set.Icc 0 (1 / 2)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, fluxQuantumFemtoWeber_mem_band, aharonov_bohm_half_period_falsified⟩
  · unfold fluxQuantumNatural
    field_simp
  · rw [ab_phase_one_fluxon e ℏ he hℏ]
    field_simp

theorem ab_test_w3_josephson_metrology_and_ac_winding_matches_derived
    (φ₀ e ℏ V t : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    deriv (josephsonPhase φ₀ (2 * e / ℏ) V) t / (2 * e / ℏ) = V ∧
    (josephsonConstantGHzPerVolt * fluxQuantumFemtoWeber) / (10 : ℝ) ^ 6 = 1 ∧
    shapiroStepMicroVolt ∈ Set.Icc ((206 : ℝ) / 10) ((208 : ℝ) / 10) ∧
    josephsonConstantGHzPerVolt ∈
      Set.Icc ((483597847 : ℝ) / 1000) ((483597849 : ℝ) / 1000) := by
  have h2e : 2 * e / ℏ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero he) hℏ
  refine ⟨(josephson_ac_voltage φ₀ (2 * e / ℏ) V t h2e).symm, ?_,
    shapiroStepMicroVolt_mem_band, josephsonConstantGHzPerVolt_mem_band⟩
  rw [josephsonConstant_mul_fluxQuantum]
  norm_num

theorem ab_test_w3_fluxon_step_increment_and_condensate_winding_matches_derived
    (n : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (((e / ℏ) * (((n + 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ) -
      (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) = 1 ∧
    Complex.exp (Complex.I * (((2 * e / ℏ) * fluxQuantumNatural (2 * e) ℏ : ℝ) : ℂ)) = 1 ∧
    Complex.exp (Complex.I * (((e / ℏ) * (2 * fluxQuantumNatural (2 * e) ℏ) : ℝ) : ℂ)) = 1 ∧
    (∀ v ∈ aharonov_bohm_flux_period_ratio.interval, 1 / 2 + 42 / 100 ≤ v) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ab_phase_n_fluxons (n + 1) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp
    ring
  · rw [condensate_singlevalued_iff]
    refine ⟨1, ?_⟩
    unfold fluxQuantumNatural
    push_cast
    field_simp
  · rw [condensate_singlevalued_iff]
    refine ⟨1, ?_⟩
    unfold fluxQuantumNatural
    push_cast
    field_simp
  · intro v hv
    norm_num [Measurement.interval, aharonov_bohm_flux_period_ratio] at hv
    linarith [hv.1]

theorem ab_test_s992_von_klitzing_metrology_triangle_matches_derived :
    (josephsonConstantGHzPerVolt ^ 2 * vonKlitzingConstantOhm) /
      ((4 : ℝ) * 10 ^ 24 / 662607015) = 1 ∧
    vonKlitzingConstantOhm =
      (4 : ℝ) * 10 ^ 24 / 662607015 / josephsonConstantGHzPerVolt ^ 2 ∧
    vonKlitzingConstantOhm ∈ Set.Icc ((25812807 : ℝ) / 1000) ((25812808 : ℝ) / 1000) ∧
    shapiroStepMicroVolt / fluxQuantumFemtoWeber = 10 := by
  refine ⟨?_, vonKlitzing_determined_by_josephson, ?_, ?_⟩
  · rw [josephsonConstant_sq_mul_vonKlitzing]
    norm_num
  · unfold vonKlitzingConstantOhm
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold shapiroStepMicroVolt fluxQuantumFemtoWeber
    norm_num

theorem ab_test_s992_charge_scaling_and_interval_symmetry_matches_derived
    (k e ℏ : ℝ) (hk : k ≠ 0) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxQuantumNatural (k * e) ℏ = fluxQuantumNatural e ℏ / k ∧
    (((k * e) / ℏ) * fluxQuantumNatural (2 * (k * e)) ℏ) / Real.pi = 1 ∧
    (aharonov_bohm_flux_period_ratio.value : ℝ) - (aharonov_bohm_flux_period_ratio.uncertainty : ℝ) =
      23 / 25 ∧
    (aharonov_bohm_flux_period_ratio.value : ℝ) + (aharonov_bohm_flux_period_ratio.uncertainty : ℝ) =
      53 / 50 ∧
    aharonov_bohm_flux_period_ratio.interval ⊆ Set.Icc (9 / 10 : ℝ) (11 / 10) := by
  have hke : k * e ≠ 0 := mul_ne_zero hk he
  refine ⟨?_, (ab_one_fluxon_phase_ratio_matches_derived (k * e) ℏ hke hℏ).1,
    by norm_num [aharonov_bohm_flux_period_ratio],
    by norm_num [aharonov_bohm_flux_period_ratio],
    aharonovBohmTest_consistent⟩
  unfold fluxQuantumNatural
  field_simp

example : TestablePrediction.isConsistent (alpha := AharonovBohmTest) :=
  (ab_one_fluxon_phase_ratio_matches_derived 1 1 one_ne_zero one_ne_zero).2.2
assert_pure_kernel ab_one_fluxon_phase_ratio_matches_derived
assert_pure_kernel ab_fluxon_parity_dichotomy_matches_derived
assert_pure_kernel ab_test_w6_singlevalued_condensate_phase_matches_derived
assert_pure_kernel ab_test_w6_cooper_vs_single_charge_ratio_matches_derived
assert_pure_kernel ab_test_w3_josephson_metrology_and_ac_winding_matches_derived
assert_pure_kernel ab_test_w3_fluxon_step_increment_and_condensate_winding_matches_derived
assert_pure_kernel ab_test_s992_von_klitzing_metrology_triangle_matches_derived
assert_pure_kernel ab_test_s992_charge_scaling_and_interval_symmetry_matches_derived

theorem ab_test_s996_fluxon_difference_linearity_and_sign_inversion_matches_derived
    (m n : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (((e / ℏ) * ((m : ℝ) * fluxQuantumNatural (2 * e) ℏ) -
      (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) =
      ((m - n : ℤ) : ℝ) ∧
    Complex.exp (Complex.I * (((e / ℏ) * fluxQuantumNatural (2 * e) ℏ : ℝ) : ℂ)) = -1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [ab_phase_n_fluxons m e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp
  · rw [ab_phase_one_fluxon e ℏ he hℏ, mul_comm Complex.I, Complex.exp_pi_mul_I]

theorem ab_test_s996_shapiro_josephson_product_and_relative_precision_matches_derived :
    (shapiroStepMicroVolt * josephsonConstantGHzPerVolt) / (10 : ℝ) ^ 7 = 1 ∧
    aharonov_bohm_flux_period_ratio.uncertainty / aharonov_bohm_flux_period_ratio.value = 7 / 99 ∧
    shapiroStepMicroVolt / 20 ∈ Set.Icc (103 / 100 : ℝ) (104 / 100) := by
  refine ⟨?_, by norm_num [aharonov_bohm_flux_period_ratio], ?_⟩
  · unfold shapiroStepMicroVolt fluxQuantumFemtoWeber josephsonConstantGHzPerVolt
    norm_num
  · have hshap := shapiroStepMicroVolt_mem_band
    rw [Set.mem_Icc] at hshap ⊢
    exact ⟨by linarith [hshap.1], by linarith [hshap.2]⟩

assert_pure_kernel ab_test_s996_fluxon_difference_linearity_and_sign_inversion_matches_derived
assert_pure_kernel ab_test_s996_shapiro_josephson_product_and_relative_precision_matches_derived

theorem ab_test_s1000_fluxon_scaling_additivity_and_negation_symmetry_matches_derived
    (m n : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    ((e / ℏ) * (((m + n : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      (((e / ℏ) * ((m : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi +
        ((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) ∧
    ((e / ℏ) * (((-n : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      -(((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) ∧
    ((e / ℏ) * (((0 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, by simp⟩
  · rw [ab_phase_n_fluxons (m + n) e ℏ he hℏ, ab_phase_n_fluxons m e ℏ he hℏ,
      ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp
  · rw [ab_phase_n_fluxons (-n) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp

theorem ab_test_s1000_von_klitzing_flux_quantum_product_and_interval_margins_matches_derived :
    shapiroStepMicroVolt - 10 * fluxQuantumFemtoWeber = 0 ∧
    ((aharonov_bohm_flux_period_ratio.value : ℝ) - aharonov_bohm_flux_period_ratio.uncertainty) - 9 / 10 =
      1 / 50 ∧
    11 / 10 - ((aharonov_bohm_flux_period_ratio.value : ℝ) + aharonov_bohm_flux_period_ratio.uncertainty) =
      1 / 25 ∧
    (∀ v ∈ aharonov_bohm_flux_period_ratio.interval, |v - 1| ≤ 2 / 25) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨by unfold shapiroStepMicroVolt; ring,
          by norm_num [aharonov_bohm_flux_period_ratio],
          by norm_num [aharonov_bohm_flux_period_ratio],
          ?_, aharonovBohmTest_consistent⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  simp only [aharonov_bohm_flux_period_ratio] at hv
  push_cast at hv
  rw [abs_le]
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel ab_test_s1000_fluxon_scaling_additivity_and_negation_symmetry_matches_derived
assert_pure_kernel ab_test_s1000_von_klitzing_flux_quantum_product_and_interval_margins_matches_derived

theorem ab_test_s1004_integer_fluxon_scaling_homomorphism_and_step_increment_matches_derived
    (k n : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    ((e / ℏ) * (((k * n : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      (k : ℝ) * (((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) ∧
    ((e / ℏ) * (((n + 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi -
      ((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [ab_phase_n_fluxons (k * n) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp
  · rw [ab_phase_n_fluxons (n + 1) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp
    ring

assert_pure_kernel ab_test_s1004_integer_fluxon_scaling_homomorphism_and_step_increment_matches_derived

theorem ab_test_s1008_fluxon_second_difference_and_symmetric_midpoint_matches_derived
    (n m : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    ((e / ℏ) * (((n + 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi -
      2 * (((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) +
      ((e / ℏ) * (((n - 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi = 0 ∧
    ((e / ℏ) * (((n + m : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi +
      ((e / ℏ) * (((n - m : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      2 * (((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [ab_phase_n_fluxons (n + 1) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ,
      ab_phase_n_fluxons (n - 1) e ℏ he hℏ]
    push_cast
    field_simp
    ring
  · rw [ab_phase_n_fluxons (n + m) e ℏ he hℏ, ab_phase_n_fluxons (n - m) e ℏ he hℏ,
      ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp
    ring

theorem ab_test_s1008_quadratic_deviation_bound_and_shapiro_flux_ratio_matches_derived :
    (shapiroStepMicroVolt / fluxQuantumFemtoWeber) ^ 2 = 100 ∧
    (∀ v ∈ aharonov_bohm_flux_period_ratio.interval, (v - 1) ^ 2 ≤ 4 / 625) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨by unfold shapiroStepMicroVolt fluxQuantumFemtoWeber; norm_num,
          ?_, aharonovBohmTest_consistent⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  simp only [aharonov_bohm_flux_period_ratio] at hv
  push_cast at hv
  nlinarith [hv.1, hv.2, mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)]

assert_pure_kernel ab_test_s1008_fluxon_second_difference_and_symmetric_midpoint_matches_derived
assert_pure_kernel ab_test_s1008_quadratic_deviation_bound_and_shapiro_flux_ratio_matches_derived

theorem ab_s1012_fluxon_diff_matches_derived (n m : ℤ) (e ℏ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    ((e / ℏ) * (((n + 3 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi -
      3 * (((e / ℏ) * (((n + 2 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) +
      3 * (((e / ℏ) * (((n + 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) -
      ((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi = 0 ∧
    ((e / ℏ) * (((n + m : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi -
      ((e / ℏ) * (((n - m : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      2 * (((e / ℏ) * ((m : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [ab_phase_n_fluxons (n + 3) e ℏ he hℏ, ab_phase_n_fluxons (n + 2) e ℏ he hℏ,
      ab_phase_n_fluxons (n + 1) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp
    ring
  · rw [ab_phase_n_fluxons (n + m) e ℏ he hℏ, ab_phase_n_fluxons (n - m) e ℏ he hℏ,
      ab_phase_n_fluxons m e ℏ he hℏ]
    push_cast
    field_simp
    ring

theorem ab_s1012_shapiro_sum_matches_derived :
    (shapiroStepMicroVolt / fluxQuantumFemtoWeber) ^ 3 = 1000 ∧
    (shapiroStepMicroVolt + fluxQuantumFemtoWeber) / fluxQuantumFemtoWeber = 11 ∧
    (shapiroStepMicroVolt - fluxQuantumFemtoWeber) / fluxQuantumFemtoWeber = 9 := by
  refine ⟨by unfold shapiroStepMicroVolt fluxQuantumFemtoWeber; norm_num,
          by unfold shapiroStepMicroVolt fluxQuantumFemtoWeber; norm_num,
          by unfold shapiroStepMicroVolt fluxQuantumFemtoWeber; norm_num⟩

assert_pure_kernel ab_s1012_fluxon_diff_matches_derived
assert_pure_kernel ab_s1012_shapiro_sum_matches_derived

end PhysProof
