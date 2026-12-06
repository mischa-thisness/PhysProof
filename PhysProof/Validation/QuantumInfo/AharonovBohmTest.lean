import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.CondensedMatter.JosephsonRelation
import PhysProof.Util.AssertPureKernel

/-! Aharonov-Bohm Effect — Physical Reality of the Gauge Potential — The Aharonov-Bohm effect: a charged particle's quantum phase shifts by Δφ = eΦ/ℏ when it encircles a confined. -/

set_option linter.style.longLine false
namespace PhysProof

def aharonov_bohm_phase_ratio : Measurement where
  experimentName := "Aharonov-Bohm relative phase ratio (measured/predicted)"
  source := "Tonomura, Osakabe, Matsuda et al., Phys. Rev. Lett. 56, 792 (1986)"
  doi := "10.1103/PhysRevLett.56.792"
  year := 1986
  value := 1
  uncertainty := 3 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem aharonov_bohm_phase_ratio_value :
    (aharonov_bohm_phase_ratio.value : ℝ) = 1 := by
  simp [aharonov_bohm_phase_ratio]

inductive AharonovBohmTest : Type

noncomputable instance : TestablePrediction AharonovBohmTest where
  theoreticalBound := Set.Icc (9 / 10) (11 / 10)
  measurement := aharonov_bohm_phase_ratio

theorem aharonovBohmTest_consistent :
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  change aharonov_bohm_phase_ratio.consistentWith (Set.Icc (9 / 10) (11 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [aharonov_bohm_phase_ratio] <;> norm_num

theorem aharonov_bohm_no_effect_falsified :
    ¬ (aharonov_bohm_phase_ratio.consistentWith (Set.Icc 0 (1 / 2))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [aharonov_bohm_phase_ratio] at this
  norm_num at this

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
    ((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / Real.pi =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    ((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / Real.pi ∈
      aharonov_bohm_phase_ratio.interval ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hrat : ((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / Real.pi = 1 := by
    rw [ab_phase_one_fluxon e ℏ he hℏ, div_self Real.pi_ne_zero]
  refine ⟨?_, ?_, aharonovBohmTest_consistent⟩
  · rw [hrat, ← aharonov_bohm_phase_ratio_value]
  · rw [hrat]
    simp only [Measurement.interval, Set.mem_Icc, aharonov_bohm_phase_ratio]
    constructor <;> norm_num

theorem ab_fluxon_parity_dichotomy_matches_derived (n : ℤ) (e ℏ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) =
      (n : ℝ) * Real.pi * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (Even n → ∃ k : ℤ,
      (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) =
        (k : ℝ) * (2 * Real.pi)) ∧
    (Odd n → ∃ k : ℤ,
      (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) =
        (k : ℝ) * (2 * Real.pi) + Real.pi) := by
  have hnflux := ab_phase_n_fluxons n e ℏ he hℏ
  refine ⟨?_, ?_, ?_⟩
  · rw [hnflux, aharonov_bohm_phase_ratio_value, mul_one]
  · intro heven
    rw [hnflux]
    exact ab_phase_even_fluxons_trivial n heven
  · intro hodd
    rw [hnflux]
    exact ab_phase_odd_fluxons_pi n hodd

theorem ab_test_w6_singlevalued_condensate_phase_matches_derived (e ℏ Φ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0)
    (hcond : Complex.exp (Complex.I * (((2 * e / ℏ) * Φ : ℝ) : ℂ)) = 1) :
    (∃ n : ℤ,
      Φ = (n : ℝ) * fluxQuantumNatural (2 * e) ℏ ∧
      (e / ℏ) * Φ = (n : ℝ) * Real.pi * (aharonov_bohm_phase_ratio.value : ℝ)) ∧
    ((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / Real.pi ∈
      TestablePrediction.theoreticalBound (alpha := AharonovBohmTest) := by
  have h2e : 2 * e / ℏ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero he) hℏ
  obtain ⟨n, hn⟩ := flux_quantized (2 * e / ℏ) Φ h2e hcond
  rw [flux_quantum_cooper_pair e ℏ he hℏ] at hn
  refine ⟨⟨n, hn, ?_⟩, ?_⟩
  · rw [hn, ab_phase_n_fluxons n e ℏ he hℏ, aharonov_bohm_phase_ratio_value, mul_one]
  · exact aharonovBohmTest_consistent
      (ab_one_fluxon_phase_ratio_matches_derived e ℏ he hℏ).2.1

theorem ab_test_w6_cooper_vs_single_charge_ratio_matches_derived (e ℏ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxQuantumNatural (2 * e) ℏ / fluxQuantumNatural e ℏ = 1 / 2 ∧
    2 * (((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / (2 * Real.pi)) =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    fluxQuantumFemtoWeber ∈ Set.Icc ((206 : ℝ) / 100) ((208 : ℝ) / 100) ∧
    ¬ aharonov_bohm_phase_ratio.consistentWith (Set.Icc 0 (1 / 2)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, fluxQuantumFemtoWeber_mem_band, aharonov_bohm_no_effect_falsified⟩
  · unfold fluxQuantumNatural
    field_simp
  · rw [ab_phase_one_fluxon e ℏ he hℏ, aharonov_bohm_phase_ratio_value]
    field_simp

theorem ab_test_w3_josephson_metrology_and_ac_winding_matches_derived
    (φ₀ e ℏ V t : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    deriv (josephsonPhase φ₀ (2 * e / ℏ) V) t / (2 * e / ℏ) = V ∧
    (josephsonConstantGHzPerVolt * fluxQuantumFemtoWeber) / (10 : ℝ) ^ 6 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    shapiroStepMicroVolt ∈ Set.Icc ((206 : ℝ) / 10) ((208 : ℝ) / 10) ∧
    josephsonConstantGHzPerVolt ∈
      Set.Icc ((483597847 : ℝ) / 1000) ((483597849 : ℝ) / 1000) := by
  have h2e : 2 * e / ℏ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero he) hℏ
  refine ⟨(josephson_ac_voltage φ₀ (2 * e / ℏ) V t h2e).symm, ?_,
    shapiroStepMicroVolt_mem_band, josephsonConstantGHzPerVolt_mem_band⟩
  rw [josephsonConstant_mul_fluxQuantum, aharonov_bohm_phase_ratio_value]
  norm_num

theorem ab_test_w3_fluxon_step_increment_and_condensate_winding_matches_derived
    (n : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (((e / ℏ) * (((n + 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ) -
      (e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    Complex.exp (Complex.I * (((2 * e / ℏ) * fluxQuantumNatural (2 * e) ℏ : ℝ) : ℂ)) = 1 ∧
    Complex.exp (Complex.I * (((e / ℏ) * (2 * fluxQuantumNatural (2 * e) ℏ) : ℝ) : ℂ)) = 1 ∧
    (∀ v ∈ aharonov_bohm_phase_ratio.interval, 1 / 2 + 47 / 100 ≤ v) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ab_phase_n_fluxons (n + 1) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ,
      aharonov_bohm_phase_ratio_value]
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
    norm_num [Measurement.interval, aharonov_bohm_phase_ratio] at hv
    linarith [hv.1]

theorem ab_test_s992_von_klitzing_metrology_triangle_matches_derived :
    (josephsonConstantGHzPerVolt ^ 2 * vonKlitzingConstantOhm) /
      ((4 : ℝ) * 10 ^ 24 / 662607015) =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    vonKlitzingConstantOhm =
      (4 : ℝ) * 10 ^ 24 / 662607015 / josephsonConstantGHzPerVolt ^ 2 ∧
    vonKlitzingConstantOhm ∈ Set.Icc ((25812807 : ℝ) / 1000) ((25812808 : ℝ) / 1000) ∧
    shapiroStepMicroVolt / fluxQuantumFemtoWeber =
      10 * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨?_, vonKlitzing_determined_by_josephson, ?_,
    ?_, aharonovBohmTest_consistent⟩
  · rw [josephsonConstant_sq_mul_vonKlitzing, aharonov_bohm_phase_ratio_value]
    norm_num
  · unfold vonKlitzingConstantOhm
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold shapiroStepMicroVolt fluxQuantumFemtoWeber
    rw [aharonov_bohm_phase_ratio_value]
    norm_num

theorem ab_test_s992_charge_scaling_and_interval_symmetry_matches_derived
    (k e ℏ : ℝ) (hk : k ≠ 0) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxQuantumNatural (k * e) ℏ = fluxQuantumNatural e ℏ / k ∧
    (((k * e) / ℏ) * fluxQuantumNatural (2 * (k * e)) ℏ) / Real.pi =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (aharonov_bohm_phase_ratio.value : ℝ) - (aharonov_bohm_phase_ratio.uncertainty : ℝ) =
      97 / 100 ∧
    (aharonov_bohm_phase_ratio.value : ℝ) + (aharonov_bohm_phase_ratio.uncertainty : ℝ) =
      103 / 100 ∧
    aharonov_bohm_phase_ratio.interval ⊆ Set.Icc (9 / 10 : ℝ) (11 / 10) := by
  have hke : k * e ≠ 0 := mul_ne_zero hk he
  refine ⟨?_, (ab_one_fluxon_phase_ratio_matches_derived (k * e) ℏ hke hℏ).1,
    by simp [aharonov_bohm_phase_ratio]; norm_num,
    by simp [aharonov_bohm_phase_ratio]; norm_num,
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
      ((m - n : ℤ) : ℝ) * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    Complex.exp (Complex.I * (((e / ℏ) * fluxQuantumNatural (2 * e) ℏ : ℝ) : ℂ)) = -1 ∧
    (∀ v ∈ aharonov_bohm_phase_ratio.interval,
      v ^ 2 ∈ Set.Icc (9409 / 10000 : ℝ) (10609 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, aharonovBohmTest_consistent⟩
  · rw [ab_phase_n_fluxons m e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ,
      aharonov_bohm_phase_ratio_value]
    push_cast
    field_simp
  · rw [ab_phase_one_fluxon e ℏ he hℏ, mul_comm Complex.I, Complex.exp_pi_mul_I]
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [aharonov_bohm_phase_ratio] at hv
    push_cast at hv
    exact ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩

theorem ab_test_s996_shapiro_josephson_product_and_relative_precision_matches_derived :
    (shapiroStepMicroVolt * josephsonConstantGHzPerVolt) / (10 : ℝ) ^ 7 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    aharonov_bohm_phase_ratio.uncertainty / aharonov_bohm_phase_ratio.value = 3 / 100 ∧
    ((11 / 10 : ℝ) - 9 / 10) / (2 * (aharonov_bohm_phase_ratio.uncertainty : ℝ)) = 10 / 3 ∧
    shapiroStepMicroVolt / 20 ∈ Set.Icc (103 / 100 : ℝ) (104 / 100) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨?_,
          by norm_num [aharonov_bohm_phase_ratio],
          by simp [aharonov_bohm_phase_ratio]; norm_num,
          ?_, aharonovBohmTest_consistent⟩
  · unfold shapiroStepMicroVolt fluxQuantumFemtoWeber josephsonConstantGHzPerVolt
    rw [aharonov_bohm_phase_ratio_value]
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
        ((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) *
        (aharonov_bohm_phase_ratio.value : ℝ) ∧
    ((e / ℏ) * (((-n : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      -(((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) *
        (aharonov_bohm_phase_ratio.value : ℝ) ∧
    ((e / ℏ) * (((0 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi = 0 ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, by simp, aharonovBohmTest_consistent⟩
  · rw [ab_phase_n_fluxons (m + n) e ℏ he hℏ, ab_phase_n_fluxons m e ℏ he hℏ,
      ab_phase_n_fluxons n e ℏ he hℏ, aharonov_bohm_phase_ratio_value]
    push_cast
    field_simp
  · rw [ab_phase_n_fluxons (-n) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ,
      aharonov_bohm_phase_ratio_value]
    push_cast
    field_simp

theorem ab_test_s1000_von_klitzing_flux_quantum_product_and_interval_margins_matches_derived :
    shapiroStepMicroVolt - 10 * fluxQuantumFemtoWeber = 0 ∧
    ((aharonov_bohm_phase_ratio.value : ℝ) - aharonov_bohm_phase_ratio.uncertainty) - 9 / 10 =
      7 / 100 ∧
    11 / 10 - ((aharonov_bohm_phase_ratio.value : ℝ) + aharonov_bohm_phase_ratio.uncertainty) =
      7 / 100 ∧
    (∀ v ∈ aharonov_bohm_phase_ratio.interval, |v - 1| ≤ 3 / 100) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨by unfold shapiroStepMicroVolt; ring,
          by simp [aharonov_bohm_phase_ratio]; norm_num,
          by simp [aharonov_bohm_phase_ratio]; norm_num,
          ?_, aharonovBohmTest_consistent⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  simp only [aharonov_bohm_phase_ratio] at hv
  push_cast at hv
  rw [abs_le]
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel ab_test_s1000_fluxon_scaling_additivity_and_negation_symmetry_matches_derived
assert_pure_kernel ab_test_s1000_von_klitzing_flux_quantum_product_and_interval_margins_matches_derived

theorem ab_test_s1004_integer_fluxon_scaling_homomorphism_and_step_increment_matches_derived
    (k n : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    ((e / ℏ) * (((k * n : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      (k : ℝ) * (((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) *
        (aharonov_bohm_phase_ratio.value : ℝ) ∧
    ((e / ℏ) * (((n + 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi -
      ((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, aharonovBohmTest_consistent⟩
  · rw [ab_phase_n_fluxons (k * n) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ,
      aharonov_bohm_phase_ratio_value]
    push_cast
    field_simp
  · rw [ab_phase_n_fluxons (n + 1) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ,
      aharonov_bohm_phase_ratio_value]
    push_cast
    field_simp
    ring

theorem ab_test_s1004_squared_phase_ratio_interval_enclosure_and_span_matches_derived :
    ((aharonov_bohm_phase_ratio.value : ℝ) + aharonov_bohm_phase_ratio.uncertainty) -
      ((aharonov_bohm_phase_ratio.value : ℝ) - aharonov_bohm_phase_ratio.uncertainty) =
      3 / 50 ∧
    shapiroStepMicroVolt =
      10 * fluxQuantumFemtoWeber * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (∀ v ∈ aharonov_bohm_phase_ratio.interval,
      v ^ 2 ∈ Set.Icc (9409 / 10000 : ℝ) (10609 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨by simp [aharonov_bohm_phase_ratio]; norm_num,
          by unfold shapiroStepMicroVolt; rw [aharonov_bohm_phase_ratio_value]; ring,
          ?_, aharonovBohmTest_consistent⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  rw [Set.mem_Icc]
  simp only [aharonov_bohm_phase_ratio] at hv
  push_cast at hv
  exact ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩

assert_pure_kernel ab_test_s1004_integer_fluxon_scaling_homomorphism_and_step_increment_matches_derived
assert_pure_kernel ab_test_s1004_squared_phase_ratio_interval_enclosure_and_span_matches_derived

theorem ab_test_s1008_fluxon_second_difference_and_symmetric_midpoint_matches_derived
    (n m : ℤ) (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    ((e / ℏ) * (((n + 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi -
      2 * (((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) +
      ((e / ℏ) * (((n - 1 : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi = 0 ∧
    ((e / ℏ) * (((n + m : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi +
      ((e / ℏ) * (((n - m : ℤ) : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi =
      2 * (((e / ℏ) * ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) *
        (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, aharonovBohmTest_consistent⟩
  · rw [ab_phase_n_fluxons (n + 1) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ,
      ab_phase_n_fluxons (n - 1) e ℏ he hℏ]
    push_cast
    field_simp
    ring
  · rw [ab_phase_n_fluxons (n + m) e ℏ he hℏ, ab_phase_n_fluxons (n - m) e ℏ he hℏ,
      ab_phase_n_fluxons n e ℏ he hℏ, aharonov_bohm_phase_ratio_value]
    push_cast
    field_simp
    ring

theorem ab_test_s1008_quadratic_deviation_bound_and_shapiro_flux_ratio_matches_derived :
    (shapiroStepMicroVolt / fluxQuantumFemtoWeber) ^ 2 =
      100 * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (((aharonov_bohm_phase_ratio.value : ℝ) - aharonov_bohm_phase_ratio.uncertainty) +
      ((aharonov_bohm_phase_ratio.value : ℝ) + aharonov_bohm_phase_ratio.uncertainty)) / 2 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (∀ v ∈ aharonov_bohm_phase_ratio.interval, (v - 1) ^ 2 ≤ 9 / 10000) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨by unfold shapiroStepMicroVolt fluxQuantumFemtoWeber;
             rw [aharonov_bohm_phase_ratio_value]; norm_num,
          by ring,
          ?_, aharonovBohmTest_consistent⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  simp only [aharonov_bohm_phase_ratio] at hv
  push_cast at hv
  nlinarith [hv.1, hv.2]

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
      2 * (((e / ℏ) * ((m : ℝ) * fluxQuantumNatural (2 * e) ℏ)) / Real.pi) *
        (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, aharonovBohmTest_consistent⟩
  · rw [ab_phase_n_fluxons (n + 3) e ℏ he hℏ, ab_phase_n_fluxons (n + 2) e ℏ he hℏ,
      ab_phase_n_fluxons (n + 1) e ℏ he hℏ, ab_phase_n_fluxons n e ℏ he hℏ]
    push_cast
    field_simp
    ring
  · rw [ab_phase_n_fluxons (n + m) e ℏ he hℏ, ab_phase_n_fluxons (n - m) e ℏ he hℏ,
      ab_phase_n_fluxons m e ℏ he hℏ, aharonov_bohm_phase_ratio_value]
    push_cast
    field_simp
    ring

theorem ab_s1012_shapiro_sum_matches_derived :
    (shapiroStepMicroVolt / fluxQuantumFemtoWeber) ^ 3 =
      1000 * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (shapiroStepMicroVolt + fluxQuantumFemtoWeber) / fluxQuantumFemtoWeber =
      11 * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (shapiroStepMicroVolt - fluxQuantumFemtoWeber) / fluxQuantumFemtoWeber =
      9 * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (∀ v ∈ aharonov_bohm_phase_ratio.interval,
      10 * v ∈ Set.Icc (97 / 10 : ℝ) (103 / 10)) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨by unfold shapiroStepMicroVolt fluxQuantumFemtoWeber;
             rw [aharonov_bohm_phase_ratio_value]; norm_num,
          by unfold shapiroStepMicroVolt fluxQuantumFemtoWeber;
             rw [aharonov_bohm_phase_ratio_value]; norm_num,
          by unfold shapiroStepMicroVolt fluxQuantumFemtoWeber;
             rw [aharonov_bohm_phase_ratio_value]; norm_num,
          ?_, aharonovBohmTest_consistent⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  rw [Set.mem_Icc]
  simp only [aharonov_bohm_phase_ratio] at hv
  push_cast at hv
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel ab_s1012_fluxon_diff_matches_derived
assert_pure_kernel ab_s1012_shapiro_sum_matches_derived

end PhysProof
