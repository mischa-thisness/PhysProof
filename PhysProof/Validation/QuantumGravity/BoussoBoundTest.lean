import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.QuantumGravity.BekensteinTest
import PhysProof.Validation.CosmologyGravity.CyclicUniverseTest

/-! Bousso Covariant Entropy Bound — Egan-Lineweaver 2010 — Four benchmarks testing the Bousso covariant entropy bound (Bousso 1999 JHEP 9907:004) against the observable-universe. -/

set_option linter.style.longLine false

namespace PhysProof

def universe_entropy_egan_lineweaver_log10 : Measurement where
  experimentName := "Egan-Lineweaver 2010 universe entropy log10"
  source := "Egan & Lineweaver, ApJ 710, 1825 (2010)"
  doi := "10.1088/0004-637X/710/2/1825"
  year := 2010
  value := 10449 / 100
  uncertainty := 30 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def cosmic_horizon_bousso_bound_log10 : Measurement where
  experimentName := "Cosmic horizon Bousso bound log10 (Egan-Lineweaver 2010)"
  source := "Egan & Lineweaver, ApJ 710, 1825 (2010) table 1"
  doi := "10.1088/0004-637X/710/2/1825"
  year := 2010
  value := 12241 / 100
  uncertainty := 10 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def smbh_entropy_dominance_fraction : Measurement where
  experimentName := "SMBH fraction of universe entropy (Egan-Lineweaver 2010)"
  source := "Egan & Lineweaver, ApJ 710, 1825 (2010) table 1"
  doi := "10.1088/0004-637X/710/2/1825"
  year := 2010
  value := 993 / 1000
  uncertainty := 5 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def schwarzschild_bousso_saturation_ratio : Measurement where
  experimentName := "Schwarzschild BH Bousso saturation ratio"
  source := "Bekenstein Phys Rev D 7 (1973); Bousso JHEP 9907 (1999)"
  doi := "10.1103/PhysRevD.7.2333"
  year := 1973
  value := 1
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem universe_entropy_egan_lineweaver_log10_value :
    (universe_entropy_egan_lineweaver_log10.value : ℝ) = 10449 / 100 := by
  simp [universe_entropy_egan_lineweaver_log10]

theorem cosmic_horizon_bousso_bound_log10_value :
    (cosmic_horizon_bousso_bound_log10.value : ℝ) = 12241 / 100 := by
  simp [cosmic_horizon_bousso_bound_log10]

theorem smbh_entropy_dominance_fraction_value :
    (smbh_entropy_dominance_fraction.value : ℝ) = 993 / 1000 := by
  simp [smbh_entropy_dominance_fraction]

theorem schwarzschild_bousso_saturation_ratio_value :
    (schwarzschild_bousso_saturation_ratio.value : ℝ) = 1 := by
  simp [schwarzschild_bousso_saturation_ratio]

theorem universe_entropy_below_cosmic_horizon_bound :
    (universe_entropy_egan_lineweaver_log10.value : ℝ) +
      (universe_entropy_egan_lineweaver_log10.uncertainty : ℝ) <
      (cosmic_horizon_bousso_bound_log10.value : ℝ) -
      (cosmic_horizon_bousso_bound_log10.uncertainty : ℝ) := by
  simp only [universe_entropy_egan_lineweaver_log10,
             cosmic_horizon_bousso_bound_log10]
  norm_num

theorem bousso_saturation_margin_at_least_17 :
    (cosmic_horizon_bousso_bound_log10.value : ℝ) -
      (universe_entropy_egan_lineweaver_log10.value : ℝ) ≥ 17 := by
  simp only [cosmic_horizon_bousso_bound_log10,
             universe_entropy_egan_lineweaver_log10]
  norm_num

theorem bousso_saturation_margin_log10_exact :
    (cosmic_horizon_bousso_bound_log10.value : ℝ) -
      (universe_entropy_egan_lineweaver_log10.value : ℝ) = 1792 / 100 := by
  simp only [cosmic_horizon_bousso_bound_log10,
             universe_entropy_egan_lineweaver_log10]
  norm_num

example : (cosmic_horizon_bousso_bound_log10.value : ℝ) -
    (universe_entropy_egan_lineweaver_log10.value : ℝ) ≥ 17 := by
  rw [bousso_saturation_margin_log10_exact]; norm_num

theorem smbh_dominance_above_point_nine :
    (smbh_entropy_dominance_fraction.value : ℝ) > 0.9 := by
  simp [smbh_entropy_dominance_fraction]; norm_num

theorem bousso_measurements_nonneg :
    (0 : ℝ) ≤ (universe_entropy_egan_lineweaver_log10.value : ℝ) ∧
    (0 : ℝ) ≤ (cosmic_horizon_bousso_bound_log10.value : ℝ) ∧
    (0 : ℝ) ≤ (smbh_entropy_dominance_fraction.value : ℝ) ∧
    (0 : ℝ) ≤ (schwarzschild_bousso_saturation_ratio.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [universe_entropy_egan_lineweaver_log10]; norm_num
  · simp only [cosmic_horizon_bousso_bound_log10]; norm_num
  · simp only [smbh_entropy_dominance_fraction]; norm_num
  · simp only [schwarzschild_bousso_saturation_ratio]; norm_num

inductive UniverseEntropyEganLineweaverTest : Type
inductive CosmicHorizonBoussoBoundTest : Type
inductive SmbhEntropyDominanceTest : Type
inductive SchwarzschildBoussoSaturationTest : Type

noncomputable instance :
    TestablePrediction UniverseEntropyEganLineweaverTest where
  theoreticalBound := Set.Icc 100 (12231 / 100)
  measurement := universe_entropy_egan_lineweaver_log10

noncomputable instance :
    TestablePrediction CosmicHorizonBoussoBoundTest where
  theoreticalBound := Set.Icc 120 125
  measurement := cosmic_horizon_bousso_bound_log10

noncomputable instance :
    TestablePrediction SmbhEntropyDominanceTest where
  theoreticalBound := Set.Icc (9/10) 1
  measurement := smbh_entropy_dominance_fraction

noncomputable instance :
    TestablePrediction SchwarzschildBoussoSaturationTest where
  theoreticalBound := Set.Icc 1 1
  measurement := schwarzschild_bousso_saturation_ratio

theorem universeEntropyEganLineweaverTest_consistent :
    universe_entropy_egan_lineweaver_log10.interval ⊆ Set.Icc 100 (12231 / 100) := by
  intro x hx
  simp only [Measurement.interval, universe_entropy_egan_lineweaver_log10,
             Set.mem_Icc] at hx ⊢
  push_cast at hx ⊢
  refine ⟨?_, ?_⟩ <;> linarith

theorem cosmicHorizonBoussoBoundTest_consistent :
    cosmic_horizon_bousso_bound_log10.interval ⊆ Set.Icc 120 125 := by
  intro x hx
  simp only [Measurement.interval, cosmic_horizon_bousso_bound_log10,
             Set.mem_Icc] at hx ⊢
  push_cast at hx ⊢
  refine ⟨?_, ?_⟩ <;> linarith

theorem smbhEntropyDominanceTest_consistent :
    smbh_entropy_dominance_fraction.interval ⊆ Set.Icc (9/10) 1 := by
  intro x hx
  simp only [Measurement.interval, smbh_entropy_dominance_fraction,
             Set.mem_Icc] at hx ⊢
  push_cast at hx ⊢
  refine ⟨?_, ?_⟩ <;> linarith

theorem schwarzschildBoussoSaturationTest_consistent :
    schwarzschild_bousso_saturation_ratio.interval ⊆ Set.Icc 1 1 := by
  intro x hx
  simp only [Measurement.interval, schwarzschild_bousso_saturation_ratio,
             Set.mem_Icc] at hx ⊢
  push_cast at hx ⊢
  refine ⟨?_, ?_⟩ <;> linarith

theorem bousso_falsifier_universe_entropy (T : Prop)
    (hT : T → (universe_entropy_egan_lineweaver_log10.value : ℝ) +
               (universe_entropy_egan_lineweaver_log10.uncertainty : ℝ) >
               (123 : ℝ)) : ¬ T := by
  intro ht
  have := hT ht
  simp only [universe_entropy_egan_lineweaver_log10] at this
  push_cast at this
  linarith

theorem bousso_falsifier_universe_entropy_tight (T : Prop)
    (hT : T → (universe_entropy_egan_lineweaver_log10.value : ℝ) +
               (universe_entropy_egan_lineweaver_log10.uncertainty : ℝ) >
               (cosmic_horizon_bousso_bound_log10.value : ℝ) -
               (cosmic_horizon_bousso_bound_log10.uncertainty : ℝ)) : ¬ T := by
  intro ht
  exact absurd universe_entropy_below_cosmic_horizon_bound
    (not_lt.mpr (le_of_lt (hT ht)))

theorem schwarzschild_exactly_saturates_bousso :
    (schwarzschild_bousso_saturation_ratio.value : ℝ) = 1 := by
  simp [schwarzschild_bousso_saturation_ratio]

theorem schwarzschild_bousso_saturation_ratio_matches_derived (M : ℝ) (hM : M ≠ 0) :
    (schwarzschild_bousso_saturation_ratio.value : ℝ)
      = bekensteinHawkingEntropy M / (schwarzschildHorizonArea M / 4) := by
  rw [schwarzschild_exactly_saturates_bousso, ← bekensteinHawking_eq_area_div_four, div_self]
  unfold bekensteinHawkingEntropy
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 hM)

open CyclicUniverse

theorem dS_entropy_measured_bracket_tight :
    (10 : ℝ) ^ 122 ≤ dS_entropy 1 measuredLambdaPlanck ∧
      dS_entropy 1 measuredLambdaPlanck ≤ 10 ^ 123 := by
  have hval : dS_entropy 1 measuredLambdaPlanck = 3 * Real.pi / (2888 / 10 ^ 125) := by
    unfold dS_entropy measuredLambdaPlanck; rw [one_mul]
  rw [hval]
  refine ⟨?_, ?_⟩
  · calc (10 : ℝ) ^ 122 ≤ 9 / (2888 / 10 ^ 125 : ℝ) := by norm_num
      _ ≤ 3 * Real.pi / (2888 / 10 ^ 125) := by gcongr; linarith [Real.pi_gt_three]
  · calc 3 * Real.pi / (2888 / 10 ^ 125 : ℝ)
        ≤ (945 / 100) / (2888 / 10 ^ 125) := by gcongr; linarith [Real.pi_lt_d2]
      _ ≤ (10 : ℝ) ^ 123 := by norm_num

theorem cosmic_horizon_dS_log10_in_unit_band :
    Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∈ Set.Icc (122 : ℝ) 123 := by
  obtain ⟨hlo, hhi⟩ := dS_entropy_measured_bracket_tight
  have hSpos : 0 < dS_entropy 1 measuredLambdaPlanck := by
    have : (0 : ℝ) < 10 ^ 122 := by positivity
    linarith
  have h122 : Real.logb 10 ((10 : ℝ) ^ 122) = 122 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]; norm_num
  have h123 : Real.logb 10 ((10 : ℝ) ^ 123) = 123 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]; norm_num
  refine ⟨?_, ?_⟩
  · calc (122 : ℝ) = Real.logb 10 ((10 : ℝ) ^ 122) := h122.symm
      _ ≤ Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hlo
  · calc Real.logb 10 (dS_entropy 1 measuredLambdaPlanck)
        ≤ Real.logb 10 ((10 : ℝ) ^ 123) :=
          Real.logb_le_logb_of_le (by norm_num) hSpos hhi
      _ = 123 := h123

theorem cosmicHorizonBoussoBound_interval_in_unit_band :
    cosmic_horizon_bousso_bound_log10.interval ⊆ Set.Icc (122 : ℝ) 123 := by
  intro x hx
  simp only [Measurement.interval, cosmic_horizon_bousso_bound_log10,
             Set.mem_Icc] at hx ⊢
  push_cast at hx ⊢
  refine ⟨?_, ?_⟩ <;> linarith

theorem cosmic_horizon_bousso_bound_log10_matches_derived :
    Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∈ Set.Icc (120 : ℝ) 125 ∧
      cosmic_horizon_bousso_bound_log10.interval ⊆ Set.Icc 120 125 :=
  ⟨dS_entropy_log10_band_derived, cosmicHorizonBoussoBoundTest_consistent⟩

theorem cosmic_horizon_bousso_bound_log10_matches_derived_tight :
    Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∈ Set.Icc (122 : ℝ) 123 ∧
      cosmic_horizon_bousso_bound_log10.interval ⊆ Set.Icc 122 123 :=
  ⟨cosmic_horizon_dS_log10_in_unit_band, cosmicHorizonBoussoBound_interval_in_unit_band⟩

theorem bousso_long_chain_4_measurement_1sigma_witness :
    (universe_entropy_egan_lineweaver_log10.value : ℝ) +
      (universe_entropy_egan_lineweaver_log10.uncertainty : ℝ) <
    (cosmic_horizon_bousso_bound_log10.value : ℝ) -
      (cosmic_horizon_bousso_bound_log10.uncertainty : ℝ) ∧
    (smbh_entropy_dominance_fraction.value : ℝ) -
      (smbh_entropy_dominance_fraction.uncertainty : ℝ) > (98 / 100 : ℝ) ∧
    (schwarzschild_bousso_saturation_ratio.value : ℝ) = 1 := by
  have h_u := universe_entropy_egan_lineweaver_log10_value
  have h_b := cosmic_horizon_bousso_bound_log10_value
  have h_s := smbh_entropy_dominance_fraction_value
  have h_sw := schwarzschild_bousso_saturation_ratio_value
  refine ⟨?_, ?_, h_sw⟩
  ·
    exact universe_entropy_below_cosmic_horizon_bound
  ·
    simp [smbh_entropy_dominance_fraction]; norm_num

theorem bousso_bekenstein_astro_smbh_saturation_matches_derived :
    bekensteinHawkingEntropy (sgrA_mass.value : ℝ) /
      (schwarzschildHorizonArea (sgrA_mass.value : ℝ) / 4) =
      (schwarzschild_bousso_saturation_ratio.value : ℝ) ∧
    bekensteinHawkingEntropy (m87_mass.value : ℝ) /
      (schwarzschildHorizonArea (m87_mass.value : ℝ) / 4) =
      (schwarzschild_bousso_saturation_ratio.value : ℝ) ∧
    (∀ M : ℝ, bekensteinBound (schwarzschildRadius M) M =
      (schwarzschild_bousso_saturation_ratio.value : ℝ) *
        (schwarzschildHorizonArea M / 4)) ∧
    TestablePrediction.isConsistent (alpha := SmbhEntropyDominanceTest) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) := by
  refine ⟨?_, ?_, ?_, smbhEntropyDominanceTest_consistent,
    schwarzschildBoussoSaturationTest_consistent⟩
  · exact (schwarzschild_bousso_saturation_ratio_matches_derived
      (sgrA_mass.value : ℝ) (by simp [sgrA_mass])).symm
  · exact (schwarzschild_bousso_saturation_ratio_matches_derived
      (m87_mass.value : ℝ) (by simp [m87_mass])).symm
  · intro M
    rw [← bh_entropy_saturates_bekenstein, bekensteinHawking_eq_area_div_four,
        schwarzschild_bousso_saturation_ratio_value, one_mul]

theorem bousso_universe_entropy_headroom_matches_derived :
    (universe_entropy_egan_lineweaver_log10.value : ℝ) +
      (universe_entropy_egan_lineweaver_log10.uncertainty : ℝ) + 17 <
      Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∧
    TestablePrediction.theoreticalBound (alpha := UniverseEntropyEganLineweaverTest) =
      Set.Icc 100 ((cosmic_horizon_bousso_bound_log10.value : ℝ) -
        (cosmic_horizon_bousso_bound_log10.uncertainty : ℝ)) ∧
    ((cosmic_horizon_bousso_bound_log10.subValues
        universe_entropy_egan_lineweaver_log10).value : ℝ) = 1792 / 100 ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyEganLineweaverTest) := by
  have hdS := cosmic_horizon_dS_log10_in_unit_band.1
  refine ⟨?_, ?_, ?_, universeEntropyEganLineweaverTest_consistent⟩
  · simp only [universe_entropy_egan_lineweaver_log10]
    linarith
  · change Set.Icc (100 : ℝ) (12231 / 100) = _
    simp only [cosmic_horizon_bousso_bound_log10]
    norm_num
  · simp [Measurement.subValues, cosmic_horizon_bousso_bound_log10,
          universe_entropy_egan_lineweaver_log10]
    norm_num

theorem bousso_hawking_merger_superadditivity_and_scaling_matches_derived :
    (∀ k M : ℝ, bekensteinHawkingEntropy (k * M) = k ^ 2 * bekensteinHawkingEntropy M) ∧
    (∀ k M : ℝ, schwarzschildHorizonArea (k * M) = k ^ 2 * schwarzschildHorizonArea M) ∧
    (∀ M₁ M₂ : ℝ,
      bekensteinHawkingEntropy (M₁ + M₂) -
        (bekensteinHawkingEntropy M₁ + bekensteinHawkingEntropy M₂) =
        8 * Real.pi * M₁ * M₂) ∧
    bekensteinHawkingEntropy (1 + 1) /
      (bekensteinHawkingEntropy 1 + bekensteinHawkingEntropy 1) =
      2 * (schwarzschild_bousso_saturation_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) := by
  refine ⟨?_, ?_, ?_, ?_, schwarzschildBoussoSaturationTest_consistent⟩
  · intro k M; unfold bekensteinHawkingEntropy; ring
  · intro k M; unfold schwarzschildHorizonArea schwarzschildRadius; ring
  · intro M₁ M₂; unfold bekensteinHawkingEntropy; ring
  · unfold bekensteinHawkingEntropy
    rw [schwarzschild_bousso_saturation_ratio_value]
    have hpi : (8 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    calc 4 * Real.pi * (1 + 1 : ℝ) ^ 2 / (4 * Real.pi * 1 ^ 2 + 4 * Real.pi * 1 ^ 2)
        = 2 * (8 * Real.pi) / (8 * Real.pi) := by ring
      _ = 2 * 1 := by rw [mul_div_assoc, div_self hpi]

theorem bousso_smbh_non_bh_complement_and_dS_gap_matches_derived :
    1 - (smbh_entropy_dominance_fraction.value : ℝ) = 7 / 1000 ∧
    (∀ x ∈ smbh_entropy_dominance_fraction.interval,
      1 - x ∈ Set.Icc (2 / 1000 : ℝ) (12 / 1000)) ∧
    (smbh_entropy_dominance_fraction.value : ℝ) /
      (1 - (smbh_entropy_dominance_fraction.value : ℝ)) ∈ Set.Icc (141 : ℝ) 142 ∧
    Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) -
      (universe_entropy_egan_lineweaver_log10.value : ℝ) ∈
      Set.Icc (1751 / 100 : ℝ) (1851 / 100) ∧
    TestablePrediction.isConsistent (alpha := SmbhEntropyDominanceTest) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) := by
  have hdS := cosmic_horizon_dS_log10_in_unit_band
  refine ⟨?_, ?_, ?_, ?_,
    smbhEntropyDominanceTest_consistent,
    cosmicHorizonBoussoBoundTest_consistent⟩
  · simp [smbh_entropy_dominance_fraction]; norm_num
  · intro x hx
    simp only [Measurement.interval, smbh_entropy_dominance_fraction, Set.mem_Icc] at hx ⊢
    constructor <;> linarith
  · simp [smbh_entropy_dominance_fraction, Set.mem_Icc]; norm_num
  · simp only [Set.mem_Icc] at hdS ⊢
    simp only [universe_entropy_egan_lineweaver_log10]
    constructor <;> linarith

theorem bousso_w15_horizon_area_entropy_ratio_and_bekenstein_matches_derived :
    (∀ M : ℝ, schwarzschildHorizonArea M = 4 * bekensteinHawkingEntropy M) ∧
    (∀ M : ℝ, schwarzschildHorizonArea M = 16 * Real.pi * M ^ 2) ∧
    (∀ M : ℝ, M ≠ 0 →
      bekensteinHawkingEntropy M / schwarzschildHorizonArea M =
        (schwarzschild_bousso_saturation_ratio.value : ℝ) / 4) ∧
    schwarzschildRadius (sgrA_mass.value : ℝ) = 83 / 10 ∧
    universe_entropy_egan_lineweaver_log10.consistentWith
      (Set.Icc (10419 / 100 : ℝ) (10479 / 100)) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyEganLineweaverTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, universeEntropyEganLineweaverTest_consistent⟩
  · intro M
    unfold schwarzschildHorizonArea schwarzschildRadius bekensteinHawkingEntropy
    ring
  · intro M
    unfold schwarzschildHorizonArea schwarzschildRadius
    ring
  · intro M hM
    have hsat := schwarzschild_bousso_saturation_ratio_matches_derived M hM
    rw [hsat]
    ring
  · unfold schwarzschildRadius
    simp [sgrA_mass]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [universe_entropy_egan_lineweaver_log10]
    norm_num

theorem bousso_w15_dS_horizon_area_and_worst_corner_margin_matches_derived :
    4 * dS_entropy 1 measuredLambdaPlanck = 12 * Real.pi / measuredLambdaPlanck ∧
    (4 * (10 : ℝ) ^ 122 ≤ 4 * dS_entropy 1 measuredLambdaPlanck ∧
      4 * dS_entropy 1 measuredLambdaPlanck ≤ 4 * (10 : ℝ) ^ 123) ∧
    ((cosmic_horizon_bousso_bound_log10.value : ℝ) -
        (cosmic_horizon_bousso_bound_log10.uncertainty : ℝ)) -
      ((universe_entropy_egan_lineweaver_log10.value : ℝ) +
        (universe_entropy_egan_lineweaver_log10.uncertainty : ℝ)) = 1752 / 100 ∧
    cosmic_horizon_bousso_bound_log10.consistentWith
      (Set.Icc (12231 / 100 : ℝ) (12251 / 100)) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) := by
  have hdS := dS_entropy_measured_bracket_tight
  refine ⟨?_, ?_, ?_, ?_, cosmicHorizonBoussoBoundTest_consistent⟩
  · unfold dS_entropy
    ring
  · exact ⟨by linarith [hdS.1], by linarith [hdS.2]⟩
  · simp [cosmic_horizon_bousso_bound_log10, universe_entropy_egan_lineweaver_log10]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [cosmic_horizon_bousso_bound_log10]
    norm_num

assert_pure_kernel schwarzschild_bousso_saturation_ratio_matches_derived
assert_pure_kernel cosmic_horizon_bousso_bound_log10_matches_derived
assert_pure_kernel cosmic_horizon_bousso_bound_log10_matches_derived_tight
assert_pure_kernel bousso_bekenstein_astro_smbh_saturation_matches_derived
assert_pure_kernel bousso_universe_entropy_headroom_matches_derived
assert_pure_kernel bousso_hawking_merger_superadditivity_and_scaling_matches_derived
assert_pure_kernel bousso_smbh_non_bh_complement_and_dS_gap_matches_derived
assert_pure_kernel bousso_w15_horizon_area_entropy_ratio_and_bekenstein_matches_derived
assert_pure_kernel bousso_w15_dS_horizon_area_and_worst_corner_margin_matches_derived

theorem bousso_s997_dS_entropy_lambda_product_and_decade_ratio_matches_derived :
    (∀ G Λ : ℝ, G ≠ 0 → Λ ≠ 0 → G * Λ * dS_entropy G Λ = 3 * Real.pi) ∧
    measuredLambdaPlanck * dS_entropy 1 measuredLambdaPlanck = 3 * Real.pi ∧
    (universe_entropy_egan_lineweaver_log10.value : ℝ) /
      (cosmic_horizon_bousso_bound_log10.value : ℝ) = 10449 / 12241 ∧
    (universe_entropy_egan_lineweaver_log10.value : ℝ) /
      (cosmic_horizon_bousso_bound_log10.value : ℝ) ∈
      Set.Icc (853 / 1000 : ℝ) (854 / 1000) ∧
    ((cosmic_horizon_bousso_bound_log10.value : ℝ) -
      (universe_entropy_egan_lineweaver_log10.value : ℝ)) /
      (cosmic_horizon_bousso_bound_log10.value : ℝ) ∈
      Set.Icc (146 / 1000 : ℝ) (147 / 1000) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyEganLineweaverTest) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    universeEntropyEganLineweaverTest_consistent, cosmicHorizonBoussoBoundTest_consistent⟩
  · intro G Λ hG hΛ
    unfold dS_entropy
    have hGΛ : G * Λ ≠ 0 := mul_ne_zero hG hΛ
    exact mul_div_cancel₀ (3 * Real.pi) hGΛ
  · unfold dS_entropy
    rw [one_mul]
    have hΛ : measuredLambdaPlanck ≠ 0 := by
      unfold measuredLambdaPlanck
      positivity
    exact mul_div_cancel₀ (3 * Real.pi) hΛ
  · simp only [universe_entropy_egan_lineweaver_log10, cosmic_horizon_bousso_bound_log10]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    simp only [universe_entropy_egan_lineweaver_log10, cosmic_horizon_bousso_bound_log10]
    constructor <;> push_cast <;> norm_num
  · rw [Set.mem_Icc]
    simp only [universe_entropy_egan_lineweaver_log10, cosmic_horizon_bousso_bound_log10]
    constructor <;> push_cast <;> norm_num

theorem bousso_s997_smbh_to_non_bh_dominance_odds_and_interval_enclosure_matches_derived :
    (∀ f : ℝ, f ≠ 1 → 1 + f / (1 - f) = 1 / (1 - f)) ∧
    (smbh_entropy_dominance_fraction.value : ℝ) /
      (1 - (smbh_entropy_dominance_fraction.value : ℝ)) = 993 / 7 ∧
    (smbh_entropy_dominance_fraction.value : ℝ) /
      (1 - (smbh_entropy_dominance_fraction.value : ℝ)) ∈
      Set.Icc (1418 / 10 : ℝ) (1419 / 10) ∧
    (∀ f ∈ smbh_entropy_dominance_fraction.interval,
      1 - f ∈ Set.Icc (2 / 1000 : ℝ) (12 / 1000) ∧
      f * (schwarzschild_bousso_saturation_ratio.value : ℝ) ∈
        Set.Icc (988 / 1000 : ℝ) (998 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := SmbhEntropyDominanceTest) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    smbhEntropyDominanceTest_consistent, schwarzschildBoussoSaturationTest_consistent⟩
  · intro f hf
    have h1f : 1 - f ≠ 0 := sub_ne_zero.mpr (Ne.symm hf)
    calc 1 + f / (1 - f)
      _ = (1 - f) / (1 - f) + f / (1 - f) := by rw [div_self h1f]
      _ = ((1 - f) + f) / (1 - f) := by rw [← add_div]
      _ = 1 / (1 - f) := by ring
  · simp only [smbh_entropy_dominance_fraction]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    simp only [smbh_entropy_dominance_fraction]
    constructor <;> push_cast <;> norm_num
  · intro f hf
    rw [Measurement.interval, Set.mem_Icc] at hf
    simp only [smbh_entropy_dominance_fraction, schwarzschild_bousso_saturation_ratio] at hf ⊢
    push_cast at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc]
      constructor <;> linarith [hf.1, hf.2]
    · rw [Set.mem_Icc]
      constructor <;> linarith [hf.1, hf.2]

assert_pure_kernel bousso_s997_dS_entropy_lambda_product_and_decade_ratio_matches_derived
assert_pure_kernel bousso_s997_smbh_to_non_bh_dominance_odds_and_interval_enclosure_matches_derived

theorem bousso_s1001_dS_entropy_scaling_and_log10_midpoint_matches_derived :
    (∀ k G Λ : ℝ, dS_entropy G (k * Λ) = (1 / k) * dS_entropy G Λ) ∧
    (∀ G Λ₁ Λ₂ : ℝ, G ≠ 0 → Λ₁ ≠ 0 → Λ₂ ≠ 0 →
      dS_entropy G Λ₁ - dS_entropy G Λ₂ = 3 * Real.pi * (Λ₂ - Λ₁) / (G * Λ₁ * Λ₂)) ∧
    ((cosmic_horizon_bousso_bound_log10.value : ℝ) +
      (universe_entropy_egan_lineweaver_log10.value : ℝ)) / 2 = 2269 / 20 ∧
    (∀ x ∈ universe_entropy_egan_lineweaver_log10.interval,
      ∀ y ∈ cosmic_horizon_bousso_bound_log10.interval,
        (x + y) / 2 ∈ Set.Icc (11325 / 100 : ℝ) (11365 / 100)) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyEganLineweaverTest) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    universeEntropyEganLineweaverTest_consistent, cosmicHorizonBoussoBoundTest_consistent⟩
  · intro k G Λ
    unfold dS_entropy
    ring
  · intro G Λ₁ Λ₂ hG hΛ₁ hΛ₂
    unfold dS_entropy
    have hGΛ₁ : G * Λ₁ ≠ 0 := mul_ne_zero hG hΛ₁
    have hGΛ₂ : G * Λ₂ ≠ 0 := mul_ne_zero hG hΛ₂
    rw [div_sub_div _ _ hGΛ₁ hGΛ₂]
    calc (3 * Real.pi * (G * Λ₂) - G * Λ₁ * (3 * Real.pi)) / (G * Λ₁ * (G * Λ₂))
      _ = G * (3 * Real.pi * (Λ₂ - Λ₁)) / (G * (G * Λ₁ * Λ₂)) := by ring
      _ = 3 * Real.pi * (Λ₂ - Λ₁) / (G * Λ₁ * Λ₂) :=
        mul_div_mul_left (3 * Real.pi * (Λ₂ - Λ₁)) (G * Λ₁ * Λ₂) hG
  · simp only [cosmic_horizon_bousso_bound_log10, universe_entropy_egan_lineweaver_log10]
    push_cast
    norm_num
  · intro x hx y hy
    rw [Measurement.interval, Set.mem_Icc] at hx hy
    simp only [universe_entropy_egan_lineweaver_log10] at hx
    simp only [cosmic_horizon_bousso_bound_log10] at hy
    rw [Set.mem_Icc]
    push_cast at hx hy
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem bousso_s1001_bekenstein_linear_energy_additivity_and_smbh_excess_matches_derived :
    (∀ R E₁ E₂ : ℝ,
      bekensteinBound R (E₁ + E₂) = bekensteinBound R E₁ + bekensteinBound R E₂) ∧
    (∀ R₁ R₂ E : ℝ,
      bekensteinBound (R₁ + R₂) E = bekensteinBound R₁ E + bekensteinBound R₂ E) ∧
    (smbh_entropy_dominance_fraction.value : ℝ) -
      (1 - (smbh_entropy_dominance_fraction.value : ℝ)) = 493 / 500 ∧
    (∀ f ∈ smbh_entropy_dominance_fraction.interval,
      f - (1 - f) ∈ Set.Icc (976 / 1000 : ℝ) (996 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := SmbhEntropyDominanceTest) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    smbhEntropyDominanceTest_consistent, schwarzschildBoussoSaturationTest_consistent⟩
  · intro R E₁ E₂
    unfold bekensteinBound
    ring
  · intro R₁ R₂ E
    unfold bekensteinBound
    ring
  · simp only [smbh_entropy_dominance_fraction]
    push_cast
    norm_num
  · intro f hf
    rw [Measurement.interval, Set.mem_Icc] at hf
    simp only [smbh_entropy_dominance_fraction] at hf
    rw [Set.mem_Icc]
    push_cast at hf
    constructor <;> linarith [hf.1, hf.2]

assert_pure_kernel bousso_s1001_dS_entropy_scaling_and_log10_midpoint_matches_derived
assert_pure_kernel bousso_s1001_bekenstein_linear_energy_additivity_and_smbh_excess_matches_derived

theorem bousso_s1006_bekenstein_difference_and_three_body_hawking_merger_matches_derived :
    (∀ M₁ M₂ M₃ : ℝ,
      bekensteinHawkingEntropy (M₁ + M₂ + M₃) -
        (bekensteinHawkingEntropy M₁ + bekensteinHawkingEntropy M₂ + bekensteinHawkingEntropy M₃) =
        8 * Real.pi * (M₁ * M₂ + M₂ * M₃ + M₃ * M₁)) ∧
    bekensteinHawkingEntropy (1 + 1 + 1) /
      (bekensteinHawkingEntropy 1 + bekensteinHawkingEntropy 1 + bekensteinHawkingEntropy 1) =
      3 * (schwarzschild_bousso_saturation_ratio.value : ℝ) ∧
    (∀ x ∈ universe_entropy_egan_lineweaver_log10.interval,
      ∀ y ∈ cosmic_horizon_bousso_bound_log10.interval,
        y - x ∈ Set.Icc (1752 / 100 : ℝ) (1832 / 100)) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyEganLineweaverTest) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) := by
  refine ⟨?_, ?_, ?_,
    schwarzschildBoussoSaturationTest_consistent,
    universeEntropyEganLineweaverTest_consistent,
    cosmicHorizonBoussoBoundTest_consistent⟩
  · intro M₁ M₂ M₃
    unfold bekensteinHawkingEntropy
    ring
  · unfold bekensteinHawkingEntropy
    rw [schwarzschild_bousso_saturation_ratio_value]
    have hpi : (12 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    calc 4 * Real.pi * (1 + 1 + 1 : ℝ) ^ 2 /
          (4 * Real.pi * 1 ^ 2 + 4 * Real.pi * 1 ^ 2 + 4 * Real.pi * 1 ^ 2)
        = 3 * (12 * Real.pi) / (12 * Real.pi) := by ring
      _ = 3 * 1 := by rw [mul_div_assoc, div_self hpi]
  · intro x hx y hy
    simp only [Measurement.interval, universe_entropy_egan_lineweaver_log10,
      cosmic_horizon_bousso_bound_log10, Set.mem_Icc] at hx hy ⊢
    push_cast at hx hy
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem bousso_s1006_dS_harmonic_mean_and_smbh_quadratic_partition_matches_derived :
    (∀ G Λ₁ Λ₂ : ℝ, G ≠ 0 → Λ₁ ≠ 0 → Λ₂ ≠ 0 →
      (dS_entropy G Λ₁ + dS_entropy G Λ₂) / 2 =
        3 * Real.pi * (Λ₁ + Λ₂) / (2 * G * Λ₁ * Λ₂)) ∧
    (∀ f : ℝ, f ^ 2 - (1 - f) ^ 2 = 2 * f - 1) ∧
    (smbh_entropy_dominance_fraction.value : ℝ) ^ 2 -
      (1 - (smbh_entropy_dominance_fraction.value : ℝ)) ^ 2 = 493 / 500 ∧
    (smbh_entropy_dominance_fraction.value : ℝ) ^ 2 +
      (1 - (smbh_entropy_dominance_fraction.value : ℝ)) ^ 2 = 493049 / 500000 ∧
    (∀ f ∈ smbh_entropy_dominance_fraction.interval,
      f ^ 2 - (1 - f) ^ 2 ∈ Set.Icc (976 / 1000 : ℝ) (996 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := SmbhEntropyDominanceTest) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) := by
  have hsq : ∀ f : ℝ, f ^ 2 - (1 - f) ^ 2 = 2 * f - 1 := fun f => by ring
  refine ⟨?_, hsq, ?_, ?_, ?_,
    smbhEntropyDominanceTest_consistent, cosmicHorizonBoussoBoundTest_consistent⟩
  · intro G Λ₁ Λ₂ hG hΛ₁ hΛ₂
    unfold dS_entropy
    have hGΛ₁ : G * Λ₁ ≠ 0 := mul_ne_zero hG hΛ₁
    have hGΛ₂ : G * Λ₂ ≠ 0 := mul_ne_zero hG hΛ₂
    rw [div_add_div _ _ hGΛ₁ hGΛ₂, div_div]
    calc (3 * Real.pi * (G * Λ₂) + G * Λ₁ * (3 * Real.pi)) / (G * Λ₁ * (G * Λ₂) * 2)
      _ = G * (3 * Real.pi * (Λ₁ + Λ₂)) / (G * (2 * G * Λ₁ * Λ₂)) := by ring
      _ = 3 * Real.pi * (Λ₁ + Λ₂) / (2 * G * Λ₁ * Λ₂) :=
        mul_div_mul_left (3 * Real.pi * (Λ₁ + Λ₂)) (2 * G * Λ₁ * Λ₂) hG
  · simp [smbh_entropy_dominance_fraction]; norm_num
  · simp [smbh_entropy_dominance_fraction]; norm_num
  · intro f hf
    rw [hsq f]
    simp only [Measurement.interval, smbh_entropy_dominance_fraction, Set.mem_Icc] at hf ⊢
    push_cast at hf
    constructor <;> linarith [hf.1, hf.2]

assert_pure_kernel bousso_s1006_bekenstein_difference_and_three_body_hawking_merger_matches_derived
assert_pure_kernel bousso_s1006_dS_harmonic_mean_and_smbh_quadratic_partition_matches_derived

theorem bousso_w32_horizon_diff_matches_derived :
    (∀ M₁ M₂ : ℝ,
      schwarzschildHorizonArea M₁ - schwarzschildHorizonArea M₂ =
        16 * Real.pi * (M₁ - M₂) * (M₁ + M₂) ∧
      bekensteinHawkingEntropy M₁ - bekensteinHawkingEntropy M₂ =
        4 * Real.pi * (M₁ - M₂) * (M₁ + M₂)) ∧
    bekensteinHawkingEntropy (1 + 1 + 1 + 1) / (4 * bekensteinHawkingEntropy 1) =
      4 * (schwarzschild_bousso_saturation_ratio.value : ℝ) ∧
    (∀ x ∈ universe_entropy_egan_lineweaver_log10.interval,
      x / 100 ∈ Set.Icc (10419 / 10000 : ℝ) (10479 / 10000)) ∧
    (∀ y ∈ cosmic_horizon_bousso_bound_log10.interval,
      y / 100 ∈ Set.Icc (12231 / 10000 : ℝ) (12251 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyEganLineweaverTest) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    schwarzschildBoussoSaturationTest_consistent,
    universeEntropyEganLineweaverTest_consistent,
    cosmicHorizonBoussoBoundTest_consistent⟩
  · intro M₁ M₂
    unfold schwarzschildHorizonArea schwarzschildRadius bekensteinHawkingEntropy
    exact ⟨by ring, by ring⟩
  · unfold bekensteinHawkingEntropy
    rw [schwarzschild_bousso_saturation_ratio_value]
    have hpi : (16 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    calc 4 * Real.pi * (1 + 1 + 1 + 1 : ℝ) ^ 2 / (4 * (4 * Real.pi * 1 ^ 2))
        = 4 * (16 * Real.pi) / (16 * Real.pi) := by ring
      _ = 4 * 1 := by rw [mul_div_assoc, div_self hpi]
  · intro x hx
    simp only [Measurement.interval, universe_entropy_egan_lineweaver_log10, Set.mem_Icc] at hx ⊢
    push_cast at hx
    constructor <;> linarith [hx.1, hx.2]
  · intro y hy
    simp only [Measurement.interval, cosmic_horizon_bousso_bound_log10, Set.mem_Icc] at hy ⊢
    push_cast at hy
    constructor <;> linarith [hy.1, hy.2]

theorem bousso_w32_radius_scale_matches_derived :
    (∀ a b R E : ℝ, bekensteinBound (a * R) (b * E) = a * b * bekensteinBound R E) ∧
    (∀ M₁ M₂ : ℝ, schwarzschildRadius (M₁ + M₂) = schwarzschildRadius M₁ + schwarzschildRadius M₂) ∧
    schwarzschildRadius (m87_mass.value : ℝ) = 13 ∧
    schwarzschildRadius (m87_mass.value : ℝ) / schwarzschildRadius (sgrA_mass.value : ℝ) = 130 / 83 ∧
    (∀ f ∈ smbh_entropy_dominance_fraction.interval,
      (1 - f) / 2 ∈ Set.Icc (1 / 1000 : ℝ) (6 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := SmbhEntropyDominanceTest) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) := by
  refine ⟨fun a b R E => by unfold bekensteinBound; ring,
    fun M₁ M₂ => by unfold schwarzschildRadius; ring,
    by unfold schwarzschildRadius; simp [m87_mass]; norm_num,
    by unfold schwarzschildRadius; simp [m87_mass, sgrA_mass]; norm_num,
    ?_,
    smbhEntropyDominanceTest_consistent,
    schwarzschildBoussoSaturationTest_consistent⟩
  intro f hf
  simp only [Measurement.interval, smbh_entropy_dominance_fraction, Set.mem_Icc] at hf ⊢
  push_cast at hf
  constructor <;> linarith [hf.1, hf.2]

assert_pure_kernel bousso_w32_horizon_diff_matches_derived
assert_pure_kernel bousso_w32_radius_scale_matches_derived

end PhysProof
