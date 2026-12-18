import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Physics.CondensedMatter.JosephsonRelation

/-! Spectral Test — Hydrogen spectral line validation -- Rydberg formula predictions vs CODATA measurements. -/

set_option linter.style.longLine false
namespace PhysProof

def rydbergFrequency : Measurement where
  experimentName := "Rydberg frequency R_inf * c (CODATA 2018)"
  source := "CODATA 2018, Tiesinga et al., Rev. Mod. Phys. 93, 025010 (2021)"
  doi := "10.1103/RevModPhys.93.025010"
  year := 2018
  value := 3289841960250800
  uncertainty := 6400
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def rydbergFrequency_codata2022 : Measurement where
  experimentName := "Rydberg frequency R_inf * c (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 3289841960250000
  uncertainty := 3600
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

theorem rydbergFrequency_codata2018_codata2022_epoch_consistent :
    ¬ rydbergFrequency.disjointFrom rydbergFrequency_codata2022 :=
  fun hd => Measurement.no_common_value_of_disjoint _ _ hd
    ⟨3289841960250000,
     by simp [Measurement.interval, rydbergFrequency]; constructor <;> norm_num,
     by simp [Measurement.interval, rydbergFrequency_codata2022]⟩

def hydrogen_1s_2s : Measurement where
  experimentName := "Hydrogen 1S-2S transition (Matveev 2013)"
  source := "Matveev et al., Phys. Rev. Lett. 110, 230801 (2013)"
  doi := "10.1103/PhysRevLett.110.230801"
  year := 2013
  value := 2466061413187018
  uncertainty := 11
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

theorem spectral_measurements_dimension_frequency :
    rydbergFrequency.dimension = Dimension.frequency ∧
    hydrogen_1s_2s.dimension = Dimension.frequency := ⟨rfl, rfl⟩

def rydbergTransition (R_inf_freq : ℚ) (n1 n2 : ℕ) (_hn1 : 0 < n1) (_hn2 : 0 < n2) : ℚ :=
  R_inf_freq * ((1 : ℚ) / (n1 : ℚ) ^ 2 - (1 : ℚ) / (n2 : ℚ) ^ 2)

theorem energy_ratio (n1 n2 : ℕ) (hn1 : (n1 : ℚ) ≠ 0) (hn2 : (n2 : ℚ) ≠ 0)
    (R_inf : ℚ) (hR : R_inf ≠ 0) :
    (-R_inf / (n2 : ℚ) ^ 2) / (-R_inf / (n1 : ℚ) ^ 2) = ((n1 : ℚ) / n2) ^ 2 := by
  field_simp

theorem energy_ratio_1s_2s : ((1 : ℚ) / 2) ^ 2 = 1 / 4 := by norm_num

theorem transition_1s_2s_fraction (R_inf_freq : ℚ) :
    R_inf_freq * ((1 : ℚ) / 1 ^ 2 - (1 : ℚ) / 2 ^ 2) = R_inf_freq * 3 / 4 := by
  ring

theorem rydbergTransition_1s_2s (R_inf_freq : ℚ) :
    rydbergTransition R_inf_freq 1 2 (by norm_num) (by norm_num) = R_inf_freq * 3 / 4 := by
  simp [rydbergTransition]
  ring

def rydbergPrediction_1s_2s : ℚ := rydbergFrequency.value * 3 / 4

theorem rydbergPrediction_1s_2s_val :
    rydbergPrediction_1s_2s = 2467381470188100 := by
  simp [rydbergPrediction_1s_2s, rydbergFrequency]
  norm_num

theorem hydrogen_1s_2s_consistent_with_rydberg :
    hydrogen_1s_2s.consistentWith (Set.Icc (2465000000000000 : ℝ) 2468000000000000) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [hydrogen_1s_2s]; norm_num)
    (by simp [hydrogen_1s_2s]; norm_num)

theorem rydbergPrediction_in_interval :
    (rydbergPrediction_1s_2s : ℝ) ∈ Set.Icc (2465000000000000 : ℝ) 2468000000000000 := by
  constructor
  · simp [rydbergPrediction_1s_2s, rydbergFrequency]; norm_num
  · simp [rydbergPrediction_1s_2s, rydbergFrequency]; norm_num

theorem measured_to_predicted_ratio :
    (hydrogen_1s_2s.value : ℚ) / rydbergPrediction_1s_2s =
    2466061413187018 / 2467381470188100 := by
  simp [hydrogen_1s_2s, rydbergPrediction_1s_2s, rydbergFrequency]
  norm_num

theorem measured_to_predicted_ratio_bounds :
    (999 : ℚ) / 1000 < hydrogen_1s_2s.value / rydbergPrediction_1s_2s ∧
    hydrogen_1s_2s.value / rydbergPrediction_1s_2s < 1 := by
  simp [hydrogen_1s_2s, rydbergPrediction_1s_2s, rydbergFrequency]
  constructor <;> norm_num

theorem wrong_ratio_falsified (T : Prop)
    (hT : T → ((1 : ℚ) / 2) ^ 2 ≠ 1 / 4) : ¬ T := by
  intro h
  exact absurd energy_ratio_1s_2s (hT h)

theorem rydberg_inconsistent_theory_falsified (T : Prop)
    (hT : T → ¬ hydrogen_1s_2s.consistentWith
      (Set.Icc (2465000000000000 : ℝ) 2468000000000000)) : ¬ T := by
  intro h
  exact absurd hydrogen_1s_2s_consistent_with_rydberg (hT h)

theorem hydrogen_1s_2s_consistent_below_2470THz :
    hydrogen_1s_2s.consistentWith (Set.Icc (0 : ℝ) 2470000000000000) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [hydrogen_1s_2s]; norm_num)
    (by simp [hydrogen_1s_2s]; norm_num)

theorem high_frequency_theory_falsified (T : Prop)
    (hT : T → ¬ hydrogen_1s_2s.consistentWith (Set.Icc (0 : ℝ) 2470000000000000)) :
    ¬ T := by
  intro h
  exact absurd hydrogen_1s_2s_consistent_below_2470THz (hT h)

inductive Hydrogen1S2STest : Type

noncomputable instance : TestablePrediction Hydrogen1S2STest where
  theoreticalBound := Set.Icc 2465000000000000 2468000000000000
  measurement := hydrogen_1s_2s

theorem hydrogen1S2STest_consistent :
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) :=
  hydrogen_1s_2s_consistent_with_rydberg

def eOverH_HzPerEV : ℚ := 1602176634 * 10 ^ 14 / 662607015

theorem rydbergFrequency_matches_derived :
    (136056 : ℚ) / 10000 * eOverH_HzPerEV < rydbergFrequency.value ∧
    rydbergFrequency.value < (136058 : ℚ) / 10000 * eOverH_HzPerEV ∧
    ((136056 : ℚ) / 10000 < rydbergEnergy_derived_eV ∧
      rydbergEnergy_derived_eV < (136058 : ℚ) / 10000) ∧
    |rydbergEnergy_derived_eV * eOverH_HzPerEV - rydbergFrequency.value| <
      25 * 10 ^ 9 := by
  refine ⟨?_, ?_, rydbergEnergy_derived_consistent, ?_⟩
  · unfold eOverH_HzPerEV
    simp only [rydbergFrequency]
    norm_num
  · unfold eOverH_HzPerEV
    simp only [rydbergFrequency]
    norm_num
  · unfold eOverH_HzPerEV rydbergEnergy_derived_eV
    simp only [rydbergFrequency, alpha_inverse_codata2022, electron_mass_mev]
    rw [abs_lt]
    constructor <;> norm_num

theorem rydberg_mInverse_c_exact_gap :
    rydbergFrequency.value - rydberg_constant.value * 299792458 =
      409220047 / 500000 := by
  simp only [rydbergFrequency, rydberg_constant]
  norm_num

theorem rydberg_mInverse_c_within_sigma :
    |rydbergFrequency.value - rydberg_constant.value * 299792458| <
      rydbergFrequency.uncertainty := by
  rw [rydberg_mInverse_c_exact_gap]
  simp only [rydbergFrequency]
  rw [abs_lt]
  constructor <;> norm_num

theorem eOverH_josephson_exact_wire :
    ((eOverH_HzPerEV : ℚ) : ℝ) * 2 = josephsonConstantGHzPerVolt * 10 ^ 9 := by
  unfold eOverH_HzPerEV josephsonConstantGHzPerVolt
  push_cast
  norm_num

def reducedMassPrediction_1s_2s : ℚ :=
  rydbergPrediction_1s_2s * proton_electron_mass_ratio.value /
    (proton_electron_mass_ratio.value + 1)

theorem reduced_mass_residual_bracket :
    (15 * 10 ^ 9 : ℚ) < hydrogen_1s_2s.value - reducedMassPrediction_1s_2s ∧
    hydrogen_1s_2s.value - reducedMassPrediction_1s_2s < 30 * 10 ^ 9 := by
  simp only [reducedMassPrediction_1s_2s, rydbergPrediction_1s_2s, hydrogen_1s_2s,
    rydbergFrequency, proton_electron_mass_ratio]
  constructor <;> norm_num

theorem qed_residual_not_nuclear_mass :
    (22 * 10 ^ 9 : ℚ) < hydrogen_1s_2s.value - reducedMassPrediction_1s_2s ∧
    hydrogen_1s_2s.value - reducedMassPrediction_1s_2s < 24 * 10 ^ 9 := by
  simp only [reducedMassPrediction_1s_2s, rydbergPrediction_1s_2s, hydrogen_1s_2s,
    rydbergFrequency, proton_electron_mass_ratio]
  constructor <;> norm_num

theorem spectral_val_reduced_mass_1s_2s_matches_derived :
    rydbergTransition rydbergFrequency.value 1 2 (by norm_num) (by norm_num) =
      rydbergPrediction_1s_2s ∧
    ((22 * 10 ^ 9 : ℚ) < hydrogen_1s_2s.value - reducedMassPrediction_1s_2s ∧
     hydrogen_1s_2s.value - reducedMassPrediction_1s_2s < 24 * 10 ^ 9) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) :=
  ⟨rydbergTransition_1s_2s rydbergFrequency.value,
   qed_residual_not_nuclear_mass,
   hydrogen1S2STest_consistent⟩

assert_pure_kernel spectral_val_reduced_mass_1s_2s_matches_derived

theorem spectral_val_rydberg_josephson_matches_derived :
    rydbergFrequency.value - rydberg_constant.value * 299792458 =
      409220047 / 500000 ∧
    |rydbergFrequency.value - rydberg_constant.value * 299792458| <
      rydbergFrequency.uncertainty ∧
    ((eOverH_HzPerEV : ℚ) : ℝ) * 2 = josephsonConstantGHzPerVolt * 10 ^ 9 :=
  ⟨rydberg_mInverse_c_exact_gap,
   rydberg_mInverse_c_within_sigma,
   eOverH_josephson_exact_wire⟩

assert_pure_kernel spectral_val_rydberg_josephson_matches_derived

example :
    ((eOverH_HzPerEV : ℚ) : ℝ) * 2 = josephsonConstantGHzPerVolt * 10 ^ 9 :=
  spectral_val_rydberg_josephson_matches_derived.2.2

theorem spec_w7_bohr_ratio_and_1s_2s_fraction_matches_derived :
    (-rydbergFrequency.value / (2 : ℚ) ^ 2) / (-rydbergFrequency.value / (1 : ℚ) ^ 2) = 1 / 4 ∧
    rydbergTransition rydbergFrequency.value 1 2 (by norm_num) (by norm_num) =
      rydbergPrediction_1s_2s ∧
    ((999 : ℚ) / 1000 < hydrogen_1s_2s.value / rydbergPrediction_1s_2s ∧
     hydrogen_1s_2s.value / rydbergPrediction_1s_2s < 1) ∧
    (rydbergPrediction_1s_2s : ℝ) ∈ Set.Icc (2465000000000000 : ℝ) 2468000000000000 ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, rydbergTransition_1s_2s rydbergFrequency.value,
          measured_to_predicted_ratio_bounds, rydbergPrediction_in_interval,
          hydrogen1S2STest_consistent⟩
  exact (energy_ratio 1 2 (by norm_num) (by norm_num)
    rydbergFrequency.value (by norm_num [rydbergFrequency])).trans (by norm_num)

assert_pure_kernel spec_w7_bohr_ratio_and_1s_2s_fraction_matches_derived

theorem spec_w7_reduced_mass_and_rydberg_energy_matches_derived :
    rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s =
      rydbergPrediction_1s_2s / (proton_electron_mass_ratio.value + 1) ∧
    ((136056 : ℚ) / 10000 * eOverH_HzPerEV < rydbergFrequency.value ∧
     rydbergFrequency.value < (136058 : ℚ) / 10000 * eOverH_HzPerEV) ∧
    ((15 * 10 ^ 9 : ℚ) < hydrogen_1s_2s.value - reducedMassPrediction_1s_2s ∧
     hydrogen_1s_2s.value - reducedMassPrediction_1s_2s < 30 * 10 ^ 9) ∧
    hydrogen_1s_2s.consistentWith (Set.Icc (0 : ℝ) 2470000000000000) := by
  refine ⟨?_, ⟨rydbergFrequency_matches_derived.1, rydbergFrequency_matches_derived.2.1⟩,
          reduced_mass_residual_bracket, hydrogen_1s_2s_consistent_below_2470THz⟩
  unfold reducedMassPrediction_1s_2s
  have h : proton_electron_mass_ratio.value + 1 ≠ 0 := by
    norm_num [proton_electron_mass_ratio]
  field_simp
  ring

assert_pure_kernel spec_w7_reduced_mass_and_rydberg_energy_matches_derived

example :
    rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s =
      rydbergPrediction_1s_2s / (proton_electron_mass_ratio.value + 1) :=
  spec_w7_reduced_mass_and_rydberg_energy_matches_derived.1

theorem spec_s990_balmer_series_additivity_and_1s_3s_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 1 2 (by norm_num) (by norm_num) +
        rydbergTransition R 2 3 (by norm_num) (by norm_num) =
      rydbergTransition R 1 3 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 2 3 (by norm_num) (by norm_num) =
      (5 / 27 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    rydbergTransition rydbergFrequency.value 1 3 (by norm_num) (by norm_num) =
      (32 / 27 : ℚ) * rydbergPrediction_1s_2s ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, ?_, ?_, hydrogen1S2STest_consistent⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · unfold rydbergTransition rydbergPrediction_1s_2s
    norm_num
    ring

assert_pure_kernel spec_s990_balmer_series_additivity_and_1s_3s_matches_derived

theorem spec_s990_naive_vs_reduced_mass_residual_ratio_matches_derived :
    rydbergPrediction_1s_2s - hydrogen_1s_2s.value = 1320057001082 ∧
    57 * (hydrogen_1s_2s.value - reducedMassPrediction_1s_2s) <
      rydbergPrediction_1s_2s - hydrogen_1s_2s.value ∧
    rydbergPrediction_1s_2s - hydrogen_1s_2s.value <
      58 * (hydrogen_1s_2s.value - reducedMassPrediction_1s_2s) ∧
    (22 * 10 ^ 9 < hydrogen_1s_2s.value - reducedMassPrediction_1s_2s ∧
     hydrogen_1s_2s.value - reducedMassPrediction_1s_2s < 24 * 10 ^ 9) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, ?_, ?_, qed_residual_not_nuclear_mass, hydrogen1S2STest_consistent⟩
  · unfold rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, hydrogen_1s_2s]
  · unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, hydrogen_1s_2s, proton_electron_mass_ratio]
  · unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, hydrogen_1s_2s, proton_electron_mass_ratio]

assert_pure_kernel spec_s990_naive_vs_reduced_mass_residual_ratio_matches_derived

theorem spec_s994_lyman_balmer_paschen_cascade_and_ratios_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 1 2 (by norm_num) (by norm_num) +
        rydbergTransition R 2 3 (by norm_num) (by norm_num) +
        rydbergTransition R 3 4 (by norm_num) (by norm_num) =
      rydbergTransition R 1 4 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 1 4 (by norm_num) (by norm_num) =
        (5 / 4 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 2 4 (by norm_num) (by norm_num) =
        (1 / 4 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, ?_, ?_, hydrogen1S2STest_consistent⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring

assert_pure_kernel spec_s994_lyman_balmer_paschen_cascade_and_ratios_matches_derived

theorem spec_s994_recoil_shift_decomposition_and_sub_10hz_precision_matches_derived :
    (rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s) -
      (hydrogen_1s_2s.value - reducedMassPrediction_1s_2s) =
      rydbergPrediction_1s_2s - hydrogen_1s_2s.value ∧
    (1343 * 10 ^ 9 : ℚ) < rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s ∧
    rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s < 1344 * 10 ^ 9 ∧
    20 * 10 ^ 8 * hydrogen_1s_2s.uncertainty <
      hydrogen_1s_2s.value - reducedMassPrediction_1s_2s ∧
    hydrogen_1s_2s.value - reducedMassPrediction_1s_2s <
      21 * 10 ^ 8 * hydrogen_1s_2s.uncertainty ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨by ring, ?_, ?_, ?_, ?_, hydrogen1S2STest_consistent⟩
  · unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, proton_electron_mass_ratio]
  · unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, proton_electron_mass_ratio]
  · unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, hydrogen_1s_2s, proton_electron_mass_ratio]
  · unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, hydrogen_1s_2s, proton_electron_mass_ratio]

assert_pure_kernel spec_s994_recoil_shift_decomposition_and_sub_10hz_precision_matches_derived

theorem spec_s998_brackett_series_cascade_and_1s_5s_ratios_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 1 2 (by norm_num) (by norm_num) +
        rydbergTransition R 2 3 (by norm_num) (by norm_num) +
        rydbergTransition R 3 4 (by norm_num) (by norm_num) +
        rydbergTransition R 4 5 (by norm_num) (by norm_num) =
      rydbergTransition R 1 5 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 1 5 (by norm_num) (by norm_num) =
        (32 / 25 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 4 5 (by norm_num) (by norm_num) =
        (3 / 100 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, ?_, ?_, hydrogen1S2STest_consistent⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring

assert_pure_kernel spec_s998_brackett_series_cascade_and_1s_5s_ratios_matches_derived

theorem spec_s998_recoil_to_naive_ratio_identity_and_band_margin_asymmetry_matches_derived :
    rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s =
      rydbergPrediction_1s_2s / (1 + proton_electron_mass_ratio.value) ∧
    (1 + proton_electron_mass_ratio.value) * reducedMassPrediction_1s_2s =
      proton_electron_mass_ratio.value * rydbergPrediction_1s_2s ∧
    (hydrogen_1s_2s.value - hydrogen_1s_2s.uncertainty) - 2466000000000000 = 61413187007 ∧
    2467500000000000 - (hydrogen_1s_2s.value + hydrogen_1s_2s.uncertainty) = 1438586812971 ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, ?_,
          by norm_num [hydrogen_1s_2s],
          by norm_num [hydrogen_1s_2s],
          hydrogen1S2STest_consistent⟩
  · unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, proton_electron_mass_ratio]
  · unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
    norm_num [rydbergFrequency, proton_electron_mass_ratio]

assert_pure_kernel spec_s998_recoil_to_naive_ratio_identity_and_band_margin_asymmetry_matches_derived

theorem spec_s1002_pfund_series_cascade_and_1s_6s_ratios_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 1 2 (by norm_num) (by norm_num) +
        rydbergTransition R 2 3 (by norm_num) (by norm_num) +
        rydbergTransition R 3 4 (by norm_num) (by norm_num) +
        rydbergTransition R 4 5 (by norm_num) (by norm_num) +
        rydbergTransition R 5 6 (by norm_num) (by norm_num) =
      rydbergTransition R 1 6 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 1 6 (by norm_num) (by norm_num) =
        (35 / 27 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 5 6 (by norm_num) (by norm_num) =
        (11 / 675 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, ?_, ?_, hydrogen1S2STest_consistent⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring

assert_pure_kernel spec_s1002_pfund_series_cascade_and_1s_6s_ratios_matches_derived

theorem spec_s1002_rydberg_ionization_vs_1s_2s_ratio_and_recoil_fraction_bounds_matches_derived :
    rydbergFrequency.value - rydbergPrediction_1s_2s = rydbergPrediction_1s_2s / 3 ∧
    rydbergFrequency.value - rydbergPrediction_1s_2s = 822460490062700 ∧
    (999455 / 10 ^ 6 : ℚ) < reducedMassPrediction_1s_2s / rydbergPrediction_1s_2s ∧
    reducedMassPrediction_1s_2s / rydbergPrediction_1s_2s < 999456 / 10 ^ 6 ∧
    (544 / 10 ^ 6 : ℚ) <
      (rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s) / rydbergPrediction_1s_2s ∧
    (rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s) / rydbergPrediction_1s_2s <
      545 / 10 ^ 6 ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨by unfold rydbergPrediction_1s_2s; ring,
          by unfold rydbergPrediction_1s_2s; norm_num [rydbergFrequency],
          by unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s;
             norm_num [rydbergFrequency, proton_electron_mass_ratio],
          by unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s;
             norm_num [rydbergFrequency, proton_electron_mass_ratio],
          by unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s;
             norm_num [rydbergFrequency, proton_electron_mass_ratio],
          by unfold reducedMassPrediction_1s_2s rydbergPrediction_1s_2s;
             norm_num [rydbergFrequency, proton_electron_mass_ratio],
          hydrogen1S2STest_consistent⟩

assert_pure_kernel spec_s1002_rydberg_ionization_vs_1s_2s_ratio_and_recoil_fraction_bounds_matches_derived

theorem spec_s1006_humphreys_series_cascade_and_1s_7s_ratios_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 1 2 (by norm_num) (by norm_num) +
        rydbergTransition R 2 3 (by norm_num) (by norm_num) +
        rydbergTransition R 3 4 (by norm_num) (by norm_num) +
        rydbergTransition R 4 5 (by norm_num) (by norm_num) +
        rydbergTransition R 5 6 (by norm_num) (by norm_num) +
        rydbergTransition R 6 7 (by norm_num) (by norm_num) =
      rydbergTransition R 1 7 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 1 7 (by norm_num) (by norm_num) =
        (64 / 49 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 6 7 (by norm_num) (by norm_num) =
        (13 / 1323 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, ?_, ?_, hydrogen1S2STest_consistent⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring

assert_pure_kernel spec_s1006_humphreys_series_cascade_and_1s_7s_ratios_matches_derived

theorem spec_s1006_hydrogen_1s2s_window_slack_sum_and_bohr_excess_matches_derived :
    rydbergPrediction_1s_2s - hydrogen_1s_2s.value = 1320057001082 ∧
    rydbergFrequency.value / rydbergPrediction_1s_2s = 4 / 3 ∧
    ((hydrogen_1s_2s.value - hydrogen_1s_2s.uncertainty) - 2466000000000000) +
      (2467500000000000 - (hydrogen_1s_2s.value + hydrogen_1s_2s.uncertainty)) =
      1499999999978 ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨by unfold rydbergPrediction_1s_2s; norm_num [rydbergFrequency, hydrogen_1s_2s],
          by unfold rydbergPrediction_1s_2s; norm_num [rydbergFrequency],
          by norm_num [hydrogen_1s_2s],
          hydrogen1S2STest_consistent⟩

assert_pure_kernel spec_s1006_hydrogen_1s2s_window_slack_sum_and_bohr_excess_matches_derived

theorem spec_s1010_cascade_1s_8s_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 1 2 (by norm_num) (by norm_num) +
        rydbergTransition R 2 3 (by norm_num) (by norm_num) +
        rydbergTransition R 3 4 (by norm_num) (by norm_num) +
        rydbergTransition R 4 5 (by norm_num) (by norm_num) +
        rydbergTransition R 5 6 (by norm_num) (by norm_num) +
        rydbergTransition R 6 7 (by norm_num) (by norm_num) +
        rydbergTransition R 7 8 (by norm_num) (by norm_num) =
      rydbergTransition R 1 8 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 1 8 (by norm_num) (by norm_num) =
        (21 / 16 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 7 8 (by norm_num) (by norm_num) =
        (5 / 784 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨?_, ?_, ?_, hydrogen1S2STest_consistent⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring

assert_pure_kernel spec_s1010_cascade_1s_8s_matches_derived

theorem spec_s1010_window_margins_matches_derived :
    (hydrogen_1s_2s.value - hydrogen_1s_2s.uncertainty) - 2465000000000000 = 1061413187007 ∧
    2468000000000000 - (hydrogen_1s_2s.value + hydrogen_1s_2s.uncertainty) = 1938586812971 ∧
    ((hydrogen_1s_2s.value - hydrogen_1s_2s.uncertainty) - 2465000000000000) +
      (2468000000000000 - (hydrogen_1s_2s.value + hydrogen_1s_2s.uncertainty)) =
      2999999999978 ∧
    rydbergFrequency.value = 4 * (rydbergFrequency.value - rydbergPrediction_1s_2s) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) := by
  refine ⟨by norm_num [hydrogen_1s_2s],
          by norm_num [hydrogen_1s_2s],
          by norm_num [hydrogen_1s_2s],
          by unfold rydbergPrediction_1s_2s; ring,
          hydrogen1S2STest_consistent⟩

assert_pure_kernel spec_s1010_window_margins_matches_derived

end PhysProof
