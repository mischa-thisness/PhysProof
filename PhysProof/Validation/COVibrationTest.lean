import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Physics.Quantum.HarmonicOscillator
import PhysProof.Util.AssertPureKernel

/-! CO Vibrational Spacing — the harmonic oscillator's honest miss — The harmonic oscillator predicts exactly equal vibrational level spacing. -/

set_option linter.style.longLine false
namespace PhysProof

noncomputable def HO_level (ω : ℝ) (n : ℕ) : ℝ := ω * ((n : ℝ) + 1 / 2)

theorem HO_level_spacing (ω : ℝ) (n : ℕ) :
    HO_level ω (n + 1) - HO_level ω n = ω := by
  unfold HO_level
  push_cast
  ring

theorem HO_spacing_ratio_one (ω : ℝ) (hω : ω ≠ 0) :
    (HO_level ω 2 - HO_level ω 1) / (HO_level ω 1 - HO_level ω 0) = 1 := by
  unfold HO_level
  push_cast
  field_simp
  norm_num

def co_vibrational_spacing_ratio : Measurement where
  experimentName := "CO vibrational interval ratio ΔG(3/2)/ΔG(1/2) (12C16O, X¹Σ⁺)"
  source := "K.P. Huber & G. Herzberg, Molecular Spectra and Molecular Structure IV (1979), via NIST Chemistry WebBook"
  doi := "10.1007/978-1-4757-0961-2"
  year := 1979
  value := 105833017 / 107161848
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem co_ratio_matches_webbook_formula :
    (co_vibrational_spacing_ratio.value : ℚ) =
      (216981358 / 100000 - 4 * (1328831 / 100000)) /
      (216981358 / 100000 - 2 * (1328831 / 100000)) := by
  norm_num [co_vibrational_spacing_ratio]

theorem co_spacing_ratio_not_consistent_with_harmonic :
    ¬ co_vibrational_spacing_ratio.consistentWith
      (Set.Icc (999 / 1000 : ℝ) (1001 / 1000)) := by
  intro h
  have h1 := ((Measurement.consistentWith_Icc_iff _ _ _).mp h).1
  norm_num [co_vibrational_spacing_ratio] at h1

theorem co_anharmonic_deficit_bracket :
    (123 : ℚ) / 10 ^ 4 < 1 - co_vibrational_spacing_ratio.value ∧
    1 - co_vibrational_spacing_ratio.value < 125 / 10 ^ 4 := by
  constructor <;> norm_num [co_vibrational_spacing_ratio]

theorem co_spacing_ratio_within_anharmonic_band :
    co_vibrational_spacing_ratio.consistentWith (Set.Icc (985 / 1000 : ℝ) (99 / 100)) := by
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [co_vibrational_spacing_ratio]

theorem co_harmonic_prediction_matches_derived :
    (∀ ω : ℝ, ω ≠ 0 →
      (HO_level ω 2 - HO_level ω 1) / (HO_level ω 1 - HO_level ω 0) = 1)
    ∧ (1 : ℝ) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000)
    ∧ ¬ co_vibrational_spacing_ratio.consistentWith
        (Set.Icc (999 / 1000 : ℝ) (1001 / 1000)) := by
  refine ⟨fun ω hω => HO_spacing_ratio_one ω hω, ?_, co_spacing_ratio_not_consistent_with_harmonic⟩
  rw [Set.mem_Icc]
  norm_num

theorem equal_spacing_theory_falsified (T : Prop)
    (hT : T → co_vibrational_spacing_ratio.consistentWith
      (Set.Icc (999 / 1000 : ℝ) (1001 / 1000))) : ¬ T :=
  Measurement.falsifies hT co_spacing_ratio_not_consistent_with_harmonic

noncomputable def covib_dunhamInterval (ω_e ω_e_x_e : ℝ) (v : ℕ) : ℝ :=
  ω_e - 2 * ω_e_x_e * ((v : ℝ) + 1)

theorem covib_dunham_ratio_matches_derived :
    (∀ ω_e : ℝ, ω_e ≠ 0 →
      covib_dunhamInterval ω_e 0 1 / covib_dunhamInterval ω_e 0 0 =
        (HO_level ω_e 2 - HO_level ω_e 1) / (HO_level ω_e 1 - HO_level ω_e 0)) ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 1 /
        covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 =
      (co_vibrational_spacing_ratio.value : ℝ) ∧
    co_vibrational_spacing_ratio.consistentWith (Set.Icc (985 / 1000 : ℝ) (99 / 100)) := by
  refine ⟨?_, ?_, co_spacing_ratio_within_anharmonic_band⟩
  · intro ω_e hω
    rw [HO_spacing_ratio_one ω_e hω]
    unfold covib_dunhamInterval
    simp [div_self hω]
  · unfold covib_dunhamInterval
    simp [co_vibrational_spacing_ratio]
    norm_num

theorem covib_anharmonic_deficit_matches_derived :
    (∀ ω_e ω_e_x_e : ℝ, covib_dunhamInterval ω_e ω_e_x_e 0 ≠ 0 →
      1 - covib_dunhamInterval ω_e ω_e_x_e 1 / covib_dunhamInterval ω_e ω_e_x_e 0 =
        2 * ω_e_x_e / covib_dunhamInterval ω_e ω_e_x_e 0) ∧
    2 * (1328831 / 100000 : ℝ) /
        covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 =
      1 - (co_vibrational_spacing_ratio.value : ℝ) ∧
    1 - (co_vibrational_spacing_ratio.value : ℝ) ∈
      Set.Ioo (123 / 10 ^ 4 : ℝ) (125 / 10 ^ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ω_e ω_e_x_e h0
    have hnum : covib_dunhamInterval ω_e ω_e_x_e 0 - covib_dunhamInterval ω_e ω_e_x_e 1 =
        2 * ω_e_x_e := by
      unfold covib_dunhamInterval
      push_cast
      ring
    rw [one_sub_div h0, hnum]
  · unfold covib_dunhamInterval
    simp [co_vibrational_spacing_ratio]
    norm_num
  · rw [Set.mem_Ioo]
    simp [co_vibrational_spacing_ratio]
    norm_num

theorem covib_second_difference_and_intervals_matches_derived :
    (∀ (ω_e ω_e_x_e : ℝ) (v : ℕ),
      covib_dunhamInterval ω_e ω_e_x_e v - covib_dunhamInterval ω_e ω_e_x_e (v + 1) =
        2 * ω_e_x_e) ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 = 214323696 / 100000 ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 1 = 211666034 / 100000 ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 -
      covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 1 =
        2 * (1328831 / 100000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω_e ω_e_x_e v
    unfold covib_dunhamInterval
    push_cast
    ring
  · unfold covib_dunhamInterval; norm_num
  · unfold covib_dunhamInterval; norm_num
  · unfold covib_dunhamInterval; norm_num

theorem covib_harmonic_ladder_and_miss_margin_matches_derived :
    (∀ ω : ℝ, HO_level ω 0 = ω / 2) ∧
    (∀ (ω : ℝ) (n : ℕ), ω ≠ 0 →
      (HO_level ω (n + 2) - HO_level ω (n + 1)) / (HO_level ω (n + 1) - HO_level ω n) = 1) ∧
    (114 / 10000 : ℚ) < 999 / 1000 - co_vibrational_spacing_ratio.value ∧
    999 / 1000 - co_vibrational_spacing_ratio.value < 115 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω
    unfold HO_level
    ring
  · intro ω n hω
    have h1 : HO_level ω (n + 2) - HO_level ω (n + 1) = ω := HO_level_spacing ω (n + 1)
    have h2 : HO_level ω (n + 1) - HO_level ω n = ω := HO_level_spacing ω n
    rw [h1, h2, div_self hω]
  · norm_num [co_vibrational_spacing_ratio]
  · norm_num [co_vibrational_spacing_ratio]

theorem covib_overtone_sum_and_redshift_matches_derived :
    (∀ ω : ℝ, HO_level ω 2 - HO_level ω 0 = 2 * (HO_level ω 1 - HO_level ω 0)) ∧
    (∀ ω_e ω_e_x_e : ℝ,
      2 * covib_dunhamInterval ω_e ω_e_x_e 0 -
        (covib_dunhamInterval ω_e ω_e_x_e 0 + covib_dunhamInterval ω_e ω_e_x_e 1) =
          2 * ω_e_x_e) ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 +
      covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 1 =
        42598973 / 10000 ∧
    (covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 +
      covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 1) /
      (2 * covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0) =
        (1 + (co_vibrational_spacing_ratio.value : ℝ)) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω; unfold HO_level; ring
  · intro ω_e ω_e_x_e; unfold covib_dunhamInterval; push_cast; ring
  · unfold covib_dunhamInterval; norm_num
  · unfold covib_dunhamInterval
    simp [co_vibrational_spacing_ratio]
    norm_num

theorem covib_birge_sponer_inversion_matches_derived :
    (∀ ω_e ω_e_x_e : ℝ,
      2 * covib_dunhamInterval ω_e ω_e_x_e 0 - covib_dunhamInterval ω_e ω_e_x_e 1 = ω_e ∧
      (covib_dunhamInterval ω_e ω_e_x_e 0 - covib_dunhamInterval ω_e ω_e_x_e 1) / 2 = ω_e_x_e) ∧
    2 * covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 -
      covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 1 = 216981358 / 100000 ∧
    (co_vibrational_spacing_ratio.value : ℝ) ∈ Set.Ioo (9875 / 10000 : ℝ) (9877 / 10000) ∧
    Set.Icc (9875 / 10000 : ℝ) (9877 / 10000) ⊆ Set.Icc (985 / 1000 : ℝ) (99 / 100) := by
  refine ⟨?_, ?_, ?_, Set.Icc_subset_Icc (by norm_num) (by norm_num)⟩
  · intro ω_e ω_e_x_e
    unfold covib_dunhamInterval
    push_cast
    exact ⟨by ring, by ring⟩
  · unfold covib_dunhamInterval; norm_num
  · rw [Set.mem_Ioo]
    simp [co_vibrational_spacing_ratio]
    norm_num

theorem covib_w15_second_overtone_and_three_point_linearity_matches_derived :
    (∀ (ω_e ω_e_x_e : ℝ) (v : ℕ),
      covib_dunhamInterval ω_e ω_e_x_e v + covib_dunhamInterval ω_e ω_e_x_e (v + 2) =
        2 * covib_dunhamInterval ω_e ω_e_x_e (v + 1)) ∧
    (∀ ω_e ω_e_x_e : ℝ,
      3 * covib_dunhamInterval ω_e ω_e_x_e 0 -
        (covib_dunhamInterval ω_e ω_e_x_e 0 +
         covib_dunhamInterval ω_e ω_e_x_e 1 +
         covib_dunhamInterval ω_e ω_e_x_e 2) = 6 * ω_e_x_e) ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 2 = 209008372 / 100000 ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 +
      covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 1 +
      covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 2 = 634998102 / 100000 ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 2 /
      covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 =
        2 * (co_vibrational_spacing_ratio.value : ℝ) - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω_e ω_e_x_e v; unfold covib_dunhamInterval; push_cast; ring
  · intro ω_e ω_e_x_e; unfold covib_dunhamInterval; push_cast; ring
  · unfold covib_dunhamInterval; norm_num
  · unfold covib_dunhamInterval; norm_num
  · unfold covib_dunhamInterval
    simp [co_vibrational_spacing_ratio]
    norm_num

theorem covib_w15_anharmonic_band_margins_and_multi_step_ladder_matches_derived :
    (∀ (ω : ℝ) (n k : ℕ), HO_level ω (n + k) - HO_level ω n = (k : ℝ) * ω) ∧
    (∀ (ω_e ω_e_x_e : ℝ) (v k : ℕ),
      covib_dunhamInterval ω_e ω_e_x_e v - covib_dunhamInterval ω_e ω_e_x_e (v + k) =
        2 * (k : ℝ) * ω_e_x_e) ∧
    (co_vibrational_spacing_ratio.value - 985 / 1000 : ℚ) ∈
      Set.Ioo (25 / 10000 : ℚ) (27 / 10000) ∧
    (99 / 100 - co_vibrational_spacing_ratio.value : ℚ) ∈
      Set.Ioo (23 / 10000 : ℚ) (25 / 10000) ∧
    co_vibrational_spacing_ratio.consistentWith (Set.Icc (985 / 1000 : ℝ) (99 / 100)) := by
  refine ⟨?_, ?_, ?_, ?_, co_spacing_ratio_within_anharmonic_band⟩
  · intro ω n k; unfold HO_level; push_cast; ring
  · intro ω_e ω_e_x_e v k; unfold covib_dunhamInterval; push_cast; ring
  · rw [Set.mem_Ioo]; simp [co_vibrational_spacing_ratio]; norm_num
  · rw [Set.mem_Ioo]; simp [co_vibrational_spacing_ratio]; norm_num

noncomputable def covib_w20_dunhamTerm (ω_e ω_e_x_e : ℝ) (v : ℕ) : ℝ :=
  ω_e * ((v : ℝ) + 1 / 2) - ω_e_x_e * ((v : ℝ) + 1 / 2) ^ 2

noncomputable def covib_w20_birgeSponerDissociation_cm1 (ω_e ω_e_x_e : ℝ) : ℝ :=
  ω_e ^ 2 / (4 * ω_e_x_e)

theorem covib_w20_dunham_term_energy_and_zpe_matches_derived :
    (∀ (ω : ℝ) (v : ℕ), covib_w20_dunhamTerm ω 0 v = HO_level ω v) ∧
    (∀ (ω_e ω_e_x_e : ℝ) (v : ℕ),
      covib_w20_dunhamTerm ω_e ω_e_x_e (v + 1) - covib_w20_dunhamTerm ω_e ω_e_x_e v =
        covib_dunhamInterval ω_e ω_e_x_e v) ∧
    (∀ ω_e ω_e_x_e : ℝ,
      covib_w20_dunhamTerm ω_e ω_e_x_e 0 = ω_e / 2 - ω_e_x_e / 4) ∧
    covib_w20_dunhamTerm (216981358 / 100000) (1328831 / 100000) 0 = 86526777 / 80000 ∧
    covib_w20_dunhamTerm (216981358 / 100000) (1328831 / 100000) 0 ∈
      Set.Icc (10815 / 10 : ℝ) (10816 / 10) ∧
    (covib_w20_dunhamTerm (216981358 / 100000) (1328831 / 100000) 2 -
      covib_w20_dunhamTerm (216981358 / 100000) (1328831 / 100000) 1) /
    (covib_w20_dunhamTerm (216981358 / 100000) (1328831 / 100000) 1 -
      covib_w20_dunhamTerm (216981358 / 100000) (1328831 / 100000) 0) =
      (co_vibrational_spacing_ratio.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω v; unfold covib_w20_dunhamTerm HO_level; ring
  · intro ω_e ω_e_x_e v; unfold covib_w20_dunhamTerm covib_dunhamInterval; push_cast; ring
  · intro ω_e ω_e_x_e; unfold covib_w20_dunhamTerm; push_cast; ring
  · unfold covib_w20_dunhamTerm; norm_num
  · unfold covib_w20_dunhamTerm; rw [Set.mem_Icc]; constructor <;> norm_num
  · unfold covib_w20_dunhamTerm; simp [co_vibrational_spacing_ratio]; norm_num

theorem covib_w20_birge_sponer_dissociation_scale_and_overtone_ratio_matches_derived :
    (∀ ω_e ω_e_x_e : ℝ,
      covib_w20_dunhamTerm ω_e ω_e_x_e 3 - covib_w20_dunhamTerm ω_e ω_e_x_e 0 =
        3 * ω_e - 12 * ω_e_x_e) ∧
    covib_w20_birgeSponerDissociation_cm1 (216981358 / 100000) (1328831 / 100000) ∈
      Set.Icc (88575 : ℝ) 88576 ∧
    covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 2 /
      covib_dunhamInterval (216981358 / 100000) (1328831 / 100000) 0 ∈
      Set.Icc (9751 / 10000 : ℝ) (9753 / 10000) ∧
    co_vibrational_spacing_ratio.consistentWith (Set.Icc (985 / 1000 : ℝ) (99 / 100)) ∧
    ¬ co_vibrational_spacing_ratio.consistentWith (Set.Icc (999 / 1000 : ℝ) (1001 / 1000)) := by
  refine ⟨?_, ?_, ?_, co_spacing_ratio_within_anharmonic_band, co_spacing_ratio_not_consistent_with_harmonic⟩
  · intro ω_e ω_e_x_e; unfold covib_w20_dunhamTerm; push_cast; ring
  · unfold covib_w20_birgeSponerDissociation_cm1; rw [Set.mem_Icc]; constructor <;> norm_num
  · unfold covib_dunhamInterval; rw [Set.mem_Icc]; constructor <;> norm_num

noncomputable def covib_w24_anharmonicityParameter (ω_e ω_e_x_e : ℝ) : ℝ :=
  ω_e_x_e / ω_e

noncomputable def covib_w24_birgeSponerCutoffQuantumNumber (ω_e ω_e_x_e : ℝ) : ℝ :=
  ω_e / (2 * ω_e_x_e) - 1

theorem covib_w24_dunham_term_second_difference_and_zpe_fraction_matches_derived :
    (∀ (ω_e ω_e_x_e : ℝ) (v : ℕ),
      covib_w20_dunhamTerm ω_e ω_e_x_e (v + 2) -
        2 * covib_w20_dunhamTerm ω_e ω_e_x_e (v + 1) +
        covib_w20_dunhamTerm ω_e ω_e_x_e v = -2 * ω_e_x_e) ∧
    (∀ ω_e ω_e_x_e : ℝ, ω_e ≠ 0 →
      covib_w20_dunhamTerm ω_e ω_e_x_e 0 / HO_level ω_e 0 =
        1 - covib_w24_anharmonicityParameter ω_e ω_e_x_e / 2) ∧
    covib_w24_anharmonicityParameter (216981358 / 100000) (1328831 / 100000) =
      1328831 / 216981358 ∧
    covib_w24_anharmonicityParameter (216981358 / 100000) (1328831 / 100000) ∈
      Set.Icc (612 / 100000 : ℝ) (613 / 100000) ∧
    co_vibrational_spacing_ratio.consistentWith (Set.Icc (985 / 1000 : ℝ) (99 / 100)) := by
  refine ⟨?_, ?_, ?_, ?_, co_spacing_ratio_within_anharmonic_band⟩
  · intro ω_e ω_e_x_e v
    unfold covib_w20_dunhamTerm
    push_cast
    ring
  · intro ω_e ω_e_x_e hne
    unfold covib_w20_dunhamTerm HO_level covib_w24_anharmonicityParameter
    push_cast
    field_simp [hne]
    ring
  · unfold covib_w24_anharmonicityParameter; norm_num
  · unfold covib_w24_anharmonicityParameter; rw [Set.mem_Icc]; constructor <;> norm_num

theorem covib_w24_dissociation_quantum_cutoff_and_third_overtone_matches_derived :
    (∀ ω_e ω_e_x_e : ℝ, ω_e_x_e ≠ 0 →
      ω_e - 2 * ω_e_x_e * (covib_w24_birgeSponerCutoffQuantumNumber ω_e ω_e_x_e + 1) = 0) ∧
    (∀ ω_e ω_e_x_e : ℝ,
      covib_w20_dunhamTerm ω_e ω_e_x_e 4 - covib_w20_dunhamTerm ω_e ω_e_x_e 0 =
        4 * ω_e - 20 * ω_e_x_e) ∧
    covib_w20_dunhamTerm (216981358 / 100000) (1328831 / 100000) 4 -
      covib_w20_dunhamTerm (216981358 / 100000) (1328831 / 100000) 0 =
      210337203 / 25000 ∧
    covib_w24_birgeSponerCutoffQuantumNumber (216981358 / 100000) (1328831 / 100000) ∈
      Set.Icc (80 : ℝ) 81 ∧
    ¬ co_vibrational_spacing_ratio.consistentWith (Set.Icc (999 / 1000 : ℝ) (1001 / 1000)) := by
  refine ⟨?_, ?_, ?_, ?_, co_spacing_ratio_not_consistent_with_harmonic⟩
  · intro ω_e ω_e_x_e hne
    unfold covib_w24_birgeSponerCutoffQuantumNumber
    field_simp [hne]
    ring
  · intro ω_e ω_e_x_e; unfold covib_w20_dunhamTerm; push_cast; ring
  · unfold covib_w20_dunhamTerm; norm_num
  · unfold covib_w24_birgeSponerCutoffQuantumNumber; rw [Set.mem_Icc]; constructor <;> norm_num

noncomputable def covib_w28_overtoneEnergy (ω_e ω_e_x_e : ℝ) (v : ℕ) : ℝ :=
  covib_w20_dunhamTerm ω_e ω_e_x_e v - covib_w20_dunhamTerm ω_e ω_e_x_e 0

noncomputable def covib_w28_hotBandRatio (ω_e ω_e_x_e : ℝ) : ℝ :=
  covib_dunhamInterval ω_e ω_e_x_e 2 / covib_dunhamInterval ω_e ω_e_x_e 1

theorem covib_w28_overtone_excitation_formula_and_fourth_overtone_matches_derived :
    (∀ ω_e ω_e_x_e : ℝ, ∀ v : ℕ,
      covib_w28_overtoneEnergy ω_e ω_e_x_e v =
        (v : ℝ) * ω_e - (v : ℝ) * ((v : ℝ) + 1) * ω_e_x_e) ∧
    (∀ ω_e ω_e_x_e : ℝ,
      covib_w28_overtoneEnergy ω_e ω_e_x_e 1 = covib_dunhamInterval ω_e ω_e_x_e 0 ∧
      covib_w28_overtoneEnergy ω_e ω_e_x_e 5 = 5 * ω_e - 30 * ω_e_x_e) ∧
    covib_w28_overtoneEnergy (216981358 / 100000) (1328831 / 100000) 5 =
      52252093 / 5000 ∧
    covib_w28_overtoneEnergy (216981358 / 100000) (1328831 / 100000) 5 ∈
      Set.Icc (10450 : ℝ) 10451 ∧
    co_vibrational_spacing_ratio.consistentWith (Set.Icc (985 / 1000 : ℝ) (99 / 100)) := by
  refine ⟨?_, ?_, ?_, ?_, co_spacing_ratio_within_anharmonic_band⟩
  · intro ω_e ω_e_x_e v
    unfold covib_w28_overtoneEnergy covib_w20_dunhamTerm
    push_cast
    ring
  · intro ω_e ω_e_x_e
    unfold covib_w28_overtoneEnergy covib_w20_dunhamTerm covib_dunhamInterval
    push_cast
    exact ⟨by ring, by ring⟩
  · unfold covib_w28_overtoneEnergy covib_w20_dunhamTerm; norm_num
  · unfold covib_w28_overtoneEnergy covib_w20_dunhamTerm
    rw [Set.mem_Icc]; constructor <;> norm_num

theorem covib_w28_hot_band_spacing_ratio_and_dissociation_cutoff_identity_matches_derived :
    (∀ ω_e ω_e_x_e : ℝ, ω_e_x_e ≠ 0 →
      4 * covib_w20_birgeSponerDissociation_cm1 ω_e ω_e_x_e =
        ω_e * (2 * covib_w24_birgeSponerCutoffQuantumNumber ω_e ω_e_x_e + 2)) ∧
    covib_w28_hotBandRatio (216981358 / 100000) (1328831 / 100000) =
      104504186 / 105833017 ∧
    covib_w28_hotBandRatio (216981358 / 100000) (1328831 / 100000) ∈
      Set.Icc (985 / 1000 : ℝ) (99 / 100) ∧
    covib_w28_hotBandRatio (216981358 / 100000) (1328831 / 100000) <
      (co_vibrational_spacing_ratio.value : ℝ) ∧
    ¬ co_vibrational_spacing_ratio.consistentWith (Set.Icc (999 / 1000 : ℝ) (1001 / 1000)) := by
  refine ⟨?_, ?_, ?_, ?_, co_spacing_ratio_not_consistent_with_harmonic⟩
  · intro ω_e ω_e_x_e hne
    unfold covib_w20_birgeSponerDissociation_cm1 covib_w24_birgeSponerCutoffQuantumNumber
    field_simp [hne]
    ring
  · unfold covib_w28_hotBandRatio covib_dunhamInterval; norm_num
  · unfold covib_w28_hotBandRatio covib_dunhamInterval
    rw [Set.mem_Icc]; constructor <;> norm_num
  · unfold covib_w28_hotBandRatio covib_dunhamInterval
    simp [co_vibrational_spacing_ratio]; norm_num

theorem covib_w32_fifth_overtone_matches_derived :
    (∀ ω_e ω_e_x_e : ℝ,
      covib_w28_overtoneEnergy ω_e ω_e_x_e 5 -
        covib_w28_overtoneEnergy ω_e ω_e_x_e 4 =
        covib_dunhamInterval ω_e ω_e_x_e 4 ∧
      covib_w28_overtoneEnergy ω_e ω_e_x_e 5 =
        5 * covib_dunhamInterval ω_e ω_e_x_e 2) ∧
    covib_w28_overtoneEnergy (216981358 / 100000) (1328831 / 100000) 5 =
      104504186 / 10000 ∧
    covib_w28_overtoneEnergy (216981358 / 100000) (1328831 / 100000) 5 ∈
      Set.Icc (10450 : ℝ) 10451 ∧
    co_vibrational_spacing_ratio.consistentWith (Set.Icc (985 / 1000 : ℝ) (99 / 100)) := by
  refine ⟨?_, ?_, ?_, co_spacing_ratio_within_anharmonic_band⟩
  · intro ω_e ω_e_x_e
    unfold covib_w28_overtoneEnergy covib_w20_dunhamTerm covib_dunhamInterval
    push_cast
    exact ⟨by ring, by ring⟩
  · unfold covib_w28_overtoneEnergy covib_w20_dunhamTerm; norm_num
  · unfold covib_w28_overtoneEnergy covib_w20_dunhamTerm
    rw [Set.mem_Icc]; constructor <;> norm_num

theorem covib_w32_hot_band_shift_matches_derived :
    (∀ ω_e ω_e_x_e : ℝ, covib_dunhamInterval ω_e ω_e_x_e 1 ≠ 0 →
      1 - covib_w28_hotBandRatio ω_e ω_e_x_e =
        (2 * ω_e_x_e) / covib_dunhamInterval ω_e ω_e_x_e 1) ∧
    1 - covib_w28_hotBandRatio (216981358 / 100000) (1328831 / 100000) =
      1328831 / 105833017 ∧
    1 - covib_w28_hotBandRatio (216981358 / 100000) (1328831 / 100000) ∈
      Set.Icc (125 / 10000 : ℝ) (126 / 10000) ∧
    ¬ co_vibrational_spacing_ratio.consistentWith (Set.Icc (999 / 1000 : ℝ) (1001 / 1000)) := by
  refine ⟨?_, ?_, ?_, co_spacing_ratio_not_consistent_with_harmonic⟩
  · intro ω_e ω_e_x_e hne
    unfold covib_w28_hotBandRatio
    rw [one_sub_div hne]
    unfold covib_dunhamInterval
    push_cast
    congr 1
    ring
  · unfold covib_w28_hotBandRatio covib_dunhamInterval; norm_num
  · unfold covib_w28_hotBandRatio covib_dunhamInterval
    rw [Set.mem_Icc]; constructor <;> norm_num

assert_pure_kernel co_harmonic_prediction_matches_derived
assert_pure_kernel covib_dunham_ratio_matches_derived
assert_pure_kernel covib_anharmonic_deficit_matches_derived
assert_pure_kernel covib_second_difference_and_intervals_matches_derived
assert_pure_kernel covib_harmonic_ladder_and_miss_margin_matches_derived
assert_pure_kernel covib_overtone_sum_and_redshift_matches_derived
assert_pure_kernel covib_birge_sponer_inversion_matches_derived
assert_pure_kernel covib_w15_second_overtone_and_three_point_linearity_matches_derived
assert_pure_kernel covib_w15_anharmonic_band_margins_and_multi_step_ladder_matches_derived
assert_pure_kernel covib_w20_dunham_term_energy_and_zpe_matches_derived
assert_pure_kernel covib_w20_birge_sponer_dissociation_scale_and_overtone_ratio_matches_derived
assert_pure_kernel covib_w24_dunham_term_second_difference_and_zpe_fraction_matches_derived
assert_pure_kernel covib_w24_dissociation_quantum_cutoff_and_third_overtone_matches_derived
assert_pure_kernel covib_w28_overtone_excitation_formula_and_fourth_overtone_matches_derived
assert_pure_kernel covib_w28_hot_band_spacing_ratio_and_dissociation_cutoff_identity_matches_derived
assert_pure_kernel covib_w32_fifth_overtone_matches_derived
assert_pure_kernel covib_w32_hot_band_shift_matches_derived

end PhysProof
