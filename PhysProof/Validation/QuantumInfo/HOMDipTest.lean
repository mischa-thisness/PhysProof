import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PhysProof.Physics.Quantum.HongOuMandel
import PhysProof.Physics.Quantum.ClassicalHOM

/-! Hong-Ou-Mandel Two-Photon Interference — Hong-Ou-Mandel dip visibility — the canonical two-photon bunching experiment that witnesses bosonic indistinguishability. -/

set_option linter.style.longLine false
namespace PhysProof

open Quantum.HongOuMandel

def hom_dip_hom_1987 : Measurement where
  experimentName := "HOM dip visibility (Hong-Ou-Mandel 1987)"
  source := "Hong, Ou & Mandel, PRL 59, 2044 (1987)"
  doi := "10.1103/PhysRevLett.59.2044"
  year := 1987
  value := 83 / 100
  uncertainty := 5 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hom_dip_on_chip_modern : Measurement where
  experimentName := "HOM dip visibility (modern on-chip silicon photonics)"
  source := "Lang et al., Optics Express 30, 26 (2022) — unverified; DOI unresolved (s921 CITATION DEFECT)"
  doi := ""
  year := 2022
  value := 99 / 100
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hom_classical_ceiling : Measurement where
  experimentName := "Classical ceiling on HOM visibility"
  source := "Fearn & Loudon, JOSA B 6, 917 (1989)"
  doi := "10.1364/JOSAB.6.000917"
  year := 1989
  value := 1 / 2
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem hom_1987_within_observation_window :
    hom_dip_hom_1987.consistentWith (Set.Icc (78 / 100 : ℝ) (88 / 100)) := by
  apply Measurement.consistentWith_Icc
  · simp [hom_dip_hom_1987]; norm_num
  · simp [hom_dip_hom_1987]; norm_num

theorem hom_1987_central_above_half :
    (hom_dip_hom_1987.value : ℝ) > 1 / 2 := by
  simp [hom_dip_hom_1987]; norm_num

theorem hom_modern_near_unity :
    hom_dip_on_chip_modern.consistentWith
      (Set.Icc (98 / 100 : ℝ) (100 / 100)) := by
  apply Measurement.consistentWith_Icc
  · simp [hom_dip_on_chip_modern]; norm_num
  · simp [hom_dip_on_chip_modern]; norm_num

theorem classical_hom_interval_falsified :
    ¬ (hom_dip_hom_1987.consistentWith (Set.Icc (0 : ℝ) (1 / 2))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff hom_dip_hom_1987 0 (1 / 2)).mp hc
  simp [hom_dip_hom_1987] at this
  linarith

theorem classical_falsified_by_1987 (T : Prop)
    (hT : T → hom_dip_hom_1987.consistentWith (Set.Icc (0 : ℝ) (1 / 2))) :
    ¬ T :=
  Measurement.falsifies hT classical_hom_interval_falsified

theorem classical_strongly_falsified :
    ¬ (hom_dip_on_chip_modern.consistentWith (Set.Icc (0 : ℝ) (1 / 2))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff hom_dip_on_chip_modern 0 (1 / 2)).mp hc
  simp [hom_dip_on_chip_modern] at this
  linarith

theorem hom_eras_improvement_disjoint :
    hom_dip_hom_1987.disjointFrom hom_dip_on_chip_modern :=
  Measurement.disjointFrom_of_upper_lt_lower hom_dip_hom_1987 hom_dip_on_chip_modern
    (by simp [hom_dip_hom_1987, hom_dip_on_chip_modern]; norm_num)

inductive HOMDipTest : Type

noncomputable instance : TestablePrediction HOMDipTest where
  theoreticalBound := Set.Icc (78 / 100 : ℝ) (88 / 100)
  measurement := hom_dip_hom_1987

theorem homDipTest_consistent :
    TestablePrediction.isConsistent (alpha := HOMDipTest) := by
  change hom_dip_hom_1987.consistentWith
    (Set.Icc (78 / 100 : ℝ) (88 / 100))
  apply Measurement.consistentWith_Icc
  · simp [hom_dip_hom_1987]; norm_num
  · simp [hom_dip_hom_1987]; norm_num

inductive HOMDipModernTest : Type

noncomputable instance : TestablePrediction HOMDipModernTest where
  theoreticalBound := Set.Icc (98 / 100 : ℝ) (100 / 100)
  measurement := hom_dip_on_chip_modern

theorem homDipModernTest_consistent :
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) := by
  change hom_dip_on_chip_modern.consistentWith
    (Set.Icc (98 / 100 : ℝ) (100 / 100))
  exact hom_modern_near_unity

inductive HOMClassicalCeilingTest : Type

noncomputable instance : TestablePrediction HOMClassicalCeilingTest where
  theoreticalBound := Set.Icc (0 : ℝ) (1 / 2)
  measurement := hom_classical_ceiling

theorem homClassicalCeilingTest_consistent :
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) := by
  change hom_classical_ceiling.consistentWith (Set.Icc (0 : ℝ) (1 / 2))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [hom_classical_ceiling] <;> norm_num

theorem hom_long_chain_35_year_progression_via_classical_ceiling :
    (hom_classical_ceiling.value : ℝ) <
      (hom_dip_hom_1987.value : ℝ) -
        (hom_dip_hom_1987.uncertainty : ℝ) ∧
    (hom_dip_hom_1987.value : ℝ) +
      (hom_dip_hom_1987.uncertainty : ℝ) <
    (hom_dip_on_chip_modern.value : ℝ) -
      (hom_dip_on_chip_modern.uncertainty : ℝ) ∧
    (hom_dip_on_chip_modern.value : ℝ) +
      (hom_dip_on_chip_modern.uncertainty : ℝ) ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    simp [hom_classical_ceiling, hom_dip_hom_1987]; norm_num
  ·
    simp [hom_dip_hom_1987, hom_dip_on_chip_modern]; norm_num
  ·
    simp [hom_dip_on_chip_modern]; norm_num

theorem hom_classical_intensity_product (φ : ℝ) :
    (1 + Real.cos φ) * (1 - Real.cos φ) = Real.sin φ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq φ
  nlinarith [h]

theorem hom_classical_phase_average :
    (1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi), Real.sin φ ^ 2 = 1 / 2 := by
  have hint : (∫ φ in (0:ℝ)..(2 * Real.pi), Real.sin φ ^ 2) = Real.pi := by
    rw [integral_sin_sq]
    simp [Real.sin_two_pi]
  rw [hint]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem hom_classical_ceiling_matches_derived :
    (hom_classical_ceiling.value : ℝ) =
      1 - (1 / (2 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi), Real.sin φ ^ 2 := by
  rw [hom_classical_phase_average]
  simp [hom_classical_ceiling]
  norm_num

def homCoincidenceProb (t r : ℝ) : ℝ := (r ^ 2 - t ^ 2) ^ 2

def homDistinguishableProb (t r : ℝ) : ℝ := t ^ 4 + r ^ 4

noncomputable def homVisibility (t r : ℝ) : ℝ :=
  1 - homCoincidenceProb t r / homDistinguishableProb t r

theorem homCoincidenceProb_matches_state_derived (t r s : ℝ) (hs : 2 * s ^ 2 = 1) :
    homCoincidenceProb t r = coincidence (evolve t r (bosonInput s)) :=
  (boson_coincidence t r s hs).symm

theorem homDistinguishableProb_matches_state_derived (t r : ℝ) :
    homDistinguishableProb t r = coincidence (evolve t r distinguishableInput) :=
  (distinguishable_coincidence t r).symm

theorem homCoincidenceProb_balanced (t r : ℝ) (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2) :
    homCoincidenceProb t r = 0 := by
  have hs : 2 * balancedAmplitude ^ 2 = 1 := by rw [balancedAmplitude_sq]; norm_num
  rw [homCoincidenceProb_matches_state_derived t r balancedAmplitude hs]
  exact (balanced_coincidence t r balancedAmplitude ht hr hs).1

theorem homDistinguishableProb_balanced (t r : ℝ) (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2) :
    homDistinguishableProb t r = 1 / 2 := by
  have hs : 2 * balancedAmplitude ^ 2 = 1 := by rw [balancedAmplitude_sq]; norm_num
  rw [homDistinguishableProb_matches_state_derived]
  exact (balanced_coincidence t r balancedAmplitude ht hr hs).2

example : ∃ t r : ℝ, t ^ 2 = 1 / 2 ∧ r ^ 2 = 1 / 2 :=
  ⟨Real.sqrt (1 / 2), Real.sqrt (1 / 2), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩

theorem hom_bosonic_ideal_matches_derived (t r : ℝ) (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2) :
    homVisibility t r = 1 ∧
    homDistinguishableProb t r = 1 / 2 ∧
    (hom_dip_on_chip_modern.value : ℝ) + (hom_dip_on_chip_modern.uncertainty : ℝ)
      = homVisibility t r := by
  have hV : homVisibility t r = 1 := by
    simp only [homVisibility, homCoincidenceProb_balanced t r ht hr, zero_div, sub_zero]
  refine ⟨hV, homDistinguishableProb_balanced t r ht hr, ?_⟩
  rw [hV]; simp [hom_dip_on_chip_modern]; norm_num

theorem hom_polarization_visibility_matches_derived (a b : ℂ)
    (hab : Complex.normSq a + Complex.normSq b = 1) :
    1 - polarizedCoincidence (evolvePolarized balancedAmplitude balancedAmplitude
      (polarizedInput balancedAmplitude a b)) /
      homDistinguishableProb balancedAmplitude balancedAmplitude = Complex.normSq a := by
  rw [homDistinguishableProb_matches_state_derived]
  apply polarized_visibility <;> try exact balancedAmplitude_sq
  · rw [balancedAmplitude_sq]; norm_num
  · exact hab

theorem hom_randomized_classical_visibility_band
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Quantum.ClassicalHOM.Mixture ι κ) (h : m.Randomized)
    (hD : 0 < m.baseline) :
    m.visibility ∈ Set.Icc (0 : ℝ) (hom_classical_ceiling.value : ℝ) := by
  simpa [hom_classical_ceiling] using m.visibility_bounds h hD

theorem hom_1987_excludes_randomized_classical_model
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Quantum.ClassicalHOM.Mixture ι κ) (h : m.Randomized)
    (hD : 0 < m.baseline) : m.visibility ∉ hom_dip_hom_1987.interval := by
  intro hm
  have hb := (m.visibility_bounds h hD).2
  have hl := hm.1
  norm_num [hom_dip_hom_1987] at hl
  linarith

theorem hom_modern_excludes_randomized_classical_model
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Quantum.ClassicalHOM.Mixture ι κ) (h : m.Randomized)
    (hD : 0 < m.baseline) : m.visibility ∉ hom_dip_on_chip_modern.interval := by
  intro hm
  have hb := (m.visibility_bounds h hD).2
  have hl := hm.1
  norm_num [hom_dip_on_chip_modern] at hl
  linarith

theorem hom_w7_randomized_mixture_and_phase_average_matches_derived :
    (hom_classical_ceiling.value : ℝ) =
      1 - (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 ∧
    (Quantum.ClassicalHOM.singlePulse Quantum.ClassicalHOM.unitPulse
      Quantum.ClassicalHOM.fourPhases).visibility = (hom_classical_ceiling.value : ℝ) ∧
    (∀ (m : Quantum.ClassicalHOM.Mixture (Fin 1) (Fin 4)),
      m.Randomized → 0 < m.baseline →
        m.visibility ∉ hom_dip_hom_1987.interval ∧
        m.visibility ∉ hom_dip_on_chip_modern.interval) ∧
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := HOMDipTest) ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) := by
  refine ⟨hom_classical_ceiling_matches_derived, ?_,
          fun m hm hD => ⟨hom_1987_excludes_randomized_classical_model m hm hD,
                          hom_modern_excludes_randomized_classical_model m hm hD⟩,
          homClassicalCeilingTest_consistent, homDipTest_consistent,
          homDipModernTest_consistent⟩
  rw [Quantum.ClassicalHOM.fourPhases_attains_half.2.2]
  simp [hom_classical_ceiling]

assert_pure_kernel hom_w7_randomized_mixture_and_phase_average_matches_derived

theorem hom_w7_unitary_splitter_and_35yr_progression_matches_derived :
    totalProbability (evolve balancedAmplitude balancedAmplitude
      (bosonInput balancedAmplitude)) = 1 ∧
    (homVisibility balancedAmplitude balancedAmplitude = 1 ∧
     homDistinguishableProb balancedAmplitude balancedAmplitude = 1 / 2 ∧
     (hom_dip_on_chip_modern.value : ℝ) + (hom_dip_on_chip_modern.uncertainty : ℝ) =
       homVisibility balancedAmplitude balancedAmplitude) ∧
    ((hom_classical_ceiling.value : ℝ) <
       (hom_dip_hom_1987.value : ℝ) - (hom_dip_hom_1987.uncertainty : ℝ) ∧
     (hom_dip_hom_1987.value : ℝ) + (hom_dip_hom_1987.uncertainty : ℝ) <
       (hom_dip_on_chip_modern.value : ℝ) - (hom_dip_on_chip_modern.uncertainty : ℝ) ∧
     (hom_dip_on_chip_modern.value : ℝ) + (hom_dip_on_chip_modern.uncertainty : ℝ) ≤ 1) ∧
    hom_dip_hom_1987.disjointFrom hom_dip_on_chip_modern :=
  ⟨boson_output_normalized balancedAmplitude balancedAmplitude balancedAmplitude
     (by rw [balancedAmplitude_sq]; norm_num)
     (by rw [balancedAmplitude_sq]; norm_num),
   hom_bosonic_ideal_matches_derived balancedAmplitude balancedAmplitude
     balancedAmplitude_sq balancedAmplitude_sq,
   hom_long_chain_35_year_progression_via_classical_ceiling,
   hom_eras_improvement_disjoint⟩

assert_pure_kernel hom_w7_unitary_splitter_and_35yr_progression_matches_derived

example :
    totalProbability (evolve balancedAmplitude balancedAmplitude
      (bosonInput balancedAmplitude)) = 1 :=
  hom_w7_unitary_splitter_and_35yr_progression_matches_derived.1

theorem hom_s990_coincidence_visibility_identity_and_unbalanced_matches_derived :
    (∀ t r : ℝ,
      homDistinguishableProb t r - homCoincidenceProb t r = 2 * t ^ 2 * r ^ 2) ∧
    (∀ t r : ℝ, t ^ 2 = 3 / 4 → r ^ 2 = 1 / 4 →
      homVisibility t r = 3 / 5 ∧ (hom_classical_ceiling.value : ℝ) < homVisibility t r) ∧
    TestablePrediction.isConsistent (alpha := HOMDipTest) ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) := by
  refine ⟨?_, ?_, homDipTest_consistent, homDipModernTest_consistent⟩
  · intro t r
    unfold homDistinguishableProb homCoincidenceProb
    ring
  · intro t r ht hr
    have hV : homVisibility t r = 3 / 5 := by
      unfold homVisibility homDistinguishableProb homCoincidenceProb
      have htr : r ^ 2 - t ^ 2 = -1 / 2 := by linarith
      have hsq : (r ^ 2 - t ^ 2) ^ 2 = 1 / 4 := by
        rw [htr]
        norm_num
      have hd : t ^ 4 + r ^ 4 = 5 / 8 := by
        calc t ^ 4 + r ^ 4 = (t ^ 2) ^ 2 + (r ^ 2) ^ 2 := by ring
          _ = (3 / 4) ^ 2 + (1 / 4) ^ 2 := by rw [ht, hr]
          _ = 5 / 8 := by norm_num
      rw [hsq, hd]
      norm_num
    refine ⟨hV, ?_⟩
    rw [hV]
    simp only [hom_classical_ceiling]
    norm_num

assert_pure_kernel hom_s990_coincidence_visibility_identity_and_unbalanced_matches_derived

theorem hom_s990_polarization_endpoints_and_ceiling_margins_matches_derived :
    1 - polarizedCoincidence
        (evolvePolarized balancedAmplitude balancedAmplitude
          (polarizedInput balancedAmplitude 0 1)) /
      homDistinguishableProb balancedAmplitude balancedAmplitude = 0 ∧
    1 - polarizedCoincidence
        (evolvePolarized balancedAmplitude balancedAmplitude
          (polarizedInput balancedAmplitude 1 0)) /
      homDistinguishableProb balancedAmplitude balancedAmplitude = 1 ∧
    (hom_dip_hom_1987.value - hom_dip_hom_1987.uncertainty) -
      hom_classical_ceiling.value = 28 / 100 ∧
    (hom_dip_on_chip_modern.value - hom_dip_on_chip_modern.uncertainty) -
      hom_classical_ceiling.value = 48 / 100 ∧
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) := by
  refine ⟨?_, ?_, ?_, ?_, homClassicalCeilingTest_consistent⟩
  · rw [hom_polarization_visibility_matches_derived 0 1 (by simp)]
    simp
  · rw [hom_polarization_visibility_matches_derived 1 0 (by simp)]
    simp
  · norm_num [hom_dip_hom_1987, hom_classical_ceiling]
  · norm_num [hom_dip_on_chip_modern, hom_classical_ceiling]

assert_pure_kernel hom_s990_polarization_endpoints_and_ceiling_margins_matches_derived

theorem hom_s994_two_thirds_splitting_and_unitary_conservation_matches_derived :
    (∀ t r : ℝ, t ^ 2 + r ^ 2 = 1 →
      homDistinguishableProb t r = 1 - 2 * t ^ 2 * r ^ 2 ∧
      homCoincidenceProb t r = 1 - 4 * t ^ 2 * r ^ 2) ∧
    (∀ t r : ℝ, t ^ 2 = 2 / 3 → r ^ 2 = 1 / 3 →
      homVisibility t r = 4 / 5 ∧
      homVisibility t r ∈ hom_dip_hom_1987.interval) ∧
    TestablePrediction.isConsistent (alpha := HOMDipTest) := by
  refine ⟨?_, ?_, homDipTest_consistent⟩
  · intro t r htr
    unfold homDistinguishableProb homCoincidenceProb
    have h1 : (t ^ 2 + r ^ 2) ^ 2 = 1 := by rw [htr]; ring
    constructor <;> linarith
  · intro t r ht hr
    have hV : homVisibility t r = 4 / 5 := by
      unfold homVisibility homDistinguishableProb homCoincidenceProb
      have hdiff : r ^ 2 - t ^ 2 = -1 / 3 := by linarith
      have hsq : (r ^ 2 - t ^ 2) ^ 2 = 1 / 9 := by rw [hdiff]; norm_num
      have hd : t ^ 4 + r ^ 4 = 5 / 9 := by
        calc t ^ 4 + r ^ 4 = (t ^ 2) ^ 2 + (r ^ 2) ^ 2 := by ring
          _ = (2 / 3) ^ 2 + (1 / 3) ^ 2 := by rw [ht, hr]
          _ = 5 / 9 := by norm_num
      rw [hsq, hd]
      norm_num
    refine ⟨hV, ?_⟩
    rw [hV]
    simp [Measurement.interval, hom_dip_hom_1987, Set.mem_Icc]
    norm_num

assert_pure_kernel hom_s994_two_thirds_splitting_and_unitary_conservation_matches_derived

theorem hom_s994_equal_superposition_polarization_and_era_gap_matches_derived :
    (∀ a b : ℂ, Complex.normSq a = 1 / 2 → Complex.normSq b = 1 / 2 →
      1 - polarizedCoincidence
          (evolvePolarized balancedAmplitude balancedAmplitude
            (polarizedInput balancedAmplitude a b)) /
        homDistinguishableProb balancedAmplitude balancedAmplitude =
        (hom_classical_ceiling.value : ℝ)) ∧
    ((hom_dip_on_chip_modern.value : ℝ) - hom_dip_on_chip_modern.uncertainty) -
      ((hom_dip_hom_1987.value : ℝ) + hom_dip_hom_1987.uncertainty) = 10 / 100 ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) ∧
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) := by
  refine ⟨?_, ?_, homDipModernTest_consistent, homClassicalCeilingTest_consistent⟩
  · intro a b ha hb
    have hnorm : Complex.normSq a + Complex.normSq b = 1 := by linarith
    rw [hom_polarization_visibility_matches_derived a b hnorm, ha]
    simp [hom_classical_ceiling]
  · simp [hom_dip_on_chip_modern, hom_dip_hom_1987]
    norm_num

assert_pure_kernel hom_s994_equal_superposition_polarization_and_era_gap_matches_derived

theorem hom_s998_four_fifths_splitting_and_coincidence_ratio_matches_derived :
    (∀ t r : ℝ,
      (t ^ 2 + r ^ 2) ^ 2 - homDistinguishableProb t r = 2 * t ^ 2 * r ^ 2 ∧
      homDistinguishableProb t r + homCoincidenceProb t r =
        2 * (t ^ 4 + r ^ 4 - t ^ 2 * r ^ 2)) ∧
    (∀ t r : ℝ, t ^ 2 = 4 / 5 → r ^ 2 = 1 / 5 →
      homDistinguishableProb t r = 17 / 25 ∧
      homCoincidenceProb t r = 9 / 25 ∧
      homVisibility t r = 8 / 17 ∧
      homVisibility t r < (hom_classical_ceiling.value : ℝ)) ∧
    hom_dip_hom_1987.consistentWith (Set.Icc (78 / 100 : ℝ) (88 / 100)) ∧
    hom_dip_on_chip_modern.consistentWith (Set.Icc (98 / 100 : ℝ) (100 / 100)) := by
  refine ⟨fun t r => by unfold homDistinguishableProb homCoincidenceProb; constructor <;> ring,
    ?_, hom_1987_within_observation_window, hom_modern_near_unity⟩
  intro t r ht hr
  have hd : homDistinguishableProb t r = 17 / 25 := by
    unfold homDistinguishableProb
    calc t ^ 4 + r ^ 4 = (t ^ 2) ^ 2 + (r ^ 2) ^ 2 := by ring
      _ = (4 / 5) ^ 2 + (1 / 5) ^ 2 := by rw [ht, hr]
      _ = 17 / 25 := by norm_num
  have hc : homCoincidenceProb t r = 9 / 25 := by
    unfold homCoincidenceProb
    have hdiff : r ^ 2 - t ^ 2 = -3 / 5 := by linarith
    rw [hdiff]
    norm_num
  have hV : homVisibility t r = 8 / 17 := by
    unfold homVisibility
    rw [hc, hd]
    norm_num
  refine ⟨hd, hc, hV, ?_⟩
  rw [hV]
  simp [hom_classical_ceiling]
  norm_num

assert_pure_kernel hom_s998_four_fifths_splitting_and_coincidence_ratio_matches_derived

theorem hom_s998_polarization_match_1987_and_modern_central_matches_derived :
    (∀ a b : ℂ, Complex.normSq a = 83 / 100 → Complex.normSq b = 17 / 100 →
      1 - polarizedCoincidence
          (evolvePolarized balancedAmplitude balancedAmplitude
            (polarizedInput balancedAmplitude a b)) /
        homDistinguishableProb balancedAmplitude balancedAmplitude =
        (hom_dip_hom_1987.value : ℝ)) ∧
    (∀ a b : ℂ, Complex.normSq a = 99 / 100 → Complex.normSq b = 1 / 100 →
      1 - polarizedCoincidence
          (evolvePolarized balancedAmplitude balancedAmplitude
            (polarizedInput balancedAmplitude a b)) /
        homDistinguishableProb balancedAmplitude balancedAmplitude =
        (hom_dip_on_chip_modern.value : ℝ)) ∧
    (hom_dip_on_chip_modern.value : ℝ) - (hom_dip_hom_1987.value : ℝ) = 4 / 25 ∧
    hom_classical_ceiling.consistentWith (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine ⟨?_, ?_, by norm_num [hom_dip_on_chip_modern, hom_dip_hom_1987],
    homClassicalCeilingTest_consistent⟩
  · intro a b ha hb
    have hnorm : Complex.normSq a + Complex.normSq b = 1 := by linarith
    rw [hom_polarization_visibility_matches_derived a b hnorm, ha]
    norm_num [hom_dip_hom_1987]
  · intro a b ha hb
    have hnorm : Complex.normSq a + Complex.normSq b = 1 := by linarith
    rw [hom_polarization_visibility_matches_derived a b hnorm, ha]
    norm_num [hom_dip_on_chip_modern]

assert_pure_kernel hom_s998_polarization_match_1987_and_modern_central_matches_derived

theorem hom_s1002_three_fourths_splitting_and_classical_transition_matches_derived :
    (∀ t r : ℝ,
      homDistinguishableProb t r - homCoincidenceProb t r = 2 * t ^ 2 * r ^ 2) ∧
    (∀ t r : ℝ, t ^ 2 = 3 / 4 → r ^ 2 = 1 / 4 →
      homDistinguishableProb t r = 5 / 8 ∧
      homCoincidenceProb t r = 1 / 4 ∧
      homVisibility t r = 3 / 5 ∧
      homVisibility t r - (hom_classical_ceiling.value : ℝ) = 1 / 10) ∧
    hom_classical_ceiling.disjointFrom hom_dip_hom_1987 ∧
    hom_dip_hom_1987.disjointFrom hom_dip_on_chip_modern ∧
    hom_dip_hom_1987.consistentWith (Set.Icc (78 / 100 : ℝ) (88 / 100)) ∧
    hom_dip_on_chip_modern.consistentWith (Set.Icc (98 / 100 : ℝ) (100 / 100)) := by
  refine ⟨fun t r => by unfold homDistinguishableProb homCoincidenceProb; ring,
    ?_,
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [hom_classical_ceiling, hom_dip_hom_1987]),
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [hom_dip_hom_1987, hom_dip_on_chip_modern]),
    hom_1987_within_observation_window,
    hom_modern_near_unity⟩
  intro t r ht hr
  have hd : homDistinguishableProb t r = 5 / 8 := by
    unfold homDistinguishableProb
    calc t ^ 4 + r ^ 4 = (t ^ 2) ^ 2 + (r ^ 2) ^ 2 := by ring
      _ = (3 / 4) ^ 2 + (1 / 4) ^ 2 := by rw [ht, hr]
      _ = 5 / 8 := by norm_num
  have hc : homCoincidenceProb t r = 1 / 4 := by
    unfold homCoincidenceProb
    have hdiff : r ^ 2 - t ^ 2 = -1 / 2 := by linarith
    rw [hdiff]
    norm_num
  have hV : homVisibility t r = 3 / 5 := by
    unfold homVisibility
    rw [hc, hd]
    norm_num
  refine ⟨hd, hc, hV, ?_⟩
  rw [hV]
  norm_num [hom_classical_ceiling]

assert_pure_kernel hom_s1002_three_fourths_splitting_and_classical_transition_matches_derived

theorem hom_s1002_polarization_endpoint_bands_and_uncertainty_ratio_matches_derived :
    (∀ a b : ℂ, Complex.normSq a = 78 / 100 → Complex.normSq b = 22 / 100 →
      1 - polarizedCoincidence
          (evolvePolarized balancedAmplitude balancedAmplitude
            (polarizedInput balancedAmplitude a b)) /
        homDistinguishableProb balancedAmplitude balancedAmplitude =
        (hom_dip_hom_1987.value : ℝ) - hom_dip_hom_1987.uncertainty) ∧
    (∀ a b : ℂ, Complex.normSq a = 88 / 100 → Complex.normSq b = 12 / 100 →
      1 - polarizedCoincidence
          (evolvePolarized balancedAmplitude balancedAmplitude
            (polarizedInput balancedAmplitude a b)) /
        homDistinguishableProb balancedAmplitude balancedAmplitude =
        (hom_dip_hom_1987.value : ℝ) + hom_dip_hom_1987.uncertainty) ∧
    (∀ a b : ℂ, Complex.normSq a = 98 / 100 → Complex.normSq b = 2 / 100 →
      1 - polarizedCoincidence
          (evolvePolarized balancedAmplitude balancedAmplitude
            (polarizedInput balancedAmplitude a b)) /
        homDistinguishableProb balancedAmplitude balancedAmplitude =
        (hom_dip_on_chip_modern.value : ℝ) - hom_dip_on_chip_modern.uncertainty) ∧
    (hom_dip_hom_1987.uncertainty : ℝ) / hom_dip_on_chip_modern.uncertainty = 5 ∧
    hom_dip_hom_1987.consistentWith (Set.Icc (78 / 100 : ℝ) (88 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) ∧
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) := by
  refine ⟨?_, ?_, ?_,
    by norm_num [hom_dip_hom_1987, hom_dip_on_chip_modern],
    hom_1987_within_observation_window,
    homDipModernTest_consistent,
    homClassicalCeilingTest_consistent⟩
  · intro a b ha hb
    have hnorm : Complex.normSq a + Complex.normSq b = 1 := by linarith
    rw [hom_polarization_visibility_matches_derived a b hnorm, ha]
    norm_num [hom_dip_hom_1987]
  · intro a b ha hb
    have hnorm : Complex.normSq a + Complex.normSq b = 1 := by linarith
    rw [hom_polarization_visibility_matches_derived a b hnorm, ha]
    norm_num [hom_dip_hom_1987]
  · intro a b ha hb
    have hnorm : Complex.normSq a + Complex.normSq b = 1 := by linarith
    rw [hom_polarization_visibility_matches_derived a b hnorm, ha]
    norm_num [hom_dip_on_chip_modern]

assert_pure_kernel hom_s1002_polarization_endpoint_bands_and_uncertainty_ratio_matches_derived

theorem hom_s1006_visibility_product_sum_identity_and_unbalanced_three_fifths_matches_derived :
    (∀ t r : ℝ,
      (homDistinguishableProb t r + homCoincidenceProb t r) / 2 =
        t ^ 4 - t ^ 2 * r ^ 2 + r ^ 4 ∧
      (homDistinguishableProb t r - homCoincidenceProb t r) / 2 = t ^ 2 * r ^ 2) ∧
    (∀ t r : ℝ, homDistinguishableProb t r ≠ 0 →
      homVisibility t r = 2 * t ^ 2 * r ^ 2 / (t ^ 4 + r ^ 4)) ∧
    homCoincidenceProb (3 / 5) (4 / 5) = 49 / 625 ∧
    homDistinguishableProb (3 / 5) (4 / 5) = 337 / 625 ∧
    homVisibility (3 / 5) (4 / 5) = 288 / 337 ∧
    homVisibility (3 / 5) (4 / 5) ∈ Set.Icc (85 / 100 : ℝ) (86 / 100) ∧
    hom_dip_hom_1987.consistentWith (Set.Icc (78 / 100 : ℝ) (88 / 100)) ∧
    hom_dip_on_chip_modern.consistentWith (Set.Icc (98 / 100 : ℝ) 1) ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) := by
  refine ⟨fun t r => by unfold homDistinguishableProb homCoincidenceProb; constructor <;> ring,
    ?_,
    by unfold homCoincidenceProb; norm_num,
    by unfold homDistinguishableProb; norm_num,
    by unfold homVisibility homCoincidenceProb homDistinguishableProb; norm_num,
    by unfold homVisibility homCoincidenceProb homDistinguishableProb; rw [Set.mem_Icc]; constructor <;> norm_num,
    hom_1987_within_observation_window,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hom_dip_on_chip_modern]) (by norm_num [hom_dip_on_chip_modern]),
    homDipModernTest_consistent⟩
  intro t r hne
  unfold homVisibility homCoincidenceProb homDistinguishableProb at *
  field_simp [hne]
  ring

assert_pure_kernel hom_s1006_visibility_product_sum_identity_and_unbalanced_three_fifths_matches_derived

theorem hom_s1006_normalized_classical_excess_and_sigma_significance_matches_derived :
    ((hom_dip_hom_1987.value : ℝ) - hom_classical_ceiling.value) /
      (1 - hom_classical_ceiling.value) = 33 / 50 ∧
    ((hom_dip_on_chip_modern.value : ℝ) - hom_classical_ceiling.value) /
      (1 - hom_classical_ceiling.value) = 49 / 50 ∧
    ((hom_dip_hom_1987.value : ℝ) - hom_classical_ceiling.value) /
      hom_dip_hom_1987.uncertainty = 33 / 5 ∧
    ((hom_dip_on_chip_modern.value : ℝ) - hom_classical_ceiling.value) /
      hom_dip_on_chip_modern.uncertainty = 49 ∧
    ((hom_dip_hom_1987.value : ℝ) - hom_dip_hom_1987.uncertainty) -
      hom_classical_ceiling.value = 7 / 25 ∧
    ((hom_dip_on_chip_modern.value : ℝ) - hom_dip_on_chip_modern.uncertainty) -
      hom_classical_ceiling.value = 12 / 25 ∧
    hom_classical_ceiling.disjointFrom hom_dip_hom_1987 ∧
    hom_dip_hom_1987.disjointFrom hom_dip_on_chip_modern ∧
    hom_dip_hom_1987.consistentWith (Set.Icc (78 / 100 : ℝ) (88 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) ∧
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) :=
  ⟨by norm_num [hom_dip_hom_1987, hom_classical_ceiling],
   by norm_num [hom_dip_on_chip_modern, hom_classical_ceiling],
   by norm_num [hom_dip_hom_1987, hom_classical_ceiling],
   by norm_num [hom_dip_on_chip_modern, hom_classical_ceiling],
   by norm_num [hom_dip_hom_1987, hom_classical_ceiling],
   by norm_num [hom_dip_on_chip_modern, hom_classical_ceiling],
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [hom_classical_ceiling, hom_dip_hom_1987]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [hom_dip_hom_1987, hom_dip_on_chip_modern]),
   hom_1987_within_observation_window,
   homDipModernTest_consistent,
   homClassicalCeilingTest_consistent⟩

assert_pure_kernel hom_s1006_normalized_classical_excess_and_sigma_significance_matches_derived

theorem hom_five_twelfths_beam_matches_derived :
    (∀ t r : ℝ,
      homDistinguishableProb t r + homCoincidenceProb t r =
        2 * (t ^ 4 - t ^ 2 * r ^ 2 + r ^ 4) ∧
      (t ^ 2 + r ^ 2) ^ 2 - homDistinguishableProb t r = 2 * t ^ 2 * r ^ 2) ∧
    homCoincidenceProb (5 / 13) (12 / 13) = 14161 / 28561 ∧
    homDistinguishableProb (5 / 13) (12 / 13) = 21361 / 28561 ∧
    homVisibility (5 / 13) (12 / 13) = 7200 / 21361 ∧
    homVisibility (5 / 13) (12 / 13) < hom_classical_ceiling.value ∧
    hom_dip_hom_1987.consistentWith (Set.Icc (78 / 100 : ℝ) (88 / 100)) ∧
    hom_dip_on_chip_modern.consistentWith (Set.Icc (98 / 100 : ℝ) 1) :=
  ⟨fun t r => by unfold homDistinguishableProb homCoincidenceProb; constructor <;> ring,
   by unfold homCoincidenceProb; norm_num,
   by unfold homDistinguishableProb; norm_num,
   by unfold homVisibility homCoincidenceProb homDistinguishableProb; norm_num,
   by unfold homVisibility homCoincidenceProb homDistinguishableProb; norm_num [hom_classical_ceiling],
   hom_1987_within_observation_window,
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [hom_dip_on_chip_modern]) (by norm_num [hom_dip_on_chip_modern])⟩

assert_pure_kernel hom_five_twelfths_beam_matches_derived

theorem hom_one_sigma_products_matches_derived :
    (∀ t r : ℝ, homDistinguishableProb t r ≠ 0 →
      1 - homVisibility t r = homCoincidenceProb t r / homDistinguishableProb t r) ∧
    ((hom_dip_hom_1987.value : ℝ) - hom_dip_hom_1987.uncertainty) *
      ((hom_dip_hom_1987.value : ℝ) + hom_dip_hom_1987.uncertainty) = 429 / 625 ∧
    ((hom_dip_on_chip_modern.value : ℝ) - hom_dip_on_chip_modern.uncertainty) *
      ((hom_dip_on_chip_modern.value : ℝ) + hom_dip_on_chip_modern.uncertainty) = 49 / 50 ∧
    (1 - (hom_dip_hom_1987.value : ℝ)) / (1 - (hom_dip_on_chip_modern.value : ℝ)) = 17 ∧
    (hom_dip_hom_1987.uncertainty : ℝ) / hom_dip_on_chip_modern.uncertainty = 5 ∧
    hom_dip_hom_1987.consistentWith (Set.Icc (78 / 100 : ℝ) (88 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) ∧
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) := by
  refine ⟨?_,
    by norm_num [hom_dip_hom_1987],
    by norm_num [hom_dip_on_chip_modern],
    by norm_num [hom_dip_hom_1987, hom_dip_on_chip_modern],
    by norm_num [hom_dip_hom_1987, hom_dip_on_chip_modern],
    hom_1987_within_observation_window,
    homDipModernTest_consistent,
    homClassicalCeilingTest_consistent⟩
  intro t r hne
  unfold homVisibility
  field_simp [hne]
  ring

assert_pure_kernel hom_one_sigma_products_matches_derived

end PhysProof

assert_pure_kernel PhysProof.homCoincidenceProb_matches_state_derived
assert_pure_kernel PhysProof.homDistinguishableProb_matches_state_derived
assert_pure_kernel PhysProof.hom_bosonic_ideal_matches_derived
assert_pure_kernel PhysProof.hom_polarization_visibility_matches_derived
assert_pure_kernel PhysProof.hom_randomized_classical_visibility_band
assert_pure_kernel PhysProof.hom_1987_excludes_randomized_classical_model
assert_pure_kernel PhysProof.hom_modern_excludes_randomized_classical_model
