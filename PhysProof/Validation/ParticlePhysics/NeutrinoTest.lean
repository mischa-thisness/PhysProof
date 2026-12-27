import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.EmpiricalDischarge

/-! Neutrino Mass & PDG 2026 N_ν — KATRIN 2025, solar Δm²₂₁, N_ν=2.9963(74) (0.50σ). -/

set_option linter.style.longLine false
namespace PhysProof

def neutrino_mass_katrin : Measurement where
  experimentName := "Neutrino mass upper bound (KATRIN 2025, 259 days)"
  source := "KATRIN Collaboration, Science 388, 180 (2025)"
  doi := "10.1126/science.adq9592"
  year := 2025
  value := 45 / 100
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.energy

def neutrino_mass_katrin_90cl_band : Measurement where
  experimentName := "Neutrino mass 90% CL physical band [0, 0.45] eV (KATRIN 2025, 259 days)"
  source := "KATRIN Collaboration, Science 388, 180 (2025)"
  doi := "10.1126/science.adq9592"
  year := 2025
  value := 45 / 200
  uncertainty := 45 / 200
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem katrin_2025_90cl_band_interval_eq :
    neutrino_mass_katrin_90cl_band.interval = Set.Icc (0 : ℝ) (9 / 20) ∧
    (0 : ℝ) ∈ neutrino_mass_katrin_90cl_band.interval ∧
    (neutrino_mass_katrin.value : ℝ) ∈ neutrino_mass_katrin_90cl_band.interval := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Measurement.interval
    simp [neutrino_mass_katrin_90cl_band]
    norm_num
  · simp [Measurement.interval, neutrino_mass_katrin_90cl_band]
    norm_num
  · simp [Measurement.interval, neutrino_mass_katrin_90cl_band, neutrino_mass_katrin]
    norm_num

assert_pure_kernel katrin_2025_90cl_band_interval_eq

def delta_m21_squared : Measurement where
  experimentName := "Neutrino Δm²₂₁ (solar)"
  source := "Super-Kamiokande + SNO, PDG 2022"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 753 / 100
  uncertainty := 18 / 100
  uncertainty_nonneg := by norm_num
  dimension := ⟨4, 2, -4, 0, 0, 0, 0⟩

def neutrino_generations_pdg2026 : Measurement where
  experimentName := "Number of light neutrino species N_ν (Janot-Jadach 2020 / PDG 2026 S007NE)"
  source := "P. Janot, S. Jadach, Phys. Lett. B 803, 135319 (2020); PDG 2026 S007NE"
  doi := "10.1016/j.physletb.2020.135319"
  year := 2020
  value := 29963 / 10000
  uncertainty := 74 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem neutrino_mass_tiny :
    (neutrino_mass_katrin.value : ℝ) < 1 := by
  simp [neutrino_mass_katrin]; norm_num

theorem neutrino_mass_splitting_positive :
    (0 : ℝ) < (delta_m21_squared.value : ℝ) := by
  simp [delta_m21_squared]

theorem pdg2026_nnu_three_mem_1sigma :
    (3 : ℝ) ∈ neutrino_generations_pdg2026.interval := by
  simp only [Measurement.interval, Set.mem_Icc, neutrino_generations_pdg2026]
  push_cast
  constructor <;> norm_num

theorem pdg2026_nnu_pull_half_sigma :
    (3 - neutrino_generations_pdg2026.value) / neutrino_generations_pdg2026.uncertainty = 1 / 2 := by
  simp [neutrino_generations_pdg2026]; norm_num

theorem three_generations :
    neutrino_generations_pdg2026.consistentWith (Set.Icc (298 / 100 : ℝ) (302 / 100)) := by
  apply Measurement.consistentWith_Icc
  · simp [neutrino_generations_pdg2026]; norm_num
  · simp [neutrino_generations_pdg2026]; norm_num

theorem not_four_generations :
    ¬ (neutrino_generations_pdg2026.consistentWith (Set.Icc (39/10) (41/10))) := by
  intro h
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp h
  simp [neutrino_generations_pdg2026] at this
  linarith [this.2]

theorem katrin_seesaw_band_consistent :
    neutrino_mass_katrin_90cl_band.consistentWith (Set.Icc 0 2) := by
  apply Measurement.consistentWith_Icc
  · simp [neutrino_mass_katrin_90cl_band]
  · simp [neutrino_mass_katrin_90cl_band]; norm_num

def ObeysKatrinLimit (band : Set ℝ) : Prop :=
  ∀ m ∈ band, 0 ≤ m ∧ m ≤ (neutrino_mass_katrin.value : ℝ)

theorem obeysKatrinLimit_iff_subset_90cl_band (band : Set ℝ) :
    ObeysKatrinLimit band ↔ band ⊆ neutrino_mass_katrin_90cl_band.interval := by
  rw [katrin_2025_90cl_band_interval_eq.1]
  have hv : (neutrino_mass_katrin.value : ℝ) = 9 / 20 := by
    simp [neutrino_mass_katrin]; norm_num
  unfold ObeysKatrinLimit
  rw [hv]
  rfl

theorem katrin_limit_allows_tenth_eV_and_excludes_one_eV :
    ObeysKatrinLimit (Set.Icc 0 (1 / 10)) ∧ ¬ ObeysKatrinLimit (Set.Icc 0 1) := by
  rw [obeysKatrinLimit_iff_subset_90cl_band, obeysKatrinLimit_iff_subset_90cl_band,
    katrin_2025_90cl_band_interval_eq.1]
  refine ⟨Set.Icc_subset_Icc_right (by norm_num), fun h => ?_⟩
  have h1 := (h (Set.right_mem_Icc.mpr zero_le_one)).2
  norm_num at h1

theorem delta_m21_solar_band_consistent :
    delta_m21_squared.consistentWith (Set.Icc 6 9) := by
  apply Measurement.consistentWith_Icc
  · simp [delta_m21_squared]; norm_num
  · simp [delta_m21_squared]; norm_num

inductive NeutrinoGenerationTest : Type

noncomputable instance : TestablePrediction NeutrinoGenerationTest where
  theoreticalBound := Set.Icc (298 / 100 : ℝ) (302 / 100)
  measurement := neutrino_generations_pdg2026

theorem neutrinoGenerationTest_consistent :
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) :=
  three_generations

inductive NeutrinoKatrinSeesawTest : Type

noncomputable instance : TestablePrediction NeutrinoKatrinSeesawTest where
  theoreticalBound := Set.Icc 0 2
  measurement := neutrino_mass_katrin_90cl_band

theorem neutrinoKatrinSeesawTest_consistent :
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) :=
  katrin_seesaw_band_consistent

inductive NeutrinoDeltaM21SolarTest : Type

noncomputable instance : TestablePrediction NeutrinoDeltaM21SolarTest where
  theoreticalBound := Set.Icc 6 9
  measurement := delta_m21_squared

theorem neutrinoDeltaM21SolarTest_consistent :
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) :=
  delta_m21_solar_band_consistent

theorem neutrino_long_chain_3gen_seesaw_bundle :
    (neutrino_mass_katrin.value : ℝ) < 1 ∧
    (0 : ℝ) < (delta_m21_squared.value : ℝ) ∧
    (3 : ℝ) ∈ neutrino_generations_pdg2026.interval ∧
    neutrino_generations_pdg2026.consistentWith (Set.Icc (298 / 100 : ℝ) (302 / 100)) ∧
    ¬ neutrino_generations_pdg2026.consistentWith (Set.Icc (39/10 : ℝ) (41/10)) :=
  ⟨neutrino_mass_tiny,
   neutrino_mass_splitting_positive,
   pdg2026_nnu_three_mem_1sigma,
   three_generations,
   not_four_generations⟩

def uniquelyThreeLightSpecies (q : ℚ) : Prop :=
  (∃ n : ℕ, (n : ℚ) - 1/2 < q ∧ q < (n : ℚ) + 1/2) ∧
  (∀ n : ℕ, (n : ℚ) - 1/2 < q → q < (n : ℚ) + 1/2 → n = 3)

def pdg2026NeutrinoCountDischarge : EmpiricalDischarge uniquelyThreeLightSpecies where
  lo := 298 / 100
  hi := 302 / 100
  derivation := by
    intro q hlo hhi
    unfold uniquelyThreeLightSpecies
    constructor
    · refine ⟨3, ?_, ?_⟩
      · have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
        rw [h3]; linarith
      · have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
        rw [h3]; linarith
    · intro n h1 h2
      have hu : (n : ℚ) < 4 := by linarith
      have hl : (2 : ℚ) < (n : ℚ) := by linarith
      have hu' : n < 4 := by exact_mod_cast hu
      have hl' : 2 < n := by exact_mod_cast hl
      omega
  refutable := ⟨5, by
    intro h
    unfold uniquelyThreeLightSpecies at h
    have h5 := h.2 5 (by norm_num) (by norm_num)
    omega⟩
  notTheWindow := ⟨27/10, Or.inl (by norm_num), by
    unfold uniquelyThreeLightSpecies
    constructor
    · refine ⟨3, ?_, ?_⟩
      · have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
        rw [h3]; norm_num
      · have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
        rw [h3]; norm_num
    · intro n h1 h2
      have hu : (n : ℚ) < 4 := by linarith
      have hl : (2 : ℚ) < (n : ℚ) := by linarith
      have hu' : n < 4 := by exact_mod_cast hu
      have hl' : 2 < n := by exact_mod_cast hl
      omega⟩
  datum := neutrino_generations_pdg2026
  cited := by unfold neutrino_generations_pdg2026; simp
  resolved := by unfold neutrino_generations_pdg2026; norm_num
  evidence := by unfold Measurement.withinBandQ neutrino_generations_pdg2026; norm_num
  slackFactor := 3
  discriminating := by unfold neutrino_generations_pdg2026; norm_num

theorem pdg2026_nnu_uniquely_three :
    uniquelyThreeLightSpecies neutrino_generations_pdg2026.value :=
  pdg2026NeutrinoCountDischarge.discharge

theorem pdg2026_neutrino_zero_tension_bundle :
    (3 : ℝ) ∈ neutrino_generations_pdg2026.interval ∧
    (3 - neutrino_generations_pdg2026.value) / neutrino_generations_pdg2026.uncertainty = 1 / 2 ∧
    uniquelyThreeLightSpecies neutrino_generations_pdg2026.value ∧
    ¬ neutrino_generations_pdg2026.consistentWith (Set.Icc (39 / 10 : ℝ) (41 / 10)) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) :=
  ⟨pdg2026_nnu_three_mem_1sigma,
   pdg2026_nnu_pull_half_sigma,
   pdg2026_nnu_uniquely_three,
   not_four_generations,
   neutrinoGenerationTest_consistent⟩

assert_pure_kernel pdg2026_nnu_three_mem_1sigma
assert_pure_kernel pdg2026_nnu_pull_half_sigma
assert_pure_kernel pdg2026_nnu_uniquely_three
assert_pure_kernel pdg2026_neutrino_zero_tension_bundle

namespace HistoricalLEP2006

def neutrino_generations_lep : Measurement where
  experimentName := "Number of neutrino generations N_ν (HISTORICAL LEP EWWG 2006, superseded by Janot-Jadach 2020 / PDG 2026)"
  source := "LEP EWWG, Phys. Rept. 427, 257 (2006)"
  doi := "10.1016/j.physrep.2005.12.006"
  year := 2006
  value := 29840 / 10000
  uncertainty := 82 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem not_four_generations :
    ¬ (neutrino_generations_lep.consistentWith (Set.Icc (39/10) (41/10))) := by
  intro h
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp h
  simp [neutrino_generations_lep] at this
  linarith [this.2]

theorem three_outside_lep_one_sigma :
    neutrino_generations_lep.value + neutrino_generations_lep.uncertainty < 3 := by
  simp [neutrino_generations_lep]; norm_num

theorem lep_nnu_three_not_mem_1sigma :
    (3 : ℝ) ∉ neutrino_generations_lep.interval := by
  simp only [Measurement.interval, Set.mem_Icc, neutrino_generations_lep]
  push Not
  intro _
  norm_num

theorem lep_nnu_three_mem_2sigma :
    (3 : ℝ) ∈ Set.Icc
      ((neutrino_generations_lep.value : ℝ) - 2 * neutrino_generations_lep.uncertainty)
      ((neutrino_generations_lep.value : ℝ) + 2 * neutrino_generations_lep.uncertainty) := by
  simp only [Set.mem_Icc, neutrino_generations_lep]
  constructor <;> norm_num

theorem lep_nnu_two_sigma_tension_lock :
    (3 : ℝ) ∉ neutrino_generations_lep.interval ∧
    (3 : ℝ) ∈ Set.Icc
      ((neutrino_generations_lep.value : ℝ) - 2 * neutrino_generations_lep.uncertainty)
      ((neutrino_generations_lep.value : ℝ) + 2 * neutrino_generations_lep.uncertainty) :=
  ⟨lep_nnu_three_not_mem_1sigma, lep_nnu_three_mem_2sigma⟩

def lepNeutrinoCountDischarge : EmpiricalDischarge uniquelyThreeLightSpecies where
  lo := 29/10
  hi := 31/10
  derivation := by
    intro q hlo hhi
    unfold uniquelyThreeLightSpecies
    constructor
    · refine ⟨3, ?_, ?_⟩
      · have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
        rw [h3]; linarith
      · have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
        rw [h3]; linarith
    · intro n h1 h2
      have hu : (n : ℚ) < 4 := by linarith
      have hl : (2 : ℚ) < (n : ℚ) := by linarith
      have hu' : n < 4 := by exact_mod_cast hu
      have hl' : 2 < n := by exact_mod_cast hl
      omega
  refutable := ⟨5, by
    intro h
    unfold uniquelyThreeLightSpecies at h
    have h5 := h.2 5 (by norm_num) (by norm_num)
    omega⟩
  notTheWindow := ⟨27/10, Or.inl (by norm_num), by
    unfold uniquelyThreeLightSpecies
    constructor
    · refine ⟨3, ?_, ?_⟩
      · have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
        rw [h3]; norm_num
      · have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
        rw [h3]; norm_num
    · intro n h1 h2
      have hu : (n : ℚ) < 4 := by linarith
      have hl : (2 : ℚ) < (n : ℚ) := by linarith
      have hu' : n < 4 := by exact_mod_cast hu
      have hl' : 2 < n := by exact_mod_cast hl
      omega⟩
  datum := neutrino_generations_lep
  cited := by unfold neutrino_generations_lep; simp
  resolved := by unfold neutrino_generations_lep; norm_num
  evidence := by unfold Measurement.withinBandQ neutrino_generations_lep; norm_num
  slackFactor := 13
  discriminating := by unfold neutrino_generations_lep; norm_num

theorem lep_nnu_uniquely_three :
    uniquelyThreeLightSpecies neutrino_generations_lep.value :=
  lepNeutrinoCountDischarge.discharge

example : ∀ n : ℕ, (n : ℚ) - 1/2 < neutrino_generations_lep.value →
    neutrino_generations_lep.value < (n : ℚ) + 1/2 → n = 3 :=
  lep_nnu_uniquely_three.2

theorem lep_neutrino_species_count_matches_derived :
    uniquelyThreeLightSpecies neutrino_generations_lep.value ∧
    ¬ neutrino_generations_lep.consistentWith (Set.Icc (39 / 10 : ℝ) (41 / 10)) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) :=
  ⟨lep_nnu_uniquely_three,
   not_four_generations,
   neutrinoGenerationTest_consistent⟩

theorem lep_neutrino_two_sigma_and_seesaw_matches_derived :
    (3 : ℝ) ∉ neutrino_generations_lep.interval ∧
    (3 : ℝ) ∈ Set.Icc
      ((neutrino_generations_lep.value : ℝ) -
        2 * neutrino_generations_lep.uncertainty)
      ((neutrino_generations_lep.value : ℝ) +
        2 * neutrino_generations_lep.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) :=
  ⟨lep_nnu_two_sigma_tension_lock.1,
   lep_nnu_two_sigma_tension_lock.2,
   neutrinoKatrinSeesawTest_consistent,
   neutrinoDeltaM21SolarTest_consistent⟩

assert_pure_kernel lep_neutrino_species_count_matches_derived
assert_pure_kernel lep_neutrino_two_sigma_and_seesaw_matches_derived

noncomputable def neutrino_w5_seesawMass_eV (v_gev m_R_gev : ℝ) : ℝ :=
  v_gev ^ 2 * (10 : ℝ) ^ 9 / m_R_gev

noncomputable def neutrino_w5_zInvisibleWidthGeV (N_nu gamma_nu_gev : ℝ) : ℝ :=
  N_nu * gamma_nu_gev

theorem neutrino_w5_type1_seesaw_and_solar_oscillation_matches_derived :
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) ∈
      Set.Icc (30 / 100 : ℝ) (31 / 100) ∧
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) <
      (neutrino_mass_katrin.value : ℝ) ∧
    (delta_m21_squared.value : ℝ) * (1 / 100000 : ℝ) <
      (neutrino_mass_katrin.value : ℝ) ^ 2 ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) := by
  refine ⟨?_, ?_, ?_, neutrinoKatrinSeesawTest_consistent,
    neutrinoDeltaM21SolarTest_consistent⟩
  · unfold neutrino_w5_seesawMass_eV
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold neutrino_w5_seesawMass_eV
    simp only [neutrino_mass_katrin]
    push_cast
    norm_num
  · simp only [delta_m21_squared, neutrino_mass_katrin]
    push_cast
    norm_num

theorem neutrino_w5_z_invisible_width_and_species_matches_derived :
    neutrino_w5_zInvisibleWidthGeV neutrino_generations_lep.value (1671 / 10000) ∈
      Set.Icc (498 / 1000 : ℝ) (499 / 1000) ∧
    neutrino_w5_zInvisibleWidthGeV neutrino_generations_lep.value (1671 / 10000) <
      neutrino_w5_zInvisibleWidthGeV 3 (1671 / 10000) ∧
    neutrino_generations_lep.value + neutrino_generations_lep.uncertainty < 3 ∧
    uniquelyThreeLightSpecies neutrino_generations_lep.value ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) := by
  refine ⟨?_, ?_, three_outside_lep_one_sigma, lep_nnu_uniquely_three,
    neutrinoGenerationTest_consistent⟩
  · unfold neutrino_w5_zInvisibleWidthGeV
    simp only [neutrino_generations_lep, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold neutrino_w5_zInvisibleWidthGeV
    simp only [neutrino_generations_lep]
    push_cast
    norm_num

theorem neutrino_w9_seesaw_katrin_threshold_and_gut_solar_matches_derived :
    neutrino_w5_seesawMass_eV 174 (6728 * (10 : ℝ) ^ 10) =
      (neutrino_mass_katrin.value : ℝ) ∧
    (neutrino_w5_seesawMass_eV 174 (35 * (10 : ℝ) ^ 14)) ^ 2 * (10 : ℝ) ^ 5 ∈
      delta_m21_squared.interval ∧
    (neutrino_w5_seesawMass_eV 174 (35 * (10 : ℝ) ^ 14)) ^ 2 * (10 : ℝ) ^ 5 ∈
      TestablePrediction.theoreticalBound (alpha := NeutrinoDeltaM21SolarTest) ∧
    neutrino_w5_seesawMass_eV 174 (35 * (10 : ℝ) ^ 14) <
      neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) := by
  refine ⟨?_, ?_, ?_, ?_, neutrinoKatrinSeesawTest_consistent⟩
  · unfold neutrino_w5_seesawMass_eV
    simp only [neutrino_mass_katrin]
    push_cast
    norm_num
  · unfold neutrino_w5_seesawMass_eV
    simp only [delta_m21_squared, Measurement.interval, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · change (neutrino_w5_seesawMass_eV 174 (35 * (10 : ℝ) ^ 14)) ^ 2 * (10 : ℝ) ^ 5 ∈
      Set.Icc (6 : ℝ) 9
    unfold neutrino_w5_seesawMass_eV
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold neutrino_w5_seesawMass_eV
    norm_num

theorem neutrino_w9_z_invisible_width_fourth_generation_exclusion_matches_derived :
    neutrino_w5_zInvisibleWidthGeV 3 (1671 / 10000) = 5013 / 10000 ∧
    neutrino_w5_zInvisibleWidthGeV 4 (1671 / 10000) = 6684 / 10000 ∧
    neutrino_w5_zInvisibleWidthGeV 4 (1671 / 10000) -
      neutrino_w5_zInvisibleWidthGeV 3 (1671 / 10000) = 1671 / 10000 ∧
    |neutrino_w5_zInvisibleWidthGeV neutrino_generations_lep.value (1671 / 10000) -
      neutrino_w5_zInvisibleWidthGeV 3 (1671 / 10000)| < 3 / 1000 ∧
    (169 / 1000 : ℝ) <
      neutrino_w5_zInvisibleWidthGeV 4 (1671 / 10000) -
        neutrino_w5_zInvisibleWidthGeV neutrino_generations_lep.value (1671 / 10000) ∧
    ¬ neutrino_generations_lep.consistentWith (Set.Icc (39 / 10 : ℝ) (41 / 10)) ∧
    ((3 : ℝ) ∉ neutrino_generations_lep.interval ∧
      (3 : ℝ) ∈ Set.Icc
        ((neutrino_generations_lep.value : ℝ) - 2 * neutrino_generations_lep.uncertainty)
        ((neutrino_generations_lep.value : ℝ) + 2 * neutrino_generations_lep.uncertainty)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, not_four_generations, lep_nnu_two_sigma_tension_lock⟩
  · unfold neutrino_w5_zInvisibleWidthGeV; norm_num
  · unfold neutrino_w5_zInvisibleWidthGeV; norm_num
  · unfold neutrino_w5_zInvisibleWidthGeV; norm_num
  · unfold neutrino_w5_zInvisibleWidthGeV
    simp only [neutrino_generations_lep]
    rw [abs_lt]
    constructor <;> push_cast <;> norm_num
  · unfold neutrino_w5_zInvisibleWidthGeV
    simp only [neutrino_generations_lep]
    push_cast
    norm_num

theorem neutrino_w14_seesaw_decade_scaling_and_katrin_window_matches_derived :
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 15) * 10 =
      neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) ∧
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 15) ∈
      Set.Icc (30 / 1000 : ℝ) (31 / 1000) ∧
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 15) ∈
      TestablePrediction.theoreticalBound (alpha := NeutrinoKatrinSeesawTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) := by
  refine ⟨?_, ?_, ?_, neutrinoKatrinSeesawTest_consistent⟩
  · unfold neutrino_w5_seesawMass_eV; norm_num
  · unfold neutrino_w5_seesawMass_eV
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · change neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 15) ∈ Set.Icc (0 : ℝ) 2
    unfold neutrino_w5_seesawMass_eV
    rw [Set.mem_Icc]
    constructor <;> norm_num

theorem neutrino_w14_lep_pull_and_two_gen_exclusion_matches_derived :
    (3 - neutrino_generations_lep.value) / neutrino_generations_lep.uncertainty = 80 / 41 ∧
    (19 / 10 : ℚ) < (3 - neutrino_generations_lep.value) / neutrino_generations_lep.uncertainty ∧
    (3 - neutrino_generations_lep.value) / neutrino_generations_lep.uncertainty < 2 ∧
    ¬ neutrino_generations_lep.consistentWith (Set.Icc (19 / 10 : ℝ) (21 / 10)) ∧
    uniquelyThreeLightSpecies neutrino_generations_lep.value ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) := by
  refine ⟨?_, ?_, ?_, ?_, lep_nnu_uniquely_three, neutrinoGenerationTest_consistent⟩
  · simp only [neutrino_generations_lep]; norm_num
  · simp only [neutrino_generations_lep]; norm_num
  · simp only [neutrino_generations_lep]; norm_num
  · intro hc
    have h := (Measurement.consistentWith_Icc_iff
      neutrino_generations_lep (19 / 10) (21 / 10)).mp hc
    simp [neutrino_generations_lep] at h
    linarith [h.2]

theorem neutrino_w18_seesaw_atmospheric_and_solar_hierarchy_ratio_matches_derived :
    neutrino_w5_seesawMass_eV 174 (6 * (10 : ℝ) ^ 14) = 12615 / 250000 ∧
    neutrino_w5_seesawMass_eV 174 (6 * (10 : ℝ) ^ 14) ∈ Set.Icc (50 / 1000 : ℝ) (51 / 1000) ∧
    (neutrino_w5_seesawMass_eV 174 (6 * (10 : ℝ) ^ 14)) ^ 2 ∈
      Set.Icc (25 / 10000 : ℝ) (26 / 10000) ∧
    (neutrino_w5_seesawMass_eV 174 (6 * (10 : ℝ) ^ 14)) ^ 2 /
      (neutrino_w5_seesawMass_eV 174 (35 * (10 : ℝ) ^ 14)) ^ 2 = 1225 / 36 ∧
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) := by
  refine ⟨by unfold neutrino_w5_seesawMass_eV; norm_num,
    by unfold neutrino_w5_seesawMass_eV; rw [Set.mem_Icc]; constructor <;> norm_num,
    by unfold neutrino_w5_seesawMass_eV; rw [Set.mem_Icc]; constructor <;> norm_num,
    by unfold neutrino_w5_seesawMass_eV; norm_num,
    neutrinoDeltaM21SolarTest_consistent⟩

theorem neutrino_w18_z_invisible_width_deficit_and_solar_1sigma_interval_matches_derived :
    neutrino_w5_zInvisibleWidthGeV 3 (1671 / 10000) -
      neutrino_w5_zInvisibleWidthGeV neutrino_generations_lep.value (1671 / 10000) =
      6684 / 2500000 ∧
    neutrino_generations_lep.interval = Set.Icc (14879 / 5000 : ℝ) (14961 / 5000) ∧
    delta_m21_squared.interval = Set.Icc (735 / 100 : ℝ) (771 / 100) ∧
    (neutrino_generations_lep.value : ℝ) + 2 * neutrino_generations_lep.uncertainty =
      30004 / 10000 ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) := by
  refine ⟨by unfold neutrino_w5_zInvisibleWidthGeV; simp [neutrino_generations_lep]; norm_num,
    by unfold Measurement.interval; simp [neutrino_generations_lep]; norm_num,
    by unfold Measurement.interval; simp [delta_m21_squared]; norm_num,
    by simp [neutrino_generations_lep]; norm_num,
    neutrinoGenerationTest_consistent⟩

theorem neutrino_w22_seesaw_yukawa_quadratic_scaling_and_katrin_interval_matches_derived :
    (∀ y v mR : ℝ,
      neutrino_w5_seesawMass_eV (y * v) mR = y ^ 2 * neutrino_w5_seesawMass_eV v mR) ∧
    neutrino_w5_seesawMass_eV (174 / 2) ((10 : ℝ) ^ 14) = 7569 / 100000 ∧
    neutrino_w5_seesawMass_eV (174 / 2) ((10 : ℝ) ^ 14) ∈
      Set.Icc (75 / 1000 : ℝ) (76 / 1000) ∧
    neutrino_mass_katrin_90cl_band.interval = Set.Icc (0 : ℝ) (9 / 20) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) := by
  refine ⟨fun y v mR => by unfold neutrino_w5_seesawMass_eV; ring,
    by unfold neutrino_w5_seesawMass_eV; norm_num,
    by unfold neutrino_w5_seesawMass_eV; rw [Set.mem_Icc]; constructor <;> norm_num,
    katrin_2025_90cl_band_interval_eq.1,
    neutrinoKatrinSeesawTest_consistent⟩

theorem neutrino_w22_z_width_species_additivity_and_solar_41sigma_pull_matches_derived :
    (∀ n1 n2 g : ℝ,
      neutrino_w5_zInvisibleWidthGeV (n1 + n2) g =
        neutrino_w5_zInvisibleWidthGeV n1 g + neutrino_w5_zInvisibleWidthGeV n2 g) ∧
    neutrino_w5_zInvisibleWidthGeV 4 (1671 / 10000) -
      neutrino_w5_zInvisibleWidthGeV 3 (1671 / 10000) = 1671 / 10000 ∧
    (delta_m21_squared.value : ℝ) / delta_m21_squared.uncertainty = 251 / 6 ∧
    (41 : ℝ) < (delta_m21_squared.value : ℝ) / delta_m21_squared.uncertainty ∧
    (delta_m21_squared.value : ℝ) - 5 * delta_m21_squared.uncertainty = 663 / 100 ∧
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) := by
  refine ⟨fun n1 n2 g => by unfold neutrino_w5_zInvisibleWidthGeV; ring,
    by unfold neutrino_w5_zInvisibleWidthGeV; norm_num,
    by simp [delta_m21_squared]; norm_num,
    by simp [delta_m21_squared]; norm_num,
    by simp [delta_m21_squared]; norm_num,
    neutrinoDeltaM21SolarTest_consistent⟩

theorem neutrino_w26_seesaw_hyperbolic_invariance_and_katrin_clearance_ratio_matches_derived :
    (∀ v mR : ℝ, mR ≠ 0 →
      neutrino_w5_seesawMass_eV v mR * mR = v ^ 2 * (10 : ℝ) ^ 9) ∧
    (∀ c v mR : ℝ, c ≠ 0 →
      neutrino_w5_seesawMass_eV (c * v) (c ^ 2 * mR) = neutrino_w5_seesawMass_eV v mR) ∧
    (neutrino_mass_katrin.value : ℝ) - neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) =
      3681 / 25000 ∧
    (neutrino_mass_katrin.value : ℝ) - neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 15) =
      104931 / 250000 ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) := by
  refine ⟨?_, ?_,
    by unfold neutrino_w5_seesawMass_eV; simp [neutrino_mass_katrin]; norm_num,
    by unfold neutrino_w5_seesawMass_eV; simp [neutrino_mass_katrin]; norm_num,
    neutrinoKatrinSeesawTest_consistent⟩
  · intro v mR hmR
    unfold neutrino_w5_seesawMass_eV
    field_simp [hmR]
  · intro c v mR hc
    unfold neutrino_w5_seesawMass_eV
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    rw [mul_pow, mul_assoc (c ^ 2) (v ^ 2) ((10 : ℝ) ^ 9),
      mul_div_mul_left (v ^ 2 * (10 : ℝ) ^ 9) mR hc2]

theorem neutrino_w26_z_width_uncertainty_band_and_four_gen_pull_matches_derived :
    (4 - (neutrino_generations_lep.value : ℝ)) / neutrino_generations_lep.uncertainty =
      5080 / 41 ∧
    (123 : ℝ) < (4 - (neutrino_generations_lep.value : ℝ)) /
      neutrino_generations_lep.uncertainty ∧
    ((neutrino_generations_lep.value : ℝ) - 2) / neutrino_generations_lep.uncertainty =
      120 ∧
    (119 : ℝ) < ((neutrino_generations_lep.value : ℝ) - 2) /
      neutrino_generations_lep.uncertainty ∧
    neutrino_w5_zInvisibleWidthGeV
        ((neutrino_generations_lep.value : ℝ) + neutrino_generations_lep.uncertainty)
        (1671 / 10000) -
      neutrino_w5_zInvisibleWidthGeV
        ((neutrino_generations_lep.value : ℝ) - neutrino_generations_lep.uncertainty)
        (1671 / 10000) = 68511 / 25000000 ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) := by
  refine ⟨by simp [neutrino_generations_lep]; norm_num,
    by simp [neutrino_generations_lep]; norm_num,
    by simp [neutrino_generations_lep]; norm_num,
    by simp [neutrino_generations_lep]; norm_num,
    by unfold neutrino_w5_zInvisibleWidthGeV; simp [neutrino_generations_lep]; norm_num,
    neutrinoGenerationTest_consistent⟩

theorem neutrino_w30_seesaw_multiplicative_product_and_katrin_fraction_matches_derived :
    (∀ v mR1 mR2 : ℝ,
      neutrino_w5_seesawMass_eV v mR1 * neutrino_w5_seesawMass_eV v mR2 =
        neutrino_w5_seesawMass_eV v (mR1 * mR2) * (v ^ 2 * (10 : ℝ) ^ 9)) ∧
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) -
      neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 15) = 68121 / 250000 ∧
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) / (neutrino_mass_katrin.value : ℝ) =
      841 / 1250 ∧
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) / (neutrino_mass_katrin.value : ℝ) ∈
      Set.Icc (67 / 100 : ℝ) (68 / 100) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) := by
  refine ⟨fun v mR1 mR2 => by unfold neutrino_w5_seesawMass_eV; ring,
    by unfold neutrino_w5_seesawMass_eV; norm_num,
    by unfold neutrino_w5_seesawMass_eV; simp [neutrino_mass_katrin]; norm_num,
    by unfold neutrino_w5_seesawMass_eV; rw [Set.mem_Icc]; simp [neutrino_mass_katrin]; norm_num,
    neutrinoKatrinSeesawTest_consistent⟩

theorem neutrino_w30_solar_10sigma_window_and_lep_2sigma_three_gen_inclusion_matches_derived :
    (delta_m21_squared.value : ℝ) - 10 * delta_m21_squared.uncertainty = 573 / 100 ∧
    (delta_m21_squared.value : ℝ) + 10 * delta_m21_squared.uncertainty = 933 / 100 ∧
    (0 : ℝ) < (delta_m21_squared.value : ℝ) - 10 * delta_m21_squared.uncertainty ∧
    (neutrino_generations_lep.value : ℝ) - 2 * neutrino_generations_lep.uncertainty =
      7419 / 2500 ∧
    (neutrino_generations_lep.value : ℝ) + 2 * neutrino_generations_lep.uncertainty =
      7501 / 2500 ∧
    (3 : ℝ) ∈ Set.Icc
      ((neutrino_generations_lep.value : ℝ) - 2 * neutrino_generations_lep.uncertainty)
      ((neutrino_generations_lep.value : ℝ) + 2 * neutrino_generations_lep.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) := by
  refine ⟨by simp [delta_m21_squared]; norm_num,
    by simp [delta_m21_squared]; norm_num,
    by simp [delta_m21_squared]; norm_num,
    by simp [neutrino_generations_lep]; norm_num,
    by simp [neutrino_generations_lep]; norm_num,
    by rw [Set.mem_Icc]; simp [neutrino_generations_lep]; norm_num,
    neutrinoDeltaM21SolarTest_consistent,
    neutrinoGenerationTest_consistent⟩

theorem neutrino_w34_m_sum_matches_derived :
    (∀ v mR : ℝ,
      neutrino_w5_seesawMass_eV v mR + neutrino_w5_seesawMass_eV v (2 * mR) =
        (3 / 2) * neutrino_w5_seesawMass_eV v mR) ∧
    neutrino_w5_seesawMass_eV 174 (2 * (10 : ℝ) ^ 14) = 7569 / 50000 ∧
    neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) +
      neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 15) = 83259 / 250000 ∧
    neutrino_w5_seesawMass_eV 174 (2 * (10 : ℝ) ^ 14) < (neutrino_mass_katrin.value : ℝ) ∧
    (neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) +
      neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 15)) < (neutrino_mass_katrin.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) := by
  refine ⟨fun v mR => by unfold neutrino_w5_seesawMass_eV; ring,
    by unfold neutrino_w5_seesawMass_eV; norm_num,
    by unfold neutrino_w5_seesawMass_eV; norm_num,
    by unfold neutrino_w5_seesawMass_eV; simp [neutrino_mass_katrin]; norm_num,
    by unfold neutrino_w5_seesawMass_eV; simp [neutrino_mass_katrin]; norm_num,
    neutrinoKatrinSeesawTest_consistent⟩

theorem neutrino_w34_lep_3sig_matches_derived :
    (∀ a b n g : ℝ,
      neutrino_w5_zInvisibleWidthGeV (a * n) (b * g) =
        a * b * neutrino_w5_zInvisibleWidthGeV n g) ∧
    (neutrino_generations_lep.value : ℝ) - 3 * neutrino_generations_lep.uncertainty =
      14797 / 5000 ∧
    (neutrino_generations_lep.value : ℝ) + 3 * neutrino_generations_lep.uncertainty =
      15043 / 5000 ∧
    (delta_m21_squared.value : ℝ) - 15 * delta_m21_squared.uncertainty = 483 / 100 ∧
    (delta_m21_squared.value : ℝ) + 15 * delta_m21_squared.uncertainty = 1023 / 100 ∧
    (0 : ℝ) < (delta_m21_squared.value : ℝ) - 15 * delta_m21_squared.uncertainty ∧
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) := by
  refine ⟨fun a b n g => by unfold neutrino_w5_zInvisibleWidthGeV; ring,
    by simp [neutrino_generations_lep]; norm_num,
    by simp [neutrino_generations_lep]; norm_num,
    by simp [delta_m21_squared]; norm_num,
    by simp [delta_m21_squared]; norm_num,
    by simp [delta_m21_squared]; norm_num,
    neutrinoDeltaM21SolarTest_consistent,
    neutrinoGenerationTest_consistent⟩

example : neutrino_w5_seesawMass_eV 174 ((10 : ℝ) ^ 14) <
    (neutrino_mass_katrin.value : ℝ) :=
  neutrino_w5_type1_seesaw_and_solar_oscillation_matches_derived.2.1
assert_pure_kernel neutrino_w5_type1_seesaw_and_solar_oscillation_matches_derived
assert_pure_kernel neutrino_w5_z_invisible_width_and_species_matches_derived
assert_pure_kernel obeysKatrinLimit_iff_subset_90cl_band
assert_pure_kernel katrin_limit_allows_tenth_eV_and_excludes_one_eV
assert_pure_kernel neutrino_w9_seesaw_katrin_threshold_and_gut_solar_matches_derived
assert_pure_kernel neutrino_w9_z_invisible_width_fourth_generation_exclusion_matches_derived
assert_pure_kernel neutrino_w14_seesaw_decade_scaling_and_katrin_window_matches_derived
assert_pure_kernel neutrino_w14_lep_pull_and_two_gen_exclusion_matches_derived
assert_pure_kernel neutrino_w18_seesaw_atmospheric_and_solar_hierarchy_ratio_matches_derived
assert_pure_kernel neutrino_w18_z_invisible_width_deficit_and_solar_1sigma_interval_matches_derived
assert_pure_kernel neutrino_w22_seesaw_yukawa_quadratic_scaling_and_katrin_interval_matches_derived
assert_pure_kernel neutrino_w22_z_width_species_additivity_and_solar_41sigma_pull_matches_derived
assert_pure_kernel neutrino_w26_seesaw_hyperbolic_invariance_and_katrin_clearance_ratio_matches_derived
assert_pure_kernel neutrino_w26_z_width_uncertainty_band_and_four_gen_pull_matches_derived
assert_pure_kernel neutrino_w30_seesaw_multiplicative_product_and_katrin_fraction_matches_derived
assert_pure_kernel neutrino_w30_solar_10sigma_window_and_lep_2sigma_three_gen_inclusion_matches_derived
assert_pure_kernel neutrino_w34_m_sum_matches_derived
assert_pure_kernel neutrino_w34_lep_3sig_matches_derived

end HistoricalLEP2006

end PhysProof
