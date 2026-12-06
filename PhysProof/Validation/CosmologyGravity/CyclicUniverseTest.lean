import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.CosmologyGravity.CMBTest
import PhysProof.Physics.Cosmology.CyclicUniverse.BoltzmannBrainBound
import PhysProof.Physics.Cosmology.CyclicUniverse.CommensurabilityOrigin
import PhysProof.Physics.Cosmology.CyclicUniverse.DeSitterConstraints
import PhysProof.Physics.Cosmology.CyclicUniverse.FineTuning
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Pi.Bounds

/-! Quantum Cyclic Universe Validation — Empirical grounding of Carroll-Diachenko-Dulani (2026) finite-dimensional quantum cyclic cosmology. -/

set_option linter.style.longLine false
namespace PhysProof

def de_sitter_entropy_log10 : Measurement where
  experimentName := "de Sitter entropy (log10 S_dS/k_B)"
  source := "Planck Collaboration, A&A 641, A6 (2020); S_dS = 3π/(Λ G ℏ)"
  doi := "10.1051/0004-6361/201833910"
  year := 2020
  value := 122
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def de_sitter_temperature_log10_eV : Measurement where
  experimentName := "de Sitter temperature (log10 T_dS/eV)"
  source := "Gibbons & Hawking, Phys. Rev. D 15, 2738 (1977)"
  doi := "10.1103/PhysRevD.15.2738"
  year := 1977
  value := -33
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def observable_universe_entropy_log10 : Measurement where
  experimentName := "Observable-universe entropy (log10 S/k_B)"
  source := "Egan & Lineweaver, ApJ 710, 1825 (2010)"
  doi := "10.1088/0004-637X/710/2/1825"
  year := 2010
  value := 104
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem de_sitter_entropy_huge :
    (100 : ℝ) < (de_sitter_entropy_log10.value : ℝ) := by
  norm_num [de_sitter_entropy_log10]

theorem de_sitter_temperature_subeV :
    (de_sitter_temperature_log10_eV.value : ℝ) < 0 := by
  norm_num [de_sitter_temperature_log10_eV]

theorem hilbert_dimension_dwarfs_universe :
    (observable_universe_entropy_log10.value : ℝ) < de_sitter_entropy_log10.value := by
  norm_num [observable_universe_entropy_log10, de_sitter_entropy_log10]

theorem cyclic_universe_window_and_de_sitter_scale :
    ((10 : ℝ) ^ 10 < Real.exp ((10 : ℝ) ^ 66)) ∧
    (observable_universe_entropy_log10.value : ℝ) < de_sitter_entropy_log10.value := by
  exact ⟨CyclicUniverse.bb_window_nonempty, hilbert_dimension_dwarfs_universe⟩

inductive DeSitterEntropyTest : Type

noncomputable instance : TestablePrediction DeSitterEntropyTest where
  theoreticalBound := Set.Icc 118 126
  measurement := de_sitter_entropy_log10

theorem deSitterEntropyTest_consistent :
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) := by
  change de_sitter_entropy_log10.consistentWith (Set.Icc 118 126)
  apply Measurement.consistentWith_Icc
  · simp [de_sitter_entropy_log10]; norm_num
  · simp [de_sitter_entropy_log10]; norm_num

inductive DeSitterTemperatureTest : Type

noncomputable instance : TestablePrediction DeSitterTemperatureTest where
  theoreticalBound := Set.Icc (-35) (-31)
  measurement := de_sitter_temperature_log10_eV

theorem deSitterTemperatureTest_consistent :
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) := by
  change de_sitter_temperature_log10_eV.consistentWith (Set.Icc (-35) (-31))
  apply Measurement.consistentWith_Icc
  · simp [de_sitter_temperature_log10_eV]; norm_num
  · simp [de_sitter_temperature_log10_eV]; norm_num

inductive UniverseEntropyTest : Type

noncomputable instance : TestablePrediction UniverseEntropyTest where
  theoreticalBound := Set.Icc 100 108
  measurement := observable_universe_entropy_log10

theorem universeEntropyTest_consistent :
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) := by
  change observable_universe_entropy_log10.consistentWith (Set.Icc 100 108)
  apply Measurement.consistentWith_Icc
  · simp [observable_universe_entropy_log10]; norm_num
  · simp [observable_universe_entropy_log10]; norm_num

open CyclicUniverse

theorem desitter_entropy_grows_as_Lambda_shrinks :
    dS_entropy 1 2 < dS_entropy 1 1 :=
  dS_entropy_strictAnti (by norm_num) (by norm_num) (by norm_num)

theorem generic_spectrum_is_approximately_commensurable :
    ∃ (E' : Fin 3 → ℝ) (ω : ℝ),
      Commensurable E' ω ∧
        ∀ k, |(![Real.sqrt 2, Real.pi, Real.sqrt 3] : Fin 3 → ℝ) k - E' k| < (1 / 100 : ℝ) :=
  commensurable_dense (![Real.sqrt 2, Real.pi, Real.sqrt 3] : Fin 3 → ℝ) (by norm_num)

theorem bb_threshold_is_exponential (Noo : ℝ) :
    Noo / (Real.exp (-(10 : ℝ) ^ 66) * 1) = Noo * Real.exp ((10 : ℝ) ^ 66) / 1 :=
  bb_threshold_via_entropy (by norm_num)

noncomputable def measuredLambdaPlanck : ℝ := 2888 / 10 ^ 125

theorem measuredLambdaPlanck_pos : 0 < measuredLambdaPlanck := by
  unfold measuredLambdaPlanck; positivity

theorem dS_entropy_measured_bracket :
    (10 : ℝ) ^ 120 ≤ dS_entropy 1 measuredLambdaPlanck ∧
      dS_entropy 1 measuredLambdaPlanck ≤ 10 ^ 125 := by
  have hval : dS_entropy 1 measuredLambdaPlanck = 3 * Real.pi / (2888 / 10 ^ 125) := by
    unfold dS_entropy measuredLambdaPlanck; rw [one_mul]
  rw [hval]
  refine ⟨?_, ?_⟩
  · calc (10 : ℝ) ^ 120 ≤ 9 / (2888 / 10 ^ 125 : ℝ) := by norm_num
      _ ≤ 3 * Real.pi / (2888 / 10 ^ 125) := by gcongr; linarith [Real.pi_gt_three]
  · calc 3 * Real.pi / (2888 / 10 ^ 125 : ℝ)
        ≤ (945 / 100) / (2888 / 10 ^ 125) := by gcongr; linarith [Real.pi_lt_d2]
      _ ≤ (10 : ℝ) ^ 125 := by norm_num

theorem dS_entropy_log10_band_derived :
    Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∈ Set.Icc (120 : ℝ) 125 := by
  obtain ⟨hlo, hhi⟩ := dS_entropy_measured_bracket
  have hSpos : 0 < dS_entropy 1 measuredLambdaPlanck := by
    have : (0 : ℝ) < 10 ^ 120 := by positivity
    linarith
  have h120 : Real.logb 10 ((10 : ℝ) ^ 120) = 120 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]; norm_num
  have h125 : Real.logb 10 ((10 : ℝ) ^ 125) = 125 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]; norm_num
  refine ⟨?_, ?_⟩
  · calc (120 : ℝ) = Real.logb 10 ((10 : ℝ) ^ 120) := h120.symm
      _ ≤ Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hlo
  · calc Real.logb 10 (dS_entropy 1 measuredLambdaPlanck)
        ≤ Real.logb 10 ((10 : ℝ) ^ 125) :=
          Real.logb_le_logb_of_le (by norm_num) hSpos hhi
      _ = 125 := h125

theorem de_sitter_entropy_log10_band_is_derived :
    Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∈ Set.Icc (118 : ℝ) 126 :=
  Set.Icc_subset_Icc (by norm_num) (by norm_num) dS_entropy_log10_band_derived

theorem de_sitter_entropy_log10_matches_derived :
    Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∈ Set.Icc (120 : ℝ) 125 ∧
      Set.Icc (120 : ℝ) 125 ⊆ Set.Icc (118 : ℝ) 126 ∧
      de_sitter_entropy_log10.consistentWith (Set.Icc (118 : ℝ) 126) := by
  refine ⟨dS_entropy_log10_band_derived, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · apply Measurement.consistentWith_Icc
    · simp [de_sitter_entropy_log10]; norm_num
    · simp [de_sitter_entropy_log10]; norm_num

theorem derived_dS_entropy_exceeds_universe_band :
    (108 : ℝ) < Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∧
      Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∉ Set.Icc (100 : ℝ) 108 := by
  have h120 : (120 : ℝ) ≤ Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) :=
    (Set.mem_Icc.mp dS_entropy_log10_band_derived).1
  refine ⟨by linarith, ?_⟩
  rw [Set.mem_Icc]
  rintro ⟨_, hup⟩
  linarith

noncomputable def measuredDeSitterPatch : DeSitterPatch where
  H := Real.sqrt (measuredLambdaPlanck / 3)
  G := 1
  H_pos := Real.sqrt_pos.mpr (div_pos measuredLambdaPlanck_pos (by norm_num))
  G_pos := one_pos

theorem measuredDeSitterPatch_cosmologicalConstant :
    measuredDeSitterPatch.cosmologicalConstant = measuredLambdaPlanck := by
  unfold DeSitterPatch.cosmologicalConstant measuredDeSitterPatch
  rw [Real.sq_sqrt (le_of_lt (div_pos measuredLambdaPlanck_pos (by norm_num))),
    mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]

noncomputable def planckEnergy_eV : ℝ := 122089 * 10 ^ 23

noncomputable def derived_dS_temperature_eV : ℝ :=
  measuredDeSitterPatch.temperature * planckEnergy_eV

theorem derived_dS_temperature_eV_eq :
    derived_dS_temperature_eV
      = Real.sqrt (measuredLambdaPlanck / 3) / (2 * Real.pi) * planckEnergy_eV := rfl

theorem measuredH_bracket :
    (98 : ℝ) / 10 ^ 63 ≤ Real.sqrt (measuredLambdaPlanck / 3) ∧
      Real.sqrt (measuredLambdaPlanck / 3) ≤ 99 / 10 ^ 63 := by
  constructor
  · rw [show (98 : ℝ) / 10 ^ 63 = Real.sqrt ((98 / 10 ^ 63) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    unfold measuredLambdaPlanck
    norm_num
  · rw [show (99 : ℝ) / 10 ^ 63 = Real.sqrt ((99 / 10 ^ 63) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    unfold measuredLambdaPlanck
    norm_num

theorem derived_dS_temperature_eV_bracket :
    (1 : ℝ) / 10 ^ 34 ≤ derived_dS_temperature_eV ∧
      derived_dS_temperature_eV ≤ 1 / 10 ^ 33 := by
  obtain ⟨hlo, hhi⟩ := measuredH_bracket
  rw [derived_dS_temperature_eV_eq]
  unfold planckEnergy_eV
  constructor
  · calc (1 : ℝ) / 10 ^ 34
        ≤ (98 / 10 ^ 63) / (63 / 10) * (122089 * 10 ^ 23) := by norm_num
      _ ≤ Real.sqrt (measuredLambdaPlanck / 3) / (2 * Real.pi) * (122089 * 10 ^ 23) := by
          (gcongr; linarith [Real.pi_lt_d2, Real.pi_gt_three])
  · calc Real.sqrt (measuredLambdaPlanck / 3) / (2 * Real.pi) * (122089 * 10 ^ 23)
        ≤ (99 / 10 ^ 63) / (2 * 3) * (122089 * 10 ^ 23) := by
          (gcongr; linarith [Real.pi_lt_d2, Real.pi_gt_three])
      _ ≤ 1 / 10 ^ 33 := by norm_num

theorem dS_temperature_log10_band_derived :
    Real.logb 10 derived_dS_temperature_eV ∈ Set.Icc (-34 : ℝ) (-33) := by
  obtain ⟨hlo, hhi⟩ := derived_dS_temperature_eV_bracket
  have hTpos : 0 < derived_dS_temperature_eV :=
    lt_of_lt_of_le (by positivity) hlo
  have hlog : ∀ n : ℕ, Real.logb 10 ((1 : ℝ) / 10 ^ n) = -(n : ℝ) := by
    intro n
    rw [one_div, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
    ring
  refine ⟨?_, ?_⟩
  · calc (-34 : ℝ) = Real.logb 10 ((1 : ℝ) / 10 ^ 34) := by rw [hlog]; norm_num
      _ ≤ Real.logb 10 derived_dS_temperature_eV :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hlo
  · calc Real.logb 10 derived_dS_temperature_eV
        ≤ Real.logb 10 ((1 : ℝ) / 10 ^ 33) :=
          Real.logb_le_logb_of_le (by norm_num) hTpos hhi
      _ = -33 := by rw [hlog]; norm_num

theorem de_sitter_temperature_log10_matches_derived :
    Real.logb 10 derived_dS_temperature_eV ∈ Set.Icc (-34 : ℝ) (-33) ∧
      Set.Icc (-34 : ℝ) (-33) ⊆ Set.Icc (-35 : ℝ) (-31) ∧
      de_sitter_temperature_log10_eV.consistentWith (Set.Icc (-35 : ℝ) (-31)) := by
  refine ⟨dS_temperature_log10_band_derived, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · apply Measurement.consistentWith_Icc
    · simp [de_sitter_temperature_log10_eV]; norm_num
    · simp [de_sitter_temperature_log10_eV]; norm_num

def megaparsec_m : ℚ := 3085677581 * 10 ^ 13

def planckLength_m : ℚ := 1616255 / 10 ^ 41

theorem measuredLambdaPlanck_flat_LCDM_corner_bracket :
    3 * ((dark_energy_density.value : ℝ) - dark_energy_density.uncertainty) *
        (((hubble_planck.value : ℝ) - hubble_planck.uncertainty) * 1000
          / megaparsec_m / 299792458 * planckLength_m) ^ 2
      ≤ measuredLambdaPlanck ∧
    measuredLambdaPlanck
      ≤ 3 * ((dark_energy_density.value : ℝ) + dark_energy_density.uncertainty) *
          (((hubble_planck.value : ℝ) + hubble_planck.uncertainty) * 1000
            / megaparsec_m / 299792458 * planckLength_m) ^ 2 := by
  unfold measuredLambdaPlanck megaparsec_m planckLength_m
  simp only [hubble_planck, dark_energy_density]
  push_cast
  constructor <;> norm_num

noncomputable def cyclic_w5_entropyGapDex (s_dS_log10 s_obs_log10 : ℝ) : ℝ :=
  s_dS_log10 - s_obs_log10

noncomputable def cyclic_w5_flatLCDMLambdaPlanck (omega_lambda H0 : ℝ) : ℝ :=
  3 * omega_lambda * (H0 * 1000 / megaparsec_m / 299792458 * planckLength_m) ^ 2

theorem cyclic_w5_entropy_hierarchy_gap_matches_derived :
    cyclic_w5_entropyGapDex (de_sitter_entropy_log10.value : ℝ)
      (observable_universe_entropy_log10.value : ℝ) = 18 ∧
    (∀ s_obs ∈ observable_universe_entropy_log10.interval,
      cyclic_w5_entropyGapDex (Real.logb 10 (dS_entropy 1 measuredLambdaPlanck)) s_obs ∈
        Set.Icc (15 : ℝ) 22) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) := by
  refine ⟨?_, ?_, universeEntropyTest_consistent, deSitterEntropyTest_consistent⟩
  · unfold cyclic_w5_entropyGapDex
    simp [de_sitter_entropy_log10, observable_universe_entropy_log10]
    norm_num
  · intro s_obs hobs
    have hdS := dS_entropy_log10_band_derived
    rw [Set.mem_Icc] at hdS
    rw [Measurement.interval, Set.mem_Icc] at hobs
    simp only [observable_universe_entropy_log10] at hobs
    push_cast at hobs
    unfold cyclic_w5_entropyGapDex
    rw [Set.mem_Icc]
    constructor <;> linarith [hdS.1, hdS.2, hobs.1, hobs.2]

theorem cyclic_w5_lambda_planck_closure_matches_derived :
    cyclic_w5_flatLCDMLambdaPlanck
      ((dark_energy_density.value : ℝ) - dark_energy_density.uncertainty)
      ((hubble_planck.value : ℝ) - hubble_planck.uncertainty) ≤ measuredLambdaPlanck ∧
    measuredLambdaPlanck ≤
      cyclic_w5_flatLCDMLambdaPlanck
        ((dark_energy_density.value : ℝ) + dark_energy_density.uncertainty)
        ((hubble_planck.value : ℝ) + hubble_planck.uncertainty) ∧
    measuredDeSitterPatch.cosmologicalConstant = measuredLambdaPlanck ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) := by
  refine ⟨measuredLambdaPlanck_flat_LCDM_corner_bracket.1,
          measuredLambdaPlanck_flat_LCDM_corner_bracket.2,
          measuredDeSitterPatch_cosmologicalConstant,
          deSitterTemperatureTest_consistent⟩

theorem cyclic_s987_patch_entropy_and_area_matches_derived :
    measuredDeSitterPatch.entropy = dS_entropy 1 measuredLambdaPlanck ∧
    measuredDeSitterPatch.horizonArea = 4 * dS_entropy 1 measuredLambdaPlanck ∧
    measuredDeSitterPatch.horizonArea ∈
      Set.Icc (4 * (10 : ℝ) ^ 120) (4 * (10 : ℝ) ^ 125) ∧
    Real.logb 10 measuredDeSitterPatch.entropy ∈
      TestablePrediction.theoreticalBound (alpha := DeSitterEntropyTest) := by
  have hent : measuredDeSitterPatch.entropy = dS_entropy 1 measuredLambdaPlanck := by
    rw [measuredDeSitterPatch.entropy_eq_via_Lambda,
        measuredDeSitterPatch_cosmologicalConstant]
    rfl
  have harea : measuredDeSitterPatch.horizonArea = 4 * dS_entropy 1 measuredLambdaPlanck := by
    have h4 : measuredDeSitterPatch.entropy = measuredDeSitterPatch.horizonArea / 4 := by
      simpa [measuredDeSitterPatch] using measuredDeSitterPatch.entropy_eq_area_div_four
    linarith [hent, h4]
  obtain ⟨hlo, hhi⟩ := dS_entropy_measured_bracket
  refine ⟨hent, harea, ?_, ?_⟩
  · rw [harea, Set.mem_Icc]
    constructor <;> linarith
  · rw [hent]
    exact de_sitter_entropy_log10_band_is_derived

theorem cyclic_s987_entropy_temperature_product_matches_derived :
    measuredDeSitterPatch.entropy * measuredDeSitterPatch.temperature =
      measuredDeSitterPatch.horizonRadius / 2 ∧
    measuredDeSitterPatch.entropy * measuredDeSitterPatch.temperature ∈
      Set.Icc ((10 : ℝ) ^ 63 / 198) ((10 : ℝ) ^ 63 / 196) ∧
    Real.logb 10 derived_dS_temperature_eV ∈
      TestablePrediction.theoreticalBound (alpha := DeSitterTemperatureTest) := by
  have hprod :
      measuredDeSitterPatch.entropy * measuredDeSitterPatch.temperature =
        1 / (2 * Real.sqrt (measuredLambdaPlanck / 3)) := by
    simpa [measuredDeSitterPatch] using measuredDeSitterPatch.entropy_temperature_product
  have hrad :
      measuredDeSitterPatch.entropy * measuredDeSitterPatch.temperature =
        measuredDeSitterPatch.horizonRadius / 2 := by
    rw [hprod]
    unfold DeSitterPatch.horizonRadius measuredDeSitterPatch
    ring
  obtain ⟨hlo, hhi⟩ := measuredH_bracket
  have hpos : (0 : ℝ) < 2 * Real.sqrt (measuredLambdaPlanck / 3) := by linarith [hlo]
  refine ⟨hrad, ?_, ?_⟩
  · rw [hprod, Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hhi]
    · rw [div_le_iff₀ hpos]; linarith [hlo]
  · exact de_sitter_temperature_log10_matches_derived.2.1 dS_temperature_log10_band_derived

example : cyclic_w5_entropyGapDex 122 104 = 18 := by
  unfold cyclic_w5_entropyGapDex; norm_num

noncomputable def cyclic_s991_temperatureEntropyLogSpan (s_dS_log10 t_dS_log10 : ℝ) : ℝ :=
  s_dS_log10 - t_dS_log10

theorem cyclic_s991_horizon_radius_and_hubble_reciprocity_matches_derived :
    measuredDeSitterPatch.horizonRadius * measuredDeSitterPatch.H = 1 ∧
    2 * (measuredDeSitterPatch.entropy * measuredDeSitterPatch.temperature) =
      measuredDeSitterPatch.horizonRadius ∧
    measuredDeSitterPatch.horizonRadius ∈
      Set.Icc ((10 : ℝ) ^ 63 / 99) ((10 : ℝ) ^ 63 / 98) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) := by
  have hH_ne : measuredDeSitterPatch.H ≠ 0 := ne_of_gt measuredDeSitterPatch.H_pos
  have hrecip : measuredDeSitterPatch.horizonRadius * measuredDeSitterPatch.H = 1 := by
    unfold DeSitterPatch.horizonRadius
    exact one_div_mul_cancel hH_ne
  have h2prod : 2 * (measuredDeSitterPatch.entropy * measuredDeSitterPatch.temperature) =
      measuredDeSitterPatch.horizonRadius := by
    rw [cyclic_s987_entropy_temperature_product_matches_derived.1]
    ring
  obtain ⟨hlo, hhi⟩ := measuredH_bracket
  have hpos : (0 : ℝ) < Real.sqrt (measuredLambdaPlanck / 3) := by linarith [hlo]
  refine ⟨hrecip, h2prod, ?_, deSitterEntropyTest_consistent⟩
  unfold DeSitterPatch.horizonRadius measuredDeSitterPatch
  dsimp
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hpos]; linarith [hhi]
  · rw [div_le_iff₀ hpos]; linarith [hlo]

theorem cyclic_s991_dS_entropy_scaling_and_temperature_hierarchy_matches_derived :
    (∀ G L c : ℝ, c ≠ 0 → dS_entropy G (c * L) = dS_entropy G L / c) ∧
    (∀ G L : ℝ, G ≠ 0 → L ≠ 0 → dS_entropy G L * (G * L) = 3 * Real.pi) ∧
    cyclic_s991_temperatureEntropyLogSpan
      (de_sitter_entropy_log10.value : ℝ)
      (de_sitter_temperature_log10_eV.value : ℝ) = 155 ∧
    cyclic_s991_temperatureEntropyLogSpan
      (Real.logb 10 (dS_entropy 1 measuredLambdaPlanck))
      (Real.logb 10 derived_dS_temperature_eV) ∈ Set.Icc (153 : ℝ) 159 ∧
    Real.logb 10 (dS_entropy 1 measuredLambdaPlanck) ∉ Set.Icc (100 : ℝ) 108 ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) := by
  have hdS := dS_entropy_log10_band_derived
  have hT := dS_temperature_log10_band_derived
  rw [Set.mem_Icc] at hdS hT
  refine ⟨?_, ?_, ?_, ?_, derived_dS_entropy_exceeds_universe_band.2,
    deSitterTemperatureTest_consistent, universeEntropyTest_consistent⟩
  · intro G L c hc
    unfold dS_entropy
    ring
  · intro G L hG hL
    unfold dS_entropy
    have hGL : G * L ≠ 0 := mul_ne_zero hG hL
    exact div_mul_cancel₀ (3 * Real.pi) hGL
  · unfold cyclic_s991_temperatureEntropyLogSpan
    simp [de_sitter_entropy_log10, de_sitter_temperature_log10_eV]
    norm_num
  · unfold cyclic_s991_temperatureEntropyLogSpan
    rw [Set.mem_Icc]
    constructor <;> linarith [hdS.1, hdS.2, hT.1, hT.2]

noncomputable def cyclic_s995_gibbonsHawkingTempFromRadius (R_H : ℝ) : ℝ :=
  1 / (2 * Real.pi * R_H)

noncomputable def cyclic_s995_bekensteinAreaFromRadius (R_H : ℝ) : ℝ :=
  4 * Real.pi * R_H ^ 2

noncomputable def cyclic_s995_obsEntropyToTempLogSpan (s_obs_log10 t_dS_log10 : ℝ) : ℝ :=
  s_obs_log10 - t_dS_log10

theorem cyclic_s995_horizon_temperature_area_law_and_planck_temp_bracket_matches_derived :
    (∀ R_H : ℝ, R_H ≠ 0 →
      cyclic_s995_bekensteinAreaFromRadius R_H *
        (cyclic_s995_gibbonsHawkingTempFromRadius R_H) ^ 2 = 1 / Real.pi) ∧
    cyclic_s995_gibbonsHawkingTempFromRadius measuredDeSitterPatch.horizonRadius =
      measuredDeSitterPatch.temperature ∧
    cyclic_s995_bekensteinAreaFromRadius measuredDeSitterPatch.horizonRadius =
      measuredDeSitterPatch.horizonArea ∧
    2 * Real.pi * measuredDeSitterPatch.temperature ∈
      Set.Icc (98 / (10 : ℝ) ^ 63) (99 / (10 : ℝ) ^ 63) ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hH_ne : measuredDeSitterPatch.H ≠ 0 := ne_of_gt measuredDeSitterPatch.H_pos
  refine ⟨?_, ?_, ?_, ?_, deSitterTemperatureTest_consistent⟩
  · intro R_H hR
    unfold cyclic_s995_bekensteinAreaFromRadius cyclic_s995_gibbonsHawkingTempFromRadius
    field_simp [hR, hpi_ne]
    ring
  · unfold cyclic_s995_gibbonsHawkingTempFromRadius DeSitterPatch.horizonRadius
      DeSitterPatch.temperature
    field_simp [hH_ne, hpi_ne]
  · unfold cyclic_s995_bekensteinAreaFromRadius DeSitterPatch.horizonRadius
      DeSitterPatch.horizonArea
    field_simp [hH_ne]
  · have h2piT : 2 * Real.pi * measuredDeSitterPatch.temperature =
        Real.sqrt (measuredLambdaPlanck / 3) := by
      unfold DeSitterPatch.temperature measuredDeSitterPatch
      dsimp
      field_simp [hpi_ne]
    rw [h2piT]
    exact measuredH_bracket

theorem cyclic_s995_three_scale_log_telescoping_and_lambda_scaling_matches_derived :
    (∀ s_dS s_obs t_dS : ℝ,
      cyclic_w5_entropyGapDex s_dS s_obs +
        cyclic_s995_obsEntropyToTempLogSpan s_obs t_dS =
        cyclic_s991_temperatureEntropyLogSpan s_dS t_dS) ∧
    (∀ omega_lambda H0 c : ℝ,
      cyclic_w5_flatLCDMLambdaPlanck (c * omega_lambda) H0 =
        c * cyclic_w5_flatLCDMLambdaPlanck omega_lambda H0 ∧
      cyclic_w5_flatLCDMLambdaPlanck omega_lambda (c * H0) =
        c ^ 2 * cyclic_w5_flatLCDMLambdaPlanck omega_lambda H0) ∧
    cyclic_s995_obsEntropyToTempLogSpan
      (observable_universe_entropy_log10.value : ℝ)
      (de_sitter_temperature_log10_eV.value : ℝ) = 137 ∧
    (∀ s_obs ∈ observable_universe_entropy_log10.interval,
      cyclic_s995_obsEntropyToTempLogSpan s_obs
        (Real.logb 10 derived_dS_temperature_eV) ∈ Set.Icc (136 : ℝ) 139) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) := by
  have hT := dS_temperature_log10_band_derived
  rw [Set.mem_Icc] at hT
  refine ⟨?_, ?_, ?_, ?_, universeEntropyTest_consistent, deSitterEntropyTest_consistent⟩
  · intro s_dS s_obs t_dS
    unfold cyclic_w5_entropyGapDex cyclic_s995_obsEntropyToTempLogSpan
      cyclic_s991_temperatureEntropyLogSpan
    ring
  · intro omega_lambda H0 c
    unfold cyclic_w5_flatLCDMLambdaPlanck
    constructor <;> ring
  · unfold cyclic_s995_obsEntropyToTempLogSpan
    simp [observable_universe_entropy_log10, de_sitter_temperature_log10_eV]
    norm_num
  · intro s_obs hobs
    rw [Measurement.interval, Set.mem_Icc] at hobs
    simp only [observable_universe_entropy_log10] at hobs
    push_cast at hobs
    unfold cyclic_s995_obsEntropyToTempLogSpan
    rw [Set.mem_Icc]
    constructor <;> linarith [hobs.1, hobs.2, hT.1, hT.2]

noncomputable def cyclic_s999_bekensteinEntropyFromRadius (R_H : ℝ) : ℝ :=
  Real.pi * R_H ^ 2

noncomputable def cyclic_s999_lambdaFromEntropy (G S : ℝ) : ℝ :=
  3 * Real.pi / (G * S)

theorem cyclic_s999_bekenstein_entropy_radius_law_and_smarr_identity_matches_derived :
    (∀ R_H : ℝ,
      4 * cyclic_s999_bekensteinEntropyFromRadius R_H =
        cyclic_s995_bekensteinAreaFromRadius R_H) ∧
    (∀ R_H : ℝ, R_H ≠ 0 →
      cyclic_s999_bekensteinEntropyFromRadius R_H *
        cyclic_s995_gibbonsHawkingTempFromRadius R_H = R_H / 2 ∧
      cyclic_s999_bekensteinEntropyFromRadius R_H *
        (cyclic_s995_gibbonsHawkingTempFromRadius R_H) ^ 2 = 1 / (4 * Real.pi)) ∧
    cyclic_s999_bekensteinEntropyFromRadius measuredDeSitterPatch.horizonRadius =
      measuredDeSitterPatch.entropy ∧
    cyclic_s999_bekensteinEntropyFromRadius measuredDeSitterPatch.horizonRadius ∈
      Set.Icc ((10 : ℝ) ^ 120) ((10 : ℝ) ^ 125) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hent_eq :
      cyclic_s999_bekensteinEntropyFromRadius measuredDeSitterPatch.horizonRadius =
        measuredDeSitterPatch.entropy := by
    have hrad : cyclic_s999_bekensteinEntropyFromRadius measuredDeSitterPatch.horizonRadius =
        cyclic_s995_bekensteinAreaFromRadius measuredDeSitterPatch.horizonRadius / 4 := by
      unfold cyclic_s999_bekensteinEntropyFromRadius cyclic_s995_bekensteinAreaFromRadius
      ring
    have harea :=
      cyclic_s995_horizon_temperature_area_law_and_planck_temp_bracket_matches_derived.2.2.1
    have h4 : measuredDeSitterPatch.entropy = measuredDeSitterPatch.horizonArea / 4 := by
      simpa [measuredDeSitterPatch] using measuredDeSitterPatch.entropy_eq_area_div_four
    linarith [hrad, harea, h4]
  refine ⟨?_, ?_, hent_eq, ?_, deSitterEntropyTest_consistent⟩
  · intro R_H
    unfold cyclic_s999_bekensteinEntropyFromRadius cyclic_s995_bekensteinAreaFromRadius
    ring
  · intro R_H hR
    unfold cyclic_s999_bekensteinEntropyFromRadius cyclic_s995_gibbonsHawkingTempFromRadius
    constructor
    · field_simp [hR, hpi_ne]
    · field_simp [hR, hpi_ne]
      ring
  · rw [hent_eq, cyclic_s987_patch_entropy_and_area_matches_derived.1]
    exact dS_entropy_measured_bracket

theorem cyclic_s999_lambda_entropy_involution_and_interval_gap_matches_derived :
    (∀ G L : ℝ, G ≠ 0 → L ≠ 0 →
      cyclic_s999_lambdaFromEntropy G (dS_entropy G L) = L ∧
      dS_entropy G (cyclic_s999_lambdaFromEntropy G L) = L) ∧
    cyclic_s999_lambdaFromEntropy 1 measuredDeSitterPatch.entropy = measuredLambdaPlanck ∧
    (∀ s_dS ∈ de_sitter_entropy_log10.interval,
      ∀ s_obs ∈ observable_universe_entropy_log10.interval,
        cyclic_w5_entropyGapDex s_dS s_obs ∈ Set.Icc (15 : ℝ) 21) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinv : ∀ G L : ℝ, G ≠ 0 → L ≠ 0 →
      cyclic_s999_lambdaFromEntropy G (dS_entropy G L) = L ∧
      dS_entropy G (cyclic_s999_lambdaFromEntropy G L) = L := by
    intro G L hG hL
    unfold cyclic_s999_lambdaFromEntropy dS_entropy
    constructor <;> field_simp [hG, hL, hpi_ne]
  refine ⟨hinv, ?_, ?_,
    deSitterEntropyTest_consistent, deSitterTemperatureTest_consistent,
    universeEntropyTest_consistent⟩
  · rw [cyclic_s987_patch_entropy_and_area_matches_derived.1]
    have hL_ne : measuredLambdaPlanck ≠ 0 := by
      unfold measuredLambdaPlanck
      norm_num
    exact (hinv 1 measuredLambdaPlanck one_ne_zero hL_ne).1
  · intro s_dS hdS s_obs hobs
    rw [Measurement.interval, Set.mem_Icc] at hdS hobs
    simp only [de_sitter_entropy_log10] at hdS
    simp only [observable_universe_entropy_log10] at hobs
    push_cast at hdS hobs
    unfold cyclic_w5_entropyGapDex
    rw [Set.mem_Icc]
    constructor <;> linarith [hdS.1, hdS.2, hobs.1, hobs.2]

noncomputable def cyclic_s1003_horizonRadiusFromTemp (T_dS : ℝ) : ℝ :=
  1 / (2 * Real.pi * T_dS)

noncomputable def cyclic_s1003_bekensteinEntropyFromHubble (H : ℝ) : ℝ :=
  Real.pi / H ^ 2

theorem cyclic_s1003_horizon_radius_temperature_involution_and_entropy_temp_law_matches_derived :
    (∀ R_H : ℝ, R_H ≠ 0 →
      cyclic_s1003_horizonRadiusFromTemp (cyclic_s995_gibbonsHawkingTempFromRadius R_H) = R_H ∧
      cyclic_s995_gibbonsHawkingTempFromRadius (cyclic_s1003_horizonRadiusFromTemp R_H) = R_H) ∧
    (∀ T_dS : ℝ, T_dS ≠ 0 →
      cyclic_s999_bekensteinEntropyFromRadius (cyclic_s1003_horizonRadiusFromTemp T_dS) =
        1 / (4 * Real.pi * T_dS ^ 2)) ∧
    cyclic_s1003_horizonRadiusFromTemp measuredDeSitterPatch.temperature =
      measuredDeSitterPatch.horizonRadius ∧
    cyclic_s1003_horizonRadiusFromTemp measuredDeSitterPatch.temperature ∈
      Set.Icc ((10 : ℝ) ^ 63 / 99) ((10 : ℝ) ^ 63 / 98) ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinv : ∀ R_H : ℝ, R_H ≠ 0 →
      cyclic_s1003_horizonRadiusFromTemp (cyclic_s995_gibbonsHawkingTempFromRadius R_H) = R_H ∧
      cyclic_s995_gibbonsHawkingTempFromRadius (cyclic_s1003_horizonRadiusFromTemp R_H) = R_H := by
    intro R_H hR
    unfold cyclic_s1003_horizonRadiusFromTemp cyclic_s995_gibbonsHawkingTempFromRadius
    constructor <;> field_simp [hR, hpi_ne]
  have hR_ne : measuredDeSitterPatch.horizonRadius ≠ 0 := by
    have hrec := cyclic_s991_horizon_radius_and_hubble_reciprocity_matches_derived.1
    intro h0
    rw [h0, zero_mul] at hrec
    exact zero_ne_one hrec
  have hrad_eq :
      cyclic_s1003_horizonRadiusFromTemp measuredDeSitterPatch.temperature =
        measuredDeSitterPatch.horizonRadius := by
    rw [← cyclic_s995_horizon_temperature_area_law_and_planck_temp_bracket_matches_derived.2.1]
    exact (hinv measuredDeSitterPatch.horizonRadius hR_ne).1
  refine ⟨hinv, ?_, hrad_eq, ?_, deSitterTemperatureTest_consistent⟩
  · intro T_dS hT
    unfold cyclic_s999_bekensteinEntropyFromRadius cyclic_s1003_horizonRadiusFromTemp
    field_simp [hT, hpi_ne]
    ring
  · rw [hrad_eq]
    exact cyclic_s991_horizon_radius_and_hubble_reciprocity_matches_derived.2.2.1

theorem cyclic_s1003_hubble_entropy_scaling_and_three_band_log_span_matches_derived :
    (∀ H : ℝ, H ≠ 0 →
      cyclic_s999_bekensteinEntropyFromRadius (1 / H) =
        cyclic_s1003_bekensteinEntropyFromHubble H ∧
      cyclic_s1003_bekensteinEntropyFromHubble H * H ^ 2 = Real.pi) ∧
    (∀ G H : ℝ, G ≠ 0 → H ≠ 0 →
      dS_entropy G (3 * H ^ 2) = cyclic_s1003_bekensteinEntropyFromHubble H / G) ∧
    cyclic_s1003_bekensteinEntropyFromHubble measuredDeSitterPatch.H =
      measuredDeSitterPatch.entropy ∧
    (∀ s_dS ∈ de_sitter_entropy_log10.interval,
      ∀ t_dS ∈ de_sitter_temperature_log10_eV.interval,
        ∀ s_obs ∈ observable_universe_entropy_log10.interval,
          cyclic_s991_temperatureEntropyLogSpan s_dS t_dS ∈ Set.Icc (153 : ℝ) 157 ∧
          cyclic_s995_obsEntropyToTempLogSpan s_obs t_dS ∈ Set.Icc (134 : ℝ) 140) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) := by
  have hH_ne : measuredDeSitterPatch.H ≠ 0 := ne_of_gt measuredDeSitterPatch.H_pos
  have hH_law : ∀ H : ℝ, H ≠ 0 →
      cyclic_s999_bekensteinEntropyFromRadius (1 / H) =
        cyclic_s1003_bekensteinEntropyFromHubble H ∧
      cyclic_s1003_bekensteinEntropyFromHubble H * H ^ 2 = Real.pi := by
    intro H hH
    unfold cyclic_s999_bekensteinEntropyFromRadius cyclic_s1003_bekensteinEntropyFromHubble
    constructor <;> field_simp [hH]
  refine ⟨hH_law, ?_, ?_, ?_,
    deSitterEntropyTest_consistent, universeEntropyTest_consistent⟩
  · intro G H hG hH
    unfold dS_entropy cyclic_s1003_bekensteinEntropyFromHubble
    field_simp [hG, hH]
  · have hrad : measuredDeSitterPatch.horizonRadius = 1 / measuredDeSitterPatch.H := rfl
    rw [← (hH_law measuredDeSitterPatch.H hH_ne).1, ← hrad]
    exact cyclic_s999_bekenstein_entropy_radius_law_and_smarr_identity_matches_derived.2.2.1
  · intro s_dS hdS t_dS ht s_obs hobs
    rw [Measurement.interval, Set.mem_Icc] at hdS ht hobs
    simp only [de_sitter_entropy_log10] at hdS
    simp only [de_sitter_temperature_log10_eV] at ht
    simp only [observable_universe_entropy_log10] at hobs
    push_cast at hdS ht hobs
    unfold cyclic_s991_temperatureEntropyLogSpan cyclic_s995_obsEntropyToTempLogSpan
    refine ⟨⟨by linarith [hdS.1, ht.2], by linarith [hdS.2, ht.1]⟩,
            ⟨by linarith [hobs.1, ht.2], by linarith [hobs.2, ht.1]⟩⟩

noncomputable def cyclic_s1007_bekensteinAreaFromTemp (T_dS : ℝ) : ℝ :=
  1 / (Real.pi * T_dS ^ 2)

noncomputable def cyclic_s1007_lambdaFromHubble (H : ℝ) : ℝ :=
  3 * H ^ 2

theorem cyclic_s1007_horizon_area_temperature_law_and_patch_area_recovery_matches_derived :
    (∀ T_dS : ℝ, T_dS ≠ 0 →
      cyclic_s995_bekensteinAreaFromRadius (cyclic_s1003_horizonRadiusFromTemp T_dS) =
        cyclic_s1007_bekensteinAreaFromTemp T_dS ∧
      cyclic_s1007_bekensteinAreaFromTemp T_dS =
        4 * cyclic_s999_bekensteinEntropyFromRadius (cyclic_s1003_horizonRadiusFromTemp T_dS)) ∧
    cyclic_s1007_bekensteinAreaFromTemp measuredDeSitterPatch.temperature =
      measuredDeSitterPatch.horizonArea ∧
    cyclic_s1007_bekensteinAreaFromTemp measuredDeSitterPatch.temperature / 4 ∈
      Set.Icc ((10 : ℝ) ^ 120) ((10 : ℝ) ^ 125) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlaw : ∀ T_dS : ℝ, T_dS ≠ 0 →
      cyclic_s995_bekensteinAreaFromRadius (cyclic_s1003_horizonRadiusFromTemp T_dS) =
        cyclic_s1007_bekensteinAreaFromTemp T_dS ∧
      cyclic_s1007_bekensteinAreaFromTemp T_dS =
        4 * cyclic_s999_bekensteinEntropyFromRadius (cyclic_s1003_horizonRadiusFromTemp T_dS) := by
    intro T_dS hT
    unfold cyclic_s995_bekensteinAreaFromRadius cyclic_s1003_horizonRadiusFromTemp
      cyclic_s1007_bekensteinAreaFromTemp cyclic_s999_bekensteinEntropyFromRadius
    constructor
    · field_simp [hT, hpi_ne]
      ring
    · field_simp [hT, hpi_ne]
      ring
  have hT_ne : measuredDeSitterPatch.temperature ≠ 0 := by
    unfold DeSitterPatch.temperature
    have hH_ne : measuredDeSitterPatch.H ≠ 0 := ne_of_gt measuredDeSitterPatch.H_pos
    positivity
  have harea_eq :
      cyclic_s1007_bekensteinAreaFromTemp measuredDeSitterPatch.temperature =
        measuredDeSitterPatch.horizonArea := by
    rw [← (hlaw measuredDeSitterPatch.temperature hT_ne).1,
        cyclic_s1003_horizon_radius_temperature_involution_and_entropy_temp_law_matches_derived.2.2.1]
    exact cyclic_s995_horizon_temperature_area_law_and_planck_temp_bracket_matches_derived.2.2.1
  refine ⟨hlaw, harea_eq, ?_, deSitterEntropyTest_consistent, deSitterTemperatureTest_consistent⟩
  have h4 : measuredDeSitterPatch.entropy = measuredDeSitterPatch.horizonArea / 4 := by
    simpa [measuredDeSitterPatch] using measuredDeSitterPatch.entropy_eq_area_div_four
  rw [harea_eq, ← h4, cyclic_s987_patch_entropy_and_area_matches_derived.1]
  exact dS_entropy_measured_bracket

theorem cyclic_s1007_friedmann_lambda_hubble_closure_and_log_span_difference_matches_derived :
    (∀ H : ℝ, H ≠ 0 →
      cyclic_s999_lambdaFromEntropy 1 (cyclic_s1003_bekensteinEntropyFromHubble H) =
        cyclic_s1007_lambdaFromHubble H ∧
      dS_entropy 1 (cyclic_s1007_lambdaFromHubble H) =
        cyclic_s1003_bekensteinEntropyFromHubble H) ∧
    cyclic_s1007_lambdaFromHubble measuredDeSitterPatch.H = measuredLambdaPlanck ∧
    (∀ s_dS s_obs t_dS : ℝ,
      cyclic_s991_temperatureEntropyLogSpan s_dS t_dS -
        cyclic_s995_obsEntropyToTempLogSpan s_obs t_dS =
        cyclic_w5_entropyGapDex s_dS s_obs) ∧
    (∀ s_dS ∈ de_sitter_entropy_log10.interval,
      ∀ s_obs ∈ observable_universe_entropy_log10.interval,
        s_dS + s_obs ∈ Set.Icc (223 : ℝ) 229) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hH_ne : measuredDeSitterPatch.H ≠ 0 := ne_of_gt measuredDeSitterPatch.H_pos
  have hround : ∀ H : ℝ, H ≠ 0 →
      cyclic_s999_lambdaFromEntropy 1 (cyclic_s1003_bekensteinEntropyFromHubble H) =
        cyclic_s1007_lambdaFromHubble H ∧
      dS_entropy 1 (cyclic_s1007_lambdaFromHubble H) =
        cyclic_s1003_bekensteinEntropyFromHubble H := by
    intro H hH
    unfold cyclic_s999_lambdaFromEntropy cyclic_s1003_bekensteinEntropyFromHubble
      cyclic_s1007_lambdaFromHubble dS_entropy
    constructor <;> field_simp [hH, hpi_ne]
  refine ⟨hround, ?_, ?_, ?_, deSitterEntropyTest_consistent, universeEntropyTest_consistent⟩
  · rw [← (hround measuredDeSitterPatch.H hH_ne).1,
        cyclic_s1003_hubble_entropy_scaling_and_three_band_log_span_matches_derived.2.2.1]
    exact cyclic_s999_lambda_entropy_involution_and_interval_gap_matches_derived.2.1
  · intro s_dS s_obs t_dS
    unfold cyclic_s991_temperatureEntropyLogSpan cyclic_s995_obsEntropyToTempLogSpan
      cyclic_w5_entropyGapDex
    ring
  · intro s_dS hdS s_obs hobs
    rw [Measurement.interval, Set.mem_Icc] at hdS hobs
    simp only [de_sitter_entropy_log10] at hdS
    simp only [observable_universe_entropy_log10] at hobs
    push_cast at hdS hobs
    rw [Set.mem_Icc]
    constructor <;> linarith [hdS.1, hdS.2, hobs.1, hobs.2]

theorem cyclic_s1011_area_hubble_matches_derived :
    (∀ H : ℝ, H ≠ 0 →
      cyclic_s995_bekensteinAreaFromRadius (1 / H) =
        4 * cyclic_s1003_bekensteinEntropyFromHubble H ∧
      cyclic_s995_gibbonsHawkingTempFromRadius (1 / H) = H / (2 * Real.pi)) ∧
    cyclic_s995_bekensteinAreaFromRadius (1 / measuredDeSitterPatch.H) =
      measuredDeSitterPatch.horizonArea ∧
    cyclic_s995_gibbonsHawkingTempFromRadius (1 / measuredDeSitterPatch.H) =
      measuredDeSitterPatch.temperature ∧
    measuredDeSitterPatch.horizonArea ∈
      Set.Icc (4 * (10 : ℝ) ^ 120) (4 * (10 : ℝ) ^ 125) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrad : 1 / measuredDeSitterPatch.H = measuredDeSitterPatch.horizonRadius := rfl
  have hs995 := cyclic_s995_horizon_temperature_area_law_and_planck_temp_bracket_matches_derived
  have hs1007 := cyclic_s1007_horizon_area_temperature_law_and_patch_area_recovery_matches_derived
  refine ⟨?_, ?_, ?_, ?_, deSitterEntropyTest_consistent, deSitterTemperatureTest_consistent⟩
  · intro H hH
    unfold cyclic_s995_bekensteinAreaFromRadius cyclic_s1003_bekensteinEntropyFromHubble
      cyclic_s995_gibbonsHawkingTempFromRadius
    constructor
    · field_simp [hH]
    · field_simp [hH, hpi_ne]
  · rw [hrad]; exact hs995.2.2.1
  · rw [hrad]; exact hs995.2.1
  · have hq := hs1007.2.2.1
    rw [hs1007.2.1, Set.mem_Icc] at hq
    rw [Set.mem_Icc]
    constructor <;> linarith [hq.1, hq.2]

theorem cyclic_s1011_lambda_temp_matches_derived :
    (∀ T_dS : ℝ, T_dS ≠ 0 →
      cyclic_s999_lambdaFromEntropy 1
        (cyclic_s999_bekensteinEntropyFromRadius (cyclic_s1003_horizonRadiusFromTemp T_dS)) =
        12 * Real.pi ^ 2 * T_dS ^ 2 ∧
      12 * Real.pi ^ 2 * T_dS ^ 2 =
        cyclic_s1007_lambdaFromHubble (2 * Real.pi * T_dS)) ∧
    12 * Real.pi ^ 2 * measuredDeSitterPatch.temperature ^ 2 = measuredLambdaPlanck ∧
    (∀ s_dS ∈ de_sitter_entropy_log10.interval,
      ∀ s_obs ∈ observable_universe_entropy_log10.interval,
        ∀ t_dS ∈ de_sitter_temperature_log10_eV.interval,
          cyclic_s991_temperatureEntropyLogSpan s_dS t_dS +
            cyclic_s995_obsEntropyToTempLogSpan s_obs t_dS ∈ Set.Icc (287 : ℝ) 297) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hT_ne : measuredDeSitterPatch.temperature ≠ 0 := by
    unfold DeSitterPatch.temperature
    have hH_ne : measuredDeSitterPatch.H ≠ 0 := ne_of_gt measuredDeSitterPatch.H_pos
    positivity
  have hlaw : ∀ T_dS : ℝ, T_dS ≠ 0 →
      cyclic_s999_lambdaFromEntropy 1
        (cyclic_s999_bekensteinEntropyFromRadius (cyclic_s1003_horizonRadiusFromTemp T_dS)) =
        12 * Real.pi ^ 2 * T_dS ^ 2 ∧
      12 * Real.pi ^ 2 * T_dS ^ 2 =
        cyclic_s1007_lambdaFromHubble (2 * Real.pi * T_dS) := by
    intro T_dS hT
    unfold cyclic_s999_lambdaFromEntropy cyclic_s999_bekensteinEntropyFromRadius
      cyclic_s1003_horizonRadiusFromTemp cyclic_s1007_lambdaFromHubble
    constructor
    · field_simp [hT, hpi_ne]
      ring
    · ring
  refine ⟨hlaw, ?_, ?_,
    deSitterEntropyTest_consistent, deSitterTemperatureTest_consistent,
    universeEntropyTest_consistent⟩
  · rw [← (hlaw measuredDeSitterPatch.temperature hT_ne).1,
        cyclic_s1003_horizon_radius_temperature_involution_and_entropy_temp_law_matches_derived.2.2.1,
        cyclic_s999_bekenstein_entropy_radius_law_and_smarr_identity_matches_derived.2.2.1]
    exact cyclic_s999_lambda_entropy_involution_and_interval_gap_matches_derived.2.1
  · intro s_dS hdS s_obs hobs t_dS ht
    rw [Measurement.interval, Set.mem_Icc] at hdS hobs ht
    simp only [de_sitter_entropy_log10] at hdS
    simp only [observable_universe_entropy_log10] at hobs
    simp only [de_sitter_temperature_log10_eV] at ht
    push_cast at hdS hobs ht
    unfold cyclic_s991_temperatureEntropyLogSpan cyclic_s995_obsEntropyToTempLogSpan
    rw [Set.mem_Icc]
    constructor <;> linarith [hdS.1, hdS.2, hobs.1, hobs.2, ht.1, ht.2]

assert_pure_kernel de_sitter_entropy_log10_matches_derived
assert_pure_kernel de_sitter_temperature_log10_matches_derived
assert_pure_kernel cyclic_w5_entropy_hierarchy_gap_matches_derived
assert_pure_kernel cyclic_w5_lambda_planck_closure_matches_derived
assert_pure_kernel cyclic_s987_patch_entropy_and_area_matches_derived
assert_pure_kernel cyclic_s987_entropy_temperature_product_matches_derived
assert_pure_kernel cyclic_s991_horizon_radius_and_hubble_reciprocity_matches_derived
assert_pure_kernel cyclic_s991_dS_entropy_scaling_and_temperature_hierarchy_matches_derived
assert_pure_kernel cyclic_s995_horizon_temperature_area_law_and_planck_temp_bracket_matches_derived
assert_pure_kernel cyclic_s995_three_scale_log_telescoping_and_lambda_scaling_matches_derived
assert_pure_kernel cyclic_s999_bekenstein_entropy_radius_law_and_smarr_identity_matches_derived
assert_pure_kernel cyclic_s999_lambda_entropy_involution_and_interval_gap_matches_derived
assert_pure_kernel cyclic_s1003_horizon_radius_temperature_involution_and_entropy_temp_law_matches_derived
assert_pure_kernel cyclic_s1003_hubble_entropy_scaling_and_three_band_log_span_matches_derived
assert_pure_kernel cyclic_s1007_horizon_area_temperature_law_and_patch_area_recovery_matches_derived
assert_pure_kernel cyclic_s1007_friedmann_lambda_hubble_closure_and_log_span_difference_matches_derived
assert_pure_kernel cyclic_s1011_area_hubble_matches_derived
assert_pure_kernel cyclic_s1011_lambda_temp_matches_derived

end PhysProof
