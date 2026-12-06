import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.Cognition.CognitiveCycle
import PhysProof.Foundations.Cognition.HolographicMemory
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Cognitive Architecture Validation (HCP fMRI + Landauer) — Empirical anchor for the Common Model of Cognition subtree (`Foundations/Cognition/`). -/

set_option linter.style.longLine false

namespace PhysProof

open PhysProof.Cognition

def hcp_participants : Measurement where
  experimentName := "Steine-Hanson/Koh/Stocco CMC test: participants"
  source := "Steine-Hanson, Koh & Stocco, Procedia Comput. Sci. 145 (2018) §3.1.1"
  doi := "10.1016/j.procs.2018.11.026"
  year := 2018
  value := 206
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def prior_study_participants_per_task : Measurement where
  experimentName := "Stocco et al. 2018 CMC test: participants per task"
  source := "Stocco, Laird, Lebiere & Rosenbloom, CogSci 2018, 1094-1099"
  doi := ""
  year := 2018
  value := 25
  uncertainty := 5
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hcp_repetitionTime_s : Measurement where
  experimentName := "HCP task-fMRI repetition time"
  source := "Steine-Hanson, Koh & Stocco, Procedia Comput. Sci. 145 (2018) §3.1.2"
  doi := "10.1016/j.procs.2018.11.026"
  year := 2018
  value := 72 / 100
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

def mixedCMC_expected_family : Measurement where
  experimentName := "Mixed CMC expected posterior, within-family BMS"
  source := "Steine-Hanson, Koh & Stocco, Procedia Comput. Sci. 145 (2018) Fig. 3"
  doi := "10.1016/j.procs.2018.11.026"
  year := 2018
  value := 394 / 1000
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mixedCMC_exceedance_family : Measurement where
  experimentName := "Mixed CMC exceedance probability, within-family BMS"
  source := "Steine-Hanson, Koh & Stocco, Procedia Comput. Sci. 145 (2018) Fig. 3"
  doi := "10.1016/j.procs.2018.11.026"
  year := 2018
  value := 771 / 1000
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mixedCMC_expected_vs_alternatives : Measurement where
  experimentName := "Mixed CMC expected posterior vs Hierarchical and Star Procedural"
  source := "Steine-Hanson, Koh & Stocco, Procedia Comput. Sci. 145 (2018) Fig. 3 (right)"
  doi := "10.1016/j.procs.2018.11.026"
  year := 2018
  value := 620 / 1000
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mixedCMC_exceedance_vs_alternatives : Measurement where
  experimentName := "Mixed CMC exceedance probability vs alternatives"
  source := "Steine-Hanson, Koh & Stocco, Procedia Comput. Sci. 145 (2018) Fig. 3 (right)"
  doi := "10.1016/j.procs.2018.11.026"
  year := 2018
  value := 1
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem bms_posteriors_normalize :
    (271 : ℚ) / 1000 + 335 / 1000 + 394 / 1000 = 1 ∧
    (33 : ℚ) / 1000 + 196 / 1000 + 771 / 1000 = 1 ∧
    (620 : ℚ) / 1000 + 300 / 1000 + 80 / 1000 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem bms_normalization_refutes_text_value :
    (620 : ℚ) / 1000 + 300 / 1000 + 80 / 1000 = 1 ∧
    (65 : ℚ) / 100 + 300 / 1000 + 80 / 1000 ≠ 1 := by
  refine ⟨by norm_num, by norm_num⟩

theorem cmc_preference_strong_outside_narrow_inside :
    (mixedCMC_exceedance_family.value : ℚ) < mixedCMC_exceedance_vs_alternatives.value ∧
    (1 : ℚ) / 2 < mixedCMC_exceedance_family.value := by
  refine ⟨by norm_num [mixedCMC_exceedance_family, mixedCMC_exceedance_vs_alternatives],
          by norm_num [mixedCMC_exceedance_family]⟩

theorem hcp_sample_eightfold_larger :
    8 * (prior_study_participants_per_task.value : ℚ) < hcp_participants.value := by
  norm_num [prior_study_participants_per_task, hcp_participants]

def brain_power_W : Measurement where
  experimentName := "Human brain resting power consumption"
  source := "Herculano-Houzel, PNAS 109 (2012) 10661-10668"
  doi := "10.1073/pnas.1201895109"
  year := 2012
  value := 20
  uncertainty := 2
  uncertainty_nonneg := by norm_num
  dimension := Dimension.power

def brain_neuron_count : Measurement where
  experimentName := "Human brain neuron count"
  source := "Azevedo et al., J. Comp. Neurol. 513 (2009) 532-541"
  doi := "10.1002/cne.21974"
  year := 2009
  value := 861 / 10 * 1000000000
  uncertainty := 81 / 10 * 1000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def cognitive_cycle_s : Measurement where
  experimentName := "Common Model cognitive cycle period"
  source := "Laird, Lebiere & Rosenbloom, AI Magazine 38(4) (2017) Table 1, A4"
  doi := "10.1609/aimag.v38i4.2744"
  year := 2017
  value := 5 / 100
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

def landauer_energy_310K_J : Measurement where
  experimentName := "Landauer bound kT ln 2 at 310 K"
  source := "Landauer, IBM J. Res. Dev. 5 (1961) 183-191; kB exact by SI definition"
  doi := "10.1147/rd.53.0183"
  year := 1961
  value := 2967 / 1000 / 1000000000000000000000
  uncertainty := 1 / 1000 / 1000000000000000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem landauer_brain_ceiling_bracket :
    ∀ l : ℝ, (6931 : ℝ) / 10000 < l → l < 6932 / 10000 →
      (67 : ℝ) / 10 * 10 ^ 21 < 20 / (1380649 / 10 ^ 29 * 310 * l) ∧
      20 / (1380649 / 10 ^ 29 * 310 * l) < 68 / 10 * 10 ^ 21 := by
  intro l hlo hhi
  have hkT : (0 : ℝ) < 1380649 / 10 ^ 29 * 310 := by norm_num
  have hlpos : (0 : ℝ) < l := by linarith
  have hden : (0 : ℝ) < 1380649 / 10 ^ 29 * 310 * l := by positivity
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [hhi, hlpos]
  · rw [div_lt_iff₀ hden]
    nlinarith [hlo, hlpos]

theorem brain_far_below_landauer_ceiling :
    (861 : ℝ) / 10 * 10 ^ 9 * 10 * 10 ^ 9 < 67 / 10 * 10 ^ 21 := by
  norm_num

def thermalVoltage (T : ℚ) : ℚ := 1380649 * T / 16021766340

theorem thermal_voltage_is_290K_not_310K :
    (2498 : ℚ) / 100000 < thermalVoltage 290 ∧
    thermalVoltage 290 < 2500 / 100000 ∧
    (2670 : ℚ) / 100000 < thermalVoltage 310 ∧
    thermalVoltage 310 < 2672 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [thermalVoltage]

def fanCosine_at_2 : Measurement where
  experimentName := "HDM cue cosine at fan 2"
  source := "Kelly & Reitter, AAAI FS-17-05 (2017) 385, after Kelly, Kwok & West (2015)"
  doi := ""
  year := 2017
  value := 71 / 100
  uncertainty := 5 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def fanCosine_at_3 : Measurement where
  experimentName := "HDM cue cosine at fan 3"
  source := "Kelly & Reitter, AAAI FS-17-05 (2017) 385, after Kelly, Kwok & West (2015)"
  doi := ""
  year := 2017
  value := 58 / 100
  uncertainty := 5 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem fan_cosine_measurements_match_theory :
    (705 : ℝ) / 1000 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 715 / 1000 ∧
    (575 : ℝ) / 1000 < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < 585 / 1000 := by
  have h2lo : Real.sqrt 2 < 1415 / 1000 := by
    rw [show (1415 : ℝ) / 1000 = Real.sqrt ((1415 / 1000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2hi : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    rw [show (1414 : ℝ) / 1000 = Real.sqrt ((1414 / 1000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3lo : Real.sqrt 3 < 1733 / 1000 := by
    rw [show (1733 : ℝ) / 1000 = Real.sqrt ((1733 / 1000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3hi : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    rw [show (1732 : ℝ) / 1000 = Real.sqrt ((1732 / 1000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by linarith
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hs2]; nlinarith
  · rw [div_lt_iff₀ hs2]; nlinarith
  · rw [lt_div_iff₀ hs3]; nlinarith
  · rw [div_lt_iff₀ hs3]; nlinarith

inductive CMCPreferenceExperiment : Type

noncomputable instance : TestablePrediction CMCPreferenceExperiment where
  theoreticalBound := Set.Icc (1 / 2) 1
  measurement := mixedCMC_exceedance_family

theorem cmc_preference_consistent :
    TestablePrediction.isConsistent (alpha := CMCPreferenceExperiment) := by
  change mixedCMC_exceedance_family.consistentWith (Set.Icc (1 / 2) 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mixedCMC_exceedance_family] <;> norm_num

theorem cmc_preference_falsifier :
    (1 : ℚ) / 2 < mixedCMC_exceedance_family.value := by
  norm_num [mixedCMC_exceedance_family]

theorem cog_arch_landauer_ceiling_matches_derived :
    (brain_power_W.value : ℝ) = 20 ∧
    (brain_neuron_count.value : ℝ) * 10 * 10 ^ 9 < (67 : ℝ) / 10 * 10 ^ 21 ∧
    cognitive_cycle_s.value = cognitiveCyclePeriod ∧
    (∀ l : ℝ, (6931 : ℝ) / 10000 < l → l < 6932 / 10000 →
      (67 : ℝ) / 10 * 10 ^ 21 < (brain_power_W.value : ℝ) / (1380649 / 10 ^ 29 * 310 * l) ∧
      (brain_power_W.value : ℝ) / (1380649 / 10 ^ 29 * 310 * l) < 68 / 10 * 10 ^ 21) := by
  refine ⟨by norm_num [brain_power_W], ?_,
    by norm_num [cognitive_cycle_s, cognitiveCyclePeriod], ?_⟩
  · norm_num [brain_neuron_count]
  · intro l hlo hhi
    have hpow : (brain_power_W.value : ℝ) = 20 := by norm_num [brain_power_W]
    rw [hpow]
    exact landauer_brain_ceiling_bracket l hlo hhi

theorem cog_arch_fan_cosine_matches_derived :
    (fanCosine_at_2.value : ℝ) - fanCosine_at_2.uncertainty < 1 / Real.sqrt 2 ∧
    1 / Real.sqrt 2 < (fanCosine_at_2.value : ℝ) + fanCosine_at_2.uncertainty ∧
    (fanCosine_at_3.value : ℝ) - fanCosine_at_3.uncertainty < 1 / Real.sqrt 3 ∧
    1 / Real.sqrt 3 < (fanCosine_at_3.value : ℝ) + fanCosine_at_3.uncertainty ∧
    TestablePrediction.isConsistent (alpha := CMCPreferenceExperiment) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := fan_cosine_measurements_match_theory
  refine ⟨?_, ?_, ?_, ?_, cmc_preference_consistent⟩
  · exact lt_of_eq_of_lt (by norm_num [fanCosine_at_2]) h2lo
  · exact lt_of_lt_of_eq h2hi (by norm_num [fanCosine_at_2])
  · exact lt_of_eq_of_lt (by norm_num [fanCosine_at_3]) h3lo
  · exact lt_of_lt_of_eq h3hi (by norm_num [fanCosine_at_3])

def cog_arch_w5_bms_simplex_sum (p1 p2 p3 : ℚ) : ℚ := p1 + p2 + p3

theorem cog_arch_w5_bms_simplex_and_hcp_matches_derived :
    cog_arch_w5_bms_simplex_sum (271 / 1000) (335 / 1000) mixedCMC_expected_family.value = 1 ∧
    cog_arch_w5_bms_simplex_sum (33 / 1000) (196 / 1000) mixedCMC_exceedance_family.value = 1 ∧
    cog_arch_w5_bms_simplex_sum mixedCMC_expected_vs_alternatives.value (300 / 1000) (80 / 1000) = 1 ∧
    cog_arch_w5_bms_simplex_sum (65 / 100) (300 / 1000) (80 / 1000) ≠ 1 ∧
    8 * (prior_study_participants_per_task.value : ℚ) < hcp_participants.value ∧
    mixedCMC_expected_family.consistentWith (Set.Icc (1 / 1000 : ℝ) (999 / 1000)) ∧
    mixedCMC_expected_vs_alternatives.consistentWith (Set.Icc (1 / 1000 : ℝ) (999 / 1000)) := by
  refine ⟨by norm_num [cog_arch_w5_bms_simplex_sum, mixedCMC_expected_family],
          by norm_num [cog_arch_w5_bms_simplex_sum, mixedCMC_exceedance_family],
          by norm_num [cog_arch_w5_bms_simplex_sum, mixedCMC_expected_vs_alternatives],
          by norm_num [cog_arch_w5_bms_simplex_sum],
          hcp_sample_eightfold_larger, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mixedCMC_expected_family]; norm_num)
      (by simp [mixedCMC_expected_family]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mixedCMC_expected_vs_alternatives]; norm_num)
      (by simp [mixedCMC_expected_vs_alternatives]; norm_num)

theorem cog_arch_w5_cycle_latency_and_thermal_matches_derived :
    (cognitive_cycle_s.value * cognitiveCycleRate = 1 ∧
     (10 : ℚ) / 1000 < cognitive_cycle_s.value ∧
     cognitive_cycle_s.value < 100 / 1000) ∧
    (∀ moduleCap : ℝ, (cmcNet moduleCap).capacity ≤ (cognitiveCycleRate : ℝ)) ∧
    (∀ F : ℝ,
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((2 : ℕ) : ℝ))) = F * 1 ∧
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((3 : ℕ) : ℝ))) = F * 2) ∧
    ((2498 : ℚ) / 100000 < thermalVoltage 290 ∧
     thermalVoltage 290 < 2500 / 100000 ∧
     (2670 : ℚ) / 100000 < thermalVoltage 310 ∧
     thermalVoltage 310 < 2672 / 100000) ∧
    cognitive_cycle_s.consistentWith (Set.Icc (5 / 100 : ℝ) (5 / 100)) ∧
    landauer_energy_310K_J.consistentWith
      (Set.Icc (2966 / 1000 / 1000000000000000000000 : ℝ)
               (2968 / 1000 / 1000000000000000000000 : ℝ)) := by
  refine ⟨⟨by norm_num [cognitive_cycle_s, cognitiveCycleRate],
            by norm_num [cognitive_cycle_s],
            by norm_num [cognitive_cycle_s]⟩,
          cmc_throughput_le_cycleRate,
          fun F => ⟨by rw [hdm_retrievalTime_linear_in_fan F (f := 2) (by norm_num)]; norm_num,
                    by rw [hdm_retrievalTime_linear_in_fan F (f := 3) (by norm_num)]; norm_num⟩,
          thermal_voltage_is_290K_not_310K, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [cognitive_cycle_s])
      (by simp [cognitive_cycle_s])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [landauer_energy_310K_J]; norm_num)
      (by simp [landauer_energy_310K_J]; norm_num)

def cog_arch_w4_cycles_per_duration (duration_s cycle_s : ℚ) : ℚ :=
  duration_s / cycle_s

theorem cog_arch_w4_newell_rungs_and_fmri_sampling_matches_derived :
    (cog_arch_w4_cycles_per_duration (100 / 1000) cognitive_cycle_s.value = 2 ∧
     cog_arch_w4_cycles_per_duration 10 cognitive_cycle_s.value = 200 ∧
     cog_arch_w4_cycles_per_duration hcp_repetitionTime_s.value cognitive_cycle_s.value =
       72 / 5 ∧
     (14 : ℚ) < cog_arch_w4_cycles_per_duration hcp_repetitionTime_s.value
       cognitive_cycle_s.value) ∧
    (cognitiveCyclePeriod ∉ Set.Icc ((1 : ℚ) / 10) 10 ∧
     cognitiveCyclePeriod ∈ Set.Ico ((1 : ℚ) / 100) (1 / 10)) ∧
    (∀ percep motor decl proc : ℝ,
      (cmcParallelNet percep motor decl proc).capacity ≤ (cognitiveCycleRate : ℝ)) ∧
    hcp_participants.consistentWith (Set.Icc (206 : ℝ) 206) ∧
    prior_study_participants_per_task.consistentWith (Set.Icc (20 : ℝ) 30) ∧
    hcp_repetitionTime_s.consistentWith (Set.Icc (72 / 100 : ℝ) (72 / 100)) := by
  refine ⟨⟨by norm_num [cog_arch_w4_cycles_per_duration, cognitive_cycle_s],
           by norm_num [cog_arch_w4_cycles_per_duration, cognitive_cycle_s],
           by norm_num [cog_arch_w4_cycles_per_duration, hcp_repetitionTime_s, cognitive_cycle_s],
           by norm_num [cog_arch_w4_cycles_per_duration, hcp_repetitionTime_s, cognitive_cycle_s]⟩,
          cognitiveCycle_in_biological_decade,
          cmcParallel_throughput_le_cycleRate,
          ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [hcp_participants])
      (by simp [hcp_participants])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [prior_study_participants_per_task]; norm_num)
      (by simp [prior_study_participants_per_task]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [hcp_repetitionTime_s])
      (by simp [hcp_repetitionTime_s])

theorem cog_arch_w4_fan_antitonicity_and_thermal_shift_matches_derived :
    1 / Real.sqrt (3 : ℝ) < 1 / Real.sqrt (2 : ℝ) ∧
    (fanCosine_at_3.value : ℝ) + fanCosine_at_3.uncertainty <
      (fanCosine_at_2.value : ℝ) - fanCosine_at_2.uncertainty ∧
    (thermalVoltage 310 - thermalVoltage 290) / thermalVoltage 290 = 2 / 29 ∧
    ((mixedCMC_exceedance_family.value : ℚ) < mixedCMC_exceedance_vs_alternatives.value ∧
     (1 : ℚ) / 2 < mixedCMC_exceedance_family.value) ∧
    fanCosine_at_2.consistentWith (Set.Icc (705 / 1000 : ℝ) (715 / 1000)) ∧
    fanCosine_at_3.consistentWith (Set.Icc (575 / 1000 : ℝ) (585 / 1000)) ∧
    brain_power_W.consistentWith (Set.Icc (18 : ℝ) 22) ∧
    brain_neuron_count.consistentWith
      (Set.Icc (78000000000 : ℝ) (94200000000 : ℝ)) := by
  refine ⟨fan_cosine_strictAnti (by norm_num) (by norm_num),
          by norm_num [fanCosine_at_3, fanCosine_at_2],
          by norm_num [thermalVoltage],
          cmc_preference_strong_outside_narrow_inside,
          ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_2]; norm_num)
      (by simp [fanCosine_at_2]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_3]; norm_num)
      (by simp [fanCosine_at_3]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_power_W]; norm_num)
      (by simp [brain_power_W]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_neuron_count]; norm_num)
      (by simp [brain_neuron_count]; norm_num)

def cog_arch_w12_energy_per_cycle_J (power_W cycle_s : ℚ) : ℚ :=
  power_W * cycle_s

def cog_arch_w12_power_per_neuron_W (power_W neurons : ℚ) : ℚ :=
  power_W / neurons

def cog_arch_w12_inverse_fan_from_cosine (c : ℚ) : ℚ :=
  1 / c ^ 2

theorem cog_arch_w12_power_per_neuron_and_energy_per_cycle_matches_derived :
    (cog_arch_w12_energy_per_cycle_J brain_power_W.value cognitive_cycle_s.value = 1 ∧
     cog_arch_w12_energy_per_cycle_J
       (brain_power_W.value - brain_power_W.uncertainty) cognitive_cycle_s.value = 9 / 10 ∧
     cog_arch_w12_energy_per_cycle_J
       (brain_power_W.value + brain_power_W.uncertainty) cognitive_cycle_s.value = 11 / 10) ∧
    (cog_arch_w12_power_per_neuron_W brain_power_W.value brain_neuron_count.value =
       2 / 8610000000 ∧
     cog_arch_w12_power_per_neuron_W brain_power_W.value brain_neuron_count.value ∈
       Set.Icc (232 / 10 ^ 12 : ℚ) (233 / 10 ^ 12)) ∧
    cog_arch_w12_energy_per_cycle_J brain_power_W.value cognitive_cycle_s.value /
      landauer_energy_310K_J.value ∈
        Set.Icc (3370 / 10 * 10 ^ 18 : ℚ) (3371 / 10 * 10 ^ 18) ∧
    brain_power_W.consistentWith (Set.Icc (18 : ℝ) 22) ∧
    brain_neuron_count.consistentWith (Set.Icc (78000000000 : ℝ) (94200000000 : ℝ)) ∧
    cognitive_cycle_s.consistentWith (Set.Icc (5 / 100 : ℝ) (5 / 100)) ∧
    landauer_energy_310K_J.consistentWith
      (Set.Icc (2966 / 1000 / 1000000000000000000000 : ℝ)
               (2968 / 1000 / 1000000000000000000000 : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := CMCPreferenceExperiment) := by
  refine ⟨⟨by norm_num [cog_arch_w12_energy_per_cycle_J, brain_power_W, cognitive_cycle_s],
           by norm_num [cog_arch_w12_energy_per_cycle_J, brain_power_W, cognitive_cycle_s],
           by norm_num [cog_arch_w12_energy_per_cycle_J, brain_power_W, cognitive_cycle_s]⟩,
          ⟨by norm_num [cog_arch_w12_power_per_neuron_W, brain_power_W, brain_neuron_count],
           by simp only [cog_arch_w12_power_per_neuron_W, brain_power_W, brain_neuron_count,
                Set.mem_Icc]; constructor <;> norm_num⟩,
          by simp only [cog_arch_w12_energy_per_cycle_J, brain_power_W, cognitive_cycle_s,
               landauer_energy_310K_J, Set.mem_Icc]; constructor <;> norm_num,
          ?_, ?_, ?_, ?_, cmc_preference_consistent⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_power_W]; norm_num)
      (by simp [brain_power_W]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_neuron_count]; norm_num)
      (by simp [brain_neuron_count]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [cognitive_cycle_s])
      (by simp [cognitive_cycle_s])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [landauer_energy_310K_J]; norm_num)
      (by simp [landauer_energy_310K_J]; norm_num)

theorem cog_arch_w12_bms_posterior_gaps_and_fan_squared_reciprocals_matches_derived :
    (mixedCMC_expected_vs_alternatives.value - 300 / 1000 = 8 / 25 ∧
     mixedCMC_expected_vs_alternatives.value - 80 / 1000 = 27 / 50 ∧
     mixedCMC_exceedance_vs_alternatives.value = 1 ∧
     mixedCMC_expected_family.value - 335 / 1000 = 59 / 1000 ∧
     mixedCMC_exceedance_family.value - 196 / 1000 = 23 / 40) ∧
    (fanCosine_at_2.value ^ 2 - 1 / 2 = 41 / 10000 ∧
     fanCosine_at_3.value ^ 2 - 1 / 3 = 92 / 30000 ∧
     cog_arch_w12_inverse_fan_from_cosine fanCosine_at_2.value ∈
       Set.Icc (198 / 100 : ℚ) (199 / 100) ∧
     cog_arch_w12_inverse_fan_from_cosine fanCosine_at_3.value ∈
       Set.Icc (297 / 100 : ℚ) (298 / 100)) ∧
    mixedCMC_exceedance_family.consistentWith (Set.Icc (1 / 2 : ℝ) 1) ∧
    mixedCMC_exceedance_vs_alternatives.consistentWith (Set.Icc (99 / 100 : ℝ) (101 / 100)) ∧
    fanCosine_at_2.consistentWith (Set.Icc (705 / 1000 : ℝ) (715 / 1000)) ∧
    fanCosine_at_3.consistentWith (Set.Icc (575 / 1000 : ℝ) (585 / 1000)) := by
  refine ⟨⟨by norm_num [mixedCMC_expected_vs_alternatives],
           by norm_num [mixedCMC_expected_vs_alternatives],
           by norm_num [mixedCMC_exceedance_vs_alternatives],
           by norm_num [mixedCMC_expected_family],
           by norm_num [mixedCMC_exceedance_family]⟩,
          ⟨by norm_num [fanCosine_at_2],
           by norm_num [fanCosine_at_3],
           by simp only [cog_arch_w12_inverse_fan_from_cosine, fanCosine_at_2, Set.mem_Icc]
              constructor <;> norm_num,
           by simp only [cog_arch_w12_inverse_fan_from_cosine, fanCosine_at_3, Set.mem_Icc]
              constructor <;> norm_num⟩,
          cmc_preference_consistent, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mixedCMC_exceedance_vs_alternatives]; norm_num)
      (by simp [mixedCMC_exceedance_vs_alternatives]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_2]; norm_num)
      (by simp [fanCosine_at_2]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_3]; norm_num)
      (by simp [fanCosine_at_3]; norm_num)

theorem cog_arch_s995_thermal_voltage_linearity_and_spike_energy_matches_derived :
    (∀ T₁ T₂ : ℚ,
      thermalVoltage (T₁ + T₂) = thermalVoltage T₁ + thermalVoltage T₂ ∧
      thermalVoltage (T₁ - T₂) = thermalVoltage T₁ - thermalVoltage T₂) ∧
    thermalVoltage 310 - thermalVoltage 290 = thermalVoltage 20 ∧
    thermalVoltage 20 ∈ Set.Icc (172 / 100000 : ℚ) (173 / 100000) ∧
    cog_arch_w12_power_per_neuron_W brain_power_W.value brain_neuron_count.value / 10 =
      1 / 43050000000 ∧
    (cog_arch_w12_power_per_neuron_W brain_power_W.value brain_neuron_count.value / 10) /
      landauer_energy_310K_J.value ∈ Set.Icc (7829000000 : ℚ) 7830000000 ∧
    brain_power_W.consistentWith (Set.Icc (18 : ℝ) 22) ∧
    landauer_energy_310K_J.consistentWith
      (Set.Icc (2966 / 1000 / 1000000000000000000000 : ℝ)
               (2968 / 1000 / 1000000000000000000000 : ℝ)) := by
  refine ⟨?_, by norm_num [thermalVoltage],
          by simp only [thermalVoltage, Set.mem_Icc]; constructor <;> norm_num,
          by norm_num [cog_arch_w12_power_per_neuron_W, brain_power_W, brain_neuron_count],
          by simp only [cog_arch_w12_power_per_neuron_W, brain_power_W, brain_neuron_count,
               landauer_energy_310K_J, Set.mem_Icc]; constructor <;> norm_num,
          ?_, ?_⟩
  · intro T₁ T₂
    unfold thermalVoltage
    constructor <;> ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_power_W]; norm_num)
      (by simp [brain_power_W]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [landauer_energy_310K_J]; norm_num)
      (by simp [landauer_energy_310K_J]; norm_num)

theorem cog_arch_s995_hcp_session_task_trials_and_hdm_latency_difference_matches_derived :
    (∀ F : ℝ,
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((3 : ℕ) : ℝ))) -
        retrievalTime F (activationOfCosine (1 / Real.sqrt ((2 : ℕ) : ℝ))) = F ∧
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((3 : ℕ) : ℝ))) =
        2 * retrievalTime F (activationOfCosine (1 / Real.sqrt ((2 : ℕ) : ℝ)))) ∧
    4 * hcp_participants.value = 824 ∧
    hcp_participants.value / prior_study_participants_per_task.value = 206 / 25 ∧
    hcp_participants.value / prior_study_participants_per_task.value ∈
      Set.Icc (8 : ℚ) 9 ∧
    hcp_participants.consistentWith (Set.Icc (206 : ℝ) 206) ∧
    prior_study_participants_per_task.consistentWith (Set.Icc (20 : ℝ) 30) := by
  refine ⟨?_, by norm_num [hcp_participants],
          by norm_num [hcp_participants, prior_study_participants_per_task],
          by simp only [hcp_participants, prior_study_participants_per_task, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_⟩
  · intro F
    rw [hdm_retrievalTime_linear_in_fan F (f := 3) (by norm_num),
        hdm_retrievalTime_linear_in_fan F (f := 2) (by norm_num)]
    constructor <;> ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [hcp_participants])
      (by simp [hcp_participants])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [prior_study_participants_per_task]; norm_num)
      (by simp [prior_study_participants_per_task]; norm_num)

theorem cog_arch_s999_neuron_cycle_energy_and_thermal_voltage_scale_matches_derived :
    (∀ c T : ℚ, thermalVoltage (c * T) = c * thermalVoltage T) ∧
    thermalVoltage 310 / thermalVoltage 290 = 31 / 29 ∧
    thermalVoltage 310 / thermalVoltage 290 ∈ Set.Icc (106 / 100 : ℚ) (107 / 100) ∧
    cog_arch_w12_energy_per_cycle_J
      (cog_arch_w12_power_per_neuron_W brain_power_W.value brain_neuron_count.value)
      cognitive_cycle_s.value = 1 / 86100000000 ∧
    cog_arch_w12_energy_per_cycle_J
      (cog_arch_w12_power_per_neuron_W brain_power_W.value brain_neuron_count.value)
      cognitive_cycle_s.value / landauer_energy_310K_J.value ∈
        Set.Icc (3914500000 : ℚ) 3914600000 ∧
    cognitive_cycle_s.consistentWith (Set.Icc (5 / 100 : ℝ) (5 / 100)) ∧
    brain_neuron_count.consistentWith (Set.Icc (78000000000 : ℝ) (94200000000 : ℝ)) := by
  refine ⟨?_, by norm_num [thermalVoltage],
          by simp only [thermalVoltage, Set.mem_Icc]; constructor <;> norm_num,
          by norm_num [cog_arch_w12_energy_per_cycle_J, cog_arch_w12_power_per_neuron_W,
               brain_power_W, brain_neuron_count, cognitive_cycle_s],
          by simp only [cog_arch_w12_energy_per_cycle_J, cog_arch_w12_power_per_neuron_W,
               brain_power_W, brain_neuron_count, cognitive_cycle_s,
               landauer_energy_310K_J, Set.mem_Icc]; constructor <;> norm_num,
          ?_, ?_⟩
  · intro c T
    unfold thermalVoltage
    ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [cognitive_cycle_s])
      (by simp [cognitive_cycle_s])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_neuron_count]; norm_num)
      (by simp [brain_neuron_count]; norm_num)

theorem cog_arch_s999_bms_posterior_odds_and_hcp_tr_cycles_matches_derived :
    hcp_repetitionTime_s.value / cognitive_cycle_s.value = 72 / 5 ∧
    hcp_repetitionTime_s.value / cognitive_cycle_s.value ∈ Set.Icc (14 : ℚ) 15 ∧
    cog_arch_w12_energy_per_cycle_J brain_power_W.value hcp_repetitionTime_s.value = 72 / 5 ∧
    mixedCMC_expected_vs_alternatives.value / (300 / 1000) = 31 / 15 ∧
    mixedCMC_expected_vs_alternatives.value / (300 / 1000) ∈ Set.Icc (2 : ℚ) (21 / 10) ∧
    mixedCMC_expected_family.value / (335 / 1000) = 394 / 335 ∧
    mixedCMC_expected_family.value / (335 / 1000) ∈ Set.Icc (117 / 100 : ℚ) (118 / 100) ∧
    hcp_repetitionTime_s.consistentWith (Set.Icc (72 / 100 : ℝ) (72 / 100)) ∧
    TestablePrediction.isConsistent (alpha := CMCPreferenceExperiment) := by
  refine ⟨by norm_num [hcp_repetitionTime_s, cognitive_cycle_s],
          by simp only [hcp_repetitionTime_s, cognitive_cycle_s, Set.mem_Icc]
             constructor <;> norm_num,
          by norm_num [cog_arch_w12_energy_per_cycle_J, brain_power_W, hcp_repetitionTime_s],
          by norm_num [mixedCMC_expected_vs_alternatives],
          by simp only [mixedCMC_expected_vs_alternatives, Set.mem_Icc]
             constructor <;> norm_num,
          by norm_num [mixedCMC_expected_family],
          by simp only [mixedCMC_expected_family, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, cmc_preference_consistent⟩
  exact Measurement.consistentWith_Icc _ _ _
    (by simp [hcp_repetitionTime_s])
    (by simp [hcp_repetitionTime_s])

theorem cog_arch_s1003_energy_per_cycle_bilinearity_and_tr_power_matches_derived :
    (∀ a b P t : ℚ,
      cog_arch_w12_energy_per_cycle_J (a * P) (b * t) =
        a * b * cog_arch_w12_energy_per_cycle_J P t) ∧
    cog_arch_w12_energy_per_cycle_J
      (cog_arch_w12_power_per_neuron_W brain_power_W.value brain_neuron_count.value)
      hcp_repetitionTime_s.value = 6 / 35875000000 ∧
    cog_arch_w12_energy_per_cycle_J
      (cog_arch_w12_power_per_neuron_W brain_power_W.value brain_neuron_count.value)
      hcp_repetitionTime_s.value ∈ Set.Icc (16 / 10 ^ 11 : ℚ) (17 / 10 ^ 11) ∧
    brain_power_W.consistentWith (Set.Icc (18 : ℝ) 22) ∧
    landauer_energy_310K_J.consistentWith
      (Set.Icc (2964 / 1000 / 10 ^ 21 : ℝ) (2970 / 1000 / 10 ^ 21 : ℝ)) := by
  refine ⟨?_,
          by norm_num [cog_arch_w12_energy_per_cycle_J, cog_arch_w12_power_per_neuron_W,
               brain_power_W, brain_neuron_count, hcp_repetitionTime_s],
          by simp only [cog_arch_w12_energy_per_cycle_J, cog_arch_w12_power_per_neuron_W,
               brain_power_W, brain_neuron_count, hcp_repetitionTime_s, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_⟩
  · intro a b P t
    unfold cog_arch_w12_energy_per_cycle_J
    ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_power_W]; norm_num)
      (by simp [brain_power_W]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [landauer_energy_310K_J]; norm_num)
      (by simp [landauer_energy_310K_J]; norm_num)

theorem cog_arch_s1003_hdm_fan_four_latency_and_bms_exceedance_ratio_matches_derived :
    (∀ F : ℝ,
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((4 : ℕ) : ℝ))) = 3 * F ∧
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((4 : ℕ) : ℝ))) -
        2 * retrievalTime F (activationOfCosine (1 / Real.sqrt ((3 : ℕ) : ℝ))) +
        retrievalTime F (activationOfCosine (1 / Real.sqrt ((2 : ℕ) : ℝ))) = 0) ∧
    mixedCMC_exceedance_vs_alternatives.value / mixedCMC_exceedance_family.value =
      1000 / 771 ∧
    mixedCMC_exceedance_vs_alternatives.value / mixedCMC_exceedance_family.value ∈
      Set.Icc (129 / 100 : ℚ) (130 / 100) ∧
    fanCosine_at_2.consistentWith (Set.Icc (705 / 1000 : ℝ) (715 / 1000)) ∧
    fanCosine_at_3.consistentWith (Set.Icc (575 / 1000 : ℝ) (585 / 1000)) := by
  refine ⟨?_,
          by norm_num [mixedCMC_exceedance_vs_alternatives, mixedCMC_exceedance_family],
          by simp only [mixedCMC_exceedance_vs_alternatives, mixedCMC_exceedance_family, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_⟩
  · intro F
    rw [hdm_retrievalTime_linear_in_fan F (f := 4) (by norm_num),
        hdm_retrievalTime_linear_in_fan F (f := 3) (by norm_num),
        hdm_retrievalTime_linear_in_fan F (f := 2) (by norm_num)]
    constructor <;> ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_2]; norm_num)
      (by simp [fanCosine_at_2]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_3]; norm_num)
      (by simp [fanCosine_at_3]; norm_num)

theorem cog_arch_s1007_power_per_neuron_superposition_and_cohort_ratio_matches_derived :
    (∀ P₁ P₂ N T : ℚ,
      cog_arch_w12_power_per_neuron_W (P₁ + P₂) N =
        cog_arch_w12_power_per_neuron_W P₁ N + cog_arch_w12_power_per_neuron_W P₂ N ∧
      cog_arch_w12_power_per_neuron_W P₁ N * cog_arch_w12_energy_per_cycle_J 1 T =
        P₁ * T / N) ∧
    hcp_participants.value / prior_study_participants_per_task.value = 206 / 25 ∧
    hcp_participants.value / prior_study_participants_per_task.value ∈
      Set.Icc (82 / 10 : ℚ) (83 / 10) ∧
    prior_study_participants_per_task.consistentWith (Set.Icc (20 : ℝ) 30) ∧
    brain_power_W.consistentWith (Set.Icc (18 : ℝ) 22) := by
  refine ⟨?_,
          by norm_num [hcp_participants, prior_study_participants_per_task],
          by simp only [hcp_participants, prior_study_participants_per_task, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_⟩
  · intro P₁ P₂ N T
    unfold cog_arch_w12_power_per_neuron_W cog_arch_w12_energy_per_cycle_J
    constructor <;> ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [prior_study_participants_per_task]; norm_num)
      (by simp [prior_study_participants_per_task]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_power_W]; norm_num)
      (by simp [brain_power_W]; norm_num)

theorem cog_arch_s1007_hdm_fan_five_latency_and_bms_expected_ratio_matches_derived :
    (∀ F : ℝ,
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((5 : ℕ) : ℝ))) = 4 * F ∧
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((5 : ℕ) : ℝ))) -
        retrievalTime F (activationOfCosine (1 / Real.sqrt ((2 : ℕ) : ℝ))) =
        3 * (retrievalTime F (activationOfCosine (1 / Real.sqrt ((3 : ℕ) : ℝ))) -
          retrievalTime F (activationOfCosine (1 / Real.sqrt ((2 : ℕ) : ℝ))))) ∧
    mixedCMC_expected_vs_alternatives.value / mixedCMC_expected_family.value =
      310 / 197 ∧
    mixedCMC_expected_vs_alternatives.value / mixedCMC_expected_family.value ∈
      Set.Icc (157 / 100 : ℚ) (158 / 100) ∧
    fanCosine_at_2.consistentWith (Set.Icc (705 / 1000 : ℝ) (715 / 1000)) ∧
    fanCosine_at_3.consistentWith (Set.Icc (575 / 1000 : ℝ) (585 / 1000)) := by
  refine ⟨?_,
          by norm_num [mixedCMC_expected_vs_alternatives, mixedCMC_expected_family],
          by simp only [mixedCMC_expected_vs_alternatives, mixedCMC_expected_family, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_⟩
  · intro F
    rw [hdm_retrievalTime_linear_in_fan F (f := 5) (by norm_num),
        hdm_retrievalTime_linear_in_fan F (f := 3) (by norm_num),
        hdm_retrievalTime_linear_in_fan F (f := 2) (by norm_num)]
    constructor <;> ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_2]; norm_num)
      (by simp [fanCosine_at_2]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_3]; norm_num)
      (by simp [fanCosine_at_3]; norm_num)

theorem cog_arch_s1011_thermal_mid_matches_derived :
    (∀ T₁ T₂ : ℚ,
      (thermalVoltage T₁ + thermalVoltage T₂) / 2 =
        thermalVoltage ((T₁ + T₂) / 2)) ∧
    thermalVoltage 300 = 6903245 / 267029439 ∧
    thermalVoltage 300 ∈ Set.Icc (258 / 10000 : ℚ) (259 / 10000) ∧
    brain_power_W.consistentWith (Set.Icc (18 : ℝ) 22) ∧
    cognitive_cycle_s.consistentWith (Set.Icc (5 / 100 : ℝ) (5 / 100)) := by
  refine ⟨?_,
          by norm_num [thermalVoltage],
          by simp only [thermalVoltage, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_⟩
  · intro T₁ T₂
    unfold thermalVoltage
    ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [brain_power_W]; norm_num)
      (by simp [brain_power_W]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [cognitive_cycle_s])
      (by simp [cognitive_cycle_s])

theorem cog_arch_s1011_hdm_fan6_matches_derived :
    (∀ F : ℝ,
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((6 : ℕ) : ℝ))) = 5 * F ∧
      retrievalTime F (activationOfCosine (1 / Real.sqrt ((6 : ℕ) : ℝ))) -
        retrievalTime F (activationOfCosine (1 / Real.sqrt ((4 : ℕ) : ℝ))) =
        2 * (retrievalTime F (activationOfCosine (1 / Real.sqrt ((3 : ℕ) : ℝ))) -
          retrievalTime F (activationOfCosine (1 / Real.sqrt ((2 : ℕ) : ℝ))))) ∧
    fanCosine_at_2.value / fanCosine_at_3.value = 71 / 58 ∧
    fanCosine_at_2.value / fanCosine_at_3.value ∈
      Set.Icc (122 / 100 : ℚ) (123 / 100) ∧
    fanCosine_at_2.consistentWith (Set.Icc (705 / 1000 : ℝ) (715 / 1000)) ∧
    fanCosine_at_3.consistentWith (Set.Icc (575 / 1000 : ℝ) (585 / 1000)) := by
  refine ⟨?_,
          by norm_num [fanCosine_at_2, fanCosine_at_3],
          by simp only [fanCosine_at_2, fanCosine_at_3, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_⟩
  · intro F
    rw [hdm_retrievalTime_linear_in_fan F (f := 6) (by norm_num),
        hdm_retrievalTime_linear_in_fan F (f := 4) (by norm_num),
        hdm_retrievalTime_linear_in_fan F (f := 3) (by norm_num),
        hdm_retrievalTime_linear_in_fan F (f := 2) (by norm_num)]
    constructor <;> ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_2]; norm_num)
      (by simp [fanCosine_at_2]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [fanCosine_at_3]; norm_num)
      (by simp [fanCosine_at_3]; norm_num)

example : cognitive_cycle_s.value = cognitiveCyclePeriod := by
  norm_num [cognitive_cycle_s, cognitiveCyclePeriod]

example : hcp_participants.dimension = Dimension.dimensionless ∧
    hcp_repetitionTime_s.dimension = Dimension.time_ ∧
    brain_power_W.dimension = Dimension.power ∧
    landauer_energy_310K_J.dimension = Dimension.energy := by
  refine ⟨rfl, rfl, rfl, rfl⟩

example : (1 : ℚ) / 2 < mixedCMC_exceedance_family.value ∧
    mixedCMC_exceedance_family.value ≤ mixedCMC_exceedance_vs_alternatives.value := by
  refine ⟨by norm_num [mixedCMC_exceedance_family],
          by norm_num [mixedCMC_exceedance_family, mixedCMC_exceedance_vs_alternatives]⟩

assert_pure_kernel cog_arch_landauer_ceiling_matches_derived
assert_pure_kernel cog_arch_fan_cosine_matches_derived
assert_pure_kernel cog_arch_w5_bms_simplex_and_hcp_matches_derived
assert_pure_kernel cog_arch_w5_cycle_latency_and_thermal_matches_derived
assert_pure_kernel cog_arch_w4_newell_rungs_and_fmri_sampling_matches_derived
assert_pure_kernel cog_arch_w4_fan_antitonicity_and_thermal_shift_matches_derived
assert_pure_kernel cog_arch_w12_power_per_neuron_and_energy_per_cycle_matches_derived
assert_pure_kernel cog_arch_w12_bms_posterior_gaps_and_fan_squared_reciprocals_matches_derived
assert_pure_kernel cog_arch_s995_thermal_voltage_linearity_and_spike_energy_matches_derived
assert_pure_kernel cog_arch_s995_hcp_session_task_trials_and_hdm_latency_difference_matches_derived
assert_pure_kernel cog_arch_s999_neuron_cycle_energy_and_thermal_voltage_scale_matches_derived
assert_pure_kernel cog_arch_s999_bms_posterior_odds_and_hcp_tr_cycles_matches_derived
assert_pure_kernel cog_arch_s1003_energy_per_cycle_bilinearity_and_tr_power_matches_derived
assert_pure_kernel cog_arch_s1003_hdm_fan_four_latency_and_bms_exceedance_ratio_matches_derived
assert_pure_kernel cog_arch_s1007_power_per_neuron_superposition_and_cohort_ratio_matches_derived
assert_pure_kernel cog_arch_s1007_hdm_fan_five_latency_and_bms_expected_ratio_matches_derived
assert_pure_kernel cog_arch_s1011_thermal_mid_matches_derived
assert_pure_kernel cog_arch_s1011_hdm_fan6_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry bms_posteriors_normalize
assert_no_sorry bms_normalization_refutes_text_value
assert_no_sorry landauer_brain_ceiling_bracket
assert_no_sorry brain_far_below_landauer_ceiling
assert_no_sorry thermal_voltage_is_290K_not_310K
assert_no_sorry fan_cosine_measurements_match_theory
assert_no_sorry cmc_preference_consistent
assert_no_sorry cmc_preference_falsifier
assert_no_sorry cog_arch_landauer_ceiling_matches_derived
assert_no_sorry cog_arch_fan_cosine_matches_derived
assert_no_sorry cog_arch_w5_bms_simplex_and_hcp_matches_derived
assert_no_sorry cog_arch_w5_cycle_latency_and_thermal_matches_derived
assert_no_sorry cog_arch_w4_newell_rungs_and_fmri_sampling_matches_derived
assert_no_sorry cog_arch_w4_fan_antitonicity_and_thermal_shift_matches_derived
assert_no_sorry cog_arch_w12_power_per_neuron_and_energy_per_cycle_matches_derived
assert_no_sorry cog_arch_w12_bms_posterior_gaps_and_fan_squared_reciprocals_matches_derived
assert_no_sorry cog_arch_s995_thermal_voltage_linearity_and_spike_energy_matches_derived
assert_no_sorry cog_arch_s995_hcp_session_task_trials_and_hdm_latency_difference_matches_derived
assert_no_sorry cog_arch_s999_neuron_cycle_energy_and_thermal_voltage_scale_matches_derived
assert_no_sorry cog_arch_s999_bms_posterior_odds_and_hcp_tr_cycles_matches_derived
assert_no_sorry cog_arch_s1003_energy_per_cycle_bilinearity_and_tr_power_matches_derived
assert_no_sorry cog_arch_s1003_hdm_fan_four_latency_and_bms_exceedance_ratio_matches_derived
assert_no_sorry cog_arch_s1007_power_per_neuron_superposition_and_cohort_ratio_matches_derived
assert_no_sorry cog_arch_s1007_hdm_fan_five_latency_and_bms_expected_ratio_matches_derived
assert_no_sorry cog_arch_s1011_thermal_mid_matches_derived
assert_no_sorry cog_arch_s1011_hdm_fan6_matches_derived
assert_pure_kernel bms_posteriors_normalize
assert_pure_kernel bms_normalization_refutes_text_value
assert_pure_kernel brain_far_below_landauer_ceiling
assert_pure_kernel thermal_voltage_is_290K_not_310K
assert_pure_kernel cog_arch_landauer_ceiling_matches_derived
assert_pure_kernel cog_arch_fan_cosine_matches_derived
assert_pure_kernel cog_arch_w5_bms_simplex_and_hcp_matches_derived
assert_pure_kernel cog_arch_w5_cycle_latency_and_thermal_matches_derived
assert_pure_kernel cog_arch_w4_newell_rungs_and_fmri_sampling_matches_derived
assert_pure_kernel cog_arch_w4_fan_antitonicity_and_thermal_shift_matches_derived
assert_pure_kernel cog_arch_w12_power_per_neuron_and_energy_per_cycle_matches_derived
assert_pure_kernel cog_arch_w12_bms_posterior_gaps_and_fan_squared_reciprocals_matches_derived
assert_pure_kernel cog_arch_s995_thermal_voltage_linearity_and_spike_energy_matches_derived
assert_pure_kernel cog_arch_s995_hcp_session_task_trials_and_hdm_latency_difference_matches_derived
assert_pure_kernel cog_arch_s999_neuron_cycle_energy_and_thermal_voltage_scale_matches_derived
assert_pure_kernel cog_arch_s999_bms_posterior_odds_and_hcp_tr_cycles_matches_derived
assert_pure_kernel cog_arch_s1003_energy_per_cycle_bilinearity_and_tr_power_matches_derived
assert_pure_kernel cog_arch_s1003_hdm_fan_four_latency_and_bms_exceedance_ratio_matches_derived
assert_pure_kernel cog_arch_s1007_power_per_neuron_superposition_and_cohort_ratio_matches_derived
assert_pure_kernel cog_arch_s1007_hdm_fan_five_latency_and_bms_expected_ratio_matches_derived
assert_pure_kernel cog_arch_s1011_thermal_mid_matches_derived
assert_pure_kernel cog_arch_s1011_hdm_fan6_matches_derived
end PhysProof
