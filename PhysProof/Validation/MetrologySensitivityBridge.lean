import PhysProof.Physics.Quantum.MetrologySensitivity
import PhysProof.Validation.HeisenbergMetrologyTest

/-! Metrology sensitivity and recorded intervals — This bridge preserves the existing measurement records byte for byte. -/

set_option linter.style.longLine false
noncomputable section
namespace PhysProof.MetrologySensitivityBridge
open PhysProof.MetrologySensitivity

theorem recorded_visibility_model_quadrature :
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 =
      5043 / 3125 := by
  convert okamoto_parameter_quadrature using 1 <;> norm_num [nagata_four_photon_visibility]

theorem quadrature_gain_in_stored_interval :
    Real.sqrt (informationPerPhoton 4 (3 / 4)
      (nagata_four_photon_visibility.value : ℝ) 0) ∈
      nagata_phase_sensitivity_multiple.interval := by
  rw [recorded_visibility_model_quadrature]
  have hb : Real.sqrt (5043 / 3125 : ℝ) ∈ Set.Icc (6 / 5 : ℝ) (7 / 5) := by
    constructor
    · exact Real.le_sqrt_of_sq_le (by norm_num)
    · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  convert hb using 1 <;> norm_num [Measurement.interval, nagata_phase_sensitivity_multiple]

theorem stored_visibility_low_efficiency_control (phi : ℝ) :
    (1 / 2 : ℝ) < (nagata_four_photon_visibility.value : ℝ)^2 ∧
      informationPerPhoton 4 (1 / 4) (nagata_four_photon_visibility.value : ℝ) phi ≤ 1 := by
  have hp := event_probability_regular 4 (1 / 4)
    (nagata_four_photon_visibility.value : ℝ) phi (by norm_num) (by norm_num)
    (by norm_num [nagata_four_photon_visibility]) (by norm_num [nagata_four_photon_visibility])
  constructor
  · norm_num [nagata_four_photon_visibility]
  · simpa using information_efficiency_ceiling 4 (1 / 4)
      (nagata_four_photon_visibility.value : ℝ) phi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [nagata_four_photon_visibility]) (by norm_num [nagata_four_photon_visibility])
      hp.1 hp.2

example : 1 < informationPerPhoton 4 (3 / 4)
    (nagata_four_photon_visibility.value : ℝ) 0 := by
  rw [recorded_visibility_model_quadrature]
  norm_num

theorem metrology_quadrature_info_matches_derived :
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 = 5043 / 3125 :=
  recorded_visibility_model_quadrature

theorem metrology_quadrature_gain_matches_derived :
    Real.sqrt (informationPerPhoton 4 (3 / 4)
      (nagata_four_photon_visibility.value : ℝ) 0) ∈
      nagata_phase_sensitivity_multiple.interval :=
  quadrature_gain_in_stored_interval

theorem met_sens_w6_low_efficiency_ceiling_matches_derived (phi : ℝ) :
    (1 / 2 : ℝ) < (nagata_four_photon_visibility.value : ℝ) ^ 2 ∧
      informationPerPhoton 4 (1 / 4) (nagata_four_photon_visibility.value : ℝ) phi ≤ 1 :=
  stored_visibility_low_efficiency_control phi

theorem met_sens_w6_quadrature_beats_sql_matches_derived :
    1 < informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 ∧
      TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, nagataSensitivityTest_consistent⟩
  rw [recorded_visibility_model_quadrature]
  norm_num

theorem met_sens_s987_quadrature_event_prob_and_slope_matches_derived (phi : ℝ) :
    eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 = 3 / 8 ∧
      eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 = 123 / 100 ∧
      informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) phi ≤ 3 := by
  have hp := event_probability_regular 4 (3 / 4)
    (nagata_four_photon_visibility.value : ℝ) phi (by norm_num) (by norm_num)
    (by norm_num [nagata_four_photon_visibility]) (by norm_num [nagata_four_photon_visibility])
  refine ⟨by norm_num [eventProbability, nagata_four_photon_visibility],
    by norm_num [eventSlope, nagata_four_photon_visibility], ?_⟩
  have hceil := information_efficiency_ceiling 4 (3 / 4)
    (nagata_four_photon_visibility.value : ℝ) phi (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [nagata_four_photon_visibility]) (by norm_num [nagata_four_photon_visibility])
    hp.1 hp.2
  linarith

theorem met_sens_s987_local_variance_and_1sigma_visibility_matches_derived :
    localPhaseVariance 1
      (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
      (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) = 3125 / 20172 ∧
    informationPerPhoton 4 (3 / 4)
      ((nagata_four_photon_visibility.value : ℝ) - (nagata_four_photon_visibility.uncertainty : ℝ)) 0 =
      4332 / 3125 ∧
    1 < informationPerPhoton 4 (3 / 4)
      ((nagata_four_photon_visibility.value : ℝ) - (nagata_four_photon_visibility.uncertainty : ℝ)) 0 := by
  have h1sigma :
      informationPerPhoton 4 (3 / 4)
        ((nagata_four_photon_visibility.value : ℝ) - (nagata_four_photon_visibility.uncertainty : ℝ)) 0 =
        4332 / 3125 := by
    rw [quadrature_information 4 (3 / 4) _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num [nagata_four_photon_visibility]
  refine ⟨?_, h1sigma, ?_⟩
  · rw [localPhaseVariance, variance_count]
    norm_num [eventProbability, eventSlope, nagata_four_photon_visibility]
  · rw [h1sigma]
    norm_num

theorem met_sens_s991_upper_1sigma_visibility_and_sql_criterion_matches_derived :
    informationPerPhoton 4 (3 / 4)
      ((nagata_four_photon_visibility.value : ℝ) + (nagata_four_photon_visibility.uncertainty : ℝ)) 0 =
      5808 / 3125 ∧
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 <
      informationPerPhoton 4 (3 / 4)
        ((nagata_four_photon_visibility.value : ℝ) + (nagata_four_photon_visibility.uncertainty : ℝ)) 0 ∧
    (2 - (3 / 4 : ℝ) < 4 * (3 / 4) * (nagata_four_photon_visibility.value : ℝ) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  have h1sigma_up :
      informationPerPhoton 4 (3 / 4)
        ((nagata_four_photon_visibility.value : ℝ) + (nagata_four_photon_visibility.uncertainty : ℝ)) 0 =
        5808 / 3125 := by
    rw [quadrature_information 4 (3 / 4) _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num [nagata_four_photon_visibility]
  refine ⟨h1sigma_up, ?_, ?_, nagataVisibilityTest_consistent⟩
  · rw [recorded_visibility_model_quadrature, h1sigma_up]
    norm_num
  · exact (quadrature_beats_sql_iff 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ)
      (by norm_num) (by norm_num) (by norm_num)).mp
      met_sens_w6_quadrature_beats_sql_matches_derived.1

theorem met_sens_s991_local_sql_gain_and_resource_controls_matches_derived :
    1 / (1 * 4 * localPhaseVariance 1
      (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
      (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)) = 5043 / 3125 ∧
    informationPerPhoton 4 (1 / 8) 1 0 = 4 / 15 ∧
    informationPerPhoton 4 1 1 0 = 4 ∧
    countVariance (3 / 8) 4 = 15 / 16 := by
  refine ⟨?_, resource_omission_control.1, resource_omission_control.2, ?_⟩
  · rw [met_sens_s987_local_variance_and_1sigma_visibility_matches_derived.1]
    norm_num
  · rw [variance_count]
    norm_num

theorem met_sens_s995_k_trial_local_sql_gain_and_two_trial_control_matches_derived :
    (∀ k : ℕ, 0 < k →
      1 / ((k : ℝ) * 4 * localPhaseVariance k
        (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
        (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)) = 5043 / 3125) ∧
    localPhaseVariance 4
      (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
      (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) = 3125 / 80688 ∧
    countVariance (1 / 2) 2 = 1 / 2 ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, ?_, fair_two_trial_control.2.2, nagataSensitivityTest_consistent⟩
  · intro k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
    rw [localPhaseVariance, variance_count,
        (met_sens_s987_quadrature_event_prob_and_slope_matches_derived 0).1,
        (met_sens_s987_quadrature_event_prob_and_slope_matches_derived 0).2.1]
    field_simp
    ring
  · rw [localPhaseVariance, variance_count,
        (met_sens_s987_quadrature_event_prob_and_slope_matches_derived 0).1,
        (met_sens_s987_quadrature_event_prob_and_slope_matches_derived 0).2.1]
    norm_num

theorem met_sens_s995_bright_dark_fringe_probabilities_and_boundary_controls_matches_derived :
    eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 8) = 273 / 400 ∧
    eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (-Real.pi / 8) = 27 / 400 ∧
    eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 8) = 0 ∧
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 8) = 0 ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  have hslope : eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 8) = 0 := by
    dsimp [eventSlope]
    rw [show (4 : ℝ) * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  refine ⟨?_, ?_, hslope, ?_, nagataVisibilityTest_consistent⟩
  · dsimp [eventProbability]
    rw [show (4 : ℝ) * (Real.pi / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num [nagata_four_photon_visibility]
  · dsimp [eventProbability]
    rw [show (4 : ℝ) * (-Real.pi / 8) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
    norm_num [nagata_four_photon_visibility]
  · simp [informationPerPhoton, information, score, hslope]

theorem met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived :
    eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 24) = 423 / 800 ∧
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 24) = 20172 / 17719 ∧
    1 < informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 24) ∧
    score (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
      (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) true = 82 / 25 ∧
    score (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
      (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) false = -246 / 125 := by
  have hp_reg := event_probability_regular 4 (3 / 4)
    (nagata_four_photon_visibility.value : ℝ) (Real.pi / 24)
    (by norm_num) (by norm_num)
    (by norm_num [nagata_four_photon_visibility]) (by norm_num [nagata_four_photon_visibility])
  have hinfo :
      informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 24) =
        20172 / 17719 := by
    rw [information_fringe 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 24)
          (by norm_num) (by norm_num) hp_reg.1 hp_reg.2,
        Real.cos_sq']
    push_cast
    rw [show (4 : ℝ) * (Real.pi / 24) = Real.pi / 6 by ring,
        Real.sin_pi_div_six]
    norm_num [nagata_four_photon_visibility]
  refine ⟨?_, hinfo, by rw [hinfo]; norm_num, ?_, ?_⟩
  · dsimp [eventProbability]
    rw [show (4 : ℝ) * (Real.pi / 24) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    norm_num [nagata_four_photon_visibility]
  · rw [(met_sens_s987_quadrature_event_prob_and_slope_matches_derived 0).1,
        (met_sens_s987_quadrature_event_prob_and_slope_matches_derived 0).2.1]
    norm_num [score]
  · rw [(met_sens_s987_quadrature_event_prob_and_slope_matches_derived 0).1,
        (met_sens_s987_quadrature_event_prob_and_slope_matches_derived 0).2.1]
    norm_num [score]

theorem met_sens_s999_negative_half_peak_fringe_and_dark_shift_gain_matches_derived :
    eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (-Real.pi / 24) = 177 / 800 ∧
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (-Real.pi / 24) = 60516 / 36757 ∧
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (Real.pi / 24) <
      informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 ∧
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 <
      informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (-Real.pi / 24) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  have hp_reg := event_probability_regular 4 (3 / 4)
    (nagata_four_photon_visibility.value : ℝ) (-Real.pi / 24)
    (by norm_num) (by norm_num)
    (by norm_num [nagata_four_photon_visibility]) (by norm_num [nagata_four_photon_visibility])
  have hinfo_neg :
      informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (-Real.pi / 24) =
        60516 / 36757 := by
    rw [information_fringe 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (-Real.pi / 24)
          (by norm_num) (by norm_num) hp_reg.1 hp_reg.2,
        Real.cos_sq']
    push_cast
    rw [show (4 : ℝ) * (-Real.pi / 24) = -(Real.pi / 6) by ring,
        Real.sin_neg, Real.sin_pi_div_six]
    norm_num [nagata_four_photon_visibility]
  refine ⟨?_, hinfo_neg, ?_, ?_, nagataSensitivityTest_consistent⟩
  · dsimp [eventProbability]
    rw [show (4 : ℝ) * (-Real.pi / 24) = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]
    norm_num [nagata_four_photon_visibility]
  · rw [met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived.2.1,
        recorded_visibility_model_quadrature]
    norm_num
  · rw [recorded_visibility_model_quadrature, hinfo_neg]
    norm_num

theorem met_sens_s1003_count_variance_linearity_and_quadrature_score_moment_matches_derived :
    (∀ p : ℝ, ∀ k₁ k₂ : ℕ, countVariance p (k₁ + k₂) = countVariance p k₁ + countVariance p k₂) ∧
    (3 / 8 : ℝ) *
      score (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
        (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) true +
    (5 / 8 : ℝ) *
      score (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
        (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) false = 0 ∧
    informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 ∈
      Set.Icc (161 / 100 : ℝ) (162 / 100) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, ?_, ?_, nagataSensitivityTest_consistent⟩
  · intro p k₁ k₂
    repeat rw [variance_count]
    push_cast
    ring
  · rw [met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived.2.2.2.1,
        met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived.2.2.2.2]
    norm_num
  · rw [recorded_visibility_model_quadrature, Set.mem_Icc]
    norm_num

theorem met_sens_s1003_fringe_sum_invariance_and_1sigma_information_span_matches_derived :
    (∀ phi : ℝ,
      eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) phi +
        eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (-phi) = 3 / 4) ∧
    informationPerPhoton 4 (3 / 4)
      ((nagata_four_photon_visibility.value : ℝ) + (nagata_four_photon_visibility.uncertainty : ℝ)) 0 -
    informationPerPhoton 4 (3 / 4)
      ((nagata_four_photon_visibility.value : ℝ) - (nagata_four_photon_visibility.uncertainty : ℝ)) 0 =
      1476 / 3125 ∧
    (1476 / 3125 : ℝ) ∈ Set.Icc (47 / 100 : ℝ) (48 / 100) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  refine ⟨?_, ?_, by rw [Set.mem_Icc]; norm_num, nagataVisibilityTest_consistent⟩
  · intro phi
    unfold eventProbability
    rw [show (4 : ℕ) * -phi = -((4 : ℕ) * phi) by ring, Real.sin_neg]
    ring
  · rw [met_sens_s991_upper_1sigma_visibility_and_sql_criterion_matches_derived.1,
        met_sens_s987_local_variance_and_1sigma_visibility_matches_derived.2.1]
    norm_num

theorem met_sens_s1007_opposite_phase_slope_invariance_and_quadrature_score_spread_matches_derived :
    (∀ phi : ℝ,
      eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (-phi) =
        eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) phi) ∧
    score (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
        (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) true -
      score (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
        (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) false = 656 / 125 ∧
    (656 / 125 : ℝ) ∈ Set.Icc (524 / 100 : ℝ) (525 / 100) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, ?_, by rw [Set.mem_Icc]; norm_num, nagataSensitivityTest_consistent⟩
  · intro phi
    unfold eventSlope
    rw [show (4 : ℕ) * -phi = -((4 : ℕ) * phi) by ring, Real.cos_neg]
  · rw [met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived.2.2.2.1,
        met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived.2.2.2.2]
    norm_num

theorem met_sens_s1007_half_period_fringe_invariance_and_1sigma_midpoint_excess_matches_derived :
    (∀ phi : ℝ,
      eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (phi + Real.pi / 2) =
        eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) phi) ∧
    (informationPerPhoton 4 (3 / 4)
        ((nagata_four_photon_visibility.value : ℝ) + (nagata_four_photon_visibility.uncertainty : ℝ)) 0 +
      informationPerPhoton 4 (3 / 4)
        ((nagata_four_photon_visibility.value : ℝ) - (nagata_four_photon_visibility.uncertainty : ℝ)) 0) / 2 -
      informationPerPhoton 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0 = 27 / 3125 ∧
    (27 / 3125 : ℝ) ∈ Set.Icc (8 / 1000 : ℝ) (9 / 1000) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  refine ⟨?_, ?_, by rw [Set.mem_Icc]; norm_num, nagataVisibilityTest_consistent⟩
  · intro phi
    unfold eventProbability
    rw [show (4 : ℕ) * (phi + Real.pi / 2) = (4 : ℕ) * phi + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
  · rw [met_sens_s991_upper_1sigma_visibility_and_sql_criterion_matches_derived.1,
        met_sens_s987_local_variance_and_1sigma_visibility_matches_derived.2.1,
        recorded_visibility_model_quadrature]
    norm_num

theorem met_sens_s1011_slope_shift_matches_derived :
    (∀ phi : ℝ,
      eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (phi + Real.pi / 2) =
        eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) phi) ∧
    informationPerPhoton 4 (3 / 4)
      ((nagata_four_photon_visibility.value : ℝ) + (nagata_four_photon_visibility.uncertainty : ℝ)) 0 /
    informationPerPhoton 4 (3 / 4)
      ((nagata_four_photon_visibility.value : ℝ) - (nagata_four_photon_visibility.uncertainty : ℝ)) 0 =
      484 / 361 ∧
    (484 / 361 : ℝ) ∈ Set.Icc (134 / 100 : ℝ) (135 / 100) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, ?_, by rw [Set.mem_Icc]; norm_num, nagataSensitivityTest_consistent⟩
  · intro phi
    unfold eventSlope
    rw [show (4 : ℕ) * (phi + Real.pi / 2) = (4 : ℕ) * phi + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  · rw [met_sens_s991_upper_1sigma_visibility_and_sql_criterion_matches_derived.1,
        met_sens_s987_local_variance_and_1sigma_visibility_matches_derived.2.1]
    norm_num

theorem met_sens_s1011_fringe_anti_matches_derived :
    (∀ phi : ℝ,
      eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) (phi + Real.pi / 4) +
        eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) phi = 3 / 4) ∧
    score (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
        (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) true *
      score (eventProbability 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0)
        (eventSlope 4 (3 / 4) (nagata_four_photon_visibility.value : ℝ) 0) false = -20172 / 3125 ∧
    (-20172 / 3125 : ℝ) ∈ Set.Icc (-646 / 100 : ℝ) (-645 / 100) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  refine ⟨?_, ?_, by rw [Set.mem_Icc]; norm_num, nagataVisibilityTest_consistent⟩
  · intro phi
    unfold eventProbability
    rw [show (4 : ℕ) * (phi + Real.pi / 4) = (4 : ℕ) * phi + Real.pi by ring,
        Real.sin_add_pi]
    ring
  · rw [met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived.2.2.2.1,
        met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived.2.2.2.2]
    norm_num

assert_pure_kernel recorded_visibility_model_quadrature
assert_pure_kernel quadrature_gain_in_stored_interval
assert_pure_kernel stored_visibility_low_efficiency_control
assert_pure_kernel metrology_quadrature_info_matches_derived
assert_pure_kernel metrology_quadrature_gain_matches_derived
assert_pure_kernel met_sens_w6_low_efficiency_ceiling_matches_derived
assert_pure_kernel met_sens_w6_quadrature_beats_sql_matches_derived
assert_pure_kernel met_sens_s987_quadrature_event_prob_and_slope_matches_derived
assert_pure_kernel met_sens_s987_local_variance_and_1sigma_visibility_matches_derived
assert_pure_kernel met_sens_s991_upper_1sigma_visibility_and_sql_criterion_matches_derived
assert_pure_kernel met_sens_s991_local_sql_gain_and_resource_controls_matches_derived
assert_pure_kernel met_sens_s995_k_trial_local_sql_gain_and_two_trial_control_matches_derived
assert_pure_kernel met_sens_s995_bright_dark_fringe_probabilities_and_boundary_controls_matches_derived
assert_pure_kernel met_sens_s999_positive_half_peak_fringe_and_quadrature_score_matches_derived
assert_pure_kernel met_sens_s999_negative_half_peak_fringe_and_dark_shift_gain_matches_derived
assert_pure_kernel met_sens_s1003_count_variance_linearity_and_quadrature_score_moment_matches_derived
assert_pure_kernel met_sens_s1003_fringe_sum_invariance_and_1sigma_information_span_matches_derived
assert_pure_kernel met_sens_s1007_opposite_phase_slope_invariance_and_quadrature_score_spread_matches_derived
assert_pure_kernel met_sens_s1007_half_period_fringe_invariance_and_1sigma_midpoint_excess_matches_derived
assert_pure_kernel met_sens_s1011_slope_shift_matches_derived
assert_pure_kernel met_sens_s1011_fringe_anti_matches_derived

end PhysProof.MetrologySensitivityBridge
