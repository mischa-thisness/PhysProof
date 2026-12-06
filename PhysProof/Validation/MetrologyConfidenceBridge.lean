import PhysProof.Physics.Quantum.MetrologyConfidence
import PhysProof.Validation.MetrologyEstimatorBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Calibrated finite-trial phase confidence and branch restriction — Preserves all earlier data and uncertainties. -/

set_option linter.style.longLine false
noncomputable section
namespace PhysProof.MetrologyConfidenceBridge
open PhysProof.MetrologySensitivity PhysProof.FiniteMetrologyEstimator
open PhysProof.MetrologyConfidence PhysProof.MetrologyEstimatorBridge

def phaseBranch : Set ℝ := Set.Icc (-Real.pi/8) (Real.pi/8)
def inversePhase (q : ℝ) : ℝ := Real.arcsin ((q-3/16)/(123/800))/4

theorem nominal_fringe (phi : ℝ) :
    detectorProbability phi = 3/16+(123/800)*Real.sin (4*phi) := by
  unfold detectorProbability PhysProof.MetrologyDetectionChannel.observedProbability
    PhysProof.MetrologyDetectionChannel.clickProbability
    PhysProof.MetrologyDetectionChannel.responseGain eventProbability
  ring

theorem branch_angle (phi : ℝ) (h : phi ∈ phaseBranch) :
    -(Real.pi/2) ≤ 4*phi ∧ 4*phi ≤ Real.pi/2 := by
  rcases h with ⟨hl, hu⟩
  constructor <;> linarith

theorem branch_inverse (phi : ℝ) (h : phi ∈ phaseBranch) :
    inversePhase (detectorProbability phi) = phi := by
  unfold inversePhase
  rw [nominal_fringe]
  have hr : ((3/16+(123/800)*Real.sin (4*phi)-3/16)/(123/800)) =
      Real.sin (4*phi) := by ring
  rw [hr, Real.arcsin_sin (branch_angle phi h).1 (branch_angle phi h).2]
  ring

theorem branch_identifiable : Set.InjOn detectorProbability phaseBranch := by
  intro a ha b hb hab
  have h := congrArg inversePhase hab
  simpa only [branch_inverse a ha, branch_inverse b hb] using h

theorem coverage_500 (p truth : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (htruth : truth ∈ phaseBranch) (hcal : |p - detectorProbability truth| ≤ 1 / 100) :
    (19/20 : ℝ) ≤ eventMass p 500
      (fun s => truth ∈ confidenceSet detectorProbability phaseBranch 500 (1/10) (1/100) s) := by
  have h := calibrated_coverage p truth (1/10) (1/100) detectorProbability phaseBranch 500
    (by norm_num) hp hp1 (by norm_num) htruth hcal
  norm_num at h ⊢
  exact h

theorem exact_model_coverage_500 (truth : ℝ) (htruth : truth ∈ phaseBranch) :
    (19/20 : ℝ) ≤ eventMass (detectorProbability truth) 500
      (fun s => truth ∈ confidenceSet detectorProbability phaseBranch 500 (1/10) (1/100) s) :=
  coverage_500 _ _ (probability_regular truth).1.le (probability_regular truth).2.le
    htruth (by norm_num)

def sample16 : Sample 16 := (true, (true, (true, constantSample 13 false)))

theorem sample16_frequency : frequency 16 sample16 = 3/16 := by
  change (1+(1+(1+count 13 (constantSample 13 false))))/16 = 3/16
  rw [count_constant]
  norm_num

theorem sample16_positive : 0 < weight (detectorProbability 0) 16 sample16 :=
  weight_pos _ (probability_regular 0).1 (probability_regular 0).2 16 sample16

theorem populated_confidence_set :
    (0 : ℝ) ∈ confidenceSet detectorProbability phaseBranch 16 (1/10) (1/100) sample16 ∧
      Real.pi/8 ∉ confidenceSet detectorProbability phaseBranch 16 (1/10) (1/100) sample16 := by
  constructor
  · refine ⟨⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩, ?_⟩
    rw [central_calibration.1, sample16_frequency]
    norm_num
  · intro h
    have hh := h.2
    rw [nominal_fringe, sample16_frequency] at hh
    have heq : 4*(Real.pi/8) = Real.pi/2 := by ring
    rw [heq, Real.sin_pi_div_two] at hh
    norm_num at hh

theorem unrestricted_alias (n : ℕ) (eps delta : ℝ) (s : Sample n) :
    (0 : ℝ) ∈ confidenceSet detectorProbability Set.univ n eps delta s ↔
      Real.pi/2 ∈ confidenceSet detectorProbability Set.univ n eps delta s :=
  aliases_share_membership _ _ _ _ _ _ _ aliased_probability.symm

theorem alias_outside_branch : Real.pi/2 ∉ phaseBranch := by
  intro h
  have hh := h.2
  linarith [Real.pi_pos]

theorem metrology_branch_inversion_matches_derived (phi : ℝ) (h : phi ∈ phaseBranch) :
    inversePhase (detectorProbability phi) = phi ∧
      detectorProbability phi = 3/16 + (123/800) * Real.sin (4 * phi) :=
  ⟨branch_inverse phi h, nominal_fringe phi⟩

theorem metrology_coverage_500_matches_derived (truth : ℝ) (htruth : truth ∈ phaseBranch) :
    (19/20 : ℝ) ≤ eventMass (detectorProbability truth) 500
      (fun s => truth ∈ confidenceSet detectorProbability phaseBranch 500 (1/10) (1/100) s) :=
  exact_model_coverage_500 truth htruth

theorem met_conf_w6_populated_confidence_discrimination_matches_derived :
    (0 : ℝ) ∈ confidenceSet detectorProbability phaseBranch 16 (1/10) (1/100) sample16 ∧
      Real.pi/8 ∉ confidenceSet detectorProbability phaseBranch 16 (1/10) (1/100) sample16 ∧
      0 < weight (detectorProbability 0) 16 sample16 :=
  ⟨populated_confidence_set.1, populated_confidence_set.2, sample16_positive⟩

theorem met_conf_w6_unrestricted_alias_equivalence_matches_derived
    (n : ℕ) (eps delta : ℝ) (s : Sample n) :
    ((0 : ℝ) ∈ confidenceSet detectorProbability Set.univ n eps delta s ↔
      Real.pi/2 ∈ confidenceSet detectorProbability Set.univ n eps delta s) ∧
      Real.pi/2 ∉ phaseBranch :=
  ⟨unrestricted_alias n eps delta s, alias_outside_branch⟩

theorem met_conf_s987_branch_injectivity_and_fringe_endpoints_matches_derived :
    Set.InjOn detectorProbability phaseBranch ∧
    inversePhase (3 / 16) = 0 ∧
    detectorProbability (-Real.pi / 8) = 27 / 800 ∧
    detectorProbability (Real.pi / 8) = 273 / 800 := by
  refine ⟨branch_identifiable, by norm_num [inversePhase], ?_, ?_⟩
  · rw [nominal_fringe, show 4 * (-Real.pi / 8) = -(Real.pi / 2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  · rw [nominal_fringe, show 4 * (Real.pi / 8) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    norm_num

theorem met_conf_s987_calibrated_500_tolerance_and_sample16_matches_derived
    (p truth : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (htruth : truth ∈ phaseBranch) (hcal : |p - detectorProbability truth| ≤ 1 / 100) :
    (19 / 20 : ℝ) ≤ eventMass p 500
      (fun s => truth ∈ confidenceSet detectorProbability phaseBranch 500 (1 / 10) (1 / 100) s) ∧
    frequency 16 sample16 = 3 / 16 ∧
    frequency 16 sample16 = detectorProbability 0 :=
  ⟨coverage_500 p truth hp hp1 htruth hcal, sample16_frequency,
    sample16_frequency.trans central_calibration.1.symm⟩

theorem met_conf_s991_branch_endpoint_inversion_and_fringe_span_matches_derived :
    (-Real.pi / 8) ∈ phaseBranch ∧
    (Real.pi / 8) ∈ phaseBranch ∧
    inversePhase (27 / 800) = -Real.pi / 8 ∧
    inversePhase (273 / 800) = Real.pi / 8 ∧
    detectorProbability (Real.pi / 8) - detectorProbability (-Real.pi / 8) = 123 / 400 := by
  have hneg : (-Real.pi / 8) ∈ phaseBranch := by
    constructor <;> linarith [Real.pi_pos]
  have hpos : (Real.pi / 8) ∈ phaseBranch := by
    constructor <;> linarith [Real.pi_pos]
  have hend := met_conf_s987_branch_injectivity_and_fringe_endpoints_matches_derived
  refine ⟨hneg, hpos, ?_, ?_, ?_⟩
  · rw [← hend.2.2.1]
    exact branch_inverse (-Real.pi / 8) hneg
  · rw [← hend.2.2.2]
    exact branch_inverse (Real.pi / 8) hpos
  · rw [hend.2.2.2, hend.2.2.1]
    norm_num

theorem met_conf_s991_central_coverage_500_and_tail_bound_matches_derived :
    (0 : ℝ) ∈ phaseBranch ∧
    (19 / 20 : ℝ) ≤ eventMass (3 / 16) 500
      (fun s => (0 : ℝ) ∈ confidenceSet detectorProbability phaseBranch 500 (1 / 10) (1 / 100) s) ∧
    eventMass (detectorProbability 0) 500
      (fun s => (1 / 10 : ℝ) < |frequency 500 s - detectorProbability 0|) ≤ 1 / 20 ∧
    meanSquareError (detectorProbability 0) 16 (frequency 16) (detectorProbability 0) = 39 / 4096 := by
  have h0 : (0 : ℝ) ∈ phaseBranch := by
    constructor <;> linarith [Real.pi_pos]
  have hp0 : 0 ≤ detectorProbability 0 := by rw [central_calibration.1]; norm_num
  have hp1 : detectorProbability 0 ≤ 1 := by rw [central_calibration.1]; norm_num
  refine ⟨h0, ?_, ?_, ?_⟩
  · simpa only [central_calibration.1] using exact_model_coverage_500 0 h0
  · have htail := finite_tail_bound (detectorProbability 0) (1 / 10) 500 (by norm_num) hp0 hp1 (by norm_num)
    linarith [htail]
  · rw [frequency_mse (detectorProbability 0) 16 (by norm_num), central_calibration.1]
    norm_num

theorem met_conf_s995_all_false_sample16_weight_and_complement_matches_derived :
    weight (detectorProbability 0) 16 (constantSample 16 false) = (13 / 16 : ℝ) ^ 16 ∧
    frequency 16 (constantSample 16 false) = 0 ∧
    (∀ E : Sample 500 → Prop,
      eventMass (detectorProbability 0) 500 E +
        eventMass (detectorProbability 0) 500 (fun s => ¬ E s) = 1) ∧
    (0 : ℝ) ∉ confidenceSet (fun _ => 0) Set.univ 10 (1 / 10) 0
      (constantSample 10 true) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  refine ⟨?_, ?_,
          fun E => eventMass_complement (detectorProbability 0) 500 E,
          wrong_calibration_control.1,
          nagataVisibilityTest_consistent⟩
  · rw [central_calibration.1]
    norm_num [weight, constantSample, bitWeight]
  · simp [frequency, count_constant]

theorem met_conf_s995_thousand_trial_coverage_and_midpoint_fringe_matches_derived :
    (∀ truth ∈ phaseBranch,
      (39 / 40 : ℝ) ≤ eventMass (detectorProbability truth) 1000
        (fun s => truth ∈ confidenceSet detectorProbability phaseBranch 1000 (1 / 10) (1 / 100) s)) ∧
    (Real.pi / 24) ∈ phaseBranch ∧
    detectorProbability (Real.pi / 24) = 423 / 1600 ∧
    inversePhase (423 / 1600) = Real.pi / 24 ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  have hpi24 : (Real.pi / 24) ∈ phaseBranch := by
    constructor <;> linarith [Real.pi_pos]
  have hp_pi24 : detectorProbability (Real.pi / 24) = 423 / 1600 := by
    rw [nominal_fringe (Real.pi / 24),
        show 4 * (Real.pi / 24) = Real.pi / 6 by ring,
        Real.sin_pi_div_six]
    norm_num
  refine ⟨?_, hpi24, hp_pi24, ?_, nagataSensitivityTest_consistent⟩
  · intro truth htruth
    have hcov := calibrated_coverage (detectorProbability truth) truth
      (1 / 10) (1 / 100) detectorProbability phaseBranch 1000 (by norm_num)
      (probability_regular truth).1.le (probability_regular truth).2.le
      (by norm_num) htruth (by norm_num)
    linarith
  · rw [← hp_pi24]
    exact branch_inverse (Real.pi / 24) hpi24

theorem met_conf_s999_negative_midpoint_branch_inversion_and_sample16_exclusion_matches_derived :
    (-Real.pi / 24) ∈ phaseBranch ∧
    detectorProbability (-Real.pi / 24) = 177 / 1600 ∧
    inversePhase (177 / 1600) = -Real.pi / 24 ∧
    (-Real.pi / 24) ∈ confidenceSet detectorProbability phaseBranch 16 (1 / 10) (1 / 100) sample16 ∧
    (-Real.pi / 8) ∉ confidenceSet detectorProbability phaseBranch 16 (1 / 10) (1 / 100) sample16 ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  have hneg24 : (-Real.pi / 24) ∈ phaseBranch := by
    constructor <;> linarith [Real.pi_pos]
  have hp_neg24 : detectorProbability (-Real.pi / 24) = 177 / 1600 := by
    rw [nominal_fringe (-Real.pi / 24),
        show 4 * (-Real.pi / 24) = -(Real.pi / 6) by ring,
        Real.sin_neg, Real.sin_pi_div_six]
    norm_num
  refine ⟨hneg24, hp_neg24, ?_, ?_, ?_, nagataVisibilityTest_consistent⟩
  · rw [← hp_neg24]
    exact branch_inverse (-Real.pi / 24) hneg24
  · refine ⟨hneg24, ?_⟩
    rw [hp_neg24, sample16_frequency]
    norm_num
  · intro h
    have hh := h.2
    rw [met_conf_s987_branch_injectivity_and_fringe_endpoints_matches_derived.2.2.1,
        sample16_frequency] at hh
    norm_num at hh

theorem met_conf_s999_sample16_exact_weight_and_copied_bit_control_matches_derived :
    weight (detectorProbability 0) 16 sample16 = (3 / 16 : ℝ) ^ 3 * (13 / 16 : ℝ) ^ 13 ∧
    meanSquareError (detectorProbability 0) 500 (frequency 500) (detectorProbability 0) = 39 / 128000 ∧
    (∑ b : Bool, bitWeight (1 / 2) b *
      (if |frequency 500 (constantSample 500 b) - (1 / 2 : ℝ)| ≤ 1 / 10 then (1 : ℝ) else 0)) = 0 ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, ?_, copied_bit_confidence_failure, nagataSensitivityTest_consistent⟩
  · rw [central_calibration.1]
    norm_num [sample16, weight, constantSample, bitWeight]
  · rw [frequency_mse (detectorProbability 0) 500 (by norm_num), central_calibration.1]
    norm_num

theorem met_conf_s1003_inverse_phase_odd_symmetry_and_two_thousand_trial_coverage_matches_derived :
    (∀ q : ℝ, inversePhase (3 / 8 - q) = -inversePhase q) ∧
    (∀ truth ∈ phaseBranch,
      (79 / 80 : ℝ) ≤ eventMass (detectorProbability truth) 2000
        (fun s => truth ∈ confidenceSet detectorProbability phaseBranch 2000 (1 / 10) (1 / 100) s)) ∧
    (79 / 80 : ℝ) ∈ Set.Icc (98 / 100 : ℝ) (99 / 100) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, ?_, by rw [Set.mem_Icc]; norm_num, nagataSensitivityTest_consistent⟩
  · intro q
    unfold inversePhase
    rw [show (3 / 8 - q - 3 / 16) / (123 / 800) = -((q - 3 / 16) / (123 / 800)) by ring,
        Real.arcsin_neg]
    ring
  · intro truth htruth
    have hcov := calibrated_coverage (detectorProbability truth) truth
      (1 / 10) (1 / 100) detectorProbability phaseBranch 2000 (by norm_num)
      (probability_regular truth).1.le (probability_regular truth).2.le
      (by norm_num) htruth (by norm_num)
    linarith

theorem met_conf_s1003_sample16_complement_frequency_and_thousand_trial_frequency_mse_matches_derived :
    meanSquareError (detectorProbability 0) 1000 (frequency 1000) (detectorProbability 0) =
      39 / 256000 ∧
    (39 / 256000 : ℝ) ∈ Set.Icc (15 / 100000 : ℝ) (16 / 100000) ∧
    frequency 16 (constantSample 16 true) = 1 ∧
    (0 : ℝ) ∉ confidenceSet detectorProbability phaseBranch 16 (1 / 10) (1 / 100)
      (constantSample 16 true) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  have hfreq_true : frequency 16 (constantSample 16 true) = 1 := by
    simp [frequency, count_constant]
  refine ⟨?_, by rw [Set.mem_Icc]; norm_num, hfreq_true, ?_, nagataVisibilityTest_consistent⟩
  · rw [frequency_mse (detectorProbability 0) 1000 (by norm_num), central_calibration.1]
    norm_num
  · intro h
    have hh := h.2
    rw [central_calibration.1, hfreq_true] at hh
    norm_num at hh

theorem met_conf_s1007_frequency_mse_scaling_and_two_thousand_trial_frequency_mse_matches_derived :
    (∀ (p : ℝ) (n : ℕ), 0 < n →
      (n : ℝ) * meanSquareError p n (frequency n) p = p * (1 - p)) ∧
    meanSquareError (detectorProbability 0) 2000 (frequency 2000) (detectorProbability 0) =
      39 / 512000 ∧
    (39 / 512000 : ℝ) ∈ Set.Icc (76 / 1000000 : ℝ) (77 / 1000000) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, ?_, by rw [Set.mem_Icc]; norm_num, nagataSensitivityTest_consistent⟩
  · intro p n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    rw [frequency_mse p n hn]
    field_simp
  · rw [frequency_mse (detectorProbability 0) 2000 (by norm_num), central_calibration.1]
    norm_num

theorem met_conf_s1007_half_peak_fringe_span_and_two_five_hundred_trial_coverage_matches_derived :
    detectorProbability (Real.pi / 24) - detectorProbability (-Real.pi / 24) = 123 / 800 ∧
    (detectorProbability (Real.pi / 24) - detectorProbability (-Real.pi / 24)) /
      (detectorProbability (Real.pi / 8) - detectorProbability (-Real.pi / 8)) = 1 / 2 ∧
    (123 / 800 : ℝ) ∈ Set.Icc (15 / 100 : ℝ) (16 / 100) ∧
    (∀ truth ∈ phaseBranch,
      (99 / 100 : ℝ) ≤ eventMass (detectorProbability truth) 2500
        (fun s => truth ∈ confidenceSet detectorProbability phaseBranch 2500 (1 / 10) (1 / 100) s)) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  have hpos24 := met_conf_s995_thousand_trial_coverage_and_midpoint_fringe_matches_derived.2.2.1
  have hneg24 := met_conf_s999_negative_midpoint_branch_inversion_and_sample16_exclusion_matches_derived.2.1
  have hfull := met_conf_s991_branch_endpoint_inversion_and_fringe_span_matches_derived.2.2.2.2
  refine ⟨by rw [hpos24, hneg24]; norm_num,
          by rw [hpos24, hneg24, hfull]; norm_num,
          by rw [Set.mem_Icc]; norm_num,
          ?_,
          nagataVisibilityTest_consistent⟩
  intro truth htruth
  have hcov := calibrated_coverage (detectorProbability truth) truth
    (1 / 10) (1 / 100) detectorProbability phaseBranch 2500 (by norm_num)
    (probability_regular truth).1.le (probability_regular truth).2.le
    (by norm_num) htruth (by norm_num)
  linarith

theorem met_conf_s1011_freq_diff_matches_derived :
    (∀ (p : ℝ) (m n : ℕ), 0 < m → 0 < n →
      meanSquareError p m (frequency m) p - meanSquareError p n (frequency n) p =
        p * (1 - p) * (((n : ℝ) - (m : ℝ)) / ((m : ℝ) * (n : ℝ)))) ∧
    meanSquareError (detectorProbability 0) 1000 (frequency 1000) (detectorProbability 0) -
      meanSquareError (detectorProbability 0) 2000 (frequency 2000) (detectorProbability 0) =
      39 / 512000 ∧
    (39 / 512000 : ℝ) ∈ Set.Icc (76 / 1000000 : ℝ) (77 / 1000000) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨?_, ?_, by rw [Set.mem_Icc]; norm_num, nagataSensitivityTest_consistent⟩
  · intro p m n hm hn
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    rw [frequency_mse p m hm, frequency_mse p n hn]
    field_simp
  · rw [frequency_mse (detectorProbability 0) 1000 (by norm_num),
        frequency_mse (detectorProbability 0) 2000 (by norm_num),
        central_calibration.1]
    norm_num

theorem met_conf_s1011_cov_5000_matches_derived :
    (detectorProbability (Real.pi / 8) + detectorProbability (-Real.pi / 8)) / 2 =
      detectorProbability 0 ∧
    (detectorProbability (Real.pi / 24) + detectorProbability (-Real.pi / 24)) / 2 =
      detectorProbability 0 ∧
    detectorProbability (Real.pi / 8) / detectorProbability (-Real.pi / 8) = 91 / 9 ∧
    (91 / 9 : ℝ) ∈ Set.Icc (101 / 10 : ℝ) (102 / 10) ∧
    (∀ truth ∈ phaseBranch,
      (199 / 200 : ℝ) ≤ eventMass (detectorProbability truth) 5000
        (fun s => truth ∈ confidenceSet detectorProbability phaseBranch 5000 (1 / 10) (1 / 100) s)) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  have hend := met_conf_s987_branch_injectivity_and_fringe_endpoints_matches_derived
  have hpos24 := met_conf_s995_thousand_trial_coverage_and_midpoint_fringe_matches_derived.2.2.1
  have hneg24 := met_conf_s999_negative_midpoint_branch_inversion_and_sample16_exclusion_matches_derived.2.1
  refine ⟨by rw [hend.2.2.2, hend.2.2.1, central_calibration.1]; norm_num,
          by rw [hpos24, hneg24, central_calibration.1]; norm_num,
          by rw [hend.2.2.2, hend.2.2.1]; norm_num,
          by rw [Set.mem_Icc]; norm_num,
          ?_,
          nagataVisibilityTest_consistent⟩
  intro truth htruth
  have hcov := calibrated_coverage (detectorProbability truth) truth
    (1 / 10) (1 / 100) detectorProbability phaseBranch 5000 (by norm_num)
    (probability_regular truth).1.le (probability_regular truth).2.le
    (by norm_num) htruth (by norm_num)
  linarith

example : (19/20 : ℝ) ≤ eventMass (3/16) 500
    (fun s => (0 : ℝ) ∈ confidenceSet detectorProbability phaseBranch 500 (1/10) (1/100) s) := by
  have h0 : (0 : ℝ) ∈ phaseBranch := by
    constructor <;> linarith [Real.pi_pos]
  simpa only [central_calibration.1] using exact_model_coverage_500 0 h0

example : inversePhase (3/16) = 0 := by norm_num [inversePhase]
example : 0 < weight (detectorProbability 0) 16 sample16 := sample16_positive
assert_pure_kernel nominal_fringe
assert_pure_kernel branch_angle
assert_pure_kernel branch_inverse
assert_pure_kernel branch_identifiable
assert_pure_kernel coverage_500
assert_pure_kernel exact_model_coverage_500
assert_pure_kernel sample16_frequency
assert_pure_kernel sample16_positive
assert_pure_kernel populated_confidence_set
assert_pure_kernel unrestricted_alias
assert_pure_kernel alias_outside_branch
assert_pure_kernel metrology_branch_inversion_matches_derived
assert_pure_kernel metrology_coverage_500_matches_derived
assert_pure_kernel met_conf_w6_populated_confidence_discrimination_matches_derived
assert_pure_kernel met_conf_w6_unrestricted_alias_equivalence_matches_derived
assert_pure_kernel met_conf_s987_branch_injectivity_and_fringe_endpoints_matches_derived
assert_pure_kernel met_conf_s987_calibrated_500_tolerance_and_sample16_matches_derived
assert_pure_kernel met_conf_s991_branch_endpoint_inversion_and_fringe_span_matches_derived
assert_pure_kernel met_conf_s991_central_coverage_500_and_tail_bound_matches_derived
assert_pure_kernel met_conf_s995_all_false_sample16_weight_and_complement_matches_derived
assert_pure_kernel met_conf_s995_thousand_trial_coverage_and_midpoint_fringe_matches_derived
assert_pure_kernel met_conf_s999_negative_midpoint_branch_inversion_and_sample16_exclusion_matches_derived
assert_pure_kernel met_conf_s999_sample16_exact_weight_and_copied_bit_control_matches_derived
assert_pure_kernel met_conf_s1003_inverse_phase_odd_symmetry_and_two_thousand_trial_coverage_matches_derived
assert_pure_kernel met_conf_s1003_sample16_complement_frequency_and_thousand_trial_frequency_mse_matches_derived
assert_pure_kernel met_conf_s1007_frequency_mse_scaling_and_two_thousand_trial_frequency_mse_matches_derived
assert_pure_kernel met_conf_s1007_half_peak_fringe_span_and_two_five_hundred_trial_coverage_matches_derived
assert_pure_kernel met_conf_s1011_freq_diff_matches_derived
assert_pure_kernel met_conf_s1011_cov_5000_matches_derived
end PhysProof.MetrologyConfidenceBridge
