import PhysProof.Physics.Quantum.PageWoottersConditioning
import PhysProof.Validation.PageWoottersTimeEmergenceTest

/-! Page Wootters Conditioning Bridge — The ideal internal-observer fringe is derived from clock projection and Born normalization in `PageWoottersConditioning`, not postulated as a cosine. -/

namespace PhysProof.PageWoottersConditioningBridge

open Quantum.PageWoottersConditioning

noncomputable section

def readoutContrast (f : ℝ → ℝ) : ℝ :=
  |f (Real.pi / 2) - f 0| / (f (Real.pi / 2) + f 0)

theorem contrast_range (f : ℝ → ℝ) (h₁ : 0 ≤ f (Real.pi / 2))
    (h₀ : 0 ≤ f 0) (hpos : 0 < f (Real.pi / 2) + f 0) :
    0 ≤ readoutContrast f ∧ readoutContrast f ≤ 1 := by
  refine ⟨div_nonneg (abs_nonneg _) hpos.le, ?_⟩
  apply (div_le_one hpos).2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem ideal_fringe_extrema (θ : ℝ) :
    conditionalProb singlet (clockKet 0) 0 ≤ conditionalProb singlet (clockKet θ) 0 ∧
    conditionalProb singlet (clockKet θ) 0 ≤
      conditionalProb singlet (clockKet (Real.pi / 2)) 0 := by
  simp only [singlet_prob_H, Real.sin_zero, Real.sin_pi_div_two, zero_pow (by decide : 2 ≠ 0),
    one_pow]
  constructor
  · positivity
  · nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]

theorem ideal_contrast_matches_preserved_ceiling :
    readoutContrast (fun θ => conditionalProb singlet (clockKet θ) 0) =
      (page_wootters_qm_ceiling.value : ℝ) := by
  norm_num [readoutContrast, singlet_prob_H, page_wootters_qm_ceiling]

theorem external_global_stationarity (θ : ℝ) :
    fidelity singlet (evolve (rotation θ) (rotation θ) singlet) = 1 :=
  stationary_fidelity θ

theorem coarse_clock_zero_contrast :
    mass singlet = 1 ∧
    (∀ θ : ℝ, evolve (rotation θ) (rotation θ) singlet = singlet) ∧
    readoutContrast (fun θ => forgottenClockProb singlet θ 0) = 0 := by
  refine ⟨singlet_normalized, singlet_stationary, ?_⟩
  norm_num [readoutContrast, forgotten_clock_flat]

theorem coarse_clock_nonzero_denominators (θ : ℝ) :
    clockMass singlet (clockKet θ) + clockMass singlet (systemKet θ) = 1 ∧
    forgottenClockProb singlet (Real.pi / 2) 0 + forgottenClockProb singlet 0 0 = 1 := by
  norm_num [singlet_clockMass, second_clockMass, forgotten_clock_flat]

theorem pw_ideal_contrast_ceiling_matches_derived :
    readoutContrast (fun θ => conditionalProb singlet (clockKet θ) 0) =
      (page_wootters_qm_ceiling.value : ℝ) ∧
    readoutContrast (fun θ => conditionalProb singlet (clockKet θ) 0) = 1 :=
  ⟨ideal_contrast_matches_preserved_ceiling,
    by norm_num [readoutContrast, singlet_prob_H]⟩

theorem pw_coarse_clock_erasure_matches_derived :
    readoutContrast (fun θ => forgottenClockProb singlet θ 0) = 0 ∧ mass singlet = 1 :=
  ⟨coarse_clock_zero_contrast.2.2, coarse_clock_zero_contrast.1⟩

theorem pw_cond_w6_fringe_extrema_and_stationarity_matches_derived (θ : ℝ) :
    (conditionalProb singlet (clockKet 0) 0 ≤ conditionalProb singlet (clockKet θ) 0 ∧
      conditionalProb singlet (clockKet θ) 0 ≤
        conditionalProb singlet (clockKet (Real.pi / 2)) 0) ∧
    fidelity singlet (evolve (rotation θ) (rotation θ) singlet) =
      (page_wootters_qm_ceiling.value : ℝ) := by
  refine ⟨ideal_fringe_extrema θ, ?_⟩
  rw [external_global_stationarity θ]
  norm_num [page_wootters_qm_ceiling_value]

theorem pw_cond_w6_coarse_clock_normalization_matches_derived (θ : ℝ) :
    clockMass singlet (clockKet θ) + clockMass singlet (systemKet θ) = 1 ∧
      forgottenClockProb singlet (Real.pi / 2) 0 + forgottenClockProb singlet 0 0 = 1 :=
  coarse_clock_nonzero_denominators θ

theorem pw_cond_s987_vertical_branch_contrast_and_complementarity_matches_derived (θ : ℝ) :
    readoutContrast (fun φ => conditionalProb singlet (clockKet φ) 1) =
      (page_wootters_qm_ceiling.value : ℝ) ∧
    conditionalProb singlet (clockKet θ) 0 + conditionalProb singlet (clockKet θ) 1 =
      (page_wootters_qm_ceiling.value : ℝ) ∧
    clockMass singlet (clockKet θ) = 1 / 2 := by
  refine ⟨?_, ?_, singlet_clockMass θ⟩
  · norm_num [readoutContrast, singlet_prob_V, page_wootters_qm_ceiling]
  · rw [(conditional_distribution θ).2.2, page_wootters_qm_ceiling_value]

theorem pw_cond_s987_separable_stationary_vs_unequal_generator_matches_derived (θ : ℝ) :
    evolve (rotation θ) (rotation θ) productEigen = productEigen ∧
    readoutContrast (fun φ => conditionalProb productEigen (clockKet φ) 0) = 0 ∧
    fidelity singlet (evolve (rotation (Real.pi / 2)) (rotation 0) singlet) = 0 ∧
    (moreva_2014_external_visibility.value : ℝ) +
      (moreva_2014_external_visibility.uncertainty : ℝ) ≤
      readoutContrast (fun φ => conditionalProb singlet (clockKet φ) 0) := by
  refine ⟨productEigen_stationary θ, ?_, unequal_generator_control.2, ?_⟩
  · rw [readoutContrast,
      (stationary_product_control (Real.pi / 2) 0).2.2.2,
      (stationary_product_control 0 0).2.2.2]
    norm_num
  · rw [ideal_contrast_matches_preserved_ceiling]
    exact moreva_dual_observer_long_chain_via_qm_ceiling.1

theorem pw_cond_s991_quadrature_equipartition_and_zero_clock_control_matches_derived :
    conditionalProb singlet (clockKet (Real.pi / 4)) 0 = 1 / 2 ∧
    conditionalProb singlet (clockKet (Real.pi / 4)) 1 = 1 / 2 ∧
    clockMass productHH (clockKet (Real.pi / 2)) = 0 ∧
    (∑ j, conditionalProb productHH (clockKet (Real.pi / 2)) j) = 0 ∧
    mass productHH = 1 := by
  refine ⟨?_, ?_, zero_clock_control.1, zero_clock_control.2, product_normalized⟩
  · rw [singlet_prob_H, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [singlet_prob_V, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

theorem pw_cond_s991_product_no_evolution_and_moreva_consistency_matches_derived :
    conditionalProb productHH (clockKet 0) 0 = 1 ∧
    conditionalProb productHH (clockKet 0) 1 = 0 ∧
    readoutContrast (fun θ => forgottenClockProb singlet θ 1) = 0 ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  have hprod := product_no_conditional_evolution 0 (by rw [Real.cos_zero]; norm_num)
  refine ⟨hprod.2.1, hprod.2.2, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent⟩
  rw [readoutContrast, forgotten_clock_flat (Real.pi / 2) 1, forgotten_clock_flat 0 1]
  norm_num

theorem pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived :
    conditionalProb singlet (clockKet (Real.pi / 6)) 0 = 1 / 4 ∧
    conditionalProb singlet (clockKet (Real.pi / 6)) 1 = 3 / 4 ∧
    conditionalProb singlet (clockKet (Real.pi / 3)) 0 = 3 / 4 ∧
    conditionalProb singlet (clockKet (Real.pi / 3)) 1 = 1 / 4 ∧
    conditionalProb singlet (clockKet (Real.pi / 3)) 0 ∈
      moreva_2014_external_visibility.interval := by
  have h30 : conditionalProb singlet (clockKet (Real.pi / 3)) 0 = 3 / 4 := by
    rw [singlet_prob_H, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, h30, ?_, ?_⟩
  · rw [singlet_prob_H, Real.sin_pi_div_six]
    norm_num
  · rw [singlet_prob_V, Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [singlet_prob_V, Real.cos_pi_div_three]
    norm_num
  · rw [h30]
    unfold Measurement.interval
    rw [Set.mem_Icc]
    simp [moreva_2014_external_visibility]
    norm_num

theorem pw_cond_w18_complementary_angle_duality_and_moreva_intervals_matches_derived :
    (∀ θ : ℝ, conditionalProb singlet (clockKet (Real.pi / 2 - θ)) 0 =
      conditionalProb singlet (clockKet θ) 1) ∧
    (∀ θ : ℝ, conditionalProb singlet (clockKet (Real.pi / 2 - θ)) 1 =
      conditionalProb singlet (clockKet θ) 0) ∧
    moreva_2014_external_visibility.interval = Set.Icc (3 / 4 : ℝ) (19 / 20) ∧
    page_wootters_qm_ceiling.interval = Set.Icc (1 : ℝ) 1 ∧
    fidelity singlet (evolve (rotation 0) (rotation 0) singlet) ∈
      page_wootters_qm_ceiling.interval := by
  refine ⟨fun θ => by rw [singlet_prob_H, singlet_prob_V, Real.sin_pi_div_two_sub],
    fun θ => by rw [singlet_prob_V, singlet_prob_H, Real.cos_pi_div_two_sub],
    by unfold Measurement.interval; simp [moreva_2014_external_visibility]; norm_num,
    by unfold Measurement.interval; simp [page_wootters_qm_ceiling],
    ?_⟩
  rw [external_global_stationarity 0]
  unfold Measurement.interval
  rw [Set.mem_Icc]
  simp [page_wootters_qm_ceiling]

theorem pw_cond_w22_pi_periodicity_parity_and_stationarity_interval_matches_derived :
    (∀ θ : ℝ, conditionalProb singlet (clockKet (θ + Real.pi)) 0 =
      conditionalProb singlet (clockKet θ) 0) ∧
    (∀ θ : ℝ, conditionalProb singlet (clockKet (θ + Real.pi)) 1 =
      conditionalProb singlet (clockKet θ) 1) ∧
    (∀ θ : ℝ, conditionalProb singlet (clockKet (-θ)) 0 =
      conditionalProb singlet (clockKet θ) 0) ∧
    moreva_2014_internal_stationarity_fidelity.interval = Set.Icc (9 / 10 : ℝ) 1 ∧
    fidelity singlet (evolve (rotation 0) (rotation 0) singlet) ∈
      moreva_2014_internal_stationarity_fidelity.interval := by
  refine ⟨fun θ => by rw [singlet_prob_H, singlet_prob_H, Real.sin_add_pi]; ring,
    fun θ => by rw [singlet_prob_V, singlet_prob_V, Real.cos_add_pi]; ring,
    fun θ => by rw [singlet_prob_H, singlet_prob_H, Real.sin_neg]; ring,
    by unfold Measurement.interval; simp [moreva_2014_internal_stationarity_fidelity]; norm_num,
    ?_⟩
  rw [external_global_stationarity 0]
  unfold Measurement.interval
  rw [Set.mem_Icc]
  simp [moreva_2014_internal_stationarity_fidelity]
  norm_num

theorem pw_cond_w22_branch_bias_identity_and_sixth_third_turn_bias_matches_derived :
    (∀ θ : ℝ, conditionalProb singlet (clockKet θ) 1 -
      conditionalProb singlet (clockKet θ) 0 =
      1 - 2 * conditionalProb singlet (clockKet θ) 0) ∧
    conditionalProb singlet (clockKet (Real.pi / 6)) 1 -
      conditionalProb singlet (clockKet (Real.pi / 6)) 0 = 1 / 2 ∧
    conditionalProb singlet (clockKet (Real.pi / 3)) 0 -
      conditionalProb singlet (clockKet (Real.pi / 3)) 1 = 1 / 2 ∧
    conditionalProb singlet (clockKet (Real.pi / 6)) 1 ∈
      moreva_2014_external_visibility.interval ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  have h18 := pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived
  refine ⟨fun θ => by
      rw [singlet_prob_V, singlet_prob_H]
      linarith [Real.sin_sq_add_cos_sq θ],
    by linarith [h18.1, h18.2.1],
    by linarith [h18.2.2.1, h18.2.2.2.1],
    ?_,
    moreva2014InternalStationarityTest_consistent⟩
  rw [h18.2.1, ← h18.2.2.1]
  exact h18.2.2.2.2

theorem pw_cond_w26_v_branch_parity_and_supplementary_angle_symmetry_matches_derived :
    (∀ θ : ℝ, conditionalProb singlet (clockKet (-θ)) 1 =
      conditionalProb singlet (clockKet θ) 1) ∧
    (∀ θ : ℝ, conditionalProb singlet (clockKet (Real.pi - θ)) 0 =
      conditionalProb singlet (clockKet θ) 0) ∧
    (∀ θ : ℝ, conditionalProb singlet (clockKet (Real.pi - θ)) 1 =
      conditionalProb singlet (clockKet θ) 1) ∧
    conditionalProb singlet (clockKet (2 * Real.pi / 3)) 0 = 3 / 4 ∧
    conditionalProb singlet (clockKet (2 * Real.pi / 3)) 0 ∈
      moreva_2014_external_visibility.interval := by
  have h18 := pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived
  have h2pi3 : conditionalProb singlet (clockKet (2 * Real.pi / 3)) 0 = 3 / 4 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      singlet_prob_H, Real.sin_pi_sub, ← singlet_prob_H]
    exact h18.2.2.1
  refine ⟨fun θ => by rw [singlet_prob_V, singlet_prob_V, Real.cos_neg],
    fun θ => by rw [singlet_prob_H, singlet_prob_H, Real.sin_pi_sub],
    fun θ => by rw [singlet_prob_V, singlet_prob_V, Real.cos_pi_sub]; ring,
    h2pi3,
    ?_⟩
  rw [h2pi3, ← h18.2.2.1]
  exact h18.2.2.2.2

theorem pw_cond_w26_squared_probability_sum_and_quadrature_variance_matches_derived :
    (∀ θ : ℝ, conditionalProb singlet (clockKet θ) 0 ^ 2 +
      conditionalProb singlet (clockKet θ) 1 ^ 2 +
      2 * conditionalProb singlet (clockKet θ) 0 *
        conditionalProb singlet (clockKet θ) 1 = 1) ∧
    conditionalProb singlet (clockKet (Real.pi / 4)) 0 ^ 2 +
      conditionalProb singlet (clockKet (Real.pi / 4)) 1 ^ 2 = 1 / 2 ∧
    conditionalProb singlet (clockKet (Real.pi / 6)) 0 ^ 2 +
      conditionalProb singlet (clockKet (Real.pi / 6)) 1 ^ 2 = 5 / 8 ∧
    conditionalProb singlet (clockKet (Real.pi / 4)) 0 +
      conditionalProb singlet (clockKet (Real.pi / 4)) 1 ∈
      moreva_2014_internal_stationarity_fidelity.interval ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) := by
  have h991 := pw_cond_s991_quadrature_equipartition_and_zero_clock_control_matches_derived
  have h18 := pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived
  refine ⟨fun θ => by
      have hsum : conditionalProb singlet (clockKet θ) 0 +
          conditionalProb singlet (clockKet θ) 1 = 1 := by
        rw [singlet_prob_H, singlet_prob_V]
        exact Real.sin_sq_add_cos_sq θ
      nlinarith [hsum],
    by rw [h991.1, h991.2.1]; norm_num,
    by rw [h18.1, h18.2.1]; norm_num,
    by
      rw [h991.1, h991.2.1]
      unfold Measurement.interval
      rw [Set.mem_Icc]
      simp [moreva_2014_internal_stationarity_fidelity]
      norm_num,
    moreva2014ExternalVisibilityTest_consistent⟩

theorem pw_cond_w30_five_sixth_turn_and_three_quarter_turn_conditional_matches_derived :
    conditionalProb singlet (clockKet (5 * Real.pi / 6)) 0 = 1 / 4 ∧
    conditionalProb singlet (clockKet (5 * Real.pi / 6)) 1 = 3 / 4 ∧
    conditionalProb singlet (clockKet (3 * Real.pi / 4)) 0 = 1 / 2 ∧
    conditionalProb singlet (clockKet (3 * Real.pi / 4)) 1 = 1 / 2 ∧
    conditionalProb singlet (clockKet (5 * Real.pi / 6)) 1 ∈
      moreva_2014_external_visibility.interval ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) := by
  have h26 := pw_cond_w26_v_branch_parity_and_supplementary_angle_symmetry_matches_derived
  have h18 := pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived
  have h991 := pw_cond_s991_quadrature_equipartition_and_zero_clock_control_matches_derived
  have h56_0 : conditionalProb singlet (clockKet (5 * Real.pi / 6)) 0 = 1 / 4 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, h26.2.1, h18.1]
  have h56_1 : conditionalProb singlet (clockKet (5 * Real.pi / 6)) 1 = 3 / 4 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, h26.2.2.1, h18.2.1]
  have h34_0 : conditionalProb singlet (clockKet (3 * Real.pi / 4)) 0 = 1 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, h26.2.1, h991.1]
  have h34_1 : conditionalProb singlet (clockKet (3 * Real.pi / 4)) 1 = 1 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, h26.2.2.1, h991.2.1]
  refine ⟨h56_0, h56_1, h34_0, h34_1, ?_, moreva2014ExternalVisibilityTest_consistent⟩
  rw [h56_1, ← h18.2.2.1]
  exact h18.2.2.2.2

theorem pw_cond_w30_product_variance_bound_and_quadrature_saturation_matches_derived :
    (∀ θ : ℝ,
      4 * conditionalProb singlet (clockKet θ) 0 *
        conditionalProb singlet (clockKet θ) 1 ≤ 1) ∧
    4 * conditionalProb singlet (clockKet (Real.pi / 4)) 0 *
      conditionalProb singlet (clockKet (Real.pi / 4)) 1 = 1 ∧
    4 * conditionalProb singlet (clockKet (Real.pi / 6)) 0 *
      conditionalProb singlet (clockKet (Real.pi / 6)) 1 = 3 / 4 ∧
    4 * conditionalProb singlet (clockKet 0) 0 *
      conditionalProb singlet (clockKet 0) 1 = 0 ∧
    4 * conditionalProb singlet (clockKet (Real.pi / 6)) 0 *
      conditionalProb singlet (clockKet (Real.pi / 6)) 1 ∈
        moreva_2014_external_visibility.interval ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  have h991 := pw_cond_s991_quadrature_equipartition_and_zero_clock_control_matches_derived
  have h18 := pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived
  have hpi6 :
      4 * conditionalProb singlet (clockKet (Real.pi / 6)) 0 *
        conditionalProb singlet (clockKet (Real.pi / 6)) 1 = 3 / 4 := by
    rw [h18.1, h18.2.1]
    norm_num
  refine ⟨?_, ?_, hpi6, ?_, ?_, moreva2014InternalStationarityTest_consistent⟩
  · intro θ
    have hsum : conditionalProb singlet (clockKet θ) 0 +
        conditionalProb singlet (clockKet θ) 1 = 1 := by
      rw [singlet_prob_H, singlet_prob_V]
      exact Real.sin_sq_add_cos_sq θ
    have hsq : 0 ≤ (conditionalProb singlet (clockKet θ) 0 -
        conditionalProb singlet (clockKet θ) 1) ^ 2 := sq_nonneg _
    nlinarith
  · rw [h991.1, h991.2.1]
    norm_num
  · rw [singlet_prob_H, Real.sin_zero]
    norm_num
  · rw [hpi6, ← h18.2.2.1]
    exact h18.2.2.2.2

example : readoutContrast (fun _ => (1 / 2 : ℝ)) = 0 := by
  norm_num [readoutContrast]

theorem pw_cond_w34_7pi6_prob_matches_derived :
    conditionalProb singlet (clockKet (7 * Real.pi / 6)) 0 = 1 / 4 ∧
    conditionalProb singlet (clockKet (7 * Real.pi / 6)) 1 = 3 / 4 ∧
    conditionalProb singlet (clockKet (4 * Real.pi / 3)) 0 = 3 / 4 ∧
    conditionalProb singlet (clockKet (4 * Real.pi / 3)) 1 = 1 / 4 ∧
    conditionalProb singlet (clockKet (4 * Real.pi / 3)) 0 ∈
      moreva_2014_external_visibility.interval ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) := by
  have h22 := pw_cond_w22_pi_periodicity_parity_and_stationarity_interval_matches_derived
  have h18 := pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived
  have h76_0 : conditionalProb singlet (clockKet (7 * Real.pi / 6)) 0 = 1 / 4 := by
    rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, h22.1, h18.1]
  have h76_1 : conditionalProb singlet (clockKet (7 * Real.pi / 6)) 1 = 3 / 4 := by
    rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, h22.2.1, h18.2.1]
  have h43_0 : conditionalProb singlet (clockKet (4 * Real.pi / 3)) 0 = 3 / 4 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, h22.1, h18.2.2.1]
  have h43_1 : conditionalProb singlet (clockKet (4 * Real.pi / 3)) 1 = 1 / 4 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, h22.2.1, h18.2.2.2.1]
  refine ⟨h76_0, h76_1, h43_0, h43_1, ?_, moreva2014ExternalVisibilityTest_consistent⟩
  rw [h43_0, ← h18.2.2.1]
  exact h18.2.2.2.2

theorem pw_cond_w34_quartic_matches_derived :
    (∀ θ : ℝ,
      conditionalProb singlet (clockKet θ) 0 ^ 2 -
        conditionalProb singlet (clockKet θ) 1 ^ 2 =
      conditionalProb singlet (clockKet θ) 0 -
        conditionalProb singlet (clockKet θ) 1) ∧
    conditionalProb singlet (clockKet (Real.pi / 3)) 0 ^ 2 -
      conditionalProb singlet (clockKet (Real.pi / 3)) 1 ^ 2 = 1 / 2 ∧
    conditionalProb singlet (clockKet (Real.pi / 6)) 1 ^ 2 -
      conditionalProb singlet (clockKet (Real.pi / 6)) 0 ^ 2 = 1 / 2 ∧
    conditionalProb singlet (clockKet (Real.pi / 3)) 0 ^ 2 +
      conditionalProb singlet (clockKet (Real.pi / 6)) 0 ^ 2 +
      conditionalProb singlet (clockKet (Real.pi / 6)) 0 = 7 / 8 ∧
    conditionalProb singlet (clockKet (Real.pi / 3)) 0 ^ 2 +
      conditionalProb singlet (clockKet (Real.pi / 6)) 0 ^ 2 +
      conditionalProb singlet (clockKet (Real.pi / 6)) 0 ∈
        moreva_2014_external_visibility.interval ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  have h18 := pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived
  have hsum78 :
      conditionalProb singlet (clockKet (Real.pi / 3)) 0 ^ 2 +
        conditionalProb singlet (clockKet (Real.pi / 6)) 0 ^ 2 +
        conditionalProb singlet (clockKet (Real.pi / 6)) 0 = 7 / 8 := by
    rw [h18.2.2.1, h18.1]
    norm_num
  refine ⟨?_, ?_, ?_, hsum78, ?_, moreva2014InternalStationarityTest_consistent⟩
  · intro θ
    have hsum : conditionalProb singlet (clockKet θ) 0 +
        conditionalProb singlet (clockKet θ) 1 = 1 := by
      rw [singlet_prob_H, singlet_prob_V]
      exact Real.sin_sq_add_cos_sq θ
    nlinarith [hsum]
  · rw [h18.2.2.1, h18.2.2.2.1]
    norm_num
  · rw [h18.2.1, h18.1]
    norm_num
  · rw [hsum78]
    unfold Measurement.interval
    rw [Set.mem_Icc]
    simp [moreva_2014_external_visibility]
    norm_num

assert_pure_kernel contrast_range
assert_pure_kernel ideal_fringe_extrema
assert_pure_kernel ideal_contrast_matches_preserved_ceiling
assert_pure_kernel external_global_stationarity
assert_pure_kernel coarse_clock_zero_contrast
assert_pure_kernel coarse_clock_nonzero_denominators
assert_pure_kernel pw_ideal_contrast_ceiling_matches_derived
assert_pure_kernel pw_coarse_clock_erasure_matches_derived
assert_pure_kernel pw_cond_w6_fringe_extrema_and_stationarity_matches_derived
assert_pure_kernel pw_cond_w6_coarse_clock_normalization_matches_derived
assert_pure_kernel pw_cond_s987_vertical_branch_contrast_and_complementarity_matches_derived
assert_pure_kernel pw_cond_s987_separable_stationary_vs_unequal_generator_matches_derived
assert_pure_kernel pw_cond_s991_quadrature_equipartition_and_zero_clock_control_matches_derived
assert_pure_kernel pw_cond_s991_product_no_evolution_and_moreva_consistency_matches_derived
assert_pure_kernel pw_cond_w18_sixth_and_third_turn_conditional_probabilities_matches_derived
assert_pure_kernel pw_cond_w18_complementary_angle_duality_and_moreva_intervals_matches_derived
assert_pure_kernel pw_cond_w22_pi_periodicity_parity_and_stationarity_interval_matches_derived
assert_pure_kernel pw_cond_w22_branch_bias_identity_and_sixth_third_turn_bias_matches_derived
assert_pure_kernel pw_cond_w26_v_branch_parity_and_supplementary_angle_symmetry_matches_derived
assert_pure_kernel pw_cond_w26_squared_probability_sum_and_quadrature_variance_matches_derived
assert_pure_kernel pw_cond_w30_five_sixth_turn_and_three_quarter_turn_conditional_matches_derived
assert_pure_kernel pw_cond_w30_product_variance_bound_and_quadrature_saturation_matches_derived
assert_pure_kernel pw_cond_w34_7pi6_prob_matches_derived
assert_pure_kernel pw_cond_w34_quartic_matches_derived

end

end PhysProof.PageWoottersConditioningBridge
