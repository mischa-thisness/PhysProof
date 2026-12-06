import PhysProof.Physics.Quantum.SorkinEnsembleEstimator
import PhysProof.Validation.QuantumInfo.SorkinThreeSlitTest

/-! Three-path ensemble calibration bridge — Connects a ratio-of-averages null and deterministic calibration envelope to the unchanged stored Sorkin intervals. -/

set_option linter.style.longLine false

namespace PhysProof

open Quantum.SorkinDetectorResponse Quantum.SorkinEnsembleEstimator

theorem sorkin_ensemble_null_in_recorded_intervals {ι : Type*} [Fintype ι]
    (e : Ensemble ι) (a b c : ι → ℂ) (g background : ι → ℝ)
    (hmodel : ∀ i, e.cycle i = (ideal (a i) (b i) (c i)).affine (g i) (background i))
    (hscale : 0 < e.scaleMean) :
    e.ratioOfMeans ∈ sorkin_kappa_kauten2017.interval ∧
      e.ratioOfMeans ∈ sorkin_kappa_sinha2010.interval := by
  rw [(e.affine_ideal_null a b c g background hmodel hscale).2]
  exact sorkin_measurements_both_contain_derived_zero

theorem sorkin_ensemble_calibrated_in_kauten_interval {ι : Type*} [Fintype ι]
    (e : Ensemble ι) (a b c : ι → ℂ) (g background eta : ι → ℝ)
    (herror : ∀ i, ErrorBounds ((ideal (a i) (b i) (c i)).affine (g i) (background i))
      (e.cycle i) (eta i)) (hscale : 0 < e.scaleMean)
    (hbudget : 8 * e.average eta / e.scaleMean ≤ 31 / 10 ^ 6) :
    e.ratioOfMeans ∈ sorkin_kappa_kauten2017.interval := by
  have hb := e.calibrated_ratio_bound a b c g background eta herror hscale
  have hi := abs_le.mp (le_trans hb hbudget)
  simp only [Measurement.interval, Set.mem_Icc]
  norm_num [sorkin_kappa_kauten2017]
  norm_num at hi
  exact hi

theorem sorkin_two_draw_control_outside_kauten_interval :
    (∑ sample : Bool × Bool, (1/4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) ∉
      sorkin_kappa_kauten2017.interval := by
  rw [finite_sample_ratio_bias.2]
  norm_num [Measurement.interval, sorkin_kappa_kauten2017]

theorem sorkin_ensemble_born_null_matches_derived {ι : Type*} [Fintype ι]
    (e : Ensemble ι) (a b c : ι → ℂ) (g background : ι → ℝ)
    (hmodel : ∀ i, e.cycle i = (ideal (a i) (b i) (c i)).affine (g i) (background i))
    (hscale : 0 < e.scaleMean) :
    e.ratioOfMeans = 0 ∧ e.ratioOfMeans ∈ sorkin_kappa_kauten2017.interval :=
  ⟨(e.affine_ideal_null a b c g background hmodel hscale).2,
    (sorkin_ensemble_null_in_recorded_intervals e a b c g background hmodel hscale).1⟩

theorem sorkin_calibrated_budget_matches_derived {ι : Type*} [Fintype ι]
    (e : Ensemble ι) (a b c : ι → ℂ) (g background eta : ι → ℝ)
    (herror : ∀ i, ErrorBounds ((ideal (a i) (b i) (c i)).affine (g i) (background i))
      (e.cycle i) (eta i)) (hscale : 0 < e.scaleMean)
    (hbudget : 8 * e.average eta / e.scaleMean ≤ 31 / 10 ^ 6) :
    e.ratioOfMeans ∈ sorkin_kappa_kauten2017.interval :=
  sorkin_ensemble_calibrated_in_kauten_interval e a b c g background eta herror hscale hbudget

theorem sorkin_ens_w6_common_gain_invariance_and_dual_bounds_matches_derived
    {ι : Type*} [Fintype ι]
    (e : Ensemble ι) (a b c : ι → ℂ) (g_i background_i : ι → ℝ)
    (g background : ℝ) (hg : 0 < g)
    (hmodel : ∀ i, e.cycle i = (ideal (a i) (b i) (c i)).affine (g_i i) (background_i i))
    (hscale : 0 < e.scaleMean) :
    (e.affine g background).ratioOfMeans = e.ratioOfMeans ∧
    (e.affine g background).ratioOfMeans = 0 ∧
    (e.affine g background).ratioOfMeans ∈ sorkin_kappa_kauten2017.interval ∧
    (e.affine g background).ratioOfMeans ∈ sorkin_kappa_sinha2010.interval ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have haff := (e.affine_ratioOfMeans g background hg hscale).2
  have hnull := (e.affine_ideal_null a b c g_i background_i hmodel hscale).2
  have hinter := sorkin_ensemble_null_in_recorded_intervals e a b c g_i background_i hmodel hscale
  refine ⟨haff, ?_, ?_, ?_, sorkinKautenTest_consistent, sorkinSinhaTest_consistent⟩
  · rw [haff, hnull]
  · rw [haff]; exact hinter.1
  · rw [haff]; exact hinter.2

theorem sorkin_ens_w6_covariance_discrepancy_and_two_draw_exclusion_matches_derived :
    twoCycles.ratioOfMeans = 0 ∧
    twoCycles.ratioOfMeans ∈ sorkin_kappa_kauten2017.interval ∧
    twoCycles.meanOfRatios = 1 / 24 ∧
    twoCycles.meanOfRatios ∉
      TestablePrediction.theoreticalBound (alpha := SorkinKautenTest) ∧
    (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) = 1 / 48 ∧
    (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) ∉
      sorkin_kappa_kauten2017.interval := by
  refine ⟨averaging_order_counterexample.2.2.1, ?_,
    averaging_order_counterexample.2.2.2.1, ?_,
    finite_sample_ratio_bias.2,
    sorkin_two_draw_control_outside_kauten_interval⟩
  · rw [averaging_order_counterexample.2.2.1]
    exact sorkin_measurements_both_contain_derived_zero.1
  · change twoCycles.meanOfRatios ∉ Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4)
    rw [averaging_order_counterexample.2.2.2.1, Set.mem_Icc]
    norm_num

assert_pure_kernel sorkin_ensemble_null_in_recorded_intervals
assert_pure_kernel sorkin_ensemble_calibrated_in_kauten_interval
assert_pure_kernel sorkin_two_draw_control_outside_kauten_interval
assert_pure_kernel sorkin_ensemble_born_null_matches_derived
assert_pure_kernel sorkin_calibrated_budget_matches_derived
assert_pure_kernel sorkin_ens_w6_common_gain_invariance_and_dual_bounds_matches_derived
assert_pure_kernel sorkin_ens_w6_covariance_discrepancy_and_two_draw_exclusion_matches_derived

theorem sorkin_ens_s989_constant_scale_and_covariance_cancellation_matches_derived
    {ι : Type*} [Fintype ι] (e : Ensemble ι) (d : ℝ) (hd : 0 < d) :
    ((∀ i, (e.cycle i).pairScale = d) → e.ratioOfMeans = e.meanOfRatios) ∧
    ((∀ i, 0 < (e.cycle i).pairScale) →
      e.ratioOfMeans = e.meanOfRatios + e.scaleCovariance / e.scaleMean) ∧
    twoCycles.meanOfRatios + twoCycles.scaleCovariance / twoCycles.scaleMean =
      twoCycles.ratioOfMeans ∧
    twoCycles.scaleCovariance = -(3 / 8) ∧
    twoCycles.meanOfRatios ∉ sorkin_kappa_sinha2010.interval ∧
    twoCycles.meanOfRatios ∉
      TestablePrediction.theoreticalBound (alpha := SorkinSinhaTest) := by
  refine ⟨e.constant_scale d hd,
          e.ratioOfMeans_eq_mean_add_covariance,
          ?_,
          averaging_order_counterexample.2.2.2.2,
          ?_, ?_⟩
  · rw [averaging_order_counterexample.2.2.2.1,
        averaging_order_counterexample.2.2.2.2,
        averaging_order_counterexample.2.1,
        averaging_order_counterexample.2.2.1]
    norm_num
  · rw [averaging_order_counterexample.2.2.2.1]
    norm_num [Measurement.interval, sorkin_kappa_sinha2010]
  · change twoCycles.meanOfRatios ∉ Set.Icc (-(1 : ℝ) / 40) (1 / 40)
    rw [averaging_order_counterexample.2.2.2.1, Set.mem_Icc]
    norm_num

theorem sorkin_ens_s989_opposite_phase_normalization_and_dual_envelope_matches_derived
    {ι : Type*} [Fintype ι]
    (e : Ensemble ι) (a b c : ι → ℂ) (g background eta : ι → ℝ)
    (herror : ∀ i, ErrorBounds ((ideal (a i) (b i) (c i)).affine (g i) (background i))
      (e.cycle i) (eta i)) (hscale : 0 < e.scaleMean)
    (hbudget : 8 * e.average eta / e.scaleMean ≤ 31 / 10 ^ 6) :
    oppositePhases.scaleMean = 2 ∧
    oppositePhases.averagedReadings.pairScale = 0 ∧
    oppositePhases.ratioOfMeans = 0 ∧
    oppositePhases.ratioOfMeans ∈ sorkin_kappa_kauten2017.interval ∧
    oppositePhases.ratioOfMeans ∈ sorkin_kappa_sinha2010.interval ∧
    e.ratioOfMeans ∈ sorkin_kappa_kauten2017.interval ∧
    e.ratioOfMeans ∈ TestablePrediction.theoreticalBound (alpha := SorkinKautenTest) ∧
    e.ratioOfMeans ∈ sorkin_kappa_sinha2010.interval ∧
    e.ratioOfMeans ∈ TestablePrediction.theoreticalBound (alpha := SorkinSinhaTest) := by
  have hkauten := sorkin_ensemble_calibrated_in_kauten_interval e a b c g background eta
    herror hscale hbudget
  have hsinha : e.ratioOfMeans ∈ sorkin_kappa_sinha2010.interval := by
    have hb := e.calibrated_ratio_bound a b c g background eta herror hscale
    have hi := abs_le.mp (le_trans hb hbudget)
    simp only [Measurement.interval, Set.mem_Icc, sorkin_kappa_sinha2010]
    push_cast
    constructor <;> linarith [hi.1, hi.2]
  refine ⟨normalization_order_counterexample.1,
          normalization_order_counterexample.2.1,
          normalization_order_counterexample.2.2,
          ?_, ?_,
          hkauten,
          sorkinKautenTest_consistent hkauten,
          hsinha,
          sorkinSinhaTest_consistent hsinha⟩
  · rw [normalization_order_counterexample.2.2]
    exact sorkin_measurements_both_contain_derived_zero.1
  · rw [normalization_order_counterexample.2.2]
    exact sorkin_measurements_both_contain_derived_zero.2

theorem sorkin_ens_w15_two_draw_batch_table_and_regime_split_matches_derived :
    (twoDrawBatch (false, false)).ratioOfMeans = 1 / 6 ∧
    (twoDrawBatch (true, true)).ratioOfMeans = -(1 / 12) ∧
    (twoDrawBatch (false, true)).ratioOfMeans = 0 ∧
    (twoDrawBatch (true, false)).ratioOfMeans = 0 ∧
    (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) ∉
      sorkin_kappa_sinha2010.interval ∧
    (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) ∈
      TestablePrediction.theoreticalBound (alpha := SorkinSinhaTest) ∧
    (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) ∉
      sorkin_kappa_kauten2017.interval ∧
    (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) ∉
      TestablePrediction.theoreticalBound (alpha := SorkinKautenTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, sorkin_two_draw_control_outside_kauten_interval, ?_⟩
  · norm_num [twoDrawBatch, Ensemble.ratioOfMeans, Ensemble.residualMean,
      Ensemble.scaleMean, Ensemble.average, contrastCycle, ideal, Readings.affine,
      Readings.map, Readings.residual, Readings.pairScale, Readings.pairAB,
      Readings.pairAC, Readings.pairBC]
  · norm_num [twoDrawBatch, Ensemble.ratioOfMeans, Ensemble.residualMean,
      Ensemble.scaleMean, Ensemble.average, contrastCycle, ideal, Readings.affine,
      Readings.map, Readings.residual, Readings.pairScale, Readings.pairAB,
      Readings.pairAC, Readings.pairBC]
  · norm_num [twoDrawBatch, Ensemble.ratioOfMeans, Ensemble.residualMean,
      Ensemble.scaleMean, Ensemble.average, contrastCycle, ideal, Readings.affine,
      Readings.map, Readings.residual, Readings.pairScale, Readings.pairAB,
      Readings.pairAC, Readings.pairBC]
  · norm_num [twoDrawBatch, Ensemble.ratioOfMeans, Ensemble.residualMean,
      Ensemble.scaleMean, Ensemble.average, contrastCycle, ideal, Readings.affine,
      Readings.map, Readings.residual, Readings.pairScale, Readings.pairAB,
      Readings.pairAC, Readings.pairBC]
  · rw [finite_sample_ratio_bias.2]
    norm_num [Measurement.interval, sorkin_kappa_sinha2010]
  · change (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) ∈
      Set.Icc (-(1 : ℝ) / 40) (1 / 40)
    rw [finite_sample_ratio_bias.2, Set.mem_Icc]
    norm_num
  · change (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) ∉
      Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4)
    rw [finite_sample_ratio_bias.2, Set.mem_Icc]
    norm_num

theorem sorkin_ens_w15_calibrated_margin_inside_kauten_and_sinha_matches_derived
    {ι : Type*} [Fintype ι]
    (e : Ensemble ι) (a b c : ι → ℂ) (g background eta : ι → ℝ)
    (herror : ∀ i, ErrorBounds ((ideal (a i) (b i) (c i)).affine (g i) (background i))
      (e.cycle i) (eta i)) (hscale : 0 < e.scaleMean)
    (hbudget : 8 * e.average eta / e.scaleMean ≤ 31 / 10 ^ 6) :
    |e.ratioOfMeans| ≤ 31 / 10 ^ 6 ∧
    69 / 10 ^ 6 ≤ 1 / 10 ^ 4 - |e.ratioOfMeans| ∧
    24969 / 10 ^ 6 ≤ 1 / 40 - |e.ratioOfMeans| ∧
    e.ratioOfMeans ∈ sorkin_kappa_kauten2017.interval ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have hb := le_trans (e.calibrated_ratio_bound a b c g background eta herror hscale) hbudget
  refine ⟨hb, by linarith [hb], by linarith [hb],
    sorkin_ensemble_calibrated_in_kauten_interval e a b c g background eta herror hscale hbudget,
    sorkinKautenTest_consistent, sorkinSinhaTest_consistent⟩

theorem sorkin_ens_w19_two_draw_batch_spread_and_sinha_exclusion_matches_derived :
    (twoDrawBatch (false, false)).ratioOfMeans -
      (twoDrawBatch (true, true)).ratioOfMeans = 1 / 4 ∧
    (twoDrawBatch (false, false)).ratioOfMeans +
      (twoDrawBatch (true, true)).ratioOfMeans = 1 / 12 ∧
    twoCycles.meanOfRatios -
      (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).ratioOfMeans) = 1 / 48 ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-31 / 10 ^ 6 : ℝ) (31 / 10 ^ 6)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-55 / 10 ^ 4 : ℝ) (183 / 10 ^ 4)) := by
  have h15 := sorkin_ens_w15_two_draw_batch_table_and_regime_split_matches_derived
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h15.1, h15.2.1]
    norm_num
  · rw [h15.1, h15.2.1]
    norm_num
  · rw [averaging_order_counterexample.2.2.2.1, finite_sample_ratio_bias.2]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [sorkin_kappa_kauten2017]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [sorkin_kappa_sinha2010]
    norm_num

theorem sorkin_ens_w19_scale_covariance_identity_and_interval_widths_matches_derived :
    twoCycles.scaleMean = 9 ∧
    twoCycles.scaleCovariance / twoCycles.scaleMean = -(1 / 24) ∧
    twoCycles.ratioOfMeans - twoCycles.meanOfRatios =
      twoCycles.scaleCovariance / twoCycles.scaleMean ∧
    (sorkin_kappa_sinha2010.uncertainty : ℝ) / (sorkin_kappa_kauten2017.uncertainty : ℝ) =
      11900 / 31 ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have hsm : twoCycles.scaleMean = 9 := averaging_order_counterexample.2.1
  have hcov : twoCycles.scaleCovariance / twoCycles.scaleMean = -(1 / 24) := by
    rw [averaging_order_counterexample.2.2.2.2, hsm]
    norm_num
  refine ⟨hsm, hcov, ?_, ?_, sorkinKautenTest_consistent, sorkinSinhaTest_consistent⟩
  · rw [averaging_order_counterexample.2.2.1, averaging_order_counterexample.2.2.2.1, hcov]
    norm_num
  · simp [sorkin_kappa_sinha2010, sorkin_kappa_kauten2017]
    norm_num

theorem sorkin_ens_w23_two_draw_scale_means_and_unbiased_scale_expectation_matches_derived :
    (twoDrawBatch (false, false)).scaleMean = 6 ∧
    (twoDrawBatch (true, true)).scaleMean = 12 ∧
    (twoDrawBatch (false, true)).scaleMean = 9 ∧
    (twoDrawBatch (true, false)).scaleMean = 9 ∧
    (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).scaleMean) =
      twoCycles.scaleMean ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have hs_ff : (twoDrawBatch (false, false)).scaleMean = 6 := by
    norm_num [twoDrawBatch, Ensemble.scaleMean, Ensemble.average, contrastCycle,
      ideal, Readings.affine, Readings.map, Readings.pairScale, Readings.pairAB,
      Readings.pairAC, Readings.pairBC]
  have hs_tt : (twoDrawBatch (true, true)).scaleMean = 12 := by
    norm_num [twoDrawBatch, Ensemble.scaleMean, Ensemble.average, contrastCycle,
      ideal, Readings.affine, Readings.map, Readings.pairScale, Readings.pairAB,
      Readings.pairAC, Readings.pairBC]
  have hs_ft : (twoDrawBatch (false, true)).scaleMean = 9 := by
    norm_num [twoDrawBatch, Ensemble.scaleMean, Ensemble.average, contrastCycle,
      ideal, Readings.affine, Readings.map, Readings.pairScale, Readings.pairAB,
      Readings.pairAC, Readings.pairBC]
  have hs_tf : (twoDrawBatch (true, false)).scaleMean = 9 := by
    norm_num [twoDrawBatch, Ensemble.scaleMean, Ensemble.average, contrastCycle,
      ideal, Readings.affine, Readings.map, Readings.pairScale, Readings.pairAB,
      Readings.pairAC, Readings.pairBC]
  refine ⟨hs_ff, hs_tt, hs_ft, hs_tf, ?_,
    sorkinKautenTest_consistent, sorkinSinhaTest_consistent⟩
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hs_ff, hs_tt, hs_ft, hs_tf,
    averaging_order_counterexample.2.1]
  norm_num

theorem sorkin_ens_w23_affine_gain_invariance_and_contrast_cycle_kappas_matches_derived :
    (∀ (g b : ℝ), 0 < g →
      (twoCycles.affine g b).scaleMean = 9 * g ∧
      (twoCycles.affine g b).ratioOfMeans = 0 ∧
      (oppositePhases.affine g b).scaleMean = 2 * g ∧
      (oppositePhases.affine g b).ratioOfMeans = 0) ∧
    (contrastCycle false).kappa = 1 / 6 ∧
    (contrastCycle true).kappa = -(1 / 12) ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-31 / 1000000 : ℝ) (31 / 1000000)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-55 / 10000 : ℝ) (183 / 10000)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g b hg
    have hsm_tc : twoCycles.scaleMean = 9 := averaging_order_counterexample.2.1
    have hrm_tc : twoCycles.ratioOfMeans = 0 := averaging_order_counterexample.2.2.1
    have hsm_op : oppositePhases.scaleMean = 2 := normalization_order_counterexample.1
    have hrm_op : oppositePhases.ratioOfMeans = 0 := normalization_order_counterexample.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [twoCycles.affine_scaleMean g b (le_of_lt hg), hsm_tc]; ring
    · rw [(twoCycles.affine_ratioOfMeans g b hg (by linarith [hsm_tc])).2, hrm_tc]
    · rw [oppositePhases.affine_scaleMean g b (le_of_lt hg), hsm_op]; ring
    · rw [(oppositePhases.affine_ratioOfMeans g b hg (by linarith [hsm_op])).2, hrm_op]
  · norm_num [contrastCycle, ideal, Readings.kappa, Readings.residual,
      Readings.pairScale, Readings.pairAB, Readings.pairAC, Readings.pairBC]
  · norm_num [contrastCycle, ideal, Readings.affine, Readings.map, Readings.kappa,
      Readings.residual, Readings.pairScale, Readings.pairAB, Readings.pairAC,
      Readings.pairBC]
  · rw [Measurement.consistentWith_Icc_iff]
    simp [sorkin_kappa_kauten2017]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [sorkin_kappa_sinha2010]
    norm_num

theorem sorkin_ens_w27_two_draw_residual_means_and_zero_residual_sum_matches_derived :
    (twoDrawBatch (false, false)).residualMean = 1 ∧
    (twoDrawBatch (true, true)).residualMean = -1 ∧
    (twoDrawBatch (false, true)).residualMean = 0 ∧
    (twoDrawBatch (true, false)).residualMean = 0 ∧
    (∑ sample : Bool × Bool, (1 / 4 : ℝ) * (twoDrawBatch sample).residualMean) = 0 ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have h00 : (twoDrawBatch (false, false)).residualMean = 1 := by
    norm_num [twoDrawBatch, contrastCycle, ideal, Ensemble.residualMean, Ensemble.average,
      Readings.affine, Readings.map, Readings.residual, Fintype.sum_bool]
  have h11 : (twoDrawBatch (true, true)).residualMean = -1 := by
    norm_num [twoDrawBatch, contrastCycle, ideal, Ensemble.residualMean, Ensemble.average,
      Readings.affine, Readings.map, Readings.residual, Fintype.sum_bool]
  have h01 : (twoDrawBatch (false, true)).residualMean = 0 := by
    norm_num [twoDrawBatch, contrastCycle, ideal, Ensemble.residualMean, Ensemble.average,
      Readings.affine, Readings.map, Readings.residual, Fintype.sum_bool]
  have h10 : (twoDrawBatch (true, false)).residualMean = 0 := by
    norm_num [twoDrawBatch, contrastCycle, ideal, Ensemble.residualMean, Ensemble.average,
      Readings.affine, Readings.map, Readings.residual, Fintype.sum_bool]
  refine ⟨h00, h11, h01, h10, ?_, sorkinKautenTest_consistent, sorkinSinhaTest_consistent⟩
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h00, h11, h01, h10]
  norm_num

theorem sorkin_ens_w27_contrast_cycle_scales_and_kauten_sinha_inclusion_matches_derived :
    (contrastCycle false).pairScale = 6 ∧
    (contrastCycle true).pairScale = 12 ∧
    (contrastCycle false).residual = 1 ∧
    (contrastCycle true).residual = -1 ∧
    (∀ x ∈ sorkin_kappa_kauten2017.interval, x ∈ sorkin_kappa_sinha2010.interval) ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-31 / 1000000 : ℝ) (31 / 1000000)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-55 / 10000 : ℝ) (183 / 10000)) := by
  have h23 := sorkin_ens_w23_affine_gain_invariance_and_contrast_cycle_kappas_matches_derived
  refine ⟨?_, ?_, ?_, ?_, ?_, h23.2.2.2.1, h23.2.2.2.2⟩
  · norm_num [contrastCycle, ideal, Readings.pairScale, Readings.pairAB, Readings.pairAC,
      Readings.pairBC]
  · norm_num [contrastCycle, ideal, Readings.affine, Readings.map, Readings.pairScale,
      Readings.pairAB, Readings.pairAC, Readings.pairBC]
  · norm_num [contrastCycle, ideal, Readings.residual]
  · norm_num [contrastCycle, ideal, Readings.affine, Readings.map, Readings.residual]
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx ⊢
    simp only [sorkin_kappa_kauten2017] at hx
    simp only [sorkin_kappa_sinha2010]
    push_cast at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem sorkin_ens_w31_scale_spread_matches_derived :
    (twoDrawBatch (true, true)).scaleMean - (twoDrawBatch (false, false)).scaleMean = 6 ∧
    (twoDrawBatch (true, true)).scaleMean / (twoDrawBatch (false, false)).scaleMean = 2 ∧
    (twoDrawBatch (false, true)).scaleMean - (twoDrawBatch (false, false)).scaleMean = 3 ∧
    (twoDrawBatch (true, true)).scaleMean - (twoDrawBatch (false, true)).scaleMean = 3 ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-31 / 1000000 : ℝ) (31 / 1000000)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-55 / 10000 : ℝ) (183 / 10000)) := by
  have h23 := sorkin_ens_w23_two_draw_scale_means_and_unbiased_scale_expectation_matches_derived
  have h27 := sorkin_ens_w27_contrast_cycle_scales_and_kauten_sinha_inclusion_matches_derived
  refine ⟨?_, ?_, ?_, ?_, h27.2.2.2.2.2.1, h27.2.2.2.2.2.2⟩
  · rw [h23.2.1, h23.1]; norm_num
  · rw [h23.2.1, h23.1]; norm_num
  · rw [h23.2.2.1, h23.1]; norm_num
  · rw [h23.2.1, h23.2.2.1]; norm_num

theorem sorkin_ens_w31_cycle_ratios_matches_derived :
    (contrastCycle false).kappa / (contrastCycle true).kappa = -2 ∧
    (contrastCycle false).kappa + 2 * (contrastCycle true).kappa = 0 ∧
    ((contrastCycle false).pairScale + (contrastCycle true).pairScale) / 2 =
      twoCycles.scaleMean ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have h23 := sorkin_ens_w23_affine_gain_invariance_and_contrast_cycle_kappas_matches_derived
  have h27 := sorkin_ens_w27_contrast_cycle_scales_and_kauten_sinha_inclusion_matches_derived
  refine ⟨?_, ?_, ?_, sorkinKautenTest_consistent, sorkinSinhaTest_consistent⟩
  · rw [h23.2.1, h23.2.2.1]; norm_num
  · rw [h23.2.1, h23.2.2.1]; norm_num
  · rw [h27.1, h27.2.1, averaging_order_counterexample.2.1]; norm_num

assert_pure_kernel sorkin_ens_s989_constant_scale_and_covariance_cancellation_matches_derived
assert_pure_kernel sorkin_ens_s989_opposite_phase_normalization_and_dual_envelope_matches_derived
assert_pure_kernel sorkin_ens_w15_two_draw_batch_table_and_regime_split_matches_derived
assert_pure_kernel sorkin_ens_w15_calibrated_margin_inside_kauten_and_sinha_matches_derived
assert_pure_kernel sorkin_ens_w19_two_draw_batch_spread_and_sinha_exclusion_matches_derived
assert_pure_kernel sorkin_ens_w19_scale_covariance_identity_and_interval_widths_matches_derived
assert_pure_kernel sorkin_ens_w23_two_draw_scale_means_and_unbiased_scale_expectation_matches_derived
assert_pure_kernel sorkin_ens_w23_affine_gain_invariance_and_contrast_cycle_kappas_matches_derived
assert_pure_kernel sorkin_ens_w27_two_draw_residual_means_and_zero_residual_sum_matches_derived
assert_pure_kernel sorkin_ens_w27_contrast_cycle_scales_and_kauten_sinha_inclusion_matches_derived
assert_pure_kernel sorkin_ens_w31_scale_spread_matches_derived
assert_pure_kernel sorkin_ens_w31_cycle_ratios_matches_derived

end PhysProof
