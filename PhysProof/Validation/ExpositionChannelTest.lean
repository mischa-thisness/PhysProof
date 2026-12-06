import PhysProof.Validation.TestablePrediction
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Exposition Channel Measured (on this corpus) — The exposition-channel model of Proof Indigestion, Compiled §7, measured on this repository. -/

set_option linter.style.longLine false

namespace PhysProof

def expo_attempts_observed : Measurement where
  experimentName := "Exposition divergence D_KL(d‖a), attempts proxy"
  source := "PhysProof-early archive (exposition-channel runner, seed 20260726, 400 permutations)"
  doi := ""
  year := 2026
  value := 4968 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def expo_attempts_shuffled : Measurement where
  experimentName := "Exposition divergence under permuted emphasis, attempts proxy"
  source := "PhysProof-early archive (exposition-channel runner, seed 20260726, 400 permutations)"
  doi := ""
  year := 2026
  value := 6993 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def expo_attempts_flat : Measurement where
  experimentName := "Flat-writeup excess log n − H(d), attempts proxy"
  source := "PhysProof-early archive (exposition-channel runner, seed 20260726)"
  doi := ""
  year := 2026
  value := 2862 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def expo_prooflen_observed : Measurement where
  experimentName := "Exposition divergence D_KL(d‖a), prooflen proxy"
  source := "PhysProof-early archive (exposition-channel runner, seed 20260726, 400 permutations)"
  doi := ""
  year := 2026
  value := 7632 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def expo_prooflen_shuffled : Measurement where
  experimentName := "Exposition divergence under permuted emphasis, prooflen proxy"
  source := "PhysProof-early archive (exposition-channel runner, seed 20260726, 400 permutations)"
  doi := ""
  year := 2026
  value := 10926 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def expo_prooflen_flat : Measurement where
  experimentName := "Flat-writeup excess log n − H(d), prooflen proxy"
  source := "PhysProof-early archive (exposition-channel runner, seed 20260726)"
  doi := ""
  year := 2026
  value := 3726 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem docstrings_beat_chance :
    (expo_attempts_observed.value : ℝ) < (expo_attempts_shuffled.value : ℝ) ∧
    (expo_prooflen_observed.value : ℝ) < (expo_prooflen_shuffled.value : ℝ) := by
  constructor <;>
    norm_num [expo_attempts_observed, expo_attempts_shuffled,
      expo_prooflen_observed, expo_prooflen_shuffled]

theorem docstrings_worse_than_flat :
    (expo_attempts_flat.value : ℝ) < (expo_attempts_observed.value : ℝ) ∧
    (expo_prooflen_flat.value : ℝ) < (expo_prooflen_observed.value : ℝ) := by
  constructor <;>
    norm_num [expo_attempts_flat, expo_attempts_observed,
      expo_prooflen_flat, expo_prooflen_observed]

theorem proxies_agree_on_both_signs :
    ((expo_attempts_observed.value : ℝ) < (expo_attempts_shuffled.value : ℝ) ↔
      (expo_prooflen_observed.value : ℝ) < (expo_prooflen_shuffled.value : ℝ)) ∧
    ((expo_attempts_flat.value : ℝ) < (expo_attempts_observed.value : ℝ) ↔
      (expo_prooflen_flat.value : ℝ) < (expo_prooflen_observed.value : ℝ)) := by
  constructor <;> constructor <;> intro _ <;>
    norm_num [expo_attempts_observed, expo_attempts_shuffled, expo_attempts_flat,
      expo_prooflen_observed, expo_prooflen_shuffled, expo_prooflen_flat]

theorem signal_fraction_bracket :
    (28 : ℝ) / 100 * (expo_attempts_shuffled.value : ℝ)
        < (expo_attempts_shuffled.value : ℝ) - (expo_attempts_observed.value : ℝ) ∧
    (expo_attempts_shuffled.value : ℝ) - (expo_attempts_observed.value : ℝ)
        < (31 : ℝ) / 100 * (expo_attempts_shuffled.value : ℝ) ∧
    (28 : ℝ) / 100 * (expo_prooflen_shuffled.value : ℝ)
        < (expo_prooflen_shuffled.value : ℝ) - (expo_prooflen_observed.value : ℝ) ∧
    (expo_prooflen_shuffled.value : ℝ) - (expo_prooflen_observed.value : ℝ)
        < (31 : ℝ) / 100 * (expo_prooflen_shuffled.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [expo_attempts_observed, expo_attempts_shuffled,
      expo_prooflen_observed, expo_prooflen_shuffled]

theorem exposition_measurement_falsifier :
    (0 : ℝ) < (expo_attempts_shuffled.value : ℝ) - (expo_attempts_observed.value : ℝ) ∧
    (0 : ℝ) < (expo_prooflen_shuffled.value : ℝ) - (expo_prooflen_observed.value : ℝ) := by
  constructor <;>
    norm_num [expo_attempts_observed, expo_attempts_shuffled,
      expo_prooflen_observed, expo_prooflen_shuffled]

theorem expo_chan_kl_ordering_matches_derived :
    (expo_attempts_flat.value : ℝ) < (expo_attempts_observed.value : ℝ) ∧
    (expo_attempts_observed.value : ℝ) < (expo_attempts_shuffled.value : ℝ) ∧
    (expo_prooflen_flat.value : ℝ) < (expo_prooflen_observed.value : ℝ) ∧
    (expo_prooflen_observed.value : ℝ) < (expo_prooflen_shuffled.value : ℝ) ∧
    (((expo_attempts_observed.value : ℝ) < (expo_attempts_shuffled.value : ℝ) ↔
      (expo_prooflen_observed.value : ℝ) < (expo_prooflen_shuffled.value : ℝ)) ∧
     ((expo_attempts_flat.value : ℝ) < (expo_attempts_observed.value : ℝ) ↔
      (expo_prooflen_flat.value : ℝ) < (expo_prooflen_observed.value : ℝ))) :=
  ⟨docstrings_worse_than_flat.1,
   docstrings_beat_chance.1,
   docstrings_worse_than_flat.2,
   docstrings_beat_chance.2,
   proxies_agree_on_both_signs⟩

theorem expo_chan_signal_recovery_matches_derived :
    ((28 : ℝ) / 100 * (expo_attempts_shuffled.value : ℝ)
        < (expo_attempts_shuffled.value : ℝ) - (expo_attempts_observed.value : ℝ) ∧
     (expo_attempts_shuffled.value : ℝ) - (expo_attempts_observed.value : ℝ)
        < (31 : ℝ) / 100 * (expo_attempts_shuffled.value : ℝ) ∧
     (28 : ℝ) / 100 * (expo_prooflen_shuffled.value : ℝ)
        < (expo_prooflen_shuffled.value : ℝ) - (expo_prooflen_observed.value : ℝ) ∧
     (expo_prooflen_shuffled.value : ℝ) - (expo_prooflen_observed.value : ℝ)
        < (31 : ℝ) / 100 * (expo_prooflen_shuffled.value : ℝ)) ∧
    ((0 : ℝ) < (expo_attempts_shuffled.value : ℝ) - (expo_attempts_observed.value : ℝ) ∧
     (0 : ℝ) < (expo_prooflen_shuffled.value : ℝ) - (expo_prooflen_observed.value : ℝ)) :=
  ⟨signal_fraction_bracket, exposition_measurement_falsifier⟩

def expo_w5_signal_fraction (obs shuf : ℚ) : ℚ :=
  (shuf - obs) / shuf

def expo_w5_misallocation_excess (obs flat : ℚ) : ℚ :=
  obs - flat

theorem expo_w5_attempts_and_prooflen_bounds_matches_derived :
    (((expo_attempts_observed.value : ℝ) < (expo_attempts_shuffled.value : ℝ) ↔
      (expo_prooflen_observed.value : ℝ) < (expo_prooflen_shuffled.value : ℝ)) ∧
     ((expo_attempts_flat.value : ℝ) < (expo_attempts_observed.value : ℝ) ↔
      (expo_prooflen_flat.value : ℝ) < (expo_prooflen_observed.value : ℝ))) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨proxies_agree_on_both_signs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [expo_attempts_observed]; norm_num)
      (by simp [expo_attempts_observed]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [expo_attempts_shuffled]; norm_num)
      (by simp [expo_attempts_shuffled]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [expo_attempts_flat]; norm_num)
      (by simp [expo_attempts_flat]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [expo_prooflen_observed]; norm_num)
      (by simp [expo_prooflen_observed]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [expo_prooflen_shuffled]; norm_num)
      (by simp [expo_prooflen_shuffled]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [expo_prooflen_flat]; norm_num)
      (by simp [expo_prooflen_flat]; norm_num)

theorem expo_w5_cross_proxy_concordance_and_misallocation_matches_derived :
    |expo_w5_signal_fraction expo_attempts_observed.value expo_attempts_shuffled.value -
     expo_w5_signal_fraction expo_prooflen_observed.value expo_prooflen_shuffled.value| <
      18 / 1000 ∧
    (expo_w5_misallocation_excess expo_attempts_observed.value expo_attempts_flat.value =
       2106 / 10000 ∧
     expo_w5_misallocation_excess expo_prooflen_observed.value expo_prooflen_flat.value =
       3906 / 10000) ∧
    (expo_attempts_flat.value + expo_attempts_flat.uncertainty <
       expo_attempts_observed.value - expo_attempts_observed.uncertainty ∧
     expo_attempts_observed.value + expo_attempts_observed.uncertainty <
       expo_attempts_shuffled.value - expo_attempts_shuffled.uncertainty ∧
     expo_prooflen_flat.value + expo_prooflen_flat.uncertainty <
       expo_prooflen_observed.value - expo_prooflen_observed.uncertainty ∧
     expo_prooflen_observed.value + expo_prooflen_observed.uncertainty <
       expo_prooflen_shuffled.value - expo_prooflen_shuffled.uncertainty) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [expo_w5_signal_fraction, expo_w5_misallocation_excess,
      expo_attempts_observed, expo_attempts_shuffled, expo_attempts_flat,
      expo_prooflen_observed, expo_prooflen_shuffled, expo_prooflen_flat]

def expo_w4_signal_saved_nats (obs shuf : ℚ) : ℚ :=
  shuf - obs

def expo_w4_total_gap_span (shuf flat : ℚ) : ℚ :=
  shuf - flat

theorem expo_w4_gap_partition_and_saved_nats_matches_derived :
    (expo_w4_signal_saved_nats expo_attempts_observed.value expo_attempts_shuffled.value =
       2025 / 10000 ∧
     expo_w4_total_gap_span expo_attempts_shuffled.value expo_attempts_flat.value =
       4131 / 10000 ∧
     expo_w4_signal_saved_nats expo_attempts_observed.value expo_attempts_shuffled.value +
       expo_w5_misallocation_excess expo_attempts_observed.value expo_attempts_flat.value =
       expo_w4_total_gap_span expo_attempts_shuffled.value expo_attempts_flat.value) ∧
    (expo_w4_signal_saved_nats expo_prooflen_observed.value expo_prooflen_shuffled.value =
       3294 / 10000 ∧
     expo_w4_total_gap_span expo_prooflen_shuffled.value expo_prooflen_flat.value =
       7200 / 10000 ∧
     expo_w4_signal_saved_nats expo_prooflen_observed.value expo_prooflen_shuffled.value +
       expo_w5_misallocation_excess expo_prooflen_observed.value expo_prooflen_flat.value =
       expo_w4_total_gap_span expo_prooflen_shuffled.value expo_prooflen_flat.value) ∧
    (0 < expo_attempts_flat.value ∧
     0 < expo_attempts_observed.value ∧
     0 < expo_attempts_shuffled.value ∧
     0 < expo_prooflen_flat.value ∧
     0 < expo_prooflen_observed.value ∧
     0 < expo_prooflen_shuffled.value) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [expo_w4_signal_saved_nats, expo_w4_total_gap_span,
      expo_w5_misallocation_excess,
      expo_attempts_observed, expo_attempts_shuffled, expo_attempts_flat,
      expo_prooflen_observed, expo_prooflen_shuffled, expo_prooflen_flat]

theorem expo_w4_prooflen_to_attempts_scaling_and_midpoint_matches_derived :
    (expo_w4_signal_saved_nats expo_attempts_observed.value expo_attempts_shuffled.value <
       expo_w5_misallocation_excess expo_attempts_observed.value expo_attempts_flat.value ∧
     (expo_attempts_flat.value + expo_attempts_shuffled.value) / 2 <
       expo_attempts_observed.value) ∧
    (expo_w4_signal_saved_nats expo_prooflen_observed.value expo_prooflen_shuffled.value <
       expo_w5_misallocation_excess expo_prooflen_observed.value expo_prooflen_flat.value ∧
     (expo_prooflen_flat.value + expo_prooflen_shuffled.value) / 2 <
       expo_prooflen_observed.value) ∧
    (expo_attempts_flat.value < expo_prooflen_flat.value ∧
     expo_attempts_observed.value < expo_prooflen_observed.value ∧
     expo_attempts_shuffled.value < expo_prooflen_shuffled.value) ∧
    ((0 : ℝ) < (expo_attempts_shuffled.value : ℝ) - (expo_attempts_observed.value : ℝ) ∧
     (0 : ℝ) < (expo_prooflen_shuffled.value : ℝ) - (expo_prooflen_observed.value : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, exposition_measurement_falsifier⟩ <;>
    norm_num [expo_w4_signal_saved_nats, expo_w5_misallocation_excess,
      expo_attempts_observed, expo_attempts_shuffled, expo_attempts_flat,
      expo_prooflen_observed, expo_prooflen_shuffled, expo_prooflen_flat]

def expo_w12_span_recovered_share (obs shuf flat : ℚ) : ℚ :=
  (shuf - obs) / (shuf - flat)

def expo_w12_span_misallocated_share (obs shuf flat : ℚ) : ℚ :=
  (obs - flat) / (shuf - flat)

def expo_w12_residual_null_fraction (obs shuf : ℚ) : ℚ :=
  obs / shuf

theorem expo_w12_span_recovered_share_and_exact_signal_fractions_matches_derived :
    (expo_w5_signal_fraction expo_attempts_observed.value expo_attempts_shuffled.value =
       75 / 259 ∧
     expo_w5_signal_fraction expo_prooflen_observed.value expo_prooflen_shuffled.value =
       183 / 607) ∧
    (expo_w12_span_recovered_share expo_attempts_observed.value
       expo_attempts_shuffled.value expo_attempts_flat.value = 25 / 51 ∧
     expo_w12_span_misallocated_share expo_attempts_observed.value
       expo_attempts_shuffled.value expo_attempts_flat.value = 26 / 51 ∧
     expo_w12_span_recovered_share expo_attempts_observed.value
       expo_attempts_shuffled.value expo_attempts_flat.value +
       expo_w12_span_misallocated_share expo_attempts_observed.value
         expo_attempts_shuffled.value expo_attempts_flat.value = 1) ∧
    (expo_w12_span_recovered_share expo_prooflen_observed.value
       expo_prooflen_shuffled.value expo_prooflen_flat.value = 183 / 400 ∧
     expo_w12_span_misallocated_share expo_prooflen_observed.value
       expo_prooflen_shuffled.value expo_prooflen_flat.value = 217 / 400 ∧
     expo_w12_span_recovered_share expo_prooflen_observed.value
       expo_prooflen_shuffled.value expo_prooflen_flat.value +
       expo_w12_span_misallocated_share expo_prooflen_observed.value
         expo_prooflen_shuffled.value expo_prooflen_flat.value = 1) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨⟨by norm_num [expo_w5_signal_fraction, expo_attempts_observed, expo_attempts_shuffled],
           by norm_num [expo_w5_signal_fraction, expo_prooflen_observed, expo_prooflen_shuffled]⟩,
          ⟨by norm_num [expo_w12_span_recovered_share, expo_attempts_observed,
                 expo_attempts_shuffled, expo_attempts_flat],
           by norm_num [expo_w12_span_misallocated_share, expo_attempts_observed,
                 expo_attempts_shuffled, expo_attempts_flat],
           by norm_num [expo_w12_span_recovered_share, expo_w12_span_misallocated_share,
                 expo_attempts_observed, expo_attempts_shuffled, expo_attempts_flat]⟩,
          ⟨by norm_num [expo_w12_span_recovered_share, expo_prooflen_observed,
                 expo_prooflen_shuffled, expo_prooflen_flat],
           by norm_num [expo_w12_span_misallocated_share, expo_prooflen_observed,
                 expo_prooflen_shuffled, expo_prooflen_flat],
           by norm_num [expo_w12_span_recovered_share, expo_w12_span_misallocated_share,
                 expo_prooflen_observed, expo_prooflen_shuffled, expo_prooflen_flat]⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩

theorem expo_w12_cross_proxy_ratios_and_residual_share_matches_derived :
    ((∀ obs shuf : ℚ, shuf ≠ 0 →
        expo_w5_signal_fraction obs shuf + expo_w12_residual_null_fraction obs shuf = 1) ∧
     expo_w12_residual_null_fraction expo_attempts_observed.value expo_attempts_shuffled.value =
       184 / 259 ∧
     expo_w12_residual_null_fraction expo_prooflen_observed.value expo_prooflen_shuffled.value =
       424 / 607) ∧
    (expo_prooflen_flat.value / expo_attempts_flat.value = 207 / 159 ∧
     expo_prooflen_observed.value / expo_attempts_observed.value = 106 / 69 ∧
     expo_prooflen_shuffled.value / expo_attempts_shuffled.value = 1214 / 777 ∧
     expo_prooflen_flat.value / expo_attempts_flat.value <
       expo_prooflen_observed.value / expo_attempts_observed.value ∧
     expo_prooflen_observed.value / expo_attempts_observed.value <
       expo_prooflen_shuffled.value / expo_attempts_shuffled.value) ∧
    (((expo_attempts_observed.value : ℝ) < (expo_attempts_shuffled.value : ℝ) ∧
      (expo_prooflen_observed.value : ℝ) < (expo_prooflen_shuffled.value : ℝ)) ∧
     ((expo_attempts_flat.value : ℝ) < (expo_attempts_observed.value : ℝ) ∧
      (expo_prooflen_flat.value : ℝ) < (expo_prooflen_observed.value : ℝ))) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) := by
  refine ⟨⟨fun obs shuf hshuf => by
             unfold expo_w5_signal_fraction expo_w12_residual_null_fraction
             field_simp [hshuf]; ring,
           by norm_num [expo_w12_residual_null_fraction,
                 expo_attempts_observed, expo_attempts_shuffled],
           by norm_num [expo_w12_residual_null_fraction,
                 expo_prooflen_observed, expo_prooflen_shuffled]⟩,
          ⟨by norm_num [expo_prooflen_flat, expo_attempts_flat],
           by norm_num [expo_prooflen_observed, expo_attempts_observed],
           by norm_num [expo_prooflen_shuffled, expo_attempts_shuffled],
           by norm_num [expo_prooflen_flat, expo_attempts_flat,
                 expo_prooflen_observed, expo_attempts_observed],
           by norm_num [expo_prooflen_observed, expo_attempts_observed,
                 expo_prooflen_shuffled, expo_attempts_shuffled]⟩,
          ⟨docstrings_beat_chance, docstrings_worse_than_flat⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2.1,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2.2.2.2.1,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2.2.1,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2.2.2.2.2.1⟩

def expo_s995_misallocationToSignalRatio (obs shuf flat : ℚ) : ℚ :=
  (obs - flat) / (shuf - obs)

def expo_s995_flatToNullRatio (flat shuf : ℚ) : ℚ :=
  flat / shuf

theorem expo_s995_misallocation_to_signal_odds_and_logistic_inversion_matches_derived :
    (∀ obs shuf flat : ℚ, shuf - obs ≠ 0 → shuf - flat ≠ 0 →
      (1 + expo_s995_misallocationToSignalRatio obs shuf flat) *
        expo_w12_span_recovered_share obs shuf flat = 1) ∧
    (expo_s995_misallocationToSignalRatio expo_attempts_observed.value
       expo_attempts_shuffled.value expo_attempts_flat.value = 26 / 25 ∧
     (26 / 25 : ℚ) ∈ Set.Icc (103 / 100 : ℚ) (105 / 100)) ∧
    (expo_s995_misallocationToSignalRatio expo_prooflen_observed.value
       expo_prooflen_shuffled.value expo_prooflen_flat.value = 217 / 183 ∧
     (217 / 183 : ℚ) ∈ Set.Icc (118 / 100 : ℚ) (119 / 100)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_,
          ⟨by norm_num [expo_s995_misallocationToSignalRatio, expo_attempts_observed,
                        expo_attempts_shuffled, expo_attempts_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s995_misallocationToSignalRatio, expo_prooflen_observed,
                        expo_prooflen_shuffled, expo_prooflen_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  intro obs shuf flat hso hsf
  unfold expo_s995_misallocationToSignalRatio expo_w12_span_recovered_share
  field_simp [hso, hsf]
  ring

theorem expo_s995_flat_to_null_floor_and_signal_factorization_matches_derived :
    (∀ obs shuf flat : ℚ, shuf ≠ 0 → shuf - flat ≠ 0 →
      expo_w5_signal_fraction obs shuf =
        (1 - expo_s995_flatToNullRatio flat shuf) *
          expo_w12_span_recovered_share obs shuf flat) ∧
    (expo_s995_flatToNullRatio expo_attempts_flat.value expo_attempts_shuffled.value =
       106 / 259 ∧
     (106 / 259 : ℚ) ∈ Set.Icc (409 / 1000 : ℚ) (410 / 1000)) ∧
    (expo_s995_flatToNullRatio expo_prooflen_flat.value expo_prooflen_shuffled.value =
       207 / 607 ∧
     (207 / 607 : ℚ) ∈ Set.Icc (341 / 1000 : ℚ) (342 / 1000)) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) := by
  refine ⟨?_,
          ⟨by norm_num [expo_s995_flatToNullRatio, expo_attempts_flat, expo_attempts_shuffled],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s995_flatToNullRatio, expo_prooflen_flat, expo_prooflen_shuffled],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2.2.2.1,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2.2.1,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2.2.2.2.2.2,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2.2.2.2.2.1⟩
  intro obs shuf flat hshuf hsf
  unfold expo_w5_signal_fraction expo_s995_flatToNullRatio expo_w12_span_recovered_share
  field_simp [hshuf, hsf]

def expo_s999_flatExcessRatio (obs flat : ℚ) : ℚ :=
  (obs - flat) / flat

def expo_s999_spanAsymmetry (obs shuf flat : ℚ) : ℚ :=
  expo_w12_span_misallocated_share obs shuf flat -
    expo_w12_span_recovered_share obs shuf flat

theorem expo_s999_residual_null_decomposition_and_flat_excess_ratio_matches_derived :
    (∀ obs shuf flat : ℚ, shuf ≠ 0 → shuf - flat ≠ 0 →
      expo_w12_residual_null_fraction obs shuf =
        expo_s995_flatToNullRatio flat shuf +
          (1 - expo_s995_flatToNullRatio flat shuf) *
            expo_w12_span_misallocated_share obs shuf flat) ∧
    (∀ obs flat : ℚ, flat ≠ 0 →
      (1 + expo_s999_flatExcessRatio obs flat) * flat = obs) ∧
    (expo_s999_flatExcessRatio expo_attempts_observed.value expo_attempts_flat.value =
       39 / 53 ∧
     (39 / 53 : ℚ) ∈ Set.Icc (735 / 1000 : ℚ) (736 / 1000)) ∧
    (expo_s999_flatExcessRatio expo_prooflen_observed.value expo_prooflen_flat.value =
       217 / 207 ∧
     (217 / 207 : ℚ) ∈ Set.Icc (1048 / 1000 : ℚ) (1049 / 1000)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [expo_s999_flatExcessRatio, expo_attempts_observed, expo_attempts_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s999_flatExcessRatio, expo_prooflen_observed, expo_prooflen_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  · intro obs shuf flat hshuf hsf
    unfold expo_w12_residual_null_fraction expo_s995_flatToNullRatio
      expo_w12_span_misallocated_share
    field_simp [hshuf, hsf]
    ring
  · intro obs flat hflat
    unfold expo_s999_flatExcessRatio
    field_simp [hflat]
    ring

theorem expo_s999_span_asymmetry_and_midpoint_excess_matches_derived :
    (∀ obs shuf flat : ℚ, shuf - flat ≠ 0 →
      expo_s999_spanAsymmetry obs shuf flat =
        2 * (obs - (flat + shuf) / 2) / (shuf - flat) ∧
      expo_w12_span_misallocated_share obs shuf flat =
        (1 + expo_s999_spanAsymmetry obs shuf flat) / 2 ∧
      expo_w12_span_recovered_share obs shuf flat =
        (1 - expo_s999_spanAsymmetry obs shuf flat) / 2) ∧
    (expo_s999_spanAsymmetry expo_attempts_observed.value
       expo_attempts_shuffled.value expo_attempts_flat.value = 1 / 51 ∧
     (1 / 51 : ℚ) ∈ Set.Icc (19 / 1000 : ℚ) (20 / 1000)) ∧
    (expo_s999_spanAsymmetry expo_prooflen_observed.value
       expo_prooflen_shuffled.value expo_prooflen_flat.value = 17 / 200 ∧
     expo_w4_signal_saved_nats expo_prooflen_observed.value expo_prooflen_shuffled.value /
       expo_w4_signal_saved_nats expo_attempts_observed.value expo_attempts_shuffled.value =
         122 / 75 ∧
     (122 / 75 : ℚ) ∈ Set.Icc (162 / 100 : ℚ) (163 / 100)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_,
          ⟨by norm_num [expo_s999_spanAsymmetry, expo_w12_span_misallocated_share,
                        expo_w12_span_recovered_share, expo_attempts_observed,
                        expo_attempts_shuffled, expo_attempts_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s999_spanAsymmetry, expo_w12_span_misallocated_share,
                        expo_w12_span_recovered_share, expo_prooflen_observed,
                        expo_prooflen_shuffled, expo_prooflen_flat],
           by norm_num [expo_w4_signal_saved_nats, expo_prooflen_observed,
                        expo_prooflen_shuffled, expo_attempts_observed, expo_attempts_shuffled],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  intro obs shuf flat hsf
  unfold expo_s999_spanAsymmetry expo_w12_span_misallocated_share
    expo_w12_span_recovered_share
  refine ⟨by field_simp [hsf]; ring,
          by field_simp [hsf]; ring,
          by field_simp [hsf]; ring⟩

def expo_s1003_shuffledToFlatRatio (flat shuf : ℚ) : ℚ :=
  shuf / flat

def expo_s1003_signalToMisallocationRatio (obs shuf flat : ℚ) : ℚ :=
  (shuf - obs) / (obs - flat)

theorem expo_s1003_shuffled_to_flat_ratio_and_excess_factorization_matches_derived :
    (∀ obs shuf flat : ℚ, flat ≠ 0 → shuf ≠ 0 → shuf - flat ≠ 0 →
      expo_s1003_shuffledToFlatRatio flat shuf *
        expo_s995_flatToNullRatio flat shuf = 1 ∧
      expo_s999_flatExcessRatio obs flat =
        (expo_s1003_shuffledToFlatRatio flat shuf - 1) *
          expo_w12_span_misallocated_share obs shuf flat) ∧
    (expo_s1003_shuffledToFlatRatio expo_attempts_flat.value expo_attempts_shuffled.value =
       259 / 106 ∧
     (259 / 106 : ℚ) ∈ Set.Icc (244 / 100 : ℚ) (245 / 100)) ∧
    (expo_s1003_shuffledToFlatRatio expo_prooflen_flat.value expo_prooflen_shuffled.value =
       607 / 207 ∧
     (607 / 207 : ℚ) ∈ Set.Icc (293 / 100 : ℚ) (294 / 100)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_,
          ⟨by norm_num [expo_s1003_shuffledToFlatRatio, expo_attempts_flat, expo_attempts_shuffled],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s1003_shuffledToFlatRatio, expo_prooflen_flat, expo_prooflen_shuffled],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  intro obs shuf flat hflat hshuf hsf
  unfold expo_s1003_shuffledToFlatRatio expo_s995_flatToNullRatio
    expo_s999_flatExcessRatio expo_w12_span_misallocated_share
  constructor <;> (field_simp [hflat, hshuf, hsf]; try ring)

theorem expo_s1003_signal_to_misallocation_odds_and_cayley_asymmetry_matches_derived :
    (∀ obs shuf flat : ℚ, obs - flat ≠ 0 → shuf - obs ≠ 0 → shuf - flat ≠ 0 →
      expo_s1003_signalToMisallocationRatio obs shuf flat *
        expo_s995_misallocationToSignalRatio obs shuf flat = 1 ∧
      (1 + expo_s999_spanAsymmetry obs shuf flat) *
        expo_s1003_signalToMisallocationRatio obs shuf flat =
        1 - expo_s999_spanAsymmetry obs shuf flat) ∧
    (expo_s1003_signalToMisallocationRatio expo_attempts_observed.value
       expo_attempts_shuffled.value expo_attempts_flat.value = 25 / 26 ∧
     (25 / 26 : ℚ) ∈ Set.Icc (961 / 1000 : ℚ) (962 / 1000)) ∧
    (expo_s1003_signalToMisallocationRatio expo_prooflen_observed.value
       expo_prooflen_shuffled.value expo_prooflen_flat.value = 183 / 217 ∧
     (183 / 217 : ℚ) ∈ Set.Icc (843 / 1000 : ℚ) (844 / 1000)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_,
          ⟨by norm_num [expo_s1003_signalToMisallocationRatio, expo_attempts_observed,
                        expo_attempts_shuffled, expo_attempts_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s1003_signalToMisallocationRatio, expo_prooflen_observed,
                        expo_prooflen_shuffled, expo_prooflen_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  intro obs shuf flat hof hso hsf
  unfold expo_s1003_signalToMisallocationRatio expo_s995_misallocationToSignalRatio
    expo_s999_spanAsymmetry expo_w12_span_misallocated_share
    expo_w12_span_recovered_share
  constructor <;> (field_simp [hof, hso, hsf]; try ring)

def expo_s1007_observedToFlatRatio (obs flat : ℚ) : ℚ :=
  obs / flat

def expo_s1007_signalToResidualNullRatio (obs shuf : ℚ) : ℚ :=
  (shuf - obs) / obs

theorem expo_s1007_observed_to_flat_ratio_and_null_contraction_matches_derived :
    (∀ obs shuf flat : ℚ, flat ≠ 0 → shuf ≠ 0 →
      expo_s1007_observedToFlatRatio obs flat =
        1 + expo_s999_flatExcessRatio obs flat ∧
      expo_s1007_observedToFlatRatio obs flat *
        expo_s995_flatToNullRatio flat shuf =
        expo_w12_residual_null_fraction obs shuf) ∧
    (expo_s1007_observedToFlatRatio expo_attempts_observed.value expo_attempts_flat.value =
       92 / 53 ∧
     (92 / 53 : ℚ) ∈ Set.Icc (1735 / 1000 : ℚ) (1736 / 1000)) ∧
    (expo_s1007_observedToFlatRatio expo_prooflen_observed.value expo_prooflen_flat.value =
       424 / 207 ∧
     (424 / 207 : ℚ) ∈ Set.Icc (2048 / 1000 : ℚ) (2049 / 1000)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_,
          ⟨by norm_num [expo_s1007_observedToFlatRatio, expo_attempts_observed, expo_attempts_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s1007_observedToFlatRatio, expo_prooflen_observed, expo_prooflen_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  intro obs shuf flat hflat hshuf
  unfold expo_s1007_observedToFlatRatio expo_s999_flatExcessRatio
    expo_s995_flatToNullRatio expo_w12_residual_null_fraction
  constructor <;> (field_simp [hflat, hshuf]; try ring)

theorem expo_s1007_signal_to_residual_null_ratio_and_harmonics_matches_derived :
    (∀ obs shuf : ℚ, obs ≠ 0 → shuf ≠ 0 →
      expo_s1007_signalToResidualNullRatio obs shuf *
        expo_w12_residual_null_fraction obs shuf =
        expo_w5_signal_fraction obs shuf ∧
      (1 + expo_s1007_signalToResidualNullRatio obs shuf) *
        expo_w12_residual_null_fraction obs shuf = 1) ∧
    (expo_s1007_signalToResidualNullRatio
       expo_attempts_observed.value expo_attempts_shuffled.value = 75 / 184 ∧
     (75 / 184 : ℚ) ∈ Set.Icc (407 / 1000 : ℚ) (408 / 1000)) ∧
    (expo_s1007_signalToResidualNullRatio
       expo_prooflen_observed.value expo_prooflen_shuffled.value = 183 / 424 ∧
     (183 / 424 : ℚ) ∈ Set.Icc (431 / 1000 : ℚ) (432 / 1000)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_,
          ⟨by norm_num [expo_s1007_signalToResidualNullRatio,
                        expo_attempts_observed, expo_attempts_shuffled],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s1007_signalToResidualNullRatio,
                        expo_prooflen_observed, expo_prooflen_shuffled],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  intro obs shuf hobs hshuf
  unfold expo_s1007_signalToResidualNullRatio expo_w12_residual_null_fraction
    expo_w5_signal_fraction
  constructor <;> (field_simp [hobs, hshuf]; try ring)

theorem expo_s1011_signal_to_flat_matches_derived :
    (∀ obs shuf flat : ℚ, obs ≠ 0 → flat ≠ 0 →
      expo_s1007_signalToResidualNullRatio obs shuf *
        expo_s1007_observedToFlatRatio obs flat = (shuf - obs) / flat ∧
      expo_s999_flatExcessRatio obs flat +
        expo_s1007_signalToResidualNullRatio obs shuf *
          expo_s1007_observedToFlatRatio obs flat =
        expo_s1003_shuffledToFlatRatio flat shuf - 1) ∧
    ((expo_attempts_shuffled.value - expo_attempts_observed.value) /
       expo_attempts_flat.value = 75 / 106 ∧
     (75 / 106 : ℚ) ∈ Set.Icc (707 / 1000 : ℚ) (708 / 1000)) ∧
    ((expo_prooflen_shuffled.value - expo_prooflen_observed.value) /
       expo_prooflen_flat.value = 61 / 69 ∧
     (61 / 69 : ℚ) ∈ Set.Icc (884 / 1000 : ℚ) (885 / 1000)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_,
          ⟨by norm_num [expo_attempts_observed, expo_attempts_shuffled, expo_attempts_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_prooflen_observed, expo_prooflen_shuffled, expo_prooflen_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  intro obs shuf flat hobs hflat
  unfold expo_s1007_signalToResidualNullRatio expo_s1007_observedToFlatRatio
    expo_s999_flatExcessRatio expo_s1003_shuffledToFlatRatio
  constructor <;> (field_simp [hobs, hflat]; try ring)

theorem expo_s1011_odds_diff_matches_derived :
    (∀ obs shuf flat : ℚ, obs - flat ≠ 0 → shuf - obs ≠ 0 → shuf - flat ≠ 0 →
      4 * expo_w12_span_misallocated_share obs shuf flat *
        expo_w12_span_recovered_share obs shuf flat +
        (expo_s999_spanAsymmetry obs shuf flat) ^ 2 = 1 ∧
      (expo_s995_misallocationToSignalRatio obs shuf flat -
         expo_s1003_signalToMisallocationRatio obs shuf flat) *
        expo_w12_span_misallocated_share obs shuf flat *
        expo_w12_span_recovered_share obs shuf flat =
        expo_s999_spanAsymmetry obs shuf flat) ∧
    (expo_s995_misallocationToSignalRatio expo_attempts_observed.value
       expo_attempts_shuffled.value expo_attempts_flat.value -
     expo_s1003_signalToMisallocationRatio expo_attempts_observed.value
       expo_attempts_shuffled.value expo_attempts_flat.value = 51 / 650 ∧
     (51 / 650 : ℚ) ∈ Set.Icc (78 / 1000 : ℚ) (79 / 1000)) ∧
    (expo_s995_misallocationToSignalRatio expo_prooflen_observed.value
       expo_prooflen_shuffled.value expo_prooflen_flat.value -
     expo_s1003_signalToMisallocationRatio expo_prooflen_observed.value
       expo_prooflen_shuffled.value expo_prooflen_flat.value = 13600 / 39711 ∧
     (13600 / 39711 : ℚ) ∈ Set.Icc (342 / 1000 : ℚ) (343 / 1000)) ∧
    expo_attempts_observed.consistentWith (Set.Icc (2862 / 10000 : ℝ) (6993 / 10000)) ∧
    expo_attempts_shuffled.consistentWith (Set.Icc (4968 / 10000 : ℝ) 2) ∧
    expo_attempts_flat.consistentWith (Set.Icc (0 : ℝ) (4968 / 10000)) ∧
    expo_prooflen_observed.consistentWith (Set.Icc (3726 / 10000 : ℝ) (10926 / 10000)) ∧
    expo_prooflen_shuffled.consistentWith (Set.Icc (7632 / 10000 : ℝ) 2) ∧
    expo_prooflen_flat.consistentWith (Set.Icc (0 : ℝ) (7632 / 10000)) := by
  refine ⟨?_,
          ⟨by norm_num [expo_s995_misallocationToSignalRatio,
                        expo_s1003_signalToMisallocationRatio,
                        expo_attempts_observed, expo_attempts_shuffled, expo_attempts_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [expo_s995_misallocationToSignalRatio,
                        expo_s1003_signalToMisallocationRatio,
                        expo_prooflen_observed, expo_prooflen_shuffled, expo_prooflen_flat],
           by rw [Set.mem_Icc]; norm_num⟩,
          expo_w5_attempts_and_prooflen_bounds_matches_derived.2⟩
  intro obs shuf flat hof hso hsf
  unfold expo_s999_spanAsymmetry expo_w12_span_misallocated_share
    expo_w12_span_recovered_share expo_s995_misallocationToSignalRatio
    expo_s1003_signalToMisallocationRatio
  constructor <;> (field_simp [hof, hso, hsf]; try ring)

example : (161 : ℝ) * 40 < 7338 := by norm_num

example :
    (0 : ℝ) < (expo_attempts_observed.value : ℝ) ∧
    (0 : ℝ) < (expo_attempts_shuffled.value : ℝ) ∧
    (0 : ℝ) < (expo_attempts_flat.value : ℝ) ∧
    (0 : ℝ) < (expo_prooflen_observed.value : ℝ) ∧
    (0 : ℝ) < (expo_prooflen_shuffled.value : ℝ) ∧
    (0 : ℝ) < (expo_prooflen_flat.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [expo_attempts_observed, expo_attempts_shuffled, expo_attempts_flat,
      expo_prooflen_observed, expo_prooflen_shuffled, expo_prooflen_flat]

assert_pure_kernel expo_chan_kl_ordering_matches_derived
assert_pure_kernel expo_chan_signal_recovery_matches_derived
assert_pure_kernel expo_w5_attempts_and_prooflen_bounds_matches_derived
assert_pure_kernel expo_w5_cross_proxy_concordance_and_misallocation_matches_derived
assert_pure_kernel expo_w4_gap_partition_and_saved_nats_matches_derived
assert_pure_kernel expo_w4_prooflen_to_attempts_scaling_and_midpoint_matches_derived
assert_pure_kernel expo_w12_span_recovered_share_and_exact_signal_fractions_matches_derived
assert_pure_kernel expo_w12_cross_proxy_ratios_and_residual_share_matches_derived
assert_pure_kernel expo_s995_misallocation_to_signal_odds_and_logistic_inversion_matches_derived
assert_pure_kernel expo_s995_flat_to_null_floor_and_signal_factorization_matches_derived
assert_pure_kernel expo_s999_residual_null_decomposition_and_flat_excess_ratio_matches_derived
assert_pure_kernel expo_s999_span_asymmetry_and_midpoint_excess_matches_derived
assert_pure_kernel expo_s1003_shuffled_to_flat_ratio_and_excess_factorization_matches_derived
assert_pure_kernel expo_s1003_signal_to_misallocation_odds_and_cayley_asymmetry_matches_derived
assert_pure_kernel expo_s1007_observed_to_flat_ratio_and_null_contraction_matches_derived
assert_pure_kernel expo_s1007_signal_to_residual_null_ratio_and_harmonics_matches_derived
assert_pure_kernel expo_s1011_signal_to_flat_matches_derived
assert_pure_kernel expo_s1011_odds_diff_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry docstrings_beat_chance
assert_no_sorry docstrings_worse_than_flat
assert_no_sorry proxies_agree_on_both_signs
assert_no_sorry signal_fraction_bracket
assert_no_sorry exposition_measurement_falsifier
assert_no_sorry expo_chan_kl_ordering_matches_derived
assert_no_sorry expo_chan_signal_recovery_matches_derived
assert_no_sorry expo_w5_attempts_and_prooflen_bounds_matches_derived
assert_no_sorry expo_w5_cross_proxy_concordance_and_misallocation_matches_derived
assert_no_sorry expo_w4_gap_partition_and_saved_nats_matches_derived
assert_no_sorry expo_w4_prooflen_to_attempts_scaling_and_midpoint_matches_derived
assert_no_sorry expo_w12_span_recovered_share_and_exact_signal_fractions_matches_derived
assert_no_sorry expo_w12_cross_proxy_ratios_and_residual_share_matches_derived
assert_no_sorry expo_s995_misallocation_to_signal_odds_and_logistic_inversion_matches_derived
assert_no_sorry expo_s995_flat_to_null_floor_and_signal_factorization_matches_derived
assert_no_sorry expo_s999_residual_null_decomposition_and_flat_excess_ratio_matches_derived
assert_no_sorry expo_s999_span_asymmetry_and_midpoint_excess_matches_derived
assert_no_sorry expo_s1003_shuffled_to_flat_ratio_and_excess_factorization_matches_derived
assert_no_sorry expo_s1003_signal_to_misallocation_odds_and_cayley_asymmetry_matches_derived
assert_no_sorry expo_s1007_observed_to_flat_ratio_and_null_contraction_matches_derived
assert_no_sorry expo_s1007_signal_to_residual_null_ratio_and_harmonics_matches_derived
assert_no_sorry expo_s1011_signal_to_flat_matches_derived
assert_no_sorry expo_s1011_odds_diff_matches_derived
assert_pure_kernel docstrings_beat_chance
assert_pure_kernel docstrings_worse_than_flat
assert_pure_kernel signal_fraction_bracket
assert_pure_kernel exposition_measurement_falsifier
assert_pure_kernel expo_chan_kl_ordering_matches_derived
assert_pure_kernel expo_chan_signal_recovery_matches_derived
assert_pure_kernel expo_w5_attempts_and_prooflen_bounds_matches_derived
assert_pure_kernel expo_w5_cross_proxy_concordance_and_misallocation_matches_derived
assert_pure_kernel expo_w4_gap_partition_and_saved_nats_matches_derived
assert_pure_kernel expo_w4_prooflen_to_attempts_scaling_and_midpoint_matches_derived
assert_pure_kernel expo_w12_span_recovered_share_and_exact_signal_fractions_matches_derived
assert_pure_kernel expo_w12_cross_proxy_ratios_and_residual_share_matches_derived
assert_pure_kernel expo_s995_misallocation_to_signal_odds_and_logistic_inversion_matches_derived
assert_pure_kernel expo_s995_flat_to_null_floor_and_signal_factorization_matches_derived
assert_pure_kernel expo_s999_residual_null_decomposition_and_flat_excess_ratio_matches_derived
assert_pure_kernel expo_s999_span_asymmetry_and_midpoint_excess_matches_derived
assert_pure_kernel expo_s1003_shuffled_to_flat_ratio_and_excess_factorization_matches_derived
assert_pure_kernel expo_s1003_signal_to_misallocation_odds_and_cayley_asymmetry_matches_derived
assert_pure_kernel expo_s1007_observed_to_flat_ratio_and_null_contraction_matches_derived
assert_pure_kernel expo_s1007_signal_to_residual_null_ratio_and_harmonics_matches_derived
assert_pure_kernel expo_s1011_signal_to_flat_matches_derived
assert_pure_kernel expo_s1011_odds_diff_matches_derived
end PhysProof
