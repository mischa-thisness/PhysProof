import PhysProof.Validation.QuantumInfo.SuperDenseCodingTest
import PhysProof.Util.AssertPureKernel

/-! Superdense coding — measured capacity and derived logarithms — The Williams 2017 fitted channel capacity 1.665 ± 0.018 bits per transmitted qubit lies strictly between log2(3). -/

set_option linter.style.longLine false

namespace PhysProof

def williams2017_sdc_capacity : Measurement where
  experimentName := "Williams 2017 fitted superdense-coding capacity"
  source := "Williams et al., Phys. Rev. Lett. 118, 050501 (2017)"
  doi := "10.1103/PhysRevLett.118.050501"
  year := 2017
  value := 1665 / 1000
  uncertainty := 18 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive Williams2017CapacityTest : Type

noncomputable instance : TestablePrediction Williams2017CapacityTest where
  theoreticalBound := Set.Ioc (Real.logb 2 3) (Real.logb 2 4)
  measurement := williams2017_sdc_capacity

theorem williams2017CapacityTest_consistent :
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) := by
  change williams2017_sdc_capacity.interval ⊆ Set.Ioc (Real.logb 2 3) (Real.logb 2 4)
  intro v hv
  norm_num [Measurement.interval, williams2017_sdc_capacity] at hv
  rw [Set.mem_Ioc, log2_four_eq_two]
  have h := sdc_log2_three_bracket.2
  constructor <;> linarith [hv.1, hv.2]

theorem williams2017_excludes_three_state_rates :
    ∀ r : ℝ, r ≤ Real.logb 2 3 → r ∉ williams2017_sdc_capacity.interval := by
  intro r hr hmem
  exact (not_lt_of_ge hr) (williams2017CapacityTest_consistent hmem).1

theorem williams2017_refutes_three_state_band :
    ¬ williams2017_sdc_capacity.consistentWith (Set.Iic (Real.logb 2 3)) := by
  intro h
  have hh := h williams2017_sdc_capacity.value_mem_interval
  have hlog := sdc_log2_three_bracket.2
  norm_num [williams2017_sdc_capacity, Set.mem_Iic] at hh
  linarith

def SuperdenseCapacityCertificate : Prop :=
  (1584 / 1000 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < 1586 / 1000 ∧
  Real.logb 2 4 = 2 ∧
  williams2017_sdc_capacity.consistentWith (Set.Ioc (Real.logb 2 3) (Real.logb 2 4)) ∧
  barreiro_2008_sdc_capacity.consistentWith (Set.Ioc (Real.logb 2 3) (Real.logb 2 4)) ∧
  ∀ r : ℝ, r ≤ Real.logb 2 3 → r ∉ williams2017_sdc_capacity.interval

theorem superdense_capacity_certificate : SuperdenseCapacityCertificate :=
  ⟨sdc_log2_three_bracket.1, sdc_log2_three_bracket.2, log2_four_eq_two,
    williams2017CapacityTest_consistent, barreiro2008_window_matches_derived,
    williams2017_excludes_three_state_rates⟩

theorem williams2017_two_bit_ceiling_matches_derived :
    Real.logb 2 4 = 2 ∧ (2 : ℝ) ∈ Set.Icc (3 / 2 : ℝ) 2 ∧
    (2 : ℝ) ∈ TestablePrediction.theoreticalBound (alpha := Williams2017CapacityTest) := by
  refine ⟨log2_four_eq_two, ⟨by norm_num, le_refl 2⟩, ?_⟩
  change (2 : ℝ) ∈ Set.Ioc (Real.logb 2 3) (Real.logb 2 4)
  rw [Set.mem_Ioc, log2_four_eq_two]
  exact ⟨by linarith [sdc_log2_three_bracket.2], le_refl 2⟩

theorem williams2017_three_state_exclusion_matches_derived :
    Real.logb 2 3 < 83 / 50 ∧
    ∀ x ∈ williams2017_sdc_capacity.interval, Real.logb 2 3 < x := by
  refine ⟨by linarith [sdc_log2_three_bracket.2], ?_⟩
  intro x hx
  exact (williams2017CapacityTest_consistent hx).1

theorem sdc_w6_dual_experiment_capacity_hierarchy_matches_derived :
    (∀ x ∈ sdc_linear_optics_classical_bound.interval,
      ∀ y ∈ barreiro_2008_sdc_capacity.interval,
        ∀ z ∈ williams2017_sdc_capacity.interval,
          x < y ∧ y < z ∧ z < Real.logb 2 4) ∧
    barreiro_2008_sdc_capacity.disjointFrom williams2017_sdc_capacity ∧
    SuperdenseCapacityCertificate := by
  refine ⟨?_, ?_, superdense_capacity_certificate⟩
  · intro x hx y hy z hz
    norm_num [TheoryValue.interval, sdc_linear_optics_classical_bound] at hx
    norm_num [Measurement.interval, barreiro_2008_sdc_capacity] at hy
    norm_num [Measurement.interval, williams2017_sdc_capacity] at hz
    rw [log2_four_eq_two]
    exact ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hz.1], by linarith [hz.2]⟩
  · apply Measurement.disjointFrom_of_upper_lt_lower
    simp [barreiro_2008_sdc_capacity, williams2017_sdc_capacity]
    norm_num

theorem sdc_w6_operational_bell_ceiling_above_williams_matches_derived :
    Real.logb 2 (Quantum.SuperdenseCoding.bellCode.messages : ℝ) =
      (sdc_quantum_theoretical_maximum.value : ℝ) ∧
    (∀ v ∈ williams2017_sdc_capacity.interval,
      Real.logb 2 3 < v ∧
      v < Real.logb 2 (Quantum.SuperdenseCoding.bellCode.messages : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) := by
  have hbell := sdc_quantum_max_operational_matches_derived.1.symm
  refine ⟨hbell, ?_, williams2017CapacityTest_consistent⟩
  intro v hv
  have hlo := (williams2017CapacityTest_consistent hv).1
  norm_num [Measurement.interval, williams2017_sdc_capacity] at hv
  rw [hbell, sdc_quantum_theoretical_maximum_value]
  exact ⟨hlo, by linarith [hv.2]⟩

theorem sdc_cap_s989_williams_barreiro_gain_and_log3_margins_matches_derived :
    (williams2017_sdc_capacity.value : ℝ) - barreiro_2008_sdc_capacity.value = 7 / 200 ∧
    (∀ b ∈ barreiro_2008_sdc_capacity.interval,
      ∀ w ∈ williams2017_sdc_capacity.interval,
        11 / 1000 ≤ w - b) ∧
    (∀ w ∈ williams2017_sdc_capacity.interval,
      61 / 1000 < w - Real.logb 2 3 ∧
      317 / 1000 ≤ Real.logb 2 4 - w) ∧
    ¬ williams2017_sdc_capacity.consistentWith (Set.Iic (Real.logb 2 3)) := by
  refine ⟨by norm_num [williams2017_sdc_capacity, barreiro_2008_sdc_capacity], ?_, ?_,
    williams2017_refutes_three_state_band⟩
  · intro b hb w hw
    norm_num [Measurement.interval, barreiro_2008_sdc_capacity] at hb
    norm_num [Measurement.interval, williams2017_sdc_capacity] at hw
    linarith [hb.2, hw.1]
  · intro w hw
    norm_num [Measurement.interval, williams2017_sdc_capacity] at hw
    rw [log2_four_eq_two]
    exact ⟨by linarith [hw.1, sdc_log2_three_bracket.2], by linarith [hw.2]⟩

theorem sdc_cap_s989_arbitrary_code_bound_and_bell_orthogonality_matches_derived :
    (∀ (B : Type) [Fintype B] [DecidableEq B] (C : Quantum.SuperdenseCoding.Code B),
      0 < C.messages →
      (∀ a, (C.decoding a * C.encoding a).trace.re = 1) →
      Real.logb 2 (C.messages : ℝ) ≤ (sdc_quantum_theoretical_maximum.value : ℝ)) ∧
    (∀ m : ℕ, 0 < m → m ≤ 3 →
      Real.logb 2 (m : ℝ) ∉ williams2017_sdc_capacity.interval ∧
      ∀ w ∈ williams2017_sdc_capacity.interval, Real.logb 2 (m : ℝ) < w) ∧
    (sdc_quantum_theoretical_maximum.value : ℝ) = Real.logb 2 4 ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) := by
  refine ⟨fun _ _ _ C hpos hperf ↦ sdc_perfect_code_bits_le_derived C hpos hperf,
    ?_, sdc_quantum_max_matches_derived.1, williams2017CapacityTest_consistent⟩
  intro m hpos hm3
  have hlog : Real.logb 2 (m : ℝ) ≤ Real.logb 2 3 :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hpos : (0 : ℝ) < m) (by exact_mod_cast hm3 : (m : ℝ) ≤ 3)
  exact ⟨williams2017_excludes_three_state_rates _ hlog,
    fun w hw ↦ lt_of_le_of_lt hlog (williams2017CapacityTest_consistent hw).1⟩

theorem sdc_cap_w15_williams_fraction_of_quantum_max_and_convergent_gap_matches_derived :
    (williams2017_sdc_capacity.value : ℝ) / (sdc_quantum_theoretical_maximum.value : ℝ) =
      333 / 400 ∧
    (∀ w ∈ williams2017_sdc_capacity.interval,
      w / Real.logb 2 4 ∈ Set.Icc (1647 / 2000 : ℝ) (1683 / 2000) ∧
      2527 / 41000 < w - Real.logb 2 3 ∧
      w - Real.logb 2 3 < 109 / 1000) ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) := by
  have hconv := sdc_w15_convergent_log3_sandwich_and_barreiro_ratio_matches_derived
  refine ⟨by norm_num [williams2017_sdc_capacity, sdc_quantum_theoretical_maximum],
    ?_, williams2017CapacityTest_consistent⟩
  intro w hw
  rw [Measurement.interval, Set.mem_Icc] at hw
  simp only [williams2017_sdc_capacity] at hw
  push_cast at hw
  rw [log2_four_eq_two, Set.mem_Icc]
  refine ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩,
    by linarith [hw.1, hconv.2.1],
    by linarith [hw.2, hconv.1]⟩

theorem sdc_cap_w15_midpoint_and_width_ratio_between_experiments_matches_derived :
    (2 * (williams2017_sdc_capacity.uncertainty : ℝ)) =
      3 * (2 * (barreiro_2008_sdc_capacity.uncertainty : ℝ)) ∧
    ((barreiro_2008_sdc_capacity.value : ℝ) + (williams2017_sdc_capacity.value : ℝ)) / 2 =
      659 / 400 ∧
    (659 / 400 : ℝ) ∈ williams2017_sdc_capacity.interval ∧
    (∀ b ∈ barreiro_2008_sdc_capacity.interval,
      ∀ w ∈ williams2017_sdc_capacity.interval,
        b < 3283 / 2000 ∧ (3283 / 2000 : ℝ) < w) ∧
    (3283 / 2000 : ℝ) ∈ TestablePrediction.theoreticalBound (alpha := Williams2017CapacityTest) ∧
    SuperdenseCapacityCertificate := by
  refine ⟨by norm_num [williams2017_sdc_capacity, barreiro_2008_sdc_capacity],
    by norm_num [williams2017_sdc_capacity, barreiro_2008_sdc_capacity],
    by norm_num [Measurement.interval, williams2017_sdc_capacity],
    ?_, ?_, superdense_capacity_certificate⟩
  · intro b hb w hw
    rw [Measurement.interval, Set.mem_Icc] at hb hw
    simp only [barreiro_2008_sdc_capacity] at hb
    simp only [williams2017_sdc_capacity] at hw
    push_cast at hb hw
    exact ⟨by linarith [hb.2], by linarith [hw.1]⟩
  · change (3283 / 2000 : ℝ) ∈ Set.Ioc (Real.logb 2 3) (Real.logb 2 4)
    rw [Set.mem_Ioc, log2_four_eq_two]
    exact ⟨by linarith [sdc_log2_three_bracket.2], by norm_num⟩

theorem sdc_cap_w19_williams_linear_optics_interpolation_and_headroom_matches_derived :
    ((williams2017_sdc_capacity.value : ℝ) - (sdc_linear_optics_classical_bound.value : ℝ)) /
      ((sdc_quantum_theoretical_maximum.value : ℝ) -
        (sdc_linear_optics_classical_bound.value : ℝ)) = 16 / 83 ∧
    ((sdc_quantum_theoretical_maximum.value : ℝ) - (williams2017_sdc_capacity.value : ℝ)) /
      ((sdc_quantum_theoretical_maximum.value : ℝ) -
        (sdc_linear_optics_classical_bound.value : ℝ)) = 67 / 83 ∧
    ((williams2017_sdc_capacity.value : ℝ) - (sdc_linear_optics_classical_bound.value : ℝ)) /
      ((barreiro_2008_sdc_capacity.value : ℝ) -
        (sdc_linear_optics_classical_bound.value : ℝ)) = 16 / 9 ∧
    williams2017_sdc_capacity.consistentWith (Set.Icc (1647 / 1000 : ℝ) (1683 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) := by
  refine ⟨by norm_num [williams2017_sdc_capacity, sdc_linear_optics_classical_bound,
      sdc_quantum_theoretical_maximum],
    by norm_num [williams2017_sdc_capacity, sdc_linear_optics_classical_bound,
      sdc_quantum_theoretical_maximum],
    by norm_num [williams2017_sdc_capacity, barreiro_2008_sdc_capacity,
      sdc_linear_optics_classical_bound],
    ?_, williams2017CapacityTest_consistent⟩
  rw [Measurement.consistentWith_Icc_iff]
  norm_num [williams2017_sdc_capacity]

theorem sdc_cap_w19_dual_experiment_average_and_quantum_deficit_matches_derived :
    (∀ b ∈ barreiro_2008_sdc_capacity.interval,
      ∀ w ∈ williams2017_sdc_capacity.interval,
        (b + w) / 2 ∈ Set.Icc (3271 / 2000 : ℝ) (3319 / 2000) ∧
        (b + w) / 2 ∈ TestablePrediction.theoreticalBound (alpha := Williams2017CapacityTest) ∧
        (Real.logb 2 4 - b) + (Real.logb 2 4 - w) ∈
          Set.Icc (681 / 1000 : ℝ) (729 / 1000)) ∧
    SuperdenseCapacityCertificate := by
  refine ⟨?_, superdense_capacity_certificate⟩
  intro b hb w hw
  rw [Measurement.interval, Set.mem_Icc] at hb hw
  simp only [barreiro_2008_sdc_capacity] at hb
  simp only [williams2017_sdc_capacity] at hw
  push_cast at hb hw
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.mem_Icc]
    exact ⟨by linarith [hb.1, hw.1], by linarith [hb.2, hw.2]⟩
  · change (b + w) / 2 ∈ Set.Ioc (Real.logb 2 3) (Real.logb 2 4)
    rw [Set.mem_Ioc, log2_four_eq_two]
    exact ⟨by linarith [hb.1, hw.1, sdc_log2_three_bracket.2], by linarith [hb.2, hw.2]⟩
  · rw [log2_four_eq_two, Set.mem_Icc]
    exact ⟨by linarith [hb.2, hw.2], by linarith [hb.1, hw.1]⟩

theorem sdc_cap_w23_williams_barreiro_difference_band_and_quantum_headroom_matches_derived :
    (∀ b ∈ barreiro_2008_sdc_capacity.interval,
      ∀ w ∈ williams2017_sdc_capacity.interval,
        w - b ∈ Set.Icc (11 / 1000 : ℝ) (59 / 1000) ∧
        (sdc_quantum_theoretical_maximum.value : ℝ) - w ∈
          Set.Icc (317 / 1000 : ℝ) (353 / 1000) ∧
        w - (sdc_linear_optics_classical_bound.value : ℝ) ∈
          Set.Icc (62 / 1000 : ℝ) (98 / 1000)) ∧
    williams2017_sdc_capacity.consistentWith (Set.Icc (1647 / 1000 : ℝ) (1683 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) := by
  refine ⟨?_, ?_, williams2017CapacityTest_consistent⟩
  · intro b hb w hw
    rw [Measurement.interval, Set.mem_Icc] at hb hw
    simp only [barreiro_2008_sdc_capacity] at hb
    simp only [williams2017_sdc_capacity] at hw
    push_cast at hb hw
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.mem_Icc]
      exact ⟨by linarith [hb.2, hw.1], by linarith [hb.1, hw.2]⟩
    · simp only [sdc_quantum_theoretical_maximum]
      push_cast
      rw [Set.mem_Icc]
      exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
    · simp only [sdc_linear_optics_classical_bound]
      push_cast
      rw [Set.mem_Icc]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [williams2017_sdc_capacity]

theorem sdc_cap_w23_suboptimal_message_exclusion_and_convex_hull_in_bound_matches_derived :
    (∀ m : ℕ, 0 < m → m ≤ 3 →
      Real.logb 2 (m : ℝ) ∉ williams2017_sdc_capacity.interval ∧
      ∀ w ∈ williams2017_sdc_capacity.interval, Real.logb 2 (m : ℝ) < w) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ b ∈ barreiro_2008_sdc_capacity.interval,
        ∀ w ∈ williams2017_sdc_capacity.interval,
          (1 - t) * b + t * w ∈ Set.Icc (1624 / 1000 : ℝ) (1683 / 1000) ∧
          (1 - t) * b + t * w ∈
            TestablePrediction.theoreticalBound (alpha := Williams2017CapacityTest)) ∧
    SuperdenseCapacityCertificate := by
  refine ⟨?_, ?_, superdense_capacity_certificate⟩
  · intro m hpos hm3
    have hlog : Real.logb 2 (m : ℝ) ≤ Real.logb 2 3 :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast hpos : (0 : ℝ) < m) (by exact_mod_cast hm3 : (m : ℝ) ≤ 3)
    have hlt : ∀ w ∈ williams2017_sdc_capacity.interval, Real.logb 2 (m : ℝ) < w := by
      intro w hw
      rw [Measurement.interval, Set.mem_Icc] at hw
      simp only [williams2017_sdc_capacity] at hw
      push_cast at hw
      linarith [hlog, sdc_log2_three_bracket.2, hw.1]
    exact ⟨fun hmem => lt_irrefl _ (hlt _ hmem), hlt⟩
  · intro t ht b hb w hw
    rw [Set.mem_Icc] at ht
    rw [Measurement.interval, Set.mem_Icc] at hb hw
    simp only [barreiro_2008_sdc_capacity] at hb
    simp only [williams2017_sdc_capacity] at hw
    push_cast at hb hw
    have hb1 : (1624 / 1000 : ℝ) ≤ b := by linarith [hb.1]
    have hb2 : b ≤ (1636 / 1000 : ℝ) := by linarith [hb.2]
    have hw1 : (1647 / 1000 : ℝ) ≤ w := by linarith [hw.1]
    have hw2 : w ≤ (1683 / 1000 : ℝ) := by linarith [hw.2]
    have hlo1 : (1 - t) * (1624 / 1000 : ℝ) ≤ (1 - t) * b :=
      mul_le_mul_of_nonneg_left hb1 (by linarith [ht.2])
    have hlo2 : t * (1647 / 1000 : ℝ) ≤ t * w :=
      mul_le_mul_of_nonneg_left hw1 ht.1
    have hhi1 : (1 - t) * b ≤ (1 - t) * (1636 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hb2 (by linarith [ht.2])
    have hhi2 : t * w ≤ t * (1683 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hw2 ht.1
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    change (1 - t) * b + t * w ∈ Set.Ioc (Real.logb 2 3) (Real.logb 2 4)
    rw [Set.mem_Ioc, log2_four_eq_two]
    exact ⟨by linarith [sdc_log2_three_bracket.2], by linarith⟩

theorem sdc_cap_w27_williams_linear_optics_gap_band_and_log2_twelve_ceiling_matches_derived :
    Real.logb 2 12 - Real.logb 2 3 = (sdc_quantum_theoretical_maximum.value : ℝ) ∧
    (∀ l ∈ sdc_linear_optics_classical_bound.interval,
      ∀ w ∈ williams2017_sdc_capacity.interval,
        w - l ∈ Set.Icc (61 / 1000 : ℝ) (99 / 1000)) ∧
    williams2017_sdc_capacity.consistentWith (Set.Icc (1647 / 1000 : ℝ) (1683 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) := by
  have h12 : Real.logb 2 12 = (sdc_quantum_theoretical_maximum.value : ℝ) + Real.logb 2 3 :=
    sdc_w23_log2_six_decomposition_and_barreiro_quantum_headroom_band_matches_derived.2.1
  have h23 := sdc_cap_w23_williams_barreiro_difference_band_and_quantum_headroom_matches_derived
  refine ⟨by linarith [h12], ?_, h23.2.1, williams2017CapacityTest_consistent⟩
  intro l hl w hw
  rw [TheoryValue.interval, Set.mem_Icc] at hl
  rw [Measurement.interval, Set.mem_Icc] at hw
  simp only [sdc_linear_optics_classical_bound] at hl
  simp only [williams2017_sdc_capacity] at hw
  push_cast at hl hw
  rw [Set.mem_Icc]
  exact ⟨by linarith [hw.1, hl.2], by linarith [hw.2, hl.1]⟩

theorem sdc_cap_w27_three_benchmark_sum_band_and_williams_shortfall_ratio_matches_derived :
    ((sdc_quantum_theoretical_maximum.value : ℝ) - (williams2017_sdc_capacity.value : ℝ)) /
      (sdc_quantum_theoretical_maximum.value : ℝ) = 67 / 400 ∧
    (∀ l ∈ sdc_linear_optics_classical_bound.interval,
      ∀ b ∈ barreiro_2008_sdc_capacity.interval,
        ∀ w ∈ williams2017_sdc_capacity.interval,
          l + b + w ∈ Set.Icc (4855 / 1000 : ℝ) (4905 / 1000)) ∧
    SuperdenseCapacityCertificate := by
  refine ⟨?_, ?_, superdense_capacity_certificate⟩
  · simp only [sdc_quantum_theoretical_maximum, williams2017_sdc_capacity]
    push_cast
    norm_num
  · intro l hl b hb w hw
    rw [TheoryValue.interval, Set.mem_Icc] at hl
    rw [Measurement.interval, Set.mem_Icc] at hb hw
    simp only [sdc_linear_optics_classical_bound] at hl
    simp only [barreiro_2008_sdc_capacity] at hb
    simp only [williams2017_sdc_capacity] at hw
    push_cast at hl hb hw
    rw [Set.mem_Icc]
    exact ⟨by linarith [hl.1, hb.1, hw.1], by linarith [hl.2, hb.2, hw.2]⟩

theorem sdc_cap_w31_log2_sum_and_gap_matches_derived :
    Real.logb 2 6 + Real.logb 2 12 - 2 * Real.logb 2 3 = 3 ∧
    (∀ b ∈ barreiro_2008_sdc_capacity.interval,
      ∀ w ∈ williams2017_sdc_capacity.interval,
        2 * w - b ∈ Set.Icc (1658 / 1000 : ℝ) (1742 / 1000)) ∧
    williams2017_sdc_capacity.consistentWith (Set.Icc (1647 / 1000 : ℝ) (1683 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) := by
  have h23 := sdc_w23_log2_six_decomposition_and_barreiro_quantum_headroom_band_matches_derived
  have h27 := sdc_cap_w27_williams_linear_optics_gap_band_and_log2_twelve_ceiling_matches_derived
  refine ⟨?_, ?_, h27.2.2.1, williams2017CapacityTest_consistent⟩
  · rw [h23.1, h23.2.1, sdc_quantum_theoretical_maximum_value]
    ring
  · intro b hb w hw
    rw [Measurement.interval, Set.mem_Icc] at hb hw
    simp only [barreiro_2008_sdc_capacity] at hb
    simp only [williams2017_sdc_capacity] at hw
    push_cast at hb hw
    rw [Set.mem_Icc]
    exact ⟨by linarith [hw.1, hb.2], by linarith [hw.2, hb.1]⟩

theorem sdc_cap_w31_headroom_ratios_matches_derived :
    ((sdc_quantum_theoretical_maximum.value : ℝ) - (barreiro_2008_sdc_capacity.value : ℝ)) -
      ((sdc_quantum_theoretical_maximum.value : ℝ) - (williams2017_sdc_capacity.value : ℝ)) =
      7 / 200 ∧
    ((sdc_quantum_theoretical_maximum.value : ℝ) - (williams2017_sdc_capacity.value : ℝ)) /
      ((sdc_quantum_theoretical_maximum.value : ℝ) - (barreiro_2008_sdc_capacity.value : ℝ)) =
      67 / 74 ∧
    SuperdenseCapacityCertificate := by
  refine ⟨?_, ?_, superdense_capacity_certificate⟩
  · simp only [sdc_quantum_theoretical_maximum, barreiro_2008_sdc_capacity,
      williams2017_sdc_capacity]
    push_cast
    norm_num
  · simp only [sdc_quantum_theoretical_maximum, barreiro_2008_sdc_capacity,
      williams2017_sdc_capacity]
    push_cast
    norm_num

example : Real.logb 2 3 ∉ williams2017_sdc_capacity.interval :=
  williams2017_excludes_three_state_rates _ le_rfl

assert_no_sorry superdense_capacity_certificate
assert_pure_kernel superdense_capacity_certificate
assert_pure_kernel williams2017_refutes_three_state_band
assert_pure_kernel williams2017_two_bit_ceiling_matches_derived
assert_pure_kernel williams2017_three_state_exclusion_matches_derived
assert_pure_kernel sdc_w6_dual_experiment_capacity_hierarchy_matches_derived
assert_pure_kernel sdc_w6_operational_bell_ceiling_above_williams_matches_derived
assert_pure_kernel sdc_cap_s989_williams_barreiro_gain_and_log3_margins_matches_derived
assert_pure_kernel sdc_cap_s989_arbitrary_code_bound_and_bell_orthogonality_matches_derived
assert_pure_kernel sdc_cap_w15_williams_fraction_of_quantum_max_and_convergent_gap_matches_derived
assert_pure_kernel sdc_cap_w15_midpoint_and_width_ratio_between_experiments_matches_derived
assert_pure_kernel sdc_cap_w19_williams_linear_optics_interpolation_and_headroom_matches_derived
assert_pure_kernel sdc_cap_w19_dual_experiment_average_and_quantum_deficit_matches_derived
assert_pure_kernel sdc_cap_w23_williams_barreiro_difference_band_and_quantum_headroom_matches_derived
assert_pure_kernel sdc_cap_w23_suboptimal_message_exclusion_and_convex_hull_in_bound_matches_derived
assert_pure_kernel sdc_cap_w27_williams_linear_optics_gap_band_and_log2_twelve_ceiling_matches_derived
assert_pure_kernel sdc_cap_w27_three_benchmark_sum_band_and_williams_shortfall_ratio_matches_derived
assert_pure_kernel sdc_cap_w31_log2_sum_and_gap_matches_derived
assert_pure_kernel sdc_cap_w31_headroom_ratios_matches_derived

end PhysProof
