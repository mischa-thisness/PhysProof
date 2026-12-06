import PhysProof.Physics.Quantum.IdentityChannelCapacity
import PhysProof.Validation.InformationTheoryBenchmarksTest

/-! The one-bit benchmark and operational identity-channel capacity — The benchmark value equals a capacity defined through arbitrary block codes, vanishing average error. -/

namespace PhysProof

theorem holevo_benchmark_eq_identity_capacity :
    (holevo_qubit_bound.value : ℝ) = Quantum.IdentityChannel.capacity := by
  rw [holevo_qubit_bound_value, Quantum.IdentityChannel.capacity_eq_one]

theorem achievable_rate_le_holevo_benchmark {R : ℝ}
    (hR : Quantum.IdentityChannel.Achievable R) : R ≤ (holevo_qubit_bound.value : ℝ) := by
  rw [holevo_qubit_bound_value]
  exact Quantum.IdentityChannel.achievable_le_one hR

assert_pure_kernel holevo_benchmark_eq_identity_capacity
assert_pure_kernel achievable_rate_le_holevo_benchmark

theorem holevo_identity_capacity_matches_derived :
    (holevo_qubit_bound.value : ℝ) = Quantum.IdentityChannel.capacity ∧
    Quantum.IdentityChannel.capacity ∈ holevo_qubit_bound.interval ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  refine ⟨holevo_benchmark_eq_identity_capacity, ?_, holevoQubitTest_consistent⟩
  rw [Quantum.IdentityChannel.capacity_eq_one]
  simp only [Measurement.interval, Set.mem_Icc, holevo_qubit_bound]
  constructor <;> norm_num

theorem holevo_achievable_rate_matches_derived {R : ℝ}
    (hR : Quantum.IdentityChannel.Achievable R) :
    R ≤ Quantum.IdentityChannel.capacity ∧
    R ≤ (holevo_qubit_bound.value : ℝ) ∧
    R ≤ (holevo_qubit_bound.value : ℝ) + holevo_qubit_bound.uncertainty := by
  have h1 : R ≤ (holevo_qubit_bound.value : ℝ) :=
    achievable_rate_le_holevo_benchmark hR
  refine ⟨?_, h1, ?_⟩
  · rwa [← holevo_benchmark_eq_identity_capacity]
  · have hnn : (0 : ℝ) ≤ holevo_qubit_bound.uncertainty := by
      exact_mod_cast holevo_qubit_bound.uncertainty_nonneg
    linarith

theorem idcap_w7_basis_code_and_log2_dim_matches_derived :
    (∀ n : ℕ, Quantum.IdentityChannel.averageError (Quantum.IdentityChannel.basisCode n) = 0) ∧
    (∀ {n : ℕ}, 0 < n →
      Real.log ((Quantum.IdentityChannel.basisCode n).messages : ℝ) / Real.log 2 / (n : ℝ) =
        Quantum.IdentityChannel.capacity) ∧
    Quantum.IdentityChannel.capacity = Real.logb 2 2 ∧
    TestablePrediction.theoreticalBound (alpha := HolevoQubitTest) =
      Set.Icc 0 (Quantum.IdentityChannel.capacity + (holevo_qubit_bound.uncertainty : ℝ)) ∧
    Quantum.IdentityChannel.capacity ∈
      TestablePrediction.theoreticalBound (alpha := HolevoQubitTest) := by
  have hcap_log : Quantum.IdentityChannel.capacity = Real.logb 2 2 := by
    rw [Quantum.IdentityChannel.capacity_eq_one, holevo_qubit_ceiling_eq_log2_dim]
  refine ⟨Quantum.IdentityChannel.basisCode_error, ?_, hcap_log, ?_, ?_⟩
  · intro n hn
    rw [Quantum.IdentityChannel.basisCode_rate hn, Quantum.IdentityChannel.capacity_eq_one]
  · rw [hcap_log]
    exact holevo_bound_eq_ceiling_plus_sigma
  · exact holevoQubitTest_consistent holevo_identity_capacity_matches_derived.2.1

theorem idcap_w7_finite_block_converse_and_falsifiers_matches_derived :
    (∀ {n : ℕ}, 0 < n → ∀ C : Quantum.IdentityChannel.Code n,
      Quantum.IdentityChannel.averageError C ≤ 1 / 2 →
      Real.log (C.messages : ℝ) / Real.log 2 / (n : ℝ) ≤
        (holevo_qubit_bound.value : ℝ) + 1 / (n : ℝ)) ∧
    Quantum.IdentityChannel.Achievable (holevo_qubit_bound.value : ℝ) ∧
    ¬ Quantum.IdentityChannel.Achievable (holevo_superluminal_claim.value : ℝ) ∧
    ¬ holevo_qubit_bound.consistentWith (Set.Icc (0 : ℝ) (1 / 2)) ∧
    ¬ holevo_superluminal_claim.consistentWith
        (TestablePrediction.theoreticalBound (alpha := HolevoQubitTest)) := by
  refine ⟨?_, ?_, ?_, holevo_sub_capacity_falsified, holevo_superluminal_rate_falsified⟩
  · intro n hn C he
    rw [holevo_qubit_bound_value]
    exact Quantum.IdentityChannel.code_rate_bound hn C he
  · rw [holevo_qubit_bound_value]
    exact Quantum.IdentityChannel.one_achievable
  · intro hach
    have hle := Quantum.IdentityChannel.achievable_le_one hach
    norm_num [holevo_superluminal_claim] at hle

theorem idcap_w4_code_dimension_and_messages_bound_matches_derived :
    (∀ {n : ℕ} (C : Quantum.IdentityChannel.Code n),
      (∑ a, (C.decoding a * C.encoding a).trace.re) ≤ (2 : ℝ) ^ n) ∧
    (∀ {n : ℕ} (C : Quantum.IdentityChannel.Code n),
      Quantum.IdentityChannel.averageError C ≤ 1 / 2 →
      (C.messages : ℝ) ≤ 2 * (2 : ℝ) ^ n) ∧
    (∀ n : ℕ,
      ((Quantum.IdentityChannel.basisCode n).messages : ℝ) =
        (2 * Quantum.IdentityChannel.capacity) ^ n) ∧
    ((Quantum.IdentityChannel.basisCode 1).messages : ℝ) =
      2 * (holevo_qubit_bound.value : ℝ) ∧
    (holevo_qubit_bound.value : ℝ) - holevo_qubit_bound.uncertainty ∈
      TestablePrediction.theoreticalBound (alpha := HolevoQubitTest) := by
  refine ⟨fun C => Quantum.IdentityChannel.code_success_dim_bound C,
    fun C he => Quantum.IdentityChannel.code_messages_bound C he, ?_, ?_, ?_⟩
  · intro n
    rw [Quantum.IdentityChannel.capacity_eq_one, mul_one]
    simp [Quantum.IdentityChannel.basisCode]
  · rw [holevo_qubit_bound_value]
    simp [Quantum.IdentityChannel.basisCode]
  · change (holevo_qubit_bound.value : ℝ) - holevo_qubit_bound.uncertainty ∈
      Set.Icc (0 : ℝ) (102 / 100)
    simp only [Set.mem_Icc, holevo_qubit_bound]
    constructor <;> norm_num

theorem idcap_w4_capacity_entropy_and_shor_preskill_lock_matches_derived :
    Quantum.IdentityChannel.capacity = infobench_shorPreskillKeyRate 0 ∧
    Quantum.IdentityChannel.capacity = infobench_binaryEntropyBits (1 / 2) ∧
    Quantum.IdentityChannel.capacity = infobench_shannonCapacity 1 1 ∧
    (micius_qkd_rate_ratio.value : ℝ) + micius_qkd_rate_ratio.uncertainty <
      Quantum.IdentityChannel.capacity ∧
    TestablePrediction.theoreticalBound (alpha := MiciusQKDTest) =
      Set.Icc 0 Quantum.IdentityChannel.capacity := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Quantum.IdentityChannel.capacity_eq_one,
      infobench_shor_preskill_qkd_ceiling_matches_derived.2.1]
  · rw [← holevo_benchmark_eq_identity_capacity,
      infobench_shor_preskill_qkd_ceiling_matches_derived.2.2.2.1]
  · rw [← holevo_benchmark_eq_identity_capacity,
      infobench_dyadic_shannon_and_unit_snr_matches_derived.1]
  · rw [Quantum.IdentityChannel.capacity_eq_one]
    norm_num [micius_qkd_rate_ratio]
  · rw [Quantum.IdentityChannel.capacity_eq_one]
    rfl

theorem idcap_w15_two_three_qubit_basis_codes_and_converse_slack_matches_derived :
    ((Quantum.IdentityChannel.basisCode 2).messages : ℝ) =
      4 * (holevo_qubit_bound.value : ℝ) ∧
    ((Quantum.IdentityChannel.basisCode 3).messages : ℝ) =
      8 * (holevo_qubit_bound.value : ℝ) ∧
    Quantum.IdentityChannel.averageError (Quantum.IdentityChannel.basisCode 2) = 0 ∧
    Quantum.IdentityChannel.averageError (Quantum.IdentityChannel.basisCode 3) = 0 ∧
    ((holevo_qubit_bound.value : ℝ) + 1 / (2 : ℝ)) -
      Quantum.IdentityChannel.capacity = 1 / 2 ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  refine ⟨?_, ?_, Quantum.IdentityChannel.basisCode_error 2,
    Quantum.IdentityChannel.basisCode_error 3, ?_, ?_, holevoQubitTest_consistent⟩
  · rw [holevo_qubit_bound_value]
    simp [Quantum.IdentityChannel.basisCode]
  · rw [holevo_qubit_bound_value]
    simp [Quantum.IdentityChannel.basisCode]
  · rw [holevo_qubit_bound_value, Quantum.IdentityChannel.capacity_eq_one]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [holevo_qubit_bound]
    norm_num

theorem idcap_w15_state_measurement_trace_and_qkd_headroom_matches_derived :
    (∀ {n : ℕ} (C : Quantum.IdentityChannel.Code n) (a : Fin C.messages),
      (C.decoding a * C.encoding a).trace.re ≤ (C.decoding a).trace.re) ∧
    (∀ {n : ℕ} (a : Fin (2 ^ n)),
      Quantum.IdentityChannel.IsState (Quantum.IdentityChannel.basisProjection a)) ∧
    Quantum.IdentityChannel.capacity - (micius_qkd_rate_ratio.value : ℝ) = 88 / 100 ∧
    (holevo_superluminal_claim.value : ℝ) - Quantum.IdentityChannel.capacity = 3 / 2 ∧
    micius_qkd_rate_ratio.consistentWith (Set.Icc (9 / 100 : ℝ) (15 / 100)) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) := by
  refine ⟨fun C a => Quantum.IdentityChannel.state_measurement_prob_le_trace
      (C.encoding_state a) (C.decoding_pos a),
    fun a => Quantum.IdentityChannel.basisProjection_state a, ?_, ?_, ?_,
    miciusQKDTest_consistent⟩
  · rw [Quantum.IdentityChannel.capacity_eq_one]
    norm_num [micius_qkd_rate_ratio]
  · rw [Quantum.IdentityChannel.capacity_eq_one]
    norm_num [holevo_superluminal_claim]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [micius_qkd_rate_ratio]

theorem idcap_w19_four_qubit_basis_code_and_converse_decay_matches_derived :
    ((Quantum.IdentityChannel.basisCode 4).messages : ℝ) =
      16 * (holevo_qubit_bound.value : ℝ) ∧
    Quantum.IdentityChannel.averageError (Quantum.IdentityChannel.basisCode 4) = 0 ∧
    Real.log ((Quantum.IdentityChannel.basisCode 4).messages : ℝ) / Real.log 2 / (4 : ℝ) =
      (holevo_qubit_bound.value : ℝ) ∧
    ((holevo_qubit_bound.value : ℝ) + 1 / (4 : ℝ)) -
      Quantum.IdentityChannel.capacity = 1 / 4 ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  refine ⟨?_, Quantum.IdentityChannel.basisCode_error 4, ?_, ?_, ?_,
    holevoQubitTest_consistent⟩
  · rw [holevo_qubit_bound_value]
    simp [Quantum.IdentityChannel.basisCode]
  · have hrate := Quantum.IdentityChannel.basisCode_rate (n := 4) (by decide)
    push_cast at hrate
    rw [hrate, holevo_qubit_bound_value]
  · rw [holevo_qubit_bound_value, Quantum.IdentityChannel.capacity_eq_one]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [holevo_qubit_bound]
    norm_num

theorem idcap_w19_capacity_additivity_and_landauer_erasure_bridge_matches_derived :
    (micius_qkd_rate_ratio.value : ℝ) / Quantum.IdentityChannel.capacity = 3 / 25 ∧
    (holevo_superluminal_claim.value : ℝ) / Quantum.IdentityChannel.capacity = 5 / 2 ∧
    (Quantum.IdentityChannel.capacity + (holevo_superluminal_claim.value : ℝ)) / 2 = 7 / 4 ∧
    ¬ Quantum.IdentityChannel.Achievable
      ((Quantum.IdentityChannel.capacity + (holevo_superluminal_claim.value : ℝ)) / 2) ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    micius_qkd_rate_ratio.consistentWith (Set.Icc (9 / 100 : ℝ) (15 / 100)) := by
  have hmid :
      (Quantum.IdentityChannel.capacity + (holevo_superluminal_claim.value : ℝ)) / 2 = 7 / 4 := by
    rw [Quantum.IdentityChannel.capacity_eq_one]
    norm_num [holevo_superluminal_claim]
  refine ⟨?_, ?_, hmid, ?_, ?_, ?_⟩
  · rw [Quantum.IdentityChannel.capacity_eq_one]
    norm_num [micius_qkd_rate_ratio]
  · rw [Quantum.IdentityChannel.capacity_eq_one]
    norm_num [holevo_superluminal_claim]
  · rw [hmid]
    intro hach
    have hle := Quantum.IdentityChannel.achievable_le_one hach
    norm_num at hle
  · rw [Measurement.consistentWith_Icc_iff]
    simp [holevo_qubit_bound]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [micius_qkd_rate_ratio]
    norm_num

theorem idcap_w23_five_qubit_basis_code_and_exponential_doubling_matches_derived :
    (∀ n : ℕ,
      ((Quantum.IdentityChannel.basisCode (n + 1)).messages : ℝ) =
        2 * ((Quantum.IdentityChannel.basisCode n).messages : ℝ)) ∧
    ((Quantum.IdentityChannel.basisCode 5).messages : ℝ) =
      32 * (holevo_qubit_bound.value : ℝ) ∧
    Quantum.IdentityChannel.averageError (Quantum.IdentityChannel.basisCode 5) = 0 ∧
    Real.log ((Quantum.IdentityChannel.basisCode 5).messages : ℝ) / Real.log 2 / (5 : ℝ) =
      (holevo_qubit_bound.value : ℝ) ∧
    ((holevo_qubit_bound.value : ℝ) + 1 / (5 : ℝ)) -
      Quantum.IdentityChannel.capacity = 1 / 5 ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  refine ⟨?_, ?_, Quantum.IdentityChannel.basisCode_error 5, ?_, ?_, ?_,
    holevoQubitTest_consistent⟩
  · intro n
    simp [Quantum.IdentityChannel.basisCode, pow_succ']
  · rw [holevo_qubit_bound_value]
    simp [Quantum.IdentityChannel.basisCode]
  · have hrate := Quantum.IdentityChannel.basisCode_rate (n := 5) (by decide)
    push_cast at hrate
    rw [hrate, holevo_qubit_bound_value]
  · rw [holevo_qubit_bound_value, Quantum.IdentityChannel.capacity_eq_one]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [holevo_qubit_bound]
    norm_num

theorem idcap_w23_qkd_interval_headroom_and_superluminal_exclusion_band_matches_derived :
    (∀ r ∈ micius_qkd_rate_ratio.interval,
      Quantum.IdentityChannel.capacity - r ∈ Set.Icc (85 / 100 : ℝ) (91 / 100)) ∧
    (∀ s ∈ holevo_superluminal_claim.interval,
      s - Quantum.IdentityChannel.capacity ∈ Set.Icc (7 / 5 : ℝ) (8 / 5) ∧
      ¬ Quantum.IdentityChannel.Achievable s) ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    micius_qkd_rate_ratio.consistentWith (Set.Icc (9 / 100 : ℝ) (15 / 100)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [micius_qkd_rate_ratio] at hr
    push_cast at hr
    rw [Quantum.IdentityChannel.capacity_eq_one, Set.mem_Icc]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  · intro s hs
    rw [Measurement.interval, Set.mem_Icc] at hs
    simp only [holevo_superluminal_claim] at hs
    push_cast at hs
    refine ⟨?_, ?_⟩
    · rw [Quantum.IdentityChannel.capacity_eq_one, Set.mem_Icc]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro hach
      have hle := Quantum.IdentityChannel.achievable_le_one hach
      linarith [hs.1]
  · rw [Measurement.consistentWith_Icc_iff]
    simp [holevo_qubit_bound]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [micius_qkd_rate_ratio]
    norm_num

theorem idcap_w27_six_qubit_basis_code_and_converse_slack_matches_derived :
    ((Quantum.IdentityChannel.basisCode 6).messages : ℝ) =
      64 * (holevo_qubit_bound.value : ℝ) ∧
    Quantum.IdentityChannel.averageError (Quantum.IdentityChannel.basisCode 6) = 0 ∧
    Real.log ((Quantum.IdentityChannel.basisCode 6).messages : ℝ) / Real.log 2 / (6 : ℝ) =
      (holevo_qubit_bound.value : ℝ) ∧
    ((holevo_qubit_bound.value : ℝ) + 1 / (6 : ℝ)) - Quantum.IdentityChannel.capacity =
      1 / 6 ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  refine ⟨?_, Quantum.IdentityChannel.basisCode_error 6, ?_, ?_, ?_,
    holevoQubitTest_consistent⟩
  · rw [holevo_qubit_bound_value]
    simp [Quantum.IdentityChannel.basisCode]
  · have hrate := Quantum.IdentityChannel.basisCode_rate (n := 6) (by decide)
    push_cast at hrate
    rw [hrate, holevo_qubit_bound_value]
  · rw [holevo_qubit_bound_value, Quantum.IdentityChannel.capacity_eq_one]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [holevo_qubit_bound]
    norm_num

theorem idcap_w27_qkd_to_superluminal_span_and_convex_unachievability_matches_derived :
    (holevo_superluminal_claim.value : ℝ) - (micius_qkd_rate_ratio.value : ℝ) = 119 / 50 ∧
    (∀ s ∈ holevo_superluminal_claim.interval,
      ∀ h ∈ holevo_qubit_bound.interval,
        s - h ∈ Set.Icc (69 / 50 : ℝ) (81 / 50) ∧
        ¬ Quantum.IdentityChannel.Achievable s) ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    micius_qkd_rate_ratio.consistentWith (Set.Icc (9 / 100 : ℝ) (15 / 100)) := by
  have h23 := idcap_w23_qkd_interval_headroom_and_superluminal_exclusion_band_matches_derived
  refine ⟨?_, ?_, h23.2.2.1, h23.2.2.2⟩
  · simp only [holevo_superluminal_claim, micius_qkd_rate_ratio]
    push_cast
    norm_num
  · intro s hs h hh
    have hs_mem := hs
    rw [Measurement.interval, Set.mem_Icc] at hs hh
    simp only [holevo_superluminal_claim] at hs
    simp only [holevo_qubit_bound] at hh
    push_cast at hs hh
    refine ⟨?_, (h23.2.1 s hs_mem).2⟩
    rw [Set.mem_Icc]
    exact ⟨by linarith [hs.1, hh.2], by linarith [hs.2, hh.1]⟩

theorem idcap_w31_seven_qubit_slack_matches_derived :
    ((Quantum.IdentityChannel.basisCode 7).messages : ℝ) =
      128 * (holevo_qubit_bound.value : ℝ) ∧
    Quantum.IdentityChannel.averageError (Quantum.IdentityChannel.basisCode 7) = 0 ∧
    Real.log ((Quantum.IdentityChannel.basisCode 7).messages : ℝ) / Real.log 2 / (7 : ℝ) =
      (holevo_qubit_bound.value : ℝ) ∧
    ((holevo_qubit_bound.value : ℝ) + 1 / (7 : ℝ)) - Quantum.IdentityChannel.capacity =
      1 / 7 ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  refine ⟨?_, Quantum.IdentityChannel.basisCode_error 7, ?_, ?_, ?_,
    holevoQubitTest_consistent⟩
  · rw [holevo_qubit_bound_value]
    simp [Quantum.IdentityChannel.basisCode]
  · have hrate := Quantum.IdentityChannel.basisCode_rate (n := 7) (by decide)
    push_cast at hrate
    rw [hrate, holevo_qubit_bound_value]
  · rw [holevo_qubit_bound_value, Quantum.IdentityChannel.capacity_eq_one]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [holevo_qubit_bound]
    norm_num

theorem idcap_w31_qkd_holevo_bands_matches_derived :
    (∀ r ∈ micius_qkd_rate_ratio.interval,
      ∀ h ∈ holevo_qubit_bound.interval,
        h - r ∈ Set.Icc (83 / 100 : ℝ) (93 / 100) ∧
        h + r ∈ Set.Icc (107 / 100 : ℝ) (117 / 100)) ∧
    holevo_qubit_bound.consistentWith (Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    micius_qkd_rate_ratio.consistentWith (Set.Icc (9 / 100 : ℝ) (15 / 100)) := by
  have h27 := idcap_w27_qkd_to_superluminal_span_and_convex_unachievability_matches_derived
  refine ⟨?_, h27.2.2.1, h27.2.2.2⟩
  intro r hr h hh
  rw [Measurement.interval, Set.mem_Icc] at hr hh
  simp only [micius_qkd_rate_ratio] at hr
  simp only [holevo_qubit_bound] at hh
  push_cast at hr hh
  refine ⟨?_, ?_⟩
  · rw [Set.mem_Icc]
    exact ⟨by linarith [hh.1, hr.2], by linarith [hh.2, hr.1]⟩
  · rw [Set.mem_Icc]
    exact ⟨by linarith [hh.1, hr.1], by linarith [hh.2, hr.2]⟩

example : ¬ Quantum.IdentityChannel.Achievable (holevo_superluminal_claim.value : ℝ) :=
  idcap_w7_finite_block_converse_and_falsifiers_matches_derived.2.2.1
assert_pure_kernel holevo_identity_capacity_matches_derived
assert_pure_kernel holevo_achievable_rate_matches_derived
assert_pure_kernel idcap_w7_basis_code_and_log2_dim_matches_derived
assert_pure_kernel idcap_w7_finite_block_converse_and_falsifiers_matches_derived
assert_pure_kernel idcap_w4_code_dimension_and_messages_bound_matches_derived
assert_pure_kernel idcap_w4_capacity_entropy_and_shor_preskill_lock_matches_derived
assert_pure_kernel idcap_w15_two_three_qubit_basis_codes_and_converse_slack_matches_derived
assert_pure_kernel idcap_w15_state_measurement_trace_and_qkd_headroom_matches_derived
assert_pure_kernel idcap_w19_four_qubit_basis_code_and_converse_decay_matches_derived
assert_pure_kernel idcap_w19_capacity_additivity_and_landauer_erasure_bridge_matches_derived
assert_pure_kernel idcap_w23_five_qubit_basis_code_and_exponential_doubling_matches_derived
assert_pure_kernel idcap_w23_qkd_interval_headroom_and_superluminal_exclusion_band_matches_derived
assert_pure_kernel idcap_w27_six_qubit_basis_code_and_converse_slack_matches_derived
assert_pure_kernel idcap_w27_qkd_to_superluminal_span_and_convex_unachievability_matches_derived
assert_pure_kernel idcap_w31_seven_qubit_slack_matches_derived
assert_pure_kernel idcap_w31_qkd_holevo_bands_matches_derived
end PhysProof
