import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.MerminGHZ
import PhysProof.Physics.Quantum.SuperdenseCoding
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Superdense Coding — Channel Capacity Beyond the Classical Limit — An imported operator proof establishes a sharp four-message single-use zero-error limit for arbitrary finite. -/

set_option linter.style.longLine false

namespace PhysProof

def barreiro_2008_sdc_capacity : Measurement where
  experimentName := "Barreiro 2008 SDC capacity via hyperentanglement (bits/qubit)"
  source := "Barreiro, Wei & Kwiat, Nature Physics 4, 282 (2008)"
  doi := "10.1038/nphys919"
  year := 2008
  value := 163 / 100
  uncertainty := 6 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sdc_linear_optics_classical_bound : Measurement where
  experimentName := "SDC linear-optics no-go log₂(3) ≈ 1.585 (bits/qubit)"
  source := "Lütkenhaus, Calsamiglia & Suominen, PRA 59, 3295 (1999)"
  doi := "10.1103/PhysRevA.59.3295"
  year := 1999
  value := 1585 / 1000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sdc_quantum_theoretical_maximum : Measurement where
  experimentName := "SDC quantum maximum 2 bits/qubit (Bennett-Wiesner 1992)"
  source := "Bennett & Wiesner, PRL 69, 2881 (1992)"
  doi := "10.1103/PhysRevLett.69.2881"
  year := 1992
  value := 2
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem barreiro_2008_sdc_capacity_value :
    (barreiro_2008_sdc_capacity.value : ℝ) = 163 / 100 := by
  simp [barreiro_2008_sdc_capacity]

theorem sdc_linear_optics_classical_bound_value :
    (sdc_linear_optics_classical_bound.value : ℝ) = 1585 / 1000 := by
  simp [sdc_linear_optics_classical_bound]

theorem sdc_quantum_theoretical_maximum_value :
    (sdc_quantum_theoretical_maximum.value : ℝ) = 2 := by
  simp [sdc_quantum_theoretical_maximum]

theorem barreiro_beats_linear_optics_bound :
    (sdc_linear_optics_classical_bound.value : ℝ) <
      (barreiro_2008_sdc_capacity.value : ℝ) := by
  simp [barreiro_2008_sdc_capacity, sdc_linear_optics_classical_bound]; norm_num

theorem barreiro_below_quantum_maximum :
    (barreiro_2008_sdc_capacity.value : ℝ) <
      (sdc_quantum_theoretical_maximum.value : ℝ) := by
  simp [barreiro_2008_sdc_capacity, sdc_quantum_theoretical_maximum]; norm_num

theorem linear_optics_below_quantum_maximum :
    (sdc_linear_optics_classical_bound.value : ℝ) <
      (sdc_quantum_theoretical_maximum.value : ℝ) := by
  simp [sdc_linear_optics_classical_bound, sdc_quantum_theoretical_maximum]
  norm_num

inductive Barreiro2008SDCTest : Type
inductive SDCLinearOpticsBoundTest : Type
inductive SDCQuantumMaxTest : Type

noncomputable instance : TestablePrediction Barreiro2008SDCTest where
  theoreticalBound := Set.Icc (1585/1000) 2
  measurement := barreiro_2008_sdc_capacity

noncomputable instance : TestablePrediction SDCLinearOpticsBoundTest where
  theoreticalBound := Set.Icc (1584/1000) (1586/1000)
  measurement := sdc_linear_optics_classical_bound

noncomputable instance : TestablePrediction SDCQuantumMaxTest where
  theoreticalBound := Set.Icc 2 2
  measurement := sdc_quantum_theoretical_maximum

theorem barreiro2008SDCTest_consistent :
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) := by
  change barreiro_2008_sdc_capacity.consistentWith (Set.Icc (1585/1000) 2)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [barreiro_2008_sdc_capacity] <;> norm_num

theorem sdcLinearOpticsBoundTest_consistent :
    TestablePrediction.isConsistent (alpha := SDCLinearOpticsBoundTest) := by
  change sdc_linear_optics_classical_bound.consistentWith
         (Set.Icc (1584/1000) (1586/1000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [sdc_linear_optics_classical_bound] <;> norm_num

theorem sdcQuantumMaxTest_consistent :
    TestablePrediction.isConsistent (alpha := SDCQuantumMaxTest) := by
  change sdc_quantum_theoretical_maximum.consistentWith (Set.Icc 2 2)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [sdc_quantum_theoretical_maximum]

theorem trans_quantum_sdc_rate_falsified :
    ¬ (barreiro_2008_sdc_capacity.consistentWith (Set.Ici (21/10 : ℝ))) := by
  intro h
  have hval : (barreiro_2008_sdc_capacity.value : ℝ) ∈
      barreiro_2008_sdc_capacity.interval :=
    barreiro_2008_sdc_capacity.value_mem_interval
  have hin : (barreiro_2008_sdc_capacity.value : ℝ) ∈ Set.Ici (21/10 : ℝ) :=
    h hval
  simp [Set.mem_Ici, barreiro_2008_sdc_capacity] at hin
  norm_num at hin

theorem sdc_capacity_hierarchy :
    (sdc_linear_optics_classical_bound.value : ℚ) <
      barreiro_2008_sdc_capacity.value ∧
    (barreiro_2008_sdc_capacity.value : ℚ) <
      sdc_quantum_theoretical_maximum.value := by
  refine ⟨?_, ?_⟩
  · simp [sdc_linear_optics_classical_bound, barreiro_2008_sdc_capacity]
    norm_num
  · simp [barreiro_2008_sdc_capacity, sdc_quantum_theoretical_maximum]
    norm_num

theorem barreiro_long_chain_strict_between_bounds :
    (sdc_linear_optics_classical_bound.value : ℝ) +
      (sdc_linear_optics_classical_bound.uncertainty : ℝ) <
    (barreiro_2008_sdc_capacity.value : ℝ) -
      (barreiro_2008_sdc_capacity.uncertainty : ℝ) ∧
    (barreiro_2008_sdc_capacity.value : ℝ) +
      (barreiro_2008_sdc_capacity.uncertainty : ℝ) <
    (sdc_quantum_theoretical_maximum.value : ℝ) := by
  have h_lo_val := sdc_linear_optics_classical_bound_value
  have h_bar_val := barreiro_2008_sdc_capacity_value
  have h_bw_val := sdc_quantum_theoretical_maximum_value
  have h_lo_unc :
      (sdc_linear_optics_classical_bound.uncertainty : ℝ) = 1 / 1000 := by
    simp [sdc_linear_optics_classical_bound]
  have h_bar_unc : (barreiro_2008_sdc_capacity.uncertainty : ℝ) = 6 / 1000 := by
    simp [barreiro_2008_sdc_capacity]
  rw [h_lo_val, h_bar_val, h_bw_val, h_lo_unc, h_bar_unc]
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

open scoped Matrix

theorem log2_four_eq_two : Real.logb 2 4 = 2 := by
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.logb, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
    mul_div_assoc, div_self h2, mul_one]

theorem sdc_quantum_max_matches_derived :
    (sdc_quantum_theoretical_maximum.value : ℝ) = Real.logb 2 4
    ∧ ( (star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPsiPlus = 0 ∧
        (star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPhiMinus = 0 ∧
        (star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0 ∧
        (star Quantum.MerminGHZ.bellPsiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPhiMinus = 0 ∧
        (star Quantum.MerminGHZ.bellPsiPlus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0 ∧
        (star Quantum.MerminGHZ.bellPhiMinus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0 ) := by
  refine ⟨?_, Quantum.MerminGHZ.bell_basis_pairwise_orthogonal⟩
  rw [sdc_quantum_theoretical_maximum_value, log2_four_eq_two]

assert_no_sorry log2_four_eq_two
assert_no_sorry sdc_quantum_max_matches_derived

theorem sdc_log2_three_bracket :
    (1584 / 1000 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < 1586 / 1000 := by
  have hpow3_125 : Real.logb 2 ((3 : ℝ) ^ (125 : ℕ)) = 125 * Real.logb 2 3 := by
    rw [Real.logb_pow]; norm_num
  have hpow3_41 : Real.logb 2 ((3 : ℝ) ^ (41 : ℕ)) = 41 * Real.logb 2 3 := by
    rw [Real.logb_pow]; norm_num
  have hlo : Real.logb 2 ((2 : ℝ) ^ (198 : ℕ)) = 198 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hhi : Real.logb 2 ((2 : ℝ) ^ (65 : ℕ)) = 65 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  constructor
  · have h : Real.logb 2 ((2 : ℝ) ^ (198 : ℕ)) < Real.logb 2 ((3 : ℝ) ^ (125 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    rw [hlo, hpow3_125] at h; linarith
  · have h : Real.logb 2 ((3 : ℝ) ^ (41 : ℕ)) < Real.logb 2 ((2 : ℝ) ^ (65 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    rw [hhi, hpow3_41] at h; linarith

theorem sdc_linear_optics_bound_matches_derived :
    |(sdc_linear_optics_classical_bound.value : ℝ) - Real.logb 2 3| ≤
      (sdc_linear_optics_classical_bound.uncertainty : ℝ) ∧
    Real.logb 2 3 ∈
      TestablePrediction.theoreticalBound (alpha := SDCLinearOpticsBoundTest) := by
  obtain ⟨h1, h2⟩ := sdc_log2_three_bracket
  constructor
  · have hunc : (sdc_linear_optics_classical_bound.uncertainty : ℝ) = 1 / 1000 := by
      simp [sdc_linear_optics_classical_bound]
    rw [abs_sub_le_iff, sdc_linear_optics_classical_bound_value, hunc]
    constructor <;> linarith
  · change Real.logb 2 3 ∈ Set.Icc (1584/1000 : ℝ) (1586/1000)
    exact ⟨le_of_lt h1, le_of_lt h2⟩

assert_no_sorry sdc_log2_three_bracket
assert_no_sorry sdc_linear_optics_bound_matches_derived

theorem barreiro2008_window_matches_derived :
    barreiro_2008_sdc_capacity.consistentWith
      (Set.Ioc (Real.logb 2 3) (Real.logb 2 4)) := by
  intro v hv
  norm_num [Measurement.interval, barreiro_2008_sdc_capacity] at hv
  rw [Set.mem_Ioc, log2_four_eq_two]
  have h := sdc_log2_three_bracket.2
  constructor <;> linarith [hv.1, hv.2]

example : (barreiro_2008_sdc_capacity.value : ℝ) > Real.logb 2 3 :=
  (barreiro2008_window_matches_derived barreiro_2008_sdc_capacity.value_mem_interval).1

assert_no_sorry barreiro2008_window_matches_derived

theorem sdc_perfect_code_bits_le_derived {B : Type*} [Fintype B] [DecidableEq B]
    (C : Quantum.SuperdenseCoding.Code B) (hpos : 0 < C.messages)
    (hperfect : ∀ a, (C.decoding a * C.encoding a).trace.re = 1) :
    Real.logb 2 (C.messages : ℝ) ≤ (sdc_quantum_theoretical_maximum.value : ℝ) := by
  have hm : (C.messages : ℝ) ≤ 4 := by
    exact_mod_cast Quantum.SuperdenseCoding.perfect_messages_le_four C hperfect
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hpos : (0 : ℝ) < C.messages) hm
  simpa only [log2_four_eq_two, sdc_quantum_theoretical_maximum_value] using hl

theorem sdc_quantum_max_operational_matches_derived :
    (sdc_quantum_theoretical_maximum.value : ℝ) =
      Real.logb 2 (Quantum.SuperdenseCoding.bellCode.messages : ℝ) ∧
    (∀ a, (Quantum.SuperdenseCoding.bellCode.decoding a *
      Quantum.SuperdenseCoding.bellCode.encoding a).trace.re = 1) ∧
    (∀ (B : Type) [Fintype B] [DecidableEq B] (C : Quantum.SuperdenseCoding.Code B),
      (∀ a, (C.decoding a * C.encoding a).trace.re = 1) → C.messages ≤ 4) := by
  refine ⟨?_, Quantum.SuperdenseCoding.bellCode_perfect,
    fun _ _ _ C h ↦ Quantum.SuperdenseCoding.perfect_messages_le_four C h⟩
  change (sdc_quantum_theoretical_maximum.value : ℝ) = Real.logb 2 4
  rw [sdc_quantum_theoretical_maximum_value, log2_four_eq_two]

example : Real.logb 2 (Quantum.SuperdenseCoding.bellCode.messages : ℝ) =
    (sdc_quantum_theoretical_maximum.value : ℝ) :=
  sdc_quantum_max_operational_matches_derived.1.symm

assert_pure_kernel sdc_perfect_code_bits_le_derived
assert_pure_kernel sdc_quantum_max_operational_matches_derived

theorem sdc_s989_local_pauli_encoding_and_five_message_nogo_matches_derived :
    (∀ s : Fin 4,
      (Quantum.SuperdenseCoding.pauliEncoding s)ᴴ *
        Quantum.SuperdenseCoding.pauliEncoding s = 1) ∧
    (∀ s : Fin 4,
      Quantum.SuperdenseCoding.localConj (Quantum.SuperdenseCoding.pauliEncoding s)
        (Quantum.SuperdenseCoding.bellDensity 0) =
        Quantum.SuperdenseCoding.bellCode.encoding s) ∧
    (∀ s : Fin 4,
      (Quantum.SuperdenseCoding.bellDensity s).traceLeft =
        (1 / 2 : ℂ) • (1 : Matrix Quantum.SuperdenseCoding.Qubit Quantum.SuperdenseCoding.Qubit ℂ)) ∧
    (∀ s t : Fin 4,
      (Quantum.SuperdenseCoding.bellDensity s *
        Quantum.SuperdenseCoding.bellDensity t).trace.re = if s = t then 1 else 0) ∧
    (∀ (B : Type) [Fintype B] [DecidableEq B] (C : Quantum.SuperdenseCoding.Code B),
      C.messages = 5 → ¬ (∀ a, (C.decoding a * C.encoding a).trace.re = 1)) ∧
    TestablePrediction.isConsistent (alpha := SDCQuantumMaxTest) ∧
    ¬ barreiro_2008_sdc_capacity.consistentWith (Set.Ici (21 / 10 : ℝ)) :=
  ⟨Quantum.SuperdenseCoding.pauliEncoding_unitary,
   Quantum.SuperdenseCoding.bell_encoding_local,
   Quantum.SuperdenseCoding.bellDensity_marginal,
   Quantum.SuperdenseCoding.bell_decoding_probability,
   fun _ _ _ C hM => Quantum.SuperdenseCoding.five_messages_rejected C hM,
   sdcQuantumMaxTest_consistent,
   trans_quantum_sdc_rate_falsified⟩

theorem sdc_s989_entanglement_doubling_and_barreiro_margins_matches_derived :
    Real.logb 2 2 = 1 ∧
    (sdc_quantum_theoretical_maximum.value : ℝ) = 2 * Real.logb 2 2 ∧
    sdc_linear_optics_classical_bound.disjointFrom barreiro_2008_sdc_capacity ∧
    barreiro_2008_sdc_capacity.disjointFrom sdc_quantum_theoretical_maximum ∧
    (∀ x ∈ barreiro_2008_sdc_capacity.interval,
      38 / 1000 < x - Real.logb 2 3 ∧
      364 / 1000 ≤ Real.logb 2 4 - x) ∧
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) ∧
    TestablePrediction.isConsistent (alpha := SDCLinearOpticsBoundTest) ∧
    TestablePrediction.isConsistent (alpha := SDCQuantumMaxTest) := by
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  refine ⟨hlog2,
          by rw [sdc_quantum_theoretical_maximum_value, hlog2, mul_one],
          Measurement.disjointFrom_of_upper_lt_lower _ _
            (by simp [sdc_linear_optics_classical_bound, barreiro_2008_sdc_capacity]; norm_num),
          Measurement.disjointFrom_of_upper_lt_lower _ _
            (by simp [barreiro_2008_sdc_capacity, sdc_quantum_theoretical_maximum]; norm_num),
          ?_,
          barreiro2008SDCTest_consistent,
          sdcLinearOpticsBoundTest_consistent,
          sdcQuantumMaxTest_consistent⟩
  intro x hx
  rw [Measurement.interval, Set.mem_Icc] at hx
  simp only [barreiro_2008_sdc_capacity] at hx
  push_cast at hx
  have h3 := sdc_log2_three_bracket.2
  rw [log2_four_eq_two]
  constructor <;> linarith [hx.1, hx.2, h3]

theorem sdc_w15_convergent_log3_sandwich_and_barreiro_ratio_matches_derived :
    (198 / 125 : ℝ) < Real.logb 2 3 ∧
    Real.logb 2 3 < 65 / 41 ∧
    (41 / 65600 : ℝ) < (barreiro_2008_sdc_capacity.value : ℝ) - Real.logb 2 3 ∧
    (barreiro_2008_sdc_capacity.value : ℝ) - Real.logb 2 3 < 46 / 1000 ∧
    (barreiro_2008_sdc_capacity.value : ℝ) / (sdc_quantum_theoretical_maximum.value : ℝ) =
      163 / 200 ∧
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) := by
  have hlo : (198 / 125 : ℝ) < Real.logb 2 3 := by
    have hpow3 : Real.logb 2 ((3 : ℝ) ^ (125 : ℕ)) = 125 * Real.logb 2 3 := by
      rw [Real.logb_pow]; norm_num
    have hpow2 : Real.logb 2 ((2 : ℝ) ^ (198 : ℕ)) = 198 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have h : Real.logb 2 ((2 : ℝ) ^ (198 : ℕ)) < Real.logb 2 ((3 : ℝ) ^ (125 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  have hhi : Real.logb 2 3 < 65 / 41 := by
    have hpow3 : Real.logb 2 ((3 : ℝ) ^ (41 : ℕ)) = 41 * Real.logb 2 3 := by
      rw [Real.logb_pow]; norm_num
    have hpow2 : Real.logb 2 ((2 : ℝ) ^ (65 : ℕ)) = 65 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have h : Real.logb 2 ((3 : ℝ) ^ (41 : ℕ)) < Real.logb 2 ((2 : ℝ) ^ (65 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  refine ⟨hlo, hhi, ?_, ?_, ?_, barreiro2008SDCTest_consistent⟩
  · rw [barreiro_2008_sdc_capacity_value]
    linarith
  · rw [barreiro_2008_sdc_capacity_value]
    linarith
  · rw [barreiro_2008_sdc_capacity_value, sdc_quantum_theoretical_maximum_value]
    norm_num

theorem sdc_w15_bell_code_saturation_and_suboptimal_message_gaps_matches_derived :
    Quantum.SuperdenseCoding.bellCode.messages = 4 ∧
    Real.logb 2 (Quantum.SuperdenseCoding.bellCode.messages : ℝ) =
      (sdc_quantum_theoretical_maximum.value : ℝ) ∧
    (∀ m : ℕ, 0 < m → m ≤ 3 →
      Real.logb 2 (m : ℝ) ∉ barreiro_2008_sdc_capacity.interval ∧
      ∀ x ∈ barreiro_2008_sdc_capacity.interval, Real.logb 2 (m : ℝ) < x) ∧
    TestablePrediction.isConsistent (alpha := SDCQuantumMaxTest) := by
  have hbell4 : Quantum.SuperdenseCoding.bellCode.messages = 4 := by
    simp [Quantum.SuperdenseCoding.bellCode]
  refine ⟨hbell4, ?_, ?_, sdcQuantumMaxTest_consistent⟩
  · rw [hbell4]
    push_cast
    rw [log2_four_eq_two, sdc_quantum_theoretical_maximum_value]
  · intro m hpos hm3
    have hlog : Real.logb 2 (m : ℝ) ≤ Real.logb 2 3 :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast hpos : (0 : ℝ) < m) (by exact_mod_cast hm3 : (m : ℝ) ≤ 3)
    have hlt : ∀ x ∈ barreiro_2008_sdc_capacity.interval, Real.logb 2 (m : ℝ) < x := by
      intro x hx
      rw [Measurement.interval, Set.mem_Icc] at hx
      simp only [barreiro_2008_sdc_capacity] at hx
      push_cast at hx
      linarith [hlog, sdc_log2_three_bracket.2, hx.1]
    refine ⟨fun hmem => lt_irrefl _ (hlt _ hmem), hlt⟩

theorem sdc_w19_linear_optics_to_quantum_max_interpolation_matches_derived :
    ((barreiro_2008_sdc_capacity.value : ℝ) - (sdc_linear_optics_classical_bound.value : ℝ)) /
      ((sdc_quantum_theoretical_maximum.value : ℝ) -
        (sdc_linear_optics_classical_bound.value : ℝ)) = 9 / 83 ∧
    ((sdc_quantum_theoretical_maximum.value : ℝ) - (barreiro_2008_sdc_capacity.value : ℝ)) /
      ((sdc_quantum_theoretical_maximum.value : ℝ) -
        (sdc_linear_optics_classical_bound.value : ℝ)) = 74 / 83 ∧
    (∀ x ∈ barreiro_2008_sdc_capacity.interval,
      x - (sdc_linear_optics_classical_bound.value : ℝ) ∈
        Set.Icc (39 / 1000 : ℝ) (51 / 1000)) ∧
    barreiro_2008_sdc_capacity.consistentWith (Set.Icc (1624 / 1000 : ℝ) (1636 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) := by
  refine ⟨by norm_num [barreiro_2008_sdc_capacity, sdc_linear_optics_classical_bound,
      sdc_quantum_theoretical_maximum],
    by norm_num [barreiro_2008_sdc_capacity, sdc_linear_optics_classical_bound,
      sdc_quantum_theoretical_maximum],
    ?_, ?_, barreiro2008SDCTest_consistent⟩
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [barreiro_2008_sdc_capacity, sdc_linear_optics_classical_bound] at hx ⊢
    push_cast at hx ⊢
    rw [Set.mem_Icc]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [barreiro_2008_sdc_capacity]

theorem sdc_w19_bell_density_purity_and_trace_sum_matches_derived :
    (∀ s : Fin 4,
      (Quantum.SuperdenseCoding.bellDensity s *
        Quantum.SuperdenseCoding.bellDensity s).trace.re = 1) ∧
    (∑ a : Fin Quantum.SuperdenseCoding.bellCode.messages,
      (Quantum.SuperdenseCoding.bellCode.decoding a *
        Quantum.SuperdenseCoding.bellCode.encoding a).trace.re) = 4 ∧
    Real.logb 2 (∑ a : Fin Quantum.SuperdenseCoding.bellCode.messages,
      (Quantum.SuperdenseCoding.bellCode.decoding a *
        Quantum.SuperdenseCoding.bellCode.encoding a).trace.re) =
      (sdc_quantum_theoretical_maximum.value : ℝ) ∧
    sdc_linear_optics_classical_bound.consistentWith (Set.Icc (1584 / 1000 : ℝ) (1586 / 1000)) ∧
    sdc_quantum_theoretical_maximum.consistentWith (Set.Icc (2 : ℝ) 2) := by
  have hsum :
      (∑ a : Fin Quantum.SuperdenseCoding.bellCode.messages,
        (Quantum.SuperdenseCoding.bellCode.decoding a *
          Quantum.SuperdenseCoding.bellCode.encoding a).trace.re) = 4 := by
    simp only [Quantum.SuperdenseCoding.bellCode_perfect, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    simp [Quantum.SuperdenseCoding.bellCode]
  refine ⟨fun s => by simpa using Quantum.SuperdenseCoding.bell_decoding_probability s s,
    hsum, ?_, ?_, sdcQuantumMaxTest_consistent⟩
  · rw [hsum, log2_four_eq_two, sdc_quantum_theoretical_maximum_value]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [sdc_linear_optics_classical_bound]

theorem sdc_w23_log2_six_decomposition_and_barreiro_quantum_headroom_band_matches_derived :
    Real.logb 2 6 = 1 + Real.logb 2 3 ∧
    Real.logb 2 12 = (sdc_quantum_theoretical_maximum.value : ℝ) + Real.logb 2 3 ∧
    (∀ x ∈ barreiro_2008_sdc_capacity.interval,
      (sdc_quantum_theoretical_maximum.value : ℝ) - x ∈
        Set.Icc (364 / 1000 : ℝ) (376 / 1000)) ∧
    barreiro_2008_sdc_capacity.consistentWith (Set.Icc (1624 / 1000 : ℝ) (1636 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) := by
  refine ⟨?_, ?_, ?_, ?_, barreiro2008SDCTest_consistent⟩
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  · rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      log2_four_eq_two, sdc_quantum_theoretical_maximum_value]
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [barreiro_2008_sdc_capacity, sdc_quantum_theoretical_maximum] at hx ⊢
    push_cast at hx ⊢
    rw [Set.mem_Icc]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [barreiro_2008_sdc_capacity]

theorem sdc_w23_linear_optics_convergent_inclusion_and_bell_row_sums_matches_derived :
    Real.logb 2 3 ∈ Set.Icc (198 / 125 : ℝ) (65 / 41) ∧
    Set.Icc (198 / 125 : ℝ) (65 / 41) ⊆ sdc_linear_optics_classical_bound.interval ∧
    (∀ s : Fin 4,
      (∑ t : Fin 4,
        (Quantum.SuperdenseCoding.bellDensity s *
          Quantum.SuperdenseCoding.bellDensity t).trace.re) = 1) ∧
    sdc_linear_optics_classical_bound.consistentWith (Set.Icc (1584 / 1000 : ℝ) (1586 / 1000)) ∧
    sdc_quantum_theoretical_maximum.consistentWith (Set.Icc (2 : ℝ) 2) := by
  have h15 := sdc_w15_convergent_log3_sandwich_and_barreiro_ratio_matches_derived
  refine ⟨⟨le_of_lt h15.1, le_of_lt h15.2.1⟩, ?_, ?_, ?_, sdcQuantumMaxTest_consistent⟩
  · intro x hx
    rw [Set.mem_Icc] at hx
    rw [Measurement.interval, Set.mem_Icc]
    simp only [sdc_linear_optics_classical_bound]
    push_cast
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro s
    simp [Quantum.SuperdenseCoding.bell_decoding_probability]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [sdc_linear_optics_classical_bound]

theorem sdc_w27_log2_nine_and_twentyfour_decompositions_and_barreiro_ratio_band_matches_derived :
    Real.logb 2 9 = 2 * Real.logb 2 3 ∧
    Real.logb 2 24 = 3 + Real.logb 2 3 ∧
    (∀ x ∈ barreiro_2008_sdc_capacity.interval,
      x / (sdc_quantum_theoretical_maximum.value : ℝ) ∈
        Set.Icc (203 / 250 : ℝ) (409 / 500)) ∧
    barreiro_2008_sdc_capacity.consistentWith (Set.Icc (1624 / 1000 : ℝ) (1636 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) := by
  have h23 := sdc_w23_log2_six_decomposition_and_barreiro_quantum_headroom_band_matches_derived
  refine ⟨?_, ?_, ?_, h23.2.2.2.1, barreiro2008SDCTest_consistent⟩
  · rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num)]
    ring
  · rw [show (24 : ℝ) = 2 * 12 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num), h23.2.1, sdc_quantum_theoretical_maximum_value]
    ring
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [barreiro_2008_sdc_capacity, sdc_quantum_theoretical_maximum] at hx ⊢
    push_cast at hx ⊢
    rw [Set.mem_Icc]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem sdc_w27_linear_optics_to_barreiro_gap_band_and_bell_off_diagonal_orthogonality_matches_derived :
    (∀ l ∈ sdc_linear_optics_classical_bound.interval,
      ∀ b ∈ barreiro_2008_sdc_capacity.interval,
        b - l ∈ Set.Icc (19 / 500 : ℝ) (13 / 250)) ∧
    (∀ s t : Fin 4, s ≠ t →
      (Quantum.SuperdenseCoding.bellDensity s *
        Quantum.SuperdenseCoding.bellDensity t).trace.re = 0) ∧
    sdc_linear_optics_classical_bound.consistentWith (Set.Icc (1584 / 1000 : ℝ) (1586 / 1000)) ∧
    sdc_quantum_theoretical_maximum.consistentWith (Set.Icc (2 : ℝ) 2) := by
  have h23 := sdc_w23_linear_optics_convergent_inclusion_and_bell_row_sums_matches_derived
  refine ⟨?_, ?_, h23.2.2.2.1, sdcQuantumMaxTest_consistent⟩
  · intro l hl b hb
    rw [Measurement.interval, Set.mem_Icc] at hl hb
    simp only [sdc_linear_optics_classical_bound] at hl
    simp only [barreiro_2008_sdc_capacity] at hb
    push_cast at hl hb
    rw [Set.mem_Icc]
    exact ⟨by linarith [hb.1, hl.2], by linarith [hb.2, hl.1]⟩
  · intro s t hst
    rw [Quantum.SuperdenseCoding.bell_decoding_probability s t, if_neg hst]

theorem sdc_w31_log2_eighteen_gap_matches_derived :
    Real.logb 2 18 = 1 + 2 * Real.logb 2 3 ∧
    Real.logb 2 24 - Real.logb 2 6 = (sdc_quantum_theoretical_maximum.value : ℝ) ∧
    (∀ l ∈ sdc_linear_optics_classical_bound.interval,
      ∀ b ∈ barreiro_2008_sdc_capacity.interval,
        l + b ∈ Set.Icc (3208 / 1000 : ℝ) (3222 / 1000)) ∧
    barreiro_2008_sdc_capacity.consistentWith (Set.Icc (1624 / 1000 : ℝ) (1636 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) := by
  have h23 := sdc_w23_log2_six_decomposition_and_barreiro_quantum_headroom_band_matches_derived
  have h27 := sdc_w27_log2_nine_and_twentyfour_decompositions_and_barreiro_ratio_band_matches_derived
  refine ⟨?_, ?_, ?_, h27.2.2.2.1, barreiro2008SDCTest_consistent⟩
  · rw [show (18 : ℝ) = 2 * 9 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num), h27.1]
  · rw [h27.2.1, h23.1, sdc_quantum_theoretical_maximum_value]
    ring
  · intro l hl b hb
    rw [Measurement.interval, Set.mem_Icc] at hl hb
    simp only [sdc_linear_optics_classical_bound] at hl
    simp only [barreiro_2008_sdc_capacity] at hb
    push_cast at hl hb
    rw [Set.mem_Icc]
    exact ⟨by linarith [hl.1, hb.1], by linarith [hl.2, hb.2]⟩

theorem sdc_w31_bell_matrix_sum_matches_derived :
    (∑ s : Fin 4, ∑ t : Fin 4,
      (Quantum.SuperdenseCoding.bellDensity s *
        Quantum.SuperdenseCoding.bellDensity t).trace.re) =
      2 * (sdc_quantum_theoretical_maximum.value : ℝ) ∧
    (∀ l ∈ sdc_linear_optics_classical_bound.interval,
      (sdc_quantum_theoretical_maximum.value : ℝ) - l ∈
        Set.Icc (414 / 1000 : ℝ) (416 / 1000)) ∧
    sdc_linear_optics_classical_bound.consistentWith (Set.Icc (1584 / 1000 : ℝ) (1586 / 1000)) ∧
    sdc_quantum_theoretical_maximum.consistentWith (Set.Icc (2 : ℝ) 2) := by
  have h23 := sdc_w23_linear_optics_convergent_inclusion_and_bell_row_sums_matches_derived
  refine ⟨?_, ?_, h23.2.2.2.1, sdcQuantumMaxTest_consistent⟩
  · simp only [h23.2.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      sdc_quantum_theoretical_maximum_value]
    norm_num
  · intro l hl
    rw [Measurement.interval, Set.mem_Icc] at hl
    simp only [sdc_linear_optics_classical_bound, sdc_quantum_theoretical_maximum] at hl ⊢
    push_cast at hl ⊢
    rw [Set.mem_Icc]
    exact ⟨by linarith [hl.2], by linarith [hl.1]⟩

assert_pure_kernel sdc_s989_local_pauli_encoding_and_five_message_nogo_matches_derived
assert_pure_kernel sdc_s989_entanglement_doubling_and_barreiro_margins_matches_derived
assert_pure_kernel sdc_w15_convergent_log3_sandwich_and_barreiro_ratio_matches_derived
assert_pure_kernel sdc_w15_bell_code_saturation_and_suboptimal_message_gaps_matches_derived
assert_pure_kernel sdc_w19_linear_optics_to_quantum_max_interpolation_matches_derived
assert_pure_kernel sdc_w19_bell_density_purity_and_trace_sum_matches_derived
assert_pure_kernel sdc_w23_log2_six_decomposition_and_barreiro_quantum_headroom_band_matches_derived
assert_pure_kernel sdc_w23_linear_optics_convergent_inclusion_and_bell_row_sums_matches_derived
assert_pure_kernel sdc_w27_log2_nine_and_twentyfour_decompositions_and_barreiro_ratio_band_matches_derived
assert_pure_kernel sdc_w27_linear_optics_to_barreiro_gap_band_and_bell_off_diagonal_orthogonality_matches_derived
assert_pure_kernel sdc_w31_log2_eighteen_gap_matches_derived
assert_pure_kernel sdc_w31_bell_matrix_sum_matches_derived

end PhysProof
