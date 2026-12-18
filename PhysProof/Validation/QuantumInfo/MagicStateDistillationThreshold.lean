import PhysProof.Validation.QuantumInfo.QuantumAlgorithmBenchmarksTest
import PhysProof.Util.AssertPureKernel
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Group.Nat.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Magic State Distillation Threshold — Takes the Bravyi–Kitaev output-error map of the 15-to-1 magic-state distillation protocol, epsOut(ε) = (1 − 15y⁷ + 15y⁸ − y¹⁵)/(2(1 + 15y⁸)) with y = 1 − 2ε (their eq. 36). -/

set_option linter.style.longLine false

namespace PhysProof.MagicStateDistillation

open Filter Topology Set

noncomputable def epsOut (ε : ℝ) : ℝ :=
  (1 - 15 * (1 - 2 * ε) ^ 7 + 15 * (1 - 2 * ε) ^ 8 - (1 - 2 * ε) ^ 15) /
    (2 * (1 + 15 * (1 - 2 * ε) ^ 8))

noncomputable def successProb (ε : ℝ) : ℝ := (1 + 15 * (1 - 2 * ε) ^ 8) / 16

theorem epsOut_denom_pos (ε : ℝ) : 0 < 2 * (1 + 15 * (1 - 2 * ε) ^ 8) := by positivity

theorem successProb_pos (ε : ℝ) : 0 < successProb ε := by
  unfold successProb; positivity

def hammingSyndrome (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => hammingSyndrome m i ^^^ (if m.testBit i then i + 1 else 0)

def bitWeight (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => bitWeight m i + (if m.testBit i then 1 else 0)

theorem hammingSyndrome_congr {m m' : ℕ} :
    ∀ k, (∀ i < k, m.testBit i = m'.testBit i) → hammingSyndrome m k = hammingSyndrome m' k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [hammingSyndrome]
    rw [hammingSyndrome_congr k (fun i hi => h i (by omega)), h k (by omega)]

theorem bitWeight_congr {m m' : ℕ} :
    ∀ k, (∀ i < k, m.testBit i = m'.testBit i) → bitWeight m k = bitWeight m' k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [bitWeight]
    rw [bitWeight_congr k (fun i hi => h i (by omega)), h k (by omega)]

theorem bitWeight_le (m : ℕ) : ∀ k, bitWeight m k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    simp only [bitWeight]
    have := bitWeight_le m k
    split <;> omega

def swSet (k s w : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter (fun m => hammingSyndrome m k = s ∧ bitWeight m k = w)

def countSW : ℕ → ℕ → ℕ → ℕ
  | 0, s, w => if s = 0 ∧ w = 0 then 1 else 0
  | k + 1, s, w =>
    if k + 1 < w then 0
    else countSW k s w + (if w = 0 then 0 else countSW k (s ^^^ (k + 1)) (w - 1))

theorem xor_eq_iff {a b c : ℕ} : a ^^^ b = c ↔ a = c ^^^ b := by
  constructor
  · rintro rfl
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rintro rfl
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem swSet_succ_low (k s w : ℕ) :
    (Finset.range (2 ^ k)).filter
        (fun m => hammingSyndrome m (k + 1) = s ∧ bitWeight m (k + 1) = w) =
      swSet k s w := by
  unfold swSet
  apply Finset.filter_congr
  intro m hm
  have hb : m.testBit k = false := Nat.testBit_lt_two_pow (Finset.mem_range.1 hm)
  simp [hammingSyndrome, bitWeight, hb]

theorem swSet_succ_high (k s w : ℕ) :
    ((Finset.range (2 ^ k)).map (addLeftEmbedding (2 ^ k))).filter
        (fun m => hammingSyndrome m (k + 1) = s ∧ bitWeight m (k + 1) = w) =
      ((swSet k (s ^^^ (k + 1)) (w - 1)).filter (fun _ => w ≠ 0)).map
        (addLeftEmbedding (2 ^ k)) := by
  rw [Finset.filter_map, swSet, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro m hm
  have hlt : m < 2 ^ k := Finset.mem_range.1 hm
  have hb : (2 ^ k + m).testBit k = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; rfl
  have hlow : ∀ i < k, (2 ^ k + m).testBit i = m.testBit i :=
    fun i hi => Nat.testBit_two_pow_add_gt hi m
  simp only [Function.comp, addLeftEmbedding_apply, hammingSyndrome, bitWeight, hb,
    ↓reduceIte]
  rw [hammingSyndrome_congr k hlow, bitWeight_congr k hlow, xor_eq_iff]
  omega

theorem countSW_eq_card : ∀ k s w, countSW k s w = (swSet k s w).card
  | 0, s, w => by
    unfold countSW swSet
    simp only [pow_zero, Finset.range_one]
    by_cases h : s = 0 ∧ w = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [hammingSyndrome, bitWeight]
    · simp only [h, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm
      rw [Finset.mem_singleton] at hm
      subst hm
      simp only [hammingSyndrome, bitWeight]
      omega
  | k + 1, s, w => by
    unfold countSW
    by_cases hw : k + 1 < w
    · simp only [hw, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, swSet, Finset.filter_eq_empty_iff]
      intro m _ h
      have := bitWeight_le m (k + 1)
      omega
    · simp only [hw, ↓reduceIte]
      rw [countSW_eq_card k s w]
      have hsplit : Finset.range (2 ^ (k + 1)) =
          Finset.range (2 ^ k) ∪ (Finset.range (2 ^ k)).map (addLeftEmbedding (2 ^ k)) := by
        rw [← Finset.range_add, pow_succ, mul_two]
      have hdef : swSet (k + 1) s w = (Finset.range (2 ^ (k + 1))).filter
          (fun m => hammingSyndrome m (k + 1) = s ∧ bitWeight m (k + 1) = w) := rfl
      rw [hdef, hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
      · rw [swSet_succ_low, swSet_succ_high, Finset.card_map]
        by_cases hw0 : w = 0
        · subst hw0; simp
        · simp only [hw0, ↓reduceIte]
          rw [countSW_eq_card k _ _]
          congr 1
          rw [Finset.filter_true_of_mem (fun _ _ => hw0)]
      · apply Finset.disjoint_filter_filter
        rw [Finset.disjoint_left]
        intro a ha hb
        rw [Finset.mem_map] at hb
        obtain ⟨b, _, rfl⟩ := hb
        have := Finset.mem_range.1 ha
        simp only [addLeftEmbedding_apply] at this
        omega

def hammingCode : Finset ℕ :=
  (Finset.range (2 ^ 15)).filter (fun m => hammingSyndrome m 15 = 0)

def hammingWeightCount (w : ℕ) : ℕ :=
  (hammingCode.filter (fun m => bitWeight m 15 = w)).card

theorem hammingWeightCount_eq_countSW (w : ℕ) : hammingWeightCount w = countSW 15 0 w := by
  rw [countSW_eq_card, hammingWeightCount, hammingCode, swSet, Finset.filter_filter]

theorem hammingWeightCount_values :
    hammingWeightCount 0 = 1 ∧ hammingWeightCount 1 = 0 ∧ hammingWeightCount 2 = 0 ∧
    hammingWeightCount 3 = 35 ∧ hammingWeightCount 4 = 105 ∧ hammingWeightCount 5 = 168 ∧
    hammingWeightCount 6 = 280 ∧ hammingWeightCount 7 = 435 ∧ hammingWeightCount 8 = 435 ∧
    hammingWeightCount 9 = 280 ∧ hammingWeightCount 10 = 168 ∧ hammingWeightCount 11 = 105 ∧
    hammingWeightCount 12 = 35 ∧ hammingWeightCount 13 = 0 ∧ hammingWeightCount 14 = 0 ∧
    hammingWeightCount 15 = 1 := by
  simp only [hammingWeightCount_eq_countSW]
  decide +kernel

theorem hammingWeightDistribution :
    (List.range 16).map hammingWeightCount =
      [1, 0, 0, 35, 105, 168, 280, 435, 435, 280, 168, 105, 35, 0, 0, 1] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    hammingWeightCount_values
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15]

theorem bitWeight_mem_range (m : ℕ) : bitWeight m 15 ∈ Finset.range 16 :=
  Finset.mem_range.2 (Nat.lt_succ_of_le (bitWeight_le m 15))

theorem sum_hammingCode_by_weight (f : ℕ → ℝ) :
    ∑ m ∈ hammingCode, f (bitWeight m 15) =
      ∑ w ∈ Finset.range 16, (hammingWeightCount w : ℝ) * f w := by
  rw [← Finset.sum_fiberwise_of_maps_to' (fun m _ => bitWeight_mem_range m) f]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

theorem sum_hammingCode_by_weight_explicit (f : ℕ → ℝ) :
    ∑ m ∈ hammingCode, f (bitWeight m 15) =
      f 0 + 35 * f 3 + 105 * f 4 + 168 * f 5 + 280 * f 6 + 435 * f 7 + 435 * f 8 +
        280 * f 9 + 168 * f 10 + 105 * f 11 + 35 * f 12 + f 15 := by
  rw [sum_hammingCode_by_weight]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    hammingWeightCount_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, h13, h14, h15]
  push_cast
  ring

theorem hammingCode_card : (hammingCode.card : ℝ) = 2 ^ 11 := by
  have h := sum_hammingCode_by_weight_explicit (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  norm_num

noncomputable def patternProb (ε : ℝ) (m : ℕ) : ℝ :=
  ε ^ bitWeight m 15 * (1 - ε) ^ (15 - bitWeight m 15)

noncomputable def oddWeightMass (ε : ℝ) : ℝ :=
  35 * ε ^ 3 * (1 - ε) ^ 12 + 168 * ε ^ 5 * (1 - ε) ^ 10 + 435 * ε ^ 7 * (1 - ε) ^ 8 +
    280 * ε ^ 9 * (1 - ε) ^ 6 + 105 * ε ^ 11 * (1 - ε) ^ 4 + ε ^ 15

noncomputable def evenWeightMass (ε : ℝ) : ℝ :=
  (1 - ε) ^ 15 + 105 * ε ^ 4 * (1 - ε) ^ 11 + 280 * ε ^ 6 * (1 - ε) ^ 9 +
    435 * ε ^ 8 * (1 - ε) ^ 7 + 168 * ε ^ 10 * (1 - ε) ^ 5 + 35 * ε ^ 12 * (1 - ε) ^ 3

theorem successProb_eq_code_sum (ε : ℝ) :
    ∑ m ∈ hammingCode, patternProb ε m = successProb ε := by
  have h := sum_hammingCode_by_weight_explicit (fun w => ε ^ w * (1 - ε) ^ (15 - w))
  simp only [patternProb]
  rw [h, successProb]
  norm_num
  ring

theorem oddWeightMass_eq_code_sum (ε : ℝ) :
    ∑ m ∈ hammingCode.filter (fun m => Odd (bitWeight m 15)), patternProb ε m =
      oddWeightMass ε := by
  rw [Finset.sum_filter]
  have h := sum_hammingCode_by_weight_explicit
    (fun w => if Odd w then ε ^ w * (1 - ε) ^ (15 - w) else 0)
  simp only [patternProb]
  rw [h, oddWeightMass]
  simp only [Nat.odd_iff]
  norm_num
  ring

theorem successProb_eq_weightMass (ε : ℝ) :
    successProb ε = evenWeightMass ε + oddWeightMass ε := by
  unfold successProb evenWeightMass oddWeightMass
  ring

theorem epsOut_eq_oddWeightMass_div (ε : ℝ) :
    epsOut ε = oddWeightMass ε / successProb ε := by
  have h := (epsOut_denom_pos ε).ne'
  have h2 := (successProb_pos ε).ne'
  rw [epsOut, div_eq_div_iff h h2]
  unfold successProb oddWeightMass
  ring

theorem epsOut_eq_code_ratio (ε : ℝ) :
    epsOut ε =
      (∑ m ∈ hammingCode.filter (fun m => Odd (bitWeight m 15)), patternProb ε m) /
        ∑ m ∈ hammingCode, patternProb ε m := by
  rw [oddWeightMass_eq_code_sum, successProb_eq_code_sum, epsOut_eq_oddWeightMass_div]

noncomputable def thresholdSextic (z : ℝ) : ℝ :=
  1 + z + z ^ 2 - 14 * z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6

noncomputable def thresholdCubic (w : ℝ) : ℝ := w ^ 3 + w ^ 2 - 2 * w - 16

theorem epsOut_sub_self (ε : ℝ) :
    epsOut ε - ε =
      (1 - 2 * ε) * (1 - (1 - 2 * ε) ^ 2) * thresholdSextic ((1 - 2 * ε) ^ 2) /
        (2 * (1 + 15 * (1 - 2 * ε) ^ 8)) := by
  have h := (epsOut_denom_pos ε).ne'
  rw [epsOut, thresholdSextic, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

theorem epsOut_lt_iff (ε : ℝ) :
    epsOut ε < ε ↔
      (1 - 2 * ε) * (1 - (1 - 2 * ε) ^ 2) * thresholdSextic ((1 - 2 * ε) ^ 2) < 0 := by
  rw [← sub_neg, epsOut_sub_self, div_lt_iff₀ (epsOut_denom_pos ε), zero_mul]

theorem thresholdSextic_eq_cube_mul (z : ℝ) (hz : z ≠ 0) :
    thresholdSextic z = z ^ 3 * thresholdCubic (z + z⁻¹) := by
  rw [thresholdSextic, thresholdCubic]
  field_simp
  ring

theorem thresholdCubic_strictMonoOn : StrictMonoOn thresholdCubic (Ici 1) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  have hfac : thresholdCubic b - thresholdCubic a =
      (b - a) * (a ^ 2 + a * b + b ^ 2 + a + b - 2) := by
    rw [thresholdCubic, thresholdCubic]; ring
  have h2 : 0 < a ^ 2 + a * b + b ^ 2 + a + b - 2 := by nlinarith
  have := mul_pos (sub_pos.2 hab) h2
  linarith

theorem add_inv_strictAntiOn : StrictAntiOn (fun z : ℝ => z + z⁻¹) (Ioc 0 1) := by
  intro s hs t ht hst
  simp only [mem_Ioc] at hs ht
  have hs0 := hs.1
  have ht0 := ht.1
  have hkey : s + s⁻¹ - (t + t⁻¹) = (t - s) * (1 - s * t) / (s * t) := by
    field_simp
    ring
  have hst1 : s * t < 1 := by nlinarith
  have : 0 < (t - s) * (1 - s * t) / (s * t) := by
    apply div_pos
    · exact mul_pos (sub_pos.2 hst) (sub_pos.2 hst1)
    · exact mul_pos hs0 ht0
  show t + t⁻¹ < s + s⁻¹
  linarith

theorem one_le_add_inv {z : ℝ} (hz : 0 < z) : 1 ≤ z + z⁻¹ := by
  have : z + z⁻¹ - 2 = (z - 1) ^ 2 / z := by field_simp; ring
  have : 0 ≤ (z - 1) ^ 2 / z := div_nonneg (sq_nonneg _) hz.le
  linarith

theorem sq_mem_Ioo {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    (1 - 2 * ε) ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hε
  constructor
  · have : 0 < 1 - 2 * ε := by linarith
    positivity
  · have ha : 0 < 1 - 2 * ε := by linarith
    have hb : 1 - 2 * ε < 1 := by linarith
    nlinarith

noncomputable def signFunction (ε : ℝ) : ℝ :=
  thresholdCubic ((1 - 2 * ε) ^ 2 + ((1 - 2 * ε) ^ 2)⁻¹)

theorem signFunction_strictMonoOn : StrictMonoOn signFunction (Ioo 0 (1 / 2)) := by
  intro a ha b hb hab
  have hza := sq_mem_Ioo ha
  have hzb := sq_mem_Ioo hb
  have hlt : (1 - 2 * b) ^ 2 < (1 - 2 * a) ^ 2 := by
    have h1 : 0 < 1 - 2 * b := by linarith [hb.2]
    have h2 : 1 - 2 * b < 1 - 2 * a := by linarith
    nlinarith
  have hw : (1 - 2 * a) ^ 2 + ((1 - 2 * a) ^ 2)⁻¹ < (1 - 2 * b) ^ 2 + ((1 - 2 * b) ^ 2)⁻¹ :=
    add_inv_strictAntiOn ⟨hzb.1, hzb.2.le⟩ ⟨hza.1, hza.2.le⟩ hlt
  exact thresholdCubic_strictMonoOn (one_le_add_inv hza.1) (one_le_add_inv hzb.1) hw

theorem epsOut_sub_self_eq_mul_sign (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    epsOut ε - ε =
      ((1 - 2 * ε) * (1 - (1 - 2 * ε) ^ 2) * ((1 - 2 * ε) ^ 2) ^ 3 /
        (2 * (1 + 15 * (1 - 2 * ε) ^ 8))) * signFunction ε := by
  have hz := sq_mem_Ioo hε
  rw [epsOut_sub_self, thresholdSextic_eq_cube_mul _ hz.1.ne', signFunction]
  ring

theorem prefactor_pos (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < (1 - 2 * ε) * (1 - (1 - 2 * ε) ^ 2) * ((1 - 2 * ε) ^ 2) ^ 3 /
        (2 * (1 + 15 * (1 - 2 * ε) ^ 8)) := by
  have hz := sq_mem_Ioo hε
  have hy : 0 < 1 - 2 * ε := by linarith [hε.2]
  apply div_pos _ (epsOut_denom_pos ε)
  have h1 : 0 < 1 - (1 - 2 * ε) ^ 2 := by linarith [hz.2]
  have h2 : 0 < ((1 - 2 * ε) ^ 2) ^ 3 := pow_pos hz.1 3
  positivity

theorem epsOut_lt_self_iff_sign {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    epsOut ε < ε ↔ signFunction ε < 0 := by
  rw [← sub_neg, epsOut_sub_self_eq_mul_sign ε hε]
  have hp := prefactor_pos ε hε
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg hp.le hc]
  · intro h
    nlinarith [mul_pos hp (neg_pos.2 h)]

theorem self_lt_epsOut_iff_sign {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ε < epsOut ε ↔ 0 < signFunction ε := by
  rw [← sub_pos, epsOut_sub_self_eq_mul_sign ε hε]
  have hp := prefactor_pos ε hε
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg hp.le (neg_nonneg.2 hc)]
  · intro h
    exact mul_pos hp h

theorem epsOut_eq_self_iff_sign {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    epsOut ε = ε ↔ signFunction ε = 0 := by
  rw [← sub_eq_zero, epsOut_sub_self_eq_mul_sign ε hε]
  have hp := prefactor_pos ε hε
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hp.ne'
    · exact h
  · intro h
    rw [h, mul_zero]

noncomputable def sexticInEps (ε : ℝ) : ℝ := thresholdSextic ((1 - 2 * ε) ^ 2)

theorem sexticInEps_lo : sexticInEps (14147 / 100000) < 0 := by
  norm_num [sexticInEps, thresholdSextic]

theorem sexticInEps_hi : 0 < sexticInEps (14149 / 100000) := by
  norm_num [sexticInEps, thresholdSextic]

theorem exists_root_bracket :
    ∃ ε ∈ Icc (14147 / 100000 : ℝ) (14149 / 100000), sexticInEps ε = 0 := by
  have hcont : ContinuousOn sexticInEps (Icc (14147 / 100000 : ℝ) (14149 / 100000)) := by
    apply Continuous.continuousOn
    unfold sexticInEps thresholdSextic
    fun_prop
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (by norm_num) hcont
    ⟨sexticInEps_lo.le, sexticInEps_hi.le⟩
  exact ⟨c, hc, hc0⟩

theorem sexticInEps_eq_zero_iff {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    sexticInEps ε = 0 ↔ signFunction ε = 0 := by
  have hz := sq_mem_Ioo hε
  rw [sexticInEps, thresholdSextic_eq_cube_mul _ hz.1.ne', signFunction]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_pos hz.1 3).ne'
    · exact h
  · intro h
    rw [h, mul_zero]

theorem mem_Ioo_of_mem_bracket {ε : ℝ} (h : ε ∈ Icc (14147 / 100000 : ℝ) (14149 / 100000)) :
    ε ∈ Ioo (0 : ℝ) (1 / 2) :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

theorem exists_fixedPoint : ∃ ε, ε ∈ Ioo (0 : ℝ) (1 / 2) ∧ epsOut ε = ε := by
  obtain ⟨c, hc, hc0⟩ := exists_root_bracket
  have hmem := mem_Ioo_of_mem_bracket hc
  exact ⟨c, hmem, (epsOut_eq_self_iff_sign hmem).2 ((sexticInEps_eq_zero_iff hmem).1 hc0)⟩

theorem fixedPoint_unique {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hb : b ∈ Ioo (0 : ℝ) (1 / 2)) (hfa : epsOut a = a) (hfb : epsOut b = b) : a = b := by
  apply signFunction_strictMonoOn.injOn ha hb
  rw [(epsOut_eq_self_iff_sign ha).1 hfa, (epsOut_eq_self_iff_sign hb).1 hfb]

theorem existsUnique_fixedPoint : ∃! ε, ε ∈ Ioo (0 : ℝ) (1 / 2) ∧ epsOut ε = ε := by
  obtain ⟨c, hc, hfc⟩ := exists_fixedPoint
  exact ⟨c, ⟨hc, hfc⟩, fun b hb => fixedPoint_unique hb.1 hc hb.2 hfc⟩

noncomputable def bkThreshold : ℝ := Classical.choose exists_fixedPoint

theorem bkThreshold_mem_Ioo : bkThreshold ∈ Ioo (0 : ℝ) (1 / 2) :=
  (Classical.choose_spec exists_fixedPoint).1

theorem epsOut_bkThreshold : epsOut bkThreshold = bkThreshold :=
  (Classical.choose_spec exists_fixedPoint).2

theorem eq_bkThreshold_of_fixedPoint {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
    (hf : epsOut ε = ε) : ε = bkThreshold :=
  fixedPoint_unique hε bkThreshold_mem_Ioo hf epsOut_bkThreshold

theorem bkThreshold_mem_of_sign_change {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < 1 / 2)
    (hqa : sexticInEps a ≤ 0) (hqb : 0 ≤ sexticInEps b) : bkThreshold ∈ Icc a b := by
  have hcont : ContinuousOn sexticInEps (Icc a b) := by
    apply Continuous.continuousOn
    unfold sexticInEps thresholdSextic
    fun_prop
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hcont ⟨hqa, hqb⟩
  have hmem : c ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hfc := (epsOut_eq_self_iff_sign hmem).2 ((sexticInEps_eq_zero_iff hmem).1 hc0)
  rw [← eq_bkThreshold_of_fixedPoint hmem hfc]
  exact hc

theorem bkThreshold_mem_Icc : bkThreshold ∈ Icc (14147 / 100000 : ℝ) (14149 / 100000) :=
  bkThreshold_mem_of_sign_change (by norm_num) (by norm_num) (by norm_num)
    sexticInEps_lo.le sexticInEps_hi.le

theorem bkThreshold_mem_Icc_tight :
    bkThreshold ∈ Icc (1414802 / 10000000 : ℝ) (1414803 / 10000000) :=
  bkThreshold_mem_of_sign_change (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [sexticInEps, thresholdSextic]) (by norm_num [sexticInEps, thresholdSextic])

theorem signFunction_bkThreshold : signFunction bkThreshold = 0 :=
  (epsOut_eq_self_iff_sign bkThreshold_mem_Ioo).1 epsOut_bkThreshold

theorem epsOut_lt_self_iff {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    epsOut ε < ε ↔ ε < bkThreshold := by
  rw [epsOut_lt_self_iff_sign hε, ← signFunction_bkThreshold]
  exact signFunction_strictMonoOn.lt_iff_lt hε bkThreshold_mem_Ioo

theorem self_lt_epsOut_iff {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ε < epsOut ε ↔ bkThreshold < ε := by
  rw [self_lt_epsOut_iff_sign hε, ← signFunction_bkThreshold]
  exact signFunction_strictMonoOn.lt_iff_lt bkThreshold_mem_Ioo hε

noncomputable def thresholdRoot : ℝ := (1 - 2 * bkThreshold) ^ 2

theorem thresholdSextic_eq_zero_iff {z : ℝ} (hz : 0 < z) :
    thresholdSextic z = 0 ↔ thresholdCubic (z + z⁻¹) = 0 := by
  rw [thresholdSextic_eq_cube_mul _ hz.ne']
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_pos hz 3).ne'
    · exact h
  · intro h
    rw [h, mul_zero]

theorem existsUnique_sextic_root : ∃! z, z ∈ Ioo (0 : ℝ) 1 ∧ thresholdSextic z = 0 := by
  have hz := sq_mem_Ioo bkThreshold_mem_Ioo
  have hq : thresholdSextic thresholdRoot = 0 :=
    (sexticInEps_eq_zero_iff bkThreshold_mem_Ioo).2 signFunction_bkThreshold
  refine ⟨thresholdRoot, ⟨hz, hq⟩, ?_⟩
  rintro z ⟨hz', hqz⟩
  have h1 := (thresholdSextic_eq_zero_iff hz'.1).1 hqz
  have h2 := (thresholdSextic_eq_zero_iff hz.1).1 hq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hw := add_inv_strictAntiOn ⟨hz'.1, hz'.2.le⟩ ⟨hz.1, hz.2.le⟩ hlt
    have := thresholdCubic_strictMonoOn (one_le_add_inv hz.1) (one_le_add_inv hz'.1) hw
    rw [h1] at this
    exact absurd h2 (ne_of_lt this)
  · have hw := add_inv_strictAntiOn ⟨hz.1, hz.2.le⟩ ⟨hz'.1, hz'.2.le⟩ hgt
    have := thresholdCubic_strictMonoOn (one_le_add_inv hz'.1) (one_le_add_inv hz.1) hw
    rw [h1] at this
    exact absurd h2 (ne_of_gt this)

theorem thresholdRoot_mem_Icc : thresholdRoot ∈ Icc (5141 / 10000 : ℝ) (5142 / 10000) := by
  obtain ⟨h1, h2⟩ := bkThreshold_mem_Icc
  unfold thresholdRoot
  constructor <;> nlinarith

noncomputable def cubeRoot (x : ℝ) : ℝ := x ^ ((3 : ℝ)⁻¹)

theorem cubeRoot_pow_three {x : ℝ} (hx : 0 ≤ x) : cubeRoot x ^ 3 = x := by
  have := Real.rpow_inv_natCast_pow hx (n := 3) (by norm_num)
  simpa [cubeRoot] using this

theorem cubeRoot_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cubeRoot x := Real.rpow_nonneg hx _

theorem cubeRoot_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cubeRoot (x * y) = cubeRoot x * cubeRoot y :=
  Real.mul_rpow hx hy

theorem cubeRoot_of_pow_three {x : ℝ} (hx : 0 ≤ x) : cubeRoot (x ^ 3) = x := by
  have := Real.pow_rpow_inv_natCast hx (n := 3) (by norm_num)
  simpa [cubeRoot] using this

noncomputable def cardanoSum : ℝ :=
  cubeRoot (206 + 3 * Real.sqrt 4677) + cubeRoot (206 - 3 * Real.sqrt 4677)

noncomputable def cardanoW : ℝ := (cardanoSum - 1) / 3

noncomputable def cardanoZ : ℝ := (cardanoW - Real.sqrt (cardanoW ^ 2 - 4)) / 2

noncomputable def cardanoEps : ℝ := (1 - Real.sqrt cardanoZ) / 2

theorem cardanoSum_cubic : cardanoSum ^ 3 = 21 * cardanoSum + 412 := by
  have hr : Real.sqrt 4677 ^ 2 = 4677 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 4677 := Real.sqrt_nonneg _
  have hA : 0 ≤ 206 + 3 * Real.sqrt 4677 := by positivity
  have hB : 0 ≤ 206 - 3 * Real.sqrt 4677 := by nlinarith
  have hu := cubeRoot_pow_three hA
  have hv := cubeRoot_pow_three hB
  have huv : cubeRoot (206 + 3 * Real.sqrt 4677) * cubeRoot (206 - 3 * Real.sqrt 4677) = 7 := by
    rw [← cubeRoot_mul hA hB]
    have : (206 + 3 * Real.sqrt 4677) * (206 - 3 * Real.sqrt 4677) = 7 ^ 3 := by
      nlinarith [hr]
    rw [this, cubeRoot_of_pow_three (by norm_num)]
  unfold cardanoSum
  linear_combination hu + hv +
    3 * (cubeRoot (206 + 3 * Real.sqrt 4677) + cubeRoot (206 - 3 * Real.sqrt 4677)) * huv

theorem seven_lt_cardanoSum : 7 < cardanoSum := by
  have hr0 : 0 ≤ Real.sqrt 4677 := Real.sqrt_nonneg _
  have hr : Real.sqrt 4677 ^ 2 = 4677 := Real.sq_sqrt (by norm_num)
  have hB : 0 ≤ 206 - 3 * Real.sqrt 4677 := by nlinarith
  have h0 : 0 ≤ cardanoSum := add_nonneg (cubeRoot_nonneg (by positivity)) (cubeRoot_nonneg hB)
  have h3 := cardanoSum_cubic
  nlinarith [sq_nonneg cardanoSum, sq_nonneg (cardanoSum - 7)]

theorem two_lt_cardanoW : 2 < cardanoW := by
  unfold cardanoW; linarith [seven_lt_cardanoSum]

theorem thresholdCubic_cardanoW : thresholdCubic cardanoW = 0 := by
  unfold thresholdCubic cardanoW
  linear_combination (1 / 27 : ℝ) * cardanoSum_cubic

theorem cardanoZ_mem_Ioo : cardanoZ ∈ Ioo (0 : ℝ) 1 := by
  have hw := two_lt_cardanoW
  have hpos : 0 ≤ cardanoW ^ 2 - 4 := by nlinarith
  have hr := Real.sq_sqrt hpos
  have hr0 := Real.sqrt_nonneg (cardanoW ^ 2 - 4)
  unfold cardanoZ
  constructor
  · nlinarith
  · nlinarith

theorem cardanoZ_add_inv : cardanoZ + cardanoZ⁻¹ = cardanoW := by
  have hz := cardanoZ_mem_Ioo
  have hw := two_lt_cardanoW
  have hpos : 0 ≤ cardanoW ^ 2 - 4 := by nlinarith
  have hr := Real.sq_sqrt hpos
  have hz0 : cardanoZ ≠ 0 := hz.1.ne'
  field_simp
  unfold cardanoZ at hz0 ⊢
  linear_combination (1 / 4 : ℝ) * hr

theorem thresholdRoot_eq_cardanoZ : thresholdRoot = cardanoZ := by
  have hz := cardanoZ_mem_Ioo
  have hq : thresholdSextic cardanoZ = 0 := by
    rw [thresholdSextic_eq_zero_iff hz.1, cardanoZ_add_inv, thresholdCubic_cardanoW]
  have hroot : thresholdRoot ∈ Ioo (0 : ℝ) 1 ∧ thresholdSextic thresholdRoot = 0 :=
    ⟨sq_mem_Ioo bkThreshold_mem_Ioo,
      (sexticInEps_eq_zero_iff bkThreshold_mem_Ioo).2 signFunction_bkThreshold⟩
  exact existsUnique_sextic_root.unique hroot ⟨hz, hq⟩

theorem bkThreshold_eq_cardanoEps : bkThreshold = cardanoEps := by
  have hy : 0 ≤ 1 - 2 * bkThreshold := by linarith [bkThreshold_mem_Ioo.2]
  have h := thresholdRoot_eq_cardanoZ
  unfold thresholdRoot at h
  unfold cardanoEps
  rw [← h, Real.sqrt_sq hy]
  ring

theorem oddWeightMass_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < oddWeightMass ε := by
  have h1' : 0 < 1 - ε := by linarith
  unfold oddWeightMass
  positivity

theorem epsOut_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < epsOut ε := by
  rw [epsOut_eq_oddWeightMass_div]
  exact div_pos (oddWeightMass_pos h0 h1) (successProb_pos ε)

theorem epsOut_lt_half {ε : ℝ} (h : ε < 1 / 2) : epsOut ε < 1 / 2 := by
  have hy : 0 < 1 - 2 * ε := by linarith
  have hd := epsOut_denom_pos ε
  rw [epsOut, div_lt_iff₀ hd]
  have : 0 < (1 - 2 * ε) ^ 7 := pow_pos hy 7
  have : 0 < (1 - 2 * ε) ^ 15 := pow_pos hy 15
  nlinarith

noncomputable def epsOutRatio (ε : ℝ) : ℝ :=
  (35 * (1 - ε) ^ 12 + 168 * ε ^ 2 * (1 - ε) ^ 10 + 435 * ε ^ 4 * (1 - ε) ^ 8 +
    280 * ε ^ 6 * (1 - ε) ^ 6 + 105 * ε ^ 8 * (1 - ε) ^ 4 + ε ^ 12) / successProb ε

theorem epsOut_eq_cube_mul_ratio (ε : ℝ) : epsOut ε = ε ^ 3 * epsOutRatio ε := by
  rw [epsOut_eq_oddWeightMass_div, epsOutRatio, mul_div_assoc']
  congr 1
  unfold oddWeightMass
  ring

theorem epsOutRatio_zero : epsOutRatio 0 = 35 := by
  norm_num [epsOutRatio, successProb]

theorem continuous_successProb : Continuous successProb := by
  unfold successProb; fun_prop

theorem continuous_epsOutRatio : Continuous epsOutRatio := by
  have hnum : Continuous fun ε : ℝ =>
      35 * (1 - ε) ^ 12 + 168 * ε ^ 2 * (1 - ε) ^ 10 + 435 * ε ^ 4 * (1 - ε) ^ 8 +
        280 * ε ^ 6 * (1 - ε) ^ 6 + 105 * ε ^ 8 * (1 - ε) ^ 4 + ε ^ 12 := by fun_prop
  exact hnum.div continuous_successProb (fun x => (successProb_pos x).ne')

theorem continuous_epsOut : Continuous epsOut := by
  have : epsOut = fun ε => ε ^ 3 * epsOutRatio ε := funext epsOut_eq_cube_mul_ratio
  rw [this]
  exact (continuous_pow 3).mul continuous_epsOutRatio

theorem iterate_mem_below {ε : ℝ} (h0 : 0 < ε) (hε : ε < bkThreshold) (n : ℕ) :
    epsOut^[n] ε ∈ Ioo 0 bkThreshold ∧ epsOut^[n + 1] ε < epsOut^[n] ε := by
  have hT := bkThreshold_mem_Ioo
  induction n with
  | zero =>
    have hm : ε ∈ Ioo (0 : ℝ) (1 / 2) := ⟨h0, by linarith [hT.2]⟩
    refine ⟨⟨h0, hε⟩, ?_⟩
    simp only [Function.iterate_zero, id]
    exact (epsOut_lt_self_iff hm).2 hε
  | succ n ih =>
    obtain ⟨⟨ha, hb⟩, hlt⟩ := ih
    have hpos : 0 < epsOut^[n + 1] ε := by
      rw [Function.iterate_succ_apply']
      exact epsOut_pos ha (by linarith [hT.2])
    have hm : epsOut^[n + 1] ε ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hpos, by linarith [hT.2]⟩
    refine ⟨⟨hpos, by linarith⟩, ?_⟩
    rw [Function.iterate_succ_apply' epsOut (n + 1)]
    exact (epsOut_lt_self_iff hm).2 (by linarith)

theorem iterate_tendsto_zero {ε : ℝ} (h0 : 0 < ε) (hε : ε < bkThreshold) :
    Tendsto (fun n => epsOut^[n] ε) atTop (𝓝 0) := by
  set x : ℕ → ℝ := fun n => epsOut^[n] ε with hx
  have hanti : Antitone x :=
    antitone_nat_of_succ_le (fun n => (iterate_mem_below h0 hε n).2.le)
  have hbdd : BddBelow (range x) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (iterate_mem_below h0 hε n).1.1.le⟩
  have hL := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, x n with hLdef
  have hL0 : 0 ≤ L := le_ciInf (fun n => (iterate_mem_below h0 hε n).1.1.le)
  have hLle : L ≤ ε := ciInf_le hbdd 0
  have hshift : Tendsto (fun n => x (n + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hcomp : Tendsto (fun n => epsOut (x n)) atTop (𝓝 (epsOut L)) :=
    (continuous_epsOut.tendsto L).comp hL
  have hfix : epsOut L = L := by
    refine tendsto_nhds_unique hcomp ?_
    refine hshift.congr (fun n => ?_)
    simp only [hx]
    rw [Function.iterate_succ_apply']
  rcases hL0.lt_or_eq with hpos | hzero
  · exfalso
    have hm : L ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hpos, by linarith [bkThreshold_mem_Ioo.2]⟩
    have := (epsOut_lt_self_iff hm).2 (by linarith)
    linarith
  · rw [hzero]; exact hL

theorem iterate_mem_above {ε : ℝ} (hε : bkThreshold < ε) (h1 : ε < 1 / 2) (n : ℕ) :
    epsOut^[n] ε ∈ Ioo bkThreshold (1 / 2) ∧ epsOut^[n] ε < epsOut^[n + 1] ε := by
  have hT := bkThreshold_mem_Ioo
  induction n with
  | zero =>
    have hm : ε ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hT.1], h1⟩
    refine ⟨⟨hε, h1⟩, ?_⟩
    simp only [Function.iterate_zero, id]
    exact (self_lt_epsOut_iff hm).2 hε
  | succ n ih =>
    obtain ⟨⟨ha, hb⟩, hlt⟩ := ih
    have hhalf : epsOut^[n + 1] ε < 1 / 2 := by
      rw [Function.iterate_succ_apply']
      exact epsOut_lt_half hb
    have hm : epsOut^[n + 1] ε ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hT.1], hhalf⟩
    refine ⟨⟨by linarith, hhalf⟩, ?_⟩
    rw [Function.iterate_succ_apply' epsOut (n + 1)]
    exact (self_lt_epsOut_iff hm).2 (by linarith)

theorem iterate_tendsto_half {ε : ℝ} (hε : bkThreshold < ε) (h1 : ε < 1 / 2) :
    Tendsto (fun n => epsOut^[n] ε) atTop (𝓝 (1 / 2)) := by
  set x : ℕ → ℝ := fun n => epsOut^[n] ε with hx
  have hmono : Monotone x :=
    monotone_nat_of_le_succ (fun n => (iterate_mem_above hε h1 n).2.le)
  have hbdd : BddAbove (range x) :=
    ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact (iterate_mem_above hε h1 n).1.2.le⟩
  have hL := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, x n with hLdef
  have hLhalf : L ≤ 1 / 2 := ciSup_le (fun n => (iterate_mem_above hε h1 n).1.2.le)
  have hLge : ε ≤ L := le_ciSup hbdd 0
  have hshift : Tendsto (fun n => x (n + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hcomp : Tendsto (fun n => epsOut (x n)) atTop (𝓝 (epsOut L)) :=
    (continuous_epsOut.tendsto L).comp hL
  have hfix : epsOut L = L := by
    refine tendsto_nhds_unique hcomp ?_
    refine hshift.congr (fun n => ?_)
    simp only [hx]
    rw [Function.iterate_succ_apply']
  rcases hLhalf.lt_or_eq with hlt | heq
  · exfalso
    have hm : L ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [bkThreshold_mem_Ioo.1], hlt⟩
    have := (self_lt_epsOut_iff hm).2 (by linarith)
    linarith
  · rw [← heq]; exact hL

theorem iterate_bkThreshold (n : ℕ) : epsOut^[n] bkThreshold = bkThreshold :=
  Function.iterate_fixed epsOut_bkThreshold n

theorem iterate_tendsto_zero_iff {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun n => epsOut^[n] ε) atTop (𝓝 0) ↔ ε < bkThreshold := by
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    rcases hc.lt_or_eq with hlt | heq
    · have := tendsto_nhds_unique h (iterate_tendsto_half hlt hε.2)
      norm_num at this
    · subst heq
      have hconst : Tendsto (fun n => epsOut^[n] bkThreshold) atTop (𝓝 bkThreshold) := by
        simp only [iterate_bkThreshold]; exact tendsto_const_nhds
      have := tendsto_nhds_unique h hconst
      linarith [bkThreshold_mem_Ioo.1]
  · exact iterate_tendsto_zero hε.1

theorem tendsto_epsOut_div_leadingOrder :
    Tendsto (fun ε => epsOut ε / qalgo_bk15to1OutputError ε) (𝓝[≠] 0) (𝓝 1) := by
  have hlim : Tendsto (fun ε => epsOutRatio ε / 35) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have := (continuous_epsOutRatio.div_const 35).tendsto 0
    simpa [epsOutRatio_zero] using this
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  rw [epsOut_eq_cube_mul_ratio, qalgo_bk15to1OutputError]
  field_simp

theorem magicStateErrorRateThreshold_real :
    (magicStateErrorRateThreshold : ℝ) = 1415 / 10000 := by
  simp only [magicStateErrorRateThreshold]; push_cast; norm_num

theorem bkThreshold_near_literal :
    |bkThreshold - (magicStateErrorRateThreshold : ℝ)| < 5 / 100000 := by
  obtain ⟨h1, h2⟩ := bkThreshold_mem_Icc
  rw [magicStateErrorRateThreshold_real, abs_lt]
  constructor <;> linarith

theorem bkThreshold_lt_literal : bkThreshold < (magicStateErrorRateThreshold : ℝ) := by
  rw [magicStateErrorRateThreshold_real]
  linarith [bkThreshold_mem_Icc.2]

theorem literal_sub_bkThreshold_mem :
    (magicStateErrorRateThreshold : ℝ) - bkThreshold ∈ Icc (197 / 10000000 : ℝ) (198 / 10000000) := by
  obtain ⟨h1, h2⟩ := bkThreshold_mem_Icc_tight
  rw [magicStateErrorRateThreshold_real]
  constructor <;> linarith

theorem literal_does_not_distill :
    (magicStateErrorRateThreshold : ℝ) < epsOut (magicStateErrorRateThreshold : ℝ) := by
  rw [magicStateErrorRateThreshold_real]
  norm_num [epsOut]

theorem fidelityThreshold_mem :
    1 - bkThreshold ∈ Icc (8585197 / 10000000 : ℝ) (8585198 / 10000000) := by
  obtain ⟨h1, h2⟩ := bkThreshold_mem_Icc_tight
  constructor <;> linarith

theorem node_band_edge_lt_fidelityThreshold : (8585 / 10000 : ℝ) < 1 - bkThreshold := by
  linarith [bkThreshold_mem_Icc.2]

theorem derived_band_subset_node_band :
    Icc (1 - bkThreshold) 1 ⊆
      TestablePrediction.theoreticalBound (alpha := MagicStateFidelityTest) := by
  change Icc (1 - bkThreshold) 1 ⊆ Icc ((8585 : ℝ) / 10000) 1
  exact Icc_subset_Icc node_band_edge_lt_fidelityThreshold.le le_rfl

theorem magic_state_input_fidelity_consistent_derived :
    magic_state_input_fidelity.consistentWith (Icc (1 - bkThreshold) 1) := by
  rw [Measurement.consistentWith_Icc_iff]
  have h1 := bkThreshold_mem_Icc.1
  constructor
  · simp only [magic_state_input_fidelity]
    push_cast
    linarith
  · simp only [magic_state_input_fidelity]
    norm_num

theorem worst_case_input_distills :
    epsOut (1 - ((magic_state_input_fidelity.value : ℝ) - magic_state_input_fidelity.uncertainty)) <
      1 - ((magic_state_input_fidelity.value : ℝ) - magic_state_input_fidelity.uncertainty) := by
  have h : 1 - ((magic_state_input_fidelity.value : ℝ) - magic_state_input_fidelity.uncertainty) =
      6 / 100 := by
    simp only [magic_state_input_fidelity]; push_cast; norm_num
  rw [h]
  have hmem : (6 / 100 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  exact (epsOut_lt_self_iff hmem).2 (by linarith [bkThreshold_mem_Icc.1])

theorem ye2023_quoted_threshold_near : |(1 - bkThreshold) - 859 / 1000| < 5 / 10000 := by
  obtain ⟨h1, h2⟩ := bkThreshold_mem_Icc
  rw [abs_lt]
  constructor <;> linarith

theorem ye2023_quoted_threshold_not_four_digits :
    ¬ |(1 - bkThreshold) - 859 / 1000| < 48 / 100000 := by
  obtain ⟨h1, h2⟩ := bkThreshold_mem_Icc_tight
  rw [abs_lt, not_and_or, not_lt, not_lt]
  left
  linarith

theorem ye2023_Htype_intervals_in_derived_band :
    Icc ((8771 - 9) / 10000 : ℝ) ((8771 + 9) / 10000) ⊆ Icc (1 - bkThreshold) 1 ∧
      Icc ((9090 - 9) / 10000 : ℝ) ((9090 + 9) / 10000) ⊆ Icc (1 - bkThreshold) 1 := by
  obtain ⟨h1, _⟩ := bkThreshold_mem_Icc
  constructor <;> exact Icc_subset_Icc (by linarith) (by norm_num)

theorem ye2023_Htype_intervals_distill {F : ℝ}
    (hF : F ∈ Icc ((8771 - 9) / 10000 : ℝ) ((8771 + 9) / 10000) ∪
      Icc ((9090 - 9) / 10000 : ℝ) ((9090 + 9) / 10000)) :
    epsOut (1 - F) < 1 - F := by
  have hT := bkThreshold_mem_Icc
  have hF' : (8771 - 9) / 10000 ≤ F ∧ F ≤ (9090 + 9) / 10000 := by
    rcases hF with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
  have hmem : 1 - F ∈ Ioo (0 : ℝ) (1 / 2) := by constructor <;> linarith [hF'.1, hF'.2]
  exact (epsOut_lt_self_iff hmem).2 (by linarith [hT.1, hF'.1])

theorem node_record_interval_misses_ye2023_values :
    ∀ F ∈ Icc ((8771 - 9) / 10000 : ℝ) ((8771 + 9) / 10000) ∪
        Icc ((9090 - 9) / 10000 : ℝ) ((9090 + 9) / 10000) ∪
        Icc ((8890 - 10) / 10000 : ℝ) ((8890 + 10) / 10000),
      F ∉ magic_state_input_fidelity.interval := by
  intro F hF hmem
  have hlo : ((magic_state_input_fidelity.value : ℝ) - magic_state_input_fidelity.uncertainty) ≤ F :=
    hmem.1
  have hrec : ((magic_state_input_fidelity.value : ℝ) - magic_state_input_fidelity.uncertainty) =
      94 / 100 := by
    simp only [magic_state_input_fidelity]; push_cast; norm_num
  rw [hrec] at hlo
  rcases hF with (⟨_, hb⟩ | ⟨_, hb⟩) | ⟨_, hb⟩ <;> linarith

theorem leadingOrder_fixedPoint :
    qalgo_bk15to1OutputError (1 / Real.sqrt 35) = 1 / Real.sqrt 35 := by
  have hs : Real.sqrt 35 ^ 2 = 35 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 35 := Real.sqrt_pos.2 (by norm_num)
  unfold qalgo_bk15to1OutputError
  field_simp
  linarith [hs]

theorem bkThreshold_lt_leadingOrder_fixedPoint : bkThreshold + 1 / 40 < 1 / Real.sqrt 35 := by
  have hlt : Real.sqrt 35 < 6 := by
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 35 := Real.sqrt_pos.2 (by norm_num)
  have : (1 : ℝ) / 6 < 1 / Real.sqrt 35 := one_div_lt_one_div_of_lt hpos hlt
  linarith [bkThreshold_mem_Icc.2]

theorem leadingOrder_misjudges :
    qalgo_bk15to1OutputError (15 / 100) < 15 / 100 ∧ (15 / 100 : ℝ) < epsOut (15 / 100) := by
  constructor
  · norm_num [qalgo_bk15to1OutputError]
  · norm_num [epsOut]

theorem leadingOrder_criterion_false :
    ¬ ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), (epsOut ε < ε ↔ qalgo_bk15to1OutputError ε < ε) := by
  intro h
  have h1 := (h (15 / 100) (by constructor <;> norm_num)).2 leadingOrder_misjudges.1
  linarith [leadingOrder_misjudges.2]

theorem epsOut_lt_self_iff_needs_range :
    ¬ ∀ ε : ℝ, (epsOut ε < ε ↔ ε < bkThreshold) := by
  intro h
  have hlt : (-1 / 10 : ℝ) < bkThreshold := by linarith [bkThreshold_mem_Icc.1]
  have h1 := (h (-1 / 10)).2 hlt
  have h2 : (-1 / 10 : ℝ) < epsOut (-1 / 10) := by norm_num [epsOut]
  linarith

example : epsOut 0 = 0 ∧ epsOut (1 / 2) = 1 / 2 := by
  constructor <;> norm_num [epsOut]

example : epsOut (1 / 20) = 76663517905351 / 14914016300000000 := by
  norm_num [epsOut]

example : qalgo_bk15to1OutputError (1 / 20) < epsOut (1 / 20) := by
  norm_num [qalgo_bk15to1OutputError, epsOut]

example : successProb 0 = 1 ∧ successProb (1 / 2) = 1 / 16 := by
  constructor <;> norm_num [successProb]

example : thresholdCubic 2 < 0 ∧ 0 < thresholdCubic 3 := by
  constructor <;> norm_num [thresholdCubic]

example : epsOut (1 / 10) < 1 / 10 ∧ (1 / 5 : ℝ) < epsOut (1 / 5) := by
  have hT := bkThreshold_mem_Icc
  constructor
  · exact (epsOut_lt_self_iff (by constructor <;> norm_num)).2 (by linarith [hT.1])
  · exact (self_lt_epsOut_iff (by constructor <;> norm_num)).2 (by linarith [hT.2])

assert_pure_kernel hammingSyndrome_congr
assert_pure_kernel bitWeight_congr
assert_pure_kernel bitWeight_le
assert_pure_kernel xor_eq_iff
assert_pure_kernel swSet_succ_low
assert_pure_kernel swSet_succ_high
assert_pure_kernel countSW_eq_card
assert_pure_kernel hammingWeightCount_eq_countSW
assert_pure_kernel hammingWeightCount_values
assert_pure_kernel hammingWeightDistribution
assert_pure_kernel sum_hammingCode_by_weight
assert_pure_kernel sum_hammingCode_by_weight_explicit
assert_pure_kernel hammingCode_card
assert_pure_kernel successProb_eq_code_sum
assert_pure_kernel oddWeightMass_eq_code_sum
assert_pure_kernel successProb_eq_weightMass
assert_pure_kernel epsOut_eq_oddWeightMass_div
assert_pure_kernel epsOut_eq_code_ratio
assert_pure_kernel epsOut_sub_self
assert_pure_kernel epsOut_lt_iff
assert_pure_kernel thresholdSextic_eq_cube_mul
assert_pure_kernel thresholdCubic_strictMonoOn
assert_pure_kernel add_inv_strictAntiOn
assert_pure_kernel signFunction_strictMonoOn
assert_pure_kernel epsOut_lt_self_iff_sign
assert_pure_kernel self_lt_epsOut_iff_sign
assert_pure_kernel epsOut_eq_self_iff_sign
assert_pure_kernel exists_root_bracket
assert_pure_kernel exists_fixedPoint
assert_pure_kernel fixedPoint_unique
assert_pure_kernel existsUnique_fixedPoint
assert_pure_kernel bkThreshold
assert_pure_kernel eq_bkThreshold_of_fixedPoint
assert_pure_kernel bkThreshold_mem_of_sign_change
assert_pure_kernel bkThreshold_mem_Icc
assert_pure_kernel bkThreshold_mem_Icc_tight
assert_pure_kernel epsOut_lt_self_iff
assert_pure_kernel self_lt_epsOut_iff
assert_pure_kernel existsUnique_sextic_root
assert_pure_kernel thresholdRoot_mem_Icc
assert_pure_kernel cardanoSum_cubic
assert_pure_kernel thresholdCubic_cardanoW
assert_pure_kernel cardanoZ_add_inv
assert_pure_kernel thresholdRoot_eq_cardanoZ
assert_pure_kernel bkThreshold_eq_cardanoEps
assert_pure_kernel epsOut_pos
assert_pure_kernel epsOut_lt_half
assert_pure_kernel continuous_epsOut
assert_pure_kernel iterate_tendsto_zero
assert_pure_kernel iterate_tendsto_half
assert_pure_kernel iterate_tendsto_zero_iff
assert_pure_kernel tendsto_epsOut_div_leadingOrder
assert_pure_kernel bkThreshold_near_literal
assert_pure_kernel bkThreshold_lt_literal
assert_pure_kernel literal_sub_bkThreshold_mem
assert_pure_kernel literal_does_not_distill
assert_pure_kernel fidelityThreshold_mem
assert_pure_kernel node_band_edge_lt_fidelityThreshold
assert_pure_kernel derived_band_subset_node_band
assert_pure_kernel magic_state_input_fidelity_consistent_derived
assert_pure_kernel worst_case_input_distills
assert_pure_kernel leadingOrder_fixedPoint
assert_pure_kernel bkThreshold_lt_leadingOrder_fixedPoint
assert_pure_kernel leadingOrder_misjudges
assert_pure_kernel leadingOrder_criterion_false
assert_pure_kernel epsOut_lt_self_iff_needs_range
assert_pure_kernel ye2023_quoted_threshold_near
assert_pure_kernel ye2023_quoted_threshold_not_four_digits
assert_pure_kernel ye2023_Htype_intervals_in_derived_band
assert_pure_kernel ye2023_Htype_intervals_distill
assert_pure_kernel node_record_interval_misses_ye2023_values

assert_pure_kernel bitWeight_mem_range
assert_pure_kernel bkThreshold_mem_Ioo
assert_pure_kernel cardanoZ_mem_Ioo
assert_pure_kernel continuous_epsOutRatio
assert_pure_kernel continuous_successProb
assert_pure_kernel cubeRoot_mul
assert_pure_kernel cubeRoot_nonneg
assert_pure_kernel cubeRoot_of_pow_three
assert_pure_kernel cubeRoot_pow_three
assert_pure_kernel epsOut_bkThreshold
assert_pure_kernel epsOut_denom_pos
assert_pure_kernel epsOut_eq_cube_mul_ratio
assert_pure_kernel epsOutRatio_zero
assert_pure_kernel epsOut_sub_self_eq_mul_sign
assert_pure_kernel iterate_bkThreshold
assert_pure_kernel iterate_mem_above
assert_pure_kernel iterate_mem_below
assert_pure_kernel magicStateErrorRateThreshold_real
assert_pure_kernel mem_Ioo_of_mem_bracket
assert_pure_kernel oddWeightMass_pos
assert_pure_kernel one_le_add_inv
assert_pure_kernel prefactor_pos
assert_pure_kernel seven_lt_cardanoSum
assert_pure_kernel sexticInEps_eq_zero_iff
assert_pure_kernel sexticInEps_hi
assert_pure_kernel sexticInEps_lo
assert_pure_kernel signFunction_bkThreshold
assert_pure_kernel sq_mem_Ioo
assert_pure_kernel successProb_pos
assert_pure_kernel thresholdSextic_eq_zero_iff
assert_pure_kernel two_lt_cardanoW

end PhysProof.MagicStateDistillation
