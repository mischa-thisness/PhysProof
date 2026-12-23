import PhysProof.NumberTheory.Pi.NormalWitness

/-! Stoneham Controls — The Stoneham number for the pair (2, 4) has too many binary zeros to be normal. For `b = 1` normality fails by definition; for `c = 1` the series diverges, so its value in Lean is 0. -/

namespace PhysProof.NumberTheory.Pi

open Finset Filter Topology
open scoped BigOperators

theorem isBorelNormal_stoneham_needs_two_le_b :
    ¬ ∀ b c : ℕ, 2 ≤ c → Nat.Coprime b c → IsBorelNormal b (stoneham b c) := by
  intro h
  have := (h 1 2 le_rfl (by norm_num)).1
  omega

theorem isBorelNormal_stoneham_needs_two_le_c :
    ¬ ∀ b c : ℕ, 2 ≤ b → Nat.Coprime b c → IsBorelNormal b (stoneham b c) := by
  intro h
  have h0 : stoneham 2 1 = 0 := by
    unfold stoneham
    refine tsum_eq_zero_of_not_summable fun hs => ?_
    simp [summable_const_iff] at hs
  have hn := (h 2 1 le_rfl (by norm_num)).2 1 le_rfl (fun _ => 1)
  rw [h0] at hn
  have h2 : ∀ N, wordCount 2 0 (fun _ : Fin 1 => (1 : Fin 2)) N = 0 := by
    intro N
    classical
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun n _ hm => ?_)
    have := hm 0
    simp [baseDigit] at this
  simp only [h2, Nat.cast_zero, zero_div] at hn
  have := tendsto_nhds_unique hn tendsto_const_nhds
  norm_num at this

private def place (k : ℕ) : ℕ := 2 * (k + 1) + 4 ^ (k + 1)

private theorem place_add (m k : ℕ) : place m + k ≤ place (m + k) := by
  have : 4 ^ (m + 1) ≤ 4 ^ (m + k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold place
  omega

private theorem place_mono {m n : ℕ} (h : m ≤ n) : place m ≤ place n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_trans (Nat.le_add_right _ _) (place_add m k)

private theorem stoneham_two_four : stoneham 2 4 = ∑' k : ℕ, ((1 : ℝ) / 2) ^ place k := by
  unfold stoneham
  refine tsum_congr fun k => ?_
  have h4 : ((4 : ℕ) : ℝ) ^ (k + 1) = 2 ^ (2 * (k + 1)) := by
    rw [pow_mul]
    norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h4, h2, one_div_pow, place, ← pow_add]

private theorem summable_place : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ place k := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_geometric_two
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  exact le_trans (by omega : k ≤ 2 * (k + 1)) (Nat.le_add_right _ _)

private theorem tail_le (m : ℕ) :
    ∑' k : ℕ, ((1 : ℝ) / 2) ^ place (k + m) ≤ 2 * (1 / 2) ^ place m := by
  have h1 : ∀ k : ℕ, ((1 : ℝ) / 2) ^ place (k + m) ≤ (1 / 2) ^ place m * (1 / 2) ^ k := by
    intro k
    rw [← pow_add]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    rw [add_comm k m]
    exact place_add m k
  have h2 := Summable.tsum_le_tsum h1 ((summable_nat_add_iff m).mpr summable_place)
    (summable_geometric_two.mul_left _)
  rw [tsum_mul_left, tsum_geometric_two] at h2
  linarith

private theorem digit_zero (K n : ℕ) (h1 : place K ≤ n) (h2 : n < 4 ^ (K + 2)) :
    baseDigit 2 (stoneham 2 4) n = 0 := by
  have hsplit := summable_place.sum_add_tsum_nat_add (K + 1)
  have hm : (2 : ℝ) ^ n * ∑ k ∈ range (K + 1), ((1 : ℝ) / 2) ^ place k =
      ((∑ k ∈ range (K + 1), 2 ^ (n - place k) : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : place k ≤ n := le_trans (place_mono (by have := Finset.mem_range.mp hk; omega)) h1
    rw [one_div_pow, mul_one_div, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hk']
  have h3 : n + 3 ≤ place (K + 1) := by
    have : 4 ^ (K + 1 + 1) = 4 ^ (K + 2) := rfl
    unfold place
    omega
  have ht0 : 0 ≤ (2 : ℝ) ^ n * ∑' k : ℕ, ((1 : ℝ) / 2) ^ place (k + (K + 1)) :=
    mul_nonneg (by positivity) (tsum_nonneg fun k => by positivity)
  have ht1 : (2 : ℝ) ^ n * ∑' k : ℕ, ((1 : ℝ) / 2) ^ place (k + (K + 1)) < 1 / 2 := by
    have h4 : ((1 : ℝ) / 2) ^ place (K + 1) ≤ (1 / 2) ^ (n + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
    have h5 : (2 : ℝ) ^ n * (1 / 2) ^ (n + 3) = 1 / 8 := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    have h6 : (0 : ℝ) < 2 ^ n := by positivity
    have h7 := mul_le_mul_of_nonneg_left ((tail_le (K + 1)).trans
      (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 2))) h6.le
    linarith
  have hx : ((2 : ℕ) : ℝ) ^ n * stoneham 2 4 =
      ((∑ k ∈ range (K + 1), 2 ^ (n - place k) : ℕ) : ℝ) +
        (2 : ℝ) ^ n * ∑' k : ℕ, ((1 : ℝ) / 2) ^ place (k + (K + 1)) := by
    rw [stoneham_two_four, ← hsplit, ← hm]
    push_cast
    ring
  unfold baseDigit
  rw [hx, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨ht0, by linarith⟩]
  refine Nat.floor_eq_zero.mpr ?_
  push_cast
  linarith

theorem isBorelNormal_stoneham_needs_coprime :
    ¬ ∀ b c : ℕ, 2 ≤ b → 2 ≤ c → IsBorelNormal b (stoneham b c) := by
  intro h
  have hn := (h 2 4 le_rfl (by norm_num)).2 1 le_rfl (fun _ => 0)
  have hsub : Tendsto (fun K : ℕ => 4 ^ (K + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 2)
  have h2 := hn.comp hsub
  have h3 : ∀ K : ℕ, (5 / 8 : ℝ) ≤ ((fun N : ℕ =>
      (wordCount 2 (stoneham 2 4) (fun _ : Fin 1 => (0 : Fin 2)) N : ℝ) / (N : ℝ)) ∘
        fun K : ℕ => 4 ^ (K + 2)) K := by
    intro K
    have hc : 4 ^ (K + 2) - place K ≤
        wordCount 2 (stoneham 2 4) (fun _ : Fin 1 => (0 : Fin 2)) (4 ^ (K + 2)) := by
      classical
      unfold wordCount
      rw [← Nat.card_Ico]
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.2, fun i => ?_⟩
      have hi : i.1 = 0 := by omega
      rw [hi, Nat.add_zero, digit_zero K n hn.1 hn.2]
      rfl
    have hK : K + 1 ≤ 4 ^ K := Nat.lt_pow_self (by norm_num)
    have hp : place K * 8 ≤ 3 * 4 ^ (K + 2) := by
      have e1 : 4 ^ (K + 1) = 4 * 4 ^ K := by ring
      have e2 : 4 ^ (K + 2) = 16 * 4 ^ K := by ring
      unfold place
      omega
    have h5 : 5 * 4 ^ (K + 2) ≤
        8 * wordCount 2 (stoneham 2 4) (fun _ : Fin 1 => (0 : Fin 2)) (4 ^ (K + 2)) := by omega
    have h6 : (5 : ℝ) * ((4 ^ (K + 2) : ℕ) : ℝ) ≤
        8 * (wordCount 2 (stoneham 2 4) (fun _ : Fin 1 => (0 : Fin 2)) (4 ^ (K + 2)) : ℝ) := by
      exact_mod_cast h5
    have h7 : (0 : ℝ) < ((4 ^ (K + 2) : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [le_div_iff₀ h7]
    linarith
  have h4 := ge_of_tendsto' h2 h3
  norm_num at h4

assert_pure_kernel isBorelNormal_stoneham_needs_two_le_b
assert_pure_kernel isBorelNormal_stoneham_needs_two_le_c
assert_pure_kernel isBorelNormal_stoneham_needs_coprime

end PhysProof.NumberTheory.Pi
