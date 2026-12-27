import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersSharp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Entropy of three-layer orders — the binary logarithm of the number of full three-layer orders on `n` labelled points is `n² / 4 + 3 n / 2 + o(n)`, against at most `n² / 4 + n` for orders without a three-point chain. -/

namespace PhysProof.Pregeometry.ThreeLayer

open Filter Topology

theorem sharp_exponent_bounds (n : ℕ) :
    (n : ℝ) ^ 2 / 4 + 3 / 2 * n ≤ ((n + ((n + 1) / 2) * ((n + 1 + 1) / 2) : ℕ) : ℝ) ∧
      ((n + ((n + 1) / 2) * ((n + 1 + 1) / 2) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 3 / 2 * n + 1 := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
    push_cast
    constructor <;> nlinarith
  · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1 + 1 + 1) / 2 = q + 1 by omega]
    push_cast
    constructor <;> nlinarith

theorem logb_threeLayerCount_le {n : ℕ} (hn : 23 ≤ n) :
    Real.logb 2 (threeLayerCount n) ≤ (n : ℝ) ^ 2 / 4 + 3 / 2 * n + 1 := by
  obtain ⟨h1, h2⟩ := threeLayerCount_two_sided hn
  have hpos : 0 < threeLayerCount n := by
    rcases Nat.eq_zero_or_pos (threeLayerCount n) with h0 | h0
    · rw [h0, mul_zero] at h2
      exact absurd h2 (Nat.not_le.mpr (by positivity))
    · exact h0
  refine le_trans ?_ (sharp_exponent_bounds n).2
  generalize n + ((n + 1) / 2) * ((n + 1 + 1) / 2) = E at h1
  have h1' : (threeLayerCount n : ℝ) ≤ 2 ^ E := by exact_mod_cast h1
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr hpos) h1'
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h

theorem le_logb_threeLayerCount {n : ℕ} (hn : 23 ≤ n) :
    (n : ℝ) ^ 2 / 4 + 3 / 2 * n - (3 + 2 * Real.logb 2 n) ≤ Real.logb 2 (threeLayerCount n) := by
  obtain ⟨-, h2⟩ := threeLayerCount_two_sided hn
  have hpos : 0 < threeLayerCount n := by
    rcases Nat.eq_zero_or_pos (threeLayerCount n) with h0 | h0
    · rw [h0, mul_zero] at h2
      exact absurd h2 (Nat.not_le.mpr (by positivity))
    · exact h0
  have hE := (sharp_exponent_bounds n).1
  generalize n + ((n + 1) / 2) * ((n + 1 + 1) / 2) = E at h2 hE
  have h3 : 2 * (n + 1) * ((n + 1) / 2 + 1) ≤ 2 ^ 3 * n ^ 2 := by
    have ha : (n + 1) / 2 + 1 ≤ 2 * n := by omega
    have hb : 2 * (n + 1) ≤ 4 * n := by omega
    calc 2 * (n + 1) * ((n + 1) / 2 + 1) ≤ 4 * n * (2 * n) := Nat.mul_le_mul hb ha
      _ = 2 ^ 3 * n ^ 2 := by ring
  have h4 : 2 ^ E ≤ 2 ^ 3 * n ^ 2 * threeLayerCount n := h2.trans (Nat.mul_le_mul_right _ h3)
  have h4' : (2 : ℝ) ^ E ≤ 2 ^ 3 * (n : ℝ) ^ 2 * threeLayerCount n := by exact_mod_cast h4
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hN0 : (threeLayerCount n : ℝ) ≠ 0 := by
    have : threeLayerCount n ≠ 0 := by omega
    exact_mod_cast this
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4'
  rw [Real.logb_mul (by positivity) hN0, Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  linarith

theorem tendsto_logb_div_nat :
    Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop (α := ℕ)).div_const (Real.log 2)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, id_eq, Real.logb]
  ring

theorem threeLayer_entropy_linear_term :
    Tendsto (fun n : ℕ => (Real.logb 2 (threeLayerCount n) - (n : ℝ) ^ 2 / 4) / n) atTop
      (𝓝 (3 / 2)) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlow : Tendsto (fun n : ℕ => (3 / 2 : ℝ) - (3 * (1 / (n : ℝ)) + 2 * (Real.logb 2 n / n)))
      atTop (𝓝 (3 / 2)) := by
    simpa using ((hinv.const_mul 3).add (tendsto_logb_div_nat.const_mul 2)).const_sub (3 / 2 : ℝ)
  have hupp : Tendsto (fun n : ℕ => (3 / 2 : ℝ) + 1 / n) atTop (𝓝 (3 / 2)) := by
    simpa using hinv.const_add (3 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 23] with n hn
    have hp : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    rw [le_div_iff₀ hp]
    have e : ((3 / 2 : ℝ) - (3 * (1 / (n : ℝ)) + 2 * (Real.logb 2 n / n))) * n =
        3 / 2 * n - (3 + 2 * Real.logb 2 n) := by
      field_simp
    rw [e]
    linarith [le_logb_threeLayerCount hn]
  · filter_upwards [eventually_ge_atTop 23] with n hn
    have hp : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hp]
    have e : ((3 / 2 : ℝ) + 1 / n) * n = 3 / 2 * n + 1 := by
      field_simp
    rw [e]
    linarith [logb_threeLayerCount_le hn]

end PhysProof.Pregeometry.ThreeLayer

assert_no_sorry PhysProof.Pregeometry.ThreeLayer.threeLayer_entropy_linear_term
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.threeLayer_entropy_linear_term
