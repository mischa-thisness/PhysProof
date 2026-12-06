import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Starvation Bound (identification is counting) — The counting content of Tegmark's "intelligence through starvation". -/

set_option linter.style.longLine false

namespace PhysProof.Interpretability

theorem identification_lower_bound {H : Type} [Fintype H] (k : ℕ)
    (learn : (Fin k → Bool) → H) (hs : Function.Surjective learn) :
    Fintype.card H ≤ 2 ^ k := by
  have h := Fintype.card_le_of_surjective learn hs
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

theorem identification_bits {H : Type} [Fintype H] (k : ℕ)
    (learn : (Fin k → Bool) → H) (hs : Function.Surjective learn) :
    Nat.log 2 (Fintype.card H) ≤ k :=
  (Nat.log_mono_right (identification_lower_bound k learn hs)).trans_eq
    (Nat.log_pow one_lt_two k)

theorem function_identification_bits (n d k : ℕ) (hn : n ≠ 0)
    (learn : (Fin k → Bool) → (Fin d → Fin n)) (hs : Function.Surjective learn) :
    d * Nat.log 2 n ≤ k := by
  have h : n ^ d ≤ 2 ^ k := by
    have := identification_lower_bound k learn hs
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  have h2 : 2 ^ (d * Nat.log 2 n) ≤ n ^ d := by
    rw [mul_comm d, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn) d
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (h2.trans h)

theorem table_identification_bits (n k : ℕ) (hn : n ≠ 0)
    (learn : (Fin k → Bool) → (Fin n → Fin n → Fin n)) (hs : Function.Surjective learn) :
    n * n * Nat.log 2 n ≤ k := by
  have h : n ^ (n * n) ≤ 2 ^ k := by
    have := identification_lower_bound k learn hs
    simpa [Fintype.card_fun, Fintype.card_fin, ← pow_mul] using this
  have h2 : 2 ^ (n * n * Nat.log 2 n) ≤ n ^ (n * n) := by
    rw [mul_comm (n * n), pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn) (n * n)
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (h2.trans h)

def genericRelationBits (n : ℕ) : ℕ := n * n

def symmetricRelationBits (n : ℕ) : ℕ := n * (n + 1) / 2

def reflexiveRelationBits (n : ℕ) : ℕ := n * (n - 1)

def equivalenceBits (n k : ℕ) : ℕ := n * Nat.clog 2 k

def totalOrderBits (n : ℕ) : ℕ := Nat.clog 2 (Nat.factorial n)

def completeBipartiteBits (n : ℕ) : ℕ := n

def treeBits (n d : ℕ) : ℕ := n * Nat.clog 2 d

def tableBits (n : ℕ) : ℕ := n * n * Nat.clog 2 n

def circleBits (n : ℕ) : ℕ := n * Nat.clog 2 n

theorem goldilocks_window (n : ℕ) (hn : 2 ≤ n) : circleBits n < tableBits n := by
  unfold circleBits tableBits
  have hc : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
  have hnn : n < n * n := by nlinarith
  exact (Nat.mul_lt_mul_right hc).mpr hnn

theorem goldilocks_width (n : ℕ) :
    tableBits n = circleBits n + n * (n - 1) * Nat.clog 2 n := by
  unfold tableBits circleBits
  rw [Nat.mul_sub_one, ← add_mul, Nat.add_sub_of_le (Nat.le_mul_self n)]

theorem goldilocks_width_sub (n : ℕ) :
    tableBits n - circleBits n = n * (n - 1) * Nat.clog 2 n := by
  rw [goldilocks_width]
  exact Nat.add_sub_cancel_left _ _

theorem circleBits_le_tableBits (n : ℕ) : circleBits n ≤ tableBits n := by
  rw [goldilocks_width]
  exact Nat.le_add_right _ _

theorem symmetricRelationBits_le (n : ℕ) : symmetricRelationBits n ≤ genericRelationBits n := by
  unfold symmetricRelationBits genericRelationBits
  apply Nat.div_le_of_le_mul
  have := Nat.le_mul_self n
  nlinarith

theorem reflexiveRelationBits_le (n : ℕ) : reflexiveRelationBits n ≤ genericRelationBits n :=
  Nat.mul_le_mul_left n (Nat.sub_le n 1)

theorem totalOrderBits_le_circleBits (n : ℕ) : totalOrderBits n ≤ circleBits n := by
  unfold totalOrderBits circleBits
  rw [Nat.clog_le_iff_le_pow one_lt_two, mul_comm n, pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) n)

noncomputable def revealedFraction (b : ℝ) (m : ℕ) : ℝ := 1 - (1 - 1 / b) ^ m

theorem revealedFraction_zero (b : ℝ) : revealedFraction b 0 = 0 := by
  simp [revealedFraction]

theorem revealedFraction_one (b : ℝ) : revealedFraction b 1 = 1 / b := by
  unfold revealedFraction
  ring

theorem revealedFraction_lt_one (b : ℝ) (hb : 1 < b) (m : ℕ) : revealedFraction b m < 1 := by
  unfold revealedFraction
  have h0 : 0 < 1 - 1 / b := by
    have : 1 / b < 1 := by rw [div_lt_one (by linarith)]; exact hb
    linarith
  have := pow_pos h0 m
  linarith

theorem revealedFraction_mono (b : ℝ) (hb : 1 ≤ b) : Monotone (revealedFraction b) := by
  intro m n hmn
  unfold revealedFraction
  have hb0 : 0 < b := by linarith
  have h0 : 0 ≤ 1 - 1 / b := by
    have : 1 / b ≤ 1 := by rw [div_le_one hb0]; exact hb
    linarith
  have h1 : 1 - 1 / b ≤ 1 := by
    have : 0 ≤ 1 / b := by positivity
    linarith
  have := pow_le_pow_of_le_one h0 h1 hmn
  linarith

theorem revealedFraction_tendsto_one (b : ℝ) (hb : 1 < b) :
    Filter.Tendsto (revealedFraction b) Filter.atTop (nhds 1) := by
  have hb0 : 0 < b := by linarith
  have h0 : 0 ≤ 1 - 1 / b := by
    have : 1 / b ≤ 1 := by rw [div_le_one hb0]; exact hb.le
    linarith
  have h1 : 1 - 1 / b < 1 := by
    have : 0 < 1 / b := by positivity
    linarith
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_sub 1
  rw [sub_zero] at this
  exact this

theorem eureka_exists (b : ℝ) (hb : 1 < b) (α : ℝ) (hα : α < 1) :
    ∃ m : ℕ, α < revealedFraction b m :=
  ((revealedFraction_tendsto_one b hb).eventually (lt_mem_nhds hα)).exists

example (learn : (Fin 2 → Bool) → Fin 5) : ¬ Function.Surjective learn := fun hs => by
  have h := identification_lower_bound 2 learn hs
  simp at h

example (k : ℕ) (learn : (Fin k → Bool) → (Fin 8 → Fin 8 → Fin 8))
    (hs : Function.Surjective learn) : 192 ≤ k := by
  have h := table_identification_bits 8 k (by norm_num) learn hs
  have h8 : Nat.log 2 8 = 3 := by decide
  rw [h8] at h
  exact h

example : circleBits 59 < tableBits 59 := goldilocks_window 59 (by norm_num)
example : Nat.clog 2 59 = 6 := by decide
example : circleBits 59 = 354 := by decide
example : tableBits 59 = 59 * 59 * 6 := by decide
example : tableBits 59 - circleBits 59 = 20532 := by decide
example : tableBits 59 = circleBits 59 + 59 * 58 * 6 := goldilocks_width 59

example : revealedFraction 2 1 = 1 / 2 := by norm_num [revealedFraction]
example : revealedFraction 2 3 = 7 / 8 := by norm_num [revealedFraction]
example : revealedFraction 2 3 < 1 := revealedFraction_lt_one 2 (by norm_num) 3

end PhysProof.Interpretability

namespace PhysProof.Interpretability
assert_no_sorry identification_lower_bound
assert_no_sorry identification_bits
assert_no_sorry function_identification_bits
assert_no_sorry table_identification_bits
assert_no_sorry goldilocks_window
assert_no_sorry goldilocks_width
assert_no_sorry goldilocks_width_sub
assert_no_sorry circleBits_le_tableBits
assert_no_sorry symmetricRelationBits_le
assert_no_sorry reflexiveRelationBits_le
assert_no_sorry totalOrderBits_le_circleBits
assert_no_sorry revealedFraction_zero
assert_no_sorry revealedFraction_one
assert_no_sorry revealedFraction_lt_one
assert_no_sorry revealedFraction_mono
assert_no_sorry revealedFraction_tendsto_one
assert_no_sorry eureka_exists
assert_pure_kernel identification_lower_bound
assert_pure_kernel identification_bits
assert_pure_kernel function_identification_bits
assert_pure_kernel table_identification_bits
assert_pure_kernel goldilocks_window
assert_pure_kernel goldilocks_width
assert_pure_kernel goldilocks_width_sub
assert_pure_kernel circleBits_le_tableBits
assert_pure_kernel symmetricRelationBits_le
assert_pure_kernel reflexiveRelationBits_le
assert_pure_kernel totalOrderBits_le_circleBits
assert_pure_kernel revealedFraction_zero
assert_pure_kernel revealedFraction_one
assert_pure_kernel revealedFraction_lt_one
assert_pure_kernel revealedFraction_mono
assert_pure_kernel revealedFraction_tendsto_one
assert_pure_kernel eureka_exists
end PhysProof.Interpretability
