import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Util.AssertNoSorry

/-! Lattice walk return probability — Counts closed walks on the d-dimensional integer lattice with independent ±1 coordinates and derives the exact return probability. -/

open Finset

namespace PhysProof.Pregeometry.LatticeWalk

def endpoint {d n : ℕ} (s : Fin n → Fin d → ℤˣ) : Fin d → ℤ :=
  ∑ i, fun j => ((s i j : ℤˣ) : ℤ)

noncomputable def returnProbability (d n : ℕ) : ℝ :=
  (Fintype.card {s : Fin n → Fin d → ℤˣ // endpoint s = 0} : ℝ) /
    (Fintype.card (Fin n → Fin d → ℤˣ) : ℝ)

theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

theorem sum_units_eq {n : ℕ} (s : Fin n → ℤˣ) :
    ∑ i, ((s i : ℤˣ) : ℤ) = 2 * ((univ.filter fun i => s i = 1).card : ℤ) - n := by
  have h : ∀ i, ((s i : ℤˣ) : ℤ) = 2 * (if s i = 1 then 1 else 0) - 1 := by
    intro i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, neg_one_ne_one_units]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem sum_units_eq_zero_iff {t : ℕ} (s : Fin (2 * t) → ℤˣ) :
    ∑ i, ((s i : ℤˣ) : ℤ) = 0 ↔ (univ.filter fun i => s i = 1).card = t := by
  rw [sum_units_eq]
  push_cast
  omega

theorem card_closed_one (t : ℕ) :
    Fintype.card {s : Fin (2 * t) → ℤˣ // ∑ i, ((s i : ℤˣ) : ℤ) = 0} = t.centralBinom := by
  rw [Fintype.card_subtype, Nat.centralBinom_eq_two_mul_choose]
  have hc : (powersetCard t (univ : Finset (Fin (2 * t)))).card = (2 * t).choose t := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hc]
  refine Finset.card_bij (fun s _ => univ.filter fun i => s i = 1) ?_ ?_ ?_
  · intro s hs
    rw [mem_powersetCard]
    exact ⟨subset_univ _, (sum_units_eq_zero_iff s).1 (mem_filter.1 hs).2⟩
  · intro s _ u _ h
    funext i
    have hi : s i = 1 ↔ u i = 1 := by
      have := Finset.ext_iff.1 h i
      simpa using this
    rcases Int.units_eq_one_or (s i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (u i) with h2 | h2
    · rw [h1, h2]
    · rw [hi.1 h1, h1]
    · rw [hi.2 h2, h2]
    · rw [h1, h2]
  · intro A hA
    have hf : (univ.filter fun i => (if i ∈ A then (1 : ℤˣ) else -1) = 1) = A := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi, neg_one_ne_one_units]
    refine ⟨fun i => if i ∈ A then 1 else -1, ?_, hf⟩
    rw [mem_filter]
    refine ⟨mem_univ _, (sum_units_eq_zero_iff _).2 ?_⟩
    rw [hf]
    exact (mem_powersetCard.1 hA).2

theorem endpoint_eq_zero_iff {d n : ℕ} (s : Fin n → Fin d → ℤˣ) :
    endpoint s = 0 ↔ ∀ j, ∑ i, ((s i j : ℤˣ) : ℤ) = 0 := by
  unfold endpoint
  rw [funext_iff]
  simp only [Finset.sum_apply, Pi.zero_apply]

def closedEquiv (d n : ℕ) :
    {s : Fin n → Fin d → ℤˣ // endpoint s = 0} ≃
      (Fin d → {s : Fin n → ℤˣ // ∑ i, ((s i : ℤˣ) : ℤ) = 0}) where
  toFun s j := ⟨fun i => s.1 i j, (endpoint_eq_zero_iff s.1).1 s.2 j⟩
  invFun u := ⟨fun i j => (u j).1 i, (endpoint_eq_zero_iff _).2 fun j => (u j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_closed (d t : ℕ) :
    Fintype.card {s : Fin (2 * t) → Fin d → ℤˣ // endpoint s = 0} = t.centralBinom ^ d := by
  rw [Fintype.card_congr (closedEquiv d (2 * t)), Fintype.card_fun, card_closed_one,
    Fintype.card_fin]

theorem card_walks (d t : ℕ) :
    Fintype.card (Fin (2 * t) → Fin d → ℤˣ) = (4 ^ t) ^ d := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  congr 1
  ring

theorem returnProbability_even (d t : ℕ) :
    returnProbability d (2 * t) = ((t.centralBinom : ℝ) / 4 ^ t) ^ d := by
  unfold returnProbability
  rw [card_closed, card_walks, div_pow]
  push_cast
  rfl

theorem returnProbability_odd {d : ℕ} (hd : d ≠ 0) (t : ℕ) :
    returnProbability d (2 * t + 1) = 0 := by
  have hempty : IsEmpty {s : Fin (2 * t + 1) → Fin d → ℤˣ // endpoint s = 0} := by
    refine ⟨fun s => ?_⟩
    have h := (endpoint_eq_zero_iff s.1).1 s.2 ⟨0, Nat.pos_of_ne_zero hd⟩
    rw [sum_units_eq] at h
    push_cast at h
    omega
  unfold returnProbability
  rw [Fintype.card_eq_zero, Nat.cast_zero, zero_div]

theorem returnProbability_even_pos (d t : ℕ) : 0 < returnProbability d (2 * t) := by
  rw [returnProbability_even]
  have := t.centralBinom_pos
  positivity

theorem returnProbability_even_succ (d t : ℕ) :
    returnProbability d (2 * (t + 1)) =
      returnProbability d (2 * t) * ((2 * t + 1 : ℝ) / (2 * t + 2)) ^ d := by
  rw [returnProbability_even, returnProbability_even, ← mul_pow]
  congr 1
  have h : ((t : ℝ) + 1) * ((t + 1).centralBinom : ℝ) =
      2 * (2 * t + 1) * (t.centralBinom : ℝ) := by
    exact_mod_cast t.succ_mul_centralBinom_succ
  have ht : (t : ℝ) + 1 ≠ 0 := by positivity
  have h' : ((t + 1).centralBinom : ℝ) = 2 * (2 * t + 1) * (t.centralBinom : ℝ) / (t + 1) := by
    rw [eq_div_iff ht, ← h]
    ring
  have ht2 : (2 : ℝ) * t + 2 ≠ 0 := by positivity
  rw [h', pow_succ]
  field_simp
  ring

assert_no_sorry returnProbability_even
assert_pure_kernel returnProbability_even
assert_no_sorry returnProbability_odd
assert_pure_kernel returnProbability_odd
assert_no_sorry returnProbability_even_succ
assert_pure_kernel returnProbability_even_succ

end PhysProof.Pregeometry.LatticeWalk
