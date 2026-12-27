import PhysProof.Foundations.InformationTheory.ShannonEntropy
import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Exposition as a Difficulty Channel — Exposition as a channel carrying (or destroying) the difficulty profile of a proof. Companion paper: Proof Indigestion, Compiled, §5. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

open PhysProof.InformationTheory
open Real Finset

variable {α : Type*} [Fintype α]

/-- Can fall below `H d` if `a` gives probability 0 to something `d` can produce (see `crossEntropy`). -/
noncomputable def readingCost (d a : FinDist α) : ℝ := crossEntropy d a

theorem readingCost_faithful (d : FinDist α) : readingCost d d = H d :=
  crossEntropy_self' d

theorem readingCost_ge_entropy (d a : FinDist α) (ha : ∀ i, 0 < a.prob i) :
    H d ≤ readingCost d a :=
  gibbs_inequality d a ha

theorem readingCost_eq_entropy_iff (d a : FinDist α) (ha : ∀ i, 0 < a.prob i) :
    readingCost d a = H d ↔ d = a :=
  crossEntropy_eq_H_iff d a ha

theorem honest_exposition_isLeast (d : FinDist α) (hd : ∀ i, 0 < d.prob i) :
    IsLeast ((fun a => readingCost d a) '' {a : FinDist α | ∀ i, 0 < a.prob i}) (H d) :=
  crossEntropy_isLeast d hd

theorem friction_value_eq_klDiv (d a : FinDist α) (ha : ∀ i, 0 < a.prob i) :
    readingCost d a - H d = klDivD d a :=
  (klDivD_eq_crossEntropy_sub_H d a ha).symm

theorem friction_value_pos (d a : FinDist α) (ha : ∀ i, 0 < a.prob i) (hne : d ≠ a) :
    0 < readingCost d a - H d := by
  rw [friction_value_eq_klDiv d a ha]
  exact klDivD_pos d a ha hne

theorem readingCost_flat [Nonempty α] (d : FinDist α) :
    readingCost d (uniformDist α) = Real.log (Fintype.card α) := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold readingCost crossEntropy
  simp only [uniformDist]
  rw [← Finset.sum_mul, d.sum_one, one_mul, one_div, Real.log_inv, neg_neg]

theorem flattening_carries_no_signal [Nonempty α] (d d' : FinDist α) :
    readingCost d (uniformDist α) = readingCost d' (uniformDist α) := by
  rw [readingCost_flat, readingCost_flat]

theorem flattening_excess [Nonempty α] (d : FinDist α) :
    readingCost d (uniformDist α) - H d = klDivD d (uniformDist α) := by
  refine friction_value_eq_klDiv d (uniformDist α) (fun i => ?_)
  have hn : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [uniformDist]
  exact div_pos one_pos hn

theorem readingCost_flat_two (d : FinDist (Fin 2)) :
    readingCost d (uniformDist (Fin 2)) = Real.log 2 := by
  have h := readingCost_flat (α := Fin 2) d
  rw [Fintype.card_fin] at h
  rw [h]
  norm_num

theorem misleading_exceeds_log_two :
    Real.log 2 < readingCost (uniformDist (Fin 2)) skewCoin := by
  unfold readingCost
  rw [crossEntropy_flat_skew]
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  linarith

theorem misleading_worse_than_flat :
    readingCost (uniformDist (Fin 2)) (uniformDist (Fin 2))
      < readingCost (uniformDist (Fin 2)) skewCoin := by
  rw [readingCost_flat_two]
  exact misleading_exceeds_log_two

noncomputable def emphasis (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : FinDist (Fin 2) where
  prob := ![ε, 1 - ε]
  nonneg := by
    intro i
    fin_cases i
    · simpa using h0
    · have hle : (0 : ℝ) ≤ 1 - ε := by linarith
      simpa using hle
  sum_one := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring

theorem readingCost_emphasis (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    readingCost (uniformDist (Fin 2)) (emphasis ε h0 h1)
      = -((1 / 2) * Real.log ε + (1 / 2) * Real.log (1 - ε)) := by
  unfold readingCost crossEntropy
  rw [Fin.sum_univ_two]
  simp only [uniformDist, emphasis, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Fintype.card_fin]
  norm_num

theorem slick_exposition_unbounded (B : ℝ) :
    ∃ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
      0 < ε ∧ ε < 1 ∧ B < readingCost (uniformDist (Fin 2)) (emphasis ε h0 h1) := by
  set C : ℝ := max B 0 + 1 with hC
  have hC1 : 1 ≤ C := by
    have : (0 : ℝ) ≤ max B 0 := le_max_right _ _
    simp only [hC]; linarith
  have hCB : B ≤ C - 1 := by
    have : B ≤ max B 0 := le_max_left _ _
    simp only [hC]; linarith
  set ε : ℝ := Real.exp (-(2 * C)) with hε
  have hpos : 0 < ε := Real.exp_pos _
  have hlt1 : ε < 1 := by
    rw [hε, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨ε, hpos.le, hlt1.le, hpos, hlt1, ?_⟩
  rw [readingCost_emphasis]
  have hlogε : Real.log ε = -(2 * C) := by rw [hε, Real.log_exp]
  have hlog1 : Real.log (1 - ε) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  rw [hlogε]
  linarith

example (d : FinDist (Fin 2)) :
    readingCost d (uniformDist (Fin 2)) = Real.log 2 := readingCost_flat_two d

example (d : FinDist (Fin 2)) : readingCost d d - H d = 0 := by
  rw [readingCost_faithful]; ring

example : 0 < readingCost (uniformDist (Fin 2)) skewCoin - H (uniformDist (Fin 2)) := by
  refine friction_value_pos _ _ (fun i => ?_) ?_
  · unfold skewCoin
    fin_cases i <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> norm_num
  · intro h
    have hgt : readingCost (uniformDist (Fin 2)) (uniformDist (Fin 2))
        < readingCost (uniformDist (Fin 2)) skewCoin := misleading_worse_than_flat
    rw [← h] at hgt
    exact lt_irrefl _ hgt

end PhysProof.ProofEconomy

namespace PhysProof.ProofEconomy
assert_no_sorry readingCost_faithful
assert_no_sorry readingCost_ge_entropy
assert_no_sorry readingCost_eq_entropy_iff
assert_no_sorry friction_value_eq_klDiv
assert_no_sorry friction_value_pos
assert_no_sorry readingCost_flat
assert_no_sorry flattening_carries_no_signal
assert_no_sorry flattening_excess
assert_no_sorry misleading_worse_than_flat
assert_no_sorry misleading_exceeds_log_two
assert_no_sorry readingCost_emphasis
assert_no_sorry slick_exposition_unbounded
assert_pure_kernel readingCost_flat
assert_pure_kernel flattening_carries_no_signal
assert_pure_kernel misleading_worse_than_flat
assert_pure_kernel slick_exposition_unbounded
end PhysProof.ProofEconomy
