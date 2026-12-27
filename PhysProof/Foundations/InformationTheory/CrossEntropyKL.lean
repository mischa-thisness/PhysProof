import PhysProof.Foundations.InformationTheory.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Extr
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Cross-Entropy & KL Divergence — Discrete cross-entropy H(p,q) and KL divergence D_KL(p‖q), with the Gibbs inequality D_KL ≥ 0 from Real.log_le_sub_one_of_pos AND its equality. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory

open Real Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Uses `Real.log 0 = 0`: where `q` is 0 but `p` is not, the term is 0, not infinite, and the value can fall below `H p`. -/
noncomputable def crossEntropy (p q : FinDist α) : ℝ :=
  - ∑ i, p.prob i * Real.log (q.prob i)

/-- The Kullback-Leibler divergence only if `q > 0` wherever `p > 0`. Otherwise the value is finite and can be negative, e.g. `-(log 2)/2` for `p = (1/2, 1/2)`, `q = (1, 0)`. -/
noncomputable def klDivD (p q : FinDist α) : ℝ :=
  ∑ i, p.prob i * Real.log (p.prob i / q.prob i)

lemma sub_le_mul_log_div {pi qi : ℝ} (hpi : 0 ≤ pi) (hqi : 0 < qi) :
    pi - qi ≤ pi * Real.log (pi / qi) := by
  rcases hpi.eq_or_lt with hpi0 | hpi0
  ·
    rw [← hpi0]; simp only [zero_sub, zero_mul]
    linarith [hqi.le]
  · have hpne : pi ≠ 0 := hpi0.ne'
    have hqne : qi ≠ 0 := hqi.ne'
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqi hpi0)
    have hflip : Real.log (qi / pi) = - Real.log (pi / qi) := by
      rw [Real.log_div hqne hpne, Real.log_div hpne hqne]; ring
    have hcancel : pi * (qi / pi) = qi := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpne]
    rw [hflip] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpi0.le
    nlinarith [hmul, hcancel]

lemma sub_lt_mul_log_div {pi qi : ℝ} (hpi : 0 < pi) (hqi : 0 < qi)
    (hne : pi ≠ qi) : pi - qi < pi * Real.log (pi / qi) := by
  have hpne : pi ≠ 0 := hpi.ne'
  have hqne : qi ≠ 0 := hqi.ne'
  have hx1 : qi / pi ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hpne] at h1
    exact hne h1.symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hqi hpi) hx1
  have hflip : Real.log (qi / pi) = - Real.log (pi / qi) := by
    rw [Real.log_div hqne hpne, Real.log_div hpne hqne]; ring
  have hcancel : pi * (qi / pi) = qi := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpne]
  rw [hflip] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hpi
  nlinarith [hmul, hcancel]

theorem klDivD_nonneg (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    0 ≤ klDivD p q := by
  have key : ∀ i ∈ (Finset.univ : Finset α),
      p.prob i - q.prob i ≤ p.prob i * Real.log (p.prob i / q.prob i) :=
    fun i _ => sub_le_mul_log_div (p.nonneg i) (hq i)
  calc (0 : ℝ) = ∑ i, (p.prob i - q.prob i) := by
              rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one]; norm_num
    _ ≤ ∑ i, p.prob i * Real.log (p.prob i / q.prob i) := Finset.sum_le_sum key
    _ = klDivD p q := rfl

theorem crossEntropy_eq_H_add_kl (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    crossEntropy p q = H p + klDivD p q := by
  have hterm : ∀ i ∈ (Finset.univ : Finset α),
      - (p.prob i * Real.log (q.prob i))
        = Real.negMulLog (p.prob i) + p.prob i * Real.log (p.prob i / q.prob i) := by
    intro i _
    rcases (p.nonneg i).eq_or_lt with hpi | hpi
    · rw [← hpi]; simp [Real.negMulLog]
    · have hpne : p.prob i ≠ 0 := hpi.ne'
      have hqne : q.prob i ≠ 0 := (hq i).ne'
      rw [Real.negMulLog, Real.log_div hpne hqne]; ring
  unfold crossEntropy H klDivD
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl hterm

theorem gibbs_inequality (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    H p ≤ crossEntropy p q := by
  rw [crossEntropy_eq_H_add_kl p q hq]
  linarith [klDivD_nonneg p q hq]

theorem crossEntropy_self (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    crossEntropy p p = H p := by
  rw [crossEntropy_eq_H_add_kl p p hp]
  have : klDivD p p = 0 := by
    unfold klDivD
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [div_self (hp i).ne', Real.log_one, mul_zero]
  rw [this, add_zero]

theorem klDivD_self (p : FinDist α) : klDivD p p = 0 := by
  unfold klDivD
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (p.nonneg i).eq_or_lt with hpi | hpi
  · rw [← hpi]; simp
  · rw [div_self hpi.ne', Real.log_one, mul_zero]

theorem klDivD_eq_zero_iff (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    klDivD p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hslack : ∑ i, (p.prob i * Real.log (p.prob i / q.prob i)
        - (p.prob i - q.prob i)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i, (p.prob i - q.prob i) = 0 := by
        rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one]; norm_num
      have h2 : ∑ i, p.prob i * Real.log (p.prob i / q.prob i) = 0 := h0
      rw [h1, h2]; norm_num
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sub_nonneg.mpr (sub_le_mul_log_div (p.nonneg i) (hq i)))).mp
        hslack
    refine FinDist.ext fun i => ?_
    have hi := hall i (Finset.mem_univ i)
    have hiq : p.prob i * Real.log (p.prob i / q.prob i)
        = p.prob i - q.prob i := by linarith [hi]
    rcases (p.nonneg i).eq_or_lt with hpi | hpi
    ·
      exfalso
      rw [← hpi] at hiq
      simp only [zero_mul, zero_sub] at hiq
      linarith [hq i]
    · by_contra hne
      exact absurd hiq
        (ne_of_gt (by linarith [sub_lt_mul_log_div hpi (hq i) hne]))
  · rintro rfl
    exact klDivD_self p

theorem klDivD_pos (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) (hne : p ≠ q) :
    0 < klDivD p q :=
  lt_of_le_of_ne (klDivD_nonneg p q hq)
    (fun h => hne ((klDivD_eq_zero_iff p q hq).mp h.symm))

theorem klDivD_eq_crossEntropy_sub_H (p q : FinDist α)
    (hq : ∀ i, 0 < q.prob i) : klDivD p q = crossEntropy p q - H p := by
  rw [crossEntropy_eq_H_add_kl p q hq]; ring

theorem crossEntropy_self' (p : FinDist α) : crossEntropy p p = H p := by
  unfold crossEntropy H
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.negMulLog]; ring

theorem crossEntropy_eq_H_iff (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    crossEntropy p q = H p ↔ p = q := by
  rw [crossEntropy_eq_H_add_kl p q hq]
  constructor
  · intro h
    exact (klDivD_eq_zero_iff p q hq).mp (by linarith)
  · rintro rfl
    rw [klDivD_self]; ring

theorem gibbs_strict (p q : FinDist α) (hq : ∀ i, 0 < q.prob i)
    (hne : p ≠ q) : H p < crossEntropy p q := by
  rw [crossEntropy_eq_H_add_kl p q hq]
  linarith [klDivD_pos p q hq hne]

theorem crossEntropy_isLeast (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    IsLeast ((crossEntropy p) '' {q : FinDist α | ∀ i, 0 < q.prob i})
      (H p) := by
  constructor
  · exact ⟨p, hp, crossEntropy_self' p⟩
  · rintro x ⟨q, hq, rfl⟩
    exact gibbs_inequality p q hq

theorem crossEntropy_dirac [DecidableEq α] (a : α) (q : FinDist α) :
    crossEntropy (dirac a) q = - Real.log (q.prob a) := by
  unfold crossEntropy
  congr 1
  simp only [dirac_prob, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ a (fun i => Real.log (q.prob i))]
  simp

theorem klDivD_dirac [DecidableEq α] (a : α) (q : FinDist α)
    (hq : ∀ i, 0 < q.prob i) :
    klDivD (dirac a) q = - Real.log (q.prob a) := by
  rw [klDivD_eq_crossEntropy_sub_H (dirac a) q hq, crossEntropy_dirac,
    H_dirac]
  ring

theorem crossEntropy_isMinOn_iff_klDivD (t : FinDist α) {S : Set (FinDist α)}
    (hS : ∀ s ∈ S, ∀ i, 0 < s.prob i) {s₀ : FinDist α} (hs₀ : s₀ ∈ S) :
    IsMinOn (fun s => crossEntropy t s) S s₀ ↔
      IsMinOn (fun s => klDivD t s) S s₀ := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h s hs
    have hcmp := h s hs
    rw [crossEntropy_eq_H_add_kl t s (hS s hs),
      crossEntropy_eq_H_add_kl t s₀ (hS s₀ hs₀)] at hcmp
    linarith
  · intro h s hs
    have hcmp := h s hs
    rw [crossEntropy_eq_H_add_kl t s (hS s hs),
      crossEntropy_eq_H_add_kl t s₀ (hS s₀ hs₀)]
    linarith

noncomputable def skewCoin : FinDist (Fin 2) where
  prob := ![1/4, 3/4]
  nonneg := fun i => by fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num

lemma crossEntropy_skew_flat :
    crossEntropy skewCoin (uniformDist (Fin 2)) = Real.log 2 := by
  unfold crossEntropy skewCoin uniformDist
  rw [Fin.sum_univ_two]
  have h2 : Real.log ((1 : ℝ) / 2) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fintype.card_fin]
  norm_num [h2]
  ring

lemma crossEntropy_flat_skew :
    crossEntropy (uniformDist (Fin 2)) skewCoin
      = 2 * Real.log 2 - Real.log 3 / 2 := by
  unfold crossEntropy skewCoin uniformDist
  rw [Fin.sum_univ_two]
  have h4 : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast; ring
  have h34 : Real.log ((3 : ℝ) / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fintype.card_fin]
  norm_num [h4, h34]
  ring

theorem crossEntropy_asymm_witness :
    crossEntropy skewCoin (uniformDist (Fin 2))
      < crossEntropy (uniformDist (Fin 2)) skewCoin := by
  rw [crossEntropy_skew_flat, crossEntropy_flat_skew]
  have h34 : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  linarith

theorem crossEntropy_not_symmetric :
    ∃ p q : FinDist (Fin 2), crossEntropy p q ≠ crossEntropy q p :=
  ⟨uniformDist (Fin 2), skewCoin, ne_of_gt crossEntropy_asymm_witness⟩

lemma klDivD_skew_flat :
    klDivD skewCoin (uniformDist (Fin 2))
      = (3 / 4) * Real.log 3 - Real.log 2 := by
  unfold klDivD skewCoin uniformDist
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fintype.card_fin]
  have e1 : (1 / 4 : ℝ) / ((1 : ℝ) / 2) = 1 / 2 := by norm_num
  have e2 : (3 / 4 : ℝ) / ((1 : ℝ) / 2) = 3 / 2 := by norm_num
  have h2 : Real.log ((1 : ℝ) / 2) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  have h32 : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  norm_num [e1, e2, h2, h32]
  ring

lemma klDivD_flat_skew :
    klDivD (uniformDist (Fin 2)) skewCoin
      = Real.log 2 - Real.log 3 / 2 := by
  unfold klDivD skewCoin uniformDist
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fintype.card_fin]
  have e1 : ((1 : ℝ) / 2) / (1 / 4 : ℝ) = 2 := by norm_num
  have e2 : ((1 : ℝ) / 2) / (3 / 4 : ℝ) = 2 / 3 := by norm_num
  have h23 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  norm_num [e1, e2, h23]
  ring

theorem klDivD_asymm_witness :
    klDivD skewCoin (uniformDist (Fin 2))
      < klDivD (uniformDist (Fin 2)) skewCoin := by
  rw [klDivD_skew_flat, klDivD_flat_skew]
  have h : Real.log 243 < Real.log 256 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : Real.log 243 = 5 * Real.log 3 := by
    rw [show (243 : ℝ) = 3 ^ 5 by norm_num, Real.log_pow]
    push_cast; ring
  have h2 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    push_cast; ring
  linarith

theorem klDivD_not_symmetric :
    ∃ p q : FinDist (Fin 2), klDivD p q ≠ klDivD q p :=
  ⟨skewCoin, uniformDist (Fin 2), ne_of_lt klDivD_asymm_witness⟩

example (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) : H p ≤ crossEntropy p q :=
  gibbs_inequality p q hq

example (q : FinDist Bool) (hq : ∀ i, 0 < q.prob i)
    (h : klDivD fairCoin q = 0) : fairCoin = q :=
  (klDivD_eq_zero_iff fairCoin q hq).mp h

example : klDivD fairCoin fairCoin = 0 := klDivD_self fairCoin

assert_no_sorry klDivD_nonneg
assert_no_sorry crossEntropy_eq_H_add_kl
assert_no_sorry gibbs_inequality
assert_no_sorry crossEntropy_self

assert_no_sorry klDivD_eq_zero_iff
assert_no_sorry klDivD_pos
assert_no_sorry gibbs_strict
assert_no_sorry crossEntropy_eq_H_iff
assert_no_sorry crossEntropy_isLeast
assert_no_sorry crossEntropy_dirac
assert_no_sorry klDivD_dirac
assert_no_sorry crossEntropy_isMinOn_iff_klDivD
assert_no_sorry crossEntropy_asymm_witness
assert_no_sorry klDivD_asymm_witness

assert_pure_kernel klDivD_nonneg
assert_pure_kernel crossEntropy_eq_H_add_kl
assert_pure_kernel gibbs_inequality
assert_pure_kernel klDivD_eq_zero_iff
assert_pure_kernel gibbs_strict
assert_pure_kernel crossEntropy_isLeast
assert_pure_kernel crossEntropy_dirac
assert_pure_kernel crossEntropy_asymm_witness
assert_pure_kernel klDivD_asymm_witness

end PhysProof.InformationTheory
