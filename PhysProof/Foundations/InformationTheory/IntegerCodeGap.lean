import PhysProof.Foundations.InformationTheory.SourceCoding
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Integer-length code gap — Kraft-admissible integer lengths with L = Hb exist iff every probability is a power of 1/2; one codeword per symbol, so a symbol of probability 0 already forces a strict gap. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory

open Real Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

def isDyadic (p : FinDist α) : Prop := ∃ k : α → ℕ, ∀ i, p.prob i = (1 / 2 : ℝ) ^ (k i)

theorem neg_logb_half_pow (n : ℕ) : - Real.logb 2 ((1 / 2 : ℝ) ^ n) = (n : ℝ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Real.logb, Real.log_pow, one_div, Real.log_inv, mul_neg, neg_div, neg_neg,
    mul_div_assoc, div_self hlog2, mul_one]

theorem dyadic_achieves_entropy (p : FinDist α) (h : isDyadic p) :
    ∃ ℓ : α → ℕ, kraftAdmissible ℓ ∧ L p ℓ = Hb p := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_, ?_⟩
  · unfold kraftAdmissible
    have hs : (∑ i, (1 / 2 : ℝ) ^ (k i)) = ∑ i, p.prob i :=
      Finset.sum_congr rfl (fun i _ => (hk i).symm)
    exact le_of_eq (hs.trans p.sum_one)
  · rw [Hb_eq_sum]
    unfold L
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hk i, neg_logb_half_pow]

theorem entropy_achieving_forces_dyadic (p : FinDist α) (ℓ : α → ℕ)
    (hadm : kraftAdmissible ℓ) (heq : L p ℓ = Hb p) : isDyadic p := by
  haveI : Nonempty α := Fintype.card_pos_iff.mp p.card_pos
  set Z : ℝ := ∑ j, (1 / 2 : ℝ) ^ (ℓ j) with hZdef
  have hZpos : 0 < Z := Finset.sum_pos (fun j _ => by positivity) Finset.univ_nonempty
  have hZne : Z ≠ 0 := hZpos.ne'
  have hrpos : ∀ i, (0 : ℝ) < (1 / 2 : ℝ) ^ (ℓ i) := fun i => by positivity
  let q : FinDist α :=
    { prob := fun i => (1 / 2 : ℝ) ^ (ℓ i) / Z
      nonneg := fun i => by positivity
      sum_one := by rw [← Finset.sum_div]; exact div_self hZne }
  have hqval : ∀ i, q.prob i = (1 / 2 : ℝ) ^ (ℓ i) / Z := fun _ => rfl
  have hqpos : ∀ i, 0 < q.prob i := fun i => by rw [hqval]; positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hper : ∀ i ∈ (Finset.univ : Finset α),
      p.prob i * (ℓ i : ℝ) * Real.log 2
        = - (p.prob i * Real.log (q.prob i)) - p.prob i * Real.log Z := by
    intro i _
    rcases (p.nonneg i).eq_or_lt with hpi | hpi
    · rw [← hpi]; ring
    · have hlogq : Real.log (q.prob i)
          = Real.log ((1 / 2 : ℝ) ^ (ℓ i)) - Real.log Z := by
        rw [hqval, Real.log_div (hrpos i).ne' hZne]
      have hloghalf : Real.log ((1 / 2 : ℝ) ^ (ℓ i)) = -((ℓ i : ℝ) * Real.log 2) := by
        rw [Real.log_pow, one_div, Real.log_inv]; ring
      rw [hlogq, hloghalf]; ring
  have hkey : L p ℓ * Real.log 2 = crossEntropy p q - Real.log Z := by
    unfold L crossEntropy
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    have hlogZ_sum : Real.log Z = ∑ i, p.prob i * Real.log Z := by
      rw [← Finset.sum_mul, p.sum_one, one_mul]
    rw [hlogZ_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hper
  rw [crossEntropy_eq_H_add_kl p q hqpos] at hkey
  have hkl := klDivD_nonneg p q hqpos
  have hlogZle : Real.log Z ≤ 0 := Real.log_nonpos hZpos.le (by rw [hZdef]; exact hadm)
  have hHL : L p ℓ * Real.log 2 = H p := by
    rw [heq]
    show H p / Real.log 2 * Real.log 2 = H p
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hlog2.ne', mul_one]
  have hkl0 : klDivD p q = 0 := le_antisymm (by linarith) hkl
  have hlogZ0 : Real.log Z = 0 := le_antisymm hlogZle (by linarith)
  have hZ1 : Z = 1 := by
    rcases Real.log_eq_zero.mp hlogZ0 with h0 | h1 | hm
    · exact absurd h0 hZne
    · exact h1
    · linarith
  have hpq : p = q := (klDivD_eq_zero_iff p q hqpos).mp hkl0
  refine ⟨ℓ, fun i => ?_⟩
  have hi : p.prob i = q.prob i := congrArg (fun d : FinDist α => d.prob i) hpq
  rw [hi, hqval, hZ1, div_one]

theorem integer_code_achieves_entropy_iff_dyadic (p : FinDist α) :
    (∃ ℓ : α → ℕ, kraftAdmissible ℓ ∧ L p ℓ = Hb p) ↔ isDyadic p := by
  constructor
  · rintro ⟨ℓ, hadm, heq⟩
    exact entropy_achieving_forces_dyadic p ℓ hadm heq
  · exact dyadic_achieves_entropy p

theorem nondyadic_integer_code_strict_gap (p : FinDist α) (hnd : ¬ isDyadic p) (ℓ : α → ℕ)
    (hadm : kraftAdmissible ℓ) : Hb p < L p ℓ := by
  rcases (entropy_le_expected_length p ℓ hadm).lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd (entropy_achieving_forces_dyadic p ℓ hadm heq.symm) hnd

assert_no_sorry neg_logb_half_pow
assert_no_sorry dyadic_achieves_entropy
assert_no_sorry entropy_achieving_forces_dyadic
assert_no_sorry integer_code_achieves_entropy_iff_dyadic
assert_no_sorry nondyadic_integer_code_strict_gap

assert_pure_kernel neg_logb_half_pow
assert_pure_kernel dyadic_achieves_entropy
assert_pure_kernel entropy_achieving_forces_dyadic
assert_pure_kernel integer_code_achieves_entropy_iff_dyadic
assert_pure_kernel nondyadic_integer_code_strict_gap

end PhysProof.InformationTheory
