import PhysProof.Foundations.InformationTheory.ShannonEntropy
import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Shannon's noiseless source-coding theorem in bits — H ≤ L < H+1. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory

open Real Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

noncomputable def L (d : FinDist α) (ℓ : α → ℕ) : ℝ := ∑ i, d.prob i * (ℓ i : ℝ)

def kraftAdmissible (ℓ : α → ℕ) : Prop := (∑ i, (1 / 2 : ℝ) ^ (ℓ i)) ≤ 1

noncomputable def shannonCode (d : FinDist α) (i : α) : ℕ := ⌈- Real.logb 2 (d.prob i)⌉₊

theorem Hb_eq_sum (d : FinDist α) :
    Hb d = ∑ i, d.prob i * (- Real.logb 2 (d.prob i)) := by
  unfold Hb H
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.negMulLog, Real.logb]
  ring

theorem shannonCode_kraft_admissible (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    kraftAdmissible (shannonCode p) := by
  unfold kraftAdmissible
  have hterm : ∀ i, (1 / 2 : ℝ) ^ (shannonCode p i) ≤ p.prob i := by
    intro i
    have hhalf : (1 / 2 : ℝ) ^ (shannonCode p i) = (2 : ℝ) ^ (-(shannonCode p i : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
    have hexp : (-(shannonCode p i : ℝ)) ≤ Real.logb 2 (p.prob i) := by
      simp only [shannonCode]
      linarith [Nat.le_ceil (-(Real.logb 2 (p.prob i)))]
    calc (1 / 2 : ℝ) ^ (shannonCode p i)
        = (2 : ℝ) ^ (-(shannonCode p i : ℝ)) := hhalf
      _ ≤ (2 : ℝ) ^ Real.logb 2 (p.prob i) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = p.prob i := Real.rpow_logb (by norm_num) (by norm_num) (hp i)
  calc (∑ i, (1 / 2 : ℝ) ^ (shannonCode p i))
      ≤ ∑ i, p.prob i := Finset.sum_le_sum (fun i _ => hterm i)
    _ = 1 := p.sum_one

theorem shannon_length_ge (p : FinDist α) : Hb p ≤ L p (shannonCode p) := by
  rw [Hb_eq_sum]
  unfold L
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
  simp only [shannonCode]
  exact Nat.le_ceil _

theorem shannon_length_lt (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    L p (shannonCode p) < Hb p + 1 := by
  haveI : Nonempty α := Fintype.card_pos_iff.mp p.card_pos
  have hne : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  rw [Hb_eq_sum]
  have hcombine : (∑ i, p.prob i * (- Real.logb 2 (p.prob i))) + 1
      = ∑ i, p.prob i * ((- Real.logb 2 (p.prob i)) + 1) := by
    have h : ∑ i, p.prob i * ((- Real.logb 2 (p.prob i)) + 1)
        = (∑ i, p.prob i * (- Real.logb 2 (p.prob i))) + ∑ i, p.prob i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h, p.sum_one]
  rw [hcombine]
  unfold L
  refine Finset.sum_lt_sum_of_nonempty hne (fun i _ => ?_)
  have hnn : (0 : ℝ) ≤ - Real.logb 2 (p.prob i) := by
    have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (le_of_lt (hp i)) (p.prob_le_one i)
    linarith
  have hceil : ((shannonCode p i : ℕ) : ℝ) < (- Real.logb 2 (p.prob i)) + 1 := by
    simp only [shannonCode]
    exact Nat.ceil_lt_add_one hnn
  exact mul_lt_mul_of_pos_left hceil (hp i)

theorem source_coding_theorem (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    ∃ ℓ : α → ℕ, kraftAdmissible ℓ ∧ Hb p ≤ L p ℓ ∧ L p ℓ < Hb p + 1 :=
  ⟨shannonCode p, shannonCode_kraft_admissible p hp,
    shannon_length_ge p, shannon_length_lt p hp⟩

theorem entropy_le_expected_length (p : FinDist α) (ℓ : α → ℕ)
    (hadm : kraftAdmissible ℓ) : Hb p ≤ L p ℓ := by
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
  show H p / Real.log 2 ≤ L p ℓ
  rw [div_le_iff₀ hlog2, hkey]
  linarith [hkl, hlogZle]

noncomputable def crossEntropyB (p q : FinDist α) : ℝ :=
  crossEntropy p q / Real.log 2

theorem crossEntropyB_eq_sum (p q : FinDist α) :
    crossEntropyB p q = ∑ i, p.prob i * (- Real.logb 2 (q.prob i)) := by
  unfold crossEntropyB crossEntropy
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.logb]
  ring

/-- Holds for every `q`, but if `q` has zeros then `shannonCode q` gives those symbols length 0 and belongs to no prefix code. `crossEntropy_coding_theorem` assumes `q > 0`. -/
theorem mismatched_length_ge (p q : FinDist α) :
    crossEntropyB p q ≤ L p (shannonCode q) := by
  rw [crossEntropyB_eq_sum]
  unfold L
  refine Finset.sum_le_sum fun i _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
  simp only [shannonCode]
  exact Nat.le_ceil _

theorem mismatched_length_lt (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    L p (shannonCode q) < crossEntropyB p q + 1 := by
  rw [crossEntropyB_eq_sum]
  have hcombine : (∑ i, p.prob i * (- Real.logb 2 (q.prob i))) + 1
      = ∑ i, p.prob i * ((- Real.logb 2 (q.prob i)) + 1) := by
    have h : ∑ i, p.prob i * ((- Real.logb 2 (q.prob i)) + 1)
        = (∑ i, p.prob i * (- Real.logb 2 (q.prob i))) + ∑ i, p.prob i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h, p.sum_one]
  rw [hcombine]
  unfold L
  have hnn : ∀ i, (0 : ℝ) ≤ - Real.logb 2 (q.prob i) := fun i => by
    have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2)
      (le_of_lt (hq i)) (q.prob_le_one i)
    linarith
  obtain ⟨j, hj⟩ := p.exists_pos
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
    simp only [shannonCode]
    exact le_of_lt (Nat.ceil_lt_add_one (hnn i))
  · refine mul_lt_mul_of_pos_left ?_ hj
    simp only [shannonCode]
    exact Nat.ceil_lt_add_one (hnn j)

theorem crossEntropy_coding_theorem (p q : FinDist α)
    (hq : ∀ i, 0 < q.prob i) :
    ∃ ℓ : α → ℕ, kraftAdmissible ℓ ∧
      crossEntropyB p q ≤ L p ℓ ∧ L p ℓ < crossEntropyB p q + 1 :=
  ⟨shannonCode q, shannonCode_kraft_admissible q hq,
    mismatched_length_ge p q, mismatched_length_lt p q hq⟩

theorem klDivD_div_log_two (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    klDivD p q / Real.log 2 = crossEntropyB p q - Hb p := by
  unfold crossEntropyB Hb
  rw [klDivD_eq_crossEntropy_sub_H p q hq, sub_div]

noncomputable def robotNew : FinDist (Fin 4) where
  prob := ![1/8, 1/8, 1/4, 1/2]
  nonneg := fun i => by fin_cases i <;> norm_num
  sum_one := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num

noncomputable def robotOld : FinDist (Fin 4) where
  prob := ![1/2, 1/4, 1/8, 1/8]
  nonneg := fun i => by fin_cases i <;> norm_num
  sum_one := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num

private lemma log_half : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

private lemma log_quarter : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
  rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

private lemma log_eighth : Real.log ((1 : ℝ) / 8) = -(3 * Real.log 2) := by
  rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  push_cast; ring

theorem robot_crossEntropy :
    crossEntropy robotNew robotOld = (21 / 8) * Real.log 2 := by
  unfold crossEntropy robotNew robotOld
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [log_half, log_quarter, log_eighth]
  ring

theorem robot_crossEntropyB : crossEntropyB robotNew robotOld = 21 / 8 := by
  unfold crossEntropyB
  rw [robot_crossEntropy, mul_div_assoc,
    div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one]

theorem robot_H : H robotNew = (7 / 4) * Real.log 2 := by
  unfold H robotNew
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.negMulLog]
  rw [log_half, log_quarter, log_eighth]
  ring

theorem robot_Hb : Hb robotNew = 7 / 4 := by
  unfold Hb
  rw [robot_H, mul_div_assoc,
    div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one]

theorem robot_wasted_bits :
    klDivD robotNew robotOld / Real.log 2 = 7 / 8 := by
  have hq : ∀ i, 0 < robotOld.prob i := by
    intro i; fin_cases i <;> norm_num [robotOld]
  rw [klDivD_div_log_two robotNew robotOld hq, robot_crossEntropyB, robot_Hb]
  norm_num

example (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    ∃ ℓ : α → ℕ, Hb p ≤ L p ℓ ∧ L p ℓ < Hb p + 1 := by
  obtain ⟨ℓ, _, h1, h2⟩ := source_coding_theorem p hp
  exact ⟨ℓ, h1, h2⟩

example : ∃ ℓ : Fin 4 → ℕ, kraftAdmissible ℓ ∧
    (21 / 8 : ℝ) ≤ L robotNew ℓ ∧ L robotNew ℓ < 21 / 8 + 1 := by
  have hq : ∀ i, 0 < robotOld.prob i := by
    intro i; fin_cases i <;> norm_num [robotOld]
  simpa [robot_crossEntropyB] using
    crossEntropy_coding_theorem robotNew robotOld hq

assert_no_sorry shannonCode_kraft_admissible
assert_no_sorry shannon_length_ge
assert_no_sorry shannon_length_lt
assert_no_sorry source_coding_theorem
assert_no_sorry entropy_le_expected_length

assert_no_sorry crossEntropyB_eq_sum
assert_no_sorry mismatched_length_ge
assert_no_sorry mismatched_length_lt
assert_no_sorry crossEntropy_coding_theorem
assert_no_sorry klDivD_div_log_two
assert_no_sorry robot_crossEntropyB
assert_no_sorry robot_Hb
assert_no_sorry robot_wasted_bits

assert_pure_kernel shannonCode_kraft_admissible
assert_pure_kernel source_coding_theorem
assert_pure_kernel entropy_le_expected_length
assert_pure_kernel crossEntropy_coding_theorem
assert_pure_kernel robot_crossEntropyB
assert_pure_kernel robot_wasted_bits

end PhysProof.InformationTheory
