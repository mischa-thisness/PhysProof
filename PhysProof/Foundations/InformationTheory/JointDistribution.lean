import PhysProof.Foundations.InformationTheory.ShannonEntropy
import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Joint Distributions & Mutual Information — Joint finite distributions — marginals, independent products, and classical mutual information I(X;Y) = H(X) + H(Y) - H(X,Y). -/

namespace PhysProof.InformationTheory

open Real Finset
open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

namespace FinDist

noncomputable def fst (d : FinDist (α × β)) : FinDist α where
  prob := fun a => ∑ b, d.prob (a, b)
  nonneg := fun a => Finset.sum_nonneg fun b _ => d.nonneg _
  sum_one := by rw [← Fintype.sum_prod_type]; exact d.sum_one

noncomputable def snd (d : FinDist (α × β)) : FinDist β where
  prob := fun b => ∑ a, d.prob (a, b)
  nonneg := fun b => Finset.sum_nonneg fun a _ => d.nonneg _
  sum_one := by rw [← Fintype.sum_prod_type_right]; exact d.sum_one

@[simp] lemma fst_prob (d : FinDist (α × β)) (a : α) :
    d.fst.prob a = ∑ b, d.prob (a, b) := rfl

@[simp] lemma snd_prob (d : FinDist (α × β)) (b : β) :
    d.snd.prob b = ∑ a, d.prob (a, b) := rfl

lemma prob_le_fst (d : FinDist (α × β)) (a : α) (b : β) :
    d.prob (a, b) ≤ d.fst.prob a :=
  Finset.single_le_sum (f := fun b' => d.prob (a, b'))
    (fun _ _ => d.nonneg _) (Finset.mem_univ b)

lemma prob_le_snd (d : FinDist (α × β)) (a : α) (b : β) :
    d.prob (a, b) ≤ d.snd.prob b :=
  Finset.single_le_sum (f := fun a' => d.prob (a', b))
    (fun _ _ => d.nonneg _) (Finset.mem_univ a)

noncomputable def prod (p : FinDist α) (q : FinDist β) : FinDist (α × β) where
  prob := fun x => p.prob x.1 * q.prob x.2
  nonneg := fun x => mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.sum_one, mul_one]
    exact p.sum_one

@[simp] lemma prod_prob (p : FinDist α) (q : FinDist β) (x : α × β) :
    (p.prod q).prob x = p.prob x.1 * q.prob x.2 := rfl

@[simp] theorem fst_prod (p : FinDist α) (q : FinDist β) : (p.prod q).fst = p := by
  refine FinDist.ext fun a => ?_
  show ∑ b, p.prob a * q.prob b = p.prob a
  rw [← Finset.mul_sum, q.sum_one, mul_one]

@[simp] theorem snd_prod (p : FinDist α) (q : FinDist β) : (p.prod q).snd = q := by
  refine FinDist.ext fun b => ?_
  show ∑ a, p.prob a * q.prob b = q.prob b
  rw [← Finset.sum_mul, p.sum_one, one_mul]

end FinDist

lemma sum_prob_mul_fst (d : FinDist (α × β)) (g : α → ℝ) :
    ∑ x : α × β, d.prob x * g x.1 = ∑ a, d.fst.prob a * g a := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  show ∑ b, d.prob (a, b) * g a = d.fst.prob a * g a
  rw [FinDist.fst_prob, Finset.sum_mul]

lemma sum_prob_mul_snd (d : FinDist (α × β)) (g : β → ℝ) :
    ∑ x : α × β, d.prob x * g x.2 = ∑ b, d.snd.prob b * g b := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  show ∑ a, d.prob (a, b) * g b = d.snd.prob b * g b
  rw [FinDist.snd_prob, Finset.sum_mul]

lemma H_fst_eq_neg_sum (d : FinDist (α × β)) :
    H d.fst = -∑ x : α × β, d.prob x * Real.log (d.fst.prob x.1) := by
  rw [sum_prob_mul_fst d (fun a => Real.log (d.fst.prob a))]
  unfold H
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Real.negMulLog]; ring

lemma H_snd_eq_neg_sum (d : FinDist (α × β)) :
    H d.snd = -∑ x : α × β, d.prob x * Real.log (d.snd.prob x.2) := by
  rw [sum_prob_mul_snd d (fun b => Real.log (d.snd.prob b))]
  unfold H
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [Real.negMulLog]; ring

lemma H_eq_neg_sum {γ : Type*} [Fintype γ] (d : FinDist γ) :
    H d = -∑ i, d.prob i * Real.log (d.prob i) := by
  unfold H
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.negMulLog]; ring

noncomputable def mutualInfo (d : FinDist (α × β)) : ℝ :=
  H d.fst + H d.snd - H d

theorem klDivD_nonneg_of_absolutelyContinuous (p q : FinDist α)
    (hac : ∀ i, q.prob i = 0 → p.prob i = 0) : 0 ≤ klDivD p q := by
  have key : ∀ i ∈ (Finset.univ : Finset α),
      p.prob i - q.prob i ≤ p.prob i * Real.log (p.prob i / q.prob i) := by
    intro i _
    rcases (q.nonneg i).eq_or_lt with hqi | hqi
    · rw [← hqi, hac i hqi.symm]
      simp
    · exact sub_le_mul_log_div (p.nonneg i) hqi
  calc (0 : ℝ) = ∑ i, (p.prob i - q.prob i) := by
        rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one]; norm_num
    _ ≤ ∑ i, p.prob i * Real.log (p.prob i / q.prob i) := Finset.sum_le_sum key
    _ = klDivD p q := rfl

theorem mutualInfo_eq_klDivD_prod (d : FinDist (α × β)) :
    mutualInfo d = klDivD d (d.fst.prod d.snd) := by
  unfold mutualInfo klDivD
  rw [H_fst_eq_neg_sum, H_snd_eq_neg_sum, H_eq_neg_sum]
  have hterm : ∀ x ∈ (Finset.univ : Finset (α × β)),
      d.prob x * Real.log (d.prob x / (d.fst.prod d.snd).prob x)
        = d.prob x * Real.log (d.prob x)
          - (d.prob x * Real.log (d.fst.prob x.1)
             + d.prob x * Real.log (d.snd.prob x.2)) := by
    intro x _
    rcases (d.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hf : 0 < d.fst.prob x.1 := lt_of_lt_of_le hpos (d.prob_le_fst x.1 x.2)
      have hs : 0 < d.snd.prob x.2 := lt_of_lt_of_le hpos (d.prob_le_snd x.1 x.2)
      have hprod : (d.fst.prod d.snd).prob x
          = d.fst.prob x.1 * d.snd.prob x.2 := rfl
      rw [hprod, Real.log_div hpos.ne' (mul_pos hf hs).ne',
        Real.log_mul hf.ne' hs.ne']
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

theorem mutualInfo_nonneg (d : FinDist (α × β)) : 0 ≤ mutualInfo d := by
  rw [mutualInfo_eq_klDivD_prod]
  refine klDivD_nonneg_of_absolutelyContinuous d _ fun x hx => ?_
  have hx' : d.fst.prob x.1 * d.snd.prob x.2 = 0 := hx
  rcases mul_eq_zero.mp hx' with h | h
  · exact le_antisymm (h ▸ d.prob_le_fst x.1 x.2) (d.nonneg x)
  · exact le_antisymm (h ▸ d.prob_le_snd x.1 x.2) (d.nonneg x)

theorem H_fst_le_H (d : FinDist (α × β)) : H d.fst ≤ H d := by
  rw [H_fst_eq_neg_sum, H_eq_neg_sum, neg_le_neg_iff]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (d.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (d.prob_le_fst x.1 x.2)) hpos.le

theorem H_snd_le_H (d : FinDist (α × β)) : H d.snd ≤ H d := by
  rw [H_snd_eq_neg_sum, H_eq_neg_sum, neg_le_neg_iff]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (d.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (d.prob_le_snd x.1 x.2)) hpos.le

theorem mutualInfo_le_H_left (d : FinDist (α × β)) :
    mutualInfo d ≤ H d.fst := by
  unfold mutualInfo
  linarith [H_snd_le_H d]

theorem mutualInfo_le_H_right (d : FinDist (α × β)) :
    mutualInfo d ≤ H d.snd := by
  unfold mutualInfo
  linarith [H_fst_le_H d]

theorem crossEntropy_prod_marginals (d : FinDist (α × β)) :
    crossEntropy d (d.fst.prod d.snd) = H d.fst + H d.snd := by
  unfold crossEntropy
  rw [H_fst_eq_neg_sum, H_snd_eq_neg_sum, ← neg_add, ← Finset.sum_add_distrib,
    neg_inj]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (d.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hf : 0 < d.fst.prob x.1 := lt_of_lt_of_le hpos (d.prob_le_fst x.1 x.2)
    have hs : 0 < d.snd.prob x.2 := lt_of_lt_of_le hpos (d.prob_le_snd x.1 x.2)
    have hprod : (d.fst.prod d.snd).prob x
        = d.fst.prob x.1 * d.snd.prob x.2 := rfl
    rw [hprod, Real.log_mul hf.ne' hs.ne']
    ring

theorem H_prod (p : FinDist α) (q : FinDist β) :
    H (p.prod q) = H p + H q := by
  unfold H
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a ∈ (Finset.univ : Finset α),
      ∑ b, Real.negMulLog ((p.prod q).prob (a, b))
        = Real.negMulLog (p.prob a) + p.prob a * ∑ b, Real.negMulLog (q.prob b) := by
    intro a _
    have hterm : ∀ b ∈ (Finset.univ : Finset β),
        Real.negMulLog ((p.prod q).prob (a, b))
          = q.prob b * Real.negMulLog (p.prob a)
            + p.prob a * Real.negMulLog (q.prob b) :=
      fun b _ => Real.negMulLog_mul (p.prob a) (q.prob b)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      q.sum_one, one_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul,
    p.sum_one, one_mul]

theorem mutualInfo_prod (p : FinDist α) (q : FinDist β) :
    mutualInfo (p.prod q) = 0 := by
  unfold mutualInfo
  rw [FinDist.fst_prod, FinDist.snd_prod, H_prod]
  ring

noncomputable def uniformPair : FinDist (Fin 2 × Fin 2) :=
  (uniformDist (Fin 2)).prod (uniformDist (Fin 2))

example : mutualInfo uniformPair = 0 := mutualInfo_prod _ _

example : 0 ≤ mutualInfo uniformPair := mutualInfo_nonneg _

example : uniformPair.fst = uniformDist (Fin 2) := FinDist.fst_prod _ _

example : H uniformPair = Real.log 2 + Real.log 2 := by
  rw [uniformPair, H_prod, H_uniform_eq_log_card]
  norm_num

example : (fairCoin.prod fairCoin).prob (true, false) = 1 / 4 := by
  rw [FinDist.prod_prob]
  show (1 : ℝ) / 2 * (1 / 2) = 1 / 4
  norm_num

example (d : FinDist (Fin 2 × Fin 3)) : mutualInfo d ≤ H d.fst :=
  mutualInfo_le_H_left d

assert_no_sorry klDivD_nonneg_of_absolutelyContinuous
assert_no_sorry mutualInfo_eq_klDivD_prod
assert_no_sorry mutualInfo_nonneg
assert_no_sorry H_fst_le_H
assert_no_sorry H_snd_le_H
assert_no_sorry mutualInfo_le_H_left
assert_no_sorry mutualInfo_le_H_right
assert_no_sorry crossEntropy_prod_marginals
assert_no_sorry H_prod
assert_no_sorry mutualInfo_prod
assert_no_sorry FinDist.fst_prod
assert_no_sorry FinDist.snd_prod

assert_pure_kernel klDivD_nonneg_of_absolutelyContinuous
assert_pure_kernel mutualInfo_eq_klDivD_prod
assert_pure_kernel mutualInfo_nonneg
assert_pure_kernel H_fst_le_H
assert_pure_kernel H_snd_le_H
assert_pure_kernel mutualInfo_le_H_left
assert_pure_kernel mutualInfo_le_H_right
assert_pure_kernel crossEntropy_prod_marginals
assert_pure_kernel H_prod
assert_pure_kernel mutualInfo_prod

end PhysProof.InformationTheory
