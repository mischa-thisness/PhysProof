import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Shannon Entropy — Classical Shannon entropy H = -Σ p log p as expected surprisal; bounds 0 ≤ H ≤ log n (uniform maximizes). -/

namespace PhysProof.InformationTheory

open Real Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  sum_one : ∑ i, prob i = 1

namespace FinDist

lemma prob_le_one (d : FinDist α) (i : α) : d.prob i ≤ 1 := by
  have h := Finset.single_le_sum (f := d.prob) (fun j _ => d.nonneg j) (Finset.mem_univ i)
  rwa [d.sum_one] at h

lemma card_pos (d : FinDist α) : 0 < Fintype.card α := by
  rw [Fintype.card_pos_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  have : ∑ i, d.prob i = 0 := by simp [Finset.univ_eq_empty]
  rw [d.sum_one] at this
  exact one_ne_zero this

@[ext] protected lemma ext {d₁ d₂ : FinDist α}
    (h : ∀ i, d₁.prob i = d₂.prob i) : d₁ = d₂ := by
  obtain ⟨p₁, n₁, s₁⟩ := d₁
  obtain ⟨p₂, n₂, s₂⟩ := d₂
  have hp : p₁ = p₂ := funext h
  subst hp
  rfl

lemma exists_pos (d : FinDist α) : ∃ i, 0 < d.prob i := by
  by_contra hall
  push_neg at hall
  have hle : ∑ i, d.prob i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
  rw [d.sum_one] at hle
  norm_num at hle

end FinDist

/-- `Real.log 0 = 0`, so an outcome of probability 0 gets content 0, not infinity. Read it as a surprise only where `d.prob i > 0`. -/
noncomputable def infoContent (d : FinDist α) (i : α) : ℝ := - Real.log (d.prob i)

noncomputable def H (d : FinDist α) : ℝ := ∑ i, Real.negMulLog (d.prob i)

noncomputable def Hb (d : FinDist α) : ℝ := H d / Real.log 2

theorem H_eq_expected_surprisal (d : FinDist α) :
    H d = ∑ i, d.prob i * infoContent d i := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [infoContent, Real.negMulLog]
  ring

theorem H_nonneg (d : FinDist α) : 0 ≤ H d := by
  refine Finset.sum_nonneg (fun i _ => ?_)
  exact Real.negMulLog_nonneg (d.nonneg i) (d.prob_le_one i)

noncomputable def uniformDist (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  prob := fun _ => (1 : ℝ) / Fintype.card α
  nonneg := fun _ => by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

theorem H_uniform_eq_log_card (α : Type*) [Fintype α] [Nonempty α] :
    H (uniformDist α) = Real.log (Fintype.card α) := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold H uniformDist
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, one_div,
    Real.log_inv, neg_mul, mul_neg, neg_neg]
  field_simp

theorem H_le_log_card (d : FinDist α) : H d ≤ Real.log (Fintype.card α) := by
  have hn : 0 < Fintype.card α := d.card_pos
  have hnR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hn
  have hne : (Fintype.card α : ℝ) ≠ 0 := hnR.ne'
  have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset α))
      (w := fun _ => (1 : ℝ) / Fintype.card α)
      (p := fun i => d.prob i)
      (fun i _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
      (fun i _ => Set.mem_Ici.mpr (d.nonneg i))
  have hpos : (0 : ℝ) < 1 / Fintype.card α := by positivity
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum, d.sum_one, mul_one] at hj
  have hrhs : Real.negMulLog ((1 : ℝ) / Fintype.card α)
      = (1 / Fintype.card α) * Real.log (Fintype.card α) := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hrhs] at hj
  exact le_of_mul_le_mul_left hj hpos

theorem uniform_maximizes_entropy (α : Type*) [Fintype α] [Nonempty α]
    (d : FinDist α) : H d ≤ H (uniformDist α) := by
  rw [H_uniform_eq_log_card]; exact H_le_log_card d

noncomputable def dirac [DecidableEq α] (a : α) : FinDist α where
  prob := fun i => if i = a then 1 else 0
  nonneg := fun i => by split <;> norm_num
  sum_one := by simp

@[simp] lemma dirac_prob [DecidableEq α] (a i : α) :
    (dirac a).prob i = if i = a then 1 else 0 := rfl

theorem H_dirac [DecidableEq α] (a : α) : H (dirac a) = 0 := by
  unfold H
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = a <;> simp [hi, Real.negMulLog]

theorem Hb_nonneg (d : FinDist α) : 0 ≤ Hb d := by
  unfold Hb
  exact div_nonneg (H_nonneg d) (Real.log_nonneg (by norm_num))

theorem Hb_le_logb_card (d : FinDist α) : Hb d ≤ Real.logb 2 (Fintype.card α) := by
  unfold Hb Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff_of_pos_right hlog2]
  exact H_le_log_card d

noncomputable def fairCoin : FinDist Bool where
  prob := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

example : H fairCoin = Real.log 2 := by
  unfold H fairCoin
  rw [Fintype.sum_bool]
  simp only [Real.negMulLog]
  have hlog : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hlog]; ring

example : 0 ≤ H fairCoin := H_nonneg fairCoin

assert_no_sorry H_eq_expected_surprisal
assert_no_sorry H_nonneg
assert_no_sorry H_uniform_eq_log_card
assert_no_sorry H_le_log_card
assert_no_sorry uniform_maximizes_entropy
assert_no_sorry H_dirac
assert_no_sorry FinDist.ext
assert_no_sorry FinDist.exists_pos

assert_pure_kernel H_eq_expected_surprisal
assert_pure_kernel H_nonneg
assert_pure_kernel H_le_log_card
assert_pure_kernel uniform_maximizes_entropy

end PhysProof.InformationTheory
