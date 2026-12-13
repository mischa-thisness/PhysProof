import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Order

/-! Finite Probabilities and Shannon Entropy — Unit-interval probabilities and Shannon entropy. -/

noncomputable section

open scoped BigOperators ComplexOrder

abbrev Prob := Set.Icc (0 : ℝ) 1

namespace Prob

instance : Zero Prob := ⟨⟨0, le_rfl, zero_le_one⟩⟩

instance : One Prob := ⟨⟨1, zero_le_one, le_rfl⟩⟩

instance : Mul Prob :=
  ⟨fun p q => ⟨p.1 * q.1, mul_nonneg p.2.1 q.2.1,
    (mul_le_mul p.2.2 q.2.2 q.2.1 zero_le_one).trans_eq (mul_one 1)⟩⟩

instance : Sub Prob :=
  ⟨fun p q => ⟨max 0 (p.1 - q.1), le_max_left _ _,
    max_le zero_le_one (by linarith [p.2.2, q.2.1])⟩⟩

@[ext]
theorem ext {p q : Prob} (h : (p : ℝ) = (q : ℝ)) : p = q :=
  Subtype.ext h

theorem val_injective : Function.Injective (fun p : Prob => (p : ℝ)) := Subtype.val_injective

instance : Inhabited Prob := ⟨0⟩

@[simp]
theorem coe_zero : ((0 : Prob) : ℝ) = 0 := rfl

@[simp]
theorem coe_one : ((1 : Prob) : ℝ) = 1 := rfl

@[simp]
theorem coe_mul (p q : Prob) : ((p * q : Prob) : ℝ) = (p : ℝ) * (q : ℝ) := rfl

theorem zero_le_coe {p : Prob} : 0 ≤ (p : ℝ) := p.2.1

theorem coe_le_one {p : Prob} : (p : ℝ) ≤ 1 := p.2.2

theorem zero_lt_coe {p : Prob} (hp : p ≠ 0) : 0 < (p : ℝ) := by
  refine lt_of_le_of_ne p.2.1 ?_
  intro h
  exact hp (Prob.ext h.symm)

@[simp]
theorem coe_one_minus (p : Prob) : ((1 - p : Prob) : ℝ) = 1 - (p : ℝ) := by
  change max 0 (1 - p.val) = 1 - p.val
  exact max_eq_right (sub_nonneg.mpr p.2.2)

@[simp]
theorem zero_mul (p : Prob) : (0 : Prob) * p = 0 :=
  Prob.ext (by simp)

@[simp]
theorem mul_zero (p : Prob) : p * (0 : Prob) = 0 :=
  Prob.ext (by simp)

@[simp]
theorem one_mul (p : Prob) : (1 : Prob) * p = p :=
  Prob.ext (by simp)

@[simp]
theorem mul_one (p : Prob) : p * (1 : Prob) = p :=
  Prob.ext (by simp)

@[simp]
theorem sub_self (p : Prob) : p - p = 0 :=
  Prob.ext (by change max 0 (p.val - p.val) = 0; simp)

@[simp]
theorem one_sub_zero : (1 : Prob) - 0 = 1 :=
  Prob.ext (by rw [coe_one_minus, coe_zero, sub_zero, coe_one])

@[simp]
theorem one_sub_one : (1 : Prob) - 1 = 0 :=
  Prob.ext (by rw [coe_one_minus, coe_one, _root_.sub_self, coe_zero])

theorem coe_eq_zero {p : Prob} : (p : ℝ) = 0 ↔ p = 0 :=
  ⟨fun h => Prob.ext h, fun h => by rw [h, coe_zero]⟩

theorem coe_eq_one {p : Prob} : (p : ℝ) = 1 ↔ p = 1 :=
  ⟨fun h => Prob.ext h, fun h => by rw [h, coe_one]⟩

theorem continuous_coe : Continuous (fun p : Prob => (p : ℝ)) :=
  continuous_subtype_val

end Prob

structure ProbDistribution (α : Type*) [Fintype α] where
  prob : α → Prob
  normalized' : ∑ x, (prob x : ℝ) = 1

namespace ProbDistribution

variable {α β : Type*} [Fintype α] [Fintype β]

instance : FunLike (ProbDistribution α) α Prob where
  coe := ProbDistribution.prob
  coe_injective p q h := by
    cases p
    cases q
    congr

theorem funlike_apply (p : ProbDistribution α) (x : α) : p.prob x = p x := rfl

theorem prob_eq_coe (p : ProbDistribution α) (x : α) : p.prob x = p x := rfl

@[simp]
theorem mk_apply (f : α → Prob) (h : ∑ x, (f x : ℝ) = 1) (x : α) :
    (ProbDistribution.mk f h) x = f x := rfl

@[simp]
theorem normalized (p : ProbDistribution α) : ∑ x, (p x : ℝ) = 1 := p.normalized'

@[ext]
theorem ext {p q : ProbDistribution α} (h : ∀ x, p x = q x) : p = q :=
  DFunLike.ext p q h

theorem nonempty (p : ProbDistribution α) : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have h0 : ∑ x : α, (p.prob x : ℝ) = 0 := by simp
  linarith [p.normalized']

def mk' (f : α → ℝ) (hnn : ∀ x, 0 ≤ f x) (hsum : ∑ x, f x = 1) : ProbDistribution α where
  prob x := ⟨f x, hnn x, by
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)⟩
  normalized' := hsum

@[simp]
theorem mk'_coe (f : α → ℝ) (hnn : ∀ x, 0 ≤ f x) (hsum : ∑ x, f x = 1) (x : α) :
    ((mk' f hnn hsum x : Prob) : ℝ) = f x := rfl

def uniform [Nonempty α] : ProbDistribution α :=
  mk' (fun _ => 1 / (Finset.univ.card (α := α) : ℝ))
    (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (by
      rw [Finset.sum_const, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

@[simp]
theorem uniform_def [Nonempty α] (x : α) :
    ((uniform (α := α) x : Prob) : ℝ) = (Fintype.card α : ℝ)⁻¹ := by
  change 1 / (Finset.univ.card (α := α) : ℝ) = (Fintype.card α : ℝ)⁻¹
  rw [Finset.card_univ, one_div]

def constant [DecidableEq α] (a : α) : ProbDistribution α :=
  mk' (fun x => if a = x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
    (by simp)

@[simp]
theorem constant_eq [DecidableEq α] (a b : α) :
    constant a b = if a = b then 1 else 0 := by
  apply Prob.ext
  change (if a = b then (1 : ℝ) else 0) = _
  split_ifs <;> simp

theorem constant_of_exists_one [DecidableEq α] {p : ProbDistribution α} {a : α}
    (ha : p a = 1) : p = constant a := by
  ext x
  rw [constant_eq]
  split_ifs with hax
  · rw [← hax, ha]
  · change (p.prob x : ℝ) = ((0 : Prob) : ℝ)
    rw [Prob.coe_zero]
    have hrest : ∑ y ∈ Finset.univ.erase a, (p.prob y : ℝ) = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun y => (p.prob y : ℝ)) (Finset.mem_univ a)
      rw [p.normalized'] at hsplit
      have ha' : (p.prob a : ℝ) = 1 := congrArg (fun t : Prob => (t : ℝ)) ha
      linarith
    have hmem : x ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hax, Finset.mem_univ x⟩
    exact le_antisymm
      (by
        rw [← hrest]
        exact Finset.single_le_sum (fun y _ => (p.prob y).2.1) hmem)
      (p.prob x).2.1

def coin (p : Prob) : ProbDistribution (Fin 2) where
  prob := ![p, 1 - p]
  normalized' := by
    rw [Fin.sum_univ_two]
    change (p : ℝ) + ((1 - p : Prob) : ℝ) = 1
    rw [Prob.coe_one_minus]
    ring

@[simp]
theorem coin_val_zero (p : Prob) : coin p 0 = p := rfl

@[simp]
theorem coin_val_one (p : Prob) : coin p 1 = 1 - p := rfl

def prod (p : ProbDistribution α) (q : ProbDistribution β) : ProbDistribution (α × β) where
  prob x := p x.1 * q x.2
  normalized' := by
    rw [Fintype.sum_prod_type]
    simp only [Prob.coe_mul, ← Finset.mul_sum]
    have hq : ∑ y : β, (q y : ℝ) = 1 := q.normalized
    simp only [hq, mul_one]
    exact p.normalized

@[simp]
theorem prod_def (p : ProbDistribution α) (q : ProbDistribution β) (x : α × β) :
    p.prod q x = p x.1 * q x.2 := rfl

end ProbDistribution

def H₁ (p : Prob) : ℝ := Real.negMulLog (p : ℝ)

theorem H₁_nonneg (p : Prob) : 0 ≤ H₁ p :=
  Real.negMulLog_nonneg p.2.1 p.2.2

@[simp]
theorem H₁_zero : H₁ 0 = 0 := by
  simp [H₁, Real.negMulLog]

@[simp]
theorem H₁_one : H₁ 1 = 0 := by
  simp [H₁, Real.negMulLog]

def Hₛ {α : Type*} [Fintype α] (p : ProbDistribution α) : ℝ :=
  ∑ x, H₁ (p x)

theorem Hₛ_nonneg {α : Type*} [Fintype α] (p : ProbDistribution α) : 0 ≤ Hₛ p :=
  Finset.sum_nonneg fun x _ => H₁_nonneg (p x)

theorem Hₛ_uniform {α : Type*} [Fintype α] [Nonempty α] :
    Hₛ (ProbDistribution.uniform : ProbDistribution α) =
      Real.log (Finset.univ.card (α := α)) := by
  unfold Hₛ H₁
  simp only [ProbDistribution.uniform_def, Real.negMulLog,
    Real.log_inv, mul_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hne]

theorem Hₛ_constant_eq_zero {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Hₛ (ProbDistribution.constant a) = 0 := by
  unfold Hₛ
  apply Finset.sum_eq_zero
  intro x _
  change H₁ (ProbDistribution.constant a x) = 0
  rw [ProbDistribution.constant_eq]
  split_ifs <;> simp

theorem Hₛ_coin (p : Prob) : Hₛ (ProbDistribution.coin p) = Real.binEntropy (p : ℝ) := by
  unfold Hₛ H₁
  rw [Fin.sum_univ_two]
  change Real.negMulLog (p : ℝ) + Real.negMulLog ((1 - p : Prob) : ℝ) = Real.binEntropy (p : ℝ)
  rw [Prob.coe_one_minus, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem Hₛ_le_log_card {α : Type*} [Fintype α] (p : ProbDistribution α) :
    Hₛ p ≤ Real.log (Finset.univ.card (α := α)) := by
  have : Nonempty α := p.nonempty
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ x : α, (p.prob x : ℝ) = 1 := p.normalized'
  have hterm : ∀ x : α, H₁ (p.prob x) - (p.prob x : ℝ) * Real.log (Fintype.card α : ℝ) ≤
      (Fintype.card α : ℝ)⁻¹ - (p.prob x : ℝ) := by
    intro x
    by_cases hx : (p.prob x : ℝ) = 0
    · simp only [H₁, hx, Real.negMulLog_zero, zero_mul, sub_zero]
      exact inv_nonneg.mpr hcard.le
    · have hpos : 0 < (p.prob x : ℝ) := lt_of_le_of_ne (p.prob x).2.1 (Ne.symm hx)
      have hlog : Real.log ((Fintype.card α : ℝ)⁻¹ / (p.prob x : ℝ)) ≤
          (Fintype.card α : ℝ)⁻¹ / (p.prob x : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hcard) hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [Real.log_div (inv_ne_zero hcard.ne') hpos.ne', Real.log_inv,
        mul_sub, mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at hmul
      unfold H₁ Real.negMulLog
      linarith
  have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', sub_self] at htot
  change Hₛ p - Real.log (Fintype.card α : ℝ) ≤ 0 at htot
  simpa [Finset.card_univ] using sub_nonpos.mp htot
