import PhysProof.Analysis.HilbertSchmidt
import PhysProof.Util.AssertPureKernel
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed

/-! Infinite-Dimensional Busch Theorem — Linear extension, trace-class density, singular limit. -/

noncomputable section

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace PhysProof.ItFromBit

universe u

section EffectsAndExtension

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev OpEffect (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  { E : H →L[ℂ] H // 0 ≤ E ∧ E ≤ 1 }

namespace OpEffect

def zero : OpEffect H := ⟨0, le_rfl, zero_le_one⟩

def one : OpEffect H := ⟨1, zero_le_one, le_rfl⟩

def add (E₁ E₂ : OpEffect H) (h : E₁.val + E₂.val ≤ 1) : OpEffect H :=
  ⟨E₁.val + E₂.val, add_nonneg E₁.property.1 E₂.property.1, h⟩

def sub (E₁ E₂ : OpEffect H) (h : E₁.val ≤ E₂.val) : OpEffect H :=
  ⟨E₂.val - E₁.val, sub_nonneg.mpr h, (sub_le_self E₂.val E₁.property.1).trans E₂.property.2⟩

end OpEffect

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure OpEffectMeasure (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  toFun : OpEffect H → ℝ
  nonneg : ∀ E : OpEffect H, 0 ≤ toFun E
  map_one : toFun OpEffect.one = 1
  map_add : ∀ (E₁ E₂ : OpEffect H) (h : E₁.val + E₂.val ≤ 1),
    toFun (OpEffect.add E₁ E₂ h) = toFun E₁ + toFun E₂

namespace OpEffectMeasure

theorem ext {μ₁ μ₂ : OpEffectMeasure H} (h : ∀ E : OpEffect H, μ₁.toFun E = μ₂.toFun E) :
    μ₁ = μ₂ := by
  cases μ₁
  cases μ₂
  congr
  funext E
  exact h E

end OpEffectMeasure

def IsCountablyAdditive (μ : OpEffectMeasure H) : Prop :=
  ∀ (E : ℕ → OpEffect H) (S : OpEffect H),
    (∀ x : H, HasSum (fun n => (E n).val x) (S.val x)) →
    HasSum (fun n => μ.toFun (E n)) (μ.toFun S)

omit [CompleteSpace H] in
theorem op_nonneg_iff (A : H →L[ℂ] H) : 0 ≤ A ↔ A.IsPositive := by
  rw [ContinuousLinearMap.le_def, sub_zero]

omit [CompleteSpace H] in
theorem op_isPositive_of_symm_nonneg {A : H →L[ℂ] H}
    (hsym : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ)
    (hnn : ∀ x : H, 0 ≤ (⟪A x, x⟫_ℂ).re) : 0 ≤ A := by
  rw [op_nonneg_iff]
  refine ⟨hsym, fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf]
  exact hnn x

omit [CompleteSpace H] in
theorem op_nonneg_inner_re {A : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    0 ≤ (⟪A x, x⟫_ℂ).re := by
  have hp : A.IsPositive := (op_nonneg_iff A).mp hA
  simpa [ContinuousLinearMap.reApplyInnerSelf] using hp.2 x

omit [CompleteSpace H] in
theorem op_nonneg_inner_im {A : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    (⟪A x, x⟫_ℂ).im = 0 := by
  have hsym : ∀ u v : H, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := ((op_nonneg_iff A).mp hA).1
  have hconj : starRingEnd ℂ ⟪A x, x⟫_ℂ = ⟪A x, x⟫_ℂ := by
    rw [inner_conj_symm, hsym x x]
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

theorem op_selfAdjoint_iff_isSymmetric (A : H →L[ℂ] H) :
    IsSelfAdjoint A ↔ A.IsSymmetric := by
  constructor
  · intro h x y
    have h1 := ContinuousLinearMap.adjoint_inner_right A x y
    rw [← ContinuousLinearMap.star_eq_adjoint, h.star_eq] at h1
    exact h1.symm
  · intro h
    have h' : ∀ u v : H, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := h
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, h' x y]

theorem op_isSelfAdjoint_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) : IsSelfAdjoint A :=
  (op_selfAdjoint_iff_isSymmetric A).mpr ((op_nonneg_iff A).mp hA).1

omit [CompleteSpace H] in
private theorem inner_self_re_eq_norm_sq (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem op_isSelfAdjoint_smul_real (r : ℝ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (r • A) := by
  rw [op_selfAdjoint_iff_isSymmetric]
  have hAsym : ∀ u v : H, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := (op_selfAdjoint_iff_isSymmetric A).mp hA
  intro x y
  change ⟪r • A x, y⟫_ℂ = ⟪x, r • A y⟫_ℂ
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hAsym x y]

omit [CompleteSpace H] in
theorem op_smul_nonneg {r : ℝ} (hr : 0 ≤ r) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ r • A := by
  have hAsym : ∀ u v : H, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := ((op_nonneg_iff A).mp hA).1
  refine op_isPositive_of_symm_nonneg (fun x y => ?_) (fun x => ?_)
  · change ⟪r • A x, y⟫_ℂ = ⟪x, r • A y⟫_ℂ
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hAsym x y]
  · change 0 ≤ (⟪r • A x, x⟫_ℂ).re
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    exact mul_nonneg hr (op_nonneg_inner_re hA x)

omit [CompleteSpace H] in
theorem op_smul_le_smul_right {r s : ℝ} (hrs : r ≤ s) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    r • A ≤ s • A := by
  rw [← sub_nonneg, ← sub_smul]
  exact op_smul_nonneg (sub_nonneg.mpr hrs) hA

theorem op_le_norm_smul_one_of_selfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    A ≤ ‖A‖ • (1 : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.le_def]
  have hAsym : ∀ u v : H, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := (op_selfAdjoint_iff_isSymmetric A).mp hA
  have hsym : (‖A‖ • (1 : H →L[ℂ] H) - A).IsSymmetric := by
    intro x y
    change ⟪‖A‖ • x - A x, y⟫_ℂ = ⟪x, ‖A‖ • y - A y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hAsym x y]
  refine ⟨hsym, fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf]
  change 0 ≤ (⟪‖A‖ • x - A x, x⟫_ℂ).re
  rw [inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.sub_re,
    Complex.conj_ofReal, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq x]
  have hbound : (⟪A x, x⟫_ℂ).re ≤ ‖A‖ * ‖x‖ ^ 2 := by
    calc (⟪A x, x⟫_ℂ).re ≤ ‖⟪A x, x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖A x‖ * ‖x‖ := norm_inner_le_norm (A x) x
      _ ≤ (‖A‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring
  linarith

theorem op_neg_norm_smul_one_le_of_selfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    -(‖A‖ • (1 : H →L[ℂ] H)) ≤ A := by
  have h := op_le_norm_smul_one_of_selfAdjoint hA.neg
  rw [norm_neg] at h
  exact neg_le.mp h

theorem op_le_norm_smul_one {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    A ≤ ‖A‖ • (1 : H →L[ℂ] H) :=
  op_le_norm_smul_one_of_selfAdjoint (op_isSelfAdjoint_of_nonneg hA)

theorem op_adjoint_mul_self_nonneg (A : H →L[ℂ] H) : 0 ≤ A.adjoint * A := by
  refine op_isPositive_of_symm_nonneg (fun x y => ?_) (fun x => ?_)
  · change ⟪A.adjoint (A x), y⟫_ℂ = ⟪x, A.adjoint (A y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · change 0 ≤ (⟪A.adjoint (A x), x⟫_ℂ).re
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_re_eq_norm_sq (A x)]
    exact sq_nonneg _

theorem op_mul_adjoint_le_norm_sq_smul_one (A : H →L[ℂ] H) :
    A * A.adjoint ≤ (‖A‖ ^ 2) • (1 : H →L[ℂ] H) := by
  have hnn : 0 ≤ A * A.adjoint := by
    have h := op_adjoint_mul_self_nonneg A.adjoint
    rwa [ContinuousLinearMap.adjoint_adjoint] at h
  have h1 := op_le_norm_smul_one hnn
  have hnorm : ‖A * A.adjoint‖ ≤ ‖A‖ ^ 2 := by
    calc ‖A * A.adjoint‖ ≤ ‖A‖ * ‖A.adjoint‖ := ContinuousLinearMap.opNorm_comp_le A A.adjoint
      _ = ‖A‖ ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map, sq]
  exact h1.trans (op_smul_le_smul_right hnorm zero_le_one)

def rankOneOp (x y : H) : H →L[ℂ] H :=
  (innerSL ℂ y).smulRight x

omit [CompleteSpace H] in
theorem rankOneOp_apply (x y z : H) :
    rankOneOp x y z = ⟪y, z⟫_ℂ • x := rfl

omit [CompleteSpace H] in
theorem rankOneOp_norm_le (x y : H) : ‖rankOneOp x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    fun z => ?_
  rw [rankOneOp_apply, norm_smul]
  calc ‖⟪y, z⟫_ℂ‖ * ‖x‖ ≤ (‖y‖ * ‖z‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm y z) (norm_nonneg x)
    _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring

theorem rankOneOp_adjoint (x y : H) :
    (rankOneOp x y).adjoint = rankOneOp y x := by
  ext z
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, rankOneOp_apply, rankOneOp_apply,
    inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]

omit [CompleteSpace H] in
theorem rankOneOp_comp_left (A : H →L[ℂ] H) (x y : H) :
    A * rankOneOp x y = rankOneOp (A x) y := by
  ext z
  change A (⟪y, z⟫_ℂ • x) = ⟪y, z⟫_ℂ • A x
  exact map_smul A _ _

theorem rankOneOp_comp_right (x y : H) (A : H →L[ℂ] H) :
    rankOneOp x y * A = rankOneOp x (A.adjoint y) := by
  ext z
  change ⟪y, A z⟫_ℂ • x = ⟪A.adjoint y, z⟫_ℂ • x
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem rankOneOp_self_nonneg (x : H) : 0 ≤ rankOneOp x x := by
  refine op_isPositive_of_symm_nonneg (fun u v => ?_) (fun u => ?_)
  · rw [← ContinuousLinearMap.adjoint_inner_right, rankOneOp_adjoint]
  · rw [rankOneOp_apply, inner_smul_left, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact sq_nonneg _

def rankOneProj {u : H} (hu : ‖u‖ = 1) : OpEffect H where
  val := rankOneOp u u
  property := by
    refine ⟨rankOneOp_self_nonneg u, ?_⟩
    rw [ContinuousLinearMap.le_def]
    refine ⟨(op_selfAdjoint_iff_isSymmetric _).mp
      ((op_isSelfAdjoint_of_nonneg zero_le_one).sub
        (op_isSelfAdjoint_of_nonneg (rankOneOp_self_nonneg u))), fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf]
    change 0 ≤ (⟪x - rankOneOp u u x, x⟫_ℂ).re
    simp only [rankOneOp_apply, inner_sub_left, inner_smul_left, Complex.sub_re]
    rw [inner_self_re_eq_norm_sq x, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hcs : ‖⟪u, x⟫_ℂ‖ ≤ ‖x‖ := by
      calc ‖⟪u, x⟫_ℂ‖ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
        _ = ‖x‖ := by rw [hu, one_mul]
    nlinarith [norm_nonneg ⟪u, x⟫_ℂ, norm_nonneg x]

private theorem opEffectMeasure_map_zero (μ : OpEffectMeasure H) :
    μ.toFun OpEffect.zero = 0 := by
  have hle : (OpEffect.zero (H := H)).val + (OpEffect.zero (H := H)).val ≤ 1 := by
    change (0 : H →L[ℂ] H) + 0 ≤ 1
    simp
  have hadd := μ.map_add OpEffect.zero OpEffect.zero hle
  have heq : OpEffect.add (OpEffect.zero (H := H)) OpEffect.zero hle = OpEffect.zero :=
    Subtype.ext (zero_add (0 : H →L[ℂ] H))
  rw [heq] at hadd
  linarith

theorem opEffectMeasure_nontrivial (μ : OpEffectMeasure H) : Nontrivial H := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have h01 : (OpEffect.zero (H := H)) = OpEffect.one :=
    Subtype.ext (by ext x; exact Subsingleton.elim _ _)
  have h0 := opEffectMeasure_map_zero μ
  rw [h01, μ.map_one] at h0
  linarith

private theorem opEffectMeasure_mono (μ : OpEffectMeasure H) {E₁ E₂ : OpEffect H}
    (h : E₁.val ≤ E₂.val) : μ.toFun E₁ ≤ μ.toFun E₂ := by
  let D : OpEffect H := OpEffect.sub E₁ E₂ h
  have hsum : E₁.val + D.val = E₂.val := add_sub_cancel E₁.val E₂.val
  have hle : E₁.val + D.val ≤ 1 := hsum ▸ E₂.property.2
  have hadd := μ.map_add E₁ D hle
  have heq : OpEffect.add E₁ D hle = E₂ := Subtype.ext hsum
  rw [heq] at hadd
  linarith [μ.nonneg D]

private theorem opEffectMeasure_map_nsmul (μ : OpEffectMeasure H) (n : ℕ) (E : OpEffect H)
    (h : (n : ℝ) • E.val ≤ 1) :
    μ.toFun ⟨(n : ℝ) • E.val, op_smul_nonneg (Nat.cast_nonneg n) E.property.1, h⟩ =
      (n : ℝ) * μ.toFun E := by
  induction n with
  | zero =>
    have heq : (⟨((0 : ℕ) : ℝ) • E.val, op_smul_nonneg (Nat.cast_nonneg 0) E.property.1, h⟩ :
        OpEffect H) = OpEffect.zero := Subtype.ext (by simp [OpEffect.zero])
    rw [heq, opEffectMeasure_map_zero]
    simp
  | succ n ih =>
    have hsplit : ((n + 1 : ℕ) : ℝ) • E.val = (n : ℝ) • E.val + E.val := by
      push_cast
      rw [add_smul, one_smul]
    have hprev : (n : ℝ) • E.val ≤ 1 :=
      (le_add_of_nonneg_right E.property.1).trans (hsplit ▸ h)
    let En : OpEffect H :=
      ⟨(n : ℝ) • E.val, op_smul_nonneg (Nat.cast_nonneg n) E.property.1, hprev⟩
    have hle' : En.val + E.val ≤ 1 := hsplit ▸ h
    have hadd := μ.map_add En E hle'
    have heq : OpEffect.add En E hle' =
        ⟨((n + 1 : ℕ) : ℝ) • E.val,
          op_smul_nonneg (Nat.cast_nonneg (n + 1)) E.property.1, h⟩ :=
      Subtype.ext hsplit.symm
    rw [← heq, hadd, ih hprev]
    push_cast
    ring

private theorem opEffectMeasure_map_inv_nat (μ : OpEffectMeasure H) (m : ℕ) (hm : 0 < m)
    (E : OpEffect H) :
    μ.toFun ⟨(m : ℝ)⁻¹ • E.val,
      op_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) E.property.1,
      (op_smul_le_smul_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) E.property.1).trans
        (by simpa using E.property.2)⟩ = (m : ℝ)⁻¹ * μ.toFun E := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let F : OpEffect H :=
    ⟨(m : ℝ)⁻¹ • E.val,
      op_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) E.property.1,
      (op_smul_le_smul_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) E.property.1).trans
        (by simpa using E.property.2)⟩
  have hmul : (m : ℝ) • F.val = E.val := by
    change (m : ℝ) • ((m : ℝ)⁻¹ • E.val) = E.val
    rw [smul_smul, mul_inv_cancel₀ hmpos.ne', one_smul]
  have hle : (m : ℝ) • F.val ≤ 1 := hmul ▸ E.property.2
  have hns := opEffectMeasure_map_nsmul μ m F hle
  have heq : (⟨(m : ℝ) • F.val, op_smul_nonneg (Nat.cast_nonneg m) F.property.1, hle⟩ :
      OpEffect H) = E := Subtype.ext hmul
  rw [heq] at hns
  have hinv : (m : ℝ)⁻¹ * μ.toFun E = (m : ℝ)⁻¹ * ((m : ℝ) * μ.toFun F) := by rw [hns]
  rw [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul] at hinv
  exact hinv.symm

private theorem opEffectMeasure_map_rat (μ : OpEffectMeasure H) (q : ℚ) (hq : 0 ≤ q)
    (E : OpEffect H) (h : (q : ℝ) • E.val ≤ 1) :
    μ.toFun ⟨(q : ℝ) • E.val, op_smul_nonneg (by exact_mod_cast hq) E.property.1, h⟩ =
      (q : ℝ) * μ.toFun E := by
  let p : ℕ := q.num.toNat
  let m : ℕ := q.den
  have hm : 0 < m := q.pos
  have hp : (p : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hqeq : (q : ℝ) = (p : ℝ) * (m : ℝ)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]
    have hpR : ((q.num : ℤ) : ℝ) = (p : ℝ) := by exact_mod_cast hp.symm
    rw [hpR]
  let F : OpEffect H :=
    ⟨(m : ℝ)⁻¹ • E.val,
      op_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) E.property.1,
      (op_smul_le_smul_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) E.property.1).trans
        (by simpa using E.property.2)⟩
  have hsmul : (p : ℝ) • F.val = (q : ℝ) • E.val := by
    change (p : ℝ) • ((m : ℝ)⁻¹ • E.val) = (q : ℝ) • E.val
    rw [smul_smul, ← hqeq]
  have hple : (p : ℝ) • F.val ≤ 1 := hsmul ▸ h
  have hns := opEffectMeasure_map_nsmul μ p F hple
  have heq : (⟨(p : ℝ) • F.val, op_smul_nonneg (Nat.cast_nonneg p) F.property.1, hple⟩ :
      OpEffect H) =
      ⟨(q : ℝ) • E.val, op_smul_nonneg (by exact_mod_cast hq) E.property.1, h⟩ :=
    Subtype.ext hsmul
  rw [heq] at hns
  rw [hns, opEffectMeasure_map_inv_nat μ m hm E, ← mul_assoc, ← hqeq]

private theorem opEffectMeasure_map_smul_unit (μ : OpEffectMeasure H) (α : ℝ)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (E : OpEffect H) :
    μ.toFun ⟨α • E.val, op_smul_nonneg h0 E.property.1,
      (op_smul_le_smul_right h1 E.property.1).trans (by simpa using E.property.2)⟩ =
      α * μ.toFun E := by
  set Eα : OpEffect H :=
    ⟨α • E.val, op_smul_nonneg h0 E.property.1,
      (op_smul_le_smul_right h1 E.property.1).trans (by simpa using E.property.2)⟩
  rcases h0.eq_or_lt with rfl | h0pos
  · have heq : Eα = OpEffect.zero := Subtype.ext (by simp [Eα, OpEffect.zero])
    rw [heq, opEffectMeasure_map_zero]
    simp
  rcases h1.eq_or_lt with rfl | h1lt
  · have heq : Eα = E := Subtype.ext (by simp [Eα])
    rw [heq, one_mul]
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    rcases (μ.nonneg E).eq_or_lt with hE0 | hEpos
    · obtain ⟨q, hαq, hq1⟩ := exists_rat_btwn h1lt
      have hq0 : 0 ≤ q := by
        have : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (h0pos.trans hαq)
        exact_mod_cast this
      have hqle : (q : ℝ) • E.val ≤ 1 :=
        (op_smul_le_smul_right hq1.le E.property.1).trans (by simpa using E.property.2)
      let EqEff : OpEffect H :=
        ⟨(q : ℝ) • E.val, op_smul_nonneg (by exact_mod_cast hq0) E.property.1, hqle⟩
      have hmono : μ.toFun Eα ≤ μ.toFun EqEff :=
        opEffectMeasure_mono μ (op_smul_le_smul_right hαq.le E.property.1)
      have hqval : μ.toFun EqEff = (q : ℝ) * μ.toFun E :=
        opEffectMeasure_map_rat μ q hq0 E hqle
      rw [hqval, ← hE0, mul_zero] at hmono
      rw [← hE0, mul_zero] at hgt
      linarith
    · have hdiv : α < μ.toFun Eα / μ.toFun E := (lt_div_iff₀ hEpos).mpr hgt
      have hmin : α < min 1 (μ.toFun Eα / μ.toFun E) := lt_min h1lt hdiv
      obtain ⟨q, hαq, hqmin⟩ := exists_rat_btwn hmin
      have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hqmin (min_le_left _ _)
      have hqdiv : (q : ℝ) < μ.toFun Eα / μ.toFun E := lt_of_lt_of_le hqmin (min_le_right _ _)
      have hq0 : 0 ≤ q := by
        have : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (h0pos.trans hαq)
        exact_mod_cast this
      have hqle : (q : ℝ) • E.val ≤ 1 :=
        (op_smul_le_smul_right hq1.le E.property.1).trans (by simpa using E.property.2)
      let EqEff : OpEffect H :=
        ⟨(q : ℝ) • E.val, op_smul_nonneg (by exact_mod_cast hq0) E.property.1, hqle⟩
      have hmono : μ.toFun Eα ≤ μ.toFun EqEff :=
        opEffectMeasure_mono μ (op_smul_le_smul_right hαq.le E.property.1)
      have hqval : μ.toFun EqEff = (q : ℝ) * μ.toFun E :=
        opEffectMeasure_map_rat μ q hq0 E hqle
      have hqmul : (q : ℝ) * μ.toFun E < μ.toFun Eα := (lt_div_iff₀ hEpos).mp hqdiv
      linarith
  · by_contra hlt
    push Not at hlt
    have hEpos : 0 < μ.toFun E := by
      by_contra hle0
      push Not at hle0
      have hE0 : μ.toFun E = 0 := le_antisymm hle0 (μ.nonneg E)
      rw [hE0, mul_zero] at hlt
      linarith [μ.nonneg Eα]
    have hdiv : μ.toFun Eα / μ.toFun E < α := (div_lt_iff₀ hEpos).mpr hlt
    have hmax : max 0 (μ.toFun Eα / μ.toFun E) < α := max_lt h0pos hdiv
    obtain ⟨q, hmaxq, hqα⟩ := exists_rat_btwn hmax
    have hq0R : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmaxq
    have hqdiv : μ.toFun Eα / μ.toFun E < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmaxq
    have hq0 : 0 ≤ q := by exact_mod_cast hq0R.le
    have hqle : (q : ℝ) • E.val ≤ 1 :=
      (op_smul_le_smul_right hqα.le E.property.1).trans Eα.property.2
    let EqEff : OpEffect H := ⟨(q : ℝ) • E.val, op_smul_nonneg hq0R.le E.property.1, hqle⟩
    have hmono : μ.toFun EqEff ≤ μ.toFun Eα :=
      opEffectMeasure_mono μ (op_smul_le_smul_right hqα.le E.property.1)
    have hqval : μ.toFun EqEff = (q : ℝ) * μ.toFun E :=
      opEffectMeasure_map_rat μ q hq0 E hqle
    have hqmul : μ.toFun Eα < (q : ℝ) * μ.toFun E := (div_lt_iff₀ hEpos).mp hqdiv
    linarith

private def scaleOpEffect (A : H →L[ℂ] H) (hA : 0 ≤ A) : OpEffect H where
  val := (‖A‖ + 1)⁻¹ • A
  property := by
    have hc : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
    refine ⟨op_smul_nonneg (inv_nonneg.mpr hc.le) hA, ?_⟩
    have hle1 : A ≤ (‖A‖ + 1) • (1 : H →L[ℂ] H) :=
      (op_le_norm_smul_one hA).trans (op_smul_le_smul_right (by linarith) zero_le_one)
    have hle2 := smul_le_smul_of_nonneg_left hle1 (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hle2

private def opConeVal (μ : OpEffectMeasure H) (A : H →L[ℂ] H) (hA : 0 ≤ A) : ℝ :=
  (‖A‖ + 1) * μ.toFun (scaleOpEffect A hA)

private theorem opConeVal_eq_of_smul (μ : OpEffectMeasure H) {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {c : ℝ} (hc : 0 < c) (hce : c⁻¹ • A ≤ 1) :
    opConeVal μ A hA =
      c * μ.toFun ⟨c⁻¹ • A, op_smul_nonneg (inv_nonneg.mpr hc.le) hA, hce⟩ := by
  let a : ℝ := ‖A‖ + 1
  have ha : 0 < a := by linarith [norm_nonneg A]
  let M : ℝ := max a c
  have hMpos : 0 < M := lt_of_lt_of_le ha (le_max_left a c)
  have haM : a ≤ M := le_max_left a c
  have hcM : c ≤ M := le_max_right a c
  let E₁ : OpEffect H := scaleOpEffect A hA
  let E₂ : OpEffect H := ⟨c⁻¹ • A, op_smul_nonneg (inv_nonneg.mpr hc.le) hA, hce⟩
  have h1 := opEffectMeasure_map_smul_unit μ (a / M) (div_nonneg ha.le hMpos.le)
    ((div_le_one hMpos).mpr haM) E₁
  have h2 := opEffectMeasure_map_smul_unit μ (c / M) (div_nonneg hc.le hMpos.le)
    ((div_le_one hMpos).mpr hcM) E₂
  have hsame : (a / M) • E₁.val = (c / M) • E₂.val := by
    change (a / M) • (a⁻¹ • A) = (c / M) • (c⁻¹ • A)
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [ha.ne', hc.ne', hMpos.ne']
  have heq : (⟨(a / M) • E₁.val, op_smul_nonneg (div_nonneg ha.le hMpos.le) E₁.property.1,
      (op_smul_le_smul_right ((div_le_one hMpos).mpr haM) E₁.property.1).trans
        (by simpa using E₁.property.2)⟩ : OpEffect H) =
      ⟨(c / M) • E₂.val, op_smul_nonneg (div_nonneg hc.le hMpos.le) E₂.property.1,
      (op_smul_le_smul_right ((div_le_one hMpos).mpr hcM) E₂.property.1).trans
        (by simpa using E₂.property.2)⟩ := Subtype.ext hsame
  rw [heq] at h1
  have h3 : (a / M) * μ.toFun E₁ = (c / M) * μ.toFun E₂ := h1.symm.trans h2
  have h4 : M * ((a / M) * μ.toFun E₁) = M * ((c / M) * μ.toFun E₂) := congrArg (M * ·) h3
  have hL : M * ((a / M) * μ.toFun E₁) = a * μ.toFun E₁ := by field_simp [hMpos.ne']
  have hR : M * ((c / M) * μ.toFun E₂) = c * μ.toFun E₂ := by field_simp [hMpos.ne']
  rw [hL, hR] at h4
  exact h4

private theorem opConeVal_eq_effect (μ : OpEffectMeasure H) (E : OpEffect H) :
    opConeVal μ E.val E.property.1 = μ.toFun E := by
  have hle : (1 : ℝ)⁻¹ • E.val ≤ 1 := by simpa using E.property.2
  have h := opConeVal_eq_of_smul μ E.property.1 zero_lt_one hle
  have heq : (⟨(1 : ℝ)⁻¹ • E.val, op_smul_nonneg (inv_nonneg.mpr zero_le_one) E.property.1, hle⟩ :
      OpEffect H) = E := Subtype.ext (by simp)
  rw [heq, one_mul] at h
  exact h

private theorem opConeVal_nonneg (μ : OpEffectMeasure H) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ opConeVal μ A hA :=
  mul_nonneg (by linarith [norm_nonneg A]) (μ.nonneg _)

private theorem opConeVal_zero (μ : OpEffectMeasure H) :
    opConeVal μ 0 le_rfl = 0 := by
  simpa [OpEffect.zero] using
    (opConeVal_eq_effect μ (OpEffect.zero (H := H))).trans (opEffectMeasure_map_zero μ)

private theorem opConeVal_one (μ : OpEffectMeasure H) :
    opConeVal μ 1 zero_le_one = 1 := by
  simpa [OpEffect.one] using
    (opConeVal_eq_effect μ (OpEffect.one (H := H))).trans μ.map_one

private theorem opConeVal_smul (μ : OpEffectMeasure H) {r : ℝ} (hr : 0 ≤ r)
    {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    opConeVal μ (r • A) (op_smul_nonneg hr hA) = r * opConeVal μ A hA := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp only [zero_smul, zero_mul]
    exact opConeVal_zero μ
  · let a : ℝ := ‖A‖ + 1
    have ha : 0 < a := by linarith [norm_nonneg A]
    let c : ℝ := r * a
    have hc : 0 < c := mul_pos hrpos ha
    have hsm : c⁻¹ • (r • A) = (scaleOpEffect A hA).val := by
      change (r * a)⁻¹ • (r • A) = a⁻¹ • A
      rw [smul_smul]
      congr 1
      field_simp [hrpos.ne', ha.ne']
    have hce : c⁻¹ • (r • A) ≤ 1 := hsm ▸ (scaleOpEffect A hA).property.2
    have h := opConeVal_eq_of_smul μ (op_smul_nonneg hr hA) hc hce
    have heq : (⟨c⁻¹ • (r • A),
        op_smul_nonneg (inv_nonneg.mpr hc.le) (op_smul_nonneg hr hA), hce⟩ :
        OpEffect H) = scaleOpEffect A hA := Subtype.ext hsm
    rw [heq] at h
    change opConeVal μ (r • A) (op_smul_nonneg hr hA) =
      r * (a * μ.toFun (scaleOpEffect A hA))
    rw [h]
    simp only [c]
    ring

private theorem opConeVal_add (μ : OpEffectMeasure H) {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    opConeVal μ (A + B) (add_nonneg hA hB) = opConeVal μ A hA + opConeVal μ B hB := by
  let c : ℝ := ‖A‖ + ‖B‖ + 1
  have hc : 0 < c := by linarith [norm_nonneg A, norm_nonneg B]
  have hABle : A + B ≤ c • (1 : H →L[ℂ] H) := by
    calc A + B ≤ ‖A‖ • (1 : H →L[ℂ] H) + ‖B‖ • (1 : H →L[ℂ] H) :=
          add_le_add (op_le_norm_smul_one hA) (op_le_norm_smul_one hB)
      _ = (‖A‖ + ‖B‖) • (1 : H →L[ℂ] H) := (add_smul ‖A‖ ‖B‖ 1).symm
      _ ≤ c • (1 : H →L[ℂ] H) := op_smul_le_smul_right (by linarith) zero_le_one
  have hAle : A ≤ c • (1 : H →L[ℂ] H) := (le_add_of_nonneg_right hB).trans hABle
  have hBle : B ≤ c • (1 : H →L[ℂ] H) := (le_add_of_nonneg_left hA).trans hABle
  have hAc : c⁻¹ • A ≤ 1 := by
    have := smul_le_smul_of_nonneg_left hAle (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  have hBc : c⁻¹ • B ≤ 1 := by
    have := smul_le_smul_of_nonneg_left hBle (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  have hABc : c⁻¹ • (A + B) ≤ 1 := by
    have := smul_le_smul_of_nonneg_left hABle (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  let EA : OpEffect H := ⟨c⁻¹ • A, op_smul_nonneg (inv_nonneg.mpr hc.le) hA, hAc⟩
  let EB : OpEffect H := ⟨c⁻¹ • B, op_smul_nonneg (inv_nonneg.mpr hc.le) hB, hBc⟩
  have hsum : EA.val + EB.val = c⁻¹ • (A + B) := (smul_add c⁻¹ A B).symm
  have hsum_le : EA.val + EB.val ≤ 1 := hsum ▸ hABc
  rw [opConeVal_eq_of_smul μ (add_nonneg hA hB) hc hABc,
    opConeVal_eq_of_smul μ hA hc hAc,
    opConeVal_eq_of_smul μ hB hc hBc]
  have heq : (⟨c⁻¹ • (A + B), op_smul_nonneg (inv_nonneg.mpr hc.le) (add_nonneg hA hB),
      hABc⟩ : OpEffect H) = OpEffect.add EA EB hsum_le := Subtype.ext hsum.symm
  rw [heq, μ.map_add EA EB hsum_le, mul_add]

private def opExtSA (μ : OpEffectMeasure H) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) : ℝ :=
  opConeVal μ (‖A‖ • (1 : H →L[ℂ] H) + A)
    (by
      have h := op_neg_norm_smul_one_le_of_selfAdjoint hA
      have h' := sub_nonneg.mpr h
      simpa [sub_neg_eq_add, add_comm] using h') -
  opConeVal μ (‖A‖ • (1 : H →L[ℂ] H)) (op_smul_nonneg (norm_nonneg A) zero_le_one)

private theorem opExtSA_eq_sub (μ : OpEffectMeasure H) {A P Q : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : A = P - Q) :
    opExtSA μ A hA = opConeVal μ P hP - opConeVal μ Q hQ := by
  have hP0 : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) + A := by
    have h1 := sub_nonneg.mpr (op_neg_norm_smul_one_le_of_selfAdjoint hA)
    simpa [sub_neg_eq_add, add_comm] using h1
  have hQ0 : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) := op_smul_nonneg (norm_nonneg A) zero_le_one
  have hsum : P + ‖A‖ • (1 : H →L[ℂ] H) = Q + (‖A‖ • (1 : H →L[ℂ] H) + A) := by
    rw [h]
    abel
  have h1 := opConeVal_add μ hP hQ0
  have h2 := opConeVal_add μ hQ hP0
  have hEq : opConeVal μ (P + ‖A‖ • (1 : H →L[ℂ] H)) (add_nonneg hP hQ0) =
      opConeVal μ (Q + (‖A‖ • (1 : H →L[ℂ] H) + A)) (add_nonneg hQ hP0) := by
    congr 1
  rw [h1, h2] at hEq
  unfold opExtSA
  linarith

private theorem opExtSA_nonneg_eq (μ : OpEffectMeasure H) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    opExtSA μ A (op_isSelfAdjoint_of_nonneg hA) = opConeVal μ A hA := by
  have h := opExtSA_eq_sub μ (op_isSelfAdjoint_of_nonneg hA) hA le_rfl (sub_zero A).symm
  rw [opConeVal_zero, sub_zero] at h
  exact h

private theorem opExtSA_add (μ : OpEffectMeasure H) {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    opExtSA μ (A + B) (hA.add hB) = opExtSA μ A hA + opExtSA μ B hB := by
  have hPA : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) + A := by
    simpa [sub_neg_eq_add, add_comm] using
      sub_nonneg.mpr (op_neg_norm_smul_one_le_of_selfAdjoint hA)
  have hQA : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) := op_smul_nonneg (norm_nonneg A) zero_le_one
  have hPB : 0 ≤ ‖B‖ • (1 : H →L[ℂ] H) + B := by
    simpa [sub_neg_eq_add, add_comm] using
      sub_nonneg.mpr (op_neg_norm_smul_one_le_of_selfAdjoint hB)
  have hQB : 0 ≤ ‖B‖ • (1 : H →L[ℂ] H) := op_smul_nonneg (norm_nonneg B) zero_le_one
  have hdec : A + B = ((‖A‖ • 1 + A) + (‖B‖ • 1 + B)) - (‖A‖ • 1 + ‖B‖ • 1) := by abel
  rw [opExtSA_eq_sub μ (hA.add hB) (add_nonneg hPA hPB) (add_nonneg hQA hQB) hdec,
    opConeVal_add μ hPA hPB, opConeVal_add μ hQA hQB]
  unfold opExtSA
  ring

private theorem opExtSA_smul (μ : OpEffectMeasure H) (r : ℝ) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    opExtSA μ (r • A) (op_isSelfAdjoint_smul_real r hA) =
      r * opExtSA μ A hA := by
  have hP : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) + A := by
    simpa [sub_neg_eq_add, add_comm] using
      sub_nonneg.mpr (op_neg_norm_smul_one_le_of_selfAdjoint hA)
  have hQ : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) := op_smul_nonneg (norm_nonneg A) zero_le_one
  have hrA : IsSelfAdjoint (r • A) := op_isSelfAdjoint_smul_real r hA
  by_cases hr : 0 ≤ r
  · have hdec : r • A = r • (‖A‖ • (1 : H →L[ℂ] H) + A) - r • (‖A‖ • (1 : H →L[ℂ] H)) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [opExtSA_eq_sub μ hrA (op_smul_nonneg hr hP) (op_smul_nonneg hr hQ) hdec,
      opConeVal_smul μ hr hP, opConeVal_smul μ hr hQ]
    unfold opExtSA
    ring
  · push Not at hr
    have hs : 0 ≤ -r := by linarith
    have hdec : r • A = (-r) • (‖A‖ • (1 : H →L[ℂ] H)) -
        (-r) • (‖A‖ • (1 : H →L[ℂ] H) + A) := by
      rw [← smul_sub, neg_smul, ← smul_neg]
      congr 1
      abel
    rw [opExtSA_eq_sub μ hrA (op_smul_nonneg hs hQ) (op_smul_nonneg hs hP) hdec,
      opConeVal_smul μ hs hQ, opConeVal_smul μ hs hP]
    unfold opExtSA
    ring

private theorem opExtSA_abs_le_norm (μ : OpEffectMeasure H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) : |opExtSA μ A hA| ≤ ‖A‖ := by
  have hhi : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) - A :=
    sub_nonneg.mpr (op_le_norm_smul_one_of_selfAdjoint hA)
  have hlo : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) + A := by
    simpa [sub_neg_eq_add, add_comm] using
      sub_nonneg.mpr (op_neg_norm_smul_one_le_of_selfAdjoint hA)
  have h1 : 0 ≤ opConeVal μ (‖A‖ • (1 : H →L[ℂ] H) - A) hhi := opConeVal_nonneg μ hhi
  have h2 : 0 ≤ opConeVal μ (‖A‖ • (1 : H →L[ℂ] H) + A) hlo := opConeVal_nonneg μ hlo
  have hN : opConeVal μ (‖A‖ • (1 : H →L[ℂ] H)) (op_smul_nonneg (norm_nonneg A) zero_le_one) =
      ‖A‖ := by
    rw [opConeVal_smul μ (norm_nonneg A) zero_le_one, opConeVal_one, mul_one]
  have hsub : opExtSA μ (‖A‖ • (1 : H →L[ℂ] H) - A) (op_isSelfAdjoint_of_nonneg hhi) =
      ‖A‖ - opExtSA μ A hA := by
    have hA1 : IsSelfAdjoint (‖A‖ • (1 : H →L[ℂ] H)) :=
      op_isSelfAdjoint_of_nonneg (op_smul_nonneg (norm_nonneg A) zero_le_one)
    have hneg : opExtSA μ (-A) hA.neg = -opExtSA μ A hA := by
      have := opExtSA_smul μ (-1) hA
      simpa using this
    have := opExtSA_add μ hA1 hA.neg
    rw [opExtSA_nonneg_eq μ (op_smul_nonneg (norm_nonneg A) zero_le_one), hN, hneg] at this
    simpa [sub_eq_add_neg] using this
  rw [opExtSA_nonneg_eq μ hhi] at hsub
  have hlo_eq : opExtSA μ A hA =
      opConeVal μ (‖A‖ • (1 : H →L[ℂ] H) + A) hlo - ‖A‖ := by
    unfold opExtSA
    rw [hN]
  rw [abs_le]
  constructor <;> linarith

def reOp (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • (T + T.adjoint)

def imOp (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (T - T.adjoint))

theorem reOp_isSelfAdjoint (T : H →L[ℂ] H) : IsSelfAdjoint (reOp T) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, reOp, map_smulₛₗ, map_add,
    ContinuousLinearMap.adjoint_adjoint, Complex.conj_ofReal, add_comm]

theorem imOp_isSelfAdjoint (T : H →L[ℂ] H) : IsSelfAdjoint (imOp T) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, imOp, map_smulₛₗ, map_smulₛₗ,
    map_sub, ContinuousLinearMap.adjoint_adjoint, Complex.conj_ofReal,
    map_neg, Complex.conj_I, neg_neg]
  ext x
  simp only [_root_.smul_apply, _root_.sub_apply]
  module

theorem reOp_add_I_smul_imOp (T : H →L[ℂ] H) :
    reOp T + Complex.I • imOp T = T := by
  ext x
  simp only [reOp, imOp, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    smul_add, smul_sub, smul_neg, neg_smul, smul_smul]
  have hI2 : Complex.I * (((1 / 2 : ℝ) : ℂ) * Complex.I) = -((1 / 2 : ℝ) : ℂ) := by
    calc Complex.I * (((1 / 2 : ℝ) : ℂ) * Complex.I)
        = ((1 / 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -((1 / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hI2]
  simp only [_root_.smul_apply, neg_smul, neg_neg]
  have hcomb : ((1 / 2 : ℝ) : ℂ) • T x + ((1 / 2 : ℝ) : ℂ) • T.adjoint x +
      (((1 / 2 : ℝ) : ℂ) • T x - ((1 / 2 : ℝ) : ℂ) • T.adjoint x) =
      (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • T x := by module
  rw [hcomb, show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul]

theorem reOp_of_selfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) : reOp A = A := by
  have hadj : A.adjoint = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hA.star_eq
  ext x
  simp only [reOp, hadj, _root_.smul_apply, _root_.add_apply]
  rw [← two_smul ℂ, smul_smul]
  norm_num

theorem imOp_of_selfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) : imOp A = 0 := by
  have hadj : A.adjoint = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hA.star_eq
  simp [imOp, hadj]

theorem reOp_add (T S : H →L[ℂ] H) : reOp (T + S) = reOp T + reOp S := by
  ext x
  simp only [reOp, map_add, _root_.smul_apply, _root_.add_apply]
  rw [← smul_add]
  congr 1
  abel

theorem imOp_add (T S : H →L[ℂ] H) : imOp (T + S) = imOp T + imOp S := by
  ext x
  simp only [imOp, map_add, _root_.smul_apply, _root_.add_apply, _root_.sub_apply]
  rw [← smul_add, ← smul_add]
  congr 2
  abel

theorem reOp_smul_real (r : ℝ) (T : H →L[ℂ] H) : reOp ((r : ℂ) • T) = r • reOp T := by
  ext x
  simp only [reOp, map_smulₛₗ, Complex.conj_ofReal, _root_.smul_apply, _root_.add_apply]
  rw [← smul_add, smul_comm, Complex.coe_smul]

theorem imOp_smul_real (r : ℝ) (T : H →L[ℂ] H) : imOp ((r : ℂ) • T) = r • imOp T := by
  ext x
  simp only [imOp, map_smulₛₗ, Complex.conj_ofReal, _root_.smul_apply, _root_.sub_apply]
  rw [← smul_sub, smul_comm (-Complex.I), smul_comm, Complex.coe_smul]

theorem reOp_smul_I (T : H →L[ℂ] H) : reOp (Complex.I • T) = -imOp T := by
  ext x
  simp only [reOp, imOp, map_smulₛₗ, Complex.conj_I, _root_.smul_apply, _root_.add_apply,
    _root_.sub_apply, _root_.neg_apply]
  module

theorem imOp_smul_I (T : H →L[ℂ] H) : imOp (Complex.I • T) = reOp T := by
  ext x
  simp only [reOp, imOp, map_smulₛₗ, Complex.conj_I, _root_.smul_apply, _root_.add_apply,
    _root_.sub_apply, smul_add, smul_sub, smul_neg, neg_smul, smul_smul]
  have hI : ((1 / 2 : ℝ) : ℂ) * (-Complex.I * Complex.I) = ((1 / 2 : ℝ) : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg, mul_one]
  simp only [_root_.neg_apply, _root_.smul_apply, hI]
  module

theorem norm_reOp_le (T : H →L[ℂ] H) : ‖reOp T‖ ≤ ‖T‖ := by
  unfold reOp
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖T + T.adjoint‖
      ≤ (1 / 2 : ℝ) * (‖T‖ + ‖T.adjoint‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le T T.adjoint) (by norm_num)
    _ = ‖T‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

theorem reOp_adjoint (T : H →L[ℂ] H) : reOp T.adjoint = reOp T := by
  simp [reOp, ContinuousLinearMap.adjoint_adjoint, add_comm]

theorem imOp_adjoint (T : H →L[ℂ] H) : imOp T.adjoint = -imOp T := by
  ext x
  simp only [imOp, ContinuousLinearMap.adjoint_adjoint, _root_.smul_apply, _root_.sub_apply,
    _root_.neg_apply]
  rw [← neg_sub (T x) (T.adjoint x), smul_neg, smul_neg]

private def buschLinear (μ : OpEffectMeasure H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun T :=
    (opExtSA μ (reOp T) (reOp_isSelfAdjoint T) : ℂ) +
      Complex.I * (opExtSA μ (imOp T) (imOp_isSelfAdjoint T) : ℂ)
  map_add' T S := by
    have hre : opExtSA μ (reOp (T + S)) (reOp_isSelfAdjoint (T + S)) =
        opExtSA μ (reOp T) (reOp_isSelfAdjoint T) +
          opExtSA μ (reOp S) (reOp_isSelfAdjoint S) := by
      rw [← opExtSA_add μ (reOp_isSelfAdjoint T) (reOp_isSelfAdjoint S)]
      congr 1
      exact reOp_add T S
    have him : opExtSA μ (imOp (T + S)) (imOp_isSelfAdjoint (T + S)) =
        opExtSA μ (imOp T) (imOp_isSelfAdjoint T) +
          opExtSA μ (imOp S) (imOp_isSelfAdjoint S) := by
      rw [← opExtSA_add μ (imOp_isSelfAdjoint T) (imOp_isSelfAdjoint S)]
      congr 1
      exact imOp_add T S
    rw [hre, him]
    push_cast
    ring
  map_smul' c T := by
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have hre_split : reOp (c • T) = c.re • reOp T + (-c.im) • imOp T := by
      conv_lhs => rw [hc, add_smul, mul_comm (c.im : ℂ) Complex.I, mul_smul]
      rw [reOp_add, reOp_smul_real, reOp_smul_I, imOp_smul_real, neg_smul]
    have him_split : imOp (c • T) = c.re • imOp T + c.im • reOp T := by
      conv_lhs => rw [hc, add_smul, mul_comm (c.im : ℂ) Complex.I, mul_smul]
      rw [imOp_add, imOp_smul_real, imOp_smul_I, reOp_smul_real]
    have hre : opExtSA μ (reOp (c • T)) (reOp_isSelfAdjoint (c • T)) =
        c.re * opExtSA μ (reOp T) (reOp_isSelfAdjoint T) -
          c.im * opExtSA μ (imOp T) (imOp_isSelfAdjoint T) := by
      have h1 := opExtSA_add μ
        (op_isSelfAdjoint_smul_real c.re (reOp_isSelfAdjoint T))
        (op_isSelfAdjoint_smul_real (-c.im) (imOp_isSelfAdjoint T))
      rw [opExtSA_smul μ c.re (reOp_isSelfAdjoint T),
        opExtSA_smul μ (-c.im) (imOp_isSelfAdjoint T)] at h1
      have h2 : opExtSA μ (reOp (c • T)) (reOp_isSelfAdjoint (c • T)) =
          opExtSA μ (c.re • reOp T + (-c.im) • imOp T)
            ((op_isSelfAdjoint_smul_real c.re (reOp_isSelfAdjoint T)).add
              (op_isSelfAdjoint_smul_real (-c.im) (imOp_isSelfAdjoint T))) := by
        congr 1
      rw [h2, h1]
      ring
    have him : opExtSA μ (imOp (c • T)) (imOp_isSelfAdjoint (c • T)) =
        c.re * opExtSA μ (imOp T) (imOp_isSelfAdjoint T) +
          c.im * opExtSA μ (reOp T) (reOp_isSelfAdjoint T) := by
      have h1 := opExtSA_add μ
        (op_isSelfAdjoint_smul_real c.re (imOp_isSelfAdjoint T))
        (op_isSelfAdjoint_smul_real c.im (reOp_isSelfAdjoint T))
      rw [opExtSA_smul μ c.re (imOp_isSelfAdjoint T),
        opExtSA_smul μ c.im (reOp_isSelfAdjoint T)] at h1
      have h2 : opExtSA μ (imOp (c • T)) (imOp_isSelfAdjoint (c • T)) =
          opExtSA μ (c.re • imOp T + c.im • reOp T)
            ((op_isSelfAdjoint_smul_real c.re (imOp_isSelfAdjoint T)).add
              (op_isSelfAdjoint_smul_real c.im (reOp_isSelfAdjoint T))) := by
        congr 1
      rw [h2, h1]
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [hre, him]
    apply Complex.ext <;> simp

private theorem buschLinear_norm_le (μ : OpEffectMeasure H) (T : H →L[ℂ] H) :
    ‖buschLinear μ T‖ ≤ ‖T‖ := by
  by_cases h0 : buschLinear μ T = 0
  · rw [h0, norm_zero]
    exact norm_nonneg T
  · have hpos : 0 < ‖buschLinear μ T‖ := norm_pos_iff.mpr h0
    let u : ℂ := starRingEnd ℂ (buschLinear μ T) / (‖buschLinear μ T‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    have hu_mul : (buschLinear μ (u • T)).re = ‖buschLinear μ T‖ := by
      rw [map_smul, smul_eq_mul]
      dsimp [u]
      rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_div, Complex.ofReal_re, sq, mul_div_cancel_right₀ _ hpos.ne']
    have hre_eq : (buschLinear μ (u • T)).re =
        opExtSA μ (reOp (u • T)) (reOp_isSelfAdjoint (u • T)) := by
      change ((opExtSA μ (reOp (u • T)) (reOp_isSelfAdjoint (u • T)) : ℂ) +
        Complex.I * (opExtSA μ (imOp (u • T)) (imOp_isSelfAdjoint (u • T)) : ℂ)).re = _
      simp
    calc ‖buschLinear μ T‖ = (buschLinear μ (u • T)).re := hu_mul.symm
      _ = opExtSA μ (reOp (u • T)) (reOp_isSelfAdjoint (u • T)) := hre_eq
      _ ≤ |opExtSA μ (reOp (u • T)) (reOp_isSelfAdjoint (u • T))| := le_abs_self _
      _ ≤ ‖reOp (u • T)‖ := opExtSA_abs_le_norm μ (reOp_isSelfAdjoint (u • T))
      _ ≤ ‖u • T‖ := norm_reOp_le (u • T)
      _ = ‖T‖ := by rw [norm_smul, hu_norm, one_mul]

def buschState (μ : OpEffectMeasure H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous (buschLinear μ) 1 (fun T => by
    rw [one_mul]
    exact buschLinear_norm_le μ T)

theorem buschState_selfAdjoint (μ : OpEffectMeasure H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    buschState μ A = (opExtSA μ A hA : ℂ) := by
  change (opExtSA μ (reOp A) (reOp_isSelfAdjoint A) : ℂ) +
    Complex.I * (opExtSA μ (imOp A) (imOp_isSelfAdjoint A) : ℂ) = (opExtSA μ A hA : ℂ)
  have hre : opExtSA μ (reOp A) (reOp_isSelfAdjoint A) = opExtSA μ A hA := by
    congr 1
    exact reOp_of_selfAdjoint hA
  have him : opExtSA μ (imOp A) (imOp_isSelfAdjoint A) = 0 := by
    have h0 : imOp A = 0 := imOp_of_selfAdjoint hA
    have h1 : opExtSA μ (imOp A) (imOp_isSelfAdjoint A) =
        opExtSA μ 0 (op_isSelfAdjoint_of_nonneg le_rfl) := by congr 1
    rw [h1, opExtSA_nonneg_eq μ le_rfl, opConeVal_zero]
  rw [hre, him]
  simp

theorem buschState_selfAdjoint_im (μ : OpEffectMeasure H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) : (buschState μ A).im = 0 := by
  rw [buschState_selfAdjoint μ hA, Complex.ofReal_im]

theorem buschState_nonneg (μ : OpEffectMeasure H) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ (buschState μ A).re ∧ (buschState μ A).im = 0 := by
  rw [buschState_selfAdjoint μ (op_isSelfAdjoint_of_nonneg hA),
    opExtSA_nonneg_eq μ hA, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨opConeVal_nonneg μ hA, rfl⟩

theorem buschState_effect (μ : OpEffectMeasure H) (E : OpEffect H) :
    buschState μ E.val = (μ.toFun E : ℂ) := by
  rw [buschState_selfAdjoint μ (op_isSelfAdjoint_of_nonneg E.property.1),
    opExtSA_nonneg_eq μ E.property.1, opConeVal_eq_effect μ E]

theorem buschState_one (μ : OpEffectMeasure H) : buschState μ 1 = 1 := by
  simpa [OpEffect.one] using
    (buschState_effect μ (OpEffect.one (H := H))).trans (by rw [μ.map_one, Complex.ofReal_one])

theorem buschState_norm (μ : OpEffectMeasure H) : ‖buschState μ‖ = 1 := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le (buschLinear μ) zero_le_one _
  · have h1 : ‖buschState μ 1‖ ≤ ‖buschState μ‖ * ‖(1 : H →L[ℂ] H)‖ :=
      (buschState μ).le_opNorm 1
    have hid : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
    rw [buschState_one, norm_one] at h1
    nlinarith [norm_nonneg (buschState μ)]

theorem buschState_adjoint (μ : OpEffectMeasure H) (T : H →L[ℂ] H) :
    buschState μ T.adjoint = star (buschState μ T) := by
  change (opExtSA μ (reOp T.adjoint) (reOp_isSelfAdjoint T.adjoint) : ℂ) +
      Complex.I * (opExtSA μ (imOp T.adjoint) (imOp_isSelfAdjoint T.adjoint) : ℂ) =
    star ((opExtSA μ (reOp T) (reOp_isSelfAdjoint T) : ℂ) +
      Complex.I * (opExtSA μ (imOp T) (imOp_isSelfAdjoint T) : ℂ))
  have hre : opExtSA μ (reOp T.adjoint) (reOp_isSelfAdjoint T.adjoint) =
      opExtSA μ (reOp T) (reOp_isSelfAdjoint T) := by
    congr 1
    exact reOp_adjoint T
  have him : opExtSA μ (imOp T.adjoint) (imOp_isSelfAdjoint T.adjoint) =
      -opExtSA μ (imOp T) (imOp_isSelfAdjoint T) := by
    have h1 : opExtSA μ (imOp T.adjoint) (imOp_isSelfAdjoint T.adjoint) =
        opExtSA μ (-imOp T) (imOp_isSelfAdjoint T).neg := by
      congr 1
      exact imOp_adjoint T
    rw [h1]
    simpa using opExtSA_smul μ (-1) (imOp_isSelfAdjoint T)
  rw [hre, him]
  apply Complex.ext <;> simp

theorem buschState_mono_re (μ : OpEffectMeasure H) {A B : H →L[ℂ] H} (h : A ≤ B) :
    (buschState μ A).re ≤ (buschState μ B).re := by
  have hsub : 0 ≤ B - A := sub_nonneg.mpr h
  have hnn := (buschState_nonneg μ hsub).1
  rw [map_sub, Complex.sub_re] at hnn
  linarith

theorem buschState_cauchy_schwarz (μ : OpEffectMeasure H) (A B : H →L[ℂ] H) :
    ‖buschState μ (A.adjoint * B)‖ ^ 2 ≤
      (buschState μ (A.adjoint * A)).re * (buschState μ (B.adjoint * B)).re := by
  set a : ℝ := (buschState μ (A.adjoint * A)).re
  set b : ℝ := (buschState μ (B.adjoint * B)).re
  set w : ℂ := buschState μ (A.adjoint * B)
  have ha : 0 ≤ a := (buschState_nonneg μ (op_adjoint_mul_self_nonneg A)).1
  have hb : 0 ≤ b := (buschState_nonneg μ (op_adjoint_mul_self_nonneg B)).1
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * ‖w‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 * b := by
    intro t
    let z : ℂ := (t : ℂ) * starRingEnd ℂ w
    have hnn := (buschState_nonneg μ (op_adjoint_mul_self_nonneg (A + z • B))).1
    have hexp : (A + z • B).adjoint * (A + z • B) =
        A.adjoint * A + (starRingEnd ℂ z) • (B.adjoint * A) + z • (A.adjoint * B) +
          (starRingEnd ℂ z * z) • (B.adjoint * B) := by
      rw [map_add, map_smulₛₗ, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, mul_smul_comm, smul_smul]
      abel
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul] at hnn
    have hBA : buschState μ (B.adjoint * A) = starRingEnd ℂ w := by
      have hadj : (A.adjoint * B).adjoint = B.adjoint * A := by
        change (A.adjoint ∘L B).adjoint = B.adjoint ∘L A
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rw [← hadj, buschState_adjoint, Complex.star_def]
    rw [hBA] at hnn
    have hzw : z * buschState μ (A.adjoint * B) = ((t * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      change z * w = _
      dsimp [z]
      rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hszw : starRingEnd ℂ z * starRingEnd ℂ w = ((t * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [z]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_assoc, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hszz : starRingEnd ℂ z * z = ((t ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [z]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]
      calc (t : ℂ) * w * ((t : ℂ) * starRingEnd ℂ w)
          = ((t : ℂ) ^ 2) * (w * starRingEnd ℂ w) := by ring
        _ = ((t ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
              ← Complex.ofReal_mul]
    simp only [smul_eq_mul, hzw, hszw, hszz, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul] at hnn
    change 0 ≤ a + t * ‖w‖ ^ 2 + t * ‖w‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 * b at hnn
    linarith
  by_cases hw : w = 0
  · rw [hw, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg ha hb
  · have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rcases hb.eq_or_lt with hb0 | hbpos
    · have hbad := hquad (-(a + 1) / (2 * ‖w‖ ^ 2))
      rw [← hb0, mul_zero, add_zero] at hbad
      have hsimp : 2 * (-(a + 1) / (2 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 = -(a + 1) := by
        field_simp [hw2.ne']
      rw [hsimp] at hbad
      linarith
    · have hopt := hquad (-1 / b)
      have hcalc : a + 2 * (-1 / b) * ‖w‖ ^ 2 + (-1 / b) ^ 2 * ‖w‖ ^ 2 * b =
          a - ‖w‖ ^ 2 / b := by
        field_simp [hbpos.ne']
        ring
      rw [hcalc] at hopt
      have hle : ‖w‖ ^ 2 / b ≤ a := by linarith
      exact (div_le_iff₀ hbpos).mp hle

theorem buschState_unique_linear (μ : OpEffectMeasure H) (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (hψ : ∀ E : OpEffect H, ψ E.val = (μ.toFun E : ℂ)) :
    ∀ T : H →L[ℂ] H, ψ T = buschState μ T := by
  have hpos : ∀ {A : H →L[ℂ] H} (hA : 0 ≤ A), ψ A = (opConeVal μ A hA : ℂ) := by
    intro A hA
    have hc : (‖A‖ + 1) ≠ 0 := by linarith [norm_nonneg A]
    have hsc : A = ((‖A‖ + 1 : ℝ) : ℂ) • (scaleOpEffect A hA).val := by
      change A = ((‖A‖ + 1 : ℝ) : ℂ) • ((‖A‖ + 1)⁻¹ • A)
      rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    conv_lhs => rw [hsc]
    rw [map_smul, hψ (scaleOpEffect A hA), smul_eq_mul, ← Complex.ofReal_mul]
    rfl
  have hsa : ∀ {A : H →L[ℂ] H} (hA : IsSelfAdjoint A), ψ A = (opExtSA μ A hA : ℂ) := by
    intro A hA
    have hP : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) + A := by
      simpa [sub_neg_eq_add, add_comm] using
        sub_nonneg.mpr (op_neg_norm_smul_one_le_of_selfAdjoint hA)
    have hQ : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) := op_smul_nonneg (norm_nonneg A) zero_le_one
    have hsub : A = (‖A‖ • (1 : H →L[ℂ] H) + A) - ‖A‖ • (1 : H →L[ℂ] H) := by abel
    conv_lhs => rw [hsub]
    rw [map_sub, hpos hP, hpos hQ, ← Complex.ofReal_sub]
    rfl
  intro T
  conv_lhs => rw [← reOp_add_I_smul_imOp T]
  rw [map_add, map_smul, smul_eq_mul, hsa (reOp_isSelfAdjoint T), hsa (imOp_isSelfAdjoint T)]
  rfl

theorem infinite_busch_extension (μ : OpEffectMeasure H) :
    ∃! φ : (H →L[ℂ] H) →L[ℂ] ℂ,
      (∀ E : OpEffect H, φ E.val = (μ.toFun E : ℂ)) ∧
      φ 1 = 1 ∧ ‖φ‖ = 1 ∧
      (∀ A : H →L[ℂ] H, IsSelfAdjoint A → (φ A).im = 0) ∧
      (∀ A : H →L[ℂ] H, 0 ≤ A → 0 ≤ (φ A).re) := by
  refine ⟨buschState μ,
    ⟨buschState_effect μ, buschState_one μ, buschState_norm μ,
      fun A hA => buschState_selfAdjoint_im μ hA,
      fun A hA => (buschState_nonneg μ hA).1⟩, ?_⟩
  rintro ψ ⟨hψ, -, -, -, -⟩
  ext T
  exact buschState_unique_linear μ ψ.toLinearMap hψ T

end EffectsAndExtension

section NormalDensityOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def buschDual (μ : OpEffectMeasure H) (y : H) : StrongDual ℂ H :=
  LinearMap.mkContinuous
    { toFun := fun x => buschState μ (rankOneOp x y)
      map_add' := fun x₁ x₂ => by
        have h : rankOneOp (x₁ + x₂) y = rankOneOp x₁ y + rankOneOp x₂ y := by
          ext z
          simp [rankOneOp_apply, smul_add]
        rw [h, map_add]
      map_smul' := fun c x => by
        have h : rankOneOp (c • x) y = c • rankOneOp x y := by
          ext z
          rw [rankOneOp_apply, _root_.smul_apply, rankOneOp_apply, smul_comm]
        rw [h, map_smul]
        rfl }
    ‖y‖ (fun x => by
      calc ‖buschState μ (rankOneOp x y)‖
          ≤ ‖buschState μ‖ * ‖rankOneOp x y‖ := (buschState μ).le_opNorm _
        _ = ‖rankOneOp x y‖ := by rw [buschState_norm, one_mul]
        _ ≤ ‖x‖ * ‖y‖ := rankOneOp_norm_le x y
        _ = ‖y‖ * ‖x‖ := mul_comm _ _)

def buschDensityOp (μ : OpEffectMeasure H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun y => (InnerProductSpace.toDual ℂ H).symm (buschDual μ y)
      map_add' := fun y₁ y₂ => by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext x
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, _root_.add_apply]
        change buschState μ (rankOneOp x (y₁ + y₂)) =
          buschState μ (rankOneOp x y₁) + buschState μ (rankOneOp x y₂)
        have h : rankOneOp x (y₁ + y₂) = rankOneOp x y₁ + rankOneOp x y₂ := by
          ext z
          simp [rankOneOp_apply, inner_add_left, add_smul]
        rw [h, map_add]
      map_smul' := fun c y => by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext x
        simp only [LinearIsometryEquiv.apply_symm_apply, map_smulₛₗ, RingHom.id_apply,
          _root_.smul_apply, smul_eq_mul]
        change buschState μ (rankOneOp x (c • y)) =
          starRingEnd ℂ c * buschState μ (rankOneOp x y)
        have h : rankOneOp x (c • y) = (starRingEnd ℂ c) • rankOneOp x y := by
          ext z
          simp [rankOneOp_apply, inner_smul_left, smul_smul]
        rw [h, map_smul, smul_eq_mul] }
    1 (fun y => by
      rw [one_mul]
      change ‖(InnerProductSpace.toDual ℂ H).symm (buschDual μ y)‖ ≤ ‖y‖
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _)

theorem buschDensityOp_inner_left (μ : OpEffectMeasure H) (y x : H) :
    ⟪buschDensityOp μ y, x⟫_ℂ = buschState μ (rankOneOp x y) := by
  simp [buschDensityOp, buschDual]

theorem buschDensityOp_inner_right (μ : OpEffectMeasure H) (x y : H) :
    ⟪x, buschDensityOp μ y⟫_ℂ = buschState μ (rankOneOp y x) := by
  rw [← inner_conj_symm, buschDensityOp_inner_left, ← Complex.star_def, ← buschState_adjoint,
    rankOneOp_adjoint]

theorem buschDensityOp_nonneg (μ : OpEffectMeasure H) : 0 ≤ buschDensityOp μ := by
  refine op_isPositive_of_symm_nonneg (fun x y => ?_) (fun x => ?_)
  · rw [buschDensityOp_inner_left, buschDensityOp_inner_right]
  · rw [buschDensityOp_inner_left]
    exact (buschState_nonneg μ (rankOneOp_self_nonneg x)).1

theorem buschDensityOp_isSelfAdjoint (μ : OpEffectMeasure H) :
    IsSelfAdjoint (buschDensityOp μ) :=
  op_isSelfAdjoint_of_nonneg (buschDensityOp_nonneg μ)

theorem buschDensityOp_inner_comp (μ : OpEffectMeasure H) (A : H →L[ℂ] H) (x : H) :
    ⟪x, (buschDensityOp μ ∘L A) x⟫_ℂ = buschState μ (A * rankOneOp x x) := by
  change ⟪x, buschDensityOp μ (A x)⟫_ℂ = _
  rw [buschDensityOp_inner_right, rankOneOp_comp_left]

private def finsetProj {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ s, rankOneOp (b i) (b i)

private theorem finsetProj_isSelfAdjoint {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    IsSelfAdjoint (finsetProj b s) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, finsetProj, map_sum]
  refine Finset.sum_congr rfl fun i _ => rankOneOp_adjoint (b i) (b i)

omit [CompleteSpace H] in
private theorem basis_inner_self {ι : Type*} (b : HilbertBasis ι ℂ H) (i : ι) :
    ⟪b i, b i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  norm_num

omit [CompleteSpace H] in
private theorem finsetProj_mul_self {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    finsetProj b s * finsetProj b s = finsetProj b s := by
  ext x
  change finsetProj b s (finsetProj b s x) = finsetProj b s x
  simp only [finsetProj, _root_.sum_apply, rankOneOp_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [basis_inner_self b i, mul_one]
  · intro j _ hji
    rw [b.orthonormal.2 hji.symm, mul_zero]
  · intro h
    exact absurd hi h

private theorem finsetProj_le_one {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    finsetProj b s ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨(op_selfAdjoint_iff_isSymmetric _).mp
    ((op_isSelfAdjoint_of_nonneg zero_le_one).sub (finsetProj_isSelfAdjoint b s)), fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf]
  change 0 ≤ (⟪x - finsetProj b s x, x⟫_ℂ).re
  simp only [finsetProj, _root_.sum_apply, rankOneOp_apply, inner_sub_left,
    sum_inner, inner_smul_left, Complex.sub_re, Complex.re_sum]
  rw [inner_self_re_eq_norm_sq x]
  have hterm : ∀ i ∈ s, (starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b i, x⟫_ℂ).re = ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    intro i _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Finset.sum_congr rfl hterm]
  have hle := b.orthonormal.sum_inner_products_le (s := s) x
  linarith

omit [CompleteSpace H] in
private theorem hasSum_norm_sq_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  rw [inner_self_re_eq_norm_sq x] at h
  refine h.congr_fun fun i => ?_
  rw [← inner_conj_symm (b i) x, RCLike.norm_conj, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

omit [CompleteSpace H] in
private theorem hasSum_sqrt_norm_sq_basis_independent {ι κ : Type*}
    (b₁ : HilbertBasis ι ℂ H) (b₂ : HilbertBasis κ ℂ H)
    {S : H →L[ℂ] H} (hS : S.IsSymmetric) {c : ℝ}
    (hc : HasSum (fun i => ‖S (b₁ i)‖ ^ 2) c) :
    HasSum (fun k => ‖S (b₂ k)‖ ^ 2) c := by
  have hS' : ∀ x y : H, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := hS
  have hnn : 0 ≤ c := ge_of_tendsto hc (Eventually.of_forall fun s =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hENN : ∑' k : κ, ENNReal.ofReal (‖S (b₂ k)‖ ^ 2) = ENNReal.ofReal c := by
    have hrow : ∀ k : κ, ENNReal.ofReal (‖S (b₂ k)‖ ^ 2) =
        ∑' i : ι, ENNReal.ofReal (‖⟪b₁ i, S (b₂ k)⟫_ℂ‖ ^ 2) := fun k => by
      have hp := hasSum_norm_sq_hilbertBasis b₁ (S (b₂ k))
      rw [← hp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable]
    have hcol : ∀ i : ι, ∑' k : κ, ENNReal.ofReal (‖⟪b₁ i, S (b₂ k)⟫_ℂ‖ ^ 2) =
        ENNReal.ofReal (‖S (b₁ i)‖ ^ 2) := fun i => by
      have hp := hasSum_norm_sq_hilbertBasis b₂ (S (b₁ i))
      have heq : (fun k => ENNReal.ofReal (‖⟪b₁ i, S (b₂ k)⟫_ℂ‖ ^ 2)) =
          (fun k => ENNReal.ofReal (‖⟪b₂ k, S (b₁ i)⟫_ℂ‖ ^ 2)) := by
        funext k
        rw [← hS' (b₁ i) (b₂ k), ← norm_inner_symm (S (b₁ i)) (b₂ k)]
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable, hp.tsum_eq]
    calc ∑' k : κ, ENNReal.ofReal (‖S (b₂ k)‖ ^ 2)
        = ∑' k : κ, ∑' i : ι, ENNReal.ofReal (‖⟪b₁ i, S (b₂ k)⟫_ℂ‖ ^ 2) :=
          tsum_congr hrow
      _ = ∑' i : ι, ∑' k : κ, ENNReal.ofReal (‖⟪b₁ i, S (b₂ k)⟫_ℂ‖ ^ 2) :=
          tsum_comm
      _ = ∑' i : ι, ENNReal.ofReal (‖S (b₁ i)‖ ^ 2) := tsum_congr hcol
      _ = ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hc.summable, hc.tsum_eq]
  have hne : ∑' k : κ, ENNReal.ofReal (‖S (b₂ k)‖ ^ 2) ≠ ⊤ := by
    rw [hENN]
    exact ENNReal.ofReal_ne_top
  have hsum : Summable (fun k : κ => ‖S (b₂ k)‖ ^ 2) :=
    (ENNReal.summable_toReal hne).congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
  have htsum : ∑' k : κ, ‖S (b₂ k)‖ ^ 2 = c := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun k : κ => sq_nonneg (‖S (b₂ k)‖)) hsum
    rw [hENN] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _) hnn).mp h1
  rw [← htsum]
  exact hsum.hasSum

theorem buschDensityOp_sqrt_norm_sq (μ : OpEffectMeasure H) (u : H) (hu : ‖u‖ = 1) :
    ‖CFC.sqrt (buschDensityOp μ) u‖ ^ 2 = μ.toFun (rankOneProj hu) := by
  let S := CFC.sqrt (buschDensityOp μ)
  have hS_nonneg : 0 ≤ S := CFC.sqrt_nonneg (buschDensityOp μ)
  have hS_sym : ∀ x y : H, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := ((op_nonneg_iff S).mp hS_nonneg).1
  have hmul : S * S = buschDensityOp μ := CFC.sqrt_mul_sqrt_self _ (buschDensityOp_nonneg μ)
  have h1 : ⟪S u, S u⟫_ℂ = ⟪u, buschDensityOp μ u⟫_ℂ := by
    rw [hS_sym u (S u)]
    change ⟪u, (S * S) u⟫_ℂ = ⟪u, buschDensityOp μ u⟫_ℂ
    rw [hmul]
  have h2 := congrArg Complex.re h1
  rw [inner_self_re_eq_norm_sq (S u), buschDensityOp_inner_right] at h2
  have h3 := congrArg Complex.re (buschState_effect μ (rankOneProj hu))
  rw [Complex.ofReal_re] at h3
  exact h2.trans h3

theorem buschDensityOp_sqrt_isHilbertSchmidt (μ : OpEffectMeasure H) {ι : Type u}
    (e : HilbertBasis ι ℂ H)
    (hnorm : HasSum (fun i => μ.toFun (rankOneProj (e.orthonormal.1 i))) 1) :
    PhysProof.Analysis.IsHilbertSchmidt (CFC.sqrt (buschDensityOp μ)) := by
  refine ⟨ι, e, ?_⟩
  have heq : (fun i => ‖CFC.sqrt (buschDensityOp μ) (e i)‖ ^ 2) =
      (fun i => μ.toFun (rankOneProj (e.orthonormal.1 i))) :=
    funext fun i => buschDensityOp_sqrt_norm_sq μ (e i) (e.orthonormal.1 i)
  rw [heq]
  exact hnorm.summable

theorem buschDensityOp_isTraceClass (μ : OpEffectMeasure H) {ι : Type u}
    (e : HilbertBasis ι ℂ H)
    (hnorm : HasSum (fun i => μ.toFun (rankOneProj (e.orthonormal.1 i))) 1) :
    PhysProof.Analysis.IsTraceClass (buschDensityOp μ) := by
  have hhs := buschDensityOp_sqrt_isHilbertSchmidt μ e hnorm
  have hmul : CFC.sqrt (buschDensityOp μ) * CFC.sqrt (buschDensityOp μ) = buschDensityOp μ :=
    CFC.sqrt_mul_sqrt_self _ (buschDensityOp_nonneg μ)
  refine ⟨CFC.sqrt (buschDensityOp μ), CFC.sqrt (buschDensityOp μ), hhs, hhs, fun x => ?_⟩
  change (buschDensityOp μ) x = (CFC.sqrt (buschDensityOp μ) * CFC.sqrt (buschDensityOp μ)) x
  rw [hmul]

theorem buschDensityOp_isCompact (μ : OpEffectMeasure H) {ι : Type u}
    (e : HilbertBasis ι ℂ H)
    (hnorm : HasSum (fun i => μ.toFun (rankOneProj (e.orthonormal.1 i))) 1) :
    IsCompactOperator (buschDensityOp μ) := by
  let S : H →L[ℂ] H := CFC.sqrt (buschDensityOp μ)
  have hhs : PhysProof.Analysis.IsHilbertSchmidt S :=
    buschDensityOp_sqrt_isHilbertSchmidt μ e hnorm
  have hc : IsCompactOperator S := PhysProof.Analysis.hilbertSchmidt_isCompact S hhs
  have hmul : S * S = buschDensityOp μ := CFC.sqrt_mul_sqrt_self _ (buschDensityOp_nonneg μ)
  have hcomp : IsCompactOperator (S ∘L S) := hc.comp_clm S
  have hfun : (⇑(buschDensityOp μ) : H → H) = ⇑(S ∘L S) :=
    congrArg DFunLike.coe hmul.symm
  rw [hfun]
  exact hcomp

theorem buschDensityOp_hasSum_trace_of_basis_hasSum (μ : OpEffectMeasure H) {κ : Type*}
    (b : HilbertBasis κ ℂ H)
    (hb : HasSum (fun k => μ.toFun (rankOneProj (b.orthonormal.1 k))) 1)
    (A : H →L[ℂ] H) :
    HasSum (fun k => ⟪b k, (buschDensityOp μ ∘L A) (b k)⟫_ℂ) (buschState μ A) := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ s : Finset κ,
      ‖(∑ k ∈ s, ⟪b k, (buschDensityOp μ ∘L A) (b k)⟫_ℂ) - buschState μ A‖ ≤
        ‖A‖ * Real.sqrt (1 - ∑ k ∈ s, μ.toFun (rankOneProj (b.orthonormal.1 k))) := by
    intro s
    let P : H →L[ℂ] H := finsetProj b s
    let Q : H →L[ℂ] H := 1 - P
    have hP_sum : ∑ k ∈ s, ⟪b k, (buschDensityOp μ ∘L A) (b k)⟫_ℂ = buschState μ (A * P) := by
      have hmul : A * P = ∑ k ∈ s, A * rankOneOp (b k) (b k) := by
        simp [P, finsetProj, Finset.mul_sum]
      rw [hmul, map_sum]
      refine Finset.sum_congr rfl fun k _ => buschDensityOp_inner_comp μ A (b k)
    have hdiff : (∑ k ∈ s, ⟪b k, (buschDensityOp μ ∘L A) (b k)⟫_ℂ) - buschState μ A =
        -(buschState μ (A * Q)) := by
      rw [hP_sum, ← map_sub, ← map_neg]
      congr 1
      dsimp [Q]
      rw [mul_sub, mul_one, neg_sub]
    rw [hdiff, norm_neg]
    have hQ_sa : Q.adjoint = Q := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact ((op_isSelfAdjoint_of_nonneg zero_le_one).sub (finsetProj_isSelfAdjoint b s)).star_eq
    have hQ_idem : Q * Q = Q := by
      dsimp [Q]
      rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, finsetProj_mul_self b s]
      abel
    have hQ_val : (buschState μ Q).re =
        1 - ∑ k ∈ s, μ.toFun (rankOneProj (b.orthonormal.1 k)) := by
      dsimp [Q, P, finsetProj]
      rw [map_sub, buschState_one, map_sum, Complex.sub_re, Complex.one_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := congrArg Complex.re (buschState_effect μ (rankOneProj (b.orthonormal.1 k)))
      simpa [rankOneProj] using h
    have hQ_nn : 0 ≤ 1 - ∑ k ∈ s, μ.toFun (rankOneProj (b.orthonormal.1 k)) := by
      rw [← hQ_val]
      exact (buschState_nonneg μ (sub_nonneg.mpr (finsetProj_le_one b s))).1
    have hcs := buschState_cauchy_schwarz μ A.adjoint Q
    rw [ContinuousLinearMap.adjoint_adjoint, hQ_sa, hQ_idem, hQ_val] at hcs
    have hAA : (buschState μ (A * A.adjoint)).re ≤ ‖A‖ ^ 2 := by
      have hle := buschState_mono_re μ (op_mul_adjoint_le_norm_sq_smul_one A)
      have hsm : (buschState μ ((‖A‖ ^ 2) • (1 : H →L[ℂ] H))).re = ‖A‖ ^ 2 := by
        rw [← Complex.coe_smul, map_smul, buschState_one, smul_eq_mul, mul_one, Complex.ofReal_re]
      linarith
    have hsq : ‖buschState μ (A * Q)‖ ^ 2 ≤
        (‖A‖ * Real.sqrt (1 - ∑ k ∈ s, μ.toFun (rankOneProj (b.orthonormal.1 k)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ_nn]
      exact hcs.trans (mul_le_mul_of_nonneg_right hAA hQ_nn)
    nlinarith [norm_nonneg (buschState μ (A * Q)),
      mul_nonneg (norm_nonneg A)
        (Real.sqrt_nonneg (1 - ∑ k ∈ s, μ.toFun (rankOneProj (b.orthonormal.1 k))))]
  have htail : Tendsto
      (fun s : Finset κ => ‖A‖ * Real.sqrt (1 - ∑ k ∈ s, μ.toFun (rankOneProj (b.orthonormal.1 k))))
      atTop (𝓝 0) := by
    have hsub : Tendsto
        (fun s : Finset κ => 1 - ∑ k ∈ s, μ.toFun (rankOneProj (b.orthonormal.1 k)))
        atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hb
    rw [sub_self] at hsub
    simpa [Real.sqrt_zero, mul_zero] using hsub.sqrt.const_mul ‖A‖
  exact squeeze_zero (fun _ => norm_nonneg _) hbound htail

theorem buschDensityOp_hasSum_trace_any_basis (μ : OpEffectMeasure H) {ι κ : Type*}
    (e : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ H)
    (hnorm : HasSum (fun i => μ.toFun (rankOneProj (e.orthonormal.1 i))) 1)
    (A : H →L[ℂ] H) :
    HasSum (fun k => ⟪b k, (buschDensityOp μ ∘L A) (b k)⟫_ℂ) (buschState μ A) := by
  let S := CFC.sqrt (buschDensityOp μ)
  have hS_sym : S.IsSymmetric := ((op_nonneg_iff S).mp (CFC.sqrt_nonneg _)).isSymmetric
  have heS : HasSum (fun i => ‖S (e i)‖ ^ 2) 1 :=
    hnorm.congr_fun fun i => buschDensityOp_sqrt_norm_sq μ (e i) (e.orthonormal.1 i)
  have hbS : HasSum (fun k => ‖S (b k)‖ ^ 2) 1 :=
    hasSum_sqrt_norm_sq_basis_independent e b hS_sym heS
  have hb : HasSum (fun k => μ.toFun (rankOneProj (b.orthonormal.1 k))) 1 :=
    hbS.congr_fun fun k => (buschDensityOp_sqrt_norm_sq μ (b k) (b.orthonormal.1 k)).symm
  exact buschDensityOp_hasSum_trace_of_basis_hasSum μ b hb A

theorem buschDensityOp_effect_trace_any_basis (μ : OpEffectMeasure H) {ι κ : Type*}
    (e : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ H)
    (hnorm : HasSum (fun i => μ.toFun (rankOneProj (e.orthonormal.1 i))) 1)
    (E : OpEffect H) :
    HasSum (fun k => (⟪b k, (buschDensityOp μ ∘L E.val) (b k)⟫_ℂ).re) (μ.toFun E) := by
  have h := Complex.hasSum_re (buschDensityOp_hasSum_trace_any_basis μ e b hnorm E.val)
  rwa [buschState_effect μ E, Complex.ofReal_re] at h

theorem buschDensityOp_unique (μ : OpEffectMeasure H) {ι : Type*}
    (e : HilbertBasis ι ℂ H) {σ : H →L[ℂ] H} (hσ : IsSelfAdjoint σ)
    (hrep : ∀ E : OpEffect H,
      HasSum (fun i => (⟪e i, (σ ∘L E.val) (e i)⟫_ℂ).re) (μ.toFun E)) :
    σ = buschDensityOp μ := by
  have hunit : ∀ u : H, ‖u‖ = 1 → (⟪u, σ u⟫_ℂ).re = (⟪u, buschDensityOp μ u⟫_ℂ).re := by
    intro u hu
    have hparseval : HasSum (fun i => (⟪e i, (σ ∘L rankOneOp u u) (e i)⟫_ℂ).re)
        (⟪u, σ u⟫_ℂ).re := by
      have hp := Complex.hasSum_re (e.hasSum_inner_mul_inner u (σ u))
      refine hp.congr_fun fun i => ?_
      change (⟪e i, σ (⟪u, e i⟫_ℂ • u)⟫_ℂ).re = (⟪u, e i⟫_ℂ * ⟪e i, σ u⟫_ℂ).re
      rw [map_smul, inner_smul_right]
    have hμ := hrep (rankOneProj hu)
    have hμ' : μ.toFun (rankOneProj hu) = (⟪u, buschDensityOp μ u⟫_ℂ).re := by
      rw [buschDensityOp_inner_right]
      exact (congrArg Complex.re (buschState_effect μ (rankOneProj hu))).symm
    exact (hparseval.unique hμ).trans hμ'
  have hall_re : ∀ x : H, (⟪x, σ x⟫_ℂ).re = (⟪x, buschDensityOp μ x⟫_ℂ).re := by
    intro x
    by_cases hx : x = 0
    · simp only [hx, map_zero, inner_zero_left, Complex.zero_re]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : H := (‖x‖⁻¹ : ℝ) • x
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hu_eq := hunit u hu
      have hx_eq : x = ((‖x‖ : ℝ) : ℂ) • u := by
        rw [Complex.coe_smul]
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      conv_lhs => rw [hx_eq]
      conv_rhs => rw [hx_eq]
      rw [map_smul σ ((‖x‖ : ℝ) : ℂ) u, map_smul (buschDensityOp μ) ((‖x‖ : ℝ) : ℂ) u,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, hu_eq]
  have hsym_diff : ∀ u v : H,
      ⟪(σ - buschDensityOp μ) u, v⟫_ℂ = ⟪u, (σ - buschDensityOp μ) v⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric _).mp (hσ.sub (buschDensityOp_isSelfAdjoint μ))
  have hself_zero : ∀ x : H, ⟪(σ - buschDensityOp μ) x, x⟫_ℂ = 0 := by
    intro x
    apply Complex.ext
    · rw [hsym_diff x x, _root_.sub_apply, inner_sub_right, Complex.sub_re,
        hall_re x, sub_self, Complex.zero_re]
    · have hconj : starRingEnd ℂ ⟪(σ - buschDensityOp μ) x, x⟫_ℂ =
          ⟪(σ - buschDensityOp μ) x, x⟫_ℂ := by
        rw [inner_conj_symm, (hsym_diff x x).symm]
      have him := congrArg Complex.im hconj
      rw [Complex.conj_im] at him
      rw [Complex.zero_im]
      linarith
  have hzero : σ - buschDensityOp μ = 0 := by
    ext x
    apply ext_inner_right ℂ
    intro y
    change ⟪(σ - buschDensityOp μ) x, y⟫_ℂ = ⟪(0 : H), y⟫_ℂ
    rw [inner_zero_left]
    have hpol := inner_map_polarization (σ - buschDensityOp μ).toLinearMap y x
    change ⟪(σ - buschDensityOp μ).toLinearMap x, y⟫_ℂ = 0
    rw [hpol]
    simp only [ContinuousLinearMap.coe_coe, hself_zero, sub_self, mul_zero, add_zero, zero_div]
  exact sub_eq_zero.mp hzero

theorem buschDensityOp_spectral_born_rule (μ : OpEffectMeasure H) {ι : Type u}
    (e : HilbertBasis ι ℂ H)
    (hnorm : HasSum (fun i => μ.toFun (rankOneProj (e.orthonormal.1 i))) 1) :
    ∃ (κ : Type u) (u : HilbertBasis κ ℂ H) (lam : κ → ℝ),
      (∀ k, 0 ≤ lam k) ∧
      HasSum lam 1 ∧
      (∀ k, buschDensityOp μ (u k) = (lam k : ℂ) • u k) ∧
      (∀ E : OpEffect H, HasSum (fun k => lam k * (⟪u k, E.val (u k)⟫_ℂ).re) (μ.toFun E)) := by
  have hcomp := buschDensityOp_isCompact μ e hnorm
  have hsym : ∀ x y : H, ⟪buschDensityOp μ x, y⟫_ℂ = ⟪x, buschDensityOp μ y⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric _).mp (buschDensityOp_isSelfAdjoint μ)
  obtain ⟨κ, ⟨decomp⟩⟩ := PhysProof.Analysis.compactSelfAdjoint_spectralDecomp
    (buschDensityOp μ) hcomp hsym
  let u := decomp.eigenvectors
  let lam := decomp.eigenvalues
  have hlam_eq : ∀ k : κ, lam k = μ.toFun (rankOneProj (u.orthonormal.1 k)) := by
    intro k
    have h1 : ⟪u k, buschDensityOp μ (u k)⟫_ℂ = (lam k : ℂ) := by
      rw [decomp.eigenvalue_eq k, inner_smul_right, basis_inner_self u k, mul_one]
    have h2 : ⟪u k, buschDensityOp μ (u k)⟫_ℂ =
        (μ.toFun (rankOneProj (u.orthonormal.1 k)) : ℂ) := by
      rw [buschDensityOp_inner_right]
      exact buschState_effect μ (rankOneProj (u.orthonormal.1 k))
    exact Complex.ofReal_injective (h1.symm.trans h2)
  have hlam_nn : ∀ k : κ, 0 ≤ lam k := fun k => by
    rw [hlam_eq k]
    exact μ.nonneg _
  have hlam_sum : HasSum lam 1 := by
    let S := CFC.sqrt (buschDensityOp μ)
    have hS_sym : S.IsSymmetric := ((op_nonneg_iff S).mp (CFC.sqrt_nonneg _)).isSymmetric
    have heS : HasSum (fun i => ‖S (e i)‖ ^ 2) 1 :=
      hnorm.congr_fun fun i => buschDensityOp_sqrt_norm_sq μ (e i) (e.orthonormal.1 i)
    have huS : HasSum (fun k => ‖S (u k)‖ ^ 2) 1 :=
      hasSum_sqrt_norm_sq_basis_independent e u hS_sym heS
    exact huS.congr_fun fun k => by
      rw [hlam_eq k]
      exact (buschDensityOp_sqrt_norm_sq μ (u k) (u.orthonormal.1 k)).symm
  refine ⟨κ, u, lam, hlam_nn, hlam_sum, decomp.eigenvalue_eq, fun E => ?_⟩
  have htr := buschDensityOp_effect_trace_any_basis μ e u hnorm E
  refine htr.congr_fun fun k => ?_
  change lam k * (⟪u k, E.val (u k)⟫_ℂ).re = (⟪u k, buschDensityOp μ (E.val (u k))⟫_ℂ).re
  rw [← hsym (u k) (E.val (u k)), decomp.eigenvalue_eq k, inner_smul_left,
    Complex.conj_ofReal, Complex.re_ofReal_mul]

theorem busch_isCountablyAdditive_of_spectral {κ : Type*}
    (μ : OpEffectMeasure H) (u : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hlam_nn : ∀ k, 0 ≤ lam k)
    (hrep : ∀ E : OpEffect H,
      HasSum (fun k => lam k * (⟪u k, E.val (u k)⟫_ℂ).re) (μ.toFun E)) :
    IsCountablyAdditive μ := by
  intro E S hES
  have hterm_nn : ∀ (k : κ) (n : ℕ), 0 ≤ lam k * (⟪u k, (E n).val (u k)⟫_ℂ).re := by
    intro k n
    have hE_sym : ∀ x y : H, ⟪(E n).val x, y⟫_ℂ = ⟪x, (E n).val y⟫_ℂ :=
      ((op_nonneg_iff (E n).val).mp (E n).property.1).1
    rw [← hE_sym (u k) (u k)]
    exact mul_nonneg (hlam_nn k) (op_nonneg_inner_re (E n).property.1 (u k))
  have hS_nn : ∀ k : κ, 0 ≤ lam k * (⟪u k, S.val (u k)⟫_ℂ).re := by
    intro k
    have hS_sym : ∀ x y : H, ⟪S.val x, y⟫_ℂ = ⟪x, S.val y⟫_ℂ :=
      ((op_nonneg_iff S.val).mp S.property.1).1
    rw [← hS_sym (u k) (u k)]
    exact mul_nonneg (hlam_nn k) (op_nonneg_inner_re S.property.1 (u k))
  have hrow : ∀ k : κ,
      HasSum (fun n : ℕ => lam k * (⟪u k, (E n).val (u k)⟫_ℂ).re)
        (lam k * (⟪u k, S.val (u k)⟫_ℂ).re) := by
    intro k
    have h1 := ((hES (u k)).mapL (innerSL ℂ (u k)))
    have h2 := Complex.hasSum_re h1
    exact h2.mul_left (lam k)
  have hENN : ∑' n : ℕ, ENNReal.ofReal (μ.toFun (E n)) = ENNReal.ofReal (μ.toFun S) := by
    have hcol : ∀ n : ℕ, ENNReal.ofReal (μ.toFun (E n)) =
        ∑' k : κ, ENNReal.ofReal (lam k * (⟪u k, (E n).val (u k)⟫_ℂ).re) := fun n => by
      rw [← (hrep (E n)).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun k => hterm_nn k n) (hrep (E n)).summable]
    have hrow_ENN : ∀ k : κ,
        ∑' n : ℕ, ENNReal.ofReal (lam k * (⟪u k, (E n).val (u k)⟫_ℂ).re) =
          ENNReal.ofReal (lam k * (⟪u k, S.val (u k)⟫_ℂ).re) := fun k => by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hterm_nn k n) (hrow k).summable,
        (hrow k).tsum_eq]
    calc ∑' n : ℕ, ENNReal.ofReal (μ.toFun (E n))
        = ∑' n : ℕ, ∑' k : κ, ENNReal.ofReal (lam k * (⟪u k, (E n).val (u k)⟫_ℂ).re) :=
          tsum_congr hcol
      _ = ∑' k : κ, ∑' n : ℕ, ENNReal.ofReal (lam k * (⟪u k, (E n).val (u k)⟫_ℂ).re) :=
          tsum_comm
      _ = ∑' k : κ, ENNReal.ofReal (lam k * (⟪u k, S.val (u k)⟫_ℂ).re) :=
          tsum_congr hrow_ENN
      _ = ENNReal.ofReal (μ.toFun S) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hS_nn (hrep S).summable, (hrep S).tsum_eq]
  have hne : ∑' n : ℕ, ENNReal.ofReal (μ.toFun (E n)) ≠ ⊤ := by
    rw [hENN]
    exact ENNReal.ofReal_ne_top
  have hsum : Summable (fun n : ℕ => μ.toFun (E n)) :=
    (ENNReal.summable_toReal hne).congr fun n => ENNReal.toReal_ofReal (μ.nonneg (E n))
  have htsum : ∑' n : ℕ, μ.toFun (E n) = μ.toFun S := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun n => μ.nonneg (E n)) hsum
    rw [hENN] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n => μ.nonneg (E n))
      (μ.nonneg S)).mp h1
  rw [← htsum]
  exact hsum.hasSum

theorem basis_rankOneProj_hasSum_one_of_countablyAdditive {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpEffectMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    (hσ : IsCountablyAdditive μ) :
    HasSum (fun n => μ.toFun (rankOneProj (e.orthonormal.1 n))) 1 := by
  have h := hσ (fun n => rankOneProj (e.orthonormal.1 n)) OpEffect.one (fun x => by
    have hx := e.hasSum_repr x
    refine hx.congr_fun fun n => ?_
    change ⟪e n, x⟫_ℂ • e n = e.repr x n • e n
    rw [e.repr_apply_apply])
  rwa [μ.map_one] at h

theorem infinite_busch_normal_born_rule {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpEffectMeasure H0) (e : HilbertBasis ℕ ℂ H0) (hσ : IsCountablyAdditive μ) :
    (∃! ρ : H0 →L[ℂ] H0,
      0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
      HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1 ∧
      ∀ E : OpEffect H0, HasSum (fun n => (⟪e n, (ρ ∘L E.val) (e n)⟫_ℂ).re) (μ.toFun E)) ∧
    (∃ (κ : Type) (u : HilbertBasis κ ℂ H0) (lam : κ → ℝ),
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      (∀ k, buschDensityOp μ (u k) = (lam k : ℂ) • u k) ∧
      (∀ E : OpEffect H0, HasSum (fun k => lam k * (⟪u k, E.val (u k)⟫_ℂ).re) (μ.toFun E))) := by
  have hnorm := basis_rankOneProj_hasSum_one_of_countablyAdditive μ e hσ
  refine ⟨⟨buschDensityOp μ,
    ⟨buschDensityOp_nonneg μ, buschDensityOp_isTraceClass μ e hnorm, ?_,
      fun E => buschDensityOp_effect_trace_any_basis μ e e hnorm E⟩,
    fun σ hσ =>
      buschDensityOp_unique μ e (op_isSelfAdjoint_of_nonneg hσ.1) hσ.2.2.2⟩,
    buschDensityOp_spectral_born_rule μ e hnorm⟩
  have h1 := buschDensityOp_effect_trace_any_basis μ e e hnorm OpEffect.one
  rwa [μ.map_one] at h1

theorem busch_sigma_additive_iff_traceClass_density {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpEffectMeasure H0) (e : HilbertBasis ℕ ℂ H0) :
    IsCountablyAdditive μ ↔
      ∃ ρ : H0 →L[ℂ] H0,
        0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
        HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1 ∧
        ∀ E : OpEffect H0, HasSum (fun n => (⟪e n, (ρ ∘L E.val) (e n)⟫_ℂ).re) (μ.toFun E) := by
  constructor
  · intro hσ
    obtain ⟨⟨ρ, hρ, -⟩, -⟩ := infinite_busch_normal_born_rule μ e hσ
    exact ⟨ρ, hρ⟩
  · rintro ⟨ρ, hρ_nn, -, hρ_tr, hρ_rep⟩
    have hρ_eq : ρ = buschDensityOp μ :=
      buschDensityOp_unique μ e (op_isSelfAdjoint_of_nonneg hρ_nn) hρ_rep
    have hnorm : HasSum (fun n => μ.toFun (rankOneProj (e.orthonormal.1 n))) 1 := by
      refine hρ_tr.congr_fun fun n => ?_
      rw [hρ_eq, buschDensityOp_inner_right]
      exact (congrArg Complex.re (buschState_effect μ (rankOneProj (e.orthonormal.1 n)))).symm
    obtain ⟨κ, u, lam, hlam_nn, -, -, hspec⟩ := buschDensityOp_spectral_born_rule μ e hnorm
    exact busch_isCountablyAdditive_of_spectral μ u lam hlam_nn hspec

end NormalDensityOperator

section Ell2WitnessAndSingularCounterexample

abbrev Ell2C : Type := lp (fun _ : ℕ => ℂ) 2

def ell2Basis : HilbertBasis ℕ ℂ Ell2C :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ Ell2C)

theorem ell2Basis_repr_apply (x : Ell2C) (n : ℕ) :
    ⟪ell2Basis n, x⟫_ℂ = x n := by
  rw [← ell2Basis.repr_apply_apply]
  rfl

def geomWeight (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)

theorem geomWeight_pos (n : ℕ) : 0 < geomWeight n := by
  unfold geomWeight
  positivity

theorem geomWeight_le_one (n : ℕ) : geomWeight n ≤ 1 := by
  unfold geomWeight
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem hasSum_geomWeight : HasSum geomWeight 1 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hmul := h.mul_left ((2 : ℝ)⁻¹)
  have hval : (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 := by norm_num
  rw [hval] at hmul
  refine hmul.congr_fun fun n => ?_
  unfold geomWeight
  rw [pow_succ']

private theorem geomDiag_memLp (x : Ell2C) :
    Memℓp (fun n : ℕ => (geomWeight n : ℂ) * x n) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hx := (memℓp_gen_iff h2).mp (lp.memℓp x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hx
  have hle : ‖(geomWeight n : ℂ) * x n‖ ≤ ‖x n‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (geomWeight_pos n).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (geomWeight_le_one n)
  nlinarith [norm_nonneg ((geomWeight n : ℂ) * x n), norm_nonneg (x n)]

def geometricDensityOp : Ell2C →L[ℂ] Ell2C :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => (geomWeight n : ℂ) * x n, geomDiag_memLp x⟩
      map_add' := fun x y => by
        apply lp.ext
        funext n
        change (geomWeight n : ℂ) * (x n + y n) =
          (geomWeight n : ℂ) * x n + (geomWeight n : ℂ) * y n
        ring
      map_smul' := fun c x => by
        apply lp.ext
        funext n
        change (geomWeight n : ℂ) * (c * x n) = c * ((geomWeight n : ℂ) * x n)
        ring }
    1 (fun x => by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      let y : Ell2C := ⟨fun n => (geomWeight n : ℂ) * x n, geomDiag_memLp x⟩
      change ‖y‖ ≤ ‖x‖
      have hy_sq : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum h2 y
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
      have hx_sq : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum h2 x
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
      have hy_sum : Summable (fun n : ℕ => ‖y n‖ ^ 2) := by
        have h := (memℓp_gen_iff h2).mp (lp.memℓp y)
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
      have hx_sum : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
        have h := (memℓp_gen_iff h2).mp (lp.memℓp x)
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
      have hle_sq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hy_sq, hx_sq]
        refine hy_sum.tsum_le_tsum (fun n => ?_) hx_sum
        have hle : ‖y n‖ ≤ ‖x n‖ := by
          change ‖(geomWeight n : ℂ) * x n‖ ≤ ‖x n‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (geomWeight_pos n).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (geomWeight_le_one n)
        nlinarith [norm_nonneg (y n), norm_nonneg (x n)]
      nlinarith [norm_nonneg y, norm_nonneg x])

theorem geometricDensityOp_apply (x : Ell2C) (n : ℕ) :
    geometricDensityOp x n = (geomWeight n : ℂ) * x n := rfl

theorem geometricDensityOp_eigen (n : ℕ) :
    geometricDensityOp (ell2Basis n) = (geomWeight n : ℂ) • ell2Basis n := by
  apply lp.ext
  funext k
  change (geomWeight k : ℂ) * (ell2Basis n) k = (geomWeight n : ℂ) * (ell2Basis n) k
  have hcoord : (ell2Basis n) k = ⟪ell2Basis k, ell2Basis n⟫_ℂ :=
    (ell2Basis_repr_apply (ell2Basis n) k).symm
  rw [hcoord]
  by_cases hkn : k = n
  · subst hkn; rfl
  · rw [ell2Basis.orthonormal.2 hkn, mul_zero, mul_zero]

theorem geometricDensityOp_nonneg : 0 ≤ geometricDensityOp := by
  refine op_isPositive_of_symm_nonneg (fun x y => ?_) (fun x => ?_)
  · have h1 := ell2Basis.hasSum_inner_mul_inner (geometricDensityOp x) y
    have h2 := ell2Basis.hasSum_inner_mul_inner x (geometricDensityOp y)
    have heq : (fun n => ⟪geometricDensityOp x, ell2Basis n⟫_ℂ * ⟪ell2Basis n, y⟫_ℂ) =
        (fun n => ⟪x, ell2Basis n⟫_ℂ * ⟪ell2Basis n, geometricDensityOp y⟫_ℂ) := by
      funext n
      rw [← inner_conj_symm (geometricDensityOp x) (ell2Basis n),
        ← inner_conj_symm x (ell2Basis n),
        ell2Basis_repr_apply, ell2Basis_repr_apply, ell2Basis_repr_apply,
        ell2Basis_repr_apply, geometricDensityOp_apply, geometricDensityOp_apply,
        map_mul, Complex.conj_ofReal]
      ring
    rw [heq] at h1
    exact h1.unique h2
  · have h := Complex.hasSum_re (ell2Basis.hasSum_inner_mul_inner (geometricDensityOp x) x)
    have hnn : ∀ n : ℕ, 0 ≤ (⟪geometricDensityOp x, ell2Basis n⟫_ℂ * ⟪ell2Basis n, x⟫_ℂ).re := by
      intro n
      rw [← inner_conj_symm (geometricDensityOp x) (ell2Basis n),
        ell2Basis_repr_apply, ell2Basis_repr_apply, geometricDensityOp_apply,
        map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (geomWeight_pos n).le (sq_nonneg _)
    exact ge_of_tendsto h (Eventually.of_forall fun s => Finset.sum_nonneg fun n _ => hnn n)

private theorem geometricEffectMeasure_summable (E : OpEffect Ell2C) :
    Summable (fun n : ℕ => geomWeight n * (⟪ell2Basis n, E.val (ell2Basis n)⟫_ℂ).re) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hasSum_geomWeight.summable
  · have hsym : ∀ u v : Ell2C, ⟪E.val u, v⟫_ℂ = ⟪u, E.val v⟫_ℂ :=
      ((op_nonneg_iff E.val).mp E.property.1).1
    rw [← hsym (ell2Basis n) (ell2Basis n)]
    exact mul_nonneg (geomWeight_pos n).le (op_nonneg_inner_re E.property.1 (ell2Basis n))
  · have hle : (⟪ell2Basis n, E.val (ell2Basis n)⟫_ℂ).re ≤ 1 := by
      have hsub := op_nonneg_inner_re (sub_nonneg.mpr E.property.2) (ell2Basis n)
      change 0 ≤ (⟪ell2Basis n - E.val (ell2Basis n), ell2Basis n⟫_ℂ).re at hsub
      simp only [inner_sub_left, Complex.sub_re] at hsub
      rw [inner_self_re_eq_norm_sq (ell2Basis n), ell2Basis.orthonormal.1 n, one_pow] at hsub
      have hsym : ∀ u v : Ell2C, ⟪E.val u, v⟫_ℂ = ⟪u, E.val v⟫_ℂ :=
        ((op_nonneg_iff E.val).mp E.property.1).1
      rw [← hsym (ell2Basis n) (ell2Basis n)]
      linarith
    exact mul_le_of_le_one_right (geomWeight_pos n).le hle

def geometricEffectMeasure : OpEffectMeasure Ell2C where
  toFun E := ∑' n : ℕ, geomWeight n * (⟪ell2Basis n, E.val (ell2Basis n)⟫_ℂ).re
  nonneg E := tsum_nonneg fun n => by
    have hsym : ∀ u v : Ell2C, ⟪E.val u, v⟫_ℂ = ⟪u, E.val v⟫_ℂ :=
      ((op_nonneg_iff E.val).mp E.property.1).1
    rw [← hsym (ell2Basis n) (ell2Basis n)]
    exact mul_nonneg (geomWeight_pos n).le (op_nonneg_inner_re E.property.1 (ell2Basis n))
  map_one := by
    have hterm : (fun n : ℕ => geomWeight n *
        (⟪ell2Basis n, (OpEffect.one (H := Ell2C)).val (ell2Basis n)⟫_ℂ).re) = geomWeight := by
      funext n
      change geomWeight n * (⟪ell2Basis n, ell2Basis n⟫_ℂ).re = geomWeight n
      rw [basis_inner_self ell2Basis n, Complex.one_re, mul_one]
    rw [hterm]
    exact hasSum_geomWeight.tsum_eq
  map_add E₁ E₂ h := by
    have hterm : (fun n : ℕ => geomWeight n *
        (⟪ell2Basis n, (OpEffect.add E₁ E₂ h).val (ell2Basis n)⟫_ℂ).re) =
        (fun n : ℕ => geomWeight n * (⟪ell2Basis n, E₁.val (ell2Basis n)⟫_ℂ).re +
          geomWeight n * (⟪ell2Basis n, E₂.val (ell2Basis n)⟫_ℂ).re) := by
      funext n
      change geomWeight n *
        (⟪ell2Basis n, E₁.val (ell2Basis n) + E₂.val (ell2Basis n)⟫_ℂ).re = _
      rw [inner_add_right, Complex.add_re, mul_add]
    rw [hterm]
    exact (geometricEffectMeasure_summable E₁).tsum_add (geometricEffectMeasure_summable E₂)

theorem infinite_busch_normal_witness :
    IsCountablyAdditive geometricEffectMeasure ∧
    buschDensityOp geometricEffectMeasure = geometricDensityOp ∧
    PhysProof.Analysis.IsTraceClass geometricDensityOp ∧
    (∀ n : ℕ, geometricEffectMeasure.toFun (rankOneProj (ell2Basis.orthonormal.1 n)) =
      (2 : ℝ)⁻¹ ^ (n + 1)) ∧
    (∀ n : ℕ, 0 < geometricEffectMeasure.toFun (rankOneProj (ell2Basis.orthonormal.1 n))) := by
  have hσ : IsCountablyAdditive geometricEffectMeasure :=
    busch_isCountablyAdditive_of_spectral geometricEffectMeasure ell2Basis geomWeight
      (fun n => (geomWeight_pos n).le) (fun E => (geometricEffectMeasure_summable E).hasSum)
  have hrep : ∀ E : OpEffect Ell2C,
      HasSum (fun n => (⟪ell2Basis n, (geometricDensityOp ∘L E.val) (ell2Basis n)⟫_ℂ).re)
        (geometricEffectMeasure.toFun E) := by
    intro E
    have hsym : ∀ u v : Ell2C, ⟪geometricDensityOp u, v⟫_ℂ = ⟪u, geometricDensityOp v⟫_ℂ :=
      ((op_nonneg_iff geometricDensityOp).mp geometricDensityOp_nonneg).1
    refine (geometricEffectMeasure_summable E).hasSum.congr_fun fun n => ?_
    change (⟪ell2Basis n, geometricDensityOp (E.val (ell2Basis n))⟫_ℂ).re =
      geomWeight n * (⟪ell2Basis n, E.val (ell2Basis n)⟫_ℂ).re
    rw [← hsym (ell2Basis n) (E.val (ell2Basis n)), geometricDensityOp_eigen n,
      inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have heq : geometricDensityOp = buschDensityOp geometricEffectMeasure :=
    buschDensityOp_unique geometricEffectMeasure ell2Basis
      (op_isSelfAdjoint_of_nonneg geometricDensityOp_nonneg) hrep
  have hnorm := basis_rankOneProj_hasSum_one_of_countablyAdditive
    geometricEffectMeasure ell2Basis hσ
  have htc : PhysProof.Analysis.IsTraceClass geometricDensityOp := by
    rw [heq]
    exact buschDensityOp_isTraceClass geometricEffectMeasure ell2Basis hnorm
  have hval : ∀ n : ℕ,
      geometricEffectMeasure.toFun (rankOneProj (ell2Basis.orthonormal.1 n)) =
        (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro n
    change ∑' k : ℕ, geomWeight k *
      (⟪ell2Basis k, (rankOneOp (ell2Basis n) (ell2Basis n)) (ell2Basis k)⟫_ℂ).re =
      geomWeight n
    rw [tsum_eq_single n]
    · rw [rankOneOp_apply, basis_inner_self ell2Basis n, one_smul,
        basis_inner_self ell2Basis n, Complex.one_re, mul_one]
    · intro k hkn
      rw [rankOneOp_apply, ell2Basis.orthonormal.2 (Ne.symm hkn), zero_smul,
        inner_zero_right, Complex.zero_re, mul_zero]
  refine ⟨hσ, heq.symm, htc, hval, fun n => ?_⟩
  rw [hval n]
  exact geomWeight_pos n

def freeUltrafilterNat : Ultrafilter ℕ :=
  Ultrafilter.of Filter.atTop

theorem freeUltrafilterNat_le_atTop :
    (freeUltrafilterNat : Filter ℕ) ≤ Filter.atTop :=
  Ultrafilter.of_le Filter.atTop

private def diagSeq (A : Ell2C →L[ℂ] Ell2C) (n : ℕ) : ℂ :=
  ⟪ell2Basis n, A (ell2Basis n)⟫_ℂ

private theorem diagSeq_norm_le (A : Ell2C →L[ℂ] Ell2C) (n : ℕ) :
    ‖diagSeq A n‖ ≤ ‖A‖ := by
  calc ‖⟪ell2Basis n, A (ell2Basis n)⟫_ℂ‖
      ≤ ‖ell2Basis n‖ * ‖A (ell2Basis n)‖ := norm_inner_le_norm _ _
    _ = ‖A (ell2Basis n)‖ := by rw [ell2Basis.orthonormal.1 n, one_mul]
    _ ≤ ‖A‖ * ‖ell2Basis n‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [ell2Basis.orthonormal.1 n, mul_one]

private def singularFun (A : Ell2C →L[ℂ] Ell2C) : ℂ :=
  Filter.limUnder (freeUltrafilterNat : Filter ℕ) (diagSeq A)

private theorem tendsto_diagSeq_singularFun (A : Ell2C →L[ℂ] Ell2C) :
    Tendsto (diagSeq A) (freeUltrafilterNat : Filter ℕ) (𝓝 (singularFun A)) := by
  have hmem : (Ultrafilter.map (diagSeq A) freeUltrafilterNat : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) ‖A‖) := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ n : ℕ in (freeUltrafilterNat : Filter ℕ),
      diagSeq A n ∈ Metric.closedBall (0 : ℂ) ‖A‖
    exact Eventually.of_forall fun n => by
      simpa [Metric.mem_closedBall, dist_zero_right] using diagSeq_norm_le A n
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : ℂ) ‖A‖).ultrafilter_le_nhds
    (Ultrafilter.map (diagSeq A) freeUltrafilterNat) hmem
  have ht : Tendsto (diagSeq A) (freeUltrafilterNat : Filter ℕ) (𝓝 v) := hv
  simpa only [singularFun, ht.limUnder_eq] using ht

def singularState : (Ell2C →L[ℂ] Ell2C) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := singularFun
      map_add' := fun A B => by
        apply tendsto_nhds_unique (tendsto_diagSeq_singularFun (A + B))
        have hsum : diagSeq (A + B) = fun n => diagSeq A n + diagSeq B n := by
          funext n
          simp [diagSeq, inner_add_right]
        rw [hsum]
        exact (tendsto_diagSeq_singularFun A).add (tendsto_diagSeq_singularFun B)
      map_smul' := fun c A => by
        apply tendsto_nhds_unique (tendsto_diagSeq_singularFun (c • A))
        have hsm : diagSeq (c • A) = fun n => c * diagSeq A n := by
          funext n
          simp [diagSeq, inner_smul_right]
        rw [hsm]
        exact (tendsto_diagSeq_singularFun A).const_mul c }
    1 (fun A => by
      rw [one_mul]
      exact le_of_tendsto (tendsto_diagSeq_singularFun A).norm
        (Eventually.of_forall (diagSeq_norm_le A)))

theorem singularState_one : singularState 1 = 1 := by
  have h1 : diagSeq (1 : Ell2C →L[ℂ] Ell2C) = fun _ => (1 : ℂ) := by
    funext n
    change ⟪ell2Basis n, ell2Basis n⟫_ℂ = 1
    exact basis_inner_self ell2Basis n
  change Filter.limUnder (freeUltrafilterNat : Filter ℕ) (diagSeq 1) = 1
  rw [h1]
  exact tendsto_const_nhds.limUnder_eq

theorem singularState_norm : ‖singularState‖ = 1 := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have h := singularState.le_opNorm 1
    have hid : ‖(1 : Ell2C →L[ℂ] Ell2C)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
    rw [singularState_one, norm_one] at h
    nlinarith [norm_nonneg singularState]

def singularEffectMeasure : OpEffectMeasure Ell2C where
  toFun E := (singularState E.val).re
  nonneg E := by
    have hre : Tendsto (fun n => (diagSeq E.val n).re)
        (freeUltrafilterNat : Filter ℕ) (𝓝 (singularState E.val).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (tendsto_diagSeq_singularFun E.val)
    refine ge_of_tendsto hre (Eventually.of_forall fun n => ?_)
    have hsym : ∀ u v : Ell2C, ⟪E.val u, v⟫_ℂ = ⟪u, E.val v⟫_ℂ :=
      ((op_nonneg_iff E.val).mp E.property.1).1
    dsimp [diagSeq]
    rw [← hsym (ell2Basis n) (ell2Basis n)]
    exact op_nonneg_inner_re E.property.1 (ell2Basis n)
  map_one := by
    change (singularState 1).re = 1
    rw [singularState_one, Complex.one_re]
  map_add E₁ E₂ h := by
    change (singularState (E₁.val + E₂.val)).re =
      (singularState E₁.val).re + (singularState E₂.val).re
    rw [map_add, Complex.add_re]

theorem singularEffectMeasure_buschState :
    buschState singularEffectMeasure = singularState := by
  ext T
  symm
  refine buschState_unique_linear singularEffectMeasure singularState.toLinearMap
    (fun E => ?_) T
  have him : (singularState E.val).im = 0 := by
    have ht : Tendsto (fun n => (diagSeq E.val n).im)
        (freeUltrafilterNat : Filter ℕ) (𝓝 (singularState E.val).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp (tendsto_diagSeq_singularFun E.val)
    have h0 : (fun n => (diagSeq E.val n).im) = fun _ => (0 : ℝ) := by
      funext n
      have hsym : ∀ u v : Ell2C, ⟪E.val u, v⟫_ℂ = ⟪u, E.val v⟫_ℂ :=
        ((op_nonneg_iff E.val).mp E.property.1).1
      dsimp [diagSeq]
      rw [← hsym (ell2Basis n) (ell2Basis n)]
      exact op_nonneg_inner_im E.property.1 (ell2Basis n)
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  apply Complex.ext
  · simp [singularEffectMeasure]
  · simp [him]

theorem singularEffectMeasure_rankOneProj_zero (k : ℕ) :
    singularEffectMeasure.toFun (rankOneProj (ell2Basis.orthonormal.1 k)) = 0 := by
  have hev : ∀ᶠ n : ℕ in (freeUltrafilterNat : Filter ℕ),
      diagSeq (rankOneOp (ell2Basis k) (ell2Basis k)) n = 0 := by
    filter_upwards [freeUltrafilterNat_le_atTop (eventually_gt_atTop k)] with n hn
    dsimp [diagSeq]
    rw [rankOneOp_apply, ell2Basis.orthonormal.2 (ne_of_lt hn), zero_smul,
      inner_zero_right]
  have ht : Tendsto (diagSeq (rankOneOp (ell2Basis k) (ell2Basis k)))
      (freeUltrafilterNat : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hval : singularState (rankOneOp (ell2Basis k) (ell2Basis k)) = 0 :=
    tendsto_nhds_unique (tendsto_diagSeq_singularFun _) ht
  change (singularState (rankOneOp (ell2Basis k) (ell2Basis k))).re = 0
  rw [hval, Complex.zero_re]

theorem singularEffectMeasure_not_countablyAdditive :
    ¬ IsCountablyAdditive singularEffectMeasure := by
  intro hσ
  have h1 := basis_rankOneProj_hasSum_one_of_countablyAdditive
    singularEffectMeasure ell2Basis hσ
  have h0 : (fun n => singularEffectMeasure.toFun (rankOneProj (ell2Basis.orthonormal.1 n))) =
      fun _ => (0 : ℝ) :=
    funext singularEffectMeasure_rankOneProj_zero
  rw [h0] at h1
  have hzero : (0 : ℝ) = 1 := hasSum_zero.unique h1
  norm_num at hzero

theorem singularEffectMeasure_no_density_operator :
    ¬ ∃ ρ : Ell2C →L[ℂ] Ell2C,
      0 ≤ ρ ∧
      ∀ E : OpEffect Ell2C,
        HasSum (fun n => (⟪ell2Basis n, (ρ ∘L E.val) (ell2Basis n)⟫_ℂ).re)
          (singularEffectMeasure.toFun E) := by
  rintro ⟨ρ, hρ_nn, hρ_rep⟩
  have hzero : ∀ n : ℕ, (⟪ell2Basis n, ρ (ell2Basis n)⟫_ℂ).re = 0 := by
    intro n
    have hparseval : HasSum
        (fun k => (⟪ell2Basis k, (ρ ∘L rankOneOp (ell2Basis n) (ell2Basis n))
          (ell2Basis k)⟫_ℂ).re)
        (⟪ell2Basis n, ρ (ell2Basis n)⟫_ℂ).re := by
      have hp := Complex.hasSum_re
        (ell2Basis.hasSum_inner_mul_inner (ell2Basis n) (ρ (ell2Basis n)))
      refine hp.congr_fun fun k => ?_
      change (⟪ell2Basis k, ρ (⟪ell2Basis n, ell2Basis k⟫_ℂ • ell2Basis n)⟫_ℂ).re =
        (⟪ell2Basis n, ell2Basis k⟫_ℂ * ⟪ell2Basis k, ρ (ell2Basis n)⟫_ℂ).re
      rw [map_smul, inner_smul_right]
    have hμ := hρ_rep (rankOneProj (ell2Basis.orthonormal.1 n))
    rw [singularEffectMeasure_rankOneProj_zero n] at hμ
    exact hparseval.unique hμ
  have h1 := hρ_rep OpEffect.one
  rw [singularEffectMeasure.map_one] at h1
  have hsum0 : (fun n => (⟪ell2Basis n, (ρ ∘L (OpEffect.one (H := Ell2C)).val)
      (ell2Basis n)⟫_ℂ).re) = fun _ => (0 : ℝ) := by
    funext n
    exact hzero n
  rw [hsum0] at h1
  have hbad : (0 : ℝ) = 1 := hasSum_zero.unique h1
  norm_num at hbad

theorem singularEffectMeasure_no_spectral_representation :
    ¬ ∃ (κ : Type) (u : HilbertBasis κ ℂ Ell2C) (lam : κ → ℝ),
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      ∀ E : OpEffect Ell2C,
        HasSum (fun k => lam k * (⟪u k, E.val (u k)⟫_ℂ).re)
          (singularEffectMeasure.toFun E) := by
  rintro ⟨κ, u, lam, hlam_nn, hlam_sum, hrep⟩
  have hex : ∃ k : κ, 0 < lam k := by
    by_contra hall
    push Not at hall
    have hlam0 : lam = fun _ => 0 :=
      funext fun k => le_antisymm (hall k) (hlam_nn k)
    rw [hlam0] at hlam_sum
    have hbad : (0 : ℝ) = 1 := hasSum_zero.unique hlam_sum
    norm_num at hbad
  obtain ⟨k, hk⟩ := hex
  have hcoord_zero : ∀ n : ℕ, ⟪ell2Basis n, u k⟫_ℂ = 0 := by
    intro n
    have hn := hrep (rankOneProj (ell2Basis.orthonormal.1 n))
    rw [singularEffectMeasure_rankOneProj_zero n] at hn
    have hterm_nn : ∀ j : κ, 0 ≤ lam j *
        (⟪u j, (rankOneOp (ell2Basis n) (ell2Basis n)) (u j)⟫_ℂ).re := by
      intro j
      rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm (u j) (ell2Basis n),
        Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact mul_nonneg (hlam_nn j) (sq_nonneg _)
    have htsum : ∑' j : κ, lam j *
        (⟪u j, (rankOneOp (ell2Basis n) (ell2Basis n)) (u j)⟫_ℂ).re = 0 := hn.tsum_eq
    have hjk : lam k *
        (⟪u k, (rankOneOp (ell2Basis n) (ell2Basis n)) (u k)⟫_ℂ).re = 0 := by
      have hle : lam k *
          (⟪u k, (rankOneOp (ell2Basis n) (ell2Basis n)) (u k)⟫_ℂ).re ≤
          ∑' j : κ, lam j *
            (⟪u j, (rankOneOp (ell2Basis n) (ell2Basis n)) (u j)⟫_ℂ).re :=
        hn.summable.le_tsum k (fun j _ => hterm_nn j)
      linarith [hterm_nn k]
    rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm (u k) (ell2Basis n),
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at hjk
    have hsq0 : ‖⟪ell2Basis n, u k⟫_ℂ‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hjk).resolve_left hk.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hu_zero : u k = 0 := by
    apply lp.ext
    funext n
    rw [← ell2Basis_repr_apply, hcoord_zero n]
    rfl
  have h1 := u.orthonormal.1 k
  rw [hu_zero, norm_zero] at h1
  norm_num at h1

theorem singular_busch_counterexample :
    (∀ k : ℕ, singularEffectMeasure.toFun (rankOneProj (ell2Basis.orthonormal.1 k)) = 0) ∧
    singularEffectMeasure.toFun OpEffect.one = 1 ∧
    ‖buschState singularEffectMeasure‖ = 1 ∧
    ¬ IsCountablyAdditive singularEffectMeasure ∧
    (¬ ∃ ρ : Ell2C →L[ℂ] Ell2C,
      0 ≤ ρ ∧
      ∀ E : OpEffect Ell2C,
        HasSum (fun n => (⟪ell2Basis n, (ρ ∘L E.val) (ell2Basis n)⟫_ℂ).re)
          (singularEffectMeasure.toFun E)) ∧
    (¬ ∃ (κ : Type) (u : HilbertBasis κ ℂ Ell2C) (lam : κ → ℝ),
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      ∀ E : OpEffect Ell2C,
        HasSum (fun k => lam k * (⟪u k, E.val (u k)⟫_ℂ).re)
          (singularEffectMeasure.toFun E)) :=
  ⟨singularEffectMeasure_rankOneProj_zero, singularEffectMeasure.map_one,
    buschState_norm singularEffectMeasure, singularEffectMeasure_not_countablyAdditive,
    singularEffectMeasure_no_density_operator, singularEffectMeasure_no_spectral_representation⟩

end Ell2WitnessAndSingularCounterexample

end PhysProof.ItFromBit

assert_pure_kernel PhysProof.ItFromBit.opEffectMeasure_nontrivial
assert_pure_kernel PhysProof.ItFromBit.buschState
assert_pure_kernel PhysProof.ItFromBit.buschState_effect
assert_pure_kernel PhysProof.ItFromBit.buschState_one
assert_pure_kernel PhysProof.ItFromBit.buschState_norm
assert_pure_kernel PhysProof.ItFromBit.buschState_adjoint
assert_pure_kernel PhysProof.ItFromBit.buschState_cauchy_schwarz
assert_pure_kernel PhysProof.ItFromBit.buschState_unique_linear
assert_pure_kernel PhysProof.ItFromBit.infinite_busch_extension
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp_nonneg
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp_sqrt_isHilbertSchmidt
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp_isTraceClass
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp_isCompact
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp_hasSum_trace_any_basis
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp_effect_trace_any_basis
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp_unique
assert_pure_kernel PhysProof.ItFromBit.buschDensityOp_spectral_born_rule
assert_pure_kernel PhysProof.ItFromBit.infinite_busch_normal_born_rule
assert_pure_kernel PhysProof.ItFromBit.busch_sigma_additive_iff_traceClass_density
assert_pure_kernel PhysProof.ItFromBit.infinite_busch_normal_witness
assert_pure_kernel PhysProof.ItFromBit.singularEffectMeasure_rankOneProj_zero
assert_pure_kernel PhysProof.ItFromBit.singularEffectMeasure_not_countablyAdditive
assert_pure_kernel PhysProof.ItFromBit.singularEffectMeasure_no_density_operator
assert_pure_kernel PhysProof.ItFromBit.singularEffectMeasure_no_spectral_representation
assert_pure_kernel PhysProof.ItFromBit.singular_busch_counterexample
