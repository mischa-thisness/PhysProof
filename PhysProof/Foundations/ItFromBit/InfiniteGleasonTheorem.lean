import PhysProof.Foundations.ItFromBit.GleasonTheorem
import PhysProof.Foundations.ItFromBit.InfiniteBuschTheorem
import PhysProof.Mathlib.LpSeparable

/-! Infinite-Dimensional Gleason Theorem — On separable infinite-dim complex H exactly one density operator gives all chances as tr(ρP); assumed: chances set by the projection alone, countable additivity on orthogonal projections. -/

noncomputable section

open Filter Topology TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace PhysProof.ItFromBit

universe u

section OrthogonalProjections

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure OpProjector (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  val : H →L[ℂ] H
  selfAdjoint : IsSelfAdjoint val
  idemp : val * val = val

namespace OpProjector

theorem ext {P₁ P₂ : OpProjector H} (h : P₁.val = P₂.val) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr

def zero : OpProjector H where
  val := 0
  selfAdjoint := by simp [IsSelfAdjoint]
  idemp := zero_mul 0

def one : OpProjector H where
  val := 1
  selfAdjoint := by simp [IsSelfAdjoint]
  idemp := one_mul 1

theorem adjoint_eq (P : OpProjector H) : P.val.adjoint = P.val := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact P.selfAdjoint.star_eq

theorem mul_comm_zero {P₁ P₂ : OpProjector H} (h : P₁.val * P₂.val = 0) :
    P₂.val * P₁.val = 0 := by
  have hadj := congrArg ContinuousLinearMap.adjoint h
  change (P₁.val ∘L P₂.val).adjoint = (0 : H →L[ℂ] H).adjoint at hadj
  rw [ContinuousLinearMap.adjoint_comp, map_zero, P₁.adjoint_eq, P₂.adjoint_eq] at hadj
  exact hadj

def add (P₁ P₂ : OpProjector H) (h : P₁.val * P₂.val = 0) : OpProjector H where
  val := P₁.val + P₂.val
  selfAdjoint := P₁.selfAdjoint.add P₂.selfAdjoint
  idemp := by
    have h21 : P₂.val * P₁.val = 0 := mul_comm_zero h
    rw [add_mul, mul_add, mul_add, P₁.idemp, P₂.idemp, h, h21, add_zero, zero_add]

def compl (P : OpProjector H) : OpProjector H where
  val := 1 - P.val
  selfAdjoint := (op_isSelfAdjoint_of_nonneg zero_le_one).sub P.selfAdjoint
  idemp := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, P.idemp]
    abel

theorem mul_compl (P : OpProjector H) : P.val * P.compl.val = 0 := by
  change P.val * (1 - P.val) = 0
  rw [mul_sub, mul_one, P.idemp, sub_self]

theorem add_compl (P : OpProjector H) :
    add P P.compl (mul_compl P) = one := by
  apply ext
  change P.val + (1 - P.val) = 1
  abel

theorem nonneg (P : OpProjector H) : 0 ≤ P.val := by
  have hsq : P.val.adjoint * P.val = P.val := by
    rw [P.adjoint_eq, P.idemp]
  rw [← hsq]
  exact op_adjoint_mul_self_nonneg P.val

theorem le_one (P : OpProjector H) : P.val ≤ 1 :=
  sub_nonneg.mp P.compl.nonneg

def toOpEffect (P : OpProjector H) : OpEffect H :=
  ⟨P.val, P.nonneg, P.le_one⟩

def rankOne {u : H} (hu : ‖u‖ = 1) : OpProjector H where
  val := rankOneOp u u
  selfAdjoint := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact rankOneOp_adjoint u u
  idemp := by
    ext x
    change rankOneOp u u (rankOneOp u u x) = rankOneOp u u x
    rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp

theorem rankOne_toOpEffect {u : H} (hu : ‖u‖ = 1) :
    (rankOne hu).toOpEffect = rankOneProj hu :=
  Subtype.ext rfl

theorem rankOne_mul_eq_zero {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℂ = 0) :
    (rankOne hu).val * (rankOne hv).val = 0 := by
  ext x
  change rankOneOp u u (rankOneOp v v x) = 0
  rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right, huv, mul_zero, zero_smul]

end OpProjector

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure OpProjectionMeasure (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  toFun : OpProjector H → ℝ
  nonneg : ∀ P : OpProjector H, 0 ≤ toFun P
  map_one : toFun OpProjector.one = 1
  map_add : ∀ (P₁ P₂ : OpProjector H) (h : P₁.val * P₂.val = 0),
    toFun (OpProjector.add P₁ P₂ h) = toFun P₁ + toFun P₂

namespace OpProjectionMeasure

theorem ext {μ₁ μ₂ : OpProjectionMeasure H}
    (h : ∀ P : OpProjector H, μ₁.toFun P = μ₂.toFun P) :
    μ₁ = μ₂ := by
  cases μ₁
  cases μ₂
  congr
  funext P
  exact h P

end OpProjectionMeasure

theorem opProjectionMeasure_map_zero (μ : OpProjectionMeasure H) :
    μ.toFun OpProjector.zero = 0 := by
  have hmul : (OpProjector.zero (H := H)).val * (OpProjector.zero (H := H)).val = 0 :=
    zero_mul 0
  have hadd := μ.map_add OpProjector.zero OpProjector.zero hmul
  have heq : OpProjector.add (OpProjector.zero (H := H)) OpProjector.zero hmul =
      OpProjector.zero := OpProjector.ext (zero_add (0 : H →L[ℂ] H))
  rw [heq] at hadd
  linarith

theorem opProjectionMeasure_le_one (μ : OpProjectionMeasure H) (P : OpProjector H) :
    μ.toFun P ≤ 1 := by
  have hadd := μ.map_add P P.compl (OpProjector.mul_compl P)
  rw [OpProjector.add_compl, μ.map_one] at hadd
  linarith [μ.nonneg P.compl]

def IsCountablyAdditiveProj (μ : OpProjectionMeasure H) : Prop :=
  ∀ (P : ℕ → OpProjector H) (S : OpProjector H),
    (∀ m n : ℕ, m ≠ n → (P m).val * (P n).val = 0) →
    (∀ x : H, HasSum (fun n => (P n).val x) (S.val x)) →
    HasSum (fun n => μ.toFun (P n)) (μ.toFun S)

def OpEffectMeasure.toOpProjectionMeasure (ν : OpEffectMeasure H) : OpProjectionMeasure H where
  toFun P := ν.toFun P.toOpEffect
  nonneg P := ν.nonneg P.toOpEffect
  map_one := ν.map_one
  map_add P₁ P₂ h := by
    have hle : P₁.toOpEffect.val + P₂.toOpEffect.val ≤ 1 := (OpProjector.add P₁ P₂ h).le_one
    have hadd := ν.map_add P₁.toOpEffect P₂.toOpEffect hle
    have heq : OpEffect.add P₁.toOpEffect P₂.toOpEffect hle =
        (OpProjector.add P₁ P₂ h).toOpEffect := Subtype.ext rfl
    rw [← heq]
    exact hadd

theorem isCountablyAdditiveProj_of_effect (ν : OpEffectMeasure H)
    (hν : IsCountablyAdditive ν) :
    IsCountablyAdditiveProj ν.toOpProjectionMeasure := by
  intro P S _ hsum
  exact hν (fun n => (P n).toOpEffect) S.toOpEffect hsum

end OrthogonalProjections

section MainTheorems

section GleasonFiniteRankHelpers

private def embed3 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : Fin 3 → H) (w : EuclideanSpace ℂ (Fin 3)) : H :=
  ∑ i : Fin 3, w.ofLp i • u i

private theorem embed3_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : Fin 3 → H) : embed3 u 0 = 0 := by
  simp [embed3]

private theorem embed3_add {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : Fin 3 → H) (w₁ w₂ : EuclideanSpace ℂ (Fin 3)) :
    embed3 u (w₁ + w₂) = embed3 u w₁ + embed3 u w₂ := by
  simp only [embed3, WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem embed3_sub {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : Fin 3 → H) (w₁ w₂ : EuclideanSpace ℂ (Fin 3)) :
    embed3 u (w₁ - w₂) = embed3 u w₁ - embed3 u w₂ := by
  simp only [embed3, WithLp.ofLp_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem embed3_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : Fin 3 → H) (c : ℂ) (w : EuclideanSpace ℂ (Fin 3)) :
    embed3 u (c • w) = c • embed3 u w := by
  simp only [embed3, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

private theorem embed3_sum {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : Fin 3 → H) (g : Fin 3 → EuclideanSpace ℂ (Fin 3)) :
    embed3 u (∑ j : Fin 3, g j) = ∑ j : Fin 3, embed3 u (g j) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, embed3_add, embed3_add]

private theorem inner_embed3_left {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : Fin 3 → H) (w : EuclideanSpace ℂ (Fin 3)) (x : H) :
    ⟪embed3 u w, x⟫_ℂ = inner ℂ w (WithLp.toLp 2 (fun i : Fin 3 => ⟪u i, x⟫_ℂ)) := by
  simp only [embed3, sum_inner, inner_smul_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem inner_embed3 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : Fin 3 → H} (hu : Orthonormal ℂ u) (w₁ w₂ : EuclideanSpace ℂ (Fin 3)) :
    ⟪embed3 u w₁, embed3 u w₂⟫_ℂ = inner ℂ w₁ w₂ := by
  rw [inner_embed3_left]
  congr 1
  apply WithLp.ofLp_injective 2
  funext i
  simp only [embed3, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [orthonormal_iff_ite.mp hu i i]
    simp
  · intro j _ hji
    rw [orthonormal_iff_ite.mp hu i j]
    simp [hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem norm_embed3 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : Fin 3 → H} (hu : Orthonormal ℂ u) (w : EuclideanSpace ℂ (Fin 3)) :
    ‖embed3 u w‖ = ‖w‖ := by
  have hsq : ‖embed3 u w‖ ^ 2 = ‖w‖ ^ 2 := by
    have h1 := congrArg Complex.re (inner_embed3 hu w w)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    simpa [sq] using h1
  nlinarith [norm_nonneg (embed3 u w), norm_nonneg w]

private theorem norm_unitize {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : H} (hx : 0 < ‖x‖) : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']

private theorem inner_unitize_self_smul {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x : H} (hx : 0 < ‖x‖) :
    ⟪(‖x‖⁻¹ : ℝ) • x, x⟫_ℂ • ((‖x‖⁻¹ : ℝ) • x) = x := by
  rw [← Complex.coe_smul (‖x‖⁻¹ : ℝ) x, inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, smul_smul]
  have hsc : ((‖x‖⁻¹ : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ 2) * ((‖x‖⁻¹ : ℝ) : ℂ) = 1 := by
    have hne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [Complex.ofReal_inv]
    field_simp [hne]
  convert one_smul ℂ x

private theorem exists_unit_ortho_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Fin 3 → H) (hv : Orthonormal ℂ v) {u₀ : H} (hu0 : ‖u₀‖ = 1) :
    ∃ u₁ : H, ‖u₁‖ = 1 ∧ ⟪u₀, u₁⟫_ℂ = 0 := by
  have h00 : ⟪u₀, u₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu0]; norm_num
  have hne : (v 0 - ⟪u₀, v 0⟫_ℂ • u₀) ≠ 0 ∨ (v 1 - ⟪u₀, v 1⟫_ℂ • u₀) ≠ 0 := by
    by_contra h
    push Not at h
    have hv0 : v 0 = ⟪u₀, v 0⟫_ℂ • u₀ := sub_eq_zero.mp h.1
    have hv1 : v 1 = ⟪u₀, v 1⟫_ℂ • u₀ := sub_eq_zero.mp h.2
    have hc0 : ⟪u₀, v 0⟫_ℂ ≠ 0 := by
      intro h0
      have h1 := hv.1 0
      rw [hv0, h0, zero_smul, norm_zero] at h1
      norm_num at h1
    have hc1 : ⟪u₀, v 1⟫_ℂ ≠ 0 := by
      intro h0
      have h1 := hv.1 1
      rw [hv1, h0, zero_smul, norm_zero] at h1
      norm_num at h1
    have h01 : ⟪v 0, v 1⟫_ℂ = 0 := hv.2 (by decide : (0 : Fin 3) ≠ 1)
    rw [hv0, hv1, inner_smul_left, inner_smul_right, h00, mul_one] at h01
    rcases mul_eq_zero.mp h01 with hc0' | hc1'
    · exact hc0 (star_eq_zero.mp hc0')
    · exact hc1 hc1'
  have hmake : ∀ j : Fin 3, v j - ⟪u₀, v j⟫_ℂ • u₀ ≠ 0 →
      ∃ u₁ : H, ‖u₁‖ = 1 ∧ ⟪u₀, u₁⟫_ℂ = 0 := by
    intro j hj
    let w : H := v j - ⟪u₀, v j⟫_ℂ • u₀
    refine ⟨(‖w‖⁻¹ : ℝ) • w, norm_unitize (norm_pos_iff.mpr hj), ?_⟩
    rw [← Complex.coe_smul, inner_smul_right]
    simp only [w, inner_sub_right, inner_smul_right, h00, mul_one, sub_self, mul_zero]
  rcases hne with h0 | h1
  · exact hmake 0 h0
  · exact hmake 1 h1

private theorem exists_unit_ortho_two {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Fin 3 → H) (hv : Orthonormal ℂ v) {u₀ u₁ : H}
    (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : ⟪u₀, u₁⟫_ℂ = 0) :
    ∃ u₂ : H, ‖u₂‖ = 1 ∧ ⟪u₀, u₂⟫_ℂ = 0 ∧ ⟪u₁, u₂⟫_ℂ = 0 := by
  have h00 : ⟪u₀, u₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu0]; norm_num
  have h11 : ⟪u₁, u₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu1]; norm_num
  have h10 : ⟪u₁, u₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h01, map_zero]
  let w : Fin 3 → H := fun j => v j - ⟪u₀, v j⟫_ℂ • u₀ - ⟪u₁, v j⟫_ℂ • u₁
  have hex : ∃ j : Fin 3, w j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hnorm1 : ∀ j : Fin 3, ‖⟪v j, u₀⟫_ℂ‖ ^ 2 + ‖⟪v j, u₁⟫_ℂ‖ ^ 2 = 1 := by
      intro j
      have hvj : v j = ⟪u₀, v j⟫_ℂ • u₀ + ⟪u₁, v j⟫_ℂ • u₁ := by
        have h0 := hall j
        dsimp [w] at h0
        rw [sub_sub, sub_eq_zero] at h0
        exact h0
      have hsq : ⟪v j, v j⟫_ℂ =
          ((‖⟪u₀, v j⟫_ℂ‖ ^ 2 + ‖⟪u₁, v j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hvj]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          h00, h11, h01, h10, mul_one, mul_zero, add_zero, zero_add]
        rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
          ← Complex.ofReal_add]
      have hre := congrArg Complex.re hsq
      rw [inner_self_eq_norm_sq_to_K, hv.1 j, Complex.ofReal_re] at hre
      norm_num at hre
      rw [norm_inner_symm (v j) u₀, norm_inner_symm (v j) u₁]
      linarith
    have hsum3 : (∑ j : Fin 3, ‖⟪v j, u₀⟫_ℂ‖ ^ 2) + ∑ j : Fin 3, ‖⟪v j, u₁⟫_ℂ‖ ^ 2 = 3 := by
      rw [← Finset.sum_add_distrib]
      have : ∑ j : Fin 3, (‖⟪v j, u₀⟫_ℂ‖ ^ 2 + ‖⟪v j, u₁⟫_ℂ‖ ^ 2) = ∑ _j : Fin 3, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ => hnorm1 j
      rw [this]
      norm_num
    have hb0 : ∑ j : Fin 3, ‖⟪v j, u₀⟫_ℂ‖ ^ 2 ≤ ‖u₀‖ ^ 2 := hv.sum_inner_products_le u₀
    have hb1 : ∑ j : Fin 3, ‖⟪v j, u₁⟫_ℂ‖ ^ 2 ≤ ‖u₁‖ ^ 2 := hv.sum_inner_products_le u₁
    rw [hu0] at hb0
    rw [hu1] at hb1
    linarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨(‖w j‖⁻¹ : ℝ) • w j, norm_unitize (norm_pos_iff.mpr hj), ?_, ?_⟩
  · rw [← Complex.coe_smul, inner_smul_right]
    simp only [w, inner_sub_right, inner_smul_right, h00, h01, mul_one, mul_zero, sub_self]
  · rw [← Complex.coe_smul, inner_smul_right]
    simp only [w, inner_sub_right, inner_smul_right, h10, h11, mul_one, mul_zero, sub_zero,
      sub_self]

private theorem exists_orthonormal3_spanning {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Fin 3 → H) (hv : Orthonormal ℂ v) (x y z : H) :
    ∃ (u : Fin 3 → H) (wx wy wz : EuclideanSpace ℂ (Fin 3)),
      Orthonormal ℂ u ∧
      x = embed3 u wx ∧ y = embed3 u wy ∧ z = embed3 u wz := by
  have hstep0 : ∃ u₀ : H, ‖u₀‖ = 1 ∧ x = ⟪u₀, x⟫_ℂ • u₀ := by
    by_cases hx : x = 0
    · refine ⟨v 0, hv.1 0, ?_⟩
      simp [hx]
    · exact ⟨(‖x‖⁻¹ : ℝ) • x, norm_unitize (norm_pos_iff.mpr hx),
        (inner_unitize_self_smul (norm_pos_iff.mpr hx)).symm⟩
  obtain ⟨u₀, hu0, hx0⟩ := hstep0
  have h00 : ⟪u₀, u₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu0]; norm_num
  have hstep1 : ∃ u₁ : H, ‖u₁‖ = 1 ∧ ⟪u₀, u₁⟫_ℂ = 0 ∧
      y = ⟪u₀, y⟫_ℂ • u₀ + ⟪u₁, y⟫_ℂ • u₁ := by
    let y' : H := y - ⟪u₀, y⟫_ℂ • u₀
    have hy'0 : ⟪u₀, y'⟫_ℂ = 0 := by
      simp only [y', inner_sub_right, inner_smul_right, h00, mul_one, sub_self]
    by_cases hy' : y' = 0
    · obtain ⟨u₁, hu1, h01⟩ := exists_unit_ortho_one v hv hu0
      have hy0 : y = ⟪u₀, y⟫_ℂ • u₀ := sub_eq_zero.mp hy'
      have h10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
      have h1y : ⟪u₁, y⟫_ℂ = 0 := by rw [hy0, inner_smul_right, h10, mul_zero]
      refine ⟨u₁, hu1, h01, ?_⟩
      rw [h1y, zero_smul, add_zero]
      exact hy0
    · let u₁ : H := (‖y'‖⁻¹ : ℝ) • y'
      have hu1 : ‖u₁‖ = 1 := norm_unitize (norm_pos_iff.mpr hy')
      have h01 : ⟪u₀, u₁⟫_ℂ = 0 := by
        change ⟪u₀, (‖y'‖⁻¹ : ℝ) • y'⟫_ℂ = 0
        rw [← Complex.coe_smul, inner_smul_right, hy'0, mul_zero]
      have h10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
      have hy'_eq : ⟪u₁, y⟫_ℂ • u₁ = y' := by
        have h1y : ⟪u₁, y⟫_ℂ = ⟪u₁, y'⟫_ℂ := by
          have hydec : y = ⟪u₀, y⟫_ℂ • u₀ + y' := (add_sub_cancel _ _).symm
          conv_lhs => rw [hydec]
          rw [inner_add_right, inner_smul_right, h10, mul_zero, zero_add]
        rw [h1y]
        exact inner_unitize_self_smul (norm_pos_iff.mpr hy')
      refine ⟨u₁, hu1, h01, ?_⟩
      rw [hy'_eq]
      exact (add_sub_cancel _ _).symm
  obtain ⟨u₁, hu1, h01, hy1⟩ := hstep1
  have h11 : ⟪u₁, u₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu1]; norm_num
  have h10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hstep2 : ∃ u₂ : H, ‖u₂‖ = 1 ∧ ⟪u₀, u₂⟫_ℂ = 0 ∧ ⟪u₁, u₂⟫_ℂ = 0 ∧
      z = ⟪u₀, z⟫_ℂ • u₀ + ⟪u₁, z⟫_ℂ • u₁ + ⟪u₂, z⟫_ℂ • u₂ := by
    let z' : H := z - ⟪u₀, z⟫_ℂ • u₀ - ⟪u₁, z⟫_ℂ • u₁
    have hz'0 : ⟪u₀, z'⟫_ℂ = 0 := by
      simp only [z', inner_sub_right, inner_smul_right, h00, h01, mul_one, mul_zero, sub_self]
    have hz'1 : ⟪u₁, z'⟫_ℂ = 0 := by
      simp only [z', inner_sub_right, inner_smul_right, h10, h11, mul_one, mul_zero, sub_zero,
        sub_self]
    by_cases hz' : z' = 0
    · obtain ⟨u₂, hu2, h02, h12⟩ := exists_unit_ortho_two v hv hu0 hu1 h01
      have hz12 : z = ⟪u₀, z⟫_ℂ • u₀ + ⟪u₁, z⟫_ℂ • u₁ := by
        dsimp [z'] at hz'
        rw [sub_sub, sub_eq_zero] at hz'
        exact hz'
      have h20 : ⟪u₂, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h02, map_zero]
      have h21 : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
      have h2z : ⟪u₂, z⟫_ℂ = 0 := by
        rw [hz12, inner_add_right, inner_smul_right, inner_smul_right, h20, h21]
        simp
      refine ⟨u₂, hu2, h02, h12, ?_⟩
      rw [h2z, zero_smul, add_zero]
      exact hz12
    · let u₂ : H := (‖z'‖⁻¹ : ℝ) • z'
      have hu2 : ‖u₂‖ = 1 := norm_unitize (norm_pos_iff.mpr hz')
      have h02 : ⟪u₀, u₂⟫_ℂ = 0 := by
        change ⟪u₀, (‖z'‖⁻¹ : ℝ) • z'⟫_ℂ = 0
        rw [← Complex.coe_smul, inner_smul_right, hz'0, mul_zero]
      have h12 : ⟪u₁, u₂⟫_ℂ = 0 := by
        change ⟪u₁, (‖z'‖⁻¹ : ℝ) • z'⟫_ℂ = 0
        rw [← Complex.coe_smul, inner_smul_right, hz'1, mul_zero]
      have h20 : ⟪u₂, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h02, map_zero]
      have h21 : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
      have hz'_eq : ⟪u₂, z⟫_ℂ • u₂ = z' := by
        have h2z : ⟪u₂, z⟫_ℂ = ⟪u₂, z'⟫_ℂ := by
          have hzdec : z = ⟪u₀, z⟫_ℂ • u₀ + ⟪u₁, z⟫_ℂ • u₁ + z' := by
            dsimp [z']; abel
          conv_lhs => rw [hzdec]
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, h20, h21]
          simp
        rw [h2z]
        exact inner_unitize_self_smul (norm_pos_iff.mpr hz')
      refine ⟨u₂, hu2, h02, h12, ?_⟩
      rw [hz'_eq]
      dsimp [z']
      abel
  obtain ⟨u₂, hu2, h02, h12, hz2⟩ := hstep2
  let u : Fin 3 → H := ![u₀, u₁, u₂]
  have hu_0 : u 0 = u₀ := rfl
  have hu_1 : u 1 = u₁ := rfl
  have hu_2 : u 2 = u₂ := rfl
  have horth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪u 0, u 0⟫_ℂ = 1; rw [hu_0]; exact h00
    · change ⟪u 0, u 1⟫_ℂ = 0; rw [hu_0, hu_1]; exact h01
    · change ⟪u 0, u 2⟫_ℂ = 0; rw [hu_0, hu_2]; exact h02
    · change ⟪u 1, u 0⟫_ℂ = 0; rw [hu_1, hu_0]; exact h10
    · change ⟪u 1, u 1⟫_ℂ = 1; rw [hu_1]; exact h11
    · change ⟪u 1, u 2⟫_ℂ = 0; rw [hu_1, hu_2]; exact h12
    · change ⟪u 2, u 0⟫_ℂ = 0; rw [hu_2, hu_0, ← inner_conj_symm, h02, map_zero]
    · change ⟪u 2, u 1⟫_ℂ = 0; rw [hu_2, hu_1, ← inner_conj_symm, h12, map_zero]
    · change ⟪u 2, u 2⟫_ℂ = 1; rw [hu_2, inner_self_eq_norm_sq_to_K, hu2]; norm_num
  refine ⟨u, WithLp.toLp 2 ![⟪u₀, x⟫_ℂ, 0, 0], WithLp.toLp 2 ![⟪u₀, y⟫_ℂ, ⟪u₁, y⟫_ℂ, 0],
    WithLp.toLp 2 ![⟪u₀, z⟫_ℂ, ⟪u₁, z⟫_ℂ, ⟪u₂, z⟫_ℂ], horth, ?_, ?_, ?_⟩
  · unfold embed3
    rw [Fin.sum_univ_three]
    change x = ⟪u₀, x⟫_ℂ • u 0 + (0 : ℂ) • u 1 + (0 : ℂ) • u 2
    rw [hu_0, zero_smul, zero_smul, add_zero, add_zero]
    exact hx0
  · unfold embed3
    rw [Fin.sum_univ_three]
    change y = ⟪u₀, y⟫_ℂ • u 0 + ⟪u₁, y⟫_ℂ • u 1 + (0 : ℂ) • u 2
    rw [hu_0, hu_1, zero_smul, add_zero]
    exact hy1
  · unfold embed3
    rw [Fin.sum_univ_three]
    change z = ⟪u₀, z⟫_ℂ • u 0 + ⟪u₁, z⟫_ℂ • u 1 + ⟪u₂, z⟫_ℂ • u 2
    rw [hu_0, hu_1, hu_2]
    exact hz2

private def proj3 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : Fin 3 → H} (hu : Orthonormal ℂ u) : OpProjector H :=
  OpProjector.add
    (OpProjector.add (OpProjector.rankOne (hu.1 0)) (OpProjector.rankOne (hu.1 1))
      (OpProjector.rankOne_mul_eq_zero (hu.1 0) (hu.1 1) (hu.2 (by decide))))
    (OpProjector.rankOne (hu.1 2))
    (by
      change ((OpProjector.rankOne (hu.1 0)).val + (OpProjector.rankOne (hu.1 1)).val) *
        (OpProjector.rankOne (hu.1 2)).val = 0
      rw [add_mul,
        OpProjector.rankOne_mul_eq_zero (hu.1 0) (hu.1 2) (hu.2 (by decide)),
        OpProjector.rankOne_mul_eq_zero (hu.1 1) (hu.1 2) (hu.2 (by decide)),
        add_zero])

private theorem proj3_apply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : Fin 3 → H} (hu : Orthonormal ℂ u) (x : H) :
    (proj3 hu).val x = ∑ i : Fin 3, ⟪u i, x⟫_ℂ • u i := by
  change (rankOneOp (u 0) (u 0) + rankOneOp (u 1) (u 1) + rankOneOp (u 2) (u 2)) x = _
  rw [Fin.sum_univ_three]
  simp [rankOneOp_apply]

private theorem opProjectionMeasure_proj3 {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (μ : OpProjectionMeasure H)
    {u : Fin 3 → H} (hu : Orthonormal ℂ u) :
    μ.toFun (proj3 hu) = ∑ i : Fin 3, μ.toFun (OpProjector.rankOne (hu.1 i)) := by
  unfold proj3
  rw [μ.map_add, μ.map_add, Fin.sum_univ_three]

private theorem proj3_basis_invariance {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u : Fin 3 → H} (hu : Orthonormal ℂ u)
    (b : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    have hu' : Orthonormal ℂ (fun i : Fin 3 => embed3 u (b i)) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [inner_embed3 hu, orthonormal_iff_ite.mp b.orthonormal i j]
    proj3 hu' = proj3 hu := by
  intro hu'
  apply OpProjector.ext
  ext x
  rw [proj3_apply hu', proj3_apply hu]
  let y : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 => ⟪u i, x⟫_ℂ)
  have h1 : ∀ i : Fin 3, ⟪embed3 u (b i), x⟫_ℂ = b.repr y i := fun i => by
    rw [inner_embed3_left, OrthonormalBasis.repr_apply_apply]
  have hsum : ∑ i : Fin 3, ⟪embed3 u (b i), x⟫_ℂ • embed3 u (b i) =
      embed3 u (∑ i : Fin 3, b.repr y i • b i) := by
    rw [embed3_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 i, embed3_smul]
  rw [hsum, b.sum_repr y]
  rfl

private def frameOn3 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : OpProjectionMeasure H)
    {u : Fin 3 → H} (hu : Orthonormal ℂ u) : ComplexFrameFunction (Fin 3) where
  toFun w := if hw : ‖w‖ = 1 then
    μ.toFun (OpProjector.rankOne (by rw [norm_embed3 hu, hw] : ‖embed3 u w‖ = 1)) else 0
  weight := μ.toFun (proj3 hu)
  nonneg w hw := by
    simp only [hw, ↓reduceDIte]
    exact μ.nonneg _
  basis_sum b := by
    have hu' : Orthonormal ℂ (fun i : Fin 3 => embed3 u (b i)) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [inner_embed3 hu, orthonormal_iff_ite.mp b.orthonormal i j]
    have hinv : proj3 hu' = proj3 hu := proj3_basis_invariance hu b
    rw [← hinv, opProjectionMeasure_proj3 μ hu']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    simp only [hbi, ↓reduceDIte]

open Classical in
private def gleasonQuad {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : OpProjectionMeasure H) (x : H) : ℝ :=
  if hx : x = 0 then 0 else
    ‖x‖ ^ 2 * μ.toFun (OpProjector.rankOne (norm_unitize (norm_pos_iff.mpr hx)))

private theorem gleasonQuad_unit {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : OpProjectionMeasure H) {u : H} (hu : ‖u‖ = 1) :
    gleasonQuad μ u = μ.toFun (OpProjector.rankOne hu) := by
  have hne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  simp only [gleasonQuad, hne, ↓reduceDIte, hu, one_pow, one_mul]
  congr 1
  apply OpProjector.ext
  simp [OpProjector.rankOne]

private theorem gleasonQuad_nonneg {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : OpProjectionMeasure H) (x : H) : 0 ≤ gleasonQuad μ x := by
  by_cases hx : x = 0
  · simp [gleasonQuad, hx]
  · simp only [gleasonQuad, hx, ↓reduceDIte]
    exact mul_nonneg (sq_nonneg _) (μ.nonneg _)

private theorem gleasonQuad_le_norm_sq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : OpProjectionMeasure H) (x : H) : gleasonQuad μ x ≤ ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [gleasonQuad, hx]
  · simp only [gleasonQuad, hx, ↓reduceDIte]
    have hle :=
      opProjectionMeasure_le_one μ (OpProjector.rankOne (norm_unitize (norm_pos_iff.mpr hx)))
    nlinarith [sq_nonneg ‖x‖]

private theorem gleason_quad_on_embed3 {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : OpProjectionMeasure H) {u : Fin 3 → H} (hu : Orthonormal ℂ u) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℂ, T.IsHermitian ∧
      ∀ w : EuclideanSpace ℂ (Fin 3),
        gleasonQuad μ (embed3 u w) = (star w.ofLp ⬝ᵥ T.mulVec w.ofLp).re := by
  let f := frameOn3 μ hu
  have hWnn : 0 ≤ f.weight := μ.nonneg (proj3 hu)
  rcases hWnn.eq_or_lt with hW0 | hWpos
  · refine ⟨0, Matrix.isHermitian_zero, fun w => ?_⟩
    simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
    by_cases hw : w = 0
    · rw [hw, embed3_zero]
      simp [gleasonQuad]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hne : embed3 u w ≠ 0 := by
        intro h0
        have := norm_embed3 hu w
        rw [h0, norm_zero] at this
        linarith
      let w₁ : EuclideanSpace ℂ (Fin 3) := (‖w‖⁻¹ : ℝ) • w
      have hw₁ : ‖w₁‖ = 1 := norm_unitize hwpos
      have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = Fintype.card (Fin 3) := by
        rw [finrank_euclideanSpace, Fintype.card_fin]
      have horth1 : Orthonormal ℂ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => w₁)) := by
        rw [orthonormal_iff_ite]
        intro ⟨i, hi⟩ ⟨j, hj⟩
        have hi0 : i = 0 := hi
        have hj0 : j = 0 := hj
        subst hi0; subst hj0
        simp only [Set.domRestrict_apply, ↓reduceIte]
        rw [inner_self_eq_norm_sq_to_K, hw₁]; norm_num
      obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth1
      have hb0 : b 0 = w₁ := hb 0 rfl
      have hsum := f.basis_sum b
      rw [← hW0, Fin.sum_univ_three, hb0] at hsum
      have hfw1 : f.toFun w₁ = 0 := by
        linarith [f.nonneg w₁ hw₁, f.nonneg (b 1) (b.orthonormal.1 1),
          f.nonneg (b 2) (b.orthonormal.1 2)]
      have hunit_eq : (‖embed3 u w‖⁻¹ : ℝ) • embed3 u w = embed3 u w₁ := by
        rw [norm_embed3 hu, ← Complex.coe_smul, ← embed3_smul, Complex.coe_smul]
      simp only [gleasonQuad, hne, ↓reduceDIte]
      have hproj_eq : OpProjector.rankOne (norm_unitize (norm_pos_iff.mpr hne)) =
          OpProjector.rankOne (by rw [norm_embed3 hu, hw₁] : ‖embed3 u w₁‖ = 1) := by
        apply OpProjector.ext
        simp only [OpProjector.rankOne, hunit_eq]
      rw [hproj_eq]
      have hval : μ.toFun (OpProjector.rankOne (by rw [norm_embed3 hu, hw₁] : ‖embed3 u w₁‖ = 1)) =
          0 := by
        simpa only [f, frameOn3, hw₁, ↓reduceDIte] using hfw1
      rw [hval, mul_zero]
  · let W : ℝ := f.weight
    let f₁ : ComplexFrameFunction (Fin 3) :=
      { toFun := fun w => W⁻¹ * f.toFun w
        weight := 1
        nonneg := fun w hw => mul_nonneg (inv_nonneg.mpr hWpos.le) (f.nonneg w hw)
        basis_sum := fun b => by
          rw [← Finset.mul_sum, f.basis_sum b, inv_mul_cancel₀ hWpos.ne'] }
    obtain ⟨ρ₁, hρ₁, -⟩ := gleason_frame_function (by simp) f₁ rfl
    let T : Matrix (Fin 3) (Fin 3) ℂ := (W : ℂ) • ρ₁.M.mat
    have hTh : T.IsHermitian := by
      ext i j
      simp only [T, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.star_def, map_mul, Complex.conj_ofReal]
      congr 1
      have h := congrFun₂ ρ₁.M.H.eq i j
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
    refine ⟨T, hTh, fun w => ?_⟩
    by_cases hw : w = 0
    · rw [hw, embed3_zero]
      simp [gleasonQuad]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hne : embed3 u w ≠ 0 := by
        intro h0
        have := norm_embed3 hu w
        rw [h0, norm_zero] at this
        linarith
      let w₁ : EuclideanSpace ℂ (Fin 3) := (‖w‖⁻¹ : ℝ) • w
      have hw₁ : ‖w₁‖ = 1 := norm_unitize hwpos
      have hunit_eq : (‖embed3 u w‖⁻¹ : ℝ) • embed3 u w = embed3 u w₁ := by
        rw [norm_embed3 hu, ← Complex.coe_smul, ← embed3_smul, Complex.coe_smul]
      have hproj_eq : OpProjector.rankOne (norm_unitize (norm_pos_iff.mpr hne)) =
          OpProjector.rankOne (by rw [norm_embed3 hu, hw₁] : ‖embed3 u w₁‖ = 1) := by
        apply OpProjector.ext
        simp only [OpProjector.rankOne, hunit_eq]
      have hfw1 : f.toFun w₁ = W * (star w₁.ofLp ⬝ᵥ ρ₁.M.mat.mulVec w₁.ofLp).re := by
        have h1 := hρ₁ w₁ hw₁
        change W⁻¹ * f.toFun w₁ = (star w₁.ofLp ⬝ᵥ ρ₁.M.mat.mulVec w₁.ofLp).re at h1
        have h2 := congrArg (W * ·) h1
        rw [← mul_assoc, mul_inv_cancel₀ hWpos.ne', one_mul] at h2
        exact h2
      have hval : μ.toFun (OpProjector.rankOne (by rw [norm_embed3 hu, hw₁] : ‖embed3 u w₁‖ = 1)) =
          W * (star w₁.ofLp ⬝ᵥ ρ₁.M.mat.mulVec w₁.ofLp).re := by
        simpa only [f, frameOn3, hw₁, ↓reduceDIte] using hfw1
      simp only [gleasonQuad, hne, ↓reduceDIte]
      rw [hproj_eq, hval, norm_embed3 hu]
      have hw_eq : w.ofLp = (‖w‖ : ℂ) • w₁.ofLp := by
        change w.ofLp = (‖w‖ : ℂ) • ((‖w‖⁻¹ : ℝ) • w.ofLp)
        rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul]
      conv_rhs => rw [hw_eq]
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hTmul : star w₁.ofLp ⬝ᵥ T.mulVec w₁.ofLp =
          (W : ℂ) * (star w₁.ofLp ⬝ᵥ ρ₁.M.mat.mulVec w₁.ofLp) := by
        simp only [T, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hTmul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring

private def gleasonRealForm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : OpProjectionMeasure H) (x y : H) : ℝ :=
  (gleasonQuad μ (x + y) - gleasonQuad μ (x - y)) / 4

private def gleasonSesq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : OpProjectionMeasure H) (x y : H) : ℂ :=
  (gleasonRealForm μ x y : ℂ) - Complex.I * (gleasonRealForm μ x (Complex.I • y) : ℂ)

private theorem star_dotProduct_mulVec_herm {T : Matrix (Fin 3) (Fin 3) ℂ} (hT : T.IsHermitian)
    (a b : Fin 3 → ℂ) :
    star b ⬝ᵥ T.mulVec a = star (star a ⬝ᵥ T.mulVec b) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : star (T j i) = T i j := by
    have h := congrFun₂ hT.eq i j
    simpa [Matrix.conjTranspose_apply] using h
  rw [hij]
  ring

private theorem gleasonSesq_embed3 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : OpProjectionMeasure H) {u : Fin 3 → H}
    {T : Matrix (Fin 3) (Fin 3) ℂ} (hT : T.IsHermitian)
    (hQ : ∀ w : EuclideanSpace ℂ (Fin 3),
      gleasonQuad μ (embed3 u w) = (star w.ofLp ⬝ᵥ T.mulVec w.ofLp).re)
    (w₁ w₂ : EuclideanSpace ℂ (Fin 3)) :
    gleasonSesq μ (embed3 u w₁) (embed3 u w₂) = star w₁.ofLp ⬝ᵥ T.mulVec w₂.ofLp := by
  have hreal : ∀ a b : EuclideanSpace ℂ (Fin 3),
      gleasonRealForm μ (embed3 u a) (embed3 u b) = (star a.ofLp ⬝ᵥ T.mulVec b.ofLp).re := by
    intro a b
    unfold gleasonRealForm
    rw [← embed3_add, ← embed3_sub, hQ (a + b), hQ (a - b)]
    have hadd : star (a + b).ofLp ⬝ᵥ T.mulVec (a + b).ofLp =
        star a.ofLp ⬝ᵥ T.mulVec a.ofLp + star a.ofLp ⬝ᵥ T.mulVec b.ofLp +
          star b.ofLp ⬝ᵥ T.mulVec a.ofLp + star b.ofLp ⬝ᵥ T.mulVec b.ofLp := by
      simp only [WithLp.ofLp_add, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
      ring
    have hsub : star (a - b).ofLp ⬝ᵥ T.mulVec (a - b).ofLp =
        star a.ofLp ⬝ᵥ T.mulVec a.ofLp - star a.ofLp ⬝ᵥ T.mulVec b.ofLp -
          star b.ofLp ⬝ᵥ T.mulVec a.ofLp + star b.ofLp ⬝ᵥ T.mulVec b.ofLp := by
      simp only [WithLp.ofLp_sub, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [hadd, hsub, star_dotProduct_mulVec_herm hT a.ofLp b.ofLp]
    simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
    ring
  have hre := hreal w₁ w₂
  have him : gleasonRealForm μ (embed3 u w₁) (Complex.I • embed3 u w₂) =
      -(star w₁.ofLp ⬝ᵥ T.mulVec w₂.ofLp).im := by
    rw [← embed3_smul, hreal w₁ (Complex.I • w₂)]
    have hI : star w₁.ofLp ⬝ᵥ T.mulVec (Complex.I • w₂).ofLp =
        Complex.I * (star w₁.ofLp ⬝ᵥ T.mulVec w₂.ofLp) := by
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hI]
    simp
  unfold gleasonSesq
  rw [hre, him]
  apply Complex.ext <;> simp

private theorem gleasonSesq_add_right {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : Fin 3 → H) (hv : Orthonormal ℂ v) (μ : OpProjectionMeasure H)
    (x y₁ y₂ : H) :
    gleasonSesq μ x (y₁ + y₂) = gleasonSesq μ x y₁ + gleasonSesq μ x y₂ := by
  obtain ⟨u, wx, wy₁, wy₂, hu, rfl, rfl, rfl⟩ := exists_orthonormal3_spanning v hv x y₁ y₂
  obtain ⟨T, hT, hQ⟩ := gleason_quad_on_embed3 μ hu
  rw [← embed3_add, gleasonSesq_embed3 μ hT hQ, gleasonSesq_embed3 μ hT hQ,
    gleasonSesq_embed3 μ hT hQ]
  simp only [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add]

private theorem gleasonSesq_smul_right {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : Fin 3 → H) (hv : Orthonormal ℂ v) (μ : OpProjectionMeasure H)
    (c : ℂ) (x y : H) :
    gleasonSesq μ x (c • y) = c * gleasonSesq μ x y := by
  obtain ⟨u, wx, wy, _, hu, rfl, rfl, _⟩ := exists_orthonormal3_spanning v hv x y 0
  obtain ⟨T, hT, hQ⟩ := gleason_quad_on_embed3 μ hu
  rw [← embed3_smul, gleasonSesq_embed3 μ hT hQ, gleasonSesq_embed3 μ hT hQ]
  simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private theorem gleasonSesq_add_left {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : Fin 3 → H) (hv : Orthonormal ℂ v) (μ : OpProjectionMeasure H)
    (x₁ x₂ y : H) :
    gleasonSesq μ (x₁ + x₂) y = gleasonSesq μ x₁ y + gleasonSesq μ x₂ y := by
  obtain ⟨u, wx₁, wx₂, wy, hu, rfl, rfl, rfl⟩ := exists_orthonormal3_spanning v hv x₁ x₂ y
  obtain ⟨T, hT, hQ⟩ := gleason_quad_on_embed3 μ hu
  rw [← embed3_add, gleasonSesq_embed3 μ hT hQ, gleasonSesq_embed3 μ hT hQ,
    gleasonSesq_embed3 μ hT hQ]
  simp only [WithLp.ofLp_add, star_add, add_dotProduct]

private theorem gleasonSesq_smul_left {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : Fin 3 → H) (hv : Orthonormal ℂ v) (μ : OpProjectionMeasure H)
    (c : ℂ) (x y : H) :
    gleasonSesq μ (c • x) y = starRingEnd ℂ c * gleasonSesq μ x y := by
  obtain ⟨u, wx, wy, _, hu, rfl, rfl, _⟩ := exists_orthonormal3_spanning v hv x y 0
  obtain ⟨T, hT, hQ⟩ := gleason_quad_on_embed3 μ hu
  rw [← embed3_smul, gleasonSesq_embed3 μ hT hQ, gleasonSesq_embed3 μ hT hQ]
  simp only [WithLp.ofLp_smul, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def]

private theorem gleasonSesq_conj_symm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : Fin 3 → H) (hv : Orthonormal ℂ v) (μ : OpProjectionMeasure H)
    (x y : H) :
    starRingEnd ℂ (gleasonSesq μ y x) = gleasonSesq μ x y := by
  obtain ⟨u, wx, wy, _, hu, rfl, rfl, _⟩ := exists_orthonormal3_spanning v hv x y 0
  obtain ⟨T, hT, hQ⟩ := gleason_quad_on_embed3 μ hu
  rw [gleasonSesq_embed3 μ hT hQ, gleasonSesq_embed3 μ hT hQ]
  exact (star_dotProduct_mulVec_herm hT wy.ofLp wx.ofLp).symm

private theorem gleasonSesq_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : Fin 3 → H) (hv : Orthonormal ℂ v) (μ : OpProjectionMeasure H)
    (x : H) :
    gleasonSesq μ x x = (gleasonQuad μ x : ℂ) := by
  obtain ⟨u, wx, _, _, hu, rfl, _, _⟩ := exists_orthonormal3_spanning v hv x 0 0
  obtain ⟨T, hT, hQ⟩ := gleason_quad_on_embed3 μ hu
  rw [gleasonSesq_embed3 μ hT hQ, hQ wx]
  apply Complex.ext
  · simp
  · simpa using hT.im_star_dotProduct_mulVec_self wx.ofLp

private theorem gleasonSesq_norm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : Fin 3 → H) (hv : Orthonormal ℂ v) (μ : OpProjectionMeasure H)
    (x y : H) :
    ‖gleasonSesq μ x y‖ ≤ ‖x‖ * ‖y‖ := by
  set a : ℝ := gleasonQuad μ x
  set b : ℝ := gleasonQuad μ y
  set w : ℂ := gleasonSesq μ x y
  have ha : 0 ≤ a := gleasonQuad_nonneg μ x
  have hb : 0 ≤ b := gleasonQuad_nonneg μ y
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * ‖w‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 * b := by
    intro t
    let z : ℂ := (t : ℂ) * starRingEnd ℂ w
    have hnn : 0 ≤ (gleasonSesq μ (x + z • y) (x + z • y)).re := by
      rw [gleasonSesq_self v hv μ, Complex.ofReal_re]
      exact gleasonQuad_nonneg μ _
    rw [gleasonSesq_add_left v hv, gleasonSesq_add_right v hv, gleasonSesq_add_right v hv,
      gleasonSesq_smul_left v hv, gleasonSesq_smul_left v hv,
      gleasonSesq_smul_right v hv, gleasonSesq_smul_right v hv,
      gleasonSesq_self v hv, gleasonSesq_self v hv] at hnn
    have hyx : gleasonSesq μ y x = starRingEnd ℂ w := by
      have h := congrArg (starRingEnd ℂ) (gleasonSesq_conj_symm v hv μ x y)
      simpa [w] using h
    rw [hyx] at hnn
    have hzw : z * w = ((t * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [z]
      rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hszw : starRingEnd ℂ z * starRingEnd ℂ w = ((t * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [z]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_assoc, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hszz : starRingEnd ℂ z * (z * (b : ℂ)) = ((t ^ 2 * ‖w‖ ^ 2 * b : ℝ) : ℂ) := by
      dsimp [z]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]
      calc (t : ℂ) * w * ((t : ℂ) * starRingEnd ℂ w * (b : ℂ))
          = ((t : ℂ) ^ 2) * (w * starRingEnd ℂ w) * (b : ℂ) := by ring
        _ = ((t ^ 2 * ‖w‖ ^ 2 * b : ℝ) : ℂ) := by
            rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
              ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    change 0 ≤ ((a : ℂ) + z * w + (starRingEnd ℂ z * starRingEnd ℂ w +
      starRingEnd ℂ z * (z * (b : ℂ)))).re at hnn
    rw [hzw, hszw, hszz] at hnn
    simp only [Complex.add_re, Complex.ofReal_re] at hnn
    linarith
  have hcs : ‖w‖ ^ 2 ≤ a * b := by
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
        exact (div_le_iff₀ hbpos).mp (by linarith)
  have hab : a * b ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul (gleasonQuad_le_norm_sq μ x) (gleasonQuad_le_norm_sq μ y) hb (sq_nonneg _)
  nlinarith [norm_nonneg w, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

end GleasonFiniteRankHelpers

theorem gleason_finite_rank_operator {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Fin 3 → H) (hv : Orthonormal ℂ v)
    (μ : OpProjectionMeasure H) :
    ∃! ρ : H →L[ℂ] H,
      0 ≤ ρ ∧ ρ ≤ 1 ∧
      ∀ (u : H) (hu : ‖u‖ = 1),
        μ.toFun (OpProjector.rankOne hu) = (⟪u, ρ u⟫_ℂ).re := by
  let dualFun : H → StrongDual ℂ H := fun x =>
    LinearMap.mkContinuous
      { toFun := fun y => gleasonSesq μ x y
        map_add' := fun y₁ y₂ => gleasonSesq_add_right v hv μ x y₁ y₂
        map_smul' := fun c y => by
          simpa [RingHom.id_apply, smul_eq_mul] using gleasonSesq_smul_right v hv μ c x y }
      ‖x‖ (fun y => gleasonSesq_norm_le v hv μ x y)
  let ρ : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun x => (InnerProductSpace.toDual ℂ H).symm (dualFun x)
        map_add' := fun x₁ x₂ => by
          apply (InnerProductSpace.toDual ℂ H).injective
          ext y
          simp only [LinearIsometryEquiv.apply_symm_apply, map_add, _root_.add_apply]
          exact gleasonSesq_add_left v hv μ x₁ x₂ y
        map_smul' := fun c x => by
          apply (InnerProductSpace.toDual ℂ H).injective
          ext y
          simp only [LinearIsometryEquiv.apply_symm_apply, map_smulₛₗ, RingHom.id_apply,
            _root_.smul_apply, smul_eq_mul]
          exact gleasonSesq_smul_left v hv μ c x y }
      1 (fun x => by
        rw [one_mul]
        change ‖(InnerProductSpace.toDual ℂ H).symm (dualFun x)‖ ≤ ‖x‖
        rw [LinearIsometryEquiv.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _)
  have hρ_inner : ∀ x y : H, ⟪ρ x, y⟫_ℂ = gleasonSesq μ x y := fun x y => by
    change (InnerProductSpace.toDual ℂ H) ((InnerProductSpace.toDual ℂ H).symm (dualFun x)) y = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hρ_sym : ∀ x y : H, ⟪ρ x, y⟫_ℂ = ⟪x, ρ y⟫_ℂ := fun x y => by
    rw [hρ_inner, ← inner_conj_symm, hρ_inner, gleasonSesq_conj_symm v hv μ]
  have hρ_nonneg : 0 ≤ ρ := by
    refine op_isPositive_of_symm_nonneg hρ_sym fun x => ?_
    rw [hρ_inner, gleasonSesq_self v hv μ, Complex.ofReal_re]
    exact gleasonQuad_nonneg μ x
  have hρ_le_one : ρ ≤ 1 := by
    rw [← sub_nonneg]
    refine op_isPositive_of_symm_nonneg (fun x y => ?_) (fun x => ?_)
    · change ⟪x - ρ x, y⟫_ℂ = ⟪x, y - ρ y⟫_ℂ
      rw [inner_sub_left, inner_sub_right, hρ_sym]
    · change 0 ≤ (⟪x - ρ x, x⟫_ℂ).re
      rw [inner_sub_left, Complex.sub_re, hρ_inner, gleasonSesq_self v hv μ, Complex.ofReal_re]
      have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [hxx]
      linarith [gleasonQuad_le_norm_sq μ x]
  have hρ_unit : ∀ (u : H) (hu : ‖u‖ = 1),
      μ.toFun (OpProjector.rankOne hu) = (⟪u, ρ u⟫_ℂ).re := by
    intro u hu
    rw [← hρ_sym u u, hρ_inner, gleasonSesq_self v hv μ, Complex.ofReal_re,
      gleasonQuad_unit μ hu]
  refine ⟨ρ, ⟨hρ_nonneg, hρ_le_one, hρ_unit⟩, ?_⟩
  rintro σ ⟨hσ_nn, -, hσ_unit⟩
  have hall_re : ∀ x : H, (⟪x, σ x⟫_ℂ).re = (⟪x, ρ x⟫_ℂ).re := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : H := (‖x‖⁻¹ : ℝ) • x
      have hu : ‖u‖ = 1 := norm_unitize hxpos
      have hx_eq : x = (‖x‖ : ℂ) • u := by
        rw [Complex.coe_smul]
        change x = ‖x‖ • ((‖x‖⁻¹ : ℝ) • x)
        rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
      have hu_eq : (⟪u, σ u⟫_ℂ).re = (⟪u, ρ u⟫_ℂ).re :=
        (hσ_unit u hu).symm.trans (hρ_unit u hu)
      conv_lhs => rw [hx_eq]
      conv_rhs => rw [hx_eq]
      rw [map_smul σ (‖x‖ : ℂ) u, map_smul ρ (‖x‖ : ℂ) u,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, hu_eq]
  have hsym_diff : ∀ x y : H, ⟪(σ - ρ) x, y⟫_ℂ = ⟪x, (σ - ρ) y⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric _).mp
      ((op_isSelfAdjoint_of_nonneg hσ_nn).sub (op_isSelfAdjoint_of_nonneg hρ_nonneg))
  have hself_zero : ∀ x : H, ⟪(σ - ρ) x, x⟫_ℂ = 0 := by
    intro x
    apply Complex.ext
    · rw [hsym_diff x x, _root_.sub_apply, inner_sub_right, Complex.sub_re,
        hall_re x, sub_self, Complex.zero_re]
    · have hconj : starRingEnd ℂ ⟪(σ - ρ) x, x⟫_ℂ = ⟪(σ - ρ) x, x⟫_ℂ := by
        rw [inner_conj_symm, (hsym_diff x x).symm]
      have him := congrArg Complex.im hconj
      rw [Complex.conj_im] at him
      rw [Complex.zero_im]
      linarith
  have hzero : σ - ρ = 0 := by
    ext x
    apply ext_inner_right ℂ
    intro y
    change ⟪(σ - ρ) x, y⟫_ℂ = ⟪(0 : H), y⟫_ℂ
    rw [inner_zero_left]
    have hpol := inner_map_polarization (σ - ρ).toLinearMap y x
    change ⟪(σ - ρ).toLinearMap x, y⟫_ℂ = 0
    rw [hpol]
    simp only [ContinuousLinearMap.coe_coe, hself_zero, sub_self, mul_zero, add_zero, zero_div]
  exact sub_eq_zero.mp hzero

private theorem inner_self_re_eq_norm_sq' {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp [sq]

private theorem hasSum_trace_rankOne {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (e : HilbertBasis ℕ ℂ H0) (ρ : H0 →L[ℂ] H0) (u : H0) :
    HasSum (fun n => (⟪e n, (ρ ∘L rankOneOp u u) (e n)⟫_ℂ).re) (⟪u, ρ u⟫_ℂ).re := by
  have hp := Complex.hasSum_re (e.hasSum_inner_mul_inner u (ρ u))
  refine hp.congr_fun fun n => ?_
  change (⟪e n, ρ (⟪u, e n⟫_ℂ • u)⟫_ℂ).re = (⟪u, e n⟫_ℂ * ⟪e n, ρ u⟫_ℂ).re
  rw [map_smul, inner_smul_right]

private theorem eq_of_selfAdjoint_unit_inner_re {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ₁ ρ₂ : H →L[ℂ] H} (h₁ : IsSelfAdjoint ρ₁) (h₂ : IsSelfAdjoint ρ₂)
    (hunit : ∀ u : H, ‖u‖ = 1 → (⟪u, ρ₁ u⟫_ℂ).re = (⟪u, ρ₂ u⟫_ℂ).re) :
    ρ₁ = ρ₂ := by
  have hall_re : ∀ x : H, (⟪x, ρ₁ x⟫_ℂ).re = (⟪x, ρ₂ x⟫_ℂ).re := by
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
      rw [map_smul ρ₁ ((‖x‖ : ℝ) : ℂ) u, map_smul ρ₂ ((‖x‖ : ℝ) : ℂ) u,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, hu_eq]
  have hsym_diff : ∀ u v : H, ⟪(ρ₁ - ρ₂) u, v⟫_ℂ = ⟪u, (ρ₁ - ρ₂) v⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric _).mp (h₁.sub h₂)
  have hself_zero : ∀ x : H, ⟪(ρ₁ - ρ₂) x, x⟫_ℂ = 0 := by
    intro x
    apply Complex.ext
    · rw [hsym_diff x x, _root_.sub_apply, inner_sub_right, Complex.sub_re,
        hall_re x, sub_self, Complex.zero_re]
    · have hconj : starRingEnd ℂ ⟪(ρ₁ - ρ₂) x, x⟫_ℂ = ⟪(ρ₁ - ρ₂) x, x⟫_ℂ := by
        rw [inner_conj_symm, (hsym_diff x x).symm]
      have him := congrArg Complex.im hconj
      rw [Complex.conj_im] at him
      rw [Complex.zero_im]
      linarith
  have hzero : ρ₁ - ρ₂ = 0 := by
    ext x
    apply ext_inner_right ℂ
    intro y
    change ⟪(ρ₁ - ρ₂) x, y⟫_ℂ = ⟪(0 : H), y⟫_ℂ
    rw [inner_zero_left]
    have hpol := inner_map_polarization (ρ₁ - ρ₂).toLinearMap y x
    change ⟪(ρ₁ - ρ₂).toLinearMap x, y⟫_ℂ = 0
    rw [hpol]
    simp only [ContinuousLinearMap.coe_coe, hself_zero, sub_self, mul_zero, add_zero, zero_div]
  exact sub_eq_zero.mp hzero

theorem gleason_density_unique {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    {ρ₁ ρ₂ : H0 →L[ℂ] H0} (h₁ : IsSelfAdjoint ρ₁) (h₂ : IsSelfAdjoint ρ₂)
    (hrep₁ : ∀ P : OpProjector H0,
      HasSum (fun n => (⟪e n, (ρ₁ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P))
    (hrep₂ : ∀ P : OpProjector H0,
      HasSum (fun n => (⟪e n, (ρ₂ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P)) :
    ρ₁ = ρ₂ := by
  refine eq_of_selfAdjoint_unit_inner_re h₁ h₂ fun u hu => ?_
  have hs₁ := hasSum_trace_rankOne e ρ₁ u
  have hs₂ := hasSum_trace_rankOne e ρ₂ u
  have hμ₁ := hrep₁ (OpProjector.rankOne hu)
  have hμ₂ := hrep₂ (OpProjector.rankOne hu)
  exact (hs₁.unique hμ₁).trans (hs₂.unique hμ₂).symm

private theorem separableSpace_of_hilbertBasis_nat {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (e : HilbertBasis ℕ ℂ H0) : SeparableSpace H0 := by
  have : SeparableSpace Ell2C :=
    PhysProof.lp.separableSpace_of_countable (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num)
  exact e.repr.symm.surjective.denseRange.separableSpace e.repr.symm.continuous

private theorem countable_of_orthonormal_separable {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [SeparableSpace H0]
    {ι : Type} {v : ι → H0} (hv : Orthonormal ℂ v) : Countable ι := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H0
  have hpick : ∀ i : ι, ∃ d : D, dist (d : H0) (v i) < 1 / 2 := by
    intro i
    have hne : (Metric.ball (v i) (1 / 2) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2)) Metric.isOpen_ball
        ⟨v i, Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨x, hx_ball, hx_D⟩ := hne
    exact ⟨⟨x, hx_D⟩, Metric.mem_ball.mp hx_ball⟩
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdist_lt : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j)
          ≤ dist (v i) (f i : H0) + dist (f i : H0) (v j) := dist_triangle _ _ _
        _ = dist (f i : H0) (v i) + dist (f j : H0) (v j) := by rw [dist_comm (v i), hij]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
        _ = 1 := by norm_num
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      have h1 : ⟪v i - v j, v i - v j⟫_ℂ = 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          hv.2 hne, hv.2 (Ne.symm hne), inner_self_eq_norm_sq_to_K,
          inner_self_eq_norm_sq_to_K, hv.1 i, hv.1 j]
        norm_num
      have hre := congrArg Complex.re h1
      rw [inner_self_re_eq_norm_sq'] at hre
      simpa using hre
    rw [dist_eq_norm] at hdist_lt
    nlinarith [norm_nonneg (v i - v j)]
  have : Countable D := hD_cnt.to_subtype
  exact hinj.countable

private theorem exists_hilbertBasis_nat_of_separable_infinite {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    [SeparableSpace H0] (hinf : ¬ Module.Finite ℂ H0) :
    Nonempty (HilbertBasis ℕ ℂ H0) := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ H0
  have : Countable ι := countable_of_orthonormal_separable b.orthonormal
  have : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Fintype ι := Fintype.ofFinite ι
    let L : H0 →ₗ[ℂ] (ι → ℂ) :=
      { toFun := fun x i => b.repr x i
        map_add' := fun x y => by funext i; simp
        map_smul' := fun c x => by funext i; simp }
    have hLinj : Function.Injective L := by
      intro x y hxy
      apply b.repr.injective
      apply lp.ext
      funext i
      exact congrFun hxy i
    exact hinf (Module.Finite.of_injective L hLinj)
  have hle : Cardinal.mk ι ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hge : Cardinal.aleph0 ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk ι
  have hcard : Cardinal.mk ι = Cardinal.mk ℕ :=
    (le_antisymm hle hge).trans Cardinal.mk_nat.symm
  obtain ⟨eqv⟩ := Cardinal.eq.mp hcard
  exact ⟨b.reindex eqv⟩

private theorem projMeasure_eq_of_rankOne_eq {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    [SeparableSpace H0] {μ₁ μ₂ : OpProjectionMeasure H0}
    (hσ₁ : IsCountablyAdditiveProj μ₁) (hσ₂ : IsCountablyAdditiveProj μ₂)
    (hrank : ∀ (u : H0) (hu : ‖u‖ = 1),
      μ₁.toFun (OpProjector.rankOne hu) = μ₂.toFun (OpProjector.rankOne hu)) :
    μ₁ = μ₂ := by
  classical
  apply OpProjectionMeasure.ext
  intro P
  let K : Submodule ℂ H0 := LinearMap.range P.val.toLinearMap
  have hK_mem : ∀ x : H0, x ∈ K ↔ P.val x = x := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      change (P.val * P.val) y = P.val y
      rw [P.idemp]
    · intro hx
      exact ⟨x, hx⟩
  have hK_closed : IsClosed (K : Set H0) := by
    have heq : (K : Set H0) = { x : H0 | P.val x = x } := Set.ext hK_mem
    rw [heq]
    exact isClosed_eq P.val.continuous continuous_id
  have : CompleteSpace K := hK_closed.completeSpace_coe
  obtain ⟨ι, ⟨v⟩⟩ := exists_hilbertBasis ℂ K
  have hv_orth : Orthonormal ℂ (fun i : ι => (v i : H0)) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪v i, v j⟫_ℂ = if i = j then 1 else 0
    exact orthonormal_iff_ite.mp v.orthonormal i j
  have : Countable ι := countable_of_orthonormal_separable hv_orth
  obtain ⟨g, hg⟩ := exists_injective_nat ι
  let Q : ℕ → OpProjector H0 := fun n =>
    if h : ∃ i : ι, g i = n then
      OpProjector.rankOne (hv_orth.1 h.choose)
    else
      OpProjector.zero
  have hQ_orth : ∀ m n : ℕ, m ≠ n → (Q m).val * (Q n).val = 0 := by
    intro m n hmn
    dsimp [Q]
    split_ifs with hm hn
    · have hij : hm.choose ≠ hn.choose := by
        intro heq
        apply hmn
        rw [← hm.choose_spec, ← hn.choose_spec, heq]
      exact OpProjector.rankOne_mul_eq_zero (hv_orth.1 hm.choose) (hv_orth.1 hn.choose)
        (hv_orth.2 hij)
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  have hQ_sum : ∀ x : H0, HasSum (fun n => (Q n).val x) (P.val x) := by
    intro x
    let y : K := ⟨P.val x, ⟨x, rfl⟩⟩
    have hPsym : ∀ a b : H0, ⟪P.val a, b⟫_ℂ = ⟪a, P.val b⟫_ℂ :=
      (op_selfAdjoint_iff_isSymmetric P.val).mp P.selfAdjoint
    have hι : HasSum (fun i : ι => rankOneOp (v i : H0) (v i : H0) x) (P.val x) := by
      have hrepr := (v.hasSum_repr y).mapL K.subtypeL
      refine hrepr.congr_fun fun i => ?_
      change ⟪(v i : H0), x⟫_ℂ • (v i : H0) = v.repr y i • (v i : H0)
      congr 1
      rw [v.repr_apply_apply]
      change ⟪(v i : H0), x⟫_ℂ = ⟪(v i : H0), P.val x⟫_ℂ
      rw [← hPsym (v i : H0) x, (hK_mem (v i : H0)).mp (v i).property]
    refine (Function.Injective.hasSum_iff (f := fun n => (Q n).val x) (g := g) hg ?_).mp ?_
    · intro n hn
      dsimp only [Q]
      split_ifs with h
      · exact absurd h hn
      · rfl
    · refine hι.congr_fun fun i => ?_
      change (Q (g i)).val x = rankOneOp (v i : H0) (v i : H0) x
      dsimp only [Q]
      split_ifs with h
      · have hch : h.choose = i := hg h.choose_spec
        rw [hch]
        rfl
      · exact absurd ⟨i, rfl⟩ h
  have h1 := hσ₁ Q P hQ_orth hQ_sum
  have h2 := hσ₂ Q P hQ_orth hQ_sum
  have hterm : (fun n => μ₁.toFun (Q n)) = (fun n => μ₂.toFun (Q n)) := by
    funext n
    dsimp [Q]
    split_ifs with h
    · exact hrank _ (hv_orth.1 h.choose)
    · rw [opProjectionMeasure_map_zero μ₁, opProjectionMeasure_map_zero μ₂]
  rw [hterm] at h1
  exact h1.unique h2

private theorem hasSum_norm_sq_hilbertBasis' {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  rw [inner_self_re_eq_norm_sq' x] at h
  refine h.congr_fun fun i => ?_
  rw [← inner_conj_symm (b i) x, RCLike.norm_conj, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem hasSum_sqrt_norm_sq_basis_independent' {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι κ : Type*} (b₁ : HilbertBasis ι ℂ H) (b₂ : HilbertBasis κ ℂ H)
    {S : H →L[ℂ] H} (hS : S.IsSymmetric) {c : ℝ}
    (hc : HasSum (fun i => ‖S (b₁ i)‖ ^ 2) c) :
    HasSum (fun k => ‖S (b₂ k)‖ ^ 2) c := by
  have hS' : ∀ x y : H, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := hS
  have hnn : 0 ≤ c := ge_of_tendsto hc (Eventually.of_forall fun s =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hENN : ∑' k : κ, ENNReal.ofReal (‖S (b₂ k)‖ ^ 2) = ENNReal.ofReal c := by
    have hrow : ∀ k : κ, ENNReal.ofReal (‖S (b₂ k)‖ ^ 2) =
        ∑' i : ι, ENNReal.ofReal (‖⟪b₁ i, S (b₂ k)⟫_ℂ‖ ^ 2) := fun k => by
      have hp := hasSum_norm_sq_hilbertBasis' b₁ (S (b₂ k))
      rw [← hp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable]
    have hcol : ∀ i : ι, ∑' k : κ, ENNReal.ofReal (‖⟪b₁ i, S (b₂ k)⟫_ℂ‖ ^ 2) =
        ENNReal.ofReal (‖S (b₁ i)‖ ^ 2) := fun i => by
      have hp := hasSum_norm_sq_hilbertBasis' b₂ (S (b₁ i))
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

private theorem normalEffectMeasure_of_densityOp {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (e : HilbertBasis ℕ ℂ H0) {ρ : H0 →L[ℂ] H0}
    (hρ_nn : 0 ≤ ρ) (hρ_tr : HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1) :
    ∃ (ν : OpEffectMeasure H0) (κ : Type) (u : HilbertBasis κ ℂ H0) (lam : κ → ℝ),
      IsCountablyAdditive ν ∧
      buschDensityOp ν = ρ ∧
      PhysProof.Analysis.IsTraceClass ρ ∧
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      (∀ k, ρ (u k) = (lam k : ℂ) • u k) ∧
      (∀ E : OpEffect H0, HasSum (fun k => lam k * (⟪u k, E.val (u k)⟫_ℂ).re) (ν.toFun E)) ∧
      (∀ (κ' : Type) (b : HilbertBasis κ' ℂ H0),
        HasSum (fun k => ⟪b k, ρ (b k)⟫_ℂ) (1 : ℂ) ∧
        ∀ E : OpEffect H0,
          HasSum (fun k => ⟪b k, (ρ ∘L E.val) (b k)⟫_ℂ) (ν.toFun E : ℂ)) := by
  let S : H0 →L[ℂ] H0 := CFC.sqrt ρ
  have hS_nn : 0 ≤ S := CFC.sqrt_nonneg ρ
  have hS_sym : S.IsSymmetric := ((op_nonneg_iff S).mp hS_nn).isSymmetric
  have hS_sym' : ∀ x y : H0, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := hS_sym
  have hS_mul : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ_nn
  have hS_norm_sq : ∀ x : H0, ‖S x‖ ^ 2 = (⟪x, ρ x⟫_ℂ).re := by
    intro x
    rw [← inner_self_re_eq_norm_sq' (S x), hS_sym' x (S x)]
    change (⟪x, (S * S) x⟫_ℂ).re = (⟪x, ρ x⟫_ℂ).re
    rw [hS_mul]
  have heS : HasSum (fun n => ‖S (e n)‖ ^ 2) 1 :=
    hρ_tr.congr_fun fun n => hS_norm_sq (e n)
  have hS_hs : PhysProof.Analysis.IsHilbertSchmidt S := ⟨ℕ, e, heS.summable⟩
  have hρ_tc : PhysProof.Analysis.IsTraceClass ρ := by
    refine ⟨S, S, hS_hs, hS_hs, fun x => ?_⟩
    change ρ x = (S * S) x
    rw [hS_mul]
  have hρ_comp : IsCompactOperator ρ := by
    have hc : IsCompactOperator S := PhysProof.Analysis.hilbertSchmidt_isCompact S hS_hs
    have hcomp : IsCompactOperator (S ∘L S) := hc.comp_clm S
    have hfun : (⇑ρ : H0 → H0) = ⇑(S ∘L S) := congrArg DFunLike.coe hS_mul.symm
    rw [hfun]
    exact hcomp
  have hρ_sym : ∀ x y : H0, ⟪ρ x, y⟫_ℂ = ⟪x, ρ y⟫_ℂ := ((op_nonneg_iff ρ).mp hρ_nn).1
  obtain ⟨κ, ⟨decomp⟩⟩ := PhysProof.Analysis.compactSelfAdjoint_spectralDecomp ρ hρ_comp hρ_sym
  let u := decomp.eigenvectors
  let lam := decomp.eigenvalues
  have hu_self : ∀ k : κ, ⟪u k, u k⟫_ℂ = 1 := fun k => by
    rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 k]; norm_num
  have hlam_eq : ∀ k : κ, lam k = ‖S (u k)‖ ^ 2 := fun k => by
    rw [hS_norm_sq (u k), decomp.eigenvalue_eq k, inner_smul_right, hu_self k, mul_one,
      Complex.ofReal_re]
  have hlam_nn : ∀ k : κ, 0 ≤ lam k := fun k => by
    rw [hlam_eq k]; exact sq_nonneg _
  have hlam_sum : HasSum lam 1 :=
    (hasSum_sqrt_norm_sq_basis_independent' e u hS_sym heS).congr_fun fun k => hlam_eq k
  have hsumm : ∀ E : OpEffect H0,
      Summable (fun k : κ => lam k * (⟪u k, E.val (u k)⟫_ℂ).re) := by
    intro E
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hlam_sum.summable
    · have hEsym : ∀ x y : H0, ⟪E.val x, y⟫_ℂ = ⟪x, E.val y⟫_ℂ :=
        ((op_nonneg_iff E.val).mp E.property.1).1
      rw [← hEsym (u k) (u k)]
      exact mul_nonneg (hlam_nn k) (op_nonneg_inner_re E.property.1 (u k))
    · have hle : (⟪u k, E.val (u k)⟫_ℂ).re ≤ 1 := by
        have hsub := op_nonneg_inner_re (sub_nonneg.mpr E.property.2) (u k)
        change 0 ≤ (⟪u k - E.val (u k), u k⟫_ℂ).re at hsub
        simp only [inner_sub_left, Complex.sub_re] at hsub
        rw [inner_self_re_eq_norm_sq' (u k), u.orthonormal.1 k, one_pow] at hsub
        have hEsym : ∀ x y : H0, ⟪E.val x, y⟫_ℂ = ⟪x, E.val y⟫_ℂ :=
          ((op_nonneg_iff E.val).mp E.property.1).1
        rw [← hEsym (u k) (u k)]
        linarith
      exact mul_le_of_le_one_right (hlam_nn k) hle
  let ν : OpEffectMeasure H0 :=
    { toFun := fun E => ∑' k : κ, lam k * (⟪u k, E.val (u k)⟫_ℂ).re
      nonneg := fun E => tsum_nonneg fun k => by
        have hEsym : ∀ x y : H0, ⟪E.val x, y⟫_ℂ = ⟪x, E.val y⟫_ℂ :=
          ((op_nonneg_iff E.val).mp E.property.1).1
        rw [← hEsym (u k) (u k)]
        exact mul_nonneg (hlam_nn k) (op_nonneg_inner_re E.property.1 (u k))
      map_one := by
        have hterm : (fun k : κ => lam k * (⟪u k, (OpEffect.one (H := H0)).val (u k)⟫_ℂ).re) =
            lam := by
          funext k
          change lam k * (⟪u k, u k⟫_ℂ).re = lam k
          rw [hu_self k, Complex.one_re, mul_one]
        rw [hterm]
        exact hlam_sum.tsum_eq
      map_add := fun E₁ E₂ h => by
        have hterm : (fun k : κ => lam k * (⟪u k, (OpEffect.add E₁ E₂ h).val (u k)⟫_ℂ).re) =
            (fun k : κ => lam k * (⟪u k, E₁.val (u k)⟫_ℂ).re +
              lam k * (⟪u k, E₂.val (u k)⟫_ℂ).re) := by
          funext k
          change lam k * (⟪u k, E₁.val (u k) + E₂.val (u k)⟫_ℂ).re = _
          rw [inner_add_right, Complex.add_re, mul_add]
        rw [hterm]
        exact (hsumm E₁).tsum_add (hsumm E₂) }
  have hν_spec : ∀ E : OpEffect H0,
      HasSum (fun k : κ => lam k * (⟪u k, E.val (u k)⟫_ℂ).re) (ν.toFun E) :=
    fun E => (hsumm E).hasSum
  have hν_σ : IsCountablyAdditive ν :=
    busch_isCountablyAdditive_of_spectral ν u lam hlam_nn hν_spec
  have hρ_rep_u : ∀ E : OpEffect H0,
      HasSum (fun k => (⟪u k, (ρ ∘L E.val) (u k)⟫_ℂ).re) (ν.toFun E) := by
    intro E
    refine (hν_spec E).congr_fun fun k => ?_
    change (⟪u k, ρ (E.val (u k))⟫_ℂ).re = lam k * (⟪u k, E.val (u k)⟫_ℂ).re
    rw [← hρ_sym (u k) (E.val (u k)), decomp.eigenvalue_eq k, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hρ_eq_busch : buschDensityOp ν = ρ :=
    (buschDensityOp_unique ν u (op_isSelfAdjoint_of_nonneg hρ_nn) hρ_rep_u).symm
  have hν_norm : HasSum (fun n => ν.toFun (rankOneProj (e.orthonormal.1 n))) 1 :=
    basis_rankOneProj_hasSum_one_of_countablyAdditive ν e hν_σ
  refine ⟨ν, κ, u, lam, hν_σ, hρ_eq_busch, hρ_tc, hlam_nn, hlam_sum, decomp.eigenvalue_eq,
    hν_spec, fun κ' b => ⟨?_, fun E => ?_⟩⟩
  · have h1 := buschDensityOp_hasSum_trace_any_basis ν e b hν_norm 1
    rw [hρ_eq_busch, buschState_one] at h1
    exact h1
  · have hE := buschDensityOp_hasSum_trace_any_basis ν e b hν_norm E.val
    rw [hρ_eq_busch, buschState_effect] at hE
    exact hE

private theorem gleason_normal_bridge {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    (hσ : IsCountablyAdditiveProj μ) :
    ∃ (ρ : H0 →L[ℂ] H0) (ν : OpEffectMeasure H0) (κ : Type) (u : HilbertBasis κ ℂ H0)
      (lam : κ → ℝ),
      0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
      IsCountablyAdditive ν ∧
      buschDensityOp ν = ρ ∧
      (∀ P : OpProjector H0, ν.toFun P.toOpEffect = μ.toFun P) ∧
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      (∀ k, ρ (u k) = (lam k : ℂ) • u k) ∧
      (∀ P : OpProjector H0,
        HasSum (fun k => lam k * (⟪u k, P.val (u k)⟫_ℂ).re) (μ.toFun P)) ∧
      (∀ (κ' : Type) (b : HilbertBasis κ' ℂ H0),
        HasSum (fun k => ⟪b k, ρ (b k)⟫_ℂ) (1 : ℂ) ∧
        ∀ P : OpProjector H0,
          HasSum (fun k => ⟪b k, (ρ ∘L P.val) (b k)⟫_ℂ) (μ.toFun P : ℂ)) := by
  have : SeparableSpace H0 := separableSpace_of_hilbertBasis_nat e
  obtain ⟨ρ, ⟨hρ_nn, _, hρ_rank1⟩, _⟩ :=
    gleason_finite_rank_operator (fun i : Fin 3 => e i.val)
      (e.orthonormal.comp Fin.val Fin.val_injective) μ
  have he_orth : ∀ m n : ℕ, m ≠ n →
      (OpProjector.rankOne (e.orthonormal.1 m)).val *
        (OpProjector.rankOne (e.orthonormal.1 n)).val = 0 :=
    fun m n hmn => OpProjector.rankOne_mul_eq_zero (e.orthonormal.1 m) (e.orthonormal.1 n)
      (e.orthonormal.2 hmn)
  have he_sum : ∀ x : H0,
      HasSum (fun n => (OpProjector.rankOne (e.orthonormal.1 n)).val x)
        (OpProjector.one.val x) := by
    intro x
    have hx := e.hasSum_repr x
    refine hx.congr_fun fun n => ?_
    change ⟪e n, x⟫_ℂ • e n = e.repr x n • e n
    rw [e.repr_apply_apply]
  have hμ_basis : HasSum (fun n => μ.toFun (OpProjector.rankOne (e.orthonormal.1 n))) 1 := by
    have h := hσ (fun n => OpProjector.rankOne (e.orthonormal.1 n)) OpProjector.one he_orth he_sum
    rwa [μ.map_one] at h
  have hρ_tr : HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1 :=
    hμ_basis.congr_fun fun n => (hρ_rank1 (e n) (e.orthonormal.1 n)).symm
  obtain ⟨ν, κ, u, lam, hν_σ, hρ_eq, hρ_tc, hlam_nn, hlam_sum, heig, hν_spec, hany⟩ :=
    normalEffectMeasure_of_densityOp e hρ_nn hρ_tr
  have hν_eq_μ : ν.toOpProjectionMeasure = μ := by
    refine projMeasure_eq_of_rankOne_eq (isCountablyAdditiveProj_of_effect ν hν_σ) hσ fun w hw => ?_
    change ν.toFun (OpProjector.rankOne hw).toOpEffect = μ.toFun (OpProjector.rankOne hw)
    rw [OpProjector.rankOne_toOpEffect, hρ_rank1 w hw, ← hρ_eq, buschDensityOp_inner_right]
    exact (congrArg Complex.re (buschState_effect ν (rankOneProj hw))).symm
  have hν_proj : ∀ P : OpProjector H0, ν.toFun P.toOpEffect = μ.toFun P :=
    fun P => congrFun (congrArg OpProjectionMeasure.toFun hν_eq_μ) P
  refine ⟨ρ, ν, κ, u, lam, hρ_nn, hρ_tc, hν_σ, hρ_eq, hν_proj, hlam_nn, hlam_sum, heig,
    fun P => by rw [← hν_proj P]; exact hν_spec P.toOpEffect,
    fun κ' b => ⟨(hany κ' b).1, fun P => by rw [← hν_proj P]; exact (hany κ' b).2 P.toOpEffect⟩⟩

theorem infinite_gleason_born_rule {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    (hσ : IsCountablyAdditiveProj μ) :
    ∃! ρ : H0 →L[ℂ] H0,
      0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
      HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1 ∧
      ∀ P : OpProjector H0,
        HasSum (fun n => (⟪e n, (ρ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P) := by
  obtain ⟨ρ, -, -, -, -, hρ_nn, hρ_tc, -, -, -, -, -, -, -, hany⟩ :=
    gleason_normal_bridge μ e hσ
  have htr : HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1 := by
    simpa using Complex.hasSum_re (hany ℕ e).1
  have hrep : ∀ P : OpProjector H0,
      HasSum (fun n => (⟪e n, (ρ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P) :=
    fun P => by simpa using Complex.hasSum_re ((hany ℕ e).2 P)
  refine ⟨ρ, ⟨hρ_nn, hρ_tc, htr, hrep⟩, fun σ hσ_rep => ?_⟩
  exact gleason_density_unique μ e (op_isSelfAdjoint_of_nonneg hσ_rep.1)
    (op_isSelfAdjoint_of_nonneg hρ_nn) hσ_rep.2.2.2 hrep

theorem infinite_gleason_spectral_and_any_basis {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    (hσ : IsCountablyAdditiveProj μ) :
    ∃ (ρ : H0 →L[ℂ] H0) (κ : Type) (u : HilbertBasis κ ℂ H0) (lam : κ → ℝ),
      0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
      (∀ (κ' : Type) (b : HilbertBasis κ' ℂ H0),
        HasSum (fun k => ⟪b k, ρ (b k)⟫_ℂ) (1 : ℂ) ∧
        ∀ P : OpProjector H0,
          HasSum (fun k => ⟪b k, (ρ ∘L P.val) (b k)⟫_ℂ) (μ.toFun P : ℂ)) ∧
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      (∀ k, ρ (u k) = (lam k : ℂ) • u k) ∧
      (∀ P : OpProjector H0,
        HasSum (fun k => lam k * (⟪u k, P.val (u k)⟫_ℂ).re) (μ.toFun P)) := by
  obtain ⟨ρ, -, κ, u, lam, hρ_nn, hρ_tc, -, -, -, hlam_nn, hlam_sum, heig, hspec, hany⟩ :=
    gleason_normal_bridge μ e hσ
  exact ⟨ρ, κ, u, lam, hρ_nn, hρ_tc, hany, hlam_nn, hlam_sum, heig, hspec⟩

theorem gleason_sigma_additive_iff_traceClass_density {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0) :
    IsCountablyAdditiveProj μ ↔
      ∃ ρ : H0 →L[ℂ] H0,
        0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
        HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1 ∧
        ∀ P : OpProjector H0,
          HasSum (fun n => (⟪e n, (ρ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P) := by
  constructor
  · intro hσ
    obtain ⟨ρ, hρ, -⟩ := infinite_gleason_born_rule μ e hσ
    exact ⟨ρ, hρ⟩
  · rintro ⟨ρ, hρ_nn, -, hρ_tr, hρ_rep⟩
    obtain ⟨ν, -, -, -, hν_σ, -, -, -, -, -, -, hany⟩ :=
      normalEffectMeasure_of_densityOp e hρ_nn hρ_tr
    have hμ_eq : μ = ν.toOpProjectionMeasure := by
      apply OpProjectionMeasure.ext
      intro P
      have h1 := Complex.hasSum_re ((hany ℕ e).2 P.toOpEffect)
      rw [Complex.ofReal_re] at h1
      exact (hρ_rep P).unique h1
    rw [hμ_eq]
    exact isCountablyAdditiveProj_of_effect ν hν_σ

theorem separable_infinite_gleason_born_rule {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    [SeparableSpace H0] (hinf : ¬ Module.Finite ℂ H0)
    (μ : OpProjectionMeasure H0) (hσ : IsCountablyAdditiveProj μ) :
    ∃! ρ : H0 →L[ℂ] H0,
      0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
      (∀ (κ : Type) (b : HilbertBasis κ ℂ H0),
        HasSum (fun k => ⟪b k, ρ (b k)⟫_ℂ) (1 : ℂ) ∧
        ∀ P : OpProjector H0,
          HasSum (fun k => ⟪b k, (ρ ∘L P.val) (b k)⟫_ℂ) (μ.toFun P : ℂ)) := by
  obtain ⟨e⟩ := exists_hilbertBasis_nat_of_separable_infinite (H0 := H0) hinf
  obtain ⟨ρ, -, -, -, hρ_nn, hρ_tc, hany, -, -, -, -⟩ :=
    infinite_gleason_spectral_and_any_basis μ e hσ
  refine ⟨ρ, ⟨hρ_nn, hρ_tc, hany⟩, fun σ hσ_rep => ?_⟩
  exact gleason_density_unique μ e (op_isSelfAdjoint_of_nonneg hσ_rep.1)
    (op_isSelfAdjoint_of_nonneg hρ_nn)
    (fun P => by simpa using Complex.hasSum_re ((hσ_rep.2.2 ℕ e).2 P))
    (fun P => by simpa using Complex.hasSum_re ((hany ℕ e).2 P))

theorem gleason_extends_to_unique_busch_measure {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    (hσ : IsCountablyAdditiveProj μ) :
    ∃! ν : OpEffectMeasure H0,
      IsCountablyAdditive ν ∧
      ∀ P : OpProjector H0, ν.toFun P.toOpEffect = μ.toFun P := by
  obtain ⟨ρ, ν, -, -, -, hρ_nn, -, hν_σ, hρ_eq, hν_proj, -, -, -, -, hany⟩ :=
    gleason_normal_bridge μ e hσ
  refine ⟨ν, ⟨hν_σ, hν_proj⟩, fun ν' hν' => ?_⟩
  have hnorm' := basis_rankOneProj_hasSum_one_of_countablyAdditive ν' e hν'.1
  have hnorm := basis_rankOneProj_hasSum_one_of_countablyAdditive ν e hν_σ
  have hrep' : ∀ P : OpProjector H0,
      HasSum (fun n => (⟪e n, (buschDensityOp ν' ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P) := by
    intro P
    rw [← hν'.2 P]
    exact buschDensityOp_effect_trace_any_basis ν' e e hnorm' P.toOpEffect
  have hrep : ∀ P : OpProjector H0,
      HasSum (fun n => (⟪e n, (ρ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P) :=
    fun P => by simpa using Complex.hasSum_re ((hany ℕ e).2 P)
  have hdens_eq : buschDensityOp ν' = buschDensityOp ν := by
    rw [hρ_eq]
    exact gleason_density_unique μ e (buschDensityOp_isSelfAdjoint ν')
      (op_isSelfAdjoint_of_nonneg hρ_nn) hrep' hrep
  apply OpEffectMeasure.ext
  intro E
  have h1 := buschDensityOp_effect_trace_any_basis ν' e e hnorm' E
  have h2 := buschDensityOp_effect_trace_any_basis ν e e hnorm E
  rw [hdens_eq] at h1
  exact h1.unique h2

end MainTheorems

section WitnessAndContrasts

def geometricProjMeasure : OpProjectionMeasure Ell2C :=
  geometricEffectMeasure.toOpProjectionMeasure

private theorem ell2Even_memLp (x : Ell2C) :
    Memℓp (fun n : ℕ => if n % 2 = 0 then x n else 0) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hx := (memℓp_gen_iff h2).mp (lp.memℓp x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hx
  split_ifs
  · exact le_rfl
  · simp

private def ell2EvenOp : Ell2C →L[ℂ] Ell2C :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => if n % 2 = 0 then x n else 0, ell2Even_memLp x⟩
      map_add' := fun x y => by
        apply lp.ext
        funext n
        change (if n % 2 = 0 then x n + y n else 0) =
          (if n % 2 = 0 then x n else 0) + (if n % 2 = 0 then y n else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        apply lp.ext
        funext n
        change (if n % 2 = 0 then c * x n else 0) = c * (if n % 2 = 0 then x n else 0)
        split_ifs <;> simp }
    1 (fun x => by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      let y : Ell2C := ⟨fun n => if n % 2 = 0 then x n else 0, ell2Even_memLp x⟩
      change ‖y‖ ≤ ‖x‖
      have hy_sq : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 y
      have hx_sq : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 x
      have hy_sum : Summable (fun n : ℕ => ‖y n‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_gen_iff h2).mp (lp.memℓp y)
      have hx_sum : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_gen_iff h2).mp (lp.memℓp x)
      have hle_sq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hy_sq, hx_sq]
        refine hy_sum.tsum_le_tsum (fun n => ?_) hx_sum
        change ‖(if n % 2 = 0 then x n else 0)‖ ^ 2 ≤ ‖x n‖ ^ 2
        split_ifs
        · exact le_rfl
        · simp
      nlinarith [norm_nonneg y, norm_nonneg x])

def ell2EvenProj : OpProjector Ell2C where
  val := ell2EvenOp
  selfAdjoint := by
    rw [op_selfAdjoint_iff_isSymmetric]
    intro x y
    have h1 := ell2Basis.hasSum_inner_mul_inner (ell2EvenOp x) y
    have h2 := ell2Basis.hasSum_inner_mul_inner x (ell2EvenOp y)
    have heq : (fun n => ⟪ell2EvenOp x, ell2Basis n⟫_ℂ * ⟪ell2Basis n, y⟫_ℂ) =
        (fun n => ⟪x, ell2Basis n⟫_ℂ * ⟪ell2Basis n, ell2EvenOp y⟫_ℂ) := by
      funext n
      rw [← inner_conj_symm (ell2EvenOp x) (ell2Basis n),
        ← inner_conj_symm x (ell2Basis n),
        ell2Basis_repr_apply, ell2Basis_repr_apply, ell2Basis_repr_apply,
        ell2Basis_repr_apply]
      change starRingEnd ℂ (if n % 2 = 0 then x n else 0) * y n =
        starRingEnd ℂ (x n) * (if n % 2 = 0 then y n else 0)
      split_ifs <;> simp
    rw [heq] at h1
    exact h1.unique h2
  idemp := by
    ext x n
    change (if n % 2 = 0 then (if n % 2 = 0 then x n else 0) else 0) =
      (if n % 2 = 0 then x n else 0)
    split_ifs <;> rfl

def ell2Plus01 : Ell2C :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (ell2Basis 0 + ell2Basis 1)

theorem norm_ell2Plus01 : ‖ell2Plus01‖ = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsum_sq : ‖ell2Basis 0 + ell2Basis 1‖ ^ 2 = 2 := by
    have h1 : ⟪ell2Basis 0 + ell2Basis 1, ell2Basis 0 + ell2Basis 1⟫_ℂ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        ell2Basis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1),
        ell2Basis.orthonormal.2 (by decide : (1 : ℕ) ≠ 0)]
      have h00 : ⟪ell2Basis 0, ell2Basis 0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 0]; norm_num
      have h11 : ⟪ell2Basis 1, ell2Basis 1⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 1]; norm_num
      rw [h00, h11]
      norm_num
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    simpa [sq] using hre
  have hsum_norm : ‖ell2Basis 0 + ell2Basis 1‖ = Real.sqrt 2 := by
    have hsq : ‖ell2Basis 0 + ell2Basis 1‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [hsum_sq, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg (ell2Basis 0 + ell2Basis 1), h2]
  dsimp [ell2Plus01]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2.le, hsum_norm,
    inv_mul_cancel₀ h2.ne']

theorem ell2C_separable_and_infinite :
    SeparableSpace Ell2C ∧ ¬ Module.Finite ℂ Ell2C := by
  refine ⟨PhysProof.lp.separableSpace_of_countable (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num), ?_⟩
  intro hfin
  have hcard : Cardinal.mk ℕ ≤ Module.rank ℂ Ell2C :=
    LinearIndependent.cardinal_le_rank ell2Basis.orthonormal.linearIndependent
  rw [Cardinal.mk_nat] at hcard
  exact not_lt_of_ge hcard (Module.rank_lt_aleph0 ℂ Ell2C)

theorem infinite_gleason_normal_witness :
    SeparableSpace Ell2C ∧
    ¬ Module.Finite ℂ Ell2C ∧
    Orthonormal ℂ (fun i : Fin 3 => ell2Basis i.val) ∧
    IsCountablyAdditiveProj geometricProjMeasure ∧
    0 ≤ geometricDensityOp ∧
    PhysProof.Analysis.IsTraceClass geometricDensityOp ∧
    HasSum (fun n => (⟪ell2Basis n, geometricDensityOp (ell2Basis n)⟫_ℂ).re) 1 ∧
    (∀ P : OpProjector Ell2C,
      HasSum (fun n => (⟪ell2Basis n, (geometricDensityOp ∘L P.val) (ell2Basis n)⟫_ℂ).re)
        (geometricProjMeasure.toFun P)) ∧
    (∀ n : ℕ, geometricProjMeasure.toFun (OpProjector.rankOne (ell2Basis.orthonormal.1 n)) =
      (2 : ℝ)⁻¹ ^ (n + 1)) ∧
    geometricProjMeasure.toFun (OpProjector.rankOne norm_ell2Plus01) = 3 / 8 ∧
    geometricProjMeasure.toFun ell2EvenProj = 2 / 3 := by
  obtain ⟨hsep, hinf⟩ := ell2C_separable_and_infinite
  obtain ⟨hσeff, heq, htc, hval, -⟩ := infinite_busch_normal_witness
  have horth3 : Orthonormal ℂ (fun i : Fin 3 => ell2Basis i.val) :=
    ell2Basis.orthonormal.comp Fin.val Fin.val_injective
  have hσ : IsCountablyAdditiveProj geometricProjMeasure :=
    isCountablyAdditiveProj_of_effect geometricEffectMeasure hσeff
  have hnorm :
      HasSum (fun n => geometricEffectMeasure.toFun (rankOneProj (ell2Basis.orthonormal.1 n))) 1 :=
    basis_rankOneProj_hasSum_one_of_countablyAdditive geometricEffectMeasure ell2Basis hσeff
  have hrep : ∀ P : OpProjector Ell2C,
      HasSum (fun n => (⟪ell2Basis n, (geometricDensityOp ∘L P.val) (ell2Basis n)⟫_ℂ).re)
        (geometricProjMeasure.toFun P) := by
    intro P
    rw [← heq]
    exact buschDensityOp_effect_trace_any_basis geometricEffectMeasure ell2Basis ell2Basis hnorm
      P.toOpEffect
  have htr1 : HasSum (fun n => (⟪ell2Basis n, geometricDensityOp (ell2Basis n)⟫_ℂ).re) 1 := by
    have h1 := hrep OpProjector.one
    rwa [geometricProjMeasure.map_one] at h1
  have hplus : geometricProjMeasure.toFun (OpProjector.rankOne norm_ell2Plus01) = 3 / 8 := by
    have hterm : ∀ n : ℕ,
        geomWeight n *
          (⟪ell2Basis n, (OpProjector.rankOne norm_ell2Plus01).val (ell2Basis n)⟫_ℂ).re =
          if n = 0 then (1 / 4 : ℝ) else if n = 1 then (1 / 8 : ℝ) else 0 := by
      intro n
      have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hinner : ⟪ell2Plus01, ell2Basis n⟫_ℂ =
          ((Real.sqrt 2)⁻¹ : ℂ) * (if n = 0 then 1 else if n = 1 then 1 else 0) := by
        dsimp [ell2Plus01]
        rw [inner_smul_left, inner_add_left, Complex.conj_inv, Complex.conj_ofReal]
        by_cases h0 : n = 0
        · subst h0
          have h00 : ⟪ell2Basis 0, ell2Basis 0⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 0]; norm_num
          rw [h00, ell2Basis.orthonormal.2 (by decide : (1 : ℕ) ≠ 0), add_zero]
          simp
        · by_cases h1 : n = 1
          · subst h1
            have h11 : ⟪ell2Basis 1, ell2Basis 1⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 1]; norm_num
            rw [ell2Basis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), h11, zero_add]
            simp
          · rw [ell2Basis.orthonormal.2 (Ne.symm h0), ell2Basis.orthonormal.2 (Ne.symm h1),
              add_zero]
            simp [h0, h1]
      change geomWeight n * (⟪ell2Basis n, rankOneOp ell2Plus01 ell2Plus01 (ell2Basis n)⟫_ℂ).re = _
      rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm ell2Plus01 (ell2Basis n),
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, norm_inner_symm, hinner,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2.le]
      by_cases h0 : n = 0
      · subst h0
        simp only [↓reduceIte, norm_one, mul_one, inv_pow, h2sq, geomWeight]
        norm_num
      · by_cases h1 : n = 1
        · subst h1
          simp only [h0, ↓reduceIte, norm_one, mul_one, inv_pow, h2sq, geomWeight]
          norm_num
        · simp [h0, h1]
    change ∑' n : ℕ, geomWeight n *
      (⟪ell2Basis n, (OpProjector.rankOne norm_ell2Plus01).val (ell2Basis n)⟫_ℂ).re = 3 / 8
    rw [tsum_congr hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · norm_num
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp [hb.1, hb.2]
  have heven : geometricProjMeasure.toFun ell2EvenProj = 2 / 3 := by
    have hterm : ∀ n : ℕ,
        geomWeight n * (⟪ell2Basis n, ell2EvenProj.val (ell2Basis n)⟫_ℂ).re =
          if n % 2 = 0 then geomWeight n else 0 := by
      intro n
      have hcoord : ell2EvenOp (ell2Basis n) = if n % 2 = 0 then ell2Basis n else 0 := by
        apply lp.ext
        funext k
        change (if k % 2 = 0 then (ell2Basis n) k else 0) =
          (if n % 2 = 0 then ell2Basis n else 0) k
        have hkn_eq : (ell2Basis n) k = ⟪ell2Basis k, ell2Basis n⟫_ℂ :=
          (ell2Basis_repr_apply (ell2Basis n) k).symm
        by_cases hkn : k = n
        · subst hkn
          split_ifs <;> rfl
        · rw [hkn_eq, ell2Basis.orthonormal.2 hkn]
          split_ifs
          · rw [hkn_eq, ell2Basis.orthonormal.2 hkn]
          · rfl
          · rw [hkn_eq, ell2Basis.orthonormal.2 hkn]
          · rfl
      change geomWeight n * (⟪ell2Basis n, ell2EvenOp (ell2Basis n)⟫_ℂ).re = _
      rw [hcoord]
      split_ifs
      · have hnn : ⟪ell2Basis n, ell2Basis n⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 n]; norm_num
        rw [hnn, Complex.one_re, mul_one]
      · simp
    change ∑' n : ℕ, geomWeight n * (⟪ell2Basis n, ell2EvenProj.val (ell2Basis n)⟫_ℂ).re = 2 / 3
    rw [tsum_congr hterm]
    have hsum_even : HasSum (fun k : ℕ => geomWeight (2 * k)) (2 / 3 : ℝ) := by
      have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
        (by norm_num : (4 : ℝ)⁻¹ < 1)
      have hmul := hg.mul_left ((2 : ℝ)⁻¹)
      have hval2 : (2 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹ = 2 / 3 := by norm_num
      rw [hval2] at hmul
      refine hmul.congr_fun fun k => ?_
      unfold geomWeight
      rw [pow_succ', pow_mul]
      norm_num
    have hbij : HasSum (fun n : ℕ => if n % 2 = 0 then geomWeight n else 0) (2 / 3 : ℝ) := by
      refine (Function.Injective.hasSum_iff
        (f := fun n : ℕ => if n % 2 = 0 then geomWeight n else 0)
        (g := fun k : ℕ => 2 * k)
        (fun a b hab => by dsimp at hab; omega) ?_).mp ?_
      · intro n hn
        have hne : n % 2 ≠ 0 := fun hmod => hn ⟨n / 2, by dsimp; omega⟩
        simp [hne]
      · refine hsum_even.congr_fun fun k => ?_
        have hmod : (2 * k) % 2 = 0 := by omega
        simp [hmod]
    exact hbij.tsum_eq
  refine ⟨hsep, hinf, horth3, hσ, geometricDensityOp_nonneg, htc, htr1, hrep, ?_, hplus, heven⟩
  intro n
  exact hval n

def singularProjMeasure : OpProjectionMeasure Ell2C :=
  singularEffectMeasure.toOpProjectionMeasure

theorem singular_gleason_counterexample :
    (∀ (u : Ell2C) (hu : ‖u‖ = 1),
      singularProjMeasure.toFun (OpProjector.rankOne hu) = 0) ∧
    singularProjMeasure.toFun OpProjector.one = 1 ∧
    ¬ IsCountablyAdditiveProj singularProjMeasure ∧
    (¬ ∃ ρ : Ell2C →L[ℂ] Ell2C,
      0 ≤ ρ ∧
      ∀ P : OpProjector Ell2C,
        HasSum (fun n => (⟪ell2Basis n, (ρ ∘L P.val) (ell2Basis n)⟫_ℂ).re)
          (singularProjMeasure.toFun P)) ∧
    (¬ ∃ (κ : Type) (u : HilbertBasis κ ℂ Ell2C) (lam : κ → ℝ),
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      ∀ P : OpProjector Ell2C,
        HasSum (fun k => lam k * (⟪u k, P.val (u k)⟫_ℂ).re)
          (singularProjMeasure.toFun P)) := by
  have hdens_basis : ∀ k : ℕ, buschDensityOp singularEffectMeasure (ell2Basis k) = 0 := by
    intro k
    apply ext_inner_right ℂ
    intro x
    rw [inner_zero_left, buschDensityOp_inner_left]
    let A : Ell2C →L[ℂ] Ell2C := rankOneOp (ell2Basis k) x
    let B : Ell2C →L[ℂ] Ell2C := rankOneOp (ell2Basis k) (ell2Basis k)
    have hAB : A.adjoint * B = rankOneOp x (ell2Basis k) := by
      dsimp [A, B]
      rw [rankOneOp_adjoint]
      refine ContinuousLinearMap.ext fun z => ?_
      change rankOneOp x (ell2Basis k) (rankOneOp (ell2Basis k) (ell2Basis k) z) =
        rankOneOp x (ell2Basis k) z
      rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
        ell2Basis.orthonormal.1 k]
      simp
      rfl
    have hBB : B.adjoint * B = rankOneOp (ell2Basis k) (ell2Basis k) := by
      dsimp [B]
      rw [rankOneOp_adjoint]
      exact (OpProjector.rankOne (ell2Basis.orthonormal.1 k)).idemp
    have hcs := buschState_cauchy_schwarz singularEffectMeasure A B
    rw [hAB, hBB] at hcs
    have hBk : (buschState singularEffectMeasure (rankOneOp (ell2Basis k) (ell2Basis k))).re =
        0 := by
      have h1 := congrArg Complex.re
        (buschState_effect singularEffectMeasure (rankOneProj (ell2Basis.orthonormal.1 k)))
      rw [Complex.ofReal_re, singularEffectMeasure_rankOneProj_zero k] at h1
      exact h1
    rw [hBk, mul_zero] at hcs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  have hdens_zero : ∀ u : Ell2C, buschDensityOp singularEffectMeasure u = 0 := by
    intro u
    have hsum := (ell2Basis.hasSum_repr u).mapL (buschDensityOp singularEffectMeasure)
    have h0 : (fun n : ℕ =>
        buschDensityOp singularEffectMeasure (ell2Basis.repr u n • ell2Basis n)) =
        fun _ => (0 : Ell2C) := by
      funext n
      rw [map_smul, hdens_basis n, smul_zero]
    rw [h0] at hsum
    exact hsum.unique hasSum_zero
  have hrank : ∀ (u : Ell2C) (hu : ‖u‖ = 1),
      singularProjMeasure.toFun (OpProjector.rankOne hu) = 0 := by
    intro u hu
    have h1 := congrArg Complex.re (buschState_effect singularEffectMeasure (rankOneProj hu))
    rw [Complex.ofReal_re] at h1
    change singularEffectMeasure.toFun (rankOneProj hu) = 0
    rw [← h1]
    change (buschState singularEffectMeasure (rankOneOp u u)).re = 0
    rw [← buschDensityOp_inner_right, hdens_zero u, inner_zero_right, Complex.zero_re]
  have hnot_sigma : ¬ IsCountablyAdditiveProj singularProjMeasure := by
    intro hσ
    have hsum := hσ (fun n => OpProjector.rankOne (ell2Basis.orthonormal.1 n)) OpProjector.one
      (fun m n hmn => OpProjector.rankOne_mul_eq_zero (ell2Basis.orthonormal.1 m)
        (ell2Basis.orthonormal.1 n) (ell2Basis.orthonormal.2 hmn))
      (fun x => by
        refine (ell2Basis.hasSum_repr x).congr_fun fun n => ?_
        change ⟪ell2Basis n, x⟫_ℂ • ell2Basis n = ell2Basis.repr x n • ell2Basis n
        rw [ell2Basis.repr_apply_apply])
    rw [singularProjMeasure.map_one] at hsum
    have h0 :
        (fun n => singularProjMeasure.toFun (OpProjector.rankOne (ell2Basis.orthonormal.1 n))) =
        fun _ => (0 : ℝ) := funext fun n => hrank (ell2Basis n) (ell2Basis.orthonormal.1 n)
    rw [h0] at hsum
    have hbad : (0 : ℝ) = 1 := hasSum_zero.unique hsum
    norm_num at hbad
  have hno_dens : ¬ ∃ ρ : Ell2C →L[ℂ] Ell2C,
      0 ≤ ρ ∧
      ∀ P : OpProjector Ell2C,
        HasSum (fun n => (⟪ell2Basis n, (ρ ∘L P.val) (ell2Basis n)⟫_ℂ).re)
          (singularProjMeasure.toFun P) := by
    rintro ⟨ρ, -, hρ_rep⟩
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
      have hμ := hρ_rep (OpProjector.rankOne (ell2Basis.orthonormal.1 n))
      rw [hrank (ell2Basis n) (ell2Basis.orthonormal.1 n)] at hμ
      exact hparseval.unique hμ
    have h1 := hρ_rep OpProjector.one
    rw [singularProjMeasure.map_one] at h1
    have hsum0 : (fun n => (⟪ell2Basis n, (ρ ∘L (OpProjector.one (H := Ell2C)).val)
        (ell2Basis n)⟫_ℂ).re) = fun _ => (0 : ℝ) := funext hzero
    rw [hsum0] at h1
    have hbad : (0 : ℝ) = 1 := hasSum_zero.unique h1
    norm_num at hbad
  have hno_spec : ¬ ∃ (κ : Type) (u : HilbertBasis κ ℂ Ell2C) (lam : κ → ℝ),
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      ∀ P : OpProjector Ell2C,
        HasSum (fun k => lam k * (⟪u k, P.val (u k)⟫_ℂ).re)
          (singularProjMeasure.toFun P) := by
    rintro ⟨κ, u, lam, hlam_nn, hlam_sum, hrep⟩
    have hex : ∃ k : κ, 0 < lam k := by
      by_contra hall
      push Not at hall
      have hlam0 : lam = fun _ => 0 := funext fun k => le_antisymm (hall k) (hlam_nn k)
      rw [hlam0] at hlam_sum
      have hbad : (0 : ℝ) = 1 := hasSum_zero.unique hlam_sum
      norm_num at hbad
    obtain ⟨k, hk⟩ := hex
    have hcoord_zero : ∀ n : ℕ, ⟪ell2Basis n, u k⟫_ℂ = 0 := by
      intro n
      have hn := hrep (OpProjector.rankOne (ell2Basis.orthonormal.1 n))
      rw [hrank (ell2Basis n) (ell2Basis.orthonormal.1 n)] at hn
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
  exact ⟨hrank, singularProjMeasure.map_one, hnot_sigma, hno_dens, hno_spec⟩

private def opProjToMatrix2 (P : OpProjector (EuclideanSpace ℂ (Fin 2))) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
    P.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ

private theorem opProjToMatrix2_isHermitian (P : OpProjector (EuclideanSpace ℂ (Fin 2))) :
    (opProjToMatrix2 P).IsHermitian := by
  ext i j
  have hsym : ∀ x y : EuclideanSpace ℂ (Fin 2), ⟪P.val x, y⟫_ℂ = ⟪x, P.val y⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric P.val).mp P.selfAdjoint
  change starRingEnd ℂ ⟪EuclideanSpace.basisFun (Fin 2) ℂ j,
    P.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ =
    ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, P.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ
  rw [inner_conj_symm, hsym]

private theorem inner_basisFun2_mul_sum (x y : EuclideanSpace ℂ (Fin 2)) :
    ∑ k : Fin 2, ⟪x, EuclideanSpace.basisFun (Fin 2) ℂ k⟫_ℂ *
      ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simpa using (EuclideanSpace.basisFun (Fin 2) ℂ).sum_inner_mul_inner x y

private theorem opProjToMatrix2_mul (P₁ P₂ : OpProjector (EuclideanSpace ℂ (Fin 2))) :
    opProjToMatrix2 P₁ * opProjToMatrix2 P₂ =
      fun i j => ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
        (P₁.val * P₂.val) (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ := by
  have hsym₁ : ∀ x y : EuclideanSpace ℂ (Fin 2), ⟪P₁.val x, y⟫_ℂ = ⟪x, P₁.val y⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric P₁.val).mp P₁.selfAdjoint
  ext i j
  simp only [Matrix.mul_apply, opProjToMatrix2]
  have hterm : ∀ k : Fin 2,
      ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, P₁.val (EuclideanSpace.basisFun (Fin 2) ℂ k)⟫_ℂ *
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, P₂.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ =
      ⟪P₁.val (EuclideanSpace.basisFun (Fin 2) ℂ i), EuclideanSpace.basisFun (Fin 2) ℂ k⟫_ℂ *
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, P₂.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ := by
    intro k
    rw [hsym₁]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), inner_basisFun2_mul_sum, hsym₁]
  rfl

private def opProjToFin2 (P : OpProjector (EuclideanSpace ℂ (Fin 2))) : Projector (Fin 2) where
  val := ⟨opProjToMatrix2 P, opProjToMatrix2_isHermitian P⟩
  idemp := by
    apply HermitianMat.ext
    change opProjToMatrix2 P ^ 2 = opProjToMatrix2 P
    rw [sq, opProjToMatrix2_mul, P.idemp]
    rfl

def cubicOpProjMeasureDimTwo : OpProjectionMeasure (EuclideanSpace ℂ (Fin 2)) where
  toFun P := cubicProjMeasureDimTwo.toFun (opProjToFin2 P)
  nonneg P := cubicProjMeasureDimTwo.nonneg (opProjToFin2 P)
  map_one := by
    have hone : opProjToFin2 OpProjector.one = Projector.one := by
      apply Projector.ext
      apply HermitianMat.ext
      ext i j
      change ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, EuclideanSpace.basisFun (Fin 2) ℂ j⟫_ℂ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal i j,
        Matrix.one_apply]
    rw [hone]
    exact cubicProjMeasureDimTwo.map_one
  map_add P₁ P₂ h := by
    have hmul : (opProjToFin2 P₁).val.mat * (opProjToFin2 P₂).val.mat = 0 := by
      change opProjToMatrix2 P₁ * opProjToMatrix2 P₂ = 0
      rw [opProjToMatrix2_mul, h]
      ext i j
      simp
    have hadd : opProjToFin2 (OpProjector.add P₁ P₂ h) =
        Projector.add (opProjToFin2 P₁) (opProjToFin2 P₂) hmul := by
      apply Projector.ext
      apply HermitianMat.ext
      ext i j
      change ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          P₁.val (EuclideanSpace.basisFun (Fin 2) ℂ j) +
            P₂.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ =
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, P₁.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ +
          ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, P₂.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ
      exact inner_add_right _ _ _
    rw [hadd]
    exact cubicProjMeasureDimTwo.map_add (opProjToFin2 P₁) (opProjToFin2 P₂) hmul

private theorem opProjectionMeasure_finset_sum {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (μ : OpProjectionMeasure H)
    {ι : Type*} (s : Finset ι) (P : ι → OpProjector H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (P i).val * (P j).val = 0)
    (Q : OpProjector H) (hQ : Q.val = ∑ i ∈ s, (P i).val) :
    μ.toFun Q = ∑ i ∈ s, μ.toFun (P i) := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    have hQ0 : Q = OpProjector.zero := OpProjector.ext (by simpa [OpProjector.zero] using hQ)
    rw [hQ0, opProjectionMeasure_map_zero, Finset.sum_empty]
  | insert a s ha ih =>
    have hsa : IsSelfAdjoint (∑ i ∈ s, (P i).val) := by
      rw [IsSelfAdjoint, star_sum]
      refine Finset.sum_congr rfl fun i _ => (P i).selfAdjoint.star_eq
    have hidemp : (∑ i ∈ s, (P i).val) * (∑ i ∈ s, (P i).val) = ∑ i ∈ s, (P i).val := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_eq_single i]
      · exact (P i).idemp
      · intro j hj hji
        exact horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hji.symm
      · intro hi'
        exact absurd hi hi'
    let Qs : OpProjector H := ⟨∑ i ∈ s, (P i).val, hsa, hidemp⟩
    have hPaQs : (P a).val * Qs.val = 0 := by
      change (P a).val * (∑ i ∈ s, (P i).val) = 0
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      exact horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hQ_eq : Q = OpProjector.add (P a) Qs hPaQs := by
      apply OpProjector.ext
      rw [hQ, Finset.sum_insert ha]
      rfl
    rw [hQ_eq, μ.map_add (P a) Qs hPaQs, Finset.sum_insert ha]
    congr 1
    exact ih (fun i hi j hj hij =>
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij) Qs rfl

private theorem opProj_dimTwo_trace_ge_one_of_ne_zero
    (Q : OpProjector (EuclideanSpace ℂ (Fin 2))) (hQ : Q.val ≠ 0) :
    1 ≤ ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
      Q.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re := by
  have hex : ∃ x : EuclideanSpace ℂ (Fin 2), Q.val x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ (ContinuousLinearMap.ext hall)
  obtain ⟨x, hx⟩ := hex
  let y : EuclideanSpace ℂ (Fin 2) := Q.val x
  let u : EuclideanSpace ℂ (Fin 2) := (‖y‖⁻¹ : ℝ) • y
  have hu : ‖u‖ = 1 := norm_unitize (norm_pos_iff.mpr hx)
  have hQu : Q.val u = u := by
    change Q.val ((‖y‖⁻¹ : ℝ) • y) = (‖y‖⁻¹ : ℝ) • y
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    congr 1
    exact congrFun (congrArg DFunLike.coe Q.idemp) x
  let v : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![-starRingEnd ℂ (u.ofLp 1), starRingEnd ℂ (u.ofLp 0)]
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    have husq : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_two] at h
      exact h.symm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, RCLike.norm_conj]
    linarith
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have huv : ⟪u, v⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v, Pi.star_apply, Complex.star_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = Fintype.card (Fin 2) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have horth : Orthonormal ℂ ((Set.univ : Set (Fin 2)).domRestrict ![u, v]) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, _⟩ ⟨j, _⟩
    fin_cases i <;> fin_cases j
    · change ⟪u, u⟫_ℂ = 1; rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
    · change ⟪u, v⟫_ℂ = 0; exact huv
    · change ⟪v, u⟫_ℂ = 0; rw [← inner_conj_symm, huv, map_zero]
    · change ⟪v, v⟫_ℂ = 1; rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  have hb0 : b 0 = u := hb 0 trivial
  have hb1 : b 1 = v := hb 1 trivial
  have hsym : ∀ a c : EuclideanSpace ℂ (Fin 2), ⟪Q.val a, c⟫_ℂ = ⟪a, Q.val c⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric Q.val).mp Q.selfAdjoint
  have htr_eq : ∑ i : Fin 2, ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
        Q.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ =
      ∑ j : Fin 2, ⟪b j, Q.val (b j)⟫_ℂ := by
    calc ∑ i : Fin 2, ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
            Q.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ
        = ∑ i : Fin 2, ∑ j : Fin 2,
            ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, b j⟫_ℂ *
              ⟪b j, Q.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ => (b.sum_inner_mul_inner _ _).symm
      _ = ∑ j : Fin 2, ∑ i : Fin 2,
            ⟪Q.val (b j), EuclideanSpace.basisFun (Fin 2) ℂ i⟫_ℂ *
              ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, b j⟫_ℂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← hsym (b j) (EuclideanSpace.basisFun (Fin 2) ℂ i), mul_comm]
      _ = ∑ j : Fin 2, ⟪Q.val (b j), b j⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ =>
            (EuclideanSpace.basisFun (Fin 2) ℂ).sum_inner_mul_inner _ _
      _ = ∑ j : Fin 2, ⟪b j, Q.val (b j)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ => hsym (b j) (b j)
  have htr_re := congrArg Complex.re htr_eq
  rw [Complex.re_sum, Complex.re_sum] at htr_re
  rw [htr_re, Fin.sum_univ_two, hb0, hb1, hQu]
  have huu : (⟪u, u⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  have hvnn : 0 ≤ (⟪v, Q.val v⟫_ℂ).re := by
    rw [← hsym v v]
    exact op_nonneg_inner_re Q.nonneg v
  rw [huu]
  linarith

theorem gleason_opProjector_fails_dim_two :
    SeparableSpace (EuclideanSpace ℂ (Fin 2)) ∧
    IsCountablyAdditiveProj cubicOpProjMeasureDimTwo ∧
    (¬ ∃ ρ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint ρ ∧
      ∀ P : OpProjector (EuclideanSpace ℂ (Fin 2)),
        (∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          (ρ ∘L P.val) (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re) =
          cubicOpProjMeasureDimTwo.toFun P) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro P S horth hsum
    have htr_sum : HasSum
        (fun n : ℕ => ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          (P n).val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re)
        (∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          S.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re) := by
      refine hasSum_sum fun i _ => ?_
      exact Complex.hasSum_re
        ((hsum (EuclideanSpace.basisFun (Fin 2) ℂ i)).mapL
          (innerSL ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)))
    have htr_nn : ∀ n : ℕ, 0 ≤ ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
        (P n).val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re := fun n => by
      refine Finset.sum_nonneg fun i _ => ?_
      have hsym : ∀ a b, ⟪(P n).val a, b⟫_ℂ = ⟪a, (P n).val b⟫_ℂ :=
        (op_selfAdjoint_iff_isSymmetric (P n).val).mp (P n).selfAdjoint
      rw [← hsym]
      exact op_nonneg_inner_re (P n).nonneg _
    have hS_le2 : ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
        S.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re ≤ 2 := by
      have hle1 : ∀ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          S.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re ≤ 1 := fun i => by
        have hsub := op_nonneg_inner_re (sub_nonneg.mpr S.le_one)
          (EuclideanSpace.basisFun (Fin 2) ℂ i)
        change 0 ≤ (⟪EuclideanSpace.basisFun (Fin 2) ℂ i -
          S.val (EuclideanSpace.basisFun (Fin 2) ℂ i),
          EuclideanSpace.basisFun (Fin 2) ℂ i⟫_ℂ).re at hsub
        rw [inner_sub_left, Complex.sub_re] at hsub
        have hii : (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
            EuclideanSpace.basisFun (Fin 2) ℂ i⟫_ℂ).re = 1 := by
          rw [inner_self_eq_norm_sq_to_K, (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 i]
          norm_num
        have hsym : ∀ a b, ⟪S.val a, b⟫_ℂ = ⟪a, S.val b⟫_ℂ :=
          (op_selfAdjoint_iff_isSymmetric S.val).mp S.selfAdjoint
        rw [hii, hsym] at hsub
        linarith
      rw [Fin.sum_univ_two]
      linarith [hle1 0, hle1 1]
    have hfin : { n : ℕ | (P n).val ≠ 0 }.Finite := by
      by_contra hinf
      obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf 3
      have hcard_le : (t.card : ℝ) ≤
          ∑ n ∈ t, ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
            (P n).val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re := by
        calc (t.card : ℝ) = ∑ _n ∈ t, (1 : ℝ) := by simp
          _ ≤ ∑ n ∈ t, ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
                (P n).val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re :=
            Finset.sum_le_sum fun n hn => opProj_dimTwo_trace_ge_one_of_ne_zero (P n) (ht_sub hn)
      have htsum_le : ∑ n ∈ t, ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
            (P n).val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re ≤
          ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
            S.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re :=
        htr_sum.summable.sum_le_tsum t (fun n _ => htr_nn n) |>.trans_eq htr_sum.tsum_eq
      rw [ht_card] at hcard_le
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3] at hcard_le
      linarith
    let s : Finset ℕ := hfin.toFinset
    have hzero_out : ∀ n : ℕ, n ∉ s → P n = OpProjector.zero := by
      intro n hn
      apply OpProjector.ext
      by_contra hne
      exact hn (hfin.mem_toFinset.mpr hne)
    have hS_eq : S.val = ∑ n ∈ s, (P n).val := by
      refine ContinuousLinearMap.ext fun x => ?_
      have h1 : HasSum (fun n : ℕ => (P n).val x) (∑ n ∈ s, (P n).val x) :=
        hasSum_sum_of_ne_finset_zero fun n hn => by
          rw [hzero_out n hn]; rfl
      have h2 := (hsum x).unique h1
      simpa [_root_.sum_apply] using h2
    have hval_eq : cubicOpProjMeasureDimTwo.toFun S =
        ∑ n ∈ s, cubicOpProjMeasureDimTwo.toFun (P n) :=
      opProjectionMeasure_finset_sum cubicOpProjMeasureDimTwo s P
        (fun i _ j _ hij => horth i j hij) S hS_eq
    rw [hval_eq]
    exact hasSum_sum_of_ne_finset_zero fun n hn => by
      rw [hzero_out n hn, opProjectionMeasure_map_zero]
  · rintro ⟨ρ, hρ_sa, hrep⟩
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
        ρ (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ
    have hM_herm : M.IsHermitian := by
      ext i j
      have hsym : ∀ a b, ⟪ρ a, b⟫_ℂ = ⟪a, ρ b⟫_ℂ :=
        (op_selfAdjoint_iff_isSymmetric ρ).mp hρ_sa
      change starRingEnd ℂ ⟪EuclideanSpace.basisFun (Fin 2) ℂ j,
        ρ (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ =
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, ρ (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ
      rw [inner_conj_symm, hsym]
    let T : HermitianMat (Fin 2) ℂ := ⟨M, hM_herm⟩
    apply gleason_fails_dim_two.1
    refine ⟨T, fun v hv => ?_⟩
    have hP_eq : opProjToFin2 (OpProjector.rankOne hv) = Projector.rankOne v hv := by
      apply Projector.ext
      apply HermitianMat.ext
      ext i j
      change ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          rankOneOp v v (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ =
        v.ofLp i * star (v.ofLp j)
      rw [rankOneOp_apply, inner_smul_right,
        EuclideanSpace.basisFun_inner, ← inner_conj_symm v, EuclideanSpace.basisFun_inner,
        Complex.star_def, mul_comm]
    have hcub : cubicOpProjMeasureDimTwo.toFun (OpProjector.rankOne hv) =
        cubicFrameDimTwo.toFun v := by
      change cubicProjMeasureDimTwo.toFun (opProjToFin2 (OpProjector.rankOne hv)) = _
      rw [hP_eq]
      have htr : (Projector.rankOne v hv).val.trace = 1 := by
        change (Matrix.vecMulVec v.ofLp (star v.ofLp)).trace.re = 1
        rw [Matrix.trace_vecMulVec, dotProduct_comm]
        have hdot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
          have h1 := EuclideanSpace.inner_eq_star_dotProduct v v
          have h2 : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
          rw [h2] at h1
          simpa [dotProduct, Pi.star_apply, mul_comm] using h1.symm
        rw [hdot]
        simp
      have hnz : (Projector.rankOne v hv).val ≠ 0 := fun h => by
        rw [h, HermitianMat.trace_zero] at htr; norm_num at htr
      have hno : (Projector.rankOne v hv).val ≠ 1 := fun h => by
        rw [h, HermitianMat.trace_one, Fintype.card_fin] at htr; norm_num at htr
      have h00 : ((Projector.rankOne v hv).val.mat 0 0).re = ‖v.ofLp 0‖ ^ 2 := by
        change (v.ofLp 0 * star (v.ofLp 0)).re = ‖v.ofLp 0‖ ^ 2
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have h11 : ((Projector.rankOne v hv).val.mat 1 1).re = ‖v.ofLp 1‖ ^ 2 := by
        change (v.ofLp 1 * star (v.ofLp 1)).re = ‖v.ofLp 1‖ ^ 2
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp only [cubicProjMeasureDimTwo, hnz, hno, ↓reduceIte, h00, h11, cubicFrameDimTwo]
    have htr_eval : ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          (ρ ∘L (OpProjector.rankOne hv).val) (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re =
        (star v.ofLp ⬝ᵥ T.mat.mulVec v.ofLp).re := by
      have h1 : ∑ i : Fin 2, ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
            (ρ ∘L (OpProjector.rankOne hv).val) (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ =
          ⟪v, ρ v⟫_ℂ := by
        have hterm : ∀ i : Fin 2, ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
              (ρ ∘L (OpProjector.rankOne hv).val) (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ =
            ⟪v, EuclideanSpace.basisFun (Fin 2) ℂ i⟫_ℂ *
              ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, ρ v⟫_ℂ := fun i => by
          change ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
            ρ (⟪v, EuclideanSpace.basisFun (Fin 2) ℂ i⟫_ℂ • v)⟫_ℂ = _
          rw [map_smul, inner_smul_right]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        exact inner_basisFun2_mul_sum v (ρ v)
      have h2 : ⟪v, ρ v⟫_ℂ = star v.ofLp ⬝ᵥ T.mat.mulVec v.ofLp := by
        have hv_dec : v = ∑ j : Fin 2, v.ofLp j • EuclideanSpace.basisFun (Fin 2) ℂ j := by
          have hs := (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr v
          conv_lhs => rw [← hs]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [EuclideanSpace.basisFun_repr]
        conv_lhs => rw [hv_dec]
        rw [sum_inner, map_sum]
        simp_rw [inner_sum]
        simp only [map_smul, inner_smul_left, inner_smul_right, dotProduct, Matrix.mulVec,
          Pi.star_apply, Complex.star_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change v.ofLp j * (starRingEnd ℂ (v.ofLp i) * M i j) =
          starRingEnd ℂ (v.ofLp i) * (M i j * v.ofLp j)
        ring
      have hre := congrArg Complex.re (h1.trans h2)
      rwa [Complex.re_sum] at hre
    rw [← hcub, ← hrep (OpProjector.rankOne hv), htr_eval]

end WitnessAndContrasts

assert_no_sorry gleason_finite_rank_operator
assert_no_sorry gleason_density_unique
assert_no_sorry infinite_gleason_born_rule
assert_no_sorry infinite_gleason_spectral_and_any_basis
assert_no_sorry gleason_sigma_additive_iff_traceClass_density
assert_no_sorry separable_infinite_gleason_born_rule
assert_no_sorry gleason_extends_to_unique_busch_measure
assert_no_sorry infinite_gleason_normal_witness
assert_no_sorry singular_gleason_counterexample
assert_no_sorry gleason_opProjector_fails_dim_two

assert_pure_kernel OpProjector
assert_pure_kernel OpProjectionMeasure
assert_pure_kernel IsCountablyAdditiveProj
assert_pure_kernel opProjectionMeasure_map_zero
assert_pure_kernel opProjectionMeasure_le_one
assert_pure_kernel isCountablyAdditiveProj_of_effect
assert_pure_kernel gleason_finite_rank_operator
assert_pure_kernel gleason_density_unique
assert_pure_kernel infinite_gleason_born_rule
assert_pure_kernel infinite_gleason_spectral_and_any_basis
assert_pure_kernel gleason_sigma_additive_iff_traceClass_density
assert_pure_kernel separable_infinite_gleason_born_rule
assert_pure_kernel gleason_extends_to_unique_busch_measure
assert_pure_kernel ell2EvenProj
assert_pure_kernel norm_ell2Plus01
assert_pure_kernel ell2C_separable_and_infinite
assert_pure_kernel infinite_gleason_normal_witness
assert_pure_kernel singular_gleason_counterexample
assert_pure_kernel cubicOpProjMeasureDimTwo
assert_pure_kernel gleason_opProjector_fails_dim_two

assert_statement_coupled opProjectionMeasure_map_zero [OpProjectionMeasure, OpProjector.zero]
assert_statement_coupled opProjectionMeasure_le_one [OpProjectionMeasure, OpProjector]
assert_statement_coupled isCountablyAdditiveProj_of_effect
  [OpEffectMeasure, IsCountablyAdditive, IsCountablyAdditiveProj]
assert_statement_coupled gleason_finite_rank_operator [OpProjectionMeasure, OpProjector.rankOne]
assert_statement_coupled gleason_density_unique [OpProjectionMeasure, OpProjector]
assert_statement_coupled infinite_gleason_born_rule
  [OpProjectionMeasure, OpProjector, IsCountablyAdditiveProj, PhysProof.Analysis.IsTraceClass]
assert_statement_coupled infinite_gleason_spectral_and_any_basis
  [OpProjectionMeasure, OpProjector, IsCountablyAdditiveProj, PhysProof.Analysis.IsTraceClass]
assert_statement_coupled gleason_sigma_additive_iff_traceClass_density
  [OpProjectionMeasure, OpProjector, IsCountablyAdditiveProj, PhysProof.Analysis.IsTraceClass]
assert_statement_coupled separable_infinite_gleason_born_rule
  [OpProjectionMeasure, OpProjector, IsCountablyAdditiveProj, PhysProof.Analysis.IsTraceClass]
assert_statement_coupled gleason_extends_to_unique_busch_measure
  [OpProjectionMeasure, OpProjector, IsCountablyAdditiveProj, OpEffectMeasure, IsCountablyAdditive]
assert_statement_coupled infinite_gleason_normal_witness
  [Ell2C, ell2Basis, geometricProjMeasure, geometricDensityOp, OpProjector,
    IsCountablyAdditiveProj, PhysProof.Analysis.IsTraceClass, ell2EvenProj, ell2Plus01]
assert_statement_coupled singular_gleason_counterexample
  [Ell2C, ell2Basis, singularProjMeasure, OpProjector, IsCountablyAdditiveProj]
assert_statement_coupled gleason_opProjector_fails_dim_two
  [cubicOpProjMeasureDimTwo, OpProjector, IsCountablyAdditiveProj]

end PhysProof.ItFromBit
