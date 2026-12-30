import PhysProof.Foundations.ItFromBit.GleasonTheorem
import PhysProof.Foundations.ItFromBit.InfiniteBuschTheorem
import PhysProof.Mathlib.LpSeparable

/-! Infinite-Dimensional Gleason Theorem — Assumed: separable infinite-dim complex H, chance set by the projection alone, countable additivity on orthogonal projections. -/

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

theorem gleason_finite_rank_operator {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Fin 3 → H) (hv : Orthonormal ℂ v)
    (μ : OpProjectionMeasure H) :
    ∃! ρ : H →L[ℂ] H,
      0 ≤ ρ ∧ ρ ≤ 1 ∧
      ∀ (u : H) (hu : ‖u‖ = 1),
        μ.toFun (OpProjector.rankOne hu) = (⟪u, ρ u⟫_ℂ).re := by
  sorry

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
  sorry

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

theorem gleason_opProjector_fails_dim_two :
    SeparableSpace (EuclideanSpace ℂ (Fin 2)) ∧
    IsCountablyAdditiveProj cubicOpProjMeasureDimTwo ∧
    (¬ ∃ ρ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint ρ ∧
      ∀ P : OpProjector (EuclideanSpace ℂ (Fin 2)),
        (∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          (ρ ∘L P.val) (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re) =
          cubicOpProjMeasureDimTwo.toFun P) := by
  sorry

end WitnessAndContrasts

assert_pure_kernel OpProjector
assert_pure_kernel OpProjectionMeasure
assert_pure_kernel IsCountablyAdditiveProj
assert_pure_kernel opProjectionMeasure_map_zero
assert_pure_kernel opProjectionMeasure_le_one
assert_pure_kernel isCountablyAdditiveProj_of_effect
assert_pure_kernel gleason_density_unique
assert_pure_kernel ell2EvenProj
assert_pure_kernel norm_ell2Plus01
assert_pure_kernel ell2C_separable_and_infinite
assert_pure_kernel infinite_gleason_normal_witness
assert_pure_kernel cubicOpProjMeasureDimTwo

assert_statement_coupled opProjectionMeasure_map_zero [OpProjectionMeasure, OpProjector.zero]
assert_statement_coupled opProjectionMeasure_le_one [OpProjectionMeasure, OpProjector]
assert_statement_coupled isCountablyAdditiveProj_of_effect
  [OpEffectMeasure, IsCountablyAdditive, IsCountablyAdditiveProj]
assert_statement_coupled gleason_density_unique
  [OpProjectionMeasure, OpProjector]
assert_statement_coupled infinite_gleason_normal_witness
  [Ell2C, ell2Basis, geometricProjMeasure, geometricDensityOp, OpProjector,
    IsCountablyAdditiveProj, PhysProof.Analysis.IsTraceClass, ell2EvenProj, ell2Plus01]

end PhysProof.ItFromBit
