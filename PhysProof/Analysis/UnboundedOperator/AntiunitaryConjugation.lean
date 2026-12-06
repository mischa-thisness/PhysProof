import PhysProof.Analysis.UnboundedOperator.SpectralMeasure

/-! Antiunitary conjugation of PVMs (AntiunitaryConjugation) — Defines AntiunitaryInvolution (antilinear, antiunitary, involutive — the generic math core of a CPT operator). -/

namespace PhysProof

open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure AntiunitaryInvolution (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  toFun : H → H
  antilinear : ∀ (α β : ℂ) (x y : H),
    toFun (α • x + β • y) = starRingEnd ℂ α • toFun x + starRingEnd ℂ β • toFun y
  antiunitary : ∀ (x y : H), @inner ℂ H _ (toFun x) (toFun y) = @inner ℂ H _ y x
  involution : ∀ (x : H), toFun (toFun x) = x

namespace AntiunitaryInvolution

variable (Θ : AntiunitaryInvolution H)

@[simp] theorem map_zero : Θ.toFun 0 = 0 := by
  have h := Θ.antilinear 0 0 0 0
  simpa using h

theorem map_add (x y : H) : Θ.toFun (x + y) = Θ.toFun x + Θ.toFun y := by
  have h := Θ.antilinear 1 1 x y
  simpa using h

theorem map_smulc (c : ℂ) (x : H) :
    Θ.toFun (c • x) = starRingEnd ℂ c • Θ.toFun x := by
  have h := Θ.antilinear c 0 x 0
  simpa using h

theorem map_neg (x : H) : Θ.toFun (-x) = -Θ.toFun x := by
  have h := Θ.map_smulc (-1) x
  simpa using h

theorem map_sub (x y : H) : Θ.toFun (x - y) = Θ.toFun x - Θ.toFun y := by
  rw [sub_eq_add_neg, Θ.map_add, Θ.map_neg, sub_eq_add_neg]

def addHom : H →+ H := AddMonoidHom.mk' Θ.toFun Θ.map_add

@[simp] theorem addHom_apply (x : H) : Θ.addHom x = Θ.toFun x := rfl

theorem map_sum {ι : Type*} (s : Finset ι) (v : ι → H) :
    Θ.toFun (∑ i ∈ s, v i) = ∑ i ∈ s, Θ.toFun (v i) := by
  classical
  refine Finset.cons_induction_on s (by simp) (fun a t hat ih => ?_)
  rw [Finset.sum_cons, Finset.sum_cons, Θ.map_add, ih]

theorem norm_map (x : H) : ‖Θ.toFun x‖ = ‖x‖ := by
  have h := Θ.antiunitary x x
  rw [@inner_self_eq_norm_sq_to_K ℂ H, @inner_self_eq_norm_sq_to_K ℂ H] at h
  have h2 : ‖Θ.toFun x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem isometry : Isometry Θ.toFun :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← Θ.map_sub, Θ.norm_map]

theorem continuous : Continuous Θ.toFun := Θ.isometry.continuous

theorem involutive : Function.Involutive Θ.toFun := Θ.involution

theorem injective : Function.Injective Θ.toFun := Θ.involutive.injective

theorem surjective : Function.Surjective Θ.toFun := Θ.involutive.surjective

end AntiunitaryInvolution

section Conjugation

variable [CompleteSpace H] (Θ : AntiunitaryInvolution H)

namespace AntiunitaryInvolution

noncomputable def conjCLM (A : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => Θ.toFun (A (Θ.toFun x))
      map_add' := fun x y => by
        rw [Θ.map_add, _root_.map_add, Θ.map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Θ.map_smulc, map_smul,
          starRingEnd_self_apply] }
    ‖A‖ (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Θ.norm_map]
      calc ‖A (Θ.toFun x)‖ ≤ ‖A‖ * ‖Θ.toFun x‖ := A.le_opNorm _
        _ = ‖A‖ * ‖x‖ := by rw [Θ.norm_map])

@[simp] theorem conjCLM_apply (A : H →L[ℂ] H) (x : H) :
    Θ.conjCLM A x = Θ.toFun (A (Θ.toFun x)) := rfl

noncomputable def conjProj (P : OrthogonalProjection H) : OrthogonalProjection H where
  toClm := Θ.conjCLM P.toClm
  idempotent := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, conjCLM_apply, Θ.involution,
      P.apply_apply]
  self_adjoint := by
    intro x y
    show @inner ℂ H _ (Θ.toFun (P.toClm (Θ.toFun x))) y
        = @inner ℂ H _ x (Θ.toFun (P.toClm (Θ.toFun y)))
    calc @inner ℂ H _ (Θ.toFun (P.toClm (Θ.toFun x))) y
        = @inner ℂ H _ (Θ.toFun (P.toClm (Θ.toFun x))) (Θ.toFun (Θ.toFun y)) := by
          rw [Θ.involution]
      _ = @inner ℂ H _ (Θ.toFun y) (P.toClm (Θ.toFun x)) :=
          Θ.antiunitary _ _
      _ = @inner ℂ H _ (P.toClm (Θ.toFun y)) (Θ.toFun x) :=
          (P.self_adjoint _ _).symm
      _ = @inner ℂ H _ (Θ.toFun (Θ.toFun x)) (Θ.toFun (P.toClm (Θ.toFun y))) :=
          (Θ.antiunitary (Θ.toFun x) (P.toClm (Θ.toFun y))).symm
      _ = @inner ℂ H _ x (Θ.toFun (P.toClm (Θ.toFun y))) := by
          rw [Θ.involution]

@[simp] theorem conjProj_apply (P : OrthogonalProjection H) (x : H) :
    (Θ.conjProj P).toClm x = Θ.toFun (P.toClm (Θ.toFun x)) := rfl

theorem _root_.PhysProof.OrthogonalProjection.ext
    {P Q : OrthogonalProjection H} (h : P.toClm = Q.toClm) : P = Q := by
  cases P; cases Q
  simpa using h

theorem conjProj_zero : Θ.conjProj OrthogonalProjection.zero =
    OrthogonalProjection.zero := by
  refine OrthogonalProjection.ext ?_
  ext x
  simp only [conjProj_apply, OrthogonalProjection.zero,
    ContinuousLinearMap.zero_apply, Θ.map_zero]

theorem conjProj_id : Θ.conjProj OrthogonalProjection.id =
    OrthogonalProjection.id := by
  refine OrthogonalProjection.ext ?_
  ext x
  simp only [conjProj_apply, OrthogonalProjection.id,
    ContinuousLinearMap.id_apply, Θ.involution]

theorem conjProj_conjProj (P : OrthogonalProjection H) :
    Θ.conjProj (Θ.conjProj P) = P := by
  refine OrthogonalProjection.ext ?_
  ext x
  simp only [conjProj_apply, Θ.involution]

theorem conjProj_eq_zero_iff (P : OrthogonalProjection H) :
    Θ.conjProj P = OrthogonalProjection.zero ↔
    P = OrthogonalProjection.zero := by
  constructor
  · intro h
    have := congrArg Θ.conjProj h
    rwa [Θ.conjProj_conjProj, Θ.conjProj_zero] at this
  · intro h
    rw [h, Θ.conjProj_zero]

noncomputable def conjPVM (E : ProjectionValuedMeasure H) : ProjectionValuedMeasure H where
  proj := fun S => Θ.conjProj (E.proj S)
  proj_empty := by rw [E.proj_empty, Θ.conjProj_zero]
  proj_univ := by rw [E.proj_univ, Θ.conjProj_id]
  proj_inter := by
    intro S T
    ext x
    simp only [conjProj_apply, ContinuousLinearMap.comp_apply, Θ.involution]
    rw [E.proj_inter]
    rfl
  proj_iUnion_disjoint := by
    intro f hf x
    have h := E.proj_iUnion_disjoint f hf (Θ.toFun x)
    have hcont := (Θ.continuous.tendsto _).comp h
    simp only [Function.comp_def] at hcont
    convert hcont using 1 <;> try rfl
    funext n
    rw [Θ.map_sum]
    rfl

@[simp] theorem conjPVM_proj (E : ProjectionValuedMeasure H) (S : Set ℝ) :
    (Θ.conjPVM E).proj S = Θ.conjProj (E.proj S) := rfl

theorem conjPVM_fixed_iff_commutes (E : ProjectionValuedMeasure H) :
    (∀ S : Set ℝ, Θ.conjProj (E.proj S) = E.proj S) ↔
    (∀ (S : Set ℝ) (x : H),
      Θ.toFun ((E.proj S).toClm x) = (E.proj S).toClm (Θ.toFun x)) := by
  constructor
  · intro hfix S x
    have h := congrArg (fun P : OrthogonalProjection H => P.toClm (Θ.toFun x))
      (hfix S)
    simp only [conjProj_apply, Θ.involution] at h
    exact h
  · intro hcomm S
    refine OrthogonalProjection.ext ?_
    ext x
    simp only [conjProj_apply]
    rw [hcomm S (Θ.toFun x), Θ.involution]

theorem conjPVM_proj_eq_zero_iff (E : ProjectionValuedMeasure H) (S : Set ℝ) :
    (Θ.conjPVM E).proj S = OrthogonalProjection.zero ↔
    E.proj S = OrthogonalProjection.zero :=
  Θ.conjProj_eq_zero_iff (E.proj S)

theorem conjPVM_gap_window_iff (E : ProjectionValuedMeasure H) (Δ : ℝ) :
    (∀ S : Set ℝ, S ⊆ Set.Ioo 0 Δ →
      (Θ.conjPVM E).proj S = OrthogonalProjection.zero) ↔
    (∀ S : Set ℝ, S ⊆ Set.Ioo 0 Δ →
      E.proj S = OrthogonalProjection.zero) := by
  constructor <;> intro h S hS
  · exact (Θ.conjPVM_proj_eq_zero_iff E S).mp (h S hS)
  · exact (Θ.conjPVM_proj_eq_zero_iff E S).mpr (h S hS)

theorem conjPVM_mass_present_iff (E : ProjectionValuedMeasure H) (Δ : ℝ) :
    (Θ.conjPVM E).proj (Set.Ici Δ) ≠ OrthogonalProjection.zero ↔
    E.proj (Set.Ici Δ) ≠ OrthogonalProjection.zero :=
  not_congr (Θ.conjPVM_proj_eq_zero_iff E (Set.Ici Δ))

end AntiunitaryInvolution

end Conjugation

section Checks

variable [CompleteSpace H]

noncomputable example : AntiunitaryInvolution ℂ where
  toFun := starRingEnd ℂ
  antilinear := by intro α β x y; simp [mul_comm]
  antiunitary := by
    intro x y
    simp [RCLike.inner_apply, mul_comm]
  involution := by intro x; simp

end Checks

end PhysProof
