/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Geometry/Lie/ComplexProduct.lean).
Modifications: rewrote `PaperLib.*`/`Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`.
-/

module

public import PhysProof.ThirdParty.DeepMind.PaperLib.Algebra.Lie.InvertibleDerivation
public import PhysProof.ThirdParty.DeepMind.PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.LinearAlgebra.Dimension.Free

/-! Complex, Para-Complex, Pseudo-Riemannian, and Symplectic Lie Algebras — Coordinate-free theory of these structures for bilinear brackets `bracket : G →ₗ[R] G →ₗ[R] G` over a commutative ring. -/

@[expose] public section

namespace LinearMap

section NijenhuisAndComplexProduct
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (bracket : G →ₗ[R] G →ₗ[R] G)

def nijenhuisTorsion (A : Module.End R G) : G →ₗ[R] G →ₗ[R] G :=
  bracket.compl₁₂ A A - (bracket.compl₁₂ A LinearMap.id).compr₂ A -
    (bracket.compl₁₂ LinearMap.id A).compr₂ A + bracket.compr₂ (A ∘ₗ A)

theorem nijenhuisTorsion_def (A : Module.End R G) :
    nijenhuisTorsion bracket A =
      bracket.compl₁₂ A A - (bracket.compl₁₂ A LinearMap.id).compr₂ A -
        (bracket.compl₁₂ LinearMap.id A).compr₂ A + bracket.compr₂ (A ∘ₗ A) := rfl

@[simp, grind =] theorem nijenhuisTorsion_apply (A : Module.End R G) (u v : G) :
    nijenhuisTorsion bracket A u v =
      bracket (A u) (A v) - A (bracket (A u) v) - A (bracket u (A v)) + A (A (bracket u v)) := rfl

@[simp, grind =] theorem nijenhuisTorsion_zero_bracket (A : Module.End R G) :
    nijenhuisTorsion (0 : G →ₗ[R] G →ₗ[R] G) A = 0 := by ext u v; simp

@[simp, grind =] theorem nijenhuisTorsion_zero_end :
    nijenhuisTorsion bracket 0 = 0 := by ext u v; simp

@[simp, grind =] theorem nijenhuisTorsion_id :
    nijenhuisTorsion bracket LinearMap.id = 0 := by
  ext u v; simp only [nijenhuisTorsion_apply, LinearMap.id_apply, LinearMap.zero_apply]; abel

theorem nijenhuisTorsion_self {bracket : G →ₗ[R] G →ₗ[R] G}
    (hself : ∀ x : G, bracket x x = 0) (A : Module.End R G) (u : G) :
    nijenhuisTorsion bracket A u u = 0 := by
  rw [nijenhuisTorsion_apply, hself (A u), hself u, map_zero, map_zero,
    bracket_skew_of_self hself (A u) u, map_neg]; abel

theorem nijenhuisTorsion_swap {bracket : G →ₗ[R] G →ₗ[R] G}
    (hself : ∀ x : G, bracket x x = 0) (A : Module.End R G) (u v : G) :
    nijenhuisTorsion bracket A v u = -nijenhuisTorsion bracket A u v := by
  simp only [nijenhuisTorsion_apply]
  rw [bracket_skew_of_self hself (A u) (A v), bracket_skew_of_self hself u (A v),
    bracket_skew_of_self hself (A u) v, bracket_skew_of_self hself u v]
  simp only [map_neg]; abel

theorem nijenhuisTorsion_of_comp_self_eq_neg_id {A : Module.End R G}
    (hA : A ∘ₗ A = -LinearMap.id) (u v : G) :
    nijenhuisTorsion bracket A u v =
      bracket (A u) (A v) - A (bracket (A u) v) - A (bracket u (A v)) - bracket u v := by
  have hAA : A (A (bracket u v)) = -bracket u v := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hA (bracket u v)
  rw [nijenhuisTorsion_apply, hAA, ← sub_eq_add_neg]

theorem nijenhuisTorsion_of_comp_self_eq_id {A : Module.End R G}
    (hA : A ∘ₗ A = LinearMap.id) (u v : G) :
    nijenhuisTorsion bracket A u v =
      bracket (A u) (A v) - A (bracket (A u) v) - A (bracket u (A v)) + bracket u v := by
  have hAA : A (A (bracket u v)) = bracket u v := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hA (bracket u v)
  rw [nijenhuisTorsion_apply, hAA]

def IsComplexLieStructure (J : Module.End R G) : Prop :=
  J ∘ₗ J = -LinearMap.id ∧ nijenhuisTorsion bracket J = 0

theorem isComplexLieStructure_def (J : Module.End R G) :
    IsComplexLieStructure bracket J =
      (J ∘ₗ J = -LinearMap.id ∧ nijenhuisTorsion bracket J = 0) := rfl

@[simp, grind =] theorem isComplexLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {J : Module.End R G} :
    IsComplexLieStructure bracket J ↔
      J ∘ₗ J = -LinearMap.id ∧ nijenhuisTorsion bracket J = 0 := Iff.rfl

def IsAbelianComplexLieStructure (J : Module.End R G) : Prop :=
  IsComplexLieStructure bracket J ∧ ∀ u v : G, bracket (J u) (J v) = bracket u v

theorem isAbelianComplexLieStructure_def (J : Module.End R G) :
    IsAbelianComplexLieStructure bracket J =
      (IsComplexLieStructure bracket J ∧ ∀ u v : G, bracket (J u) (J v) = bracket u v) := rfl

theorem isAbelianComplexLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {J : Module.End R G} :
    IsAbelianComplexLieStructure bracket J ↔
      IsComplexLieStructure bracket J ∧ ∀ u v : G, bracket (J u) (J v) = bracket u v := Iff.rfl

def IsParaComplexLieStructure (K : Module.End R G) : Prop :=
  K ∘ₗ K = LinearMap.id ∧ nijenhuisTorsion bracket K = 0 ∧
    Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[R] LinearMap.ker (K - LinearMap.id))

theorem isParaComplexLieStructure_def (K : Module.End R G) :
    IsParaComplexLieStructure bracket K =
      (K ∘ₗ K = LinearMap.id ∧ nijenhuisTorsion bracket K = 0 ∧
        Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[R] LinearMap.ker (K - LinearMap.id))) :=
  rfl

@[simp, grind =] theorem isParaComplexLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {K : Module.End R G} :
    IsParaComplexLieStructure bracket K ↔
      K ∘ₗ K = LinearMap.id ∧ nijenhuisTorsion bracket K = 0 ∧
        Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[R] LinearMap.ker (K - LinearMap.id)) :=
  Iff.rfl

def IsAbelianParaComplexLieStructure (K : Module.End R G) : Prop :=
  IsParaComplexLieStructure bracket K ∧ ∀ u v : G, bracket (K u) (K v) = -bracket u v

theorem isAbelianParaComplexLieStructure_def (K : Module.End R G) :
    IsAbelianParaComplexLieStructure bracket K =
      (IsParaComplexLieStructure bracket K ∧
        ∀ u v : G, bracket (K u) (K v) = -bracket u v) := rfl

theorem isAbelianParaComplexLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {K : Module.End R G} :
    IsAbelianParaComplexLieStructure bracket K ↔
      IsParaComplexLieStructure bracket K ∧
        ∀ u v : G, bracket (K u) (K v) = -bracket u v := Iff.rfl

def IsComplexProductLieStructure (J K : Module.End R G) : Prop :=
  IsComplexLieStructure bracket J ∧ IsParaComplexLieStructure bracket K ∧
    K ∘ₗ J = -(J ∘ₗ K)

theorem isComplexProductLieStructure_def (J K : Module.End R G) :
    IsComplexProductLieStructure bracket J K =
      (IsComplexLieStructure bracket J ∧ IsParaComplexLieStructure bracket K ∧
        K ∘ₗ J = -(J ∘ₗ K)) := rfl

theorem isComplexProductLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {J K : Module.End R G} :
    IsComplexProductLieStructure bracket J K ↔
      IsComplexLieStructure bracket J ∧ IsParaComplexLieStructure bracket K ∧
        K ∘ₗ J = -(J ∘ₗ K) := Iff.rfl

variable {bracket}

theorem IsComplexLieStructure.apply_apply {J : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) (u : G) : J (J u) = -u := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ.1 u

theorem IsParaComplexLieStructure.apply_apply {K : Module.End R G}
    (hK : IsParaComplexLieStructure bracket K) (u : G) : K (K u) = u := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hK.1 u

theorem isComplexLieStructure_of_abelian {J : Module.End R G} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hab : ∀ u v : G, bracket (J u) (J v) = bracket u v) :
    IsAbelianComplexLieStructure bracket J := by
  have hJJ : ∀ x : G, J (J x) = -x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
  refine ⟨⟨hJ2, ?_⟩, hab⟩
  ext u v
  rw [nijenhuisTorsion_of_comp_self_eq_neg_id bracket hJ2, hab u v]
  have hcross : bracket (J u) v = -bracket u (J v) := by
    have h1 := hab (J u) v
    rw [hJJ u, map_neg, LinearMap.neg_apply] at h1
    exact h1.symm
  rw [hcross, map_neg, LinearMap.zero_apply, LinearMap.zero_apply]; abel

theorem isParaComplexLieStructure_of_abelian {K : Module.End R G} (hK2 : K ∘ₗ K = LinearMap.id)
    (heig : Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[R] LinearMap.ker (K - LinearMap.id)))
    (hab : ∀ u v : G, bracket (K u) (K v) = -bracket u v) :
    IsAbelianParaComplexLieStructure bracket K := by
  have hKK : ∀ x : G, K (K x) = x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hK2 x
  refine ⟨⟨hK2, ?_, heig⟩, hab⟩
  ext u v
  rw [nijenhuisTorsion_of_comp_self_eq_id bracket hK2, hab u v]
  have hcross : bracket (K u) v = -bracket u (K v) := by
    have h1 := hab (K u) v
    rw [hKK u] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  rw [hcross, map_neg, LinearMap.zero_apply, LinearMap.zero_apply]; abel

def IsComplexLieStructure.toLinearEquiv {J : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) : G ≃ₗ[R] G where
  toLinearMap := J
  invFun := fun u ↦ -J u
  left_inv u := by simp [hJ.apply_apply u]
  right_inv u := by simp [hJ.apply_apply u]

@[simp, grind =] theorem IsComplexLieStructure.toLinearEquiv_apply {J : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) (u : G) : hJ.toLinearEquiv u = J u := rfl

@[simp, grind =] theorem IsComplexLieStructure.toLinearEquiv_symm_apply {J : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) (u : G) : hJ.toLinearEquiv.symm u = -J u := rfl

def IsParaComplexLieStructure.toLinearEquiv {K : Module.End R G}
    (hK : IsParaComplexLieStructure bracket K) : G ≃ₗ[R] G where
  toLinearMap := K
  invFun := K
  left_inv u := hK.apply_apply u
  right_inv u := hK.apply_apply u

@[simp, grind =] theorem IsParaComplexLieStructure.toLinearEquiv_apply {K : Module.End R G}
    (hK : IsParaComplexLieStructure bracket K) (u : G) : hK.toLinearEquiv u = K u := rfl

@[simp, grind =] theorem IsParaComplexLieStructure.toLinearEquiv_symm_apply {K : Module.End R G}
    (hK : IsParaComplexLieStructure bracket K) (u : G) : hK.toLinearEquiv.symm u = K u := rfl

theorem comp_comp_self_of_anticomm {J K : Module.End R G} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hK2 : K ∘ₗ K = LinearMap.id) (hKJ : K ∘ₗ J = -(J ∘ₗ K)) :
    (J ∘ₗ K) ∘ₗ (J ∘ₗ K) = LinearMap.id := by
  ext u
  have hJJ : ∀ x, J (J x) = -x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
  have hKK : ∀ x, K (K x) = x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hK2 x
  have hKJ' : ∀ x, K (J x) = -J (K x) := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hKJ x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hKJ' (K u), hKK u, map_neg, hJJ u, neg_neg]

theorem IsComplexProductLieStructure.comp_comp_self {J K : Module.End R G}
    (hJK : IsComplexProductLieStructure bracket J K) :
    (J ∘ₗ K) ∘ₗ (J ∘ₗ K) = LinearMap.id :=
  comp_comp_self_of_anticomm hJK.1.1 hJK.2.1.1 hJK.2.2

def eigenspaceEquivOfAnticomm {J K : Module.End R G} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hKJ : K ∘ₗ J = -(J ∘ₗ K)) :
    LinearMap.ker (K - LinearMap.id) ≃ₗ[R] LinearMap.ker (K + LinearMap.id) where
  toFun u :=
    ⟨J u.1, by
      have hu : K u.1 = u.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)
      have hKJu : K (J u.1) = -J (K u.1) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hKJ u.1
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, hKJu, hu, neg_add_cancel]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun v :=
    ⟨-J v.1, by
      have hv : K v.1 = -v.1 := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp v.2)
      have hKJv : K (J v.1) = -J (K v.1) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hKJ v.1
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_neg, hKJv, hv, map_neg,
        neg_neg, sub_self]⟩
  left_inv u := by
    ext
    have hJJ : J (J u.1) = -u.1 := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 u.1
    change -J (J u.1) = u.1; rw [hJJ, neg_neg]
  right_inv v := by
    ext
    have hJJ : J (J v.1) = -v.1 := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 v.1
    change J (-J v.1) = v.1; rw [map_neg, hJJ, neg_neg]

@[simp, grind =] theorem eigenspaceEquivOfAnticomm_coe_apply {J K : Module.End R G}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (hKJ : K ∘ₗ J = -(J ∘ₗ K))
    (u : LinearMap.ker (K - LinearMap.id)) :
    (eigenspaceEquivOfAnticomm hJ2 hKJ u : G) = J u.1 := rfl

@[simp, grind =] theorem eigenspaceEquivOfAnticomm_symm_coe_apply {J K : Module.End R G}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (hKJ : K ∘ₗ J = -(J ∘ₗ K))
    (v : LinearMap.ker (K + LinearMap.id)) :
    ((eigenspaceEquivOfAnticomm hJ2 hKJ).symm v : G) = -J v.1 := rfl

def IsComplexProductLieStructure.eigenspaceEquiv {J K : Module.End R G}
    (hJK : IsComplexProductLieStructure bracket J K) :
    LinearMap.ker (K - LinearMap.id) ≃ₗ[R] LinearMap.ker (K + LinearMap.id) :=
  eigenspaceEquivOfAnticomm hJK.1.1 hJK.2.2

@[simp, grind =] theorem IsComplexProductLieStructure.eigenspaceEquiv_coe_apply
    {J K : Module.End R G} (hJK : IsComplexProductLieStructure bracket J K)
    (u : LinearMap.ker (K - LinearMap.id)) : (hJK.eigenspaceEquiv u : G) = J u.1 := rfl

theorem isComplexProductLieStructure_of_anticomm {J K : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) (hK2 : K ∘ₗ K = LinearMap.id)
    (hNK : nijenhuisTorsion bracket K = 0) (hKJ : K ∘ₗ J = -(J ∘ₗ K)) :
    IsComplexProductLieStructure bracket J K :=
  ⟨hJ, ⟨hK2, hNK, ⟨(eigenspaceEquivOfAnticomm hJ.1 hKJ).symm⟩⟩, hKJ⟩
end NijenhuisAndComplexProduct

section ParaComplexFinrank
variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] [FiniteDimensional F G]

theorem nonempty_ker_add_id_equiv_ker_sub_id_iff_finrank (K : Module.End F G) :
    Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[F] LinearMap.ker (K - LinearMap.id)) ↔
      Module.finrank F (LinearMap.ker (K + LinearMap.id)) =
        Module.finrank F (LinearMap.ker (K - LinearMap.id)) :=
  FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq

theorem isParaComplexLieStructure_iff_finrank (bracket : G →ₗ[F] G →ₗ[F] G)
    (K : Module.End F G) :
    IsParaComplexLieStructure bracket K ↔
      K ∘ₗ K = LinearMap.id ∧ nijenhuisTorsion bracket K = 0 ∧
        Module.finrank F (LinearMap.ker (K + LinearMap.id)) =
          Module.finrank F (LinearMap.ker (K - LinearMap.id)) := by
  rw [isParaComplexLieStructure_iff, nonempty_ker_add_id_equiv_ker_sub_id_iff_finrank]
end ParaComplexFinrank

section PseudoRiemannian
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (bracket : G →ₗ[R] G →ₗ[R] G) (g : LinearMap.BilinForm R G)

def IsLieBracket : Prop :=
  (∀ u : G, bracket u u = 0) ∧
    ∀ u v w : G, cyclicSum (fun x y z ↦ bracket x (bracket y z)) u v w = 0

theorem isLieBracket_def :
    IsLieBracket bracket =
      ((∀ u : G, bracket u u = 0) ∧
        ∀ u v w : G, cyclicSum (fun x y z ↦ bracket x (bracket y z)) u v w = 0) := rfl

@[simp, grind =] theorem isLieBracket_iff {bracket : G →ₗ[R] G →ₗ[R] G} :
    IsLieBracket bracket ↔
      (∀ u : G, bracket u u = 0) ∧
        ∀ u v w : G, bracket u (bracket v w) + bracket v (bracket w u) + bracket w (bracket u v) =
          0 := Iff.rfl

theorem IsLieBracket.skew {bracket : G →ₗ[R] G →ₗ[R] G} (h : IsLieBracket bracket)
    (u v : G) : bracket v u = -bracket u v := bracket_skew_of_self h.1 u v

theorem IsLieAdmissible.isLieBracket_commBracket {mul : G →ₗ[R] G →ₗ[R] G}
    (h : IsLieAdmissible mul) : IsLieBracket (commBracket mul) := ⟨commBracket_self mul, h⟩

def IsPseudoRiemannianLieAlgebra : Prop :=
  IsLieBracket bracket ∧ g.IsSymm ∧ g.Nondegenerate

theorem isPseudoRiemannianLieAlgebra_def :
    IsPseudoRiemannianLieAlgebra bracket g =
      (IsLieBracket bracket ∧ g.IsSymm ∧ g.Nondegenerate) := rfl

theorem isPseudoRiemannianLieAlgebra_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} :
    IsPseudoRiemannianLieAlgebra bracket g ↔
      IsLieBracket bracket ∧ g.IsSymm ∧ g.Nondegenerate := Iff.rfl

def koszulForm (u v w : G) : R := g (bracket u v) w + g (bracket w u) v + g (bracket w v) u

theorem koszulForm_def (u v w : G) :
    koszulForm bracket g u v w = g (bracket u v) w + g (bracket w u) v + g (bracket w v) u := rfl

@[simp, grind =] theorem koszulForm_apply (u v w : G) :
    koszulForm bracket g u v w = g (bracket u v) w + g (bracket w u) v + g (bracket w v) u := rfl

def IsLeviCivitaProduct (conn : G →ₗ[R] G →ₗ[R] G) : Prop :=
  ∀ u v w : G, 2 • g (conn u v) w = koszulForm bracket g u v w

theorem isLeviCivitaProduct_def (conn : G →ₗ[R] G →ₗ[R] G) :
    IsLeviCivitaProduct bracket g conn =
      ∀ u v w : G, 2 • g (conn u v) w = koszulForm bracket g u v w := rfl

@[simp, grind =] theorem isLeviCivitaProduct_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} {conn : G →ₗ[R] G →ₗ[R] G} :
    IsLeviCivitaProduct bracket g conn ↔
      ∀ u v w : G,
        2 • g (conn u v) w = g (bracket u v) w + g (bracket w u) v + g (bracket w v) u := Iff.rfl

theorem isLeviCivitaProduct_of_commBracket_and_skew {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} (hg : g.IsSymm) {conn : G →ₗ[R] G →ₗ[R] G}
    (htors : commBracket conn = bracket)
    (hskew : ∀ u v w : G, g (conn u v) w + g v (conn u w) = 0) :
    IsLeviCivitaProduct bracket g conn := by
  intro u v w
  have hlie : ∀ x y : G, conn x y - conn y x = bracket x y := fun x y ↦ by
    rw [← htors, commBracket_apply]
  rw [koszulForm_apply, ← hlie u v, ← hlie w u, ← hlie w v]
  simp only [map_sub, LinearMap.sub_apply]
  have huv : g (conn v u) w + g (conn v w) u = 0 := by rw [hg.eq (conn v w) u]; exact hskew v u w
  have hwu : g (conn w u) v + g (conn w v) u = 0 := by rw [hg.eq (conn w v) u]; exact hskew w u v
  have huw : g (conn u w) v = -g (conn u v) w := by
    rw [hg.eq (conn u w) v]; exact eq_neg_of_add_eq_zero_right (hskew u v w)
  rw [two_nsmul]
  have hrel :
      g (conn u v) w - g (conn v u) w + (g (conn w u) v - g (conn u w) v) +
        (g (conn w v) u - g (conn v w) u) =
      g (conn u v) w - g (conn u w) v + (g (conn w u) v + g (conn w v) u) -
        (g (conn v u) w + g (conn v w) u) := by abel
  rw [hrel, huw, hwu, huv]; abel

theorem isLeviCivitaProduct_iff_commBracket_and_skew {bracket : G →ₗ[R] G →ₗ[R] G}
    (hself : ∀ u : G, bracket u u = 0) {g : LinearMap.BilinForm R G} (hg : g.IsSymm)
    (hgsep : g.SeparatingLeft) (h2 : Function.Injective (fun r : R ↦ 2 • r))
    (conn : G →ₗ[R] G →ₗ[R] G) :
    IsLeviCivitaProduct bracket g conn ↔
      commBracket conn = bracket ∧ ∀ u v w : G, g (conn u v) w + g v (conn u w) = 0 := by
  refine ⟨fun hlc ↦ ⟨?_, ?_⟩, fun ⟨htors, hskew⟩ ↦
    isLeviCivitaProduct_of_commBracket_and_skew hg htors hskew⟩
  · ext u v
    refine sub_eq_zero.mp (hgsep (commBracket conn u v - bracket u v) fun w ↦ ?_)
    apply h2; dsimp only
    rw [smul_zero, map_sub, LinearMap.sub_apply, commBracket_apply, map_sub, LinearMap.sub_apply,
      smul_sub, smul_sub, hlc u v w, hlc v u w]
    simp only [koszulForm_apply, bracket_skew_of_self hself u v, map_neg, LinearMap.neg_apply,
      two_nsmul]; abel
  · intro u v w
    apply h2; dsimp only
    rw [smul_zero, smul_add, hg.eq v (conn u w), hlc u v w, hlc u w v]
    simp only [koszulForm_apply]
    have h1 : g (bracket w u) v = -g (bracket u w) v := by
      rw [bracket_skew_of_self hself u w, map_neg, LinearMap.neg_apply]
    have h2' : g (bracket w v) u = -g (bracket v w) u := by
      rw [bracket_skew_of_self hself v w, map_neg, LinearMap.neg_apply]
    have h3 : g (bracket v u) w = -g (bracket u v) w := by
      rw [bracket_skew_of_self hself u v, map_neg, LinearMap.neg_apply]
    rw [h1, h2', h3]; abel

theorem IsLeviCivitaProduct.eq_of_separatingLeft {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} (hgsep : g.SeparatingLeft)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {conn₁ conn₂ : G →ₗ[R] G →ₗ[R] G}
    (h₁ : IsLeviCivitaProduct bracket g conn₁) (h₂ : IsLeviCivitaProduct bracket g conn₂) :
    conn₁ = conn₂ := by
  ext u v
  refine sub_eq_zero.mp (hgsep (conn₁ u v - conn₂ u v) fun w ↦ ?_)
  apply h2; dsimp only
  rw [smul_zero, map_sub, LinearMap.sub_apply, smul_sub, h₁ u v w, h₂ u v w, sub_self]

def koszulDual : G →ₗ[R] G →ₗ[R] Module.Dual R G where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ koszulForm bracket g u v w
          map_add' := fun _ _ ↦ by
            simp only [koszulForm_apply, map_add, LinearMap.add_apply]; abel
          map_smul' := fun _ _ ↦ by
            simp only [koszulForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }
      map_add' := fun _ _ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, koszulForm_apply,
          map_add]; abel
      map_smul' := fun _ _ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, koszulForm_apply,
          map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := by
    ext v w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, koszulForm_apply,
      map_add]; abel
  map_smul' _ _ := by
    ext v w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, koszulForm_apply,
      map_smul, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem koszulDual_apply (u v w : G) :
    koszulDual bracket g u v w =
      g (bracket u v) w + g (bracket w u) v + g (bracket w v) u := rfl

def leviCivitaProduct [Invertible (2 : R)] (flatEquiv : G ≃ₗ[R] Module.Dual R G) :
    G →ₗ[R] G →ₗ[R] G :=
  ⅟(2 : R) • (koszulDual bracket g).compr₂ flatEquiv.symm.toLinearMap

theorem leviCivitaProduct_def [Invertible (2 : R)] (flatEquiv : G ≃ₗ[R] Module.Dual R G) :
    leviCivitaProduct bracket g flatEquiv =
      ⅟(2 : R) • (koszulDual bracket g).compr₂ flatEquiv.symm.toLinearMap := rfl

@[simp, grind =] theorem leviCivitaProduct_apply [Invertible (2 : R)]
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (u v : G) :
    leviCivitaProduct bracket g flatEquiv u v =
      ⅟(2 : R) • flatEquiv.symm (koszulDual bracket g u v) := rfl

theorem isLeviCivitaProduct_leviCivitaProduct [Invertible (2 : R)]
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y) :
    IsLeviCivitaProduct bracket g (leviCivitaProduct bracket g flatEquiv) := by
  intro u v w
  rw [leviCivitaProduct_apply, map_smul, LinearMap.smul_apply, two_nsmul, ← two_smul R,
    smul_smul, mul_invOf_self, one_smul, ← hflat, flatEquiv.apply_symm_apply, koszulDual_apply,
    koszulForm_apply]

def IsFlatPseudoRiemannianLieAlgebra (conn : G →ₗ[R] G →ₗ[R] G) : Prop :=
  IsPseudoRiemannianLieAlgebra bracket g ∧
    IsLeviCivitaProduct bracket g conn ∧ IsLeftSymmetric conn

theorem isFlatPseudoRiemannianLieAlgebra_def (conn : G →ₗ[R] G →ₗ[R] G) :
    IsFlatPseudoRiemannianLieAlgebra bracket g conn =
      (IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
        IsLeftSymmetric conn) := rfl

theorem isFlatPseudoRiemannianLieAlgebra_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} {conn : G →ₗ[R] G →ₗ[R] G} :
    IsFlatPseudoRiemannianLieAlgebra bracket g conn ↔
      IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
        IsLeftSymmetric conn := Iff.rfl

theorem isFlatPseudoRiemannianLieAlgebra_iff_algCurvature_eq_zero
    (conn : G →ₗ[R] G →ₗ[R] G) :
    IsFlatPseudoRiemannianLieAlgebra bracket g conn ↔
      IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
        ∀ u v : G, algCurvature conn u v = 0 := by
  rw [isFlatPseudoRiemannianLieAlgebra_iff, isLeftSymmetric_iff_algCurvature_eq_zero]
end PseudoRiemannian

section PseudoRiemannianFiniteDim
variable {K G : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup G] [Module K G]
  [FiniteDimensional K G]

private lemma nsmul_two_injective_of_invertible {R : Type*} [CommRing R] [Invertible (2 : R)] :
    Function.Injective (fun r : R ↦ 2 • r) := fun a b h ↦ by
  have h1 : (2 : R) * a = (2 : R) * b := by simpa [two_nsmul, two_mul] using h
  simpa [← mul_assoc] using congrArg (⅟(2 : R) * ·) h1

theorem existsUnique_isLeviCivitaProduct (bracket : G →ₗ[K] G →ₗ[K] G)
    {g : LinearMap.BilinForm K G} (hg : g.Nondegenerate) :
    ∃! conn : G →ₗ[K] G →ₗ[K] G, IsLeviCivitaProduct bracket g conn := by
  refine ⟨leviCivitaProduct bracket g (g.toDual hg),
    isLeviCivitaProduct_leviCivitaProduct bracket g (g.toDual hg) (fun _ _ ↦ rfl), ?_⟩
  intro conn hconn
  exact hconn.eq_of_separatingLeft hg.1 nsmul_two_injective_of_invertible
    (isLeviCivitaProduct_leviCivitaProduct bracket g (g.toDual hg) (fun _ _ ↦ rfl))
end PseudoRiemannianFiniteDim

section SymplecticLieAndChu
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (bracket : G →ₗ[R] G →ₗ[R] G) (ω : LinearMap.BilinForm R G)

def IsSymplecticCocycle : Prop :=
  ∀ u v w : G, cyclicSum (fun x y z ↦ ω (bracket x y) z) u v w = 0

theorem isSymplecticCocycle_def :
    IsSymplecticCocycle bracket ω =
      ∀ u v w : G, cyclicSum (fun x y z ↦ ω (bracket x y) z) u v w = 0 := rfl

@[simp, grind =] theorem isSymplecticCocycle_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} :
    IsSymplecticCocycle bracket ω ↔
      ∀ u v w : G, ω (bracket u v) w + ω (bracket v w) u + ω (bracket w u) v = 0 := Iff.rfl

def IsSymplecticLieAlgebra : Prop :=
  IsLieBracket bracket ∧ ω.IsAlt ∧ ω.Nondegenerate ∧ IsSymplecticCocycle bracket ω

theorem isSymplecticLieAlgebra_def :
    IsSymplecticLieAlgebra bracket ω =
      (IsLieBracket bracket ∧ ω.IsAlt ∧ ω.Nondegenerate ∧
        IsSymplecticCocycle bracket ω) := rfl

theorem isSymplecticLieAlgebra_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} :
    IsSymplecticLieAlgebra bracket ω ↔
      IsLieBracket bracket ∧ ω.IsAlt ∧ ω.Nondegenerate ∧
        IsSymplecticCocycle bracket ω := Iff.rfl

def IsChuProduct (mul : G →ₗ[R] G →ₗ[R] G) : Prop :=
  ∀ u v w : G, ω (mul u v) w = -ω v (bracket u w)

theorem isChuProduct_def (mul : G →ₗ[R] G →ₗ[R] G) :
    IsChuProduct bracket ω mul = ∀ u v w : G, ω (mul u v) w = -ω v (bracket u w) := rfl

@[simp, grind =] theorem isChuProduct_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} {mul : G →ₗ[R] G →ₗ[R] G} :
    IsChuProduct bracket ω mul ↔ ∀ u v w : G, ω (mul u v) w = -ω v (bracket u w) := Iff.rfl

variable {bracket ω}

theorem IsChuProduct.eq_of_separatingLeft (hωsep : ω.SeparatingLeft)
    {mul₁ mul₂ : G →ₗ[R] G →ₗ[R] G} (h₁ : IsChuProduct bracket ω mul₁)
    (h₂ : IsChuProduct bracket ω mul₂) : mul₁ = mul₂ := by
  ext u v
  refine sub_eq_zero.mp (hωsep (mul₁ u v - mul₂ u v) fun w ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, h₁ u v w, h₂ u v w, sub_self]

theorem IsChuProduct.commBracket_eq (hself : ∀ u : G, bracket u u = 0) (hωa : ω.IsAlt)
    (hωsep : ω.SeparatingLeft) (hωc : IsSymplecticCocycle bracket ω)
    {mul : G →ₗ[R] G →ₗ[R] G} (hchu : IsChuProduct bracket ω mul) :
    commBracket mul = bracket := by
  ext u v
  refine sub_eq_zero.mp (hωsep (commBracket mul u v - bracket u v) fun w ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, commBracket_apply]
  rw [hchu u v w, hchu v u w]
  have h1 : -ω v (bracket u w) = ω (bracket u w) v := hωa.neg_eq v (bracket u w)
  have h2 : ω u (bracket v w) = -ω (bracket v w) u := (hωa.neg_eq (bracket v w) u).symm
  have h3 : ω (bracket u w) v = -ω (bracket w u) v := by
    rw [bracket_skew_of_self hself w u, map_neg, LinearMap.neg_apply]
  rw [h1, sub_neg_eq_add, h2, h3]
  have hsum :
      -ω (bracket w u) v + -ω (bracket v w) u - ω (bracket u v) w =
        -(ω (bracket u v) w + ω (bracket v w) u + ω (bracket w u) v) := by abel
  rw [hsum, isSymplecticCocycle_iff.mp hωc u v w, neg_zero]

theorem IsChuProduct.isLeftSymmetric (hlie : IsLieBracket bracket) (hωa : ω.IsAlt)
    (hωsep : ω.SeparatingLeft) (hωc : IsSymplecticCocycle bracket ω)
    {mul : G →ₗ[R] G →ₗ[R] G} (hchu : IsChuProduct bracket ω mul) :
    IsLeftSymmetric mul := by
  have hcomm : commBracket mul = bracket := hchu.commBracket_eq hlie.1 hωa hωsep hωc
  rw [isLeftSymmetric_iff_algCurvature_eq_zero]
  intro u v; ext w
  refine hωsep (algCurvature mul u v w) fun z ↦ ?_
  have hcurv :
      algCurvature mul u v w = mul u (mul v w) - mul v (mul u w) - mul (bracket u v) w := by
    rw [algCurvature_apply, ← hcomm, commBracket_apply]
  rw [hcurv, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    hchu u (mul v w) z, hchu v w (bracket u z), hchu v (mul u w) z, hchu u w (bracket v z),
    hchu (bracket u v) w z]
  have hjac :
      bracket u (bracket v z) - bracket v (bracket u z) - bracket (bracket u v) z = 0 := by
    have hj := (isLieBracket_iff.mp hlie).2 u v z
    rw [hlie.skew u z, hlie.skew (bracket u v) z, map_neg] at hj; rw [← hj]; abel
  have hlin :
      ω w (bracket u (bracket v z)) - ω w (bracket v (bracket u z)) -
          ω w (bracket (bracket u v) z) =
        ω w (bracket u (bracket v z) - bracket v (bracket u z) - bracket (bracket u v) z) := by
    simp only [map_sub]
  have hzero :
      - -ω w (bracket v (bracket u z)) - - -ω w (bracket u (bracket v z)) -
          -ω w (bracket (bracket u v) z) =
        -(ω w (bracket u (bracket v z)) - ω w (bracket v (bracket u z)) -
          ω w (bracket (bracket u v) z)) := by abel
  rw [hzero, hlin, hjac, map_zero, neg_zero]

theorem IsChuProduct.apply_bracket_eq_neg_apply_mul (hωa : ω.IsAlt)
    {mul : G →ₗ[R] G →ₗ[R] G} (hchu : IsChuProduct bracket ω mul) (u v w : G) :
    ω (bracket u v) w = -ω v (mul u w) := by
  calc
    ω (bracket u v) w = -ω w (bracket u v) := (hωa.neg_eq w (bracket u v)).symm
    _ = ω (mul u w) v := (hchu u w v).symm
    _ = -ω v (mul u w) := (hωa.neg_eq v (mul u w)).symm

theorem IsChuProduct.coadjoint_intertwine (hωa : ω.IsAlt) {mul : G →ₗ[R] G →ₗ[R] G}
    (hchu : IsChuProduct bracket ω mul) (u : G) :
    (ω : G →ₗ[R] Module.Dual R G) ∘ₗ bracket u =
      dualLieRepr mul u ∘ₗ (ω : G →ₗ[R] Module.Dual R G) := by
  ext v w
  simp only [LinearMap.comp_apply, dualLieRepr_apply_apply]
  exact hchu.apply_bracket_eq_neg_apply_mul hωa u v w

variable (bracket ω)

def chuDual : G →ₗ[R] G →ₗ[R] Module.Dual R G where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ -ω v (bracket u w)
          map_add' := fun _ _ ↦ by simp only [map_add, neg_add]
          map_smul' := fun _ _ ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_neg] }
      map_add' := fun _ _ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, neg_add]
      map_smul' := fun _ _ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          smul_eq_mul, RingHom.id_apply, mul_neg] }
  map_add' _ _ := by
    ext v w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, neg_add]
  map_smul' _ _ := by
    ext v w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      smul_eq_mul, RingHom.id_apply, mul_neg]

@[simp, grind =] theorem chuDual_apply (u v w : G) :
    chuDual bracket ω u v w = -ω v (bracket u w) := rfl

def chuProduct (flatEquiv : G ≃ₗ[R] Module.Dual R G) : G →ₗ[R] G →ₗ[R] G :=
  (chuDual bracket ω).compr₂ flatEquiv.symm.toLinearMap

theorem chuProduct_def (flatEquiv : G ≃ₗ[R] Module.Dual R G) :
    chuProduct bracket ω flatEquiv =
      (chuDual bracket ω).compr₂ flatEquiv.symm.toLinearMap := rfl

@[simp, grind =] theorem chuProduct_apply (flatEquiv : G ≃ₗ[R] Module.Dual R G) (u v : G) :
    chuProduct bracket ω flatEquiv u v = flatEquiv.symm (chuDual bracket ω u v) := rfl

theorem isChuProduct_chuProduct (flatEquiv : G ≃ₗ[R] Module.Dual R G)
    (hflat : ∀ x y : G, flatEquiv x y = ω x y) :
    IsChuProduct bracket ω (chuProduct bracket ω flatEquiv) := by
  intro u v w
  rw [chuProduct_apply, ← hflat, flatEquiv.apply_symm_apply, chuDual_apply]

def IsInvariantBilinForm (mul : G →ₗ[R] G →ₗ[R] G) (B : LinearMap.BilinForm R G) : Prop :=
  ∀ u v w : G, B (mul u v) w + B v (mul u w) = 0

theorem isInvariantBilinForm_def (mul : G →ₗ[R] G →ₗ[R] G) (B : LinearMap.BilinForm R G) :
    IsInvariantBilinForm mul B = ∀ u v w : G, B (mul u v) w + B v (mul u w) = 0 := rfl

@[simp, grind =] theorem isInvariantBilinForm_iff {mul : G →ₗ[R] G →ₗ[R] G}
    {B : LinearMap.BilinForm R G} :
    IsInvariantBilinForm mul B ↔ ∀ u v w : G, B (mul u v) w + B v (mul u w) = 0 := Iff.rfl

def IsSymplecticLeftSymmetric (mul : G →ₗ[R] G →ₗ[R] G)
    (ω : LinearMap.BilinForm R G) : Prop :=
  IsLeftSymmetric mul ∧ ω.IsAlt ∧ ω.Nondegenerate ∧ IsInvariantBilinForm mul ω

theorem isSymplecticLeftSymmetric_def (mul : G →ₗ[R] G →ₗ[R] G)
    (ω : LinearMap.BilinForm R G) :
    IsSymplecticLeftSymmetric mul ω =
      (IsLeftSymmetric mul ∧ ω.IsAlt ∧ ω.Nondegenerate ∧ IsInvariantBilinForm mul ω) := rfl

theorem isSymplecticLeftSymmetric_iff {mul : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} :
    IsSymplecticLeftSymmetric mul ω ↔
      IsLeftSymmetric mul ∧ ω.IsAlt ∧ ω.Nondegenerate ∧
        IsInvariantBilinForm mul ω := Iff.rfl

theorem IsSymplecticLeftSymmetric.isSymplecticLieAlgebra {mul : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} (h : IsSymplecticLeftSymmetric mul ω) :
    IsSymplecticLieAlgebra (commBracket mul) ω := by
  refine ⟨h.1.isLieAdmissible.isLieBracket_commBracket, h.2.1, h.2.2.1, ?_⟩
  intro u v w
  simp only [cyclicSum_apply, commBracket_apply, map_sub, LinearMap.sub_apply]
  have h1 : ω (mul u v) w + ω v (mul u w) = 0 := h.2.2.2 u v w
  have h2 : ω (mul v w) u + ω w (mul v u) = 0 := h.2.2.2 v w u
  have h3 : ω (mul w u) v + ω u (mul w v) = 0 := h.2.2.2 w u v
  have hs1 : ω (mul u w) v = -ω v (mul u w) := (h.2.1.neg_eq v (mul u w)).symm
  have hs2 : ω (mul v u) w = -ω w (mul v u) := (h.2.1.neg_eq w (mul v u)).symm
  have hs3 : ω (mul w v) u = -ω u (mul w v) := (h.2.1.neg_eq u (mul w v)).symm
  rw [hs1, hs2, hs3]
  have hrearr :
      ω (mul u v) w - -ω w (mul v u) + (ω (mul v w) u - -ω u (mul w v)) +
          (ω (mul w u) v - -ω v (mul u w)) =
        (ω (mul u v) w + ω v (mul u w)) + (ω (mul v w) u + ω w (mul v u)) +
          (ω (mul w u) v + ω u (mul w v)) := by abel
  rw [hrearr, h1, h2, h3, add_zero, add_zero]

theorem IsSymplecticLeftSymmetric.apply_mul_add_apply_commBracket {mul : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} (h : IsSymplecticLeftSymmetric mul ω) (u v w : G) :
    ω (mul u v) w + ω v (commBracket mul u w) = -ω v (mul w u) := by
  have hinv := h.2.2.2 u v w
  rw [commBracket_apply, map_sub, eq_neg_of_add_eq_zero_left hinv]; abel

theorem IsSymplecticLeftSymmetric.isChuProduct {mul : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} (h : IsSymplecticLeftSymmetric mul ω) :
    IsChuProduct (commBracket mul) ω mul ↔ mul = 0 := by
  refine ⟨fun hchu ↦ ?_, fun h0 ↦ ?_⟩
  · ext w u
    refine h.2.2.1.2 (mul w u) fun v ↦ ?_
    have h1 := h.apply_mul_add_apply_commBracket u v w
    rw [hchu u v w, neg_add_cancel] at h1
    exact neg_eq_zero.mp h1.symm
  · subst h0; intro u v w; simp [commBracket_apply]

theorem IsSymplecticLeftSymmetric.apply_sub_chuProduct {mul a : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} (h : IsSymplecticLeftSymmetric mul ω)
    (ha : IsChuProduct (commBracket mul) ω a) (u v w : G) :
    ω (mul u v - a u v) w = -ω v (mul w u) := by
  rw [map_sub, LinearMap.sub_apply, ha u v w, sub_neg_eq_add]
  exact h.apply_mul_add_apply_commBracket u v w
end SymplecticLieAndChu

section SymplecticFiniteDim
variable {K G : Type*} [Field K] [AddCommGroup G] [Module K G] [FiniteDimensional K G]

theorem existsUnique_isChuProduct (bracket : G →ₗ[K] G →ₗ[K] G)
    {ω : LinearMap.BilinForm K G} (hω : ω.Nondegenerate) :
    ∃! mul : G →ₗ[K] G →ₗ[K] G, IsChuProduct bracket ω mul := by
  refine ⟨chuProduct bracket ω (ω.toDual hω),
    isChuProduct_chuProduct bracket ω (ω.toDual hω) (fun _ _ ↦ rfl), ?_⟩
  intro mul hmul
  exact hmul.eq_of_separatingLeft hω.1
    (isChuProduct_chuProduct bracket ω (ω.toDual hω) (fun _ _ ↦ rfl))
end SymplecticFiniteDim

theorem _root_.LieAlgebra.isLieBracket_lieBracket (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsLieBracket (LieAlgebra.lieBracket R L) :=
  ⟨LieAlgebra.lieBracket_self R L, fun u v w ↦ LieAlgebra.lieBracket_jacobi R L u v w⟩

section LieAlgebraBridges
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem isSymplecticCocycle_lieBracket_iff (ω : LinearMap.BilinForm R L) :
    IsSymplecticCocycle (LieAlgebra.lieBracket R L) ω ↔ ω.IsLieTwoCocycle := by
  simp only [isSymplecticCocycle_iff, LinearMap.BilinForm.isLieTwoCocycle_iff,
    LieAlgebra.lieBracket_apply]

theorem isSymplecticLieAlgebra_lieBracket_iff (ω : LinearMap.BilinForm R L) :
    IsSymplecticLieAlgebra (LieAlgebra.lieBracket R L) ω ↔
      ω.IsAlt ∧ ω.Nondegenerate ∧ ω.IsLieTwoCocycle := by
  simp only [isSymplecticLieAlgebra_iff, isSymplecticCocycle_lieBracket_iff,
    LieAlgebra.isLieBracket_lieBracket, true_and]

theorem isPseudoRiemannianLieAlgebra_lieBracket_iff (g : LinearMap.BilinForm R L) :
    IsPseudoRiemannianLieAlgebra (LieAlgebra.lieBracket R L) g ↔
      g.IsSymm ∧ g.Nondegenerate := by
  simp only [isPseudoRiemannianLieAlgebra_iff, LieAlgebra.isLieBracket_lieBracket, true_and]

theorem isLeviCivitaProduct_lieBracket_of_sub_eq_lie {g : LinearMap.BilinForm R L} (hg : g.IsSymm)
    {conn : L →ₗ[R] L →ₗ[R] L} (hlie : ∀ x y : L, conn x y - conn y x = ⁅x, y⁆)
    (hskew : ∀ x y z : L, g (conn x y) z + g y (conn x z) = 0) :
    IsLeviCivitaProduct (LieAlgebra.lieBracket R L) g conn :=
  fun x y z ↦ LinearMap.BilinForm.two_nsmul_apply_leftMul_eq_koszul hg hlie hskew x y z
end LieAlgebraBridges

section Witnesses
variable (R : Type*) [CommRing R]

def stdComplexEnd : Module.End R (R × R) where
  toFun p := (-p.2, p.1)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem stdComplexEnd_apply (p : R × R) : stdComplexEnd R p = (-p.2, p.1) := rfl

def stdParaComplexEnd : Module.End R (R × R) where
  toFun p := (p.1, -p.2)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

@[simp, grind =]
theorem stdParaComplexEnd_apply (p : R × R) : stdParaComplexEnd R p = (p.1, -p.2) := rfl

def stdHyperbolicForm : LinearMap.BilinForm R (R × R) where
  toFun p :=
    { toFun := fun q ↦ p.1 * q.2 + p.2 * q.1
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem stdHyperbolicForm_apply (p q : R × R) :
    stdHyperbolicForm R p q = p.1 * q.2 + p.2 * q.1 := rfl

def stdSymplecticForm : LinearMap.BilinForm R (R × R) where
  toFun p :=
    { toFun := fun q ↦ p.1 * q.2 - p.2 * q.1
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem stdSymplecticForm_apply (p q : R × R) :
    stdSymplecticForm R p q = p.1 * q.2 - p.2 * q.1 := rfl

def stdAbelianSympLSAMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun p :=
    { toFun := fun q ↦ (p.2 * q.2, 0)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc]

@[simp, grind =] theorem stdAbelianSympLSAMul_apply (p q : R × R) :
    stdAbelianSympLSAMul R p q = (p.2 * q.2, 0) := rfl

theorem isSymm_stdHyperbolicForm : (stdHyperbolicForm R).IsSymm :=
  ⟨fun _ _ ↦ by simp only [stdHyperbolicForm_apply]; ring⟩

theorem nondegenerate_stdHyperbolicForm : (stdHyperbolicForm R).Nondegenerate :=
  ⟨fun p hp ↦ Prod.ext (by simpa using hp (0, 1)) (by simpa using hp (1, 0)),
   fun q hq ↦ Prod.ext (by simpa using hq (0, 1)) (by simpa using hq (1, 0))⟩

theorem isAlt_stdSymplecticForm : (stdSymplecticForm R).IsAlt :=
  fun _ ↦ by simp only [stdSymplecticForm_apply]; ring

theorem nondegenerate_stdSymplecticForm : (stdSymplecticForm R).Nondegenerate :=
  ⟨fun p hp ↦ Prod.ext (by simpa using hp (0, 1)) (neg_eq_zero.mp (by simpa using hp (1, 0))),
   fun q hq ↦ Prod.ext (neg_eq_zero.mp (by simpa using hq (0, 1))) (by simpa using hq (1, 0))⟩

theorem stdComplexProductWitness [Nontrivial R] :
    IsAbelianComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdComplexEnd R) ∧
      IsAbelianParaComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdParaComplexEnd R) ∧
      IsComplexProductLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdComplexEnd R) (stdParaComplexEnd R) ∧
      ¬ IsComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) 0 ∧
      ¬ IsParaComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) 0 := by
  have hJ2 : stdComplexEnd R ∘ₗ stdComplexEnd R = -LinearMap.id :=
    LinearMap.ext fun p ↦ by ext <;> simp
  have hK2 : stdParaComplexEnd R ∘ₗ stdParaComplexEnd R = LinearMap.id :=
    LinearMap.ext fun p ↦ by ext <;> simp
  have hKJ :
      stdParaComplexEnd R ∘ₗ stdComplexEnd R = -(stdComplexEnd R ∘ₗ stdParaComplexEnd R) :=
    LinearMap.ext fun p ↦ by ext <;> simp
  have hJ : IsAbelianComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
      (stdComplexEnd R) := isComplexLieStructure_of_abelian hJ2 (fun _ _ ↦ rfl)
  have hK : IsAbelianParaComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
      (stdParaComplexEnd R) :=
    isParaComplexLieStructure_of_abelian hK2
      ⟨(eigenspaceEquivOfAnticomm hJ2 hKJ).symm⟩ (fun _ _ ↦ by simp)
  refine ⟨hJ, hK, ⟨hJ.1, hK.1, hKJ⟩, ?_, ?_⟩
  · intro h
    have h0 := congrArg Prod.fst (LinearMap.congr_fun h.1 (1, 0))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.id_apply,
      Prod.fst_zero, Prod.fst_neg] at h0
    exact one_ne_zero (neg_eq_zero.mp h0.symm)
  · intro h
    have h0 := congrArg Prod.fst (LinearMap.congr_fun h.1 (1, 0))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.id_apply, Prod.fst_zero] at h0
    exact zero_ne_one h0

theorem stdPseudoRiemannianWitness [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    IsFlatPseudoRiemannianLieAlgebra (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdHyperbolicForm R) 0 ∧
      ¬ IsPseudoRiemannianLieAlgebra (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) 0 ∧
      ¬ IsLieBracket (nonAssocLeftSymmMul R) ∧
      ¬ IsLeviCivitaProduct (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdHyperbolicForm R) (nonAssocLeftSymmMul R) := by
  refine ⟨⟨⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, isSymm_stdHyperbolicForm R,
      nondegenerate_stdHyperbolicForm R⟩, fun _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩,
    fun h ↦ LinearMap.BilinForm.not_nondegenerate_zero R (R × R) h.2.2, ?_, ?_⟩
  · intro h
    have hself := congrArg Prod.snd (h.1 (1, 1))
    simp only [nonAssocLeftSymmMul_apply, mul_one, Prod.snd_zero] at hself
    exact one_ne_zero hself
  · intro h
    have hlc := h (1, 0) (0, 1) (1, 0)
    simp only [nonAssocLeftSymmMul_apply, stdHyperbolicForm_apply, LinearMap.zero_apply,
      koszulForm_apply, mul_one, mul_zero, add_zero, zero_add] at hlc
    exact h2 (by simpa [two_nsmul, two_mul] using hlc)

theorem stdSymplecticLeftSymmetricWitness [Nontrivial R] :
    stdAbelianSympLSAMul R ≠ 0 ∧
      IsSymplecticLeftSymmetric (stdAbelianSympLSAMul R) (stdSymplecticForm R) ∧
      IsSymplecticLieAlgebra (commBracket (stdAbelianSympLSAMul R)) (stdSymplecticForm R) ∧
      IsChuProduct (commBracket (stdAbelianSympLSAMul R)) (stdSymplecticForm R) 0 ∧
      ¬ IsChuProduct (commBracket (stdAbelianSympLSAMul R)) (stdSymplecticForm R)
        (stdAbelianSympLSAMul R) ∧
      ¬ IsSymplecticLieAlgebra (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) 0 ∧
      ¬ IsSymplecticLeftSymmetric (nonAssocLeftSymmMul R) (stdSymplecticForm R) := by
  have hne : stdAbelianSympLSAMul R ≠ 0 := fun h ↦ by
    have h1 := congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (0, 1)) (0, 1))
    simp only [stdAbelianSympLSAMul_apply, mul_one, LinearMap.zero_apply, Prod.fst_zero] at h1
    exact one_ne_zero h1
  have hslsa : IsSymplecticLeftSymmetric (stdAbelianSympLSAMul R) (stdSymplecticForm R) := by
    refine ⟨fun u v w ↦ by ext <;> simp [mulAssociator_apply], isAlt_stdSymplecticForm R,
      nondegenerate_stdSymplecticForm R, fun u v w ↦ ?_⟩
    simp only [stdAbelianSympLSAMul_apply, stdSymplecticForm_apply]; ring
  have hcomm0 : commBracket (stdAbelianSympLSAMul R) = 0 :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by ext <;> simp [commBracket_apply, mul_comm]
  refine ⟨hne, hslsa, hslsa.isSymplecticLieAlgebra, fun u v w ↦ by simp [hcomm0],
    fun hchu ↦ hne (hslsa.isChuProduct.mp hchu),
    fun h ↦ LinearMap.BilinForm.not_nondegenerate_zero R (R × R) h.2.2.1, fun h ↦ ?_⟩
  have hinv := h.2.2.2 (1, 0) (1, 0) (0, 1)
  simp only [nonAssocLeftSymmMul_apply, stdSymplecticForm_apply, mul_zero, mul_one, sub_zero,
    zero_add] at hinv
  exact one_ne_zero hinv
end Witnesses

end LinearMap
