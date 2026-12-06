/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Analysis/CStarAlgebra/QuasiLocalSpinExt.lean).
Modifications: rewrote `PaperLib.*` / `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`
(retained Lean 4.36 `module` headers verbatim).
-/

module

public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.Analysis.CStarAlgebra.Action.KMS.Basic
public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import TauCeti.Analysis.CStarAlgebra.Action.KMS.Dense

/-! Quasi-Local $C^*$-Algebra of a Quantum Spin System and Lifted Finite-Volume Gibbs States — Constructs the canonical quasi-local $C^*$-algebra. -/

@[expose] public section
noncomputable section

open Complex Matrix NormedSpace TauCeti.QuantumSpin UniformSpace
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace CStarAlgebra

universe u v

section InclusionIsometry

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S]

theorem quantumSpinInclusion_isometry {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    Isometry (inclusion (R := ℂ) (S := S) h) :=
  NonUnitalStarAlgHom.isometry (inclusion (R := ℂ) (S := S) h) (inclusion_injective h)

theorem norm_quantumSpinInclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) : ‖inclusion h x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (inclusion (R := ℂ) (S := S) h) (inclusion_injective h) x

end InclusionIsometry

section AlgebraicLocalSpin

local instance instDirectedSystemQuantumSpinInclusion
    {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] :
    DirectedSystem (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
      (fun _ _ h ↦ ⇑(inclusion (R := ℂ) (S := S) h)) where
  map_self _ x := by simp
  map_map _ _ _ h₁ h₂ x := inclusion_inclusion h₁ h₂ x

def LocalSpinAlgebra (L : Type u) (S : Type v) [DecidableEq L] [Fintype S] [DecidableEq S] :
    Type (max u v) :=
  DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h)

namespace LocalSpinAlgebra

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

instance instRing : Ring (LocalSpinAlgebra L S) :=
  inferInstanceAs <| Ring
    (DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
      (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h))

instance instAlgebra : Algebra ℂ (LocalSpinAlgebra L S) :=
  inferInstanceAs <| Algebra ℂ
    (DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
      (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h))

instance instStarRing : StarRing (LocalSpinAlgebra L S) :=
  inferInstanceAs <| StarRing
    (DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
      (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h))

instance instStarModule : StarModule ℂ (LocalSpinAlgebra L S) :=
  inferInstanceAs <| StarModule ℂ
    (DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
      (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h))

def ofLocal (Λ : Finset L) : Matrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] LocalSpinAlgebra L S where
  __ := DirectLimit.Algebra.of (fun Γ : Finset L ↦ Matrix (Γ → S) (Γ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h) Λ
  map_star' _ := rfl

lemma ofLocal_def (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ofLocal (L := L) (S := S) Λ x =
      (⟦⟨Λ, x⟩⟧ : DirectLimit (fun Γ : Finset L ↦ Matrix (Γ → S) (Γ → S) ℂ)
        (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h)) :=
  rfl

@[simp, grind =]
theorem ofLocal_inclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ofLocal Λ' (inclusion h x) = ofLocal Λ x :=
  DirectLimit.Algebra.of_f (G := fun Γ : Finset L ↦ Matrix (Γ → S) (Γ → S) ℂ)
    (f := fun _ _ h' ↦ inclusion (R := ℂ) (S := S) h') h x

@[elab_as_elim]
protected theorem induction {P : LocalSpinAlgebra L S → Prop}
    (ih : ∀ (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ), P (ofLocal Λ x))
    (a : LocalSpinAlgebra L S) : P a :=
  DirectLimit.induction _ ih a

@[elab_as_elim]
protected theorem induction₂ {P : LocalSpinAlgebra L S → LocalSpinAlgebra L S → Prop}
    (ih : ∀ (Λ : Finset L) (x y : Matrix (Λ → S) (Λ → S) ℂ), P (ofLocal Λ x) (ofLocal Λ y))
    (a b : LocalSpinAlgebra L S) : P a b :=
  DirectLimit.induction₂ _ ih a b

theorem exists_ofLocal (x : LocalSpinAlgebra L S) :
    ∃ (Λ : Finset L) (a : Matrix (Λ → S) (Λ → S) ℂ), x = ofLocal Λ a :=
  DirectLimit.exists_eq_mk (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h) x

theorem exists_ofLocal_of_subset (Λ₀ : Finset L) (x : LocalSpinAlgebra L S) :
    ∃ (Λ : Finset L) (_ : Λ₀ ⊆ Λ) (a : Matrix (Λ → S) (Λ → S) ℂ), x = ofLocal Λ a := by
  obtain ⟨Γ, a, rfl⟩ := exists_ofLocal x
  exact ⟨Λ₀ ∪ Γ, Finset.subset_union_left, inclusion Finset.subset_union_right a,
    (ofLocal_inclusion Finset.subset_union_right a).symm⟩

theorem exists_ofLocal₂ (x y : LocalSpinAlgebra L S) :
    ∃ (Λ : Finset L) (a b : Matrix (Λ → S) (Λ → S) ℂ), x = ofLocal Λ a ∧ y = ofLocal Λ b :=
  DirectLimit.exists_eq_mk₂ (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h) x y

theorem commute_ofLocal {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂)
    (x : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) (y : Matrix (Λ₂ → S) (Λ₂ → S) ℂ) :
    Commute (ofLocal Λ₁ x) (ofLocal Λ₂ y) := by
  rw [← ofLocal_inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) x,
    ← ofLocal_inclusion (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) y]
  exact (commute_inclusion_inclusion Finset.subset_union_left
    Finset.subset_union_right hd x y).map (ofLocal (Λ₁ ∪ Λ₂))

def liftLinear {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →ₗ[ℂ] E)
    (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
      φ Λ' (inclusion h x) = φ Λ x) :
    LocalSpinAlgebra L S →ₗ[ℂ] E where
  toFun := DirectLimit.lift (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h)
    (fun Λ x ↦ φ Λ x) fun _ _ h x ↦ (hcompat h x).symm
  map_add' := LocalSpinAlgebra.induction₂ fun Λ a b ↦ by
    rw [← map_add (ofLocal Λ)]; exact map_add (φ Λ) a b
  map_smul' c := LocalSpinAlgebra.induction fun Λ a ↦ by
    rw [← map_smul (ofLocal Λ)]; exact map_smul (φ Λ) c a

@[simp]
theorem liftLinear_ofLocal {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →ₗ[ℂ] E)
    (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
      φ Λ' (inclusion h x) = φ Λ x)
    (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    liftLinear φ hcompat (ofLocal Λ x) = φ Λ x :=
  rfl

section Normed

variable [Nonempty S]

theorem ofLocal_eq_ofLocal_iff {Λ₁ Λ₂ : Finset L} (a₁ : Matrix (Λ₁ → S) (Λ₁ → S) ℂ)
    (a₂ : Matrix (Λ₂ → S) (Λ₂ → S) ℂ) :
    ofLocal Λ₁ a₁ = ofLocal Λ₂ a₂ ↔
      inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) a₁ =
        inclusion (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) a₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ofLocal_inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) a₁,
      ← ofLocal_inclusion (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) a₂] at h
    exact DirectLimit.mk_injective (f := fun _ _ h' ↦ inclusion (R := ℂ) (S := S) h')
      (fun _ _ h' ↦ inclusion_injective (R := ℂ) (S := S) h') (Λ₁ ∪ Λ₂) h
  · rw [← ofLocal_inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) a₁, h,
      ofLocal_inclusion]

def addGroupNorm : AddGroupNorm (LocalSpinAlgebra L S) where
  toFun := DirectLimit.lift (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h)
    (fun _ x ↦ ‖x‖) fun _ _ h x ↦ (norm_quantumSpinInclusion h x).symm
  map_zero' := by rw [← map_zero (ofLocal (L := L) (S := S) ∅)]; exact norm_zero
  add_le' := LocalSpinAlgebra.induction₂ fun Λ a b ↦ by
    rw [← map_add (ofLocal Λ)]; exact norm_add_le a b
  neg' := LocalSpinAlgebra.induction fun Λ a ↦ by
    rw [← map_neg (ofLocal Λ)]; exact norm_neg a
  eq_zero_of_map_eq_zero' := LocalSpinAlgebra.induction fun Λ a ha ↦ by
    have ha0 : a = 0 := norm_eq_zero.mp ha
    rw [ha0, map_zero]

instance instNormedAddCommGroup : NormedAddCommGroup (LocalSpinAlgebra L S) :=
  @AddGroupNorm.toNormedAddCommGroup (LocalSpinAlgebra L S) _ (addGroupNorm (L := L) (S := S))

@[simp, grind =]
theorem norm_ofLocal (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖ofLocal (L := L) (S := S) Λ x‖ = ‖x‖ :=
  rfl

instance instNormedRing : NormedRing (LocalSpinAlgebra L S) where
  __ : NormedAddCommGroup (LocalSpinAlgebra L S) := inferInstance
  __ : Ring (LocalSpinAlgebra L S) := inferInstance
  norm_mul_le := LocalSpinAlgebra.induction₂ fun Λ a b ↦ by
    rw [← map_mul (ofLocal Λ), norm_ofLocal, norm_ofLocal, norm_ofLocal]; exact norm_mul_le a b

instance instNormedSpace : NormedSpace ℂ (LocalSpinAlgebra L S) where
  __ : Module ℂ (LocalSpinAlgebra L S) := inferInstance
  norm_smul_le c := LocalSpinAlgebra.induction fun Λ a ↦ by
    rw [← map_smul (ofLocal Λ), norm_ofLocal, norm_ofLocal]; exact (norm_smul c a).le

instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul ℂ (LocalSpinAlgebra L S) where
  uniformContinuous_const_smul c :=
    (LipschitzWith.of_dist_le_mul (K := ‖c‖₊) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub]; exact norm_smul_le c (x - y)).uniformContinuous

instance instNormedStarGroup : NormedStarGroup (LocalSpinAlgebra L S) where
  norm_star_le := LocalSpinAlgebra.induction fun Λ a ↦ by
    rw [← map_star (ofLocal Λ), norm_ofLocal, norm_ofLocal]; exact (norm_star a).le

theorem norm_star_mul_self (x : LocalSpinAlgebra L S) : ‖star x * x‖ = ‖x‖ * ‖x‖ :=
  LocalSpinAlgebra.induction (fun Λ a ↦ by
    rw [← map_star (ofLocal Λ), ← map_mul (ofLocal Λ), norm_ofLocal, norm_ofLocal]
    exact CStarRing.norm_star_mul_self (x := a)) x

theorem isometry_ofLocal (Λ : Finset L) : Isometry (ofLocal (L := L) (S := S) Λ) :=
  AddMonoidHomClass.isometry_of_norm (ofLocal Λ) (norm_ofLocal Λ)

theorem injective_ofLocal (Λ : Finset L) : Function.Injective (ofLocal (L := L) (S := S) Λ) :=
  (isometry_ofLocal Λ).injective

end Normed

end LocalSpinAlgebra

end AlgebraicLocalSpin

section QuasiLocal

abbrev QuasiLocalSpinAlgebra (L : Type u) (S : Type v)
    [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S] : Type (max u v) :=
  UniformSpace.Completion (LocalSpinAlgebra L S)

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S]

instance instNormedAlgebraQuasiLocalSpinAlgebra : NormedAlgebra ℂ (QuasiLocalSpinAlgebra L S) where
  __ : Algebra ℂ (QuasiLocalSpinAlgebra L S) := inferInstance
  norm_smul_le := norm_smul_le

instance instCStarRingQuasiLocalSpinAlgebra : CStarRing (QuasiLocalSpinAlgebra L S) :=
  Completion.cstarRing fun x ↦ (LocalSpinAlgebra.norm_star_mul_self x).ge

instance instCStarAlgebraQuasiLocalSpinAlgebra : CStarAlgebra (QuasiLocalSpinAlgebra L S) where

instance instPartialOrderQuasiLocalSpinAlgebra : PartialOrder (QuasiLocalSpinAlgebra L S) :=
  CStarAlgebra.spectralOrder (QuasiLocalSpinAlgebra L S)

instance instStarOrderedRingQuasiLocalSpinAlgebra :
    StarOrderedRing (QuasiLocalSpinAlgebra L S) :=
  CStarAlgebra.spectralOrderedRing (QuasiLocalSpinAlgebra L S)

def embedLocalSpin (Λ : Finset L) :
    Matrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] QuasiLocalSpinAlgebra L S where
  toFun x := (LocalSpinAlgebra.ofLocal Λ x : QuasiLocalSpinAlgebra L S)
  map_one' := by rw [map_one]; exact Completion.coe_one (α := LocalSpinAlgebra L S)
  map_mul' _ _ := by rw [map_mul]; exact Completion.coe_mul _ _
  map_zero' := by rw [map_zero]; exact Completion.coe_zero (α := LocalSpinAlgebra L S)
  map_add' _ _ := by rw [map_add]; exact Completion.coe_add _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Completion.coe_smul, Completion.coe_one (α := LocalSpinAlgebra L S)]
  map_star' _ := by rw [map_star]; exact Completion.coe_star _

lemma embedLocalSpin_def (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    embedLocalSpin (L := L) (S := S) Λ x =
      (LocalSpinAlgebra.ofLocal Λ x : QuasiLocalSpinAlgebra L S) :=
  rfl

@[simp, grind =]
theorem embedLocalSpin_inclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    embedLocalSpin Λ' (inclusion h x) = embedLocalSpin Λ x :=
  congrArg ((↑) : LocalSpinAlgebra L S → QuasiLocalSpinAlgebra L S)
    (LocalSpinAlgebra.ofLocal_inclusion h x)

@[simp, grind =]
theorem norm_embedLocalSpin (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖embedLocalSpin (L := L) (S := S) Λ x‖ = ‖x‖ :=
  (Completion.norm_coe (LocalSpinAlgebra.ofLocal Λ x)).trans (LocalSpinAlgebra.norm_ofLocal Λ x)

theorem isometry_embedLocalSpin (Λ : Finset L) :
    Isometry (embedLocalSpin (L := L) (S := S) Λ) :=
  AddMonoidHomClass.isometry_of_norm (embedLocalSpin Λ) (norm_embedLocalSpin Λ)

theorem injective_embedLocalSpin (Λ : Finset L) :
    Function.Injective (embedLocalSpin (L := L) (S := S) Λ) :=
  (isometry_embedLocalSpin Λ).injective

theorem continuous_embedLocalSpin (Λ : Finset L) :
    Continuous (embedLocalSpin (L := L) (S := S) Λ) :=
  (isometry_embedLocalSpin Λ).continuous

instance instNontrivialQuasiLocalSpinAlgebra : Nontrivial (QuasiLocalSpinAlgebra L S) := by
  have : Nonempty ((∅ : Finset L) → S) := ⟨fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  exact one_ne_zero <| injective_embedLocalSpin (L := L) (S := S) ∅ (by simpa using h10)

theorem commute_embedLocalSpin {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂)
    (x : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) (y : Matrix (Λ₂ → S) (Λ₂ → S) ℂ) :
    Commute (embedLocalSpin Λ₁ x) (embedLocalSpin Λ₂ y) := by
  rw [← embedLocalSpin_inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) x,
    ← embedLocalSpin_inclusion (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) y]
  exact (commute_inclusion_inclusion Finset.subset_union_left
    Finset.subset_union_right hd x y).map (embedLocalSpin (Λ₁ ∪ Λ₂))

theorem dense_iUnion_range_embedLocalSpin :
    Dense (⋃ Λ : Finset L, Set.range (embedLocalSpin (L := L) (S := S) Λ)) := by
  have heq : (⋃ Λ : Finset L, Set.range (embedLocalSpin (L := L) (S := S) Λ)) =
      Set.range ((↑) : LocalSpinAlgebra L S → QuasiLocalSpinAlgebra L S) := Set.ext fun _ ↦ by
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨Λ, x, hx⟩ ↦ ⟨LocalSpinAlgebra.ofLocal Λ x, hx⟩,
      fun ⟨w, hw⟩ ↦ by obtain ⟨Λ, x, rfl⟩ := LocalSpinAlgebra.exists_ofLocal w; exact ⟨Λ, x, hw⟩⟩
  rw [heq]; exact Completion.denseRange_coe

theorem dense_iUnion_range_embedLocalSpin_of_subset (Λ₀ : Finset L) :
    Dense (⋃ Λ : {Λ : Finset L // Λ₀ ⊆ Λ}, Set.range (embedLocalSpin (L := L) (S := S) Λ.1)) := by
  have hsub : (⋃ Γ : Finset L, Set.range (embedLocalSpin (L := L) (S := S) Γ)) ⊆
      ⋃ Λ : {Λ : Finset L // Λ₀ ⊆ Λ}, Set.range (embedLocalSpin (L := L) (S := S) Λ.1) := by
    rintro _ ⟨_, ⟨Γ, rfl⟩, x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨Λ₀ ∪ Γ, Finset.subset_union_left⟩,
      inclusion Finset.subset_union_right x, embedLocalSpin_inclusion Finset.subset_union_right x⟩
  exact (dense_iUnion_range_embedLocalSpin (L := L) (S := S)).mono hsub

theorem quasiLocalSpin_clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : QuasiLocalSpinAlgebra L S →L[ℂ] E}
    (h : ∀ (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ),
      f (embedLocalSpin Λ x) = g (embedLocalSpin Λ x)) : f = g := by
  ext a
  refine congrFun (Continuous.ext_on (dense_iUnion_range_embedLocalSpin (L := L) (S := S))
    f.continuous g.continuous ?_) a
  rintro _ ⟨_, ⟨Λ, rfl⟩, x, rfl⟩; exact h Λ x

theorem quasiLocalSpin_starAlgHom_ext {B : Type*} [CStarAlgebra B]
    {f g : QuasiLocalSpinAlgebra L S →⋆ₐ[ℂ] B}
    (h : ∀ (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ),
      f (embedLocalSpin Λ x) = g (embedLocalSpin Λ x)) : f = g := by
  ext a
  refine congrFun (Continuous.ext_on (dense_iUnion_range_embedLocalSpin (L := L) (S := S))
    (map_continuous f) (map_continuous g) ?_) a
  rintro _ ⟨_, ⟨Λ, rfl⟩, x, rfl⟩; exact h Λ x

theorem embedLocalSpin_le_iff {Λ : Finset L} {x y : Matrix (Λ → S) (Λ → S) ℂ} :
    embedLocalSpin Λ x ≤ embedLocalSpin Λ y ↔ x ≤ y :=
  NonUnitalStarAlgHom.map_le_map_iff (embedLocalSpin (L := L) (S := S) Λ)
    (injective_embedLocalSpin Λ)

@[simp]
theorem embedLocalSpin_nonneg_iff {Λ : Finset L} {x : Matrix (Λ → S) (Λ → S) ℂ} :
    0 ≤ embedLocalSpin Λ x ↔ 0 ≤ x := by
  simpa only [map_zero] using embedLocalSpin_le_iff (L := L) (S := S) (Λ := Λ) (x := 0) (y := x)

theorem embedLocalSpin_posSemidef_iff {Λ : Finset L} {x : Matrix (Λ → S) (Λ → S) ℂ} :
    0 ≤ embedLocalSpin Λ x ↔ x.PosSemidef :=
  embedLocalSpin_nonneg_iff.trans Matrix.nonneg_iff_posSemidef

theorem embedLocalSpin_nonneg_of_posSemidef {Λ : Finset L} {x : Matrix (Λ → S) (Λ → S) ℂ}
    (hx : x.PosSemidef) : 0 ≤ embedLocalSpin Λ x :=
  embedLocalSpin_posSemidef_iff.mpr hx

theorem exp_embedLocalSpin (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    exp (embedLocalSpin (L := L) (S := S) Λ x) = embedLocalSpin Λ (exp x) :=
  (map_exp_of_mem_ball (𝕂 := ℂ) (embedLocalSpin Λ) (continuous_embedLocalSpin Λ) x
    (by simp [expSeries_radius_eq_top])).symm

end QuasiLocal

section Extension

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

private lemma opNorm_localState_eq_one {Λ : Finset L}
    (ω : Matrix (Λ → S) (Λ → S) ℂ →P[ℂ] ℂ) (h1 : ω 1 = 1) :
    ‖(ω : Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ)‖ = 1 :=
  Complex.ofReal_injective <| by
    rw [PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one, h1, Complex.ofReal_one]

private lemma norm_localState_apply_le
    (ω : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →P[ℂ] ℂ)
    (h1 : ∀ Λ : Finset L, ω Λ 1 = 1) (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖(ω Λ : Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ) x‖ ≤ 1 * ‖x‖ := by
  have hn := opNorm_localState_eq_one (ω Λ) (h1 Λ)
  simpa [hn] using (ω Λ : Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ).le_opNorm x

variable [Nonempty S]

section FunctionalExtension

variable (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ)
  (C : ℝ) (hC : 0 ≤ C)
  (hbdd : ∀ (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ), ‖φ Λ x‖ ≤ C * ‖x‖)
  (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
    φ Λ' (inclusion h x) = φ Λ x)

def extendLocalFunctional : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ :=
  let φ₀ : LocalSpinAlgebra L S →ₗ[ℂ] ℂ :=
    LocalSpinAlgebra.liftLinear (fun Λ ↦ (φ Λ).toLinearMap) hcompat
  have hlip : LipschitzWith ⟨C, hC⟩ φ₀ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact LocalSpinAlgebra.induction (fun Λ a ↦ by
        change ‖φ Λ a‖ ≤ C * ‖LocalSpinAlgebra.ofLocal Λ a‖
        rw [LocalSpinAlgebra.norm_ofLocal]
        exact hbdd Λ a) (x - y)
  ({ toLinearMap := φ₀, cont := hlip.continuous } : LocalSpinAlgebra L S →L[ℂ] ℂ).fromCompletion

@[simp]
theorem extendLocalFunctional_embedLocalSpin (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    extendLocalFunctional φ C hC hbdd hcompat (embedLocalSpin Λ x) = φ Λ x := by
  change ContinuousLinearMap.fromCompletion _ (LocalSpinAlgebra.ofLocal Λ x :
    QuasiLocalSpinAlgebra L S) = φ Λ x
  rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl

theorem norm_extendLocalFunctional_le :
    ‖extendLocalFunctional φ C hC hbdd hcompat‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun a ↦ ?_
  induction a using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    obtain ⟨Λ, x, rfl⟩ := LocalSpinAlgebra.exists_ofLocal u
    change ‖extendLocalFunctional φ C hC hbdd hcompat (embedLocalSpin Λ x)‖ ≤
      C * ‖embedLocalSpin Λ x‖
    rw [extendLocalFunctional_embedLocalSpin, norm_embedLocalSpin]
    exact hbdd Λ x

end FunctionalExtension

section StateExtension

variable (ω : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →P[ℂ] ℂ)
  (h1 : ∀ Λ : Finset L, ω Λ 1 = 1)
  (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
    ω Λ' (inclusion h x) = ω Λ x)

@[no_expose]
def extendLocalState : QuasiLocalSpinAlgebra L S →P[ℂ] ℂ :=
  let φ : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ :=
    extendLocalFunctional (fun Λ ↦ (ω Λ : Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ)) 1 zero_le_one
      (norm_localState_apply_le ω h1) hcompat
  have hφ1 : φ 1 = 1 := by
    have h1eq : (1 : QuasiLocalSpinAlgebra L S) = embedLocalSpin (∅ : Finset L) 1 :=
      (map_one (embedLocalSpin (L := L) (S := S) ∅)).symm
    rw [h1eq]
    exact (extendLocalFunctional_embedLocalSpin _ _ _ _ _ ∅ 1).trans (h1 ∅)
  have hnorm_eq : ‖φ‖ = 1 := by
    refine le_antisymm (norm_extendLocalFunctional_le _ _ _ _ _) ?_
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖φ 1‖ := by rw [hφ1]
      _ ≤ ‖φ‖ * ‖(1 : QuasiLocalSpinAlgebra L S)‖ := φ.le_opNorm 1
      _ = ‖φ‖ := by simp
  { toContinuousLinearMap := φ
    monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
      (by rw [hnorm_eq, hφ1]; simp) }

@[simp]
theorem extendLocalState_embedLocalSpin (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    extendLocalState ω h1 hcompat (embedLocalSpin Λ x) = ω Λ x :=
  extendLocalFunctional_embedLocalSpin (fun Γ ↦ (ω Γ : Matrix (Γ → S) (Γ → S) ℂ →L[ℂ] ℂ)) 1
    zero_le_one (norm_localState_apply_le ω h1) hcompat Λ x

@[simp]
theorem extendLocalState_one : extendLocalState ω h1 hcompat 1 = 1 := by
  rw [← map_one (embedLocalSpin (L := L) (S := S) ∅), extendLocalState_embedLocalSpin, h1 ∅]

theorem norm_extendLocalState :
    ‖(extendLocalState ω h1 hcompat : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ)‖ = 1 :=
  Complex.ofReal_injective <| by
    rw [PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one, extendLocalState_one,
      Complex.ofReal_one]

end StateExtension

end Extension

section GibbsKMS

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S]

private def gibbsLocalFamily (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) (Γ : Finset L) :
    Matrix (Γ → S) (Γ → S) ℂ →P[ℂ] ℂ :=
  .mk₀
    ((Φ.gibbsExtension β (Finset.subset_union_left (s₁ := Λ) (s₂ := Γ)) :
        Matrix ((Λ ∪ Γ : Finset L) → S) _ ℂ →L[ℂ] ℂ).comp
      (LinearMap.toContinuousLinearMap
        (inclusion (R := ℂ) (S := S) (Finset.subset_union_right (s₁ := Λ) (s₂ := Γ))).toLinearMap))
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      refine (Φ.gibbsExtension β _).map_nonneg ?_
      change 0 ≤ inclusion _ (star y * y)
      rw [map_mul, map_star]
      exact star_mul_self_nonneg _

private lemma gibbsLocalFamily_one (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) (Γ : Finset L) :
    gibbsLocalFamily Φ Λ β Γ 1 = 1 := by
  change Φ.gibbsExtension β Finset.subset_union_left (inclusion Finset.subset_union_right 1) = 1
  rw [map_one, Φ.gibbsExtension_one]

private lemma gibbsLocalFamily_compat (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ)
    {Γ Γ' : Finset L} (h : Γ ⊆ Γ') (x : Matrix (Γ → S) (Γ → S) ℂ) :
    gibbsLocalFamily Φ Λ β Γ' (inclusion h x) = gibbsLocalFamily Φ Λ β Γ x := by
  change Φ.gibbsExtension β Finset.subset_union_left
      (inclusion Finset.subset_union_right (inclusion h x)) =
    Φ.gibbsExtension β Finset.subset_union_left (inclusion Finset.subset_union_right x)
  have hsub : Λ ∪ Γ ⊆ Λ ∪ Γ' := Finset.union_subset_union_right h
  rw [inclusion_inclusion,
    ← inclusion_inclusion (Finset.subset_union_right (s₁ := Λ) (s₂ := Γ)) hsub]
  exact Φ.gibbsExtension_inclusion_of_subset β Finset.subset_union_left hsub _

@[no_expose]
def gibbsQuasiLocalState (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) :
    QuasiLocalSpinAlgebra L S →P[ℂ] ℂ :=
  extendLocalState (gibbsLocalFamily Φ Λ β) (gibbsLocalFamily_one Φ Λ β)
    (gibbsLocalFamily_compat Φ Λ β)

theorem gibbsQuasiLocalState_embedLocalSpin_of_subset
    (Φ : Interaction ℂ L S) {Λ Λ' : Finset L} (β : ℝ) (h : Λ ⊆ Λ')
    (x : Matrix (Λ' → S) (Λ' → S) ℂ) :
    gibbsQuasiLocalState Φ Λ β (embedLocalSpin Λ' x) = Φ.gibbsExtension β h x := by
  rw [gibbsQuasiLocalState, extendLocalState_embedLocalSpin]
  exact Φ.gibbsExtension_inclusion_of_subset β h Finset.subset_union_right x

theorem gibbsQuasiLocalState_embedLocalSpin (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ)
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    gibbsQuasiLocalState Φ Λ β (embedLocalSpin Λ x) =
      Matrix.gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β x := by
  rw [gibbsQuasiLocalState_embedLocalSpin_of_subset Φ β (Finset.Subset.refl Λ) x,
    Φ.gibbsExtension_self]

theorem gibbsQuasiLocalState_embedLocalSpin_of_supset
    (Φ : Interaction ℂ L S) {Γ Λ : Finset L} (β : ℝ) (h : Γ ⊆ Λ)
    (x : Matrix (Γ → S) (Γ → S) ℂ) :
    gibbsQuasiLocalState Φ Λ β (embedLocalSpin Γ x) =
      Matrix.gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β
        (inclusion h x) := by
  rw [← embedLocalSpin_inclusion h x, gibbsQuasiLocalState_embedLocalSpin]

@[simp]
theorem gibbsQuasiLocalState_one (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) :
    gibbsQuasiLocalState Φ Λ β 1 = 1 :=
  extendLocalState_one _ _ _

theorem norm_gibbsQuasiLocalState (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) :
    ‖(gibbsQuasiLocalState Φ Λ β : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ)‖ = 1 :=
  norm_extendLocalState _ _ _

def localSpinInnerAction (Φ : Interaction ℂ L S) (Λ : Finset L) :
    TauCeti.CStarAction (Multiplicative ℝ) (QuasiLocalSpinAlgebra L S) :=
  selfAdjoint.cstarAction
    ⟨embedLocalSpin Λ (Φ.localHamiltonian Λ),
      (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint.map (embedLocalSpin Λ)⟩

lemma localSpinInnerAction_def (Φ : Interaction ℂ L S) (Λ : Finset L) :
    localSpinInnerAction Φ Λ = selfAdjoint.cstarAction
      ⟨embedLocalSpin Λ (Φ.localHamiltonian Λ),
        (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint.map (embedLocalSpin Λ)⟩ :=
  rfl

theorem localSpinInnerAction_embedLocalSpin (Φ : Interaction ℂ L S)
    {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (t : Multiplicative ℝ) (x : Matrix (Λ' → S) (Λ' → S) ℂ) :
    localSpinInnerAction Φ Λ t (embedLocalSpin Λ' x) =
      embedLocalSpin Λ' (selfAdjoint.cstarAction
        ⟨inclusion h (Φ.localHamiltonian Λ),
          (Φ.isHermitian_inclusion_localHamiltonian h).isSelfAdjoint⟩ t x) := by
  simp only [localSpinInnerAction_def, selfAdjoint.cstarAction_apply]
  rw [← embedLocalSpin_inclusion h (Φ.localHamiltonian Λ),
    ← map_smul (embedLocalSpin Λ'), ← map_smul (embedLocalSpin Λ'),
    exp_embedLocalSpin, exp_embedLocalSpin, ← map_mul, ← map_mul]

theorem localSpinInnerAction_embedLocalSpin_self (Φ : Interaction ℂ L S)
    (Λ : Finset L) (t : Multiplicative ℝ) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    localSpinInnerAction Φ Λ t (embedLocalSpin Λ x) = embedLocalSpin Λ (Φ.localDynamics Λ t x) := by
  have h := localSpinInnerAction_embedLocalSpin Φ (Finset.Subset.refl Λ) t x
  simpa [Interaction.localDynamics_def] using h

theorem entireExtension_localSpinInnerAction_embedLocalSpin (Φ : Interaction ℂ L S)
    {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ' → S) (Λ' → S) ℂ) (z : ℂ) :
    (localSpinInnerAction Φ Λ).entireExtension (embedLocalSpin Λ' x) z =
      embedLocalSpin Λ' ((selfAdjoint.cstarAction
        ⟨inclusion h (Φ.localHamiltonian Λ),
          (Φ.isHermitian_inclusion_localHamiltonian h).isSelfAdjoint⟩).entireExtension x z) := by
  simp only [localSpinInnerAction_def, selfAdjoint.entireExtension_cstarAction]
  rw [← embedLocalSpin_inclusion h (Φ.localHamiltonian Λ),
    ← map_smul (embedLocalSpin Λ'), ← map_smul (embedLocalSpin Λ'),
    exp_embedLocalSpin, exp_embedLocalSpin, ← map_mul, ← map_mul]

theorem isKMSState_gibbsQuasiLocalState (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) :
    (localSpinInnerAction Φ Λ).IsKMSState β (gibbsQuasiLocalState Φ Λ β) := by
  let s : Set (QuasiLocalSpinAlgebra L S) :=
    ⋃ Λ' : {Λ' : Finset L // Λ ⊆ Λ'}, Set.range (embedLocalSpin (L := L) (S := S) Λ'.1)
  have hs : Dense s := dense_iUnion_range_embedLocalSpin_of_subset Λ
  have hinv : IsInvariant (fun t a ↦ localSpinInnerAction Φ Λ t a) s := by
    rintro t _ ⟨_, ⟨⟨Λ', hΛ'⟩, rfl⟩, x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨Λ', hΛ'⟩,
      selfAdjoint.cstarAction ⟨inclusion hΛ' (Φ.localHamiltonian Λ),
        (Φ.isHermitian_inclusion_localHamiltonian hΛ').isSelfAdjoint⟩ t x,
      (localSpinInnerAction_embedLocalSpin Φ hΛ' t x).symm⟩
  have hentire : ∀ b ∈ s, (localSpinInnerAction Φ Λ).IsEntireAnalytic b := fun b _ ↦
    selfAdjoint.isEntireAnalytic_cstarAction _ b
  rw [TauCeti.CStarAction.isKMSState_iff_of_dense hs hinv hentire]
  refine ⟨norm_gibbsQuasiLocalState Φ Λ β, ?_⟩
  rintro _ ⟨_, ⟨⟨Λ₁, h₁⟩, rfl⟩, x₁, rfl⟩ _ ⟨_, ⟨⟨Λ₂, h₂⟩, rfl⟩, x₂, rfl⟩
  let Λ' : Finset L := Λ₁ ∪ Λ₂
  have hΛ' : Λ ⊆ Λ' := h₁.trans Finset.subset_union_left
  let x : Matrix (Λ' → S) (Λ' → S) ℂ := inclusion Finset.subset_union_left x₁
  let y : Matrix (Λ' → S) (Λ' → S) ℂ := inclusion Finset.subset_union_right x₂
  have hx : embedLocalSpin Λ₁ x₁ = embedLocalSpin Λ' x :=
    (embedLocalSpin_inclusion Finset.subset_union_left x₁).symm
  have hy : embedLocalSpin Λ₂ x₂ = embedLocalSpin Λ' y :=
    (embedLocalSpin_inclusion Finset.subset_union_right x₂).symm
  rw [hx, hy, entireExtension_localSpinInnerAction_embedLocalSpin Φ hΛ' y (β * I),
    ← map_mul, ← map_mul, gibbsQuasiLocalState_embedLocalSpin_of_subset Φ β hΛ',
    gibbsQuasiLocalState_embedLocalSpin_of_subset Φ β hΛ']
  have hkms := (Φ.isKMSState_iff_eq_gibbsExtension β hΛ').mpr rfl
  exact hkms.apply_mul_entireExtension_mul_I x (selfAdjoint.isEntireAnalytic_cstarAction _ y)

end GibbsKMS

section ConcreteWitness

private def pauliXAt (n : ℕ) : Matrix (({n} : Finset ℕ) → Fin 2) (({n} : Finset ℕ) → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦ if σ ⟨n, Finset.mem_singleton_self n⟩ ≠ τ ⟨n, Finset.mem_singleton_self n⟩
    then 1 else 0

private def pauliZAt (n : ℕ) : Matrix (({n} : Finset ℕ) → Fin 2) (({n} : Finset ℕ) → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦
    if σ = τ then (if σ ⟨n, Finset.mem_singleton_self n⟩ = 0 then 1 else -1) else 0

private lemma isHermitian_pauliZAt (n : ℕ) : (pauliZAt n).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, pauliZAt, Matrix.of_apply]
  by_cases h : σ = τ
  · subst h; split_ifs <;> simp
  · have h' : τ ≠ σ := Ne.symm h; simp [h, h']

theorem nontrivial_quasiLocalSpinAlgebra_nat_finTwo :
    Nontrivial (QuasiLocalSpinAlgebra ℕ (Fin 2)) :=
  inferInstance

theorem exists_noncommuting_quasiLocalSpinAlgebra_nat_finTwo :
    ∃ a b c : QuasiLocalSpinAlgebra ℕ (Fin 2),
      a * b ≠ b * a ∧ Commute a c ∧ a ≠ 0 ∧ c ≠ 0 := by
  refine ⟨embedLocalSpin {0} (pauliXAt 0), embedLocalSpin {0} (pauliZAt 0),
    embedLocalSpin {1} (pauliZAt 1), ?_, ?_, ?_, ?_⟩
  · intro hcomm
    rw [← map_mul, ← map_mul] at hcomm
    have hmat := injective_embedLocalSpin (L := ℕ) (S := Fin 2) {0} hcomm
    let σ₀ : ({0} : Finset ℕ) → Fin 2 := fun _ ↦ 0
    let σ₁ : ({0} : Finset ℕ) → Fin 2 := fun _ ↦ 1
    have hent := congrFun (congrFun hmat σ₀) σ₁
    have hsum1 : (pauliXAt 0 * pauliZAt 0) σ₀ σ₁ = -1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single σ₁]
      · simp [pauliXAt, pauliZAt, σ₀, σ₁]
      · intro τ hτ; simp [pauliZAt, hτ]
    have hsum2 : (pauliZAt 0 * pauliXAt 0) σ₀ σ₁ = 1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single σ₀]
      · simp [pauliXAt, pauliZAt, σ₀, σ₁]
      · intro τ hτ; simp [pauliZAt, hτ.symm]
    rw [hsum1, hsum2] at hent; norm_num at hent
  · exact commute_embedLocalSpin (by simp) (pauliXAt 0) (pauliZAt 1)
  · intro h0
    rw [← map_zero (embedLocalSpin (L := ℕ) (S := Fin 2) {0})] at h0
    have hmat := injective_embedLocalSpin (L := ℕ) (S := Fin 2) {0} h0
    have hent := congrFun (congrFun hmat (fun _ ↦ 0)) (fun _ ↦ 1)
    simp [pauliXAt] at hent
  · intro h0
    rw [← map_zero (embedLocalSpin (L := ℕ) (S := Fin 2) {1})] at h0
    have hmat := injective_embedLocalSpin (L := ℕ) (S := Fin 2) {1} h0
    have hent := congrFun (congrFun hmat (fun _ ↦ 0)) (fun _ ↦ 0)
    simp [pauliZAt] at hent

theorem exists_isKMSState_quasiLocalSpinAlgebra_nat_finTwo (β : ℝ) :
    ∃ (Φ : Interaction ℂ ℕ (Fin 2)) (ω : QuasiLocalSpinAlgebra ℕ (Fin 2) →P[ℂ] ℂ),
      (localSpinInnerAction Φ {0}).IsKMSState β ω ∧ Φ.localHamiltonian {0} ≠ 0 := by
  let Φ : Interaction ℂ ℕ (Fin 2) :=
    { toFun := fun X ↦ if h : X = {0} then h ▸ pauliZAt 0 else 0
      isHermitian' := fun X ↦ by
        split_ifs with h
        · subst h; exact isHermitian_pauliZAt 0
        · exact Matrix.isHermitian_zero
      apply_empty' := by simp }
  refine ⟨Φ, gibbsQuasiLocalState Φ {0} β, isKMSState_gibbsQuasiLocalState Φ {0} β, ?_⟩
  have hH : Φ.localHamiltonian {0} = pauliZAt 0 := by
    rw [Interaction.localHamiltonian_def]
    have hpow : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
    rw [Finset.sum_eq_single ⟨{0}, by simp⟩]
    · simp [Φ]
    · intro ⟨X, hX⟩ _ hne
      have hXmem : X ∈ ({∅, {0}} : Finset (Finset ℕ)) := hpow ▸ hX
      rcases Finset.mem_insert.mp hXmem with rfl | hX0
      · simp [Φ]
      · exact False.elim (hne (Subtype.ext (Finset.mem_singleton.mp hX0)))
    · simp
  intro h0
  rw [hH] at h0
  have hent := congrFun (congrFun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
  simp [pauliZAt] at hent

end ConcreteWitness

end CStarAlgebra
