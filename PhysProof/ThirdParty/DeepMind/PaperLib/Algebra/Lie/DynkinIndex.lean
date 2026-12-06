/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Algebra/Lie/DynkinIndex.lean).
Modifications: rewrote `PaperLib.*`/`Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`.
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Embedding
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import TauCeti.Algebra.Lie.Killing.DualCoxeterNumber
public import TauCeti.Algebra.Lie.Killing.Duality

import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap

/-! Dynkin Index and Invariant-Form Retractions of Lie Algebra Homomorphisms — Theory of invariant-form ratios (Dynkin indices) for Lie algebra homomorphisms, adjoint pullback. -/

public section

open LinearMap (BilinForm)
open Module (Dual)

namespace LieHom

section FormRatioRing

variable {R 𝔤 𝔰 𝔱 : Type*} [CommRing R]
variable [LieRing 𝔤] [LieAlgebra R 𝔤] [LieRing 𝔰] [LieAlgebra R 𝔰] [LieRing 𝔱] [LieAlgebra R 𝔱]

def HasFormRatio (φ : 𝔤 →ₗ⁅R⁆ 𝔰) (κ₁ : BilinForm R 𝔤) (κ₂ : BilinForm R 𝔰) (m : R) : Prop :=
  ∀ x y : 𝔤, κ₂ (φ x) (φ y) = m * κ₁ x y

theorem hasFormRatio_def (φ : 𝔤 →ₗ⁅R⁆ 𝔰) (κ₁ : BilinForm R 𝔤) (κ₂ : BilinForm R 𝔰) (m : R) :
    φ.HasFormRatio κ₁ κ₂ m ↔ ∀ x y : 𝔤, κ₂ (φ x) (φ y) = m * κ₁ x y := by rfl

theorem hasFormRatio_iff_comp_eq_smul (φ : 𝔤 →ₗ⁅R⁆ 𝔰) (κ₁ : BilinForm R 𝔤) (κ₂ : BilinForm R 𝔰)
    (m : R) : φ.HasFormRatio κ₁ κ₂ m ↔ κ₂.comp φ.toLinearMap φ.toLinearMap = m • κ₁ := by
  constructor
  · intro h; ext x y; simpa [BilinForm.comp_apply, smul_eq_mul] using h x y
  · intro h x y
    simpa [BilinForm.comp_apply, smul_eq_mul] using congrArg (fun B : BilinForm R 𝔤 ↦ B x y) h

theorem hasFormRatio_id (κ : BilinForm R 𝔤) :
    (LieHom.id : 𝔤 →ₗ⁅R⁆ 𝔤).HasFormRatio κ κ 1 := fun _ _ ↦ by simp

theorem hasFormRatio_zero (κ₁ : BilinForm R 𝔤) (κ₂ : BilinForm R 𝔰) :
    (0 : 𝔤 →ₗ⁅R⁆ 𝔰).HasFormRatio κ₁ κ₂ 0 := fun _ _ ↦ by simp

variable {φ : 𝔤 →ₗ⁅R⁆ 𝔰} {κ₁ : BilinForm R 𝔤} {κ₂ : BilinForm R 𝔰}

theorem HasFormRatio.apply {m : R} (h : φ.HasFormRatio κ₁ κ₂ m) (x y : 𝔤) :
    κ₂ (φ x) (φ y) = m * κ₁ x y := h x y

theorem HasFormRatio.comp_eq_smul {m : R} (h : φ.HasFormRatio κ₁ κ₂ m) :
    κ₂.comp φ.toLinearMap φ.toLinearMap = m • κ₁ :=
  (hasFormRatio_iff_comp_eq_smul φ κ₁ κ₂ m).mp h

theorem HasFormRatio.comp {ψ : 𝔰 →ₗ⁅R⁆ 𝔱} {κ₃ : BilinForm R 𝔱} {m₁ m₂ : R}
    (hψ : ψ.HasFormRatio κ₂ κ₃ m₂) (hφ : φ.HasFormRatio κ₁ κ₂ m₁) :
    (ψ.comp φ).HasFormRatio κ₁ κ₃ (m₂ * m₁) := fun x y ↦ by
  simp only [LieHom.comp_apply, hψ (φ x) (φ y), hφ x y, mul_assoc]

theorem HasFormRatio.smul_right {m : R} (h : φ.HasFormRatio κ₁ κ₂ m) (c : R) :
    φ.HasFormRatio κ₁ (c • κ₂) (c * m) := fun x y ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, h x y, mul_assoc]

theorem HasFormRatio.of_smul_left {c m : R} (h : φ.HasFormRatio (c • κ₁) κ₂ m) :
    φ.HasFormRatio κ₁ κ₂ (m * c) := fun x y ↦ by
  simpa only [LinearMap.smul_apply, smul_eq_mul, mul_assoc] using h x y

theorem HasFormRatio.unique [IsDomain R] (hκ₁ : κ₁ ≠ 0) {m₁ m₂ : R}
    (h₁ : φ.HasFormRatio κ₁ κ₂ m₁) (h₂ : φ.HasFormRatio κ₁ κ₂ m₂) : m₁ = m₂ := by
  have hex : ∃ x y : 𝔤, κ₁ x y ≠ 0 := by
    by_contra h; push Not at h; exact hκ₁ (LinearMap.ext₂ h)
  obtain ⟨x, y, hxy⟩ := hex
  exact mul_right_cancel₀ hxy ((h₁ x y).symm.trans (h₂ x y))

theorem HasFormRatio.injective_of_separatingLeft [IsDomain R] {m : R}
    (h : φ.HasFormRatio κ₁ κ₂ m) (hm : m ≠ 0) (hκ₁ : κ₁.SeparatingLeft) :
    Function.Injective φ := by
  intro x₁ x₂ hx
  refine sub_eq_zero.mp (hκ₁ _ fun y ↦ ?_)
  have hmul : m * κ₁ (x₁ - x₂) y = 0 := by
    rw [← h (x₁ - x₂) y, map_sub, hx, sub_self, map_zero, LinearMap.zero_apply]
  exact (mul_eq_zero.mp hmul).resolve_left hm

noncomputable def formRatio (φ : 𝔤 →ₗ⁅R⁆ 𝔰) (κ₁ : BilinForm R 𝔤) (κ₂ : BilinForm R 𝔰)
    (h : ∃ m : R, φ.HasFormRatio κ₁ κ₂ m) : R := Classical.choose h

theorem formRatio_def (φ : 𝔤 →ₗ⁅R⁆ 𝔰) (κ₁ : BilinForm R 𝔤) (κ₂ : BilinForm R 𝔰)
    (h : ∃ m : R, φ.HasFormRatio κ₁ κ₂ m) : φ.formRatio κ₁ κ₂ h = Classical.choose h := by rfl

theorem formRatio_spec (φ : 𝔤 →ₗ⁅R⁆ 𝔰) (κ₁ : BilinForm R 𝔤) (κ₂ : BilinForm R 𝔰)
    (h : ∃ m : R, φ.HasFormRatio κ₁ κ₂ m) :
    φ.HasFormRatio κ₁ κ₂ (φ.formRatio κ₁ κ₂ h) := Classical.choose_spec h

theorem formRatio_eq_iff [IsDomain R] (hκ₁ : κ₁ ≠ 0) (h : ∃ m : R, φ.HasFormRatio κ₁ κ₂ m)
    {m : R} : φ.formRatio κ₁ κ₂ h = m ↔ φ.HasFormRatio κ₁ κ₂ m :=
  ⟨fun hm ↦ hm ▸ φ.formRatio_spec κ₁ κ₂ h, fun hm ↦ (φ.formRatio_spec κ₁ κ₂ h).unique hκ₁ hm⟩

theorem formRatio_id [IsDomain R] {κ : BilinForm R 𝔤} (hκ : κ ≠ 0)
    (h : ∃ m : R, (LieHom.id : 𝔤 →ₗ⁅R⁆ 𝔤).HasFormRatio κ κ m := ⟨1, hasFormRatio_id κ⟩) :
    (LieHom.id : 𝔤 →ₗ⁅R⁆ 𝔤).formRatio κ κ h = 1 :=
  (formRatio_eq_iff hκ h).mpr (hasFormRatio_id κ)

theorem formRatio_zero [IsDomain R] (hκ₁ : κ₁ ≠ 0)
    (h : ∃ m : R, (0 : 𝔤 →ₗ⁅R⁆ 𝔰).HasFormRatio κ₁ κ₂ m := ⟨0, hasFormRatio_zero κ₁ κ₂⟩) :
    (0 : 𝔤 →ₗ⁅R⁆ 𝔰).formRatio κ₁ κ₂ h = 0 :=
  (formRatio_eq_iff hκ₁ h).mpr (hasFormRatio_zero κ₁ κ₂)

theorem formRatio_comp [IsDomain R] {κ₃ : BilinForm R 𝔱} (hκ₁ : κ₁ ≠ 0)
    (φ : 𝔤 →ₗ⁅R⁆ 𝔰) (ψ : 𝔰 →ₗ⁅R⁆ 𝔱)
    (h₁ : ∃ m₁ : R, φ.HasFormRatio κ₁ κ₂ m₁) (h₂ : ∃ m₂ : R, ψ.HasFormRatio κ₂ κ₃ m₂)
    (h₁₂ : ∃ m : R, (ψ.comp φ).HasFormRatio κ₁ κ₃ m :=
      ⟨ψ.formRatio κ₂ κ₃ h₂ * φ.formRatio κ₁ κ₂ h₁,
        (ψ.formRatio_spec κ₂ κ₃ h₂).comp (φ.formRatio_spec κ₁ κ₂ h₁)⟩) :
    (ψ.comp φ).formRatio κ₁ κ₃ h₁₂ = ψ.formRatio κ₂ κ₃ h₂ * φ.formRatio κ₁ κ₂ h₁ :=
  (formRatio_eq_iff hκ₁ h₁₂).mpr ((ψ.formRatio_spec κ₂ κ₃ h₂).comp (φ.formRatio_spec κ₁ κ₂ h₁))

end FormRatioRing

section FormRatioField

variable {K 𝔤 𝔰 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] [LieRing 𝔰] [LieAlgebra K 𝔰]

theorem HasFormRatio.smul_left {φ : 𝔤 →ₗ⁅K⁆ 𝔰} {κ₁ : BilinForm K 𝔤} {κ₂ : BilinForm K 𝔰}
    {m c : K} (h : φ.HasFormRatio κ₁ κ₂ m) (hc : c ≠ 0) :
    φ.HasFormRatio (c • κ₁) κ₂ (c⁻¹ * m) := fun x y ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, h x y]
  rw [mul_left_comm, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

section IsKilling

variable [IsAlgClosed K] [LieModule.IsIrreducible K 𝔤 𝔤] [LieAlgebra.IsKilling K 𝔤]

theorem existsUnique_hasFormRatio_of_isKilling {κ₂ : BilinForm K 𝔰}
    (hκ₂ : κ₂.lieInvariant 𝔰) (φ : 𝔤 →ₗ⁅K⁆ 𝔰) :
    ∃! m : K, φ.HasFormRatio (killingForm K 𝔤) κ₂ m := by
  have _i := LieModule.nontrivial_of_isIrreducible K 𝔤 𝔤
  obtain ⟨m, hm⟩ :=
    TauCeti.LieAlgebra.exists_eq_smul_killingForm (BilinForm.lieInvariant.compl₁₂ hκ₂ φ)
  have hratio := (hasFormRatio_iff_comp_eq_smul φ (killingForm K 𝔤) κ₂ m).mpr hm
  exact ⟨m, hratio, fun m' hm' ↦
    hm'.unique (LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤).ne_zero hratio⟩

theorem existsUnique_hasFormRatio_of_smul_killingForm {c : K} (hc : c ≠ 0)
    {κ₂ : BilinForm K 𝔰} (hκ₂ : κ₂.lieInvariant 𝔰) (φ : 𝔤 →ₗ⁅K⁆ 𝔰) :
    ∃! m : K, φ.HasFormRatio (c • killingForm K 𝔤) κ₂ m := by
  have _i := LieModule.nontrivial_of_isIrreducible K 𝔤 𝔤
  obtain ⟨m₀, hm₀, _⟩ := existsUnique_hasFormRatio_of_isKilling hκ₂ φ
  have hcκ := smul_ne_zero hc (LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤).ne_zero
  exact ⟨c⁻¹ * m₀, hm₀.smul_left hc, fun m' hm' ↦ hm'.unique hcκ (hm₀.smul_left hc)⟩

noncomputable def killingFormRatio (φ : 𝔤 →ₗ⁅K⁆ 𝔰) {κ₂ : BilinForm K 𝔰}
    (hκ₂ : κ₂.lieInvariant 𝔰) : K :=
  φ.formRatio (killingForm K 𝔤) κ₂ (existsUnique_hasFormRatio_of_isKilling hκ₂ φ).exists

theorem killingFormRatio_def (φ : 𝔤 →ₗ⁅K⁆ 𝔰) {κ₂ : BilinForm K 𝔰} (hκ₂ : κ₂.lieInvariant 𝔰) :
    φ.killingFormRatio hκ₂ = φ.formRatio (killingForm K 𝔤) κ₂
      (existsUnique_hasFormRatio_of_isKilling hκ₂ φ).exists := by rfl

theorem killingFormRatio_spec (φ : 𝔤 →ₗ⁅K⁆ 𝔰) {κ₂ : BilinForm K 𝔰} (hκ₂ : κ₂.lieInvariant 𝔰) :
    φ.HasFormRatio (killingForm K 𝔤) κ₂ (φ.killingFormRatio hκ₂) :=
  φ.formRatio_spec (killingForm K 𝔤) κ₂ (existsUnique_hasFormRatio_of_isKilling hκ₂ φ).exists

theorem killingFormRatio_eq_iff (φ : 𝔤 →ₗ⁅K⁆ 𝔰) {κ₂ : BilinForm K 𝔰} (hκ₂ : κ₂.lieInvariant 𝔰)
    {m : K} : φ.killingFormRatio hκ₂ = m ↔ φ.HasFormRatio (killingForm K 𝔤) κ₂ m := by
  have _i := LieModule.nontrivial_of_isIrreducible K 𝔤 𝔤
  exact φ.formRatio_eq_iff (LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤).ne_zero
    (existsUnique_hasFormRatio_of_isKilling hκ₂ φ).exists

end IsKilling

section NormalizedKilling

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K 𝔤] [LieAlgebra.IsSimple K 𝔤]
variable {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H 𝔤]

theorem existsUnique_hasFormRatio_normalizedKillingForm
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    {κ₂ : BilinForm K 𝔰} (hκ₂ : κ₂.lieInvariant 𝔰) (φ : 𝔤 →ₗ⁅K⁆ 𝔰) :
    ∃! m : K, φ.HasFormRatio (((2 * (b.dualCoxeterNumber : K))⁻¹) • killingForm K 𝔤) κ₂ m :=
  existsUnique_hasFormRatio_of_smul_killingForm
    (inv_ne_zero (mul_ne_zero two_ne_zero b.cast_dualCoxeterNumber_ne_zero)) hκ₂ φ

end NormalizedKilling

end FormRatioField

end LieHom

namespace LinearMap.BilinForm

section AdjointRetractSemiring

variable {R M₁ M₂ : Type*} [CommSemiring R]
variable [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
variable {κ₁ : BilinForm R M₁} {κ₂ : BilinForm R M₂}

def adjointRetractRaw (ν₁ : M₁ ≃ₗ[R] Dual R M₁) (ν₂ : M₂ ≃ₗ[R] Dual R M₂) (f : M₁ →ₗ[R] M₂) :
    M₂ →ₗ[R] M₁ := ν₁.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ ν₂.toLinearMap

theorem adjointRetractRaw_def (ν₁ : M₁ ≃ₗ[R] Dual R M₁) (ν₂ : M₂ ≃ₗ[R] Dual R M₂)
    (f : M₁ →ₗ[R] M₂) :
    adjointRetractRaw ν₁ ν₂ f = ν₁.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ ν₂.toLinearMap := by rfl

@[simp, grind =]
theorem apply_adjointRetractRaw_left (ν₁ : M₁ ≃ₗ[R] Dual R M₁) (ν₂ : M₂ ≃ₗ[R] Dual R M₂)
    (f : M₁ →ₗ[R] M₂) (y : M₂) (x : M₁) :
    ν₁ (adjointRetractRaw ν₁ ν₂ f y) x = ν₂ y (f x) := by simp [adjointRetractRaw]

variable {ν₁ : M₁ ≃ₗ[R] Dual R M₁} {ν₂ : M₂ ≃ₗ[R] Dual R M₂}

theorem bilin_adjointRetractRaw_left (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (f : M₁ →ₗ[R] M₂) (y : M₂) (x : M₁) : κ₁ (adjointRetractRaw ν₁ ν₂ f y) x = κ₂ y (f x) := by
  rw [← hν₁, ← hν₂, apply_adjointRetractRaw_left]

theorem adjointRetractRaw_comp_eq_smul (hν₁ : ∀ x y, ν₁ x y = κ₁ x y)
    (hν₂ : ∀ x y, ν₂ x y = κ₂ x y) {f : M₁ →ₗ[R] M₂} {m : R}
    (hf : ∀ x y : M₁, κ₂ (f x) (f y) = m * κ₁ x y) :
    adjointRetractRaw ν₁ ν₂ f ∘ₗ f = m • LinearMap.id := by
  ext x; apply ν₁.injective; ext y
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, apply_adjointRetractRaw_left,
    hν₂, map_smul, LinearMap.smul_apply, hν₁, smul_eq_mul]
  exact hf x y

theorem dual_adjointRetractRaw (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (hκ₁ : κ₁.IsSymm) (hκ₂ : κ₂.IsSymm) (f : M₁ →ₗ[R] M₂) :
    ν₂.symm.toLinearMap ∘ₗ (adjointRetractRaw ν₁ ν₂ f).dualMap ∘ₗ ν₁.toLinearMap = f := by
  ext x; apply ν₂.injective; ext y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.dualMap_apply, hν₁, hν₂]
  rw [hκ₁.eq x (adjointRetractRaw ν₁ ν₂ f y), bilin_adjointRetractRaw_left hν₁ hν₂, hκ₂.eq]

theorem ker_dualMap_comp_eq_orthogonal (hν₂ : ∀ x y, ν₂ x y = κ₂ x y) (hκ₂ : κ₂.IsRefl)
    (f : M₁ →ₗ[R] M₂) :
    LinearMap.ker (f.dualMap ∘ₗ ν₂.toLinearMap) = κ₂.orthogonal (LinearMap.range f) := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.ext_iff,
    LinearMap.dualMap_apply, LinearMap.zero_apply, mem_orthogonal_iff, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, hν₂]
  exact forall_congr' fun x ↦ hκ₂.eq_iff

theorem ker_adjointRetractRaw (ν₁ : M₁ ≃ₗ[R] Dual R M₁) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (hκ₂ : κ₂.IsRefl) (f : M₁ →ₗ[R] M₂) :
    LinearMap.ker (adjointRetractRaw ν₁ ν₂ f) = κ₂.orthogonal (LinearMap.range f) := by
  rw [adjointRetractRaw_def, LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker ν₁.symm),
    ker_dualMap_comp_eq_orthogonal hν₂ hκ₂]

end AdjointRetractSemiring

section AdjointRetractField

variable {K V₁ V₂ : Type*} [Field K]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable {κ₁ : BilinForm K V₁} {κ₂ : BilinForm K V₂}

def adjointRetract (ν₁ : V₁ ≃ₗ[K] Dual K V₁) (ν₂ : V₂ ≃ₗ[K] Dual K V₂) (f : V₁ →ₗ[K] V₂) (m : K) :
    V₂ →ₗ[K] V₁ := m⁻¹ • adjointRetractRaw ν₁ ν₂ f

theorem adjointRetract_def (ν₁ : V₁ ≃ₗ[K] Dual K V₁) (ν₂ : V₂ ≃ₗ[K] Dual K V₂) (f : V₁ →ₗ[K] V₂)
    (m : K) : adjointRetract ν₁ ν₂ f m = m⁻¹ • adjointRetractRaw ν₁ ν₂ f := by rfl

@[simp, grind =]
theorem apply_adjointRetract_left (ν₁ : V₁ ≃ₗ[K] Dual K V₁) (ν₂ : V₂ ≃ₗ[K] Dual K V₂)
    (f : V₁ →ₗ[K] V₂) (m : K) (y : V₂) (x : V₁) :
    ν₁ (adjointRetract ν₁ ν₂ f m y) x = m⁻¹ * ν₂ y (f x) := by simp [adjointRetract]

variable {ν₁ : V₁ ≃ₗ[K] Dual K V₁} {ν₂ : V₂ ≃ₗ[K] Dual K V₂}

theorem bilin_adjointRetract_left (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (f : V₁ →ₗ[K] V₂) (m : K) (y : V₂) (x : V₁) :
    κ₁ (adjointRetract ν₁ ν₂ f m y) x = m⁻¹ * κ₂ y (f x) := by
  rw [← hν₁, ← hν₂, apply_adjointRetract_left]

theorem adjointRetract_comp (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    {f : V₁ →ₗ[K] V₂} {m : K} (hm : m ≠ 0) (hf : ∀ x y : V₁, κ₂ (f x) (f y) = m * κ₁ x y) :
    adjointRetract ν₁ ν₂ f m ∘ₗ f = LinearMap.id := by
  rw [adjointRetract_def, LinearMap.smul_comp, adjointRetractRaw_comp_eq_smul hν₁ hν₂ hf,
    smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem dual_adjointRetract (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (hκ₁ : κ₁.IsSymm) (hκ₂ : κ₂.IsSymm) (f : V₁ →ₗ[K] V₂) (m : K) :
    ν₂.symm.toLinearMap ∘ₗ (adjointRetract ν₁ ν₂ f m).dualMap ∘ₗ ν₁.toLinearMap = m⁻¹ • f := by
  have hdual : (adjointRetract ν₁ ν₂ f m).dualMap = m⁻¹ • (adjointRetractRaw ν₁ ν₂ f).dualMap := by
    rw [adjointRetract_def]; exact map_smul Module.Dual.transpose m⁻¹ (adjointRetractRaw ν₁ ν₂ f)
  rw [hdual, LinearMap.smul_comp, LinearMap.comp_smul, dual_adjointRetractRaw hν₁ hν₂ hκ₁ hκ₂ f]

theorem dual_smul_adjointRetract (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (hκ₁ : κ₁.IsSymm) (hκ₂ : κ₂.IsSymm) (f : V₁ →ₗ[K] V₂) {m : K} (hm : m ≠ 0) :
    ν₂.symm.toLinearMap ∘ₗ (m • adjointRetract ν₁ ν₂ f m).dualMap ∘ₗ ν₁.toLinearMap = f := by
  rw [adjointRetract_def, smul_smul, mul_inv_cancel₀ hm, one_smul]
  exact dual_adjointRetractRaw hν₁ hν₂ hκ₁ hκ₂ f

theorem ker_adjointRetract (ν₁ : V₁ ≃ₗ[K] Dual K V₁) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (hκ₂ : κ₂.IsRefl) (f : V₁ →ₗ[K] V₂) {m : K} (hm : m ≠ 0) :
    LinearMap.ker (adjointRetract ν₁ ν₂ f m) = κ₂.orthogonal (LinearMap.range f) := by
  rw [adjointRetract_def, LinearMap.ker_smul _ _ (inv_ne_zero hm),
    ker_adjointRetractRaw ν₁ hν₂ hκ₂ f]

theorem isCompl_range_ker_adjointRetract (hν₁ : ∀ x y, ν₁ x y = κ₁ x y)
    (hν₂ : ∀ x y, ν₂ x y = κ₂ x y) {f : V₁ →ₗ[K] V₂} {m : K} (hm : m ≠ 0)
    (hf : ∀ x y : V₁, κ₂ (f x) (f y) = m * κ₁ x y) :
    IsCompl (LinearMap.range f) (LinearMap.ker (adjointRetract ν₁ ν₂ f m)) := by
  set r := adjointRetract ν₁ ν₂ f m
  have hr : ∀ x, r (f x) = x := fun x ↦ by
    simpa using congrArg (fun L : V₁ →ₗ[K] V₁ ↦ L x) (adjointRetract_comp hν₁ hν₂ hm hf)
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]; rintro y ⟨⟨x, rfl⟩, hy⟩
    change r (f x) = 0 at hy; rw [hr x] at hy; simp [hy]
  · rw [codisjoint_iff, eq_top_iff]; intro y _
    rw [show y = f (r y) + (y - f (r y)) from (add_sub_cancel _ _).symm]
    refine Submodule.add_mem_sup (LinearMap.mem_range_self f (r y)) ?_
    rw [LinearMap.mem_ker, map_sub, hr, sub_self]

theorem isCompl_range_orthogonal_of_adjointRetract (hν₁ : ∀ x y, ν₁ x y = κ₁ x y)
    (hν₂ : ∀ x y, ν₂ x y = κ₂ x y) (hκ₂ : κ₂.IsRefl) {f : V₁ →ₗ[K] V₂} {m : K} (hm : m ≠ 0)
    (hf : ∀ x y : V₁, κ₂ (f x) (f y) = m * κ₁ x y) :
    IsCompl (LinearMap.range f) (κ₂.orthogonal (LinearMap.range f)) := by
  rw [← ker_adjointRetract ν₁ hν₂ hκ₂ f hm]
  exact isCompl_range_ker_adjointRetract hν₁ hν₂ hm hf

end AdjointRetractField

end LinearMap.BilinForm

namespace LieHom

section Equivariance

variable {R 𝔤 𝔰 : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] [LieRing 𝔰] [LieAlgebra R 𝔰]
variable {κ₁ : BilinForm R 𝔤} {κ₂ : BilinForm R 𝔰}
variable {ν₁ : 𝔤 ≃ₗ[R] Dual R 𝔤} {ν₂ : 𝔰 ≃ₗ[R] Dual R 𝔰}

theorem adjointRetractRaw_comp_eq_smul (hν₁ : ∀ x y, ν₁ x y = κ₁ x y)
    (hν₂ : ∀ x y, ν₂ x y = κ₂ x y) {φ : 𝔤 →ₗ⁅R⁆ 𝔰} {m : R} (hφ : φ.HasFormRatio κ₁ κ₂ m) :
    BilinForm.adjointRetractRaw ν₁ ν₂ φ.toLinearMap ∘ₗ φ.toLinearMap = m • LinearMap.id :=
  BilinForm.adjointRetractRaw_comp_eq_smul hν₁ hν₂ hφ

theorem adjointRetractRaw_map_lie (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (hκ₁ : κ₁.lieInvariant 𝔤) (hκ₂ : κ₂.lieInvariant 𝔰) (φ : 𝔤 →ₗ⁅R⁆ 𝔰) (x : 𝔤) (y : 𝔰) :
    BilinForm.adjointRetractRaw ν₁ ν₂ φ.toLinearMap ⁅φ x, y⁆ =
      ⁅x, BilinForm.adjointRetractRaw ν₁ ν₂ φ.toLinearMap y⁆ := by
  apply ν₁.injective; ext z
  rw [BilinForm.apply_adjointRetractRaw_left, hν₂, hν₁, hκ₁, LieHom.coe_toLinearMap,
    hκ₂ (φ x) y (φ z), ← φ.map_lie, ← LieHom.coe_toLinearMap,
    ← BilinForm.bilin_adjointRetractRaw_left hν₁ hν₂]

end Equivariance

section FieldEquivariance

variable {K 𝔤 𝔰 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] [LieRing 𝔰] [LieAlgebra K 𝔰]
variable {κ₁ : BilinForm K 𝔤} {κ₂ : BilinForm K 𝔰}
variable {ν₁ : 𝔤 ≃ₗ[K] Dual K 𝔤} {ν₂ : 𝔰 ≃ₗ[K] Dual K 𝔰}

theorem adjointRetract_map_lie (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    (hκ₁ : κ₁.lieInvariant 𝔤) (hκ₂ : κ₂.lieInvariant 𝔰) (φ : 𝔤 →ₗ⁅K⁆ 𝔰) (m : K) (x : 𝔤) (y : 𝔰) :
    BilinForm.adjointRetract ν₁ ν₂ φ.toLinearMap m ⁅φ x, y⁆ =
      ⁅x, BilinForm.adjointRetract ν₁ ν₂ φ.toLinearMap m y⁆ := by
  simp only [BilinForm.adjointRetract_def, LinearMap.smul_apply,
    adjointRetractRaw_map_lie hν₁ hν₂ hκ₁ hκ₂, lie_smul]

theorem adjointRetract_comp (hν₁ : ∀ x y, ν₁ x y = κ₁ x y) (hν₂ : ∀ x y, ν₂ x y = κ₂ x y)
    {φ : 𝔤 →ₗ⁅K⁆ 𝔰} {m : K} (hm : m ≠ 0) (hφ : φ.HasFormRatio κ₁ κ₂ m) :
    BilinForm.adjointRetract ν₁ ν₂ φ.toLinearMap m ∘ₗ φ.toLinearMap = LinearMap.id :=
  BilinForm.adjointRetract_comp hν₁ hν₂ hm hφ

end FieldEquivariance

section KillingDuality

open TauCeti (killingDuality killingDuality_apply)

variable {K 𝔤 𝔰 : Type*} [Field K]
variable [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [LieAlgebra.IsKilling K 𝔤]
variable [LieRing 𝔰] [LieAlgebra K 𝔰] [FiniteDimensional K 𝔰] [LieAlgebra.IsKilling K 𝔰]

noncomputable def killingAdjointRetractRaw (φ : 𝔤 →ₗ⁅K⁆ 𝔰) : 𝔰 →ₗ[K] 𝔤 :=
  BilinForm.adjointRetractRaw
    (killingDuality K 𝔤).toLinearEquiv (killingDuality K 𝔰).toLinearEquiv φ.toLinearMap

theorem killingAdjointRetractRaw_def (φ : 𝔤 →ₗ⁅K⁆ 𝔰) :
    φ.killingAdjointRetractRaw = BilinForm.adjointRetractRaw
      (killingDuality K 𝔤).toLinearEquiv (killingDuality K 𝔰).toLinearEquiv φ.toLinearMap := by rfl

@[simp, grind =]
theorem killingForm_killingAdjointRetractRaw_left (φ : 𝔤 →ₗ⁅K⁆ 𝔰) (y : 𝔰) (x : 𝔤) :
    killingForm K 𝔤 (φ.killingAdjointRetractRaw y) x = killingForm K 𝔰 y (φ x) :=
  BilinForm.bilin_adjointRetractRaw_left
    (killingDuality_apply K 𝔤) (killingDuality_apply K 𝔰) φ.toLinearMap y x

theorem killingAdjointRetractRaw_comp_eq_smul {φ : 𝔤 →ₗ⁅K⁆ 𝔰} {m : K}
    (hφ : φ.HasFormRatio (killingForm K 𝔤) (killingForm K 𝔰) m) :
    φ.killingAdjointRetractRaw ∘ₗ φ.toLinearMap = m • LinearMap.id :=
  adjointRetractRaw_comp_eq_smul (killingDuality_apply K 𝔤) (killingDuality_apply K 𝔰) hφ

theorem killingAdjointRetractRaw_map_lie (φ : 𝔤 →ₗ⁅K⁆ 𝔰) (x : 𝔤) (y : 𝔰) :
    φ.killingAdjointRetractRaw ⁅φ x, y⁆ = ⁅x, φ.killingAdjointRetractRaw y⁆ :=
  adjointRetractRaw_map_lie (killingDuality_apply K 𝔤) (killingDuality_apply K 𝔰)
    (LieModule.traceForm_lieInvariant K 𝔤 𝔤) (LieModule.traceForm_lieInvariant K 𝔰 𝔰) φ x y

noncomputable def killingAdjointRetract (φ : 𝔤 →ₗ⁅K⁆ 𝔰) (m : K) : 𝔰 →ₗ[K] 𝔤 :=
  BilinForm.adjointRetract
    (killingDuality K 𝔤).toLinearEquiv (killingDuality K 𝔰).toLinearEquiv φ.toLinearMap m

theorem killingAdjointRetract_def (φ : 𝔤 →ₗ⁅K⁆ 𝔰) (m : K) :
    φ.killingAdjointRetract m = BilinForm.adjointRetract
      (killingDuality K 𝔤).toLinearEquiv (killingDuality K 𝔰).toLinearEquiv φ.toLinearMap m := by
  rfl

theorem killingAdjointRetract_comp {φ : 𝔤 →ₗ⁅K⁆ 𝔰} {m : K} (hm : m ≠ 0)
    (hφ : φ.HasFormRatio (killingForm K 𝔤) (killingForm K 𝔰) m) :
    φ.killingAdjointRetract m ∘ₗ φ.toLinearMap = LinearMap.id :=
  adjointRetract_comp (killingDuality_apply K 𝔤) (killingDuality_apply K 𝔰) hm hφ

theorem killingAdjointRetract_map_lie (φ : 𝔤 →ₗ⁅K⁆ 𝔰) (m : K) (x : 𝔤) (y : 𝔰) :
    φ.killingAdjointRetract m ⁅φ x, y⁆ = ⁅x, φ.killingAdjointRetract m y⁆ :=
  adjointRetract_map_lie (killingDuality_apply K 𝔤) (killingDuality_apply K 𝔰)
    (LieModule.traceForm_lieInvariant K 𝔤 𝔤) (LieModule.traceForm_lieInvariant K 𝔰 𝔰) φ m x y

theorem dual_killingAdjointRetract (φ : 𝔤 →ₗ⁅K⁆ 𝔰) (m : K) :
    (killingDuality K 𝔰).toLinearEquiv.symm.toLinearMap ∘ₗ
        (φ.killingAdjointRetract m).dualMap ∘ₗ (killingDuality K 𝔤).toLinearEquiv.toLinearMap =
      m⁻¹ • φ.toLinearMap :=
  BilinForm.dual_adjointRetract (killingDuality_apply K 𝔤) (killingDuality_apply K 𝔰)
    (BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔤 𝔤))
    (BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔰 𝔰)) φ.toLinearMap m

theorem dual_smul_killingAdjointRetract (φ : 𝔤 →ₗ⁅K⁆ 𝔰) {m : K} (hm : m ≠ 0) :
    (killingDuality K 𝔰).toLinearEquiv.symm.toLinearMap ∘ₗ
        (m • φ.killingAdjointRetract m).dualMap ∘ₗ (killingDuality K 𝔤).toLinearEquiv.toLinearMap =
      φ.toLinearMap :=
  BilinForm.dual_smul_adjointRetract (killingDuality_apply K 𝔤) (killingDuality_apply K 𝔰)
    (BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔤 𝔤))
    (BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔰 𝔰)) φ.toLinearMap hm

theorem ker_killingAdjointRetract (φ : 𝔤 →ₗ⁅K⁆ 𝔰) {m : K} (hm : m ≠ 0) :
    LinearMap.ker (φ.killingAdjointRetract m) =
      (killingForm K 𝔰).orthogonal (LinearMap.range φ.toLinearMap) :=
  BilinForm.ker_adjointRetract (killingDuality K 𝔤).toLinearEquiv (killingDuality_apply K 𝔰)
    (LieModule.traceForm_isSymm K 𝔰 𝔰).isRefl φ.toLinearMap hm

theorem isCompl_range_ker_killingAdjointRetract {φ : 𝔤 →ₗ⁅K⁆ 𝔰} {m : K} (hm : m ≠ 0)
    (hφ : φ.HasFormRatio (killingForm K 𝔤) (killingForm K 𝔰) m) :
    IsCompl (LinearMap.range φ.toLinearMap) (LinearMap.ker (φ.killingAdjointRetract m)) :=
  BilinForm.isCompl_range_ker_adjointRetract
    (killingDuality_apply K 𝔤) (killingDuality_apply K 𝔰) hm hφ

end KillingDuality

end LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LinearMap.BilinForm

section EndTraceForm

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

noncomputable def endTraceForm : BilinForm R (Module.End R M) :=
  LinearMap.compr₂ (LinearMap.mul R (Module.End R M)) (LinearMap.trace R M)

theorem endTraceForm_def : endTraceForm R M =
    LinearMap.compr₂ (LinearMap.mul R (Module.End R M)) (LinearMap.trace R M) := by rfl

@[simp, grind =]
theorem endTraceForm_apply (A B : Module.End R M) :
    endTraceForm R M A B = LinearMap.trace R M (A ∘ₗ B) := by rfl

theorem endTraceForm_comm (A B : Module.End R M) :
    endTraceForm R M A B = endTraceForm R M B A := LinearMap.trace_mul_comm R A B

theorem endTraceForm_isSymm : (endTraceForm R M).IsSymm := ⟨endTraceForm_comm R M⟩

theorem endTraceForm_lieInvariant : (endTraceForm R M).lieInvariant (Module.End R M) := by
  intro A B C
  rw [endTraceForm_apply, endTraceForm_apply, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket]
  simp only [← Module.End.mul_eq_comp, sub_mul, mul_sub, map_sub, neg_sub, mul_assoc]
  rw [LinearMap.trace_mul_cycle' R A B C, LinearMap.trace_mul_cycle' R C A B]

end EndTraceForm

end LinearMap.BilinForm

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem hasFormRatio_ad_endTraceForm_iff (κ : BilinForm R L) (m : R) :
    (LieAlgebra.ad R L).HasFormRatio κ (BilinForm.endTraceForm R L) m ↔
      killingForm R L = m • κ := by
  rw [LieHom.hasFormRatio_iff_comp_eq_smul]
  have hcomp : (BilinForm.endTraceForm R L).comp
      (LieAlgebra.ad R L).toLinearMap (LieAlgebra.ad R L).toLinearMap = killingForm R L := by
    ext x y; simp [BilinForm.comp_apply, killingForm_apply_apply]
  rw [hcomp]

end LieAlgebra

namespace LieAlgebra.SpecialLinear

section TraceBilinForm

variable (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]

def traceBilinForm : BilinForm R (sl n R) :=
  (TauCeti.traceBilinForm R n).comp (sl n R).incl.toLinearMap (sl n R).incl.toLinearMap

theorem traceBilinForm_def : traceBilinForm n R =
    (TauCeti.traceBilinForm R n).comp (sl n R).incl.toLinearMap (sl n R).incl.toLinearMap := by rfl

@[simp, grind =]
theorem traceBilinForm_apply (X Y : sl n R) :
    traceBilinForm n R X Y = ((X : Matrix n n R) * Y).trace := by
  rw [traceBilinForm_def, BilinForm.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    TauCeti.traceBilinForm_apply]

theorem traceBilinForm_comm (X Y : sl n R) :
    traceBilinForm n R X Y = traceBilinForm n R Y X := by
  rw [traceBilinForm_apply, traceBilinForm_apply, Matrix.trace_mul_comm]

theorem traceBilinForm_isSymm : (traceBilinForm n R).IsSymm := ⟨traceBilinForm_comm n R⟩

theorem traceBilinForm_lieInvariant : (traceBilinForm n R).lieInvariant (sl n R) :=
  BilinForm.lieInvariant.compl₁₂ (TauCeti.traceBilinForm_lieInvariant R n) (sl n R).incl

theorem traceBilinForm_nondegenerate (hn : IsUnit (Fintype.card n : R)) :
    (traceBilinForm n R).Nondegenerate := by
  obtain ⟨u, hu⟩ := hn
  have hsep : (traceBilinForm n R).SeparatingLeft := by
    intro X hX; apply Subtype.ext; apply (TauCeti.traceBilinForm_nondegenerate R n).1; intro Z
    let c : R := (↑(u⁻¹) : R) * Z.trace
    let Y : Matrix n n R := Z - c • (1 : Matrix n n R)
    have hY_mem : Y ∈ sl n R := by
      rw [mem_sl_iff]
      simp only [Y, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, c]
      rw [mul_assoc, mul_comm Z.trace, ← mul_assoc, ← hu, Units.inv_mul, one_mul, sub_self]
    have hXY : ((X : Matrix n n R) * Y).trace = 0 := by
      simpa [traceBilinForm_apply] using hX ⟨Y, hY_mem⟩
    have hX1 : ((X : Matrix n n R) * (c • (1 : Matrix n n R))).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, mem_sl_iff.mp X.2, smul_zero]
    rw [TauCeti.traceBilinForm_apply, show Z = Y + c • (1 : Matrix n n R) by simp [Y],
      Matrix.mul_add, Matrix.trace_add, hXY, hX1, add_zero]
  exact (traceBilinForm_isSymm n R).isRefl.nondegenerate_iff_separatingLeft.mpr hsep

private def slProj (i₀ : n) : Matrix n n R →ₗ[R] sl n R where
  toFun Z := ⟨Z - Z.trace • Matrix.single i₀ i₀ (1 : R), by rw [mem_sl_iff]; simp⟩
  map_add' Z W := by
    apply Subtype.ext; simp only [AddMemClass.coe_add, Matrix.trace_add, add_smul]; abel
  map_smul' c Z := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, Matrix.trace_smul, smul_eq_mul, smul_sub,
      smul_smul]

theorem killingForm_eq_smul_traceBilinForm :
    killingForm R (sl n R) = (2 * (Fintype.card n : R)) • traceBilinForm n R := by
  ext X Y; simp only [LinearMap.smul_apply, smul_eq_mul, traceBilinForm_apply]
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have : Subsingleton (sl n R) := inferInstance
    rw [killingForm_apply_apply, Subsingleton.elim (ad R (sl n R) X ∘ₗ ad R (sl n R) Y) 0,
      map_zero, Fintype.card_eq_zero]; simp
  · set L : Matrix n n R →ₗ[R] Matrix n n R :=
      ad R (Matrix n n R) (X : Matrix n n R) ∘ₗ ad R (Matrix n n R) (Y : Matrix n n R)
    have hrestrict : slProj n R i₀ ∘ₗ L ∘ₗ (sl n R).incl.toLinearMap =
        ad R (sl n R) X ∘ₗ ad R (sl n R) Y := by ext1 W; apply Subtype.ext; simp [slProj, L]
    have hproj_L : (sl n R).incl.toLinearMap ∘ₗ slProj n R i₀ ∘ₗ L = L := by
      ext1 Z
      have hLZ : (L Z).trace = 0 := by simp [L, ad_apply, matrix_trace_commutator_zero]
      simp [slProj, hLZ]
    rw [killingForm_apply_apply, ← hrestrict, ← LinearMap.comp_assoc,
      LinearMap.trace_comp_comm', hproj_L]
    have hgl := Matrix.killingForm_apply (X : Matrix n n R) (Y : Matrix n n R)
    rw [killingForm_apply_apply] at hgl; rw [hgl, mem_sl_iff.mp X.2]; ring

theorem hasFormRatio_ad_traceBilinForm :
    (LieAlgebra.ad R (sl n R)).HasFormRatio (traceBilinForm n R)
      (BilinForm.endTraceForm R (sl n R)) (2 * (Fintype.card n : R)) :=
  (LieAlgebra.hasFormRatio_ad_endTraceForm_iff (traceBilinForm n R) _).mpr
    (killingForm_eq_smul_traceBilinForm n R)

theorem hasFormRatio_ad_comp_of_hasFormRatio_traceBilinForm {𝔤 : Type*} [LieRing 𝔤]
    [LieAlgebra R 𝔤] {κ : BilinForm R 𝔤} {φ : 𝔤 →ₗ⁅R⁆ sl n R} {m : R}
    (hφ : φ.HasFormRatio κ (traceBilinForm n R) m) :
    ((LieAlgebra.ad R (sl n R)).comp φ).HasFormRatio κ
      (BilinForm.endTraceForm R (sl n R)) (2 * (Fintype.card n : R) * m) :=
  (hasFormRatio_ad_traceBilinForm n R).comp hφ

end TraceBilinForm

section Embedding

variable (R : Type*) [CommRing R]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem trace_glEmbedding (f : m ↪ n) (A : Matrix m m R) :
    (TauCeti.glEmbedding R f A).trace = A.trace := by
  rw [TauCeti.glEmbedding_eq_sum_single, Matrix.trace_sum]; simp only [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; exact Matrix.trace_single_eq_of_ne _ _ _ (fun h ↦ hba (f.injective h).symm)
  · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem glEmbedding_mul (f : m ↪ n) (A B : Matrix m m R) :
    TauCeti.glEmbedding R f A * TauCeti.glEmbedding R f B = TauCeti.glEmbedding R f (A * B) := by
  simp only [TauCeti.glEmbedding_apply, Matrix.mul_assoc]
  rw [show (1 : Matrix n n R).submatrix f id *
      ((1 : Matrix n n R).submatrix id f * (B * (1 : Matrix n n R).submatrix f id)) =
      B * (1 : Matrix n n R).submatrix f id by
    rw [← Matrix.mul_assoc, Matrix.submatrix_one_mul_submatrix_one, Matrix.one_mul]]

def slEmbedding (f : m ↪ n) : sl m R →ₗ⁅R⁆ sl n R where
  toFun X := ⟨TauCeti.glEmbedding R f X.1, by
    rw [mem_sl_iff, trace_glEmbedding]; exact mem_sl_iff.mp X.2⟩
  map_add' X Y := Subtype.ext (map_add (TauCeti.glEmbedding R f) X.1 Y.1)
  map_smul' c X := Subtype.ext (map_smul (TauCeti.glEmbedding R f) c X.1)
  map_lie' {X Y} := Subtype.ext ((TauCeti.glEmbedding R f).map_lie X.1 Y.1)

@[simp, grind =]
theorem val_slEmbedding (f : m ↪ n) (X : sl m R) :
    (slEmbedding R f X : Matrix n n R) = TauCeti.glEmbedding R f X.1 := by rfl

theorem slEmbedding_injective (f : m ↪ n) : Function.Injective (slEmbedding R f) :=
  fun _ _ h ↦ Subtype.ext (TauCeti.glEmbedding_injective f (congrArg Subtype.val h))

theorem hasFormRatio_slEmbedding (f : m ↪ n) :
    (slEmbedding R f).HasFormRatio (traceBilinForm m R) (traceBilinForm n R) 1 := fun X Y ↦ by
  simp only [traceBilinForm_apply, val_slEmbedding, glEmbedding_mul, trace_glEmbedding, one_mul]

end Embedding

section Witnesses

private theorem traceBilinForm_sl2_cartan_self :
    traceBilinForm (Fin 2) ℚ
      (singleSubSingle (0 : Fin 2) 1 1) (singleSubSingle (0 : Fin 2) 1 1) = 2 := by
  rw [traceBilinForm_apply]
  simp only [val_singleSubSingle, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.single_apply]; norm_num

theorem hasFormRatio_sl2ToSl3_witness :
    (slEmbedding ℚ (Fin.castLEEmb (by decide : 2 ≤ 3))).HasFormRatio
      (traceBilinForm (Fin 2) ℚ) (traceBilinForm (Fin 3) ℚ) 1 :=
  hasFormRatio_slEmbedding ℚ (Fin.castLEEmb (by decide : 2 ≤ 3))

theorem adjointRetract_sl2ToSl3_witness :
    let emb : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide : 2 ≤ 3)
    let φ : sl (Fin 2) ℚ →ₗ⁅ℚ⁆ sl (Fin 3) ℚ := slEmbedding ℚ emb
    let h2 := traceBilinForm_nondegenerate (Fin 2) ℚ (by simp)
    let h3 := traceBilinForm_nondegenerate (Fin 3) ℚ (by simp)
    let r := BilinForm.adjointRetract ((traceBilinForm (Fin 2) ℚ).toDual h2)
      ((traceBilinForm (Fin 3) ℚ).toDual h3) φ.toLinearMap 1
    let H : sl (Fin 2) ℚ := singleSubSingle (0 : Fin 2) 1 1
    let E02 : sl (Fin 3) ℚ := single (0 : Fin 3) 2 (by decide) 1
    r ∘ₗ φ.toLinearMap = LinearMap.id ∧ H ≠ 0 ∧ r (φ H) = H ∧ E02 ≠ 0 ∧ r E02 = 0 := by
  intro emb φ h2 h3 r H E02
  have hcomp : r ∘ₗ φ.toLinearMap = LinearMap.id :=
    BilinForm.adjointRetract_comp (fun _ _ ↦ BilinForm.toDual_def h2)
      (fun _ _ ↦ BilinForm.toDual_def h3) one_ne_zero (hasFormRatio_slEmbedding ℚ emb)
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun X : sl (Fin 2) ℚ ↦ (X : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h0
    simp [H, val_singleSubSingle] at hv
  have hrH : r (φ H) = H := by
    simpa using congrArg (fun L : sl (Fin 2) ℚ →ₗ[ℚ] sl (Fin 2) ℚ ↦ L H) hcomp
  have hE02_ne : E02 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun X : sl (Fin 3) ℚ ↦ (X : Matrix (Fin 3) (Fin 3) ℚ) 0 2) h0
    simp [E02, val_single] at hv
  have hrE02 : r E02 = 0 := by
    rw [← LinearMap.mem_ker, BilinForm.ker_adjointRetract (κ₂ := traceBilinForm (Fin 3) ℚ) _
        (fun _ _ ↦ BilinForm.toDual_def h3) (traceBilinForm_isSymm (Fin 3) ℚ).isRefl _ one_ne_zero,
      BilinForm.mem_orthogonal_iff]
    rintro _ ⟨X, rfl⟩
    simp only [LieHom.coe_toLinearMap, traceBilinForm_apply, φ, val_slEmbedding, E02, val_single,
      Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    exact TauCeti.glEmbedding_apply_apply_of_notMem_range_left emb X.1
      (by rintro ⟨i, hi⟩; fin_cases i <;> simp [emb] at hi) 0
  exact ⟨hcomp, hH_ne, hrH, hE02_ne, hrE02⟩

theorem hasFormRatio_ad_sl2_witness :
    (LieAlgebra.ad ℚ (sl (Fin 2) ℚ)).HasFormRatio (traceBilinForm (Fin 2) ℚ)
      (BilinForm.endTraceForm ℚ (sl (Fin 2) ℚ)) 4 := by
  have h := hasFormRatio_ad_traceBilinForm (Fin 2) ℚ
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℚ) * 2 = 4 by norm_num] using h

theorem not_hasFormRatio_id_sl2_zero_witness :
    ¬ (LieHom.id : sl (Fin 2) ℚ →ₗ⁅ℚ⁆ sl (Fin 2) ℚ).HasFormRatio
      (traceBilinForm (Fin 2) ℚ) (traceBilinForm (Fin 2) ℚ) 0 := by
  intro h
  have hH := h (singleSubSingle (0 : Fin 2) 1 1) (singleSubSingle (0 : Fin 2) 1 1)
  rw [LieHom.id_apply, traceBilinForm_sl2_cartan_self, zero_mul] at hH; norm_num at hH

theorem not_hasFormRatio_sl2ToSl3_zero_witness :
    ¬ (slEmbedding ℚ (Fin.castLEEmb (by decide : 2 ≤ 3))).HasFormRatio
      (traceBilinForm (Fin 2) ℚ) (traceBilinForm (Fin 3) ℚ) 0 := by
  intro h
  have hne : traceBilinForm (Fin 2) ℚ ≠ 0 := fun h0 ↦ by
    have hH := traceBilinForm_sl2_cartan_self; rw [h0] at hH; norm_num at hH
  have h01 : (1 : ℚ) = 0 := hasFormRatio_sl2ToSl3_witness.unique hne h
  norm_num at h01

end Witnesses

end LieAlgebra.SpecialLinear
