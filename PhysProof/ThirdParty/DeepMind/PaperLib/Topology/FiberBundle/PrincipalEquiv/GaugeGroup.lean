/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Topology/FiberBundle/PrincipalEquiv/GaugeGroup.lean).
Modifications: rewrote `PaperLib.*` / `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`
(retained Lean 4.36 `module` headers verbatim).
-/

module

public import PhysProof.ThirdParty.DeepMind.PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic

/-! The Gauge Group of a Principal Bundle and Conjugation-Equivariant Maps — Building on `PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic`, this module develops the gauge. -/

public section

open Bundle MulOpposite Set Topology
open TauCeti (PrincipalBundle)
open TauCeti.PrincipalBundle (Equiv GlobalTrivialization division division_self
  division_smul_left division_smul_right smul_division globalTrivializationEquiv
  globalTrivializationEquiv_def)

namespace Bundle.PrincipalBundle

section GaugeGroupCore

abbrev GaugeGroup (G : Type*) [Group G] [TopologicalSpace G] {B : Type*}
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)] :=
  Equiv G P P

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*}
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]

instance instGroupGaugeGroup : Group (GaugeGroup G P) where
  mul Ψ Φ := Φ.trans Ψ
  one := TauCeti.PrincipalBundle.Equiv.refl G P
  inv Φ := Φ.symm
  mul_assoc Θ Ψ Φ := (TauCeti.PrincipalBundle.Equiv.trans_assoc Φ Ψ Θ).symm
  one_mul Φ := TauCeti.PrincipalBundle.Equiv.trans_refl Φ
  mul_one Φ := TauCeti.PrincipalBundle.Equiv.refl_trans Φ
  inv_mul_cancel Φ := TauCeti.PrincipalBundle.Equiv.trans_symm Φ

namespace GaugeGroup

theorem one_def : (1 : GaugeGroup G P) = TauCeti.PrincipalBundle.Equiv.refl G P :=
  (rfl)

theorem mul_def (Ψ Φ : GaugeGroup G P) : Ψ * Φ = Φ.trans Ψ :=
  (rfl)

theorem inv_def (Φ : GaugeGroup G P) : Φ⁻¹ = Φ.symm :=
  (rfl)

@[simp, grind =]
theorem one_equivAt (b : B) (p : P b) :
    (1 : GaugeGroup G P).equivAt b p = p :=
  TauCeti.PrincipalBundle.Equiv.equivAt_refl b p

@[simp, grind =]
theorem mul_equivAt (Ψ Φ : GaugeGroup G P) (b : B) (p : P b) :
    (Ψ * Φ).equivAt b p = Ψ.equivAt b (Φ.equivAt b p) :=
  TauCeti.PrincipalBundle.Equiv.equivAt_trans Φ Ψ b p

@[simp, grind =]
theorem inv_equivAt (Φ : GaugeGroup G P) (b : B) (p : P b) :
    (Φ⁻¹).equivAt b p = (Φ.equivAt b).symm p :=
  by rw [inv_def, TauCeti.PrincipalBundle.Equiv.equivAt_symm]

@[simp]
theorem toHomeomorph_one :
    (1 : GaugeGroup G P).toHomeomorph = Homeomorph.refl (TotalSpace G P) :=
  TauCeti.PrincipalBundle.Equiv.toHomeomorph_refl

@[simp]
theorem toHomeomorph_mul (Ψ Φ : GaugeGroup G P) :
    (Ψ * Φ).toHomeomorph = Φ.toHomeomorph.trans Ψ.toHomeomorph :=
  TauCeti.PrincipalBundle.Equiv.toHomeomorph_trans Φ Ψ

@[simp]
theorem toHomeomorph_inv (Φ : GaugeGroup G P) :
    (Φ⁻¹).toHomeomorph = Φ.toHomeomorph.symm :=
  TauCeti.PrincipalBundle.Equiv.toHomeomorph_symm Φ

def pullbackMonoidHom {B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] (f : C(B', B)) :
    GaugeGroup G P →* GaugeGroup G ((⇑f) *ᵖ P) where
  toFun Φ := Φ.pullback f
  map_one' := TauCeti.PrincipalBundle.Equiv.pullback_refl f
  map_mul' Ψ Φ := TauCeti.PrincipalBundle.Equiv.pullback_trans Φ Ψ f

theorem pullbackMonoidHom_def {B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    (f : C(B', B)) :
    (pullbackMonoidHom f : GaugeGroup G P →* GaugeGroup G ((⇑f) *ᵖ P)) =
      { toFun := fun Φ ↦ Φ.pullback f
        map_one' := TauCeti.PrincipalBundle.Equiv.pullback_refl f
        map_mul' := fun Ψ Φ ↦ TauCeti.PrincipalBundle.Equiv.pullback_trans Φ Ψ f } :=
  (rfl)

@[simp, grind =]
theorem pullbackMonoidHom_apply {B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    (f : C(B', B)) (Φ : GaugeGroup G P) :
    pullbackMonoidHom f Φ = Φ.pullback f :=
  (rfl)

end GaugeGroup

def Equiv.gaugeGroupMulEquiv (Φ : Equiv G P Q) : GaugeGroup G P ≃* GaugeGroup G Q where
  toFun α := (Φ.symm.trans α).trans Φ
  invFun β := (Φ.trans β).trans Φ.symm
  left_inv α := by
    ext b p
    simp
  right_inv β := by
    ext b q
    simp
  map_mul' α₁ α₂ := by
    ext b q
    simp

theorem Equiv.gaugeGroupMulEquiv_def (Φ : Equiv G P Q) :
    Equiv.gaugeGroupMulEquiv Φ =
      { toFun := fun α ↦ (Φ.symm.trans α).trans Φ
        invFun := fun β ↦ (Φ.trans β).trans Φ.symm
        left_inv := fun α ↦ by ext b p; simp
        right_inv := fun β ↦ by ext b q; simp
        map_mul' := fun α₁ α₂ ↦ by ext b q; simp } :=
  (rfl)

@[simp, grind =]
theorem Equiv.gaugeGroupMulEquiv_apply_equivAt (Φ : Equiv G P Q) (α : GaugeGroup G P)
    (b : B) (q : Q b) :
    (Equiv.gaugeGroupMulEquiv Φ α).equivAt b q =
      Φ.equivAt b (α.equivAt b ((Φ.equivAt b).symm q)) := by
  change ((Φ.symm.trans α).trans Φ).equivAt b q = _
  simp

@[simp, grind =]
theorem Equiv.gaugeGroupMulEquiv_symm_apply_equivAt (Φ : Equiv G P Q) (β : GaugeGroup G Q)
    (b : B) (p : P b) :
    ((Equiv.gaugeGroupMulEquiv Φ).symm β).equivAt b p =
      (Φ.equivAt b).symm (β.equivAt b (Φ.equivAt b p)) := by
  change ((Φ.trans β).trans Φ.symm).equivAt b p = _
  simp

@[simp]
theorem Equiv.gaugeGroupMulEquiv_refl :
    Equiv.gaugeGroupMulEquiv (TauCeti.PrincipalBundle.Equiv.refl G P) =
      MulEquiv.refl (GaugeGroup G P) := by
  ext α b p
  simp [TauCeti.PrincipalBundle.Equiv.refl_def]

@[simp]
theorem Equiv.gaugeGroupMulEquiv_symm (Φ : Equiv G P Q) :
    Equiv.gaugeGroupMulEquiv Φ.symm = (Equiv.gaugeGroupMulEquiv Φ).symm := by
  ext β b p
  simp

@[simp]
theorem Equiv.gaugeGroupMulEquiv_trans {R : B → Type*}
    [TopologicalSpace (TotalSpace G R)] [∀ b, MulAction Gᵐᵒᵖ (R b)]
    (Φ : Equiv G P Q) (Ψ : Equiv G Q R) :
    Equiv.gaugeGroupMulEquiv (Φ.trans Ψ) =
      (Equiv.gaugeGroupMulEquiv Φ).trans (Equiv.gaugeGroupMulEquiv Ψ) := by
  ext α b r
  simp [TauCeti.PrincipalBundle.Equiv.trans_def]

end GaugeGroupCore

section ConjEquivariantSubgroup

def conjEquivariantSubgroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B : Type*} (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] : Subgroup C(TotalSpace G P, G) where
  carrier := {τ : C(TotalSpace G P, G) |
    ∀ (b : B) (p : P b) (g : G), τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g}
  mul_mem' {τ₁ τ₂} h₁ h₂ b p g := by
    rw [ContinuousMap.mul_apply, h₁ b p g, h₂ b p g, ContinuousMap.mul_apply]
    simp only [mul_assoc, mul_inv_cancel_left]
  one_mem' _ _ g := by
    simp
  inv_mem' {τ} hτ b p g := by
    simp only [ContinuousMap.inv_apply, hτ b p g, mul_inv_rev, inv_inv, mul_assoc]

theorem conjEquivariantSubgroup_def (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {B : Type*} (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] :
    (conjEquivariantSubgroup G P).carrier =
      {τ : C(TotalSpace G P, G) |
        ∀ (b : B) (p : P b) (g : G), τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g} :=
  (rfl)

@[simp, grind =]
theorem mem_conjEquivariantSubgroup_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {B : Type*} {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] {τ : C(TotalSpace G P, G)} :
    τ ∈ conjEquivariantSubgroup G P ↔
      ∀ (b : B) (p : P b) (g : G), τ ⟨b, op g • p⟩ = g⁻¹ * τ ⟨b, p⟩ * g :=
  Iff.rfl

end ConjEquivariantSubgroup

section GaugeGroupConjIsomorphism

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

private def gaugeOfConjEquivariant (τ : conjEquivariantSubgroup G P) : GaugeGroup G P where
  equivAt b :=
    { toFun := fun p ↦ op ((τ : C(TotalSpace G P, G)) ⟨b, p⟩) • p
      invFun := fun p ↦ op (((τ : C(TotalSpace G P, G)) ⟨b, p⟩)⁻¹) • p
      left_inv := fun p ↦ by
        dsimp only
        have hτ := mem_conjEquivariantSubgroup_iff.mp τ.2 b p
          ((τ : C(TotalSpace G P, G)) ⟨b, p⟩)
        rw [inv_mul_cancel, one_mul] at hτ
        rw [hτ, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
      right_inv := fun p ↦ by
        dsimp only
        have hτ := mem_conjEquivariantSubgroup_iff.mp τ.2 b p
          (((τ : C(TotalSpace G P, G)) ⟨b, p⟩)⁻¹)
        rw [inv_inv, mul_inv_cancel_right] at hτ
        rw [hτ, ← mul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul] }
  continuous_toFun :=
    Continuous.totalSpaceMk_smul (f := π G P) (p := fun x ↦ x.2)
      continuous_id (τ : C(TotalSpace G P, G)).continuous
  continuous_invFun :=
    Continuous.totalSpaceMk_smul (f := π G P) (p := fun x ↦ x.2)
      continuous_id (τ : C(TotalSpace G P, G)).continuous.inv
  equivAt_op_smul' b p g := by
    have hτ := mem_conjEquivariantSubgroup_iff.mp τ.2 b p g
    change op ((τ : C(TotalSpace G P, G)) ⟨b, op g • p⟩) • (op g • p) =
      op g • (op ((τ : C(TotalSpace G P, G)) ⟨b, p⟩) • p)
    rw [hτ, ← mul_smul, ← op_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, op_mul,
      mul_smul]

noncomputable def gaugeGroupMulEquivConjEquivariant :
    GaugeGroup G P ≃* conjEquivariantSubgroup G P where
  toFun Φ :=
    ⟨⟨fun x ↦ division G x.2 (Φ.equivAt x.proj x.2),
        Continuous.division (f := π G P) (p := fun x ↦ x.2)
          (q := fun x ↦ Φ.equivAt x.proj x.2) continuous_id Φ.continuous_toFun⟩,
      fun b p g ↦ by
        change division G (op g • p) (Φ.equivAt b (op g • p)) =
          g⁻¹ * division G p (Φ.equivAt b p) * g
        rw [Φ.equivAt_op_smul, division_smul_right, division_smul_left, mul_assoc]⟩
  invFun := gaugeOfConjEquivariant
  left_inv Φ := by
    ext b p
    exact smul_division p (Φ.equivAt b p)
  right_inv τ := by
    ext x
    rcases x with ⟨b, p⟩
    change division G p (op ((τ : C(TotalSpace G P, G)) ⟨b, p⟩) • p) =
      (τ : C(TotalSpace G P, G)) ⟨b, p⟩
    rw [division_smul_right, division_self, one_mul]
  map_mul' Ψ Φ := by
    ext x
    rcases x with ⟨b, p⟩
    change division G p ((Ψ * Φ).equivAt b p) =
      division G p (Ψ.equivAt b p) * division G p (Φ.equivAt b p)
    rw [GaugeGroup.mul_equivAt]
    conv_lhs => rw [← smul_division (G := G) p (Φ.equivAt b p), Ψ.equivAt_op_smul,
      division_smul_right]

theorem gaugeGroupMulEquivConjEquivariant_def (Φ : GaugeGroup G P) :
    (gaugeGroupMulEquivConjEquivariant Φ : C(TotalSpace G P, G)) =
      ⟨fun x ↦ division G x.2 (Φ.equivAt x.proj x.2),
        Continuous.division (f := π G P) (p := fun x ↦ x.2)
          (q := fun x ↦ Φ.equivAt x.proj x.2) continuous_id Φ.continuous_toFun⟩ :=
  (rfl)

@[simp, grind =]
theorem gaugeGroupMulEquivConjEquivariant_apply (Φ : GaugeGroup G P) (x : TotalSpace G P) :
    (gaugeGroupMulEquivConjEquivariant Φ : C(TotalSpace G P, G)) x =
      division G x.2 (Φ.equivAt x.proj x.2) :=
  (rfl)

@[simp, grind =]
theorem gaugeGroupMulEquivConjEquivariant_symm_apply
    (τ : conjEquivariantSubgroup G P) (b : B) (p : P b) :
    (gaugeGroupMulEquivConjEquivariant.symm τ).equivAt b p =
      op ((τ : C(TotalSpace G P, G)) ⟨b, p⟩) • p :=
  (rfl)

@[simp, grind =]
theorem gaugeGroupMulEquivConjEquivariant_symm_symm_apply
    (τ : conjEquivariantSubgroup G P) (b : B) (p : P b) :
    ((gaugeGroupMulEquivConjEquivariant.symm τ).equivAt b).symm p =
      op (((τ : C(TotalSpace G P, G)) ⟨b, p⟩)⁻¹) • p :=
  (rfl)

end GaugeGroupConjIsomorphism

section AbelianGaugeGroup

variable {B G : Type*} [TopologicalSpace B] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

theorem conjEquivariant_apply_eq_of_comm (τ : conjEquivariantSubgroup G P)
    (b : B) (p q : P b) :
    (τ : C(TotalSpace G P, G)) ⟨b, p⟩ = (τ : C(TotalSpace G P, G)) ⟨b, q⟩ := by
  have hτ := mem_conjEquivariantSubgroup_iff.mp τ.2 b p (division G p q)
  rw [← smul_division (G := G) p q, hτ, mul_comm (division G p q)⁻¹, mul_assoc, inv_mul_cancel,
    mul_one]

noncomputable def conjEquivariantSubgroupMulEquivContinuousMapOfComm :
    conjEquivariantSubgroup G P ≃* C(B, G) where
  toFun τ :=
    { toFun := fun b ↦
        (τ : C(TotalSpace G P, G)) ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩
      continuous_toFun := by
        rw [(FiberBundle.isQuotientMap_proj G P).continuous_iff]
        have heq : (fun x : TotalSpace G P ↦
            (τ : C(TotalSpace G P, G)) ⟨x.proj, (FiberBundle.homeomorphAt G P x.proj).symm 1⟩) =
              (τ : C(TotalSpace G P, G)) := by
          funext x
          exact conjEquivariant_apply_eq_of_comm τ x.proj
            ((FiberBundle.homeomorphAt G P x.proj).symm 1) x.2
        exact heq ▸ (τ : C(TotalSpace G P, G)).continuous }
  invFun f :=
    ⟨f.comp ⟨π G P, FiberBundle.continuous_proj G P⟩, fun b p g ↦ by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]⟩
  left_inv τ := by
    ext x
    exact conjEquivariant_apply_eq_of_comm τ x.proj
      ((FiberBundle.homeomorphAt G P x.proj).symm 1) x.2
  right_inv f := by
    ext b
    rfl
  map_mul' τ₁ τ₂ := by
    ext b
    rfl

theorem conjEquivariantSubgroupMulEquivContinuousMapOfComm_apply
    (τ : conjEquivariantSubgroup G P) (b : B) (p : P b) :
    conjEquivariantSubgroupMulEquivContinuousMapOfComm τ b =
      (τ : C(TotalSpace G P, G)) ⟨b, p⟩ :=
  conjEquivariant_apply_eq_of_comm τ b ((FiberBundle.homeomorphAt G P b).symm 1) p

@[simp, grind =]
theorem conjEquivariantSubgroupMulEquivContinuousMapOfComm_symm_apply
    (f : C(B, G)) (x : TotalSpace G P) :
    ((conjEquivariantSubgroupMulEquivContinuousMapOfComm (P := P).symm f :
        conjEquivariantSubgroup G P) : C(TotalSpace G P, G)) x = f x.proj :=
  (rfl)

noncomputable def gaugeGroupMulEquivContinuousMapOfComm :
    GaugeGroup G P ≃* C(B, G) :=
  gaugeGroupMulEquivConjEquivariant.trans conjEquivariantSubgroupMulEquivContinuousMapOfComm

theorem gaugeGroupMulEquivContinuousMapOfComm_def :
    (gaugeGroupMulEquivContinuousMapOfComm (G := G) (P := P)) =
      gaugeGroupMulEquivConjEquivariant.trans
        conjEquivariantSubgroupMulEquivContinuousMapOfComm :=
  (rfl)

theorem gaugeGroupMulEquivContinuousMapOfComm_apply
    (Φ : GaugeGroup G P) (b : B) (p : P b) :
    gaugeGroupMulEquivContinuousMapOfComm Φ b = division G p (Φ.equivAt b p) :=
  conjEquivariantSubgroupMulEquivContinuousMapOfComm_apply
    (gaugeGroupMulEquivConjEquivariant Φ) b p

@[simp, grind =]
theorem gaugeGroupMulEquivContinuousMapOfComm_symm_apply
    (f : C(B, G)) (b : B) (p : P b) :
    (gaugeGroupMulEquivContinuousMapOfComm (P := P).symm f).equivAt b p = op (f b) • p :=
  (rfl)

end AbelianGaugeGroup

section TrivialBundleGaugeGroup

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def gaugeGroupTrivialMulEquiv : GaugeGroup G (Bundle.Trivial B G) ≃* C(B, G) where
  toFun Φ :=
    { toFun := fun b ↦ Φ.equivAt b 1
      continuous_toFun := by
        have hsec : Continuous fun b : B ↦
            (⟨b, (1 : G)⟩ : TotalSpace G (Bundle.Trivial B G)) :=
          (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
            (continuous_id.prodMk continuous_const)
        exact continuous_snd.comp
          ((Bundle.Trivial.homeomorphProd B G).continuous.comp (Φ.continuous_toFun.comp hsec)) }
  invFun a :=
    { equivAt := fun b ↦ _root_.Equiv.mulLeft (a b)
      continuous_toFun := by
        let hp := (Bundle.Trivial.homeomorphProd B G).continuous
        exact (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
          ((continuous_fst.comp hp).prodMk
            ((a.continuous.comp (continuous_fst.comp hp)).mul (continuous_snd.comp hp)))
      continuous_invFun := by
        let hp := (Bundle.Trivial.homeomorphProd B G).continuous
        exact (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
          ((continuous_fst.comp hp).prodMk
            ((a.continuous.comp (continuous_fst.comp hp)).inv.mul (continuous_snd.comp hp)))
      equivAt_op_smul' := fun b p g ↦ by
        change a b * (p * g) = a b * p * g
        exact (mul_assoc (a b) p g).symm }
  left_inv Φ := by
    ext b g
    change Φ.equivAt b 1 * g = Φ.equivAt b g
    have h := Φ.equivAt_op_smul b (1 : G) g
    rw [op_smul_eq_mul, op_smul_eq_mul, one_mul] at h
    exact h.symm
  right_inv a := by
    ext b
    exact mul_one (a b)
  map_mul' Ψ Φ := by
    ext b
    change (Ψ * Φ).equivAt b 1 = Ψ.equivAt b 1 * Φ.equivAt b 1
    rw [GaugeGroup.mul_equivAt]
    have h := Ψ.equivAt_op_smul b (1 : G) (Φ.equivAt b 1)
    rw [op_smul_eq_mul, op_smul_eq_mul, one_mul] at h
    exact h

@[simp, grind =]
theorem gaugeGroupTrivialMulEquiv_apply (Φ : GaugeGroup G (Bundle.Trivial B G)) (b : B) :
    gaugeGroupTrivialMulEquiv Φ b = Φ.equivAt b 1 :=
  (rfl)

@[simp, grind =]
theorem gaugeGroupTrivialMulEquiv_symm_apply (a : C(B, G)) (b : B)
    (g : Bundle.Trivial B G b) :
    (gaugeGroupTrivialMulEquiv.symm a).equivAt b g = a b * g :=
  (rfl)

noncomputable def GlobalTrivialization.gaugeGroupMulEquiv
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (τ : GlobalTrivialization G P) : GaugeGroup G P ≃* C(B, G) :=
  (Equiv.gaugeGroupMulEquiv (globalTrivializationEquiv τ)).trans gaugeGroupTrivialMulEquiv

theorem GlobalTrivialization.gaugeGroupMulEquiv_def
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (τ : GlobalTrivialization G P) :
    GlobalTrivialization.gaugeGroupMulEquiv τ =
      (Equiv.gaugeGroupMulEquiv (globalTrivializationEquiv τ)).trans gaugeGroupTrivialMulEquiv :=
  (rfl)

@[simp, grind =]
theorem GlobalTrivialization.gaugeGroupMulEquiv_apply
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (τ : GlobalTrivialization G P) (Φ : GaugeGroup G P) (b : B) :
    GlobalTrivialization.gaugeGroupMulEquiv τ Φ b =
      τ.equivAt b (Φ.equivAt b (τ.sectionValue b)) := by
  rw [gaugeGroupMulEquiv_def, MulEquiv.trans_apply, gaugeGroupTrivialMulEquiv_apply,
    Equiv.gaugeGroupMulEquiv_apply_equivAt, globalTrivializationEquiv_def]
  change τ.equivAt b (Φ.equivAt b ((τ.equivAt b).symm 1)) =
    τ.equivAt b (Φ.equivAt b (τ.sectionValue b))
  rw [τ.equivAt_symm_apply b 1, op_one, one_smul]

@[simp, grind =]
theorem GlobalTrivialization.gaugeGroupMulEquiv_symm_apply
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (τ : GlobalTrivialization G P) (a : C(B, G)) (b : B) (p : P b) :
    ((GlobalTrivialization.gaugeGroupMulEquiv τ).symm a).equivAt b p =
      (τ.equivAt b).symm (a b * τ.equivAt b p) := by
  rw [gaugeGroupMulEquiv_def, MulEquiv.symm_trans_apply,
    Equiv.gaugeGroupMulEquiv_symm_apply_equivAt, gaugeGroupTrivialMulEquiv_symm_apply,
    globalTrivializationEquiv_def]
  rfl

end TrivialBundleGaugeGroup

section Witnesses

def realIntUnitsFlipGauge : GaugeGroup ℤˣ (Bundle.Trivial ℝ ℤˣ) :=
  gaugeGroupTrivialMulEquiv.symm (ContinuousMap.const ℝ (-1 : ℤˣ))

theorem realIntUnitsFlipGauge_def :
    realIntUnitsFlipGauge =
      gaugeGroupTrivialMulEquiv.symm (ContinuousMap.const ℝ (-1 : ℤˣ)) :=
  (rfl)

@[simp, grind =]
theorem realIntUnitsFlipGauge_equivAt (x : ℝ) (g : Bundle.Trivial ℝ ℤˣ x) :
    realIntUnitsFlipGauge.equivAt x g = (-1 : ℤˣ) * g :=
  (rfl)

theorem realIntUnitsFlipGauge_ne_one : realIntUnitsFlipGauge ≠ 1 := by
  intro h
  have h0 : realIntUnitsFlipGauge.equivAt (0 : ℝ) (1 : ℤˣ) =
      (1 : GaugeGroup ℤˣ (Bundle.Trivial ℝ ℤˣ)).equivAt (0 : ℝ) (1 : ℤˣ) :=
    congrArg (fun Φ ↦ Φ.equivAt (0 : ℝ) (1 : ℤˣ)) h
  rw [realIntUnitsFlipGauge_equivAt, GaugeGroup.one_equivAt, mul_one] at h0
  exact absurd (congrArg Units.val h0) (by decide)

@[simp]
theorem realIntUnitsFlipGauge_mul_self :
    realIntUnitsFlipGauge * realIntUnitsFlipGauge = 1 := by
  ext x g
  rw [GaugeGroup.mul_equivAt, realIntUnitsFlipGauge_equivAt, realIntUnitsFlipGauge_equivAt,
    ← mul_assoc, GaugeGroup.one_equivAt]
  have hneg : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
  rw [hneg, one_mul]

instance instNontrivialGaugeGroupRealIntUnits :
    Nontrivial (GaugeGroup ℤˣ (Bundle.Trivial ℝ ℤˣ)) :=
  ⟨⟨realIntUnitsFlipGauge, 1, realIntUnitsFlipGauge_ne_one⟩⟩

noncomputable instance instNontrivialConjEquivariantSubgroupRealIntUnits :
    Nontrivial (conjEquivariantSubgroup ℤˣ (Bundle.Trivial ℝ ℤˣ)) :=
  gaugeGroupMulEquivConjEquivariant.toEquiv.symm.nontrivial

def realIntUnitsConstOneMap (x : ℝ) : Bundle.Trivial ℝ ℤˣ x → Bundle.Trivial ℝ ℤˣ x :=
  Function.const (Bundle.Trivial ℝ ℤˣ x) (1 : ℤˣ)

theorem realIntUnitsConstOneMap_def (x : ℝ) :
    realIntUnitsConstOneMap x = Function.const (Bundle.Trivial ℝ ℤˣ x) (1 : ℤˣ) :=
  (rfl)

@[simp, grind =]
theorem realIntUnitsConstOneMap_apply (x : ℝ) (g : Bundle.Trivial ℝ ℤˣ x) :
    realIntUnitsConstOneMap x g = (1 : ℤˣ) :=
  (rfl)

theorem continuous_totalSpace_realIntUnitsConstOneMap :
    Continuous fun z : TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ) ↦
      (⟨z.proj, realIntUnitsConstOneMap z.proj z.2⟩ : TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ)) := by
  have hp : Continuous fun z : TotalSpace ℤˣ (Bundle.Trivial ℝ ℤˣ) ↦ z.proj :=
    continuous_fst.comp (Bundle.Trivial.homeomorphProd ℝ ℤˣ).continuous
  exact (Bundle.Trivial.homeomorphProd ℝ ℤˣ).symm.continuous.comp (hp.prodMk continuous_const)

theorem not_equivariant_realIntUnitsConstOneMap :
    ¬ ∀ (x : ℝ) (p : Bundle.Trivial ℝ ℤˣ x) (g : ℤˣ),
      realIntUnitsConstOneMap x (op g • p) = op g • realIntUnitsConstOneMap x p := by
  intro h
  have h0 := h 0 (1 : ℤˣ) (-1 : ℤˣ)
  rw [realIntUnitsConstOneMap_apply, realIntUnitsConstOneMap_apply, op_smul_eq_mul, one_mul] at h0
  exact absurd (congrArg Units.val h0) (by decide)

theorem not_bijective_realIntUnitsConstOneMap (x : ℝ) :
    ¬ Function.Bijective (realIntUnitsConstOneMap x) := by
  rintro ⟨hinj, _⟩
  have heq : (1 : ℤˣ) = (-1 : ℤˣ) := hinj rfl
  exact absurd (congrArg Units.val heq) (by decide)

end Witnesses

end Bundle.PrincipalBundle

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.PrincipalBundle

@[reducible] alias GaugeGroup := Bundle.PrincipalBundle.GaugeGroup

@[reducible] alias instGroupGaugeGroup := Bundle.PrincipalBundle.instGroupGaugeGroup

alias GaugeGroup.one_def := Bundle.PrincipalBundle.GaugeGroup.one_def

alias GaugeGroup.mul_def := Bundle.PrincipalBundle.GaugeGroup.mul_def

alias GaugeGroup.inv_def := Bundle.PrincipalBundle.GaugeGroup.inv_def

alias GaugeGroup.one_equivAt := Bundle.PrincipalBundle.GaugeGroup.one_equivAt

alias GaugeGroup.mul_equivAt := Bundle.PrincipalBundle.GaugeGroup.mul_equivAt

alias GaugeGroup.inv_equivAt := Bundle.PrincipalBundle.GaugeGroup.inv_equivAt

alias GaugeGroup.toHomeomorph_one := Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_one

alias GaugeGroup.toHomeomorph_mul := Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_mul

alias GaugeGroup.toHomeomorph_inv := Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_inv

@[reducible] alias GaugeGroup.pullbackMonoidHom :=
  Bundle.PrincipalBundle.GaugeGroup.pullbackMonoidHom

alias GaugeGroup.pullbackMonoidHom_def :=
  Bundle.PrincipalBundle.GaugeGroup.pullbackMonoidHom_def

alias GaugeGroup.pullbackMonoidHom_apply :=
  Bundle.PrincipalBundle.GaugeGroup.pullbackMonoidHom_apply

@[reducible] alias Equiv.gaugeGroupMulEquiv :=
  Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv

alias Equiv.gaugeGroupMulEquiv_def := Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_def

alias Equiv.gaugeGroupMulEquiv_apply_equivAt :=
  Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_apply_equivAt

alias Equiv.gaugeGroupMulEquiv_symm_apply_equivAt :=
  Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_symm_apply_equivAt

alias Equiv.gaugeGroupMulEquiv_refl := Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_refl

alias Equiv.gaugeGroupMulEquiv_symm := Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_symm

alias Equiv.gaugeGroupMulEquiv_trans := Bundle.PrincipalBundle.Equiv.gaugeGroupMulEquiv_trans

@[reducible] alias conjEquivariantSubgroup :=
  Bundle.PrincipalBundle.conjEquivariantSubgroup

alias conjEquivariantSubgroup_def := Bundle.PrincipalBundle.conjEquivariantSubgroup_def

alias mem_conjEquivariantSubgroup_iff :=
  Bundle.PrincipalBundle.mem_conjEquivariantSubgroup_iff

@[reducible] alias gaugeGroupMulEquivConjEquivariant :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant

alias gaugeGroupMulEquivConjEquivariant_def :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_def

alias gaugeGroupMulEquivConjEquivariant_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_apply

alias gaugeGroupMulEquivConjEquivariant_symm_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_symm_apply

alias gaugeGroupMulEquivConjEquivariant_symm_symm_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_symm_symm_apply

alias conjEquivariant_apply_eq_of_comm :=
  Bundle.PrincipalBundle.conjEquivariant_apply_eq_of_comm

@[reducible] alias conjEquivariantSubgroupMulEquivContinuousMapOfComm :=
  Bundle.PrincipalBundle.conjEquivariantSubgroupMulEquivContinuousMapOfComm

alias conjEquivariantSubgroupMulEquivContinuousMapOfComm_apply :=
  Bundle.PrincipalBundle.conjEquivariantSubgroupMulEquivContinuousMapOfComm_apply

alias conjEquivariantSubgroupMulEquivContinuousMapOfComm_symm_apply :=
  Bundle.PrincipalBundle.conjEquivariantSubgroupMulEquivContinuousMapOfComm_symm_apply

@[reducible] alias gaugeGroupMulEquivContinuousMapOfComm :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm

alias gaugeGroupMulEquivContinuousMapOfComm_def :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_def

alias gaugeGroupMulEquivContinuousMapOfComm_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply

alias gaugeGroupMulEquivContinuousMapOfComm_symm_apply :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_symm_apply

@[reducible] alias gaugeGroupTrivialMulEquiv :=
  Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv

alias gaugeGroupTrivialMulEquiv_apply :=
  Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_apply

alias gaugeGroupTrivialMulEquiv_symm_apply :=
  Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_symm_apply

@[reducible] alias GlobalTrivialization.gaugeGroupMulEquiv :=
  Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv

alias GlobalTrivialization.gaugeGroupMulEquiv_def :=
  Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv_def

alias GlobalTrivialization.gaugeGroupMulEquiv_apply :=
  Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv_apply

alias GlobalTrivialization.gaugeGroupMulEquiv_symm_apply :=
  Bundle.PrincipalBundle.GlobalTrivialization.gaugeGroupMulEquiv_symm_apply

@[reducible] alias realIntUnitsFlipGauge :=
  Bundle.PrincipalBundle.realIntUnitsFlipGauge

alias realIntUnitsFlipGauge_def := Bundle.PrincipalBundle.realIntUnitsFlipGauge_def

alias realIntUnitsFlipGauge_equivAt := Bundle.PrincipalBundle.realIntUnitsFlipGauge_equivAt

alias realIntUnitsFlipGauge_ne_one := Bundle.PrincipalBundle.realIntUnitsFlipGauge_ne_one

alias realIntUnitsFlipGauge_mul_self := Bundle.PrincipalBundle.realIntUnitsFlipGauge_mul_self

alias instNontrivialGaugeGroupRealIntUnits :=
  Bundle.PrincipalBundle.instNontrivialGaugeGroupRealIntUnits

alias instNontrivialConjEquivariantSubgroupRealIntUnits :=
  Bundle.PrincipalBundle.instNontrivialConjEquivariantSubgroupRealIntUnits

@[reducible] alias realIntUnitsConstOneMap :=
  Bundle.PrincipalBundle.realIntUnitsConstOneMap

alias realIntUnitsConstOneMap_def := Bundle.PrincipalBundle.realIntUnitsConstOneMap_def

alias realIntUnitsConstOneMap_apply := Bundle.PrincipalBundle.realIntUnitsConstOneMap_apply

alias continuous_totalSpace_realIntUnitsConstOneMap :=
  Bundle.PrincipalBundle.continuous_totalSpace_realIntUnitsConstOneMap

alias not_equivariant_realIntUnitsConstOneMap :=
  Bundle.PrincipalBundle.not_equivariant_realIntUnitsConstOneMap

alias not_bijective_realIntUnitsConstOneMap :=
  Bundle.PrincipalBundle.not_bijective_realIntUnitsConstOneMap

end TauCeti.PrincipalBundle

