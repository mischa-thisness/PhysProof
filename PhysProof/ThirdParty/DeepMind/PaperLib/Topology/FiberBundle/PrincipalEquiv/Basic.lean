/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Topology/FiberBundle/PrincipalEquiv/Basic.lean).
Modifications: rewrote `PaperLib.*` / `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`
(retained Lean 4.36 `module` headers verbatim).
-/

module

public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
public import TauCeti.Topology.FiberBundle.Principal.Trivialization.Homotopy

/-! Principal Bundle Morphisms, Automatic Invertibility, and Triviality Criteria — Every morphism of topological principal `G`-bundles over a common base `B`—requiring neither. -/

public section

open Bundle MulOpposite Set Topology

namespace TauCeti.PrincipalBundle

section SurjectiveOfEquivariant

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

theorem surjective_of_equivariant {ϕ : ∀ b, P b → Q b}
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    Function.Surjective (ϕ b) := by
  intro q
  let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  exact ⟨op (division G (ϕ b p₀) q) • p₀, by rw [hϕ, smul_division]⟩

end SurjectiveOfEquivariant

section EquivariantBijectivity

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

theorem division_map_eq {ϕ : ∀ b, P b → Q b}
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (b : B) (p₁ p₂ : P b) :
    division G (ϕ b p₁) (ϕ b p₂) = division G p₁ p₂ := by
  rw [division_eq_iff, ← hϕ, smul_division]

theorem injective_of_equivariant {ϕ : ∀ b, P b → Q b}
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    Function.Injective (ϕ b) := by
  intro p₁ p₂ hp
  rw [← smul_division (G := G) p₁ p₂, ← division_map_eq hϕ b p₁ p₂, hp, division_self, op_one,
    one_smul]

theorem bijective_of_equivariant {ϕ : ∀ b, P b → Q b}
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    Function.Bijective (ϕ b) :=
  ⟨injective_of_equivariant hϕ b, surjective_of_equivariant hϕ b⟩

variable (G) in
noncomputable def equivOfEquivariant (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    P b ≃ Q b where
  toFun := ϕ b
  invFun q :=
    let p₀ := (FiberBundle.homeomorphAt G P b).symm 1
    op (division G (ϕ b p₀) q) • p₀
  left_inv p := by
    dsimp only
    rw [division_map_eq hϕ, smul_division]
  right_inv q := by
    dsimp only
    rw [hϕ, smul_division]

theorem equivOfEquivariant_def (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) :
    equivOfEquivariant G ϕ hϕ b =
      { toFun := ϕ b
        invFun := fun q ↦
          let p₀ := (FiberBundle.homeomorphAt G P b).symm 1
          op (division G (ϕ b p₀) q) • p₀
        left_inv := fun p ↦ by dsimp only; rw [division_map_eq hϕ, smul_division]
        right_inv := fun q ↦ by dsimp only; rw [hϕ, smul_division] } :=
  (rfl)

@[simp, grind =]
theorem equivOfEquivariant_apply (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p) (b : B) (p : P b) :
    equivOfEquivariant G ϕ hϕ b p = ϕ b p :=
  (rfl)

theorem equivOfEquivariant_symm_apply (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (b : B) (p : P b) (q : Q b) :
    (equivOfEquivariant G ϕ hϕ b).symm q = op (division G (ϕ b p) q) • p := by
  apply (equivOfEquivariant G ϕ hϕ b).injective
  rw [Equiv.apply_symm_apply, equivOfEquivariant_apply, hϕ, smul_division]

@[simp, grind =]
theorem equivOfEquivariant_symm_op_smul (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (b : B) (q : Q b) (g : G) :
    (equivOfEquivariant G ϕ hϕ b).symm (op g • q) =
      op g • (equivOfEquivariant G ϕ hϕ b).symm q := by
  apply (equivOfEquivariant G ϕ hϕ b).injective
  rw [Equiv.apply_symm_apply, equivOfEquivariant_apply, hϕ,
    ← equivOfEquivariant_apply (G := G) ϕ hϕ, Equiv.apply_symm_apply]

@[simp, grind =]
theorem division_equivOfEquivariant_symm (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (b : B) (q₁ q₂ : Q b) :
    division G ((equivOfEquivariant G ϕ hϕ b).symm q₁)
      ((equivOfEquivariant G ϕ hϕ b).symm q₂) = division G q₁ q₂ := by
  rw [← division_map_eq hϕ b]
  simp only [← equivOfEquivariant_apply (G := G) ϕ hϕ, Equiv.apply_symm_apply]

end EquivariantBijectivity

section AutomaticContinuity

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

theorem continuous_symm_of_equivariant (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q)) :
    Continuous fun y : TotalSpace G Q ↦
      (⟨y.proj, (equivOfEquivariant G ϕ hϕ y.proj).symm y.2⟩ : TotalSpace G P) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  let _ : ∀ b, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
  let e := trivializationAt G P y₀.proj
  have hb₀ : y₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt G P y₀.proj
  let σ : ∀ b, P b := fun b ↦ e.symm b 1
  have hproj : ContinuousAt (π G Q) y₀ := (FiberBundle.continuous_proj G Q).continuousAt
  have hσ_ev :
      (fun y : TotalSpace G Q ↦ TotalSpace.mk' G y.proj (σ y.proj)) =ᶠ[𝓝 y₀]
        fun y : TotalSpace G Q ↦ e.toOpenPartialHomeomorph.symm (y.proj, 1) := by
    filter_upwards [hproj.preimage_mem_nhds (e.open_baseSet.mem_nhds hb₀)] with y hy
    exact e.mk_symm hy 1
  have hσ : ContinuousAt (fun y : TotalSpace G Q ↦ TotalSpace.mk' G y.proj (σ y.proj)) y₀ := by
    refine ((e.continuousAt_symm (e.mem_target.2 hb₀)).comp
      (hproj.prodMk continuousAt_const)).congr_of_eventuallyEq hσ_ev
  have hϕσ :
      ContinuousAt (fun y : TotalSpace G Q ↦ TotalSpace.mk' G y.proj (ϕ y.proj (σ y.proj))) y₀ :=
    hcont.continuousAt.comp hσ
  have hq : ContinuousAt (fun y : TotalSpace G Q ↦ TotalSpace.mk' G y.proj y.2) y₀ :=
    continuousAt_id
  have hdiv :
      ContinuousAt (fun y : TotalSpace G Q ↦ division G (ϕ y.proj (σ y.proj)) y.2) y₀ :=
    hϕσ.division hq
  have hsmul :
      ContinuousAt (fun y : TotalSpace G Q ↦
        TotalSpace.mk' G y.proj (op (division G (ϕ y.proj (σ y.proj)) y.2) • σ y.proj)) y₀ :=
    hσ.totalSpaceMk_smul hdiv
  refine hsmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  exact congrArg (TotalSpace.mk' G y.proj)
    (equivOfEquivariant_symm_apply ϕ hϕ y.proj (σ y.proj) y.2)

theorem continuous_symm_of_equivAt (e : ∀ b, P b ≃ Q b)
    (he : ∀ b (p : P b) (g : G), e b (op g • p) = op g • e b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, e x.proj x.2⟩ : TotalSpace G Q)) :
    Continuous fun y : TotalSpace G Q ↦
      (⟨y.proj, (e y.proj).symm y.2⟩ : TotalSpace G P) := by
  have hsymm : ∀ (b : B) (q : Q b),
      (equivOfEquivariant G (fun b ↦ e b) he b).symm q = (e b).symm q := by
    intro b q
    apply (e b).injective
    rw [Equiv.apply_symm_apply]
    exact (equivOfEquivariant G (fun b ↦ e b) he b).apply_symm_apply q
  simpa only [hsymm] using continuous_symm_of_equivariant (fun b ↦ e b) he hcont

end AutomaticContinuity

section BundledEquiv

structure Equiv (G : Type*) [Group G] [TopologicalSpace G]
    {B : Type*}
    (P Q : B → Type*) [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)] where
  equivAt : ∀ b, P b ≃ Q b
  continuous_toFun :
    Continuous fun x : TotalSpace G P ↦ (⟨x.proj, equivAt x.proj x.2⟩ : TotalSpace G Q)
  continuous_invFun :
    Continuous fun y : TotalSpace G Q ↦ (⟨y.proj, (equivAt y.proj).symm y.2⟩ : TotalSpace G P)
  equivAt_op_smul' : ∀ (b : B) (p : P b) (g : G), equivAt b (op g • p) = op g • equivAt b p

namespace Equiv

section Core

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*}
  {P Q R S : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
  [TopologicalSpace (TotalSpace G R)] [TopologicalSpace (TotalSpace G S)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
  [∀ b, MulAction Gᵐᵒᵖ (R b)] [∀ b, MulAction Gᵐᵒᵖ (S b)]

@[ext]
theorem ext {Φ Ψ : Equiv G P Q} (h : ∀ b p, Φ.equivAt b p = Ψ.equivAt b p) : Φ = Ψ := by
  cases Φ
  cases Ψ
  congr
  funext b
  exact _root_.Equiv.ext (h b)

@[simp, grind =]
theorem equivAt_op_smul (Φ : Equiv G P Q) (b : B) (p : P b) (g : G) :
    Φ.equivAt b (op g • p) = op g • Φ.equivAt b p :=
  Φ.equivAt_op_smul' b p g

@[simp, grind =]
theorem equivAt_symm_op_smul (Φ : Equiv G P Q) (b : B) (q : Q b) (g : G) :
    (Φ.equivAt b).symm (op g • q) = op g • (Φ.equivAt b).symm q := by
  apply (Φ.equivAt b).injective
  rw [_root_.Equiv.apply_symm_apply, Φ.equivAt_op_smul, _root_.Equiv.apply_symm_apply]

def toHomeomorph (Φ : Equiv G P Q) : TotalSpace G P ≃ₜ TotalSpace G Q where
  toFun x := ⟨x.proj, Φ.equivAt x.proj x.2⟩
  invFun y := ⟨y.proj, (Φ.equivAt y.proj).symm y.2⟩
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := Φ.continuous_toFun
  continuous_invFun := Φ.continuous_invFun

theorem toHomeomorph_def (Φ : Equiv G P Q) :
    Φ.toHomeomorph =
      { toFun := fun x ↦ ⟨x.proj, Φ.equivAt x.proj x.2⟩
        invFun := fun y ↦ ⟨y.proj, (Φ.equivAt y.proj).symm y.2⟩
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp
        continuous_toFun := Φ.continuous_toFun
        continuous_invFun := Φ.continuous_invFun } :=
  (rfl)

@[simp, grind =]
theorem toHomeomorph_apply (Φ : Equiv G P Q) (x : TotalSpace G P) :
    Φ.toHomeomorph x = ⟨x.proj, Φ.equivAt x.proj x.2⟩ :=
  (rfl)

@[simp, grind =]
theorem toHomeomorph_symm_apply (Φ : Equiv G P Q) (y : TotalSpace G Q) :
    Φ.toHomeomorph.symm y = ⟨y.proj, (Φ.equivAt y.proj).symm y.2⟩ :=
  (rfl)

@[grind =]
theorem proj_toHomeomorph (Φ : Equiv G P Q) (x : TotalSpace G P) :
    (Φ.toHomeomorph x).proj = x.proj :=
  (rfl)

@[grind =]
theorem proj_toHomeomorph_symm (Φ : Equiv G P Q) (y : TotalSpace G Q) :
    (Φ.toHomeomorph.symm y).proj = y.proj :=
  (rfl)

@[grind =]
theorem toHomeomorph_op_smul (Φ : Equiv G P Q) (x : TotalSpace G P) (g : G) :
    Φ.toHomeomorph (op g • x) = op g • Φ.toHomeomorph x :=
  TotalSpace.mk_inj.mpr (Φ.equivAt_op_smul x.proj x.2 g)

instance instEquivLike : EquivLike (Equiv G P Q) (TotalSpace G P) (TotalSpace G Q) where
  coe Φ := Φ.toHomeomorph
  inv Φ := Φ.toHomeomorph.symm
  left_inv Φ := Φ.toHomeomorph.left_inv
  right_inv Φ := Φ.toHomeomorph.right_inv
  coe_injective' Φ Ψ h _ := by
    ext b p
    exact TotalSpace.mk_inj.mp (congrFun h ⟨b, p⟩)

instance instHomeomorphClass : HomeomorphClass (Equiv G P Q) (TotalSpace G P) (TotalSpace G Q) where
  map_continuous := continuous_toFun
  inv_continuous := continuous_invFun

@[simp, grind =]
theorem apply_eq (Φ : Equiv G P Q) (x : TotalSpace G P) :
    Φ x = ⟨x.proj, Φ.equivAt x.proj x.2⟩ :=
  (rfl)

theorem toHomeomorph_injective :
    Function.Injective (toHomeomorph : Equiv G P Q → TotalSpace G P ≃ₜ TotalSpace G Q) :=
  fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ congrArg (· x) h

variable (G P) in
def refl : Equiv G P P where
  equivAt _ := _root_.Equiv.refl _
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id
  equivAt_op_smul' _ _ _ := rfl

variable (G P) in
theorem refl_def :
    refl G P =
      { equivAt := fun _ ↦ _root_.Equiv.refl _
        continuous_toFun := continuous_id
        continuous_invFun := continuous_id
        equivAt_op_smul' := fun _ _ _ ↦ rfl } :=
  (rfl)

@[simp, grind =]
theorem equivAt_refl (b : B) (p : P b) : (refl G P).equivAt b p = p :=
  (rfl)

@[simp]
theorem toHomeomorph_refl :
    (refl G P).toHomeomorph = Homeomorph.refl (TotalSpace G P) :=
  (rfl)

variable (G P) in
instance instInhabited : Inhabited (Equiv G P P) :=
  ⟨refl G P⟩

def symm (Φ : Equiv G P Q) : Equiv G Q P where
  equivAt b := (Φ.equivAt b).symm
  continuous_toFun := Φ.continuous_invFun
  continuous_invFun := Φ.continuous_toFun
  equivAt_op_smul' := Φ.equivAt_symm_op_smul

theorem symm_def (Φ : Equiv G P Q) :
    Φ.symm =
      { equivAt := fun b ↦ (Φ.equivAt b).symm
        continuous_toFun := Φ.continuous_invFun
        continuous_invFun := Φ.continuous_toFun
        equivAt_op_smul' := Φ.equivAt_symm_op_smul } :=
  (rfl)

@[simp, grind =]
theorem equivAt_symm (Φ : Equiv G P Q) (b : B) :
    Φ.symm.equivAt b = (Φ.equivAt b).symm :=
  (rfl)

@[simp]
theorem symm_symm (Φ : Equiv G P Q) : Φ.symm.symm = Φ :=
  (rfl)

theorem symm_bijective : Function.Bijective (symm : Equiv G P Q → Equiv G Q P) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩

@[simp]
theorem symm_refl : (refl G P).symm = refl G P :=
  (rfl)

@[simp]
theorem toHomeomorph_symm (Φ : Equiv G P Q) :
    Φ.symm.toHomeomorph = Φ.toHomeomorph.symm :=
  (rfl)

def trans (Φ : Equiv G P Q) (Ψ : Equiv G Q R) : Equiv G P R where
  equivAt b := (Φ.equivAt b).trans (Ψ.equivAt b)
  continuous_toFun := Ψ.continuous_toFun.comp Φ.continuous_toFun
  continuous_invFun := Φ.continuous_invFun.comp Ψ.continuous_invFun
  equivAt_op_smul' b p g := by simp

theorem trans_def (Φ : Equiv G P Q) (Ψ : Equiv G Q R) :
    Φ.trans Ψ =
      { equivAt := fun b ↦ (Φ.equivAt b).trans (Ψ.equivAt b)
        continuous_toFun := Ψ.continuous_toFun.comp Φ.continuous_toFun
        continuous_invFun := Φ.continuous_invFun.comp Ψ.continuous_invFun
        equivAt_op_smul' := fun b p g ↦ by simp } :=
  (rfl)

@[simp, grind =]
theorem equivAt_trans (Φ : Equiv G P Q) (Ψ : Equiv G Q R) (b : B) (p : P b) :
    (Φ.trans Ψ).equivAt b p = Ψ.equivAt b (Φ.equivAt b p) :=
  (rfl)

@[simp]
theorem toHomeomorph_trans (Φ : Equiv G P Q) (Ψ : Equiv G Q R) :
    (Φ.trans Ψ).toHomeomorph = Φ.toHomeomorph.trans Ψ.toHomeomorph :=
  (rfl)

@[simp]
theorem refl_trans (Φ : Equiv G P Q) : (refl G P).trans Φ = Φ := by
  ext b p
  rfl

@[simp]
theorem trans_refl (Φ : Equiv G P Q) : Φ.trans (refl G Q) = Φ := by
  ext b p
  rfl

theorem trans_assoc (Φ : Equiv G P Q) (Ψ : Equiv G Q R) (Θ : Equiv G R S) :
    (Φ.trans Ψ).trans Θ = Φ.trans (Ψ.trans Θ) := by
  ext b p
  rfl

@[simp]
theorem trans_symm (Φ : Equiv G P Q) : Φ.trans Φ.symm = refl G P := by
  ext b p
  simp

@[simp]
theorem symm_trans (Φ : Equiv G P Q) : Φ.symm.trans Φ = refl G Q := by
  ext b q
  simp

theorem symm_trans_rev (Φ : Equiv G P Q) (Ψ : Equiv G Q R) :
    (Φ.trans Ψ).symm = Ψ.symm.trans Φ.symm := by
  ext b r
  rfl

end Core

section PrincipalAPI

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

@[simp, grind =]
theorem division_equivAt (Φ : Equiv G P Q) (b : B) (p₁ p₂ : P b) :
    division G (Φ.equivAt b p₁) (Φ.equivAt b p₂) = division G p₁ p₂ :=
  division_map_eq Φ.equivAt_op_smul b p₁ p₂

variable (G) in
noncomputable def ofEquivariant [IsTopologicalGroup G] (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q)) :
    Equiv G P Q where
  equivAt := equivOfEquivariant G ϕ hϕ
  continuous_toFun := hcont
  continuous_invFun := continuous_symm_of_equivariant ϕ hϕ hcont
  equivAt_op_smul' := hϕ

theorem ofEquivariant_def [IsTopologicalGroup G] (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q)) :
    (ofEquivariant G ϕ hϕ hcont).equivAt = equivOfEquivariant G ϕ hϕ :=
  (rfl)

@[simp, grind =]
theorem equivAt_ofEquivariant [IsTopologicalGroup G] (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q))
    (b : B) (p : P b) :
    (ofEquivariant G ϕ hϕ hcont).equivAt b p = ϕ b p :=
  (rfl)

theorem equivAt_ofEquivariant_symm [IsTopologicalGroup G] (ϕ : ∀ b, P b → Q b)
    (hϕ : ∀ b (p : P b) (g : G), ϕ b (op g • p) = op g • ϕ b p)
    (hcont : Continuous fun x : TotalSpace G P ↦ (⟨x.proj, ϕ x.proj x.2⟩ : TotalSpace G Q))
    (b : B) (p : P b) (q : Q b) :
    ((ofEquivariant G ϕ hϕ hcont).equivAt b).symm q = op (division G (ϕ b p) q) • p :=
  equivOfEquivariant_symm_apply ϕ hϕ b p q

end PrincipalAPI

section Pullback

variable {B B' G : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [Group G] [TopologicalSpace G]
  {P Q R : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
  [TopologicalSpace (TotalSpace G R)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [∀ b, MulAction Gᵐᵒᵖ (R b)]

def pullback (Φ : Equiv G P Q) (f : C(B', B)) : Equiv G ((⇑f) *ᵖ P) ((⇑f) *ᵖ Q) where
  equivAt b' := Φ.equivAt (f b')
  continuous_toFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨_root_.Pullback.continuous_proj G P f,
        Φ.continuous_toFun.comp (_root_.Pullback.continuous_lift G P f)⟩
  continuous_invFun :=
    Bundle.Pullback.continuous_iff.mpr
      ⟨_root_.Pullback.continuous_proj G Q f,
        Φ.continuous_invFun.comp (_root_.Pullback.continuous_lift G Q f)⟩
  equivAt_op_smul' b' p g := Φ.equivAt_op_smul (f b') p g

theorem pullback_def (Φ : Equiv G P Q) (f : C(B', B)) :
    Φ.pullback f =
      { equivAt := fun b' ↦ Φ.equivAt (f b')
        continuous_toFun := Bundle.Pullback.continuous_iff.mpr
          ⟨_root_.Pullback.continuous_proj G P f,
            Φ.continuous_toFun.comp (_root_.Pullback.continuous_lift G P f)⟩
        continuous_invFun := Bundle.Pullback.continuous_iff.mpr
          ⟨_root_.Pullback.continuous_proj G Q f,
            Φ.continuous_invFun.comp (_root_.Pullback.continuous_lift G Q f)⟩
        equivAt_op_smul' := fun b' p g ↦ Φ.equivAt_op_smul (f b') p g } :=
  (rfl)

@[simp, grind =]
theorem equivAt_pullback (Φ : Equiv G P Q) (f : C(B', B)) (b' : B') (p : ((⇑f) *ᵖ P) b') :
    (Φ.pullback f).equivAt b' p = Φ.equivAt (f b') p :=
  (rfl)

@[simp]
theorem pullback_refl (f : C(B', B)) :
    (refl G P).pullback f = refl G ((⇑f) *ᵖ P) := by
  ext b' p
  rfl

@[simp]
theorem pullback_symm (Φ : Equiv G P Q) (f : C(B', B)) :
    (Φ.pullback f).symm = Φ.symm.pullback f := by
  ext b' q
  rfl

@[simp]
theorem pullback_trans (Φ : Equiv G P Q) (Ψ : Equiv G Q R) (f : C(B', B)) :
    (Φ.trans Ψ).pullback f = (Φ.pullback f).trans (Ψ.pullback f) := by
  ext b' p
  rfl

end Pullback

end Equiv

end BundledEquiv

section GlobalTrivializationEquiv

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]

noncomputable def globalTrivializationEquiv :
    GlobalTrivialization G P ≃ Equiv G P (Bundle.Trivial B G) where
  toFun τ :=
    { equivAt := τ.equivAt
      continuous_toFun :=
        (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp τ.continuous_toFun
      continuous_invFun :=
        τ.continuous_invFun.comp (Bundle.Trivial.homeomorphProd B G).continuous
      equivAt_op_smul' := fun b p g ↦ by
        rw [τ.equivAt_op_smul, op_smul_eq_mul] }
  invFun Φ :=
    GlobalTrivialization.ofEquiv Φ.equivAt
      ((Bundle.Trivial.homeomorphProd B G).continuous.comp Φ.continuous_toFun)
      (Φ.continuous_invFun.comp (Bundle.Trivial.homeomorphProd B G).symm.continuous)
      fun b p g ↦ by simpa only [op_smul_eq_mul] using Φ.equivAt_op_smul b p g
  left_inv τ := by
    ext b p
    exact GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p
  right_inv Φ := by
    ext b p
    exact GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p

theorem globalTrivializationEquiv_def :
    (globalTrivializationEquiv (B := B) (G := G) (P := P)) =
      { toFun := fun τ ↦
          { equivAt := τ.equivAt
            continuous_toFun :=
              (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp τ.continuous_toFun
            continuous_invFun :=
              τ.continuous_invFun.comp (Bundle.Trivial.homeomorphProd B G).continuous
            equivAt_op_smul' := fun b p g ↦ by rw [τ.equivAt_op_smul, op_smul_eq_mul] }
        invFun := fun Φ ↦
          GlobalTrivialization.ofEquiv Φ.equivAt
            ((Bundle.Trivial.homeomorphProd B G).continuous.comp Φ.continuous_toFun)
            (Φ.continuous_invFun.comp (Bundle.Trivial.homeomorphProd B G).symm.continuous)
            fun b p g ↦ by simpa only [op_smul_eq_mul] using Φ.equivAt_op_smul b p g
        left_inv := fun τ ↦ by ext b p; exact GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p
        right_inv := fun Φ ↦ by ext b p; exact GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p } :=
  (rfl)

@[simp, grind =]
theorem equivAt_globalTrivializationEquiv (τ : GlobalTrivialization G P) (b : B) (p : P b) :
    (globalTrivializationEquiv τ).equivAt b p = τ.equivAt b p :=
  (rfl)

@[simp, grind =]
theorem equivAt_globalTrivializationEquiv_symm
    (Φ : Equiv G P (Bundle.Trivial B G)) (b : B) (p : P b) :
    (globalTrivializationEquiv.symm Φ).equivAt b p = Φ.equivAt b p :=
  GlobalTrivialization.equivAt_ofEquiv _ _ _ _ b p

theorem nonempty_globalTrivialization_iff_nonempty_equiv_trivial :
    Nonempty (GlobalTrivialization G P) ↔ Nonempty (Equiv G P (Bundle.Trivial B G)) :=
  globalTrivializationEquiv.nonempty_congr

end GlobalTrivializationEquiv

private theorem totalSpace_mk_cast_snd {B G : Type*} {P : B → Type*} {b : B}
    (z : TotalSpace G P) (hz : z.proj = b) :
    (⟨b, hz ▸ z.2⟩ : TotalSpace G P) = z := by
  rcases z with ⟨b', p'⟩
  dsimp only at hz ⊢
  cases hz
  rfl

section TrivialityTFAE

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

theorem exists_continuous_section_iff_nonempty_globalTrivialization :
    (∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace G P)) ↔
      Nonempty (GlobalTrivialization G P) :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨GlobalTrivialization.ofSection σ hσ⟩,
    fun ⟨τ⟩ ↦ ⟨τ.sectionValue, τ.continuous_sectionValue⟩⟩

theorem exists_continuous_section_iff_nonempty_equiv_trivial :
    (∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace G P)) ↔
      Nonempty (Equiv G P (Bundle.Trivial B G)) :=
  exists_continuous_section_iff_nonempty_globalTrivialization.trans
    nonempty_globalTrivialization_iff_nonempty_equiv_trivial

theorem nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle :
    Nonempty (Equiv G P (Bundle.Trivial B G)) ↔ IsHomeomorphicTrivialFiberBundle G (π G P) := by
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · refine ⟨Φ.toHomeomorph.trans (Bundle.Trivial.homeomorphProd B G), fun x ↦ ?_⟩
    simp
  · refine exists_continuous_section_iff_nonempty_equiv_trivial.mp ?_
    have hproj : ∀ b : B, (h.symm (b, 1)).proj = b := fun b ↦ by
      have hb := hh (h.symm (b, 1))
      rw [Homeomorph.apply_symm_apply] at hb
      exact hb.symm
    refine ⟨fun b ↦ hproj b ▸ (h.symm (b, 1)).2, ?_⟩
    have heq : (fun b : B ↦ (⟨b, hproj b ▸ (h.symm (b, 1)).2⟩ : TotalSpace G P)) =
        fun b : B ↦ h.symm (b, 1) :=
      funext fun b ↦ totalSpace_mk_cast_snd (h.symm (b, 1)) (hproj b)
    rw [heq]
    exact h.symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem exists_continuous_section_iff_isHomeomorphicTrivialFiberBundle :
    (∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace G P)) ↔
      IsHomeomorphicTrivialFiberBundle G (π G P) :=
  exists_continuous_section_iff_nonempty_equiv_trivial.trans
    nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle

theorem nonempty_globalTrivialization_iff_isHomeomorphicTrivialFiberBundle :
    Nonempty (GlobalTrivialization G P) ↔ IsHomeomorphicTrivialFiberBundle G (π G P) :=
  nonempty_globalTrivialization_iff_nonempty_equiv_trivial.trans
    nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle

theorem principal_triviality_tfae :
    List.TFAE
      [∃ σ : ∀ b, P b, Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace G P),
       Nonempty (GlobalTrivialization G P),
       Nonempty (Equiv G P (Bundle.Trivial B G)),
       IsHomeomorphicTrivialFiberBundle G (π G P)] := by
  tfae_have 1 ↔ 2 := exists_continuous_section_iff_nonempty_globalTrivialization (G := G) (P := P)
  tfae_have 2 ↔ 3 := nonempty_globalTrivialization_iff_nonempty_equiv_trivial (G := G) (P := P)
  tfae_have 3 ↔ 4 := nonempty_equiv_trivial_iff_isHomeomorphicTrivialFiberBundle (G := G) (P := P)
  tfae_finish

end TrivialityTFAE

end TauCeti.PrincipalBundle
