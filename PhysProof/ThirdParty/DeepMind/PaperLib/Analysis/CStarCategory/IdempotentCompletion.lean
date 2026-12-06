/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Analysis/CStarCategory/IdempotentCompletion.lean).
Modifications: rewrote `PaperLib.*` / `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`
(retained Lean 4.36 `module` headers verbatim).
-/

module

public import PhysProof.ThirdParty.DeepMind.PaperLib.Analysis.CStarCategory.Ideal

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-! Idempotent Completion of $C^*$-Categories — This module develops projection splitting, idempotent (Karoubi) completeness, and the idempotent. -/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace CStarCategory

section Splitting

variable (A : CStarCategory.{u, v})

theorem isStarProjection_zero (x : A.Obj) : A.IsStarProjection (0 : A.Hom x x) := by simp

theorem isStarProjection_idObj [A.HasIdentities] (x : A.Obj) :
    A.IsStarProjection (A.idObj x) := by simp

theorem IsStarProjection.idObj_sub {A : CStarCategory.{u, v}} [A.HasIdentities] {x : A.Obj}
    {p : A.Hom x x} (hp : A.IsStarProjection p) :
    A.IsStarProjection (A.idObj x - p) := by
  rw [isStarProjection_iff] at hp ⊢
  refine ⟨?_, by rw [A.starHom_sub, A.starHom_idObj, hp.2]⟩
  rw [A.comp_sub, A.comp_idObj, A.sub_comp, A.idObj_comp, hp.1, sub_self, sub_zero]

theorem IsStarProjection.sub_of_comp_eq {A : CStarCategory.{u, v}} {x : A.Obj}
    {p r : A.Hom x x} (hp : A.IsStarProjection p) (hr : A.IsStarProjection r)
    (hpr : A.comp p r = r) : A.IsStarProjection (p - r) := by
  have hrp : A.comp r p = r := by
    calc A.comp r p = A.starHom (A.comp p r) := by rw [A.starHom_comp, hp.2, hr.2]
      _ = r := by rw [hpr, hr.2]
  refine ⟨?_, by rw [A.starHom_sub, hp.2, hr.2]⟩
  rw [A.comp_sub, A.sub_comp, A.sub_comp, hp.1, hpr, hrp, hr.1, sub_self, sub_zero]

theorem IsIsometry.isStarProjection_comp_starHom {A : CStarCategory.{u, v}} [A.HasIdentities]
    {x y : A.Obj} {v : A.Hom y x} (hv : A.IsIsometry v) :
    A.IsStarProjection (A.comp v (A.starHom v)) := by
  rw [isIsometry_iff] at hv
  rw [isStarProjection_iff]
  refine ⟨?_, by rw [A.starHom_comp, A.starHom_involutive]⟩
  rw [A.comp_assoc, ← A.comp_assoc (A.starHom v) v, hv, A.idObj_comp]

def SplitsProjection [A.HasIdentities] {x : A.Obj} (p : A.Hom x x) : Prop :=
  ∃ (y : A.Obj) (v : A.Hom y x), A.IsIsometry v ∧ A.comp v (A.starHom v) = p

lemma splitsProjection_def [A.HasIdentities] {x : A.Obj} (p : A.Hom x x) :
    A.SplitsProjection p =
      ∃ (y : A.Obj) (v : A.Hom y x), A.IsIsometry v ∧ A.comp v (A.starHom v) = p := rfl

@[simp, grind =]
lemma splitsProjection_iff [A.HasIdentities] {x : A.Obj} (p : A.Hom x x) :
    A.SplitsProjection p ↔
      ∃ (y : A.Obj) (v : A.Hom y x), A.IsIsometry v ∧ A.comp v (A.starHom v) = p := Iff.rfl

theorem SplitsProjection.isStarProjection {A : CStarCategory.{u, v}} [A.HasIdentities]
    {x : A.Obj} {p : A.Hom x x} (hp : A.SplitsProjection p) :
    A.IsStarProjection p := by
  obtain ⟨_, _, hv, rfl⟩ := hp
  exact hv.isStarProjection_comp_starHom

theorem splitsProjection_idObj [A.HasIdentities] (x : A.Obj) :
    A.SplitsProjection (A.idObj x) :=
  ⟨x, A.idObj x, by simp, by simp⟩

def IsIdempotentComplete [A.HasIdentities] : Prop :=
  ∀ ⦃x : A.Obj⦄ ⦃p : A.Hom x x⦄, A.IsStarProjection p → A.SplitsProjection p

lemma isIdempotentComplete_def [A.HasIdentities] :
    A.IsIdempotentComplete =
      ∀ ⦃x : A.Obj⦄ ⦃p : A.Hom x x⦄, A.IsStarProjection p → A.SplitsProjection p := rfl

@[simp, grind =]
lemma isIdempotentComplete_iff [A.HasIdentities] :
    A.IsIdempotentComplete ↔
      ∀ ⦃x : A.Obj⦄ ⦃p : A.Hom x x⦄, A.IsStarProjection p → A.SplitsProjection p := Iff.rfl

theorem IsIdempotentComplete.splitsProjection {A : CStarCategory.{u, v}} [A.HasIdentities]
    (hA : A.IsIdempotentComplete) {x : A.Obj} {p : A.Hom x x}
    (hp : A.IsStarProjection p) : A.SplitsProjection p :=
  hA hp

theorem IsIdempotentComplete.exists_orthogonal_splitting {A : CStarCategory.{u, v}}
    [A.HasIdentities] (hA : A.IsIdempotentComplete) {x : A.Obj} {p : A.Hom x x}
    (hp : A.IsStarProjection p) :
    ∃ (y z : A.Obj) (v : A.Hom y x) (w : A.Hom z x),
      A.IsIsometry v ∧ A.IsIsometry w ∧
        A.comp v (A.starHom v) = p ∧
        A.comp w (A.starHom w) = A.idObj x - p ∧
        A.comp (A.starHom v) w = 0 ∧
        A.comp (A.starHom w) v = 0 ∧
        A.comp v (A.starHom v) + A.comp w (A.starHom w) = A.idObj x := by
  obtain ⟨y, v, hv, hvp⟩ := hA hp
  obtain ⟨z, w, hw, hwp⟩ := hA hp.idObj_sub
  have hv' : A.comp (A.starHom v) v = A.idObj y := hv
  have hvw : A.comp (A.starHom v) w = 0 := by
    rw [← A.comp_star_self_eq_zero_iff, A.starHom_comp, A.starHom_involutive, A.comp_assoc,
      ← A.comp_assoc w (A.starHom w), hwp, A.sub_comp, A.idObj_comp, ← hvp,
      A.comp_assoc v (A.starHom v) v, hv', A.comp_idObj, sub_self, A.comp_zero]
  have hwv : A.comp (A.starHom w) v = 0 := by
    simpa [A.starHom_comp] using congrArg A.starHom hvw
  exact ⟨y, z, v, w, hv, hw, hvp, hwp, hvw, hwv, by rw [hvp, hwp, add_sub_cancel]⟩

theorem isIdempotentComplete_iff_orthogonal_splitting [A.HasIdentities] :
    A.IsIdempotentComplete ↔
      ∀ ⦃x : A.Obj⦄ ⦃p : A.Hom x x⦄, A.IsStarProjection p →
        ∃ (y z : A.Obj) (v : A.Hom y x) (w : A.Hom z x),
          A.IsIsometry v ∧ A.IsIsometry w ∧
            A.comp v (A.starHom v) = p ∧
            A.comp w (A.starHom w) = A.idObj x - p ∧
            A.comp (A.starHom v) w = 0 ∧
            A.comp (A.starHom w) v = 0 ∧
            A.comp v (A.starHom v) + A.comp w (A.starHom w) = A.idObj x :=
  ⟨fun hA _ _ hp ↦ hA.exists_orthogonal_splitting hp,
    fun h _ _ hp ↦ let ⟨y, _, v, _, hv, _, hvp, _⟩ := h hp; ⟨y, v, hv, hvp⟩⟩

end Splitting

abbrev IdempotentObj (A : CStarCategory.{u, v}) : Type (max u v) :=
  Σ x : A.Obj, { p : A.Hom x x // A.IsStarProjection p }

abbrev IdempotentHom (A : CStarCategory.{u, v}) (P Q : A.IdempotentObj) : Type v :=
  { a : A.Hom P.1 Q.1 // A.comp Q.2.1 (A.comp a P.2.1) = a }

namespace IdempotentHom

variable {A : CStarCategory.{u, v}}

@[simp, grind =]
lemma comp_left_proj {P Q : A.IdempotentObj} (a : A.IdempotentHom P Q) :
    A.comp Q.2.1 a.1 = a.1 := by
  calc A.comp Q.2.1 a.1
      = A.comp Q.2.1 (A.comp Q.2.1 (A.comp a.1 P.2.1)) := by rw [a.2]
    _ = A.comp (A.comp Q.2.1 Q.2.1) (A.comp a.1 P.2.1) := (A.comp_assoc _ _ _).symm
    _ = a.1 := by rw [Q.2.2.1, a.2]

@[simp, grind =]
lemma comp_right_proj {P Q : A.IdempotentObj} (a : A.IdempotentHom P Q) :
    A.comp a.1 P.2.1 = a.1 := by
  calc A.comp a.1 P.2.1
      = A.comp (A.comp Q.2.1 (A.comp a.1 P.2.1)) P.2.1 := by rw [a.2]
    _ = A.comp Q.2.1 (A.comp a.1 (A.comp P.2.1 P.2.1)) := by rw [A.comp_assoc, A.comp_assoc]
    _ = a.1 := by rw [P.2.2.1, a.2]

theorem absorb_iff {P Q : A.IdempotentObj} {a : A.Hom P.1 Q.1} :
    A.comp Q.2.1 (A.comp a P.2.1) = a ↔ A.comp Q.2.1 a = a ∧ A.comp a P.2.1 = a := by
  refine ⟨fun h ↦ ?_, fun ⟨hl, hr⟩ ↦ by rw [hr, hl]⟩
  let a' : A.IdempotentHom P Q := ⟨a, h⟩
  exact ⟨a'.comp_left_proj, a'.comp_right_proj⟩

noncomputable def submodule (A : CStarCategory.{u, v}) (P Q : A.IdempotentObj) :
    Submodule ℂ (A.Hom P.1 Q.1) where
  carrier := { a : A.Hom P.1 Q.1 | A.comp Q.2.1 (A.comp a P.2.1) = a }
  add_mem' {a b} ha hb := by
    change A.comp Q.2.1 (A.comp (a + b) P.2.1) = a + b
    rw [A.add_comp, A.comp_add, ha, hb]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change A.comp Q.2.1 (A.comp (c • a) P.2.1) = c • a
    rw [A.smul_comp, A.comp_smul, ha]

@[simp, grind =]
lemma mem_submodule (A : CStarCategory.{u, v}) (P Q : A.IdempotentObj) (a : A.Hom P.1 Q.1) :
    a ∈ submodule A P Q ↔ A.comp Q.2.1 (A.comp a P.2.1) = a := Iff.rfl

theorem isClosed_submodule (A : CStarCategory.{u, v}) (P Q : A.IdempotentObj) :
    IsClosed (submodule A P Q : Set (A.Hom P.1 Q.1)) :=
  isClosed_eq
    ((A.compCLM (x := P.1) Q.2.1).continuous.comp
      ((A.compCLM (x := P.1) (y := P.1) (z := Q.1)).flip P.2.1).continuous)
    continuous_id

noncomputable instance instNormedAddCommGroup (P Q : A.IdempotentObj) :
    NormedAddCommGroup (A.IdempotentHom P Q) :=
  Submodule.normedAddCommGroup (submodule A P Q)

noncomputable instance instNormedSpace (P Q : A.IdempotentObj) :
    NormedSpace ℂ (A.IdempotentHom P Q) :=
  Submodule.normedSpace (submodule A P Q)

noncomputable instance instCompleteSpace (P Q : A.IdempotentObj) :
    CompleteSpace (A.IdempotentHom P Q) :=
  (isClosed_submodule A P Q).completeSpace_coe

@[simp]
lemma zero_coe {P Q : A.IdempotentObj} : (0 : A.IdempotentHom P Q).1 = 0 := rfl

@[simp, grind =]
lemma add_coe {P Q : A.IdempotentObj} (f g : A.IdempotentHom P Q) : (f + g).1 = f.1 + g.1 := rfl

@[simp, grind =]
lemma neg_coe {P Q : A.IdempotentObj} (f : A.IdempotentHom P Q) : (-f).1 = -f.1 := rfl

@[simp, grind =]
lemma sub_coe {P Q : A.IdempotentObj} (f g : A.IdempotentHom P Q) : (f - g).1 = f.1 - g.1 := rfl

@[simp, grind =]
lemma smul_coe {P Q : A.IdempotentObj} (c : ℂ) (f : A.IdempotentHom P Q) :
    (c • f).1 = c • f.1 := rfl

@[simp, grind =]
lemma norm_coe {P Q : A.IdempotentObj} (f : A.IdempotentHom P Q) : ‖f.1‖ = ‖f‖ := rfl

def comp {P Q R : A.IdempotentObj} (f : A.IdempotentHom Q R) (g : A.IdempotentHom P Q) :
    A.IdempotentHom P R :=
  ⟨A.comp f.1 g.1, by
    rw [A.comp_assoc f.1 g.1 P.2.1, g.comp_right_proj, ← A.comp_assoc, f.comp_left_proj]⟩

@[simp, grind =]
lemma comp_coe {P Q R : A.IdempotentObj} (f : A.IdempotentHom Q R) (g : A.IdempotentHom P Q) :
    (comp f g).1 = A.comp f.1 g.1 := rfl

def starHom {P Q : A.IdempotentObj} (f : A.IdempotentHom P Q) : A.IdempotentHom Q P :=
  ⟨A.starHom f.1, by
    calc A.comp P.2.1 (A.comp (A.starHom f.1) Q.2.1)
        = A.starHom (A.comp Q.2.1 (A.comp f.1 P.2.1)) := by
            rw [A.starHom_comp, A.starHom_comp, P.2.2.2, Q.2.2.2, A.comp_assoc]
      _ = A.starHom f.1 := by rw [f.2]⟩

@[simp, grind =]
lemma starHom_coe {P Q : A.IdempotentObj} (f : A.IdempotentHom P Q) :
    (starHom f).1 = A.starHom f.1 := rfl

noncomputable def cornerStarSubalgebra (A : CStarCategory.{u, v}) (P : A.IdempotentObj) :
    NonUnitalStarSubalgebra ℂ (A.Hom P.1 P.1) where
  toSubmodule := submodule A P P
  mul_mem' {f g} hf hg := (comp (P := P) (Q := P) (R := P) ⟨f, hf⟩ ⟨g, hg⟩).2
  star_mem' {f} hf := (starHom (P := P) (Q := P) ⟨f, hf⟩).2

@[simp, grind =]
lemma mem_cornerStarSubalgebra (A : CStarCategory.{u, v}) (P : A.IdempotentObj)
    (a : A.Hom P.1 P.1) :
    a ∈ cornerStarSubalgebra A P ↔ A.comp P.2.1 (A.comp a P.2.1) = a := Iff.rfl

end IdempotentHom

@[reducible]
noncomputable def idempotentCompletion (A : CStarCategory.{u, v}) :
    CStarCategory.{max u v, v} where
  Obj := A.IdempotentObj
  Hom := A.IdempotentHom
  instNormedAddCommGroup := IdempotentHom.instNormedAddCommGroup
  instNormedSpace := IdempotentHom.instNormedSpace
  instCompleteSpace := IdempotentHom.instCompleteSpace
  comp := IdempotentHom.comp
  comp_assoc _ _ _ := Subtype.ext (A.comp_assoc _ _ _)
  add_comp _ _ _ := Subtype.ext (A.add_comp _ _ _)
  comp_add _ _ _ := Subtype.ext (A.comp_add _ _ _)
  smul_comp _ _ _ := Subtype.ext (A.smul_comp _ _ _)
  comp_smul _ _ _ := Subtype.ext (A.comp_smul _ _ _)
  norm_comp_le f g := A.norm_comp_le f.1 g.1
  starHom := IdempotentHom.starHom
  starHom_involutive f := Subtype.ext (A.starHom_involutive f.1)
  starHom_add f g := Subtype.ext (A.starHom_add f.1 g.1)
  starHom_smul c f := Subtype.ext (A.starHom_smul c f.1)
  starHom_comp f g := Subtype.ext (A.starHom_comp f.1 g.1)
  norm_star_comp_self a := A.norm_star_comp_self a.1
  exists_star_comp_self {P Q} a := by
    let E := IdempotentHom.cornerStarSubalgebra A P
    have : IsClosed (E : Set (A.Hom P.1 P.1)) := IdempotentHom.isClosed_submodule A P P
    let s : A.Hom P.1 P.1 := A.comp (A.starHom a.1) a.1
    have hs_nonneg : 0 ≤ s := A.star_comp_self_nonneg a.1
    have hs_mem : s ∈ E := (IdempotentHom.comp (IdempotentHom.starHom a) a).2
    have hb_mem : cfcₙ Real.sqrt s ∈ E := cfcₙ_mem Real.sqrt hs_mem
    refine ⟨⟨cfcₙ Real.sqrt s, hb_mem⟩, Subtype.ext ?_⟩
    have hb_sa : A.starHom (cfcₙ Real.sqrt s) = cfcₙ Real.sqrt s := by
      change star (cfcₙ Real.sqrt s) = cfcₙ Real.sqrt s
      rw [← cfcₙ_star]; rfl
    change s = A.comp (A.starHom (cfcₙ Real.sqrt s)) (cfcₙ Real.sqrt s)
    rw [hb_sa]
    change s = cfcₙ Real.sqrt s * cfcₙ Real.sqrt s
    rw [← cfcₙ_mul Real.sqrt Real.sqrt s]
    refine (cfcₙ_id' ℝ s hs_nonneg.isSelfAdjoint).symm.trans (cfcₙ_congr fun t ht ↦ ?_)
    exact (Real.mul_self_sqrt (quasispectrum_nonneg_of_nonneg s hs_nonneg t ht)).symm

lemma idempotentCompletion_obj_def (A : CStarCategory.{u, v}) :
    A.idempotentCompletion.Obj = A.IdempotentObj := rfl

lemma idempotentCompletion_hom_def (A : CStarCategory.{u, v}) (P Q : A.IdempotentObj) :
    A.idempotentCompletion.Hom P Q = A.IdempotentHom P Q := rfl

lemma idempotentCompletion_comp_coe (A : CStarCategory.{u, v}) {P Q R : A.IdempotentObj}
    (f : A.idempotentCompletion.Hom Q R) (g : A.idempotentCompletion.Hom P Q) :
    (A.idempotentCompletion.comp f g).1 = A.comp f.1 g.1 := rfl

lemma idempotentCompletion_starHom_coe (A : CStarCategory.{u, v}) {P Q : A.IdempotentObj}
    (f : A.idempotentCompletion.Hom P Q) :
    (A.idempotentCompletion.starHom f).1 = A.starHom f.1 := rfl

noncomputable instance instHasIdentitiesIdempotentCompletion (A : CStarCategory.{u, v}) :
    A.idempotentCompletion.HasIdentities where
  idObj P := ⟨P.2.1, by rw [P.2.2.1, P.2.2.1]⟩
  idObj_comp f := Subtype.ext f.comp_left_proj
  comp_idObj f := Subtype.ext f.comp_right_proj

@[simp, grind =]
lemma idempotentCompletion_idObj_coe (A : CStarCategory.{u, v}) (P : A.IdempotentObj) :
    (A.idempotentCompletion.idObj P).1 = P.2.1 := rfl

theorem idempotentCompletion_isUnital (A : CStarCategory.{u, v}) :
    A.idempotentCompletion.IsUnital :=
  A.idempotentCompletion.isUnital_iff.mpr ⟨inferInstance⟩

theorem idempotentCompletion_isStarProjection_iff (A : CStarCategory.{u, v})
    {P : A.IdempotentObj} (r : A.idempotentCompletion.Hom P P) :
    A.idempotentCompletion.IsStarProjection r ↔ A.IsStarProjection r.1 := by
  simp [Subtype.ext_iff]

theorem idempotentCompletion_isIsometry_iff (A : CStarCategory.{u, v})
    {P Q : A.IdempotentObj} (v : A.idempotentCompletion.Hom P Q) :
    A.idempotentCompletion.IsIsometry v ↔ A.comp (A.starHom v.1) v.1 = P.2.1 := by
  simp [Subtype.ext_iff]

theorem idempotentCompletion_isUnitary_iff (A : CStarCategory.{u, v})
    {P Q : A.IdempotentObj} (u : A.idempotentCompletion.Hom P Q) :
    A.idempotentCompletion.IsUnitary u ↔
      A.comp (A.starHom u.1) u.1 = P.2.1 ∧ A.comp u.1 (A.starHom u.1) = Q.2.1 := by
  simp [Subtype.ext_iff]

theorem isIdempotentComplete_idempotentCompletion (A : CStarCategory.{u, v}) :
    A.idempotentCompletion.IsIdempotentComplete := by
  intro P r hr
  have hr_proj : A.IsStarProjection r.1 := (A.idempotentCompletion_isStarProjection_iff r).mp hr
  let Q : A.IdempotentObj := ⟨P.1, ⟨r.1, hr_proj⟩⟩
  let v : A.idempotentCompletion.Hom Q P := ⟨r.1, by rw [hr_proj.1, r.comp_left_proj]⟩
  refine ⟨Q, v, (A.idempotentCompletion_isIsometry_iff v).mpr ?_, Subtype.ext ?_⟩
  · change A.comp (A.starHom r.1) r.1 = r.1; rw [hr_proj.2, hr_proj.1]
  · change A.comp r.1 (A.starHom r.1) = r.1; rw [hr_proj.2, hr_proj.1]

section Embedding

variable (A : CStarCategory.{u, v}) [A.HasIdentities]

noncomputable def toIdempotentCompletion : CStarFunctor A A.idempotentCompletion where
  obj x := ⟨x, ⟨A.idObj x, A.isStarProjection_idObj x⟩⟩
  map a := ⟨a, by simp⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_comp _ _ := rfl
  map_starHom _ := rfl

lemma toIdempotentCompletion_obj_def (x : A.Obj) :
    A.toIdempotentCompletion.obj x = ⟨x, ⟨A.idObj x, A.isStarProjection_idObj x⟩⟩ := rfl

@[simp, grind =]
lemma toIdempotentCompletion_obj_fst (x : A.Obj) : (A.toIdempotentCompletion.obj x).1 = x := rfl

@[simp, grind =]
lemma toIdempotentCompletion_obj_proj (x : A.Obj) :
    (A.toIdempotentCompletion.obj x).2.1 = A.idObj x := rfl

@[simp, grind =]
lemma toIdempotentCompletion_map_coe {x y : A.Obj} (a : A.Hom x y) :
    (A.toIdempotentCompletion.map a).1 = a := rfl

theorem toIdempotentCompletion_isUnitalFunctor : A.toIdempotentCompletion.IsUnitalFunctor :=
  fun _ ↦ rfl

theorem toIdempotentCompletion_isFaithful : A.toIdempotentCompletion.IsFaithful :=
  fun _ _ _ _ h ↦ congrArg Subtype.val h

theorem toIdempotentCompletion_isFull : A.toIdempotentCompletion.IsFull :=
  fun _ _ g ↦ ⟨g.1, Subtype.ext rfl⟩

@[simp, grind =]
theorem norm_toIdempotentCompletion_map {x y : A.Obj} (a : A.Hom x y) :
    ‖A.toIdempotentCompletion.map a‖ = ‖a‖ :=
  A.toIdempotentCompletion.norm_map_eq_of_faithful A.toIdempotentCompletion_isFaithful a

theorem toIdempotentCompletion_isometry (x y : A.Obj) :
    Isometry (@A.toIdempotentCompletion.map x y) :=
  A.toIdempotentCompletion.isometry_map_of_faithful A.toIdempotentCompletion_isFaithful x y

noncomputable def idempotentObjIncl (P : A.IdempotentObj) :
    A.idempotentCompletion.Hom P (A.toIdempotentCompletion.obj P.1) :=
  ⟨P.2.1, by simp [P.2.2.1]⟩

@[simp, grind =]
lemma idempotentObjIncl_coe (P : A.IdempotentObj) : (A.idempotentObjIncl P).1 = P.2.1 := rfl

theorem idempotentObjIncl_isIsometry (P : A.IdempotentObj) :
    A.idempotentCompletion.IsIsometry (A.idempotentObjIncl P) :=
  (A.idempotentCompletion_isIsometry_iff _).mpr (by simp [P.2.2.2, P.2.2.1])

@[simp, grind =]
lemma starHom_comp_idempotentObjIncl (P : A.IdempotentObj) :
    A.idempotentCompletion.comp (A.idempotentCompletion.starHom (A.idempotentObjIncl P))
      (A.idempotentObjIncl P) = A.idempotentCompletion.idObj P :=
  A.idempotentObjIncl_isIsometry P

@[simp, grind =]
lemma comp_starHom_idempotentObjIncl (P : A.IdempotentObj) :
    A.idempotentCompletion.comp (A.idempotentObjIncl P)
      (A.idempotentCompletion.starHom (A.idempotentObjIncl P)) =
      A.toIdempotentCompletion.map P.2.1 :=
  Subtype.ext (by simp [P.2.2.2, P.2.2.1])

lemma idempotentObjIncl_naturality {P Q : A.IdempotentObj} (a : A.idempotentCompletion.Hom P Q) :
    A.idempotentCompletion.comp (A.idempotentObjIncl Q) a =
      A.idempotentCompletion.comp (A.toIdempotentCompletion.map a.1) (A.idempotentObjIncl P) :=
  Subtype.ext (by simp)

@[simp, grind =]
lemma idempotentObjIncl_toIdempotentCompletion (x : A.Obj) :
    A.idempotentObjIncl (A.toIdempotentCompletion.obj x) =
      A.idempotentCompletion.idObj (A.toIdempotentCompletion.obj x) := rfl

end Embedding

end CStarCategory

namespace CStarFunctor

section UniversalProperty

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

theorem map_isStarProjection (F : CStarFunctor A B) {x : A.Obj} {p : A.Hom x x}
    (hp : A.IsStarProjection p) : B.IsStarProjection (F.map p) :=
  ⟨by rw [← F.map_comp, hp.1], by rw [← F.map_starHom, hp.2]⟩

theorem map_isIsometry [A.HasIdentities] [B.HasIdentities] (F : CStarFunctor A B)
    (hF : F.IsUnitalFunctor) {x y : A.Obj} {v : A.Hom x y} (hv : A.IsIsometry v) :
    B.IsIsometry (F.map v) := by
  rw [CStarCategory.isIsometry_iff] at hv ⊢
  rw [← F.map_starHom, ← F.map_comp, hv, hF x]

noncomputable def toUnitaryEquivalence [A.HasIdentities] [B.HasIdentities]
    (F : CStarFunctor A B) (hUnital : F.IsUnitalFunctor) (hFaithful : F.IsFaithful)
    (hFull : F.IsFull)
    (hEssSurj : ∀ y : B.Obj, ∃ x : A.Obj, Nonempty (B.UnitaryIso (F.obj x) y)) :
    CStarCategory.UnitaryEquivalence A B :=
  let invObj : B.Obj → A.Obj := fun y ↦ (hEssSurj y).choose
  let counit : ∀ y : B.Obj, B.UnitaryIso (F.obj (invObj y)) y :=
    fun y ↦ (hEssSurj y).choose_spec.some
  let invMap : ∀ {y₁ y₂ : B.Obj}, B.Hom y₁ y₂ → A.Hom (invObj y₁) (invObj y₂) :=
    fun {y₁ y₂} g ↦
      (@hFull (invObj y₁) (invObj y₂)
        (B.comp (B.starHom (counit y₂).hom) (B.comp g (counit y₁).hom))).choose
  have hInvMap : ∀ {y₁ y₂ : B.Obj} (g : B.Hom y₁ y₂),
      F.map (invMap g) = B.comp (B.starHom (counit y₂).hom) (B.comp g (counit y₁).hom) :=
    fun g ↦ (@hFull _ _ _).choose_spec
  let unitHom : ∀ x : A.Obj, A.Hom x (invObj (F.obj x)) :=
    fun x ↦ (@hFull x (invObj (F.obj x)) (B.starHom (counit (F.obj x)).hom)).choose
  have hUnitHom : ∀ x : A.Obj, F.map (unitHom x) = B.starHom (counit (F.obj x)).hom :=
    fun x ↦ (@hFull _ _ _).choose_spec
  { functor := F
    inverse :=
      { obj := invObj
        map := invMap
        map_add := fun f g ↦ hFaithful <| by
          rw [F.map_add, hInvMap, hInvMap, hInvMap, B.add_comp, B.comp_add]
        map_smul := fun c f ↦ hFaithful <| by
          rw [F.map_smul, hInvMap, hInvMap, B.smul_comp, B.comp_smul]
        map_comp := fun {y₁ y₂ y₃} f g ↦ hFaithful <| by
          rw [F.map_comp, hInvMap, hInvMap, hInvMap]
          calc B.comp (B.starHom (counit y₃).hom) (B.comp (B.comp f g) (counit y₁).hom)
              = B.comp (B.starHom (counit y₃).hom)
                  (B.comp f (B.comp (B.comp (counit y₂).hom (B.starHom (counit y₂).hom))
                    (B.comp g (counit y₁).hom))) := by
                  rw [(counit y₂).hom_comp_starHom, B.idObj_comp, B.comp_assoc]
            _ = B.comp (B.comp (B.starHom (counit y₃).hom) (B.comp f (counit y₂).hom))
                  (B.comp (B.starHom (counit y₂).hom) (B.comp g (counit y₁).hom)) := by
                  simp only [B.comp_assoc]
        map_starHom := fun f ↦ hFaithful <| by
          rw [F.map_starHom, hInvMap, hInvMap, B.starHom_comp, B.starHom_comp,
            B.starHom_involutive, B.comp_assoc] }
    isUnital_functor := hUnital
    isUnital_inverse := fun y ↦ hFaithful <| by
      change F.map (invMap (B.idObj y)) = F.map (A.idObj (invObj y))
      rw [hInvMap, hUnital (invObj y), B.idObj_comp, (counit y).starHom_comp_hom]
    unitIso := fun x ↦
      { hom := unitHom x
        starHom_comp_hom := hFaithful <| by
          rw [F.map_comp, F.map_starHom, hUnitHom, B.starHom_involutive,
            (counit (F.obj x)).hom_comp_starHom, hUnital x]
        hom_comp_starHom := hFaithful <| by
          rw [F.map_comp, F.map_starHom, hUnitHom, B.starHom_involutive,
            (counit (F.obj x)).starHom_comp_hom, hUnital] }
    unitIso_naturality := fun {x₁ x₂} f ↦ hFaithful <| by
      change F.map (A.comp (unitHom x₂) f) = F.map (A.comp (invMap (F.map f)) (unitHom x₁))
      rw [F.map_comp, F.map_comp, hUnitHom, hUnitHom, hInvMap]
      calc B.comp (B.starHom (counit (F.obj x₂)).hom) (F.map f)
          = B.comp (B.starHom (counit (F.obj x₂)).hom)
              (B.comp (F.map f) (B.comp (counit (F.obj x₁)).hom
                (B.starHom (counit (F.obj x₁)).hom))) := by
              rw [(counit (F.obj x₁)).hom_comp_starHom, B.comp_idObj]
        _ = B.comp (B.comp (B.starHom (counit (F.obj x₂)).hom)
              (B.comp (F.map f) (counit (F.obj x₁)).hom))
              (B.starHom (counit (F.obj x₁)).hom) := by
              simp only [B.comp_assoc]
    counitIso := counit
    counitIso_naturality := fun {y₁ y₂} g ↦ by
      change B.comp (counit y₂).hom (F.map (invMap g)) = B.comp g (counit y₁).hom
      rw [hInvMap, ← B.comp_assoc, (counit y₂).hom_comp_starHom, B.idObj_comp] }

@[simp, grind =]
lemma toUnitaryEquivalence_functor [A.HasIdentities] [B.HasIdentities]
    (F : CStarFunctor A B) (hUnital : F.IsUnitalFunctor) (hFaithful : F.IsFaithful)
    (hFull : F.IsFull)
    (hEssSurj : ∀ y : B.Obj, ∃ x : A.Obj, Nonempty (B.UnitaryIso (F.obj x) y)) :
    (F.toUnitaryEquivalence hUnital hFaithful hFull hEssSurj).functor = F := rfl

def mapIdempotentCompletion (F : CStarFunctor A B) :
    CStarFunctor A.idempotentCompletion B.idempotentCompletion where
  obj P := ⟨F.obj P.1, ⟨F.map P.2.1, F.map_isStarProjection P.2.2⟩⟩
  map a := ⟨F.map a.1, by rw [← F.map_comp, ← F.map_comp, a.2]⟩
  map_add f g := Subtype.ext (F.map_add f.1 g.1)
  map_smul c f := Subtype.ext (F.map_smul c f.1)
  map_comp f g := Subtype.ext (F.map_comp f.1 g.1)
  map_starHom f := Subtype.ext (F.map_starHom f.1)

@[simp, grind =]
lemma mapIdempotentCompletion_obj_fst (F : CStarFunctor A B) (P : A.IdempotentObj) :
    (F.mapIdempotentCompletion.obj P).1 = F.obj P.1 := rfl

@[simp, grind =]
lemma mapIdempotentCompletion_obj_proj (F : CStarFunctor A B) (P : A.IdempotentObj) :
    (F.mapIdempotentCompletion.obj P).2.1 = F.map P.2.1 := rfl

@[simp, grind =]
lemma mapIdempotentCompletion_map_coe (F : CStarFunctor A B) {P Q : A.IdempotentObj}
    (a : A.idempotentCompletion.Hom P Q) :
    (F.mapIdempotentCompletion.map a).1 = F.map a.1 := rfl

theorem mapIdempotentCompletion_isUnitalFunctor (F : CStarFunctor A B) :
    F.mapIdempotentCompletion.IsUnitalFunctor := fun _ ↦ rfl

@[simp, grind =]
lemma mapIdempotentCompletion_id (A : CStarCategory.{u₁, v₁}) :
    (CStarFunctor.id A).mapIdempotentCompletion = CStarFunctor.id A.idempotentCompletion := by
  ext P <;> rfl

@[simp, grind =]
lemma mapIdempotentCompletion_comp {C : CStarCategory.{u₃, v₃}} (G : CStarFunctor B C)
    (F : CStarFunctor A B) :
    (G.comp F).mapIdempotentCompletion =
      G.mapIdempotentCompletion.comp F.mapIdempotentCompletion := by
  ext P <;> rfl

theorem mapIdempotentCompletion_comp_toIdempotentCompletion [A.HasIdentities] [B.HasIdentities]
    (F : CStarFunctor A B) (hF : F.IsUnitalFunctor) :
    F.mapIdempotentCompletion.comp A.toIdempotentCompletion =
      B.toIdempotentCompletion.comp F := by
  refine CStarFunctor.ext (funext fun x ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (hF x)))) ?_
  refine Function.hfunext rfl fun x _ hx ↦ ?_
  cases hx
  refine Function.hfunext rfl fun y _ hy ↦ ?_
  cases hy
  refine Function.hfunext rfl fun f _ hf ↦ ?_
  cases hf
  exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hF x, hF y])).mpr rfl

theorem mapIdempotentCompletion_isFaithful {F : CStarFunctor A B} (hF : F.IsFaithful) :
    F.mapIdempotentCompletion.IsFaithful :=
  fun _ _ _ _ h ↦ Subtype.ext (hF (congrArg Subtype.val h))

private lemma comp_proj_sandwich {P Q : A.IdempotentObj} (a₀ : A.Hom P.1 Q.1) :
    A.comp Q.2.1 (A.comp (A.comp Q.2.1 (A.comp a₀ P.2.1)) P.2.1) =
      A.comp Q.2.1 (A.comp a₀ P.2.1) := by
  calc A.comp Q.2.1 (A.comp (A.comp Q.2.1 (A.comp a₀ P.2.1)) P.2.1)
      = A.comp (A.comp Q.2.1 Q.2.1) (A.comp a₀ (A.comp P.2.1 P.2.1)) := by
          simp only [A.comp_assoc]
    _ = A.comp Q.2.1 (A.comp a₀ P.2.1) := by rw [Q.2.2.1, P.2.2.1]

theorem mapIdempotentCompletion_isFull {F : CStarFunctor A B} (hF : F.IsFull) :
    F.mapIdempotentCompletion.IsFull := fun {P Q} g ↦ by
  obtain ⟨a₀, ha₀⟩ := @hF P.1 Q.1 g.1
  refine ⟨⟨A.comp Q.2.1 (A.comp a₀ P.2.1), comp_proj_sandwich a₀⟩, Subtype.ext ?_⟩
  change F.map (A.comp Q.2.1 (A.comp a₀ P.2.1)) = g.1
  rw [F.map_comp, F.map_comp, ha₀]
  exact g.2

section Lift

variable [B.HasIdentities]

noncomputable def liftIdempotentCompletionObj (F : CStarFunctor A B) (hB : B.IsIdempotentComplete)
    (P : A.IdempotentObj) : B.Obj :=
  (hB.splitsProjection (F.map_isStarProjection P.2.2)).choose

noncomputable def liftIdempotentCompletionSplitHom (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (P : A.IdempotentObj) :
    B.Hom (F.liftIdempotentCompletionObj hB P) (F.obj P.1) :=
  (hB.splitsProjection (F.map_isStarProjection P.2.2)).choose_spec.choose

theorem liftIdempotentCompletionSplitHom_isIsometry (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (P : A.IdempotentObj) :
    B.IsIsometry (F.liftIdempotentCompletionSplitHom hB P) :=
  (hB.splitsProjection (F.map_isStarProjection P.2.2)).choose_spec.choose_spec.1

@[simp, grind =]
theorem starHom_comp_liftIdempotentCompletionSplitHom (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (P : A.IdempotentObj) :
    B.comp (B.starHom (F.liftIdempotentCompletionSplitHom hB P))
      (F.liftIdempotentCompletionSplitHom hB P) =
      B.idObj (F.liftIdempotentCompletionObj hB P) :=
  F.liftIdempotentCompletionSplitHom_isIsometry hB P

@[simp, grind =]
theorem comp_starHom_liftIdempotentCompletionSplitHom (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (P : A.IdempotentObj) :
    B.comp (F.liftIdempotentCompletionSplitHom hB P)
      (B.starHom (F.liftIdempotentCompletionSplitHom hB P)) = F.map P.2.1 :=
  (hB.splitsProjection (F.map_isStarProjection P.2.2)).choose_spec.choose_spec.2

noncomputable def liftIdempotentCompletion (F : CStarFunctor A B) (hB : B.IsIdempotentComplete) :
    CStarFunctor A.idempotentCompletion B where
  obj := F.liftIdempotentCompletionObj hB
  map {P Q} a :=
    B.comp (B.starHom (F.liftIdempotentCompletionSplitHom hB Q))
      (B.comp (F.map a.1) (F.liftIdempotentCompletionSplitHom hB P))
  map_add f g := by simp [B.comp_add, B.add_comp]
  map_smul c f := by simp [B.comp_smul, B.smul_comp]
  map_comp {P Q R} f g := by
    have hfg : A.comp f.1 g.1 = A.comp f.1 (A.comp Q.2.1 g.1) := by rw [g.comp_left_proj]
    rw [CStarCategory.IdempotentHom.comp_coe, hfg, F.map_comp, F.map_comp,
      ← F.comp_starHom_liftIdempotentCompletionSplitHom hB Q]
    simp only [B.comp_assoc]
  map_starHom a := by simp [B.comp_assoc]

@[simp, grind =]
lemma liftIdempotentCompletion_obj (F : CStarFunctor A B) (hB : B.IsIdempotentComplete)
    (P : A.IdempotentObj) :
    (F.liftIdempotentCompletion hB).obj P = F.liftIdempotentCompletionObj hB P := rfl

theorem liftIdempotentCompletion_map_eq (F : CStarFunctor A B) (hB : B.IsIdempotentComplete)
    {P Q : A.IdempotentObj} (a : A.idempotentCompletion.Hom P Q) :
    (F.liftIdempotentCompletion hB).map a =
      B.comp (B.starHom (F.liftIdempotentCompletionSplitHom hB Q))
        (B.comp (F.map a.1) (F.liftIdempotentCompletionSplitHom hB P)) := rfl

theorem liftIdempotentCompletion_isUnitalFunctor (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) :
    (F.liftIdempotentCompletion hB).IsUnitalFunctor := fun P ↦ by
  change B.comp (B.starHom (F.liftIdempotentCompletionSplitHom hB P))
      (B.comp (F.map P.2.1) (F.liftIdempotentCompletionSplitHom hB P)) =
    B.idObj (F.liftIdempotentCompletionObj hB P)
  rw [← F.comp_starHom_liftIdempotentCompletionSplitHom hB P, B.comp_assoc,
    ← B.comp_assoc (B.starHom _), F.starHom_comp_liftIdempotentCompletionSplitHom hB P,
    B.idObj_comp]

theorem liftIdempotentCompletion_isFaithful (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (hF : F.IsFaithful) :
    (F.liftIdempotentCompletion hB).IsFaithful := fun {P Q} a b hab ↦ Subtype.ext <| hF <| by
  let vP := F.liftIdempotentCompletionSplitHom hB P
  let vQ := F.liftIdempotentCompletionSplitHom hB Q
  have h1 := congrArg (fun m ↦ B.comp vQ (B.comp m (B.starHom vP))) hab
  dsimp only [liftIdempotentCompletion] at h1
  have hL : ∀ c : A.IdempotentHom P Q,
      B.comp vQ (B.comp (B.comp (B.starHom vQ) (B.comp (F.map c.1) vP)) (B.starHom vP)) =
        F.map c.1 := fun c ↦ by
    calc B.comp vQ (B.comp (B.comp (B.starHom vQ) (B.comp (F.map c.1) vP)) (B.starHom vP))
        = B.comp (B.comp vQ (B.starHom vQ)) (B.comp (F.map c.1) (B.comp vP (B.starHom vP))) := by
            simp only [B.comp_assoc]
      _ = F.map (A.comp Q.2.1 (A.comp c.1 P.2.1)) := by
            rw [F.comp_starHom_liftIdempotentCompletionSplitHom hB Q,
              F.comp_starHom_liftIdempotentCompletionSplitHom hB P, ← F.map_comp, ← F.map_comp]
      _ = F.map c.1 := by rw [c.2]
  rwa [hL a, hL b] at h1

theorem liftIdempotentCompletion_isFull (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (hF : F.IsFull) :
    (F.liftIdempotentCompletion hB).IsFull := fun {P Q} g ↦ by
  let g' : B.Hom (F.liftIdempotentCompletionObj hB P) (F.liftIdempotentCompletionObj hB Q) := g
  let vP := F.liftIdempotentCompletionSplitHom hB P
  let vQ := F.liftIdempotentCompletionSplitHom hB Q
  obtain ⟨a₀, ha₀⟩ := @hF P.1 Q.1 (B.comp vQ (B.comp g' (B.starHom vP)))
  refine ⟨⟨A.comp Q.2.1 (A.comp a₀ P.2.1), comp_proj_sandwich a₀⟩, ?_⟩
  have hP : B.comp (F.map P.2.1) vP = vP := by
    rw [← F.comp_starHom_liftIdempotentCompletionSplitHom hB P, B.comp_assoc,
      F.starHom_comp_liftIdempotentCompletionSplitHom hB P, B.comp_idObj]
  have hQ : B.comp (B.starHom vQ) (F.map Q.2.1) = B.starHom vQ := by
    rw [← F.comp_starHom_liftIdempotentCompletionSplitHom hB Q, ← B.comp_assoc,
      F.starHom_comp_liftIdempotentCompletionSplitHom hB Q, B.idObj_comp]
  change B.comp (B.starHom vQ) (B.comp (F.map (A.comp Q.2.1 (A.comp a₀ P.2.1))) vP) = g'
  rw [F.map_comp, F.map_comp, B.comp_assoc (F.map Q.2.1), B.comp_assoc (F.map a₀), hP,
    ← B.comp_assoc (B.starHom vQ), hQ, ha₀, B.comp_assoc vQ, ← B.comp_assoc (B.starHom vQ) vQ,
    F.starHom_comp_liftIdempotentCompletionSplitHom hB Q, B.idObj_comp, B.comp_assoc,
    F.starHom_comp_liftIdempotentCompletionSplitHom hB P, B.comp_idObj]

noncomputable def liftIdempotentCompletionUnitaryEquiv (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (hFaithful : F.IsFaithful) (hFull : F.IsFull)
    (hSummand : ∀ y : B.Obj, ∃ (x : A.Obj) (v : B.Hom y (F.obj x)), B.IsIsometry v) :
    CStarCategory.UnitaryEquivalence A.idempotentCompletion B :=
  (F.liftIdempotentCompletion hB).toUnitaryEquivalence
    (F.liftIdempotentCompletion_isUnitalFunctor hB)
    (F.liftIdempotentCompletion_isFaithful hB hFaithful)
    (F.liftIdempotentCompletion_isFull hB hFull)
    fun y ↦ by
      obtain ⟨x, v, hv⟩ := hSummand y
      have hprojB : B.IsStarProjection (B.comp v (B.starHom v)) := hv.isStarProjection_comp_starHom
      obtain ⟨p, hp_map⟩ := @hFull x x (B.comp v (B.starHom v))
      have hp : A.IsStarProjection p :=
        ⟨hFaithful (by rw [F.map_comp, hp_map, hprojB.1]),
          hFaithful (by rw [F.map_starHom, hp_map, hprojB.2])⟩
      let P : A.IdempotentObj := ⟨x, ⟨p, hp⟩⟩
      let vP := F.liftIdempotentCompletionSplitHom hB P
      have hv_id : B.comp (B.starHom v) v = B.idObj y := hv
      have hvP_id : B.comp (B.starHom vP) vP = B.idObj (F.liftIdempotentCompletionObj hB P) :=
        F.liftIdempotentCompletionSplitHom_isIsometry hB P
      have hvP_proj : B.comp vP (B.starHom vP) = B.comp v (B.starHom v) :=
        (F.comp_starHom_liftIdempotentCompletionSplitHom hB P).trans hp_map
      refine ⟨P, ⟨{ hom := B.comp (B.starHom v) vP
                    starHom_comp_hom := ?_
                    hom_comp_starHom := ?_ }⟩⟩
      · calc B.comp (B.starHom (B.comp (B.starHom v) vP)) (B.comp (B.starHom v) vP)
            = B.comp (B.starHom vP) (B.comp (B.comp v (B.starHom v)) vP) := by
                rw [B.starHom_comp, B.starHom_involutive, B.comp_assoc, ← B.comp_assoc v]
          _ = B.idObj (F.liftIdempotentCompletionObj hB P) := by
                rw [← hvP_proj, B.comp_assoc, hvP_id, B.comp_idObj, hvP_id]
      · calc B.comp (B.comp (B.starHom v) vP) (B.starHom (B.comp (B.starHom v) vP))
            = B.comp (B.starHom v) (B.comp (B.comp vP (B.starHom vP)) v) := by
                rw [B.starHom_comp, B.starHom_involutive, B.comp_assoc, ← B.comp_assoc vP]
          _ = B.idObj y := by
                rw [hvP_proj, B.comp_assoc, hv_id, B.comp_idObj, hv_id]

@[simp, grind =]
lemma liftIdempotentCompletionUnitaryEquiv_functor (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (hFaithful : F.IsFaithful) (hFull : F.IsFull)
    (hSummand : ∀ y : B.Obj, ∃ (x : A.Obj) (v : B.Hom y (F.obj x)), B.IsIsometry v) :
    (F.liftIdempotentCompletionUnitaryEquiv hB hFaithful hFull hSummand).functor =
      F.liftIdempotentCompletion hB := rfl

section UnitalSource

variable [A.HasIdentities]

noncomputable def liftIdempotentCompletionCompIso (F : CStarFunctor A B)
    (hF : F.IsUnitalFunctor) (hB : B.IsIdempotentComplete) (x : A.Obj) :
    B.UnitaryIso (((F.liftIdempotentCompletion hB).comp A.toIdempotentCompletion).obj x)
      (F.obj x) where
  hom := F.liftIdempotentCompletionSplitHom hB (A.toIdempotentCompletion.obj x)
  starHom_comp_hom :=
    F.liftIdempotentCompletionSplitHom_isIsometry hB (A.toIdempotentCompletion.obj x)
  hom_comp_starHom :=
    (F.comp_starHom_liftIdempotentCompletionSplitHom hB (A.toIdempotentCompletion.obj x)).trans
      (hF x)

@[simp, grind =]
lemma liftIdempotentCompletionCompIso_hom (F : CStarFunctor A B) (hF : F.IsUnitalFunctor)
    (hB : B.IsIdempotentComplete) (x : A.Obj) :
    ((F.liftIdempotentCompletionCompIso hF hB x).hom :
      B.Hom (F.liftIdempotentCompletionObj hB (A.toIdempotentCompletion.obj x)) (F.obj x)) =
      F.liftIdempotentCompletionSplitHom hB (A.toIdempotentCompletion.obj x) := rfl

theorem liftIdempotentCompletionCompIso_naturality (F : CStarFunctor A B)
    (hF : F.IsUnitalFunctor) (hB : B.IsIdempotentComplete) {x y : A.Obj} (f : A.Hom x y) :
    B.comp (F.liftIdempotentCompletionCompIso hF hB y).hom
      (((F.liftIdempotentCompletion hB).comp A.toIdempotentCompletion).map f) =
      B.comp (F.map f) (F.liftIdempotentCompletionCompIso hF hB x).hom := by
  let v : ∀ z : A.Obj,
      B.Hom (F.liftIdempotentCompletionObj hB (A.toIdempotentCompletion.obj z)) (F.obj z) :=
    fun z ↦ F.liftIdempotentCompletionSplitHom hB (A.toIdempotentCompletion.obj z)
  have hcoiso : B.comp (v y) (B.starHom (v y)) = B.idObj (F.obj y) :=
    (F.comp_starHom_liftIdempotentCompletionSplitHom hB (A.toIdempotentCompletion.obj y)).trans
      (hF y)
  change B.comp (v y) (B.comp (B.starHom (v y)) (B.comp (F.map f) (v x))) = B.comp (F.map f) (v x)
  rw [← B.comp_assoc, hcoiso, B.idObj_comp]

private lemma comp_w_isometry_and_proj (F : CStarFunctor A B)
    (G : CStarFunctor A.idempotentCompletion B) (hG : G.IsUnitalFunctor)
    (α : ∀ x : A.Obj, B.UnitaryIso ((G.comp A.toIdempotentCompletion).obj x) (F.obj x))
    (hα_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      B.comp (α y).hom ((G.comp A.toIdempotentCompletion).map f) =
        B.comp (F.map f) (α x).hom)
    (P : A.IdempotentObj) :
    let αh : B.Hom (G.obj (A.toIdempotentCompletion.obj P.1)) (F.obj P.1) := (α P.1).hom
    let w : B.Hom (G.obj P) (F.obj P.1) := B.comp αh (G.map (A.idempotentObjIncl P))
    B.comp (B.starHom w) w = B.idObj (G.obj P) ∧ B.comp w (B.starHom w) = F.map P.2.1 := by
  let αh : B.Hom (G.obj (A.toIdempotentCompletion.obj P.1)) (F.obj P.1) := (α P.1).hom
  have hα_iso : B.comp (B.starHom αh) αh = B.idObj (G.obj (A.toIdempotentCompletion.obj P.1)) :=
    (α P.1).starHom_comp_hom
  have hα_coiso : B.comp αh (B.starHom αh) = B.idObj (F.obj P.1) := (α P.1).hom_comp_starHom
  have hα_nat' : B.comp αh (G.map (A.toIdempotentCompletion.map P.2.1)) = B.comp (F.map P.2.1) αh :=
    hα_nat P.2.1
  let w : B.Hom (G.obj P) (F.obj P.1) := B.comp αh (G.map (A.idempotentObjIncl P))
  refine ⟨?_, ?_⟩
  · calc B.comp (B.starHom w) w
        = B.comp (B.starHom (G.map (A.idempotentObjIncl P)))
            (B.comp (B.comp (B.starHom αh) αh) (G.map (A.idempotentObjIncl P))) := by
            dsimp only [w]; rw [B.starHom_comp, B.comp_assoc, ← B.comp_assoc (B.starHom αh)]
      _ = G.map (A.idempotentCompletion.idObj P) := by
            rw [hα_iso, B.idObj_comp, ← G.map_starHom, ← G.map_comp,
              A.starHom_comp_idempotentObjIncl]
      _ = B.idObj (G.obj P) := hG P
  · calc B.comp w (B.starHom w)
        = B.comp αh (B.comp (G.map (A.toIdempotentCompletion.map P.2.1)) (B.starHom αh)) := by
            dsimp only [w]
            rw [B.starHom_comp, ← G.map_starHom, B.comp_assoc,
              ← B.comp_assoc (G.map (A.idempotentObjIncl P)), ← G.map_comp,
              A.comp_starHom_idempotentObjIncl]
      _ = B.comp (F.map P.2.1) (B.comp αh (B.starHom αh)) := by
            rw [← B.comp_assoc, hα_nat', B.comp_assoc]
      _ = F.map P.2.1 := by rw [hα_coiso, B.comp_idObj]

noncomputable def liftIdempotentCompletionUniqueIso (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (G : CStarFunctor A.idempotentCompletion B)
    (hG : G.IsUnitalFunctor)
    (α : ∀ x : A.Obj, B.UnitaryIso ((G.comp A.toIdempotentCompletion).obj x) (F.obj x))
    (hα_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      B.comp (α y).hom ((G.comp A.toIdempotentCompletion).map f) =
        B.comp (F.map f) (α x).hom)
    (P : A.idempotentCompletion.Obj) :
    B.UnitaryIso (G.obj P) ((F.liftIdempotentCompletion hB).obj P) where
  hom :=
    let αh : B.Hom (G.obj (A.toIdempotentCompletion.obj P.1)) (F.obj P.1) := (α P.1).hom
    B.comp (B.starHom (F.liftIdempotentCompletionSplitHom hB P))
      (B.comp αh (G.map (A.idempotentObjIncl P)))
  starHom_comp_hom := by
    let αh : B.Hom (G.obj (A.toIdempotentCompletion.obj P.1)) (F.obj P.1) := (α P.1).hom
    let w : B.Hom (G.obj P) (F.obj P.1) := B.comp αh (G.map (A.idempotentObjIncl P))
    obtain ⟨hw_iso, hw_proj⟩ := comp_w_isometry_and_proj F G hG α hα_nat P
    let vP := F.liftIdempotentCompletionSplitHom hB P
    have hv_proj := F.comp_starHom_liftIdempotentCompletionSplitHom hB P
    change B.comp (B.starHom (B.comp (B.starHom vP) w)) (B.comp (B.starHom vP) w) =
      B.idObj (G.obj P)
    calc B.comp (B.starHom (B.comp (B.starHom vP) w)) (B.comp (B.starHom vP) w)
        = B.comp (B.starHom w) (B.comp (F.map P.2.1) w) := by
            rw [B.starHom_comp, B.starHom_involutive, B.comp_assoc,
              ← B.comp_assoc vP (B.starHom vP), hv_proj]
      _ = B.comp (B.starHom w) (B.comp (B.comp w (B.starHom w)) w) := by rw [hw_proj]
      _ = B.idObj (G.obj P) := by rw [B.comp_assoc w, hw_iso, B.comp_idObj, hw_iso]
  hom_comp_starHom := by
    let αh : B.Hom (G.obj (A.toIdempotentCompletion.obj P.1)) (F.obj P.1) := (α P.1).hom
    let w : B.Hom (G.obj P) (F.obj P.1) := B.comp αh (G.map (A.idempotentObjIncl P))
    obtain ⟨_, hw_proj⟩ := comp_w_isometry_and_proj F G hG α hα_nat P
    let vP := F.liftIdempotentCompletionSplitHom hB P
    have hv_iso : B.comp (B.starHom vP) vP = B.idObj (F.liftIdempotentCompletionObj hB P) :=
      F.liftIdempotentCompletionSplitHom_isIsometry hB P
    have hv_proj := F.comp_starHom_liftIdempotentCompletionSplitHom hB P
    change B.comp (B.comp (B.starHom vP) w) (B.starHom (B.comp (B.starHom vP) w)) =
      B.idObj (F.liftIdempotentCompletionObj hB P)
    calc B.comp (B.comp (B.starHom vP) w) (B.starHom (B.comp (B.starHom vP) w))
        = B.comp (B.starHom vP) (B.comp (F.map P.2.1) vP) := by
            rw [B.starHom_comp, B.starHom_involutive, B.comp_assoc, ← B.comp_assoc w, hw_proj]
      _ = B.idObj (F.liftIdempotentCompletionObj hB P) := by
            rw [← hv_proj, B.comp_assoc, ← B.comp_assoc (B.starHom vP), hv_iso, B.idObj_comp]

@[simp, grind =]
lemma liftIdempotentCompletionUniqueIso_hom (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (G : CStarFunctor A.idempotentCompletion B)
    (hG : G.IsUnitalFunctor)
    (α : ∀ x : A.Obj, B.UnitaryIso ((G.comp A.toIdempotentCompletion).obj x) (F.obj x))
    (hα_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      B.comp (α y).hom ((G.comp A.toIdempotentCompletion).map f) =
        B.comp (F.map f) (α x).hom)
    (P : A.idempotentCompletion.Obj) :
    ((F.liftIdempotentCompletionUniqueIso hB G hG α hα_nat P).hom :
      B.Hom (G.obj P) (F.liftIdempotentCompletionObj hB P)) =
      B.comp (B.starHom (F.liftIdempotentCompletionSplitHom hB P))
        (B.comp ((α P.1).hom : B.Hom (G.obj (A.toIdempotentCompletion.obj P.1)) (F.obj P.1))
          (G.map (A.idempotentObjIncl P))) := rfl

theorem liftIdempotentCompletionUniqueIso_naturality (F : CStarFunctor A B)
    (hB : B.IsIdempotentComplete) (G : CStarFunctor A.idempotentCompletion B)
    (hG : G.IsUnitalFunctor)
    (α : ∀ x : A.Obj, B.UnitaryIso ((G.comp A.toIdempotentCompletion).obj x) (F.obj x))
    (hα_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      B.comp (α y).hom ((G.comp A.toIdempotentCompletion).map f) =
        B.comp (F.map f) (α x).hom)
    {P Q : A.idempotentCompletion.Obj} (a : A.idempotentCompletion.Hom P Q) :
    B.comp (F.liftIdempotentCompletionUniqueIso hB G hG α hα_nat Q).hom (G.map a) =
      B.comp ((F.liftIdempotentCompletion hB).map a)
        (F.liftIdempotentCompletionUniqueIso hB G hG α hα_nat P).hom := by
  let αh : ∀ x : A.Obj, B.Hom (G.obj (A.toIdempotentCompletion.obj x)) (F.obj x) :=
    fun x ↦ (α x).hom
  have hα_nat' : B.comp (αh Q.1) (G.map (A.toIdempotentCompletion.map a.1)) =
      B.comp (F.map a.1) (αh P.1) := hα_nat a.1
  let w : ∀ R : A.IdempotentObj, B.Hom (G.obj R) (F.obj R.1) :=
    fun R ↦ B.comp (αh R.1) (G.map (A.idempotentObjIncl R))
  obtain ⟨hw_iso_P, hw_proj_P⟩ := comp_w_isometry_and_proj F G hG α hα_nat P
  have hw_nat : B.comp (w Q) (G.map a) = B.comp (F.map a.1) (w P) := by
    calc B.comp (w Q) (G.map a)
        = B.comp (αh Q.1) (G.map (A.idempotentCompletion.comp (A.idempotentObjIncl Q) a)) := by
            dsimp only [w]; rw [B.comp_assoc, ← G.map_comp]
      _ = B.comp (B.comp (αh Q.1) (G.map (A.toIdempotentCompletion.map a.1)))
            (G.map (A.idempotentObjIncl P)) := by
            rw [A.idempotentObjIncl_naturality a, G.map_comp, B.comp_assoc]
      _ = B.comp (F.map a.1) (w P) := by rw [hα_nat', B.comp_assoc]
  let vP := F.liftIdempotentCompletionSplitHom hB P
  let vQ := F.liftIdempotentCompletionSplitHom hB Q
  change B.comp (B.comp (B.starHom vQ) (w Q)) (G.map a) =
    B.comp (B.comp (B.starHom vQ) (B.comp (F.map a.1) vP)) (B.comp (B.starHom vP) (w P))
  rw [B.comp_assoc (B.starHom vQ) (w Q), hw_nat]
  have h_vp : B.comp vP (B.comp (B.starHom vP) (w P)) = w P := by
    rw [← B.comp_assoc, F.comp_starHom_liftIdempotentCompletionSplitHom hB P, ← hw_proj_P,
      B.comp_assoc, hw_iso_P, B.comp_idObj]
  simp only [B.comp_assoc, h_vp]

theorem liftIdempotentCompletionUniqueIso_comp_hom (F : CStarFunctor A B)
    (hF : F.IsUnitalFunctor) (hB : B.IsIdempotentComplete)
    (G : CStarFunctor A.idempotentCompletion B) (hG : G.IsUnitalFunctor)
    (α : ∀ x : A.Obj, B.UnitaryIso ((G.comp A.toIdempotentCompletion).obj x) (F.obj x))
    (hα_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      B.comp (α y).hom ((G.comp A.toIdempotentCompletion).map f) =
        B.comp (F.map f) (α x).hom)
    (x : A.Obj) :
    B.comp (F.liftIdempotentCompletionCompIso hF hB x).hom
      (F.liftIdempotentCompletionUniqueIso hB G hG α hα_nat
        (A.toIdempotentCompletion.obj x)).hom = (α x).hom := by
  let P₀ := A.toIdempotentCompletion.obj x
  let αx : B.Hom (G.obj P₀) (F.obj x) := (α x).hom
  let vx : B.Hom (F.liftIdempotentCompletionObj hB P₀) (F.obj x) :=
    F.liftIdempotentCompletionSplitHom hB P₀
  have hcoiso : B.comp vx (B.starHom vx) = B.idObj (F.obj x) :=
    (F.comp_starHom_liftIdempotentCompletionSplitHom hB P₀).trans (hF x)
  change B.comp vx (B.comp (B.starHom vx)
    (B.comp αx (G.map (A.idempotentCompletion.idObj P₀)))) = αx
  rw [hG P₀, B.comp_idObj, ← B.comp_assoc, hcoiso, B.idObj_comp]

theorem liftIdempotentCompletion_unique (F : CStarFunctor A B) (hB : B.IsIdempotentComplete)
    (G : CStarFunctor A.idempotentCompletion B) (hG : G.IsUnitalFunctor)
    (α : ∀ x : A.Obj, B.UnitaryIso ((G.comp A.toIdempotentCompletion).obj x) (F.obj x))
    (hα_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      B.comp (α y).hom ((G.comp A.toIdempotentCompletion).map f) =
        B.comp (F.map f) (α x).hom) :
    ∃ β : ∀ P : A.idempotentCompletion.Obj,
        B.UnitaryIso (G.obj P) ((F.liftIdempotentCompletion hB).obj P),
      ∀ {P Q : A.idempotentCompletion.Obj} (a : A.idempotentCompletion.Hom P Q),
        B.comp (β Q).hom (G.map a) = B.comp ((F.liftIdempotentCompletion hB).map a) (β P).hom :=
  ⟨F.liftIdempotentCompletionUniqueIso hB G hG α hα_nat,
    fun a ↦ F.liftIdempotentCompletionUniqueIso_naturality hB G hG α hα_nat a⟩

end UnitalSource

end Lift

end UniversalProperty

end CStarFunctor

namespace CStarCategory

def UnitaryIso.ofIntertwiningProj {C : CStarCategory.{u, v}} [C.HasIdentities]
    {P Q : C.IdempotentObj} (u : C.UnitaryIso P.1 Q.1)
    (hinter : C.comp u.hom P.2.1 = C.comp Q.2.1 u.hom) :
    C.idempotentCompletion.UnitaryIso P Q where
  hom := ⟨C.comp u.hom P.2.1, by
    rw [C.comp_assoc u.hom P.2.1, P.2.2.1, hinter, ← C.comp_assoc, Q.2.2.1]⟩
  starHom_comp_hom := Subtype.ext <| by
    change C.comp (C.starHom (C.comp u.hom P.2.1)) (C.comp u.hom P.2.1) = P.2.1
    rw [C.starHom_comp, P.2.2.2, C.comp_assoc, ← C.comp_assoc (C.starHom u.hom),
      u.starHom_comp_hom, C.idObj_comp, P.2.2.1]
  hom_comp_starHom := Subtype.ext <| by
    change C.comp (C.comp u.hom P.2.1) (C.starHom (C.comp u.hom P.2.1)) = Q.2.1
    rw [hinter, C.starHom_comp, Q.2.2.2, C.comp_assoc, ← C.comp_assoc u.hom,
      u.hom_comp_starHom, C.idObj_comp, Q.2.2.1]

@[simp, grind =]
lemma UnitaryIso.ofIntertwiningProj_hom_coe {C : CStarCategory.{u, v}} [C.HasIdentities]
    {P Q : C.IdempotentObj} (u : C.UnitaryIso P.1 Q.1)
    (hinter : C.comp u.hom P.2.1 = C.comp Q.2.1 u.hom) :
    (UnitaryIso.ofIntertwiningProj u hinter).hom.1 = C.comp u.hom P.2.1 := rfl

noncomputable def UnitaryEquivalence.mapIdempotentCompletion
    {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
    [A.HasIdentities] [B.HasIdentities] (e : UnitaryEquivalence A B) :
    UnitaryEquivalence A.idempotentCompletion B.idempotentCompletion where
  functor := e.functor.mapIdempotentCompletion
  inverse := e.inverse.mapIdempotentCompletion
  isUnital_functor := e.functor.mapIdempotentCompletion_isUnitalFunctor
  isUnital_inverse := e.inverse.mapIdempotentCompletion_isUnitalFunctor
  unitIso P := UnitaryIso.ofIntertwiningProj (Q := e.inverse.mapIdempotentCompletion.obj
      (e.functor.mapIdempotentCompletion.obj P)) (e.unitIso P.1) (e.unitIso_naturality P.2.1)
  unitIso_naturality {P₁ P₂} f := Subtype.ext <| by
    change A.comp (A.comp (e.unitIso P₂.1).hom P₂.2.1) f.1 =
      A.comp (e.inverse.map (e.functor.map f.1)) (A.comp (e.unitIso P₁.1).hom P₁.2.1)
    rw [A.comp_assoc, f.comp_left_proj, e.unitIso_naturality P₁.2.1, ← A.comp_assoc,
      ← e.inverse.map_comp, ← e.functor.map_comp, f.comp_right_proj, e.unitIso_naturality f.1]
  counitIso Q := UnitaryIso.ofIntertwiningProj (P := e.functor.mapIdempotentCompletion.obj
      (e.inverse.mapIdempotentCompletion.obj Q)) (e.counitIso Q.1) (e.counitIso_naturality Q.2.1)
  counitIso_naturality {Q₁ Q₂} g := Subtype.ext <| by
    change B.comp (B.comp (e.counitIso Q₂.1).hom (e.functor.map (e.inverse.map Q₂.2.1)))
        (e.functor.map (e.inverse.map g.1)) =
      B.comp g.1 (B.comp (e.counitIso Q₁.1).hom (e.functor.map (e.inverse.map Q₁.2.1)))
    rw [B.comp_assoc, ← e.functor.map_comp, ← e.inverse.map_comp, g.comp_left_proj,
      e.counitIso_naturality g.1, e.counitIso_naturality Q₁.2.1, ← B.comp_assoc, g.comp_right_proj]

@[simp, grind =]
lemma UnitaryEquivalence.mapIdempotentCompletion_functor
    {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
    [A.HasIdentities] [B.HasIdentities] (e : UnitaryEquivalence A B) :
    e.mapIdempotentCompletion.functor = e.functor.mapIdempotentCompletion := rfl

@[simp, grind =]
lemma UnitaryEquivalence.mapIdempotentCompletion_inverse
    {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
    [A.HasIdentities] [B.HasIdentities] (e : UnitaryEquivalence A B) :
    e.mapIdempotentCompletion.inverse = e.inverse.mapIdempotentCompletion := rfl

section Equivalence

variable (A : CStarCategory.{u, v}) [A.HasIdentities]

noncomputable def idempotentCompletionUnitaryEquiv (hA : A.IsIdempotentComplete) :
    UnitaryEquivalence A A.idempotentCompletion where
  functor := A.toIdempotentCompletion
  inverse := (CStarFunctor.id A).liftIdempotentCompletion hA
  isUnital_functor := A.toIdempotentCompletion_isUnitalFunctor
  isUnital_inverse := (CStarFunctor.id A).liftIdempotentCompletion_isUnitalFunctor hA
  unitIso x := ((CStarFunctor.id A).liftIdempotentCompletionCompIso (fun _ ↦ rfl) hA x).symm
  unitIso_naturality {x y} f := by
    let R := (CStarFunctor.id A).liftIdempotentCompletion hA
    let α : ∀ z : A.Obj, A.Hom (R.obj (A.toIdempotentCompletion.obj z)) z := fun z ↦
      (CStarFunctor.id A).liftIdempotentCompletionSplitHom hA (A.toIdempotentCompletion.obj z)
    have hα_iso : ∀ z, A.comp (A.starHom (α z)) (α z) = A.idObj (R.obj _) := fun z ↦
      (CStarFunctor.id A).liftIdempotentCompletionSplitHom_isIsometry hA _
    have hα_coiso : ∀ z, A.comp (α z) (A.starHom (α z)) = A.idObj z := fun z ↦
      (CStarFunctor.id A).comp_starHom_liftIdempotentCompletionSplitHom hA _
    have hnat : A.comp (α y) (R.map (A.toIdempotentCompletion.map f)) = A.comp f (α x) :=
      (CStarFunctor.id A).liftIdempotentCompletionCompIso_naturality (fun _ ↦ rfl) hA f
    change A.comp (A.starHom (α y)) f =
      A.comp (R.map (A.toIdempotentCompletion.map f)) (A.starHom (α x))
    calc A.comp (A.starHom (α y)) f
        = A.comp (A.starHom (α y)) (A.comp (A.comp f (α x)) (A.starHom (α x))) := by
            rw [A.comp_assoc f, hα_coiso x, A.comp_idObj]
      _ = A.comp (A.comp (A.starHom (α y)) (α y))
            (A.comp (R.map (A.toIdempotentCompletion.map f)) (A.starHom (α x))) := by
            rw [← hnat]; simp only [A.comp_assoc]
      _ = A.comp (R.map (A.toIdempotentCompletion.map f)) (A.starHom (α x)) := by
            rw [hα_iso y, A.idObj_comp]
  counitIso P :=
    let R := (CStarFunctor.id A).liftIdempotentCompletion hA
    let vP : A.Hom (R.obj P) P.1 := (CStarFunctor.id A).liftIdempotentCompletionSplitHom hA P
    have hv_iso : A.comp (A.starHom vP) vP = A.idObj (R.obj P) :=
      (CStarFunctor.id A).liftIdempotentCompletionSplitHom_isIsometry hA P
    have hv_proj : A.comp vP (A.starHom vP) = P.2.1 :=
      (CStarFunctor.id A).comp_starHom_liftIdempotentCompletionSplitHom hA P
    { hom := ⟨vP, by
        change A.comp P.2.1 (A.comp vP (A.idObj (R.obj P))) = vP
        rw [A.comp_idObj, ← hv_proj, A.comp_assoc, hv_iso, A.comp_idObj]⟩
      starHom_comp_hom := Subtype.ext hv_iso
      hom_comp_starHom := Subtype.ext hv_proj }
  counitIso_naturality {P Q} g := Subtype.ext <| by
    let R := (CStarFunctor.id A).liftIdempotentCompletion hA
    let vP : A.Hom (R.obj P) P.1 := (CStarFunctor.id A).liftIdempotentCompletionSplitHom hA P
    let vQ : A.Hom (R.obj Q) Q.1 := (CStarFunctor.id A).liftIdempotentCompletionSplitHom hA Q
    have hvQ_proj : A.comp vQ (A.starHom vQ) = Q.2.1 :=
      (CStarFunctor.id A).comp_starHom_liftIdempotentCompletionSplitHom hA Q
    change A.comp vQ (A.comp (A.starHom vQ) (A.comp g.1 vP)) = A.comp g.1 vP
    rw [← A.comp_assoc vQ, hvQ_proj, ← A.comp_assoc, g.comp_left_proj]

@[simp, grind =]
lemma idempotentCompletionUnitaryEquiv_functor (hA : A.IsIdempotentComplete) :
    (A.idempotentCompletionUnitaryEquiv hA).functor = A.toIdempotentCompletion := rfl

@[simp, grind =]
lemma idempotentCompletionUnitaryEquiv_inverse (hA : A.IsIdempotentComplete) :
    (A.idempotentCompletionUnitaryEquiv hA).inverse =
      (CStarFunctor.id A).liftIdempotentCompletion hA := rfl

theorem IsIdempotentComplete.of_unitaryEquivalence {A : CStarCategory.{u₁, v₁}}
    {B : CStarCategory.{u₂, v₂}} [A.HasIdentities] [B.HasIdentities]
    (e : UnitaryEquivalence A B) (hB : B.IsIdempotentComplete) :
    A.IsIdempotentComplete := by
  intro x p hp
  obtain ⟨y, v, hv_iso, hv_proj⟩ := hB (e.functor.map_isStarProjection hp)
  let u := e.unitIso x
  refine ⟨e.inverse.obj y, A.comp (A.starHom u.hom) (e.inverse.map v), ?_, ?_⟩
  · rw [isIsometry_iff]
    calc A.comp (A.starHom (A.comp (A.starHom u.hom) (e.inverse.map v)))
          (A.comp (A.starHom u.hom) (e.inverse.map v))
        = A.comp (A.starHom (e.inverse.map v))
            (A.comp (A.comp u.hom (A.starHom u.hom)) (e.inverse.map v)) := by
            simp only [A.starHom_comp, A.starHom_involutive, A.comp_assoc]
      _ = A.idObj (e.inverse.obj y) := by
            rw [u.hom_comp_starHom, A.idObj_comp]
            exact e.inverse.map_isIsometry e.isUnital_inverse hv_iso
  · calc A.comp (A.comp (A.starHom u.hom) (e.inverse.map v))
          (A.starHom (A.comp (A.starHom u.hom) (e.inverse.map v)))
        = A.comp (A.starHom u.hom)
            (A.comp (e.inverse.map (B.comp v (B.starHom v))) u.hom) := by
            rw [A.starHom_comp, A.starHom_involutive, ← e.inverse.map_starHom, A.comp_assoc,
              ← A.comp_assoc (e.inverse.map v), ← e.inverse.map_comp]
      _ = A.comp (A.comp (A.starHom u.hom) u.hom) p := by
            rw [hv_proj, ← e.unitIso_naturality p, ← A.comp_assoc]
      _ = p := by rw [u.starHom_comp_hom, A.idObj_comp]

theorem IsIdempotentComplete.of_cstarEquivalence {A : CStarCategory.{u₁, v₁}}
    {B : CStarCategory.{u₂, v₂}} [A.HasIdentities] [B.HasIdentities]
    (e : CStarEquivalence A B) (hB : B.IsIdempotentComplete) :
    A.IsIdempotentComplete :=
  IsIdempotentComplete.of_unitaryEquivalence e.toUnitaryEquivalence hB

theorem isIdempotentComplete_iff_nonempty_unitaryEquiv :
    A.IsIdempotentComplete ↔ Nonempty (UnitaryEquivalence A A.idempotentCompletion) :=
  ⟨fun hA ↦ ⟨A.idempotentCompletionUnitaryEquiv hA⟩,
    fun ⟨e⟩ ↦ IsIdempotentComplete.of_unitaryEquivalence e
      A.isIdempotentComplete_idempotentCompletion⟩

end Equivalence

section Witnesses

theorem not_splitsProjection_zero_ofCStarAlgebra (R : Type v) [CStarAlgebra R] [Nontrivial R]
    (x : (ofCStarAlgebra.{u, v} R).Obj) :
    ¬ (ofCStarAlgebra.{u, v} R).SplitsProjection
        (0 : (ofCStarAlgebra.{u, v} R).Hom x x) := by
  rintro ⟨y, v, hv_iso, hv_proj⟩
  have hv0 : v = 0 := (ofCStarAlgebra.{u, v} R).comp_star_self_eq_zero_iff.mp hv_proj
  have h1 : (ofCStarAlgebra.{u, v} R).comp ((ofCStarAlgebra.{u, v} R).starHom v) v =
      (ofCStarAlgebra.{u, v} R).idObj y := hv_iso
  rw [hv0, (ofCStarAlgebra.{u, v} R).comp_zero] at h1
  exact zero_ne_one (show (0 : R) = 1 from h1)

theorem not_isIdempotentComplete_ofCStarAlgebra (R : Type v) [CStarAlgebra R] [Nontrivial R] :
    ¬ (ofCStarAlgebra.{u, v} R).IsIdempotentComplete := fun h ↦
  let u₀ : (ofCStarAlgebra.{u, v} R).Obj := PUnit.unit
  not_splitsProjection_zero_ofCStarAlgebra R u₀
    (h ((ofCStarAlgebra.{u, v} R).isStarProjection_zero u₀))

theorem not_isIdempotentComplete_ofCStarAlgebra_complex :
    Nontrivial ((ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      ¬ (ofCStarAlgebra.{0, 0} ℂ).IsIdempotentComplete :=
  ⟨inferInstanceAs (Nontrivial ℂ), not_isIdempotentComplete_ofCStarAlgebra ℂ⟩

theorem isIdempotentComplete_idempotentCompletion_complex :
    let A₁ := ofCStarAlgebra.{0, 0} ℂ
    let u₀ : A₁.Obj := PUnit.unit
    let P₀ : A₁.IdempotentObj := ⟨u₀, ⟨0, A₁.isStarProjection_zero u₀⟩⟩
    let P₁ : A₁.IdempotentObj := A₁.toIdempotentCompletion.obj u₀
    IsEmpty (A₁.idempotentCompletion.UnitaryIso P₀ P₁) ∧
      Nontrivial A₁.idempotentCompletion.Obj ∧
      Nontrivial (A₁.idempotentCompletion.Hom P₁ P₁) ∧
      A₁.idempotentCompletion.IsIdempotentComplete := by
  let A₁ := ofCStarAlgebra.{0, 0} ℂ
  let u₀ : A₁.Obj := PUnit.unit
  let P₀ : A₁.IdempotentObj := ⟨u₀, ⟨0, A₁.isStarProjection_zero u₀⟩⟩
  let P₁ : A₁.IdempotentObj := A₁.toIdempotentCompletion.obj u₀
  have h_empty : IsEmpty (A₁.idempotentCompletion.UnitaryIso P₀ P₁) := ⟨fun e ↦ by
    let c : ℂ := e.hom.1
    have hc_mul : c * 0 = c := e.hom.comp_right_proj
    have hc0 : c = 0 := (mul_zero c).symm.trans hc_mul |>.symm
    have hc1 : c * star c = 1 := congrArg Subtype.val e.hom_comp_starHom
    rw [hc0, zero_mul] at hc1
    exact zero_ne_one hc1⟩
  have h_ne : P₀ ≠ P₁ := fun h ↦ h_empty.false (h ▸ UnitaryIso.refl A₁.idempotentCompletion P₀)
  refine ⟨h_empty, ⟨⟨P₀, P₁, h_ne⟩⟩,
    ⟨⟨A₁.idempotentCompletion.idObj P₁, 0,
      fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from congrArg Subtype.val h)⟩⟩,
    A₁.isIdempotentComplete_idempotentCompletion⟩

end Witnesses

end CStarCategory
