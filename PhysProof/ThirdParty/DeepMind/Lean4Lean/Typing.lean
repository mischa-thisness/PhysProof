/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers-2024 at commit 61ed363f081fb42dc9522c8d155cd0b524d95828
  (arxiv/2403.14064/Papers/arxiv_2403_14064/Typing.lean).
Modifications: stripped Lean 4 module-system headers (`module`/`public`/`@[expose]`),
rewrote module imports/namespaces to `PhysProof.ThirdParty.DeepMind.*`.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Lean4Lean: Verifying a
   Typechecker for Lean, in Lean", arXiv:2403.14064, https://arxiv.org/abs/2403.14064. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.Set.Defs
import PhysProof.ThirdParty.DeepMind.Lean4Lean.Syntax

/-! Global Environments, Typing Judgment, and Environment Declarations — This module formalizes the global environment structures of Section 4 (`main.tex:535-563`) and. -/

namespace PhysProof.ThirdParty.DeepMind.Lean4Lean

@[ext]
structure VConstant where
  uvars : ℕ
  type : VExpr
  deriving DecidableEq, Repr

@[ext]
structure VDefEq where
  uvars : ℕ
  lhs : VExpr
  rhs : VExpr
  type : VExpr
  deriving DecidableEq, Repr

@[ext]
structure VEnv where
  constants : Lean.Name → Option (Option VConstant)
  defeqs : Set VDefEq

namespace VEnv

def empty : VEnv where
  constants _ := none
  defeqs := ∅

@[simp] theorem empty_constants (c : Lean.Name) : empty.constants c = none := by rfl
@[simp] theorem empty_defeqs (df : VDefEq) : df ∈ empty.defeqs ↔ False := by rfl

def addConst (E : VEnv) (c : Lean.Name) (ci : VConstant) : VEnv where
  constants name := if name = c then some (some ci) else E.constants name
  defeqs := E.defeqs

@[simp] theorem addConst_constants_self (E : VEnv) (c : Lean.Name) (ci : VConstant) :
    (E.addConst c ci).constants c = some (some ci) := by
  change (if c = c then some (some ci) else E.constants c) = some (some ci)
  simp only [↓reduceIte]

theorem addConst_constants_ne (E : VEnv) {c name : Lean.Name} (ci : VConstant) (h : name ≠ c) :
    (E.addConst c ci).constants name = E.constants name := by
  change (if name = c then some (some ci) else E.constants name) = E.constants name
  simp only [h, ↓reduceIte]

@[simp] theorem addConst_defeqs (E : VEnv) (c : Lean.Name) (ci : VConstant) (df : VDefEq) :
    df ∈ (E.addConst c ci).defeqs ↔ df ∈ E.defeqs := by rfl

def blockConst (E : VEnv) (c : Lean.Name) : VEnv where
  constants name := if name = c then some none else E.constants name
  defeqs := E.defeqs

@[simp] theorem blockConst_constants_self (E : VEnv) (c : Lean.Name) :
    (E.blockConst c).constants c = some none := by
  change (if c = c then some none else E.constants c) = some none
  simp only [↓reduceIte]

theorem blockConst_constants_ne (E : VEnv) {c name : Lean.Name} (h : name ≠ c) :
    (E.blockConst c).constants name = E.constants name := by
  change (if name = c then some none else E.constants name) = E.constants name
  simp only [h, ↓reduceIte]

@[simp] theorem blockConst_defeqs (E : VEnv) (c : Lean.Name) (df : VDefEq) :
    df ∈ (E.blockConst c).defeqs ↔ df ∈ E.defeqs := by rfl

def addDefEq (E : VEnv) (df : VDefEq) : VEnv where
  constants := E.constants
  defeqs := { d | d ∈ E.defeqs ∨ d = df }

@[simp] theorem addDefEq_constants (E : VEnv) (df : VDefEq) (c : Lean.Name) :
    (E.addDefEq df).constants c = E.constants c := by rfl

theorem addDefEq_defeqs_iff (E : VEnv) (df d : VDefEq) :
    d ∈ (E.addDefEq df).defeqs ↔ d ∈ E.defeqs ∨ d = df := by rfl

structure LE (E₁ E₂ : VEnv) : Prop where
  constants : ∀ c ci, E₁.constants c = some ci → E₂.constants c = some ci
  defeqs : ∀ df, df ∈ E₁.defeqs → df ∈ E₂.defeqs

theorem LE.refl (E : VEnv) : E.LE E :=
  ⟨fun _ _ h ↦ h, fun _ h ↦ h⟩

theorem LE.trans {E₁ E₂ E₃ : VEnv} (h₁ : E₁.LE E₂) (h₂ : E₂.LE E₃) : E₁.LE E₃ :=
  ⟨fun c ci h ↦ h₂.constants c ci (h₁.constants c ci h),
   fun df h ↦ h₂.defeqs df (h₁.defeqs df h)⟩

theorem le_addConst {E : VEnv} {c : Lean.Name} (ci : VConstant) (hc : E.constants c = none) :
    E.LE (E.addConst c ci) := by
  refine ⟨fun name val hval ↦ ?_, fun _ h ↦ h⟩
  by_cases hne : name = c
  · subst hne
    rw [hc] at hval
    cases hval
  · rw [addConst_constants_ne E ci hne]
    exact hval

theorem le_blockConst {E : VEnv} {c : Lean.Name} (hc : E.constants c = none) :
    E.LE (E.blockConst c) := by
  refine ⟨fun name val hval ↦ ?_, fun _ h ↦ h⟩
  by_cases hne : name = c
  · subst hne
    rw [hc] at hval
    cases hval
  · rw [blockConst_constants_ne E hne]
    exact hval

theorem le_addDefEq (E : VEnv) (df : VDefEq) : E.LE (E.addDefEq df) :=
  ⟨fun _ _ h ↦ h, fun _ h ↦ Or.inl h⟩

inductive IsDefEq (E : VEnv) (n : ℕ) : List VExpr → VExpr → VExpr → VExpr → Prop where
  | bvar {Γ : List VExpr} {i : ℕ} {A : VExpr} :
      Lookup Γ i A → IsDefEq E n Γ (.bvar i) (.bvar i) A
  | symm {Γ : List VExpr} {e₁ e₂ A : VExpr} :
      IsDefEq E n Γ e₁ e₂ A → IsDefEq E n Γ e₂ e₁ A
  | trans {Γ : List VExpr} {e₁ e₂ e₃ A : VExpr} :
      IsDefEq E n Γ e₁ e₂ A → IsDefEq E n Γ e₂ e₃ A → IsDefEq E n Γ e₁ e₃ A
  | sortDF {Γ : List VExpr} {l₁ l₂ : VLevel} :
      l₁.WF n → l₂.WF n → l₁.Equiv l₂ →
      IsDefEq E n Γ (.sort l₁) (.sort l₂) (.sort (.succ l₁))
  | constDF {Γ : List VExpr} {c : Lean.Name} {ci : VConstant} {ls₁ ls₂ : List VLevel} :
      E.constants c = some (some ci) →
      (∀ l ∈ ls₁, l.WF n) →
      (∀ l ∈ ls₂, l.WF n) →
      ls₁.length = ci.uvars →
      List.Forall₂ VLevel.Equiv ls₁ ls₂ →
      IsDefEq E n Γ (.const c ls₁) (.const c ls₂) (ci.type.instL ls₁)
  | lamDF {Γ : List VExpr} {A A' e₁ e₂ B : VExpr} {l : VLevel} :
      IsDefEq E n Γ A A' (.sort l) →
      IsDefEq E n (A :: Γ) e₁ e₂ B →
      IsDefEq E n Γ (.lam A e₁) (.lam A' e₂) (.forallE A B)
  | forallEDF {Γ : List VExpr} {A A' B B' : VExpr} {l₁ l₂ : VLevel} :
      IsDefEq E n Γ A A' (.sort l₁) →
      IsDefEq E n (A :: Γ) B B' (.sort l₂) →
      IsDefEq E n Γ (.forallE A B) (.forallE A' B') (.sort (.imax l₁ l₂))
  | appDF {Γ : List VExpr} {f₁ f₂ a₁ a₂ A B : VExpr} :
      IsDefEq E n Γ f₁ f₂ (.forallE A B) →
      IsDefEq E n Γ a₁ a₂ A →
      IsDefEq E n Γ (.app f₁ a₁) (.app f₂ a₂) (B.inst a₁ 0)
  | defeqDF {Γ : List VExpr} {A B e₁ e₂ : VExpr} {l : VLevel} :
      IsDefEq E n Γ A B (.sort l) →
      IsDefEq E n Γ e₁ e₂ A →
      IsDefEq E n Γ e₁ e₂ B
  | beta {Γ : List VExpr} {A e e' B : VExpr} :
      IsDefEq E n (A :: Γ) e e B →
      IsDefEq E n Γ e' e' A →
      IsDefEq E n Γ (.app (.lam A e) e') (e.inst e' 0) (B.inst e' 0)
  | eta {Γ : List VExpr} {e A B : VExpr} :
      IsDefEq E n Γ e e (.forallE A B) →
      IsDefEq E n Γ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B)
  | proofIrrel {Γ : List VExpr} {p h h' : VExpr} :
      IsDefEq E n Γ p p (.sort .zero) →
      IsDefEq E n Γ h h p →
      IsDefEq E n Γ h' h' p →
      IsDefEq E n Γ h h' p
  | extra {Γ : List VExpr} {df : VDefEq} {ls : List VLevel} :
      df ∈ E.defeqs →
      (∀ l ∈ ls, l.WF n) →
      ls.length = df.uvars →
      IsDefEq E n Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)

def HasType (E : VEnv) (n : ℕ) (Γ : List VExpr) (e A : VExpr) : Prop :=
  E.IsDefEq n Γ e e A

theorem hasType_iff {E : VEnv} {n : ℕ} {Γ : List VExpr} {e A : VExpr} :
    E.HasType n Γ e A ↔ E.IsDefEq n Γ e e A := by rfl

def IsDefEqU (E : VEnv) (n : ℕ) (Γ : List VExpr) (e₁ e₂ : VExpr) : Prop :=
  ∃ A, E.IsDefEq n Γ e₁ e₂ A

theorem isDefEqU_iff {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ : VExpr} :
    E.IsDefEqU n Γ e₁ e₂ ↔ ∃ A, E.IsDefEq n Γ e₁ e₂ A := by rfl

def IsType (E : VEnv) (n : ℕ) (Γ : List VExpr) (A : VExpr) : Prop :=
  ∃ l, E.HasType n Γ A (.sort l)

theorem isType_iff {E : VEnv} {n : ℕ} {Γ : List VExpr} {A : VExpr} :
    E.IsType n Γ A ↔ ∃ l, E.HasType n Γ A (.sort l) := by rfl

inductive OnCtx (E : VEnv) (n : ℕ) : List VExpr → Prop where
  | nil : OnCtx E n []
  | cons {A : VExpr} {Γ : List VExpr} :
      OnCtx E n Γ → E.IsType n Γ A → OnCtx E n (A :: Γ)

theorem IsDefEq.hasType_left {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (h : E.IsDefEq n Γ e₁ e₂ A) : E.HasType n Γ e₁ A :=
  h.trans h.symm

theorem IsDefEq.hasType_right {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (h : E.IsDefEq n Γ e₁ e₂ A) : E.HasType n Γ e₂ A :=
  h.symm.trans h

theorem IsDefEq.isDefEqU {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (h : E.IsDefEq n Γ e₁ e₂ A) : E.IsDefEqU n Γ e₁ e₂ :=
  ⟨A, h⟩

theorem IsDefEqU.symm {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ : VExpr}
    (h : E.IsDefEqU n Γ e₁ e₂) : E.IsDefEqU n Γ e₂ e₁ :=
  let ⟨A, hA⟩ := h
  ⟨A, hA.symm⟩

theorem IsDefEq.mono {E₁ E₂ : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (hLE : E₁.LE E₂) (h : E₁.IsDefEq n Γ e₁ e₂ A) : E₂.IsDefEq n Γ e₁ e₂ A := by
  induction h with
  | bvar hL => exact .bvar hL
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF h₁ h₂ heq => exact .sortDF h₁ h₂ heq
  | constDF hc h₁ h₂ hlen heq => exact .constDF (hLE.constants _ _ hc) h₁ h₂ hlen heq
  | lamDF _ _ ih₁ ih₂ => exact .lamDF ih₁ ih₂
  | forallEDF _ _ ih₁ ih₂ => exact .forallEDF ih₁ ih₂
  | appDF _ _ ih₁ ih₂ => exact .appDF ih₁ ih₂
  | defeqDF _ _ ih₁ ih₂ => exact .defeqDF ih₁ ih₂
  | beta _ _ ih₁ ih₂ => exact .beta ih₁ ih₂
  | eta _ ih => exact .eta ih
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel ih₁ ih₂ ih₃
  | extra hdf hls hlen => exact .extra (hLE.defeqs _ hdf) hls hlen

theorem HasType.mono {E₁ E₂ : VEnv} {n : ℕ} {Γ : List VExpr} {e A : VExpr}
    (hLE : E₁.LE E₂) (h : E₁.HasType n Γ e A) : E₂.HasType n Γ e A :=
  IsDefEq.mono hLE h

theorem IsType.mono {E₁ E₂ : VEnv} {n : ℕ} {Γ : List VExpr} {A : VExpr}
    (hLE : E₁.LE E₂) (h : E₁.IsType n Γ A) : E₂.IsType n Γ A :=
  let ⟨l, hl⟩ := h
  ⟨l, HasType.mono hLE hl⟩

theorem OnCtx.mono {E₁ E₂ : VEnv} {n : ℕ} {Γ : List VExpr}
    (hLE : E₁.LE E₂) (h : E₁.OnCtx n Γ) : E₂.OnCtx n Γ := by
  induction h with
  | nil => exact .nil
  | cons _ hA ih => exact .cons ih (IsType.mono hLE hA)

inductive Ordered : VEnv → Prop where
  | empty : Ordered .empty
  | const {E : VEnv} {c : Lean.Name} {ci : VConstant} :
      Ordered E →
      E.constants c = none →
      E.IsType ci.uvars [] ci.type →
      Ordered (E.addConst c ci)
  | block {E : VEnv} {c : Lean.Name} :
      Ordered E →
      E.constants c = none →
      Ordered (E.blockConst c)
  | defeq {E : VEnv} {df : VDefEq} :
      Ordered E →
      E.HasType df.uvars [] df.lhs df.type →
      E.HasType df.uvars [] df.rhs df.type →
      Ordered (E.addDefEq df)

def paramList (n : ℕ) : List VLevel :=
  (List.range n).map VLevel.param

@[simp] theorem paramList_length (n : ℕ) : (paramList n).length = n := by
  change ((List.range n).map VLevel.param).length = n
  simp only [List.length_map, List.length_range]

@[simp] theorem paramList_zero : paramList 0 = [] := by rfl

@[simp] theorem paramList_one : paramList 1 = [.param 0] := by rfl

theorem paramList_wf (n : ℕ) : ∀ l ∈ paramList n, l.WF n := by
  intro l hl
  change l ∈ (List.range n).map VLevel.param at hl
  rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
  exact (VLevel.wf_param n i).mpr (List.mem_range.mp hi)

theorem paramList_forall₂_equiv (n : ℕ) :
    List.Forall₂ VLevel.Equiv (paramList n) (paramList n) :=
  List.forall₂_same.mpr (fun l _ ↦ VLevel.Equiv.refl l)

end VEnv

inductive VDecl where
  | block (name : Lean.Name)
  | axiomDecl (name : Lean.Name) (uvars : ℕ) (type : VExpr)
  | opaqueDecl (name : Lean.Name) (uvars : ℕ) (type value : VExpr)
  | defDecl (name : Lean.Name) (uvars : ℕ) (type value : VExpr)
  | exampleDecl (uvars : ℕ) (type value : VExpr)
  deriving DecidableEq, Repr

namespace VDecl

def WF (E : VEnv) : VDecl → Prop
  | .block c => E.constants c = none
  | .axiomDecl c n α => E.constants c = none ∧ E.IsType n [] α
  | .opaqueDecl c n α e => E.constants c = none ∧ E.IsType n [] α ∧ E.HasType n [] e α
  | .defDecl c n α e =>
      E.constants c = none ∧
      E.IsType n [] α ∧
      E.HasType n [] e α ∧
      α.instL (VEnv.paramList n) = α
  | .exampleDecl n α e => E.HasType n [] e α

@[simp] theorem wf_block (E : VEnv) (c : Lean.Name) :
    WF E (.block c) ↔ E.constants c = none := by rfl

theorem wf_axiomDecl_iff (E : VEnv) (c : Lean.Name) (n : ℕ) (α : VExpr) :
    WF E (.axiomDecl c n α) ↔ E.constants c = none ∧ E.IsType n [] α := by rfl

theorem wf_opaqueDecl_iff (E : VEnv) (c : Lean.Name) (n : ℕ) (α e : VExpr) :
    WF E (.opaqueDecl c n α e) ↔
      E.constants c = none ∧ E.IsType n [] α ∧ E.HasType n [] e α := by rfl

theorem wf_defDecl_iff (E : VEnv) (c : Lean.Name) (n : ℕ) (α e : VExpr) :
    WF E (.defDecl c n α e) ↔
      E.constants c = none ∧ E.IsType n [] α ∧ E.HasType n [] e α ∧
      α.instL (VEnv.paramList n) = α := by rfl

@[simp] theorem wf_exampleDecl (E : VEnv) (n : ℕ) (α e : VExpr) :
    WF E (.exampleDecl n α e) ↔ E.HasType n [] e α := by rfl

def add (E : VEnv) : VDecl → VEnv
  | .block c => E.blockConst c
  | .axiomDecl c n α => E.addConst c ⟨n, α⟩
  | .opaqueDecl c n α _ => E.addConst c ⟨n, α⟩
  | .defDecl c n α e =>
      (E.addConst c ⟨n, α⟩).addDefEq ⟨n, .const c (VEnv.paramList n), e, α⟩
  | .exampleDecl _ _ _ => E

@[simp] theorem add_block (E : VEnv) (c : Lean.Name) :
    add E (.block c) = E.blockConst c := by rfl
@[simp] theorem add_axiomDecl (E : VEnv) (c : Lean.Name) (n : ℕ) (α : VExpr) :
    add E (.axiomDecl c n α) = E.addConst c ⟨n, α⟩ := by rfl
@[simp] theorem add_opaqueDecl (E : VEnv) (c : Lean.Name) (n : ℕ) (α e : VExpr) :
    add E (.opaqueDecl c n α e) = E.addConst c ⟨n, α⟩ := by rfl
@[simp] theorem add_defDecl (E : VEnv) (c : Lean.Name) (n : ℕ) (α e : VExpr) :
    add E (.defDecl c n α e) =
      (E.addConst c ⟨n, α⟩).addDefEq ⟨n, .const c (VEnv.paramList n), e, α⟩ := by rfl
@[simp] theorem add_exampleDecl (E : VEnv) (n : ℕ) (α e : VExpr) :
    add E (.exampleDecl n α e) = E := by rfl

theorem le_add {E : VEnv} {d : VDecl} (hd : d.WF E) : E.LE (d.add E) := by
  cases d with
  | block c => exact VEnv.le_blockConst hd
  | axiomDecl c n α => exact VEnv.le_addConst ⟨n, α⟩ hd.1
  | opaqueDecl c n α e => exact VEnv.le_addConst ⟨n, α⟩ hd.1
  | defDecl c n α e =>
    exact (VEnv.le_addConst ⟨n, α⟩ hd.1).trans (VEnv.le_addDefEq _ _)
  | exampleDecl n α e => exact VEnv.LE.refl E

theorem add_ordered {E : VEnv} {d : VDecl} (hE : E.Ordered) (hd : d.WF E) :
    (d.add E).Ordered := by
  cases d with
  | block c => exact .block hE hd
  | axiomDecl c n α => exact .const hE hd.1 hd.2
  | opaqueDecl c n α e => exact .const hE hd.1 hd.2.1
  | defDecl c n α e =>
    rcases hd with ⟨hnone, hty, hval, hinst⟩
    have hE1 : (E.addConst c ⟨n, α⟩).Ordered := .const hE hnone hty
    have hLE : E.LE (E.addConst c ⟨n, α⟩) := VEnv.le_addConst ⟨n, α⟩ hnone
    have hc : (E.addConst c ⟨n, α⟩).HasType n [] (.const c (VEnv.paramList n)) α := by
      have hraw := VEnv.IsDefEq.constDF (E := E.addConst c ⟨n, α⟩) (n := n) (Γ := [])
        (VEnv.addConst_constants_self E c ⟨n, α⟩)
        (VEnv.paramList_wf n) (VEnv.paramList_wf n)
        (VEnv.paramList_length n) (VEnv.paramList_forall₂_equiv n)
      rwa [hinst] at hraw
    exact .defeq hE1 hc (VEnv.HasType.mono hLE hval)
  | exampleDecl n α e => exact hE

end VDecl

end PhysProof.ThirdParty.DeepMind.Lean4Lean
