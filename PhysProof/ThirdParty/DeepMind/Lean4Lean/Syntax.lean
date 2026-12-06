/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers-2024 at commit 61ed363f081fb42dc9522c8d155cd0b524d95828
  (arxiv/2403.14064/Papers/arxiv_2403_14064/Syntax.lean).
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

import Mathlib.Data.List.Forall2
import PhysProof.Linter

/-! Base Syntax: Universe Levels, Expressions, and Local Contexts — This module formalizes the core syntactic objects of Section 2.1 (`main.tex:144-185`) and the. -/

namespace PhysProof.ThirdParty.DeepMind.Lean4Lean

inductive VLevel where
  | zero : VLevel
  | succ : VLevel → VLevel
  | max : VLevel → VLevel → VLevel
  | imax : VLevel → VLevel → VLevel
  | param : ℕ → VLevel
  deriving DecidableEq, Repr

namespace VLevel

def natIMax (a b : ℕ) : ℕ :=
  if b = 0 then 0 else Nat.max a b

def eval (v : ℕ → ℕ) : VLevel → ℕ
  | .zero => 0
  | .succ l => l.eval v + 1
  | .max l₁ l₂ => Nat.max (l₁.eval v) (l₂.eval v)
  | .imax l₁ l₂ => natIMax (l₁.eval v) (l₂.eval v)
  | .param i => v i

@[simp] theorem eval_zero (v : ℕ → ℕ) : eval v .zero = 0 := by rfl
@[simp] theorem eval_succ (v : ℕ → ℕ) (l : VLevel) : eval v (.succ l) = l.eval v + 1 := by rfl
@[simp] theorem eval_max (v : ℕ → ℕ) (l₁ l₂ : VLevel) :
    eval v (.max l₁ l₂) = Nat.max (l₁.eval v) (l₂.eval v) := by rfl
@[simp] theorem eval_imax (v : ℕ → ℕ) (l₁ l₂ : VLevel) :
    eval v (.imax l₁ l₂) = natIMax (l₁.eval v) (l₂.eval v) := by rfl
@[simp] theorem eval_param (v : ℕ → ℕ) (i : ℕ) : eval v (.param i) = v i := by rfl

def WF (n : ℕ) : VLevel → Prop
  | .zero => True
  | .succ l => l.WF n
  | .max l₁ l₂ => l₁.WF n ∧ l₂.WF n
  | .imax l₁ l₂ => l₁.WF n ∧ l₂.WF n
  | .param i => i < n

@[simp, nolint vacuousDecl] theorem wf_zero (n : ℕ) : WF n .zero := by trivial
@[simp] theorem wf_succ (n : ℕ) (l : VLevel) : WF n (.succ l) ↔ l.WF n := by rfl

theorem wf_max_iff (n : ℕ) (l₁ l₂ : VLevel) :
    WF n (.max l₁ l₂) ↔ l₁.WF n ∧ l₂.WF n := by rfl

theorem wf_imax_iff (n : ℕ) (l₁ l₂ : VLevel) :
    WF n (.imax l₁ l₂) ↔ l₁.WF n ∧ l₂.WF n := by rfl

@[simp] theorem wf_param (n i : ℕ) : WF n (.param i) ↔ i < n := by rfl

theorem WF.max {n : ℕ} {l₁ l₂ : VLevel} (h₁ : l₁.WF n) (h₂ : l₂.WF n) :
    (VLevel.max l₁ l₂).WF n := ⟨h₁, h₂⟩

theorem WF.imax {n : ℕ} {l₁ l₂ : VLevel} (h₁ : l₁.WF n) (h₂ : l₂.WF n) :
    (VLevel.imax l₁ l₂).WF n := ⟨h₁, h₂⟩

theorem WF.mono {n m : ℕ} {l : VLevel} (h : l.WF n) (hnm : n ≤ m) : l.WF m := by
  induction l with
  | zero => exact trivial
  | succ l ih => exact ih h
  | max l₁ l₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imax l₁ l₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | param i => exact Nat.lt_of_lt_of_le h hnm

def Equiv (l₁ l₂ : VLevel) : Prop :=
  ∀ v : ℕ → ℕ, l₁.eval v = l₂.eval v

theorem equiv_iff {l₁ l₂ : VLevel} :
    Equiv l₁ l₂ ↔ ∀ v : ℕ → ℕ, l₁.eval v = l₂.eval v := by rfl

theorem Equiv.refl (l : VLevel) : Equiv l l := fun _ ↦ rfl

theorem Equiv.symm {l₁ l₂ : VLevel} (h : Equiv l₁ l₂) : Equiv l₂ l₁ :=
  fun v ↦ (h v).symm

theorem Equiv.trans {l₁ l₂ l₃ : VLevel} (h₁ : Equiv l₁ l₂) (h₂ : Equiv l₂ l₃) :
    Equiv l₁ l₃ := fun v ↦ (h₁ v).trans (h₂ v)

theorem Equiv.succ {l₁ l₂ : VLevel} (h : Equiv l₁ l₂) : Equiv (.succ l₁) (.succ l₂) :=
  fun v ↦ congrArg (· + 1) (h v)

theorem Equiv.max {l₁ l₂ l₁' l₂' : VLevel} (h₁ : Equiv l₁ l₁') (h₂ : Equiv l₂ l₂') :
    Equiv (.max l₁ l₂) (.max l₁' l₂') :=
  fun v ↦ by simp only [eval_max, h₁ v, h₂ v]

theorem Equiv.imax {l₁ l₂ l₁' l₂' : VLevel} (h₁ : Equiv l₁ l₁') (h₂ : Equiv l₂ l₂') :
    Equiv (.imax l₁ l₂) (.imax l₁' l₂') :=
  fun v ↦ by simp only [eval_imax, h₁ v, h₂ v]

def inst (l : VLevel) (ls : List VLevel) : VLevel :=
  match l with
  | .zero => .zero
  | .succ l => .succ (l.inst ls)
  | .max l₁ l₂ => .max (l₁.inst ls) (l₂.inst ls)
  | .imax l₁ l₂ => .imax (l₁.inst ls) (l₂.inst ls)
  | .param i => ls.getD i .zero

@[simp] theorem inst_zero (ls : List VLevel) : inst .zero ls = .zero := by rfl
@[simp] theorem inst_succ (l : VLevel) (ls : List VLevel) :
    inst (.succ l) ls = .succ (l.inst ls) := by rfl
@[simp] theorem inst_max (l₁ l₂ : VLevel) (ls : List VLevel) :
    inst (.max l₁ l₂) ls = .max (l₁.inst ls) (l₂.inst ls) := by rfl
@[simp] theorem inst_imax (l₁ l₂ : VLevel) (ls : List VLevel) :
    inst (.imax l₁ l₂) ls = .imax (l₁.inst ls) (l₂.inst ls) := by rfl
@[simp] theorem inst_param (i : ℕ) (ls : List VLevel) :
    inst (.param i) ls = ls.getD i .zero := by rfl

theorem eval_inst (l : VLevel) (ls : List VLevel) (v : ℕ → ℕ) :
    (l.inst ls).eval v = l.eval (fun i ↦ (ls.getD i .zero).eval v) := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [inst_succ, eval_succ, ih]
  | max l₁ l₂ ih₁ ih₂ => simp only [inst_max, eval_max, ih₁, ih₂]
  | imax l₁ l₂ ih₁ ih₂ => simp only [inst_imax, eval_imax, ih₁, ih₂]
  | param i => rfl

theorem Equiv.inst_left {l₁ l₂ : VLevel} (h : Equiv l₁ l₂) (ls : List VLevel) :
    Equiv (l₁.inst ls) (l₂.inst ls) := by
  intro v
  rw [eval_inst, eval_inst]
  exact h _

theorem wf_inst {l : VLevel} {ls : List VLevel} {n' : ℕ}
    (hls : ∀ l' ∈ ls, l'.WF n') : (l.inst ls).WF n' := by
  induction l with
  | zero => exact trivial
  | succ _ ih => exact ih
  | max _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imax _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | param i =>
    simp only [inst_param, List.getD_eq_getElem?_getD]
    cases hget : ls[i]? with
    | none => exact trivial
    | some l' => exact hls l' (List.mem_of_getElem? hget)

theorem inst_inst (l : VLevel) (ls₁ ls₂ : List VLevel) :
    (l.inst ls₁).inst ls₂ = l.inst (ls₁.map (·.inst ls₂)) := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [inst_succ, ih]
  | max l₁ l₂ ih₁ ih₂ => simp only [inst_max, ih₁, ih₂]
  | imax l₁ l₂ ih₁ ih₂ => simp only [inst_imax, ih₁, ih₂]
  | param i =>
    simp only [inst_param, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ls₁[i]? <;> rfl

theorem equiv_getD_of_forall₂ {ls₁ ls₂ : List VLevel}
    (h : List.Forall₂ Equiv ls₁ ls₂) (i : ℕ) :
    Equiv (ls₁.getD i .zero) (ls₂.getD i .zero) := by
  induction h generalizing i with
  | nil => exact Equiv.refl .zero
  | cons hd _ ih =>
    cases i with
    | zero => exact hd
    | succ i => exact ih i

theorem Equiv.inst_right (l : VLevel) {ls₁ ls₂ : List VLevel}
    (h : List.Forall₂ Equiv ls₁ ls₂) :
    Equiv (l.inst ls₁) (l.inst ls₂) := by
  intro v
  rw [eval_inst, eval_inst]
  induction l with
  | zero => rfl
  | succ l ih => simp only [eval_succ, ih]
  | max l₁ l₂ ih₁ ih₂ => simp only [eval_max, ih₁, ih₂]
  | imax l₁ l₂ ih₁ ih₂ => simp only [eval_imax, ih₁, ih₂]
  | param i => exact equiv_getD_of_forall₂ h i v

theorem forall₂_equiv_map_inst {ls₁ ls₂ : List VLevel}
    (h : List.Forall₂ Equiv ls₁ ls₂) (ls : List VLevel) :
    List.Forall₂ Equiv (ls₁.map (·.inst ls)) (ls₂.map (·.inst ls)) := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.inst_left ls) ih

end VLevel

inductive VExpr where
  | bvar (deBruijnIndex : ℕ)
  | sort (u : VLevel)
  | const (declName : Lean.Name) (us : List VLevel)
  | app (fn arg : VExpr)
  | lam (binderType body : VExpr)
  | forallE (binderType body : VExpr)
  deriving DecidableEq, Repr

namespace VExpr

def liftN (n : ℕ) (e : VExpr) (k : ℕ := 0) : VExpr :=
  match e with
  | .bvar i => if i < k then .bvar i else .bvar (i + n)
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .app f a => .app (f.liftN n k) (a.liftN n k)
  | .lam A e => .lam (A.liftN n k) (e.liftN n (k + 1))
  | .forallE A B => .forallE (A.liftN n k) (B.liftN n (k + 1))

abbrev lift (e : VExpr) : VExpr :=
  e.liftN 1 0

@[simp] theorem liftN_bvar (n i k : ℕ) :
    liftN n (.bvar i) k = if i < k then .bvar i else .bvar (i + n) := by rfl
@[simp] theorem liftN_sort (n : ℕ) (u : VLevel) (k : ℕ) :
    liftN n (.sort u) k = .sort u := by rfl
@[simp] theorem liftN_const (n : ℕ) (c : Lean.Name) (ls : List VLevel) (k : ℕ) :
    liftN n (.const c ls) k = .const c ls := by rfl
@[simp] theorem liftN_app (n : ℕ) (f a : VExpr) (k : ℕ) :
    liftN n (.app f a) k = .app (f.liftN n k) (a.liftN n k) := by rfl
@[simp] theorem liftN_lam (n : ℕ) (A e : VExpr) (k : ℕ) :
    liftN n (.lam A e) k = .lam (A.liftN n k) (e.liftN n (k + 1)) := by rfl
@[simp] theorem liftN_forallE (n : ℕ) (A B : VExpr) (k : ℕ) :
    liftN n (.forallE A B) k = .forallE (A.liftN n k) (B.liftN n (k + 1)) := by rfl

def inst (e e₀ : VExpr) (k : ℕ := 0) : VExpr :=
  match e with
  | .bvar i => if i < k then .bvar i else if i = k then e₀.liftN k 0 else .bvar (i - 1)
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .app f a => .app (f.inst e₀ k) (a.inst e₀ k)
  | .lam A e => .lam (A.inst e₀ k) (e.inst e₀ (k + 1))
  | .forallE A B => .forallE (A.inst e₀ k) (B.inst e₀ (k + 1))

@[simp] theorem inst_bvar (i : ℕ) (e₀ : VExpr) (k : ℕ) :
    inst (.bvar i) e₀ k =
      if i < k then .bvar i else if i = k then e₀.liftN k 0 else .bvar (i - 1) := by rfl
@[simp] theorem inst_sort (u : VLevel) (e₀ : VExpr) (k : ℕ) :
    inst (.sort u) e₀ k = .sort u := by rfl
@[simp] theorem inst_const (c : Lean.Name) (ls : List VLevel) (e₀ : VExpr) (k : ℕ) :
    inst (.const c ls) e₀ k = .const c ls := by rfl
@[simp] theorem inst_app (f a e₀ : VExpr) (k : ℕ) :
    inst (.app f a) e₀ k = .app (f.inst e₀ k) (a.inst e₀ k) := by rfl
@[simp] theorem inst_lam (A e e₀ : VExpr) (k : ℕ) :
    inst (.lam A e) e₀ k = .lam (A.inst e₀ k) (e.inst e₀ (k + 1)) := by rfl
@[simp] theorem inst_forallE (A B e₀ : VExpr) (k : ℕ) :
    inst (.forallE A B) e₀ k = .forallE (A.inst e₀ k) (B.inst e₀ (k + 1)) := by rfl

def instL (e : VExpr) (ls : List VLevel) : VExpr :=
  match e with
  | .bvar i => .bvar i
  | .sort u => .sort (u.inst ls)
  | .const c us => .const c (us.map (·.inst ls))
  | .app f a => .app (f.instL ls) (a.instL ls)
  | .lam A e => .lam (A.instL ls) (e.instL ls)
  | .forallE A B => .forallE (A.instL ls) (B.instL ls)

@[simp] theorem instL_bvar (i : ℕ) (ls : List VLevel) :
    instL (.bvar i) ls = .bvar i := by rfl
@[simp] theorem instL_sort (u : VLevel) (ls : List VLevel) :
    instL (.sort u) ls = .sort (u.inst ls) := by rfl
@[simp] theorem instL_const (c : Lean.Name) (us ls : List VLevel) :
    instL (.const c us) ls = .const c (us.map (·.inst ls)) := by rfl
@[simp] theorem instL_app (f a : VExpr) (ls : List VLevel) :
    instL (.app f a) ls = .app (f.instL ls) (a.instL ls) := by rfl
@[simp] theorem instL_lam (A e : VExpr) (ls : List VLevel) :
    instL (.lam A e) ls = .lam (A.instL ls) (e.instL ls) := by rfl
@[simp] theorem instL_forallE (A B : VExpr) (ls : List VLevel) :
    instL (.forallE A B) ls = .forallE (A.instL ls) (B.instL ls) := by rfl

def ClosedN (e : VExpr) (k : ℕ) : Prop :=
  match e with
  | .bvar i => i < k
  | .sort _ => True
  | .const _ _ => True
  | .app f a => f.ClosedN k ∧ a.ClosedN k
  | .lam A e => A.ClosedN k ∧ e.ClosedN (k + 1)
  | .forallE A B => A.ClosedN k ∧ B.ClosedN (k + 1)

@[simp] theorem closedN_bvar (i k : ℕ) : ClosedN (.bvar i) k ↔ i < k := by rfl
@[simp, nolint vacuousDecl] theorem closedN_sort (u : VLevel) (k : ℕ) : ClosedN (.sort u) k := by trivial
@[simp, nolint vacuousDecl] theorem closedN_const (c : Lean.Name) (ls : List VLevel) (k : ℕ) :
    ClosedN (.const c ls) k := by trivial

theorem closedN_app_iff (f a : VExpr) (k : ℕ) :
    ClosedN (.app f a) k ↔ f.ClosedN k ∧ a.ClosedN k := by rfl

theorem closedN_lam_iff (A e : VExpr) (k : ℕ) :
    ClosedN (.lam A e) k ↔ A.ClosedN k ∧ e.ClosedN (k + 1) := by rfl

theorem closedN_forallE_iff (A B : VExpr) (k : ℕ) :
    ClosedN (.forallE A B) k ↔ A.ClosedN k ∧ B.ClosedN (k + 1) := by rfl

theorem ClosedN.app {f a : VExpr} {k : ℕ} (hf : f.ClosedN k) (ha : a.ClosedN k) :
    (VExpr.app f a).ClosedN k := ⟨hf, ha⟩

theorem ClosedN.lam {A e : VExpr} {k : ℕ} (hA : A.ClosedN k) (he : e.ClosedN (k + 1)) :
    (VExpr.lam A e).ClosedN k := ⟨hA, he⟩

theorem ClosedN.forallE {A B : VExpr} {k : ℕ} (hA : A.ClosedN k) (hB : B.ClosedN (k + 1)) :
    (VExpr.forallE A B).ClosedN k := ⟨hA, hB⟩

@[simp] theorem liftN_zero (e : VExpr) (k : ℕ) : e.liftN 0 k = e := by
  induction e generalizing k with
  | bvar i => simp only [liftN_bvar, Nat.add_zero, ite_self]
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [liftN_app, ihf, iha]
  | lam A e ihA ihe => simp only [liftN_lam, ihA, ihe]
  | forallE A B ihA ihB => simp only [liftN_forallE, ihA, ihB]

theorem liftN_liftN_of_le (e : VExpr) {k₁ k₂ n₁ n₂ : ℕ}
    (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₁ + n₁) :
    (e.liftN n₁ k₁).liftN n₂ k₂ = e.liftN (n₁ + n₂) k₁ := by
  induction e generalizing k₁ k₂ with
  | bvar i =>
    simp only [liftN_bvar]
    by_cases hi : i < k₁
    · have hi2 : i < k₂ := by omega
      simp only [hi, hi2, ↓reduceIte, liftN_bvar]
    · have hi2 : ¬ (i + n₁ < k₂) := by omega
      simp only [hi, hi2, ↓reduceIte, liftN_bvar]
      congr 1
      omega
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [liftN_app, ihf h₁ h₂, iha h₁ h₂]
  | lam A e ihA ihe =>
    simp only [liftN_lam, ihA h₁ h₂, ihe (Nat.add_le_add_right h₁ 1) (by omega)]
  | forallE A B ihA ihB =>
    simp only [liftN_forallE, ihA h₁ h₂, ihB (Nat.add_le_add_right h₁ 1) (by omega)]

theorem liftN_liftN_comm (e : VExpr) {k₁ k₂ n₁ n₂ : ℕ} (h : k₂ ≤ k₁) :
    (e.liftN n₁ k₁).liftN n₂ k₂ = (e.liftN n₂ k₂).liftN n₁ (k₁ + n₂) := by
  induction e generalizing k₁ k₂ with
  | bvar i =>
    simp only [liftN_bvar]
    by_cases h1 : i < k₁ <;> by_cases h2 : i < k₂ <;>
      simp only [h1, h2, ↓reduceIte, liftN_bvar]
    · have : i < k₁ + n₂ := by omega
      simp only [this, ↓reduceIte]
    · have : i + n₂ < k₁ + n₂ := by omega
      simp only [this, ↓reduceIte]
    · omega
    · have h3 : ¬ (i + n₁ < k₂) := by omega
      have h4 : ¬ (i + n₂ < k₁ + n₂) := by omega
      simp only [h3, h4, ↓reduceIte]
      congr 1
      omega
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [liftN_app, ihf h, iha h]
  | lam A e ihA ihe =>
    simp only [liftN_lam, ihA h]
    have hstep := ihe (Nat.add_le_add_right h 1)
    rw [show k₁ + 1 + n₂ = k₁ + n₂ + 1 by omega] at hstep
    rw [hstep]
  | forallE A B ihA ihB =>
    simp only [liftN_forallE, ihA h]
    have hstep := ihB (Nat.add_le_add_right h 1)
    rw [show k₁ + 1 + n₂ = k₁ + n₂ + 1 by omega] at hstep
    rw [hstep]

theorem liftN_inst_lo (e e₀ : VExpr) {n k₁ k₂ : ℕ} (h : k₂ ≤ k₁) :
    (e.inst e₀ k₁).liftN n k₂ = (e.liftN n k₂).inst e₀ (k₁ + n) := by
  induction e generalizing k₁ k₂ with
  | bvar i =>
    simp only [inst_bvar, liftN_bvar]
    by_cases h1 : i < k₂
    · have h2 : i < k₁ := by omega
      have h3 : i < k₁ + n := by omega
      simp only [h1, h2, h3, ↓reduceIte, liftN_bvar, inst_bvar]
    · by_cases h2 : i < k₁
      · have h3 : i + n < k₁ + n := by omega
        simp only [h1, h2, h3, ↓reduceIte, liftN_bvar, inst_bvar]
      · by_cases h3 : i = k₁
        · subst h3
          have h4 : ¬ (i + n < i + n) := by omega
          simp only [h1, h2, h4, ↓reduceIte, inst_bvar]
          exact liftN_liftN_of_le e₀ (Nat.zero_le k₂) (by omega)
        · have h4 : ¬ (i - 1 < k₂) := by omega
          have h5 : ¬ (i + n < k₁ + n) := by omega
          have h6 : ¬ (i + n = k₁ + n) := by omega
          simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, liftN_bvar, inst_bvar]
          congr 1
          omega
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [inst_app, liftN_app, ihf h, iha h]
  | lam A e ihA ihe =>
    simp only [inst_lam, liftN_lam, ihA h]
    have hstep := ihe (Nat.add_le_add_right h 1)
    rw [show k₁ + 1 + n = k₁ + n + 1 by omega] at hstep
    rw [hstep]
  | forallE A B ihA ihB =>
    simp only [inst_forallE, liftN_forallE, ihA h]
    have hstep := ihB (Nat.add_le_add_right h 1)
    rw [show k₁ + 1 + n = k₁ + n + 1 by omega] at hstep
    rw [hstep]

theorem liftN_inst_hi (e e₀ : VExpr) {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (e.inst e₀ k₁).liftN n k₂ = (e.liftN n (k₂ + 1)).inst (e₀.liftN n (k₂ - k₁)) k₁ := by
  induction e generalizing k₁ k₂ with
  | bvar i =>
    simp only [inst_bvar, liftN_bvar]
    by_cases h1 : i < k₁
    · have h2 : i < k₂ := by omega
      have h3 : i < k₂ + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, liftN_bvar, inst_bvar]
    · by_cases h2 : i = k₁
      · subst h2
        have h3 : i < k₂ + 1 := by omega
        simp only [h1, h3, ↓reduceIte, inst_bvar]
        have hcomm := liftN_liftN_comm e₀ (k₁ := k₂ - i) (k₂ := 0) (n₁ := n) (n₂ := i)
          (Nat.zero_le _)
        rw [show k₂ - i + i = k₂ by omega] at hcomm
        exact hcomm.symm
      · by_cases h3 : i < k₂ + 1
        · have h4 : i - 1 < k₂ := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, liftN_bvar, inst_bvar]
        · have h4 : ¬ (i - 1 < k₂) := by omega
          have h5 : ¬ (i + n < k₁) := by omega
          have h6 : ¬ (i + n = k₁) := by omega
          simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, liftN_bvar, inst_bvar]
          congr 1
          omega
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [inst_app, liftN_app, ihf h, iha h]
  | lam A e ihA ihe =>
    simp only [inst_lam, liftN_lam, ihA h]
    have hstep := ihe (Nat.add_le_add_right h 1)
    rw [show k₂ + 1 - (k₁ + 1) = k₂ - k₁ by omega] at hstep
    rw [hstep]
  | forallE A B ihA ihB =>
    simp only [inst_forallE, liftN_forallE, ihA h]
    have hstep := ihB (Nat.add_le_add_right h 1)
    rw [show k₂ + 1 - (k₁ + 1) = k₂ - k₁ by omega] at hstep
    rw [hstep]

theorem inst_liftN_of_le (e e₀ : VExpr) {n k₁ k₂ : ℕ}
    (h₁ : k₁ ≤ k₂) (h₂ : k₂ < k₁ + n) :
    (e.liftN n k₁).inst e₀ k₂ = e.liftN (n - 1) k₁ := by
  induction e generalizing k₁ k₂ with
  | bvar i =>
    simp only [liftN_bvar]
    by_cases hi : i < k₁
    · have : i < k₂ := by omega
      simp only [hi, this, ↓reduceIte, inst_bvar]
    · have hgt : ¬ (i + n < k₂) := by omega
      have hne : ¬ (i + n = k₂) := by omega
      simp only [hi, hgt, hne, ↓reduceIte, inst_bvar]
      congr 1
      omega
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [liftN_app, inst_app, ihf h₁ h₂, iha h₁ h₂]
  | lam A e ihA ihe =>
    simp only [liftN_lam, inst_lam, ihA h₁ h₂, ihe (Nat.add_le_add_right h₁ 1) (by omega)]
  | forallE A B ihA ihB =>
    simp only [liftN_forallE, inst_forallE, ihA h₁ h₂, ihB (Nat.add_le_add_right h₁ 1) (by omega)]

@[simp] theorem inst_liftN_one (e e₀ : VExpr) (k : ℕ) :
    (e.liftN 1 k).inst e₀ k = e := by
  rw [inst_liftN_of_le e e₀ (Nat.le_refl k) (by omega), liftN_zero]

theorem inst_inst_comm (e a b : VExpr) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (e.inst a k₁).inst b k₂ = (e.inst b (k₂ + 1)).inst (a.inst b (k₂ - k₁)) k₁ := by
  induction e generalizing k₁ k₂ with
  | bvar i =>
    simp only [inst_bvar]
    by_cases h1 : i < k₁
    · have h2 : i < k₂ := by omega
      have h3 : i < k₂ + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, inst_bvar]
    · by_cases h2 : i = k₁
      · subst h2
        have h3 : i < k₂ + 1 := by omega
        simp only [h1, h3, ↓reduceIte, inst_bvar]
        have hlo := liftN_inst_lo a b (n := i) (k₁ := k₂ - i) (k₂ := 0) (Nat.zero_le _)
        rw [show k₂ - i + i = k₂ by omega] at hlo
        exact hlo.symm
      · by_cases h3 : i < k₂ + 1
        · have h4 : i - 1 < k₂ := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, inst_bvar]
        · by_cases h4 : i = k₂ + 1
          · subst h4
            have h6 : k₂ + 1 - 1 = k₂ := by omega
            simp only [h1, h2, h3, h6, ↓reduceIte, inst_bvar, Nat.lt_irrefl]
            rw [inst_liftN_of_le b (a.inst b (k₂ - k₁)) (Nat.zero_le k₁) (by omega)]
            simp only [Nat.add_sub_cancel]
          · have h5 : ¬ (i - 1 < k₂) := by omega
            have h6 : ¬ (i - 1 = k₂) := by omega
            have h7 : ¬ (i - 1 < k₁) := by omega
            have h8 : ¬ (i - 1 = k₁) := by omega
            simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, inst_bvar]
  | sort u => rfl
  | const c ls => rfl
  | app f x ihf ihx => simp only [inst_app, ihf h, ihx h]
  | lam A e ihA ihe =>
    simp only [inst_lam, ihA h]
    have hstep := ihe (Nat.add_le_add_right h 1)
    rw [show k₂ + 1 - (k₁ + 1) = k₂ - k₁ by omega] at hstep
    rw [hstep]
  | forallE A B ihA ihB =>
    simp only [inst_forallE, ihA h]
    have hstep := ihB (Nat.add_le_add_right h 1)
    rw [show k₂ + 1 - (k₁ + 1) = k₂ - k₁ by omega] at hstep
    rw [hstep]

@[simp] theorem inst_bvar_zero_liftN (e : VExpr) (k : ℕ) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    simp only [liftN_bvar]
    by_cases h1 : i < k + 1
    · by_cases h2 : i < k
      · simp only [h1, h2, ↓reduceIte, inst_bvar]
      · have heq : i = k := by omega
        subst heq
        simp only [h1, h2, ↓reduceIte, inst_bvar, liftN_bvar, Nat.not_lt_zero, Nat.zero_add]
    · have h2 : ¬ (i + 1 < k) := by omega
      have h3 : ¬ (i + 1 = k) := by omega
      simp only [h1, h2, h3, ↓reduceIte, inst_bvar, Nat.add_sub_cancel]
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [liftN_app, inst_app, ihf, iha]
  | lam A e ihA ihe => simp only [liftN_lam, inst_lam, ihA, ihe]
  | forallE A B ihA ihB => simp only [liftN_forallE, inst_forallE, ihA, ihB]

theorem instL_liftN (e : VExpr) (n k : ℕ) (ls : List VLevel) :
    (e.liftN n k).instL ls = (e.instL ls).liftN n k := by
  induction e generalizing k with
  | bvar i =>
    simp only [liftN_bvar, instL_bvar]
    split <;> rfl
  | sort u => rfl
  | const c us => rfl
  | app f a ihf iha => simp only [liftN_app, instL_app, ihf, iha]
  | lam A e ihA ihe => simp only [liftN_lam, instL_lam, ihA, ihe]
  | forallE A B ihA ihB => simp only [liftN_forallE, instL_forallE, ihA, ihB]

theorem instL_inst (e e₀ : VExpr) (k : ℕ) (ls : List VLevel) :
    (e.inst e₀ k).instL ls = (e.instL ls).inst (e₀.instL ls) k := by
  induction e generalizing k with
  | bvar i =>
    simp only [inst_bvar, instL_bvar]
    split
    · rfl
    · split
      · exact instL_liftN e₀ k 0 ls
      · rfl
  | sort u => rfl
  | const c us => rfl
  | app f a ihf iha => simp only [inst_app, instL_app, ihf, iha]
  | lam A e ihA ihe => simp only [inst_lam, instL_lam, ihA, ihe]
  | forallE A B ihA ihB => simp only [inst_forallE, instL_forallE, ihA, ihB]

theorem instL_instL (e : VExpr) (ls₁ ls₂ : List VLevel) :
    (e.instL ls₁).instL ls₂ = e.instL (ls₁.map (·.inst ls₂)) := by
  induction e with
  | bvar i => rfl
  | sort u => simp only [instL_sort, VLevel.inst_inst]
  | const c us =>
    simp only [instL_const, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l _
    exact VLevel.inst_inst l ls₁ ls₂
  | app f a ihf iha => simp only [instL_app, ihf, iha]
  | lam A e ihA ihe => simp only [instL_lam, ihA, ihe]
  | forallE A B ihA ihB => simp only [instL_forallE, ihA, ihB]

theorem ClosedN.mono {e : VExpr} {k k' : ℕ} (h : e.ClosedN k) (hkk' : k ≤ k') :
    e.ClosedN k' := by
  induction e generalizing k k' with
  | bvar i => exact Nat.lt_of_lt_of_le h hkk'
  | sort u => exact trivial
  | const c ls => exact trivial
  | app f a ihf iha => exact ⟨ihf h.1 hkk', iha h.2 hkk'⟩
  | lam A e ihA ihe => exact ⟨ihA h.1 hkk', ihe h.2 (Nat.add_le_add_right hkk' 1)⟩
  | forallE A B ihA ihB => exact ⟨ihA h.1 hkk', ihB h.2 (Nat.add_le_add_right hkk' 1)⟩

theorem ClosedN.liftN_eq {e : VExpr} {k k' : ℕ} (h : e.ClosedN k) (n : ℕ) (hkk' : k ≤ k') :
    e.liftN n k' = e := by
  induction e generalizing k k' with
  | bvar i =>
    have hi : i < k' := Nat.lt_of_lt_of_le h hkk'
    simp only [liftN_bvar, hi, ↓reduceIte]
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [liftN_app, ihf h.1 hkk', iha h.2 hkk']
  | lam A e ihA ihe =>
    simp only [liftN_lam, ihA h.1 hkk', ihe h.2 (Nat.add_le_add_right hkk' 1)]
  | forallE A B ihA ihB =>
    simp only [liftN_forallE, ihA h.1 hkk', ihB h.2 (Nat.add_le_add_right hkk' 1)]

theorem ClosedN.inst_eq {e : VExpr} {k k' : ℕ} (h : e.ClosedN k) (e₀ : VExpr) (hkk' : k ≤ k') :
    e.inst e₀ k' = e := by
  induction e generalizing k k' with
  | bvar i =>
    have hi : i < k' := Nat.lt_of_lt_of_le h hkk'
    simp only [inst_bvar, hi, ↓reduceIte]
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha => simp only [inst_app, ihf h.1 hkk', iha h.2 hkk']
  | lam A e ihA ihe =>
    simp only [inst_lam, ihA h.1 hkk', ihe h.2 (Nat.add_le_add_right hkk' 1)]
  | forallE A B ihA ihB =>
    simp only [inst_forallE, ihA h.1 hkk', ihB h.2 (Nat.add_le_add_right hkk' 1)]

theorem ClosedN.liftN {e : VExpr} {k : ℕ} (h : e.ClosedN k) (n m : ℕ) :
    (e.liftN n m).ClosedN (k + n) := by
  induction e generalizing k m with
  | bvar i =>
    have hi : i < k := h
    simp only [liftN_bvar]
    split
    · simp only [closedN_bvar]; omega
    · simp only [closedN_bvar]; exact Nat.add_lt_add_right hi n
  | sort u => exact trivial
  | const c ls => exact trivial
  | app f a ihf iha => exact ⟨ihf h.1 m, iha h.2 m⟩
  | lam A e ihA ihe =>
    refine ⟨ihA h.1 m, ?_⟩
    rw [show k + n + 1 = k + 1 + n by omega]
    exact ihe h.2 (m + 1)
  | forallE A B ihA ihB =>
    refine ⟨ihA h.1 m, ?_⟩
    rw [show k + n + 1 = k + 1 + n by omega]
    exact ihB h.2 (m + 1)

theorem ClosedN.inst_of_sub {e e₀ : VExpr} {k m : ℕ}
    (he : e.ClosedN (k + 1)) (he₀ : e₀.ClosedN (k - m)) (hm : m ≤ k) :
    (e.inst e₀ m).ClosedN k := by
  induction e generalizing k m with
  | bvar i =>
    have hi : i < k + 1 := he
    simp only [inst_bvar]
    by_cases h1 : i < m
    · simp only [h1, ↓reduceIte, closedN_bvar]; omega
    · by_cases h2 : i = m
      · subst h2
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hlift := he₀.liftN i 0
        rw [show k - i + i = k by omega] at hlift
        exact hlift
      · simp only [h1, h2, ↓reduceIte, closedN_bvar]; omega
  | sort u => exact trivial
  | const c ls => exact trivial
  | app f a ihf iha => exact ⟨ihf he.1 he₀ hm, iha he.2 he₀ hm⟩
  | lam A e ihA ihe =>
    refine ⟨ihA he.1 he₀ hm, ihe he.2 ?_ (Nat.add_le_add_right hm 1)⟩
    rw [show k + 1 - (m + 1) = k - m by omega]
    exact he₀
  | forallE A B ihA ihB =>
    refine ⟨ihA he.1 he₀ hm, ihB he.2 ?_ (Nat.add_le_add_right hm 1)⟩
    rw [show k + 1 - (m + 1) = k - m by omega]
    exact he₀

theorem ClosedN.inst_zero {e e₀ : VExpr} {k : ℕ}
    (he : e.ClosedN (k + 1)) (he₀ : e₀.ClosedN k) :
    (e.inst e₀ 0).ClosedN k :=
  he.inst_of_sub (by simpa only [Nat.sub_zero] using he₀) (Nat.zero_le k)

@[simp] theorem closedN_instL (e : VExpr) (ls : List VLevel) (k : ℕ) :
    (e.instL ls).ClosedN k ↔ e.ClosedN k := by
  induction e generalizing k with
  | bvar i => rfl
  | sort u => rfl
  | const c us => rfl
  | app f a ihf iha => exact and_congr (ihf k) (iha k)
  | lam A e ihA ihe => exact and_congr (ihA k) (ihe (k + 1))
  | forallE A B ihA ihB => exact and_congr (ihA k) (ihB (k + 1))

end VExpr

inductive Lookup : List VExpr → ℕ → VExpr → Prop where
  | zero {A : VExpr} {Γ : List VExpr} : Lookup (A :: Γ) 0 A.lift
  | succ {B A : VExpr} {Γ : List VExpr} {n : ℕ} :
      Lookup Γ n A → Lookup (B :: Γ) (n + 1) A.lift

theorem Lookup.lt_length {Γ : List VExpr} {i : ℕ} {A : VExpr} (h : Lookup Γ i A) :
    i < Γ.length := by
  induction h with
  | zero => exact Nat.zero_lt_succ _
  | succ _ ih => exact Nat.succ_lt_succ ih

theorem Lookup.unique {Γ : List VExpr} {i : ℕ} {A B : VExpr}
    (h₁ : Lookup Γ i A) (h₂ : Lookup Γ i B) : A = B := by
  induction h₁ generalizing B with
  | zero =>
    cases h₂
    rfl
  | succ _ ih =>
    cases h₂ with
    | succ h₂' => exact congrArg VExpr.lift (ih h₂')

theorem Lookup.instL {Γ : List VExpr} {i : ℕ} {A : VExpr} (h : Lookup Γ i A) (ls : List VLevel) :
    Lookup (Γ.map (·.instL ls)) i (A.instL ls) := by
  induction h with
  | @zero A Γ =>
    simpa only [List.map_cons, VExpr.instL_liftN] using
      (Lookup.zero (A := A.instL ls) (Γ := Γ.map (·.instL ls)))
  | @succ B A Γ n _ ih =>
    simpa only [List.map_cons, VExpr.instL_liftN] using (Lookup.succ (B := B.instL ls) ih)

inductive CtxClosed : List VExpr → Prop where
  | nil : CtxClosed []
  | cons {A : VExpr} {Γ : List VExpr} :
      CtxClosed Γ → A.ClosedN Γ.length → CtxClosed (A :: Γ)

theorem Lookup.closedN {Γ : List VExpr} {i : ℕ} {A : VExpr}
    (hΓ : CtxClosed Γ) (h : Lookup Γ i A) : A.ClosedN Γ.length := by
  induction h with
  | zero =>
    cases hΓ with
    | cons _ hA => exact hA.liftN 1 0
  | succ _ ih =>
    cases hΓ with
    | cons hΓ' _ => exact (ih hΓ').liftN 1 0

inductive WeakN : ℕ → ℕ → List VExpr → List VExpr → Prop where
  | id {Γ : List VExpr} : WeakN 0 0 Γ Γ
  | step {n : ℕ} {A : VExpr} {Γ₁ Γ₂ : List VExpr} :
      WeakN n 0 Γ₁ Γ₂ → WeakN (n + 1) 0 Γ₁ (A :: Γ₂)
  | succ {n k : ℕ} {A : VExpr} {Γ₁ Γ₂ : List VExpr} :
      WeakN n k Γ₁ Γ₂ → WeakN n (k + 1) (A :: Γ₁) (A.liftN n k :: Γ₂)

theorem WeakN.append_left (Δ Γ : List VExpr) : WeakN Δ.length 0 Γ (Δ ++ Γ) := by
  induction Δ with
  | nil => exact .id
  | cons A Δ ih => exact .step ih

theorem WeakN.lookup {n k i : ℕ} {Γ₁ Γ₂ : List VExpr} {A : VExpr}
    (hW : WeakN n k Γ₁ Γ₂) (hL : Lookup Γ₁ i A) :
    Lookup Γ₂ (if i < k then i else i + n) (A.liftN n k) := by
  induction hW generalizing i A with
  | id =>
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero, VExpr.liftN_zero]
    exact hL
  | @step n B Γ₁ Γ₂ _ ih =>
    simp only [Nat.not_lt_zero, ↓reduceIte]
    have hprev := ih hL
    simp only [Nat.not_lt_zero, ↓reduceIte] at hprev
    have hstep := Lookup.succ (B := B) hprev
    have hlift := VExpr.liftN_liftN_of_le A (k₁ := 0) (k₂ := 0) (n₁ := n) (n₂ := 1)
      (Nat.zero_le 0) (by omega)
    rw [VExpr.lift, hlift] at hstep
    exact hstep
  | @succ n k B Γ₁ Γ₂ _ ih =>
    cases hL with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte]
      have hcomm := VExpr.liftN_liftN_comm B (k₁ := k) (k₂ := 0) (n₁ := n) (n₂ := 1)
        (Nat.zero_le k)
      rw [← hcomm]
      exact Lookup.zero
    | @succ _ C _ j hL' =>
      have hprev := ih hL'
      have hstep := Lookup.succ (B := B.liftN n k) hprev
      have hcomm := VExpr.liftN_liftN_comm C (k₁ := k) (k₂ := 0) (n₁ := n) (n₂ := 1)
        (Nat.zero_le k)
      rw [← hcomm]
      by_cases hj : j < k
      · have hj' : j + 1 < k + 1 := Nat.succ_lt_succ hj
        simp only [hj, ↓reduceIte] at hstep
        simp only [hj', ↓reduceIte]
        exact hstep
      · have hj' : ¬ (j + 1 < k + 1) := by omega
        simp only [hj, ↓reduceIte] at hstep
        simp only [hj', ↓reduceIte]
        rw [show j + 1 + n = j + n + 1 by omega]
        exact hstep

inductive InstN (e₀ A : VExpr) (Γ₀ : List VExpr) : ℕ → List VExpr → List VExpr → Prop where
  | zero : InstN e₀ A Γ₀ 0 (A :: Γ₀) Γ₀
  | succ {k : ℕ} {B : VExpr} {Γ₁ Γ₂ : List VExpr} :
      InstN e₀ A Γ₀ k Γ₁ Γ₂ → InstN e₀ A Γ₀ (k + 1) (B :: Γ₁) (B.inst e₀ k :: Γ₂)

theorem InstN.weakN {e₀ A : VExpr} {Γ₀ Γ₁ Γ₂ : List VExpr} {k : ℕ}
    (hI : InstN e₀ A Γ₀ k Γ₁ Γ₂) : WeakN k 0 Γ₀ Γ₂ := by
  induction hI with
  | zero => exact .id
  | succ _ ih => exact .step ih

theorem InstN.lookup {e₀ A : VExpr} {Γ₀ Γ₁ Γ₂ : List VExpr} {k i : ℕ} {B : VExpr}
    (hI : InstN e₀ A Γ₀ k Γ₁ Γ₂) (hL : Lookup Γ₁ i B) :
    (i < k ∧ Lookup Γ₂ i (B.inst e₀ k)) ∨
    (i = k ∧ B.inst e₀ k = A.liftN k 0) ∨
    (k < i ∧ Lookup Γ₂ (i - 1) (B.inst e₀ k)) := by
  induction hI generalizing i B with
  | zero =>
    cases hL with
    | zero =>
      right; left
      refine ⟨rfl, ?_⟩
      simp only [VExpr.inst_liftN_one, VExpr.liftN_zero]
    | @succ _ C _ j hL' =>
      right; right
      refine ⟨Nat.zero_lt_succ j, ?_⟩
      simpa only [Nat.add_sub_cancel, VExpr.inst_liftN_one] using hL'
  | @succ k C Γ₁ Γ₂ _ ih =>
    cases hL with
    | zero =>
      left
      refine ⟨Nat.zero_lt_succ k, ?_⟩
      have hlo := VExpr.liftN_inst_lo C e₀ (n := 1) (k₁ := k) (k₂ := 0) (Nat.zero_le k)
      rw [← hlo]
      exact Lookup.zero
    | @succ _ D _ j hL' =>
      rcases ih hL' with ⟨hlt, hL2⟩ | ⟨heq, hty⟩ | ⟨hgt, hL2⟩
      · left
        refine ⟨Nat.succ_lt_succ hlt, ?_⟩
        have hlo := VExpr.liftN_inst_lo D e₀ (n := 1) (k₁ := k) (k₂ := 0) (Nat.zero_le k)
        rw [← hlo]
        exact Lookup.succ hL2
      · right; left
        refine ⟨congrArg (· + 1) heq, ?_⟩
        have hlo := VExpr.liftN_inst_lo D e₀ (n := 1) (k₁ := k) (k₂ := 0) (Nat.zero_le k)
        have hlift := VExpr.liftN_liftN_of_le A (k₁ := 0) (k₂ := 0) (n₁ := k) (n₂ := 1)
          (Nat.zero_le 0) (by omega)
        rw [← hlo, hty]
        exact hlift
      · right; right
        refine ⟨Nat.succ_lt_succ hgt, ?_⟩
        have hlo := VExpr.liftN_inst_lo D e₀ (n := 1) (k₁ := k) (k₂ := 0) (Nat.zero_le k)
        rw [← hlo]
        have hj : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hj]
        exact Lookup.succ hL2

inductive VLocalDecl where
  | vlam (type : VExpr)
  | vlet (type value : VExpr)
  deriving DecidableEq, Repr

abbrev VLCtx (FVarId : Type*) := List (Option FVarId × VLocalDecl)

namespace VLCtx

def toCtx {FVarId : Type*} : VLCtx FVarId → List VExpr
  | [] => []
  | (_, .vlam α) :: Δ => α :: toCtx Δ
  | (_, .vlet _ _) :: Δ => toCtx Δ

@[simp] theorem toCtx_nil {FVarId : Type*} : toCtx ([] : VLCtx FVarId) = [] := by rfl
@[simp] theorem toCtx_cons_vlam {FVarId : Type*} (id : Option FVarId) (α : VExpr)
    (Δ : VLCtx FVarId) : toCtx ((id, .vlam α) :: Δ) = α :: toCtx Δ := by rfl
@[simp] theorem toCtx_cons_vlet {FVarId : Type*} (id : Option FVarId) (α v : VExpr)
    (Δ : VLCtx FVarId) : toCtx ((id, .vlet α v) :: Δ) = toCtx Δ := by rfl

end VLCtx

end PhysProof.ThirdParty.DeepMind.Lean4Lean
