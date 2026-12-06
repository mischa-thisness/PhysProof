/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers-2022 at commit f1da17ed750fed9c44eb42691a62e7c37c955608
(arxiv/2205.03428/Papers/arxiv_2205_03428/AnomalySystem.lean).
Modifications: rewrote `PaperLib.*`/`Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`.
-/

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v1), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PhysProof.ThirdParty.DeepMind.PaperLib.Algebra.Lie.DynkinIndex
public import PhysProof.ThirdParty.DeepMind.PaperLib.Algebra.Lie.Unitary

import Mathlib.Algebra.Lie.Solvable
import TauCeti.Algebra.Lie.TraceForm

/-! Gauge Anomaly Cancellation System for `G × U(1) × G_SM` Chiral Theories — Formalizes Section 2 of Podo and Revello (`arXiv:2205.03428v1`), deriving the integer. -/

public section

namespace Papers.arxiv_2205_03428

open Matrix LieAlgebra.Unitary
open scoped Matrix BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev UnitaryRep (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (V : Type*) [Fintype V] [DecidableEq V] : Type _ :=
  𝔤 →ₗ⁅ℝ⁆ LieAlgebra.Unitary.u V

private lemma conj_mem_u {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A ∈ u V) : A.map star ∈ u V := by
  rw [mem_u_iff_entry] at hA ⊢
  intro i j
  simp only [Matrix.map_apply, star_star]
  have h := congrArg star (hA i j)
  simpa using h

private lemma map_star_mul {V : Type*} [Fintype V] (A B : Matrix V V ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_star_sub {V : Type*} (A B : Matrix V V ℂ) :
    (A - B).map star = A.map star - B.map star := by
  ext i j
  simp

private lemma map_star_add {V : Type*} (A B : Matrix V V ℂ) :
    (A + B).map star = A.map star + B.map star := by
  ext i j
  simp

private lemma map_star_real_smul {V : Type*} (r : ℝ) (A : Matrix V V ℂ) :
    (r • A).map star = r • (A.map star) := by
  ext i j
  simp [Complex.real_smul]

private lemma trace_map_star {V : Type*} [Fintype V] (A : Matrix V V ℂ) :
    Matrix.trace (A.map star) = star (Matrix.trace A) := by
  simpa using (AddMonoidHom.map_trace (starRingEnd ℂ) A).symm

private lemma fromBlocks_diag_mem_u {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {A₁ : Matrix V₁ V₁ ℂ} {A₂ : Matrix V₂ V₂ ℂ}
    (h₁ : A₁ ∈ u V₁) (h₂ : A₂ ∈ u V₂) :
    Matrix.fromBlocks A₁ 0 0 A₂ ∈ u (V₁ ⊕ V₂) := by
  rw [mem_u] at h₁ h₂ ⊢
  simp [Matrix.fromBlocks_conjTranspose, h₁, h₂, Matrix.fromBlocks_neg]

private lemma trace_fromBlocks_diag {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A₁ : Matrix V₁ V₁ ℂ) (A₂ : Matrix V₂ V₂ ℂ) :
    Matrix.trace (Matrix.fromBlocks A₁ 0 0 A₂) = Matrix.trace A₁ + Matrix.trace A₂ := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  rfl

private lemma replicateMatrix_mem_u {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) {A : Matrix V V ℂ} (hA : A ∈ u V) :
    (Matrix.of fun a b : Fin n × V ↦ if a.1 = b.1 then A a.2 b.2 else 0) ∈ u (Fin n × V) := by
  rw [mem_u_iff_entry] at hA ⊢
  intro a b
  simp only [Matrix.of_apply]
  split_ifs with h1 h2 h2
  · exact hA a.2 b.2
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

private lemma replicateMatrix_mul {V : Type*} [Fintype V]
    (n : ℕ) (A B : Matrix V V ℂ) :
    (Matrix.of fun a b : Fin n × V ↦ if a.1 = b.1 then A a.2 b.2 else 0) *
      (Matrix.of fun a b : Fin n × V ↦ if a.1 = b.1 then B a.2 b.2 else 0) =
      Matrix.of fun a b : Fin n × V ↦ if a.1 = b.1 then (A * B) a.2 b.2 else 0 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  split_ifs with hab
  · rw [hab, Finset.sum_eq_single b.1]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro hb; exact absurd (Finset.mem_univ b.1) hb
  · refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) hab
    · simp
    · simp
    · simp

section UnitaryRepBasic

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

def repDim (_ρ : UnitaryRep 𝔤 V) : ℕ := Fintype.card V

theorem repDim_eq (ρ : UnitaryRep 𝔤 V) : repDim ρ = Fintype.card V := by
  rw [repDim]

def conjRep (ρ : UnitaryRep 𝔤 V) : UnitaryRep 𝔤 V where
  toFun x := ⟨(ρ x : Matrix V V ℂ).map star, conj_mem_u (ρ x).2⟩
  map_add' x y := Subtype.ext <| by
    simpa [AddMemClass.coe_add] using map_star_add (ρ x : Matrix V V ℂ) (ρ y : Matrix V V ℂ)
  map_smul' r x := Subtype.ext <| by
    simpa [SetLike.val_smul] using map_star_real_smul r (ρ x : Matrix V V ℂ)
  map_lie' {x y} := Subtype.ext <| by
    rw [ρ.map_lie]
    change ((ρ x : Matrix V V ℂ) * (ρ y : Matrix V V ℂ) -
      (ρ y : Matrix V V ℂ) * (ρ x : Matrix V V ℂ)).map star =
      (ρ x : Matrix V V ℂ).map star * (ρ y : Matrix V V ℂ).map star -
      (ρ y : Matrix V V ℂ).map star * (ρ x : Matrix V V ℂ).map star
    rw [map_star_sub, map_star_mul, map_star_mul]

@[simp, grind =]
theorem coe_conjRep_apply (ρ : UnitaryRep 𝔤 V) (x : 𝔤) :
    (conjRep ρ x : Matrix V V ℂ) = (ρ x : Matrix V V ℂ).map star := by
  rw [conjRep]
  rfl

@[simp]
theorem repDim_conjRep (ρ : UnitaryRep 𝔤 V) : repDim (conjRep ρ) = repDim ρ := by
  rw [repDim, repDim]

def directSumRep (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) :
    UnitaryRep 𝔤 (V₁ ⊕ V₂) where
  toFun x := ⟨Matrix.fromBlocks (ρ₁ x : Matrix V₁ V₁ ℂ) 0 0 (ρ₂ x : Matrix V₂ V₂ ℂ),
    fromBlocks_diag_mem_u (ρ₁ x).2 (ρ₂ x).2⟩
  map_add' x y := Subtype.ext <| by
    simp [AddMemClass.coe_add, Matrix.fromBlocks_add]
  map_smul' r x := Subtype.ext <| by
    simp [SetLike.val_smul, Matrix.fromBlocks_smul]
  map_lie' {x y} := Subtype.ext <| by
    rw [ρ₁.map_lie, ρ₂.map_lie]
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext (_ | _) (_ | _) <;> simp

@[simp, grind =]
theorem coe_directSumRep_apply (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (x : 𝔤) :
    (directSumRep ρ₁ ρ₂ x : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℂ) =
      Matrix.fromBlocks (ρ₁ x : Matrix V₁ V₁ ℂ) 0 0 (ρ₂ x : Matrix V₂ V₂ ℂ) := by
  rw [directSumRep]
  rfl

@[simp]
theorem repDim_directSumRep (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) :
    repDim (directSumRep ρ₁ ρ₂) = repDim ρ₁ + repDim ρ₂ := by
  rw [repDim_eq, repDim_eq, repDim_eq, Fintype.card_sum]

def replicateRep (n : ℕ) (ρ : UnitaryRep 𝔤 V) : UnitaryRep 𝔤 (Fin n × V) where
  toFun x := ⟨Matrix.of fun a b ↦ if a.1 = b.1 then (ρ x : Matrix V V ℂ) a.2 b.2 else 0,
    replicateMatrix_mem_u n (ρ x).2⟩
  map_add' x y := Subtype.ext <| by
    ext a b
    simp only [AddMemClass.coe_add, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_smul' r x := Subtype.ext <| by
    ext a b
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul]
    split_ifs <;> simp
  map_lie' {x y} := Subtype.ext <| by
    rw [ρ.map_lie]
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      replicateMatrix_mul]
    ext a b
    simp only [Matrix.sub_apply, Matrix.of_apply]
    split_ifs <;> simp

@[simp, grind =]
theorem coe_replicateRep_apply (n : ℕ) (ρ : UnitaryRep 𝔤 V) (x : 𝔤) :
    (replicateRep n ρ x : Matrix (Fin n × V) (Fin n × V) ℂ) =
      Matrix.of fun a b ↦ if a.1 = b.1 then (ρ x : Matrix V V ℂ) a.2 b.2 else 0 := by
  rw [replicateRep]
  rfl

@[simp]
theorem repDim_replicateRep (n : ℕ) (ρ : UnitaryRep 𝔤 V) :
    repDim (replicateRep n ρ) = n * repDim ρ := by
  rw [repDim_eq, repDim_eq, Fintype.card_prod, Fintype.card_fin]

end UnitaryRepBasic

section FinRepFamily

@[expose]
def finRepCarrier.{u} {n : ℕ} (V : Fin n → Type u) : Fin n → Type u := V

@[simp]
theorem finRepCarrier_apply.{u} {n : ℕ} (V : Fin n → Type u) (i : Fin n) :
    finRepCarrier V i = V i := rfl

@[expose]
def finRepFamily.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {n : ℕ} {V : Fin n → Type u} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (ρ : ∀ i, UnitaryRep 𝔤 (V i)) : ∀ i : Fin n, UnitaryRep 𝔤 (V i) := ρ

@[simp]
theorem finRepFamily_apply.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {n : ℕ} {V : Fin n → Type u} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (ρ : ∀ i, UnitaryRep 𝔤 (V i)) (i : Fin n) :
    finRepFamily ρ i = ρ i := rfl

@[expose]
def repPairCarrier.{u} (V₁ V₂ : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => V₁
  | ⟨1, _⟩ => V₂

instance instFintypeRepPairCarrier.{u} (V₁ V₂ : Type u) [Fintype V₁] [Fintype V₂] :
    ∀ i : Fin 2, Fintype (repPairCarrier V₁ V₂ i)
  | ⟨0, _⟩ => ‹Fintype V₁›
  | ⟨1, _⟩ => ‹Fintype V₂›

instance instDecidableEqRepPairCarrier.{u} (V₁ V₂ : Type u)
    [DecidableEq V₁] [DecidableEq V₂] :
    ∀ i : Fin 2, DecidableEq (repPairCarrier V₁ V₂ i)
  | ⟨0, _⟩ => ‹DecidableEq V₁›
  | ⟨1, _⟩ => ‹DecidableEq V₂›

@[simp]
theorem repPairCarrier_zero.{u} (V₁ V₂ : Type u) : repPairCarrier V₁ V₂ 0 = V₁ := rfl

@[simp]
theorem repPairCarrier_one.{u} (V₁ V₂ : Type u) : repPairCarrier V₁ V₂ 1 = V₂ := rfl

@[expose]
def repPair.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) :
    ∀ i : Fin 2, UnitaryRep 𝔤 (repPairCarrier V₁ V₂ i) :=
  finRepFamily fun i ↦ match i with
    | ⟨0, _⟩ => ρ₁
    | ⟨1, _⟩ => ρ₂

@[simp]
theorem repPair_zero.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) :
    repPair ρ₁ ρ₂ 0 = ρ₁ := rfl

@[simp]
theorem repPair_one.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) :
    repPair ρ₁ ρ₂ 1 = ρ₂ := rfl

@[expose]
def repTripleCarrier.{u} (V₁ V₂ V₃ : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => V₁
  | ⟨1, _⟩ => V₂
  | ⟨2, _⟩ => V₃

instance instFintypeRepTripleCarrier.{u} (V₁ V₂ V₃ : Type u)
    [Fintype V₁] [Fintype V₂] [Fintype V₃] :
    ∀ i : Fin 3, Fintype (repTripleCarrier V₁ V₂ V₃ i)
  | ⟨0, _⟩ => ‹Fintype V₁›
  | ⟨1, _⟩ => ‹Fintype V₂›
  | ⟨2, _⟩ => ‹Fintype V₃›

instance instDecidableEqRepTripleCarrier.{u} (V₁ V₂ V₃ : Type u)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] :
    ∀ i : Fin 3, DecidableEq (repTripleCarrier V₁ V₂ V₃ i)
  | ⟨0, _⟩ => ‹DecidableEq V₁›
  | ⟨1, _⟩ => ‹DecidableEq V₂›
  | ⟨2, _⟩ => ‹DecidableEq V₃›

@[simp]
theorem repTripleCarrier_zero.{u} (V₁ V₂ V₃ : Type u) :
    repTripleCarrier V₁ V₂ V₃ 0 = V₁ := rfl

@[simp]
theorem repTripleCarrier_one.{u} (V₁ V₂ V₃ : Type u) :
    repTripleCarrier V₁ V₂ V₃ 1 = V₂ := rfl

@[simp]
theorem repTripleCarrier_two.{u} (V₁ V₂ V₃ : Type u) :
    repTripleCarrier V₁ V₂ V₃ 2 = V₃ := rfl

@[expose]
def repTriple.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃) :
    ∀ i : Fin 3, UnitaryRep 𝔤 (repTripleCarrier V₁ V₂ V₃ i) :=
  finRepFamily fun i ↦ match i with
    | ⟨0, _⟩ => ρ₁
    | ⟨1, _⟩ => ρ₂
    | ⟨2, _⟩ => ρ₃

@[simp]
theorem repTriple_zero.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃) :
    repTriple ρ₁ ρ₂ ρ₃ 0 = ρ₁ := rfl

@[simp]
theorem repTriple_one.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃) :
    repTriple ρ₁ ρ₂ ρ₃ 1 = ρ₂ := rfl

@[simp]
theorem repTriple_two.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃) :
    repTriple ρ₁ ρ₂ ρ₃ 2 = ρ₃ := rfl

@[expose]
def repQuadCarrier.{u} (V₁ V₂ V₃ V₄ : Type u) : Fin 4 → Type u
  | ⟨0, _⟩ => V₁
  | ⟨1, _⟩ => V₂
  | ⟨2, _⟩ => V₃
  | ⟨3, _⟩ => V₄

instance instFintypeRepQuadCarrier.{u} (V₁ V₂ V₃ V₄ : Type u)
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype V₄] :
    ∀ i : Fin 4, Fintype (repQuadCarrier V₁ V₂ V₃ V₄ i)
  | ⟨0, _⟩ => ‹Fintype V₁›
  | ⟨1, _⟩ => ‹Fintype V₂›
  | ⟨2, _⟩ => ‹Fintype V₃›
  | ⟨3, _⟩ => ‹Fintype V₄›

instance instDecidableEqRepQuadCarrier.{u} (V₁ V₂ V₃ V₄ : Type u)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄] :
    ∀ i : Fin 4, DecidableEq (repQuadCarrier V₁ V₂ V₃ V₄ i)
  | ⟨0, _⟩ => ‹DecidableEq V₁›
  | ⟨1, _⟩ => ‹DecidableEq V₂›
  | ⟨2, _⟩ => ‹DecidableEq V₃›
  | ⟨3, _⟩ => ‹DecidableEq V₄›

@[simp]
theorem repQuadCarrier_zero.{u} (V₁ V₂ V₃ V₄ : Type u) :
    repQuadCarrier V₁ V₂ V₃ V₄ 0 = V₁ := rfl

@[simp]
theorem repQuadCarrier_one.{u} (V₁ V₂ V₃ V₄ : Type u) :
    repQuadCarrier V₁ V₂ V₃ V₄ 1 = V₂ := rfl

@[simp]
theorem repQuadCarrier_two.{u} (V₁ V₂ V₃ V₄ : Type u) :
    repQuadCarrier V₁ V₂ V₃ V₄ 2 = V₃ := rfl

@[simp]
theorem repQuadCarrier_three.{u} (V₁ V₂ V₃ V₄ : Type u) :
    repQuadCarrier V₁ V₂ V₃ V₄ 3 = V₄ := rfl

@[expose]
def repQuad.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ V₄ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃] [Fintype V₄] [DecidableEq V₄]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃)
    (ρ₄ : UnitaryRep 𝔤 V₄) :
    ∀ i : Fin 4, UnitaryRep 𝔤 (repQuadCarrier V₁ V₂ V₃ V₄ i) :=
  finRepFamily fun i ↦ match i with
    | ⟨0, _⟩ => ρ₁
    | ⟨1, _⟩ => ρ₂
    | ⟨2, _⟩ => ρ₃
    | ⟨3, _⟩ => ρ₄

@[simp]
theorem repQuad_zero.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ V₄ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃] [Fintype V₄] [DecidableEq V₄]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃)
    (ρ₄ : UnitaryRep 𝔤 V₄) :
    repQuad ρ₁ ρ₂ ρ₃ ρ₄ 0 = ρ₁ := rfl

@[simp]
theorem repQuad_one.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ V₄ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃] [Fintype V₄] [DecidableEq V₄]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃)
    (ρ₄ : UnitaryRep 𝔤 V₄) :
    repQuad ρ₁ ρ₂ ρ₃ ρ₄ 1 = ρ₂ := rfl

@[simp]
theorem repQuad_two.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ V₄ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃] [Fintype V₄] [DecidableEq V₄]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃)
    (ρ₄ : UnitaryRep 𝔤 V₄) :
    repQuad ρ₁ ρ₂ ρ₃ ρ₄ 2 = ρ₃ := rfl

@[simp]
theorem repQuad_three.{u, v} {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {V₁ V₂ V₃ V₄ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃] [Fintype V₄] [DecidableEq V₄]
    (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (ρ₃ : UnitaryRep 𝔤 V₃)
    (ρ₄ : UnitaryRep 𝔤 V₄) :
    repQuad ρ₁ ρ₂ ρ₃ ρ₄ 3 = ρ₄ := rfl

end FinRepFamily

section TraceAndDynkin

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

noncomputable def quadTrace (ρ : UnitaryRep 𝔤 V) : LinearMap.BilinForm ℝ 𝔤 :=
  (traceBilinForm V).compl₁₂
    ((u V).incl.comp ρ).toLinearMap ((u V).incl.comp ρ).toLinearMap

theorem quadTrace_def (ρ : UnitaryRep 𝔤 V) (x y : 𝔤) :
    quadTrace ρ x y =
      (Matrix.trace ((ρ x : Matrix V V ℂ)ᴴ * (ρ y : Matrix V V ℂ))).re := by
  simp [quadTrace, traceBilinForm_apply]

theorem quadTrace_apply (ρ : UnitaryRep 𝔤 V) (x y : 𝔤) :
    quadTrace ρ x y =
      -(Matrix.trace ((ρ x : Matrix V V ℂ) * (ρ y : Matrix V V ℂ))).re := by
  rw [quadTrace_def, conjTranspose_eq_neg_of_mem_u (ρ x).2, Matrix.neg_mul,
    Matrix.trace_neg, Complex.neg_re]

theorem quadTrace_comm (ρ : UnitaryRep 𝔤 V) (x y : 𝔤) :
    quadTrace ρ x y = quadTrace ρ y x := by
  rw [quadTrace_def, quadTrace_def, ← traceBilinForm_apply, ← traceBilinForm_apply,
    traceBilinForm_comm]

theorem quadTrace_lieInvariant (ρ : UnitaryRep 𝔤 V) :
    (quadTrace ρ).lieInvariant 𝔤 := fun x y z ↦ by
  rw [quadTrace_def, quadTrace_def, ← traceBilinForm_apply, ← traceBilinForm_apply]
  simpa only [LieHom.map_lie, LieSubalgebra.coe_bracket] using
    traceBilinForm_lie_left_of_mem_u (ρ x).2 (ρ y : Matrix V V ℂ) (ρ z : Matrix V V ℂ)

@[simp]
theorem quadTrace_conjRep (ρ : UnitaryRep 𝔤 V) (x y : 𝔤) :
    quadTrace (conjRep ρ) x y = quadTrace ρ x y := by
  rw [quadTrace_apply, quadTrace_apply, coe_conjRep_apply, coe_conjRep_apply,
    ← map_star_mul, trace_map_star]
  simp [Complex.conj_re]

@[simp]
theorem quadTrace_directSumRep (ρ₁ : UnitaryRep 𝔤 V₁) (ρ₂ : UnitaryRep 𝔤 V₂) (x y : 𝔤) :
    quadTrace (directSumRep ρ₁ ρ₂) x y = quadTrace ρ₁ x y + quadTrace ρ₂ x y := by
  simp only [quadTrace_apply, coe_directSumRep_apply, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_fromBlocks_diag,
    Complex.add_re, neg_add]

def HasDynkinIndex (ρ : UnitaryRep 𝔤 V) (κ : LinearMap.BilinForm ℝ 𝔤) (T : ℤ) : Prop :=
  ((u V).incl.comp ρ).HasFormRatio κ (traceBilinForm V) (T : ℝ)

theorem hasDynkinIndex_iff (ρ : UnitaryRep 𝔤 V) (κ : LinearMap.BilinForm ℝ 𝔤) (T : ℤ) :
    HasDynkinIndex ρ κ T ↔ ∀ x y : 𝔤, quadTrace ρ x y = (T : ℝ) * κ x y := by
  rw [HasDynkinIndex, LieHom.hasFormRatio_def]
  refine forall₂_congr fun x y ↦ ?_
  rw [quadTrace_def, traceBilinForm_apply]
  rfl

theorem HasDynkinIndex.conj {ρ : UnitaryRep 𝔤 V} {κ : LinearMap.BilinForm ℝ 𝔤} {T : ℤ}
    (h : HasDynkinIndex ρ κ T) : HasDynkinIndex (conjRep ρ) κ T := by
  rw [hasDynkinIndex_iff] at h ⊢
  intro x y
  rw [quadTrace_conjRep, h x y]

theorem HasDynkinIndex.directSum {ρ₁ : UnitaryRep 𝔤 V₁} {ρ₂ : UnitaryRep 𝔤 V₂}
    {κ : LinearMap.BilinForm ℝ 𝔤} {T₁ T₂ : ℤ}
    (h₁ : HasDynkinIndex ρ₁ κ T₁) (h₂ : HasDynkinIndex ρ₂ κ T₂) :
    HasDynkinIndex (directSumRep ρ₁ ρ₂) κ (T₁ + T₂) := by
  rw [hasDynkinIndex_iff] at h₁ h₂ ⊢
  intro x y
  rw [quadTrace_directSumRep, h₁ x y, h₂ x y]
  push_cast
  ring

@[simp]
theorem quadTrace_replicateRep (n : ℕ) (ρ : UnitaryRep 𝔤 V) (x y : 𝔤) :
    quadTrace (replicateRep n ρ) x y = (n : ℝ) * quadTrace ρ x y := by
  rw [quadTrace_apply, quadTrace_apply, coe_replicateRep_apply, coe_replicateRep_apply,
    replicateMatrix_mul, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.of_apply, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change -((n : ℂ) * Matrix.trace ((ρ x : Matrix V V ℂ) * (ρ y : Matrix V V ℂ))).re =
    (n : ℝ) * -(Matrix.trace ((ρ x : Matrix V V ℂ) * (ρ y : Matrix V V ℂ))).re
  have hcast : ((n : ℂ) * Matrix.trace ((ρ x : Matrix V V ℂ) * (ρ y : Matrix V V ℂ))).re =
      (n : ℝ) * (Matrix.trace ((ρ x : Matrix V V ℂ) * (ρ y : Matrix V V ℂ))).re := by
    have hn : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    rw [hn, Complex.re_ofReal_mul]
  rw [hcast, mul_neg]

theorem HasDynkinIndex.replicate {ρ : UnitaryRep 𝔤 V} {κ : LinearMap.BilinForm ℝ 𝔤} {T : ℤ}
    (n : ℕ) (h : HasDynkinIndex ρ κ T) :
    HasDynkinIndex (replicateRep n ρ) κ ((n : ℤ) * T) := by
  rw [hasDynkinIndex_iff] at h ⊢
  intro x y
  rw [quadTrace_replicateRep, h x y]
  push_cast
  ring

noncomputable def cubicTrace (ρ : UnitaryRep 𝔤 V) (x y z : 𝔤) : ℝ :=
  (Matrix.trace ((ρ x : Matrix V V ℂ) *
    ((ρ y : Matrix V V ℂ) * (ρ z : Matrix V V ℂ) +
      (ρ z : Matrix V V ℂ) * (ρ y : Matrix V V ℂ)))).im

theorem cubicTrace_def (ρ : UnitaryRep 𝔤 V) (x y z : 𝔤) :
    cubicTrace ρ x y z = (Matrix.trace ((ρ x : Matrix V V ℂ) *
      ((ρ y : Matrix V V ℂ) * (ρ z : Matrix V V ℂ) +
        (ρ z : Matrix V V ℂ) * (ρ y : Matrix V V ℂ)))).im := by
  rw [cubicTrace]

@[simp]
theorem cubicTrace_conjRep (ρ : UnitaryRep 𝔤 V) (x y z : 𝔤) :
    cubicTrace (conjRep ρ) x y z = -cubicTrace ρ x y z := by
  rw [cubicTrace_def, cubicTrace_def, coe_conjRep_apply, coe_conjRep_apply, coe_conjRep_apply,
    ← map_star_mul, ← map_star_mul, ← map_star_add, ← map_star_mul, trace_map_star]
  simp [Complex.conj_im]

theorem cubicTrace_add_conjRep (ρ : UnitaryRep 𝔤 V) (x y z : 𝔤) :
    cubicTrace ρ x y z + cubicTrace (conjRep ρ) x y z = 0 := by
  rw [cubicTrace_conjRep, add_neg_cancel]

end TraceAndDynkin

section SemisimpleTraceless

variable {N V : Type*} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]

theorem trace_rep_eq_zero_of_isSemisimple {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) [LieAlgebra.IsSemisimple ℝ g] (ρ : UnitaryRep g V) (x : g) :
    Matrix.trace (ρ x : Matrix V V ℂ) = 0 := by
  have htop : LieAlgebra.derivedSeries ℝ g 1 = ⊤ :=
    derivedSeries_one_eq_top_of_isSemisimple_of_le_u hg
  have hx : x ∈ (LieAlgebra.derivedSeries ℝ g 1 : Submodule ℝ g) := by
    rw [htop]
    trivial
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, b, rfl⟩
    rw [ρ.map_lie]
    change Matrix.trace ((ρ a : Matrix V V ℂ) * (ρ b : Matrix V V ℂ) -
      (ρ b : Matrix V V ℂ) * (ρ a : Matrix V V ℂ)) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · simp
  · intro u v _ _ hu hv
    rw [map_add, AddMemClass.coe_add, Matrix.trace_add, hu, hv, add_zero]
  · intro r u _ hu
    rw [map_smul, SetLike.val_smul]
    exact (Matrix.trace_smul r (ρ u : Matrix V V ℂ)).trans (by rw [hu, smul_zero])

theorem mixed_u1Sq_anomaly_eq_zero {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) [LieAlgebra.IsSemisimple ℝ g] (ρ : UnitaryRep g V) (q : ℤ) (x : g) :
    (q : ℂ) ^ 2 * Matrix.trace (ρ x : Matrix V V ℂ) = 0 := by
  rw [trace_rep_eq_zero_of_isSemisimple hg ρ x, mul_zero]

theorem mixed_nonAbelian_anomaly_eq_zero
    {g₁ : LieSubalgebra ℝ (Matrix N N ℂ)} (hg₁ : g₁ ≤ u N) [LieAlgebra.IsSemisimple ℝ g₁]
    (ρ₁ : UnitaryRep g₁ V) (tr₂ : ℂ) (x : g₁) :
    Matrix.trace (ρ₁ x : Matrix V V ℂ) * tr₂ = 0 := by
  rw [trace_rep_eq_zero_of_isSemisimple hg₁ ρ₁ x, zero_mul]

end SemisimpleTraceless

section AnomalySystem

@[ext]
structure ChiralMultiplet (ν : ℕ) where
  dimG : ℤ
  dynkinG : ℤ
  dimSM : Fin ν → ℤ
  dynkinSM : Fin ν → ℤ
  chargePsi : Fin ν → ℤ
  chargeChi : Fin ν → ℤ

def IsGaugeAnomalyFree {ν : ℕ} (M : ChiralMultiplet ν) : Prop :=
  M.dimG * (∑ i : Fin ν, (M.chargePsi i + M.chargeChi i) * M.dynkinSM i) = 0 ∧
  M.dynkinG * (∑ i : Fin ν, (M.chargePsi i + M.chargeChi i) * M.dimSM i) = 0 ∧
  M.dimG * (∑ i : Fin ν, (M.chargePsi i + M.chargeChi i) * M.dimSM i) = 0 ∧
  M.dimG * (∑ i : Fin ν, (M.chargePsi i ^ 3 + M.chargeChi i ^ 3) * M.dimSM i) = 0

def IsAnomalyCancelled {ν : ℕ} (d T p q : Fin ν → ℤ) : Prop :=
  (∑ i : Fin ν, (p i + q i) * T i = 0) ∧
  (∑ i : Fin ν, (p i + q i) * d i = 0) ∧
  (∑ i : Fin ν, (p i ^ 3 + q i ^ 3) * d i = 0)

theorem isAnomalyCancelled_def {ν : ℕ} (d T p q : Fin ν → ℤ) :
    IsAnomalyCancelled d T p q ↔
      (∑ i : Fin ν, (p i + q i) * T i = 0) ∧
      (∑ i : Fin ν, (p i + q i) * d i = 0) ∧
      (∑ i : Fin ν, (p i ^ 3 + q i ^ 3) * d i = 0) :=
  Iff.rfl

@[simp]
theorem isGaugeAnomalyFree_def {ν : ℕ} (M : ChiralMultiplet ν) :
    IsGaugeAnomalyFree M ↔
      M.dimG * (∑ i : Fin ν, (M.chargePsi i + M.chargeChi i) * M.dynkinSM i) = 0 ∧
      M.dynkinG * (∑ i : Fin ν, (M.chargePsi i + M.chargeChi i) * M.dimSM i) = 0 ∧
      M.dimG * (∑ i : Fin ν, (M.chargePsi i + M.chargeChi i) * M.dimSM i) = 0 ∧
      M.dimG * (∑ i : Fin ν, (M.chargePsi i ^ 3 + M.chargeChi i ^ 3) * M.dimSM i) = 0 :=
  Iff.rfl

theorem isGaugeAnomalyFree_iff_isAnomalyCancelled {ν : ℕ} (M : ChiralMultiplet ν)
    (hdG : M.dimG ≠ 0) (hTG : M.dynkinG ≠ 0) :
    IsGaugeAnomalyFree M ↔
      IsAnomalyCancelled M.dimSM M.dynkinSM M.chargePsi M.chargeChi := by
  simp only [IsGaugeAnomalyFree, IsAnomalyCancelled, mul_eq_zero, hdG, hTG, false_or]
  tauto

def chiralMultipletOfReps {ν : ℕ} {𝔤 𝔤SM : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieRing 𝔤SM] [LieAlgebra ℝ 𝔤SM]
    {VG : Type*} [Fintype VG] [DecidableEq VG] (ρG : UnitaryRep 𝔤 VG) (TG : ℤ)
    {VSM : Fin ν → Type*} [∀ i, Fintype (VSM i)] [∀ i, DecidableEq (VSM i)]
    (ρSM : ∀ i : Fin ν, UnitaryRep 𝔤SM (VSM i)) (T p q : Fin ν → ℤ) : ChiralMultiplet ν where
  dimG := repDim ρG
  dynkinG := TG
  dimSM := fun i ↦ repDim (ρSM i)
  dynkinSM := T
  chargePsi := p
  chargeChi := q

@[simp, grind =]
theorem chiralMultipletOfReps_dimG {ν : ℕ} {𝔤 𝔤SM : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieRing 𝔤SM] [LieAlgebra ℝ 𝔤SM]
    {VG : Type*} [Fintype VG] [DecidableEq VG] (ρG : UnitaryRep 𝔤 VG) (TG : ℤ)
    {VSM : Fin ν → Type*} [∀ i, Fintype (VSM i)] [∀ i, DecidableEq (VSM i)]
    (ρSM : ∀ i : Fin ν, UnitaryRep 𝔤SM (VSM i)) (T p q : Fin ν → ℤ) :
    (chiralMultipletOfReps ρG TG ρSM T p q).dimG = repDim ρG := by
  rw [chiralMultipletOfReps]

@[simp, grind =]
theorem chiralMultipletOfReps_dynkinG {ν : ℕ} {𝔤 𝔤SM : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieRing 𝔤SM] [LieAlgebra ℝ 𝔤SM]
    {VG : Type*} [Fintype VG] [DecidableEq VG] (ρG : UnitaryRep 𝔤 VG) (TG : ℤ)
    {VSM : Fin ν → Type*} [∀ i, Fintype (VSM i)] [∀ i, DecidableEq (VSM i)]
    (ρSM : ∀ i : Fin ν, UnitaryRep 𝔤SM (VSM i)) (T p q : Fin ν → ℤ) :
    (chiralMultipletOfReps ρG TG ρSM T p q).dynkinG = TG := by
  rw [chiralMultipletOfReps]

@[simp, grind =]
theorem chiralMultipletOfReps_dimSM {ν : ℕ} {𝔤 𝔤SM : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieRing 𝔤SM] [LieAlgebra ℝ 𝔤SM]
    {VG : Type*} [Fintype VG] [DecidableEq VG] (ρG : UnitaryRep 𝔤 VG) (TG : ℤ)
    {VSM : Fin ν → Type*} [∀ i, Fintype (VSM i)] [∀ i, DecidableEq (VSM i)]
    (ρSM : ∀ i : Fin ν, UnitaryRep 𝔤SM (VSM i)) (T p q : Fin ν → ℤ) :
    (chiralMultipletOfReps ρG TG ρSM T p q).dimSM = fun i ↦ (repDim (ρSM i) : ℤ) := by
  rw [chiralMultipletOfReps]

@[simp, grind =]
theorem chiralMultipletOfReps_dynkinSM {ν : ℕ} {𝔤 𝔤SM : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieRing 𝔤SM] [LieAlgebra ℝ 𝔤SM]
    {VG : Type*} [Fintype VG] [DecidableEq VG] (ρG : UnitaryRep 𝔤 VG) (TG : ℤ)
    {VSM : Fin ν → Type*} [∀ i, Fintype (VSM i)] [∀ i, DecidableEq (VSM i)]
    (ρSM : ∀ i : Fin ν, UnitaryRep 𝔤SM (VSM i)) (T p q : Fin ν → ℤ) :
    (chiralMultipletOfReps ρG TG ρSM T p q).dynkinSM = T := by
  rw [chiralMultipletOfReps]

@[simp, grind =]
theorem chiralMultipletOfReps_chargePsi {ν : ℕ} {𝔤 𝔤SM : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieRing 𝔤SM] [LieAlgebra ℝ 𝔤SM]
    {VG : Type*} [Fintype VG] [DecidableEq VG] (ρG : UnitaryRep 𝔤 VG) (TG : ℤ)
    {VSM : Fin ν → Type*} [∀ i, Fintype (VSM i)] [∀ i, DecidableEq (VSM i)]
    (ρSM : ∀ i : Fin ν, UnitaryRep 𝔤SM (VSM i)) (T p q : Fin ν → ℤ) :
    (chiralMultipletOfReps ρG TG ρSM T p q).chargePsi = p := by
  rw [chiralMultipletOfReps]

@[simp, grind =]
theorem chiralMultipletOfReps_chargeChi {ν : ℕ} {𝔤 𝔤SM : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieRing 𝔤SM] [LieAlgebra ℝ 𝔤SM]
    {VG : Type*} [Fintype VG] [DecidableEq VG] (ρG : UnitaryRep 𝔤 VG) (TG : ℤ)
    {VSM : Fin ν → Type*} [∀ i, Fintype (VSM i)] [∀ i, DecidableEq (VSM i)]
    (ρSM : ∀ i : Fin ν, UnitaryRep 𝔤SM (VSM i)) (T p q : Fin ν → ℤ) :
    (chiralMultipletOfReps ρG TG ρSM T p q).chargeChi = q := by
  rw [chiralMultipletOfReps]

theorem isGaugeAnomalyFree_and_mixedTraces_of_reps {ν : ℕ} {𝔤 𝔤SM : Type*}
    [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [LieRing 𝔤SM] [LieAlgebra ℝ 𝔤SM]
    {VG : Type*} [Fintype VG] [DecidableEq VG] (ρG : UnitaryRep 𝔤 VG)
    {κG : LinearMap.BilinForm ℝ 𝔤} {TG : ℤ} (hTG : HasDynkinIndex ρG κG TG)
    {VSM : Fin ν → Type*} [∀ i, Fintype (VSM i)] [∀ i, DecidableEq (VSM i)]
    (ρSM : ∀ i : Fin ν, UnitaryRep 𝔤SM (VSM i))
    {κSM : LinearMap.BilinForm ℝ 𝔤SM} {T : Fin ν → ℤ}
    (hT : ∀ i, HasDynkinIndex (ρSM i) κSM (T i))
    {p q : Fin ν → ℤ}
    (hcan : IsAnomalyCancelled (fun i ↦ repDim (ρSM i)) T p q) :
    IsGaugeAnomalyFree (chiralMultipletOfReps ρG TG ρSM T p q) ∧
    (∀ x y : 𝔤SM, (repDim ρG : ℝ) *
        ∑ i : Fin ν, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
    (∀ x y : 𝔤, quadTrace ρG x y *
        ∑ i : Fin ν, ((p i + q i : ℤ) : ℝ) * (repDim (ρSM i) : ℝ) = 0) := by
  rw [hasDynkinIndex_iff] at hTG
  have hT' : ∀ i x y, quadTrace (ρSM i) x y = (T i : ℝ) * κSM x y :=
    fun i ↦ (hasDynkinIndex_iff (ρSM i) κSM (T i)).mp (hT i)
  rcases hcan with ⟨h1, h2, h3⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [chiralMultipletOfReps_dimG, chiralMultipletOfReps_chargePsi,
      chiralMultipletOfReps_chargeChi, chiralMultipletOfReps_dynkinSM]
    exact mul_eq_zero_of_right _ h1
  · simp only [chiralMultipletOfReps_dynkinG, chiralMultipletOfReps_chargePsi,
      chiralMultipletOfReps_chargeChi, chiralMultipletOfReps_dimSM]
    exact mul_eq_zero_of_right _ h2
  · simp only [chiralMultipletOfReps_dimG, chiralMultipletOfReps_chargePsi,
      chiralMultipletOfReps_chargeChi, chiralMultipletOfReps_dimSM]
    exact mul_eq_zero_of_right _ h2
  · simp only [chiralMultipletOfReps_dimG, chiralMultipletOfReps_chargePsi,
      chiralMultipletOfReps_chargeChi, chiralMultipletOfReps_dimSM]
    exact mul_eq_zero_of_right _ h3
  · have hsum : (∑ i : Fin ν, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y) =
        ((∑ i : Fin ν, (p i + q i) * T i : ℤ) : ℝ) * κSM x y := by
      simp_rw [hT']
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, h1, Int.cast_zero, zero_mul, mul_zero]
  · rw [hTG x y]
    have hsum : (∑ i : Fin ν, ((p i + q i : ℤ) : ℝ) * (repDim (ρSM i) : ℝ)) =
        ((∑ i : Fin ν, (p i + q i) * (repDim (ρSM i) : ℤ) : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hsum, h2, Int.cast_zero, mul_zero]

theorem isAnomalyCancelled_of_vectorlike {ν : ℕ} (d T p q : Fin ν → ℤ)
    (hvl : ∀ i, p i + q i = 0) : IsAnomalyCancelled d T p q := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_eq_zero fun i _ ↦ by rw [hvl i, zero_mul]
  · exact Finset.sum_eq_zero fun i _ ↦ by rw [hvl i, zero_mul]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hq : q i = -p i := eq_neg_of_add_eq_zero_right (hvl i)
    rw [hq]
    ring

theorem isAnomalyCancelled_smul {ν : ℕ} {d T p q : Fin ν → ℤ}
    (h : IsAnomalyCancelled d T p q) (n : ℤ) :
    IsAnomalyCancelled d T (fun i ↦ n * p i) (fun i ↦ n * q i) := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · have heq : (∑ i : Fin ν, (n * p i + n * q i) * T i) =
        n * ∑ i : Fin ν, (p i + q i) * T i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, h1, mul_zero]
  · have heq : (∑ i : Fin ν, (n * p i + n * q i) * d i) =
        n * ∑ i : Fin ν, (p i + q i) * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, h2, mul_zero]
  · have heq : (∑ i : Fin ν, ((n * p i) ^ 3 + (n * q i) ^ 3) * d i) =
        n ^ 3 * ∑ i : Fin ν, (p i ^ 3 + q i ^ 3) * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, h3, mul_zero]

theorem isAnomalyCancelled_of_rat_div {ν : ℕ} {d T p q : Fin ν → ℤ} {c : ℚ} (hc : c ≠ 0)
    (h1 : ∑ i : Fin ν, ((p i : ℚ) / c + (q i : ℚ) / c) * (T i : ℚ) = 0)
    (h2 : ∑ i : Fin ν, ((p i : ℚ) / c + (q i : ℚ) / c) * (d i : ℚ) = 0)
    (h3 : ∑ i : Fin ν, (((p i : ℚ) / c) ^ 3 + ((q i : ℚ) / c) ^ 3) * (d i : ℚ) = 0) :
    IsAnomalyCancelled d T p q := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  refine ⟨?_, ?_, ?_⟩
  · apply Int.cast_injective (α := ℚ)
    have hmul := congrArg (· * c) h1
    simp only [zero_mul, Finset.sum_mul] at hmul
    push_cast
    convert hmul using 2 with i _
    rw [← mul_one (((p i : ℚ) + (q i : ℚ)) * (T i : ℚ)), ← div_self hc]
    ring
  · apply Int.cast_injective (α := ℚ)
    have hmul := congrArg (· * c) h2
    simp only [zero_mul, Finset.sum_mul] at hmul
    push_cast
    convert hmul using 2 with i _
    rw [← mul_one (((p i : ℚ) + (q i : ℚ)) * (d i : ℚ)), ← div_self hc]
    ring
  · apply Int.cast_injective (α := ℚ)
    have hmul := congrArg (· * c ^ 3) h3
    simp only [zero_mul, Finset.sum_mul] at hmul
    push_cast
    convert hmul using 2 with i _
    rw [← mul_one (((p i : ℚ) ^ 3 + (q i : ℚ) ^ 3) * (d i : ℚ)), ← div_self hc3,
      div_pow, div_pow]
    ring

end AnomalySystem

section BasicSU

noncomputable def suFundTraceForm (N : ℕ) : LinearMap.BilinForm ℝ (su (Fin N)) :=
  traceFormOfLeU (su_le_u (Fin N))

@[simp, grind =]
theorem suFundTraceForm_apply (N : ℕ) (X Y : su (Fin N)) :
    suFundTraceForm N X Y =
      -(Matrix.trace ((X : Matrix (Fin N) (Fin N) ℂ) * (Y : Matrix (Fin N) (Fin N) ℂ))).re := by
  rw [suFundTraceForm, traceFormOfLeU_apply, conjTranspose_eq_neg_of_mem_su X.2,
    Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]

noncomputable def suTrivialRep (N : ℕ) : UnitaryRep (su (Fin N)) Unit :=
  (0 : su (Fin N) →ₗ⁅ℝ⁆ LieAlgebra.Unitary.u Unit)

@[simp]
theorem repDim_suTrivialRep (N : ℕ) : repDim (suTrivialRep N) = 1 := by
  rw [repDim_eq, Fintype.card_unit]

theorem hasDynkinIndex_suTrivialRep (N : ℕ) :
    HasDynkinIndex (suTrivialRep N) (suFundTraceForm N) 0 := by
  rw [hasDynkinIndex_iff]
  intro x y
  simp [suTrivialRep, quadTrace_apply]

noncomputable def suFundRep (N : ℕ) : UnitaryRep (su (Fin N)) (Fin N) :=
  LieSubalgebra.inclusion (su_le_u (Fin N))

@[simp]
theorem repDim_suFundRep (N : ℕ) : repDim (suFundRep N) = N := by
  rw [repDim_eq, Fintype.card_fin]

theorem hasDynkinIndex_suFundRep (N : ℕ) :
    HasDynkinIndex (suFundRep N) (suFundTraceForm N) 1 := by
  rw [hasDynkinIndex_iff]
  intro x y
  simp [suFundRep, quadTrace_apply]

noncomputable def suAntiFundRep (N : ℕ) : UnitaryRep (su (Fin N)) (Fin N) :=
  conjRep (suFundRep N)

@[simp]
theorem repDim_suAntiFundRep (N : ℕ) : repDim (suAntiFundRep N) = N := by
  rw [repDim_eq, Fintype.card_fin]

theorem hasDynkinIndex_suAntiFundRep (N : ℕ) :
    HasDynkinIndex (suAntiFundRep N) (suFundTraceForm N) 1 :=
  (hasDynkinIndex_suFundRep N).conj

end BasicSU

section NonVacuityWitness

theorem isGaugeAnomalyFree_chiral_witness :
    let ρG := suFundRep 3
    let r₁ := directSumRep (suFundRep 3) (suTrivialRep 3)
    let r₂ := replicateRep 2 (directSumRep (suAntiFundRep 3) (suTrivialRep 3))
    let ρSM := repPair r₁ r₂
    let T : Fin 2 → ℤ := ![1, 2]
    let p : Fin 2 → ℤ := ![11, -9]
    let q : Fin 2 → ℤ := ![5, 1]
    let M := chiralMultipletOfReps ρG 1 ρSM T p q
    M.dimG ≠ 0 ∧ M.dynkinG ≠ 0 ∧ M.dimSM = ![4, 8] ∧ (∀ i : Fin 2, p i + q i ≠ 0) ∧
      IsGaugeAnomalyFree M ∧
      (∀ x y : su (Fin 3), (repDim ρG : ℝ) *
        ∑ i : Fin 2, ((p i + q i : ℤ) : ℝ) * quadTrace (ρSM i) x y = 0) ∧
      (∀ x y : su (Fin 3), quadTrace ρG x y *
        ∑ i : Fin 2, ((p i + q i : ℤ) : ℝ) * (repDim (ρSM i) : ℝ) = 0) := by
  intro ρG r₁ r₂ ρSM T p q M
  have hdG : M.dimG ≠ 0 := by
    simp only [M, chiralMultipletOfReps_dimG, ρG, repDim_suFundRep]
    norm_num
  have hTG : M.dynkinG ≠ 0 := by
    simp only [M, chiralMultipletOfReps_dynkinG]
    norm_num
  have hdim_r₁ : (repDim r₁ : ℤ) = 4 := by
    simp only [r₁, repDim_directSumRep, repDim_suFundRep, repDim_suTrivialRep]
    norm_num
  have hdim_r₂ : (repDim r₂ : ℤ) = 8 := by
    simp only [r₂, repDim_replicateRep, repDim_directSumRep, repDim_suAntiFundRep,
      repDim_suTrivialRep]
    norm_num
  have hdim_eq : (fun i : Fin 2 ↦ (repDim (ρSM i) : ℤ)) = ![4, 8] := by
    ext i
    match i with
    | ⟨0, _⟩ => exact hdim_r₁
    | ⟨1, _⟩ => exact hdim_r₂
  have hdimSM : M.dimSM = ![4, 8] := by
    ext i
    simp only [M, chiralMultipletOfReps_dimSM]
    exact congrFun hdim_eq i
  have hT_r₁ : HasDynkinIndex r₁ (suFundTraceForm 3) 1 := by
    have h := (hasDynkinIndex_suFundRep 3).directSum (hasDynkinIndex_suTrivialRep 3)
    simpa only [add_zero] using h
  have hT_r₂ : HasDynkinIndex r₂ (suFundTraceForm 3) 2 := by
    have h := ((hasDynkinIndex_suAntiFundRep 3).directSum
      (hasDynkinIndex_suTrivialRep 3)).replicate 2
    simpa only [add_zero, Nat.cast_ofNat, mul_one] using h
  have hT_vec : ∀ i : Fin 2, HasDynkinIndex (ρSM i) (suFundTraceForm 3) (T i)
    | ⟨0, _⟩ => hT_r₁
    | ⟨1, _⟩ => hT_r₂
  have hcan : IsAnomalyCancelled (fun i : Fin 2 ↦ (repDim (ρSM i) : ℤ)) T p q := by
    rw [hdim_eq, isAnomalyCancelled_def]
    simp [Fin.sum_univ_two, T, p, q]
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps ρG
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  have hchiral : ∀ i : Fin 2, p i + q i ≠ 0 := by
    intro i
    fin_cases i <;> decide
  exact ⟨hdG, hTG, hdimSM, hchiral, hphys.1, hphys.2.1, hphys.2.2⟩

end NonVacuityWitness

end Papers.arxiv_2205_03428
