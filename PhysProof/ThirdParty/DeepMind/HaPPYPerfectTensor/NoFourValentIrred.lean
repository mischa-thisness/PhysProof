/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers-2022 at commit f1da17ed750fed9c44eb42691a62e7c37c955608
(arxiv/2210.02483/Papers/arxiv_2210_02483/NoFourValentIrred.lean).
Modifications: rewrote `PaperLib.*` and `Papers.*` imports/namespaces to `PhysProof.ThirdParty.DeepMind.*`.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v1), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.Limitations

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Irreducible Decomposition Proof of No Four-Valent Invariant Perfect Qubit Tensors — This module formalizes Theorem 3.5 (`Chapters/Limitations_on_spin.tex`, ). -/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor

section FourValBinorTensors

private def fin4TupleEquiv : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≃ (Fin 4 → Fin 2) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun τ := ((τ 0, τ 1), (τ 2, τ 3))
  left_inv p := by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  right_inv τ := by ext i; fin_cases i <;> rfl

private lemma sum_fin4_fin2 (f : (Fin 4 → Fin 2) → ℂ) :
    (∑ τ : Fin 4 → Fin 2, f τ) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f ![a, b, c, d] := by
  rw [← Equiv.sum_comp fin4TupleEquiv f]
  simp only [Fintype.sum_prod_type, fin4TupleEquiv, Equiv.coe_fn_mk]

private lemma prod_fin4 (f : Fin 4 → ℂ) :
    (∏ i : Fin 4, f i) = f 0 * f 1 * f 2 * f 3 := by
  rw [Fin.prod_univ_four]

private lemma vec4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

def fourValSym : EuclideanSpace ℂ (Fin 4 → Fin 2) :=
  WithLp.toLp 2 fun τ ↦
    (2 : ℂ)⁻¹ * (leviCivita (τ 0) (τ 2) * leviCivita (τ 3) (τ 1) +
      leviCivita (τ 0) (τ 3) * leviCivita (τ 2) (τ 1))

theorem fourValSym_def :
    fourValSym = WithLp.toLp 2 fun τ ↦
      (2 : ℂ)⁻¹ * (leviCivita (τ 0) (τ 2) * leviCivita (τ 3) (τ 1) +
        leviCivita (τ 0) (τ 3) * leviCivita (τ 2) (τ 1)) := by rfl

@[simp, grind =]
theorem fourValSym_apply (τ : Fin 4 → Fin 2) :
    fourValSym.ofLp τ =
      (2 : ℂ)⁻¹ * (leviCivita (τ 0) (τ 2) * leviCivita (τ 3) (τ 1) +
        leviCivita (τ 0) (τ 3) * leviCivita (τ 2) (τ 1)) := by rfl

def fourValAntisym : EuclideanSpace ℂ (Fin 4 → Fin 2) :=
  WithLp.toLp 2 fun τ ↦
    (2 : ℂ)⁻¹ * (leviCivita (τ 0) (τ 2) * leviCivita (τ 3) (τ 1) -
      leviCivita (τ 0) (τ 3) * leviCivita (τ 2) (τ 1))

theorem fourValAntisym_def :
    fourValAntisym = WithLp.toLp 2 fun τ ↦
      (2 : ℂ)⁻¹ * (leviCivita (τ 0) (τ 2) * leviCivita (τ 3) (τ 1) -
        leviCivita (τ 0) (τ 3) * leviCivita (τ 2) (τ 1)) := by rfl

@[simp, grind =]
theorem fourValAntisym_apply (τ : Fin 4 → Fin 2) :
    fourValAntisym.ofLp τ =
      (2 : ℂ)⁻¹ * (leviCivita (τ 0) (τ 2) * leviCivita (τ 3) (τ 1) -
        leviCivita (τ 0) (τ 3) * leviCivita (τ 2) (τ 1)) := by rfl

private lemma su2_mul_leviCivita_mul_transpose (g : SU2) (a b : Fin 2) :
    (∑ x : Fin 2, ∑ y : Fin 2,
      (g : Matrix (Fin 2) (Fin 2) ℂ) a x * (g : Matrix (Fin 2) (Fin 2) ℂ) b y *
        leviCivita x y) = leviCivita a b := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := g.2.2
  rw [Matrix.det_fin_two] at hdet
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  · ring
  · linear_combination hdet
  · linear_combination -hdet
  · ring

private def binorBase : EuclideanSpace ℂ (Fin 4 → Fin 2) :=
  WithLp.toLp 2 fun τ ↦ leviCivita (τ 0) (τ 2) * leviCivita (τ 3) (τ 1)

private lemma isInvariantTensor_binorBase :
    IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) binorBase := by
  rw [isInvariantTensor_iff]
  intro g
  ext σ
  rw [tensorAction_apply, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply, siteMatrix_stdSpinHalf,
    binorBase]
  rw [sum_fin4_fin2]
  have hfact :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        (∏ i : Fin 4, (g : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (![a, b, c, d] i)) *
          (leviCivita (![a, b, c, d] 0) (![a, b, c, d] 2) *
            leviCivita (![a, b, c, d] 3) (![a, b, c, d] 1))) =
      (∑ a : Fin 2, ∑ c : Fin 2,
        (g : Matrix (Fin 2) (Fin 2) ℂ) (σ 0) a * (g : Matrix (Fin 2) (Fin 2) ℂ) (σ 2) c *
          leviCivita a c) *
      (∑ d : Fin 2, ∑ b : Fin 2,
        (g : Matrix (Fin 2) (Fin 2) ℂ) (σ 3) d * (g : Matrix (Fin 2) (Fin 2) ℂ) (σ 1) b *
          leviCivita d b) := by
    simp only [prod_fin4, vec4_zero, vec4_one, vec4_two, vec4_three, Fin.sum_univ_two]
    ring
  change (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
      (∏ i : Fin 4, (g : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (![a, b, c, d] i)) *
        (leviCivita (![a, b, c, d] 0) (![a, b, c, d] 2) *
          leviCivita (![a, b, c, d] 3) (![a, b, c, d] 1))) =
    leviCivita (σ 0) (σ 2) * leviCivita (σ 3) (σ 1)
  rw [hfact, su2_mul_leviCivita_mul_transpose g (σ 0) (σ 2),
    su2_mul_leviCivita_mul_transpose g (σ 3) (σ 1)]

theorem isInvariantTensor_fourValSym :
    IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) fourValSym := by
  have heq : fourValSym =
      (2 : ℂ)⁻¹ • (binorBase + permuteTensor (d := 1) (Equiv.swap 2 3) binorBase) := by
    ext τ
    have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
    have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
    have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
    have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
    simp [fourValSym_apply, binorBase, permuteTensor_apply, h0, h1, h2, h3]
    ring
  rw [heq]
  exact isInvariantTensor_smul _ (isInvariantTensor_add isInvariantTensor_binorBase
    (isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 2 3) isInvariantTensor_binorBase))

theorem isInvariantTensor_fourValAntisym :
    IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) fourValAntisym := by
  have heq : fourValAntisym =
      (2 : ℂ)⁻¹ • (binorBase + (-1 : ℂ) • permuteTensor (d := 1) (Equiv.swap 2 3) binorBase) := by
    ext τ
    have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
    have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
    have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
    have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
    simp [fourValAntisym_apply, binorBase, permuteTensor_apply, h0, h1, h2, h3, sub_eq_add_neg]
    ring
  rw [heq]
  exact isInvariantTensor_smul _ (isInvariantTensor_add isInvariantTensor_binorBase
    (isInvariantTensor_smul _ (isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 2 3)
      isInvariantTensor_binorBase)))

theorem inner_fourValSym_self : ⟪fourValSym, fourValSym⟫_ℂ = 3 := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, fourValSym_apply, vec4_two, vec4_three]
  norm_num

theorem inner_fourValAntisym_self : ⟪fourValAntisym, fourValAntisym⟫_ℂ = 1 := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, fourValAntisym_apply, vec4_two, vec4_three]
  norm_num

@[simp]
theorem inner_fourValSym_fourValAntisym : ⟪fourValSym, fourValAntisym⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, fourValSym_apply, fourValAntisym_apply,
    vec4_two, vec4_three, map_ofNat]

@[simp]
theorem inner_fourValAntisym_fourValSym : ⟪fourValAntisym, fourValSym⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp inner_fourValSym_fourValAntisym

end FourValBinorTensors

section PhaseDecomposition

private def fourMat (I : EuclideanSpace ℂ (Fin 4 → Fin 2)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun cd ab ↦ I.ofLp ![ab.1, ab.2, cd.1, cd.2]

private def epsKron : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ -leviCivita p.1 q.1 * leviCivita p.2 q.2

private def gKron (g : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ g p.1 q.1 * g p.2 q.2

private lemma epsKron_mul_self : epsKron * epsKron = 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp [epsKron, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma gKron_transpose_mul_epsKron_mul (g : SU2) :
    (gKron (g : Matrix (Fin 2) (Fin 2) ℂ))ᵀ * epsKron *
      gKron (g : Matrix (Fin 2) (Fin 2) ℂ) = epsKron := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have hfact :
      ((gKron (g : Matrix (Fin 2) (Fin 2) ℂ))ᵀ * epsKron *
          gKron (g : Matrix (Fin 2) (Fin 2) ℂ)) (p₁, p₂) (q₁, q₂) =
        -(((g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * leviCivita *
            (g : Matrix (Fin 2) (Fin 2) ℂ)) p₁ q₁) *
          (((g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * leviCivita *
            (g : Matrix (Fin 2) (Fin 2) ℂ)) p₂ q₂) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gKron, epsKron,
      Matrix.of_apply, Matrix.transpose_apply]
    ring
  rw [hfact, su2_transpose_mul_leviCivita_mul g]
  rfl

private lemma gKron_mul_fourMat_mul_transpose {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) (g : SU2) :
    gKron (g : Matrix (Fin 2) (Fin 2) ℂ) * fourMat I *
      (gKron (g : Matrix (Fin 2) (Fin 2) ℂ))ᵀ = fourMat I := by
  ext ⟨c, d⟩ ⟨a, b⟩
  have hg := congrArg (fun v : EuclideanSpace ℂ (Fin 4 → Fin 2) ↦ v.ofLp ![a, b, c, d])
    ((isInvariantTensor_iff (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I).mp hI g)
  rw [tensorAction_apply, Matrix.toLpLin_apply] at hg
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply, siteMatrix_stdSpinHalf] at hg
  rw [sum_fin4_fin2] at hg
  refine Eq.trans ?_ hg
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gKron, fourMat,
    Matrix.of_apply, Matrix.transpose_apply, prod_fin4, vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

private def mkSU2 (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : M * Mᴴ = 1) (hd : M.det = 1) : SU2 :=
  ⟨M, Matrix.mem_unitaryGroup_iff.mpr hu, hd⟩

private def diagVec345 : Fin 2 → ℂ :=
  ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]

private def su2Diag345 : SU2 :=
  mkSU2 (Matrix.diagonal diagVec345)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagVec345, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num [Complex.ext_iff])
    (by rw [Matrix.det_fin_two]; simp [diagVec345]; norm_num [Complex.ext_iff])

private def su2Levi : SU2 :=
  mkSU2 leviCivita leviCivita_mul_conjTranspose
    (by rw [leviCivita_def, Matrix.det_fin_two]; norm_num)

private def su2Rot345 : SU2 :=
  mkSU2 (Matrix.of ![![3 / 5, 4 / 5], ![-4 / 5, 3 / 5]])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
        norm_num)
    (by rw [Matrix.det_fin_two]; simp; norm_num)

private lemma gKron_diagonal (v : Fin 2 → ℂ) :
    gKron (Matrix.diagonal v) = Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦ v p.1 * v p.2) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;>
    simp [gKron, Matrix.diagonal_apply, Prod.ext_iff, h1, h2]

private lemma fourMat_eq_of_commute_gKron {J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hcomm : ∀ g : SU2,
      J * gKron (g : Matrix (Fin 2) (Fin 2) ℂ) =
        gKron (g : Matrix (Fin 2) (Fin 2) ℂ) * J) :
    ∃ μ_s μ_a : ℂ,
      J * epsKron = μ_s • fourMat fourValSym + μ_a • fourMat fourValAntisym := by
  let w : Fin 2 × Fin 2 → ℂ := fun p ↦ diagVec345 p.1 * diagVec345 p.2
  have hd_eq : J * Matrix.diagonal w = Matrix.diagonal w * J := by
    simpa only [su2Diag345, mkSU2, gKron_diagonal] using hcomm su2Diag345
  have hz (p q : Fin 2 × Fin 2) (hw : w q - w p ≠ 0) : J p q = 0 := by
    have he := congr_fun₂ hd_eq p q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hmul : (w q - w p) * J p q = 0 := by linear_combination he
    exact (mul_eq_zero.mp hmul).resolve_left hw
  have hz00_01 : J (0, 0) (0, 1) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz00_10 : J (0, 0) (1, 0) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz00_11 : J (0, 0) (1, 1) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz11_00 : J (1, 1) (0, 0) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz11_01 : J (1, 1) (0, 1) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz11_10 : J (1, 1) (1, 0) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz01_00 : J (0, 1) (0, 0) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz01_11 : J (0, 1) (1, 1) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz10_00 : J (1, 0) (0, 0) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hz10_11 : J (1, 0) (1, 1) = 0 := hz _ _ (by norm_num [w, diagVec345, Complex.ext_iff])
  have hL_eq := hcomm su2Levi
  have he_11 : J (1, 1) (1, 1) = J (0, 0) (0, 0) := by
    have h := congr_fun₂ hL_eq (0, 0) (1, 1)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gKron, su2Levi,
      mkSU2, Matrix.of_apply, leviCivita_apply_zero_zero, leviCivita_apply_zero_one,
      leviCivita_apply_one_one] at h
    linear_combination -h
  have he_1010 : J (1, 0) (1, 0) = J (0, 1) (0, 1) := by
    have h := congr_fun₂ hL_eq (0, 1) (1, 0)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gKron, su2Levi,
      mkSU2, Matrix.of_apply, leviCivita_apply_zero_zero, leviCivita_apply_zero_one,
      leviCivita_apply_one_zero, leviCivita_apply_one_one] at h
    linear_combination h
  have he_1001 : J (1, 0) (0, 1) = J (0, 1) (1, 0) := by
    have h := congr_fun₂ hL_eq (0, 1) (0, 1)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gKron, su2Levi,
      mkSU2, Matrix.of_apply, leviCivita_apply_zero_zero, leviCivita_apply_zero_one,
      leviCivita_apply_one_zero, leviCivita_apply_one_one] at h
    linear_combination h
  have he_00 : J (0, 0) (0, 0) = J (0, 1) (0, 1) + J (0, 1) (1, 0) := by
    have h := congr_fun₂ (hcomm su2Rot345) (0, 0) (0, 1)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gKron, su2Rot345,
      mkSU2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hz00_01, hz00_10, hz00_11, hz11_01, he_1001] at h
    linear_combination (25 / 12 : ℂ) * h
  refine ⟨J (0, 1) (0, 1) + J (0, 1) (1, 0), J (0, 1) (0, 1) - J (0, 1) (1, 0), ?_⟩
  ext ⟨c, d⟩ ⟨a, b⟩
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, epsKron, fourMat, fourValSym_apply, fourValAntisym_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      vec4_zero, vec4_one, vec4_two, vec4_three,
      leviCivita_apply_zero_zero, leviCivita_apply_zero_one,
      leviCivita_apply_one_zero, leviCivita_apply_one_one,
      hz00_01, hz00_10, hz00_11, hz11_00, hz11_01, hz11_10,
      hz01_00, hz01_11, hz10_00, hz10_11, he_11, he_1010, he_1001, he_00] <;>
    ring

theorem exists_eq_smul_fourValSym_add_fourValAntisym
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    ∃ μ_s μ_a : ℂ, I = μ_s • fourValSym + μ_a • fourValAntisym := by
  let J := fourMat I * epsKron
  have hcomm : ∀ g : SU2,
      J * gKron (g : Matrix (Fin 2) (Fin 2) ℂ) =
        gKron (g : Matrix (Fin 2) (Fin 2) ℂ) * J := fun g ↦ by
    calc J * gKron (g : Matrix (Fin 2) (Fin 2) ℂ)
        = fourMat I * epsKron * gKron (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl
      _ = (gKron (g : Matrix (Fin 2) (Fin 2) ℂ) * fourMat I *
            (gKron (g : Matrix (Fin 2) (Fin 2) ℂ))ᵀ) * epsKron *
            gKron (g : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [gKron_mul_fourMat_mul_transpose hI g]
      _ = gKron (g : Matrix (Fin 2) (Fin 2) ℂ) * fourMat I *
            ((gKron (g : Matrix (Fin 2) (Fin 2) ℂ))ᵀ * epsKron *
              gKron (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = gKron (g : Matrix (Fin 2) (Fin 2) ℂ) * J := by
          rw [gKron_transpose_mul_epsKron_mul g, Matrix.mul_assoc]
  obtain ⟨μ_s, μ_a, hJ⟩ := fourMat_eq_of_commute_gKron hcomm
  have hM : fourMat I = μ_s • fourMat fourValSym + μ_a • fourMat fourValAntisym := by
    calc fourMat I
        = fourMat I * (epsKron * epsKron) := by rw [epsKron_mul_self, Matrix.mul_one]
      _ = J * epsKron := (Matrix.mul_assoc _ _ _).symm
      _ = μ_s • fourMat fourValSym + μ_a • fourMat fourValAntisym := hJ
  refine ⟨μ_s, μ_a, ?_⟩
  ext τ
  have hτ : ![τ 0, τ 1, τ 2, τ 3] = τ := by ext i; fin_cases i <;> rfl
  have hentry := congr_fun₂ hM (τ 2, τ 3) (τ 0, τ 1)
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  simpa only [fourMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, hτ] using hentry

private lemma norm_sq_fourVal_combo (μ_s μ_a : ℂ) :
    ‖μ_s • fourValSym + μ_a • fourValAntisym‖ ^ 2 = 3 * ‖μ_s‖ ^ 2 + ‖μ_a‖ ^ 2 := by
  have h1 : ⟪μ_s • fourValSym + μ_a • fourValAntisym,
        μ_s • fourValSym + μ_a • fourValAntisym⟫_ℂ =
      ((‖μ_s • fourValSym + μ_a • fourValAntisym‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ⟪μ_s • fourValSym + μ_a • fourValAntisym,
        μ_s • fourValSym + μ_a • fourValAntisym⟫_ℂ =
      ((3 * ‖μ_s‖ ^ 2 + ‖μ_a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_fourValSym_self, inner_fourValAntisym_self,
      inner_fourValSym_fourValAntisym, inner_fourValAntisym_fourValSym,
      mul_zero, add_zero, zero_add]
    have hs : (starRingEnd ℂ) μ_s * μ_s = (‖μ_s‖ : ℂ) ^ 2 := RCLike.conj_mul μ_s
    have ha : (starRingEnd ℂ) μ_a * μ_a = (‖μ_a‖ : ℂ) ^ 2 := RCLike.conj_mul μ_a
    push_cast
    linear_combination 3 * hs + ha
  exact_mod_cast h1.symm.trans h2

private def complEquiv01 :
    (Fin 2 × Fin 2) ≃ (∀ _i : {i : Fin 4 // i ∉ ({0, 1} : Finset (Fin 4))}, Fin 2) where
  toFun cd j := if j.1 = 2 then cd.1 else cd.2
  invFun b := (b ⟨2, by decide⟩, b ⟨3, by decide⟩)
  left_inv cd := by rcases cd with ⟨c, d⟩; rfl
  right_inv b := by
    funext ⟨j, hj⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hj
    · exact absurd (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hj
    · rfl
    · rfl

private lemma bipartitionEquiv01_symm_complEquiv01
    (a : ∀ _i : ({0, 1} : Finset (Fin 4)), Fin 2) (cd : Fin 2 × Fin 2) :
    (bipartitionEquiv ({0, 1} : Finset (Fin 4)) (fun _ ↦ Fin 2)).symm (a, complEquiv01 cd) =
      ![a ⟨0, by decide⟩, a ⟨1, by decide⟩, cd.1, cd.2] := by
  ext k; fin_cases k <;> simp [complEquiv01]

theorem exists_phases_of_fourVal_isometry
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I)
    {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4)) I).adjoint ∘ₗ
      bipartitionOp (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4)) I = (l : ℂ) • LinearMap.id) :
    ∃ φ_s φ_a : ℝ,
      I = (Real.sqrt l : ℂ) •
        (Complex.exp (φ_s * Complex.I) • fourValSym +
          Complex.exp (φ_a * Complex.I) • fourValAntisym) := by
  obtain ⟨μ_s, μ_a, hI_eq⟩ := exists_eq_smul_fourValSym_add_fourValAntisym hI
  have hnorm_l : ‖I‖ ^ 2 = 4 * l := by
    have hn := norm_sq_eq_scale_mul_dim_of_bipartitionOp (d := fun _ ↦ 1)
      ({0, 1} : Finset (Fin 4)) hl
    simp only [Nat.cast_one] at hn
    norm_num at hn
    linarith
  have hnorm_μ : ‖I‖ ^ 2 = 3 * ‖μ_s‖ ^ 2 + ‖μ_a‖ ^ 2 := by
    rw [hI_eq, norm_sq_fourVal_combo]
  have hgram := (bipartitionOp_adjoint_comp_eq_smul_iff (d := fun _ ↦ 1)
    ({0, 1} : Finset (Fin 4)) I (l : ℂ)).mp hl
  have h00 := congr_fun₂ hgram (fun _ ↦ 0) (fun _ ↦ 0)
  have hμs_sq : ‖μ_s‖ ^ 2 = l := by
    have hsum :
        ((bipartitionMatrix (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4)) I)ᴴ *
          bipartitionMatrix (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4)) I)
            (fun _ ↦ 0) (fun _ ↦ 0) =
        ((‖μ_s‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bipartitionMatrix_apply]
      rw [← Equiv.sum_comp complEquiv01]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
        bipartitionEquiv01_symm_complEquiv01, hI_eq]
      have hv00 : (μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 0, 0] = 0 := by
        simp [fourValSym_apply, fourValAntisym_apply, vec4_two, vec4_three]
      have hv01 : (μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 0, 1] = 0 := by
        simp [fourValSym_apply, fourValAntisym_apply, vec4_two, vec4_three]
      have hv10 : (μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 1, 0] = 0 := by
        simp [fourValSym_apply, fourValAntisym_apply, vec4_two, vec4_three]
      have hv11 : (μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 1, 1] = -μ_s := by
        simp [fourValSym_apply, fourValAntisym_apply, vec4_two, vec4_three]; ring
      change star ((μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 0, 0]) *
            (μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 0, 0] +
          star ((μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 0, 1]) *
            (μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 0, 1] +
          (star ((μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 1, 0]) *
            (μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 1, 0] +
          star ((μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 1, 1]) *
            (μ_s • fourValSym + μ_a • fourValAntisym).ofLp ![0, 0, 1, 1]) =
        ((‖μ_s‖ ^ 2 : ℝ) : ℂ)
      rw [hv00, hv01, hv10, hv11]
      simp only [star_zero, zero_mul, add_zero, zero_add, star_neg, neg_mul_neg,
        RCLike.star_def, RCLike.conj_mul]
      norm_cast
    rw [hsum] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact_mod_cast h00
  have hμa_sq : ‖μ_a‖ ^ 2 = l := by linarith
  have hs_norm : Real.sqrt l = ‖μ_s‖ := by
    rw [← hμs_sq, Real.sqrt_sq (norm_nonneg μ_s)]
  have ha_norm : Real.sqrt l = ‖μ_a‖ := by
    rw [← hμa_sq, Real.sqrt_sq (norm_nonneg μ_a)]
  refine ⟨Complex.arg μ_s, Complex.arg μ_a, ?_⟩
  rw [hI_eq, smul_add, smul_smul, smul_smul]
  have h1 : (Real.sqrt l : ℂ) * Complex.exp (↑(Complex.arg μ_s) * Complex.I) = μ_s := by
    rw [hs_norm]; exact Complex.norm_mul_exp_arg_mul_I μ_s
  have h2 : (Real.sqrt l : ℂ) * Complex.exp (↑(Complex.arg μ_a) * Complex.I) = μ_a := by
    rw [ha_norm]; exact Complex.norm_mul_exp_arg_mul_I μ_a
  rw [h1, h2]

theorem bipartitionOp_fourValSym_add_fourValAntisym_isometry :
    IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) (fourValSym + fourValAntisym) ∧
      fourValSym + fourValAntisym ≠ 0 ∧
      (bipartitionOp (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4))
        (fourValSym + fourValAntisym)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4))
          (fourValSym + fourValAntisym) = (1 : ℂ) • LinearMap.id := by
  refine ⟨isInvariantTensor_add isInvariantTensor_fourValSym isInvariantTensor_fourValAntisym,
    fun h0 ↦ ?_, ?_⟩
  · have hn : ‖(1 : ℂ) • fourValSym + (1 : ℂ) • fourValAntisym‖ ^ 2 = 4 := by
      rw [norm_sq_fourVal_combo]; norm_num
    rw [one_smul, one_smul, h0, norm_zero] at hn
    norm_num at hn
  · refine (bipartitionOp_adjoint_comp_eq_smul_iff (d := fun _ ↦ 1)
      ({0, 1} : Finset (Fin 4)) (fourValSym + fourValAntisym) (1 : ℂ)).mpr ?_
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bipartitionMatrix_apply,
      Matrix.smul_apply, one_smul]
    rw [← Equiv.sum_comp complEquiv01]
    have ha_eq : a₁ = a₂ ↔
        a₁ ⟨0, by decide⟩ = a₂ ⟨0, by decide⟩ ∧ a₁ ⟨1, by decide⟩ = a₂ ⟨1, by decide⟩ := by
      refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
      funext ⟨k, hk⟩
      fin_cases k
      · exact h0
      · exact h1
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
      bipartitionEquiv01_symm_complEquiv01, Matrix.one_apply, ha_eq]
    generalize a₁ ⟨0, by decide⟩ = x₀, a₁ ⟨1, by decide⟩ = x₁,
      a₂ ⟨0, by decide⟩ = y₀, a₂ ⟨1, by decide⟩ = y₁
    fin_cases x₀ <;> fin_cases x₁ <;> fin_cases y₀ <;> fin_cases y₁ <;>
      simp [fourValSym_apply, fourValAntisym_apply, vec4_two, vec4_three] <;>
      norm_num

end PhaseDecomposition

section RepartitionWalk

private lemma swap13_zero : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
private lemma swap13_two : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
private lemma swap12_zero : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
private lemma swap12_three : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide

theorem inner_fourValSym_permute_swap13_fourValSym :
    ⟪fourValSym, permuteTensor (d := 1) (Equiv.swap 1 3) fourValSym⟫_ℂ = -(3 / 2 : ℂ) := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, permuteTensor_apply, swap13_zero, swap13_two, fourValSym_apply,
    vec4_two, vec4_three, map_ofNat]
  norm_num

theorem inner_fourValSym_permute_swap13_fourValAntisym :
    ⟪fourValSym, permuteTensor (d := 1) (Equiv.swap 1 3) fourValAntisym⟫_ℂ = -(3 / 2 : ℂ) := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, permuteTensor_apply, swap13_zero, swap13_two, fourValSym_apply,
    fourValAntisym_apply, vec4_two, vec4_three, map_ofNat]
  norm_num

theorem inner_fourValAntisym_permute_swap13_fourValSym :
    ⟪fourValAntisym, permuteTensor (d := 1) (Equiv.swap 1 3) fourValSym⟫_ℂ = -(3 / 2 : ℂ) := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, permuteTensor_apply, swap13_zero, swap13_two, fourValSym_apply,
    fourValAntisym_apply, vec4_two, vec4_three, map_ofNat]
  norm_num

theorem inner_fourValAntisym_permute_swap13_fourValAntisym :
    ⟪fourValAntisym, permuteTensor (d := 1) (Equiv.swap 1 3) fourValAntisym⟫_ℂ = (1 / 2 : ℂ) := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, permuteTensor_apply, swap13_zero, swap13_two, fourValAntisym_apply,
    vec4_two, vec4_three, map_ofNat]
  norm_num

theorem inner_fourValSym_permute_swap12_fourValSym :
    ⟪fourValSym, permuteTensor (d := 1) (Equiv.swap 1 2) fourValSym⟫_ℂ = -(3 / 2 : ℂ) := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, permuteTensor_apply, swap12_zero, swap12_three, fourValSym_apply,
    vec4_two, vec4_three, map_ofNat]
  norm_num

theorem inner_fourValSym_permute_swap12_fourValAntisym :
    ⟪fourValSym, permuteTensor (d := 1) (Equiv.swap 1 2) fourValAntisym⟫_ℂ = (3 / 2 : ℂ) := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, permuteTensor_apply, swap12_zero, swap12_three, fourValSym_apply,
    fourValAntisym_apply, vec4_two, vec4_three, map_ofNat]
  norm_num

theorem inner_fourValAntisym_permute_swap12_fourValSym :
    ⟪fourValAntisym, permuteTensor (d := 1) (Equiv.swap 1 2) fourValSym⟫_ℂ = (3 / 2 : ℂ) := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, permuteTensor_apply, swap12_zero, swap12_three, fourValSym_apply,
    fourValAntisym_apply, vec4_two, vec4_three, map_ofNat]
  norm_num

theorem inner_fourValAntisym_permute_swap12_fourValAntisym :
    ⟪fourValAntisym, permuteTensor (d := 1) (Equiv.swap 1 2) fourValAntisym⟫_ℂ = (1 / 2 : ℂ) := by
  rw [PiLp.inner_apply, sum_fin4_fin2]
  simp [Fin.sum_univ_two, permuteTensor_apply, swap12_zero, swap12_three, fourValAntisym_apply,
    vec4_two, vec4_three, map_ofNat]
  norm_num

private lemma conj_exp_mul_exp (φ ψ : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp ((ψ : ℂ) * Complex.I) =
      Complex.exp (((ψ - φ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [Complex.conj_I]
  ring

private lemma repartition_invol_inner_eq {σ : Equiv.Perm (Fin 4)}
    (hσ : σ.trans σ = Equiv.refl (Fin 4)) {l φ_s φ_a ψ_s ψ_a : ℝ} (hl : 0 < l)
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hφ : I = (Real.sqrt l : ℂ) •
      (Complex.exp (φ_s * Complex.I) • fourValSym +
        Complex.exp (φ_a * Complex.I) • fourValAntisym))
    (hψ : permuteTensor (d := 1) σ I = (Real.sqrt l : ℂ) •
      (Complex.exp (ψ_s * Complex.I) • fourValSym +
        Complex.exp (ψ_a * Complex.I) • fourValAntisym)) :
    ⟪fourValSym, permuteTensor (d := 1) σ fourValSym⟫_ℂ *
        Complex.exp (((ψ_s - φ_s : ℝ) : ℂ) * Complex.I) +
      ⟪fourValSym, permuteTensor (d := 1) σ fourValAntisym⟫_ℂ *
        Complex.exp (((ψ_a - φ_s : ℝ) : ℂ) * Complex.I) +
      ⟪fourValAntisym, permuteTensor (d := 1) σ fourValSym⟫_ℂ *
        Complex.exp (((ψ_s - φ_a : ℝ) : ℂ) * Complex.I) +
      ⟪fourValAntisym, permuteTensor (d := 1) σ fourValAntisym⟫_ℂ *
        Complex.exp (((ψ_a - φ_a : ℝ) : ℂ) * Complex.I) = 4 := by
  have hI_ψ : I = (Real.sqrt l : ℂ) •
      (Complex.exp (ψ_s * Complex.I) • permuteTensor (d := 1) σ fourValSym +
        Complex.exp (ψ_a * Complex.I) • permuteTensor (d := 1) σ fourValAntisym) := by
    have hinv : permuteTensor (d := 1) σ (permuteTensor (d := 1) σ I) = I := by
      rw [permuteTensor_trans, hσ, permuteTensor_refl]
    calc I = permuteTensor (d := 1) σ (permuteTensor (d := 1) σ I) := hinv.symm
      _ = _ := by rw [hψ, map_smul, map_add, map_smul, map_smul]
  have hsq : (starRingEnd ℂ) (Real.sqrt l : ℂ) * (Real.sqrt l : ℂ) = (l : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hl.le]
  have hRHS : ⟪I, I⟫_ℂ = 4 * (l : ℂ) := by
    rw [hφ]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_fourValSym_self, inner_fourValAntisym_self,
      inner_fourValSym_fourValAntisym, inner_fourValAntisym_fourValSym,
      mul_zero, add_zero, zero_add]
    have h0s := conj_exp_mul_exp φ_s φ_s
    have h0a := conj_exp_mul_exp φ_a φ_a
    simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h0s h0a
    linear_combination 4 * hsq + (Real.sqrt l : ℂ) * (starRingEnd ℂ) (Real.sqrt l : ℂ) *
      (3 * h0s + h0a)
  have hLHS : ⟪I, I⟫_ℂ = (l : ℂ) *
      (⟪fourValSym, permuteTensor (d := 1) σ fourValSym⟫_ℂ *
        Complex.exp (((ψ_s - φ_s : ℝ) : ℂ) * Complex.I) +
      ⟪fourValSym, permuteTensor (d := 1) σ fourValAntisym⟫_ℂ *
        Complex.exp (((ψ_a - φ_s : ℝ) : ℂ) * Complex.I) +
      ⟪fourValAntisym, permuteTensor (d := 1) σ fourValSym⟫_ℂ *
        Complex.exp (((ψ_s - φ_a : ℝ) : ℂ) * Complex.I) +
      ⟪fourValAntisym, permuteTensor (d := 1) σ fourValAntisym⟫_ℂ *
        Complex.exp (((ψ_a - φ_a : ℝ) : ℂ) * Complex.I)) := by
    rw [congr_arg₂ (inner ℂ) hφ hI_ψ]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right]
    linear_combination
      (⟪fourValSym, permuteTensor (d := 1) σ fourValSym⟫_ℂ *
          Complex.exp (((ψ_s - φ_s : ℝ) : ℂ) * Complex.I) +
        ⟪fourValSym, permuteTensor (d := 1) σ fourValAntisym⟫_ℂ *
          Complex.exp (((ψ_a - φ_s : ℝ) : ℂ) * Complex.I) +
        ⟪fourValAntisym, permuteTensor (d := 1) σ fourValSym⟫_ℂ *
          Complex.exp (((ψ_s - φ_a : ℝ) : ℂ) * Complex.I) +
        ⟪fourValAntisym, permuteTensor (d := 1) σ fourValAntisym⟫_ℂ *
          Complex.exp (((ψ_a - φ_a : ℝ) : ℂ) * Complex.I)) * hsq +
      (starRingEnd ℂ) (Real.sqrt l : ℂ) * (Real.sqrt l : ℂ) *
        (⟪fourValSym, permuteTensor (d := 1) σ fourValSym⟫_ℂ * conj_exp_mul_exp φ_s ψ_s +
          ⟪fourValSym, permuteTensor (d := 1) σ fourValAntisym⟫_ℂ * conj_exp_mul_exp φ_s ψ_a +
          ⟪fourValAntisym, permuteTensor (d := 1) σ fourValSym⟫_ℂ * conj_exp_mul_exp φ_a ψ_s +
          ⟪fourValAntisym, permuteTensor (d := 1) σ fourValAntisym⟫_ℂ * conj_exp_mul_exp φ_a ψ_a)
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  apply mul_left_cancel₀ hl0
  linear_combination hLHS.symm.trans hRHS

theorem repartition_swap13_exp_eq {l φ_s φ_a ψ_s ψ_a : ℝ} (hl : 0 < l)
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hφ : I = (Real.sqrt l : ℂ) •
      (Complex.exp (φ_s * Complex.I) • fourValSym +
        Complex.exp (φ_a * Complex.I) • fourValAntisym))
    (hψ : permuteTensor (d := 1) (Equiv.swap 1 3) I = (Real.sqrt l : ℂ) •
      (Complex.exp (ψ_s * Complex.I) • fourValSym +
        Complex.exp (ψ_a * Complex.I) • fourValAntisym)) :
    -(3 / 2 : ℂ) * Complex.exp (((ψ_s - φ_s : ℝ) : ℂ) * Complex.I) -
        (3 / 2 : ℂ) * Complex.exp (((ψ_a - φ_s : ℝ) : ℂ) * Complex.I) -
        (3 / 2 : ℂ) * Complex.exp (((ψ_s - φ_a : ℝ) : ℂ) * Complex.I) +
        (1 / 2 : ℂ) * Complex.exp (((ψ_a - φ_a : ℝ) : ℂ) * Complex.I) = 4 := by
  have h := repartition_invol_inner_eq (by ext x; simp) hl hφ hψ
  rw [inner_fourValSym_permute_swap13_fourValSym,
    inner_fourValSym_permute_swap13_fourValAntisym,
    inner_fourValAntisym_permute_swap13_fourValSym,
    inner_fourValAntisym_permute_swap13_fourValAntisym] at h
  linear_combination h

theorem repartition_swap13_cos_sin_eq {l φ_s φ_a ψ_s ψ_a : ℝ} (hl : 0 < l)
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hφ : I = (Real.sqrt l : ℂ) •
      (Complex.exp (φ_s * Complex.I) • fourValSym +
        Complex.exp (φ_a * Complex.I) • fourValAntisym))
    (hψ : permuteTensor (d := 1) (Equiv.swap 1 3) I = (Real.sqrt l : ℂ) •
      (Complex.exp (ψ_s * Complex.I) • fourValSym +
        Complex.exp (ψ_a * Complex.I) • fourValAntisym)) :
    (-(3 / 2 : ℝ) * Real.cos (ψ_s - φ_s) -
        (3 / 2 : ℝ) * Real.cos ((ψ_a - φ_a) + (φ_a - φ_s)) -
        (3 / 2 : ℝ) * Real.cos ((ψ_s - φ_s) - (φ_a - φ_s)) +
        (1 / 2 : ℝ) * Real.cos (ψ_a - φ_a) = 4) ∧
      ((3 / 2 : ℝ) * Real.sin (ψ_s - φ_s) +
        (3 / 2 : ℝ) * Real.sin ((ψ_a - φ_a) + (φ_a - φ_s)) +
        (3 / 2 : ℝ) * Real.sin ((ψ_s - φ_s) - (φ_a - φ_s)) -
        (1 / 2 : ℝ) * Real.sin (ψ_a - φ_a) = 0) := by
  have hexp := repartition_swap13_exp_eq hl hφ hψ
  have ha1 : ψ_a - φ_s = (ψ_a - φ_a) + (φ_a - φ_s) := by ring
  have ha2 : ψ_s - φ_a = (ψ_s - φ_s) - (φ_a - φ_s) := by ring
  have hre := congrArg Complex.re hexp
  have him := congrArg Complex.im hexp
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at him
  norm_num at hre him
  rw [ha1, ha2] at hre him
  exact ⟨by linarith, by linarith⟩

theorem repartition_swap12_exp_eq {l φ_s φ_a ψ_s ψ_a : ℝ} (hl : 0 < l)
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hφ : I = (Real.sqrt l : ℂ) •
      (Complex.exp (φ_s * Complex.I) • fourValSym +
        Complex.exp (φ_a * Complex.I) • fourValAntisym))
    (hψ : permuteTensor (d := 1) (Equiv.swap 1 2) I = (Real.sqrt l : ℂ) •
      (Complex.exp (ψ_s * Complex.I) • fourValSym +
        Complex.exp (ψ_a * Complex.I) • fourValAntisym)) :
    -(3 / 2 : ℂ) * Complex.exp (((ψ_s - φ_s : ℝ) : ℂ) * Complex.I) +
        (3 / 2 : ℂ) * Complex.exp (((ψ_a - φ_s : ℝ) : ℂ) * Complex.I) +
        (3 / 2 : ℂ) * Complex.exp (((ψ_s - φ_a : ℝ) : ℂ) * Complex.I) +
        (1 / 2 : ℂ) * Complex.exp (((ψ_a - φ_a : ℝ) : ℂ) * Complex.I) = 4 := by
  have h := repartition_invol_inner_eq (by ext x; simp) hl hφ hψ
  rw [inner_fourValSym_permute_swap12_fourValSym,
    inner_fourValSym_permute_swap12_fourValAntisym,
    inner_fourValAntisym_permute_swap12_fourValSym,
    inner_fourValAntisym_permute_swap12_fourValAntisym] at h
  linear_combination h

theorem repartition_swap12_cos_sin_eq {l φ_s φ_a ψ_s ψ_a : ℝ} (hl : 0 < l)
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hφ : I = (Real.sqrt l : ℂ) •
      (Complex.exp (φ_s * Complex.I) • fourValSym +
        Complex.exp (φ_a * Complex.I) • fourValAntisym))
    (hψ : permuteTensor (d := 1) (Equiv.swap 1 2) I = (Real.sqrt l : ℂ) •
      (Complex.exp (ψ_s * Complex.I) • fourValSym +
        Complex.exp (ψ_a * Complex.I) • fourValAntisym)) :
    (-(3 / 2 : ℝ) * Real.cos (ψ_s - φ_s) +
        (3 / 2 : ℝ) * Real.cos ((ψ_a - φ_a) + (φ_a - φ_s)) +
        (3 / 2 : ℝ) * Real.cos ((ψ_s - φ_s) - (φ_a - φ_s)) +
        (1 / 2 : ℝ) * Real.cos (ψ_a - φ_a) = 4) ∧
      (-(3 / 2 : ℝ) * Real.sin (ψ_s - φ_s) +
        (3 / 2 : ℝ) * Real.sin ((ψ_a - φ_a) + (φ_a - φ_s)) +
        (3 / 2 : ℝ) * Real.sin ((ψ_s - φ_s) - (φ_a - φ_s)) +
        (1 / 2 : ℝ) * Real.sin (ψ_a - φ_a) = 0) := by
  have hexp := repartition_swap12_exp_eq hl hφ hψ
  have ha1 : ψ_a - φ_s = (ψ_a - φ_a) + (φ_a - φ_s) := by ring
  have ha2 : ψ_s - φ_a = (ψ_s - φ_s) - (φ_a - φ_s) := by ring
  have hre := congrArg Complex.re hexp
  have him := congrArg Complex.im hexp
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre
  simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at him
  norm_num at hre him
  rw [ha1, ha2] at hre him
  exact ⟨by linarith, by linarith⟩

end RepartitionWalk

section PhaseContradiction

theorem cos_walk_sum_of_squares {c₁ s₁ c₂ s₂ c s : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h : c ^ 2 + s ^ 2 = 1) :
    8 + 3 * c₁ + 3 * (c₁ * c + s₁ * s) + 3 * (c₂ * c - s₂ * s) - c₂ =
      (3 / 4) * ((1 + c + 2 * c₁) ^ 2 + (s + 2 * s₁) ^ 2) +
        (1 / 4) * ((3 * c - 1 + 2 * c₂) ^ 2 + (2 * s₂ - 3 * s) ^ 2) := by
  linear_combination -3 * h₁ - h₂ - 3 * h

theorem cos_eq_one_of_swap13_cos_walk {θ_s θ_a Δφ : ℝ}
    (hw : -(3 / 2 : ℝ) * Real.cos θ_s - (3 / 2 : ℝ) * Real.cos (θ_a + Δφ) -
      (3 / 2 : ℝ) * Real.cos (θ_s - Δφ) + (1 / 2 : ℝ) * Real.cos θ_a = 4) :
    Real.cos Δφ = 1 ∧ Real.cos θ_s = -1 := by
  have hid := cos_walk_sum_of_squares
    (Real.cos_sq_add_sin_sq θ_s) (Real.cos_sq_add_sin_sq θ_a) (Real.cos_sq_add_sin_sq Δφ)
  rw [Real.cos_add, Real.cos_sub] at hw
  have hzero :
      (3 / 4) * ((1 + Real.cos Δφ + 2 * Real.cos θ_s) ^ 2 +
          (Real.sin Δφ + 2 * Real.sin θ_s) ^ 2) +
        (1 / 4) * ((3 * Real.cos Δφ - 1 + 2 * Real.cos θ_a) ^ 2 +
          (2 * Real.sin θ_a - 3 * Real.sin Δφ) ^ 2) = 0 := by
    linarith
  have hsq1 : 0 ≤ (1 + Real.cos Δφ + 2 * Real.cos θ_s) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (Real.sin Δφ + 2 * Real.sin θ_s) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (3 * Real.cos Δφ - 1 + 2 * Real.cos θ_a) ^ 2 := sq_nonneg _
  have hsq4 : 0 ≤ (2 * Real.sin θ_a - 3 * Real.sin Δφ) ^ 2 := sq_nonneg _
  have heq1 : 1 + Real.cos Δφ + 2 * Real.cos θ_s = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have heq2 : Real.sin Δφ + 2 * Real.sin θ_s = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hunit : 2 + 2 * Real.cos Δφ = 4 := by
    linear_combination
      (1 + Real.cos Δφ - 2 * Real.cos θ_s) * heq1 +
      (Real.sin Δφ - 2 * Real.sin θ_s) * heq2 -
      Real.cos_sq_add_sin_sq Δφ + 4 * Real.cos_sq_add_sin_sq θ_s
  exact ⟨by linarith, by linarith⟩

theorem cos_eq_neg_one_of_swap12_cos_walk {θ_s θ_a Δφ : ℝ}
    (hw : -(3 / 2 : ℝ) * Real.cos θ_s + (3 / 2 : ℝ) * Real.cos (θ_a + Δφ) +
      (3 / 2 : ℝ) * Real.cos (θ_s - Δφ) + (1 / 2 : ℝ) * Real.cos θ_a = 4) :
    Real.cos Δφ = -1 ∧ Real.cos θ_s = -1 := by
  have hw' : -(3 / 2 : ℝ) * Real.cos θ_s -
      (3 / 2 : ℝ) * Real.cos (θ_a + (Δφ + Real.pi)) -
      (3 / 2 : ℝ) * Real.cos (θ_s - (Δφ + Real.pi)) +
      (1 / 2 : ℝ) * Real.cos θ_a = 4 := by
    have h1 : θ_a + (Δφ + Real.pi) = (θ_a + Δφ) + Real.pi := by ring
    have h2 : θ_s - (Δφ + Real.pi) = (θ_s - Δφ) - Real.pi := by ring
    rw [h1, h2, Real.cos_add_pi, Real.cos_sub_pi]
    linarith
  obtain ⟨hc, hs⟩ := cos_eq_one_of_swap13_cos_walk hw'
  rw [Real.cos_add_pi] at hc
  exact ⟨by linarith, hs⟩

theorem two_mul_arccos_seven_ninths_lt_pi_sub :
    2 * Real.arccos (7 / 9) < Real.pi - 2 * Real.arccos (7 / 9) := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 < (7 / 9 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlt : Real.sqrt 2 / 2 < 7 / 9 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hle : Real.arccos (7 / 9) ≤ Real.pi / 4 :=
    Real.arccos_le_pi_div_four.mpr hlt.le
  have hne : Real.arccos (7 / 9) ≠ Real.pi / 4 := by
    intro heq
    have hcos := congrArg Real.cos heq
    rw [Real.cos_arccos (by norm_num) (by norm_num), Real.cos_pi_div_four] at hcos
    exact hlt.ne' hcos
  have hlt_pi4 : Real.arccos (7 / 9) < Real.pi / 4 := lt_of_le_of_ne hle hne
  linarith

theorem exists_periodic_Icc_of_cos_eq_one {Δφ : ℝ} (h : Real.cos Δφ = 1) :
    ∃ k : ℤ, Δφ - 2 * Real.pi * k ∈
      Set.Icc (-2 * Real.arccos (7 / 9)) (2 * Real.arccos (7 / 9)) := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff Δφ).mp h
  refine ⟨k, ?_⟩
  have h0 : Δφ - 2 * Real.pi * (k : ℝ) = 0 := by linarith
  have hx : 0 ≤ Real.arccos (7 / 9) := Real.arccos_nonneg (7 / 9)
  rw [h0]
  exact ⟨by linarith, by linarith⟩

theorem exists_periodic_Icc_of_cos_eq_neg_one {Δφ : ℝ} (h : Real.cos Δφ = -1) :
    ∃ k : ℤ, Δφ - 2 * Real.pi * k ∈
      Set.Icc (Real.pi - 2 * Real.arccos (7 / 9)) (Real.pi + 2 * Real.arccos (7 / 9)) := by
  have h1 : Real.cos (Δφ - Real.pi) = 1 := by rw [Real.cos_sub_pi]; linarith
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (Δφ - Real.pi)).mp h1
  refine ⟨k, ?_⟩
  have hpi : Δφ - 2 * Real.pi * (k : ℝ) = Real.pi := by linarith
  have hx : 0 ≤ Real.arccos (7 / 9) := Real.arccos_nonneg (7 / 9)
  rw [hpi]
  exact ⟨by linarith, by linarith⟩

theorem not_exists_periodic_Icc_arccos_seven_ninths (Δφ : ℝ)
    (h₁ : ∃ k : ℤ, Δφ - 2 * Real.pi * k ∈
      Set.Icc (-2 * Real.arccos (7 / 9)) (2 * Real.arccos (7 / 9)))
    (h₂ : ∃ k : ℤ, Δφ - 2 * Real.pi * k ∈
      Set.Icc (Real.pi - 2 * Real.arccos (7 / 9)) (Real.pi + 2 * Real.arccos (7 / 9))) :
    False := by
  obtain ⟨k₁, hk₁_lo, hk₁_hi⟩ := h₁
  obtain ⟨k₂, hk₂_lo, hk₂_hi⟩ := h₂
  have hgap := two_mul_arccos_seven_ninths_lt_pi_sub
  have hx_nn : 0 ≤ Real.arccos (7 / 9) := Real.arccos_nonneg (7 / 9)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let m : ℤ := k₁ - k₂
  have hm_eq : 2 * Real.pi * (m : ℝ) =
      (Δφ - 2 * Real.pi * (k₂ : ℝ)) - (Δφ - 2 * Real.pi * (k₁ : ℝ)) := by
    simp only [m, Int.cast_sub]
    ring
  have hm_gt : 0 < 2 * Real.pi * (m : ℝ) := by linarith
  have hm_lt : 2 * Real.pi * (m : ℝ) < 2 * Real.pi * 1 := by linarith
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hm_lt_real : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
  have hm_pos : 0 < m := Int.cast_pos.mp hm_pos_real
  have hm_lt1 : m < 1 := Int.cast_lt.mp hm_lt_real
  omega

end PhaseContradiction

section FourValentVanishing

private lemma scale_eq_of_permuteTensor {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (σ : Equiv.Perm (Fin 4)) {l l' : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4)) I).adjoint ∘ₗ
      bipartitionOp (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4)) I = (l : ℂ) • LinearMap.id)
    (hl' : (bipartitionOp (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4))
        (permuteTensor (d := 1) σ I)).adjoint ∘ₗ
      bipartitionOp (d := fun _ ↦ 1) ({0, 1} : Finset (Fin 4))
        (permuteTensor (d := 1) σ I) = (l' : ℂ) • LinearMap.id) :
    l' = l := by
  let A : Finset (Fin 4) := {0, 1}
  have hn1 := norm_sq_eq_scale_mul_dim_of_bipartitionOp (d := fun _ ↦ 1) A hl
  have hn2 := norm_sq_eq_scale_mul_dim_of_bipartitionOp (d := fun _ ↦ 1) A hl'
  rw [(permuteTensor (d := 1) σ).norm_map I] at hn2
  simp only [A, Nat.cast_one] at hn1 hn2
  norm_num at hn1 hn2
  linarith

theorem eq_zero_of_isInvariantPerfectTensor_four_stdSpinHalf
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    I = 0 := by
  by_contra hI_ne
  obtain ⟨hI_inv, hI_perf⟩ := (isInvariantPerfectTensor_iff _ I).mp hI
  let A : Finset (Fin 4) := {0, 1}
  have hA : 2 * A.card ≤ 4 := by decide
  obtain ⟨l, hl⟩ := (isPerfectTensor_iff I).mp hI_perf A hA
  have hl_pos : 0 < l := IsPerfectTensor.scale_pos hI_ne A hl
  obtain ⟨φ_s, φ_a, hφ⟩ := exists_phases_of_fourVal_isometry hI_inv hl
  obtain ⟨l₁₃, hl₁₃⟩ := (isPerfectTensor_iff _).mp
    ((isPerfectTensor_permuteTensor_iff (d := 1) (Equiv.swap 1 3) I).mpr hI_perf) A hA
  rw [scale_eq_of_permuteTensor (Equiv.swap 1 3) hl hl₁₃] at hl₁₃
  obtain ⟨ψ_s, ψ_a, hψ⟩ := exists_phases_of_fourVal_isometry
    (isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 1 3) hI_inv) hl₁₃
  obtain ⟨l₁₂, hl₁₂⟩ := (isPerfectTensor_iff _).mp
    ((isPerfectTensor_permuteTensor_iff (d := 1) (Equiv.swap 1 2) I).mpr hI_perf) A hA
  rw [scale_eq_of_permuteTensor (Equiv.swap 1 2) hl hl₁₂] at hl₁₂
  obtain ⟨ψ'_s, ψ'_a, hψ'⟩ := exists_phases_of_fourVal_isometry
    (isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 1 2) hI_inv) hl₁₂
  have hwalk13 := (repartition_swap13_cos_sin_eq hl_pos hφ hψ).1
  have hwalk12 := (repartition_swap12_cos_sin_eq hl_pos hφ hψ').1
  have hc1 := (cos_eq_one_of_swap13_cos_walk hwalk13).1
  have hc2 := (cos_eq_neg_one_of_swap12_cos_walk hwalk12).1
  exact not_exists_periodic_Icc_arccos_seven_ninths (φ_a - φ_s)
    (exists_periodic_Icc_of_cos_eq_one hc1)
    (exists_periodic_Icc_of_cos_eq_neg_one hc2)

theorem eq_zero_of_isInvariantPerfectTensor_four_qubits_uniform
    {π : ∀ _ : Fin 4, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1)))
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) π I) :
    I = 0 := by
  have hV_ex : ∀ i : Fin 4, ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ g : SU2, V * siteMatrix (π i) g = siteMatrix stdSpinHalf g * V := by
    intro i
    have hirr : Representation.IsIrreducible (π i).toRepresentation :=
      Representation.isIrreducible_of_linearEquiv (hπe i).some.symm.toLinearEquiv
        (fun g v ↦ Representation.IntertwiningMap.isIntertwining _ _
          (hπe i).some.symm.toIntertwiningMap g v)
        (isIrreducible_symPower 1)
    exact exists_unitary_intertwining_matrix (d := 1) (π i) stdSpinHalf
      (hπu i) isUnitary_stdSpinHalf hirr
      ⟨(hπe i).some.trans nonempty_equiv_stdSpinHalf_symPower_one.some.symm⟩
  choose V hV hV' hint using hV_ex
  have hstd : IsInvariantPerfectTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf)
      (siteTransport (d := fun _ ↦ 1) V I) :=
    (isInvariantPerfectTensor_siteTransport_iff (d := fun _ ↦ 1) hV hV' hint I).mpr hI
  have h0 := eq_zero_of_isInvariantPerfectTensor_four_stdSpinHalf hstd
  exact (siteTransport_eq_zero_iff (d := fun _ ↦ 1) hV I).mp h0

theorem eq_zero_of_isInvariantPerfectTensor_four_qubits_irred {d : Fin 4 → ℕ}
    {π : ∀ i : Fin 4, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    (hq : ∃ i₀ : Fin 4, d i₀ = 1)
    {I : EuclideanSpace ℂ (∀ i : Fin 4, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) :
    I = 0 := by
  by_contra hI_ne
  have hd : d = fun _ : Fin 4 ↦ 1 :=
    funext (all_qubits_of_even_valence_exists_qubit hπc hπu hπe (by decide : Even 4) hI hI_ne hq)
  subst hd
  exact hI_ne (eq_zero_of_isInvariantPerfectTensor_four_qubits_uniform hπu hπe hI)

end FourValentVanishing

end PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor
