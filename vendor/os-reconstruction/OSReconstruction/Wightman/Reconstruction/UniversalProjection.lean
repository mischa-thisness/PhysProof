/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Michael R. Douglas, ModularPhysics Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open scoped Classical
noncomputable section

variable {d : ℕ} [NeZero d]

/-- Extend a Euclidean unit vector to an orthonormal basis and construct
    an orthogonal matrix with that vector as the first row. -/
theorem exists_orthogonal_matrix_with_first_row
    (v : Fin (d + 1) → ℝ) (hv : ∑ j : Fin (d + 1), v j ^ 2 = 1) :
    ∃ (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
      R.transpose * R = 1 ∧ R.det = 1 ∧
      ∀ j, R 0 j = v j := by
  let vE : EuclideanSpace ℝ (Fin (d + 1)) := (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm v
  have hvE : ‖vE‖ = 1 := by
    rw [PiLp.norm_eq_sum (show 0 < (2 : ENNReal).toReal by norm_num)]
    simp [vE, hv, Real.norm_eq_abs]
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i => if i = 0 then vE else 0
  have hw : Orthonormal ℝ (({0} : Set (Fin (d + 1))).restrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin (d + 1)) = 0 := i.2
    have hij : i = j := Subsingleton.elim _ _
    subst hij
    simp [Set.restrict, w, hi, hvE]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (d + 1))) (ι := Fin (d + 1)) (by simp) (v := w)
    (s := ({0} : Set (Fin (d + 1)))) hw
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j => (b i).ofLp j
  have hMMt : M * M.transpose = 1 := by
    ext i j
    calc
      (M * M.transpose) i j = ∑ x : Fin (d + 1), (b i).ofLp x * (b j).ofLp x := by
        rw [Matrix.mul_apply]
        rfl
      _ = inner ℝ (b i) (b j) := by
        rw [PiLp.inner_apply]
        congr 1; ext x; simp [inner, mul_comm]
      _ = if i = j then 1 else 0 := (orthonormal_iff_ite.mp b.orthonormal) i j
      _ = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j := by simp [Matrix.one_apply]
  have hMtM : M.transpose * M = 1 := (mul_eq_one_comm.mp hMMt)
  have hb0 : b 0 = vE := by
    simpa [w] using hb 0 (by simp)
  have hdet_cases : M.det = 1 ∨ M.det = -1 := by
    have hdet_sq : M.det * M.det = 1 := by
      have := congrArg Matrix.det hMMt
      simpa [Matrix.det_mul, Matrix.det_transpose] using this
    have hfac : (M.det - 1) * (M.det + 1) = 0 := by
      nlinarith [hdet_sq]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      linarith
    · right
      linarith
  rcases hdet_cases with hdet | hdet
  · refine ⟨M, hMtM, hdet, ?_⟩
    intro j
    simpa [M, vE, hb0] using congrFun hb0 j
  · let s : Fin (d + 1) → ℝ := fun i => if i = ⟨1, by
      have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      omega⟩ then (-1 : ℝ) else 1
    let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s
    let R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := D * M
    refine ⟨R, ?_, ?_, ?_⟩
    · have hDD : D * D = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_mul]
          by_cases hi1 : i = ⟨1, by
              have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
              omega⟩
          · simp [D, s, hi1]
          · simp [D, s, hi1]
        · rw [Matrix.diagonal_mul]
          simp [D, hij]
      calc
        R.transpose * R = (D * M).transpose * (D * M) := by rfl
        _ = M.transpose * (D.transpose * (D * M)) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M.transpose * ((D.transpose * D) * M) := by simp [Matrix.mul_assoc]
        _ = M.transpose * ((D * D) * M) := by simp [D]
        _ = M.transpose * (1 * M) := by rw [hDD]
        _ = M.transpose * M := by simp
        _ = 1 := hMtM
    · have hdetD : D.det = -1 := by
        simp [D, s, Matrix.det_diagonal]
      calc
        R.det = D.det * M.det := by simp [R, Matrix.det_mul]
        _ = 1 := by nlinarith [hdetD, hdet]
    · intro j
      have h01 : (0 : Fin (d + 1)) ≠ ⟨1, by
          have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
          omega⟩ := by
        rw [Fin.ne_iff_vne]
        norm_num
      rw [show R = D * M from rfl, show D = Matrix.diagonal s from rfl,
        Matrix.diagonal_mul]
      have hs0 : s 0 = 1 := by simp [s, h01]
      rw [hs0, one_mul]
      have hb0j := congrArg
        (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z.ofLp j) hb0
      simpa [M, vE] using hb0j
