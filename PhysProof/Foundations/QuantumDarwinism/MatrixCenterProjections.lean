import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Matrix Center Projections — Central idempotents in M_n(ℂ) are 0 or 1 via Mathlib center. -/

namespace PhysProof.Foundations.QuantumDarwinism.MatrixCenterProjections

open scoped Matrix

def projE0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

def projE1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

private def swapFin2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem central_idempotent_eq_zero_or_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℂ} (hC : P ∈ Set.center (Matrix n n ℂ)) (hP : IsIdempotentElem P) :
    P = 0 ∨ P = 1 := by
  rw [Matrix.center_eq_range] at hC
  obtain ⟨c, rfl⟩ := hC
  have hsq : Matrix.scalar n (c * c) = Matrix.scalar n c := by
    rw [map_mul]
    exact hP
  have hc : IsIdempotentElem c := Matrix.scalar_inj.mp hsq
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hc with rfl | rfl
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_one _)

theorem central_idempotent_orthogonal {n : Type*} [Fintype n] [Nonempty n]
    {P Q : Matrix n n ℂ} (hC : P ∈ Set.center (Matrix n n ℂ)) (hP : IsIdempotentElem P)
    (hPQ : P * Q = 0) : P = 0 ∨ Q = 0 := by
  classical
  rcases central_idempotent_eq_zero_or_one hC hP with h | h
  · exact Or.inl h
  · right
    simpa [h] using hPQ

theorem scalar_three_central_not_idempotent :
    ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) ∧
      ¬ IsIdempotentElem ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.center_eq_range]
    refine ⟨3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  · intro h
    have h' : ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((3 : ℂ) • 1) = (3 : ℂ) • 1 := h
    have h0 := congrFun (congrFun h' 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h0

theorem noncentral_orthogonal_projections_exist :
    IsIdempotentElem projE0 ∧ IsIdempotentElem projE1 ∧ projE0ᴴ = projE0 ∧ projE1ᴴ = projE1 ∧
      projE0 * projE1 = 0 ∧ projE0 ≠ 0 ∧ projE1 ≠ 0 ∧
      projE0 ∉ Set.center (Matrix (Fin 2) (Fin 2) ℂ) ∧
      projE1 ∉ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change projE0 * projE0 = projE0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projE0, Matrix.mul_apply, Fin.sum_univ_two]
  · change projE1 * projE1 = projE1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projE1, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projE0, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projE1, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projE0, projE1, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [projE0] at h0
  · intro h
    have h1 := congrFun (congrFun h 1) 1
    simp [projE1] at h1
  · intro hC
    have hcomm := Semigroup.mem_center_iff.mp hC swapFin2
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [projE0, swapFin2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro hC
    have hcomm := Semigroup.mem_center_iff.mp hC swapFin2
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [projE1, swapFin2, Matrix.mul_apply, Fin.sum_univ_two] at h01

assert_no_sorry central_idempotent_eq_zero_or_one
assert_no_sorry central_idempotent_orthogonal
assert_no_sorry scalar_three_central_not_idempotent
assert_no_sorry noncentral_orthogonal_projections_exist

assert_pure_kernel central_idempotent_eq_zero_or_one
assert_pure_kernel central_idempotent_orthogonal
assert_pure_kernel scalar_three_central_not_idempotent
assert_pure_kernel noncentral_orthogonal_projections_exist

assert_statement_coupled central_idempotent_eq_zero_or_one []
assert_statement_coupled central_idempotent_orthogonal []
assert_statement_coupled scalar_three_central_not_idempotent []
assert_statement_coupled noncentral_orthogonal_projections_exist [projE0, projE1]

end PhysProof.Foundations.QuantumDarwinism.MatrixCenterProjections
