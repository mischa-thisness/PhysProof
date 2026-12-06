import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import PhysProof.Util.AssertPureKernel

/-! Explicit positive geometry of the E8 Cartan matrix — This leaf proves an LDL factorization of the actual Bourbaki Cartan matrix, its determinant one over the integers. -/

noncomputable section

namespace PhysProof.E8CartanGeometry

open Matrix

def cartan : Matrix (Fin 8) (Fin 8) ℝ := CartanMatrix.E₈.map Int.cast

def lower : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     -1/2, 0, 1, 0, 0, 0, 0, 0;
     0, -1/2, -2/3, 1, 0, 0, 0, 0;
     0, 0, 0, -6/5, 1, 0, 0, 0;
     0, 0, 0, 0, -5/4, 1, 0, 0;
     0, 0, 0, 0, 0, -4/3, 1, 0;
     0, 0, 0, 0, 0, 0, -3/2, 1]

def pivots : Fin 8 → ℝ := ![2, 2, 3/2, 5/6, 4/5, 3/4, 2/3, 1/2]

theorem pivots_pos (i : Fin 8) : 0 < pivots i := by
  fin_cases i <;> norm_num [pivots]

theorem lower_triangular : lower.BlockTriangular OrderDual.toDual := by
  intro i j h
  change i < j at h
  fin_cases i <;> fin_cases j <;> norm_num [lower] at *

theorem lower_det : lower.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular lower lower_triangular]
  norm_num [lower, Fin.prod_univ_succ]

theorem factorization : lower * Matrix.diagonal pivots * lowerᴴ = cartan := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    norm_num [lower, pivots, cartan, CartanMatrix.E_eight_eq, Fin.sum_univ_succ]

theorem real_det : cartan.det = 1 := by
  rw [← factorization, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    lower_det, Matrix.det_diagonal]
  norm_num [pivots, Fin.prod_univ_succ]

theorem integer_det : CartanMatrix.E₈.det = 1 := by
  have h : ((CartanMatrix.E 8).det : ℝ) = 1 := by
    rw [Int.cast_det]
    exact real_det
  exact_mod_cast h

theorem integer_isUnit : IsUnit CartanMatrix.E₈ := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [integer_det]
  exact isUnit_one

theorem positive_definite : cartan.PosDef := by
  have hL : IsUnit lower := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [lower_det]
    exact isUnit_one
  rw [← factorization]
  exact (Matrix.PosDef.diagonal pivots_pos).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr hL)

theorem quadratic_pos (x : Fin 8 → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (cartan *ᵥ x) := by
  simpa only [star_trivial] using positive_definite.dotProduct_mulVec_pos hx

theorem mulVec_injective : Function.Injective cartan.mulVec :=
  Matrix.mulVec_injective_of_isUnit positive_definite.isUnit

theorem diagonal_two (i : Fin 8) : cartan i i = 2 := by
  simp [cartan, Matrix.map_apply]

theorem adjacent_control : cartan 0 2 = -1 := by
  change ((-1 : ℤ) : ℝ) = -1
  norm_num

theorem orthogonal_control : cartan 0 1 = 0 := by
  norm_num [cartan, CartanMatrix.E_eight_eq]

example : CartanMatrix.E₈.det = 1 := integer_det
example (x : Fin 8 → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (cartan *ᵥ x) :=
  quadratic_pos x hx

assert_pure_kernel pivots_pos
assert_pure_kernel lower_triangular
assert_pure_kernel lower_det
assert_pure_kernel factorization
assert_pure_kernel real_det
assert_pure_kernel integer_det
assert_pure_kernel integer_isUnit
assert_pure_kernel positive_definite
assert_pure_kernel quadratic_pos
assert_pure_kernel mulVec_injective
assert_pure_kernel diagonal_two
assert_pure_kernel adjacent_control
assert_pure_kernel orthogonal_control

end PhysProof.E8CartanGeometry
