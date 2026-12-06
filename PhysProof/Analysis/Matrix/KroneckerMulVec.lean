import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Util.AssertNoSorry

/-! Kronecker–mulVec bridge — The missing bridge between the Kronecker product of matrices and matrix-vector multiplication. -/

open scoped Kronecker

namespace PhysProof.Analysis.Matrix

theorem mulVec_kronecker_prod {m n : Type*} [Fintype m] [Fintype n]
    {R : Type*} [CommSemiring R]
    (A : Matrix m m R) (B : Matrix n n R) (a : m → R) (b : n → R) :
    (A ⊗ₖ B).mulVec (fun p => a p.1 * b p.2)
      = fun p => (A.mulVec a) p.1 * (B.mulVec b) p.2 := by
  ext ⟨i, k⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
             Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

assert_no_sorry mulVec_kronecker_prod

end PhysProof.Analysis.Matrix
