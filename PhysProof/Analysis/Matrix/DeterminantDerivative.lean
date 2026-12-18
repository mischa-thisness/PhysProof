import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Determinant Derivative (Jacobi / Liouville) — Jacobi's formula in row form -- the derivative of `t -> det (g t)` along a differentiable matrix curve is the sum over rows `j`. -/

namespace PhysProof

namespace MatrixDeterminantDerivative

open Matrix Finset

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_eq_sum_perm_row (M : Matrix n n 𝔸) :
    M.det = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝔸) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem det_updateRow_eq_sum_perm (M : Matrix n n 𝔸) (j : n) (v : n → 𝔸) :
    (M.updateRow j v).det
      = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝔸) *
          ((∏ i ∈ Finset.univ.erase j, M i (σ i)) * v (σ j)) := by
  rw [det_eq_sum_perm_row]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (M.updateRow j v) i (σ i))
    (Finset.mem_univ j), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]
  · rw [Matrix.updateRow_self]

theorem continuousOn_det {X : Type*} [TopologicalSpace X]
    (g : X → Matrix n n 𝔸) (s : Set X)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) s) :
    ContinuousOn (fun x => (g x).det) s := by
  have hrw : (fun x => (g x).det)
      = fun x => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝔸) * ∏ i, g x i (σ i) := by
    funext x
    exact det_eq_sum_perm_row (g x)
  rw [hrw]
  exact continuousOn_finsetSum _ fun σ _ =>
    continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hg i (σ i))

theorem hasDerivWithinAt_det
    (g : 𝕜 → Matrix n n 𝔸) (g' : Matrix n n 𝔸) (s : Set 𝕜) (t : 𝕜)
    (hg : ∀ i j, HasDerivWithinAt (fun τ => g τ i j) (g' i j) s t) :
    HasDerivWithinAt (fun τ => (g τ).det)
      (∑ j, ((g t).updateRow j (g' j)).det) s t := by
  have hperm : ∀ σ : Equiv.Perm n,
      HasDerivWithinAt
        (fun τ => ((Equiv.Perm.sign σ : ℤ) : 𝔸) * ∏ i, g τ i (σ i))
        (((Equiv.Perm.sign σ : ℤ) : 𝔸) *
          ∑ j, (∏ i ∈ Finset.univ.erase j, g t i (σ i)) • g' j (σ j)) s t := by
    intro σ
    exact HasDerivWithinAt.const_mul _
      (HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
        (f := fun i τ => g τ i (σ i)) (f' := fun i => g' i (σ i))
        (fun i _ => hg i (σ i)))
  have hsum := HasDerivWithinAt.sum (u := (Finset.univ : Finset (Equiv.Perm n)))
    (fun σ _ => hperm σ)
  have hval : (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝔸) *
      ∑ j, (∏ i ∈ Finset.univ.erase j, g t i (σ i)) • g' j (σ j))
      = ∑ j, ((g t).updateRow j (g' j)).det := by
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [det_updateRow_eq_sum_perm]
  rw [hval] at hsum
  refine hsum.congr (fun y _ => ?_) ?_
  · simp only [Finset.sum_apply]
    exact det_eq_sum_perm_row (g y)
  · simp only [Finset.sum_apply]
    exact det_eq_sum_perm_row (g t)

theorem hasDerivAt_det
    (g : 𝕜 → Matrix n n 𝔸) (g' : Matrix n n 𝔸) (t : 𝕜)
    (hg : ∀ i j, HasDerivAt (fun τ => g τ i j) (g' i j) t) :
    HasDerivAt (fun τ => (g τ).det)
      (∑ j, ((g t).updateRow j (g' j)).det) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_det g g' Set.univ t
    (fun i j => (hg i j).hasDerivWithinAt)

omit [DecidableEq n] in
theorem row_mul_eq_sum_smul (M X : Matrix n n 𝔸) (j : n) :
    (X * M) j = ∑ k, X j k • M k := by
  funext c
  simp [Matrix.mul_apply, Finset.sum_apply]

theorem sum_det_updateRow_mul (M X : Matrix n n 𝔸) :
    (∑ j, (M.updateRow j ((X * M) j)).det) = Matrix.trace X * M.det := by
  have h : ∀ j : n, (M.updateRow j ((X * M) j)).det = X j j * M.det := by
    intro j
    rw [row_mul_eq_sum_smul M X j, Matrix.det_updateRow_sum M j (fun k => X j k),
      smul_eq_mul]
  calc (∑ j, (M.updateRow j ((X * M) j)).det)
      = ∑ j, X j j * M.det := Finset.sum_congr rfl fun j _ => h j
    _ = (∑ j, X j j) * M.det := by rw [Finset.sum_mul]
    _ = Matrix.trace X * M.det := by simp [Matrix.trace, Matrix.diag]

theorem hasDerivWithinAt_det_of_mulLeft
    (g : 𝕜 → Matrix n n 𝔸) (X : Matrix n n 𝔸) (s : Set 𝕜) (t : 𝕜)
    (hg : ∀ i j, HasDerivWithinAt (fun τ => g τ i j) ((X * g t) i j) s t) :
    HasDerivWithinAt (fun τ => (g τ).det) (Matrix.trace X * (g t).det) s t := by
  have h := hasDerivWithinAt_det g (X * g t) s t hg
  rwa [sum_det_updateRow_mul] at h

theorem hasDerivAt_det_of_mulLeft
    (g : 𝕜 → Matrix n n 𝔸) (X : Matrix n n 𝔸) (t : 𝕜)
    (hg : ∀ i j, HasDerivAt (fun τ => g τ i j) ((X * g t) i j) t) :
    HasDerivAt (fun τ => (g τ).det) (Matrix.trace X * (g t).det) t := by
  have h := hasDerivAt_det g (X * g t) t hg
  rwa [sum_det_updateRow_mul] at h

example (a b : ℂ) :
    (∑ j, ((1 : Matrix (Fin 2) (Fin 2) ℂ).updateRow j
      ((!![a, 0; 0, b] * (1 : Matrix (Fin 2) (Fin 2) ℂ)) j)).det)
      = a + b := by
  rw [sum_det_updateRow_mul]
  simp [Matrix.trace_fin_two_of]

example :
    HasDerivAt (fun t : ℝ => (!![(t : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det)
      (∑ j, ((!![(2 : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).updateRow j
        ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) j)).det) 2 := by
  refine hasDerivAt_det (𝕜 := ℝ) (𝔸 := ℝ)
    (fun t => !![(t : ℝ), 0; 0, 1]) (!![1, 0; 0, 0]) 2 ?_
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    first
      | exact hasDerivAt_id 2
      | exact hasDerivAt_const 2 _

end MatrixDeterminantDerivative

end PhysProof

namespace PhysProof
assert_no_sorry MatrixDeterminantDerivative.det_eq_sum_perm_row
assert_no_sorry MatrixDeterminantDerivative.det_updateRow_eq_sum_perm
assert_no_sorry MatrixDeterminantDerivative.continuousOn_det
assert_no_sorry MatrixDeterminantDerivative.hasDerivWithinAt_det
assert_no_sorry MatrixDeterminantDerivative.hasDerivAt_det
assert_no_sorry MatrixDeterminantDerivative.sum_det_updateRow_mul
assert_no_sorry MatrixDeterminantDerivative.hasDerivWithinAt_det_of_mulLeft
assert_no_sorry MatrixDeterminantDerivative.hasDerivAt_det_of_mulLeft
end PhysProof

namespace PhysProof.MatrixDeterminantDerivative
assert_pure_kernel det_eq_sum_perm_row
assert_pure_kernel det_updateRow_eq_sum_perm
assert_pure_kernel continuousOn_det
assert_pure_kernel hasDerivWithinAt_det
assert_pure_kernel hasDerivAt_det
assert_pure_kernel sum_det_updateRow_mul
assert_pure_kernel hasDerivWithinAt_det_of_mulLeft
assert_pure_kernel hasDerivAt_det_of_mulLeft
end PhysProof.MatrixDeterminantDerivative
