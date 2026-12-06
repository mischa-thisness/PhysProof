import PhysProof.Physics.Quantum.BuzekHillery
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Util.AssertNoSorry

/-! Cloning Optimality — Symmetric-Subspace Substrate — The kinematic substrate for the optimality half of the optimal-cloning theorem. -/

set_option linter.style.longLine false

namespace PhysProof.Quantum.CloningOptimality

open Matrix PhysProof.Quantum.BuzekHillery

def swapOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

noncomputable def symProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + swapOp)

noncomputable def antiProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - swapOp)

example : swapOp ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) = 1 := by
  simp [swapOp]
example : swapOp ((0 : Fin 2), (1 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) = 0 := by
  simp [swapOp]
example : swapOp ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) = 1 := by
  simp [swapOp]

theorem swapOp_mul_self : swapOp * swapOp = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapOp, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem swapOp_isHermitian : swapOp.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapOp, Matrix.conjTranspose_apply]

theorem swapOp_trace : swapOp.trace = 2 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  norm_num [Matrix.diag_apply, swapOp, Fin.sum_univ_two, -Finset.sum_boole]

theorem symProj_add_antiProj : symProj + antiProj = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [symProj, antiProj, swapOp] <;>
    norm_num

theorem symProj_idempotent : symProj * symProj = symProj := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [symProj, swapOp, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

theorem antiProj_idempotent : antiProj * antiProj = antiProj := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [antiProj, swapOp, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

theorem symProj_mul_antiProj : symProj * antiProj = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [symProj, antiProj, swapOp, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem symProj_isHermitian : symProj.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [symProj, swapOp, Matrix.conjTranspose_apply] <;>
    norm_num

theorem symProj_trace : symProj.trace = 3 := by
  unfold symProj
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, swapOp_trace]
  norm_num

theorem antiProj_trace : antiProj.trace = 1 := by
  unfold antiProj
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, swapOp_trace]
  norm_num

noncomputable def cloneAB (α β : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => (1 / 6 : ℂ) * ∑ m : Fin 2,
    bhOutput α β p.1 p.2 m * (starRingEnd ℂ) (bhOutput α β q.1 q.2 m)

theorem bhOutput_clone_symm (α β : ℂ) (i j m : Fin 2) :
    bhOutput α β i j m = bhOutput α β j i m := by
  fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [bhOutput]

theorem swapOp_mul_cloneAB (α β : ℂ) : swapOp * cloneAB α β = cloneAB α β := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    swapOp, cloneAB, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [bhOutput_clone_symm α β]

theorem cloneAB_mul_swapOp (α β : ℂ) : cloneAB α β * swapOp = cloneAB α β := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    swapOp, cloneAB, Matrix.of_apply]
  fin_cases k <;> fin_cases l <;>
    simp [bhOutput_clone_symm α β]

theorem symProj_mul_cloneAB (α β : ℂ) : symProj * cloneAB α β = cloneAB α β := by
  unfold symProj
  rw [Matrix.smul_mul, add_mul, one_mul, swapOp_mul_cloneAB]
  rw [show cloneAB α β + cloneAB α β = (2 : ℂ) • cloneAB α β from
    (two_smul ℂ _).symm]
  rw [smul_smul]
  norm_num

theorem cloneAB_mul_symProj (α β : ℂ) : cloneAB α β * symProj = cloneAB α β := by
  unfold symProj
  rw [Matrix.mul_smul, mul_add, mul_one, cloneAB_mul_swapOp]
  rw [show cloneAB α β + cloneAB α β = (2 : ℂ) • cloneAB α β from
    (two_smul ℂ _).symm]
  rw [smul_smul]
  norm_num

theorem antiProj_mul_cloneAB (α β : ℂ) : antiProj * cloneAB α β = 0 := by
  unfold antiProj
  rw [Matrix.smul_mul, sub_mul, one_mul, swapOp_mul_cloneAB, sub_self,
    smul_zero]

theorem cloneAB_marginal_fst (α β : ℂ) (i k : Fin 2) :
    ∑ b : Fin 2, cloneAB α β (i, b) (k, b) = cloneA α β i k := by
  simp only [cloneAB, cloneA, Matrix.of_apply, Fin.sum_univ_two]
  ring

theorem cloneAB_marginal_snd (α β : ℂ) (j l : Fin 2) :
    ∑ a : Fin 2, cloneAB α β (a, j) (a, l) = cloneB α β j l := by
  simp only [cloneAB, cloneB, Matrix.of_apply, Fin.sum_univ_two]
  ring

theorem cloneAB_trace {α β : ℂ}
    (h : Complex.normSq α + Complex.normSq β = 1) :
    (cloneAB α β).trace = 1 := by
  have hS := unit_input_bridge h
  simp only [Matrix.trace, Matrix.diag, cloneAB, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, bhOutput,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_ofNat, map_zero]
  linear_combination hS

theorem cloneAB_isHermitian (α β : ℂ) : (cloneAB α β).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.conjTranspose_apply, cloneAB, bhOutput, Fin.sum_univ_two,
      Complex.conj_ofNat, mul_comm]

end PhysProof.Quantum.CloningOptimality

assert_no_sorry PhysProof.Quantum.CloningOptimality.swapOp_mul_self
assert_no_sorry PhysProof.Quantum.CloningOptimality.symProj_idempotent
assert_no_sorry PhysProof.Quantum.CloningOptimality.symProj_trace
assert_no_sorry PhysProof.Quantum.CloningOptimality.symProj_mul_cloneAB
assert_no_sorry PhysProof.Quantum.CloningOptimality.antiProj_mul_cloneAB
assert_no_sorry PhysProof.Quantum.CloningOptimality.cloneAB_marginal_fst
assert_no_sorry PhysProof.Quantum.CloningOptimality.cloneAB_trace
