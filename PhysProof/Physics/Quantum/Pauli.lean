import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Util.AssertNoSorry

/-! Pauli Matrix Algebra — The single-qubit Pauli matrices σx, σy, σz as concrete 2x2 complex matrices, with their full algebra in-house. -/

set_option linter.style.longLine false

namespace PhysProof.Quantum.Pauli

open Matrix

def σI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]

def σX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def σY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

def σZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem σI_eq_one : σI = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σI]

theorem σX_mul_σX : σX * σX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX]

theorem σY_mul_σY : σY * σY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σY, Complex.I_mul_I]

theorem σZ_mul_σZ : σZ * σZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σZ]

theorem σX_mul_σY : σX * σY = Complex.I • σZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ]

theorem σY_mul_σZ : σY * σZ = Complex.I • σX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ]

theorem σZ_mul_σX : σZ * σX = Complex.I • σY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ]

theorem σY_mul_σX : σY * σX = (-Complex.I) • σZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ]

theorem σZ_mul_σY : σZ * σY = (-Complex.I) • σX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ]

theorem σX_σY_commutator : σX * σY - σY * σX = (2 * Complex.I) • σZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ] <;> ring

theorem σY_σZ_commutator : σY * σZ - σZ * σY = (2 * Complex.I) • σX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ] <;> ring

theorem σZ_σX_commutator : σZ * σX - σX * σZ = (2 * Complex.I) • σY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ] <;> ring_nf <;> simp [Complex.I_sq]

theorem σX_σY_anticommutator : σX * σY + σY * σX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY]

theorem σY_σZ_anticommutator : σY * σZ + σZ * σY = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σY, σZ]

theorem σZ_σX_anticommutator : σZ * σX + σX * σZ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σZ, σX]

theorem σX_isHermitian : σX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σX, Matrix.conjTranspose_apply]

theorem σY_isHermitian : σY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σY, Matrix.conjTranspose_apply, Complex.conj_I]

theorem σZ_isHermitian : σZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σZ, Matrix.conjTranspose_apply]

theorem trace_σX : Matrix.trace σX = 0 := by
  simp [Matrix.trace_fin_two, σX]

theorem trace_σY : Matrix.trace σY = 0 := by
  simp [Matrix.trace_fin_two, σY]

theorem trace_σZ : Matrix.trace σZ = 0 := by
  simp [Matrix.trace_fin_two, σZ]

theorem trace_σI : Matrix.trace σI = 2 := by
  rw [σI_eq_one, Matrix.trace_one, Fintype.card_fin]; norm_num

theorem casimir_spin_half :
    σX * σX + σY * σY + σZ * σZ = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [σX_mul_σX, σY_mul_σY, σZ_mul_σZ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, Matrix.add_apply] <;> norm_num

example : σX * σY + σY * σX = 0 := σX_σY_anticommutator
example : σX * σY - σY * σX = (2 * Complex.I) • σZ := σX_σY_commutator

example : σX * σX + σX * σX = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [σX_mul_σX]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, Matrix.add_apply] <;> norm_num

end PhysProof.Quantum.Pauli

assert_no_sorry PhysProof.Quantum.Pauli.σX_mul_σX
assert_no_sorry PhysProof.Quantum.Pauli.σX_mul_σY
assert_no_sorry PhysProof.Quantum.Pauli.σX_σY_commutator
assert_no_sorry PhysProof.Quantum.Pauli.σX_σY_anticommutator
assert_no_sorry PhysProof.Quantum.Pauli.σY_isHermitian
assert_no_sorry PhysProof.Quantum.Pauli.trace_σZ
assert_no_sorry PhysProof.Quantum.Pauli.casimir_spin_half
