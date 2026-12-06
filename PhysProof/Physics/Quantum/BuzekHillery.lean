import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Util.AssertNoSorry

/-! Bužek-Hillery Universal Cloner — 5/6 Achieved — The explicit Bužek-Hillery 1→2 universal cloning machine as a concrete three-qubit amplitude table. -/

set_option linter.style.longLine false

namespace PhysProof.Quantum.BuzekHillery

open Matrix

noncomputable def bhOutput (α β : ℂ) : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  ![![![2 * α, 0], ![β, α]], ![![β, α], ![0, 2 * β]]]

noncomputable def cloneA (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (1 / 6 : ℂ) * ∑ b : Fin 2, ∑ m : Fin 2,
    bhOutput α β i b m * (starRingEnd ℂ) (bhOutput α β j b m)

noncomputable def cloneB (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (1 / 6 : ℂ) * ∑ a : Fin 2, ∑ m : Fin 2,
    bhOutput α β a i m * (starRingEnd ℂ) (bhOutput α β a j m)

noncomputable def inputProjector (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ![α, β] i * (starRingEnd ℂ) (![α, β] j)

example (α β : ℂ) : bhOutput α β 0 0 0 = 2 * α := by simp [bhOutput]
example (α β : ℂ) : bhOutput α β 0 1 1 = α := by simp [bhOutput]
example (α β : ℂ) : bhOutput α β 1 1 0 = 0 := by simp [bhOutput]
example (α β : ℂ) : bhOutput α β 1 0 0 = β := by simp [bhOutput]

theorem unit_input_bridge {α β : ℂ}
    (h : Complex.normSq α + Complex.normSq β = 1) :
    α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β = 1 := by
  rw [Complex.mul_conj, Complex.mul_conj]
  exact_mod_cast congrArg Complex.ofReal h

theorem cloneA_eq {α β : ℂ} (h : Complex.normSq α + Complex.normSq β = 1) :
    cloneA α β = (2 / 3 : ℂ) • inputProjector α β + (1 / 6 : ℂ) • 1 := by
  have hS := unit_input_bridge h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cloneA, inputProjector, bhOutput, Matrix.one_apply,
      Fin.sum_univ_two, Complex.conj_ofNat] <;>
    first
      | ring1
      | linear_combination (1 / 6 : ℂ) * hS

theorem cloneB_eq {α β : ℂ} (h : Complex.normSq α + Complex.normSq β = 1) :
    cloneB α β = (2 / 3 : ℂ) • inputProjector α β + (1 / 6 : ℂ) • 1 := by
  have hS := unit_input_bridge h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cloneB, inputProjector, bhOutput, Matrix.one_apply,
      Fin.sum_univ_two, Complex.conj_ofNat] <;>
    first
      | ring1
      | linear_combination (1 / 6 : ℂ) * hS

theorem cloneA_eq_cloneB (α β : ℂ) : cloneA α β = cloneB α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cloneA, cloneB, bhOutput, Fin.sum_univ_two, Complex.conj_ofNat] <;>
    ring

theorem fidelityA_polynomial (α β : ℂ) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      (starRingEnd ℂ) (![α, β] i) * cloneA α β i j * ![α, β] j) =
    (5 / 6 : ℂ) * (α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β) ^ 2 := by
  simp only [cloneA, Matrix.of_apply, bhOutput, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_ofNat, map_zero]
  ring

theorem cloneA_fidelity {α β : ℂ}
    (h : Complex.normSq α + Complex.normSq β = 1) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      (starRingEnd ℂ) (![α, β] i) * cloneA α β i j * ![α, β] j) = 5 / 6 := by
  rw [fidelityA_polynomial, unit_input_bridge h]
  norm_num

theorem cloneB_fidelity {α β : ℂ}
    (h : Complex.normSq α + Complex.normSq β = 1) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      (starRingEnd ℂ) (![α, β] i) * cloneB α β i j * ![α, β] j) = 5 / 6 := by
  rw [← cloneA_eq_cloneB]
  exact cloneA_fidelity h

theorem bhOutput_inner_map (α β α' β' : ℂ) :
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ m : Fin 2,
      (starRingEnd ℂ) (bhOutput α β a b m) * bhOutput α' β' a b m) =
    6 * ((starRingEnd ℂ) α * α' + (starRingEnd ℂ) β * β') := by
  simp only [bhOutput, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_mul, map_ofNat, map_zero]
  ring

theorem bhOutput_norm {α β : ℂ}
    (h : Complex.normSq α + Complex.normSq β = 1) :
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ m : Fin 2,
      (starRingEnd ℂ) (bhOutput α β a b m) * bhOutput α β a b m) = 6 := by
  rw [bhOutput_inner_map]
  linear_combination (6 : ℂ) * unit_input_bridge h

theorem cloneA_trace {α β : ℂ}
    (h : Complex.normSq α + Complex.normSq β = 1) :
    (cloneA α β).trace = 1 := by
  have hS := unit_input_bridge h
  simp only [Matrix.trace, Matrix.diag, cloneA, Matrix.of_apply, bhOutput,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, map_ofNat, map_zero]
  linear_combination hS

theorem cloneA_isHermitian (α β : ℂ) : (cloneA α β).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, cloneA, bhOutput, Fin.sum_univ_two,
      Complex.conj_ofNat, mul_comm] <;>
    ring

end PhysProof.Quantum.BuzekHillery

assert_no_sorry PhysProof.Quantum.BuzekHillery.cloneA_eq
assert_no_sorry PhysProof.Quantum.BuzekHillery.cloneB_eq
assert_no_sorry PhysProof.Quantum.BuzekHillery.cloneA_fidelity
assert_no_sorry PhysProof.Quantum.BuzekHillery.cloneB_fidelity
assert_no_sorry PhysProof.Quantum.BuzekHillery.bhOutput_inner_map
assert_no_sorry PhysProof.Quantum.BuzekHillery.cloneA_trace
assert_no_sorry PhysProof.Quantum.BuzekHillery.cloneA_isHermitian
