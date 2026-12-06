import PhysProof.Foundations.QuantumDarwinism.DiagonalEntropy
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Diagonal Energy (Expectation of a Real-Diagonal Hamiltonian) — The energy expectation ⟨H⟩_ρ = Re Tr(ρ∘H) of a density operator against a real-diagonal Hamiltonian diag(h₁,…,hₙ). -/

namespace PhysProof

namespace QuantumDarwinism

open InformationTheory
open scoped BigOperators

variable {d : ℕ}

noncomputable def diagRealOp (h : Fin d → ℝ) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun x := WithLp.toLp 2 fun i => (h i : ℂ) * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

@[simp] lemma diagRealOp_apply (h : Fin d → ℝ) (x : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    diagRealOp h x i = (h i : ℂ) * x i := rfl

theorem diagonalOp_eq_diagRealOp (p : FinDist (Fin d)) : diagonalOp p = diagRealOp p.prob :=
  rfl

lemma diagRealOp_basisFun (h : Fin d → ℝ) (i : Fin d) :
    diagRealOp h (EuclideanSpace.basisFun (Fin d) ℂ i) =
      (h i : ℂ) • EuclideanSpace.basisFun (Fin d) ℂ i := by
  ext j
  simp only [diagRealOp_apply, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

noncomputable def energyExp (ρ : DensityOperator (EuclideanSpace ℂ (Fin d)))
    (H : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) : ℝ :=
  (LinearMap.trace ℂ _ (ρ.op ∘ₗ H)).re

theorem energyExp_diag (ρ : DensityOperator (EuclideanSpace ℂ (Fin d))) (h : Fin d → ℝ) :
    energyExp ρ (diagRealOp h) =
      ∑ i, h i * (inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ i)
        (ρ.op (EuclideanSpace.basisFun (Fin d) ℂ i))).re := by
  unfold energyExp
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℂ), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, diagRealOp_basisFun, map_smul, inner_smul_right,
    Complex.re_ofReal_mul]

theorem sum_diag_weights (ρ : DensityOperator (EuclideanSpace ℂ (Fin d))) :
    ∑ i, (inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ i)
        (ρ.op (EuclideanSpace.basisFun (Fin d) ℂ i))).re = 1 := by
  have h := LinearMap.trace_eq_sum_inner ρ.op (EuclideanSpace.basisFun (Fin d) ℂ)
  rw [ρ.trace_one] at h
  have := congrArg Complex.re h
  rw [Complex.re_sum] at this
  simpa using this.symm

theorem energy_floor_diag (ρ : DensityOperator (EuclideanSpace ℂ (Fin d)))
    (h : Fin d → ℝ) (lam : ℝ) (hfl : ∀ i, lam ≤ h i) :
    lam ≤ energyExp ρ (diagRealOp h) := by
  rw [energyExp_diag]
  have hw := sum_diag_weights ρ
  calc lam = ∑ i, lam * (inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ i)
        (ρ.op (EuclideanSpace.basisFun (Fin d) ℂ i))).re := by
          rw [← Finset.mul_sum, hw, mul_one]
    _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hfl i) (ρ.pos _)

lemma diagonal_weight (p : FinDist (Fin d)) (i : Fin d) :
    (inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ i)
      ((diagonalDensityOperator p).op (EuclideanSpace.basisFun (Fin d) ℂ i))).re = p.prob i := by
  rw [diagonalDensityOperator_op, diagonalOp_eq_diagRealOp, diagRealOp_basisFun, inner_smul_right]
  simp

theorem energyExp_diagonal (p : FinDist (Fin d)) (h : Fin d → ℝ) :
    energyExp (diagonalDensityOperator p) (diagRealOp h) = ∑ i, p.prob i * h i := by
  rw [energyExp_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_weight, mul_comm]

example : energyExp mixedQubit (diagRealOp ![1, 3]) = 2 := by
  rw [mixedQubit_eq_diagonal, energyExp_diagonal, Fin.sum_univ_two]
  simp only [uniformTwo_prob, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

example (ρ : DensityOperator (EuclideanSpace ℂ (Fin 2))) :
    1 ≤ energyExp ρ (diagRealOp ![1, 3]) := by
  apply energy_floor_diag
  intro i
  fin_cases i <;> norm_num

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.diagonalOp_eq_diagRealOp
assert_no_sorry QuantumDarwinism.energyExp_diag
assert_no_sorry QuantumDarwinism.sum_diag_weights
assert_no_sorry QuantumDarwinism.energy_floor_diag
assert_no_sorry QuantumDarwinism.diagonal_weight
assert_no_sorry QuantumDarwinism.energyExp_diagonal
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel energyExp_diag
assert_pure_kernel sum_diag_weights
assert_pure_kernel energy_floor_diag
assert_pure_kernel energyExp_diagonal
end PhysProof.QuantumDarwinism
