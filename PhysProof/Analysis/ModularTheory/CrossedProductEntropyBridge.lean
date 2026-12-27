import PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PhysProof.Util.AssertPureKernel

/-! Modular Crossed-Product Generalized Entropy Bridge — Gibbs variational principle for matrices, `S_vN(ρ) - β ⟨H⟩_ρ`, with its relative-entropy deficit. No crossed product is built. -/

namespace PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge

open scoped RealInnerProductSpace Matrix ComplexOrder MatrixOrder
open PhysProof.QuantumLandauerErasure
open PhysProof.QuantumDarwinism

noncomputable section

def generalizedEntropy {d : Type*} [Fintype d] [DecidableEq d]
    (β : ℝ) (H : HermitianMat d ℂ) (ρ : MState d) : ℝ :=
  Sᵥₙ ρ - β * ρ.exp_val H

def freeEnergyFunctional {d : Type*} [Fintype d] [DecidableEq d]
    (β : ℝ) (H : HermitianMat d ℂ) (ρ : MState d) : ℝ :=
  β * ρ.exp_val H - Sᵥₙ ρ

theorem generalizedEntropy_neg_freeEnergy {d : Type*} [Fintype d] [DecidableEq d]
    (β : ℝ) (H : HermitianMat d ℂ) (ρ : MState d) :
    generalizedEntropy β H ρ = -freeEnergyFunctional β H ρ := by
  unfold generalizedEntropy freeEnergyFunctional
  ring

theorem witten_clpw_generalized_entropy_deficit
    {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (H : HermitianMat d ℂ) (ρ : MState d) :
    let σ := gibbsState β H
    generalizedEntropy β H σ - generalizedEntropy β H ρ =
      ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
  intro σ
  have hflux := gibbs_log_flux β H ρ
  have hSρ : Sᵥₙ ρ = -⟪ρ.M, ρ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  have hSσ : Sᵥₙ σ = -⟪σ.M, σ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  have h1 : ⟪ρ.M - σ.M, -σ.M.log⟫ = ⟪σ.M, σ.M.log⟫ - ⟪ρ.M, σ.M.log⟫ := by
    rw [HermitianMat.inner_sub_right, HermitianMat.inner_neg_right,
      HermitianMat.inner_neg_right]
    ring
  rw [h1] at hflux
  unfold generalizedEntropy
  rw [HermitianMat.inner_sub_left, hSρ, hSσ]
  linarith

theorem modular_gibbs_maximizes_generalized_entropy
    {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (H : HermitianMat d ℂ) (ρ : MState d) :
    let σ := gibbsState β H
    generalizedEntropy β H ρ ≤ generalizedEntropy β H σ ∧
    (generalizedEntropy β H ρ = generalizedEntropy β H σ ↔ ρ = σ) := by
  intro σ
  have hdef := witten_clpw_generalized_entropy_deficit β H ρ
  have hker : σ.M.ker ≤ ρ.M.ker := by
    rw [gibbsState_ker β H]
    exact bot_le
  have hnn : 0 ≤ ⟪ρ.M, ρ.M.log - σ.M.log⟫ :=
    SpectrumBroadcastQuantumCriterion.relative_inner_nonneg ρ σ hker
  have heq0 : ⟪ρ.M, ρ.M.log - σ.M.log⟫ = 0 ↔ ρ = σ :=
    SpectrumBroadcastQuantumCriterion.relative_inner_eq_zero_iff ρ σ hker
  refine ⟨by linarith, ?_⟩
  rw [← heq0, ← hdef]
  constructor <;> intro h <;> linarith

theorem crossed_product_trace_shift_invariance
    {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (β c : ℝ) (H : HermitianMat d ℂ) (ρ σ : MState d) :
    generalizedEntropy β (H + c • (1 : HermitianMat d ℂ)) σ -
      generalizedEntropy β (H + c • (1 : HermitianMat d ℂ)) ρ =
    generalizedEntropy β H σ - generalizedEntropy β H ρ := by
  unfold generalizedEntropy MState.exp_val
  rw [HermitianMat.inner_add_right, HermitianMat.inner_add_right,
    HermitianMat.inner_smul_right, HermitianMat.inner_smul_right]
  have hρ : ⟪ρ.M, (1 : HermitianMat d ℂ)⟫ = 1 := by
    rw [HermitianMat.inner_one, ρ.tr]
  have hσ : ⟪σ.M, (1 : HermitianMat d ℂ)⟫ = 1 := by
    rw [HermitianMat.inner_one, σ.tr]
  rw [hρ, hσ]
  ring

theorem non_modular_uniform_qubit_strict_generalized_entropy_drop :
    let H := qubitHamiltonian
    let σ := gibbsState 1 H
    let ρ : MState (Fin 2) := MState.uniform
    generalizedEntropy 1 H ρ < generalizedEntropy 1 H σ := by
  intro H σ ρ
  obtain ⟨hle, hiff⟩ := modular_gibbs_maximizes_generalized_entropy 1 H ρ
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have hρσ : ρ = σ := hiff.mp heq
  have hM : ρ.M.mat = σ.M.mat := congrArg (fun s : MState (Fin 2) => s.M.mat) hρσ
  have h00 := congrFun₂ hM 0 0
  have h11 := congrFun₂ hM 1 1
  rw [uniform_M_eq, gibbs_qubit_M] at h00 h11
  simp only [HermitianMat.mat_smul, HermitianMat.mat_one, HermitianMat.diagonal_mat,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, Real.exp_zero,
    neg_mul, one_mul] at h00 h11
  have hre0 := congrArg Complex.re h00
  have hre1 := congrArg Complex.re h11
  simp only [Complex.ofReal_re] at hre0 hre1
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hZ : 0 < partitionFunction 1 qubitHamiltonian := partitionFunction_pos 1 qubitHamiltonian
  have hZne : (partitionFunction 1 qubitHamiltonian)⁻¹ ≠ 0 := inv_ne_zero hZ.ne'
  nlinarith [mul_lt_mul_of_pos_left hexp (inv_pos.mpr hZ)]

assert_pure_kernel generalizedEntropy_neg_freeEnergy
assert_pure_kernel witten_clpw_generalized_entropy_deficit
assert_pure_kernel modular_gibbs_maximizes_generalized_entropy
assert_pure_kernel crossed_product_trace_shift_invariance
assert_pure_kernel non_modular_uniform_qubit_strict_generalized_entropy_drop

end

end PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge
