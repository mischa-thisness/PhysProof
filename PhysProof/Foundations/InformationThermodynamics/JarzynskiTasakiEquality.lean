import PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure
import PhysProof.QuantumInfo.Qubit

/-! Quantum Jarzynski–Tasaki Equality — Two-point energy measurement equality, second law, and violation tail bound for finite-dimensional isolated unitary systems; excludes measurement feedback and black-hole horizons. -/

set_option linter.style.longLine false

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open PhysProof.QuantumLandauerErasure

namespace PhysProof.InformationThermodynamics.JarzynskiTasakiEquality

def helmholtzFreeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : HermitianMat α ℂ) : ℝ :=
  -Real.log (partitionFunction β H) / β

def freeEnergyDiff {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H₀ H₁ : HermitianMat α ℂ) : ℝ :=
  helmholtzFreeEnergy β H₁ - helmholtzFreeEnergy β H₀

def eigenKet {α : Type*} [Fintype α] [DecidableEq α] (V : 𝐔[α]) (n : α) : Ket α where
  vec i := V.val i n
  normalized' :=
    Matrix.unitary_col_sum_norm_sq
      (by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V) n

def tpmTransition {α : Type*} [Fintype α] [DecidableEq α]
    (V₀ V₁ : 𝐔[α]) (Φ : CPTPMap α α) (m n : α) : ℝ :=
  (Φ (MState.pure (eigenKet V₀ n))).exp_val (MState.pure (eigenKet V₁ m)).M

def tpmJointProb {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (Φ : CPTPMap α α) (n m : α) : ℝ :=
  (gibbsState β H₀).exp_val (MState.pure (eigenKet V₀ n)).M *
    tpmTransition V₀ V₁ Φ m n

def tpmExpWorkAvg {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (Φ : CPTPMap α α) : ℝ :=
  ∑ n : α, ∑ m : α, tpmJointProb β H₀ V₀ V₁ Φ n m * Real.exp (-β * (E₁ m - E₀ n))

def tpmMeanWork {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (Φ : CPTPMap α α) : ℝ :=
  ∑ n : α, ∑ m : α, tpmJointProb β H₀ V₀ V₁ Φ n m * (E₁ m - E₀ n)

def tpmViolationTailProb {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (Φ : CPTPMap α α) (x : ℝ) : ℝ :=
  open Classical in
  ∑ p ∈ Finset.univ.filter (fun p : α × α => E₁ p.2 - E₀ p.1 ≤ freeEnergyDiff β H₀ H₁ - x),
    tpmJointProb β H₀ V₀ V₁ Φ p.1 p.2

def tpmStrictViolationProb {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (Φ : CPTPMap α α) : ℝ :=
  open Classical in
  ∑ p ∈ Finset.univ.filter (fun p : α × α => E₁ p.2 - E₀ p.1 < freeEnergyDiff β H₀ H₁),
    tpmJointProb β H₀ V₀ V₁ Φ p.1 p.2

def twoLevelFinalH : HermitianMat (Fin 2) ℂ :=
  HermitianMat.diagonal ℂ ![0, 2]

def groundResetChannel : CPTPMap (Fin 2) (Fin 2) :=
  CPTPMap.replacement (MState.pure (Ket.basis (0 : Fin 2)))

theorem jarzynski_tasaki_equality_second_law_and_tail
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (hβ : 0 < β)
    (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (hH₀ : H₀ = (HermitianMat.diagonal ℂ E₀).conj V₀.val)
    (hH₁ : H₁ = (HermitianMat.diagonal ℂ E₁).conj V₁.val)
    (U : 𝐔[α]) :
    0 < partitionFunction β H₀ ∧
    (∀ n m : α,
      tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m =
        (Real.exp (-β * E₀ n) / partitionFunction β H₀) *
          ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2) ∧
    (∑ n : α, ∑ m : α, tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m = 1) ∧
    tpmExpWorkAvg β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
      partitionFunction β H₁ / partitionFunction β H₀ ∧
    tpmExpWorkAvg β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
      Real.exp (-β * freeEnergyDiff β H₀ H₁) ∧
    tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
      ((gibbsState β H₀).U_conj U).exp_val H₁ - (gibbsState β H₀).exp_val H₀ ∧
    freeEnergyDiff β H₀ H₁ ≤ tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) ∧
    (∀ x : ℝ,
      tpmViolationTailProb β H₀ H₁ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) x ≤
        Real.exp (-β * x)) := by
  sorry

theorem jarzynski_two_level_witness_and_controls :
    0 < partitionFunction 1 qubitHamiltonian ∧
    qubitHamiltonian = (HermitianMat.diagonal ℂ ![0, 1]).conj (1 : 𝐔[Fin 2]).val ∧
    twoLevelFinalH = (HermitianMat.diagonal ℂ ![0, 2]).conj (1 : 𝐔[Fin 2]).val ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] (CPTPMap.ofUnitary Qubit.H) =
      partitionFunction 1 twoLevelFinalH / partitionFunction 1 qubitHamiltonian ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] (CPTPMap.ofUnitary Qubit.H) =
      Real.exp (-1 * freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH) ∧
    freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH <
      tpmMeanWork 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] (CPTPMap.ofUnitary Qubit.H) ∧
    tpmStrictViolationProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) = 1 / 2 ∧
    0 < tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) (1 / 2) ∧
    tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) (1 / 2) < Real.exp (-1 * (1 / 2 : ℝ)) ∧
    (∀ U : 𝐔[Fin 2], groundResetChannel ≠ CPTPMap.ofUnitary U) ∧
    groundResetChannel.map 1 ≠ 1 ∧
    (∑ n : Fin 2, ∑ m : Fin 2,
      tpmJointProb 1 qubitHamiltonian 1 1 groundResetChannel n m = 1) ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel =
      2 / partitionFunction 1 qubitHamiltonian ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel ≠
      partitionFunction 1 twoLevelFinalH / partitionFunction 1 qubitHamiltonian ∧
    tpmMeanWork 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel <
      freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH ∧
    Real.exp (-1 * (1 / 10 : ℝ)) <
      tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        groundResetChannel (1 / 10) := by
  sorry

end PhysProof.InformationThermodynamics.JarzynskiTasakiEquality
