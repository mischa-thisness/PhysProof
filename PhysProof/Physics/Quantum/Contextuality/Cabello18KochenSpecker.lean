import PhysProof.QuantumInfo.MState

/-! Cabello-Estebaranz-Garcia-Alcaine 18-Vector Kochen-Specker Theorem — Rules out noncontextual pre-assigned 0/1 ray answers in R^4 independent of context; does not rule out contextual hidden-variable models. -/

open scoped BigOperators ComplexOrder Matrix

namespace PhysProof.Quantum.Contextuality.Cabello18

def rayInt (i : Fin 18) : Fin 4 → ℤ :=
  match i.val with
  | 0 => ![0, 0, 0, 1]
  | 1 => ![0, 0, 1, 0]
  | 2 => ![1, 1, 0, 0]
  | 3 => ![1, -1, 0, 0]
  | 4 => ![0, 1, 0, 0]
  | 5 => ![1, 0, 1, 0]
  | 6 => ![1, 0, -1, 0]
  | 7 => ![1, -1, 1, -1]
  | 8 => ![1, -1, -1, 1]
  | 9 => ![0, 0, 1, 1]
  | 10 => ![1, 1, 1, 1]
  | 11 => ![0, 1, 0, -1]
  | 12 => ![1, 0, 0, 1]
  | 13 => ![1, 0, 0, -1]
  | 14 => ![0, 1, -1, 0]
  | 15 => ![1, 1, -1, 1]
  | 16 => ![1, 1, 1, -1]
  | _ => ![-1, 1, 1, 1]

def tetrad (b : Fin 9) : Fin 4 → Fin 18 :=
  match b.val with
  | 0 => ![0, 1, 2, 3]
  | 1 => ![0, 4, 5, 6]
  | 2 => ![7, 8, 2, 9]
  | 3 => ![7, 10, 6, 11]
  | 4 => ![1, 4, 12, 13]
  | 5 => ![8, 10, 13, 14]
  | 6 => ![15, 16, 3, 9]
  | 7 => ![15, 17, 5, 11]
  | _ => ![16, 17, 12, 14]

def rayReal (i : Fin 18) : Fin 4 → ℝ :=
  fun a => (rayInt i a : ℝ)

def rayComplex (i : Fin 18) : Fin 4 → ℂ :=
  fun a => (rayInt i a : ℂ)

def rayNormSq (i : Fin 18) : ℝ :=
  rayReal i ⬝ᵥ rayReal i

noncomputable def rayProjector (i : Fin 18) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((rayNormSq i : ℂ)⁻¹) • Matrix.vecMulVec (rayComplex i) (star (rayComplex i))

noncomputable def bornProb (ρ : MState (Fin 4)) (i : Fin 18) : ℝ :=
  (Matrix.trace (ρ.m * rayProjector i)).re

def IsKSColoringOn (S : Finset (Fin 9)) (val : Fin 18 → Bool) : Prop :=
  ∀ b ∈ S, ∃! k : Fin 4, val (tetrad b k) = true

theorem cabello18_no_noncontextual_value_assignment :
    (∀ i : Fin 18, rayReal i ≠ 0 ∧ 0 < rayNormSq i) ∧
    (∀ i j : Fin 18, i ≠ j →
      (∀ c : ℝ, rayReal i ≠ c • rayReal j) ∧ rayProjector i ≠ rayProjector j) ∧
    (∀ i : Fin 18,
      (rayProjector i).IsHermitian ∧
      (rayProjector i).PosSemidef ∧
      rayProjector i * rayProjector i = rayProjector i ∧
      Matrix.trace (rayProjector i) = 1) ∧
    (∀ b : Fin 9,
      Function.Injective (tetrad b) ∧
      (∀ k l : Fin 4, k ≠ l → rayReal (tetrad b k) ⬝ᵥ rayReal (tetrad b l) = 0) ∧
      (∀ k l : Fin 4, k ≠ l → rayProjector (tetrad b k) * rayProjector (tetrad b l) = 0) ∧
      (∑ k : Fin 4, rayProjector (tetrad b k) = 1)) ∧
    (∀ i : Fin 18,
      (Finset.univ.filter (fun b : Fin 9 => ∃ k : Fin 4, tetrad b k = i)).card = 2) ∧
    (¬ ∃ val : Fin 18 → Bool, IsKSColoringOn Finset.univ val) := by
  sorry

theorem cabello18_quantum_completeness_and_controls :
    (∀ (ρ : MState (Fin 4)) (b : Fin 9),
      (∀ k : Fin 4,
        Matrix.trace (ρ.m * rayProjector (tetrad b k)) = (bornProb ρ (tetrad b k) : ℂ) ∧
        0 ≤ bornProb ρ (tetrad b k)) ∧
      ∑ k : Fin 4, bornProb ρ (tetrad b k) = 1) ∧
    (∀ (ψ : Ket (Fin 4)) (b : Fin 9),
      (∀ k : Fin 4,
        star ψ.vec ⬝ᵥ (rayProjector (tetrad b k) *ᵥ ψ.vec) =
          (bornProb (MState.pure ψ) (tetrad b k) : ℂ) ∧
        rayNormSq (tetrad b k) * bornProb (MState.pure ψ) (tetrad b k) =
          ‖star (rayComplex (tetrad b k)) ⬝ᵥ ψ.vec‖ ^ 2) ∧
      ∑ k : Fin 4, star ψ.vec ⬝ᵥ (rayProjector (tetrad b k) *ᵥ ψ.vec) = 1) ∧
    (∀ b₀ : Fin 9, ∃ val : Fin 18 → Bool, IsKSColoringOn (Finset.univ.erase b₀) val) ∧
    (∃ (valCtx : Fin 9 → Fin 18 → Bool) (valBase : Fin 18 → Bool),
      (∀ b : Fin 9, ∃! k : Fin 4, valCtx b (tetrad b k) = true) ∧
      (∀ (b : Fin 9) (i : Fin 18), (b, i) ≠ (5, 8) → valCtx b i = valBase i)) ∧
    (bornProb (MState.pure (Ket.basis 0)) (tetrad 0 0) = 0 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 0 1) = 0 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 0 2) = (1 : ℝ) / 2 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 0 3) = (1 : ℝ) / 2 ∧
      ∑ k : Fin 4, bornProb (MState.pure (Ket.basis 0)) (tetrad 0 k) = 1) ∧
    (bornProb (MState.pure (Ket.basis 0)) (tetrad 1 0) = 0 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 1 1) = 0 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 1 2) = (1 : ℝ) / 2 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 1 3) = (1 : ℝ) / 2 ∧
      ∑ k : Fin 4, bornProb (MState.pure (Ket.basis 0)) (tetrad 1 k) = 1) ∧
    (∀ i : Fin 18, bornProb (MState.uniform : MState (Fin 4)) i = (1 : ℝ) / 4) := by
  sorry

end PhysProof.Quantum.Contextuality.Cabello18
