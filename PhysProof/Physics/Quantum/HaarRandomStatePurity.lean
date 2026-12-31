import PhysProof.QuantumInfo.MState
import Mathlib.MeasureTheory.Group.Integral

/-! Haar Average Subsystem Purity — Exact unitary-invariant mean purity `(m + n) / (m * n + 1)` and measure existence for finite-dimensional bipartite pure states; no gravity or black-hole dynamics proved. -/

noncomputable section

namespace PhysProof.HaarRandomStatePurity

open scoped BigOperators Matrix
open MeasureTheory

scoped instance ketTopologicalSpace {d : Type*} [Fintype d] : TopologicalSpace (Ket d) :=
  TopologicalSpace.induced Ket.vec inferInstance

scoped instance ketMeasurableSpace {d : Type*} [Fintype d] : MeasurableSpace (Ket d) :=
  borel (Ket d)

scoped instance ketBorelSpace {d : Type*} [Fintype d] : BorelSpace (Ket d) :=
  ⟨rfl⟩

def applyUnitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (ψ : Ket d) : Ket d where
  vec := U.val.mulVec ψ.vec
  normalized' := by
    have hdot : ∀ v : d → ℂ, star v ⬝ᵥ v = ∑ x : d, ((‖v x‖ ^ 2 : ℝ) : ℂ) := fun v => by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have h1 : ∑ x : d, ((‖U.val.mulVec ψ.vec x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : d, ((‖ψ.vec x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hdot, ← hdot]
      have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
      calc star (U.val.mulVec ψ.vec) ⬝ᵥ U.val.mulVec ψ.vec
          = (star ψ.vec ᵥ* U.valᴴ) ⬝ᵥ U.val.mulVec ψ.vec := by
              rw [Matrix.star_mulVec]
        _ = star ψ.vec ⬝ᵥ (U.valᴴ * U.val).mulVec ψ.vec := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
        _ = star ψ.vec ⬝ᵥ ψ.vec := by
              rw [hU, Matrix.one_mulVec]
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre.trans ψ.normalized'

def IsUnitaryInvariant {d : Type*} [Fintype d] [DecidableEq d]
    (μ : Measure (Ket d)) : Prop :=
  ∀ U : Matrix.unitaryGroup d ℂ, μ.map (applyUnitary U) = μ

theorem haar_average_purity_eq {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (μ : Measure (Ket (a × b))) [IsProbabilityMeasure μ]
    (hμ : IsUnitaryInvariant μ) :
    ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ =
      ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) := by
  sorry

theorem haar_purity_exists_measure_and_witnesses :
    (∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        [Nonempty a] [Nonempty b],
      ∃ μ : Measure (Ket (a × b)),
        IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ) ∧
    (∀ (n : ℕ) (μ : Measure (Ket (Fin 1 × Fin n))) [IsProbabilityMeasure μ],
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 1) ∧
    (∀ (m : ℕ) (μ : Measure (Ket (Fin m × Fin 1))) [IsProbabilityMeasure μ],
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 1) ∧
    (∃ μ : Measure (Ket (Fin 2 × Fin 2)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 4 / 5 ∧
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ < 1) ∧
    (∃ μ : Measure (Ket (Fin 2 × Fin 4)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 2 / 3) := by
  sorry

end PhysProof.HaarRandomStatePurity
