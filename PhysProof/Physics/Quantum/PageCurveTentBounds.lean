import PhysProof.Physics.Quantum.HaarRandomStatePurity
import PhysProof.QuantumInfo.VonNeumann

/-! Page Curve Tent Bounds — Unitary-invariant mean subsystem von Neumann entropy tent and small-subsystem deficit bounds for finite-dimensional bipartite pure states; no gravity or black-hole dynamics proved. -/

noncomputable section

namespace PhysProof.PageCurveTentBounds

open MeasureTheory PhysProof.HaarRandomStatePurity

theorem haar_average_entropy_tent_bounds.{u} {a b : Type u}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (μ : Measure (Ket (a × b))) [IsProbabilityMeasure μ]
    (hμ : IsUnitaryInvariant μ) :
    0 < Fintype.card a ∧
    0 < Fintype.card b ∧
    0 ≤ ((Fintype.card a : ℝ) ^ 2 - 1) /
      ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) ∧
    Integrable (fun ψ : Ket (a × b) => Sᵥₙ ((MState.pure ψ).traceRight)) μ ∧
    min (Real.log (Fintype.card a : ℝ)) (Real.log (Fintype.card b : ℝ)) - Real.log 2 ≤
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
    ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤
      min (Real.log (Fintype.card a : ℝ)) (Real.log (Fintype.card b : ℝ)) ∧
    Real.log (Fintype.card a : ℝ) -
        Real.log (1 + ((Fintype.card a : ℝ) ^ 2 - 1) /
          ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1)) ≤
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
  sorry

theorem page_tent_witnesses_and_controls :
    (∃ μ : Measure (Ket (Fin 2 × Fin 2)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      Real.log (5 / 4) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2 ∧
      0 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ) ∧
    (∃ μ : Measure (Ket (Fin 2 × Fin 32)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      Real.log 2 - Real.log (1 + 3 / 65) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2 ∧
      Real.log 2 - 46 / 1000 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ) ∧
    (∃ μ : Measure (Ket (Fin 8 × Fin 8)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      Real.log 8 - Real.log 2 ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 8 ∧
      Real.log 2 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ) ∧
    (∃ μ : Measure (Ket (Fin 32 × Fin 2)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      Real.log 2 - Real.log (1 + 3 / 65) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2) ∧
    (∀ (n : ℕ) (μ : Measure (Ket (Fin 1 × Fin n))),
      Integrable (fun ψ : Ket (Fin 1 × Fin n) => Sᵥₙ ((MState.pure ψ).traceRight)) μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ = 0) ∧
    (∀ (m : ℕ) (μ : Measure (Ket (Fin m × Fin 1))),
      Integrable (fun ψ : Ket (Fin m × Fin 1) => Sᵥₙ ((MState.pure ψ).traceRight)) μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ = 0) ∧
    (IsProbabilityMeasure (Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) ∧
      ¬ IsUnitaryInvariant (Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) ∧
      Integrable (fun ψ : Ket (Fin 2 × Fin 2) => Sᵥₙ ((MState.pure ψ).traceRight))
        (Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight)
        ∂(Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) = 0 ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight)
        ∂(Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) < Real.log (5 / 4)) := by
  sorry

end PhysProof.PageCurveTentBounds
