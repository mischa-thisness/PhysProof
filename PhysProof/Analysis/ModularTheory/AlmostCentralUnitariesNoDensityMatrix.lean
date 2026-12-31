import PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix

/-! Almost-Central Unitaries Obstruct Density Matrices — Almost-central isometries weakly approaching c with ‖c‖ < 1 rule out density-operator models on B(K); does not build double-cone unitaries or prove infinite entropy. -/

namespace PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix

open Filter Topology
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix

noncomputable section

universe u w

theorem no_density_operator_of_almost_central_unitaries
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (c : ℂ) (hc : ‖c‖ < 1)
    (x : ℕ → H →L[ℂ] H) (hx_mem : ∀ n, x n ∈ M) (hx_iso : ∀ n, star (x n) * x n = 1)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hcomm : ∀ (n : ℕ) (y : H →L[ℂ] H), y ∈ M →
      ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖)
    (hweak : ∀ y : H →L[ℂ] H, y ∈ M →
      Tendsto (fun n => inner ℂ Ω ((x n * y) Ω)) atTop (𝓝 (c * inner ℂ Ω (y Ω)))) :
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : M ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ a : M,
          inner ℂ Ω ((a : H →L[ℂ] H) Ω) = operatorTrace (ρ.op * π a) := by
  sorry

theorem almost_central_unitaries_witnesses_and_controls :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (c : ℂ)
        (x : ℕ → H →L[ℂ] H) (ε : ℕ → ℝ),
        ‖Ω‖ = 1 ∧
        (∃ a b : H →L[ℂ] H, a ∈ M ∧ b ∈ M ∧ a * b ≠ b * a) ∧
        c ≠ 0 ∧ ‖c‖ < 1 ∧
        (∀ n, x n ∈ M ∧ star (x n) * x n = 1 ∧ x n * star (x n) = 1) ∧
        Tendsto ε atTop (𝓝 0) ∧
        (∀ (n : ℕ) (y : H →L[ℂ] H), y ∈ M →
          ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖) ∧
        (∀ n, ∃ y : H →L[ℂ] H, y ∈ M ∧ inner ℂ Ω ((x n * y - y * x n) Ω) ≠ 0) ∧
        (∀ u v : H, Tendsto (fun n => inner ℂ u (x n v)) atTop (𝓝 (c * inner ℂ u v))) ∧
        (∀ y : H →L[ℂ] H, y ∈ M →
          Tendsto (fun n => inner ℂ Ω ((x n * y) Ω)) atTop (𝓝 (c * inner ℂ Ω (y Ω))))) ∧
    (∃ (x : ℕ → HS (Fin 2) →L[ℂ] HS (Fin 2)) (c : ℂ) (ε : ℕ → ℝ)
        (ρ : DensityOperatorOn (EuclideanSpace ℂ (Fin 2)))
        (π : twoLevelModularData.M.toStarSubalgebra ≃⋆ₐ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        ‖c‖ = 1 ∧
        (∀ n, x n ∈ twoLevelModularData.M.toStarSubalgebra ∧
          star (x n) * x n = 1 ∧ x n * star (x n) = 1) ∧
        Tendsto ε atTop (𝓝 0) ∧
        (∀ (n : ℕ) (y : HS (Fin 2) →L[ℂ] HS (Fin 2)),
          y ∈ twoLevelModularData.M.toStarSubalgebra →
          ‖inner ℂ twoLevelModularData.xi
            ((x n * y - y * x n) twoLevelModularData.xi)‖ ≤ ε n * ‖y‖) ∧
        (∀ y : HS (Fin 2) →L[ℂ] HS (Fin 2),
          y ∈ twoLevelModularData.M.toStarSubalgebra →
          Tendsto (fun n => inner ℂ twoLevelModularData.xi
            ((x n * y) twoLevelModularData.xi))
            atTop (𝓝 (c * inner ℂ twoLevelModularData.xi (y twoLevelModularData.xi)))) ∧
        (∀ a : twoLevelModularData.M.toStarSubalgebra,
          inner ℂ twoLevelModularData.xi
            ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) twoLevelModularData.xi) =
            operatorTrace (ρ.op * π a))) ∧
    (∃ (x : ℕ → HS (Fin 2) →L[ℂ] HS (Fin 2)) (c : ℂ) (ε : ℕ → ℝ)
        (ρ : DensityOperatorOn (EuclideanSpace ℂ (Fin 2)))
        (π : twoLevelModularData.M.toStarSubalgebra ≃⋆ₐ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        c ≠ 0 ∧ ‖c‖ < 1 ∧
        (∀ n, x n ∈ twoLevelModularData.M.toStarSubalgebra ∧
          star (x n) * x n ≠ 1) ∧
        Tendsto ε atTop (𝓝 0) ∧
        (∀ (n : ℕ) (y : HS (Fin 2) →L[ℂ] HS (Fin 2)),
          y ∈ twoLevelModularData.M.toStarSubalgebra →
          ‖inner ℂ twoLevelModularData.xi
            ((x n * y - y * x n) twoLevelModularData.xi)‖ ≤ ε n * ‖y‖) ∧
        (∀ y : HS (Fin 2) →L[ℂ] HS (Fin 2),
          y ∈ twoLevelModularData.M.toStarSubalgebra →
          Tendsto (fun n => inner ℂ twoLevelModularData.xi
            ((x n * y) twoLevelModularData.xi))
            atTop (𝓝 (c * inner ℂ twoLevelModularData.xi (y twoLevelModularData.xi)))) ∧
        (∀ a : twoLevelModularData.M.toStarSubalgebra,
          inner ℂ twoLevelModularData.xi
            ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) twoLevelModularData.xi) =
            operatorTrace (ρ.op * π a))) ∧
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (c : ℂ)
        (x : ℕ → H →L[ℂ] H) (ρ : DensityOperatorOn H) (π : M ≃⋆ₐ[ℂ] (H →L[ℂ] H)),
        ‖Ω‖ = 1 ∧ ‖c‖ < 1 ∧
        (∀ n, x n ∈ M ∧ star (x n) * x n = 1 ∧ x n * star (x n) = 1) ∧
        (∀ u v : H, Tendsto (fun n => inner ℂ u (x n v)) atTop (𝓝 (c * inner ℂ u v))) ∧
        (∀ y : H →L[ℂ] H, y ∈ M →
          Tendsto (fun n => inner ℂ Ω ((x n * y) Ω)) atTop (𝓝 (c * inner ℂ Ω (y Ω)))) ∧
        (¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ (n : ℕ) (y : H →L[ℂ] H), y ∈ M →
            ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖) ∧
        (∀ a : M, inner ℂ Ω ((a : H →L[ℂ] H) Ω) = operatorTrace (ρ.op * π a))) := by
  sorry

end

end PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix
