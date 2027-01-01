module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.MathematicalPhysics.NewtonianGravity.Five.NewtonianEntanglement
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Quantum Newtonian N-Body Bridge — 6-body entanglement divergence and semiclassical escape. -/

public section

namespace PhysProof.Gravity.SixBodyGravitationalEntanglement

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

theorem six_body_gravitational_entanglement_divergence :
    let m := fun _ : Fin 6 => (1 / 6 : ℝ)
    let g := Measure.pi fun _ : Fin 6 => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))
    let scale := fun x : Fin 6 → EuclideanSpace ℝ (Fin 3) =>
      (WithLp.toLp 2 (fun i => √(1 / 6 : ℝ) • x i) :
        OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3)
    let gaussianLimit := fun ψ : ℝ →
        OAI.MathematicalPhysics.NewtonianEntanglement.Wave
          (OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3) =>
      ∃ (μ : ProbabilityMeasure
            (OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3 ×
              OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3))
          (ρ : ℝ → ProbabilityMeasure
            (OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3 ×
              OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3)),
        μ.toMeasure = (g.prod g).map (Prod.map scale scale) ∧
        (∀ h > 0, (ρ h).toMeasure =
          OAI.MathematicalPhysics.NewtonianEntanglement.husimi h
            (fun i => if i = 0 then ψ h else 0)) ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 μ)
    ∃ U : ℝ → ℝ →
        OAI.MathematicalPhysics.NewtonianEntanglement.Wave
          (OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3) ≃ₗᵢ[ℂ]
        OAI.MathematicalPhysics.NewtonianEntanglement.Wave
          (OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3),
      (∀ h > 0, OAI.MathematicalPhysics.NewtonianEntanglement.Schrodinger
        (OAI.MathematicalPhysics.NewtonianEntanglement.potential m) h (U h)) ∧
      (∃ (u : ℝ → Fin 6 →
            OAI.MathematicalPhysics.NewtonianEntanglement.Wave (EuclideanSpace ℝ (Fin 3)))
          (ψ : ℝ → OAI.MathematicalPhysics.NewtonianEntanglement.Wave
            (OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3)),
        (∀ h i, ‖u h i‖ = 1) ∧
        (∀ h, ‖ψ h‖ = 1 ∧ ψ h =ᵐ[volume] fun x => ∏ i, u h i (x i)) ∧
        gaussianLimit ψ ∧
        ∀ S h, OAI.MathematicalPhysics.NewtonianEntanglement.entanglement S (ψ h) = 0) ∧
      ∀ ψ : ℝ → OAI.MathematicalPhysics.NewtonianEntanglement.Wave
          (OAI.MathematicalPhysics.NewtonianEntanglement.Lab 6 3),
        (∀ h, ‖ψ h‖ = 1) → gaussianLimit ψ →
        ∀ J : Set ℝ, IsCompact J → 0 ∉ J →
          ∀ M : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ S : Set (Fin 6),
            S.Nonempty → Sᶜ.Nonempty →
            ENNReal.ofReal M ≤
              OAI.MathematicalPhysics.NewtonianEntanglement.entanglement S (U h t (ψ h)) :=
  OAI.MathematicalPhysics.NewtonianEntanglement.sixBodyEntanglement

theorem semiclassical_newtonian_escape_limit {n d : ℕ}
    (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ U : ℝ → ℝ →
        OAI.MathematicalPhysics.NewtonianQuantum.Wave
          (OAI.MathematicalPhysics.NewtonianQuantum.Lab n d) ≃ₗᵢ[ℂ]
        OAI.MathematicalPhysics.NewtonianQuantum.Wave
          (OAI.MathematicalPhysics.NewtonianQuantum.Lab n d),
      (∀ h > 0, OAI.MathematicalPhysics.NewtonianQuantum.Schrodinger
        (OAI.MathematicalPhysics.NewtonianQuantum.potential m) h (U h)) ∧
      ∀ (μ : ProbabilityMeasure
          (OAI.MathematicalPhysics.NewtonianQuantum.Lab n d ×
            OAI.MathematicalPhysics.NewtonianQuantum.Lab n d)),
        μ.toMeasure ≪ volume →
      ∀ (ψ : ℝ → ℕ →
          OAI.MathematicalPhysics.NewtonianQuantum.Wave
            (OAI.MathematicalPhysics.NewtonianQuantum.Lab n d)),
        (∀ h, HasSum (fun i => ‖ψ h i‖ ^ 2) 1) →
      ∀ μ₀ : ℝ → ProbabilityMeasure
          (OAI.MathematicalPhysics.NewtonianQuantum.Lab n d ×
            OAI.MathematicalPhysics.NewtonianQuantum.Lab n d),
        (∀ h > 0, (μ₀ h).toMeasure =
          OAI.MathematicalPhysics.NewtonianQuantum.husimi h (ψ h)) →
        Tendsto μ₀ (𝓝[>] 0) (𝓝 μ) → ∀ t : ℝ, 0 < t →
        let detect := fun r h : ℝ =>
          (OAI.MathematicalPhysics.NewtonianQuantum.husimi h
            (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal
        let classical := fun r =>
          μ (OAI.MathematicalPhysics.NewtonianQuantum.reaches m t (Metric.ball 0 r))
        let survival :=
          μ (OAI.MathematicalPhysics.NewtonianQuantum.reaches m t univ)
        (∀ r, Tendsto (detect r) (𝓝[>] 0) (𝓝 (classical r))) ∧
        Tendsto classical atTop (𝓝 survival) ∧
        (∀ h > 0, Tendsto (fun r => detect r h) atTop (𝓝 1)) ∧
        (volume ≪ μ.toMeasure → (survival ≠ 1 ↔ 6 ≤ n)) :=
  OAI.MathematicalPhysics.NewtonianQuantum.semiclassicalEscape hn hd m hm

assert_pure_kernel six_body_gravitational_entanglement_divergence
assert_pure_kernel semiclassical_newtonian_escape_limit
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Gravity.SixBodyGravitationalEntanglement

end
