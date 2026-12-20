module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Analysis.HardSphere.Main
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! 3D Hard-Sphere Bose-Einstein Condensation Bridge — Macroscopic periodic-torus ground-state condensation for all existing pure, mixed, and normalized-projection ground states of the 3D dilute hard-sphere Bose gas. -/

public section


namespace PhysProof.Physics.CondensedMatter.HardSphereBEC

open Filter
open scoped Topology

noncomputable section

theorem hard_sphere_condensation_all_ground_states :
    ∃ ε₀ c₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧
    ∀ (a ρ : ℝ) (ha : 0 < a), 0 < ρ → ρ * a ^ 3 < ε₀ →
    ∀ (N : ℕ → ℕ) (L : ℕ → OAI.HardSphere.Length) (hN : ∀ k, 0 < N k),
      Tendsto N atTop atTop → Tendsto (fun k ↦ (L k).val) atTop atTop →
      Tendsto (fun k ↦ (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
      (∀ Ψ : (k : ℕ) → OAI.HardSphere.Jet (N k) (L k),
        (∀ k, OAI.HardSphere.IsGroundVector (N k) (L k) a (Ψ k)) →
        c₀ ≤ liminf (fun k ↦ OAI.HardSphere.occupation (hN k) (Ψ k).1) atTop) ∧
      (∀ T : (k : ℕ) → OAI.HardSphere.Density.Operator (OAI.HardSphere.ScalarL2 (N k) (L k)),
        (∀ k, OAI.HardSphere.GroundSupported a (T k)) →
        c₀ ≤ liminf (fun k ↦ OAI.HardSphere.mixedOccupation (hN k) (T k)) atTop) ∧
      (∀ hG : ∀ k, OAI.HardSphere.groundSpace (N k) (L k) a ≠ ⊥,
        c₀ ≤ liminf (fun k ↦ OAI.HardSphere.mixedOccupation (hN k)
          (OAI.HardSphere.normalizedGroundProjection (N k) (L k) a ha (hG k))) atTop) :=
  OAI.HardSphere.condensation_all_ground_states

assert_no_sorry hard_sphere_condensation_all_ground_states
assert_pure_kernel hard_sphere_condensation_all_ground_states
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Physics.CondensedMatter.HardSphereBEC

end
