module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.MathematicalPhysics.Boltzmann.Main
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Periodic Hard-Sphere Boltzmann Nonuniqueness Bridge — Distinct admissible global renormalized solutions with strong early L1 continuity from a single bounded-velocity initial datum. -/

public section


namespace PhysProof.Physics.Classical.BoltzmannNonuniqueness

open MeasureTheory

noncomputable section

theorem periodic_hard_sphere_boltzmann_nonuniqueness :
    ∃ f₀ : OAI.BoltzmannNonuniqueness.Density,
      OAI.BoltzmannNonuniqueness.BoundedVelocitySupport f₀ ∧
      ∃ (F G : OAI.BoltzmannNonuniqueness.Evolution) (T : ℝ),
        OAI.BoltzmannNonuniqueness.AdmissibleGlobal f₀ F ∧
        OAI.BoltzmannNonuniqueness.AdmissibleGlobal f₀ G ∧
        OAI.BoltzmannNonuniqueness.StrongEarly T F ∧
        OAI.BoltzmannNonuniqueness.StrongEarly T G ∧
        ∃ t ∈ Set.Icc 0 T, ¬ (F t =ᵐ[volume] G t) :=
  OAI.BoltzmannNonuniqueness.nonuniqueness

assert_no_sorry periodic_hard_sphere_boltzmann_nonuniqueness
assert_pure_kernel periodic_hard_sphere_boltzmann_nonuniqueness
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Physics.Classical.BoltzmannNonuniqueness

end
