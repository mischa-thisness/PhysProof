import Mathlib.Util.AssertNoSorry
import OAI.Probability.RadialTransition.Main
import PhysProof.Util.AssertPureKernel

/-! Radial Pair-Potential Phase Transition Bridge — Continuous algebraically decaying stable pair potential exhibiting a strict canonical free-energy temperature corner. -/

namespace PhysProof.Physics.CondensedMatter.RadialTransition

noncomputable section

open Set

theorem radial_pair_potential_phase_transition :
    ∃ (p : ℝ) (φ : OAI.RadialTransition.Potential) (B C : ℝ) (f : ℝ → ℝ) (βc : ℝ),
      0 < p ∧ OAI.RadialTransition.IsPackingDensity p ∧
      OAI.RadialTransition.IsBoundedPotential φ ∧ Continuous φ ∧
      0 < B ∧ 0 < C ∧
      OAI.RadialTransition.StableWith φ B ∧
      OAI.RadialTransition.AlgebraicDecayWith φ C ∧
      OAI.RadialTransition.IsCanonicalFreeEnergy φ (5 * p / 3) f ∧
      βc ∈ Icc (7 / 8 : ℝ) (9 / 8) ∧
      OAI.RadialTransition.StrictTemperatureCorner f βc :=
  OAI.RadialTransition.main

assert_no_sorry radial_pair_potential_phase_transition
assert_pure_kernel radial_pair_potential_phase_transition

end

end PhysProof.Physics.CondensedMatter.RadialTransition
