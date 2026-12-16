import Mathlib.Util.AssertNoSorry
import OAI.Dynamics.MultipleMixing.Main
import PhysProof.Util.AssertPureKernel

/-! Rokhlin Multiple Mixing Bridge — Strong mixing implies mixing of all finite orders `k ≥ 3` for probability-preserving measurable automorphisms. -/

namespace PhysProof.Analysis.Measure.RokhlinMixing

noncomputable section

open MeasureTheory

theorem mixing_all_finite_orders {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (h_pres : MeasurePreserving T μ μ) (h_mix : OAI.Rokhlin.IsMixing μ T) :
    ∀ k : ℕ, 3 ≤ k → OAI.Rokhlin.MixingOfOrder μ T k :=
  OAI.Rokhlin.mixing_all_finite_orders μ T h_pres h_mix

assert_no_sorry mixing_all_finite_orders
assert_pure_kernel mixing_all_finite_orders

end

end PhysProof.Analysis.Measure.RokhlinMixing
