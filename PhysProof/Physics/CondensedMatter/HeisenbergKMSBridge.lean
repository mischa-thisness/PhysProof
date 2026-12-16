import Mathlib.Util.AssertNoSorry
import OAI.MathematicalPhysics.Heisenberg.Main
import PhysProof.Util.AssertPureKernel

/-! 3D Quantum Heisenberg Ferromagnet KMS Bridge — Convergent Heisenberg dynamics and low-temperature translation-invariant ordered KMS states with spontaneous magnetization. -/

namespace PhysProof.Physics.CondensedMatter.HeisenbergKMS

noncomputable section

theorem spontaneous_magnetization (d ℓ : ℕ) (hd : 3 ≤ d) (hℓ : 1 ≤ ℓ) :
    OAI.Heisenberg.DynamicsConverges d ℓ ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∃ ω : OAI.Heisenberg.State d ℓ,
          OAI.Heisenberg.TranslationInvariant ω ∧
          OAI.Heisenberg.IsKMS β ω ∧
          (ω.functional (OAI.Heisenberg.spinZ d ℓ 0)).im = 0 ∧
          (ℓ : ℝ) / 8 ≤ (ω.functional (OAI.Heisenberg.spinZ d ℓ 0)).re :=
  OAI.Heisenberg.spontaneous_magnetization d ℓ hd hℓ

assert_no_sorry spontaneous_magnetization
assert_pure_kernel spontaneous_magnetization

end

end PhysProof.Physics.CondensedMatter.HeisenbergKMS
