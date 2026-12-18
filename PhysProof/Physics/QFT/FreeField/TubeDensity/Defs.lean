import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Defs — Shared definitions for the Gaussian-transmutation route to `OneParticleTubeDensity`. No analysis here. -/

noncomputable section
open MeasureTheory

namespace PhysProof.TubeDensity

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def GaussianTransmutation (κ : ℝ) (u : ℝ → E3 → ℝ) : Prop :=
  ∀ (t : ℝ) (c : E3) (l : ℝ), 0 < l →
    ∫ x : E3, Real.exp (-l * ‖x - c‖ ^ 2) * u t x =
      (Real.pi / l) * Real.exp (κ / l) * ∫ τ : ℝ, Real.exp (-l * τ ^ 2) * u (t + τ) c

end PhysProof.TubeDensity
