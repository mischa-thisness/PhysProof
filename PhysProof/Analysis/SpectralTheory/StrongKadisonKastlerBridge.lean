import Mathlib.Util.AssertNoSorry
import OAI.Analysis.KadisonKastler.UnconditionalStability
import PhysProof.Util.AssertPureKernel

/-! Universal Strong Kadison-Kastler Stability Bridge — Uniform norm-perturbation stability with unitary near-conjugacy across all complex Hilbert spaces and unital von Neumann algebras. -/

namespace PhysProof.Analysis.SpectralTheory.StrongKadisonKastler

noncomputable section

universe u

theorem universal_strong_kadison_kastler_stability :
    OAI.KadisonKastler.UniversalStrongStability.{u} :=
  OAI.KadisonKastler.universal_strong_stability.{u}

assert_no_sorry universal_strong_kadison_kastler_stability
assert_pure_kernel universal_strong_kadison_kastler_stability

end

end PhysProof.Analysis.SpectralTheory.StrongKadisonKastler
