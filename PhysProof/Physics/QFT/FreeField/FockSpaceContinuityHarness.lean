import PhysProof.Mathlib.HilbertTensorProduct
import PhysProof.Physics.QFT.FreeField.FockSpace
import Mathlib.Util.AssertNoSorry

/-! FockSpace Continuity Harness — Step 1+2 of the FockSpace refactor. The boundedness theorems and CLM upgrades live in FockSpace.lean since (Commit 2 of prop-2026-04-25-003) so. -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof
namespace BoseFockSpace

open PhysProof.Mathlib

universe u

variable (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

section Tests

example (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    (f : h) (n : ℕ) :
    BosonNParticleSpaceAlg h n →L[ℂ] BosonNParticleSpaceAlg h (n + 1) :=
  creationComponentL h f n

example (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    (f : h) (n : ℕ) :
    BosonNParticleSpaceAlg h (n + 1) →L[ℂ] BosonNParticleSpaceAlg h n :=
  annihilationComponentL h f n

example (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    (f : h) (n : ℕ) :
    BosonNParticleSpace h n →L[ℂ] BosonNParticleSpace h (n + 1) :=
  creationH h f n

example (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    (f : h) (n : ℕ) :
    BosonNParticleSpace h (n + 1) →L[ℂ] BosonNParticleSpace h n :=
  annihilationH h f n

end Tests

end BoseFockSpace
end PhysProof

namespace PhysProof
assert_no_sorry BoseFockSpace.annihilationComponent_bounded
assert_no_sorry BoseFockSpace.creationComponent_bounded
end PhysProof
