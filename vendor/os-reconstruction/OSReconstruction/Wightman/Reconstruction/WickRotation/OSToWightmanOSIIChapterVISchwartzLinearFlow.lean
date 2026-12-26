/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVISchwartzLinearAction
public import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Integrating a Schwartz distributional linear Ward identity

Differentiate compact source orbits in the checked Schwartz topology, then
use compact-source density for the full distributional invariance statement.
-/

noncomputable section

open Complex Set Topology
open scoped Classical ContDiff

set_option backward.isDefEq.respectTransparency false

namespace OSReconstruction.OSIIChapterVI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]

theorem dense_compact_schwartz :
    Dense {phi : SchwartzMap E Complex | HasCompactSupport (phi : E -> Complex)} := by
  let m := Module.finrank Real E
  let c := (Module.finBasis Real E).equivFunL
  let C : SchwartzMap (Fin m -> Real) Complex →L[Complex] SchwartzMap E Complex :=
    SchwartzMap.compCLMOfContinuousLinearEquiv Complex c
  have hsurj : Function.Surjective C := by
    intro phi
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv Complex c.symm phi, ?_⟩
    ext x
    change phi (c.symm (c x)) = phi x
    rw [c.symm_apply_apply]
  have hd := hsurj.denseRange.dense_image C.continuous
    (SchwartzMap.dense_hasCompactSupport_osr (m := m))
  apply hd.mono
  rintro phi ⟨psi, hpsi, rfl⟩
  exact hpsi.comp_homeomorph c.toHomeomorph

end OSReconstruction.OSIIChapterVI
