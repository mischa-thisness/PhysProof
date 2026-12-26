/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
module

public import OSReconstruction.SCV.DistributionalRepresentationUniqueness
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageRealEdge

@[expose] public section

/-!
# Uniqueness for represented Chapter V real edges

This module keeps the distributional-uniqueness dependency separate from the
basic positive-real-edge interface.  Two continuous stage orbits representing
the same spacetime distribution agree on the overlap of their open real
regions.
-/

noncomputable section

open Complex Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIITimeContinuationStage

variable {d k : ℕ} [NeZero d]
variable
  {S₁ S₂ : OSIITimeContinuationStage d k}
  {W : SchwartzNPoint d k →L[ℂ] ℂ}
  {R₁ R₂ : (Fin k → ℝ) → OSIISpatialDistribution d k}
  {U V : Set (Fin k → ℝ)}

/-- Continuous positive-real stage orbits representing the same spacetime
distribution agree pointwise on the overlap of their open real regions. -/
theorem orbit_eqOn_inter_of_sameDistribution
    (h₁ : S₁.HasPositiveRealEdge R₁ U)
    (h₂ : S₂.HasPositiveRealEdge R₂ V)
    (hU_open : IsOpen U)
    (hV_open : IsOpen V)
    (hrep₁ : OSIITimeSpatialRepresentsDistributionOn W R₁ U)
    (hrep₂ : OSIITimeSpatialRepresentsDistributionOn W R₂ V) :
    Set.EqOn R₁ R₂ (U ∩ V) := by
  intro τ hτ
  apply ContinuousLinearMap.ext
  intro χ
  exact
    SCV.eqOn_inter_of_representsDistributionOn
      (W.comp (section43OrderedPullbackTimeSpatialTensorCLM d k χ))
      U V
      (fun u => R₁ u χ)
      (fun u => R₂ u χ)
      hU_open hV_open
      (S₁.continuousOn_positiveRealEdge R₁ U h₁ χ)
      (S₂.continuousOn_positiveRealEdge R₂ V h₂ χ)
      (hrep₁ χ)
      (hrep₂ χ)
      hτ

namespace PositiveRealEdgeData

/-- Positive-real-edge packages representing the same spacetime distribution
have equal named orbits on the overlap of their open real regions. -/
theorem orbit_eqOn_inter_of_sameDistribution
    (E₁ : S₁.PositiveRealEdgeData W U)
    (E₂ : S₂.PositiveRealEdgeData W V)
    (hU_open : IsOpen U)
    (hV_open : IsOpen V) :
    Set.EqOn E₁.orbit E₂.orbit (U ∩ V) :=
  OSIITimeContinuationStage.orbit_eqOn_inter_of_sameDistribution
    E₁.stageEdge E₂.stageEdge hU_open hV_open
    E₁.represents E₂.represents

end PositiveRealEdgeData
end OSIITimeContinuationStage

variable {d k : ℕ} [NeZero d]

end OSReconstruction
