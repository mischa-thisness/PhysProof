/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorStageExtension
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVRootedStageSuccessor
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedTwoScaleFamily
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVAnchoredOrderedTransport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairMultiGapFullSourceRealEdge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorStageAffineTranslation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageRealEdgeUniqueness

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical Topology

namespace OSReconstruction
namespace OSIIChapterV

/-- A fixed-coordinate continuation stage equipped with the two invariants
needed by the next rooted Chapter V successor:

* every compact strict-positive real carrier has a canonical reduced edge;
* one nonempty open positive-real patch lies in every retained convex chart.
-/
structure CanonicalGeneratorConvexAtlasStageData
    {d : ℕ} [NeZero d]
    (OS : ChronologicalSchwingerData d)
    (k : ℕ) where
  stage : OSIITimeContinuationStage d k
  chart : Type
  realRegion : Set (Fin k → ℝ)
  realRegion_open : IsOpen realRegion
  realRegion_nonempty : realRegion.Nonempty
  realRegion_subset_strictPositive :
    realRegion ⊆ section43TimeStrictPositiveRegion k
  atlas : GeneratorStageConvexAtlas stage realRegion chart
  canonicalEdges : HasCanonicalReducedCompactStageEdges OS stage

namespace CanonicalGeneratorConvexAtlasStageData

variable {d k : ℕ} [NeZero d]
  {OS : ChronologicalSchwingerData d}

/-- A convex stage carrying one canonical compact edge is the base case of the
iterated atlas invariant. -/
noncomputable def ofConvexCompactEdge
    {stage : OSIITimeContinuationStage d k}
    {compactCarrier : Set (Fin k → ℝ)}
    (Hstage : HasCanonicalReducedCompactStageEdges OS stage)
    (D : CanonicalReducedCompactStageEdgeData
      OS stage compactCarrier)
    (compactCarrier_nonempty : compactCarrier.Nonempty)
    (carrier_convex : Convex ℝ stage.carrier) :
    CanonicalGeneratorConvexAtlasStageData OS k where
  stage := stage
  chart := PUnit
  realRegion := D.realRegion
  realRegion_open := D.realRegion_open
  realRegion_nonempty := by
    obtain ⟨τ, hτ⟩ := compactCarrier_nonempty
    exact ⟨τ, D.compactCarrier_subset hτ⟩
  realRegion_subset_strictPositive :=
    D.realRegion_subset_strictPositive
  atlas :=
    GeneratorStageConvexAtlas.ofConvex
      D.edge.stageEdge carrier_convex
  canonicalEdges := Hstage

end CanonicalGeneratorConvexAtlasStageData

namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

variable {d k : ℕ} [NeZero d] [NeZero k]
variable
  {I : Section43ProductTimeApproximateIdentity k}
  {anchor : Fin k → ℝ}
  {OS : ChronologicalSchwingerData d}
  {A : AnchoredPacketTimeShellFamilyData (d := d) I anchor}
  {R : TripleConvolutionRootData I}
  {H : RootedA0BlockHolomorphicTranslationData OS A R}
  {lgc : OSLinearGrowthCondition d OS}
  {S : CanonicalGeneratorConvexAtlasStageData OS k}

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity
end OSIIChapterV
end OSReconstruction
