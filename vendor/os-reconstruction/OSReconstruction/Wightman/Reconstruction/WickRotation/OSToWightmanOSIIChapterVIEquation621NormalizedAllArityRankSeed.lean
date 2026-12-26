/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621SourceIntegralSegment
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621RootedGeometry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621Recovery
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIUniformEquation621Seed
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINormalizedEnvelopeBoundedRankInduction
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVOneParticleTranslatedMixedDeltaProducer
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedRootedSuccessor
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation629Majorant
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedBoundedScalarPhysicalCharts
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621ReflectedGramProbeRows
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621WeightedDensityDistributionBound
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621RankZeroNormalizedPositiveReal
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621RootedSourceIntegral
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621EndpointRootedSourceIntegral
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageWideReflectedGramRootedBounds
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedReflectedGram
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRecursiveSectorAdaptiveShiftHandoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINormalizedEnvelopeWeightedSourceSpatialGrowth
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621WeightedL1RankSuccessorFlatProducer
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictScalarSeedCoefficientFullRank
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRecursiveSectorNormalizedEnvelopeHandoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedCanonicalFields
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedGeneratorBridge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorBoundPreservation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedAffineSourceCurrent
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedHolomorphicSmearing
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedTwoScaleFamily
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVRootedTargetHubPointedDirectExtension
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIReflectedOrbitSpatialProductFactorization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIWeightedReflectedRankFieldIdentification
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRecursiveSectorGeneratorBounds
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVTranslatedSpatialCanonicalField
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVUniformMixedHilbertGram
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVHilbertCauchyContinuation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVSourceIndexedCauchyContinuation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRegularizationRadius
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIReflectedTwoScaleSemigroupAdapter
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIGrowthBoundaryHandoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVExhaustingCarrierNormalFamily
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedVacuumTail
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVRootedStageSuccessor
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVAnchoredOrderedTransport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairMultiGapFullSourceRealEdge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorStageAffineTranslation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageRealEdgeUniqueness
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVLogarithmicStageCompactBounds
public import OSReconstruction.SCV.SchwartzFiniteSeminormBound
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621NormalizedFamily
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedPointedDepthInduction
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIITimeParametricContinuation
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV
namespace StrictGeneratedScalarDepthPointedData

open Section43ProductTimeApproximateIdentity
open Section43ProductTimeApproximateIdentity.AnchoredPacketTimeShellFamilyData

variable {d : Nat} [NeZero d]
variable {OS : ChronologicalSchwingerData d}

/-- The physical intersection in a ranked logarithmic tube is redundant. -/
theorem physicalLogarithmicBase_strictGeneratedAtRank_eq
    (arity depth rank : Nat) :
    osiiPhysicalLogarithmicBase
        (osiiStrictGeneratedLogarithmicBaseAtRank arity depth rank) =
      osiiStrictGeneratedLogarithmicBaseAtRank arity depth rank := by
  apply Set.Subset.antisymm inter_subset_left
  intro x hx
  exact ⟨hx, hx.toStrictGenerated.coordinate_abs_lt_pi_div_two⟩

/-- Every ranked logarithmic tube is real-convex. -/
theorem convex_logarithmicTube_strictGeneratedAtRank
    (arity depth rank : Nat) :
    Convex Real
      (osiiLogarithmicTube
        (osiiStrictGeneratedLogarithmicBaseAtRank arity depth rank)) := by
  rw [osiiLogarithmicTube,
    physicalLogarithmicBase_strictGeneratedAtRank_eq]
  exact SCV.tubeDomain_convex
    (convex_osiiStrictGeneratedLogarithmicBaseAtRank arity depth rank)

/-- Zero belongs to every ranked logarithmic tube. -/
theorem zero_mem_logarithmicTube_strictGeneratedAtRank
    (arity depth rank : Nat) :
    (0 : Fin arity -> Complex) ∈
      osiiLogarithmicTube
        (osiiStrictGeneratedLogarithmicBaseAtRank
          arity depth rank) := by
  rw [osiiLogarithmicTube,
    physicalLogarithmicBase_strictGeneratedAtRank_eq]
  change (0 : Fin arity -> Real) ∈
    osiiStrictGeneratedLogarithmicBaseAtRank arity depth rank
  exact OSIIStrictGeneratedLogarithmicArgumentAtRank.scalar_zero_mem
    rank arity depth

/-- A ranked logarithmic tube lies in the complete-normalized pullback when
the unnormalized physical stage realizes the matching ranked carrier.  The
statement includes rank zero and arity zero. -/
theorem logarithmicRankTube_subset_vi2Equation621TotalNormalizedPullback
    (S : SimultaneousTimeContinuationStageLevel d)
    (t depth rank : Nat)
    {epsilon : Real}
    (hepsilon : 0 <= epsilon)
    (rankCarrier_subset : forall arity,
      osiiTimeArgumentCarrier
          (osiiStrictGeneratedLogarithmicBaseAtRank
            arity depth rank) ⊆
        (S.stage arity).carrier) :
    forall arity,
      osiiLogarithmicTube
          (osiiStrictGeneratedLogarithmicBaseAtRank
            arity depth rank) ⊆
        (logarithmicPullbackStage
          ((S.stage arity).vi2Equation621TotalNormalizedStage
            t epsilon)).carrier := by
  intro arity z hz
  change osiiLogExp z ∈
    ((S.stage arity).vi2Equation621TotalNormalizedStage
      t epsilon).carrier
  by_cases harity : 0 < arity
  · apply (S.stage arity
      ).mem_vi2Equation621TotalNormalizedStage_of_mem_vi2NormalizedStage_of_rightHalfPlane
        t hepsilon
    · change osiiVI2Shift arity epsilon (osiiLogExp z) ∈
        (S.stage arity).carrier
      apply rankCarrier_subset arity
      apply osiiVI2Shift_mem_timeArgumentCarrier_of_coordinatewiseSolid
        (strictGeneratedScalarBaseAtRank_isCoordinatewiseSolid
          arity depth rank) hepsilon
      exact osiiLogExp_mem_argumentCarrier hz
    · exact osiiLogExp_mem_rightHalfPlane hz.2
  · rw [(S.stage arity
      ).vi2Equation621TotalNormalizedStage_eq_of_not_pos
        harity t epsilon]
    exact rankCarrier_subset arity (osiiLogExp_mem_argumentCarrier hz)

end StrictGeneratedScalarDepthPointedData
end OSIIChapterV
end OSReconstruction
