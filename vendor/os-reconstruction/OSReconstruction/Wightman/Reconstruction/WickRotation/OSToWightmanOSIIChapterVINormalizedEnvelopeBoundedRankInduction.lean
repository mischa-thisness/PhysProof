/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVOneParticleTranslatedMixedDeltaProducer
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedRootedSuccessor
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation629Majorant
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621RootedGeometry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedBoundedScalarPhysicalCharts
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedPointedInduction
public import OSReconstruction.SCV.BochnerTubeTheorem
public import OSReconstruction.SCV.SchwartzFiniteSeminormBound
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINormalizedEnvelopeWeightedSourceSpatialGrowth
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedVacuumTail

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV

open Section43ProductTimeApproximateIdentity
open Section43ProductTimeApproximateIdentity.AnchoredPacketTimeShellFamilyData

/-- The fixed positive VI.2 shift preserves every coordinatewise-solid
principal-argument carrier.  Adding positive real time keeps each coordinate
in the right half-plane and can only decrease its absolute argument. -/
theorem osiiVI2Shift_mem_timeArgumentCarrier_of_coordinatewiseSolid
    {k : Nat}
    {base : Set (Fin k -> Real)}
    (hsolid : SCV.IsCoordinatewiseSolid base)
    {epsilon : Real}
    (hepsilon : 0 <= epsilon)
    {zeta : OSIITimeGapSpace k}
    (hzeta : zeta ∈ osiiTimeArgumentCarrier base) :
    osiiVI2Shift k epsilon zeta ∈ osiiTimeArgumentCarrier base := by
  refine ⟨?_, hsolid hzeta.2 _ ?_⟩
  · intro i
    change 0 < (zeta i + epsilon).re
    simpa using add_pos_of_pos_of_nonneg (hzeta.1 i) hepsilon
  · intro i
    simpa [osiiTimeArgumentVector] using
      (abs_arg_add_ofReal_le (hzeta.1 i) hepsilon)

/-- A bounded scalar continuation at one analytic rank, together with its
realization by the matching qualitative physical rank stage.  The final field
is the recursive coverage invariant deliberately absent from the older
scalar-only rank ladder. -/
structure BoundedScalarRankPhysicalInductionData
    {d m depth rank : Nat} [NeZero d]
    {OS : ChronologicalSchwingerData d}
    (Q : StrictGeneratedScalarRankPointedInductionData OS depth rank)
    (chi : SchwartzMap (Section43SpatialSpace d m) Complex)
    (B : Real) where
  continuation : BoundedScalarContinuationData m B
  restriction : BoundedScalarLogarithmicRestrictionData
    continuation (Q.pointed.stageLevel.stage m) chi
  logarithmicRankTarget_mem : forall z,
    OSIIStrictGeneratedLogarithmicArgumentAtRank
        rank .scalar m (depth + 1) (fun j => (z j).im) ->
      z ∈ continuation.carrier

namespace BoundedScalarRankPhysicalInductionData

variable {d m depth rank : Nat} [NeZero d]
variable {OS : ChronologicalSchwingerData d}
variable {Q : StrictGeneratedScalarRankPointedInductionData OS depth rank}
variable {chi : SchwartzMap (Section43SpatialSpace d m) Complex}
variable {B : Real}

end BoundedScalarRankPhysicalInductionData

/-- The exact same-bound rooted and vacuum-tail atlas input at one bounded
scalar/physical rank.  Restrictions are not stored independently: the
qualitative physical extension order and the current bounded restriction
determine them by rebasing. -/
structure BoundedRankRootedTailAtlasData
    {d q depth rank : Nat} [NeZero d]
    {OS : ChronologicalSchwingerData d}
    {Q : StrictGeneratedScalarRankPointedInductionData OS depth rank}
    {chi : SchwartzMap (Section43SpatialSpace d (q + 1)) Complex}
    {B : Real}
    (P : BoundedScalarRankPhysicalInductionData Q chi B)
    (lgc : OSLinearGrowthCondition d OS) where
  rootBound : BoundedGeneratorStageExtensionConvexCoreAtlasData
    (B := B)
    (Q.pointed.rootedInsertionRankConvexCoreAtlas
      depth rank Q.sourceReflectedGramRankData lgc q) chi
  tailBound : BoundedGeneratorStageExtensionConvexCoreAtlasData
    (B := B)
    ((Q.pointed.rootedInsertionRankNext
        depth rank Q.sourceReflectedGramRankData lgc
      ).vacuumTailProjectionRankConvexCoreAtlas
        (Q.pointed.rootedInsertionTargetDepthReflectedScalarRankInput
          depth rank Q.sourceReflectedGramRankData
            Q.targetDepthScalarRankData lgc) q) chi

namespace BoundedRankRootedTailAtlasData

variable {d q depth rank : Nat} [NeZero d]
variable {OS : ChronologicalSchwingerData d}
variable {Q : StrictGeneratedScalarRankPointedInductionData OS depth rank}
variable {chi : SchwartzMap (Section43SpatialSpace d (q + 1)) Complex}
variable {B : Real}
variable {P : BoundedScalarRankPhysicalInductionData Q chi B}
variable {lgc : OSLinearGrowthCondition d OS}

end BoundedRankRootedTailAtlasData

end OSIIChapterV
end OSReconstruction
