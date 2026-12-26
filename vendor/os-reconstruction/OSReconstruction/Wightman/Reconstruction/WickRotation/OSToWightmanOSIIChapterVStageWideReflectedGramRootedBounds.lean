/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageWideReflectedGramRootedSources
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVUniversalCompactCarrierAnchoredBounds
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVBoundedScalarContinuation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorRadialDomain
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageRealEdgeUniqueness

@[expose] public section

noncomputable section

open Complex Set Topology

namespace OSReconstruction

open OSIIAxisPairSourcewiseFlatCrossData.GaussianCMMFamily

namespace OSIIChapterV

/-- A bounded continuation of one retained reflected moving-slice source.

Agreement is required along every radial segment which stays in the natural
moving-slice chart.  This is exactly the component used by the rooted
zero-convex block domains; no connectedness or convexity of the complete
post-successor stage carrier is asserted. -/
structure BoundedReflectedMovingSliceContinuationData
    {d q : Nat}
    (A : OSIITimeContinuationStage d ((q + 1) + ((q + 1) + 1)))
    (eta : SchwartzMap
      (Fin ((q + 1) + ((q + 1) + 1)) -> Real) Complex)
    (F : SchwartzNPoint d ((q + 1) + ((q + 1) + 1)))
    (B : Real) where
  continuation :
    BoundedScalarContinuationData ((q + 1) + (q + 1)) B
  agrees_of_segment : forall z,
    z ∈ continuation.carrier ->
    segment Real 0 z ⊆ reflectedMovingSliceCarrier A eta ->
    continuation.toFun z = reflectedMovingSliceScalar A eta F z

namespace BoundedReflectedMovingSliceContinuationData

end BoundedReflectedMovingSliceContinuationData

/-- The genuine initial datum from which the bounded scalar rank ladder can
continue one reflected moving-slice source.  Its bounded continuation is
required to be a restriction of that exact source, rather than merely to
share its value at the origin. -/
structure BoundedReflectedMovingSliceInitialRestrictionData
    {d q : Nat}
    (A : OSIITimeContinuationStage d ((q + 1) + ((q + 1) + 1)))
    (eta : SchwartzMap
      (Fin ((q + 1) + ((q + 1) + 1)) -> Real) Complex)
    (F : SchwartzNPoint d ((q + 1) + ((q + 1) + 1)))
    (B : Real) where
  initial : BoundedScalarContinuationData ((q + 1) + (q + 1)) B
  eta_compact : HasCompactSupport
    (eta : (Fin ((q + 1) + ((q + 1) + 1)) -> Real) -> Complex)
  carrier_subset :
    initial.carrier ⊆ reflectedMovingSliceCarrier A eta
  agrees : Set.EqOn initial.toFun
    (reflectedMovingSliceScalar A eta F) initial.carrier

namespace BoundedReflectedMovingSliceInitialRestrictionData

end BoundedReflectedMovingSliceInitialRestrictionData

namespace ReflectedGramSpatialSourceData

variable {d q : Nat} [NeZero d]
variable {OS : ChronologicalSchwingerData d}
variable {C : Type*} [CanonicalGeneratorStageLevelProvider OS C]
variable {S : C}

/-- The initial reflected-Gram polydisc supplies the zero point of the
source-linear spatial chart. -/
theorem zero_mem_spatialLinearDomain
    (D : ReflectedGramSpatialSourceData (OS := OS) S q) :
    (0 : Fin (q + 1) -> Complex) ∈
      D.reflectedGram.atlas.spatialLinearDomain := by
  apply D.reflectedGram.atlas.initialGramPolydisc_subset_spatialLinearDomain
  exact SCV.center_mem_polydisc
    (fun _ => D.reflectedGram.atlas.gram.gramRadius_pos)

/-- The chronological source associated to two independently selected rooted
spatial tests.  This is the rank-one product source before difference
reduction; unlike the weighted shell below, its two factors need not agree. -/
noncomputable def sourceProductChronologicalSource
    (D : ReflectedGramSpatialSourceData (OS := OS) S q)
    (leftScale rightScale : Nat)
    (left right : SchwartzMap
      (Section43SpatialSpace d ((q + 1) + 1)) Complex) :
    SchwartzNPoint d (((q + 1) + ((q + 1) + 1)) + 1) :=
  mixedReflectedChronologicalSource
    (UniformCompactTimeSource.source (D.sourceCLM leftScale left)).1
    (UniformCompactTimeSource.source (D.sourceCLM rightScale right)).1

/-- Difference reduction of the two-factor chronological source, retained as
one moving-slice test for the represented predecessor stage. -/
noncomputable def sourceProductMovingSliceSource
    (D : ReflectedGramSpatialSourceData (OS := OS) S q)
    (leftScale rightScale : Nat)
    (left right : SchwartzMap
      (Section43SpatialSpace d ((q + 1) + 1)) Complex) :
    SchwartzNPoint d ((q + 1) + ((q + 1) + 1)) :=
  diffVarReduction d ((q + 1) + ((q + 1) + 1))
    (D.sourceProductChronologicalSource
      leftScale rightScale left right)

/-- The mixed reflected Gram scalar is exactly the represented-stage
moving-slice scalar of the corresponding two-factor source. -/
theorem cauchy_scalar_eq_sourceProductMovingSliceScalar
    (D : ReflectedGramSpatialSourceData (OS := OS) S q)
    (leftScale rightScale : Nat)
    (left right : SchwartzMap
      (Section43SpatialSpace d ((q + 1) + 1)) Complex)
    (w : Fin ((q + 1) + (q + 1)) -> Complex) :
    (D.reflectedGram.atlas.gram.cauchy
      (D.sourceCLM leftScale left)
      (D.sourceCLM rightScale right)).scalar w =
      reflectedMovingSliceScalar
        D.reflectedGram.atlas.sourceStage.stage
        D.reflectedGram.atlas.sourceStage.germ.η
        (D.sourceProductMovingSliceSource
          leftScale rightScale left right) w := by
  rw [D.reflectedGram.atlas.gram.cauchy_scalar]
  rfl

end ReflectedGramSpatialSourceData

namespace GeneratorOpenHilbertFieldScaleBlockRealEdgeData

variable {d : Nat} [NeZero d]
variable {OS : ChronologicalSchwingerData d}
variable {B : Real}

end GeneratorOpenHilbertFieldScaleBlockRealEdgeData

namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

variable {d k : Nat} [NeZero d] [NeZero k]
variable {OS : ChronologicalSchwingerData d}
variable {C : Type*} [CanonicalGeneratorStageLevelProvider OS C]
variable {S : C} {depth : Nat}
variable {I : Section43ProductTimeApproximateIdentity k}
variable {anchor : Fin k -> Real}

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity

end OSIIChapterV
end OSReconstruction
