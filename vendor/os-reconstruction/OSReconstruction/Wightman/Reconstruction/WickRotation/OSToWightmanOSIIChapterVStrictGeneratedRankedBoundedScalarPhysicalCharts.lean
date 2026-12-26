/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictScalarSeedCoefficientAmbientAtlas
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageExtensionConvexCoreAtlas
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorSpatialAssembly
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVSourceIndexedAnchoredAtlas
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVSourceIndexedReflectedGram
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVBoundedScalarTargetSuccessor
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageWideReflectedGramRootedBounds
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedBoundedScalarSeedCharts
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictScalarSeedCoefficientAmbientFullTube
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictScalarSeedCoefficientAmbientChart

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV

/-- A bounded scalar continuation is the restriction of one fixed spatial
pairing of a physical continuation stage in logarithmic coordinates. -/
structure BoundedScalarLogarithmicRestrictionData
    {d m : Nat} [NeZero d] {B : Real}
    (A : BoundedScalarContinuationData m B)
    (physical : OSIITimeContinuationStage d m)
    (chi : SchwartzMap (Section43SpatialSpace d m) Complex) where
  carrier_subset_pullback :
    A.carrier ⊆ (logarithmicPullbackStage physical).carrier
  pullback_eq_toFun :
    Set.EqOn
      (fun z => physical.distribution (osiiLogExp z) chi)
      A.toFun A.carrier

namespace BoundedScalarLogarithmicRestrictionData

variable {d m : Nat} [NeZero d] {B : Real}
variable {A : BoundedScalarContinuationData m B}
variable {physical nextPhysical : OSIITimeContinuationStage d m}
variable {chi : SchwartzMap (Section43SpatialSpace d m) Complex}

end BoundedScalarLogarithmicRestrictionData

namespace ZeroPointedAmbientChartData

variable {d m : Nat} [NeZero d]
variable {physical : OSIITimeContinuationStage d m}
variable {target : Fin m -> Complex}

/-- Restrict the logarithmic pullback of a physical stage to an open convex
domain containing zero and one target.  The whole restricted domain is a
predecessor agreement seed by construction. -/
def ofLogarithmicRestriction
    (domain : Set (Fin m -> Complex))
    (domain_open : IsOpen domain)
    (domain_convex : Convex Real domain)
    (zero_mem : (0 : Fin m -> Complex) ∈ domain)
    (target_mem : target ∈ domain)
    (domain_subset :
      domain ⊆ (logarithmicPullbackStage physical).carrier) :
    ZeroPointedAmbientChartData physical target where
  stage :=
    { carrier := domain
      carrier_open := domain_open
      distribution :=
        (logarithmicPullbackStage physical).distribution
      weaklyHolomorphic := fun psi =>
        (logarithmicPullbackStage physical).weaklyHolomorphic psi
          |>.mono domain_subset }
  carrier_convex := domain_convex
  zero_mem := zero_mem
  target_mem := target_mem
  seedDomain := domain
  seed_open := domain_open
  zero_mem_seed := zero_mem
  seed_subset_overlap := fun _z hz => ⟨hz, domain_subset hz⟩
  seed_agreesPredecessor := Set.eqOn_refl _ domain

end ZeroPointedAmbientChartData

/-- A zero-pointed physical logarithmic chart with the exact scalar bound and
the predecessor seed needed by bounded gluing. -/
structure BoundedZeroPointedAmbientChartData
    {d m : Nat} [NeZero d] {B : Real}
    {A : BoundedScalarContinuationData m B}
    {physical : OSIITimeContinuationStage d m}
    {chi : SchwartzMap (Section43SpatialSpace d m) Complex}
    (R : BoundedScalarLogarithmicRestrictionData A physical chi)
    (target : Fin m -> Complex) where
  chart : ZeroPointedAmbientChartData physical target
  norm_pairing_le : forall z, z ∈ chart.stage.carrier ->
    ‖chart.stage.distribution z chi‖ <= B

namespace BoundedZeroPointedAmbientChartData

variable {d m : Nat} [NeZero d] {B : Real}
variable {A : BoundedScalarContinuationData m B}
variable {physical : OSIITimeContinuationStage d m}
variable {chi : SchwartzMap (Section43SpatialSpace d m) Complex}
variable {R : BoundedScalarLogarithmicRestrictionData A physical chi}
variable {target : Fin m -> Complex}

end BoundedZeroPointedAmbientChartData

/-- Exact fixed-test bounds on every selected convex core of a genuine
extension atlas.  The local branches may come from different rooted packet
or vacuum-tail constructions; compatibility and physical gluing are already
carried by `GeneratorStageExtensionConvexCoreAtlasData`. -/
structure BoundedGeneratorStageExtensionConvexCoreAtlasData
    {d m : Nat} {B : Real}
    {predecessor : OSIITimeContinuationStage d m}
    (P : GeneratorStageExtensionConvexCoreAtlasData predecessor)
    (chi : SchwartzMap (Section43SpatialSpace d m) Complex) where
  norm_extension_le : forall (a : P.chart) z,
    z ∈ P.carrier a ->
      ‖(P.extension a).distribution (P.chartGenerator a) z chi‖ <= B

namespace BoundedGeneratorStageExtensionConvexCoreAtlasData

variable {d m : Nat} {B : Real}
variable {predecessor : OSIITimeContinuationStage d m}
variable {P : GeneratorStageExtensionConvexCoreAtlasData predecessor}
variable {chi : SchwartzMap (Section43SpatialSpace d m) Complex}

end BoundedGeneratorStageExtensionConvexCoreAtlasData

namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity

/-- Physical old/generator/tail chart obligations for one finite family of
rank-successor seeds.  Each chart is already zero-pointed and bounded after
evaluation on the fixed spatial test. -/
structure BoundedRankSuccessorSeedPhysicalChartProducerData
    {d m n : Nat} [NeZero d]
    {B S rho : Real}
    {A : BoundedScalarContinuationData m B}
    {physical : OSIITimeContinuationStage d m}
    {chi : SchwartzMap (Section43SpatialSpace d m) Complex}
    (R : BoundedScalarLogarithmicRestrictionData A physical chi)
    (P : SCV.StripCompactificationParameters S rho)
    (rank targetDepth : Nat)
    (seed : Fin n -> Fin m -> Real) where
  seed_rank : forall a,
    OSIIStrictGeneratedScalarRankSuccessorSeed
      rank m targetDepth (seed a)
  oldChart : forall
    (active : Fin n)
    (r : Fin n -> Complex),
    r ∈ osiiStrictScalarSeedCoefficientFlatWindow
      (Fin n) (P.radius + rho) rho ->
    (|(r active).im| <= rho ∧
      forall j, j ≠ active -> (r j).im = 0) ->
    OSIIStrictGeneratedLogarithmicArgumentAtRank
      rank .scalar m targetDepth (seed active) ->
    BoundedZeroPointedAmbientChartData R
      (osiiStrictScalarSeedCoefficientMap seed r)
  generatorChart : forall
    (active : Fin n)
    (r : Fin n -> Complex),
    r ∈ osiiStrictScalarSeedCoefficientFlatWindow
      (Fin n) (P.radius + rho) rho ->
    (|(r active).im| <= rho ∧
      forall j, j ≠ active -> (r j).im = 0) ->
    IsGeneratorRankSuccessorSeed
      rank m targetDepth (seed active) ->
    BoundedZeroPointedAmbientChartData R
      (osiiStrictScalarSeedCoefficientMap seed r)
  mixedTailChart : forall
    (active : Fin n)
    (r : Fin n -> Complex),
    r ∈ osiiStrictScalarSeedCoefficientFlatWindow
      (Fin n) (P.radius + rho) rho ->
    (|(r active).im| <= rho ∧
      forall j, j ≠ active -> (r j).im = 0) ->
    IsMixedTailRankSuccessorSeed
      rank m targetDepth (seed active) ->
    BoundedZeroPointedAmbientChartData R
      (osiiStrictScalarSeedCoefficientMap seed r)

namespace BoundedRankSuccessorSeedPhysicalChartProducerData

variable {d m n : Nat} [NeZero d]
variable {B S rho : Real}
variable {A : BoundedScalarContinuationData m B}
variable {physical : OSIITimeContinuationStage d m}
variable {chi : SchwartzMap (Section43SpatialSpace d m) Complex}
variable {R : BoundedScalarLogarithmicRestrictionData A physical chi}
variable {P : SCV.StripCompactificationParameters S rho}
variable {rank targetDepth : Nat}
variable {seed : Fin n -> Fin m -> Real}

end BoundedRankSuccessorSeedPhysicalChartProducerData

end OSIIChapterV
end OSReconstruction
