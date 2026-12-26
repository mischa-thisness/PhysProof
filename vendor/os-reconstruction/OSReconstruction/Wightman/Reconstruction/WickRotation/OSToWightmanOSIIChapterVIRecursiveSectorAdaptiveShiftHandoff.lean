/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINormalizedEnvelopeRankedSafeShift
public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRecursiveSectorNormalizedEnvelopeHandoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation628Propagation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66OSBuiltRealEdgeGrowth
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVOneParticleTranslatedMixedDeltaProducer
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedAffinePositiveHeadBridge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedCanonicalFields
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedSourceCurrent
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialSimultaneousStageLevel
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialStageCoherence
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialTimeSmearingStageLimit
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINormalizedEnvelopeWeightedSourceSpatialGrowth
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedVacuumTail

@[expose] public section

noncomputable section

open Complex Set
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV

open Section43ProductTimeApproximateIdentity
open Section43ProductTimeApproximateIdentity.AnchoredPacketTimeShellFamilyData
open Section43ProductTimeApproximateIdentity.AnchoredPacketTimeShellFamilyData.RootedA0BlockContinuousTranslationData

variable {d : Nat} [NeZero d]
variable {OS : ChronologicalSchwingerData d}

namespace StrictGeneratedScalarDepthPointedData

/-- Any two honest rooted extensions for one ranked chart agree at its
target.  The adaptive margin construction may select a different local
extension from the canonical rank-atlas choice, but both branches agree with
the predecessor on the open convex overlap through the common hub. -/
theorem rootedTargetHubPointedDirectExtension_distribution_eq_selectedAtRank_target
    {d k depth rank : Nat} [NeZero d] [NeZero k]
    {OS : ChronologicalSchwingerData d}
    {C : Type*} [CanonicalGeneratorStageLevelProvider OS C]
    {S : C}
    {P : StageWideStrictGeneratedMixedReflectedGramRankData
      (OS := OS) S depth rank}
    {lgc : OSLinearGrowthCondition d OS}
    {hub : Fin k -> Real}
    (hhub : hub ∈ section43TimeStrictPositiveRegion k)
    {iota : Type*}
    {atlas : GeneratorStagePointedConvexAtlas
      (CanonicalGeneratorStageLevelProvider.stage (OS := OS) S k)
      (osiiPositiveRealTimeEmbed hub) iota}
    (a : RootedStrictGeneratedTargetHubChartAtRank k depth rank)
    (E : RootedTargetHubPointedDirectExtensionData
      S depth P.toAtlasFamily lgc a.generator hub a.target atlas) :
    E.extension.distribution a.generator a.target =
      (selectedRootedTargetHubPointedDirectExtensionAtRank
        S depth rank P lgc hub hhub atlas a).extension.distribution
        a.generator a.target := by
  let D := selectedRootedTargetHubPointedDirectExtensionAtRank
    S depth rank P lgc hub hhub atlas a
  let A := CanonicalGeneratorStageLevelProvider.stage (OS := OS) S k
  let U : Set (OSIITimeGapSpace k) := E.carrier ∩ D.carrier
  have hU_open : IsOpen U :=
    E.carrier_open.inter D.carrier_open
  have hU_connected : IsConnected U := by
    apply (E.carrier_convex.inter D.carrier_convex).isConnected
    exact
      ⟨osiiPositiveRealTimeEmbed hub,
        E.hub_mem_carrier, D.hub_mem_carrier⟩
  let V : Set (OSIITimeGapSpace k) := U ∩ A.carrier
  have hV_open : IsOpen V :=
    hU_open.inter A.carrier_open
  have hhub_A : osiiPositiveRealTimeEmbed hub ∈ A.carrier :=
    (CanonicalGeneratorStageLevelProvider.hasCanonicalReducedCompactEdges
      (OS := OS) S k).positiveReal_mem_carrier hub hhub
  have hV_nonempty : V.Nonempty := by
    exact
      ⟨osiiPositiveRealTimeEmbed hub,
        ⟨⟨E.hub_mem_carrier, D.hub_mem_carrier⟩, hhub_A⟩⟩
  have hEq :
      Set.EqOn
        (E.extension.distribution a.generator)
        (D.extension.distribution a.generator) U := by
    apply weaklyHolomorphic_eqOn_of_eqOn_open
      hU_open hU_connected hV_open hV_nonempty Set.inter_subset_left
      (fun chi =>
        (E.extension.weaklyHolomorphic a.generator chi).mono
          (Set.inter_subset_left.trans E.carrier_subset_extensionDomain))
      (fun chi =>
        (D.extension.weaklyHolomorphic a.generator chi).mono
          (Set.inter_subset_right.trans D.carrier_subset_extensionDomain))
    intro w hw
    exact
      (E.extension.agreesOnOld a.generator
        ⟨E.carrier_subset_extensionDomain hw.1.1, hw.2⟩).trans
      (D.extension.agreesOnOld a.generator
        ⟨D.carrier_subset_extensionDomain hw.1.2, hw.2⟩).symm
  exact hEq ⟨E.target_mem_carrier, D.target_mem_carrier⟩

/-- Reuse one initial positive hub floor at every outer depth and analytic
rank.  Both inductions retain the hub itself, so only the dependent hub type
changes; the numerical floor is deliberately copied unchanged. -/
noncomputable def fixedPositiveHubFloorDataAtDepthRank
    (D0 : StrictGeneratedScalarDepthPointedData OS 0)
    (lgc : OSLinearGrowthCondition d OS)
    (q depth rank : Nat)
    (H : PositiveHubFloorData (D0.pointed.hub q)) :
    PositiveHubFloorData
      (((D0.depthInduction lgc depth).recursiveSectorRankInduction
        lgc rank).pointed.hub q) where
  floor := H.floor
  floor_pos := H.floor_pos
  floor_le := by
    intro i
    have hhub :
        ((D0.depthInduction lgc depth).recursiveSectorRankInduction
          lgc rank).pointed.hub q =
          D0.pointed.hub q := by
      simp [recursiveSectorRankInduction]
    rw [hhub]
    exact H.floor_le i

@[simp] theorem fixedPositiveHubFloorDataAtDepthRank_floor
    (D0 : StrictGeneratedScalarDepthPointedData OS 0)
    (lgc : OSLinearGrowthCondition d OS)
    (q depth rank : Nat)
    (H : PositiveHubFloorData (D0.pointed.hub q)) :
    (fixedPositiveHubFloorDataAtDepthRank
      D0 lgc q depth rank H).floor = H.floor :=
  rfl

/-- Every retained depth/rank stage agrees with the depth-zero source stage
on the strict positive-real edge.

The outer-depth and inner-rank constructions only extend carriers.  This
keeps endpoint estimates honest: positive-real values do not acquire a
geometry-dependent constant merely because the adaptive route retained a
later depth or rank. -/
theorem recursiveSectorRankInduction_distribution_eq_depthZero_of_positiveReal
    (D0 : StrictGeneratedScalarDepthPointedData OS 0)
    (lgc : OSLinearGrowthCondition d OS)
    (depth rank arity : Nat)
    (tau : Fin arity -> Real)
    (htau : tau ∈ section43TimeStrictPositiveRegion arity) :
    (((D0.depthInduction lgc depth).recursiveSectorRankInduction
      lgc rank).pointed.stageLevel.stage arity).distribution
        (osiiPositiveRealTimeEmbed tau) =
      (D0.pointed.stageLevel.stage arity).distribution
        (osiiPositiveRealTimeEmbed tau) := by
  let D := D0.depthInduction lgc depth
  have hz0 :
      osiiPositiveRealTimeEmbed tau ∈
        (D0.pointed.stageLevel.stage arity).carrier :=
    (D0.pointed.canonicalEdges arity).positiveReal_mem_carrier tau htau
  have hdepth :
      (D.pointed.stageLevel.stage arity).distribution
          (osiiPositiveRealTimeEmbed tau) =
        (D0.pointed.stageLevel.stage arity).distribution
          (osiiPositiveRealTimeEmbed tau) := by
    simpa [D] using
      D0.depthInduction_distribution_eq_zero lgc depth arity hz0
  have hzD :
      osiiPositiveRealTimeEmbed tau ∈
        (D.pointed.stageLevel.stage arity).carrier :=
    (D.pointed.canonicalEdges arity).positiveReal_mem_carrier tau htau
  have hzRankZero :
      osiiPositiveRealTimeEmbed tau ∈
        ((D.pointed.scalarRankInduction
          depth D.strictGeneratedCarrier_subset lgc 0
          ).pointed.stageLevel.stage arity).carrier := by
    exact hzD
  have hrank :
      ((D.recursiveSectorRankInduction lgc rank
        ).pointed.stageLevel.stage arity).distribution
          (osiiPositiveRealTimeEmbed tau) =
        (D.pointed.stageLevel.stage arity).distribution
          (osiiPositiveRealTimeEmbed tau) := by
    simpa only [recursiveSectorRankInduction,
      CanonicalGeneratorPointedConvexAtlasStageLevelData.scalarRankInduction_zero,
      CanonicalGeneratorPointedConvexAtlasStageLevelData.scalarRankInductionZero] using
      D.pointed.scalarRankInduction_distribution_eq_of_le
        depth D.strictGeneratedCarrier_subset lgc
        (Nat.zero_le rank) hzRankZero
  exact hrank.trans hdepth

/-- Every retained finite-rank source distribution agrees pointwise with the
complete next outer-depth distribution on the retained carrier.

This is the equality half of the next-depth handoff.  It is the useful
mathematical statement underneath the older constant-bound wrapper: a
boundary-distance majorant can now be evaluated at the same point on both
stages. -/
theorem recursiveSectorRankInduction_distribution_eq_nextDepth
    (D0 : StrictGeneratedScalarDepthPointedData OS 0)
    (lgc : OSLinearGrowthCondition d OS)
    (depth rank arity : Nat)
    {z : OSIITimeGapSpace arity}
    (hz : z ∈
      ((CanonicalGeneratorStageLevelProvider.toSimultaneousTimeContinuationStageLevel
        (OS := OS)
        (((D0.depthInduction lgc depth).recursiveSectorRankInduction
          lgc rank).pointed)).stage arity).carrier) :
    ((CanonicalGeneratorStageLevelProvider.toSimultaneousTimeContinuationStageLevel
        (OS := OS)
        (((D0.depthInduction lgc depth).recursiveSectorRankInduction
          lgc rank).pointed)).stage arity).distribution z =
      ((D0.depthInduction lgc (depth + 1)
        ).pointed.stageLevel.stage arity).distribution z := by
  let D := D0.depthInduction lgc depth
  have hzrank :
      z ∈ ((D.pointed.scalarRankInduction
        depth D.strictGeneratedCarrier_subset lgc rank
        ).pointed.stageLevel.stage arity).carrier := by
    change z ∈
      ((((D0.depthInduction lgc depth).recursiveSectorRankInduction
        lgc rank).pointed).stageLevel.stage arity).carrier at hz
    simpa [D, StrictGeneratedScalarDepthPointedData.recursiveSectorRankInduction]
      using hz
  have heq :=
    D.next_extends_rankInduction lgc rank arity hzrank
  calc
    ((CanonicalGeneratorStageLevelProvider.toSimultaneousTimeContinuationStageLevel
        (OS := OS)
        (((D0.depthInduction lgc depth).recursiveSectorRankInduction
          lgc rank).pointed)).stage arity).distribution z =
        ((D.pointed.scalarRankInduction
          depth D.strictGeneratedCarrier_subset lgc rank
          ).pointed.stageLevel.stage arity).distribution z := by
      rfl
    _ = ((D.next lgc).pointed.stageLevel.stage arity).distribution z :=
      heq.symm
    _ = ((D0.depthInduction lgc (depth + 1)
        ).pointed.stageLevel.stage arity).distribution z := by
      rfl

namespace RecursiveSectorAdaptiveZeroBetaSelectedVI2GramChartPackageData

/-- The fixed-hub radial route has one canonical boundary-controlled shift
for each retained depth/rank chart.

Keeping this choice explicit prevents later interfaces from quantifying over
arbitrary shift records whose epsilon merely happens to equal the safe
radial value. -/
noncomputable def selectedRadialBoundaryControlledShift
    (D0 : StrictGeneratedScalarDepthPointedData OS 0)
    (lgc : OSLinearGrowthCondition d OS)
    (q t : Nat)
    (H : PositiveHubFloorData (D0.pointed.hub q))
    (depth rank : Nat)
    (R : RecursiveAngleRadialGeneratorChartAtRank
      (q + 1) depth rank)
    (hz : R.chart.target ∈ osiiTimeRightHalfPlane (q + 1)) :
    OSIIVI2BoundaryControlledShiftData
      t (q + 1) R.chart.target := by
  let Hrank :=
    fixedPositiveHubFloorDataAtDepthRank D0 lgc q depth rank H
  let inverseCoefficient : Real :=
    12 * (2 : Real) ^ (depth + 1) * (2 * H.floor⁻¹ + 2)
  exact
    OSIIVI2BoundaryControlledShiftData.ofInverseBoundaryControl
      (by omega) hz
      (rootedRecursiveNormalizationEpsilon depth Hrank R.chart.target)
      inverseCoefficient
      (rootedRecursiveNormalizationEpsilon_pos depth Hrank hz)
      (rootedRecursiveNormalizationEpsilon_le_canonical depth Hrank hz)
      (by
        simpa [inverseCoefficient, Hrank,
          fixedPositiveHubFloorDataAtDepthRank] using
          (rootedRecursiveNormalizationEpsilon_inv_le_boundary
            depth Hrank hz))

@[simp]
theorem selectedRadialBoundaryControlledShift_epsilon
    (D0 : StrictGeneratedScalarDepthPointedData OS 0)
    (lgc : OSLinearGrowthCondition d OS)
    (q t : Nat)
    (H : PositiveHubFloorData (D0.pointed.hub q))
    (depth rank : Nat)
    (R : RecursiveAngleRadialGeneratorChartAtRank
      (q + 1) depth rank)
    (hz : R.chart.target ∈ osiiTimeRightHalfPlane (q + 1)) :
    (selectedRadialBoundaryControlledShift
      D0 lgc q t H depth rank R hz).epsilon =
      rootedRecursiveNormalizationEpsilon depth
        (fixedPositiveHubFloorDataAtDepthRank
          D0 lgc q depth rank H) R.chart.target :=
  rfl

end RecursiveSectorAdaptiveZeroBetaSelectedVI2GramChartPackageData

end StrictGeneratedScalarDepthPointedData

end OSIIChapterV
end OSReconstruction
