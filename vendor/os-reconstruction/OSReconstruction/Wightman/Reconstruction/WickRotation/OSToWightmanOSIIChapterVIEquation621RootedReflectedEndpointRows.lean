/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621SpatialSmoothingVitali
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621GeneratorSpatialSplit
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorBoundPreservation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVSourceIndexedReflectedGram
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621WeightedDensityPointRecovery
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIReflectedOrbitSpatialProductFactorization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621WeightedDensityDistributionBound
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621RootedApproximationRecovery
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621EndpointProbeRows
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621RootedReflectedProductFactorization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621WeightedL1RankSuccessorFlatProducer
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRecursiveSectorAdaptiveShiftHandoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedPointedInduction

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV
namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

open RootedTargetHubPointedDirectExtensionData

variable {d k depth rank : Nat} [NeZero d] [NeZero k]
variable {OS : ChronologicalSchwingerData d}
variable {C : Type*} [CanonicalGeneratorStageLevelProvider OS C]
variable {S : C}
variable {iota : Type*}

noncomputable def rootedReflectedGlobalLeftEndpointRightArbitraryField
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockContinuousTranslationData OS A R)
    (qRight : Nat)
    (hindex : k = 1 + (qRight + 2) - 1)
    (scale : Nat)
    (test : SchwartzMap (Section43SpatialSpace d (qRight + 2)) Complex) :
    (Fin (qRight + 1) -> Complex) -> OSHilbertSpace OS :=
  let i := equation621LeftEndpointGeneratorIndex qRight hindex
  let D := rootedRightNontrivialReflectedGramSpatialSourceData
    S depth P A R i (q := qRight) rfl
  fun z => D.reflectedGram.atlas.gram.anchoredAtlasField
    D.reflectedGram.atlas.sourceStage.stage
    D.reflectedGram.atlas.sourceStage.germ
    (D.sourceCLM (scale + H.commonTailStart i) test) z

noncomputable def rootedReflectedGlobalLeftEndpointRootSmearedRightArbitraryField
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockContinuousTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qRight : Nat)
    (hindex : k = 1 + (qRight + 2) - 1)
    (scale : Nat)
    (test : SchwartzMap (Section43SpatialSpace d (qRight + 2)) Complex) :
    (Fin (qRight + 1) -> Complex) -> OSHilbertSpace OS :=
  let i := equation621LeftEndpointGeneratorIndex qRight hindex
  fun z => H.semigroupBridgeRootOperator lgc i scale
    (rootedReflectedGlobalLeftEndpointRightArbitraryField
      P A R H qRight hindex scale test z)

noncomputable def rootedReflectedGlobalLeftEndpointArbitraryCandidate
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockContinuousTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qRight : Nat)
    (hindex : k = 1 + (qRight + 2) - 1)
    (scale : Nat)
    (leftTest : SchwartzMap (Section43SpatialSpace d 1) Complex)
    (rightTest : SchwartzMap (Section43SpatialSpace d (qRight + 2)) Complex) :
    OSIITimeGapSpace k -> Complex :=
  let i := equation621LeftEndpointGeneratorIndex qRight hindex
  generatorSemigroupCandidate OS lgc i
    (H.leftArbitrarySpatialGeneratorField i scale leftTest)
    (rootedReflectedGlobalLeftEndpointRootSmearedRightArbitraryField
      P A R H lgc qRight hindex scale rightTest)

theorem rootedReflectedGlobalLeftEndpointArbitraryCandidate_holomorphic
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qRight : Nat)
    (hindex : k = 1 + (qRight + 2) - 1)
    (scale : Nat)
    (leftTest : SchwartzMap (Section43SpatialSpace d 1) Complex)
    (rightTest : SchwartzMap (Section43SpatialSpace d (qRight + 2)) Complex) :
    let i := equation621LeftEndpointGeneratorIndex qRight hindex
    let E := rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
      S depth P A R H.toContinuousTranslationData
    DifferentiableOn Complex
      (rootedReflectedGlobalLeftEndpointArbitraryCandidate
        P A R H.toContinuousTranslationData lgc qRight hindex scale
          leftTest rightTest)
      (E.radialNativeDomain i) := by
  dsimp only
  let i := equation621LeftEndpointGeneratorIndex qRight hindex
  let T := H.toContinuousTranslationData
  let DRight := rootedRightNontrivialReflectedGramSpatialSourceData
    S depth P A R (equation621LeftEndpointGeneratorIndex qRight hindex)
      (q := qRight) rfl
  let E := rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
    S depth P A R T
  have hleft : DifferentiableOn Complex
      (T.leftArbitrarySpatialGeneratorField i scale leftTest)
      (E.radialLeftDomain i) := by
    have hparam : ∀ z : Fin (i.n - 1) -> Complex, z = 0 := by
      intro z
      funext a
      exfalso
      have ha := a.isLt
      have hn : i.n = 1 := by
        rfl
      omega
    have hconst : T.leftArbitrarySpatialGeneratorField i scale leftTest =
        fun _ => T.leftArbitrarySpatialGeneratorField i scale leftTest 0 := by
      funext z
      congr 1
      exact hparam z
    rw [hconst]
    exact differentiableOn_const
      (c := T.leftArbitrarySpatialGeneratorField i scale leftTest 0)
  have hrightRaw : DifferentiableOn Complex
      (rootedReflectedGlobalLeftEndpointRightArbitraryField
        P A R T qRight hindex scale rightTest)
      (E.radialRightDomain i) := by
    apply (DRight.reflectedGram.atlas.generatedSpatialField_holomorphic
      DRight.sourceCLM (scale + T.commonTailStart i) rightTest).mono
    intro z hz
    have hz' := E.radialRightDomain_subset i hz
    simpa [E, DRight, equation621LeftEndpointGeneratorIndex,
      rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData,
      GeneratorOpenHilbertFieldScaleFamilyRealEdgeData.ofBlocks,
      rootedReflectedGramRightGeneratorOpenFieldScaleBlockRealEdgeData,
      rootedRightNontrivialReflectedGramOpenFieldScaleBlockRealEdgeData,
      ReflectedGramSpatialSourceData.toOpenFieldScaleBlockRealEdgeData,
      rootedScaleShiftOpenFieldBlock,
      rootedReflectedGlobalLeftEndpointRightArbitraryField] using hz'.1
  have hright : DifferentiableOn Complex
      (rootedReflectedGlobalLeftEndpointRootSmearedRightArbitraryField
        P A R T lgc qRight hindex scale rightTest)
      (E.radialRightDomain i) := by
    exact (differentiableOn_const
      (c := T.semigroupBridgeRootOperator lgc i scale)).clm_apply hrightRaw
  simpa [rootedReflectedGlobalLeftEndpointArbitraryCandidate, i, E,
    equation621LeftEndpointGeneratorIndex,
    GeneratorOpenHilbertFieldScaleFamilyRealEdgeData.radialNativeDomain] using
    differentiableOn_generatorSemigroupCandidate OS lgc i
      (E.radialLeftDomain_open i) (E.radialRightDomain_open i)
      hleft hright

theorem rootedReflectedGlobalLeftEndpointArbitraryCandidate_eq_local_on_commonRadial
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qRight : Nat)
    (hindex : k = 1 + (qRight + 2) - 1)
    (scale : Nat)
    (leftTest : SchwartzMap (Section43SpatialSpace d 1) Complex)
    (rightTest : SchwartzMap (Section43SpatialSpace d (qRight + 2)) Complex)
    (z : OSIITimeGapSpace k)
    (hz : z ∈ equation621CommonRadialCarrier P A R H
      (equation621LeftEndpointGeneratorIndex qRight hindex)) :
    rootedReflectedGlobalLeftEndpointArbitraryCandidate
        P A R H.toContinuousTranslationData lgc qRight hindex scale
          leftTest rightTest
        (generatorChronologicalParameterComplexCLE
          (equation621LeftEndpointGeneratorIndex qRight hindex) z) =
      H.toContinuousTranslationData.rootSmearedArbitrarySpatialGeneratorCandidate
        lgc (equation621LeftEndpointGeneratorIndex qRight hindex)
        scale leftTest rightTest
        (generatorChronologicalParameterComplexCLE
          (equation621LeftEndpointGeneratorIndex qRight hindex) z) := by
  let i := equation621LeftEndpointGeneratorIndex qRight hindex
  have hkernels :=
    equation621CommonRadialCarrier_targetParameters_mem_commonKernels
      P A R H i z hz
  dsimp only [i] at hkernels
  have hkright := hkernels.2
  change equation621TargetRightParameter i z ∈ openZeroConvexKernel
    ((rootedRightNontrivialReflectedGramSpatialSourceData S depth P A R i
      (q := qRight) rfl).reflectedGram.atlas.spatialLinearDomain ∩
      (H.right i).domain) at hkright
  have hright := rootedRightArbitrarySpatialField_eq_reflectedGram
    P A R H 1 qRight (by omega) (by omega) hindex
    scale rightTest (equation621TargetRightParameter i z) hkright
  change @inner Complex (OSHilbertSpace OS) _
      (H.toContinuousTranslationData.leftArbitrarySpatialGeneratorField
        i scale leftTest (equation621TargetLeftParameter i z))
      (osTimeShiftHilbertComplex OS lgc
        ((generatorChronologicalParameterComplexCLE i z) i.bridgeGlobalIndex)
        (H.toContinuousTranslationData.semigroupBridgeRootOperator lgc i scale
          (rootedReflectedGlobalLeftEndpointRightArbitraryField
            P A R H.toContinuousTranslationData qRight hindex scale rightTest
            (equation621TargetRightParameter i z)))) = _
  rw [show
      rootedReflectedGlobalLeftEndpointRightArbitraryField
          P A R H.toContinuousTranslationData qRight hindex scale rightTest
          (equation621TargetRightParameter i z) =
        H.toContinuousTranslationData.rightArbitrarySpatialGeneratorField
          i scale rightTest (equation621TargetRightParameter i z) by
    exact hright]
  change _ = @inner Complex (OSHilbertSpace OS) _ _ _
  rfl

theorem rootedAbsoluteProductReflectedScalarSum_eq_leftEndpointCandidate_on_radial
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qRight : Nat)
    (hindex : k = 1 + (qRight + 2) - 1)
    (spatialApprox : Section43ProductTimeApproximateIdentity ((k + 1) * d))
    (x : Fin (k * d) -> Real)
    (N scale : Nat)
    (z : OSIITimeGapSpace k)
    (hz : z ∈
      (rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
        S depth P A R H.toContinuousTranslationData).radialChronologicalDomain
          (equation621LeftEndpointGeneratorIndex qRight hindex)) :
    let i := equation621LeftEndpointGeneratorIndex qRight hindex
    let lift := rootedAbsoluteProductReflectedLift spatialApprox i N
    let chi := spatialApprox.absoluteProductTargetSpatialApproxIdentity.section43Probe x N
    (rootedReflectedGramRootSmearedGlobalFamily
        S depth P lgc A R H).spatialHermiteScalarSum
        lgc
        ((GeneratorHermiteHilbertFieldFamilyData.generatorSplitGlobalSpatialPushforwardCLM
          (d := d) i).comp lift)
        i scale (generatorChronologicalParameterComplexCLE i z) chi =
      rootedReflectedGlobalLeftEndpointArbitraryCandidate
        P A R H.toContinuousTranslationData lgc qRight hindex scale
        (RootedA0BlockContinuousTranslationData.positiveBlockSpatialTest
          (d := d) i.hn
          (RootedA0BlockContinuousTranslationData.absoluteProductTargetLeftSpatialTest
            spatialApprox i x N))
        (RootedA0BlockContinuousTranslationData.positiveBlockSpatialTest
          (d := d) i.hm
          (RootedA0BlockContinuousTranslationData.absoluteProductTargetRightSpatialTest
            spatialApprox i x N))
        (generatorChronologicalParameterComplexCLE i z) := by
  dsimp only
  let i := equation621LeftEndpointGeneratorIndex qRight hindex
  let lift := rootedAbsoluteProductReflectedLift spatialApprox i N
  let chi := spatialApprox.absoluteProductTargetSpatialApproxIdentity.section43Probe x N
  let E := rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
    S depth P A R H.toContinuousTranslationData
  let B := rootedReflectedGramRootSmearedGlobalFamily S depth P lgc A R H
  let U := E.radialChronologicalDomain i
  let seed := selectedEquation621CommonRadialRealSeedData P A R H
  let leftTest := RootedA0BlockContinuousTranslationData.positiveBlockSpatialTest
    (d := d) i.hn
    (RootedA0BlockContinuousTranslationData.absoluteProductTargetLeftSpatialTest
      spatialApprox i x N)
  let rightTest := RootedA0BlockContinuousTranslationData.positiveBlockSpatialTest
    (d := d) i.hm
    (RootedA0BlockContinuousTranslationData.absoluteProductTargetRightSpatialTest
      spatialApprox i x N)
  let f : OSIITimeGapSpace k -> Complex := fun w =>
    B.spatialHermiteScalarSum lgc
      ((GeneratorHermiteHilbertFieldFamilyData.generatorSplitGlobalSpatialPushforwardCLM
        (d := d) i).comp lift)
      i scale (generatorChronologicalParameterComplexCLE i w) chi
  let g : OSIITimeGapSpace k -> Complex := fun w =>
    rootedReflectedGlobalLeftEndpointArbitraryCandidate
      P A R H.toContinuousTranslationData lgc qRight hindex scale
        leftTest rightTest (generatorChronologicalParameterComplexCLE i w)
  have hU_open : IsOpen U := E.radialChronologicalDomain_open i
  have hU_connected : IsConnected U := by
    obtain ⟨tau, htau⟩ := seed.realRegion_nonempty
    have hc : osiiPositiveRealTimeEmbed tau ∈ U := by
      have hcommon :=
        equation621CommonRadialRealSeed_mem_carrier P A R H i tau htau
      exact hcommon.1
    have hpath := E.radialChronologicalDomain_inter_isPathConnected
      E i i hc hc
    simpa [U] using hpath.isConnected
  have hf : DifferentiableOn Complex f U := by
    apply DifferentiableOn.comp
      (B.spatialHermiteScalarSum_differentiableOn lgc
        ((GeneratorHermiteHilbertFieldFamilyData.generatorSplitGlobalSpatialPushforwardCLM
          (d := d) i).comp lift) i scale chi)
    · exact (generatorChronologicalParameterComplexCLE i).differentiable.differentiableOn
    · intro w hw
      have hdomain := E.radialChronologicalDomain_subset i hw
      change generatorChronologicalParameterComplexCLE i w ∈
        (rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
          S depth P A R H.toContinuousTranslationData).domain i
      exact hdomain
  have hg : DifferentiableOn Complex g U := by
    apply DifferentiableOn.comp
      (rootedReflectedGlobalLeftEndpointArbitraryCandidate_holomorphic
        P A R H lgc qRight hindex scale leftTest rightTest)
    · exact (generatorChronologicalParameterComplexCLE i).differentiable.differentiableOn
    · intro w hw
      exact hw
  have hreal : forall tau, tau ∈ seed.realRegion ->
      f (SCV.realToComplex tau) = g (SCV.realToComplex tau) := by
    intro tau htau
    rw [show SCV.realToComplex tau = osiiPositiveRealTimeEmbed tau by rfl]
    have hcommon :=
      equation621CommonRadialRealSeed_mem_carrier P A R H i tau htau
    have hlocal :=
      rootedAbsoluteProductReflectedScalarSum_eq_localCandidate_on_realSeed
        P A R H lgc i spatialApprox x N scale tau htau
    have hcandidate :=
      rootedReflectedGlobalLeftEndpointArbitraryCandidate_eq_local_on_commonRadial
        P A R H lgc qRight hindex scale leftTest rightTest
          (osiiPositiveRealTimeEmbed tau) hcommon
    exact hlocal.trans hcandidate.symm
  have hseed_mem : forall tau, tau ∈ seed.realRegion ->
      SCV.realToComplex tau ∈ U := by
    intro tau htau
    rw [show SCV.realToComplex tau = osiiPositiveRealTimeEmbed tau by rfl]
    exact (equation621CommonRadialRealSeed_mem_carrier
      P A R H i tau htau).1
  have hzero := SCV.identity_theorem_totally_real
    hU_open hU_connected (hf.sub hg)
    seed.realRegion_open seed.realRegion_nonempty hseed_mem
    (fun tau htau => sub_eq_zero.mpr (hreal tau htau))
    z hz
  exact sub_eq_zero.mp hzero

noncomputable def rootedReflectedGlobalRightEndpointLeftArbitraryField
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockContinuousTranslationData OS A R)
    (qLeft : Nat)
    (hindex : k = (qLeft + 2) + 1 - 1)
    (scale : Nat)
    (test : SchwartzMap (Section43SpatialSpace d (qLeft + 2)) Complex) :
    (Fin (qLeft + 1) -> Complex) -> OSHilbertSpace OS :=
  let i := equation621RightEndpointGeneratorIndex qLeft hindex
  let D := rootedLeftNontrivialReflectedGramSpatialSourceData
    S depth P A R i (q := qLeft) rfl
  fun z => D.reflectedGram.atlas.gram.anchoredAtlasField
    D.reflectedGram.atlas.sourceStage.stage
    D.reflectedGram.atlas.sourceStage.germ
    (D.sourceCLM (scale + H.commonTailStart i) test) z

noncomputable def rootedReflectedGlobalRightEndpointArbitraryCandidate
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockContinuousTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qLeft : Nat)
    (hindex : k = (qLeft + 2) + 1 - 1)
    (scale : Nat)
    (leftTest : SchwartzMap (Section43SpatialSpace d (qLeft + 2)) Complex)
    (rightTest : SchwartzMap (Section43SpatialSpace d 1) Complex) :
    OSIITimeGapSpace k -> Complex :=
  let i := equation621RightEndpointGeneratorIndex qLeft hindex
  generatorSemigroupCandidate OS lgc i
    (rootedReflectedGlobalRightEndpointLeftArbitraryField
      P A R H qLeft hindex scale leftTest)
    (H.rootSmearedRightArbitrarySpatialGeneratorField
      lgc i scale rightTest)

theorem rootedReflectedGlobalRightEndpointArbitraryCandidate_holomorphic
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qLeft : Nat)
    (hindex : k = (qLeft + 2) + 1 - 1)
    (scale : Nat)
    (leftTest : SchwartzMap (Section43SpatialSpace d (qLeft + 2)) Complex)
    (rightTest : SchwartzMap (Section43SpatialSpace d 1) Complex) :
    let i := equation621RightEndpointGeneratorIndex qLeft hindex
    let E := rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
      S depth P A R H.toContinuousTranslationData
    DifferentiableOn Complex
      (rootedReflectedGlobalRightEndpointArbitraryCandidate
        P A R H.toContinuousTranslationData lgc qLeft hindex scale
          leftTest rightTest)
      (E.radialNativeDomain i) := by
  dsimp only
  let i := equation621RightEndpointGeneratorIndex qLeft hindex
  let T := H.toContinuousTranslationData
  let DLeft := rootedLeftNontrivialReflectedGramSpatialSourceData
    S depth P A R (equation621RightEndpointGeneratorIndex qLeft hindex)
      (q := qLeft) rfl
  let E := rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
    S depth P A R T
  have hleft : DifferentiableOn Complex
      (rootedReflectedGlobalRightEndpointLeftArbitraryField
        P A R T qLeft hindex scale leftTest)
      (E.radialLeftDomain i) := by
    apply (DLeft.reflectedGram.atlas.generatedSpatialField_holomorphic
      DLeft.sourceCLM (scale + T.commonTailStart i) leftTest).mono
    intro z hz
    have hz' := E.radialLeftDomain_subset i hz
    simpa [E, DLeft, equation621RightEndpointGeneratorIndex,
      rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData,
      GeneratorOpenHilbertFieldScaleFamilyRealEdgeData.ofBlocks,
      rootedReflectedGramLeftGeneratorOpenFieldScaleBlockRealEdgeData,
      rootedLeftNontrivialReflectedGramOpenFieldScaleBlockRealEdgeData,
      ReflectedGramSpatialSourceData.toOpenFieldScaleBlockRealEdgeData,
      rootedScaleShiftOpenFieldBlock,
      rootedReflectedGlobalRightEndpointLeftArbitraryField] using hz'.1
  have hright : DifferentiableOn Complex
      (T.rootSmearedRightArbitrarySpatialGeneratorField lgc i scale rightTest)
      (E.radialRightDomain i) := by
    have hparam : ∀ z : Fin (i.m - 1) -> Complex, z = 0 := by
      intro z
      funext a
      exfalso
      have ha := a.isLt
      have hm : i.m = 1 := by
        rfl
      omega
    have hconst : T.rootSmearedRightArbitrarySpatialGeneratorField
        lgc i scale rightTest =
          fun _ => T.rootSmearedRightArbitrarySpatialGeneratorField
            lgc i scale rightTest 0 := by
      funext z
      congr 1
      exact hparam z
    rw [hconst]
    exact differentiableOn_const
      (c := T.rootSmearedRightArbitrarySpatialGeneratorField
        lgc i scale rightTest 0)
  simpa [rootedReflectedGlobalRightEndpointArbitraryCandidate, i, E,
    equation621RightEndpointGeneratorIndex,
    GeneratorOpenHilbertFieldScaleFamilyRealEdgeData.radialNativeDomain] using
    differentiableOn_generatorSemigroupCandidate OS lgc i
      (E.radialLeftDomain_open i) (E.radialRightDomain_open i)
      hleft hright

theorem rootedReflectedGlobalRightEndpointArbitraryCandidate_eq_local_on_commonRadial
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qLeft : Nat)
    (hindex : k = (qLeft + 2) + 1 - 1)
    (scale : Nat)
    (leftTest : SchwartzMap (Section43SpatialSpace d (qLeft + 2)) Complex)
    (rightTest : SchwartzMap (Section43SpatialSpace d 1) Complex)
    (z : OSIITimeGapSpace k)
    (hz : z ∈ equation621CommonRadialCarrier P A R H
      (equation621RightEndpointGeneratorIndex qLeft hindex)) :
    rootedReflectedGlobalRightEndpointArbitraryCandidate
        P A R H.toContinuousTranslationData lgc qLeft hindex scale
          leftTest rightTest
        (generatorChronologicalParameterComplexCLE
          (equation621RightEndpointGeneratorIndex qLeft hindex) z) =
      H.toContinuousTranslationData.rootSmearedArbitrarySpatialGeneratorCandidate
        lgc (equation621RightEndpointGeneratorIndex qLeft hindex)
        scale leftTest rightTest
        (generatorChronologicalParameterComplexCLE
          (equation621RightEndpointGeneratorIndex qLeft hindex) z) := by
  let i := equation621RightEndpointGeneratorIndex qLeft hindex
  have hkernels :=
    equation621CommonRadialCarrier_targetParameters_mem_commonKernels
      P A R H i z hz
  dsimp only [i] at hkernels
  have hkleft := hkernels.1
  change equation621TargetLeftParameter i z ∈ openZeroConvexKernel
    ((rootedLeftNontrivialReflectedGramSpatialSourceData S depth P A R i
      (q := qLeft) rfl).reflectedGram.atlas.spatialLinearDomain ∩
      (H.left i).domain) at hkleft
  have hleft := rootedLeftArbitrarySpatialField_eq_reflectedGram
    P A R H qLeft 1 (by omega) (by omega) hindex
    scale leftTest (equation621TargetLeftParameter i z) hkleft
  change @inner Complex (OSHilbertSpace OS) _
      (rootedReflectedGlobalRightEndpointLeftArbitraryField
        P A R H.toContinuousTranslationData qLeft hindex scale leftTest
          (equation621TargetLeftParameter i z))
      (osTimeShiftHilbertComplex OS lgc
        ((generatorChronologicalParameterComplexCLE i z) i.bridgeGlobalIndex)
        (H.toContinuousTranslationData.rootSmearedRightArbitrarySpatialGeneratorField
          lgc i scale rightTest (equation621TargetRightParameter i z))) = _
  rw [show rootedReflectedGlobalRightEndpointLeftArbitraryField
        P A R H.toContinuousTranslationData qLeft hindex scale leftTest
          (equation621TargetLeftParameter i z) =
      H.toContinuousTranslationData.leftArbitrarySpatialGeneratorField
        i scale leftTest (equation621TargetLeftParameter i z) by
    exact hleft]
  rfl

theorem rootedAbsoluteProductReflectedScalarSum_eq_rightEndpointCandidate_on_radial
    {I : Section43ProductTimeApproximateIdentity k}
    {anchor : Fin k -> Real}
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (lgc : OSLinearGrowthCondition d OS)
    (qLeft : Nat)
    (hindex : k = (qLeft + 2) + 1 - 1)
    (spatialApprox : Section43ProductTimeApproximateIdentity ((k + 1) * d))
    (x : Fin (k * d) -> Real)
    (N scale : Nat)
    (z : OSIITimeGapSpace k)
    (hz : z ∈
      (rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
        S depth P A R H.toContinuousTranslationData).radialChronologicalDomain
          (equation621RightEndpointGeneratorIndex qLeft hindex)) :
    let i := equation621RightEndpointGeneratorIndex qLeft hindex
    let lift := rootedAbsoluteProductReflectedLift spatialApprox i N
    let chi := spatialApprox.absoluteProductTargetSpatialApproxIdentity.section43Probe x N
    (rootedReflectedGramRootSmearedGlobalFamily
        S depth P lgc A R H).spatialHermiteScalarSum
        lgc
        ((GeneratorHermiteHilbertFieldFamilyData.generatorSplitGlobalSpatialPushforwardCLM
          (d := d) i).comp lift)
        i scale (generatorChronologicalParameterComplexCLE i z) chi =
      rootedReflectedGlobalRightEndpointArbitraryCandidate
        P A R H.toContinuousTranslationData lgc qLeft hindex scale
        (RootedA0BlockContinuousTranslationData.positiveBlockSpatialTest
          (d := d) i.hn
          (RootedA0BlockContinuousTranslationData.absoluteProductTargetLeftSpatialTest
            spatialApprox i x N))
        (RootedA0BlockContinuousTranslationData.positiveBlockSpatialTest
          (d := d) i.hm
          (RootedA0BlockContinuousTranslationData.absoluteProductTargetRightSpatialTest
            spatialApprox i x N))
        (generatorChronologicalParameterComplexCLE i z) := by
  dsimp only
  let i := equation621RightEndpointGeneratorIndex qLeft hindex
  let lift := rootedAbsoluteProductReflectedLift spatialApprox i N
  let chi := spatialApprox.absoluteProductTargetSpatialApproxIdentity.section43Probe x N
  let E := rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
    S depth P A R H.toContinuousTranslationData
  let B := rootedReflectedGramRootSmearedGlobalFamily S depth P lgc A R H
  let U := E.radialChronologicalDomain i
  let seed := selectedEquation621CommonRadialRealSeedData P A R H
  let leftTest := RootedA0BlockContinuousTranslationData.positiveBlockSpatialTest
    (d := d) i.hn
    (RootedA0BlockContinuousTranslationData.absoluteProductTargetLeftSpatialTest
      spatialApprox i x N)
  let rightTest := RootedA0BlockContinuousTranslationData.positiveBlockSpatialTest
    (d := d) i.hm
    (RootedA0BlockContinuousTranslationData.absoluteProductTargetRightSpatialTest
      spatialApprox i x N)
  let f : OSIITimeGapSpace k -> Complex := fun w =>
    B.spatialHermiteScalarSum lgc
      ((GeneratorHermiteHilbertFieldFamilyData.generatorSplitGlobalSpatialPushforwardCLM
        (d := d) i).comp lift)
      i scale (generatorChronologicalParameterComplexCLE i w) chi
  let g : OSIITimeGapSpace k -> Complex := fun w =>
    rootedReflectedGlobalRightEndpointArbitraryCandidate
      P A R H.toContinuousTranslationData lgc qLeft hindex scale
        leftTest rightTest (generatorChronologicalParameterComplexCLE i w)
  have hU_open : IsOpen U := E.radialChronologicalDomain_open i
  have hU_connected : IsConnected U := by
    obtain ⟨tau, htau⟩ := seed.realRegion_nonempty
    have hc : osiiPositiveRealTimeEmbed tau ∈ U :=
      (equation621CommonRadialRealSeed_mem_carrier P A R H i tau htau).1
    have hpath := E.radialChronologicalDomain_inter_isPathConnected
      E i i hc hc
    simpa [U] using hpath.isConnected
  have hf : DifferentiableOn Complex f U := by
    apply DifferentiableOn.comp
      (B.spatialHermiteScalarSum_differentiableOn lgc
        ((GeneratorHermiteHilbertFieldFamilyData.generatorSplitGlobalSpatialPushforwardCLM
          (d := d) i).comp lift) i scale chi)
    · exact (generatorChronologicalParameterComplexCLE i).differentiable.differentiableOn
    · intro w hw
      have hdomain := E.radialChronologicalDomain_subset i hw
      change generatorChronologicalParameterComplexCLE i w ∈
        (rootedReflectedGramGeneratorOpenHilbertFieldScaleFamilyRealEdgeData
          S depth P A R H.toContinuousTranslationData).domain i
      exact hdomain
  have hg : DifferentiableOn Complex g U := by
    apply DifferentiableOn.comp
      (rootedReflectedGlobalRightEndpointArbitraryCandidate_holomorphic
        P A R H lgc qLeft hindex scale leftTest rightTest)
    · exact (generatorChronologicalParameterComplexCLE i).differentiable.differentiableOn
    · intro w hw
      exact hw
  have hreal : forall tau, tau ∈ seed.realRegion ->
      f (SCV.realToComplex tau) = g (SCV.realToComplex tau) := by
    intro tau htau
    rw [show SCV.realToComplex tau = osiiPositiveRealTimeEmbed tau by rfl]
    have hcommon :=
      equation621CommonRadialRealSeed_mem_carrier P A R H i tau htau
    have hlocal :=
      rootedAbsoluteProductReflectedScalarSum_eq_localCandidate_on_realSeed
        P A R H lgc i spatialApprox x N scale tau htau
    have hcandidate :=
      rootedReflectedGlobalRightEndpointArbitraryCandidate_eq_local_on_commonRadial
        P A R H lgc qLeft hindex scale leftTest rightTest
          (osiiPositiveRealTimeEmbed tau) hcommon
    exact hlocal.trans hcandidate.symm
  have hseed_mem : forall tau, tau ∈ seed.realRegion ->
      SCV.realToComplex tau ∈ U := by
    intro tau htau
    rw [show SCV.realToComplex tau = osiiPositiveRealTimeEmbed tau by rfl]
    exact (equation621CommonRadialRealSeed_mem_carrier
      P A R H i tau htau).1
  have hzero := SCV.identity_theorem_totally_real
    hU_open hU_connected (hf.sub hg)
    seed.realRegion_open seed.realRegion_nonempty hseed_mem
    (fun tau htau => sub_eq_zero.mpr (hreal tau htau))
    z hz
  exact sub_eq_zero.mp hzero

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity
end OSIIChapterV
end OSReconstruction
