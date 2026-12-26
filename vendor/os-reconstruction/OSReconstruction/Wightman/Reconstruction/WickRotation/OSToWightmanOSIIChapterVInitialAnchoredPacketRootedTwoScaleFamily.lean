/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedPacketScaleNormalFamily
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorTwoScaleAssembly
public import OSReconstruction.SCV.SchwartzFiniteSeminormBound

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV

namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

variable {d k : ℕ} [NeZero d] [NeZero k]
variable
  {I : Section43ProductTimeApproximateIdentity k}
  {anchor : Fin k → ℝ}
  {OS : ChronologicalSchwingerData d}
  {A : AnchoredPacketTimeShellFamilyData (d := d) I anchor}
  {R : TripleConvolutionRootData I}

/-- A chosen original-OS packet-scale Vitali limit, retaining its genuine
distributional Schwinger edge for later split comparison. -/
structure RootedPacketScaleLimitDataOfOS
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (i : GeneratorIndex k)
    (F : SchwartzMap (Section43SpatialSpace d (k + 1)) ℂ) where
  limit : OSIITimeGapSpace k → ℂ
  reducedCurrent : SchwartzNPoint d k →L[ℂ] ℂ
  realRegion : Set (Fin k → ℝ)
  realRegion_open : IsOpen realRegion
  realRegion_nonempty : realRegion.Nonempty
  real_mem :
    ∀ ξ ∈ realRegion,
      osiiPositiveRealTimeEmbed ξ ∈
        generatorSemigroupDomain i
          (H.toContinuousTranslationData.left i).domain
          (H.toContinuousTranslationData.right i).domain
  locallyUniform :
    TendstoLocallyUniformlyOn
      (fun timeScale z =>
        H.toContinuousTranslationData.rootSmearedSpatialHermiteGeneratorSumOfOS
          i timeScale z F)
      limit atTop
      (generatorSemigroupDomain i
        (H.toContinuousTranslationData.left i).domain
        (H.toContinuousTranslationData.right i).domain)
  holomorphic :
    DifferentiableOn ℂ limit
      (generatorSemigroupDomain i
        (H.toContinuousTranslationData.left i).domain
        (H.toContinuousTranslationData.right i).domain)
  real_representation :
    ∀ φ : SchwartzMap (Fin k → ℝ) ℂ,
      SCV.SupportsInOpen
          (φ : (Fin k → ℝ) → ℂ) realRegion →
        ∫ ξ : Fin k → ℝ,
            limit (osiiPositiveRealTimeEmbed ξ) * φ ξ =
          reducedCurrent
            (section43NPointTimeSpatialTensor d k
              (generatorChronologicalPullbackTest i anchor φ)
              (section43SpatialHeadMarginal F))

/-- Compatibility type for the genuine original-OS Vitali limit. -/
abbrev RootedPacketScaleLimitData
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (_lgc : OSLinearGrowthCondition d OS)
    (i : GeneratorIndex k)
    (F : SchwartzMap (Section43SpatialSpace d (k + 1)) ℂ) :=
  RootedPacketScaleLimitDataOfOS H i F

/-- Choose the genuine original-OS rooted packet-scale Vitali limit. -/
noncomputable def rootedPacketScaleLimitDataOfOS
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (i : GeneratorIndex k)
    (F : SchwartzMap (Section43SpatialSpace d (k + 1)) ℂ) :
    RootedPacketScaleLimitDataOfOS H i F := by
  let hexists :=
    H.exists_tendstoLocallyUniformlyOn_rootSmearedSpatialHermiteGeneratorSumOfOS_packetScale
      i F
  let limit := Classical.choose hexists
  let hlimit_exists := Classical.choose_spec hexists
  let L := Classical.choose hlimit_exists
  let hregion_exists := Classical.choose_spec hlimit_exists
  let V := Classical.choose hregion_exists
  have hspec := Classical.choose_spec hregion_exists
  exact {
    limit := limit
    reducedCurrent := L
    realRegion := V
    realRegion_open := hspec.1
    realRegion_nonempty := hspec.2.1
    real_mem := hspec.2.2.1
    locallyUniform := hspec.2.2.2.1
    holomorphic := hspec.2.2.2.2.1
    real_representation := hspec.2.2.2.2.2
  }

/-- Compatibility presentation of the original-OS rooted Vitali limit. -/
noncomputable def rootedPacketScaleLimitData
    (H : RootedA0BlockHolomorphicTranslationData OS A R)
    (_lgc : OSLinearGrowthCondition d OS)
    (i : GeneratorIndex k)
    (F : SchwartzMap (Section43SpatialSpace d (k + 1)) ℂ) :
    RootedPacketScaleLimitData H _lgc i F :=
  rootedPacketScaleLimitDataOfOS H i F

/-- Select the rooted packet shell while keeping its approximate identity and
triple-convolution roots fixed before the anchor.  This coherence is needed
by later recursive estimates whose constants are chosen before the moving
anchor/profile. -/
noncomputable def selectedRootedAnchoredPacketTimeShellFamilyData
    (anchor : Fin k → ℝ)
    (hanchor : anchor ∈ section43TimeStrictPositiveRegion k) :
    RootedAnchoredPacketTimeShellFamilyData (d := d) anchor := by
  let I := fixedTripleConvolutionApproximateIdentity k
  let R := fixedTripleConvolutionRootData k
  let A := Classical.choose
    (exists_anchoredPacketTimeShellFamilyData_zeroTail
      (d := d) I anchor hanchor)
  exact {
    approximateIdentity := I
    roots := R
    packet := A }

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity
end OSIIChapterV
end OSReconstruction
