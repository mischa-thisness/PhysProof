/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSchwinger
public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialMultiGapContinuity
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedRankedReflectedGram
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVUniversalCompactCarrierAnchoredAtlas
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVMovingSliceDistribution
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorChronologicalCoordinates
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVLogarithmicGeneratorDomains
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorRealEdge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorBranchGeometry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialMultiGapTargetGeometry
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.SCV.DistributionalEOWSupport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStrictGeneratedPointedDepthInduction
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialMultiGapBoundedTarget
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairProductSourceAdapter

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Classical

namespace OSReconstruction

namespace OSIIChapterV

variable {d n : Nat} [NeZero d]
variable {K L : Set (Fin n -> Real)}

/-- Inclusion of one fixed-carrier source space into a larger carrier. -/
noncomputable def uniformCompactTimeSourceMonoCLM
    (hKL : K ⊆ L) :
    UniformCompactTimeSource d n K →L[Complex]
      UniformCompactTimeSource d n L :=
  (uniformCompactTimeSourceSubmodule d n K).subtypeL.codRestrict
    (uniformCompactTimeSourceSubmodule d n L)
    (fun a => by
      intro x hx
      exact hKL (a.2 x hx))

@[simp] theorem uniformCompactTimeSourceMonoCLM_source
    (hKL : K ⊆ L)
    (a : UniformCompactTimeSource d n K) :
    UniformCompactTimeSource.source
        (uniformCompactTimeSourceMonoCLM hKL a) =
      UniformCompactTimeSource.source a :=
  rfl

end OSIIChapterV

end OSReconstruction
