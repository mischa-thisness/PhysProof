/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketBlockFamilies
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVDeltaHilbertLimit
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialReflectedA0Factorization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReflectedMovingSliceBridge
public import OSReconstruction.SCV.DistributionalRepresentationGluing
public import Mathlib.Analysis.Complex.Tietze
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairMultiGapDistributionHolomorphy

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV

open OSIIAxisPairSourcewiseFlatCrossData.GaussianCMMFamily

namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData
namespace ReflectedA0BlockConvergenceData

variable {d k : ℕ} [NeZero d] [NeZero k]
variable
  {I : Section43ProductTimeApproximateIdentity k}
  {anchor : Fin k → ℝ}
  {OS : ChronologicalSchwingerData d}
  {A : AnchoredPacketTimeShellFamilyData (d := d) I anchor}

/-- The left product-Hermite block, transported to the syntactic particle
count used by the fixed-head A0 source. -/
noncomputable def leftHeadSpatialHermiteBlock
    (i : GeneratorIndex k) (mode : ℕ) :
    SchwartzMap (Section43SpatialSpace d ((i.n - 1) + 1)) ℂ :=
  (cast
    (congrArg
      (fun q =>
        ContinuousMultilinearMap ℂ
          (fun _ : Fin i.n => SchwartzMap (Fin d → ℝ) ℂ)
          (SchwartzMap (Section43SpatialSpace d q) ℂ))
      (Nat.sub_add_cancel i.hn).symm)
      ((section43SpatialSchwartzParticleCLE d i.n).symm.toContinuousLinearMap
        |>.compContinuousMultilinearMap
          (SchwartzMap.productTensorMLM i.n)))
    (fun a =>
      complexifyRealSchwartz
        (GaussianField.DyninMityaginSpace.basis
          (E := SchwartzMap (Fin d → ℝ) ℝ)
          (GaussianField.productBasisIndices
            (D := Fin d → ℝ) (k + 1) (Nat.succ_pos k) mode
            (i.leftAbsoluteIndex a))))

/-- The right product-Hermite block, transported to the syntactic particle
count used by the fixed-head A0 source. -/
noncomputable def rightHeadSpatialHermiteBlock
    (i : GeneratorIndex k) (mode : ℕ) :
    SchwartzMap (Section43SpatialSpace d ((i.m - 1) + 1)) ℂ :=
  (cast
    (congrArg
      (fun q =>
        ContinuousMultilinearMap ℂ
          (fun _ : Fin i.m => SchwartzMap (Fin d → ℝ) ℂ)
          (SchwartzMap (Section43SpatialSpace d q) ℂ))
      (Nat.sub_add_cancel i.hm).symm)
      ((section43SpatialSchwartzParticleCLE d i.m).symm.toContinuousLinearMap
        |>.compContinuousMultilinearMap
          (SchwartzMap.productTensorMLM i.m)))
    (fun b =>
      complexifyRealSchwartz
        (GaussianField.DyninMityaginSpace.basis
          (E := SchwartzMap (Fin d → ℝ) ℝ)
          (GaussianField.productBasisIndices
            (D := Fin d → ℝ) (k + 1) (Nat.succ_pos k) mode
            (i.rightAbsoluteIndex b))))

end ReflectedA0BlockConvergenceData
end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity
end OSIIChapterV
end OSReconstruction
