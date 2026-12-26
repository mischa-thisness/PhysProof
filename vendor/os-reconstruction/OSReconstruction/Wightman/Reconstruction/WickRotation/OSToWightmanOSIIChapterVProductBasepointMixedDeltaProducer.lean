/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.SCV.SchwartzComplete
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialPositiveProductBasepointFamily
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialSpatialFactorExhaustion
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVProductBasepointMixedDelta
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVUniformMixedDeltaGram

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV
namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

variable {d q : ℕ} [NeZero d]
variable
  {I : Section43ProductTimeApproximateIdentity (q + 1)}
  {anchor : Fin (q + 1) → ℝ}

/-- At each shrinking time scale, the product-basepoint construction is a
continuous linear map from the reduced spatial Schwartz space to the OS
Hilbert space. -/
noncomputable def positiveProductBasepointVectorCLM
    (OS : ChronologicalSchwingerData d)
    (A :
      AnchoredPacketTimeShellFamilyData
        (d := d) I anchor)
    (N : ℕ) :
    SchwartzMap (Section43SpatialSpace d (q + 1)) ℂ →L[ℂ]
      OSHilbertSpace OS :=
  (osiiPositiveTimeSingleVectorCLM OS ((q + 1) + 1)).comp
    ((section43PositiveTimeSpatialSourceCLM d ((q + 1) + 1)
      (A.positiveProductBasepointTimeSource N)).comp
        (section43SpatialBasepointLiftCLM d (q + 1)
          (normalizedSpatialBasepointCutoff d).toSchwartz))

@[simp]
theorem positiveProductBasepointVectorCLM_apply
    (OS : ChronologicalSchwingerData d)
    (A :
      AnchoredPacketTimeShellFamilyData
        (d := d) I anchor)
    (N : ℕ)
    (χ : SchwartzMap
      (Section43SpatialSpace d (q + 1)) ℂ) :
    A.positiveProductBasepointVectorCLM OS N χ =
      osiiPositiveTimeSingleVectorCLM OS ((q + 1) + 1)
        (A.positiveProductBasepointSource N χ) :=
  rfl

/-- The scalar selected by the internal-gap delta limit when the fixed
positive head is paired with an arbitrary full spatial block. -/
def positiveHeadSpatialMixedKernelCenterValue
    (stage : OSIITimeContinuationStage d
      ((q + 1) + ((q + 1) + 1)))
    (ρ : SchwartzMap
      (Fin ((q + 1) + ((q + 1) + 1)) → ℝ) ℂ)
    (χ : SchwartzMap
      (Section43SpatialSpace d ((q + 1) + 1)) ℂ)
    (w : Fin (q + 1) → ℂ) : ℂ :=
  osiiReflectedMixedProductBasepointKernel
    stage ρ
    normalizedPositiveTimeBasepointCutoff.f
    normalizedPositiveTimeBasepointCutoff.f
    χ χ
    (reflectedCauchyIncrement w)
    (Fin.append anchor anchor)

/-- At each shrinking time scale, the arbitrary-full-spatial fixed-head
construction is a continuous linear map into the OS Hilbert space. -/
noncomputable def positiveHeadSpatialVectorCLM
    (OS : ChronologicalSchwingerData d)
    (A :
      AnchoredPacketTimeShellFamilyData
        (d := d) I anchor)
    (N : ℕ) :
    SchwartzMap (Section43SpatialSpace d ((q + 1) + 1)) ℂ →L[ℂ]
      OSHilbertSpace OS :=
  (osiiPositiveTimeSingleVectorCLM OS ((q + 1) + 1)).comp
    (section43PositiveTimeSpatialSourceCLM d ((q + 1) + 1)
      (A.positiveProductBasepointTimeSource N))

@[simp]
theorem positiveHeadSpatialVectorCLM_apply
    (OS : ChronologicalSchwingerData d)
    (A :
      AnchoredPacketTimeShellFamilyData
        (d := d) I anchor)
    (N : ℕ)
    (χ : SchwartzMap
      (Section43SpatialSpace d ((q + 1) + 1)) ℂ) :
    A.positiveHeadSpatialVectorCLM OS N χ =
      osiiPositiveTimeSingleVectorCLM OS ((q + 1) + 1)
        (A.positiveHeadSpatialSource N χ) :=
  rfl

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity
end OSIIChapterV
end OSReconstruction
