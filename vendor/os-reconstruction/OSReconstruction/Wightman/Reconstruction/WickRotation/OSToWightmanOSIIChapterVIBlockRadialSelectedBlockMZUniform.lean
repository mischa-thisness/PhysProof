/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairCompactSupport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairMZApproximation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialSelectedBlockTranslation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialEndpointSeminorm
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductMultiGapPacketUniformBounds

@[expose] public section

/-!
# OS II Chapter VI: Uniform selected-block MZ bounds

This module supplies the scale estimate needed to use the selected-block
Malgrange-Zerner extension in the shrinking radial family.  It first
transports the full radial-source seminorm estimate through the selected
left/right block geometry.  The final step controls the packet's rotated
Hilbert vectors uniformly in the axis-pair direction and slope.
-/

noncomputable section

open Complex Matrix Metric Set
open scoped Classical

namespace OSReconstruction

theorem norm_osiiStep4SelectedRealBlock_le
    (n m q : Nat)
    (x : Fin ((n + 1 + m) * q) -> Real) :
    norm (osiiStep4SelectedRealBlock n m q x) <= norm x := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro mu
  simpa [osiiStep4SelectedRealBlock, Real.norm_eq_abs] using
    (norm_le_pi_norm x
      (finProdFinEquiv (osiiStep4SelectedBlockIndex n m, mu)))

theorem norm_osiiStep4SelectedRealBlockHalf_le
    (n m q : Nat)
    (x : Fin ((n + 1 + m) * q) -> Real) :
    norm (osiiStep4SelectedRealBlockHalf n m q x) <= norm x := by
  rw [osiiStep4SelectedRealBlockHalf, norm_smul, Real.norm_eq_abs]
  norm_num
  have hselected := norm_osiiStep4SelectedRealBlock_le n m q x
  nlinarith [norm_nonneg x,
    norm_nonneg (osiiStep4SelectedRealBlock n m q x)]

theorem norm_selectedBlockLeftEndpointCenter_le
    (d n m : Nat)
    (center : Fin ((n + 1 + m) * (d + 1)) -> Real) :
    norm (osiiStep4SelectedBlockLeftEndpointCenter d n m center) <=
      norm center := by
  rw [osiiStep4SelectedBlockLeftEndpointCenter, norm_parity_eq]
  exact norm_osiiStep4SelectedRealBlockHalf_le n m (d + 1) center

theorem norm_selectedBlockRightEndpointCenter_le
    (d n m : Nat)
    (center : Fin ((n + 1 + m) * (d + 1)) -> Real) :
    norm (osiiStep4SelectedBlockRightEndpointCenter d n m center) <=
      norm center := by
  exact norm_osiiStep4SelectedRealBlockHalf_le n m (d + 1) center

namespace OSIIAxisPairCompactCommonSourcePackage

variable {d n m : Nat} [NeZero d]
variable {leftPositive : SchwartzNPoint d n}
variable {right : SchwartzNPoint d m}

/-- Norm of the rotated positive-time left Hilbert vector controlling one
coordinate chart of a compact common-source packet. -/
noncomputable def flatTubeBranchCoordinateChartLeftNorm
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (OS : ChronologicalSchwingerData d)
    (a : osiiAxisPairIndex d) : Real :=
  let R := (osiiAxisPairRotationData P.T a).matrix
  let hR := (osiiAxisPairRotationData P.T a).orthogonal
  let leftR : SchwartzNPoint d n :=
    (osiiEuclideanRotateSchwartz R hR P.data.left).timeReflect
  let hleftR :
      tsupport (leftR : NPointDomain d n -> Complex) <=
        OrderedPositiveTimeRegion d n :=
    SchwartzNPoint.timeReflect_tsupport_orderedPositive
      (osiiEuclideanRotateSchwartz R hR P.data.left)
      (osiiEuclideanRotateSchwartz_tsupport_orderedNegative
        R hR P.data.left (P.data.left_support a))
  norm (osiiDirectionalLeftCLM OS P.T a n ⟨leftR, hleftR⟩)

/-- Right-vector counterpart of
`flatTubeBranchCoordinateChartLeftNorm`. -/
noncomputable def flatTubeBranchCoordinateChartRightNorm
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (OS : ChronologicalSchwingerData d)
    (a : osiiAxisPairIndex d) : Real :=
  let R := (osiiAxisPairRotationData P.T a).matrix
  let hR := (osiiAxisPairRotationData P.T a).orthogonal
  let rightR : SchwartzNPoint d m :=
    osiiEuclideanRotateSchwartz R hR P.data.right
  let hrightR :
      tsupport (rightR : NPointDomain d m -> Complex) <=
        OrderedPositiveTimeRegion d m :=
    osiiEuclideanRotateSchwartz_tsupport_orderedPositive
      R hR P.data.right (P.data.right_support a)
  norm (osiiDirectionalRightCLM OS P.T a m ⟨rightR, hrightR⟩)

/-- The existing coordinate-chart constant is exactly twice the product of
the two named Hilbert-vector norms. -/
theorem flatTubeBranchCoordinateChartBound_eq_norms
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (OS : ChronologicalSchwingerData d)
    (a : osiiAxisPairIndex d) :
    P.flatTubeBranchCoordinateChartBound OS a =
      2 * P.flatTubeBranchCoordinateChartLeftNorm OS a *
        P.flatTubeBranchCoordinateChartRightNorm OS a := by
  rfl

/-- The chart constant is bounded by the sum of the two diagonal norm
squares. -/
theorem flatTubeBranchCoordinateChartBound_le_normSq_add
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (OS : ChronologicalSchwingerData d)
    (a : osiiAxisPairIndex d) :
    P.flatTubeBranchCoordinateChartBound OS a <=
      P.flatTubeBranchCoordinateChartLeftNorm OS a ^ 2 +
        P.flatTubeBranchCoordinateChartRightNorm OS a ^ 2 := by
  rw [P.flatTubeBranchCoordinateChartBound_eq_norms]
  nlinarith [sq_nonneg
    (P.flatTubeBranchCoordinateChartLeftNorm OS a -
      P.flatTubeBranchCoordinateChartRightNorm OS a)]

end OSIIAxisPairCompactCommonSourcePackage

end OSReconstruction
