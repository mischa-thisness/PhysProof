/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVBoundedScalarContinuation
public import OSReconstruction.SCV.ConnectedNeighborhood
public import OSReconstruction.SCV.IdentityTheorem

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV

/-- One bounded holomorphic chart joining zero to a prescribed ambient
target, together with the local equality needed to glue it to a bounded
predecessor. -/
structure BoundedScalarTargetChartData
    {m : Nat} {B : Real}
    (A : BoundedScalarContinuationData m B)
    (target : Fin m -> Complex) where
  domain : Set (Fin m -> Complex)
  domain_open : IsOpen domain
  domain_convex : Convex Real domain
  zero_mem_domain : (0 : Fin m -> Complex) ∈ domain
  target_mem_domain : target ∈ domain
  toFun : (Fin m -> Complex) -> Complex
  toFun_differentiableOn : DifferentiableOn Complex toFun domain
  norm_toFun_le : forall {z}, z ∈ domain -> ‖toFun z‖ <= B
  exists_open_eq_predecessor :
    ∃ U : Set (Fin m -> Complex),
      IsOpen U ∧ (0 : Fin m -> Complex) ∈ U ∧
      U ⊆ domain ∩ A.carrier ∧
      Set.EqOn toFun A.toFun U

namespace BoundedScalarTargetChartData

variable {m : Nat} {B : Real}
variable {A : BoundedScalarContinuationData m B}
variable {target : Fin m -> Complex}

/-- A bounded holomorphic extension on an open neighborhood of the complete
zero-to-target segment supplies a bounded target chart.  Only local agreement
with the predecessor near zero is required; a convex thickening of the
compact segment provides the chart domain. -/
theorem exists_ofBoundedHolomorphicExtension
    (extensionDomain : Set (Fin m -> Complex))
    (extensionDomain_open : IsOpen extensionDomain)
    (segment_subset : segment Real 0 target ⊆ extensionDomain)
    (extension : (Fin m -> Complex) -> Complex)
    (extension_differentiableOn :
      DifferentiableOn Complex extension extensionDomain)
    (norm_extension_le : forall z, z ∈ extensionDomain ->
      ‖extension z‖ <= B)
    (agreementDomain : Set (Fin m -> Complex))
    (agreementDomain_open : IsOpen agreementDomain)
    (zero_mem_agreement : (0 : Fin m -> Complex) ∈ agreementDomain)
    (agreement_subset : agreementDomain ⊆ extensionDomain ∩ A.carrier)
    (extension_eq_predecessor :
      Set.EqOn extension A.toFun agreementDomain) :
    ∃ D : BoundedScalarTargetChartData A target,
      D.toFun = extension ∧ D.domain ⊆ extensionDomain := by
  have hcompact : IsCompact (segment Real 0 target) := by
    have hsegment :
        segment Real (0 : Fin m -> Complex) target =
          AffineMap.lineMap (0 : Fin m -> Complex) target ''
            Set.Icc (0 : Real) 1 :=
      segment_eq_image_lineMap Real (0 : Fin m -> Complex) target
    rw [hsegment]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨eps, heps, hthick⟩ :=
    hcompact.exists_thickening_subset_open
      extensionDomain_open segment_subset
  let domain := Metric.thickening eps (segment Real 0 target)
  have hzero : (0 : Fin m -> Complex) ∈ domain :=
    Metric.self_subset_thickening heps _
      (left_mem_segment Real 0 target)
  have htarget : target ∈ domain :=
    Metric.self_subset_thickening heps _
      (right_mem_segment Real 0 target)
  refine ⟨{
    domain := domain
    domain_open := Metric.isOpen_thickening
    domain_convex := (convex_segment
      (0 : Fin m -> Complex) target).thickening eps
    zero_mem_domain := hzero
    target_mem_domain := htarget
    toFun := extension
    toFun_differentiableOn :=
      extension_differentiableOn.mono hthick
    norm_toFun_le := fun {z} hz => norm_extension_le z (hthick hz)
    exists_open_eq_predecessor := ?_ }, rfl, hthick⟩
  let U := agreementDomain ∩ domain
  refine ⟨U, agreementDomain_open.inter Metric.isOpen_thickening,
    ⟨zero_mem_agreement, hzero⟩, ?_, ?_⟩
  · intro z hz
    exact ⟨hz.2, (agreement_subset hz.1).2⟩
  · intro z hz
    exact extension_eq_predecessor hz.1

end BoundedScalarTargetChartData
end OSIIChapterV
end OSReconstruction
