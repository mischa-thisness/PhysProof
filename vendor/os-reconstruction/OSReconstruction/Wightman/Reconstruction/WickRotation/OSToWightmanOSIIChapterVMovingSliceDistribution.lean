/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVMovingSliceChart

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction

variable {d k : Nat}

/-- At every admissible moving-slice parameter, the scalar construction is
one continuous linear functional of the complete Schwartz source. -/
theorem exists_osiiStageMovingSliceScalarCLM
    (A : OSIITimeContinuationStage d k)
    (rho : SchwartzMap (Fin k -> Real) Complex)
    (hrho_compact :
      HasCompactSupport (rho : (Fin k -> Real) -> Complex))
    (z : OSIITimeGapSpace k)
    (hz : z ∈ osiiStageMovingSliceCarrier A rho) :
    ∃ L : SchwartzNPoint d k →L[Complex] Complex,
      ∀ F, L F = osiiStageMovingSliceScalar A rho F z := by
  let U : Set (Fin k -> Real) :=
    tsupport (rho : (Fin k -> Real) -> Complex)
  let orbit : Set (OSIITimeGapSpace k) :=
    osiiShiftedConvolutionOrbit rho z
  obtain ⟨s, C, hC, hbound⟩ :=
    exists_uniform_schwartz_bound_osiiStage_on_compact
      A orbit
      (isCompact_osiiShiftedConvolutionOrbit rho hrho_compact z)
      (osiiShiftedConvolutionOrbit_subset_carrier A rho ⟨z, hz⟩)
  have hbounded :
      OSIITimeSpatialPointwiseBoundedOn
        (osiiShiftedStageDistribution A z) U := by
    intro chi
    refine
      ⟨C * s.sup
          (schwartzSeminormFamily Complex
            (Section43SpatialSpace d k) Complex) chi, ?_⟩
    intro tau htau
    exact hbound
      (z + osiiPositiveRealTimeEmbed tau)
      ⟨tau, htau, rfl⟩ chi
  obtain ⟨L, hL⟩ :=
    exists_osiiMovingSpatialSliceIntegralCLM
      rho (osiiShiftedStageDistribution A z) U
      hrho_compact (fun _ h => h)
      (continuousOn_osiiShiftedStageDistribution_pairing
        A rho ⟨z, hz⟩)
      hbounded
  refine ⟨L, ?_⟩
  intro F
  rw [hL]
  rfl

/-- The compact-cutoff moving-slice chart as a full-Schwartz distribution at
each parameter, totalized by zero outside its honest carrier. -/
noncomputable def osiiStageMovingSliceDistribution
    (A : OSIITimeContinuationStage d k)
    (rho : SchwartzMap (Fin k -> Real) Complex)
    (hrho_compact :
      HasCompactSupport (rho : (Fin k -> Real) -> Complex))
    (z : OSIITimeGapSpace k) :
    SchwartzNPoint d k →L[Complex] Complex :=
  if hz : z ∈ osiiStageMovingSliceCarrier A rho then
    Classical.choose
      (exists_osiiStageMovingSliceScalarCLM
        A rho hrho_compact z hz)
  else
    0

/-- Evaluation of the bundled distribution recovers the original scalar
moving-slice chart throughout its carrier. -/
@[simp] theorem osiiStageMovingSliceDistribution_apply_of_mem
    (A : OSIITimeContinuationStage d k)
    (rho : SchwartzMap (Fin k -> Real) Complex)
    (hrho_compact :
      HasCompactSupport (rho : (Fin k -> Real) -> Complex))
    (z : OSIITimeGapSpace k)
    (hz : z ∈ osiiStageMovingSliceCarrier A rho)
    (F : SchwartzNPoint d k) :
    osiiStageMovingSliceDistribution A rho hrho_compact z F =
      osiiStageMovingSliceScalar A rho F z := by
  rw [osiiStageMovingSliceDistribution, dif_pos hz]
  exact
    (Classical.choose_spec
      (exists_osiiStageMovingSliceScalarCLM
        A rho hrho_compact z hz)) F

end OSReconstruction
