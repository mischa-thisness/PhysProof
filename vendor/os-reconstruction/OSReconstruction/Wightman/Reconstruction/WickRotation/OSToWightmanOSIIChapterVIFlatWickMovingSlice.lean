/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIForwardTubeTimeSliceIdentification
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
public import OSReconstruction.SCV.EuclideanWeylOpen

@[expose] public section

/-!
# Chapter VI flat-Wick moving-slice bridge

A reduced forward-tube realization is compared with the Chapter V time stage
on pure-time spatial slices. At a Euclidean reduced point, the Wick-rotated
configuration is exactly such a pure-time interior slice: its imaginary time
direction is the Euclidean time-gap vector and its real part is the spatial
block.

Fubini therefore turns the pure-time slice identity into a sourcewise
flat-Wick identity. This is the non-vacuous spatial handoff needed by the
ordered-product E-to-R endpoint.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Classical

namespace OSReconstruction

variable {d k : Nat} [NeZero d]

omit [NeZero d] in
/-- Wick rotation of a real reduced configuration is continuous. This local
form keeps the Chapter VI bridge independent of theorem-2 locality modules. -/
theorem continuous_osiiReducedWickRotateConfig :
    Continuous
      (fun q : NPointDomain d k => fun j => wickRotatePoint (q j)) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro mu
  by_cases hmu : mu = 0
  · subst mu
    simp only [wickRotatePoint, ↓reduceIte]
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_apply 0).comp (continuous_apply j)))
  · simp only [wickRotatePoint, hmu, ↓reduceIte]
    exact Complex.continuous_ofReal.comp ((continuous_apply mu).comp (continuous_apply j))

/-- Positive Euclidean reduced times send the literal Wick slice into the
reduced forward tube.  This is the domain-local fact needed whenever a
forward-tube branch is compared with a larger MZ continuation only on their
common carrier. -/
theorem osiiReducedWickRotateConfig_mem_productForwardTube_of_strictPositive
    (q : NPointDomain d k)
    (hq :
      section43QTime (d := d) (n := k) q ∈
        section43TimeStrictPositiveRegion k) :
    (fun j => wickRotatePoint (q j)) ∈
      TubeDomainSetPi (BHW.ProductForwardConeReal d k) := by
  change (fun j mu => (wickRotatePoint (q j) mu).im) ∈
    BHW.ProductForwardConeReal d k
  have hpure :=
    osiiPureTimeReducedDirection_mem_productForwardCone
      (d := d) (k := k)
      (section43QTime (d := d) (n := k) q) hq
  convert hpure using 1
  ext j mu
  by_cases hmu : mu = 0
  · subst mu
    simp [wickRotatePoint, osiiPureTimeReducedDirection,
      section43QTime, nPointTimeSpatialCLE]
  · simp [wickRotatePoint, osiiPureTimeReducedDirection, hmu]

/-- In time/spatial coordinates, the flat Wick point is the pure-time
forward-tube point with Euclidean time gaps as imaginary direction. -/
theorem wickRotate_timeSpatial_eq_pureTimeShift
    (tau : Fin k -> Real)
    (x : Section43SpatialSpace d k) :
    (fun j mu =>
      wickRotatePoint
        ((section43NPointTimeSpatialMeasurableEquiv d k).symm
          (tau, x) j) mu) =
      (fun j mu =>
        (((section43NPointTimeSpatialMeasurableEquiv d k).symm
            (0, x) j mu : Complex) +
          (1 : Complex) *
            (osiiPureTimeReducedDirection d k tau j mu : Complex) * I)) := by
  let eTS := section43NPointTimeSpatialMeasurableEquiv d k
  have htau :
      nPointTimeSpatialCLE (d := d) k (eTS.symm (tau, x)) = (tau, x) := by
    rw [← section43NPointTimeSpatialMeasurableEquiv_apply]
    exact eTS.apply_symm_apply (tau, x)
  have hzero :
      nPointTimeSpatialCLE (d := d) k
          (eTS.symm ((0 : Fin k -> Real), x)) =
        ((0 : Fin k -> Real), x) := by
    rw [← section43NPointTimeSpatialMeasurableEquiv_apply]
    exact eTS.apply_symm_apply (0, x)
  ext j mu
  by_cases hmu : mu = 0
  · subst mu
    simp [wickRotatePoint, osiiPureTimeReducedDirection]
    rw [mul_comm]
  · let a : Fin d := mu.pred hmu
    have hsucc : Fin.succ a = mu := Fin.succ_pred mu hmu
    have htau_space :
        (eTS.symm (tau, x)) j mu =
          (EuclideanSpace.equiv (ι := Fin k × Fin d) (𝕜 := Real) x)
            (j, a) := by
      rw [← hsucc]
      have h := congrArg
        (fun p =>
          (EuclideanSpace.equiv (ι := Fin k × Fin d) (𝕜 := Real) p.2)
            (j, a)) htau
      simpa [nPointTimeSpatialCLE] using h
    have hzero_space :
        (eTS.symm ((0 : Fin k -> Real), x)) j mu =
          (EuclideanSpace.equiv (ι := Fin k × Fin d) (𝕜 := Real) x)
            (j, a) := by
      rw [← hsucc]
      have h := congrArg
        (fun p =>
          (EuclideanSpace.equiv (ι := Fin k × Fin d) (𝕜 := Real) p.2)
            (j, a)) hzero
      simpa [nPointTimeSpatialCLE] using h
    simp [wickRotatePoint, osiiPureTimeReducedDirection, hmu]
    exact htau_space.trans hzero_space.symm

/-- At real time zero and unit approach scale, the Minkowski time approach is
the positive-real Chapter V time coordinate. -/
theorem osiiMinkowskiTimeApproach_zero_one
    (tau : Fin k -> Real) :
    osiiMinkowskiTimeApproach tau 0 1 =
      osiiPositiveRealTimeEmbed tau := by
  ext i
  simp [osiiMinkowskiTimeApproach, osiiPositiveRealTimeEmbed]

end OSReconstruction
