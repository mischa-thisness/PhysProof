/- Adapted for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
copies of declarations of that project with changed hypotheses. SPDX-License-Identifier: Apache-2.0 -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVISchwartzLinearAction
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIEuclideanRotationSource
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVICanonicalTimeBoundary

@[expose] public section

/-! Boost Generators — The generators of the Euclidean rotation and of the boost in a time-space plane on products of time and space functions. -/

noncomputable section
open Complex MeasureTheory Set Topology OSReconstruction OSReconstruction.OSIIChapterVI
open scoped Classical LineDeriv

set_option backward.isDefEq.respectTransparency false

namespace PhysProof.Bridge

variable {d k : Nat} [NeZero d]

omit [NeZero d] in
theorem osiiEuclideanRotationInvCLE_measurePreserving
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) Real)
    (hR : R.transpose * R = 1) (hdet : R.det = 1) :
    MeasurePreserving (osiiEuclideanRotationInvCLE R hR)
      (volume : Measure (SpacetimeDim d)) volume := by
  refine ⟨(osiiEuclideanRotationInvCLE R hR).continuous.measurable, ?_⟩
  change Measure.map (Matrix.toLin' R.transpose) volume = volume
  simpa [Matrix.det_transpose, hdet] using
    (Real.map_matrix_volume_pi_eq_smul_volume_pi
      (M := R.transpose) (by simp [Matrix.det_transpose, hdet]))

def osiiEuclideanRotateBasepointCutoff
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) Real)
    (hR : R.transpose * R = 1) (hdet : R.det = 1)
    (chi : BHW.NormalizedBasepointCutoff d) :
    BHW.NormalizedBasepointCutoff d where
  toSchwartz := SchwartzMap.compCLMOfContinuousLinearEquiv Complex
    (osiiEuclideanRotationInvCLE R hR) chi.toSchwartz
  integral_eq_one := by
    have h := (osiiEuclideanRotationInvCLE_measurePreserving R hR hdet).integral_comp'
      (f := (osiiEuclideanRotationInvCLE R hR).toHomeomorph.toMeasurableEquiv)
      (fun x => chi.toSchwartz x)
    exact h.trans chi.integral_eq_one

@[local simp] theorem osiiEuclideanRotateBasepointCutoff_apply
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) Real)
    (hR : R.transpose * R = 1) (hdet : R.det = 1)
    (chi : BHW.NormalizedBasepointCutoff d) (x : SpacetimeDim d) :
    (osiiEuclideanRotateBasepointCutoff R hR hdet chi).toSchwartz x =
      chi.toSchwartz (R.transpose.mulVec x) := rfl

omit [NeZero d] in
theorem osiiEuclideanRotation_reducedDiffMapReal
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) Real)
    (x : NPointDomain d (k + 1)) :
    BHW.reducedDiffMapReal (k + 1) d (fun i => R.mulVec (x i)) =
      fun j => R.mulVec (BHW.reducedDiffMapReal (k + 1) d x j) := by
  ext j mu
  change R.mulVec (x ⟨j.val + 1, by omega⟩) mu -
      R.mulVec (x ⟨j.val, by omega⟩) mu =
    R.mulVec (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩) mu
  rw [Matrix.mulVec_sub]
  rfl

def osiiDiagonalRealMatrixCLM
    (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) Real) :
    NPointDomain d k →L[Real] NPointDomain d k :=
  ContinuousLinearMap.pi fun j =>
    (Matrix.toLin' Y).toContinuousLinearMap.comp (ContinuousLinearMap.proj j)

omit [NeZero d] in
@[local simp] theorem osiiDiagonalRealMatrixCLM_apply
    (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) Real)
    (x : NPointDomain d k) (j : Fin k) :
    osiiDiagonalRealMatrixCLM Y x j = Y.mulVec (x j) := rfl

def osiiEuclideanTimeSpaceGenerator (a : Fin d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) Real :=
  Matrix.single 0 a.succ 1 - Matrix.single a.succ 0 1

def timeCoordinateMultiplier (j : Fin k) :
    SchwartzMap (Fin k -> Real) Complex →L[Complex]
      SchwartzMap (Fin k -> Real) Complex :=
  SchwartzMap.smulLeftCLM Complex (fun t : Fin k -> Real => (t j : Complex))

def spatialCoordinateMultiplier (j : Fin k) (a : Fin d) :
    SchwartzMap (Section43SpatialSpace d k) Complex →L[Complex]
      SchwartzMap (Section43SpatialSpace d k) Complex :=
  SchwartzMap.smulLeftCLM Complex
    (fun X : Section43SpatialSpace d k => (X (j, a) : Complex))

@[local simp] theorem timeCoordinateMultiplier_apply (j : Fin k)
    (phi : SchwartzMap (Fin k -> Real) Complex) (t : Fin k -> Real) :
    timeCoordinateMultiplier j phi t = (t j : Complex) * phi t := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)).hasTemperateGrowth phi t

omit [NeZero d] in
@[local simp] theorem spatialCoordinateMultiplier_apply (j : Fin k) (a : Fin d)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex)
    (X : Section43SpatialSpace d k) :
    spatialCoordinateMultiplier j a chi X = (X (j, a) : Complex) * chi X := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (j, a))).hasTemperateGrowth chi X

set_option maxHeartbeats 600000 in
theorem euclideanWard_timeSpatialTensor (a : Fin d)
    (phi : SchwartzMap (Fin k -> Real) Complex)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex) :
    linearVectorFieldCLM
        (osiiDiagonalRealMatrixCLM (osiiEuclideanTimeSpaceGenerator a))
        (section43NPointTimeSpatialTensor d k phi chi) =
      ∑ j : Fin k,
        (section43NPointTimeSpatialTensor d k
          (∂_{(Pi.single j (1 : Real) : Fin k -> Real)} phi)
          (spatialCoordinateMultiplier j a chi) -
        section43NPointTimeSpatialTensor d k (timeCoordinateMultiplier j phi)
          (∂_{EuclideanSpace.single (j, a) (1 : Real)} chi)) := by
  ext x
  let v := osiiDiagonalRealMatrixCLM (osiiEuclideanTimeSpaceGenerator a) x
  have ht : section43QTimeCLM d k v =
      ∑ j : Fin k, x j a.succ • (Pi.single j (1 : Real) : Fin k -> Real) := by
    ext j
    simp [v, section43QTime, nPointTimeSpatialCLE,
      osiiEuclideanTimeSpaceGenerator, Matrix.sub_mulVec, Matrix.single_mulVec,
      Pi.single_apply, mul_ite,
      Function.update_of_ne (Ne.symm (Fin.succ_ne_zero a))]
  have hs : section43QSpatialCLM d k v =
      -(∑ j : Fin k, x j 0 • EuclideanSpace.single (j, a) (1 : Real)) := by
    ext i
    rcases i with ⟨j, b⟩
    by_cases h : b = a
    · subst b
      simp [v, section43QSpatial, nPointTimeSpatialCLE,
        osiiEuclideanTimeSpaceGenerator, Matrix.sub_mulVec, Matrix.single_mulVec,
        Pi.single_apply, mul_ite]
    · simp [v, section43QSpatial, nPointTimeSpatialCLE,
        osiiEuclideanTimeSpaceGenerator, Matrix.sub_mulVec, Matrix.single_mulVec,
        Prod.ext_iff, h]
  have hphi := (phi.hasFDerivAt (section43QTimeCLM d k x)).comp x
    (section43QTimeCLM d k).hasFDerivAt
  have hchi := (chi.hasFDerivAt (section43QSpatialCLM d k x)).comp x
    (section43QSpatialCLM d k).hasFDerivAt
  have hfun : (section43NPointTimeSpatialTensor d k phi chi :
      NPointDomain d k -> Complex) =
      fun y => phi (section43QTimeCLM d k y) * chi (section43QSpatialCLM d k y) := by
    funext y
    exact section43NPointTimeSpatialTensor_apply d k phi chi y
  have hd := (hphi.mul hchi).fderiv
  change fderiv Real
    (fun y => phi (section43QTimeCLM d k y) * chi (section43QSpatialCLM d k y)) x = _ at hd
  rw [linearVectorFieldCLM_apply, hfun, hd]
  change phi (section43QTimeCLM d k x) *
        fderiv Real (chi : Section43SpatialSpace d k -> Complex)
          (section43QSpatialCLM d k x) (section43QSpatialCLM d k v) +
      chi (section43QSpatialCLM d k x) *
        fderiv Real (phi : (Fin k -> Real) -> Complex)
          (section43QTimeCLM d k x) (section43QTimeCLM d k v) = _
  rw [ht, hs, map_neg, map_sum, map_sum]
  simp only [map_smul, sum_apply, sub_apply,
    section43NPointTimeSpatialTensor_apply, timeCoordinateMultiplier_apply,
    spatialCoordinateMultiplier_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hxTime (j : Fin k) : section43QTime (d := d) (n := k) x j = x j 0 := rfl
  have hxSpatial (j : Fin k) :
      section43QSpatial (d := d) (n := k) x (j, a) = x j a.succ := rfl
  simp [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib,
    hxTime, hxSpatial, mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg, add_comm]

omit [NeZero d]

theorem tensor_apply
    (phi : SchwartzMap (Fin k -> Real) Complex)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex)
    (p : Section43TimeSpatialSpace d k) :
    section43TimeSpatialTensor d k phi chi p = phi p.1 * chi p.2 :=
  section43TimeSpatialTensor_apply d k phi chi p.1 p.2

def osiiSpatialAxisCLM (d k : Nat) (a : Fin d) :
    (Fin k -> Real) →L[Real] Section43SpatialSpace d k :=
  ∑ j : Fin k, (ContinuousLinearMap.proj j).smulRight
    (EuclideanSpace.single (j, a) (1 : Real))

@[local simp] theorem osiiSpatialAxisCLM_apply (a : Fin d) (t : Fin k -> Real) :
    osiiSpatialAxisCLM d k a t =
      ∑ j : Fin k, t j • EuclideanSpace.single (j, a) (1 : Real) := by
  simp [osiiSpatialAxisCLM]

def osiiCoupledBoostGenerator (d k : Nat) (a : Fin d) :
    Section43TimeSpatialSpace d k →L[Real] Section43TimeSpatialSpace d k :=
  (ContinuousLinearMap.pi fun j : Fin k =>
    (EuclideanSpace.proj (j, a)).comp
      (ContinuousLinearMap.snd Real (Fin k -> Real) (Section43SpatialSpace d k))).prod
    ((osiiSpatialAxisCLM d k a).comp
      (ContinuousLinearMap.fst Real (Fin k -> Real) (Section43SpatialSpace d k)))

@[local simp] theorem osiiCoupledBoostGenerator_apply (a : Fin d)
    (p : Section43TimeSpatialSpace d k) :
    osiiCoupledBoostGenerator d k a p =
      (fun j => p.2 (j, a), osiiSpatialAxisCLM d k a p.1) := rfl

def osiiCoupledBoostDeriv (d k : Nat) (a : Fin d) :
    SchwartzMap (Section43TimeSpatialSpace d k) Complex →L[Complex]
      SchwartzMap (Section43TimeSpatialSpace d k) Complex :=
  OSIIChapterVI.linearVectorFieldCLM (osiiCoupledBoostGenerator d k a)

def osiiCoupledSpatialDeriv (d k : Nat) (v : Section43SpatialSpace d k) :
    SchwartzMap (Section43TimeSpatialSpace d k) Complex →L[Complex]
      SchwartzMap (Section43TimeSpatialSpace d k) Complex :=
  LineDeriv.lineDerivOpCLM Complex
    (SchwartzMap (Section43TimeSpatialSpace d k) Complex)
    ((0 : Fin k -> Real), v)

theorem fderiv_timeSpatialTensor_apply
    (phi : SchwartzMap (Fin k -> Real) Complex)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex)
    (p v : Section43TimeSpatialSpace d k) :
    fderiv Real (section43TimeSpatialTensor d k phi chi :
        Section43TimeSpatialSpace d k -> Complex) p v =
      fderiv Real (phi : (Fin k -> Real) -> Complex) p.1 v.1 * chi p.2 +
      phi p.1 * fderiv Real (chi : Section43SpatialSpace d k -> Complex) p.2 v.2 := by
  have hphi := (phi.hasFDerivAt p.1).comp p
    (ContinuousLinearMap.fst Real (Fin k -> Real) (Section43SpatialSpace d k)).hasFDerivAt
  have hchi := (chi.hasFDerivAt p.2).comp p
    (ContinuousLinearMap.snd Real (Fin k -> Real) (Section43SpatialSpace d k)).hasFDerivAt
  have hfun : (section43TimeSpatialTensor d k phi chi :
      Section43TimeSpatialSpace d k -> Complex) = fun q => phi q.1 * chi q.2 := by
    funext q
    exact section43TimeSpatialTensor_apply d k phi chi q.1 q.2
  have hd := (hphi.mul hchi).fderiv
  change fderiv Real (fun q : Section43TimeSpatialSpace d k => phi q.1 * chi q.2) p = _ at hd
  rw [hfun, hd]
  change phi p.1 * fderiv Real (chi : Section43SpatialSpace d k -> Complex) p.2 v.2 +
      chi p.2 * fderiv Real (phi : (Fin k -> Real) -> Complex) p.1 v.1 = _
  ring

@[local simp] theorem osiiCoupledSpatialDeriv_tensor
    (v : Section43SpatialSpace d k)
    (phi : SchwartzMap (Fin k -> Real) Complex)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex) :
    osiiCoupledSpatialDeriv d k v (section43TimeSpatialTensor d k phi chi) =
      section43TimeSpatialTensor d k phi (∂_{v} chi) := by
  ext p
  change fderiv Real (section43TimeSpatialTensor d k phi chi :
    Section43TimeSpatialSpace d k -> Complex) p (0, v) = _
  rw [fderiv_timeSpatialTensor_apply]
  simp [tensor_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]

@[local simp] theorem osiiCoupledSpatialDeriv_smul
    (r : Real) (v : Section43SpatialSpace d k) :
    osiiCoupledSpatialDeriv d k (r • v) =
      (r : Complex) • osiiCoupledSpatialDeriv d k v := by
  ext Phi p
  change fderiv Real (Phi : Section43TimeSpatialSpace d k -> Complex) p (0, r • v) =
    (r : Complex) * fderiv Real (Phi : Section43TimeSpatialSpace d k -> Complex) p (0, v)
  rw [show ((0 : Fin k -> Real), r • v) = r • ((0 : Fin k -> Real), v) by simp,
    map_smul]
  exact Complex.real_smul

theorem osiiCoupledSpatialDeriv_axis_tensor
    (a : Fin d) (y : Fin k -> Real)
    (phi : SchwartzMap (Fin k -> Real) Complex)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex) :
    osiiCoupledSpatialDeriv d k (osiiSpatialAxisCLM d k a y)
        (section43TimeSpatialTensor d k phi chi) =
      ∑ j : Fin k, (y j : Complex) • section43TimeSpatialTensor d k phi
        (∂_{EuclideanSpace.single (j, a) (1 : Real)} chi) := by
  rw [osiiCoupledSpatialDeriv_tensor]
  ext p
  simp [tensor_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, map_smul,
    Finset.mul_sum, mul_left_comm]

theorem osiiCoupledBoostDeriv_tensor (a : Fin d)
    (phi : SchwartzMap (Fin k -> Real) Complex)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex) :
    osiiCoupledBoostDeriv d k a (section43TimeSpatialTensor d k phi chi) =
      ∑ j : Fin k,
        (section43TimeSpatialTensor d k
          (∂_{(Pi.single j (1 : Real) : Fin k -> Real)} phi)
          (spatialCoordinateMultiplier j a chi) +
        section43TimeSpatialTensor d k (timeCoordinateMultiplier j phi)
          (∂_{EuclideanSpace.single (j, a) (1 : Real)} chi)) := by
  ext p
  change fderiv Real (section43TimeSpatialTensor d k phi chi :
    Section43TimeSpatialSpace d k -> Complex) p (osiiCoupledBoostGenerator d k a p) = _
  rw [fderiv_timeSpatialTensor_apply, osiiCoupledBoostGenerator_apply]
  have ht : (fun j : Fin k => p.2 (j, a)) =
      ∑ j : Fin k, p.2 (j, a) • (Pi.single j (1 : Real) : Fin k -> Real) := by
    ext j
    simp [Pi.single_apply, mul_ite]
  simp only [ht, osiiSpatialAxisCLM_apply, map_sum, map_smul,
    sum_apply, add_apply,
    tensor_apply, timeCoordinateMultiplier_apply,
    spatialCoordinateMultiplier_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    mul_left_comm, mul_assoc]

end PhysProof.Bridge
