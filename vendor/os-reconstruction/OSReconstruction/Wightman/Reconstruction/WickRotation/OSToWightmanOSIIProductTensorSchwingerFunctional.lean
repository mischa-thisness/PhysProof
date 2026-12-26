/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSchwingerSourceCurrent
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIA0LocalSchwinger
public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTotalTimePushforward
public import OSReconstruction.SCV.EuclideanWeylOpen
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceOrderedGeometry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness
public import Mathlib.Topology.UrysohnsLemma
public import OSReconstruction.SCV.PaleyWienerSchwartz
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReduced
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanE0FiniteSeminorm
public import OSReconstruction.Wightman.Reconstruction.Core
public import OSReconstruction.Wightman.Reconstruction.DenseCLM
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import OSReconstruction.Wightman.Reconstruction.SchwartzPartialEval
public import OSReconstruction.Wightman.Reconstruction.SliceIntegral
public import OSReconstruction.Wightman.Reconstruction.HeadTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.HeadBlockTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
public import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OSReconstruction.Wightman.Reconstruction.SchwingerOS
public import OSReconstruction.Wightman.WightmanAxioms
public import OSReconstruction.Wightman.Spacetime.MinkowskiGeometry
public import OSReconstruction.SCV.SeparatelyAnalytic
public import OSReconstruction.SCV.EdgeOfWedge
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
public import OSReconstruction.ComplexLieGroups.D1OrbitSet
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import OSReconstruction.SCV.IdentityTheorem
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.MvPolynomial.Basic
public import OSReconstruction.ComplexLieGroups.SOConnected
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Sort
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.Topology.LocallyConstant.Basic
public import OSReconstruction.SCV.TotallyRealIdentity
public import OSReconstruction.ComplexLieGroups.JostPoints
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.SCV.DistributionalEOWSupport
public import Mathlib.Topology.MetricSpace.Thickening
public import OSReconstruction.ComplexLieGroups.BHWCore
public import OSReconstruction.Bridge.AxiomBridge
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
public import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.Basic
public import OSReconstruction.GeneralResults.FinProductIntegral
public import OSReconstruction.SCV.ConeDefs
public import OSReconstruction.SCV.LaplaceSchwartz
public import OSReconstruction.Wightman.SchwartzTensorProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import OSReconstruction.SCV.PaleyWiener
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReducedInput
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFrequencyReduction
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinatesSCV
public import OSReconstruction.Wightman.SpectralEquivalence
public import Mathlib.Analysis.Distribution.Support
public import OSReconstruction.SCV.FourierLaplaceRepresentation
public import OSReconstruction.Wightman.Reconstruction.UniversalProjection
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import OSReconstruction.SCV.ConnectedNeighborhood
public import OSReconstruction.SCV.DistributionalEOWKernel
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullBoundary
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairPhysicalBlockPatch
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductSourceNormalization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSupportCore
public import OSReconstruction.SCV.DistributionalRepresentationGluing
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIILemma51AxisPair
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSemigroup
public import OSReconstruction.SCV.Osgood
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIMZFlatTubeEnvelope
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTimeProduct
public import OSReconstruction.SCV.SchwartzComplete
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIFixedWindowSelectors
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductNeighborhood
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OSReconstruction.SCV.EuclideanWeylPairing
public import OSReconstruction.SCV.SchwartzFiniteSeminormBound
public import OSReconstruction.SCV.DistributionalEOWCutoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSpatialMomentum
public import OSReconstruction.SCV.LaplaceHolomorphic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OSReconstruction.GeneralResults.SchwartzDamping

@[expose] public section

noncomputable section

open Complex Topology MeasureTheory
open scoped Classical NNReal BigOperators

namespace OSReconstruction

variable {d : ℕ}

/-- Subtracting a common Euclidean time shift changes only the first
difference-time coordinate. -/
theorem section43DiffCoordRealCLE_sub_timeShiftVec_time
    {n : ℕ} (x : NPointDomain d n) (t : ℝ) (i : Fin n) :
    section43DiffCoordRealCLE d n (fun j => x j - timeShiftVec d t) i 0 =
      if i.val = 0 then section43DiffCoordRealCLE d n x i 0 - t
      else section43DiffCoordRealCLE d n x i 0 := by
  rw [section43DiffCoordRealCLE_apply, section43DiffCoordRealCLE_apply]
  by_cases hi : i.val = 0
  · simp [hi, timeShiftVec]
  · simp [hi, timeShiftVec]

/-- Common Euclidean time shifts do not change spatial difference
coordinates. -/
theorem section43DiffCoordRealCLE_sub_timeShiftVec_spatial
    {n : ℕ} (x : NPointDomain d n) (t : ℝ)
    (i : Fin n) {μ : Fin (d + 1)} (hμ : μ ≠ 0) :
    section43DiffCoordRealCLE d n (fun j => x j - timeShiftVec d t) i μ =
      section43DiffCoordRealCLE d n x i μ := by
  rw [section43DiffCoordRealCLE_apply, section43DiffCoordRealCLE_apply]
  by_cases hi : i.val = 0
  · simp [hi, timeShiftVec, hμ]
  · simp [hi, timeShiftVec, hμ]

variable [NeZero d]

/-- A common time shift of an ordered-pullback time/spatial tensor shifts only
the first finite-time difference argument and leaves the spatial factor
unchanged. -/
theorem timeShift_orderedPullbackTimeSpatialTensorCLM_apply
    {n : ℕ}
    (χ : SchwartzMap (Section43SpatialSpace d n) ℂ)
    (φ : SchwartzMap (Fin n → ℝ) ℂ)
    (t : ℝ) (y : NPointDomain d n) :
    timeShiftSchwartzNPoint (d := d) t
        (section43OrderedPullbackTimeSpatialTensorCLM d n χ φ) y =
      φ (fun i : Fin n =>
          if i.val = 0 then
            section43QTime (d := d) (n := n)
              (section43DiffCoordRealCLE d n y) i - t
          else
            section43QTime (d := d) (n := n)
              (section43DiffCoordRealCLE d n y) i) *
        χ (section43QSpatial (d := d) (n := n)
          (section43DiffCoordRealCLE d n y)) := by
  have htime :
      section43QTime (d := d) (n := n)
          (section43DiffCoordRealCLE d n
            (fun j => y j - timeShiftVec d t)) =
        fun i : Fin n =>
          if i.val = 0 then
            section43QTime (d := d) (n := n)
              (section43DiffCoordRealCLE d n y) i - t
          else
            section43QTime (d := d) (n := n)
              (section43DiffCoordRealCLE d n y) i := by
    funext i
    simpa [section43QTime, nPointTimeSpatialCLE] using
      section43DiffCoordRealCLE_sub_timeShiftVec_time
        (d := d) (x := y) (t := t) i
  have hspatial :
      section43QSpatial (d := d) (n := n)
          (section43DiffCoordRealCLE d n
            (fun j => y j - timeShiftVec d t)) =
        section43QSpatial (d := d) (n := n)
          (section43DiffCoordRealCLE d n y) := by
    apply (EuclideanSpace.equiv (ι := Fin n × Fin d) (𝕜 := ℝ)).injective
    funext p
    rw [section43QSpatial_apply, section43QSpatial_apply]
    exact
      section43DiffCoordRealCLE_sub_timeShiftVec_spatial
        (d := d) (x := y) (t := t) p.1
        (μ := Fin.succ p.2) (Fin.succ_ne_zero p.2)
  rw [timeShiftSchwartzNPoint_apply]
  rw [section43OrderedPullbackTimeSpatialTensorCLM_apply]
  simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    section43NPointTimeSpatialTensor_apply, htime, hspatial]

/-- Translation of the first finite difference-time coordinate by `-t`. -/
def section43FirstTimeShift {m : ℕ} (hm : 0 < m) (t : ℝ) : Fin m → ℝ :=
  fun i => if i = (⟨0, hm⟩ : Fin m) then -t else 0

/-- Common Euclidean time translation of an ordered-pullback source is
translation of only the first finite difference-time coordinate. -/
theorem timeShift_orderedPullbackTimeSpatialTensorCLM_eq_translate_firstTime
    {m : ℕ} (hm : 0 < m)
    (χ : SchwartzMap (Section43SpatialSpace d m) ℂ)
    (φ : SchwartzMap (Fin m → ℝ) ℂ)
    (t : ℝ) :
    timeShiftSchwartzNPoint (d := d) t
        (section43OrderedPullbackTimeSpatialTensorCLM d m χ φ) =
      section43OrderedPullbackTimeSpatialTensorCLM d m χ
        (SCV.translateSchwartz (section43FirstTimeShift (m := m) hm t) φ) := by
  ext y
  rw [timeShift_orderedPullbackTimeSpatialTensorCLM_apply]
  rw [section43OrderedPullbackTimeSpatialTensorCLM_apply]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    section43NPointTimeSpatialTensor_apply, SCV.translateSchwartz_apply]
  congr 2
  · funext i
    by_cases hi0 : i.val = 0
    · have hi : i = (⟨0, hm⟩ : Fin m) := by
        ext
        exact hi0
      simp [section43FirstTimeShift, hi]
      ring
    · have hi : i ≠ (⟨0, hm⟩ : Fin m) := by
        intro h
        exact hi0 (by simpa using congrArg Fin.val h)
      simp [section43FirstTimeShift, hi0, hi]

end OSReconstruction
