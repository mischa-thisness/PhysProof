/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSchwingerSourceCurrent
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIA0LocalSchwinger
import Init
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTotalTimePushforward
import OSReconstruction.SCV.EuclideanWeylOpen
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceOrderedGeometry
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness
import Mathlib.Topology.UrysohnsLemma
import OSReconstruction.SCV.PaleyWienerSchwartz
import OSReconstruction.Wightman.Reconstruction.BlockIntegral
import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReduced
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanE0FiniteSeminorm
import OSReconstruction.Wightman.Reconstruction.Core
import OSReconstruction.Wightman.Reconstruction.DenseCLM
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Algebra
import OSReconstruction.Wightman.Reconstruction.SchwartzPartialEval
import OSReconstruction.Wightman.Reconstruction.SliceIntegral
import OSReconstruction.Wightman.Reconstruction.HeadTranslationInvariant
import OSReconstruction.Wightman.Reconstruction.HeadBlockTranslationInvariant
import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OSReconstruction.Wightman.Reconstruction.SchwingerOS
import OSReconstruction.Wightman.WightmanAxioms
import OSReconstruction.Wightman.Spacetime.MinkowskiGeometry
import OSReconstruction.SCV.SeparatelyAnalytic
import OSReconstruction.SCV.EdgeOfWedge
import OSReconstruction.SCV.TubeDomainExtension
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
import OSReconstruction.ComplexLieGroups.D1OrbitSet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.MvPolynomial.Basic
import OSReconstruction.ComplexLieGroups.SOConnected
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Topology.LocallyConstant.Basic
import OSReconstruction.SCV.TotallyRealIdentity
import OSReconstruction.ComplexLieGroups.JostPoints
import OSReconstruction.SCV.DistributionalUniqueness
import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
import OSReconstruction.SCV.DistributionalEOWKernelRecovery
import OSReconstruction.SCV.DistributionalEOWSupport
import Mathlib.Topology.MetricSpace.Thickening
import OSReconstruction.ComplexLieGroups.BHWCore
import OSReconstruction.Bridge.AxiomBridge
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.Basic
import OSReconstruction.GeneralResults.FinProductIntegral
import OSReconstruction.SCV.ConeDefs
import OSReconstruction.SCV.LaplaceSchwartz
import OSReconstruction.Wightman.SchwartzTensorProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import OSReconstruction.SCV.PaleyWiener
import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReducedInput
import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFrequencyReduction
import OSReconstruction.ComplexLieGroups.DifferenceCoordinatesSCV
import OSReconstruction.Wightman.SpectralEquivalence
import Mathlib.Analysis.Distribution.Support
import OSReconstruction.SCV.FourierLaplaceRepresentation
import OSReconstruction.Wightman.Reconstruction.UniversalProjection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OSReconstruction.SCV.ConnectedNeighborhood
import OSReconstruction.SCV.DistributionalEOWKernel
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullBoundary
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairPhysicalBlockPatch
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductSourceNormalization
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSupportCore
import OSReconstruction.SCV.DistributionalRepresentationGluing
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIILemma51AxisPair
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSemigroup
import OSReconstruction.SCV.Osgood
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIMZFlatTubeEnvelope
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTimeProduct
import OSReconstruction.SCV.SchwartzComplete
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIFixedWindowSelectors
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductNeighborhood
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OSReconstruction.SCV.EuclideanWeylPairing
import OSReconstruction.SCV.SchwartzFiniteSeminormBound
import OSReconstruction.SCV.DistributionalEOWCutoff
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSpatialMomentum
import OSReconstruction.SCV.LaplaceHolomorphic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OSReconstruction.GeneralResults.SchwartzDamping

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
