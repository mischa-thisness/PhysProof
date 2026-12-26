/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialPartialKernelSourceFactorization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialPartialKernelE0Source
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIPositiveTimeHilbertSource
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanReducedFiberMarginalSchwartz
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
public import Init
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
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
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
public import OSReconstruction.SCV.PaleyWienerSchwartz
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
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
public import OSReconstruction.Wightman.SpectralEquivalence
public import Mathlib.Analysis.Distribution.Support
public import OSReconstruction.SCV.FourierLaplaceRepresentation
public import OSReconstruction.Wightman.Reconstruction.UniversalProjection
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import OSReconstruction.SCV.ConnectedNeighborhood
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
public import OSReconstruction.SCV.DistributionalEOWKernel
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullBoundary
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairPhysicalBlockPatch
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductSourceNormalization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSupportCore
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
public import OSReconstruction.SCV.EuclideanWeylOpen
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIA0LocalSchwinger
public import OSReconstruction.SCV.DistributionalRepresentationGluing
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIILemma51AxisPair
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSemigroup
public import OSReconstruction.SCV.Osgood
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIMZFlatTubeEnvelope
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTimeProduct
public import OSReconstruction.SCV.SchwartzComplete
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSchwingerSourceCurrent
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

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped Classical

namespace OSReconstruction

/-- Restrict the normalized complex block bump to real variables at a fixed
imaginary block. -/
def osiiStep4ComplexBlockRadialGRealSlice
    (q : Nat) (rho : Real)
    (imag x : Fin q -> Real) : Real :=
  osiiStep4ComplexBlockRadialG q rho
    (osiiStep4ComplexOfRealImag x imag)

theorem osiiStep4ComplexBlockRadialGRealSlice_contDiff
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (imag : Fin q -> Real) :
    ContDiff Real (⊤ : ℕ∞)
      (osiiStep4ComplexBlockRadialGRealSlice q rho imag) := by
  apply (osiiStep4ComplexBlockRadialG_contDiff q hrho).comp
  rw [contDiff_pi]
  intro a
  change ContDiff Real (⊤ : ℕ∞)
    (fun x : Fin q -> Real => (x a : Complex) + (imag a : Complex) * I)
  have hx : ContDiff Real (⊤ : ℕ∞)
      (fun x : Fin q -> Real => (x a : Complex)) :=
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj
        (R := Real) (ι := Fin q) (φ := fun _ => Real) a).contDiff
  exact hx.add contDiff_const

theorem osiiStep4ComplexBlockRadialGRealSlice_support_subset_closedBall
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (imag : Fin q -> Real) :
    Function.support
        (osiiStep4ComplexBlockRadialGRealSlice q rho imag) <=
      Metric.closedBall (0 : Fin q -> Real) (rho / 8) := by
  intro x hx
  have hz := osiiStep4ComplexBlockRadialG_support_subset q hrho hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro a
  let z : Fin q -> Complex := osiiStep4ComplexOfRealImag x imag
  have hzball :
      norm (osiiStep4ComplexBlockToEuclideanCLE q z) < rho / 8 := by
    simpa [osiiStep4ComplexBlockBall, z] using hz
  rw [Real.norm_eq_abs]
  calc
    abs (x a) = abs (z a).re := by simp [z, osiiStep4ComplexOfRealImag]
    _ <= norm (z a) := Complex.abs_re_le_norm _
    _ <= norm (osiiStep4ComplexBlockToEuclideanCLE q z) := by
      simpa using
        PiLp.norm_apply_le (osiiStep4ComplexBlockToEuclideanCLE q z) a
    _ <= rho / 8 := hzball.le

theorem osiiStep4ComplexBlockRadialGRealSlice_hasCompactSupport
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (imag : Fin q -> Real) :
    HasCompactSupport
      (osiiStep4ComplexBlockRadialGRealSlice q rho imag) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin q -> Real) (rho / 8))
  exact osiiStep4ComplexBlockRadialGRealSlice_support_subset_closedBall
    q hrho imag

/-- The fixed-imaginary one-block radial factor as a complex-valued Schwartz
test on the real block. -/
noncomputable def osiiStep4ComplexBlockRadialGRealSchwartz
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (imag : Fin q -> Real) :
    SchwartzMap (Fin q -> Real) Complex :=
  SchwartzMap.ofRealCLM
    ((osiiStep4ComplexBlockRadialGRealSlice_hasCompactSupport
        q hrho imag).toSchwartzMap
      (osiiStep4ComplexBlockRadialGRealSlice_contDiff q hrho imag))

@[simp] theorem osiiStep4ComplexBlockRadialGRealSchwartz_apply
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (imag x : Fin q -> Real) :
    osiiStep4ComplexBlockRadialGRealSchwartz q hrho imag x =
      osiiStep4ComplexBlockRadialG q rho
        (osiiStep4ComplexOfRealImag x imag) := by
  simp [osiiStep4ComplexBlockRadialGRealSchwartz,
    osiiStep4ComplexBlockRadialGRealSlice]

/-- Translate the one-block radial factor to a real endpoint center. -/
noncomputable def osiiStep4CenteredComplexBlockRadialGRealSchwartz
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (center imag : Fin q -> Real) :
    SchwartzMap (Fin q -> Real) Complex :=
  SCV.translateSchwartz (-center)
    (osiiStep4ComplexBlockRadialGRealSchwartz q hrho imag)

@[simp] theorem osiiStep4CenteredComplexBlockRadialGRealSchwartz_apply
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (center imag x : Fin q -> Real) :
    osiiStep4CenteredComplexBlockRadialGRealSchwartz
        q hrho center imag x =
      osiiStep4ComplexBlockRadialG q rho
        (osiiStep4ComplexOfRealImag (x - center) imag) := by
  simp [osiiStep4CenteredComplexBlockRadialGRealSchwartz,
    sub_eq_add_neg]

theorem
    osiiStep4CenteredComplexBlockRadialGRealSchwartz_tsupport_subset_closedBall
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (center imag : Fin q -> Real) :
    tsupport
        ((osiiStep4CenteredComplexBlockRadialGRealSchwartz
          q hrho center imag : SchwartzMap (Fin q -> Real) Complex) :
            (Fin q -> Real) -> Complex) <=
      Metric.closedBall center (rho / 8) := by
  apply closure_minimal
  · intro x hx
    have hshift :
        x - center ∈ Function.support
          (osiiStep4ComplexBlockRadialGRealSlice q rho imag) := by
      rw [Function.mem_support] at hx ⊢
      intro hzero
      apply hx
      rw [osiiStep4CenteredComplexBlockRadialGRealSchwartz_apply]
      exact_mod_cast hzero
    have hball :=
      osiiStep4ComplexBlockRadialGRealSlice_support_subset_closedBall
        q hrho imag hshift
    simpa [Metric.mem_closedBall, dist_eq_norm] using hball
  · exact isClosed_closedBall

/-- If the endpoint center is sufficiently positive in Euclidean time, the
complete support of the centered radial endpoint factor lies at positive
time. -/
theorem osiiStep4CenteredComplexBlockRadialGRealSchwartz_time_pos
    (d : Nat) {rho : Real} (hrho : 0 < rho)
    (center imag : SpacetimeDim d)
    (hcenter : rho / 4 <= center 0)
    (x : SpacetimeDim d)
    (hx : x ∈ tsupport
      ((osiiStep4CenteredComplexBlockRadialGRealSchwartz
        (d + 1) hrho center imag : SchwartzMap (SpacetimeDim d) Complex) :
          SpacetimeDim d -> Complex)) :
    0 < x 0 := by
  have hball :=
    osiiStep4CenteredComplexBlockRadialGRealSchwartz_tsupport_subset_closedBall
      (d + 1) hrho center imag hx
  have hnorm : norm (x - center) <= rho / 8 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hball
  have hcoord : abs (x 0 - center 0) <= rho / 8 := by
    calc
      abs (x 0 - center 0) = norm ((x - center) 0) := by
        simp [Real.norm_eq_abs]
      _ <= norm (x - center) := norm_le_pi_norm _ 0
      _ <= rho / 8 := hnorm
  nlinarith [abs_le.mp hcoord |>.1]

/-- Combine one centered radial endpoint factor with a centered reduced
partial-kernel source.  The output has one endpoint and `k` successive
difference blocks. -/
noncomputable def
    osiiStep4RadialEndpointLiftedCenteredPartialConvolutionKernelFullSource
    (d k : Nat) [NeZero d] {rho : Real} (hrho : 0 < rho)
    (endpointCenter endpointImag : SpacetimeDim d)
    (center y y' : Fin (k * (d + 1)) -> Real) :
    SchwartzNPoint d (k + 1) :=
  BHW.reducedTestLift k d
    (osiiStep4CenteredComplexBlockRadialGRealSchwartz
      (d + 1) hrho endpointCenter endpointImag)
    (osiiStep4CenteredPartialConvolutionKernelFullSource
      d k hrho center y y')

@[simp] theorem
    osiiStep4RadialEndpointLiftedCenteredPartialConvolutionKernelFullSource_apply
    (d k : Nat) [NeZero d] {rho : Real} (hrho : 0 < rho)
    (endpointCenter endpointImag : SpacetimeDim d)
    (center y y' : Fin (k * (d + 1)) -> Real)
    (x : NPointDomain d (k + 1)) :
    osiiStep4RadialEndpointLiftedCenteredPartialConvolutionKernelFullSource
        d k hrho endpointCenter endpointImag center y y' x =
      osiiStep4ComplexBlockRadialG (d + 1) rho
          (osiiStep4ComplexOfRealImag (x 0 - endpointCenter) endpointImag) *
        osiiStep4CenteredPartialConvolutionKernelFullSource
          d k hrho center y y'
            (BHW.reducedDiffMapReal (k + 1) d x) := by
  simp [osiiStep4RadialEndpointLiftedCenteredPartialConvolutionKernelFullSource]

theorem tsupport_precomp_subset_positiveSource
    {X Y alpha : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Zero alpha]
    {f : Y -> alpha} {h : X -> Y} (hh : Continuous h) :
    tsupport (fun x => f (h x)) <= h ⁻¹' tsupport f := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage hh)
  intro x hx
  exact subset_closure (by simpa [Function.mem_support] using hx)

theorem reducedTestLift_tsupport_basepoint_mem_positiveSource
    (d m : Nat)
    (chi : SchwartzMap (SpacetimeDim d) Complex)
    (phi : SchwartzNPoint d m)
    (x : NPointDomain d (m + 1))
    (hx : x ∈ tsupport
      ((BHW.reducedTestLift m d chi phi : SchwartzNPoint d (m + 1)) :
        NPointDomain d (m + 1) -> Complex)) :
    x 0 ∈ tsupport (chi : SpacetimeDim d -> Complex) := by
  have hprod :
      x ∈ tsupport (fun u : NPointDomain d (m + 1) =>
        chi (u 0) * phi (BHW.reducedDiffMapReal (m + 1) d u)) := by
    have hfun :
        ((BHW.reducedTestLift m d chi phi : SchwartzNPoint d (m + 1)) :
          NPointDomain d (m + 1) → Complex) =
          fun u => chi (u 0) * phi (BHW.reducedDiffMapReal (m + 1) d u) := by
      funext u
      exact BHW.reducedTestLift_apply m d chi phi u
    rw [← hfun]
    exact hx
  have hheadPre :
      x ∈ tsupport (fun u : NPointDomain d (m + 1) => chi (u 0)) :=
    tsupport_mul_subset_left hprod
  exact tsupport_precomp_subset_positiveSource
    (f := (chi : SpacetimeDim d -> Complex))
    (h := fun u : NPointDomain d (m + 1) => u 0)
    (by simpa using
      (continuous_apply (0 : Fin (m + 1)) :
        Continuous (fun u : NPointDomain d (m + 1) => u 0))) hheadPre

/-- Positive endpoint and positive reduced-gap centers put the complete lifted
source in the ordered positive-time region. -/
theorem
    osiiStep4RadialEndpointLiftedCenteredPartialConvolutionKernel_tsupport_ordered
    (d k : Nat) [NeZero d] {rho : Real} (hrho : 0 < rho)
    (endpointCenter endpointImag : SpacetimeDim d)
    (center y y' : Fin (k * (d + 1)) -> Real)
    (hEndpointCenter : rho / 4 <= endpointCenter 0)
    (hcenter : forall i : Fin k,
      rho / 2 <= center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    tsupport
        ((osiiStep4RadialEndpointLiftedCenteredPartialConvolutionKernelFullSource
          d k hrho endpointCenter endpointImag center y y' :
            SchwartzNPoint d (k + 1)) :
              NPointDomain d (k + 1) -> Complex) <=
      OrderedPositiveTimeRegion d (k + 1) := by
  intro x hx
  let chi : SchwartzMap (SpacetimeDim d) Complex :=
    osiiStep4CenteredComplexBlockRadialGRealSchwartz
      (d + 1) hrho endpointCenter endpointImag
  let phi : SchwartzNPoint d k :=
    osiiStep4CenteredPartialConvolutionKernelFullSource
      d k hrho center y y'
  have hred :
      BHW.reducedDiffMapReal (k + 1) d x ∈
        tsupport (phi : NPointDomain d k -> Complex) := by
    exact reducedTestLift_tsupport_subset_reducedDiff_preimage_tsupport
      chi phi hx
  have hgap : forall i : Fin k, 0 < x i.succ 0 - x i.castSucc 0 := by
    intro i
    have hpos :=
      osiiStep4CenteredPartialConvolutionKernelFullSource_reduced_time_pos
        d k hrho center y y' hcenter
          (BHW.reducedDiffMapReal (k + 1) d x) hred i
    rw [BHW.reducedDiffMapReal_apply] at hpos
    exact hpos
  have hmono : StrictMono (fun i : Fin (k + 1) => x i 0) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact sub_pos.mp (hgap i)
  have hbase : 0 < x 0 0 := by
    apply osiiStep4CenteredComplexBlockRadialGRealSchwartz_time_pos
      d hrho endpointCenter endpointImag hEndpointCenter (x 0)
    exact reducedTestLift_tsupport_basepoint_mem_positiveSource
      d k chi phi x hx
  intro i
  constructor
  · exact hbase.trans_le (hmono.monotone (Fin.zero_le i))
  · intro j hij
    exact hmono hij

/-- The preceding source packaged as an input to the continuous OS Hilbert
vector map. -/
noncomputable def
    osiiStep4RadialEndpointPositiveTimeSource
    (d k : Nat) [NeZero d] {rho : Real} (hrho : 0 < rho)
    (endpointCenter endpointImag : SpacetimeDim d)
    (center y y' : Fin (k * (d + 1)) -> Real)
    (hEndpointCenter : rho / 4 <= endpointCenter 0)
    (hcenter : forall i : Fin k,
      rho / 2 <= center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    euclideanPositiveTimeSubmodule (d := d) (k + 1) :=
  ⟨osiiStep4RadialEndpointLiftedCenteredPartialConvolutionKernelFullSource
      d k hrho endpointCenter endpointImag center y y',
    osiiStep4RadialEndpointLiftedCenteredPartialConvolutionKernel_tsupport_ordered
      d k hrho endpointCenter endpointImag center y y'
        hEndpointCenter hcenter⟩

end OSReconstruction
