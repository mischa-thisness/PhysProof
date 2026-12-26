/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialPartialKernelE0Source
public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialLocalMeanValue
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRegularizationRadius
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairPhysicalBlockPatch
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialProductBasepointSource
public import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
public import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
public import OSReconstruction.ComplexLieGroups.D1OrbitSet
public import OSReconstruction.ComplexLieGroups.JostPoints
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.SCV.DistributionalEOWSupport
public import Mathlib.Topology.MetricSpace.Thickening
public import OSReconstruction.ComplexLieGroups.BHWCore
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import OSReconstruction.SCV.IdentityTheorem
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
public import OSReconstruction.SCV.EuclideanWeylOpen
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
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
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
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.UnitInterval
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
public import OSReconstruction.Bridge.AxiomBridge
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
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
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductSourceNormalization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSupportCore
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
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
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceOrderedGeometry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness
public import OSReconstruction.GeneralResults.SchwartzDamping

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped Classical

namespace OSReconstruction

theorem tsupport_precomp_subset_realEdge
    {X Y alpha : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Zero alpha]
    {f : Y → alpha} {h : X → Y} (hh : Continuous h) :
    tsupport (fun x => f (h x)) ⊆ h ⁻¹' tsupport f := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage hh)
  intro x hx
  exact subset_closure (by simpa [Function.mem_support] using hx)

theorem normalizedSpatialBasepointCutoff_hasCompactSupport
    (d : Nat) :
    HasCompactSupport
      ((OSIIChapterV.normalizedSpatialBasepointCutoff d).toSchwartz :
        (Fin d → Real) → Complex) := by
  let h :=
    SCV.exists_normalized_schwartz_bump_kernelSupportWithin
      (m := d) 1 (by norm_num)
  have hsupp :
      tsupport ((Classical.choose h : SchwartzMap (Fin d → Real) Complex) :
        (Fin d → Real) → Complex) ⊆ Metric.closedBall 0 1 :=
    (Classical.choose_spec h).2.2.2
  change HasCompactSupport
    ((Classical.choose h : SchwartzMap (Fin d → Real) Complex) :
      (Fin d → Real) → Complex)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin d → Real) 1) ?_
  intro x hx
  exact hsupp (subset_tsupport _ hx)

/-- A normalized spacetime basepoint cutoff whose Euclidean time support is
strictly positive. -/
noncomputable def osiiStep4PositiveTimeBasepointCutoff
    (d : Nat) [NeZero d] : BHW.NormalizedBasepointCutoff d := by
  let chi : SchwartzMap (SpacetimeDim d) Complex :=
    SCV.prependField
      OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f
      (OSIIChapterV.normalizedSpatialBasepointCutoff d).toSchwartz
  refine { toSchwartz := chi, integral_eq_one := ?_ }
  have hslice :
      SCV.sliceIntegral chi =
        (OSIIChapterV.normalizedSpatialBasepointCutoff d).toSchwartz := by
    exact SCV.sliceIntegral_prependField_eq_self
      OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f
      (OSIIChapterV.normalizedSpatialBasepointCutoff d).toSchwartz
      OSIIChapterV.normalizedPositiveTimeBasepointCutoff_integral_eq_one
  have hint := SCV.integral_sliceIntegral chi
  rw [hslice] at hint
  exact
    (show
      (SchwartzMap.integralCLM Complex
        (volume : Measure (SpacetimeDim d))) chi = 1 by
      rw [← hint]
      exact (OSIIChapterV.normalizedSpatialBasepointCutoff d).integral_eq_one)

theorem osiiStep4PositiveTimeBasepointCutoff_time_pos
    (d : Nat) [NeZero d]
    (x : SpacetimeDim d)
    (hx : x ∈ tsupport
      ((osiiStep4PositiveTimeBasepointCutoff d).toSchwartz :
        SpacetimeDim d → Complex)) :
    0 < x 0 := by
  have hprod :
      x ∈ tsupport (fun u : SpacetimeDim d =>
        OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f (u 0) *
          (OSIIChapterV.normalizedSpatialBasepointCutoff d).toSchwartz
            (fun j => u j.succ)) := by
    change x ∈ tsupport (fun u : SpacetimeDim d =>
      OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f (u 0) *
        (OSIIChapterV.normalizedSpatialBasepointCutoff d).toSchwartz
          (fun j => u j.succ)) at hx
    exact hx
  have hheadPre :
      x ∈ tsupport (fun u : SpacetimeDim d =>
        OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f (u 0)) :=
    tsupport_mul_subset_left hprod
  have hhead :
      x 0 ∈ tsupport
        (OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f : Real → Complex) :=
    tsupport_precomp_subset_realEdge
      (f := (OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f : Real → Complex))
      (h := fun u : SpacetimeDim d => u 0)
      (by simpa using
        (continuous_apply (0 : Fin (d + 1)) :
          Continuous (fun u : SpacetimeDim d => u 0))) hheadPre
  exact OSIIChapterV.normalizedPositiveTimeBasepointCutoff.positive hhead

theorem osiiStep4PositiveTimeBasepointCutoff_hasCompactSupport
    (d : Nat) [NeZero d] :
    HasCompactSupport
      ((osiiStep4PositiveTimeBasepointCutoff d).toSchwartz :
        SpacetimeDim d → Complex) := by
  have hcompact :=
    hasCompactSupport_prependField
      OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f
      (OSIIChapterV.normalizedSpatialBasepointCutoff d).toSchwartz
      OSIIChapterV.normalizedPositiveTimeBasepointCutoff.compact
      (normalizedSpatialBasepointCutoff_hasCompactSupport d)
  change HasCompactSupport (fun u : SpacetimeDim d =>
    OSIIChapterV.normalizedPositiveTimeBasepointCutoff.f (u 0) *
      (OSIIChapterV.normalizedSpatialBasepointCutoff d).toSchwartz
        (fun j => u j.succ))
  exact hcompact

/-- The centered reduced block kernel lifted with the positive-time normalized
basepoint cutoff. -/
noncomputable def
    osiiStep4PositiveLiftedCenteredPartialConvolutionKernelFullSource
    (d k : Nat) [NeZero d] {rho : Real} (hrho : 0 < rho)
    (center y y' : Fin (k * (d + 1)) → Real) :
    SchwartzNPoint d (k + 1) :=
  BHW.reducedTestLift k d
    (osiiStep4PositiveTimeBasepointCutoff d).toSchwartz
    (osiiStep4CenteredPartialConvolutionKernelFullSource
      d k hrho center y y')

theorem reducedTestLift_tsupport_basepoint_mem_realEdge
    (d m : Nat)
    (chi : SchwartzMap (SpacetimeDim d) Complex)
    (phi : SchwartzNPoint d m)
    (x : NPointDomain d (m + 1))
    (hx : x ∈ tsupport
      ((BHW.reducedTestLift m d chi phi : SchwartzNPoint d (m + 1)) :
        NPointDomain d (m + 1) → Complex)) :
    x 0 ∈ tsupport (chi : SpacetimeDim d → Complex) := by
  have hprod :
      x ∈ tsupport (fun u : NPointDomain d (m + 1) =>
        chi (u 0) * phi (BHW.reducedDiffMapReal (m + 1) d u)) := by
    change x ∈ tsupport (fun u : NPointDomain d (m + 1) =>
      chi (u 0) * phi (BHW.reducedDiffMapReal (m + 1) d u)) at hx
    exact hx
  have hheadPre :
      x ∈ tsupport (fun u : NPointDomain d (m + 1) => chi (u 0)) :=
    tsupport_mul_subset_left hprod
  exact tsupport_precomp_subset_realEdge
    (f := (chi : SpacetimeDim d → Complex))
    (h := fun u : NPointDomain d (m + 1) => u 0)
    (by simpa using
      (continuous_apply (0 : Fin (m + 1)) :
        Continuous (fun u : NPointDomain d (m + 1) => u 0))) hheadPre

/-- The positive-basepoint lift is carried by the absolute ordered
positive-time sector. -/
theorem
    osiiStep4PositiveLiftedCenteredPartialConvolutionKernel_tsupport_ordered
    (d k : Nat) [NeZero d] {rho : Real} (hrho : 0 < rho)
    (center y y' : Fin (k * (d + 1)) → Real)
    (hcenter : ∀ i : Fin k,
      rho / 2 ≤ center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    tsupport
        ((osiiStep4PositiveLiftedCenteredPartialConvolutionKernelFullSource
          d k hrho center y y' : SchwartzNPoint d (k + 1)) :
            NPointDomain d (k + 1) → Complex) ⊆
      OrderedPositiveTimeRegion d (k + 1) := by
  intro x hx
  let phi : SchwartzNPoint d k :=
    osiiStep4CenteredPartialConvolutionKernelFullSource
      d k hrho center y y'
  have hred :
      BHW.reducedDiffMapReal (k + 1) d x ∈
        tsupport (phi : NPointDomain d k → Complex) := by
    exact reducedTestLift_tsupport_subset_reducedDiff_preimage_tsupport
      (osiiStep4PositiveTimeBasepointCutoff d).toSchwartz phi hx
  have hgap : ∀ i : Fin k, 0 < x i.succ 0 - x i.castSucc 0 := by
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
    apply osiiStep4PositiveTimeBasepointCutoff_time_pos d (x 0)
    exact reducedTestLift_tsupport_basepoint_mem_realEdge d k
      (osiiStep4PositiveTimeBasepointCutoff d).toSchwartz phi x hx
  intro i
  constructor
  · exact hbase.trans_le (hmono.monotone (Fin.zero_le i))
  · intro j hij
    exact hmono hij

/-- Any basepoint lift of this reduced kernel has the compact strict-positive
reduced-time support needed for cutoff independence. -/
theorem
    osiiStep4CenteredPartialConvolutionKernel_reducedTestLift_compactPositiveSupport
    (d k : Nat) [NeZero d]
    (chi : SchwartzMap (SpacetimeDim d) Complex)
    {rho : Real} (hrho : 0 < rho)
    (center y y' : Fin (k * (d + 1)) → Real)
    (hcenter : ∀ i : Fin k,
      rho / 2 ≤ center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    OSIIChapterV.HasCompactStrictPositiveReducedTimeSupport
      (BHW.reducedTestLift k d chi
        (osiiStep4CenteredPartialConvolutionKernelFullSource
          d k hrho center y y')) := by
  let phi : SchwartzNPoint d k :=
    osiiStep4CenteredPartialConvolutionKernelFullSource
      d k hrho center y y'
  let K : Set (Fin k → Real) :=
    section43QTimeCLM d k '' tsupport (phi : NPointDomain d k → Complex)
  have hphiCompact :
      IsCompact (tsupport (phi : NPointDomain d k → Complex)) :=
    (osiiStep4CenteredPartialConvolutionKernelFullSource_hasCompactSupport
      d k hrho center y y').isCompact
  refine ⟨K, hphiCompact.image (section43QTimeCLM d k).continuous, ?_, ?_⟩
  · intro tau htau i
    rcases htau with ⟨xi, hxi, rfl⟩
    change 0 < xi i 0
    exact osiiStep4CenteredPartialConvolutionKernelFullSource_reduced_time_pos
      d k hrho center y y' hcenter xi hxi i
  · intro x hx
    have hred :
        BHW.reducedDiffMapReal (k + 1) d x ∈
          tsupport (phi : NPointDomain d k → Complex) := by
      exact reducedTestLift_tsupport_subset_reducedDiff_preimage_tsupport
        chi phi hx
    refine ⟨BHW.reducedDiffMapReal (k + 1) d x, hred, ?_⟩
    simp [OSIIChapterV.reducedTimeProjectionCLM_apply,
      section43QTimeCLM_apply]

/-- The positive-basepoint lifted source as an honest zero-diagonal Euclidean
test. -/
noncomputable def
    osiiStep4PositiveLiftedCenteredPartialConvolutionKernelZeroDiagonal
    (d k : Nat) [NeZero d] {rho : Real} (hrho : 0 < rho)
    (center y y' : Fin (k * (d + 1)) → Real)
    (hcenter : ∀ i : Fin k,
      rho / 2 ≤ center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    ZeroDiagonalSchwartz d (k + 1) :=
  ⟨osiiStep4PositiveLiftedCenteredPartialConvolutionKernelFullSource
      d k hrho center y y',
    VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion
      (osiiStep4PositiveLiftedCenteredPartialConvolutionKernelFullSource
        d k hrho center y y')
      (osiiStep4PositiveLiftedCenteredPartialConvolutionKernel_tsupport_ordered
        d k hrho center y y' hcenter)⟩

end OSReconstruction
