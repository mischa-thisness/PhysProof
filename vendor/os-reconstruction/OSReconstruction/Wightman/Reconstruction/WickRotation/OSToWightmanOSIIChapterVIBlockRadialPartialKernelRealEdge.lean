/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialPartialKernelE0Source
import Init
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialLocalMeanValue
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRegularizationRadius
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairPhysicalBlockPatch
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialProductBasepointSource
import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
import OSReconstruction.ComplexLieGroups.D1OrbitSet
import OSReconstruction.ComplexLieGroups.JostPoints
import OSReconstruction.SCV.DistributionalUniqueness
import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
import OSReconstruction.SCV.DistributionalEOWKernelRecovery
import OSReconstruction.SCV.TubeDomainExtension
import OSReconstruction.SCV.DistributionalEOWSupport
import Mathlib.Topology.MetricSpace.Thickening
import OSReconstruction.ComplexLieGroups.BHWCore
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex
import OSReconstruction.SCV.EuclideanWeylOpen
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
import OSReconstruction.Wightman.Reconstruction.BlockIntegral
import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
import OSReconstruction.Wightman.Reconstruction.SchwingerOS
import OSReconstruction.Wightman.WightmanAxioms
import OSReconstruction.Wightman.Spacetime.MinkowskiGeometry
import OSReconstruction.SCV.SeparatelyAnalytic
import OSReconstruction.SCV.EdgeOfWedge
import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.UnitInterval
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
import OSReconstruction.Bridge.AxiomBridge
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.Basic
import OSReconstruction.GeneralResults.FinProductIntegral
import OSReconstruction.SCV.ConeDefs
import OSReconstruction.SCV.LaplaceSchwartz
import OSReconstruction.SCV.PaleyWienerSchwartz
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
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
import OSReconstruction.Wightman.SpectralEquivalence
import Mathlib.Analysis.Distribution.Support
import OSReconstruction.SCV.FourierLaplaceRepresentation
import OSReconstruction.Wightman.Reconstruction.UniversalProjection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OSReconstruction.SCV.ConnectedNeighborhood
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
import OSReconstruction.SCV.DistributionalEOWKernel
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullBoundary
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductSourceNormalization
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSupportCore
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIA0LocalSchwinger
import OSReconstruction.SCV.DistributionalRepresentationGluing
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIILemma51AxisPair
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSemigroup
import OSReconstruction.SCV.Osgood
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIMZFlatTubeEnvelope
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTimeProduct
import OSReconstruction.SCV.SchwartzComplete
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSchwingerSourceCurrent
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
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceOrderedGeometry
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness
import OSReconstruction.GeneralResults.SchwartzDamping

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
