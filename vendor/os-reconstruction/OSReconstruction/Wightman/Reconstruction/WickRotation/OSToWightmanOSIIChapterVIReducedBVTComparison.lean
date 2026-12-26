/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFrequencyReduction
public import Init
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
public import OSReconstruction.ComplexLieGroups.JostPoints
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.SCV.DistributionalEOWSupport
public import Mathlib.Topology.MetricSpace.Thickening
public import OSReconstruction.ComplexLieGroups.D1OrbitSet
public import OSReconstruction.ComplexLieGroups.BHWCore
public import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialLocalMeanValue
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRegularizationRadius
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairPhysicalBlockPatch
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIMixedSpatialCoordinates
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceSpatialDensity
public import OSReconstruction.SCV.TubeBoundaryValueExistence
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialProductBasepointSource
public import OSReconstruction.GeneralResults.FinProductIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OSReconstruction.SCV.EuclideanWeylPairing
public import OSReconstruction.SCV.SchwartzFiniteSeminormBound
public import OSReconstruction.Wightman.SchwartzTensorProduct
public import OSReconstruction.SCV.DistributionalRepresentationUniqueness
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalStageEdgeInvariant
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialSpatialSource
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVDifferenceReducedSupport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVVacuumSource
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSchwingerFunctional
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTimeProduct
public import OSReconstruction.GeneralResults.SchwartzFubini
public import OSReconstruction.SCV.DistributionalEOWCutoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanReducedFiberMarginalSchwartz
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullBoundary
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
public import Mathlib.GroupTheory.Perm.Fin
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
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Convex.PathConnected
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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.Basic
public import OSReconstruction.SCV.ConeDefs
public import OSReconstruction.SCV.LaplaceSchwartz
public import OSReconstruction.SCV.PaleyWienerSchwartz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import OSReconstruction.SCV.PaleyWiener
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReducedInput
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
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
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductSourceNormalization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSupportCore
public import OSReconstruction.SCV.EuclideanWeylOpen
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIA0LocalSchwinger
public import OSReconstruction.SCV.DistributionalRepresentationGluing
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIILemma51AxisPair
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSemigroup
public import OSReconstruction.SCV.Osgood
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIMZFlatTubeEnvelope
public import OSReconstruction.SCV.SchwartzComplete
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSchwingerSourceCurrent
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIFixedWindowSelectors
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductNeighborhood
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSpatialMomentum
public import OSReconstruction.SCV.LaplaceHolomorphic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceOrderedGeometry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness
public import OSReconstruction.GeneralResults.SchwartzDamping
public import OSReconstruction.SCV.Polydisc

@[expose] public section

open Complex MeasureTheory Set
open scoped Classical

namespace OSReconstruction

namespace OSIIChapterV

/-- Reindex a full spatial particle-coordinate block into its absolute head
and reduced tail blocks. -/
def section43SpatialHeadTailIndexEquiv (d k : ℕ) :
    Fin (k + 1) × Fin d ≃ Fin d ⊕ (Fin k × Fin d) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  invFun s := match s with
    | Sum.inl j => (0, j)
    | Sum.inr p => (p.1.succ, p.2)
  left_inv := by
    intro p
    rcases p with ⟨i, j⟩
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro i
      rfl
  right_inv := by
    intro s
    cases s with
    | inl j => rfl
    | inr p => rfl

@[simp] theorem section43SpatialHeadTailIndexEquiv_head
    (d k : ℕ) (j : Fin d) :
    section43SpatialHeadTailIndexEquiv d k (0, j) = Sum.inl j := rfl

@[simp] theorem section43SpatialHeadTailIndexEquiv_tail
    (d k : ℕ) (i : Fin k) (j : Fin d) :
    section43SpatialHeadTailIndexEquiv d k (i.succ, j) = Sum.inr (i, j) := rfl

theorem section43SpatialFlatCLE_measurePreserving (d n : ℕ) :
    MeasurePreserving
      (section43SpatialFlatCLE d n)
      (volume : Measure (Section43SpatialSpace d n))
      (volume : Measure (Fin (n * d) → ℝ)) := by
  let h := (section43EuclideanSpaceMeasurableEquiv_measurePreserving
      (Fin n × Fin d)).trans
      (volume_measurePreserving_piCongrLeft
        (fun _ : Fin (n * d) => ℝ) finProdFinEquiv)
  convert h using 1
  funext eta i
  rw [section43SpatialFlatCLE_apply]
  change
    (EuclideanSpace.equiv (ι := Fin n × Fin d) (𝕜 := ℝ) eta)
        (finProdFinEquiv.symm i) =
      (Equiv.piCongrLeft (fun _ : Fin (n * d) => ℝ) finProdFinEquiv
        (EuclideanSpace.equiv (ι := Fin n × Fin d) (𝕜 := ℝ) eta)) i
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp

end OSIIChapterV
end OSReconstruction
