/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Seminorm
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Denumerable
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Tactic.Module
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Module.Multilinear.Bounded
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Algebra.Module.Star
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

@[expose] public section

open Real Filter
open scoped Topology

noncomputable section

namespace SCV
namespace MultipleReflection

/-- The key doubling inequality behind the multiple-reflection contraction
argument. -/
structure HasDoublingBound (N : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 < t → 0 ≤ N t
  nonneg_zero : 0 ≤ N 0
  doubling : ∀ t, 0 < t → N t ^ 2 ≤ N 0 * N (2 * t)

theorem contraction_of_zero_base (N : ℝ → ℝ) (hD : HasDoublingBound N)
    (t : ℝ) (ht : 0 < t) (hN0 : N 0 = 0) :
    N t ≤ N 0 := by
  have h := hD.doubling t ht
  rw [hN0, zero_mul] at h
  have := hD.nonneg t ht
  nlinarith [sq_nonneg (N t)]

/-- Log form of the doubling inequality. -/
theorem log_doubling (N : ℝ → ℝ) (hD : HasDoublingBound N)
    (t : ℝ) (ht : 0 < t)
    (hNt : 0 < N t) (hN0 : 0 < N 0) (hN2t : 0 < N (2 * t)) :
    2 * Real.log (N t) ≤ Real.log (N 0) + Real.log (N (2 * t)) := by
  have hdb := hD.doubling t ht
  have h1 : Real.log (N t ^ 2) ≤ Real.log (N 0 * N (2 * t)) :=
    Real.log_le_log (by positivity) hdb
  rw [Real.log_pow, Real.log_mul (ne_of_gt hN0) (ne_of_gt hN2t)] at h1
  exact_mod_cast h1

/-- Iterated log bound from repeated doubling. -/
theorem iterated_log_doubling (N : ℝ → ℝ) (hD : HasDoublingBound N)
    (t : ℝ) (ht : 0 < t)
    (hNpos_dyadic : ∀ k : ℕ, 0 < N (2 ^ k * t)) (hN0 : 0 < N 0)
    (n : ℕ) :
    Real.log (N t) ≤
      (1 - (1 / 2 : ℝ) ^ n) * Real.log (N 0) +
      (1 / 2 : ℝ) ^ n * Real.log (N (2 ^ n * t)) := by
  induction n with
  | zero =>
      simp [pow_zero, one_mul]
  | succ n ih =>
      have h2nt_pos : 0 < 2 ^ n * t := by positivity
      have hN2nt_pos := hNpos_dyadic n
      have hN2n1t_pos := hNpos_dyadic (n + 1)
      have hlog := log_doubling N hD (2 ^ n * t) h2nt_pos hN2nt_pos hN0 (by
        rw [show 2 * (2 ^ n * t) = 2 ^ (n + 1) * t by ring]
        exact hN2n1t_pos)
      rw [show 2 * (2 ^ n * t) = 2 ^ (n + 1) * t by ring] at hlog
      have hlog' : Real.log (N (2 ^ n * t)) ≤
          (1 / 2 : ℝ) * Real.log (N 0) +
          (1 / 2 : ℝ) * Real.log (N (2 ^ (n + 1) * t)) := by
        linarith
      calc
        Real.log (N t)
          ≤ (1 - (1 / 2 : ℝ) ^ n) * Real.log (N 0) +
              (1 / 2 : ℝ) ^ n * Real.log (N (2 ^ n * t)) := ih
        _ ≤ (1 - (1 / 2 : ℝ) ^ n) * Real.log (N 0) +
              (1 / 2 : ℝ) ^ n *
                ((1 / 2 : ℝ) * Real.log (N 0) +
                  (1 / 2 : ℝ) * Real.log (N (2 ^ (n + 1) * t))) := by
              have h12n : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
              linarith [mul_le_mul_of_nonneg_left hlog' h12n]
        _ = (1 - (1 / 2 : ℝ) ^ (n + 1)) * Real.log (N 0) +
              (1 / 2 : ℝ) ^ (n + 1) * Real.log (N (2 ^ (n + 1) * t)) := by
              ring

/-- Remainder form of the iterated log bound. -/
theorem iterated_log_remainder (N : ℝ → ℝ) (hD : HasDoublingBound N)
    (t : ℝ) (ht : 0 < t)
    (hNpos_dyadic : ∀ k : ℕ, 0 < N (2 ^ k * t)) (hN0 : 0 < N 0)
    (n : ℕ) :
    Real.log (N t) ≤
      Real.log (N 0) + (1 / 2 : ℝ) ^ n * (Real.log (N (2 ^ n * t)) - Real.log (N 0)) := by
  have := iterated_log_doubling N hD t ht hNpos_dyadic hN0 n
  linarith

/-- Abstract multiple-reflection contraction theorem. -/
theorem contraction_of_doubling_and_growth (N : ℝ → ℝ)
    (hD : HasDoublingBound N)
    (C α : ℝ) (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ T, 1 ≤ T → N T ≤ C * T ^ α)
    (t : ℝ) (ht : 0 < t) :
    N t ≤ N 0 := by
  rcases eq_or_lt_of_le hD.nonneg_zero with hN0_eq | hN0_pos
  · exact contraction_of_zero_base N hD t ht hN0_eq.symm
  rcases eq_or_lt_of_le (hD.nonneg t ht) with hNt_eq | hNt_pos
  · linarith
  have hNpos_dyadic : ∀ n : ℕ, 0 < N (2 ^ n * t) := by
    intro n
    induction n with
    | zero =>
        simpa [pow_zero, one_mul] using hNt_pos
    | succ n ih =>
        have h2nt_pos : 0 < 2 ^ n * t := by positivity
        have hdb := hD.doubling (2 ^ n * t) h2nt_pos
        rw [show 2 * (2 ^ n * t) = 2 ^ (n + 1) * t by ring] at hdb
        have hsq : 0 < N (2 ^ n * t) ^ 2 := by positivity
        by_contra h
        push_neg at h
        have hnn := hD.nonneg (2 ^ (n + 1) * t) (by positivity)
        have hzero : N (2 ^ (n + 1) * t) = 0 := le_antisymm h hnn
        rw [hzero, mul_zero] at hdb
        linarith
  rw [← Real.log_le_log_iff hNt_pos hN0_pos]
  apply le_of_forall_pos_lt_add
  intro ε hε
  set K := |Real.log C| + α * |Real.log t| + |Real.log (N 0)| + 1
  have h_nr :
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  have h_r :
      Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have h_combined :
      Filter.Tendsto
        (fun n : ℕ => K * (1 / 2 : ℝ) ^ n + α * Real.log 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n))
        Filter.atTop (nhds 0) := by
    have := (h_r.const_mul K).add (h_nr.const_mul (α * Real.log 2))
    simp only [mul_zero, zero_add] at this
    exact this.congr (fun n => by ring)
  rw [Metric.tendsto_atTop] at h_combined
  obtain ⟨n₀, hn₀⟩ := h_combined ε hε
  obtain ⟨n₁, hn₁'⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 : ℝ) / 2 < 1)
  have hn₁_bound : 1 ≤ 2 ^ n₁ * t := by
    have h2pos : (0 : ℝ) < 2 ^ n₁ := by positivity
    have h12 : (1 / 2 : ℝ) ^ n₁ * 2 ^ n₁ = 1 := by
      rw [one_div, inv_pow, inv_mul_cancel₀ (ne_of_gt h2pos)]
    nlinarith
  set n := max n₀ n₁
  have hn_ge : n₀ ≤ n := le_max_left _ _
  specialize hn₀ n hn_ge
  rw [Real.dist_eq, sub_zero] at hn₀
  have hiter := iterated_log_remainder N hD t ht hNpos_dyadic hN0_pos n
  have h2nt_ge_1 : 1 ≤ 2 ^ n * t := by
    calc
      (1 : ℝ) ≤ 2 ^ n₁ * t := hn₁_bound
      _ ≤ 2 ^ n * t := by
          apply mul_le_mul_of_nonneg_right _ ht.le
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_right _ _)
  have hN2nt_pos := hNpos_dyadic n
  have hN2nt_bound := hbound (2 ^ n * t) h2nt_ge_1
  have hlog_N : Real.log (N (2 ^ n * t)) ≤ Real.log C + α * Real.log (2 ^ n * t) := by
    have h1 : Real.log (N (2 ^ n * t)) ≤ Real.log (C * (2 ^ n * t) ^ α) :=
      Real.log_le_log hN2nt_pos hN2nt_bound
    rw [Real.log_mul (ne_of_gt hC) (by positivity), Real.log_rpow (by positivity)] at h1
    exact h1
  have hlog_2nt : Real.log (2 ^ n * t) = (n : ℝ) * Real.log 2 + Real.log t := by
    rw [Real.log_mul (by positivity) (ne_of_gt ht), Real.log_pow]
  have hrem : Real.log (N (2 ^ n * t)) - Real.log (N 0) ≤ K + α * Real.log 2 * n := by
    have := hlog_N
    rw [hlog_2nt] at this
    have h1 : Real.log C ≤ |Real.log C| := le_abs_self _
    have h2 : α * Real.log t ≤ α * |Real.log t| := by
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hα
    have h3 : -Real.log (N 0) ≤ |Real.log (N 0)| := neg_le_abs _
    nlinarith
  have h12n : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  calc
    Real.log (N t)
      ≤ Real.log (N 0) +
          (1 / 2 : ℝ) ^ n * (Real.log (N (2 ^ n * t)) - Real.log (N 0)) := hiter
    _ ≤ Real.log (N 0) + (1 / 2 : ℝ) ^ n * (K + α * Real.log 2 * n) := by
        linarith [mul_le_mul_of_nonneg_left hrem h12n]
    _ < Real.log (N 0) + ε := by
        have hsmall :
            (1 / 2 : ℝ) ^ n * (K + α * Real.log 2 * n) < ε := by
          have habs :
              K * (1 / 2 : ℝ) ^ n + α * Real.log 2 * (n : ℝ) * (1 / 2 : ℝ) ^ n < ε :=
            lt_of_le_of_lt (le_abs_self _) (by simpa [mul_assoc] using hn₀)
          linarith
        linarith

end MultipleReflection
end SCV
