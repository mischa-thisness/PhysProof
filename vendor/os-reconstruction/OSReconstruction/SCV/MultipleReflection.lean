/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.SeparationQuotient
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Module.Multilinear.Bounded
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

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
