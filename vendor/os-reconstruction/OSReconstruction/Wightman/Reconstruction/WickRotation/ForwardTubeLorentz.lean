/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Michael Douglas, ModularPhysics Contributors
-/
module

public import Init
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

@[expose] public section

open scoped Classical

noncomputable section

variable {d : ℕ} [NeZero d]

/-- A function with polynomial growth times a Schwartz function is integrable.

    If g : E → ℂ satisfies ‖g(x)‖ ≤ C · (1 + ‖x‖)^N and f is Schwartz,
    then g · f is integrable, because Schwartz functions decay faster than
    any polynomial.

    Proof uses `add_pow_le` to bound (1+‖x‖)^N ≤ 2^(N-1) * (1 + ‖x‖^N),
    then `SchwartzMap.integrable` and `SchwartzMap.integrable_pow_mul` from Mathlib
    (via `HasTemperateGrowth` for volume on finite-dimensional Pi types). -/
theorem polynomial_growth_mul_schwartz_integrable {d n : ℕ} [NeZero d]
    (g : NPointDomain d n → ℂ)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (C_bd : ℝ) (N : ℕ) (hC : C_bd > 0)
    (hg : ∀ x, ‖g x‖ ≤ C_bd * (1 + ‖x‖) ^ N)
    (f : SchwartzNPoint d n) :
    MeasureTheory.Integrable (fun x => g x * f x) MeasureTheory.volume := by
  -- Provide instances for Schwartz integrability
  haveI : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (NPointDomain d n)) :=
    MeasureTheory.Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
  haveI : (MeasureTheory.volume : MeasureTheory.Measure (NPointDomain d n)).HasTemperateGrowth :=
    inferInstance
  have hf_int := f.integrable (μ := MeasureTheory.volume)
  have hpow_int := SchwartzMap.integrable_pow_mul MeasureTheory.volume f N
  -- The dominating function: C_bd * 2^(N-1) * (‖f x‖ + ‖x‖^N * ‖f x‖)
  have hg_dom_int : MeasureTheory.Integrable
      (fun x => C_bd * 2 ^ (N - 1) * (‖f x‖ + ‖x‖ ^ N * ‖f x‖))
      MeasureTheory.volume :=
    (hf_int.norm.add hpow_int).const_mul _
  -- Measurability of g * f
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => g x * f x)
      MeasureTheory.volume :=
    hg_meas.mul f.continuous.aestronglyMeasurable
  -- Pointwise bound using add_pow_le
  have hbound : ∀ x : NPointDomain d n,
      ‖g x * f x‖ ≤ C_bd * 2 ^ (N - 1) * (‖f x‖ + ‖x‖ ^ N * ‖f x‖) := by
    intro x
    rw [norm_mul]
    have h1 := hg x
    have hnf : (0 : ℝ) ≤ ‖f x‖ := norm_nonneg _
    have h2 : (1 + ‖x‖) ^ N ≤ 2 ^ (N - 1) * (1 ^ N + ‖x‖ ^ N) :=
      add_pow_le (by positivity) (norm_nonneg x) N
    have step1 : ‖g x‖ * ‖f x‖ ≤ C_bd * (1 + ‖x‖) ^ N * ‖f x‖ :=
      mul_le_mul_of_nonneg_right h1 hnf
    have step2 : C_bd * (1 + ‖x‖) ^ N * ‖f x‖ ≤
        C_bd * (2 ^ (N - 1) * (1 ^ N + ‖x‖ ^ N)) * ‖f x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (le_of_lt hC)) hnf
    have step3 : C_bd * (2 ^ (N - 1) * (1 ^ N + ‖x‖ ^ N)) * ‖f x‖ =
        C_bd * 2 ^ (N - 1) * (‖f x‖ + ‖x‖ ^ N * ‖f x‖) := by
      simp only [one_pow]; ring
    linarith
  exact hg_dom_int.mono' hmeas (Filter.Eventually.of_forall hbound)

-- `wickRotation_not_in_PET_null` and `ae_euclidean_points_in_permutedTube`
-- were DELETED because the statements are FALSE for n ≥ d+2 (see W11Counterexample.lean).
-- Use `wickRotation_in_translatedPET_null` / `ae_euclidean_points_in_translatedPET` instead.

end
