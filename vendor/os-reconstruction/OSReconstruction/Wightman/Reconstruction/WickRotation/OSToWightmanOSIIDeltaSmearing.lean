/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSpatialMomentum
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.HeadBlockTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.DenseCLM
public import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
public import OSReconstruction.Wightman.Reconstruction.SchwingerOS
public import OSReconstruction.Wightman.Reconstruction.SliceIntegral
public import OSReconstruction.SCV.LaplaceHolomorphic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import OSReconstruction.Wightman.Reconstruction.Core
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import OSReconstruction.Wightman.Reconstruction.SchwartzPartialEval
public import OSReconstruction.Wightman.Reconstruction.HeadTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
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

@[expose] public section

noncomputable section

open Complex Topology MeasureTheory Filter
open scoped Classical NNReal BigOperators

namespace OSReconstruction

/-- Translating a positive-orthant compact-support test by a positive-orthant
center keeps the translated test supported in the positive orthant. -/
theorem translate_positiveOrthant_schwartz_mem
    {m : ℕ}
    (φ : SchwartzMap (Fin m → ℝ) ℂ)
    (hφ_pos : tsupport (φ : (Fin m → ℝ) → ℂ) ⊆
      {x : Fin m → ℝ | ∀ i : Fin m, 0 < x i})
    (hφ_compact : HasCompactSupport (φ : (Fin m → ℝ) → ℂ))
    (x0 : Fin m → ℝ) (hx0 : ∀ i : Fin m, 0 < x0 i) :
    tsupport (SCV.translateSchwartz (-x0) φ : (Fin m → ℝ) → ℂ) ⊆
        {x : Fin m → ℝ | ∀ i : Fin m, 0 < x i} ∧
      HasCompactSupport
        (SCV.translateSchwartz (-x0) φ : (Fin m → ℝ) → ℂ) := by
  constructor
  · intro x hx i
    have hx_pre :
        x + (-x0) ∈ tsupport (φ : (Fin m → ℝ) → ℂ) := by
      exact tsupport_comp_subset_preimage
        (φ : (Fin m → ℝ) → ℂ)
        (f := fun y : Fin m → ℝ => y + (-x0))
        (Homeomorph.addRight (-x0)).continuous hx
    have hpre : 0 < (x + (-x0)) i := hφ_pos hx_pre i
    have hx_gt : x0 i < x i := by
      simpa [Pi.add_apply, sub_eq_add_neg] using hpre
    exact lt_trans (hx0 i) hx_gt
  · change HasCompactSupport (fun x => φ (x + (-x0)))
    exact hφ_compact.comp_homeomorph (Homeomorph.addRight (-x0))

/-- A normalized, pointwise nonnegative real-valued Schwartz test has
`L¹`-norm one. -/
theorem integral_norm_eq_one_of_nonnegative_real_schwartz
    {m : ℕ}
    (φ : SchwartzMap (Fin m → ℝ) ℂ)
    (hφ_nonneg : ∀ x, 0 ≤ (φ x).re)
    (hφ_real : ∀ x, (φ x).im = 0)
    (hφ_int : ∫ x : Fin m → ℝ, φ x = 1) :
    ∫ x : Fin m → ℝ, ‖φ x‖ = 1 := by
  have hnorm_re : ∀ x : Fin m → ℝ, ‖φ x‖ = (φ x).re := by
    intro x
    rw [← Complex.re_eq_norm.mpr ⟨hφ_nonneg x, (hφ_real x).symm⟩]
  simp_rw [hnorm_re]
  rw [show (fun x : Fin m → ℝ => (φ x).re) =
      (fun x : Fin m → ℝ => RCLike.re (φ x)) from rfl]
  rw [integral_re (SchwartzMap.integrable φ)]
  have := congrArg Complex.re hφ_int
  simpa using this

/-- Shrinking compact Schwartz bumps, translated to `x0`, eventually have
compact support inside every neighborhood of `x0`.  Simultaneously, adding
`x0` maps the original shrinking supports into that neighborhood. -/
theorem eventually_translate_shrinking_schwartz_supportsInOpen_and_mapsTo
    {m : ℕ}
    (φ : ℕ → SchwartzMap (Fin m → ℝ) ℂ)
    (r : ℕ → ℝ)
    (x0 : Fin m → ℝ)
    (U : Set (Fin m → ℝ))
    (hφ_compact :
      ∀ n, HasCompactSupport (φ n : (Fin m → ℝ) → ℂ))
    (hφ_support :
      ∀ n, Function.support (φ n : (Fin m → ℝ) → ℂ) ⊆
        Metric.ball (0 : Fin m → ℝ) (r n))
    (hr : Tendsto r atTop (𝓝 0))
    (hU : U ∈ 𝓝 x0) :
    ∀ᶠ n in atTop,
      SCV.SupportsInOpen
          (SCV.translateSchwartz (-x0) (φ n) :
            (Fin m → ℝ) → ℂ) U ∧
        Set.MapsTo (fun y : Fin m → ℝ => x0 + y)
          (tsupport (φ n : (Fin m → ℝ) → ℂ)) U := by
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hr_small : ∀ᶠ n : ℕ in atTop, r n < ε := by
    have hdist : ∀ᶠ n : ℕ in atTop, dist (r n) 0 < ε :=
      (Metric.tendsto_nhds.mp hr) ε hε_pos
    filter_upwards [hdist] with n hn
    rw [Real.dist_eq] at hn
    exact lt_of_le_of_lt (le_abs_self (r n)) (by simpa using hn)
  filter_upwards [hr_small] with n hn_small
  have hφ_tsupport_closed :
      tsupport (φ n : (Fin m → ℝ) → ℂ) ⊆
        Metric.closedBall (0 : Fin m → ℝ) (r n) := by
    change closure (Function.support (φ n : (Fin m → ℝ) → ℂ)) ⊆
      Metric.closedBall (0 : Fin m → ℝ) (r n)
    exact
      closure_minimal
        (fun y hy => Metric.ball_subset_closedBall (hφ_support n hy))
        Metric.isClosed_closedBall
  constructor
  · constructor
    · change HasCompactSupport (fun x => φ n (x + (-x0)))
      exact (hφ_compact n).comp_homeomorph (Homeomorph.addRight (-x0))
    · intro x hx
      have hx_pre :
          x + (-x0) ∈ tsupport (φ n : (Fin m → ℝ) → ℂ) := by
        exact
          tsupport_comp_subset_preimage
            (φ n : (Fin m → ℝ) → ℂ)
            (f := fun y : Fin m → ℝ => y + (-x0))
            (Homeomorph.addRight (-x0)).continuous hx
      have hclosed := hφ_tsupport_closed hx_pre
      have hdist_eq : dist x x0 = dist (x + (-x0)) 0 := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        ext i
        simp [Pi.sub_apply, sub_eq_add_neg]
      apply hε_sub
      rw [Metric.mem_ball, hdist_eq]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hclosed) hn_small
  · intro y hy
    have hclosed := hφ_tsupport_closed hy
    have hdist_eq : dist (x0 + y) x0 = dist y 0 := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ext i
      simp [Pi.sub_apply]
    apply hε_sub
    rw [Metric.mem_ball, hdist_eq]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hclosed) hn_small

/-- Compact-support integrability against a scalar branch that is continuous
on the neighborhood reached by the shifted support. -/
theorem integrable_schwartz_mul_continuousOn_shift_of_tsupport_mapsTo
    {m : ℕ}
    (h : SchwartzMap (Fin m → ℝ) ℂ)
    (F : (Fin m → ℝ) → ℂ)
    (x0 : Fin m → ℝ)
    (U : Set (Fin m → ℝ))
    (hh_compact : HasCompactSupport (h : (Fin m → ℝ) → ℂ))
    (hmaps :
      Set.MapsTo (fun y : Fin m → ℝ => x0 + y)
        (tsupport (h : (Fin m → ℝ) → ℂ)) U)
    (hF_cont : ContinuousOn F U) :
    Integrable (fun y : Fin m → ℝ => h y * F (x0 + y)) := by
  let K : Set (Fin m → ℝ) := tsupport (h : (Fin m → ℝ) → ℂ)
  let f : (Fin m → ℝ) → ℂ := fun y => h y * F (x0 + y)
  have hK_compact : IsCompact K := hh_compact
  have hshift_cont :
      ContinuousOn (fun y : Fin m → ℝ => F (x0 + y)) K := by
    exact hF_cont.comp
      ((continuous_const.add continuous_id).continuousOn) hmaps
  have hf_cont : ContinuousOn f K := by
    exact (SchwartzMap.continuous h).continuousOn.mul hshift_cont
  have hf_integrableOn : IntegrableOn f K :=
    hf_cont.integrableOn_compact hK_compact
  have hindicator_integrable : Integrable (K.indicator f) := by
    rw [integrable_indicator_iff hK_compact.measurableSet]
    exact hf_integrableOn
  have hindicator_eq : K.indicator f = f := by
    funext y
    by_cases hy : y ∈ K
    · simp [Set.indicator_of_mem hy]
    · have hzero : h y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [Set.indicator_of_notMem hy, f, hzero]
  simpa [hindicator_eq, f] using hindicator_integrable

end OSReconstruction
