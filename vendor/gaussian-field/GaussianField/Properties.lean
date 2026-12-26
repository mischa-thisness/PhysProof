/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Properties of the Constructed Gaussian Measure

Downstream consequences of the characteristic functional identity.

## Main results

### Key intermediate result
- `pairing_is_gaussian`: pushforward by evaluation is a 1D Gaussian

### Moments
- `measure_centered`: E[w(f)] = 0 for all f
- `second_moment_eq_covariance`: E[w(f)^2] = <T(f), T(f)>_H = C(f,f)
- `pairing_product_integrable`: w(f)*w(g) is integrable
- `cross_moment_eq_covariance`: E[w(f)*w(g)] = <T(f), T(g)>_H = C(f,g)

### Integrability
- `pairing_integrable`: w(f) is integrable for all f
- `pairing_memLp`: w(f) is in Lᵖ for all finite p (Fernique-type)
-/

module

public import GaussianField.Construction
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

namespace GaussianField

open MeasureTheory ProbabilityTheory TopologicalSpace Complex
open scoped BigOperators NNReal
open Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [DyninMityaginSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SeparableSpace H]
variable (T : E →L[ℝ] H)

/-- The pushforward of the Gaussian measure by evaluation at f is a 1D Gaussian
    with mean 0 and variance ‖T(f)‖² = ⟨T(f), T(f)⟩_H.

    Proof: By Lévy's uniqueness theorem, it suffices to match characteristic functions.
    The charFun of the pushforward at t equals charFun applied to t•f, which by
    our main theorem equals exp(-½ t² ‖T(f)‖²) — exactly the charFun of N(0, ‖T(f)‖²). -/
theorem pairing_is_gaussian (f : E) :
    (measure T).map (fun ω : Configuration E => ω f) =
      gaussianReal 0 (@inner ℝ H _ (T f) (T f) : ℝ).toNNReal := by
  haveI : IsProbabilityMeasure ((measure T).map
      (fun ω : Configuration E => ω f)) :=
    inferInstance
  apply Measure.ext_of_charFun
  funext t
  -- LHS: charFun of the pushforward
  rw [charFun_apply_real]
  -- ∫ x, exp(t*x*I) ∂(map (fun ω => ω f) μ)
  have hmeas_integrand : AEStronglyMeasurable (fun x : ℝ => Complex.exp (↑t * ↑x * I))
      ((measure T).map (fun ω : Configuration E => ω f)) :=
    (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  rw [integral_map (configuration_eval_measurable f).aemeasurable hmeas_integrand]
  -- Now: ∫ ω, exp(t * (ω f) * I) d(measure T)
  -- Use charFun T (t • f)
  have h_char := charFun T (t • f)
  -- Rewrite T(t•f) = t • T(f) and ω(t•f) = t * ω(f)
  simp only [map_smul, smul_eq_mul] at h_char
  -- Match integrands: t * (ω f) * I = I * ↑(t * ω f)
  simp_rw [show ∀ (ω : Configuration E),
      cexp (↑t * ↑(ω f) * I) = cexp (I * ↑(t * ω f))
    from fun ω => by congr 1; push_cast; ring]
  rw [h_char]
  -- RHS: charFun of gaussianReal 0 σ
  rw [charFun_gaussianReal]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [real_inner_smul_left, real_inner_smul_right]
  rw [Real.coe_toNNReal _ real_inner_self_nonneg]
  push_cast; ring

/-- The measure is centered: E[w(f)] = 0 for all test functions f.
    Proof: pushforward by evaluation is N(0, σ²), whose mean is 0. -/
theorem measure_centered (f : E) :
    ∫ ω : Configuration E, ω f ∂(measure T) = 0 := by
  have h_gauss := pairing_is_gaussian T f
  -- Relate to integral on pushforward measure
  have h_map := integral_map (configuration_eval_measurable f).aemeasurable
    (measurable_id.aestronglyMeasurable
      (μ := (measure T).map (fun ω : Configuration E => ω f)))
  -- h_map : ∫ x, id x ∂(map ...) = ∫ ω, id (ω f) ∂μ = ∫ ω, ω f ∂μ
  simp only [id] at h_map
  rw [h_map.symm, h_gauss, integral_id_gaussianReal]

/-- Second moment equals covariance: E[w(f)²] = ‖T(f)‖²_H.
    Proof: pushforward is N(0, σ²), variance of N(0,σ²) is σ². -/
theorem second_moment_eq_covariance (f : E) :
    ∫ ω : Configuration E, (ω f) ^ 2 ∂(measure T) =
      @inner ℝ H _ (T f) (T f) := by
  have h_gauss := pairing_is_gaussian T f
  set σ := (@inner ℝ H _ (T f) (T f) : ℝ).toNNReal with hσ_def
  -- variance = second moment since mean = 0
  have h_var : Var[fun ω : Configuration E => ω f; measure T] =
      ∫ ω, (ω f) ^ 2 ∂(measure T) :=
    variance_of_integral_eq_zero
      (configuration_eval_measurable f).aemeasurable
      (measure_centered T f)
  -- Compute variance via pushforward
  have h_var2 : Var[fun ω : Configuration E => ω f; measure T] = σ := by
    have h : Var[fun x : ℝ => x;
        (measure T).map (fun ω : Configuration E => ω f)] =
        Var[fun ω : Configuration E => ω f; measure T] :=
      variance_map aemeasurable_id (configuration_eval_measurable f).aemeasurable
    rw [← h, h_gauss, variance_fun_id_gaussianReal]
  rw [← h_var, h_var2, hσ_def]
  exact Real.coe_toNNReal _ real_inner_self_nonneg

end GaussianField
