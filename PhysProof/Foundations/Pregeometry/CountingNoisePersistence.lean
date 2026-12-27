import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Persistence of counting noise — A centred Gaussian pair with variances `c / V₁`, `c / V₂` and covariance `c / V₂` stays within a fraction `ε` with probability `2/π * arctan (ε / √(V₂/V₁ - 1))`, for every strength `c`. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace PhysProof.Pregeometry.CountingNoisePersistence

theorem integral_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ w : ℝ, |w| * rexp (-b * w ^ 2) = b⁻¹ := by
  have h1 : ∫ w : ℝ, |w| * rexp (-b * w ^ 2) = ∫ w : ℝ, (fun y => y * rexp (-b * y ^ 2)) |w| := by
    simp only [sq_abs]
  rw [h1, integral_comp_abs (f := fun y => y * rexp (-b * y ^ 2))]
  have h2 : ∫ y in Ioi (0 : ℝ), y * rexp (-b * y ^ 2) = (2 * b)⁻¹ := by
    have h := integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) (by simpa using hb)
    have h3 : ((∫ y in Ioi (0 : ℝ), y * rexp (-b * y ^ 2) : ℝ) : ℂ) = ((2 * b)⁻¹ : ℝ) := by
      rw [← integral_complex_ofReal]
      push_cast
      simpa using h
    exact_mod_cast h3
  rw [h2]
  field_simp

theorem integrable_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable fun w : ℝ => |w| * rexp (-b * w ^ 2) := by
  have h := (integrable_mul_exp_neg_mul_sq hb).norm
  simpa [abs_mul, abs_of_pos (exp_pos _)] using h

theorem lintegral_gaussianPDF_ratio (t : ℝ) :
    ∫⁻ w : ℝ, gaussianPDF 0 1 w * (ENNReal.ofReal |w| * gaussianPDF 0 1 (t * w)) =
      ENNReal.ofReal (π⁻¹ * (1 + t ^ 2)⁻¹) := by
  have hb : 0 < (1 + t ^ 2) / 2 := by positivity
  have e : ∀ w : ℝ, gaussianPDF 0 1 w * (ENNReal.ofReal |w| * gaussianPDF 0 1 (t * w)) =
      ENNReal.ofReal ((2 * π)⁻¹ * (|w| * rexp (-((1 + t ^ 2) / 2) * w ^ 2))) := by
    intro w
    simp only [gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (abs_nonneg w), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hs : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, mul_self_sqrt (by positivity)]
      simp
    have he : rexp (-(w - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) *
        rexp (-(t * w - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) =
        rexp (-((1 + t ^ 2) / 2) * w ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [← he, ← hs]
    ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_abs_mul_exp_neg_mul_sq hb).const_mul _)
    (Filter.Eventually.of_forall fun w => by positivity),
    integral_const_mul, integral_abs_mul_exp_neg_mul_sq hb]
  congr 1
  field_simp

theorem gaussianReal_abs_le_mul (k : ℝ) {w : ℝ} (hw : w ≠ 0) :
    gaussianReal 0 1 {u | |u| ≤ k * |w|} =
      ∫⁻ t in Icc (-k) k, ENNReal.ofReal |w| * gaussianPDF 0 1 (t * w) := by
  have hS : MeasurableSet {u : ℝ | |u| ≤ k * |w|} :=
    measurableSet_le measurable_norm measurable_const
  rw [gaussianReal_apply 0 one_ne_zero, ← lintegral_indicator hS,
    ← lintegral_indicator measurableSet_Icc]
  conv_lhs => rw [← Real.smul_map_volume_mul_right hw]
  rw [lintegral_smul_measure, lintegral_map
    ((measurable_gaussianPDF 0 1).indicator hS) (measurable_mul_const w), smul_eq_mul,
    ← lintegral_const_mul (ENNReal.ofReal |w|)
      (f := fun t => {u : ℝ | |u| ≤ k * |w|}.indicator (gaussianPDF 0 1) (t * w))
      (((measurable_gaussianPDF 0 1).indicator hS).comp (measurable_mul_const w))]
  refine lintegral_congr fun t => ?_
  have hiff : t * w ∈ {u : ℝ | |u| ≤ k * |w|} ↔ t ∈ Icc (-k) k := by
    rw [mem_ofPred_eq, abs_mul, mul_le_mul_iff_left₀ (abs_pos.2 hw), abs_le, mem_Icc]
  by_cases h : t ∈ Icc (-k) k
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h), mul_zero]

theorem standard_ratio {k : ℝ} (hk : 0 ≤ k) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | |p.1| ≤ k * |p.2|} =
      ENNReal.ofReal (2 / π * arctan k) := by
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ k * |p.2|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [Measure.prod_apply_symm hS]
  have h0 : ∀ᵐ w ∂(gaussianReal 0 1), w ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact Measure.ae_ne _ 0
  rw [lintegral_congr_ae (g := fun w => ∫⁻ t in Icc (-k) k,
    ENNReal.ofReal |w| * gaussianPDF 0 1 (t * w)) (h0.mono fun w hw => by
      simpa using gaussianReal_abs_le_mul k hw)]
  have hmeas : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal |p.1| * gaussianPDF 0 1 (p.2 * p.1) := by
    have := measurable_gaussianPDF 0 1
    fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 1) hmeas.lintegral_prod_right']
  simp only [Pi.mul_apply]
  have hin : ∀ w : ℝ, gaussianPDF 0 1 w *
      ∫⁻ t in Icc (-k) k, ENNReal.ofReal |w| * gaussianPDF 0 1 (t * w) =
      ∫⁻ t in Icc (-k) k, gaussianPDF 0 1 w * (ENNReal.ofReal |w| * gaussianPDF 0 1 (t * w)) :=
    fun w => (lintegral_const_mul _ (hmeas.comp measurable_prodMk_left)).symm
  simp_rw [hin]
  rw [lintegral_lintegral_swap (by
    have := measurable_gaussianPDF 0 1
    exact Measurable.aemeasurable (by fun_prop))]
  simp_rw [lintegral_gaussianPDF_ratio]
  have hint : IntegrableOn (fun t : ℝ => π⁻¹ * (1 + t ^ 2)⁻¹) (Icc (-k) k) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => by positivity), integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_inv_one_add_sq, arctan_neg]
  congr 1
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ratio_of_indep {X Y : Ω → ℝ} {v₁ v₂ : ℝ≥0} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v₁) P) (hY : HasLaw Y (gaussianReal 0 v₂) P)
    [IsProbabilityMeasure P] (hXY : IndepFun X Y P) {k : ℝ} (hk : 0 ≤ k) :
    P {ω | |X ω| ≤ k * |Y ω|} = ENNReal.ofReal (2 / π * arctan (k * √(v₂ / v₁))) := by
  have s₁ : 0 < √(v₁ : ℝ) := sqrt_pos.2 (by positivity)
  have s₂ : 0 < √(v₂ : ℝ) := sqrt_pos.2 (by positivity)
  have std : ∀ {Z : Ω → ℝ} {v : ℝ≥0}, v ≠ 0 → HasLaw Z (gaussianReal 0 v) P →
      HasLaw (fun ω => Z ω / √(v : ℝ)) (gaussianReal 0 1) P := by
    intro Z v hv hZ
    have h := gaussianReal_div_const hZ (√(v : ℝ))
    have e : v / NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) = 1 := by
      have hsq : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) = v := NNReal.eq (sq_sqrt v.coe_nonneg)
      rw [hsq, div_self hv]
    rw [zero_div, e] at h
    exact h
  have hX' := std h₁ hX
  have hY' := std h₂ hY
  have hi : IndepFun (fun ω => X ω / √(v₁ : ℝ)) (fun ω => Y ω / √(v₂ : ℝ)) P :=
    hXY.comp (measurable_id.div_const _) (measurable_id.div_const _)
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hY'.aemeasurable).1 hi
  rw [hX'.map_eq, hY'.map_eq] at hpair
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ k * √(v₂ / v₁) * |p.2|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h := standard_ratio (k := k * √(v₂ / v₁)) (by positivity)
  rw [← hpair, Measure.map_apply_of_aemeasurable
    (hX'.aemeasurable.prodMk hY'.aemeasurable) hS] at h
  rw [← h]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, abs_div, abs_of_pos s₁, abs_of_pos s₂]
  rw [sqrt_div (NNReal.coe_nonneg _), div_le_iff₀ s₁]
  have e : k * (√(v₂ : ℝ) / √(v₁ : ℝ)) * (|Y ω| / √(v₂ : ℝ)) * √(v₁ : ℝ) = k * |Y ω| := by
    field_simp
  rw [e]

theorem noise_persistence [IsProbabilityMeasure P] {L₁ L₂ : Ω → ℝ} {c V₁ V₂ ε : ℝ}
    (hc : 0 < c) (hV₁ : 0 < V₁) (hV : V₁ < V₂) (hε : 0 ≤ ε)
    (hG : HasGaussianLaw (fun ω => (L₁ ω, L₂ ω)) P)
    (m₁ : ∫ ω, L₁ ω ∂P = 0) (m₂ : ∫ ω, L₂ ω ∂P = 0)
    (hvar₁ : Var[L₁; P] = c / V₁) (hvar₂ : Var[L₂; P] = c / V₂)
    (hcov : cov[L₁, L₂; P] = c / V₂) :
    P {ω | |L₁ ω - L₂ ω| ≤ ε * |L₂ ω|} =
      ENNReal.ofReal (2 / π * arctan (ε / √(V₂ / V₁ - 1))) := by
  have hV₂ : 0 < V₂ := hV₁.trans hV
  have g₁ := hG.fst
  have g₂ := hG.snd
  have M₁ := g₁.memLp_two
  have M₂ := g₂.memLp_two
  have hD : HasGaussianLaw (fun ω => (L₁ ω - L₂ ω, L₂ ω)) P := by
    have := hG.map_fun (((ContinuousLinearMap.fst ℝ ℝ ℝ) - (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
    simpa using this
  have hcov0 : cov[fun ω => L₁ ω - L₂ ω, L₂; P] = 0 := by
    have := covariance_sub_left M₁ M₂ M₂
    rw [covariance_self g₂.aemeasurable, hcov, hvar₂, sub_self] at this
    exact this
  have hind := hD.indepFun_of_covariance_eq_zero hcov0
  have hvarD : Var[fun ω => L₁ ω - L₂ ω; P] = c / V₁ - c / V₂ := by
    have := variance_sub M₁ M₂
    rw [hvar₁, hvar₂, hcov] at this
    have h2 : Var[fun ω => L₁ ω - L₂ ω; P] = Var[L₁ - L₂; P] := rfl
    rw [h2, this]
    ring
  have hmD : ∫ ω, (L₁ ω - L₂ ω) ∂P = 0 := by
    rw [integral_sub g₁.integrable g₂.integrable, m₁, m₂, sub_zero]
  have hposD : 0 < c / V₁ - c / V₂ := sub_pos.2 (div_lt_div_of_pos_left hc hV₁ hV)
  have hpos₂ : 0 < c / V₂ := by positivity
  have lD : HasLaw (fun ω => L₁ ω - L₂ ω) (gaussianReal 0 (c / V₁ - c / V₂).toNNReal) P :=
    ⟨hD.fst.aemeasurable, by rw [hD.fst.map_eq_gaussianReal, hmD, hvarD]⟩
  have l₂ : HasLaw L₂ (gaussianReal 0 (c / V₂).toNNReal) P :=
    ⟨g₂.aemeasurable, by rw [g₂.map_eq_gaussianReal, m₂, hvar₂]⟩
  rw [ratio_of_indep (Real.toNNReal_pos.2 hposD).ne' (Real.toNNReal_pos.2 hpos₂).ne' lD l₂ hind hε,
    Real.coe_toNNReal _ hposD.le, Real.coe_toNNReal _ hpos₂.le]
  have e : c / V₂ / (c / V₁ - c / V₂) = (V₂ / V₁ - 1)⁻¹ := by
    have : V₂ - V₁ ≠ 0 := (sub_pos.2 hV).ne'
    field_simp
  rw [e, sqrt_inv, div_eq_mul_inv ε]

assert_pure_kernel integral_abs_mul_exp_neg_mul_sq
assert_pure_kernel integrable_abs_mul_exp_neg_mul_sq
assert_pure_kernel lintegral_gaussianPDF_ratio
assert_pure_kernel gaussianReal_abs_le_mul
assert_pure_kernel standard_ratio
assert_pure_kernel ratio_of_indep
assert_pure_kernel noise_persistence

end PhysProof.Pregeometry.CountingNoisePersistence
