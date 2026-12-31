import PhysProof.Physics.QFT.FreeField.SegalFieldAlgebraCovariance
import PhysProof.Physics.QFT.FreeField.FreeScalarVacuumCyclicity
import PhysProof.Physics.QFT.FreeField.FockAntiunitaryCovariance
import PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
import PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
import PhysProof.Analysis.ModularTheory.BorelSpectralBridge
import PhysProof.Analysis.ComplexAnalysis.RealAxisGluing
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Chiral U(1) Current Half-Line — Dilation modular flow, Möbius symmetry, and exact Araki relative entropy for coherent waves; restricted to 1D chiral massless free current coherent states, not interacting CFT. -/

namespace PhysProof.Physics.QFT.ChiralCurrentHalfLine

open Filter MeasureTheory Set Topology FourierTransform
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.VacuumAlgebraCyclicity
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.RealAxisGluing
open scoped BigOperators Matrix ComplexConjugate NNReal ENNReal

noncomputable section

section OneParticleAndFockSpace

abbrev ChiralTestFn := SchwartzMap ℝ ℝ

def chiralMomentumMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ => ENNReal.ofReal (2 * Real.pi * ξ))

abbrev ChiralOneParticleSpace := Lp ℂ 2 chiralMomentumMeasure

abbrev ChiralFockSpace := BoseFockSpace ChiralOneParticleSpace

def chiralVacuum : ChiralFockSpace :=
  vacuum ChiralOneParticleSpace

def toComplexSchwartz1D (f : ChiralTestFn) : SchwartzMap ℝ ℂ where
  toFun := Complex.ofRealCLM ∘ f
  smooth' := Complex.ofRealCLM.contDiff.comp f.smooth'
  decay' := by
    intro k n
    rcases f.decay' k n with ⟨C, hC⟩
    refine ⟨‖Complex.ofRealCLM‖ * C, fun x => ?_⟩
    have hle : (↑n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ ⇑f) x‖
        ≤ ‖x‖ ^ k * (‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ n f x‖) := by
          gcongr
          exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left f.smooth'.contDiffAt hle
      _ = ‖Complex.ofRealCLM‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by ring
      _ ≤ ‖Complex.ofRealCLM‖ * C := by gcongr; exact hC x

private theorem toComplexSchwartz1D_apply (f : ChiralTestFn) (x : ℝ) :
    toComplexSchwartz1D f x = (f x : ℂ) := rfl

private def conjSchwartz1D (φ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ where
  toFun := Complex.conjCLE.toContinuousLinearMap ∘ φ
  smooth' := Complex.conjCLE.toContinuousLinearMap.contDiff.comp φ.smooth'
  decay' := by
    intro k n
    rcases φ.decay' k n with ⟨C, hC⟩
    refine ⟨‖Complex.conjCLE.toContinuousLinearMap‖ * C, fun x => ?_⟩
    have hle : (↑n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Complex.conjCLE.toContinuousLinearMap ∘ ⇑φ) x‖
        ≤ ‖x‖ ^ k * (‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n φ x‖) := by
          gcongr
          exact Complex.conjCLE.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
            φ.smooth'.contDiffAt hle
      _ = ‖Complex.conjCLE.toContinuousLinearMap‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ x‖) := by ring
      _ ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ * C := by gcongr; exact hC x

private theorem conjSchwartz1D_apply (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    conjSchwartz1D φ x = starRingEnd ℂ (φ x) := rfl

def chiralMomentumFn (f : ChiralTestFn) (ξ : ℝ) : ℂ :=
  fourierInv (toComplexSchwartz1D f) ξ

private theorem measurable_chiralWeight :
    Measurable (fun ξ : ℝ => ENNReal.ofReal (2 * Real.pi * ξ)) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)

private theorem ae_Ioi_of_ae_chiralMomentum {P : ℝ → Prop}
    (h : ∀ᵐ ξ ∂chiralMomentumMeasure, P ξ) :
    ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))), P ξ := by
  unfold chiralMomentumMeasure at h
  rw [ae_withDensity_iff measurable_chiralWeight] at h
  rw [ae_restrict_iff' measurableSet_Ioi] at h ⊢
  filter_upwards [h] with ξ hξ hpos
  exact hξ hpos (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hpos)).ne'

private theorem ae_chiralMomentum_of_ae_Ioi {P : ℝ → Prop}
    (h : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))), P ξ) :
    ∀ᵐ ξ ∂chiralMomentumMeasure, P ξ := by
  unfold chiralMomentumMeasure
  rw [ae_withDensity_iff measurable_chiralWeight]
  filter_upwards [h] with ξ hξ _
  exact hξ

private theorem aestronglyMeasurable_Ioi_of_chiralMomentum {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u chiralMomentumMeasure) :
    AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨g, hg_sm, hge⟩ := hu
  exact ⟨g, hg_sm, ae_Ioi_of_ae_chiralMomentum hge⟩

private theorem memLp_chiral_of_integrableOn {u : ℝ → ℂ}
    (hu_meas : AEStronglyMeasurable u chiralMomentumMeasure)
    (hu_int : IntegrableOn (fun ξ : ℝ => (2 * Real.pi * ξ) * ‖u ξ‖ ^ 2) (Ioi (0 : ℝ)) volume) :
    MemLp u 2 chiralMomentumMeasure := by
  rw [memLp_two_iff_integrable_sq_norm hu_meas]
  unfold chiralMomentumMeasure
  rw [integrable_withDensity_iff_integrable_smul' measurable_chiralWeight
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hu_int.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hξpos : 0 < ξ := hξ
  have hnn : 0 ≤ 2 * Real.pi * ξ := by positivity
  simp only [ENNReal.toReal_ofReal hnn, smul_eq_mul]

private theorem chiralMomentumFn_memLp (f : ChiralTestFn) :
    MemLp (chiralMomentumFn f) 2 chiralMomentumMeasure := by
  let φ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D f)
  have hcont : Continuous (chiralMomentumFn f) := φ.continuous
  refine memLp_chiral_of_integrableOn hcont.aestronglyMeasurable ?_
  obtain ⟨C₀, hC₀⟩ := φ.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := φ.decay' 2 0
  let M : ℝ := max C₀ 0 + max C₂ 0
  have hMnn : 0 ≤ M := by positivity
  have hbound : ∀ ξ : ℝ, 0 < ξ → ‖φ ξ‖ ≤ M / (1 + ξ ^ 2) := by
    intro ξ hξ
    have h0 : ‖φ ξ‖ ≤ max C₀ 0 := by
      have h := hC₀ ξ
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have h2 : ξ ^ 2 * ‖φ ξ‖ ≤ max C₂ 0 := by
      have h := hC₂ ξ
      rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hden : 0 < 1 + ξ ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    nlinarith
  have hdom_cont : Continuous (fun ξ : ℝ => 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2) :=
    (continuous_const.mul continuous_id).mul
      ((continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun ξ => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ξ)).ne')).pow 2)
  have hint_dom : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2)
      (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2)
        (Ioc (0 : ℝ) 1) volume :=
      hdom_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2)
        (Ioi (1 : ℝ)) volume := by
      have hbase : IntegrableOn (fun ξ : ℝ => (2 * Real.pi * M ^ 2) * ξ ^ (-3 : ℝ))
          (Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
      refine hbase.mono' hdom_cont.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun ξ hξ => ?_
      have hξpos : 0 < ξ := lt_trans zero_lt_one hξ
      have hnn : 0 ≤ 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2 := by positivity
      rw [Real.norm_of_nonneg hnn]
      have h1le : ξ ^ 2 ≤ 1 + ξ ^ 2 := by linarith
      have hdiv : M / (1 + ξ ^ 2) ≤ M / ξ ^ 2 :=
        div_le_div_of_nonneg_left hMnn (by positivity) h1le
      have hsq : (M / (1 + ξ ^ 2)) ^ 2 ≤ (M / ξ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv 2
      have hpow : ξ * (M / ξ ^ 2) ^ 2 = M ^ 2 * ξ ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hξpos.le]
        norm_cast
        field_simp [hξpos.ne']
      calc 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2
          ≤ 2 * Real.pi * ξ * (M / ξ ^ 2) ^ 2 := by gcongr
        _ = 2 * Real.pi * (ξ * (M / ξ ^ 2) ^ 2) := by ring
        _ = (2 * Real.pi * M ^ 2) * ξ ^ (-3 : ℝ) := by rw [hpow]; ring
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  refine hint_dom.mono' ((continuous_const.mul continuous_id).mul (hcont.norm.pow 2)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun ξ hξ => ?_
  have hξpos : 0 < ξ := hξ
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : ‖φ ξ‖ ^ 2 ≤ (M / (1 + ξ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound ξ hξpos) 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

def chiralOneParticleMap (f : ChiralTestFn) : ChiralOneParticleSpace :=
  (chiralMomentumFn_memLp f).toLp (chiralMomentumFn f)

def chiralEnergyDensity (f : ChiralTestFn) (x : ℝ) : ℝ :=
  (1 / 2) * (deriv (f : ℝ → ℝ) x) ^ 2

def chiralHalfLineModularEnergy (a : ℝ) (f : ChiralTestFn) : ℝ :=
  2 * Real.pi * ∫ x in Ioi a, (x - a) * chiralEnergyDensity f x

def chiralLeftHalfLineModularEnergy (a : ℝ) (f : ChiralTestFn) : ℝ :=
  2 * Real.pi * ∫ x in Iio a, (a - x) * chiralEnergyDensity f x

end OneParticleAndFockSpace

section ReproducingKernelsAndMobius

abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ

def dilationSL2R (s : ℝ) : SL2R :=
  ⟨!![Real.exp (s / 2), 0; 0, Real.exp (-s / 2)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, sub_zero]
    rw [← Real.exp_add, show s / 2 + -s / 2 = 0 by ring, Real.exp_zero]⟩

def translationSL2R (b : ℝ) : SL2R :=
  ⟨!![1, b; 0, 1], by
    rw [Matrix.det_fin_two]
    simp⟩

def mobiusReal (M : SL2R) (x : ℝ) : ℝ :=
  (M.val 0 0 * x + M.val 0 1) / (M.val 1 0 * x + M.val 1 1)

abbrev UpperHalfPoint := {w : ℂ // 0 < w.im}

private def chiralKernelFn (w : UpperHalfPoint) (ξ : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * starRingEnd ℂ w.val)

private theorem chiralKernelFn_norm (w : UpperHalfPoint) (ξ : ℝ) :
    ‖chiralKernelFn w ξ‖ = Real.exp (-2 * Real.pi * w.val.im * ξ) := by
  unfold chiralKernelFn
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem integral_Ioi_mul_exp_neg (α : ℂ) (hα : 0 < α.re) :
    IntegrableOn (fun ξ : ℝ => (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ))) (Ioi (0 : ℝ)) volume ∧
    α ^ 2 * ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ)) = 1 := by
  have hαne : α ≠ 0 := fun h => by rw [h, Complex.zero_re] at hα; exact lt_irrefl 0 hα
  let F : ℝ → ℂ := fun ξ => -((α * (ξ : ℂ) + 1) / α ^ 2) * Complex.exp (-α * (ξ : ℂ))
  have hderiv : ∀ ξ ∈ Ici (0 : ℝ),
      HasDerivAt F ((ξ : ℂ) * Complex.exp (-α * (ξ : ℂ))) ξ := by
    intro ξ _
    have hofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) ξ :=
      Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => -((α * (t : ℂ) + 1) / α ^ 2)) (-(α / α ^ 2)) ξ := by
      have ha : HasDerivAt (fun t : ℝ => α * (t : ℂ) + 1) α ξ := by
        simpa only [mul_one] using (hofReal.const_mul α).add_const (1 : ℂ)
      exact (ha.div_const (α ^ 2)).neg
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-α * (t : ℂ)))
        (Complex.exp (-α * (ξ : ℂ)) * (-α)) ξ := by
      have hb : HasDerivAt (fun t : ℝ => -α * (t : ℂ)) (-α) ξ := by
        simpa only [mul_one] using hofReal.const_mul (-α)
      exact hb.cexp
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hαne]
    ring
  have hnorm_tendsto : Tendsto (fun ξ : ℝ => ‖F ξ‖) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun ξ : ℝ => (‖α‖ * ξ + 1) / ‖α‖ ^ 2 * Real.exp (-(α.re * ξ)))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun ξ : ℝ => (‖α‖ / ‖α‖ ^ 2) * (ξ * Real.exp (-(α.re * ξ))) +
          (1 / ‖α‖ ^ 2) * Real.exp (-(α.re * ξ))) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun ξ : ℝ => ξ * Real.exp (-(α.re * ξ))) atTop (𝓝 0) := by
          have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hmul : Tendsto (fun ξ : ℝ => α.re * ξ) atTop atTop :=
            Filter.Tendsto.const_mul_atTop hα tendsto_id
          have hc := (h.comp hmul).const_mul (α.re⁻¹)
          rw [mul_zero] at hc
          refine hc.congr fun ξ => ?_
          simp only [Function.comp_def, pow_one]
          field_simp [hα.ne']
        have ht2 : Tendsto (fun ξ : ℝ => Real.exp (-(α.re * ξ))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (Filter.Tendsto.const_mul_atTop hα tendsto_id)
        simpa only [mul_zero, add_zero] using (ht1.const_mul _).add (ht2.const_mul _)
      refine hlin.congr fun ξ => ?_
      ring
    refine squeeze_zero_norm' ?_ hpoly
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [F]
    rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_exp]
    have hre : (-α * (ξ : ℂ)).re = -(α.re * ξ) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      ring
    rw [hre]
    gcongr
    calc ‖α * (ξ : ℂ) + 1‖ ≤ ‖α * (ξ : ℂ)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖α‖ * ξ + 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ, norm_one]
  have hF_tendsto : Tendsto F atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto
  have hF0 : F 0 = -(1 / α ^ 2) := by
    simp only [F, Complex.ofReal_zero, mul_zero, zero_add, Complex.exp_zero, mul_one]
  have hint : IntegrableOn (fun ξ : ℝ => (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ))) (Ioi (0 : ℝ)) volume := by
    have hreal : IntegrableOn (fun ξ : ℝ => (2 / α.re) * Real.exp (-(α.re / 2) * ξ))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -(α.re / 2)) (by linarith) 0).const_mul (2 / α.re)
    refine hreal.mono' ?_ ?_
    · exact (Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun ξ hξ => ?_
      have hξpos : 0 < ξ := hξ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hξpos.le, Complex.norm_exp]
      have hre : (-α * (ξ : ℂ)).re = -(α.re * ξ) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        ring
      rw [hre]
      have hsplit : Real.exp (-(α.re * ξ)) =
          Real.exp (-(α.re / 2 * ξ)) * Real.exp (-(α.re / 2) * ξ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hexp := Real.add_one_le_exp (α.re / 2 * ξ)
      have hp : 0 < Real.exp (α.re / 2 * ξ) := Real.exp_pos _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hp hα]
      nlinarith
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hF_tendsto
  rw [hF0, zero_sub, neg_neg] at hval
  refine ⟨hint, ?_⟩
  rw [hval]
  field_simp [hαne]

private theorem chiralKernelFn_memLp (w : UpperHalfPoint) :
    MemLp (chiralKernelFn w) 2 chiralMomentumMeasure := by
  have hcont : Continuous (chiralKernelFn w) := by
    unfold chiralKernelFn; fun_prop
  refine memLp_chiral_of_integrableOn hcont.aestronglyMeasurable ?_
  have hα : (0 : ℝ) < ((4 * Real.pi * w.val.im : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact mul_pos (mul_pos (by norm_num) Real.pi_pos) w.property
  have hintC := (integral_Ioi_mul_exp_neg ((4 * Real.pi * w.val.im : ℝ) : ℂ) hα).1
  have hre : IntegrableOn (fun ξ : ℝ =>
      2 * Real.pi * Complex.reCLM ((ξ : ℂ) * Complex.exp (-((4 * Real.pi * w.val.im : ℝ) : ℂ) * (ξ : ℂ))))
      (Ioi (0 : ℝ)) volume :=
    (Complex.reCLM.integrable_comp hintC).const_mul (2 * Real.pi)
  refine hre.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
  rw [chiralKernelFn_norm, sq, ← Real.exp_add]
  simp only [Complex.reCLM_apply]
  rw [show -((4 * Real.pi * w.val.im : ℝ) : ℂ) * (ξ : ℂ) =
      ((-4 * Real.pi * w.val.im * ξ : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hexp : -2 * Real.pi * w.val.im * ξ + -2 * Real.pi * w.val.im * ξ =
      -4 * Real.pi * w.val.im * ξ := by ring
  rw [hexp]
  ring

def chiralKernelVec (w : UpperHalfPoint) : ChiralOneParticleSpace :=
  (chiralKernelFn_memLp w).toLp (chiralKernelFn w)

private theorem chiralOneParticle_inner_eq (u v : ChiralOneParticleSpace) :
    inner ℂ u v = ∫ ξ in Ioi (0 : ℝ),
      ((2 * Real.pi * ξ : ℝ) : ℂ) * (starRingEnd ℂ (u ξ) * v ξ) := by
  rw [L2.inner_def]
  unfold chiralMomentumMeasure
  rw [integral_withDensity_eq_integral_toReal_smul measurable_chiralWeight
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  have hξpos : 0 < ξ := hξ
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

private theorem inner_chiralKernelVec (w₁ w₂ : UpperHalfPoint) :
    2 * (Real.pi : ℂ) * (w₁.val - starRingEnd ℂ w₂.val) ^ 2 *
      inner ℂ (chiralKernelVec w₁) (chiralKernelVec w₂) = -1 := by
  rw [chiralOneParticle_inner_eq]
  have hcoe1 : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
      (chiralKernelVec w₁ : ℝ → ℂ) ξ = chiralKernelFn w₁ ξ :=
    ae_Ioi_of_ae_chiralMomentum (chiralKernelFn_memLp w₁).coeFn_toLp
  have hcoe2 : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
      (chiralKernelVec w₂ : ℝ → ℂ) ξ = chiralKernelFn w₂ ξ :=
    ae_Ioi_of_ae_chiralMomentum (chiralKernelFn_memLp w₂).coeFn_toLp
  let α : ℂ := ((-2 * Real.pi : ℝ) : ℂ) * Complex.I * (w₁.val - starRingEnd ℂ w₂.val)
  have hα : 0 < α.re := by
    have hre : α.re = 2 * Real.pi * (w₁.val.im + w₂.val.im) := by
      dsimp only [α]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    exact mul_pos (mul_pos two_pos Real.pi_pos) (add_pos w₁.property w₂.property)
  have hcongr : ∫ ξ in Ioi (0 : ℝ),
      ((2 * Real.pi * ξ : ℝ) : ℂ) * (starRingEnd ℂ ((chiralKernelVec w₁ : ℝ → ℂ) ξ) *
        (chiralKernelVec w₂ : ℝ → ℂ) ξ) =
      (2 * (Real.pi : ℂ)) * ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hcoe1, hcoe2] with ξ h1 h2
    rw [h1, h2]
    unfold chiralKernelFn
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hexp : starRingEnd ℂ (((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * starRingEnd ℂ w₁.val) +
        ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * starRingEnd ℂ w₂.val = -α * (ξ : ℂ) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply, α]
      push_cast
      ring
    rw [hexp]
    push_cast
    ring
  rw [hcongr]
  have hint := (integral_Ioi_mul_exp_neg α hα).2
  have hαeq : α ^ 2 = -(4 * (Real.pi : ℂ) ^ 2 * (w₁.val - starRingEnd ℂ w₂.val) ^ 2) := by
    dsimp only [α]
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (w₁.val - starRingEnd ℂ w₂.val) ^ 2) * Complex.I_sq
  rw [hαeq] at hint
  linear_combination -hint

private theorem ae_eq_zero_of_fourierInv_eq_zero {h : ℝ → ℂ}
    (h1 : Integrable h volume) (h2 : MemLp h 2 volume)
    (h0 : ∀ x : ℝ, ∫ ξ : ℝ,
      Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ = 0) :
    h =ᵐ[volume] 0 := by
  let H : Lp ℂ 2 volume := h2.toLp h
  have horth : ∀ φ : SchwartzMap ℝ ℂ, inner ℂ (φ.toLp 2 volume) H = 0 := by
    intro φ
    let φc : SchwartzMap ℝ ℂ := conjSchwartz1D φ
    let ψ : SchwartzMap ℝ ℂ := fourier φc
    have hinv : ∀ ξ : ℝ, ∫ x : ℝ,
        Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * ψ x =
        starRingEnd ℂ (φ ξ) := by
      intro ξ
      have hff := congrArg (fun q : SchwartzMap ℝ ℂ => q ξ)
        (FourierTransform.fourierInv_fourier_eq (E := SchwartzMap ℝ ℂ) (F := SchwartzMap ℝ ℂ) φc)
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hff
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
        (hff.trans (conjSchwartz1D_apply φ ξ))
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 2
      ring
    have hfub : Integrable (Function.uncurry fun (x ξ : ℝ) =>
        ψ x * (Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun (x ξ : ℝ) =>
          ψ x * (Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ))
          (volume.prod volume) := by
        have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ψ p.1) (volume.prod volume) :=
          (ψ.continuous.comp continuous_fst).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            Complex.exp (((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I))
            (volume.prod volume) := by
          have hc : Continuous (fun p : ℝ × ℝ =>
              Complex.exp (((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
          exact hc.aestronglyMeasurable
        have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ => h p.2) (volume.prod volume) :=
          h1.aestronglyMeasurable.comp_snd
        exact hm1.mul (hm2.mul hm3)
      have hdom : Integrable (fun p : ℝ × ℝ => ‖ψ p.1‖ * ‖h p.2‖) (volume.prod volume) :=
        (ψ.integrable.norm).mul_prod h1.norm
      refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
    rw [L2.inner_def]
    have hcoe : ∫ ξ : ℝ, inner ℂ ((φ.toLp 2 volume : ℝ → ℂ) ξ) ((H : ℝ → ℂ) ξ) =
        ∫ ξ : ℝ, starRingEnd ℂ (φ ξ) * h ξ := by
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume, h2.coeFn_toLp] with
        ξ hφ hH
      rw [hφ, hH, RCLike.inner_apply, mul_comm]
    rw [hcoe]
    calc ∫ ξ : ℝ, starRingEnd ℂ (φ ξ) * h ξ
        = ∫ ξ : ℝ, (∫ x : ℝ, Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * ψ x) * h ξ := by
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          dsimp only
          rw [hinv ξ]
      _ = ∫ ξ : ℝ, ∫ x : ℝ, ψ x * (Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ) := by
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          dsimp only
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x => by ring)
      _ = ∫ x : ℝ, ∫ ξ : ℝ, ψ x * (Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ) :=
          (integral_integral_swap hfub).symm
      _ = ∫ x : ℝ, ψ x * (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ) := by
          refine integral_congr_ae (ae_of_all _ fun x => integral_const_mul _ _)
      _ = 0 := by simp_rw [h0]; simp
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hzero_all : ∀ v : Lp ℂ 2 volume, inner ℂ v H = 0 := fun v => by
    have heq := hd.equalizer (continuous_id.inner continuous_const) continuous_const
      (funext fun φ => horth φ)
    exact congrFun heq v
  have hH0 : H = 0 := inner_self_eq_zero.mp (hzero_all H)
  filter_upwards [h2.coeFn_toLp, Lp.coeFn_zero ℂ 2 volume] with ξ hH hz
  change h ξ = 0
  rw [← hH]
  change (H : ℝ → ℂ) ξ = 0
  rw [hH0, hz]
  rfl

private theorem dense_span_chiralKernelVec :
    Dense ((Submodule.span ℂ (Set.range chiralKernelVec) : Submodule ℂ ChiralOneParticleSpace) :
      Set ChiralOneParticleSpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  let h : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun ξ =>
    ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * ξ : ℝ) : ℂ)) * g ξ)
  have hg_meas : AEStronglyMeasurable (g : ℝ → ℂ) (volume.restrict (Ioi (0 : ℝ))) :=
    aestronglyMeasurable_Ioi_of_chiralMomentum (Lp.aestronglyMeasurable g)
  let wI : UpperHalfPoint := ⟨Complex.I, by simp⟩
  have h1 : Integrable h volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hprod : Integrable (fun ξ => inner ℂ ((chiralKernelVec wI : ℝ → ℂ) ξ) ((g : ℝ → ℂ) ξ))
        ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ => ENNReal.ofReal (2 * Real.pi * ξ))) :=
      L2.integrable_inner (chiralKernelVec wI) g
    rw [integrable_withDensity_iff_integrable_smul' measurable_chiralWeight
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hprod
    refine hprod.congr ?_
    have hcoe : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
        (chiralKernelVec wI : ℝ → ℂ) ξ = chiralKernelFn wI ξ :=
      ae_Ioi_of_ae_chiralMomentum (chiralKernelFn_memLp wI).coeFn_toLp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hcoe] with ξ hξ hcw
    change (ENNReal.ofReal (2 * Real.pi * ξ)).toReal •
        inner ℂ ((chiralKernelVec wI : ℝ → ℂ) ξ) ((g : ℝ → ℂ) ξ) = _
    rw [hcw, ENNReal.toReal_ofReal (by have : 0 < ξ := hξ; positivity), Complex.real_smul,
      RCLike.inner_apply]
    unfold chiralKernelFn
    rw [← Complex.exp_conj]
    simp only [wI, map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg, neg_neg]
    have hexp : ((-2 * Real.pi * ξ : ℝ) : ℂ) * -Complex.I * Complex.I =
        ((-2 * Real.pi * ξ : ℝ) : ℂ) := by
      linear_combination -((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I_sq
    rw [hexp]
    ring
  have h2 : MemLp h 2 volume := by
    have hbound : ∀ ξ : ℝ, 0 < ξ → (2 * Real.pi * ξ) * Real.exp (-(4 * Real.pi * ξ)) ≤ 1 := by
      intro ξ hξ
      have hexp := Real.add_one_le_exp (4 * Real.pi * ξ)
      have hpos : 0 < Real.exp (4 * Real.pi * ξ) := Real.exp_pos _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
      linarith [mul_pos Real.pi_pos hξ]
    have hg_sq : IntegrableOn (fun ξ : ℝ => (2 * Real.pi * ξ) * ‖(g : ℝ → ℂ) ξ‖ ^ 2)
        (Ioi (0 : ℝ)) volume := by
      have hg0 : Integrable (fun ξ => inner ℂ ((g : ℝ → ℂ) ξ) ((g : ℝ → ℂ) ξ))
          ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ => ENNReal.ofReal (2 * Real.pi * ξ))) :=
        L2.integrable_inner g g
      rw [integrable_withDensity_iff_integrable_smul' measurable_chiralWeight
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg0
      have hre := Complex.reCLM.integrable_comp hg0
      refine hre.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξpos : 0 < ξ := hξ
      change Complex.reCLM ((ENNReal.ofReal (2 * Real.pi * ξ)).toReal •
        inner ℂ ((g : ℝ → ℂ) ξ) ((g : ℝ → ℂ) ξ)) = _
      rw [ENNReal.toReal_ofReal (by positivity), Complex.reCLM_apply, Complex.real_smul,
        Complex.re_ofReal_mul, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hnorm_int : Integrable (fun ξ : ℝ => ‖h ξ‖ ^ 2) volume := by
      have hfun : (fun ξ : ℝ => ‖h ξ‖ ^ 2) =
          (Ioi (0 : ℝ)).indicator (fun ξ =>
            (2 * Real.pi * ξ) * Real.exp (-(4 * Real.pi * ξ)) *
              ((2 * Real.pi * ξ) * ‖(g : ℝ → ℂ) ξ‖ ^ 2)) := by
        funext ξ
        by_cases hξ : ξ ∈ Ioi (0 : ℝ)
        · simp only [h, indicator_of_mem hξ, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by have : 0 < ξ := hξ; positivity : 0 ≤ 2 * Real.pi * ξ),
            Complex.norm_exp, Complex.ofReal_re]
          rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add]
          have harg : -2 * Real.pi * ξ + -2 * Real.pi * ξ = -(4 * Real.pi * ξ) := by ring
          rw [harg]
          ring
        · simp [h, indicator_of_notMem hξ]
      rw [hfun, integrable_indicator_iff measurableSet_Ioi]
      refine hg_sq.mono' ?_ ?_
      · exact ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable.mul
          ((continuous_const.mul continuous_id).aestronglyMeasurable.mul (hg_meas.norm.pow 2))
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun ξ hξ => ?_
        have hξpos : 0 < ξ := hξ
        have hnn : 0 ≤ (2 * Real.pi * ξ) * Real.exp (-(4 * Real.pi * ξ)) *
            ((2 * Real.pi * ξ) * ‖(g : ℝ → ℂ) ξ‖ ^ 2) := by positivity
        rw [Real.norm_of_nonneg hnn]
        calc (2 * Real.pi * ξ) * Real.exp (-(4 * Real.pi * ξ)) *
              ((2 * Real.pi * ξ) * ‖(g : ℝ → ℂ) ξ‖ ^ 2)
            ≤ 1 * ((2 * Real.pi * ξ) * ‖(g : ℝ → ℂ) ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (hbound ξ hξpos) (by positivity)
          _ = (2 * Real.pi * ξ) * ‖(g : ℝ → ℂ) ξ‖ ^ 2 := one_mul _
    exact (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mpr hnorm_int
  have h0 : ∀ x : ℝ, ∫ ξ : ℝ,
      Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ = 0 := by
    intro x
    let wx : UpperHalfPoint := ⟨(x : ℂ) + Complex.I, by simp⟩
    have hgx : inner ℂ (chiralKernelVec wx) g = 0 :=
      hg (chiralKernelVec wx) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨wx, rfl⟩))
    rw [chiralOneParticle_inner_eq] at hgx
    have hcoe : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
        (chiralKernelVec wx : ℝ → ℂ) ξ = chiralKernelFn wx ξ :=
      ae_Ioi_of_ae_chiralMomentum (chiralKernelFn_memLp wx).coeFn_toLp
    have hrew : (fun ξ : ℝ =>
        Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ) =
        (Ioi (0 : ℝ)).indicator (fun ξ =>
          Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * ξ : ℝ) : ℂ)) * g ξ)) := by
      funext ξ; by_cases hξ : ξ ∈ Ioi (0 : ℝ) <;> simp [h, hξ]
    rw [hrew, integral_indicator measurableSet_Ioi, ← hgx]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with ξ hcw
    rw [hcw]
    unfold chiralKernelFn
    rw [← Complex.exp_conj]
    have hexp : starRingEnd ℂ (((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * starRingEnd ℂ wx.val) =
        ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I + ((-2 * Real.pi * ξ : ℝ) : ℂ) := by
      simp only [wx, map_mul, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * (ξ : ℂ)) * Complex.I_sq
    rw [hexp, Complex.exp_add]
    ring
  have hae := ae_eq_zero_of_fourierInv_eq_zero h1 h2 h0
  apply Lp.ext
  have hae_res : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))), (g : ℝ → ℂ) ξ = 0 := by
    have hae' : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))), h ξ = 0 := ae_restrict_of_ae hae
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae'] with ξ hξ hh
    simp only [h, indicator_of_mem hξ] at hh
    have h1ne : ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hξ).ne'
    have h2ne : Complex.exp (((-2 * Real.pi * ξ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h1ne h2ne)
  have hae_meas : ∀ᵐ ξ ∂chiralMomentumMeasure, (g : ℝ → ℂ) ξ = 0 :=
    ae_chiralMomentum_of_ae_Ioi hae_res
  filter_upwards [hae_meas, Lp.coeFn_zero ℂ 2 chiralMomentumMeasure] with ξ hξ hz
  rw [hξ, hz]
  rfl

private def mobiusKernelDenom (M : SL2R) (w : UpperHalfPoint) : ℂ :=
  -(M.val 1 0 : ℂ) * w.val + (M.val 1 1 : ℂ)

private theorem mobiusKernelDenom_ne_zero (M : SL2R) (w : UpperHalfPoint) :
    mobiusKernelDenom M w ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [mobiusKernelDenom, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.zero_im, zero_mul, sub_zero, add_zero] at hre him
  have hc0 : M.val 1 0 = 0 := by
    have : -(M.val 1 0) * w.val.im = 0 := by linarith
    exact neg_eq_zero.mp ((mul_eq_zero.mp this).resolve_right w.property.ne')
  have hd0 : M.val 1 1 = 0 := by rw [hc0] at hre; linarith
  have hdet := M.property
  rw [Matrix.det_fin_two, hc0, hd0] at hdet
  norm_num at hdet

private def mobiusKernelPoint (M : SL2R) (w : UpperHalfPoint) : UpperHalfPoint :=
  ⟨((M.val 0 0 : ℂ) * w.val - (M.val 0 1 : ℂ)) / mobiusKernelDenom M w, by
    have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
      have h := M.property
      rwa [Matrix.det_fin_two] at h
    have hne : mobiusKernelDenom M w ≠ 0 := mobiusKernelDenom_ne_zero M w
    rw [Complex.div_im]
    have hnum : ((M.val 0 0 : ℂ) * w.val - (M.val 0 1 : ℂ)).im * (mobiusKernelDenom M w).re -
        ((M.val 0 0 : ℂ) * w.val - (M.val 0 1 : ℂ)).re * (mobiusKernelDenom M w).im = w.val.im := by
      simp only [mobiusKernelDenom, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination w.val.im * hdet
    rw [show ((M.val 0 0 : ℂ) * w.val - (M.val 0 1 : ℂ)).im * (mobiusKernelDenom M w).re /
        Complex.normSq (mobiusKernelDenom M w) -
        ((M.val 0 0 : ℂ) * w.val - (M.val 0 1 : ℂ)).re * (mobiusKernelDenom M w).im /
        Complex.normSq (mobiusKernelDenom M w) =
        (((M.val 0 0 : ℂ) * w.val - (M.val 0 1 : ℂ)).im * (mobiusKernelDenom M w).re -
          ((M.val 0 0 : ℂ) * w.val - (M.val 0 1 : ℂ)).re * (mobiusKernelDenom M w).im) /
        Complex.normSq (mobiusKernelDenom M w) by ring, hnum]
    exact div_pos w.property (Complex.normSq_pos.mpr hne)⟩

private def mobiusKernelWeight (M : SL2R) (w : UpperHalfPoint) : ℂ :=
  1 / (starRingEnd ℂ (mobiusKernelDenom M w)) ^ 2

private theorem inner_mobiusKernel_eq (M : SL2R) (w₁ w₂ : UpperHalfPoint) :
    inner ℂ (mobiusKernelWeight M w₁ • chiralKernelVec (mobiusKernelPoint M w₁))
      (mobiusKernelWeight M w₂ • chiralKernelVec (mobiusKernelPoint M w₂)) =
      inner ℂ (chiralKernelVec w₁) (chiralKernelVec w₂) := by
  rw [inner_smul_left, inner_smul_right]
  have hd1 : mobiusKernelDenom M w₁ ≠ 0 := mobiusKernelDenom_ne_zero M w₁
  have hd2 : starRingEnd ℂ (mobiusKernelDenom M w₂) ≠ 0 :=
    (map_ne_zero _).mpr (mobiusKernelDenom_ne_zero M w₂)
  have hdetC : (M.val 0 0 : ℂ) * (M.val 1 1 : ℂ) - (M.val 0 1 : ℂ) * (M.val 1 0 : ℂ) = 1 := by
    have h := M.property
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hdiff : (mobiusKernelPoint M w₁).val - starRingEnd ℂ (mobiusKernelPoint M w₂).val =
      (w₁.val - starRingEnd ℂ w₂.val) /
        (mobiusKernelDenom M w₁ * starRingEnd ℂ (mobiusKernelDenom M w₂)) := by
    simp only [mobiusKernelPoint, map_div₀, map_sub, map_mul, Complex.conj_ofReal]
    field_simp [hd1, hd2]
    dsimp only [mobiusKernelDenom]
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal]
    linear_combination (w₁.val - starRingEnd ℂ w₂.val) * hdetC
  have hw1 : starRingEnd ℂ (mobiusKernelWeight M w₁) = 1 / (mobiusKernelDenom M w₁) ^ 2 := by
    unfold mobiusKernelWeight
    simp only [map_div₀, map_one, map_pow, starRingEnd_self_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hne : w₁.val - starRingEnd ℂ w₂.val ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    linarith [w₁.property, w₂.property]
  have hden0 : 2 * (Real.pi : ℂ) * (w₁.val - starRingEnd ℂ w₂.val) ^ 2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) (pow_ne_zero 2 hne)
  have hneM : (mobiusKernelPoint M w₁).val - starRingEnd ℂ (mobiusKernelPoint M w₂).val ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero hne (mul_ne_zero hd1 hd2)
  have hdenM : 2 * (Real.pi : ℂ) *
      ((mobiusKernelPoint M w₁).val - starRingEnd ℂ (mobiusKernelPoint M w₂).val) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) (pow_ne_zero 2 hneM)
  have hk0 : inner ℂ (chiralKernelVec w₁) (chiralKernelVec w₂) =
      -1 / (2 * (Real.pi : ℂ) * (w₁.val - starRingEnd ℂ w₂.val) ^ 2) := by
    rw [eq_div_iff hden0, mul_comm]
    exact inner_chiralKernelVec w₁ w₂
  have hkM : inner ℂ (chiralKernelVec (mobiusKernelPoint M w₁))
      (chiralKernelVec (mobiusKernelPoint M w₂)) =
      -1 / (2 * (Real.pi : ℂ) *
        ((mobiusKernelPoint M w₁).val - starRingEnd ℂ (mobiusKernelPoint M w₂).val) ^ 2) := by
    rw [eq_div_iff hdenM, mul_comm]
    exact inner_chiralKernelVec (mobiusKernelPoint M w₁) (mobiusKernelPoint M w₂)
  rw [hk0, hkM, hw1, hdiff]
  unfold mobiusKernelWeight
  field_simp [hd1, hd2, hpi, hne]

private def kernelSource : (UpperHalfPoint →₀ ℂ) →ₗ[ℂ] ChiralOneParticleSpace :=
  Finsupp.linearCombination ℂ chiralKernelVec

private def kernelTarget (M : SL2R) : (UpperHalfPoint →₀ ℂ) →ₗ[ℂ] ChiralOneParticleSpace :=
  Finsupp.linearCombination ℂ (fun w => mobiusKernelWeight M w • chiralKernelVec (mobiusKernelPoint M w))

private theorem inner_kernelTarget (M : SL2R) (a b : UpperHalfPoint →₀ ℂ) :
    inner ℂ (kernelTarget M a) (kernelTarget M b) = inner ℂ (kernelSource a) (kernelSource b) := by
  classical
  have expand (f g : UpperHalfPoint → ChiralOneParticleSpace) :
      inner ℂ (∑ i ∈ a.support, a i • f i) (∑ j ∈ b.support, b j • g j) =
        ∑ j ∈ b.support, b j * ∑ i ∈ a.support, starRingEnd ℂ (a i) * inner ℂ (f i) (g j) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp only [kernelTarget, kernelSource, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (expand _ _).trans (Eq.trans ?_ (expand _ _).symm)
  refine Finset.sum_congr rfl fun j _ => congrArg (b j * ·) ?_
  refine Finset.sum_congr rfl fun i _ => congrArg (starRingEnd ℂ (a i) * ·) ?_
  exact inner_mobiusKernel_eq M i j

private theorem norm_kernelTarget (M : SL2R) (a : UpperHalfPoint →₀ ℂ) :
    ‖kernelTarget M a‖ = ‖kernelSource a‖ :=
  (norm_eq_sqrt_re_inner (𝕜 := ℂ) (kernelTarget M a)).trans
    ((congrArg (fun z : ℂ => Real.sqrt z.re) (inner_kernelTarget M a a)).trans
      (norm_eq_sqrt_re_inner (𝕜 := ℂ) (kernelSource a)).symm)

private theorem denseRange_kernelSource : DenseRange kernelSource := by
  change Dense (Set.range kernelSource)
  change Dense ((LinearMap.range kernelSource : Submodule ℂ ChiralOneParticleSpace) :
    Set ChiralOneParticleSpace)
  rw [kernelSource, Finsupp.range_linearCombination]
  exact dense_span_chiralKernelVec

private def chiralMobiusCLM (M : SL2R) : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace :=
  (kernelTarget M).extendOfNorm kernelSource

private theorem chiralMobiusCLM_kernelSource (M : SL2R) (a : UpperHalfPoint →₀ ℂ) :
    chiralMobiusCLM M (kernelSource a) = kernelTarget M a :=
  LinearMap.extendOfNorm_eq denseRange_kernelSource
    ⟨1, fun b => by simp only [one_mul, norm_kernelTarget, le_refl]⟩ a

private theorem chiralMobiusCLM_kernelVec (M : SL2R) (w : UpperHalfPoint) :
    chiralMobiusCLM M (chiralKernelVec w) =
      mobiusKernelWeight M w • chiralKernelVec (mobiusKernelPoint M w) := by
  simpa only [kernelSource, kernelTarget, Finsupp.linearCombination_single, one_smul] using
    chiralMobiusCLM_kernelSource M (Finsupp.single w 1)

private theorem chiralMobiusCLM_norm (M : SL2R) (ψ : ChiralOneParticleSpace) :
    ‖chiralMobiusCLM M ψ‖ = ‖ψ‖ := by
  refine denseRange_kernelSource.induction ?_ (isClosed_eq (chiralMobiusCLM M).continuous.norm continuous_norm) ψ
  rintro _ ⟨a, rfl⟩
  rw [chiralMobiusCLM_kernelSource, norm_kernelTarget]

private theorem chiralMobiusCLM_ext {A B : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace}
    (h : ∀ w : UpperHalfPoint, A (chiralKernelVec w) = B (chiralKernelVec w)) : A = B := by
  apply ContinuousLinearMap.ext
  intro ψ
  refine dense_span_chiralKernelVec.induction ?_ (isClosed_eq A.continuous B.continuous) ψ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; exact h w
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
  | smul c x _ ih => rw [map_smul, map_smul, ih]

private theorem chiralMobiusCLM_one :
    chiralMobiusCLM 1 = ContinuousLinearMap.id ℂ ChiralOneParticleSpace := by
  apply chiralMobiusCLM_ext
  intro w
  rw [chiralMobiusCLM_kernelVec, ContinuousLinearMap.id_apply]
  have hp : mobiusKernelPoint 1 w = w := by
    apply Subtype.ext
    simp [mobiusKernelPoint, mobiusKernelDenom]
  have hw : mobiusKernelWeight 1 w = 1 := by
    simp [mobiusKernelWeight, mobiusKernelDenom]
  rw [hp, hw, one_smul]

private theorem chiralMobiusCLM_mul (M₁ M₂ : SL2R) :
    chiralMobiusCLM (M₁ * M₂) = (chiralMobiusCLM M₁).comp (chiralMobiusCLM M₂) := by
  apply chiralMobiusCLM_ext
  intro w
  rw [ContinuousLinearMap.comp_apply, chiralMobiusCLM_kernelVec, chiralMobiusCLM_kernelVec,
    map_smul, chiralMobiusCLM_kernelVec, smul_smul]
  have hd2 : mobiusKernelDenom M₂ w ≠ 0 := mobiusKernelDenom_ne_zero M₂ w
  have hd12 : mobiusKernelDenom (M₁ * M₂) w ≠ 0 := mobiusKernelDenom_ne_zero (M₁ * M₂) w
  have hd1 : mobiusKernelDenom M₁ (mobiusKernelPoint M₂ w) ≠ 0 :=
    mobiusKernelDenom_ne_zero M₁ (mobiusKernelPoint M₂ w)
  have hden_rel : mobiusKernelDenom M₁ (mobiusKernelPoint M₂ w) * mobiusKernelDenom M₂ w =
      mobiusKernelDenom (M₁ * M₂) w := by
    have hmul10 : ((M₁ * M₂).val 1 0 : ℂ) =
        (M₁.val 1 0 : ℂ) * (M₂.val 0 0 : ℂ) + (M₁.val 1 1 : ℂ) * (M₂.val 1 0 : ℂ) := by
      change (((M₁.val * M₂.val) 1 0 : ℝ) : ℂ) = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
    have hmul11 : ((M₁ * M₂).val 1 1 : ℂ) =
        (M₁.val 1 0 : ℂ) * (M₂.val 0 1 : ℂ) + (M₁.val 1 1 : ℂ) * (M₂.val 1 1 : ℂ) := by
      change (((M₁.val * M₂.val) 1 1 : ℝ) : ℂ) = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
    calc mobiusKernelDenom M₁ (mobiusKernelPoint M₂ w) * mobiusKernelDenom M₂ w
        = (-(M₁.val 1 0 : ℂ) * (((M₂.val 0 0 : ℂ) * w.val - (M₂.val 0 1 : ℂ)) /
            mobiusKernelDenom M₂ w) + (M₁.val 1 1 : ℂ)) * mobiusKernelDenom M₂ w := rfl
      _ = -(M₁.val 1 0 : ℂ) * (((M₂.val 0 0 : ℂ) * w.val - (M₂.val 0 1 : ℂ)) /
            mobiusKernelDenom M₂ w * mobiusKernelDenom M₂ w) +
            (M₁.val 1 1 : ℂ) * mobiusKernelDenom M₂ w := by ring
      _ = -(M₁.val 1 0 : ℂ) * ((M₂.val 0 0 : ℂ) * w.val - (M₂.val 0 1 : ℂ)) +
            (M₁.val 1 1 : ℂ) * mobiusKernelDenom M₂ w := by rw [div_mul_cancel₀ _ hd2]
      _ = mobiusKernelDenom (M₁ * M₂) w := by
          unfold mobiusKernelDenom
          rw [hmul10, hmul11]
          ring
  have hp : mobiusKernelPoint M₁ (mobiusKernelPoint M₂ w) = mobiusKernelPoint (M₁ * M₂) w := by
    apply Subtype.ext
    have hmul00 : ((M₁ * M₂).val 0 0 : ℂ) =
        (M₁.val 0 0 : ℂ) * (M₂.val 0 0 : ℂ) + (M₁.val 0 1 : ℂ) * (M₂.val 1 0 : ℂ) := by
      change (((M₁.val * M₂.val) 0 0 : ℝ) : ℂ) = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
    have hmul01 : ((M₁ * M₂).val 0 1 : ℂ) =
        (M₁.val 0 0 : ℂ) * (M₂.val 0 1 : ℂ) + (M₁.val 0 1 : ℂ) * (M₂.val 1 1 : ℂ) := by
      change (((M₁.val * M₂.val) 0 1 : ℝ) : ℂ) = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
    have hnum_rel : ((M₁.val 0 0 : ℂ) * (mobiusKernelPoint M₂ w).val - (M₁.val 0 1 : ℂ)) *
        mobiusKernelDenom M₂ w =
        ((M₁ * M₂).val 0 0 : ℂ) * w.val - ((M₁ * M₂).val 0 1 : ℂ) := by
      calc ((M₁.val 0 0 : ℂ) * (((M₂.val 0 0 : ℂ) * w.val - (M₂.val 0 1 : ℂ)) /
              mobiusKernelDenom M₂ w) - (M₁.val 0 1 : ℂ)) * mobiusKernelDenom M₂ w
          = (M₁.val 0 0 : ℂ) * (((M₂.val 0 0 : ℂ) * w.val - (M₂.val 0 1 : ℂ)) /
              mobiusKernelDenom M₂ w * mobiusKernelDenom M₂ w) -
              (M₁.val 0 1 : ℂ) * mobiusKernelDenom M₂ w := by ring
        _ = (M₁.val 0 0 : ℂ) * ((M₂.val 0 0 : ℂ) * w.val - (M₂.val 0 1 : ℂ)) -
              (M₁.val 0 1 : ℂ) * mobiusKernelDenom M₂ w := by rw [div_mul_cancel₀ _ hd2]
        _ = ((M₁ * M₂).val 0 0 : ℂ) * w.val - ((M₁ * M₂).val 0 1 : ℂ) := by
            rw [hmul00, hmul01]
            unfold mobiusKernelDenom
            ring
    change ((M₁.val 0 0 : ℂ) * (mobiusKernelPoint M₂ w).val - (M₁.val 0 1 : ℂ)) /
        mobiusKernelDenom M₁ (mobiusKernelPoint M₂ w) =
      (((M₁ * M₂).val 0 0 : ℂ) * w.val - ((M₁ * M₂).val 0 1 : ℂ)) / mobiusKernelDenom (M₁ * M₂) w
    rw [← hden_rel, ← hnum_rel, mul_div_mul_right _ _ hd2]
  have hw : mobiusKernelWeight M₂ w * mobiusKernelWeight M₁ (mobiusKernelPoint M₂ w) =
      mobiusKernelWeight (M₁ * M₂) w := by
    unfold mobiusKernelWeight
    have hconj := congrArg (starRingEnd ℂ) hden_rel
    rw [map_mul] at hconj
    rw [← hconj]
    have hc1 : starRingEnd ℂ (mobiusKernelDenom M₁ (mobiusKernelPoint M₂ w)) ≠ 0 :=
      (map_ne_zero _).mpr hd1
    have hc2 : starRingEnd ℂ (mobiusKernelDenom M₂ w) ≠ 0 := (map_ne_zero _).mpr hd2
    field_simp [hc1, hc2]
  rw [hp, hw]

def chiralMobiusOneParticle (M : SL2R) : ChiralOneParticleSpace ≃ₗᵢ[ℂ] ChiralOneParticleSpace where
  toFun := chiralMobiusCLM M
  invFun := chiralMobiusCLM M⁻¹
  map_add' := (chiralMobiusCLM M).map_add
  map_smul' := (chiralMobiusCLM M).map_smul
  left_inv ψ := by
    have h := congrArg (fun T : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace => T ψ)
      ((chiralMobiusCLM_mul M⁻¹ M).symm.trans (by rw [inv_mul_cancel, chiralMobiusCLM_one]))
    exact h
  right_inv ψ := by
    have h := congrArg (fun T : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace => T ψ)
      ((chiralMobiusCLM_mul M M⁻¹).symm.trans (by rw [mul_inv_cancel, chiralMobiusCLM_one]))
    exact h
  norm_map' := chiralMobiusCLM_norm M

def chiralMobiusFockEquiv (M : SL2R) : ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace :=
  secondQuantizationEquiv (chiralMobiusOneParticle M)

def chiralDilationOneParticle (s : ℝ) : ChiralOneParticleSpace ≃ₗᵢ[ℂ] ChiralOneParticleSpace :=
  chiralMobiusOneParticle (dilationSL2R s)

def chiralTranslationOneParticle (b : ℝ) : ChiralOneParticleSpace ≃ₗᵢ[ℂ] ChiralOneParticleSpace :=
  chiralMobiusOneParticle (translationSL2R b)

private theorem chiralReflectionFun_memLp (ψ : ChiralOneParticleSpace) :
    MemLp (fun ξ => -starRingEnd ℂ ((ψ : ℝ → ℂ) ξ)) 2 chiralMomentumMeasure := by
  have hcont : Continuous (fun z : ℂ => -starRingEnd ℂ z) :=
    continuous_neg.comp Complex.continuous_conj
  have hmeas : AEStronglyMeasurable (fun ξ => -starRingEnd ℂ ((ψ : ℝ → ℂ) ξ))
      chiralMomentumMeasure :=
    hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have horig := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  refine horig.congr (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [norm_neg, RCLike.norm_conj]

private def chiralReflectionFun (ψ : ChiralOneParticleSpace) : ChiralOneParticleSpace :=
  (chiralReflectionFun_memLp ψ).toLp (fun ξ => -starRingEnd ℂ ((ψ : ℝ → ℂ) ξ))

private theorem chiralReflectionFun_coeFn (ψ : ChiralOneParticleSpace) :
    (chiralReflectionFun ψ : ℝ → ℂ) =ᵐ[chiralMomentumMeasure]
      fun ξ => -starRingEnd ℂ ((ψ : ℝ → ℂ) ξ) :=
  (chiralReflectionFun_memLp ψ).coeFn_toLp

def chiralReflectionOneParticle : AntiunitaryInvolution ChiralOneParticleSpace where
  toFun := chiralReflectionFun
  antilinear c d x y := by
    apply Lp.ext
    filter_upwards [chiralReflectionFun_coeFn (c • x + d • y),
      chiralReflectionFun_coeFn x, chiralReflectionFun_coeFn y,
      Lp.coeFn_add (c • x) (d • y), Lp.coeFn_smul c x, Lp.coeFn_smul d y,
      Lp.coeFn_add (starRingEnd ℂ c • chiralReflectionFun x) (starRingEnd ℂ d • chiralReflectionFun y),
      Lp.coeFn_smul (starRingEnd ℂ c) (chiralReflectionFun x),
      Lp.coeFn_smul (starRingEnd ℂ d) (chiralReflectionFun y)] with
      ξ h1ξ hxξ hyξ hadd1 hsm1 hsm2 hadd2 hsm3 hsm4
    change (chiralReflectionFun (c • x + d • y) : ℝ → ℂ) ξ =
      ((starRingEnd ℂ c • chiralReflectionFun x + starRingEnd ℂ d • chiralReflectionFun y :
        ChiralOneParticleSpace) : ℝ → ℂ) ξ
    rw [h1ξ, hadd1, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
      hadd2, Pi.add_apply, hsm3, hsm4, Pi.smul_apply, Pi.smul_apply, hxξ, hyξ]
    simp only [smul_eq_mul, map_add, map_mul]
    ring
  involution x := by
    apply Lp.ext
    filter_upwards [chiralReflectionFun_coeFn (chiralReflectionFun x),
      chiralReflectionFun_coeFn x] with ξ h1ξ h2ξ
    change (chiralReflectionFun (chiralReflectionFun x) : ℝ → ℂ) ξ = (x : ℝ → ℂ) ξ
    rw [h1ξ, h2ξ, map_neg, neg_neg, starRingEnd_self_apply]
  antiunitary x y := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [chiralReflectionFun_coeFn x, chiralReflectionFun_coeFn y] with ξ hxξ hyξ
    change inner ℂ ((chiralReflectionFun x : ℝ → ℂ) ξ) ((chiralReflectionFun y : ℝ → ℂ) ξ) =
      inner ℂ ((y : ℝ → ℂ) ξ) ((x : ℝ → ℂ) ξ)
    rw [hxξ, hyξ]
    simp only [RCLike.inner_apply, map_neg, starRingEnd_self_apply, neg_mul,
      mul_neg, neg_neg, mul_comm]

def chiralReflectionFock : AntiunitaryInvolution ChiralFockSpace :=
  FockAntiunitary.involution ChiralOneParticleSpace chiralReflectionOneParticle

end ReproducingKernelsAndMobius

section LocalAlgebrasAndRelativeData

def chiralRegionOneParticle (O : Set ℝ) : Set ChiralOneParticleSpace :=
  {v | ∃ f : ChiralTestFn,
    HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ O ∧ v = chiralOneParticleMap f}

def chiralRegionAlg (O : Set ℝ) : StarSubalgebra ℂ (ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
  segalLocalAlgebra (chiralRegionOneParticle O)

def chiralRegionVN (O : Set ℝ) : VonNeumannAlgebra ChiralFockSpace :=
  bicommutantVN (chiralRegionAlg O)

def chiralWeylUnitary (f : ChiralTestFn) : ChiralFockSpace →L[ℂ] ChiralFockSpace :=
  ((segalUnitaryGroup (chiralOneParticleMap f)).U 1).toClm

def chiralWeylState (f : ChiralTestFn) : ChiralFockSpace :=
  chiralWeylUnitary f chiralVacuum

private theorem chiralOneParticleMap_coeFn (f : ChiralTestFn) :
    (chiralOneParticleMap f : ℝ → ℂ) =ᵐ[chiralMomentumMeasure] chiralMomentumFn f :=
  (chiralMomentumFn_memLp f).coeFn_toLp

private theorem chiralWeylUnitary_star_mul (f : ChiralTestFn) :
    star (chiralWeylUnitary f) * chiralWeylUnitary f = 1 := by
  unfold chiralWeylUnitary
  rw [segalUnitaryGroup_star]
  ext Ψ
  change ((segalUnitaryGroup (chiralOneParticleMap f)).U (-1)).toClm
      (((segalUnitaryGroup (chiralOneParticleMap f)).U 1).toClm Ψ) = Ψ
  rw [← segalUnitaryGroup_add, neg_add_cancel, segalUnitaryGroup_zero]

private theorem chiralWeylUnitary_mul_star (f : ChiralTestFn) :
    chiralWeylUnitary f * star (chiralWeylUnitary f) = 1 := by
  unfold chiralWeylUnitary
  rw [segalUnitaryGroup_star]
  ext Ψ
  change ((segalUnitaryGroup (chiralOneParticleMap f)).U 1).toClm
      (((segalUnitaryGroup (chiralOneParticleMap f)).U (-1)).toClm Ψ) = Ψ
  rw [← segalUnitaryGroup_add, add_neg_cancel, segalUnitaryGroup_zero]

private theorem chiralWeylState_norm (f : ChiralTestFn) : ‖chiralWeylState f‖ = 1 := by
  unfold chiralWeylState chiralWeylUnitary chiralVacuum
  rw [segalUnitaryGroup_norm, vacuum_norm]

private theorem chiralMomentumFn_neg_arg (f : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn f (-ξ) = starRingEnd ℂ (chiralMomentumFn f ξ) := by
  unfold chiralMomentumFn
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.fourierInv_eq', ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, map_mul, toComplexSchwartz1D_apply,
    Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem im_inner_eq_half_integral (f g : ChiralTestFn) :
    (inner ℂ (chiralOneParticleMap f) (chiralOneParticleMap g)).im =
      (1 / 2) * ∫ x : ℝ, f x * deriv (g : ℝ → ℝ) x := by
  have hcoe (u : ChiralTestFn) : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
      (chiralOneParticleMap u : ℝ → ℂ) ξ = chiralMomentumFn u ξ :=
    ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn u)
  let dg : ChiralTestFn := SchwartzMap.derivCLM ℝ ℝ g
  have hdg_apply : ∀ x : ℝ, dg x = deriv (g : ℝ → ℝ) x := fun _ => rfl
  have hdg_fourier (ξ : ℝ) :
      chiralMomentumFn dg ξ = -(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * chiralMomentumFn g ξ := by
    have hto : toComplexSchwartz1D dg = SchwartzMap.derivCLM ℝ ℂ (toComplexSchwartz1D g) := by
      ext x
      change ((deriv (g : ℝ → ℝ) x : ℝ) : ℂ) = deriv (fun t : ℝ => (g t : ℂ)) x
      have hdiff : HasDerivAt (g : ℝ → ℝ) (deriv (g : ℝ → ℝ) x) x :=
        (g.differentiableAt (x := x)).hasDerivAt
      exact hdiff.ofReal_comp.deriv.symm
    change fourierInv (toComplexSchwartz1D dg) ξ = _
    rw [hto]
    have hld : SchwartzMap.derivCLM ℝ ℂ (toComplexSchwartz1D g) =
        LineDeriv.lineDerivOp (1 : ℝ) (toComplexSchwartz1D g) := by
      ext x
      rw [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hd : HasDerivAt (toComplexSchwartz1D g : ℝ → ℂ)
          (deriv (toComplexSchwartz1D g : ℝ → ℂ) x) x :=
        ((toComplexSchwartz1D g).differentiableAt (x := x)).hasDerivAt
      rw [hd.hasFDerivAt.fderiv]
      simp
    rw [hld, SchwartzMap.fourierInv_lineDerivOp_eq]
    have htg : (fun y : ℝ => inner ℝ y (1 : ℝ)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
    have hsm : SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => inner ℝ x (1 : ℝ))
        (fourierInv (toComplexSchwartz1D g)) ξ = (ξ : ℂ) * chiralMomentumFn g ξ := by
      rw [SchwartzMap.smulLeftCLM_apply_apply htg]
      simp only [RCLike.inner_apply, conj_trivial, one_mul, Complex.real_smul]
      rfl
    change (-(2 * (Real.pi : ℂ) * Complex.I)) *
        SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => inner ℝ x (1 : ℝ))
          (fourierInv (toComplexSchwartz1D g)) ξ = _
    rw [hsm]
    ring
  have hplanch : ∫ ξ : ℝ, starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ =
      ∫ x : ℝ, ((f x * deriv (g : ℝ → ℝ) x : ℝ) : ℂ) := by
    have h1 := Lp.inner_fourier_eq ((fourierInv (toComplexSchwartz1D f)).toLp 2 volume)
      ((fourierInv (toComplexSchwartz1D dg)).toLp 2 volume)
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
      FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq] at h1
    rw [L2.inner_def, L2.inner_def] at h1
    have hL : ∫ ξ : ℝ, inner ℂ (((fourierInv (toComplexSchwartz1D f)).toLp 2 volume : ℝ → ℂ) ξ)
        (((fourierInv (toComplexSchwartz1D dg)).toLp 2 volume : ℝ → ℂ) ξ) =
        ∫ ξ : ℝ, starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ := by
      refine integral_congr_ae ?_
      filter_upwards [(fourierInv (toComplexSchwartz1D f)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
        (fourierInv (toComplexSchwartz1D dg)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with
        ξ h1ξ h2ξ
      rw [h1ξ, h2ξ, RCLike.inner_apply, mul_comm]
      rfl
    have hR : ∫ x : ℝ, inner ℂ (((toComplexSchwartz1D f).toLp 2 volume : ℝ → ℂ) x)
        (((toComplexSchwartz1D dg).toLp 2 volume : ℝ → ℂ) x) =
        ∫ x : ℝ, ((f x * deriv (g : ℝ → ℝ) x : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [(toComplexSchwartz1D f).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
        (toComplexSchwartz1D dg).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with x h1x h2x
      rw [h1x, h2x, RCLike.inner_apply]
      change ((dg x : ℝ) : ℂ) * starRingEnd ℂ ((f x : ℝ) : ℂ) = _
      rw [Complex.conj_ofReal, hdg_apply, Complex.ofReal_mul, mul_comm]
    rw [← hL, ← hR, h1]
  have hint_full : Integrable (fun ξ : ℝ =>
      starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ) volume := by
    let F1 : Lp ℂ 2 volume := (fourierInv (toComplexSchwartz1D f)).toLp 2 volume
    let F2 : Lp ℂ 2 volume := (fourierInv (toComplexSchwartz1D dg)).toLp 2 volume
    have h : Integrable (fun ξ => inner ℂ ((F1 : ℝ → ℂ) ξ) ((F2 : ℝ → ℂ) ξ)) volume :=
      L2.integrable_inner F1 F2
    refine h.congr ?_
    filter_upwards [(fourierInv (toComplexSchwartz1D f)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
      (fourierInv (toComplexSchwartz1D dg)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with
      ξ h1ξ h2ξ
    change inner ℂ (((fourierInv (toComplexSchwartz1D f)).toLp 2 volume : ℝ → ℂ) ξ)
      (((fourierInv (toComplexSchwartz1D dg)).toLp 2 volume : ℝ → ℂ) ξ) = _
    rw [h1ξ, h2ξ, RCLike.inner_apply, mul_comm]
    rfl
  have hsplit : (∫ ξ : ℝ, starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ) =
      (∫ ξ in Ioi (0 : ℝ), starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ) +
      (∫ ξ in Iio (0 : ℝ), starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ) := by
    have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] (Set.univ : Set ℝ) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp, ?_⟩
      refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := (0 : ℝ)))
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, not_or,
        not_lt, true_and] at hx
      exact le_antisymm hx.1 hx.2
    rw [← setIntegral_univ, ← setIntegral_congr_set hae,
      setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => lt_asymm h1 h2) measurableSet_Iio
        hint_full.integrableOn hint_full.integrableOn]
  have hneg_eq : (∫ ξ in Iio (0 : ℝ), starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ) =
      starRingEnd ℂ (∫ ξ in Ioi (0 : ℝ), starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ) := by
    rw [← integral_conj, ← integral_Iic_eq_integral_Iio]
    have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun ξ => starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ)
    rw [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
    rw [chiralMomentumFn_neg_arg, chiralMomentumFn_neg_arg, map_mul, starRingEnd_self_apply]
  have hIoi_eq : (∫ ξ in Ioi (0 : ℝ), starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn dg ξ) =
      -Complex.I * inner ℂ (chiralOneParticleMap f) (chiralOneParticleMap g) := by
    rw [chiralOneParticle_inner_eq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hcoe f, hcoe g] with ξ h1 h2
    rw [h1, h2, hdg_fourier]
    push_cast
    ring
  rw [hsplit, hneg_eq, hIoi_eq, integral_complex_ofReal] at hplanch
  have hre := congrArg Complex.re hplanch
  simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, neg_zero, zero_sub,
    neg_neg] at hre
  linarith

private theorem im_inner_zero_of_disjoint {f g : ChiralTestFn}
    (hdisj : Disjoint (tsupport (f : ℝ → ℝ)) (tsupport (g : ℝ → ℝ))) :
    (inner ℂ (chiralOneParticleMap f) (chiralOneParticleMap g)).im = 0 := by
  rw [im_inner_eq_half_integral]
  have hzero : ∀ x : ℝ, f x * deriv (g : ℝ → ℝ) x = 0 := by
    intro x
    by_cases hfx : f x = 0
    · simp [hfx]
    · have hx : x ∈ tsupport (f : ℝ → ℝ) := subset_tsupport _ hfx
      have hnotg : x ∉ tsupport (g : ℝ → ℝ) := Set.disjoint_left.mp hdisj hx
      have hev : (g : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport (g : ℝ → ℝ)).isOpen_compl.mem_nhds hnotg] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hd0 : deriv (g : ℝ → ℝ) x = 0 := by
        rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
      simp [hd0]
  simp [hzero]

private theorem entire_fourierInv_compact_zeros_measure_zero (f₀ : ChiralTestFn)
    (hcs : HasCompactSupport (f₀ : ℝ → ℝ)) (hpos : 0 < ∫ x : ℝ, f₀ x) :
    volume {ξ : ℝ | chiralMomentumFn f₀ ξ = 0} = 0 := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let H : ℂ → ℂ := fun z =>
    ∫ x in Icc (-R₀) R₀, Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * z) * (f₀ x : ℂ)
  have hH_real (ξ : ℝ) : H (ξ : ℂ) = chiralMomentumFn f₀ ξ := by
    unfold chiralMomentumFn
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hsupp : Function.support (fun x : ℝ =>
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) • (toComplexSchwartz1D f₀) x) ⊆
        Icc (-R₀) R₀ := by
      intro x hx
      rw [Function.mem_support] at hx
      have hfx : f₀ x ≠ 0 := by
        intro h0
        apply hx
        simp [toComplexSchwartz1D_apply, h0]
      have hb := hR (subset_tsupport _ hfx)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      exact abs_le.mp (hb.trans (le_max_left R 1))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R₀) R₀) (fun x hx => by
      by_contra hne; exact hx (hsupp hne))]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply]
    congr 2
    push_cast
    ring
  have hH_diff : Differentiable ℂ H := by
    intro z₀
    have hderiv_each (x : ℝ) (z : ℂ) :
        HasDerivAt (fun w : ℂ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * w) * (f₀ x : ℂ))
          (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I *
            Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * z) * (f₀ x : ℂ)) z := by
      have hlin : HasDerivAt (fun w : ℂ => ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * w)
          (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) z := by
        simpa only [mul_one] using (hasDerivAt_id' z).const_mul (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      simpa only [mul_comm, mul_assoc, mul_left_comm] using (hlin.cexp.mul_const (f₀ x : ℂ))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn
      f₀.continuous.continuousOn
    let B : ℝ := 2 * Real.pi * R₀ * Real.exp (2 * Real.pi * R₀ * (‖z₀‖ + 1)) * max C 0
    have hdiff_at := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (F := fun z x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * z) * (f₀ x : ℂ))
      (F' := fun z x => ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I *
        Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * z) * (f₀ x : ℂ))
      (bound := fun _ => B)
      (μ := volume.restrict (Icc (-R₀) R₀))
      (Eventually.of_forall fun z =>
        ((Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
            continuous_const)).mul (Complex.continuous_ofReal.comp f₀.continuous)).aestronglyMeasurable)
      (((Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
            continuous_const)).mul (Complex.continuous_ofReal.comp f₀.continuous)).integrableOn_Icc)
      ((((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
        (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
            continuous_const))).mul (Complex.continuous_ofReal.comp f₀.continuous)).aestronglyMeasurable
      (by
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun x hx z hz => ?_
        have hxabs : |x| ≤ R₀ := abs_le.mpr hx
        have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
          rw [Metric.mem_ball, dist_eq_norm] at hz
          have h1 := norm_sub_norm_le z z₀
          linarith
        have hfx : ‖f₀ x‖ ≤ max C 0 := (hC x hx).trans (le_max_left _ _)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
          Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        have hre : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * z).re ≤
            2 * Real.pi * R₀ * (‖z₀‖ + 1) := by
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
          have h1 : |x| * ‖z‖ ≤ R₀ * (‖z₀‖ + 1) :=
            mul_le_mul hxabs hzn (norm_nonneg _) hR₀.le
          nlinarith [Real.pi_pos]
        have hexp_le : Real.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * z).re ≤
            Real.exp (2 * Real.pi * R₀ * (‖z₀‖ + 1)) := Real.exp_le_exp.mpr hre
        dsimp only [B]
        have hpi2 : 0 ≤ 2 * Real.pi := by positivity
        have ha : 2 * Real.pi * |x| ≤ 2 * Real.pi * R₀ := mul_le_mul_of_nonneg_left hxabs hpi2
        have hb : 2 * Real.pi * |x| * Real.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * z).re ≤
            2 * Real.pi * R₀ * Real.exp (2 * Real.pi * R₀ * (‖z₀‖ + 1)) :=
          mul_le_mul ha hexp_le (Real.exp_pos _).le (by positivity)
        have hc := mul_le_mul hb hfx (norm_nonneg _) (by positivity)
        simpa only [mul_assoc] using hc)
      (integrableOn_const (by simp))
      (Filter.Eventually.of_forall fun x z _ => hderiv_each x z)
    exact hdiff_at.2.differentiableAt
  have hH_analytic : AnalyticOnNhd ℂ H Set.univ := hH_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hH0 : H 0 ≠ 0 := by
    have h0eq : H 0 = ((∫ x : ℝ, f₀ x : ℝ) : ℂ) := by
      have hr := hH_real 0
      rw [Complex.ofReal_zero] at hr
      rw [hr]
      unfold chiralMomentumFn
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      have hfun : (fun v : ℝ => Complex.exp (((2 * Real.pi * inner ℝ v (0 : ℝ) : ℝ) : ℂ) * Complex.I) •
          (toComplexSchwartz1D f₀) v) = fun v : ℝ => (f₀ v : ℂ) := by
        funext v
        simp [RCLike.inner_apply, toComplexSchwartz1D_apply]
      rw [hfun]
      exact integral_complex_ofReal
    rw [h0eq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hisol : ∀ ξ ∈ {ξ : ℝ | chiralMomentumFn f₀ ξ = 0},
      ∃ ε : ℝ, 0 < ε ∧ ∀ η ∈ Metric.ball ξ ε, η ≠ ξ → chiralMomentumFn f₀ η ≠ 0 := by
    intro ξ _
    have hnot : ¬ (H =ᶠ[𝓝 (ξ : ℂ)] 0) := by
      intro hev
      have hall := hH_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ (ξ : ℂ)) hev
      exact hH0 (hall (Set.mem_univ 0))
    have hne_ev := ((hH_analytic (ξ : ℂ) (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_ev
    obtain ⟨ε, hε, hball⟩ := hne_ev
    refine ⟨ε, hε, fun η hη hne => ?_⟩
    rw [← hH_real η]
    have hdist : dist (η : ℂ) (ξ : ℂ) < ε := by
      rw [Metric.mem_ball, Real.dist_eq] at hη
      simpa only [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hη
    exact hball hdist (Complex.ofReal_injective.ne hne)
  have hcount : ({ξ : ℝ | chiralMomentumFn f₀ ξ = 0}).Countable := by
    let Z : Set ℝ := {ξ : ℝ | chiralMomentumFn f₀ ξ = 0}
    have hopen : ∀ ξ : Z, ∃ q : ℚ × ℚ, (q.1 : ℝ) < ξ.val ∧ ξ.val < (q.2 : ℝ) ∧
        ∀ η ∈ Z, (q.1 : ℝ) < η → η < (q.2 : ℝ) → η = ξ.val := by
      intro ⟨ξ, hξ⟩
      obtain ⟨ε, hε, hball⟩ := hisol ξ hξ
      obtain ⟨q1, hq1l, hq1r⟩ := exists_rat_btwn (show ξ - ε < ξ by linarith)
      obtain ⟨q2, hq2l, hq2r⟩ := exists_rat_btwn (show ξ < ξ + ε by linarith)
      refine ⟨(q1, q2), hq1r, hq2l, fun η hη h1 h2 => ?_⟩
      by_contra hne
      have hmem : η ∈ Metric.ball ξ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact hball η hmem hne hη
    choose F hF using hopen
    have hinj : Function.Injective F := by
      intro x y hxy
      apply Subtype.ext
      have hx := hF x
      have hy := hF y
      rw [hxy] at hx
      exact hy.2.2 x.val x.property hx.1 hx.2.1
    exact Set.countable_coe_iff.mp (hinj.countable)
  exact hcount.measure_zero volume

private def translateCompactTestFn (t : ℝ) (f : ChiralTestFn)
    (hcs : HasCompactSupport (f : ℝ → ℝ)) : ChiralTestFn :=
  have hcs_t : HasCompactSupport (fun x : ℝ => f (x - t)) :=
    hcs.comp_homeomorph (Homeomorph.subRight t)
  hcs_t.toSchwartzMap (f.smooth'.comp (contDiff_id.sub contDiff_const))

private theorem collarDomain_isPreconnected {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (collarDomain δ) := by
  have hupper : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hlower : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
  have hstrip : IsPreconnected {z : ℂ | |z.re| < δ} := by
    have hconv : Convex ℝ {z : ℂ | |z.re| < δ} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
        _ = a * |x.re| + b * |y.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * δ + b * δ := by
          rcases eq_or_lt_of_le ha with rfl | hap
          · have hb1 : b = 1 := by linarith
            rw [hb1]; simp [hy]
          · rcases eq_or_lt_of_le hb with rfl | hbp
            · have ha1 : a = 1 := by linarith
              rw [ha1]; simp [hx]
            · linarith [mul_lt_mul_of_pos_left hx hap, mul_lt_mul_of_pos_left hy hbp]
        _ = δ := by nlinarith
    exact hconv.isPreconnected
  have hU1 : IsPreconnected ({z : ℂ | 0 < z.im} ∪ {z : ℂ | |z.re| < δ}) :=
    hupper.union' ⟨((δ / 2 : ℝ) : ℂ) * Complex.I, by simp [hδ], by simp [hδ]⟩ hstrip
  have hU2 : IsPreconnected (({z : ℂ | 0 < z.im} ∪ {z : ℂ | |z.re| < δ}) ∪ {z : ℂ | z.im < 0}) :=
    hU1.union' ⟨-((δ / 2 : ℝ) : ℂ) * Complex.I, Or.inr (by simp [hδ]), by simp [hδ]⟩ hlower
  have heq : collarDomain δ = ({z : ℂ | 0 < z.im} ∪ {z : ℂ | |z.re| < δ}) ∪ {z : ℂ | z.im < 0} := by
    ext z
    simp only [collarDomain, Set.mem_ofPred_eq, Set.mem_union, ne_iff_lt_or_gt]
    tauto
  rw [heq]
  exact hU2

private theorem fourier_half_analytic_zero_of_interval_zero {w : ℝ → ℂ}
    (hw_int : IntegrableOn w (Ioi (0 : ℝ)) volume) {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ t : ℝ, |t| < δ →
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (t : ℂ)) * w ξ = 0) :
    ∀ t : ℝ,
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (t : ℂ)) * w ξ = 0 := by
  let F : ℂ → ℂ := fun z =>
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z) * w ξ
  have hre_eq (z : ℂ) (ξ : ℝ) :
      (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z).re = -2 * Real.pi * z.im * ξ := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hF_cont : ContinuousOn F {z : ℂ | 0 ≤ z.im} := by
    refine continuousOn_of_dominated (bound := fun ξ => ‖w ξ‖) ?_ ?_ hw_int.norm ?_
    · intro z _
      have hc : Continuous (fun ξ : ℝ => Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z)) := by
        fun_prop
      exact hc.aestronglyMeasurable.mul hw_int.aestronglyMeasurable
    · intro z hz
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun ξ hξ => ?_
      rw [norm_mul, Complex.norm_exp, hre_eq]
      have hle1 : Real.exp (-2 * Real.pi * z.im * ξ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hz' : 0 ≤ z.im := hz
        have hξ' : 0 < ξ := hξ
        have hmul : 0 ≤ 2 * Real.pi * z.im * ξ := by positivity
        linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (norm_nonneg (w ξ))
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun ξ _ => ?_
      have hc : Continuous (fun z : ℂ =>
          Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z) * w ξ) := by fun_prop
      exact hc.continuousOn
  have hF_analytic : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => ?_) (isOpen_lt continuous_const Complex.continuous_im)
    have hε : 0 < z₀.im / 2 := half_pos hz₀
    have hbound_exp : ∀ ξ : ℝ, 0 < ξ →
        2 * Real.pi * ξ * Real.exp (-(Real.pi * z₀.im * ξ)) ≤ 2 / z₀.im := by
      intro ξ hξ
      have hexp := Real.add_one_le_exp (Real.pi * z₀.im * ξ)
      have hp : 0 < Real.exp (Real.pi * z₀.im * ξ) := Real.exp_pos _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hp hz₀]
      nlinarith [Real.pi_pos, hξ]
    have hF_int_z0 : IntegrableOn (fun ξ =>
        Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z₀) * w ξ) (Ioi (0 : ℝ)) volume := by
      refine Integrable.mono' hw_int.norm
        ((show Continuous (fun ξ : ℝ => Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z₀))
          by fun_prop).aestronglyMeasurable.mul hw_int.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun ξ hξ => ?_
      rw [norm_mul, Complex.norm_exp, hre_eq]
      have hle1 : Real.exp (-2 * Real.pi * z₀.im * ξ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hξ' : 0 < ξ := hξ
        have hz' : 0 < z₀.im := hz₀
        have hmul : 0 ≤ 2 * Real.pi * z₀.im * ξ := by positivity
        linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (norm_nonneg (w ξ))
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hε)
      (F := fun z ξ => Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z) * w ξ)
      (F' := fun z ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I *
        Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z) * w ξ)
      (bound := fun ξ => (2 / z₀.im) * ‖w ξ‖)
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (Eventually.of_forall fun z =>
        (show Continuous (fun ξ : ℝ => Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z))
          by fun_prop).aestronglyMeasurable.mul hw_int.aestronglyMeasurable)
      hF_int_z0
      ((show Continuous (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I *
          Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * z₀)) by fun_prop).aestronglyMeasurable.mul
        hw_int.aestronglyMeasurable)
      (by
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun ξ hξ z hz => ?_
        have hξpos : 0 < ξ := hξ
        have hzim : z₀.im / 2 < z.im := by
          rw [Metric.mem_ball, Complex.dist_eq] at hz
          have habs : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
            simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
          have hlt : |z.im - z₀.im| < z₀.im / 2 := lt_of_le_of_lt habs hz
          linarith [(abs_lt.mp hlt).1]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hre_eq,
          Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ξ)]
        have hexp_le : Real.exp (-2 * Real.pi * z.im * ξ) ≤ Real.exp (-(Real.pi * z₀.im * ξ)) := by
          apply Real.exp_le_exp.mpr
          have hpx : 0 < Real.pi * ξ := mul_pos Real.pi_pos hξpos
          nlinarith [hpx, hzim]
        calc 2 * Real.pi * ξ * Real.exp (-2 * Real.pi * z.im * ξ) * ‖w ξ‖
            ≤ 2 * Real.pi * ξ * Real.exp (-(Real.pi * z₀.im * ξ)) * ‖w ξ‖ := by gcongr
          _ ≤ (2 / z₀.im) * ‖w ξ‖ := mul_le_mul_of_nonneg_right (hbound_exp ξ hξpos) (norm_nonneg _))
      (hw_int.norm.const_mul (2 / z₀.im))
      (Filter.Eventually.of_forall fun ξ z _ => by
        have hlin : HasDerivAt (fun u : ℂ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * u)
            (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) z := by
          simpa only [mul_one] using (hasDerivAt_id' z).const_mul (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)
        simpa only [mul_comm, mul_assoc, mul_left_comm] using (hlin.cexp.mul_const (w ξ)))
    exact hd.2.differentiableAt.differentiableWithinAt
  have hglued : AnalyticOnNhd ℂ (glue F (fun _ => 0)) (collarDomain δ) :=
    analyticOnNhd_glue δ hF_cont continuousOn_const hF_analytic analyticOnNhd_const hzero
  have hglued_zero : EqOn (glue F (fun _ => 0)) 0 (collarDomain δ) := by
    refine hglued.eqOn_zero_of_preconnected_of_eventuallyEq_zero (collarDomain_isPreconnected hδ)
      (show (-Complex.I : ℂ) ∈ collarDomain δ by simp [collarDomain]) ?_
    have hmem_neg : (-Complex.I : ℂ) ∈ {z : ℂ | z.im < 0} := by simp
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hmem_neg] with z hz
    exact glue_lower F (fun _ => 0) z hz
  have hF_upper_zero : ∀ z : ℂ, 0 < z.im → F z = 0 := fun z hz => by
    have h := hglued_zero (show z ∈ collarDomain δ from Or.inl hz.ne')
    rwa [glue_upper F (fun _ => 0) z hz.le] at h
  intro t
  have him_seq (n : ℕ) :
      ((t : ℂ) + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)).im = 1 / ((n : ℝ) + 1) := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have htend : Tendsto (fun n : ℕ => F ((t : ℂ) + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 (F (t : ℂ))) := by
    have harg : Tendsto (fun n : ℕ => (t : ℂ) + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝[{z : ℂ | 0 ≤ z.im}] (t : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => by
        show 0 ≤ ((t : ℂ) + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)).im
        rw [him_seq n]; positivity⟩
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (h1.mul_const Complex.I)
    exact (hF_cont (t : ℂ) (by simp)).tendsto.comp harg
  have h0seq : (fun n : ℕ => F ((t : ℂ) + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))) =
      fun _ => 0 := by
    funext n
    exact hF_upper_zero _ (by rw [him_seq n]; positivity)
  rw [h0seq] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private theorem chiralRegionOneParticle_dense_of_open_nonempty {O : Set ℝ}
    (hO : IsOpen O) (hne : O.Nonempty) :
    Dense ((Submodule.span ℂ (chiralRegionOneParticle O) : Submodule ℂ ChiralOneParticleSpace) :
      Set ChiralOneParticleSpace) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  let δ : ℝ := r / 4
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let b : ContDiffBump x₀ := ⟨δ / 2, δ, by positivity, by linarith⟩
  let f₀ : ChiralTestFn := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hf₀_supp : tsupport (f₀ : ℝ → ℝ) ⊆ Metric.closedBall x₀ δ := by
    intro x hx
    change x ∈ tsupport (b : ℝ → ℝ) at hx
    rwa [b.tsupport_eq] at hx
  have hf₀_pos : 0 < ∫ x : ℝ, f₀ x := by
    have hnn : ∀ x : ℝ, 0 ≤ f₀ x := fun _ => b.nonneg
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn f₀.integrable]
    have hx₀_mem : x₀ ∈ Function.support (f₀ : ℝ → ℝ) := by
      rw [Function.mem_support]
      change b x₀ ≠ 0
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      exact one_ne_zero
    exact f₀.continuous.isOpen_support.measure_pos volume ⟨x₀, hx₀_mem⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  let w : ℝ → ℂ := fun ξ =>
    ((2 * Real.pi * ξ : ℝ) : ℂ) * starRingEnd ℂ ((g : ℝ → ℂ) ξ) * chiralMomentumFn f₀ ξ
  have hw_int : IntegrableOn w (Ioi (0 : ℝ)) volume := by
    have hprod : Integrable (fun ξ => inner ℂ ((g : ℝ → ℂ) ξ) ((chiralOneParticleMap f₀ : ℝ → ℂ) ξ))
        ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ => ENNReal.ofReal (2 * Real.pi * ξ))) :=
      L2.integrable_inner g (chiralOneParticleMap f₀)
    rw [integrable_withDensity_iff_integrable_smul' measurable_chiralWeight
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hprod
    have hcoe : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
        (chiralOneParticleMap f₀ : ℝ → ℂ) ξ = chiralMomentumFn f₀ ξ :=
      ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn f₀)
    refine hprod.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hcoe] with ξ hξ hcf
    change (ENNReal.ofReal (2 * Real.pi * ξ)).toReal •
        inner ℂ ((g : ℝ → ℂ) ξ) ((chiralOneParticleMap f₀ : ℝ → ℂ) ξ) = _
    rw [hcf, ENNReal.toReal_ofReal (by have : 0 < ξ := hξ; positivity), Complex.real_smul,
      RCLike.inner_apply]
    dsimp only [w]
    ring
  have hF_real_zero : ∀ t : ℝ, |t| < δ →
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (t : ℂ)) * w ξ = 0 := by
    intro t ht
    let ft : ChiralTestFn := translateCompactTestFn t f₀ b.hasCompactSupport
    have hft_sub : Function.support (ft : ℝ → ℝ) ⊆ Metric.closedBall (x₀ + t) δ := by
      intro x hx
      rw [Function.mem_support] at hx
      have hmem := hf₀_supp (subset_tsupport _ hx)
      rw [Metric.mem_closedBall, Real.dist_eq] at hmem ⊢
      simpa only [sub_add_eq_sub_sub, sub_right_comm] using hmem
    have hft_cs : HasCompactSupport (ft : ℝ → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x₀ + t) δ) hft_sub
    have hft_supp : tsupport (ft : ℝ → ℝ) ⊆ O := by
      have hcl : tsupport (ft : ℝ → ℝ) ⊆ Metric.closedBall (x₀ + t) δ :=
        closure_minimal hft_sub Metric.isClosed_closedBall
      refine hcl.trans fun x hx => hrball ?_
      rw [Metric.mem_closedBall, Real.dist_eq] at hx
      rw [Metric.mem_ball, Real.dist_eq]
      have htri := abs_add_le (x - (x₀ + t)) t
      have heq : x - (x₀ + t) + t = x - x₀ := by ring
      rw [heq] at htri
      dsimp [δ] at hx ht
      linarith
    have horth : inner ℂ (chiralOneParticleMap ft) g = 0 :=
      hg _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ft, hft_cs, hft_supp, rfl⟩))
    have hconj0 : inner ℂ g (chiralOneParticleMap ft) = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [chiralOneParticle_inner_eq] at hconj0
    have hcoe_ft : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
        (chiralOneParticleMap ft : ℝ → ℂ) ξ =
        Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (t : ℂ)) * chiralMomentumFn f₀ ξ := by
      filter_upwards [ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn ft)] with ξ hξ
      rw [hξ]
      unfold chiralMomentumFn
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
        Real.fourierInv_eq', ← integral_const_mul]
      rw [← integral_add_right_eq_self
        (fun x : ℝ => Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (t : ℂ)) *
          (Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
            (toComplexSchwartz1D f₀) x)) (-t)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply]
      have hft_val : ft x = f₀ (x + -t) := by
        change f₀ (x - t) = f₀ (x + -t)
        rw [sub_eq_add_neg]
      rw [hft_val]
      conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [← hconj0]
    refine integral_congr_ae ?_
    filter_upwards [hcoe_ft] with ξ hξ
    rw [hξ]
    dsimp only [w]
    ring
  have hF_all := fourier_half_analytic_zero_of_interval_zero hw_int hδpos hF_real_zero
  let h : ℝ → ℂ := (Ioi (0 : ℝ)).indicator w
  have hh1 : Integrable h volume := (integrable_indicator_iff measurableSet_Ioi).mpr hw_int
  have hh2 : MemLp h 2 volume := by
    let φ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D f₀)
    obtain ⟨C₀, hC₀⟩ := φ.decay' 0 0
    obtain ⟨C₁, hC₁⟩ := φ.decay' 1 0
    let M : ℝ := max C₀ 0 + max C₁ 0
    have hMnn : 0 ≤ M := by positivity
    have hM : ∀ ξ : ℝ, 0 < ξ → (2 * Real.pi * ξ) * ‖chiralMomentumFn f₀ ξ‖ ^ 2 ≤ 2 * Real.pi * M ^ 2 := by
      intro ξ hξ
      have h0 : ‖φ ξ‖ ≤ max C₀ 0 := by
        have h := hC₀ ξ
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      have h1 : ξ * ‖φ ξ‖ ≤ max C₁ 0 := by
        have h := hC₁ ξ
        rw [pow_one, Real.norm_eq_abs, abs_of_pos hξ, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      have hprod : ξ * ‖φ ξ‖ ^ 2 ≤ M ^ 2 := by
        have hle1 : ξ * ‖φ ξ‖ ≤ M := h1.trans (by dsimp [M]; linarith [le_max_right C₀ 0])
        have hle2 : ‖φ ξ‖ ≤ M := h0.trans (by dsimp [M]; linarith [le_max_right C₁ 0])
        calc ξ * ‖φ ξ‖ ^ 2 = (ξ * ‖φ ξ‖) * ‖φ ξ‖ := by ring
          _ ≤ M * M := mul_le_mul hle1 hle2 (norm_nonneg _) hMnn
          _ = M ^ 2 := (sq M).symm
      change (2 * Real.pi * ξ) * ‖φ ξ‖ ^ 2 ≤ 2 * Real.pi * M ^ 2
      calc (2 * Real.pi * ξ) * ‖φ ξ‖ ^ 2
          = 2 * Real.pi * (ξ * ‖φ ξ‖ ^ 2) := by ring
        _ ≤ 2 * Real.pi * M ^ 2 := mul_le_mul_of_nonneg_left hprod (by positivity)
    have hg_sq : IntegrableOn (fun ξ : ℝ => (2 * Real.pi * ξ) * ‖(g : ℝ → ℂ) ξ‖ ^ 2)
        (Ioi (0 : ℝ)) volume := by
      have hg0 : Integrable (fun ξ => inner ℂ ((g : ℝ → ℂ) ξ) ((g : ℝ → ℂ) ξ))
          ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ => ENNReal.ofReal (2 * Real.pi * ξ))) :=
        L2.integrable_inner g g
      rw [integrable_withDensity_iff_integrable_smul' measurable_chiralWeight
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg0
      have hre := Complex.reCLM.integrable_comp hg0
      refine hre.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξpos : 0 < ξ := hξ
      change Complex.reCLM ((ENNReal.ofReal (2 * Real.pi * ξ)).toReal •
        inner ℂ ((g : ℝ → ℂ) ξ) ((g : ℝ → ℂ) ξ)) = _
      rw [ENNReal.toReal_ofReal (by positivity), Complex.reCLM_apply, Complex.real_smul,
        Complex.re_ofReal_mul, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hnorm_int : Integrable (fun ξ : ℝ => ‖h ξ‖ ^ 2) volume := by
      have hfun : (fun ξ : ℝ => ‖h ξ‖ ^ 2) =
          (Ioi (0 : ℝ)).indicator (fun ξ => ‖w ξ‖ ^ 2) := by
        funext ξ; by_cases hξ : ξ ∈ Ioi (0 : ℝ) <;> simp [h, hξ]
      rw [hfun, integrable_indicator_iff measurableSet_Ioi]
      refine (hg_sq.const_mul (2 * Real.pi * M ^ 2)).mono' (hw_int.aestronglyMeasurable.norm.pow 2) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun ξ hξ => ?_
      have hξpos : 0 < ξ := hξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hwn : ‖w ξ‖ ^ 2 = ((2 * Real.pi * ξ) * ‖chiralMomentumFn f₀ ξ‖ ^ 2) *
          ((2 * Real.pi * ξ) * ‖(g : ℝ → ℂ) ξ‖ ^ 2) := by
        dsimp only [w]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          RCLike.norm_conj]
        ring
      rw [hwn]
      exact mul_le_mul_of_nonneg_right (hM ξ hξpos) (by positivity)
    exact (memLp_two_iff_integrable_sq_norm hh1.aestronglyMeasurable).mpr hnorm_int
  have hh0 : ∀ x : ℝ, ∫ ξ : ℝ,
      Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ = 0 := by
    intro x
    have hrew : (fun ξ : ℝ =>
        Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * h ξ) =
        (Ioi (0 : ℝ)).indicator (fun ξ =>
          Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (x : ℂ)) * w ξ) := by
      funext ξ
      by_cases hξ : ξ ∈ Ioi (0 : ℝ)
      · simp only [h, indicator_of_mem hξ]
        congr 2; push_cast; ring
      · simp [h, hξ]
    rw [hrew, integral_indicator measurableSet_Ioi]
    exact hF_all x
  have hae := ae_eq_zero_of_fourierInv_eq_zero hh1 hh2 hh0
  have hzeros := entire_fourierInv_compact_zeros_measure_zero f₀ b.hasCompactSupport hf₀_pos
  have hne_ae : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))), chiralMomentumFn f₀ ξ ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa only [Classical.not_not] using hzeros
  have hae_g : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))), (g : ℝ → ℂ) ξ = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae, hne_ae] with ξ hξ hh hfn
    simp only [h, indicator_of_mem hξ, w] at hh
    have h1ne : ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hξ).ne'
    have hprod0 : ((2 * Real.pi * ξ : ℝ) : ℂ) * starRingEnd ℂ ((g : ℝ → ℂ) ξ) = 0 :=
      (mul_eq_zero.mp hh).resolve_right hfn
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hprod0).resolve_left h1ne)
  apply Lp.ext
  filter_upwards [ae_chiralMomentum_of_ae_Ioi hae_g, Lp.coeFn_zero ℂ 2 chiralMomentumMeasure] with ξ hξ hz
  rw [hξ, hz]
  rfl

private theorem chiralRegionVN_vacuum_cyclic {O : Set ℝ} (hO : IsOpen O) (hne : O.Nonempty) :
    Dense {x : ChiralFockSpace |
      ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace, a ∈ chiralRegionVN O ∧ a chiralVacuum = x} := by
  have hd := segalLocalAlgebra_denseRange_vacuum (chiralRegionOneParticle O)
    (chiralRegionOneParticle_dense_of_open_nonempty hO hne)
  refine hd.mono ?_
  rintro _ ⟨A, rfl⟩
  exact ⟨A.val, le_bicommutantVN _ A.property, rfl⟩

private theorem chiralRegionVN_vacuum_separating {O : Set ℝ}
    (hdisj : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ Disjoint O U) :
    ∀ a : ChiralFockSpace →L[ℂ] ChiralFockSpace,
      a ∈ chiralRegionVN O → a chiralVacuum = 0 → a = 0 := by
  obtain ⟨U, hUopen, hUne, hOU⟩ := hdisj
  intro a ha h0
  have hd := segalLocalAlgebra_denseRange_vacuum (chiralRegionOneParticle U)
    (chiralRegionOneParticle_dense_of_open_nonempty hUopen hUne)
  have hcomm : ∀ b ∈ chiralRegionAlg U, b * a = a * b := by
    intro b hb
    have hbc : b ∈ Set.centralizer (chiralRegionAlg O : Set _) := by
      intro c hc
      exact (segalLocalAlgebra_commute (K := chiralRegionOneParticle O)
        (L := chiralRegionOneParticle U) (by
          rintro _ ⟨f, _, hfO, rfl⟩ _ ⟨g, _, hgU, rfl⟩
          exact im_inner_zero_of_disjoint (hOU.mono hfO hgU)) hc hb).eq
    exact ha b hbc
  apply ContinuousLinearMap.ext
  intro ψ
  refine congrFun (hd.equalizer a.continuous continuous_const ?_) ψ
  funext B
  change a ((B : ChiralFockSpace →L[ℂ] ChiralFockSpace) chiralVacuum) = 0
  have hmul : a ((B : ChiralFockSpace →L[ℂ] ChiralFockSpace) chiralVacuum) =
      ((B : ChiralFockSpace →L[ℂ] ChiralFockSpace) * a) chiralVacuum := by
    rw [hcomm B.val B.property]
    rfl
  rw [hmul]
  change (B : ChiralFockSpace →L[ℂ] ChiralFockSpace) (a chiralVacuum) = 0
  rw [h0, map_zero]

private theorem dense_span_expVec_chiral :
    Dense ((Submodule.span ℂ (Set.range (expVec (h := ChiralOneParticleSpace))) :
      Submodule ℂ ChiralFockSpace) : Set ChiralFockSpace) := by
  let C : Submodule ℂ ChiralFockSpace :=
    (Submodule.span ℂ (Set.range (expVec (h := ChiralOneParticleSpace)))).topologicalClosure
  let InvAlg : StarSubalgebra ℂ (ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
    { carrier := {A | (∀ x ∈ C, A x ∈ C) ∧ (∀ x ∈ C, (star A) x ∈ C)}
      mul_mem' := fun {a b} ha hb =>
        ⟨fun x hx => ha.1 _ (hb.1 x hx), fun x hx => by
          rw [star_mul]; exact hb.2 _ (ha.2 x hx)⟩
      one_mem' := ⟨fun _ hx => hx, fun _ hx => by rw [star_one]; exact hx⟩
      add_mem' := fun {a b} ha hb =>
        ⟨fun x hx => C.add_mem (ha.1 x hx) (hb.1 x hx),
         fun x hx => by rw [star_add]; exact C.add_mem (ha.2 x hx) (hb.2 x hx)⟩
      zero_mem' := ⟨fun _ _ => C.zero_mem, fun _ _ => by rw [star_zero]; exact C.zero_mem⟩
      algebraMap_mem' := fun c =>
        ⟨fun x hx => C.smul_mem c hx, fun x hx => by
          rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
          exact C.smul_mem (star c) hx⟩
      star_mem' := fun {a} ha => ⟨ha.2, by simpa only [star_star] using ha.1⟩ }
  have hInv_cl : IsClosed (InvAlg : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) := by
    have h1 : IsClosed {A : ChiralFockSpace →L[ℂ] ChiralFockSpace | ∀ x ∈ C, A x ∈ C} := by
      have heq : {A : ChiralFockSpace →L[ℂ] ChiralFockSpace | ∀ x ∈ C, A x ∈ C} =
          ⋂ x : C, {A : ChiralFockSpace →L[ℂ] ChiralFockSpace | A x.val ∈ (C : Set _)} := by
        ext A; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_closure.preimage
        (ContinuousLinearMap.apply ℂ ChiralFockSpace x.val).continuous
    exact h1.inter (h1.preimage continuous_star)
  have hgen_inv (f : ChiralOneParticleSpace) (t : ℝ) (x : ChiralFockSpace) (hx : x ∈ C) :
      ((segalUnitaryGroup f).U t).toClm x ∈ C := by
    have hcl : IsClosed {z : ChiralFockSpace | ((segalUnitaryGroup f).U t).toClm z ∈ (C : Set _)} :=
      isClosed_closure.preimage ((segalUnitaryGroup f).U t).toClm.continuous
    refine closure_minimal ?_ hcl hx
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change ((segalUnitaryGroup f).U t).toClm (expVec w) ∈ C
      rw [segalUnitaryGroup_expVec]
      exact C.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => change ((segalUnitaryGroup f).U t).toClm 0 ∈ C; rw [map_zero]; exact C.zero_mem
    | add a b _ _ iha ihb =>
      change ((segalUnitaryGroup f).U t).toClm (a + b) ∈ C; rw [map_add]; exact C.add_mem iha ihb
    | smul c a _ ih =>
      change ((segalUnitaryGroup f).U t).toClm (c • a) ∈ C; rw [map_smul]; exact C.smul_mem c ih
  have hsub : segalLocalAlgebra (Set.univ : Set ChiralOneParticleSpace) ≤ InvAlg := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hInv_cl
    rintro _ ⟨f, _, t, rfl⟩
    refine ⟨hgen_inv f t, fun x hx => ?_⟩
    rw [segalUnitaryGroup_star]
    exact hgen_inv f (-t) x hx
  have hd := segalLocalAlgebra_denseRange_vacuum (Set.univ : Set ChiralOneParticleSpace) (by simp)
  have horb : closedOrbit (segalLocalAlgebra (Set.univ : Set ChiralOneParticleSpace))
      (vacuum ChiralOneParticleSpace) ≤ C := by
    refine Submodule.topologicalClosure_minimal _ ?_ isClosed_closure
    rintro _ ⟨A, rfl⟩
    exact (hsub A.property).1 (vacuum ChiralOneParticleSpace)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, expVec_zero⟩))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro x _
  exact horb (hd x)

private theorem segalUnitaryGroup_mul_weyl_phase_generic {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    (hdense : Dense ((Submodule.span ℂ (Set.range (expVec (h := h))) :
      Submodule ℂ (BoseFockSpace h)) : Set (BoseFockSpace h)))
    (u v : h) (s t : ℝ) :
    ((segalUnitaryGroup u).U s).toClm * ((segalUnitaryGroup v).U t).toClm =
      Complex.exp (Complex.I * ((-2 * s * t * (inner ℂ u v).im : ℝ) : ℂ)) •
        (((segalUnitaryGroup v).U t).toClm * ((segalUnitaryGroup u).U s).toClm) := by
  let L : BoseFockSpace h →L[ℂ] BoseFockSpace h :=
    ((segalUnitaryGroup u).U s).toClm * ((segalUnitaryGroup v).U t).toClm
  let R : BoseFockSpace h →L[ℂ] BoseFockSpace h :=
    Complex.exp (Complex.I * ((-2 * s * t * (inner ℂ u v).im : ℝ) : ℂ)) •
      (((segalUnitaryGroup v).U t).toClm * ((segalUnitaryGroup u).U s).toClm)
  apply ContinuousLinearMap.ext
  intro x
  refine hdense.induction ?_ (isClosed_eq L.continuous R.continuous) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    change ((segalUnitaryGroup u).U s).toClm (((segalUnitaryGroup v).U t).toClm (expVec w)) =
      Complex.exp (Complex.I * ((-2 * s * t * (inner ℂ u v).im : ℝ) : ℂ)) •
        ((segalUnitaryGroup v).U t).toClm (((segalUnitaryGroup u).U s).toClm (expVec w))
    rw [segalUnitaryGroup_expVec v w t, map_smul, segalUnitaryGroup_expVec u _ s,
      segalUnitaryGroup_expVec u w s, map_smul, segalUnitaryGroup_expVec v _ t,
      smul_smul, smul_smul, smul_smul]
    have hvec : w + (Complex.I * (t : ℂ)) • v + (Complex.I * (s : ℂ)) • u =
        w + (Complex.I * (s : ℂ)) • u + (Complex.I * (t : ℂ)) • v := by abel
    rw [hvec]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right]
    have hsub : inner ℂ u v - inner ℂ v u = 2 * Complex.I * ((inner ℂ u v).im : ℂ) := by
      rw [← inner_conj_symm v u]
      have hc := Complex.sub_conj (inner ℂ u v)
      push_cast at hc
      linear_combination hc
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination (s : ℂ) * (t : ℂ) * (inner ℂ u v - inner ℂ v u) * hI2 -
      (s : ℂ) * (t : ℂ) * hsub
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, ih]

private theorem segalUnitaryGroup_conj_weyl_chiral (u v : ChiralOneParticleSpace) (s t : ℝ) :
    ((segalUnitaryGroup u).U s).toClm * ((segalUnitaryGroup v).U t).toClm *
        star ((segalUnitaryGroup u).U s).toClm =
      Complex.exp (Complex.I * ((-2 * s * t * (inner ℂ u v).im : ℝ) : ℂ)) •
        ((segalUnitaryGroup v).U t).toClm := by
  rw [segalUnitaryGroup_mul_weyl_phase_generic dense_span_expVec_chiral u v s t, smul_mul_assoc]
  have hunit : ((segalUnitaryGroup u).U s).toClm * star ((segalUnitaryGroup u).U s).toClm = 1 := by
    rw [segalUnitaryGroup_star]
    ext Ψ
    change ((segalUnitaryGroup u).U s).toClm (((segalUnitaryGroup u).U (-s)).toClm Ψ) = Ψ
    rw [← segalUnitaryGroup_add, add_neg_cancel, segalUnitaryGroup_zero]
  congr 1
  rw [mul_assoc, hunit, mul_one]

private theorem chiralWeylUnitary_normalizes_regionAlg (O : Set ℝ) (f : ChiralTestFn)
    (A : ChiralFockSpace →L[ℂ] ChiralFockSpace) (hA : A ∈ chiralRegionAlg O) :
    chiralWeylUnitary f * A * star (chiralWeylUnitary f) ∈ chiralRegionAlg O := by
  let U : ChiralFockSpace →L[ℂ] ChiralFockSpace := chiralWeylUnitary f
  have hUL : star U * U = 1 := chiralWeylUnitary_star_mul f
  have hUR : U * star U = 1 := chiralWeylUnitary_mul_star f
  let S : StarSubalgebra ℂ (ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
    { carrier := {X | U * X * star U ∈ chiralRegionAlg O}
      mul_mem' := fun {a b} ha hb => by
        change U * (a * b) * star U ∈ chiralRegionAlg O
        have heq : U * (a * b) * star U = (U * a * star U) * (U * b * star U) := by
          calc U * (a * b) * star U = U * a * 1 * b * star U := by noncomm_ring
            _ = U * a * (star U * U) * b * star U := by rw [hUL]
            _ = (U * a * star U) * (U * b * star U) := by noncomm_ring
        rw [heq]; exact mul_mem ha hb
      one_mem' := by change U * 1 * star U ∈ chiralRegionAlg O; rw [mul_one, hUR]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        change U * (a + b) * star U ∈ chiralRegionAlg O
        rw [mul_add, add_mul]; exact add_mem ha hb
      zero_mem' := by
        change U * 0 * star U ∈ chiralRegionAlg O
        rw [mul_zero, zero_mul]; exact zero_mem _
      algebraMap_mem' := fun c => by
        change U * algebraMap ℂ _ c * star U ∈ chiralRegionAlg O
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hUR]
        exact (chiralRegionAlg O).smul_mem (one_mem _) c
      star_mem' := fun {a} ha => by
        change U * star a * star U ∈ chiralRegionAlg O
        have heq : U * star a * star U = star (U * a * star U) := by
          rw [star_mul, star_mul, star_star, mul_assoc]
        rw [heq]; exact star_mem ha }
  have hS_cl : IsClosed (S : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) :=
    (segalLocalAlgebra_closed _).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hle : chiralRegionAlg O ≤ S := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hS_cl
    rintro _ ⟨v, hv, t, rfl⟩
    change ((segalUnitaryGroup (chiralOneParticleMap f)).U 1).toClm *
        ((segalUnitaryGroup v).U t).toClm *
        star ((segalUnitaryGroup (chiralOneParticleMap f)).U 1).toClm ∈ chiralRegionAlg O
    rw [segalUnitaryGroup_conj_weyl_chiral]
    exact (chiralRegionAlg O).smul_mem (segalLocalAlgebra_generator_mem v hv t) _
  exact hle hA

private theorem chiralWeylUnitary_normalizes_regionVN (O : Set ℝ) (f : ChiralTestFn)
    (A : ChiralFockSpace →L[ℂ] ChiralFockSpace) (hA : A ∈ chiralRegionVN O) :
    chiralWeylUnitary f * A * star (chiralWeylUnitary f) ∈ chiralRegionVN O := by
  let U : ChiralFockSpace →L[ℂ] ChiralFockSpace := chiralWeylUnitary f
  have hUL : star U * U = 1 := chiralWeylUnitary_star_mul f
  have hUR : U * star U = 1 := chiralWeylUnitary_mul_star f
  intro B hB
  have hB' : star U * B * U ∈ Set.centralizer (chiralRegionAlg O : Set _) := by
    intro C hC
    have hCU : U * C * star U ∈ chiralRegionAlg O := chiralWeylUnitary_normalizes_regionAlg O f C hC
    have hcomm := hB (U * C * star U) hCU
    calc C * (star U * B * U)
        = (star U * U) * C * star U * B * U := by rw [hUL, one_mul]; noncomm_ring
      _ = star U * ((U * C * star U) * B) * U := by noncomm_ring
      _ = star U * (B * (U * C * star U)) * U := by rw [hcomm]
      _ = (star U * B * U) * C * (star U * U) := by noncomm_ring
      _ = (star U * B * U) * C := by rw [hUL, mul_one]
  have hcommA := hA (star U * B * U) hB'
  symm
  calc (U * A * star U) * B
      = U * (A * (star U * B * U)) * star U := by
        calc (U * A * star U) * B = U * A * star U * B * (U * star U) := by rw [hUR, mul_one]
          _ = U * (A * (star U * B * U)) * star U := by noncomm_ring
    _ = U * ((star U * B * U) * A) * star U := by rw [hcommA]
    _ = (U * star U) * B * (U * A * star U) := by noncomm_ring
    _ = B * (U * A * star U) := by rw [hUR, one_mul]

private theorem chiralWeylUnitary_star_normalizes_regionVN (O : Set ℝ) (f : ChiralTestFn)
    (A : ChiralFockSpace →L[ℂ] ChiralFockSpace) (hA : A ∈ chiralRegionVN O) :
    star (chiralWeylUnitary f) * A * chiralWeylUnitary f ∈ chiralRegionVN O := by
  have hneg : star (chiralWeylUnitary f) = chiralWeylUnitary (-f) := by
    unfold chiralWeylUnitary
    rw [segalUnitaryGroup_star]
    let L : ChiralFockSpace →L[ℂ] ChiralFockSpace :=
      ((segalUnitaryGroup (chiralOneParticleMap f)).U (-1)).toClm
    let R : ChiralFockSpace →L[ℂ] ChiralFockSpace :=
      ((segalUnitaryGroup (chiralOneParticleMap (-f))).U 1).toClm
    have hmap_neg : chiralOneParticleMap (-f) = -chiralOneParticleMap f := by
      apply Lp.ext
      filter_upwards [chiralOneParticleMap_coeFn (-f), chiralOneParticleMap_coeFn f,
        Lp.coeFn_neg (chiralOneParticleMap f)] with ξ h1 h2 h3
      rw [h1, h3, Pi.neg_apply, h2]
      have htc : toComplexSchwartz1D (-f) = -(toComplexSchwartz1D f) := by
        ext x
        change (((-f) x : ℝ) : ℂ) = -((f x : ℝ) : ℂ)
        simp
      change fourierInv (toComplexSchwartz1D (-f)) ξ = -fourierInv (toComplexSchwartz1D f) ξ
      rw [htc, ← neg_one_smul ℂ (toComplexSchwartz1D f), FourierTransform.fourierInv_smul,
        neg_one_smul]
      rfl
    apply ContinuousLinearMap.ext
    intro x
    refine dense_span_expVec_chiral.induction ?_ (isClosed_eq L.continuous R.continuous) x
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change ((segalUnitaryGroup (chiralOneParticleMap f)).U (-1)).toClm (expVec w) =
        ((segalUnitaryGroup (chiralOneParticleMap (-f))).U 1).toClm (expVec w)
      rw [hmap_neg, segalUnitaryGroup_expVec, segalUnitaryGroup_expVec]
      simp only [norm_neg, inner_neg_left, smul_neg, neg_smul, Complex.ofReal_neg,
        Complex.ofReal_one, neg_sq, mul_neg, neg_mul, mul_one, one_mul]
    | zero => simp
    | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
    | smul c a _ ih => rw [map_smul, map_smul, ih]
  have hstar : chiralWeylUnitary f = star (chiralWeylUnitary (-f)) := by
    rw [← hneg, star_star]
  have hrew : star (chiralWeylUnitary f) * A * chiralWeylUnitary f =
      chiralWeylUnitary (-f) * A * star (chiralWeylUnitary (-f)) := by
    rw [hneg, ← hstar]
  rw [hrew]
  exact chiralWeylUnitary_normalizes_regionVN O (-f) A hA

private theorem chiralRegionVN_weylState_cyclic {O : Set ℝ} (hO : IsOpen O) (hne : O.Nonempty)
    (f : ChiralTestFn) :
    Dense {x : ChiralFockSpace |
      ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace, a ∈ chiralRegionVN O ∧ a (chiralWeylState f) = x} := by
  let U : ChiralFockSpace →L[ℂ] ChiralFockSpace := chiralWeylUnitary f
  have hUL : star U * U = 1 := chiralWeylUnitary_star_mul f
  have hUR : U * star U = 1 := chiralWeylUnitary_mul_star f
  let V : ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace :=
    { toFun := U
      invFun := (star U : ChiralFockSpace →L[ℂ] ChiralFockSpace)
      map_add' := U.map_add
      map_smul' := U.map_smul
      left_inv := fun x => by change (star U * U) x = x; rw [hUL]; rfl
      right_inv := fun x => by change (U * star U) x = x; rw [hUR]; rfl
      norm_map' := fun x => segalUnitaryGroup_norm _ 1 x }
  have hset : V '' {x : ChiralFockSpace |
      ∃ b : ChiralFockSpace →L[ℂ] ChiralFockSpace, b ∈ chiralRegionVN O ∧ b chiralVacuum = x} ⊆
      {x : ChiralFockSpace |
        ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace, a ∈ chiralRegionVN O ∧ a (chiralWeylState f) = x} := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨U * b * star U, chiralWeylUnitary_normalizes_regionVN O f b hb, ?_⟩
    change U (b ((star U * U) chiralVacuum)) = U (b chiralVacuum)
    rw [hUL]
    rfl
  exact (V.surjective.denseRange.dense_image V.continuous
    (chiralRegionVN_vacuum_cyclic hO hne)).mono hset

private theorem chiralRegionVN_weylState_separating {O : Set ℝ}
    (hdisj : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ Disjoint O U) (f : ChiralTestFn) :
    ∀ a : ChiralFockSpace →L[ℂ] ChiralFockSpace,
      a ∈ chiralRegionVN O → a (chiralWeylState f) = 0 → a = 0 := by
  let U : ChiralFockSpace →L[ℂ] ChiralFockSpace := chiralWeylUnitary f
  have hUR : U * star U = 1 := chiralWeylUnitary_mul_star f
  intro a ha h0
  have hb0 : (star U * a * U) chiralVacuum = 0 := by
    change (star U) (a (chiralWeylState f)) = 0
    rw [h0, map_zero]
  have hbeq : star U * a * U = 0 :=
    chiralRegionVN_vacuum_separating hdisj _
      (chiralWeylUnitary_star_normalizes_regionVN O f a ha) hb0
  calc a = (U * star U) * a * (U * star U) := by rw [hUR, one_mul, mul_one]
    _ = U * (star U * a * U) * star U := by noncomm_ring
    _ = 0 := by rw [hbeq, mul_zero, zero_mul]

def chiralRegionVacuumRelativeData (O : Set ℝ) (hO : IsOpen O) (hne : O.Nonempty)
    (hdisj : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ Disjoint O U) (f : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace where
  M := chiralRegionVN O
  phi := chiralVacuum
  psi := chiralWeylState f
  norm_phi := vacuum_norm _
  norm_psi := chiralWeylState_norm f
  cyclic_phi := chiralRegionVN_vacuum_cyclic hO hne
  separating_phi := chiralRegionVN_vacuum_separating hdisj
  cyclic_psi := chiralRegionVN_weylState_cyclic hO hne f
  separating_psi := chiralRegionVN_weylState_separating hdisj f

def chiralRegionPairRelativeData (O : Set ℝ) (hO : IsOpen O) (hne : O.Nonempty)
    (hdisj : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ Disjoint O U) (f g : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace where
  M := chiralRegionVN O
  phi := chiralWeylState g
  psi := chiralWeylState f
  norm_phi := chiralWeylState_norm g
  norm_psi := chiralWeylState_norm f
  cyclic_phi := chiralRegionVN_weylState_cyclic hO hne g
  separating_phi := chiralRegionVN_weylState_separating hdisj g
  cyclic_psi := chiralRegionVN_weylState_cyclic hO hne f
  separating_psi := chiralRegionVN_weylState_separating hdisj f

def halfLineCutRelativeData (f : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionVacuumRelativeData (Ioi (0 : ℝ)) isOpen_Ioi ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩
    ⟨Iio (0 : ℝ), isOpen_Iio, ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩,
      Set.disjoint_left.mpr fun _ (h1 : (0 : ℝ) < _) (h2 : _ < (0 : ℝ)) => lt_asymm h1 h2⟩ f

def shiftedHalfLineCutRelativeData (a : ℝ) (f : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionVacuumRelativeData (Ioi a) isOpen_Ioi ⟨a + 1, show a < a + 1 by linarith⟩
    ⟨Iio a, isOpen_Iio, ⟨a - 1, show a - 1 < a by linarith⟩,
      Set.disjoint_left.mpr fun _ (h1 : a < _) (h2 : _ < a) => lt_asymm h1 h2⟩ f

def leftHalfLineCutRelativeData (a : ℝ) (f : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionVacuumRelativeData (Iio a) isOpen_Iio ⟨a - 1, show a - 1 < a by linarith⟩
    ⟨Ioi a, isOpen_Ioi, ⟨a + 1, show a < a + 1 by linarith⟩,
      Set.disjoint_left.mpr fun _ (h1 : _ < a) (h2 : a < _) => lt_asymm h1 h2⟩ f

end LocalAlgebrasAndRelativeData

section MainHalfLineStatements

theorem chiralOneParticleMap_im_inner (f g : ChiralTestFn) :
    (inner ℂ (chiralOneParticleMap f) (chiralOneParticleMap g)).im =
      (1 / 2) * ∫ x : ℝ, f x * deriv (g : ℝ → ℝ) x := by
  sorry

theorem chiralCurrent_coherent_expectation (f g : ChiralTestFn) :
    HasDerivAt
      (fun t : ℝ => inner ℂ (chiralWeylState f)
        (((segalUnitaryGroup (chiralOneParticleMap g)).U t).toClm (chiralWeylState f)))
      (Complex.I * ((∫ x : ℝ, (-deriv (f : ℝ → ℝ) x) * g x : ℝ) : ℂ)) 0 := by
  sorry

theorem chiralCoherent_totalEnergy_eq (f : ChiralTestFn) :
    HasDerivAt
      (fun a : ℝ => inner ℂ (chiralWeylState f)
        (chiralMobiusFockEquiv (translationSL2R a) (chiralWeylState f)))
      (Complex.I * ((∫ x : ℝ, chiralEnergyDensity f x : ℝ) : ℂ)) 0 := by
  sorry

theorem chiralRegionVN_isotony {O₁ O₂ : Set ℝ} (h : O₁ ⊆ O₂) :
    chiralRegionVN O₁ ≤ chiralRegionVN O₂ := by
  sorry

theorem chiralRegionVN_locality {O₁ O₂ : Set ℝ} (h : Disjoint O₁ O₂)
    {A B : ChiralFockSpace →L[ℂ] ChiralFockSpace}
    (hA : A ∈ chiralRegionVN O₁) (hB : B ∈ chiralRegionVN O₂) :
    Commute A B := by
  sorry

theorem chiralMobiusOneParticle_mul (M₁ M₂ : SL2R) (ψ : ChiralOneParticleSpace) :
    chiralMobiusOneParticle (M₁ * M₂) ψ =
      chiralMobiusOneParticle M₁ (chiralMobiusOneParticle M₂ ψ) := by
  sorry

theorem chiralMobiusOneParticle_one (ψ : ChiralOneParticleSpace) :
    chiralMobiusOneParticle 1 ψ = ψ := by
  sorry

theorem chiralMobiusOneParticle_intertwines (M : SL2R) (f g : ChiralTestFn)
    (hpole : ∀ y ∈ tsupport (f : ℝ → ℝ), M.val 1 0 * y + M.val 1 1 ≠ 0)
    (hgsupp : ∀ x ∈ Function.support (g : ℝ → ℝ),
      ∃ y ∈ tsupport (f : ℝ → ℝ), x = mobiusReal M y)
    (hgval : ∀ y ∈ tsupport (f : ℝ → ℝ), g (mobiusReal M y) = f y) :
    chiralMobiusOneParticle M (chiralOneParticleMap f) = chiralOneParticleMap g := by
  sorry

theorem chiralRegionVN_mobius_covariance (M : SL2R) (O : Set ℝ)
    (hpole : ∀ y ∈ O, M.val 1 0 * y + M.val 1 1 ≠ 0) :
    conjVonNeumannAlgebra (chiralMobiusFockEquiv M) (chiralRegionVN O) =
      chiralRegionVN (mobiusReal M '' O) := by
  sorry

theorem chiralRegionVN_remove_point (O : Set ℝ) (x₀ : ℝ) :
    chiralRegionVN (O \ {x₀}) = chiralRegionVN O := by
  sorry

theorem halfLine_bisognano_wichmann :
    ∃ S : StandardModularData ChiralFockSpace,
      S.M = chiralRegionVN (Ioi (0 : ℝ)) ∧
      S.xi = chiralVacuum ∧
      (∀ (t : ℝ) (x : ChiralFockSpace),
        S.D.unitary t x =
          chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t)) x) ∧
      (∀ x : ChiralFockSpace, S.J x = chiralReflectionFock.toFun x) := by
  sorry

theorem halfLine_haag_duality :
    ((chiralRegionVN (Ioi (0 : ℝ))).commutant : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) =
      (chiralRegionVN (Iio (0 : ℝ)) : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) := by
  sorry

theorem halfLine_vacuum_kms_2pi {a b : ChiralFockSpace →L[ℂ] ChiralFockSpace}
    (ha : a ∈ chiralRegionVN (Ioi (0 : ℝ))) (hb : b ∈ chiralRegionVN (Ioi (0 : ℝ))) :
    ∃ F : ℂ → ℂ,
      ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi} ∧
      (∀ z : ℂ, 0 < z.im → z.im < 2 * Real.pi → DifferentiableAt ℂ F z) ∧
      (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 2 * Real.pi → ‖F z‖ ≤ C) ∧
      (∀ s : ℝ, F (s : ℂ) =
        inner ℂ chiralVacuum
          ((a * ((chiralMobiusFockEquiv (dilationSL2R s)).conjStarAlgEquiv b)) chiralVacuum)) ∧
      (∀ s : ℝ, F ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        inner ℂ chiralVacuum
          ((((chiralMobiusFockEquiv (dilationSL2R s)).conjStarAlgEquiv b) * a) chiralVacuum)) := by
  sorry

theorem halfLine_coherent_arakiRelativeEntropy (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ)) :
    chiralWeylUnitary f ∈ chiralRegionVN (Ioi (0 : ℝ)) ∧
    0 ≤ chiralHalfLineModularEnergy 0 f ∧
    arakiRelativeEntropy (halfLineCutRelativeData f) =
      ENNReal.ofReal (2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (halfLineCutRelativeData f) < ⊤ ∧
    (arakiRelativeEntropy (halfLineCutRelativeData f) = 0 ↔ f = 0) := by
  sorry

theorem halfLine_cut_coherent_arakiRelativeEntropy (f : ChiralTestFn) :
    0 ≤ chiralHalfLineModularEnergy 0 f ∧
    arakiRelativeEntropy (halfLineCutRelativeData f) =
      ENNReal.ofReal (2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (halfLineCutRelativeData f) < ⊤ ∧
    (arakiRelativeEntropy (halfLineCutRelativeData f) = 0 ↔
      ∀ x ∈ Ioi (0 : ℝ), deriv (f : ℝ → ℝ) x = 0) := by
  sorry

theorem shiftedHalfLine_cut_coherent_arakiRelativeEntropy (a : ℝ) (f : ChiralTestFn) :
    0 ≤ chiralHalfLineModularEnergy a f ∧
    arakiRelativeEntropy (shiftedHalfLineCutRelativeData a f) =
      ENNReal.ofReal (chiralHalfLineModularEnergy a f) ∧
    arakiRelativeEntropy (shiftedHalfLineCutRelativeData a f) < ⊤ ∧
    (arakiRelativeEntropy (shiftedHalfLineCutRelativeData a f) = 0 ↔
      ∀ x ∈ Ioi a, deriv (f : ℝ → ℝ) x = 0) := by
  sorry

theorem leftHalfLine_cut_coherent_arakiRelativeEntropy (a : ℝ) (f : ChiralTestFn) :
    0 ≤ chiralLeftHalfLineModularEnergy a f ∧
    arakiRelativeEntropy (leftHalfLineCutRelativeData a f) =
      ENNReal.ofReal (chiralLeftHalfLineModularEnergy a f) ∧
    arakiRelativeEntropy (leftHalfLineCutRelativeData a f) < ⊤ ∧
    (arakiRelativeEntropy (leftHalfLineCutRelativeData a f) = 0 ↔
      ∀ x ∈ Iio a, deriv (f : ℝ → ℝ) x = 0) := by
  sorry

theorem shiftedHalfLine_qnec_derivatives (f : ChiralTestFn) (a : ℝ) :
    HasDerivAt (fun s : ℝ => (arakiRelativeEntropy (shiftedHalfLineCutRelativeData s f)).toReal)
      (-2 * Real.pi * ∫ x in Ioi a, chiralEnergyDensity f x) a ∧
    HasDerivAt (fun s : ℝ => -2 * Real.pi * ∫ x in Ioi s, chiralEnergyDensity f x)
      (2 * Real.pi * chiralEnergyDensity f a) a ∧
    0 ≤ 2 * Real.pi * chiralEnergyDensity f a := by
  sorry

theorem halfLine_coherent_nonzero_witness :
    ∃ f : ChiralTestFn,
      HasCompactSupport (f : ℝ → ℝ) ∧
      tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ) ∧
      0 < arakiRelativeEntropy (halfLineCutRelativeData f) ∧
      arakiRelativeEntropy (halfLineCutRelativeData f) < ⊤ := by
  sorry

theorem leftHalfLine_excitation_zero_right_araki_witness :
    ∃ f : ChiralTestFn,
      HasCompactSupport (f : ℝ → ℝ) ∧
      tsupport (f : ℝ → ℝ) ⊆ Iio (0 : ℝ) ∧
      chiralOneParticleMap f ≠ 0 ∧
      arakiRelativeEntropy (halfLineCutRelativeData f) = 0 ∧
      0 < arakiRelativeEntropy (leftHalfLineCutRelativeData 0 f) ∧
      arakiRelativeEntropy (leftHalfLineCutRelativeData 0 f) < ⊤ := by
  sorry

end MainHalfLineStatements

assert_pure_kernel chiralMomentumMeasure
assert_pure_kernel chiralVacuum
assert_pure_kernel toComplexSchwartz1D
assert_pure_kernel chiralMomentumFn
assert_pure_kernel chiralOneParticleMap
assert_pure_kernel chiralEnergyDensity
assert_pure_kernel chiralHalfLineModularEnergy
assert_pure_kernel chiralLeftHalfLineModularEnergy
assert_pure_kernel dilationSL2R
assert_pure_kernel translationSL2R
assert_pure_kernel mobiusReal
assert_pure_kernel chiralKernelVec
assert_pure_kernel chiralMobiusOneParticle
assert_pure_kernel chiralMobiusFockEquiv
assert_pure_kernel chiralDilationOneParticle
assert_pure_kernel chiralTranslationOneParticle
assert_pure_kernel chiralReflectionOneParticle
assert_pure_kernel chiralReflectionFock
assert_pure_kernel chiralRegionOneParticle
assert_pure_kernel chiralRegionAlg
assert_pure_kernel chiralRegionVN
assert_pure_kernel chiralWeylUnitary
assert_pure_kernel chiralWeylState
assert_pure_kernel chiralRegionVacuumRelativeData
assert_pure_kernel chiralRegionPairRelativeData
assert_pure_kernel halfLineCutRelativeData
assert_pure_kernel shiftedHalfLineCutRelativeData
assert_pure_kernel leftHalfLineCutRelativeData

end

end PhysProof.Physics.QFT.ChiralCurrentHalfLine
