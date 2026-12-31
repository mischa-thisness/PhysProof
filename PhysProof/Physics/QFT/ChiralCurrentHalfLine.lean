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

private def derivSchwartz1D (f : ChiralTestFn) : ChiralTestFn :=
  SchwartzMap.derivCLM ℝ ℝ f

private theorem derivSchwartz1D_apply (f : ChiralTestFn) (x : ℝ) :
    derivSchwartz1D f x = deriv (f : ℝ → ℝ) x :=
  SchwartzMap.derivCLM_apply ℝ f x

private theorem toComplexSchwartz1D_deriv (f : ChiralTestFn) :
    toComplexSchwartz1D (derivSchwartz1D f) =
      LineDeriv.lineDerivOp (1 : ℝ) (toComplexSchwartz1D f) := by
  ext x
  rw [toComplexSchwartz1D_apply, derivSchwartz1D_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfd : HasFDerivAt (Complex.ofRealCLM ∘ (f : ℝ → ℝ))
      (Complex.ofRealCLM.comp (fderiv ℝ (f : ℝ → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt
  change Complex.ofRealCLM (deriv (f : ℝ → ℝ) x) =
    fderiv ℝ (Complex.ofRealCLM ∘ (f : ℝ → ℝ)) x 1
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, f.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
  simp

private theorem chiralMomentumFn_deriv (f : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn (derivSchwartz1D f) ξ =
      -((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * chiralMomentumFn f ξ := by
  unfold chiralMomentumFn
  rw [toComplexSchwartz1D_deriv, SchwartzMap.fourierInv_lineDerivOp_eq]
  have htg : Function.HasTemperateGrowth (fun x : ℝ => x) := by fun_prop
  simp only [smul_apply, RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul]
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  simp only [Complex.real_smul]
  push_cast
  ring

private theorem chiralMomentumFn_neg (f : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn f (-ξ) = starRingEnd ℂ (chiralMomentumFn f ξ) := by
  unfold chiralMomentumFn
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.fourierInv_eq', ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply,
    map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast
  ring

private theorem integral_Ioi_of_even {h : ℝ → ℝ} (hh : Integrable h volume)
    (heven : ∀ ξ : ℝ, h (-ξ) = h ξ) :
    ∫ ξ in Ioi (0 : ℝ), h ξ = (1 / 2) * ∫ ξ : ℝ, h ξ := by
  have hsplit : ∫ ξ : ℝ, h ξ = (∫ ξ in Iic (0 : ℝ), h ξ) + (∫ ξ in Ioi (0 : ℝ), h ξ) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hh.integrableOn hh.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ ξ in Iic (0 : ℝ), h ξ = ∫ ξ in Ioi (0 : ℝ), h ξ := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    by_cases hξ : 0 < ξ
    · have h1 : -ξ ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hξ
      have h2 : ξ ∈ Ioi (0 : ℝ) := hξ
      rw [indicator_of_mem h1, indicator_of_mem h2, heven ξ]
    · have h1 : -ξ ∉ Iio (0 : ℝ) := fun hm => hξ (neg_lt_zero.mp hm)
      have h2 : ξ ∉ Ioi (0 : ℝ) := hξ
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  linarith

private theorem integrable_schwartz_mul (f g : ChiralTestFn) :
    Integrable (fun x : ℝ => f x * g x) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  refine (g.integrable.norm.const_mul (max C 0)).mono'
    (f.continuous.mul g.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hf : ‖f x‖ ≤ max C 0 := by
    have h := hC x
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)

private theorem integral_mul_deriv_eq_neg_integral_deriv_mul (f g : ChiralTestFn) :
    ∫ x : ℝ, f x * deriv (g : ℝ → ℝ) x = ∫ x : ℝ, (-deriv (f : ℝ → ℝ) x) * g x := by
  have h1 : Integrable (fun x : ℝ => f x * deriv (g : ℝ → ℝ) x) volume := by
    simpa only [derivSchwartz1D_apply] using integrable_schwartz_mul f (derivSchwartz1D g)
  have h2 : Integrable (fun x : ℝ => deriv (f : ℝ → ℝ) x * g x) volume := by
    simpa only [derivSchwartz1D_apply] using integrable_schwartz_mul (derivSchwartz1D f) g
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f t * g t)
      (deriv (f : ℝ → ℝ) x * g x + f x * deriv (g : ℝ → ℝ) x) x := fun x =>
    f.differentiableAt.hasDerivAt.mul g.differentiableAt.hasDerivAt
  have hzero_lim (F : Filter ℝ) (hF : Tendsto (fun x : ℝ => |x|) F atTop) :
      Tendsto (fun x : ℝ => f x * g x) F (𝓝 0) := by
    obtain ⟨Cf, hCf⟩ := f.decay' 1 0
    obtain ⟨Cg, hCg⟩ := g.decay' 0 0
    let M : ℝ := max Cf 0 * max Cg 0
    have hbound : ∀ᶠ x in F, ‖f x * g x‖ ≤ M / |x| := by
      filter_upwards [(tendsto_atTop.mp hF) 1] with x hx
      have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
      have hfx : |x| * ‖f x‖ ≤ max Cf 0 := by
        have h := hCf x
        rw [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      have hgx : ‖g x‖ ≤ max Cg 0 := by
        have h := hCg x
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      rw [norm_mul, le_div_iff₀ hxpos]
      calc ‖f x‖ * ‖g x‖ * |x| = (|x| * ‖f x‖) * ‖g x‖ := by ring
        _ ≤ max Cf 0 * max Cg 0 := mul_le_mul hfx hgx (norm_nonneg _) (le_max_right _ _)
    have hdiv0 : Tendsto (fun x : ℝ => M / |x|) F (𝓝 0) :=
      tendsto_const_nhds.div_atTop hF
    refine squeeze_zero_norm' hbound hdiv0
  have htop : Tendsto (fun x : ℝ => f x * g x) atTop (𝓝 0) :=
    hzero_lim atTop (tendsto_abs_atTop_atTop)
  have hbot : Tendsto (fun x : ℝ => f x * g x) atBot (𝓝 0) :=
    hzero_lim atBot (tendsto_abs_atBot_atTop)
  have hint0 := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (h2.add h1) hbot htop
  rw [sub_self, integral_add h2 h1] at hint0
  have hneg : ∫ x : ℝ, (-deriv (f : ℝ → ℝ) x) * g x = -(∫ x : ℝ, deriv (f : ℝ → ℝ) x * g x) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  linarith

theorem chiralOneParticleMap_im_inner (f g : ChiralTestFn) :
    (inner ℂ (chiralOneParticleMap f) (chiralOneParticleMap g)).im =
      (1 / 2) * ∫ x : ℝ, f x * deriv (g : ℝ → ℝ) x := by
  rw [chiralOneParticle_inner_eq]
  have hcoe1 : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
      (chiralOneParticleMap f : ℝ → ℂ) ξ = chiralMomentumFn f ξ :=
    ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn f)
  have hcoe2 : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
      (chiralOneParticleMap g : ℝ → ℂ) ξ = chiralMomentumFn g ξ :=
    ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn g)
  have hint_full : Integrable (fun ξ : ℝ =>
      inner ℂ (chiralMomentumFn f ξ) (chiralMomentumFn (derivSchwartz1D g) ξ)) volume := by
    let φ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D f)
    let ψ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D (derivSchwartz1D g))
    obtain ⟨C, hC⟩ := φ.decay' 0 0
    refine (ψ.integrable.norm.const_mul (max C 0)).mono'
      (φ.continuous.inner ψ.continuous).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have hφ : ‖φ ξ‖ ≤ max C 0 := by
      have h := hC ξ
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    change ‖inner ℂ (φ ξ) (ψ ξ)‖ ≤ max C 0 * ‖ψ ξ‖
    exact (norm_inner_le_norm (φ ξ) (ψ ξ)).trans (mul_le_mul_of_nonneg_right hφ (norm_nonneg _))
  have hcongr : ∫ ξ in Ioi (0 : ℝ),
      ((2 * Real.pi * ξ : ℝ) : ℂ) *
        (starRingEnd ℂ ((chiralOneParticleMap f : ℝ → ℂ) ξ) * (chiralOneParticleMap g : ℝ → ℂ) ξ) =
      Complex.I * ∫ ξ in Ioi (0 : ℝ),
        inner ℂ (chiralMomentumFn f ξ) (chiralMomentumFn (derivSchwartz1D g) ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hcoe1, hcoe2] with ξ h1 h2
    rw [h1, h2, chiralMomentumFn_deriv g ξ, RCLike.inner_apply]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((2 * Real.pi * ξ : ℝ) : ℂ) *
      starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn g ξ * hI2
  rw [hcongr, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  have hre_comm : (∫ ξ in Ioi (0 : ℝ),
      inner ℂ (chiralMomentumFn f ξ) (chiralMomentumFn (derivSchwartz1D g) ξ)).re =
      ∫ ξ in Ioi (0 : ℝ),
        (inner ℂ (chiralMomentumFn f ξ) (chiralMomentumFn (derivSchwartz1D g) ξ)).re := by
    simpa only [Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm hint_full.integrableOn).symm
  rw [hre_comm]
  have heven : ∀ ξ : ℝ,
      (inner ℂ (chiralMomentumFn f (-ξ)) (chiralMomentumFn (derivSchwartz1D g) (-ξ))).re =
      (inner ℂ (chiralMomentumFn f ξ) (chiralMomentumFn (derivSchwartz1D g) ξ)).re := by
    intro ξ
    rw [chiralMomentumFn_neg f ξ, chiralMomentumFn_neg (derivSchwartz1D g) ξ]
    simp only [RCLike.inner_apply, starRingEnd_self_apply]
    rw [← Complex.conj_re (chiralMomentumFn (derivSchwartz1D g) ξ *
      starRingEnd ℂ (chiralMomentumFn f ξ)), map_mul, starRingEnd_self_apply]
  have hre_int : Integrable (fun ξ : ℝ =>
      (inner ℂ (chiralMomentumFn f ξ) (chiralMomentumFn (derivSchwartz1D g) ξ)).re) volume :=
    Complex.reCLM.integrable_comp hint_full
  rw [integral_Ioi_of_even hre_int heven]
  have hre_full : ∫ ξ : ℝ,
      (inner ℂ (chiralMomentumFn f ξ) (chiralMomentumFn (derivSchwartz1D g) ξ)).re =
      (∫ ξ : ℝ, inner ℂ (chiralMomentumFn f ξ) (chiralMomentumFn (derivSchwartz1D g) ξ)).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_full)
  rw [hre_full]
  have hpl := SchwartzMap.integral_inner_fourierInv_fourierInv
    (toComplexSchwartz1D f) (toComplexSchwartz1D (derivSchwartz1D g))
  change (1 / 2) * (∫ ξ : ℝ, inner ℂ (fourierInv (toComplexSchwartz1D f) ξ)
      (fourierInv (toComplexSchwartz1D (derivSchwartz1D g)) ξ)).re = _
  rw [hpl]
  congr 1
  have hreal : ∫ x : ℝ, inner ℂ (toComplexSchwartz1D f x)
      (toComplexSchwartz1D (derivSchwartz1D g) x) =
      ((∫ x : ℝ, f x * deriv (g : ℝ → ℝ) x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [toComplexSchwartz1D_apply, toComplexSchwartz1D_apply, derivSchwartz1D_apply,
      RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [hreal, Complex.ofReal_re]

private theorem chiralOneParticleMap_neg (f : ChiralTestFn) :
    chiralOneParticleMap (-f) = -chiralOneParticleMap f := by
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

private theorem chiralWeylUnitary_star (f : ChiralTestFn) :
    star (chiralWeylUnitary f) = chiralWeylUnitary (-f) := by
  unfold chiralWeylUnitary
  rw [segalUnitaryGroup_star]
  let L : ChiralFockSpace →L[ℂ] ChiralFockSpace :=
    ((segalUnitaryGroup (chiralOneParticleMap f)).U (-1)).toClm
  let R : ChiralFockSpace →L[ℂ] ChiralFockSpace :=
    ((segalUnitaryGroup (chiralOneParticleMap (-f))).U 1).toClm
  apply ContinuousLinearMap.ext
  intro x
  refine dense_span_expVec_chiral.induction ?_ (isClosed_eq L.continuous R.continuous) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    change ((segalUnitaryGroup (chiralOneParticleMap f)).U (-1)).toClm (expVec w) =
      ((segalUnitaryGroup (chiralOneParticleMap (-f))).U 1).toClm (expVec w)
    rw [chiralOneParticleMap_neg, segalUnitaryGroup_expVec, segalUnitaryGroup_expVec]
    simp only [norm_neg, inner_neg_left, smul_neg, neg_smul, Complex.ofReal_neg,
      Complex.ofReal_one, neg_sq, mul_neg, neg_mul, mul_one]
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, ih]

theorem chiralCurrent_coherent_expectation (f g : ChiralTestFn) :
    HasDerivAt
      (fun t : ℝ => inner ℂ (chiralWeylState f)
        (((segalUnitaryGroup (chiralOneParticleMap g)).U t).toClm (chiralWeylState f)))
      (Complex.I * ((∫ x : ℝ, (-deriv (f : ℝ → ℝ) x) * g x : ℝ) : ℂ)) 0 := by
  let u : ChiralOneParticleSpace := chiralOneParticleMap f
  let v : ChiralOneParticleSpace := chiralOneParticleMap g
  have hfn : (fun t : ℝ => inner ℂ (chiralWeylState f)
      (((segalUnitaryGroup v).U t).toClm (chiralWeylState f))) =
      fun t : ℝ => Complex.exp (Complex.I * (((2 * (inner ℂ u v).im : ℝ) : ℂ) * (t : ℂ))) *
        Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    funext t
    change inner ℂ (chiralWeylUnitary f chiralVacuum)
      (((segalUnitaryGroup v).U t).toClm (chiralWeylUnitary f chiralVacuum)) = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change inner ℂ chiralVacuum
      ((star (chiralWeylUnitary f) * ((segalUnitaryGroup v).U t).toClm * chiralWeylUnitary f)
        chiralVacuum) = _
    have hstar_neg : chiralWeylUnitary f = star (chiralWeylUnitary (-f)) := by
      rw [← chiralWeylUnitary_star f, star_star]
    rw [chiralWeylUnitary_star f, hstar_neg]
    unfold chiralWeylUnitary
    rw [segalUnitaryGroup_conj_weyl_chiral (chiralOneParticleMap (-f)) v 1 t]
    change inner ℂ chiralVacuum
      (Complex.exp (Complex.I * ↑(-2 * 1 * t * (inner ℂ (chiralOneParticleMap (-f)) v).im)) •
        ((segalUnitaryGroup v).U t).toClm chiralVacuum) = _
    rw [inner_smul_right, chiralOneParticleMap_neg f, inner_neg_left, Complex.neg_im]
    have hvac : inner ℂ chiralVacuum (((segalUnitaryGroup v).U t).toClm chiralVacuum) =
        Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
      unfold chiralVacuum
      rw [← expVec_zero, segalUnitaryGroup_expVec v 0 t, inner_smul_right, inner_expVec,
        inner_zero_left, Complex.exp_zero, mul_one, inner_zero_right, mul_zero, add_zero]
      congr 1
      push_cast
      ring
    rw [hvac]
    congr 2
    push_cast
    ring
  rw [hfn]
  have hofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * (((2 * (inner ℂ u v).im : ℝ) : ℂ) * (t : ℂ))))
      (Complex.exp 0 * (Complex.I * ((2 * (inner ℂ u v).im : ℝ) : ℂ))) 0 := by
    have harg : HasDerivAt
        (fun t : ℝ => Complex.I * (((2 * (inner ℂ u v).im : ℝ) : ℂ) * (t : ℂ)))
        (Complex.I * ((2 * (inner ℂ u v).im : ℝ) : ℂ)) 0 := by
      simpa only [mul_one] using
        ((hofReal.const_mul ((2 * (inner ℂ u v).im : ℝ) : ℂ)).const_mul Complex.I)
    simpa only [Complex.ofReal_zero, mul_zero] using harg.cexp
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2))
      (0 : ℂ) 0 := by
    have hsqR : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
    have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (0 : ℂ) 0 := by
      simpa only [Complex.ofReal_pow, Complex.ofReal_zero] using hsqR.ofReal_comp
    have harg : HasDerivAt (fun t : ℝ => -((‖v‖ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) (0 : ℂ) 0 := by
      simpa only [mul_zero] using hsq.const_mul (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ))
    simpa only [mul_zero] using harg.cexp
  refine (h1.mul h2).congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Complex.exp_zero,
    one_mul, mul_one, add_zero]
  dsimp only [u, v]
  rw [chiralOneParticleMap_im_inner f g, integral_mul_deriv_eq_neg_integral_deriv_mul f g]
  congr 1
  push_cast
  ring

private theorem chiralTranslationOneParticle_coeFn (a : ℝ) (ψ : ChiralOneParticleSpace) :
    (chiralTranslationOneParticle a ψ : ℝ → ℂ) =ᵐ[chiralMomentumMeasure]
      fun ξ => Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * (ψ : ℝ → ℂ) ξ := by
  have hmul_mem (φ : ChiralOneParticleSpace) :
      MemLp (fun ξ : ℝ => Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) *
        (φ : ℝ → ℂ) ξ) 2 chiralMomentumMeasure := by
    have hcont : Continuous (fun ξ : ℝ => Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℝ => Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * (φ : ℝ → ℂ) ξ)
        chiralMomentumMeasure :=
      hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)).congr
      (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let M : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace :=
    LinearMap.mkContinuous
      { toFun := fun φ => (hmul_mem φ).toLp _
        map_add' := fun φ₁ φ₂ => by
          apply Lp.ext
          filter_upwards [(hmul_mem (φ₁ + φ₂)).coeFn_toLp, (hmul_mem φ₁).coeFn_toLp,
            (hmul_mem φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂,
            Lp.coeFn_add ((hmul_mem φ₁).toLp _) ((hmul_mem φ₂).toLp _)] with ξ h12 h1 h2 ha1 ha2
          rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply]
          ring
        map_smul' := fun c φ => by
          apply Lp.ext
          filter_upwards [(hmul_mem (c • φ)).coeFn_toLp, (hmul_mem φ).coeFn_toLp,
            Lp.coeFn_smul c φ, Lp.coeFn_smul c ((hmul_mem φ).toLp _)] with ξ h1 h2 hs1 hs2
          dsimp only [RingHom.id_apply]
          rw [h1, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          ring }
      1
      (fun φ => by
        rw [one_mul]
        have hnorm : ‖(hmul_mem φ).toLp _‖ = ‖φ‖ := by
          have hsq : ‖(hmul_mem φ).toLp _‖ ^ 2 = ‖φ‖ ^ 2 := by
            have hc : inner ℂ ((hmul_mem φ).toLp _) ((hmul_mem φ).toLp _) = inner ℂ φ φ := by
              rw [chiralOneParticle_inner_eq, chiralOneParticle_inner_eq]
              refine integral_congr_ae ?_
              filter_upwards [ae_Ioi_of_ae_chiralMomentum (hmul_mem φ).coeFn_toLp] with ξ hξ
              rw [hξ, map_mul, ← Complex.exp_conj]
              simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
              have hprod : Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * -Complex.I) *
                  Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) = 1 := by
                rw [← Complex.exp_add]
                have h0 : ((2 * Real.pi * a * ξ : ℝ) : ℂ) * -Complex.I +
                    ((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I = 0 := by ring
                rw [h0, Complex.exp_zero]
              calc ((2 * Real.pi * ξ : ℝ) : ℂ) *
                    (Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * -Complex.I) *
                      starRingEnd ℂ ((φ : ℝ → ℂ) ξ) *
                      (Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * (φ : ℝ → ℂ) ξ))
                  = ((2 * Real.pi * ξ : ℝ) : ℂ) *
                      ((Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * -Complex.I) *
                        Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I)) *
                        (starRingEnd ℂ ((φ : ℝ → ℂ) ξ) * (φ : ℝ → ℂ) ξ)) := by ring
                _ = ((2 * Real.pi * ξ : ℝ) : ℂ) * (starRingEnd ℂ ((φ : ℝ → ℂ) ξ) * (φ : ℝ → ℂ) ξ) := by
                    rw [hprod, one_mul]
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hc
            exact_mod_cast hc
          nlinarith [norm_nonneg ((hmul_mem φ).toLp _), norm_nonneg φ]
        exact hnorm.le)
  have heq : (chiralTranslationOneParticle a).toLinearIsometry.toContinuousLinearMap = M := by
    apply ContinuousLinearMap.ext
    intro φ
    refine dense_span_chiralKernelVec.induction ?_
      (isClosed_eq (chiralTranslationOneParticle a).continuous M.continuous) φ
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change chiralMobiusCLM (translationSL2R a) (chiralKernelVec w) = M (chiralKernelVec w)
      rw [chiralMobiusCLM_kernelVec]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (mobiusKernelWeight (translationSL2R a) w)
          (chiralKernelVec (mobiusKernelPoint (translationSL2R a) w)),
        (chiralKernelFn_memLp (mobiusKernelPoint (translationSL2R a) w)).coeFn_toLp,
        (hmul_mem (chiralKernelVec w)).coeFn_toLp,
        (chiralKernelFn_memLp w).coeFn_toLp] with ξ hsm hk1 hm hk2
      rw [hsm, Pi.smul_apply]
      change mobiusKernelWeight (translationSL2R a) w •
          ((chiralKernelFn_memLp (mobiusKernelPoint (translationSL2R a) w)).toLp _ : ℝ → ℂ) ξ =
        ((hmul_mem (chiralKernelVec w)).toLp _ : ℝ → ℂ) ξ
      rw [hk1, hm]
      change mobiusKernelWeight (translationSL2R a) w •
          chiralKernelFn (mobiusKernelPoint (translationSL2R a) w) ξ =
        Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) *
          ((chiralKernelFn_memLp w).toLp _ : ℝ → ℂ) ξ
      rw [hk2, smul_eq_mul]
      have hden : mobiusKernelDenom (translationSL2R a) w = 1 := by
        unfold mobiusKernelDenom translationSL2R
        simp
      have hw : mobiusKernelWeight (translationSL2R a) w = 1 := by
        unfold mobiusKernelWeight
        rw [hden]
        simp
      have hp : (mobiusKernelPoint (translationSL2R a) w).val = w.val - (a : ℂ) := by
        change ((translationSL2R a).val 0 0 * w.val - (translationSL2R a).val 0 1) /
            mobiusKernelDenom (translationSL2R a) w = _
        rw [hden]
        unfold translationSL2R
        simp
      rw [hw, one_mul]
      unfold chiralKernelFn
      rw [hp, ← Complex.exp_add]
      congr 1
      simp only [map_sub, Complex.conj_ofReal]
      push_cast
      ring
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
    | smul c x _ ih => rw [map_smul, map_smul, ih]
  have hψ : chiralTranslationOneParticle a ψ = M ψ :=
    congrArg (fun T : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace => T ψ) heq
  rw [hψ]
  exact (hmul_mem ψ).coeFn_toLp

private theorem inner_chiralWeylState_secondQuantization
    (T : ChiralOneParticleSpace ≃ₗᵢ[ℂ] ChiralOneParticleSpace) (f : ChiralTestFn) :
    inner ℂ (chiralWeylState f) (secondQuantizationEquiv T (chiralWeylState f)) =
      Complex.exp (-(‖chiralOneParticleMap f‖ ^ 2 : ℂ) +
        inner ℂ (chiralOneParticleMap f) (T (chiralOneParticleMap f))) := by
  let u : ChiralOneParticleSpace := chiralOneParticleMap f
  have hstate : chiralWeylState f =
      Complex.exp (-((‖u‖ ^ 2 / 2 : ℝ) : ℂ)) • expVec (Complex.I • u) := by
    change ((segalUnitaryGroup u).U 1).toClm (vacuum ChiralOneParticleSpace) = _
    rw [← expVec_zero, segalUnitaryGroup_expVec u 0 1]
    simp only [Complex.ofReal_one, one_pow, mul_one, inner_zero_right, mul_zero, zero_add]
    congr 2
    push_cast
    ring
  rw [hstate, map_smul]
  have hsq : secondQuantizationEquiv T (expVec (Complex.I • u)) =
      expVec (Complex.I • T u) := by
    change secondQuantization ChiralOneParticleSpace T.toLinearIsometry (expVec (Complex.I • u)) = _
    rw [secondQuantization_expVec, map_smul]
    rfl
  rw [hsq, inner_smul_left, inner_smul_right, inner_expVec, inner_smul_left, inner_smul_right,
    Complex.conj_I, ← Complex.exp_conj]
  simp only [map_neg, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination -(inner ℂ u (T u)) * hI2

theorem chiralCoherent_totalEnergy_eq (f : ChiralTestFn) :
    HasDerivAt
      (fun a : ℝ => inner ℂ (chiralWeylState f)
        (chiralMobiusFockEquiv (translationSL2R a) (chiralWeylState f)))
      (Complex.I * ((∫ x : ℝ, chiralEnergyDensity f x : ℝ) : ℂ)) 0 := by
  let u : ChiralOneParticleSpace := chiralOneParticleMap f
  have hfn : (fun a : ℝ => inner ℂ (chiralWeylState f)
      (chiralMobiusFockEquiv (translationSL2R a) (chiralWeylState f))) =
      fun a : ℝ => Complex.exp (-(‖u‖ ^ 2 : ℂ) + inner ℂ u (chiralTranslationOneParticle a u)) := by
    funext a
    exact inner_chiralWeylState_secondQuantization (chiralTranslationOneParticle a) f
  rw [hfn]
  have hinner_eq : (fun a : ℝ => inner ℂ u (chiralTranslationOneParticle a u)) =
      fun a : ℝ => ∫ ξ in Ioi (0 : ℝ),
        ((2 * Real.pi * ξ : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) *
          ((‖chiralMomentumFn f ξ‖ ^ 2 : ℝ) : ℂ) := by
    funext a
    rw [chiralOneParticle_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae_Ioi_of_ae_chiralMomentum (chiralTranslationOneParticle_coeFn a u),
      ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn f)] with ξ ht hu
    rw [ht, hu]
    have hnormsq : starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn f ξ =
        ((‖chiralMomentumFn f ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((2 * Real.pi * ξ : ℝ) : ℂ) *
          (starRingEnd ℂ (chiralMomentumFn f ξ) *
            (Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * chiralMomentumFn f ξ))
        = ((2 * Real.pi * ξ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) *
            (starRingEnd ℂ (chiralMomentumFn f ξ) * chiralMomentumFn f ξ) := by ring
      _ = _ := by rw [hnormsq]
  have hbound_int : IntegrableOn
      (fun ξ : ℝ => (2 * Real.pi * ξ) ^ 2 * ‖chiralMomentumFn f ξ‖ ^ 2) (Ioi (0 : ℝ)) volume := by
    let ψ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D (derivSchwartz1D f))
    have hψ_sq : Integrable (fun ξ : ℝ => ‖ψ ξ‖ ^ 2) volume := by
      obtain ⟨C, hC⟩ := ψ.decay' 0 0
      refine (ψ.integrable.norm.const_mul (max C 0)).mono'
        (ψ.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      have hψ0 : ‖ψ ξ‖ ≤ max C 0 := by
        have h := hC ξ
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hψ0 (norm_nonneg _)
    refine hψ_sq.integrableOn.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    have hξpos : 0 < ξ := hξ
    change ‖chiralMomentumFn (derivSchwartz1D f) ξ‖ ^ 2 = _
    rw [chiralMomentumFn_deriv f ξ, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ξ), mul_pow]
  have hF0_int : IntegrableOn
      (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * 0 * ξ : ℝ) : ℂ) * Complex.I) *
        ((‖chiralMomentumFn f ξ‖ ^ 2 : ℝ) : ℂ)) (Ioi (0 : ℝ)) volume := by
    have hu2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    unfold chiralMomentumMeasure at hu2
    rw [integrable_withDensity_iff_integrable_smul' measurable_chiralWeight
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hu2
    have hu2C := Complex.ofRealCLM.integrable_comp hu2
    refine hu2C.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn f)] with ξ hξ huf
    have hξpos : 0 < ξ := hξ
    change (((ENNReal.ofReal (2 * Real.pi * ξ)).toReal * ‖(u : ℝ → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) = _
    rw [ENNReal.toReal_ofReal (by positivity), huf]
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_mul]
  let F : ℝ → ℝ → ℂ := fun a ξ =>
    ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) *
      ((‖chiralMomentumFn f ξ‖ ^ 2 : ℝ) : ℂ)
  let F' : ℝ → ℝ → ℂ := fun a ξ =>
    Complex.I * (((2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) *
      ((‖chiralMomentumFn f ξ‖ ^ 2 : ℝ) : ℂ)
  have hF0_int' : Integrable (F 0) (volume.restrict (Ioi (0 : ℝ))) := hF0_int
  have hF_deriv : HasDerivAt (fun a : ℝ => ∫ ξ in Ioi (0 : ℝ), F a ξ)
      (∫ ξ in Ioi (0 : ℝ), F' 0 ξ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Eventually.of_forall fun a => by
        have hcont : Continuous (F a) := by
          dsimp only [F]
          have hc : Continuous (chiralMomentumFn f) := (fourierInv (toComplexSchwartz1D f)).continuous
          fun_prop
        exact hcont.aestronglyMeasurable)
      hF0_int'
      (by
        have hcont : Continuous (F' 0) := by
          dsimp only [F']
          have hc : Continuous (chiralMomentumFn f) := (fourierInv (toComplexSchwartz1D f)).continuous
          fun_prop
        exact hcont.aestronglyMeasurable)
      (ae_of_all _ fun ξ a _ => by
        dsimp only [F']
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)])
      hbound_int
      (ae_of_all _ fun ξ a _ => by
        dsimp only [F, F']
        have harg : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I)
            (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) a := by
          have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t * ξ) (2 * Real.pi * ξ) a := by
            simpa only [mul_one] using ((hasDerivAt_id' a).const_mul (2 * Real.pi)).mul_const ξ
          exact hlin.ofReal_comp.mul_const Complex.I
        refine ((harg.cexp.const_mul ((2 * Real.pi * ξ : ℝ) : ℂ)).mul_const
          ((‖chiralMomentumFn f ξ‖ ^ 2 : ℝ) : ℂ)).congr_deriv ?_
        push_cast
        ring)).2
  have hval_energy : ∫ ξ in Ioi (0 : ℝ), F' 0 ξ =
      Complex.I * ((∫ x : ℝ, chiralEnergyDensity f x : ℝ) : ℂ) := by
    have hF0' : (fun ξ : ℝ => F' 0 ξ) = fun ξ =>
        Complex.I * ((((2 * Real.pi * ξ) ^ 2 * ‖chiralMomentumFn f ξ‖ ^ 2 : ℝ) : ℂ)) := by
      funext ξ
      dsimp only [F']
      simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
        Complex.ofReal_mul]
      ring
    rw [hF0', integral_const_mul, integral_complex_ofReal]
    congr 2
    let ψ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D (derivSchwartz1D f))
    have hψ_sq : Integrable (fun ξ : ℝ => ‖ψ ξ‖ ^ 2) volume := by
      obtain ⟨C, hC⟩ := ψ.decay' 0 0
      refine (ψ.integrable.norm.const_mul (max C 0)).mono'
        (ψ.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      have hψ0 : ‖ψ ξ‖ ≤ max C 0 := by
        have h := hC ξ
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hψ0 (norm_nonneg _)
    have hcongr_pos : ∫ ξ in Ioi (0 : ℝ), (2 * Real.pi * ξ) ^ 2 * ‖chiralMomentumFn f ξ‖ ^ 2 =
        ∫ ξ in Ioi (0 : ℝ), ‖ψ ξ‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
      have hξpos : 0 < ξ := hξ
      change _ = ‖chiralMomentumFn (derivSchwartz1D f) ξ‖ ^ 2
      rw [chiralMomentumFn_deriv f ξ, norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ξ), mul_pow]
      ring
    have heven : ∀ ξ : ℝ, ‖ψ (-ξ)‖ ^ 2 = ‖ψ ξ‖ ^ 2 := fun ξ => by
      change ‖chiralMomentumFn (derivSchwartz1D f) (-ξ)‖ ^ 2 =
        ‖chiralMomentumFn (derivSchwartz1D f) ξ‖ ^ 2
      rw [chiralMomentumFn_neg, RCLike.norm_conj]
    rw [hcongr_pos, integral_Ioi_of_even hψ_sq heven,
      SchwartzMap.integral_norm_sq_fourierInv (toComplexSchwartz1D (derivSchwartz1D f))]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [toComplexSchwartz1D_apply, derivSchwartz1D_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    rfl
  have hinner_fn : ∀ a : ℝ, inner ℂ u (chiralTranslationOneParticle a u) =
      ∫ ξ in Ioi (0 : ℝ), F a ξ := congrFun hinner_eq
  simp_rw [hinner_fn]
  have hcexp := ((hF_deriv.const_add (-(‖u‖ ^ 2 : ℂ))).cexp)
  refine hcexp.congr_deriv ?_
  have hzero_exp : -(‖u‖ ^ 2 : ℂ) + ∫ ξ in Ioi (0 : ℝ), F 0 ξ = 0 := by
    have h0eq : ∫ ξ in Ioi (0 : ℝ), F 0 ξ = inner ℂ u (chiralTranslationOneParticle 0 u) :=
      (congrFun hinner_eq 0).symm
    have ht0 : chiralTranslationOneParticle 0 u = u := by
      change chiralMobiusOneParticle (translationSL2R 0) u = u
      have h1 : translationSL2R 0 = 1 := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [translationSL2R]
      rw [h1]
      exact congrArg (fun T : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace => T u)
        chiralMobiusCLM_one
    rw [h0eq, ht0, inner_self_eq_norm_sq_to_K]
    simp
  rw [hzero_exp, Complex.exp_zero, one_mul, hval_energy]

theorem chiralRegionVN_isotony {O₁ O₂ : Set ℝ} (h : O₁ ⊆ O₂) :
    chiralRegionVN O₁ ≤ chiralRegionVN O₂ := by
  have hS : chiralRegionOneParticle O₁ ⊆ chiralRegionOneParticle O₂ := by
    rintro v ⟨f, hcs, hsupp, rfl⟩
    exact ⟨f, hcs, hsupp.trans h, rfl⟩
  have halg : (chiralRegionAlg O₁ : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) ⊆
      (chiralRegionAlg O₂ : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) := by
    have hle : chiralRegionAlg O₁ ≤ chiralRegionAlg O₂ := by
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
        (segalLocalAlgebra_closed _)
      rintro _ ⟨v, hv, t, rfl⟩
      exact segalLocalAlgebra_generator_mem v (hS hv) t
    exact hle
  intro A hA B hB
  exact hA B fun C hC => hB C (halg hC)

theorem chiralRegionVN_locality {O₁ O₂ : Set ℝ} (h : Disjoint O₁ O₂)
    {A B : ChiralFockSpace →L[ℂ] ChiralFockSpace}
    (hA : A ∈ chiralRegionVN O₁) (hB : B ∈ chiralRegionVN O₂) :
    Commute A B := by
  have hgen_comm : ∀ v₁ ∈ chiralRegionOneParticle O₁, ∀ t₁ : ℝ,
      ∀ v₂ ∈ chiralRegionOneParticle O₂, ∀ t₂ : ℝ,
        Commute (((segalUnitaryGroup v₁).U t₁).toClm) (((segalUnitaryGroup v₂).U t₂).toClm) := by
    rintro _ ⟨f₁, _, hf₁, rfl⟩ t₁ _ ⟨f₂, _, hf₂, rfl⟩ t₂
    have him0 : (inner ℂ (chiralOneParticleMap f₁) (chiralOneParticleMap f₂)).im = 0 := by
      rw [chiralOneParticleMap_im_inner f₁ f₂]
      have hprod0 : ∀ x : ℝ, f₁ x * deriv (f₂ : ℝ → ℝ) x = 0 := fun x => by
        by_cases hx : x ∈ tsupport (f₁ : ℝ → ℝ)
        · have hx2 : x ∉ tsupport (f₂ : ℝ → ℝ) := fun hm =>
            Set.disjoint_left.mp h (hf₁ hx) (hf₂ hm)
          have hzero_nhds : (f₂ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx2
          have hd0 : deriv (f₂ : ℝ → ℝ) x = 0 := by
            rw [hzero_nhds.deriv_eq]
            exact deriv_const x (0 : ℝ)
          rw [hd0, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      simp_rw [hprod0]
      simp
    change ((segalUnitaryGroup (chiralOneParticleMap f₁)).U t₁).toClm *
        ((segalUnitaryGroup (chiralOneParticleMap f₂)).U t₂).toClm =
      ((segalUnitaryGroup (chiralOneParticleMap f₂)).U t₂).toClm *
        ((segalUnitaryGroup (chiralOneParticleMap f₁)).U t₁).toClm
    rw [segalUnitaryGroup_mul_weyl_phase_generic dense_span_expVec_chiral _ _ t₁ t₂, him0]
    simp
  have hsub_alg1 : chiralRegionAlg O₁ ≤
      StarSubalgebra.centralizer ℂ (chiralRegionAlg O₂ : Set _) := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
      (isClosed_centralizer _)
    rintro _ ⟨v₁, hv₁, t₁, rfl⟩
    have hsub2 : chiralRegionAlg O₂ ≤
        StarSubalgebra.centralizer ℂ {((segalUnitaryGroup v₁).U t₁).toClm} := by
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
        (isClosed_centralizer _)
      rintro _ ⟨v₂, hv₂, t₂, rfl⟩ x hx
      rcases hx with hx | hx
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact (hgen_comm v₁ hv₁ t₁ v₂ hv₂ t₂).eq
      · rw [Set.mem_star, Set.mem_singleton_iff] at hx
        have hxeq : x = ((segalUnitaryGroup v₁).U (-t₁)).toClm := by
          have := congrArg star hx
          rw [star_star, segalUnitaryGroup_star] at this
          exact this
        rw [hxeq]
        exact (hgen_comm v₁ hv₁ (-t₁) v₂ hv₂ t₂).eq
    intro C hC
    rcases hC with hC | hC
    · exact (hsub2 hC _ (Or.inl (Set.mem_singleton _))).symm
    · rw [Set.mem_star] at hC
      have hstarC : C ∈ chiralRegionAlg O₂ := by
        simpa only [star_star] using star_mem hC
      exact (hsub2 hstarC _ (Or.inl (Set.mem_singleton _))).symm
  have hsub_vn1 : ∀ X ∈ chiralRegionVN O₁, ∀ C ∈ chiralRegionAlg O₂, C * X = X * C := by
    intro X hX C hC
    have hC_mem : C ∈ Set.centralizer (chiralRegionAlg O₁ : Set _) := fun D hD =>
      (hsub_alg1 hD C (Or.inl hC)).symm
    exact hX C hC_mem
  exact hB A (fun C hC => hsub_vn1 A hA C hC)

theorem chiralMobiusOneParticle_mul (M₁ M₂ : SL2R) (ψ : ChiralOneParticleSpace) :
    chiralMobiusOneParticle (M₁ * M₂) ψ =
      chiralMobiusOneParticle M₁ (chiralMobiusOneParticle M₂ ψ) :=
  congrArg (fun T : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace => T ψ)
    (chiralMobiusCLM_mul M₁ M₂)

theorem chiralMobiusOneParticle_one (ψ : ChiralOneParticleSpace) :
    chiralMobiusOneParticle 1 ψ = ψ :=
  congrArg (fun T : ChiralOneParticleSpace →L[ℂ] ChiralOneParticleSpace => T ψ)
    chiralMobiusCLM_one

private theorem chiralOneParticleMap_add (f g : ChiralTestFn) :
    chiralOneParticleMap (f + g) = chiralOneParticleMap f + chiralOneParticleMap g := by
  apply Lp.ext
  filter_upwards [chiralOneParticleMap_coeFn (f + g), chiralOneParticleMap_coeFn f,
    chiralOneParticleMap_coeFn g,
    Lp.coeFn_add (chiralOneParticleMap f) (chiralOneParticleMap g)] with ξ hfg hf hg hadd
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  have htc : toComplexSchwartz1D (f + g) = toComplexSchwartz1D f + toComplexSchwartz1D g := by
    ext x; simp [toComplexSchwartz1D_apply]
  change fourierInv (toComplexSchwartz1D (f + g)) ξ =
    fourierInv (toComplexSchwartz1D f) ξ + fourierInv (toComplexSchwartz1D g) ξ
  rw [htc, FourierTransform.fourierInv_add]
  rfl

private theorem chiralOneParticleMap_smul (c : ℝ) (f : ChiralTestFn) :
    chiralOneParticleMap (c • f) = (c : ℂ) • chiralOneParticleMap f := by
  apply Lp.ext
  filter_upwards [chiralOneParticleMap_coeFn (c • f), chiralOneParticleMap_coeFn f,
    Lp.coeFn_smul (c : ℂ) (chiralOneParticleMap f)] with ξ hcf hf hsm
  rw [hcf, hsm, Pi.smul_apply, hf]
  have htc : toComplexSchwartz1D (c • f) = (c : ℂ) • toComplexSchwartz1D f := by
    ext x; simp [toComplexSchwartz1D_apply]
  change fourierInv (toComplexSchwartz1D (c • f)) ξ =
    (c : ℂ) • fourierInv (toComplexSchwartz1D f) ξ
  rw [htc, FourierTransform.fourierInv_smul]
  rfl

private theorem chiralOneParticleMap_sub (f g : ChiralTestFn) :
    chiralOneParticleMap (f - g) = chiralOneParticleMap f - chiralOneParticleMap g := by
  rw [sub_eq_add_neg, chiralOneParticleMap_add, chiralOneParticleMap_neg, ← sub_eq_add_neg]

private theorem chiralOneParticleMap_sum {ι : Type*} (s : Finset ι) (F : ι → ChiralTestFn) :
    chiralOneParticleMap (∑ i ∈ s, F i) = ∑ i ∈ s, chiralOneParticleMap (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [chiralOneParticleMap_coeFn 0,
      Lp.coeFn_zero ℂ 2 chiralMomentumMeasure] with ξ h0 hz
    rw [h0, hz]
    have htc : toComplexSchwartz1D 0 = 0 := by ext x; simp [toComplexSchwartz1D_apply]
    change fourierInv (toComplexSchwartz1D 0) ξ = 0
    rw [htc, ← zero_smul ℂ (0 : SchwartzMap ℝ ℂ), FourierTransform.fourierInv_smul, zero_smul]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, chiralOneParticleMap_add, ih]

private def cauchyKernelSq (w : UpperHalfPoint) (x : ℝ) : ℂ :=
  ((w.val + (x : ℂ)) ^ 2)⁻¹

private theorem inner_chiralKernelVec_oneParticleMap (w : UpperHalfPoint) (f : ChiralTestFn) :
    2 * (Real.pi : ℂ) * inner ℂ (chiralKernelVec w) (chiralOneParticleMap f) =
      -(∫ x : ℝ, (f x : ℂ) * cauchyKernelSq w x) := by
  rw [chiralOneParticle_inner_eq]
  have hcoe1 : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
      (chiralKernelVec w : ℝ → ℂ) ξ = chiralKernelFn w ξ :=
    ae_Ioi_of_ae_chiralMomentum (chiralKernelFn_memLp w).coeFn_toLp
  have hcoe2 : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
      (chiralOneParticleMap f : ℝ → ℂ) ξ = chiralMomentumFn f ξ :=
    ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn f)
  have hcongr : ∫ ξ in Ioi (0 : ℝ),
      ((2 * Real.pi * ξ : ℝ) : ℂ) *
        (starRingEnd ℂ ((chiralKernelVec w : ℝ → ℂ) ξ) * (chiralOneParticleMap f : ℝ → ℂ) ξ) =
      ∫ ξ in Ioi (0 : ℝ), ∫ x : ℝ,
        ((2 * Real.pi * ξ : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (w.val + (x : ℂ))) * (f x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe1, hcoe2] with ξ h1 h2
    rw [h1, h2]
    unfold chiralKernelFn chiralMomentumFn
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
    rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
    have hexp : ((-2 * Real.pi * ξ : ℝ) : ℂ) * -Complex.I * w.val +
        ((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (w.val + (x : ℂ)) := by
      push_cast; ring
    rw [hexp]
    ring
  have hfub' : Integrable (Function.uncurry fun ξ x : ℝ =>
      ((2 * Real.pi * ξ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (w.val + (x : ℂ))) * (f x : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hcont : Continuous (Function.uncurry fun ξ x : ℝ =>
        ((2 * Real.pi * ξ : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (w.val + (x : ℂ))) *
          (f x : ℂ)) := by
      have hfcont : Continuous (fun x : ℝ => (f x : ℂ)) := Complex.continuous_ofReal.comp f.continuous
      fun_prop
    have hξ_int : IntegrableOn (fun ξ : ℝ => (2 * Real.pi * ξ) * Real.exp (-2 * Real.pi * w.val.im * ξ))
        (Ioi (0 : ℝ)) volume := by
      have hα : 0 < ((2 * Real.pi * w.val.im : ℝ) : ℂ).re := by
        rw [Complex.ofReal_re]; exact mul_pos (mul_pos two_pos Real.pi_pos) w.property
      have hC := (integral_Ioi_mul_exp_neg ((2 * Real.pi * w.val.im : ℝ) : ℂ) hα).1
      have hR := (Complex.reCLM.integrable_comp hC).const_mul (2 * Real.pi)
      refine hR.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
      simp only [Complex.reCLM_apply]
      rw [show -((2 * Real.pi * w.val.im : ℝ) : ℂ) * (ξ : ℂ) =
          ((-2 * Real.pi * w.val.im * ξ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hf_int : Integrable (f : ℝ → ℝ) (volume : Measure ℝ) :=
      SchwartzMap.integrable (μ := (volume : Measure ℝ)) f
    have hprod := hξ_int.mul_prod hf_int.norm
    have hpos_ae : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), 0 < p.1 := by
      have h1 : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))), 0 < ξ := ae_restrict_mem measurableSet_Ioi
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    refine hprod.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [hpos_ae] with p hp
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * p.1), Complex.norm_exp,
      Complex.norm_real]
    have hre : (((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I * (w.val + (p.2 : ℂ))).re =
        -2 * Real.pi * w.val.im * p.1 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
  rw [hcongr, integral_integral_swap hfub', ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  let α : ℂ := -(((2 * Real.pi : ℝ) : ℂ) * Complex.I * (w.val + (x : ℂ)))
  have hα : 0 < α.re := by
    have hre : α.re = 2 * Real.pi * w.val.im := by
      dsimp only [α]
      simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    exact mul_pos (mul_pos two_pos Real.pi_pos) w.property
  have hinner : ∫ ξ in Ioi (0 : ℝ),
      ((2 * Real.pi * ξ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (w.val + (x : ℂ))) * (f x : ℂ) =
      (2 * (Real.pi : ℂ)) * (f x : ℂ) *
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hexp : ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (w.val + (x : ℂ)) = -α * (ξ : ℂ) := by
      dsimp only [α]; push_cast; ring
    rw [hexp]
    push_cast
    ring
  rw [hinner]
  have hint := (integral_Ioi_mul_exp_neg α hα).2
  have hwx : w.val + (x : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
    linarith [w.property]
  have hαeq : α ^ 2 = -(4 * (Real.pi : ℂ) ^ 2 * (w.val + (x : ℂ)) ^ 2) := by
    dsimp only [α]
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (w.val + (x : ℂ)) ^ 2) * Complex.I_sq
  rw [hαeq] at hint
  have hval : 4 * (Real.pi : ℂ) ^ 2 * ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ)) =
      -cauchyKernelSq w x := by
    unfold cauchyKernelSq
    have hsqne : (w.val + (x : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hwx
    apply mul_right_cancel₀ hsqne
    rw [neg_mul, inv_mul_cancel₀ hsqne]
    linear_combination -hint
  calc 2 * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ)) * (f x : ℂ) *
          ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ)))
      = (f x : ℂ) * (4 * (Real.pi : ℂ) ^ 2 *
          ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ))) := by ring
    _ = (f x : ℂ) * (-cauchyKernelSq w x) := by rw [hval]
    _ = -((f x : ℂ) * cauchyKernelSq w x) := by ring

private theorem sl2r_inv_entries (M : SL2R) :
    M⁻¹.val 0 0 = M.val 1 1 ∧ M⁻¹.val 0 1 = -M.val 0 1 ∧
    M⁻¹.val 1 0 = -M.val 1 0 ∧ M⁻¹.val 1 1 = M.val 0 0 := by
  have hmul : M.val * !![M.val 1 1, -M.val 0 1; -M.val 1 0, M.val 0 0] = 1 := by
    have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
      have h := M.property; rwa [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hinv_eq : M⁻¹.val = !![M.val 1 1, -M.val 0 1; -M.val 1 0, M.val 0 0] := by
    have h1 : M⁻¹.val * M.val = 1 := by
      change (M⁻¹ * M).val = 1
      rw [inv_mul_cancel]; rfl
    calc M⁻¹.val = M⁻¹.val * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹.val * (M.val * !![M.val 1 1, -M.val 0 1; -M.val 1 0, M.val 0 0]) := by rw [hmul]
      _ = (M⁻¹.val * M.val) * !![M.val 1 1, -M.val 0 1; -M.val 1 0, M.val 0 0] := by
          rw [Matrix.mul_assoc]
      _ = !![M.val 1 1, -M.val 0 1; -M.val 1 0, M.val 0 0] := by rw [h1, Matrix.one_mul]
  rw [hinv_eq]
  simp

private theorem mobiusReal_inv_cancel (M : SL2R) (y : ℝ)
    (hy : M.val 1 0 * y + M.val 1 1 ≠ 0) :
    M⁻¹.val 1 0 * mobiusReal M y + M⁻¹.val 1 1 ≠ 0 ∧
    mobiusReal M⁻¹ (mobiusReal M y) = y := by
  obtain ⟨h00, h01, h10, h11⟩ := sl2r_inv_entries M
  have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
    have h := M.property; rwa [Matrix.det_fin_two] at h
  have hden : M⁻¹.val 1 0 * mobiusReal M y + M⁻¹.val 1 1 =
      (M.val 1 0 * y + M.val 1 1)⁻¹ := by
    rw [h10, h11]
    unfold mobiusReal
    field_simp [hy]
    linarith
  have hden_ne : M⁻¹.val 1 0 * mobiusReal M y + M⁻¹.val 1 1 ≠ 0 := by
    rw [hden]; exact inv_ne_zero hy
  refine ⟨hden_ne, ?_⟩
  unfold mobiusReal
  rw [h00, h01, h10, h11]
  have hnum : M.val 1 1 * ((M.val 0 0 * y + M.val 0 1) / (M.val 1 0 * y + M.val 1 1)) +
      -M.val 0 1 = y / (M.val 1 0 * y + M.val 1 1) := by
    rw [eq_div_iff hy, add_mul, mul_assoc, div_mul_cancel₀ _ hy]
    linear_combination y * hdet
  have hden2 : -M.val 1 0 * ((M.val 0 0 * y + M.val 0 1) / (M.val 1 0 * y + M.val 1 1)) +
      M.val 0 0 = 1 / (M.val 1 0 * y + M.val 1 1) := by
    rw [eq_div_iff hy, add_mul, mul_assoc, div_mul_cancel₀ _ hy]
    linear_combination hdet
  rw [hnum, hden2, div_div_div_cancel_right₀ hy, div_one]

theorem chiralMobiusOneParticle_intertwines (M : SL2R) (f g : ChiralTestFn)
    (hpole : ∀ y ∈ tsupport (f : ℝ → ℝ), M.val 1 0 * y + M.val 1 1 ≠ 0)
    (hgsupp : ∀ x ∈ Function.support (g : ℝ → ℝ),
      ∃ y ∈ tsupport (f : ℝ → ℝ), x = mobiusReal M y)
    (hgval : ∀ y ∈ tsupport (f : ℝ → ℝ), g (mobiusReal M y) = f y) :
    chiralMobiusOneParticle M (chiralOneParticleMap f) = chiralOneParticleMap g := by
  have horth : ∀ w : UpperHalfPoint,
      inner ℂ (chiralKernelVec w)
        (chiralMobiusOneParticle M (chiralOneParticleMap f) - chiralOneParticleMap g) = 0 := by
    intro w
    rw [inner_sub_right, sub_eq_zero]
    have hpi : 2 * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    apply mul_left_cancel₀ hpi
    have hsym : inner ℂ (chiralKernelVec w) (chiralMobiusOneParticle M (chiralOneParticleMap f)) =
        inner ℂ (chiralMobiusOneParticle M⁻¹ (chiralKernelVec w)) (chiralOneParticleMap f) := by
      have hiso := (chiralMobiusOneParticle M).inner_map_map
        (chiralMobiusOneParticle M⁻¹ (chiralKernelVec w)) (chiralOneParticleMap f)
      rw [← chiralMobiusOneParticle_mul, mul_inv_cancel, chiralMobiusOneParticle_one] at hiso
      exact hiso
    rw [hsym]
    have hker : chiralMobiusOneParticle M⁻¹ (chiralKernelVec w) =
        mobiusKernelWeight M⁻¹ w • chiralKernelVec (mobiusKernelPoint M⁻¹ w) :=
      chiralMobiusCLM_kernelVec M⁻¹ w
    rw [hker, inner_smul_left, mul_left_comm,
      inner_chiralKernelVec_oneParticleMap (mobiusKernelPoint M⁻¹ w) f,
      inner_chiralKernelVec_oneParticleMap w g, mul_neg, neg_inj, ← integral_const_mul]
    obtain ⟨h00, h01, h10, h11⟩ := sl2r_inv_entries M
    have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
      have h := M.property; rwa [Matrix.det_fin_two] at h
    have hdetC : (M.val 0 0 : ℂ) * (M.val 1 1 : ℂ) - (M.val 0 1 : ℂ) * (M.val 1 0 : ℂ) = 1 := by
      exact_mod_cast hdet
    have hd_ne : mobiusKernelDenom M⁻¹ w ≠ 0 := mobiusKernelDenom_ne_zero M⁻¹ w
    have hg_eq (y : ℝ) (hy : M.val 1 0 * y + M.val 1 1 ≠ 0) :
        g (mobiusReal M y) = f y := by
      by_cases hmem : y ∈ tsupport (f : ℝ → ℝ)
      · exact hgval y hmem
      · have hf0 : f y = 0 := image_eq_zero_of_notMem_tsupport hmem
        rw [hf0]
        by_contra hgnz
        obtain ⟨y', hy', hxeq⟩ := hgsupp (mobiusReal M y) hgnz
        have hy_eq : y = y' := by
          have h1 := (mobiusReal_inv_cancel M y hy).2
          have h2 := (mobiusReal_inv_cancel M y' (hpole y' hy')).2
          rw [hxeq] at h1
          exact h1.symm.trans h2
        exact hmem (hy_eq ▸ hy')
    have halg (y : ℝ) (hy : M.val 1 0 * y + M.val 1 1 ≠ 0) :
        starRingEnd ℂ (mobiusKernelWeight M⁻¹ w) *
          ((f y : ℂ) * cauchyKernelSq (mobiusKernelPoint M⁻¹ w) y) =
        (|(M.val 1 0 * y + M.val 1 1) ^ 2|⁻¹ : ℝ) •
          ((g (mobiusReal M y) : ℂ) * cauchyKernelSq w (mobiusReal M y)) := by
      rw [hg_eq y hy, Complex.real_smul, abs_of_nonneg (sq_nonneg _)]
      unfold mobiusKernelWeight cauchyKernelSq
      simp only [map_div₀, map_one, map_pow, starRingEnd_self_apply]
      have hden_val : mobiusKernelDenom M⁻¹ w = (M.val 1 0 : ℂ) * w.val + (M.val 0 0 : ℂ) := by
        unfold mobiusKernelDenom
        rw [h10, h11]
        push_cast; ring
      have hpt_val : (mobiusKernelPoint M⁻¹ w).val =
          ((M.val 1 1 : ℂ) * w.val + (M.val 0 1 : ℂ)) / mobiusKernelDenom M⁻¹ w := by
        change ((M⁻¹.val 0 0 : ℂ) * w.val - (M⁻¹.val 0 1 : ℂ)) / mobiusKernelDenom M⁻¹ w = _
        rw [h00, h01]
        push_cast; ring
      have hcyC : ((M.val 1 0 * y + M.val 1 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hy
      have hwx : w.val + (mobiusReal M y : ℂ) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
        linarith [w.property]
      have hwy : (mobiusKernelPoint M⁻¹ w).val + (y : ℂ) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
        linarith [(mobiusKernelPoint M⁻¹ w).property]
      have hlin : ((mobiusKernelPoint M⁻¹ w).val + (y : ℂ)) * mobiusKernelDenom M⁻¹ w =
          (w.val + (mobiusReal M y : ℂ)) * ((M.val 1 0 * y + M.val 1 1 : ℝ) : ℂ) := by
        rw [hpt_val, add_mul, div_mul_cancel₀ _ hd_ne, hden_val]
        unfold mobiusReal
        have hcyC' : (M.val 1 0 : ℂ) * (y : ℂ) + (M.val 1 1 : ℂ) ≠ 0 := by
          simpa only [Complex.ofReal_add, Complex.ofReal_mul] using hcyC
        rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_mul, add_mul, div_mul_cancel₀ _ hcyC']
        ring
      have hsq : (((mobiusKernelPoint M⁻¹ w).val + (y : ℂ)) * mobiusKernelDenom M⁻¹ w) ^ 2 =
          ((w.val + (mobiusReal M y : ℂ)) * ((M.val 1 0 * y + M.val 1 1 : ℝ) : ℂ)) ^ 2 := by
        rw [hlin]
      rw [mul_pow, mul_pow] at hsq
      have hne1 : ((mobiusKernelPoint M⁻¹ w).val + (y : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hwy
      have hne2 : (mobiusKernelDenom M⁻¹ w) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
      have hne3 : (w.val + (mobiusReal M y : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hwx
      have hne4 : ((M.val 1 0 * y + M.val 1 1 : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hcyC
      have hne4' : ((M.val 1 0 : ℂ) * (y : ℂ) + (M.val 1 1 : ℂ)) ^ 2 ≠ 0 := by
        simpa only [Complex.ofReal_add, Complex.ofReal_mul] using hne4
      rw [Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp [hne1, hne2, hne3, hne4]
      linear_combination (f y : ℂ) * hsq.symm
    have hderiv (y : ℝ) (hy : M.val 1 0 * y + M.val 1 1 ≠ 0) :
        HasDerivAt (mobiusReal M) ((M.val 1 0 * y + M.val 1 1) ^ 2)⁻¹ y := by
      unfold mobiusReal
      have hnum : HasDerivAt (fun t : ℝ => M.val 0 0 * t + M.val 0 1) (M.val 0 0) y := by
        simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (M.val 0 0)).add_const (M.val 0 1)
      have hden : HasDerivAt (fun t : ℝ => M.val 1 0 * t + M.val 1 1) (M.val 1 0) y := by
        simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (M.val 1 0)).add_const (M.val 1 1)
      refine (hnum.div hden hy).congr_deriv ?_
      field_simp [hy]
      linarith
    have hinj {s : Set ℝ} (hs : ∀ y ∈ s, M.val 1 0 * y + M.val 1 1 ≠ 0) :
        InjOn (mobiusReal M) s := fun y₁ hy₁ y₂ hy₂ heq => by
      have h1 := (mobiusReal_inv_cancel M y₁ (hs y₁ hy₁)).2
      have h2 := (mobiusReal_inv_cancel M y₂ (hs y₂ hy₂)).2
      rw [heq] at h1
      exact h1.symm.trans h2
    by_cases hc : M.val 1 0 = 0
    · have hdne : M.val 1 1 ≠ 0 := fun h0 => by
        rw [hc, h0, mul_zero, mul_zero, sub_self] at hdet; norm_num at hdet
      have hall : ∀ y : ℝ, M.val 1 0 * y + M.val 1 1 ≠ 0 := fun y => by
        rw [hc, zero_mul, zero_add]; exact hdne
      have himg : mobiusReal M '' (Set.univ : Set ℝ) = Set.univ := by
        ext x
        simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
        refine ⟨mobiusReal M⁻¹ x, ?_⟩
        have hinv_all : M⁻¹.val 1 0 * x + M⁻¹.val 1 1 ≠ 0 := by
          rw [h10, h11, hc, neg_zero, zero_mul, zero_add]
          intro ha0
          rw [ha0, zero_mul, hc, mul_zero, sub_self] at hdet
          norm_num at hdet
        have h := (mobiusReal_inv_cancel M⁻¹ x hinv_all).2
        rwa [inv_inv] at h
      have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        MeasurableSet.univ
        (fun y _ => (hderiv y (hall y)).hasDerivWithinAt)
        (hinj fun y _ => hall y)
        (fun x : ℝ => (g x : ℂ) * cauchyKernelSq w x)
      rw [himg, setIntegral_univ, setIntegral_univ] at hcov
      rw [hcov]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simpa only [abs_inv] using halg y (hall y)
    · let y₀ : ℝ := -M.val 1 1 / M.val 1 0
      let x₀ : ℝ := M.val 0 0 / M.val 1 0
      have hne_of_ne (y : ℝ) (hy : y ≠ y₀) : M.val 1 0 * y + M.val 1 1 ≠ 0 := by
        intro h0
        apply hy
        dsimp only [y₀]
        field_simp [hc]
        linarith
      have hrel (y : ℝ) (hy : y ≠ y₀) :
          mobiusReal M y - x₀ = -(1 / (M.val 1 0 ^ 2 * (y - y₀))) := by
        have hcy := hne_of_ne y hy
        have hy0 : y - y₀ ≠ 0 := sub_ne_zero.mpr hy
        dsimp only [x₀, y₀] at hy0 ⊢
        unfold mobiusReal
        have hmul : M.val 1 0 * (y - -M.val 1 1 / M.val 1 0) = M.val 1 0 * y + M.val 1 1 := by
          field_simp [hc]; ring
        have hrel1 : (M.val 0 0 * y + M.val 0 1) / (M.val 1 0 * y + M.val 1 1) -
            M.val 0 0 / M.val 1 0 = -(1 / (M.val 1 0 * (M.val 1 0 * y + M.val 1 1))) := by
          calc (M.val 0 0 * y + M.val 0 1) / (M.val 1 0 * y + M.val 1 1) - M.val 0 0 / M.val 1 0
              = ((M.val 0 0 * y + M.val 0 1) * M.val 1 0 -
                  (M.val 1 0 * y + M.val 1 1) * M.val 0 0) /
                  ((M.val 1 0 * y + M.val 1 1) * M.val 1 0) := div_sub_div _ _ hcy hc
            _ = (-1) / (M.val 1 0 * (M.val 1 0 * y + M.val 1 1)) := by
                congr 1
                · linear_combination -hdet
                · ring
            _ = -(1 / (M.val 1 0 * (M.val 1 0 * y + M.val 1 1))) := neg_div _ _
        rw [hrel1]
        congr 2
        calc M.val 1 0 * (M.val 1 0 * y + M.val 1 1)
            = M.val 1 0 * (M.val 1 0 * (y - -M.val 1 1 / M.val 1 0)) := by rw [hmul]
          _ = M.val 1 0 ^ 2 * (y - -M.val 1 1 / M.val 1 0) := by ring
      have himg_lt : mobiusReal M '' Iio y₀ = Ioi x₀ := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hlt : y < y₀ := hy
          have hsub := hrel y hlt.ne
          have hpos : 0 < -(1 / (M.val 1 0 ^ 2 * (y - y₀))) := by
            have hneg : M.val 1 0 ^ 2 * (y - y₀) < 0 :=
              mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) (sub_neg.mpr hlt)
            rw [neg_pos, one_div]
            exact inv_lt_zero.mpr hneg
          change x₀ < mobiusReal M y
          linarith
        · intro hx
          have hxgt : x₀ < x := hx
          let y : ℝ := y₀ - 1 / (M.val 1 0 ^ 2 * (x - x₀))
          have hy_lt : y < y₀ := by
            dsimp only [y]
            have hpos : 0 < 1 / (M.val 1 0 ^ 2 * (x - x₀)) :=
              one_div_pos.mpr (mul_pos (sq_pos_of_ne_zero hc) (sub_pos.mpr hxgt))
            linarith
          refine ⟨y, hy_lt, ?_⟩
          have hsub := hrel y hy_lt.ne
          have hdiff : y - y₀ = -(1 / (M.val 1 0 ^ 2 * (x - x₀))) := by dsimp only [y]; ring
          rw [hdiff] at hsub
          have hne_c2 : M.val 1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hc
          have hne_x : x - x₀ ≠ 0 := (sub_pos.mpr hxgt).ne'
          have hsimp : -(1 / (M.val 1 0 ^ 2 * -(1 / (M.val 1 0 ^ 2 * (x - x₀))))) = x - x₀ := by
            field_simp [hne_c2, hne_x]
          linarith
      have himg_gt : mobiusReal M '' Ioi y₀ = Iio x₀ := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hgt : y₀ < y := hy
          have hsub := hrel y hgt.ne'
          have hneg : -(1 / (M.val 1 0 ^ 2 * (y - y₀))) < 0 := by
            have hpos : 0 < M.val 1 0 ^ 2 * (y - y₀) :=
              mul_pos (sq_pos_of_ne_zero hc) (sub_pos.mpr hgt)
            rw [neg_lt_zero, one_div]
            exact inv_pos.mpr hpos
          change mobiusReal M y < x₀
          linarith
        · intro hx
          have hxlt : x < x₀ := hx
          let y : ℝ := y₀ - 1 / (M.val 1 0 ^ 2 * (x - x₀))
          have hy_gt : y₀ < y := by
            dsimp only [y]
            have hneg : 1 / (M.val 1 0 ^ 2 * (x - x₀)) < 0 :=
              one_div_neg.mpr (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) (sub_neg.mpr hxlt))
            linarith
          refine ⟨y, hy_gt, ?_⟩
          have hsub := hrel y hy_gt.ne'
          have hdiff : y - y₀ = -(1 / (M.val 1 0 ^ 2 * (x - x₀))) := by dsimp only [y]; ring
          rw [hdiff] at hsub
          have hne_c2 : M.val 1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hc
          have hne_x : x - x₀ ≠ 0 := (sub_neg.mpr hxlt).ne
          have hsimp : -(1 / (M.val 1 0 ^ 2 * -(1 / (M.val 1 0 ^ 2 * (x - x₀))))) = x - x₀ := by
            field_simp [hne_c2, hne_x]
          linarith
      have hcov_lt := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Iio
        (fun y hy => (hderiv y (hne_of_ne y (ne_of_lt hy))).hasDerivWithinAt)
        (hinj fun y hy => hne_of_ne y (ne_of_lt hy))
        (fun x : ℝ => (g x : ℂ) * cauchyKernelSq w x)
      have hcov_gt := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi
        (fun y hy => (hderiv y (hne_of_ne y (ne_of_gt hy))).hasDerivWithinAt)
        (hinj fun y hy => hne_of_ne y (ne_of_gt hy))
        (fun x : ℝ => (g x : ℂ) * cauchyKernelSq w x)
      change ∫ x in mobiusReal M '' Iio y₀, (g x : ℂ) * cauchyKernelSq w x =
          ∫ y in Iio y₀, |((M.val 1 0 * y + M.val 1 1) ^ 2)⁻¹| •
            ((g (mobiusReal M y) : ℂ) * cauchyKernelSq w (mobiusReal M y)) at hcov_lt
      change ∫ x in mobiusReal M '' Ioi y₀, (g x : ℂ) * cauchyKernelSq w x =
          ∫ y in Ioi y₀, |((M.val 1 0 * y + M.val 1 1) ^ 2)⁻¹| •
            ((g (mobiusReal M y) : ℂ) * cauchyKernelSq w (mobiusReal M y)) at hcov_gt
      rw [himg_lt] at hcov_lt
      rw [himg_gt] at hcov_gt
      have hint_cauchy (u : UpperHalfPoint) (h : ChiralTestFn) :
          Integrable (fun x : ℝ => (h x : ℂ) * cauchyKernelSq u x) volume := by
        have hcont : Continuous (fun x : ℝ => (h x : ℂ) * cauchyKernelSq u x) := by
          unfold cauchyKernelSq
          have hne : ∀ x : ℝ, (u.val + (x : ℂ)) ^ 2 ≠ 0 := fun x => pow_ne_zero 2 fun h0 => by
            have him := congrArg Complex.im h0
            simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
            linarith [u.property]
          exact (Complex.continuous_ofReal.comp h.continuous).mul
            (Continuous.inv₀ (by fun_prop) hne)
        refine (h.integrable.norm.const_mul ((u.val.im ^ 2)⁻¹)).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
        unfold cauchyKernelSq
        rw [norm_mul, Complex.norm_real, norm_inv, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have him_le : u.val.im ≤ ‖u.val + (x : ℂ)‖ := by
          have h := Complex.abs_im_le_norm (u.val + (x : ℂ))
          simp only [Complex.add_im, Complex.ofReal_im, add_zero, abs_of_pos u.property] at h
          exact h
        exact inv_anti₀ (sq_pos_of_pos u.property) (pow_le_pow_left₀ u.property.le him_le 2)
      have hsplit_g : ∫ x : ℝ, (g x : ℂ) * cauchyKernelSq w x =
          (∫ x in Iio x₀, (g x : ℂ) * cauchyKernelSq w x) +
          (∫ x in Ioi x₀, (g x : ℂ) * cauchyKernelSq w x) := by
        have hg_int := hint_cauchy w g
        rw [← integral_Iic_eq_integral_Iio,
          ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hg_int.integrableOn hg_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
      have hsplit_f : ∫ y : ℝ, starRingEnd ℂ (mobiusKernelWeight M⁻¹ w) *
            ((f y : ℂ) * cauchyKernelSq (mobiusKernelPoint M⁻¹ w) y) =
          (∫ y in Iio y₀, starRingEnd ℂ (mobiusKernelWeight M⁻¹ w) *
            ((f y : ℂ) * cauchyKernelSq (mobiusKernelPoint M⁻¹ w) y)) +
          (∫ y in Ioi y₀, starRingEnd ℂ (mobiusKernelWeight M⁻¹ w) *
            ((f y : ℂ) * cauchyKernelSq (mobiusKernelPoint M⁻¹ w) y)) := by
        have hf_int := (hint_cauchy (mobiusKernelPoint M⁻¹ w) f).const_mul
          (starRingEnd ℂ (mobiusKernelWeight M⁻¹ w))
        rw [← integral_Iic_eq_integral_Iio,
          ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
      have hlt_eq : ∫ y in Iio y₀, starRingEnd ℂ (mobiusKernelWeight M⁻¹ w) *
            ((f y : ℂ) * cauchyKernelSq (mobiusKernelPoint M⁻¹ w) y) =
          ∫ x in Ioi x₀, (g x : ℂ) * cauchyKernelSq w x := by
        rw [hcov_lt]
        refine setIntegral_congr_fun measurableSet_Iio fun y hy => ?_
        simpa only [abs_inv] using halg y (hne_of_ne y (ne_of_lt hy))
      have hgt_eq : ∫ y in Ioi y₀, starRingEnd ℂ (mobiusKernelWeight M⁻¹ w) *
            ((f y : ℂ) * cauchyKernelSq (mobiusKernelPoint M⁻¹ w) y) =
          ∫ x in Iio x₀, (g x : ℂ) * cauchyKernelSq w x := by
        rw [hcov_gt]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        simpa only [abs_inv] using halg y (hne_of_ne y (ne_of_gt hy))
      rw [hsplit_f, hsplit_g, hlt_eq, hgt_eq, add_comm]
  have hzero_all : ∀ v : ChiralOneParticleSpace,
      inner ℂ v (chiralMobiusOneParticle M (chiralOneParticleMap f) - chiralOneParticleMap g) = 0 := by
    intro v
    refine dense_span_chiralKernelVec.induction ?_
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) v
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact horth w
    | zero => simp
    | add a b _ _ iha ihb => rw [inner_add_left, iha, ihb, add_zero]
    | smul c a _ ih => rw [inner_smul_left, ih, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero_all _))

private theorem exists_chiralTestFn_mobius_transport (M : SL2R) (f : ChiralTestFn)
    (hf : HasCompactSupport (f : ℝ → ℝ))
    (hpole : ∀ y ∈ tsupport (f : ℝ → ℝ), M.val 1 0 * y + M.val 1 1 ≠ 0) :
    ∃ g : ChiralTestFn,
      HasCompactSupport (g : ℝ → ℝ) ∧
      tsupport (g : ℝ → ℝ) ⊆ mobiusReal M '' tsupport (f : ℝ → ℝ) ∧
      chiralMobiusOneParticle M (chiralOneParticleMap f) = chiralOneParticleMap g := by
  let V : Set ℝ := {x : ℝ | M⁻¹.val 1 0 * x + M⁻¹.val 1 1 ≠ 0}
  have hV_open : IsOpen V :=
    isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)
  let K : Set ℝ := mobiusReal M '' tsupport (f : ℝ → ℝ)
  have hM_cont : ContinuousOn (mobiusReal M) (tsupport (f : ℝ → ℝ)) := fun y hy =>
    ((((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
      (hpole y hy))).continuousWithinAt
  have hK_compact : IsCompact K := hf.isCompact.image_of_continuousOn hM_cont
  have hKV : K ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    exact (mobiusReal_inv_cancel M y (hpole y hy)).1
  let gfun : ℝ → ℝ := fun x => if x ∈ V then f (mobiusReal M⁻¹ x) else 0
  have hgsupp_sub : Function.support gfun ⊆ K := by
    intro x hx
    rw [Function.mem_support] at hx
    have hxV : x ∈ V := by
      by_contra hnot
      exact hx (if_neg hnot)
    dsimp only [gfun] at hx
    rw [if_pos hxV] at hx
    have hy_mem : mobiusReal M⁻¹ x ∈ tsupport (f : ℝ → ℝ) := subset_tsupport _ hx
    have hx_eq : mobiusReal M (mobiusReal M⁻¹ x) = x := by
      have h := (mobiusReal_inv_cancel M⁻¹ x hxV).2
      rwa [inv_inv] at h
    exact ⟨mobiusReal M⁻¹ x, hy_mem, hx_eq⟩
  have hgt_sub : tsupport gfun ⊆ K := closure_minimal hgsupp_sub hK_compact.isClosed
  have hg_cs : HasCompactSupport gfun := HasCompactSupport.of_support_subset_isCompact hK_compact hgsupp_sub
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) gfun := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxV : x ∈ V
    · have hEq : gfun =ᶠ[𝓝 x] fun t => f (mobiusReal M⁻¹ t) := by
        filter_upwards [hV_open.mem_nhds hxV] with t ht
        exact if_pos ht
      refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
      have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => M⁻¹.val 0 0 * t + M⁻¹.val 0 1) x :=
        (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
      have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => M⁻¹.val 1 0 * t + M⁻¹.val 1 1) x :=
        (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
      exact f.smooth'.contDiffAt.comp x (hnum.div hden hxV)
    · have hxKc : x ∈ Kᶜ := fun hxK => hxV (hKV hxK)
      have hEq : gfun =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hxKc] with t ht
        by_contra hnz
        exact ht (hgsupp_sub hnz)
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  let g : ChiralTestFn := hg_cs.toSchwartzMap hg_smooth
  have hg_coe : (g : ℝ → ℝ) = gfun := rfl
  refine ⟨g, hg_cs, hgt_sub, ?_⟩
  refine chiralMobiusOneParticle_intertwines M f g hpole
    (fun x hx => let ⟨y, hy, heq⟩ := hgsupp_sub hx; ⟨y, hy, heq.symm⟩) (fun y hy => ?_)
  rw [hg_coe]
  have h1 := mobiusReal_inv_cancel M y (hpole y hy)
  change (if mobiusReal M y ∈ V then f (mobiusReal M⁻¹ (mobiusReal M y)) else 0) = f y
  split_ifs with hmem
  · rw [h1.2]
  · exact (hmem h1.1).elim

theorem chiralRegionVN_mobius_covariance (M : SL2R) (O : Set ℝ)
    (hpole : ∀ y ∈ O, M.val 1 0 * y + M.val 1 1 ≠ 0) :
    conjVonNeumannAlgebra (chiralMobiusFockEquiv M) (chiralRegionVN O) =
      chiralRegionVN (mobiusReal M '' O) := by
  have hS : chiralMobiusOneParticle M '' chiralRegionOneParticle O =
      chiralRegionOneParticle (mobiusReal M '' O) := by
    ext v
    constructor
    · rintro ⟨_, ⟨f, hf_cs, hf_supp, rfl⟩, rfl⟩
      obtain ⟨g, hg_cs, hg_supp, hgf⟩ :=
        exists_chiralTestFn_mobius_transport M f hf_cs fun y hy => hpole y (hf_supp hy)
      exact ⟨g, hg_cs, hg_supp.trans (Set.image_mono hf_supp), hgf⟩
    · rintro ⟨g, hg_cs, hg_supp, rfl⟩
      have hpole_inv : ∀ x ∈ tsupport (g : ℝ → ℝ), M⁻¹.val 1 0 * x + M⁻¹.val 1 1 ≠ 0 := by
        intro x hx
        obtain ⟨y, hyO, rfl⟩ := hg_supp hx
        exact (mobiusReal_inv_cancel M y (hpole y hyO)).1
      obtain ⟨f, hf_cs, hf_supp, hfg⟩ :=
        exists_chiralTestFn_mobius_transport M⁻¹ g hg_cs hpole_inv
      have hf_sub : tsupport (f : ℝ → ℝ) ⊆ O := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := hf_supp hy
        obtain ⟨y', hy'O, rfl⟩ := hg_supp hx
        rwa [(mobiusReal_inv_cancel M y' (hpole y' hy'O)).2]
      refine ⟨chiralOneParticleMap f, ⟨f, hf_cs, hf_sub, rfl⟩, ?_⟩
      have h := congrArg (chiralMobiusOneParticle M) hfg.symm
      rwa [← chiralMobiusOneParticle_mul, mul_inv_cancel, chiralMobiusOneParticle_one] at h
  let V : ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace := chiralMobiusFockEquiv M
  have halg_set : V.conjStarAlgEquiv '' (chiralRegionAlg O : Set _) =
      (chiralRegionAlg (mobiusReal M '' O) : Set _) := by
    have hcov := segalLocalAlgebra_covariance (chiralMobiusOneParticle M) (chiralRegionOneParticle O)
    rw [hS] at hcov
    ext T
    change T ∈ (segalLocalAlgebra (chiralRegionOneParticle O)).map
        (secondQuantizationEquiv (chiralMobiusOneParticle M)).conjStarAlgEquiv.toStarAlgHom ↔
      T ∈ segalLocalAlgebra (chiralRegionOneParticle (mobiusReal M '' O))
    rw [hcov]
  have hcent (S : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) :
      V.conjStarAlgEquiv '' Set.centralizer S = Set.centralizer (V.conjStarAlgEquiv '' S) := by
    ext T
    constructor
    · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, ha b hb]
    · intro hT
      refine ⟨V.conjStarAlgEquiv.symm T, ?_, V.conjStarAlgEquiv.apply_symm_apply T⟩
      intro b hb
      have h1 := hT (V.conjStarAlgEquiv b) ⟨b, hb, rfl⟩
      have h2 := congrArg V.conjStarAlgEquiv.symm h1
      simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using h2
  ext T
  change T ∈ V.conjStarAlgEquiv '' (chiralRegionVN O : Set _) ↔
    T ∈ (chiralRegionVN (mobiusReal M '' O) : Set _)
  change T ∈ V.conjStarAlgEquiv '' Set.centralizer (Set.centralizer (chiralRegionAlg O : Set _)) ↔
    T ∈ Set.centralizer (Set.centralizer (chiralRegionAlg (mobiusReal M '' O) : Set _))
  rw [hcent, hcent, halg_set]

private theorem chiralOneParticleMap_inner_norm_sq_le (u v : ChiralTestFn) :
    4 * ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap v)‖ ^ 2 ≤
      (∫ x : ℝ, (deriv (u : ℝ → ℝ) x) ^ 2) * (∫ x : ℝ, (v x) ^ 2) := by
  let ψu : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D (derivSchwartz1D u))
  let ψv : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D v)
  have hsq_int (φ : SchwartzMap ℝ ℂ) : Integrable (fun ξ : ℝ => ‖φ ξ‖ ^ 2) volume := by
    obtain ⟨C, hC⟩ := φ.decay' 0 0
    refine (φ.integrable.norm.const_mul (max C 0)).mono'
      (φ.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have h0 : ‖φ ξ‖ ≤ max C 0 := by
      have h := hC ξ
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
  have hprod_int : Integrable (fun ξ : ℝ => ‖ψu ξ‖ * ‖ψv ξ‖) volume := by
    refine ((hsq_int ψu).add (hsq_int ψv)).mono'
      (ψu.continuous.norm.mul ψv.continuous.norm).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    change ‖ψu ξ‖ * ‖ψv ξ‖ ≤ ‖ψu ξ‖ ^ 2 + ‖ψv ξ‖ ^ 2
    nlinarith [sq_nonneg (‖ψu ξ‖ - ‖ψv ξ‖), sq_nonneg ‖ψu ξ‖, sq_nonneg ‖ψv ξ‖]
  have hnorm_le : ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap v)‖ ≤
      ∫ ξ in Ioi (0 : ℝ), ‖ψu ξ‖ * ‖ψv ξ‖ := by
    rw [chiralOneParticle_inner_eq]
    have hcoe1 := ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn u)
    have hcoe2 := ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn v)
    have hcongr : ∫ ξ in Ioi (0 : ℝ),
        ((2 * Real.pi * ξ : ℝ) : ℂ) *
          (starRingEnd ℂ ((chiralOneParticleMap u : ℝ → ℂ) ξ) * (chiralOneParticleMap v : ℝ → ℂ) ξ) =
        ∫ ξ in Ioi (0 : ℝ),
          ((2 * Real.pi * ξ : ℝ) : ℂ) *
            (starRingEnd ℂ (chiralMomentumFn u ξ) * chiralMomentumFn v ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe1, hcoe2] with ξ h1 h2
      rw [h1, h2]
    rw [hcongr]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_)
    have hξpos : 0 < ξ := hξ
    rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ξ), ← mul_assoc]
    congr 1
    change 2 * Real.pi * ξ * ‖chiralMomentumFn u ξ‖ = ‖chiralMomentumFn (derivSchwartz1D u) ξ‖
    rw [chiralMomentumFn_deriv u ξ, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ξ)]
  let A : ℝ := ∫ ξ in Ioi (0 : ℝ), ‖ψu ξ‖ ^ 2
  let B : ℝ := ∫ ξ in Ioi (0 : ℝ), ‖ψv ξ‖ ^ 2
  let I : ℝ := ∫ ξ in Ioi (0 : ℝ), ‖ψu ξ‖ * ‖ψv ξ‖
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs : I ^ 2 ≤ A * B := by
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * I + B := by
      have hnonneg : 0 ≤ ∫ ξ in Ioi (0 : ℝ), (t * ‖ψu ξ‖ + ‖ψv ξ‖) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
      have hexp : ∫ ξ in Ioi (0 : ℝ), (t * ‖ψu ξ‖ + ‖ψv ξ‖) ^ 2 =
          t ^ 2 * A + 2 * t * I + B := by
        have h1 : IntegrableOn (fun ξ => t ^ 2 * ‖ψu ξ‖ ^ 2) (Ioi (0 : ℝ)) volume :=
          (hsq_int ψu).integrableOn.const_mul _
        have h2 : IntegrableOn (fun ξ => 2 * t * (‖ψu ξ‖ * ‖ψv ξ‖)) (Ioi (0 : ℝ)) volume :=
          hprod_int.integrableOn.const_mul _
        have h3 : IntegrableOn (fun ξ => ‖ψv ξ‖ ^ 2) (Ioi (0 : ℝ)) volume :=
          (hsq_int ψv).integrableOn
        have h12 : IntegrableOn (fun ξ => t ^ 2 * ‖ψu ξ‖ ^ 2 + 2 * t * (‖ψu ξ‖ * ‖ψv ξ‖))
            (Ioi (0 : ℝ)) volume := h1.add h2
        have hpt : ∀ ξ : ℝ, (t * ‖ψu ξ‖ + ‖ψv ξ‖) ^ 2 =
            (t ^ 2 * ‖ψu ξ‖ ^ 2 + 2 * t * (‖ψu ξ‖ * ‖ψv ξ‖)) + ‖ψv ξ‖ ^ 2 := fun ξ => by ring
        simp_rw [hpt]
        rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
      linarith
    by_cases hA0 : A = 0
    · have hI0 : I = 0 := by
        by_contra hIne
        have hneg := hquad (-(B + 1) / (2 * I))
        rw [hA0, mul_zero, zero_add] at hneg
        have hsimp : 2 * (-(B + 1) / (2 * I)) * I = -(B + 1) := by field_simp [hIne]
        linarith
      rw [hI0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hmin := hquad (-I / A)
      have hsimp : (-I / A) ^ 2 * A + 2 * (-I / A) * I + B = (A * B - I ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hA_eq : A = (1 / 2) * ∫ x : ℝ, (deriv (u : ℝ → ℝ) x) ^ 2 := by
    have heven : ∀ ξ : ℝ, ‖ψu (-ξ)‖ ^ 2 = ‖ψu ξ‖ ^ 2 := fun ξ => by
      change ‖chiralMomentumFn (derivSchwartz1D u) (-ξ)‖ ^ 2 =
        ‖chiralMomentumFn (derivSchwartz1D u) ξ‖ ^ 2
      rw [chiralMomentumFn_neg, RCLike.norm_conj]
    dsimp only [A]
    rw [integral_Ioi_of_even (hsq_int ψu) heven,
      SchwartzMap.integral_norm_sq_fourierInv (toComplexSchwartz1D (derivSchwartz1D u))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [toComplexSchwartz1D_apply, derivSchwartz1D_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hB_eq : B = (1 / 2) * ∫ x : ℝ, (v x) ^ 2 := by
    have heven : ∀ ξ : ℝ, ‖ψv (-ξ)‖ ^ 2 = ‖ψv ξ‖ ^ 2 := fun ξ => by
      change ‖chiralMomentumFn v (-ξ)‖ ^ 2 = ‖chiralMomentumFn v ξ‖ ^ 2
      rw [chiralMomentumFn_neg, RCLike.norm_conj]
    dsimp only [B]
    rw [integral_Ioi_of_even (hsq_int ψv) heven,
      SchwartzMap.integral_norm_sq_fourierInv (toComplexSchwartz1D v)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [toComplexSchwartz1D_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap v)‖ ^ 2 ≤ I ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hfin : ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap v)‖ ^ 2 ≤ A * B :=
    hsq.trans hcs
  rw [hA_eq, hB_eq] at hfin
  linarith

private def dyadicTerm (g φ : ChiralTestFn) (hφ : HasCompactSupport (φ : ℝ → ℝ))
    (x₀ : ℝ) (k : ℕ) : ChiralTestFn :=
  let s : ℝ := (2 : ℝ) ^ k
  have hs : s ≠ 0 := pow_ne_zero k two_ne_zero
  let hfun : ℝ → ℝ := fun x => g x * φ (s * (x - x₀))
  have hcs : HasCompactSupport hfun := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hφ.isCompact.isBounded
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall x₀ (|R| + 1)) fun x hx => ?_
    rw [Function.mem_support] at hx
    have hφnz : φ (s * (x - x₀)) ≠ 0 := right_ne_zero_of_mul hx
    have hmem := hR (subset_tsupport _ hφnz)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos two_pos k)] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]
    have hs1 : (1 : ℝ) ≤ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hle : |x - x₀| ≤ s * |x - x₀| := le_mul_of_one_le_left (abs_nonneg _) hs1
    linarith [le_abs_self R]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) hfun :=
    g.smooth'.mul (φ.smooth'.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  hcs.toSchwartzMap hsmooth

private theorem dyadicTerm_apply (g φ : ChiralTestFn) (hφ : HasCompactSupport (φ : ℝ → ℝ))
    (x₀ : ℝ) (k : ℕ) (x : ℝ) :
    dyadicTerm g φ hφ x₀ k x = g x * φ ((2 : ℝ) ^ k * (x - x₀)) := rfl

private def dyadicAvg (g φ : ChiralTestFn) (hφ : HasCompactSupport (φ : ℝ → ℝ))
    (x₀ : ℝ) (n : ℕ) : ChiralTestFn :=
  (((n : ℝ) + 1)⁻¹) • ∑ k ∈ Finset.range (n + 1), dyadicTerm g φ hφ x₀ k

private theorem dyadicAvg_apply (g φ : ChiralTestFn) (hφ : HasCompactSupport (φ : ℝ → ℝ))
    (x₀ : ℝ) (n : ℕ) (x : ℝ) :
    dyadicAvg g φ hφ x₀ n x =
      (((n : ℝ) + 1)⁻¹) * ∑ k ∈ Finset.range (n + 1), g x * φ ((2 : ℝ) ^ k * (x - x₀)) := by
  unfold dyadicAvg
  simp only [smul_apply, smul_eq_mul, sum_apply, dyadicTerm_apply]

private theorem tendsto_chiralOneParticleMap_dyadicAvg (g φ : ChiralTestFn)
    (hφ : HasCompactSupport (φ : ℝ → ℝ)) (x₀ : ℝ) :
    Tendsto (fun n : ℕ => chiralOneParticleMap (dyadicAvg g φ hφ x₀ n)) atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hφ.isCompact.isBounded
  let R : ℝ := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hφ_supp : ∀ t : ℝ, t ∈ tsupport (φ : ℝ → ℝ) → |t| ≤ R := fun t ht => by
    have h := hR₀ ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨Cg, hCg⟩ := g.decay' 0 0
  obtain ⟨Cg', hCg'⟩ := (derivSchwartz1D g).decay' 0 0
  obtain ⟨Cφ, hCφ⟩ := φ.decay' 0 0
  obtain ⟨Cφ', hCφ'⟩ := (derivSchwartz1D φ).decay' 0 0
  let Mg : ℝ := max Cg 0
  let Mg' : ℝ := max Cg' 0
  let Mφ : ℝ := max Cφ 0
  let Mφ' : ℝ := max Cφ' 0
  have hMg : ∀ x : ℝ, |g x| ≤ Mg := fun x => by
    have h := hCg x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hMg' : ∀ x : ℝ, |deriv (g : ℝ → ℝ) x| ≤ Mg' := fun x => by
    have h := hCg' x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [← derivSchwartz1D_apply]
    exact h.trans (le_max_left _ _)
  have hMφ : ∀ t : ℝ, |φ t| ≤ Mφ := fun t => by
    have h := hCφ t; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hMφ' : ∀ t : ℝ, |deriv (φ : ℝ → ℝ) t| ≤ Mφ' := fun t => by
    have h := hCφ' t; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [← derivSchwartz1D_apply]
    exact h.trans (le_max_left _ _)
  let A : ℝ := Mg * Mφ
  let B : ℝ := Mg' * Mφ + Mg * Mφ'
  have hAnn : 0 ≤ A := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hBnn : 0 ≤ B := add_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  have hL2_val (k : ℕ) :
      ∫ x : ℝ, (dyadicTerm g φ hφ x₀ k x) ^ 2 ≤ (2 * R * A ^ 2) * ((2 : ℝ) ^ k)⁻¹ := by
    let r : ℝ := R * ((2 : ℝ) ^ k)⁻¹
    have hrnn : 0 ≤ r := by positivity
    let I : Set ℝ := Icc (x₀ - r) (x₀ + r)
    have hzero_out : ∀ x ∉ I, (dyadicTerm g φ hφ x₀ k x) ^ 2 = 0 := by
      intro x hx
      rw [dyadicTerm_apply]
      have hφ0 : φ ((2 : ℝ) ^ k * (x - x₀)) = 0 := by
        by_contra hnz
        have hle := hφ_supp _ (subset_tsupport _ hnz)
        rw [abs_mul, abs_of_pos (pow_pos two_pos k)] at hle
        have hdx : |x - x₀| ≤ r := by
          dsimp only [r]
          rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ (pow_pos two_pos k), mul_comm]
          exact hle
        rw [abs_le] at hdx
        exact hx ⟨by linarith, by linarith⟩
      rw [hφ0, mul_zero, zero_pow two_ne_zero]
    have hpt_le : ∀ x : ℝ, (dyadicTerm g φ hφ x₀ k x) ^ 2 ≤ I.indicator (fun _ => A ^ 2) x := by
      intro x
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx, dyadicTerm_apply, ← sq_abs, abs_mul]
        exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul (hMg x) (hMφ _) (abs_nonneg _) (le_max_right _ _)) 2
      · rw [indicator_of_notMem hx, hzero_out x hx]
    have hint_lhs : Integrable (fun x : ℝ => (dyadicTerm g φ hφ x₀ k x) ^ 2) volume := by
      simpa only [sq] using integrable_schwartz_mul (dyadicTerm g φ hφ x₀ k) (dyadicTerm g φ hφ x₀ k)
    have hint_rhs : Integrable (I.indicator (fun _ : ℝ => A ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hle := integral_mono hint_lhs hint_rhs hpt_le
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
    refine hle.trans_eq ?_
    dsimp only [r]; ring
  have hL2_deriv (k : ℕ) :
      ∫ x : ℝ, (deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x) ^ 2 ≤ (2 * R * B ^ 2) * (2 : ℝ) ^ k := by
    let r : ℝ := R * ((2 : ℝ) ^ k)⁻¹
    have hrnn : 0 ≤ r := by positivity
    let I : Set ℝ := Icc (x₀ - r) (x₀ + r)
    have hderiv_eq (x : ℝ) : deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x =
        deriv (g : ℝ → ℝ) x * φ ((2 : ℝ) ^ k * (x - x₀)) +
        g x * ((2 : ℝ) ^ k * deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀))) := by
      have h1 : HasDerivAt (g : ℝ → ℝ) (deriv (g : ℝ → ℝ) x) x := g.differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ k * (t - x₀)) ((2 : ℝ) ^ k) x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x₀).const_mul ((2 : ℝ) ^ k)
      have h2 : HasDerivAt (fun t : ℝ => φ ((2 : ℝ) ^ k * (t - x₀)))
          (deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀)) * (2 : ℝ) ^ k) x :=
        φ.differentiableAt.hasDerivAt.comp x hlin
      have hmul := h1.mul h2
      change deriv ((g : ℝ → ℝ) * fun t : ℝ => φ ((2 : ℝ) ^ k * (t - x₀))) x = _
      rw [hmul.deriv]
      ring
    have hzero_out : ∀ x ∉ I, (deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x) ^ 2 = 0 := by
      intro x hx
      have hnot_tsupp : x ∉ tsupport (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) := by
        intro hm
        have hsub : tsupport (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) ⊆ I :=
          closure_minimal (fun y hy => by
            rw [Function.mem_support, dyadicTerm_apply] at hy
            have hle := hφ_supp _ (subset_tsupport _ (right_ne_zero_of_mul hy))
            rw [abs_mul, abs_of_pos (pow_pos two_pos k)] at hle
            have hdx : |y - x₀| ≤ r := by
              dsimp only [r]
              rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ (pow_pos two_pos k), mul_comm]
              exact hle
            rw [abs_le] at hdx
            exact ⟨by linarith, by linarith⟩) isClosed_Icc
        exact hx (hsub hm)
      have hzeq : (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
      rw [hzeq.deriv_eq, deriv_const, zero_pow two_ne_zero]
    have hpt_le : ∀ x : ℝ, (deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x) ^ 2 ≤
        I.indicator (fun _ => (B * (2 : ℝ) ^ k) ^ 2) x := by
      intro x
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx, hderiv_eq x, ← sq_abs]
        have hs1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hbound : |deriv (g : ℝ → ℝ) x * φ ((2 : ℝ) ^ k * (x - x₀)) +
            g x * ((2 : ℝ) ^ k * deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀)))| ≤
            B * (2 : ℝ) ^ k := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos two_pos k : (0 : ℝ) < (2 : ℝ) ^ k)]
          have h1 : |deriv (g : ℝ → ℝ) x| * |φ ((2 : ℝ) ^ k * (x - x₀))| ≤
              (Mg' * Mφ) * (2 : ℝ) ^ k := by
            calc |deriv (g : ℝ → ℝ) x| * |φ ((2 : ℝ) ^ k * (x - x₀))|
                ≤ Mg' * Mφ := mul_le_mul (hMg' x) (hMφ _) (abs_nonneg _) (le_max_right _ _)
              _ ≤ (Mg' * Mφ) * (2 : ℝ) ^ k :=
                le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hs1
          have h2 : |g x| * ((2 : ℝ) ^ k * |deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀))|) ≤
              (Mg * Mφ') * (2 : ℝ) ^ k := by
            have h2a := mul_le_mul (hMg x) (hMφ' ((2 : ℝ) ^ k * (x - x₀))) (abs_nonneg _) (le_max_right _ _)
            calc |g x| * ((2 : ℝ) ^ k * |deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀))|)
                = (|g x| * |deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀))|) * (2 : ℝ) ^ k := by ring
              _ ≤ (Mg * Mφ') * (2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_right h2a (pow_pos two_pos k).le
          dsimp only [B]
          linarith
        exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
      · rw [indicator_of_notMem hx, hzero_out x hx]
    have hint_lhs : Integrable (fun x : ℝ => (deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x) ^ 2) volume := by
      simpa only [sq, derivSchwartz1D_apply] using
        integrable_schwartz_mul (derivSchwartz1D (dyadicTerm g φ hφ x₀ k))
          (derivSchwartz1D (dyadicTerm g φ hφ x₀ k))
    have hint_rhs : Integrable (I.indicator (fun _ : ℝ => (B * (2 : ℝ) ^ k) ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hle := integral_mono hint_lhs hint_rhs hpt_le
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
    refine hle.trans_eq ?_
    dsimp only [r]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    field_simp [h2ne]
    ring
  let C : ℝ := R * A * B
  have hCnn : 0 ≤ C := by positivity
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hq0 : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [inv_lt_one_iff₀]
    right
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hgram (j k : ℕ) :
      ‖inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
        (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))‖ ≤ C * q ^ Nat.dist j k := by
    have hle_case {a b : ℕ} (hab : a ≤ b) :
        ‖inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ a))
          (chiralOneParticleMap (dyadicTerm g φ hφ x₀ b))‖ ≤ C * q ^ (b - a) := by
      have hsq := chiralOneParticleMap_inner_norm_sq_le
        (dyadicTerm g φ hφ x₀ a) (dyadicTerm g φ hφ x₀ b)
      have h1 := hL2_deriv a
      have h2 := hL2_val b
      have hnn1 : 0 ≤ ∫ x : ℝ, (deriv (dyadicTerm g φ hφ x₀ a : ℝ → ℝ) x) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hnn2 : 0 ≤ ∫ x : ℝ, (dyadicTerm g φ hφ x₀ b x) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hprod := mul_le_mul h1 h2 hnn2 (by positivity)
      have hpow : (2 : ℝ) ^ a * ((2 : ℝ) ^ b)⁻¹ = (q ^ (b - a)) ^ 2 := by
        have hq2 : q ^ 2 = (2 : ℝ)⁻¹ := by
          dsimp only [q]; rw [inv_pow, Real.sq_sqrt (by norm_num)]
        rw [← pow_mul, mul_comm (b - a) 2, pow_mul, hq2, inv_pow,
          ← div_eq_mul_inv, div_eq_iff (pow_ne_zero b two_ne_zero)]
        have hsplit : (2 : ℝ) ^ b = (2 : ℝ) ^ a * (2 : ℝ) ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_of_le hab]
        rw [hsplit]
        field_simp [pow_ne_zero (b - a) two_ne_zero]
      have hbound_sq : ‖inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ a))
          (chiralOneParticleMap (dyadicTerm g φ hφ x₀ b))‖ ^ 2 ≤ (C * q ^ (b - a)) ^ 2 := by
        have hrhs : (2 * R * B ^ 2 * (2 : ℝ) ^ a) * (2 * R * A ^ 2 * ((2 : ℝ) ^ b)⁻¹) =
            4 * (C * q ^ (b - a)) ^ 2 := by
          calc (2 * R * B ^ 2 * (2 : ℝ) ^ a) * (2 * R * A ^ 2 * ((2 : ℝ) ^ b)⁻¹)
              = 4 * (R * A * B) ^ 2 * ((2 : ℝ) ^ a * ((2 : ℝ) ^ b)⁻¹) := by ring
            _ = 4 * (C * q ^ (b - a)) ^ 2 := by rw [hpow]; dsimp only [C]; ring
        linarith
      nlinarith [norm_nonneg (inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ a))
          (chiralOneParticleMap (dyadicTerm g φ hφ x₀ b))),
        mul_nonneg hCnn (pow_nonneg hq0.le (b - a))]
    by_cases hjk : j ≤ k
    · simpa only [Nat.dist_eq_sub_of_le hjk] using hle_case hjk
    · have hkj : k ≤ j := le_of_not_ge hjk
      rw [← inner_conj_symm, RCLike.norm_conj, Nat.dist_eq_sub_of_le_right hkj]
      exact hle_case hkj
  have hnorm_sq_bound (n : ℕ) :
      ‖chiralOneParticleMap (dyadicAvg g φ hφ x₀ n)‖ ^ 2 ≤
        (2 * C / (1 - q)) / ((n : ℝ) + 1) := by
    have havg_eq : chiralOneParticleMap (dyadicAvg g φ hφ x₀ n) =
        ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
          ∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k) := by
      unfold dyadicAvg
      rw [chiralOneParticleMap_smul, chiralOneParticleMap_sum]
    rw [havg_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hsum_sq : ‖∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k)‖ ^ 2 ≤
        ((n : ℝ) + 1) * (2 * C / (1 - q)) := by
      have hre : ‖∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k)‖ ^ 2 =
          (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
              (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))).re := by
        have hc := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
          (∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))
        rw [← RCLike.ofReal_pow, sum_inner] at hc
        simp_rw [inner_sum] at hc
        have hcr := congrArg (RCLike.re (K := ℂ)) hc
        rw [RCLike.ofReal_re] at hcr
        exact hcr.symm
      rw [hre]
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      have hrow (j : ℕ) :
          ‖∑ k ∈ Finset.range (n + 1),
              inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
                (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))‖ ≤ 2 * C / (1 - q) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∑ k ∈ Finset.range (n + 1),
            ‖inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
              (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))‖ ≤
            ∑ k ∈ Finset.range (n + 1), C * q ^ Nat.dist j k :=
          Finset.sum_le_sum fun k _ => hgram j k
        refine h1.trans ?_
        rw [← Finset.mul_sum]
        have hgeom : ∑ k ∈ Finset.range (n + 1), q ^ Nat.dist j k ≤ 2 / (1 - q) := by
          let S1 := (Finset.range (n + 1)).filter (fun k => k ≤ j)
          let S2 := (Finset.range (n + 1)).filter (fun k => j < k)
          have hsplit : ∑ k ∈ Finset.range (n + 1), q ^ Nat.dist j k =
              (∑ k ∈ S1, q ^ Nat.dist j k) + (∑ k ∈ S2, q ^ Nat.dist j k) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ j)]
            congr 1
            refine Finset.sum_congr (by ext k; simp [S2]) fun _ _ => rfl
          have hgeom_bound (N : ℕ) : ∑ m ∈ Finset.range N, q ^ m ≤ 1 / (1 - q) := by
            rw [geom_sum_eq hq1.ne]
            have h1q : 0 < 1 - q := sub_pos.mpr hq1
            have hrew : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le N]) h1q.le
          have hS1 : ∑ k ∈ S1, q ^ Nat.dist j k ≤ 1 / (1 - q) := by
            have hinj : Set.InjOn (fun k => j - k) (S1 : Set ℕ) := by
              intro a ha b hb heq
              have ha' : a ≤ j := (Finset.mem_filter.mp ha).2
              have hb' : b ≤ j := (Finset.mem_filter.mp hb).2
              have hsub : j - a = j - b := heq
              omega
            have hsub : S1.image (fun k => j - k) ⊆ Finset.range (j + 1) := by
              intro m hm
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              have hk' : k ≤ j := (Finset.mem_filter.mp hk).2
              exact Finset.mem_range.mpr (by omega)
            have heq : ∑ k ∈ S1, q ^ Nat.dist j k = ∑ m ∈ S1.image (fun k => j - k), q ^ m := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Nat.dist_eq_sub_of_le_right (Finset.mem_filter.mp hk).2]
            rw [heq]
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              pow_nonneg hq0.le _).trans (hgeom_bound (j + 1))
          have hS2 : ∑ k ∈ S2, q ^ Nat.dist j k ≤ 1 / (1 - q) := by
            have hinj : Set.InjOn (fun k => k - j) (S2 : Set ℕ) := by
              intro a ha b hb heq
              have ha' : j < a := (Finset.mem_filter.mp ha).2
              have hb' : j < b := (Finset.mem_filter.mp hb).2
              have hsub : a - j = b - j := heq
              omega
            have hsub : S2.image (fun k => k - j) ⊆ Finset.range (n + 1) := by
              intro m hm
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              have hk' : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
              exact Finset.mem_range.mpr (by omega)
            have heq : ∑ k ∈ S2, q ^ Nat.dist j k = ∑ m ∈ S2.image (fun k => k - j), q ^ m := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Nat.dist_eq_sub_of_le (le_of_lt (Finset.mem_filter.mp hk).2)]
            rw [heq]
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              pow_nonneg hq0.le _).trans (hgeom_bound (n + 1))
          calc ∑ k ∈ Finset.range (n + 1), q ^ Nat.dist j k
              = (∑ k ∈ S1, q ^ Nat.dist j k) + (∑ k ∈ S2, q ^ Nat.dist j k) := hsplit
            _ ≤ 1 / (1 - q) + 1 / (1 - q) := add_le_add hS1 hS2
            _ = 2 / (1 - q) := by ring
        calc C * ∑ k ∈ Finset.range (n + 1), q ^ Nat.dist j k
            ≤ C * (2 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom hCnn
          _ = 2 * C / (1 - q) := by ring
      calc ∑ j ∈ Finset.range (n + 1),
              ‖∑ k ∈ Finset.range (n + 1),
                inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
                  (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))‖
          ≤ ∑ _j ∈ Finset.range (n + 1), (2 * C / (1 - q)) := Finset.sum_le_sum fun j _ => hrow j
        _ = ((n : ℝ) + 1) * (2 * C / (1 - q)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (((n : ℝ) + 1)⁻¹) ^ 2 *
          ‖∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k)‖ ^ 2
        ≤ (((n : ℝ) + 1)⁻¹) ^ 2 * (((n : ℝ) + 1) * (2 * C / (1 - q))) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      _ = (2 * C / (1 - q)) / ((n : ℝ) + 1) := by field_simp [hnpos.ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_tend : Tendsto (fun n : ℕ => ‖chiralOneParticleMap (dyadicAvg g φ hφ x₀ n)‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) hnorm_sq_bound ?_
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * C / (1 - q))).congr
      fun n => by ring
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend

private theorem segalUnitaryGroup_tendsto_apply_generic {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    (hdense : Dense ((Submodule.span ℂ (Set.range (expVec (h := h))) :
      Submodule ℂ (BoseFockSpace h)) : Set (BoseFockSpace h)))
    {v : ℕ → h} {v₀ : h} (hv : Tendsto v atTop (𝓝 v₀)) (t : ℝ) (x : BoseFockSpace h) :
    Tendsto (fun n : ℕ => ((segalUnitaryGroup (v n)).U t).toClm x)
      atTop (𝓝 (((segalUnitaryGroup v₀).U t).toClm x)) := by
  have hexp_tend (w : h) :
      Tendsto (fun n : ℕ => ((segalUnitaryGroup (v n)).U t).toClm (expVec w))
        atTop (𝓝 (((segalUnitaryGroup v₀).U t).toClm (expVec w))) := by
    simp_rw [segalUnitaryGroup_expVec]
    have hnorm_t : Tendsto (fun n : ℕ => ‖v n‖) atTop (𝓝 ‖v₀‖) := hv.norm
    have hinner_t : Tendsto (fun n : ℕ => inner ℂ (v n) w) atTop (𝓝 (inner ℂ v₀ w)) :=
      hv.inner tendsto_const_nhds
    have hcoeff : Tendsto (fun n : ℕ => Complex.exp
        (((-(t ^ 2 / 2 * ‖v n‖ ^ 2) : ℝ) : ℂ) + Complex.I * (t : ℂ) * inner ℂ (v n) w))
        atTop (𝓝 (Complex.exp
        (((-(t ^ 2 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ) + Complex.I * (t : ℂ) * inner ℂ v₀ w))) := by
      refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun n : ℕ => ((-(t ^ 2 / 2 * ‖v n‖ ^ 2) : ℝ) : ℂ)) atTop
          (𝓝 (((-(t ^ 2 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.tendsto _).comp
          (((hnorm_t.pow 2).const_mul (t ^ 2 / 2)).neg)
      have h2 : Tendsto (fun n : ℕ => Complex.I * (t : ℂ) * inner ℂ (v n) w) atTop
          (𝓝 (Complex.I * (t : ℂ) * inner ℂ v₀ w)) :=
        hinner_t.const_mul (Complex.I * (t : ℂ))
      exact h1.add h2
    have hvec : Tendsto (fun n : ℕ => expVec (w + (Complex.I * (t : ℂ)) • v n)) atTop
        (𝓝 (expVec (w + (Complex.I * (t : ℂ)) • v₀))) :=
      (continuous_expVec.tendsto _).comp
        (tendsto_const_nhds.add (tendsto_const_nhds.smul hv))
    exact hcoeff.smul hvec
  have hspan (z : BoseFockSpace h) (hz : z ∈ Submodule.span ℂ (Set.range (expVec (h := h)))) :
      Tendsto (fun n : ℕ => ((segalUnitaryGroup (v n)).U t).toClm z)
        atTop (𝓝 (((segalUnitaryGroup v₀).U t).toClm z)) := by
    induction hz using Submodule.span_induction with
    | mem y hy => obtain ⟨w, rfl⟩ := hy; exact hexp_tend w
    | zero => simpa only [map_zero] using tendsto_const_nhds
    | add a b _ _ iha ihb => simpa only [map_add] using iha.add ihb
    | smul c a _ ih => simpa only [map_smul] using ih.const_smul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hz, hzx⟩ := hdense.exists_dist_lt x (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan z hz) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm] at hzx ⊢
  have h1 : ‖((segalUnitaryGroup (v n)).U t).toClm x - ((segalUnitaryGroup (v n)).U t).toClm z‖ =
      ‖x - z‖ := by
    rw [← map_sub, segalUnitaryGroup_norm]
  have h2 : ‖((segalUnitaryGroup v₀).U t).toClm z - ((segalUnitaryGroup v₀).U t).toClm x‖ =
      ‖x - z‖ := by
    rw [← map_sub, segalUnitaryGroup_norm, norm_sub_rev]
  have h3 : ‖((segalUnitaryGroup (v n)).U t).toClm z - ((segalUnitaryGroup v₀).U t).toClm z‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  have htri : ‖((segalUnitaryGroup (v n)).U t).toClm x - ((segalUnitaryGroup v₀).U t).toClm x‖ ≤
      ‖((segalUnitaryGroup (v n)).U t).toClm x - ((segalUnitaryGroup (v n)).U t).toClm z‖ +
      ‖((segalUnitaryGroup (v n)).U t).toClm z - ((segalUnitaryGroup v₀).U t).toClm z‖ +
      ‖((segalUnitaryGroup v₀).U t).toClm z - ((segalUnitaryGroup v₀).U t).toClm x‖ := by
    have hstep1 := norm_sub_le_norm_sub_add_norm_sub
      (((segalUnitaryGroup (v n)).U t).toClm x)
      (((segalUnitaryGroup (v n)).U t).toClm z)
      (((segalUnitaryGroup v₀).U t).toClm x)
    have hstep2 := norm_sub_le_norm_sub_add_norm_sub
      (((segalUnitaryGroup (v n)).U t).toClm z)
      (((segalUnitaryGroup v₀).U t).toClm z)
      (((segalUnitaryGroup v₀).U t).toClm x)
    linarith
  linarith

private theorem segalUnitaryGroup_tendsto_apply {v : ℕ → ChiralOneParticleSpace}
    {v₀ : ChiralOneParticleSpace} (hv : Tendsto v atTop (𝓝 v₀)) (t : ℝ) (x : ChiralFockSpace) :
    Tendsto (fun n : ℕ => ((segalUnitaryGroup (v n)).U t).toClm x)
      atTop (𝓝 (((segalUnitaryGroup v₀).U t).toClm x)) :=
  segalUnitaryGroup_tendsto_apply_generic dense_span_expVec_chiral hv t x

private theorem mem_chiralRegionVN_of_tendsto_apply {O : Set ℝ}
    {A : ℕ → ChiralFockSpace →L[ℂ] ChiralFockSpace}
    {A₀ : ChiralFockSpace →L[ℂ] ChiralFockSpace}
    (hmem : ∀ n : ℕ, A n ∈ chiralRegionVN O)
    (htend : ∀ x : ChiralFockSpace, Tendsto (fun n : ℕ => A n x) atTop (𝓝 (A₀ x))) :
    A₀ ∈ chiralRegionVN O := by
  intro B hB
  apply ContinuousLinearMap.ext
  intro x
  have hL : Tendsto (fun n : ℕ => B (A n x)) atTop (𝓝 (B (A₀ x))) :=
    (B.continuous.tendsto _).comp (htend x)
  have hR : Tendsto (fun n : ℕ => A n (B x)) atTop (𝓝 (A₀ (B x))) := htend (B x)
  have heq : (fun n : ℕ => B (A n x)) = fun n : ℕ => A n (B x) := by
    funext n
    exact congrArg (fun T : ChiralFockSpace →L[ℂ] ChiralFockSpace => T x) (hmem n B hB)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

theorem chiralRegionVN_remove_point (O : Set ℝ) (x₀ : ℝ) :
    chiralRegionVN (O \ {x₀}) = chiralRegionVN O := by
  apply le_antisymm
  · exact chiralRegionVN_isotony sdiff_subset
  · let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
    let φ : ChiralTestFn := b.hasCompactSupport.toSchwartzMap b.contDiff
    have hφ_cs : HasCompactSupport (φ : ℝ → ℝ) := b.hasCompactSupport
    have hgen : ∀ v ∈ chiralRegionOneParticle O, ∀ t : ℝ,
        ((segalUnitaryGroup v).U t).toClm ∈ chiralRegionVN (O \ {x₀}) := by
      rintro _ ⟨f, hf_cs, hf_supp, rfl⟩ t
      let fn : ℕ → ChiralTestFn := fun n => f - dyadicAvg f φ hφ_cs x₀ n
      have hfn_mem (n : ℕ) : chiralOneParticleMap (fn n) ∈ chiralRegionOneParticle (O \ {x₀}) := by
        have havg_cs : HasCompactSupport (dyadicAvg f φ hφ_cs x₀ n : ℝ → ℝ) := by
          refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
          rw [Function.mem_support, dyadicAvg_apply] at hx
          have hsum_nz : ∑ k ∈ Finset.range (n + 1), f x * φ ((2 : ℝ) ^ k * (x - x₀)) ≠ 0 :=
            right_ne_zero_of_mul hx
          by_contra hfx0
          have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hfx0
          apply hsum_nz
          simp [h0]
        have hfn_cs : HasCompactSupport (fn n : ℝ → ℝ) := hf_cs.sub havg_cs
        have hzero_near : ∀ x ∈ Metric.ball x₀ (((2 : ℝ) ^ n)⁻¹), fn n x = 0 := by
          intro x hx
          rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hx
          change f x - dyadicAvg f φ hφ_cs x₀ n x = 0
          rw [dyadicAvg_apply]
          have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
              φ ((2 : ℝ) ^ k * (x - x₀)) = 1 := by
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn
            have hmem : (2 : ℝ) ^ k * (x - x₀) ∈ Metric.closedBall (0 : ℝ) 1 := by
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
                abs_of_pos (pow_pos two_pos k)]
              have h1 : (2 : ℝ) ^ k * |x - x₀| ≤ (2 : ℝ) ^ n * |x - x₀| :=
                mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
              have h2 : (2 : ℝ) ^ n * |x - x₀| < 1 := by
                have := mul_lt_mul_of_pos_left hx (pow_pos two_pos n)
                rwa [mul_inv_cancel₀ (pow_ne_zero n two_ne_zero)] at this
              linarith
            exact b.one_of_mem_closedBall hmem
          have hsum : ∑ k ∈ Finset.range (n + 1), f x * φ ((2 : ℝ) ^ k * (x - x₀)) =
              ((n : ℝ) + 1) * f x := by
            calc ∑ k ∈ Finset.range (n + 1), f x * φ ((2 : ℝ) ^ k * (x - x₀))
                = ∑ _k ∈ Finset.range (n + 1), f x := Finset.sum_congr rfl fun k hk => by
                    rw [hterm k hk, mul_one]
              _ = ((n : ℝ) + 1) * f x := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0), one_mul,
            sub_self]
        have hfn_supp : tsupport (fn n : ℝ → ℝ) ⊆ O \ {x₀} := by
          intro x hx
          refine ⟨hf_supp ?_, ?_⟩
          · have hsub_s : Function.support (fn n : ℝ → ℝ) ⊆ tsupport (f : ℝ → ℝ) := by
              intro y hy
              rw [Function.mem_support] at hy
              by_contra hnot
              have hf0 : f y = 0 := image_eq_zero_of_notMem_tsupport hnot
              apply hy
              change f y - dyadicAvg f φ hφ_cs x₀ n y = 0
              rw [dyadicAvg_apply, hf0]
              simp
            exact closure_minimal hsub_s isClosed_closure hx
          · intro hx0
            rw [Set.mem_singleton_iff] at hx0
            rw [hx0] at hx
            have hnot : x₀ ∉ tsupport (fn n : ℝ → ℝ) := by
              rw [notMem_tsupport_iff_eventuallyEq]
              filter_upwards [Metric.ball_mem_nhds x₀ (inv_pos.mpr (pow_pos two_pos n))] with y hy
              exact hzero_near y hy
            exact hnot hx
        exact ⟨fn n, hfn_cs, hfn_supp, rfl⟩
      have hv_tend : Tendsto (fun n : ℕ => chiralOneParticleMap (fn n)) atTop
          (𝓝 (chiralOneParticleMap f)) := by
        have hsub : (fun n : ℕ => chiralOneParticleMap (fn n)) =
            fun n => chiralOneParticleMap f - chiralOneParticleMap (dyadicAvg f φ hφ_cs x₀ n) := by
          funext n; exact chiralOneParticleMap_sub f _
        rw [hsub]
        simpa only [sub_zero] using
          tendsto_const_nhds.sub (tendsto_chiralOneParticleMap_dyadicAvg f φ hφ_cs x₀)
      refine mem_chiralRegionVN_of_tendsto_apply (fun n => ?_)
        (segalUnitaryGroup_tendsto_apply hv_tend t)
      exact le_bicommutantVN (chiralRegionAlg (O \ {x₀}))
        (segalLocalAlgebra_generator_mem _ (hfn_mem n) t)
    have halg_le : chiralRegionAlg O ≤ (chiralRegionVN (O \ {x₀})).toStarSubalgebra := by
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
        (isClosed_centralizer _)
      rintro _ ⟨v, hv, t, rfl⟩
      exact hgen v hv t
    intro A hA B hB
    have hB_cent : B ∈ Set.centralizer (chiralRegionAlg O : Set _) := fun C hC =>
      (halg_le hC B hB).symm
    exact hA B hB_cent

private theorem dilationSL2R_zero : dilationSL2R 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilationSL2R]

private theorem dilationSL2R_add (s t : ℝ) :
    dilationSL2R (s + t) = dilationSL2R s * dilationSL2R t := by
  apply Subtype.ext
  ext i j
  change (dilationSL2R (s + t)).val i j = ((dilationSL2R s).val * (dilationSL2R t).val) i j
  fin_cases i <;> fin_cases j <;>
    simp [dilationSL2R, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  · congr 1; ring
  · congr 1; ring

private theorem dilationSL2R_inv (s : ℝ) : (dilationSL2R s)⁻¹ = dilationSL2R (-s) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← dilationSL2R_add, add_neg_cancel, dilationSL2R_zero]

private theorem mobiusReal_dilation (s x : ℝ) :
    mobiusReal (dilationSL2R s) x = Real.exp s * x := by
  unfold mobiusReal dilationSL2R
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, add_zero, zero_add]
  have hneg : Real.exp (-s / 2) = (Real.exp (s / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, div_inv_eq_mul]
  calc Real.exp (s / 2) * x * Real.exp (s / 2)
      = (Real.exp (s / 2) * Real.exp (s / 2)) * x := by ring
    _ = Real.exp s * x := by rw [← Real.exp_add, add_halves]

private theorem secondQuantizationEquiv_one_generic {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    (hdense : Dense ((Submodule.span ℂ (Set.range (expVec (h := h))) :
      Submodule ℂ (BoseFockSpace h)) : Set (BoseFockSpace h)))
    (T : h ≃ₗᵢ[ℂ] h) (hT : ∀ v : h, T v = v) (Ψ : BoseFockSpace h) :
    secondQuantizationEquiv T Ψ = Ψ := by
  refine hdense.induction ?_
    (isClosed_eq (secondQuantizationEquiv T).continuous continuous_id) Ψ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [secondQuantizationEquiv_apply, secondQuantization_expVec]
    exact congrArg expVec (hT w)
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, ih]

private theorem secondQuantizationEquiv_mul_generic {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    (hdense : Dense ((Submodule.span ℂ (Set.range (expVec (h := h))) :
      Submodule ℂ (BoseFockSpace h)) : Set (BoseFockSpace h)))
    (T₁ T₂ T₁₂ : h ≃ₗᵢ[ℂ] h) (hT : ∀ v : h, T₁₂ v = T₁ (T₂ v)) (Ψ : BoseFockSpace h) :
    secondQuantizationEquiv T₁₂ Ψ = secondQuantizationEquiv T₁ (secondQuantizationEquiv T₂ Ψ) := by
  refine hdense.induction ?_
    (isClosed_eq (secondQuantizationEquiv T₁₂).continuous
      ((secondQuantizationEquiv T₁).continuous.comp (secondQuantizationEquiv T₂).continuous)) Ψ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [secondQuantizationEquiv_apply, secondQuantizationEquiv_apply,
      secondQuantizationEquiv_apply, secondQuantization_expVec, secondQuantization_expVec,
      secondQuantization_expVec]
    exact congrArg expVec (hT w)
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, map_smul, ih]

private theorem chiralMobiusFockEquiv_one (Ψ : ChiralFockSpace) :
    chiralMobiusFockEquiv 1 Ψ = Ψ :=
  secondQuantizationEquiv_one_generic dense_span_expVec_chiral (chiralMobiusOneParticle 1)
    chiralMobiusOneParticle_one Ψ

private theorem chiralMobiusFockEquiv_mul (M₁ M₂ : SL2R) (Ψ : ChiralFockSpace) :
    chiralMobiusFockEquiv (M₁ * M₂) Ψ =
      chiralMobiusFockEquiv M₁ (chiralMobiusFockEquiv M₂ Ψ) :=
  secondQuantizationEquiv_mul_generic dense_span_expVec_chiral
    (chiralMobiusOneParticle M₁) (chiralMobiusOneParticle M₂) (chiralMobiusOneParticle (M₁ * M₂))
    (chiralMobiusOneParticle_mul M₁ M₂) Ψ

private def dilationUpperHalf (s : ℝ) (w : UpperHalfPoint) : UpperHalfPoint :=
  ⟨((Real.exp s : ℝ) : ℂ) * w.val, by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (Real.exp_pos s) w.property⟩

private theorem chiralDilationOneParticle_kernelVec (s : ℝ) (w : UpperHalfPoint) :
    chiralDilationOneParticle s (chiralKernelVec w) =
      ((Real.exp s : ℝ) : ℂ) • chiralKernelVec (dilationUpperHalf s w) := by
  change chiralMobiusCLM (dilationSL2R s) (chiralKernelVec w) = _
  rw [chiralMobiusCLM_kernelVec]
  have hden : mobiusKernelDenom (dilationSL2R s) w = ((Real.exp (-s / 2) : ℝ) : ℂ) := by
    unfold mobiusKernelDenom dilationSL2R
    simp
  have hpt : mobiusKernelPoint (dilationSL2R s) w = dilationUpperHalf s w := by
    apply Subtype.ext
    change (((dilationSL2R s).val 0 0 : ℂ) * w.val - ((dilationSL2R s).val 0 1 : ℂ)) /
        mobiusKernelDenom (dilationSL2R s) w = ((Real.exp s : ℝ) : ℂ) * w.val
    rw [hden]
    have h00 : ((dilationSL2R s).val 0 0 : ℂ) = ((Real.exp (s / 2) : ℝ) : ℂ) := by
      simp [dilationSL2R]
    have h01 : ((dilationSL2R s).val 0 1 : ℂ) = 0 := by simp [dilationSL2R]
    rw [h00, h01, sub_zero]
    have hdiv : ((Real.exp (s / 2) : ℝ) : ℂ) / ((Real.exp (-s / 2) : ℝ) : ℂ) =
        ((Real.exp s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, ← Real.exp_sub]
      congr 2; ring
    rw [mul_div_right_comm, hdiv]
  have hwt : mobiusKernelWeight (dilationSL2R s) w = ((Real.exp s : ℝ) : ℂ) := by
    unfold mobiusKernelWeight
    rw [hden, Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [sq, ← Real.exp_add, show -s / 2 + -s / 2 = -s by ring, Real.exp_neg, one_div, inv_inv]
  rw [hpt, hwt]

private theorem continuous_chiralDilationOneParticle_kernelVec (w : UpperHalfPoint) :
    Continuous (fun s : ℝ => chiralDilationOneParticle s (chiralKernelVec w)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let v : ℝ → ChiralOneParticleSpace := fun s => chiralDilationOneParticle s (chiralKernelVec w)
  have hv_norm (s : ℝ) : ‖v s‖ = ‖chiralKernelVec w‖ :=
    (chiralDilationOneParticle s).norm_map _
  have hinner_cont : Continuous (fun s : ℝ => inner ℂ (v s) (v s₀)) := by
    have hfn : (fun s : ℝ => inner ℂ (v s) (v s₀)) = fun s =>
        ((Real.exp s : ℝ) : ℂ) * ((Real.exp s₀ : ℝ) : ℂ) *
          (-1 / (2 * (Real.pi : ℂ) *
            ((dilationUpperHalf s w).val - starRingEnd ℂ (dilationUpperHalf s₀ w).val) ^ 2)) := by
      funext s
      dsimp only [v]
      rw [chiralDilationOneParticle_kernelVec s w, chiralDilationOneParticle_kernelVec s₀ w,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hne : (dilationUpperHalf s w).val - starRingEnd ℂ (dilationUpperHalf s₀ w).val ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [dilationUpperHalf, Complex.sub_im, Complex.conj_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
        have hpos : 0 < (Real.exp s + Real.exp s₀) * w.val.im :=
          mul_pos (add_pos (Real.exp_pos s) (Real.exp_pos s₀)) w.property
        linarith
      have hden : 2 * (Real.pi : ℂ) *
          ((dilationUpperHalf s w).val - starRingEnd ℂ (dilationUpperHalf s₀ w).val) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          (pow_ne_zero 2 hne)
      have hk := inner_chiralKernelVec (dilationUpperHalf s w) (dilationUpperHalf s₀ w)
      have hk' : inner ℂ (chiralKernelVec (dilationUpperHalf s w))
          (chiralKernelVec (dilationUpperHalf s₀ w)) =
          -1 / (2 * (Real.pi : ℂ) *
            ((dilationUpperHalf s w).val - starRingEnd ℂ (dilationUpperHalf s₀ w).val) ^ 2) := by
        rw [eq_div_iff hden, mul_comm]; exact hk
      rw [hk']; ring
    rw [hfn]
    refine ((Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const).mul ?_
    refine continuous_const.div ?_ fun s => ?_
    · exact continuous_const.mul
        ((((Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const).sub
          continuous_const).pow 2)
    · have hne : (dilationUpperHalf s w).val - starRingEnd ℂ (dilationUpperHalf s₀ w).val ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [dilationUpperHalf, Complex.sub_im, Complex.conj_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
        have hpos : 0 < (Real.exp s + Real.exp s₀) * w.val.im :=
          mul_pos (add_pos (Real.exp_pos s) (Real.exp_pos s₀)) w.property
        linarith
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        (pow_ne_zero 2 hne)
  have hsq : Tendsto (fun s : ℝ => ‖v s - v s₀‖ ^ 2) (𝓝 s₀) (𝓝 0) := by
    have hrew : (fun s : ℝ => ‖v s - v s₀‖ ^ 2) = fun s =>
        2 * ‖chiralKernelVec w‖ ^ 2 - 2 * (inner ℂ (v s) (v s₀)).re := by
      funext s
      rw [norm_sub_sq (𝕜 := ℂ), hv_norm s, hv_norm s₀]
      simp only [RCLike.re_to_complex]
      ring
    rw [hrew]
    have h0 : 2 * ‖chiralKernelVec w‖ ^ 2 - 2 * (inner ℂ (v s₀) (v s₀)).re = 0 := by
      have hself : (inner ℂ (v s₀) (v s₀)).re = ‖chiralKernelVec w‖ ^ 2 := by
        change RCLike.re (inner ℂ (v s₀) (v s₀)) = ‖chiralKernelVec w‖ ^ 2
        rw [inner_self_eq_norm_sq, hv_norm s₀]
      linarith
    rw [← h0]
    exact tendsto_const_nhds.sub
      ((Complex.continuous_re.tendsto _).comp (hinner_cont.tendsto s₀) |>.const_mul 2)
  have hnorm : Tendsto (fun s : ℝ => ‖v s - v s₀‖) (𝓝 s₀) (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hs
    exact hs.congr fun s => Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

private theorem continuous_chiralDilationOneParticle (ψ : ChiralOneParticleSpace) :
    Continuous (fun s : ℝ => chiralDilationOneParticle s ψ) := by
  let S : Submodule ℂ ChiralOneParticleSpace :=
    { carrier := {φ | Continuous (fun s : ℝ => chiralDilationOneParticle s φ)}
      add_mem' := fun {a b} ha hb => by
        change Continuous (fun s => chiralDilationOneParticle s (a + b))
        simp_rw [map_add]
        exact ha.add hb
      zero_mem' := by
        change Continuous (fun s => chiralDilationOneParticle s 0)
        simp_rw [map_zero]
        exact continuous_const
      smul_mem' := fun c {a} ha => by
        change Continuous (fun s => chiralDilationOneParticle s (c • a))
        simp_rw [map_smul]
        exact ha.const_smul c }
  have hclosed : IsClosed (S : Set ChiralOneParticleSpace) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    change Continuous (fun s : ℝ => chiralDilationOneParticle s φ)
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.mp hφ (ε / 3) (by positivity)
    rw [dist_eq_norm] at hdu
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := s₀)) (ε / 3)
      (by positivity)
    refine ⟨δ, hδ, fun {s} hs => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖chiralDilationOneParticle s φ - chiralDilationOneParticle s u‖ = ‖φ - u‖ := by
      rw [← map_sub, (chiralDilationOneParticle s).norm_map]
    have h2 : ‖chiralDilationOneParticle s₀ u - chiralDilationOneParticle s₀ φ‖ = ‖φ - u‖ := by
      rw [← map_sub, (chiralDilationOneParticle s₀).norm_map, norm_sub_rev]
    have h3 : ‖chiralDilationOneParticle s u - chiralDilationOneParticle s₀ u‖ < ε / 3 := by
      simpa [dist_eq_norm] using hball hs
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (chiralDilationOneParticle s φ) (chiralDilationOneParticle s u)
      (chiralDilationOneParticle s₀ φ)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (chiralDilationOneParticle s u) (chiralDilationOneParticle s₀ u)
      (chiralDilationOneParticle s₀ φ)
    linarith
  have hspan : (Submodule.span ℂ (Set.range chiralKernelVec) : Set ChiralOneParticleSpace) ⊆
      (S : Set ChiralOneParticleSpace) := by
    change (Submodule.span ℂ (Set.range chiralKernelVec) : Submodule ℂ ChiralOneParticleSpace) ≤ S
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact continuous_chiralDilationOneParticle_kernelVec w
  have htop : (Set.univ : Set ChiralOneParticleSpace) ⊆ (S : Set ChiralOneParticleSpace) := by
    rw [← dense_span_chiralKernelVec.closure_eq]
    exact closure_minimal hspan hclosed
  exact htop (Set.mem_univ ψ)

private theorem continuous_chiralDilationFock (Ψ : ChiralFockSpace) :
    Continuous (fun s : ℝ => chiralMobiusFockEquiv (dilationSL2R s) Ψ) := by
  let S : Submodule ℂ ChiralFockSpace :=
    { carrier := {Φ | Continuous (fun s : ℝ => chiralMobiusFockEquiv (dilationSL2R s) Φ)}
      add_mem' := fun {a b} ha hb => by
        change Continuous (fun s => chiralMobiusFockEquiv (dilationSL2R s) (a + b))
        simp_rw [map_add]
        exact ha.add hb
      zero_mem' := by
        change Continuous (fun s => chiralMobiusFockEquiv (dilationSL2R s) 0)
        simp_rw [map_zero]
        exact continuous_const
      smul_mem' := fun c {a} ha => by
        change Continuous (fun s => chiralMobiusFockEquiv (dilationSL2R s) (c • a))
        simp_rw [map_smul]
        exact ha.const_smul c }
  have hclosed : IsClosed (S : Set ChiralFockSpace) := by
    rw [← closure_subset_iff_isClosed]
    intro Φ hΦ
    change Continuous (fun s : ℝ => chiralMobiusFockEquiv (dilationSL2R s) Φ)
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.mp hΦ (ε / 3) (by positivity)
    rw [dist_eq_norm] at hdu
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := s₀)) (ε / 3)
      (by positivity)
    refine ⟨δ, hδ, fun {s} hs => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖chiralMobiusFockEquiv (dilationSL2R s) Φ -
        chiralMobiusFockEquiv (dilationSL2R s) u‖ = ‖Φ - u‖ := by
      rw [← map_sub, (chiralMobiusFockEquiv (dilationSL2R s)).norm_map]
    have h2 : ‖chiralMobiusFockEquiv (dilationSL2R s₀) u -
        chiralMobiusFockEquiv (dilationSL2R s₀) Φ‖ = ‖Φ - u‖ := by
      rw [← map_sub, (chiralMobiusFockEquiv (dilationSL2R s₀)).norm_map, norm_sub_rev]
    have h3 : ‖chiralMobiusFockEquiv (dilationSL2R s) u -
        chiralMobiusFockEquiv (dilationSL2R s₀) u‖ < ε / 3 := by
      simpa [dist_eq_norm] using hball hs
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (chiralMobiusFockEquiv (dilationSL2R s) Φ)
      (chiralMobiusFockEquiv (dilationSL2R s) u)
      (chiralMobiusFockEquiv (dilationSL2R s₀) Φ)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (chiralMobiusFockEquiv (dilationSL2R s) u)
      (chiralMobiusFockEquiv (dilationSL2R s₀) u)
      (chiralMobiusFockEquiv (dilationSL2R s₀) Φ)
    linarith
  have hspan : (Submodule.span ℂ (Set.range (expVec (h := ChiralOneParticleSpace))) :
      Set ChiralFockSpace) ⊆ (S : Set ChiralFockSpace) := by
    change (Submodule.span ℂ (Set.range (expVec (h := ChiralOneParticleSpace))) :
      Submodule ℂ ChiralFockSpace) ≤ S
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have heq : (fun s : ℝ => chiralMobiusFockEquiv (dilationSL2R s) (expVec w)) =
        fun s => expVec (chiralDilationOneParticle s w) := by
      funext s
      change secondQuantization ChiralOneParticleSpace
        (chiralDilationOneParticle s).toLinearIsometry (expVec w) = _
      exact secondQuantization_expVec _ w
    change Continuous (fun s : ℝ => chiralMobiusFockEquiv (dilationSL2R s) (expVec w))
    rw [heq]
    exact continuous_expVec.comp (continuous_chiralDilationOneParticle w)
  have htop : (Set.univ : Set ChiralFockSpace) ⊆ (S : Set ChiralFockSpace) := by
    rw [← dense_span_expVec_chiral.closure_eq]
    exact closure_minimal hspan hclosed
  exact htop (Set.mem_univ Ψ)

private def chiralDilationGroup : StronglyContUnitaryGroup ChiralFockSpace where
  U t :=
    { toClm := (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).toLinearIsometry.toContinuousLinearMap
      inner_preserving := fun x y =>
        (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).inner_map_map x y
      surjective := (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).surjective }
  map_zero := by
    apply UnitaryOp.ext'
    ext x
    change chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * 0)) x = x
    rw [mul_zero, dilationSL2R_zero, chiralMobiusFockEquiv_one]
  map_add s t := by
    ext x
    change chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * (s + t))) x =
      chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * s))
        (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t)) x)
    have hmul : dilationSL2R (-2 * Real.pi * (s + t)) =
        dilationSL2R (-2 * Real.pi * s) * dilationSL2R (-2 * Real.pi * t) := by
      rw [← dilationSL2R_add]; congr 1; ring
    rw [hmul, chiralMobiusFockEquiv_mul]
  strong_continuity x :=
    (continuous_chiralDilationFock x).comp (continuous_const.mul continuous_id)

private def chiralDilationPVM : BorelPVM ChiralFockSpace :=
  let : Nontrivial ChiralFockSpace := segalFockNontrivial
  stoneSpectralPVMB (stonesEquivB.symm chiralDilationGroup)

private theorem stoneGroupB_chiralDilationPVM :
    BorelPVM.stoneGroupB chiralDilationPVM = chiralDilationGroup := by
  have : Nontrivial ChiralFockSpace := segalFockNontrivial
  change stonesEquivB (stonesEquivB.symm chiralDilationGroup) = chiralDilationGroup
  exact stonesEquivB.apply_symm_apply chiralDilationGroup

private theorem chiralDilationCalculus_unitary (t : ℝ) (x : ChiralFockSpace) :
    (borelRealSpectralCalculus chiralDilationPVM).unitary t x =
      chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t)) x := by
  rw [borelRealSpectralCalculus_unitary_eq, stoneGroupB_chiralDilationPVM]
  rfl

private theorem chiralDilationCalculus_unitary_vacuum (t : ℝ) :
    (borelRealSpectralCalculus chiralDilationPVM).unitary t chiralVacuum = chiralVacuum := by
  rw [chiralDilationCalculus_unitary]
  exact secondQuantization_vacuum (h := ChiralOneParticleSpace) _

private theorem chiralDilationOneParticle_oneParticleMap_memLp (s : ℝ) (f : ChiralTestFn) :
    MemLp (fun ξ : ℝ => ((Real.exp s : ℝ) : ℂ) * chiralMomentumFn f (Real.exp s * ξ)) 2
      chiralMomentumMeasure := by
  have hcont : Continuous (fun ξ : ℝ =>
      ((Real.exp s : ℝ) : ℂ) * chiralMomentumFn f (Real.exp s * ξ)) :=
    continuous_const.mul
      ((fourierInv (toComplexSchwartz1D f)).continuous.comp (continuous_const.mul continuous_id))
  refine memLp_chiral_of_integrableOn hcont.aestronglyMeasurable ?_
  have hbase : IntegrableOn (fun η : ℝ => 2 * Real.pi * η * ‖chiralMomentumFn f η‖ ^ 2)
      (Ioi (0 : ℝ)) volume := by
    have hm := (memLp_two_iff_integrable_sq_norm (chiralMomentumFn_memLp f).aestronglyMeasurable).mp
      (chiralMomentumFn_memLp f)
    unfold chiralMomentumMeasure at hm
    rw [integrable_withDensity_iff_integrable_smul' measurable_chiralWeight
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hm
    refine hm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with η hη
    have hηpos : 0 < η := hη
    change (ENNReal.ofReal (2 * Real.pi * η)).toReal • ‖chiralMomentumFn f η‖ ^ 2 = _
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hsub : Integrable (fun ξ : ℝ =>
      (Ioi (0 : ℝ)).indicator (fun η => 2 * Real.pi * η * ‖chiralMomentumFn f η‖ ^ 2)
        (Real.exp s * ξ)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hbase).comp_mul_left' (Real.exp_pos s).ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (hsub.const_mul (Real.exp s)).congr (ae_of_all _ fun ξ => ?_)
  by_cases hξ : 0 < ξ
  · have hmul_pos : 0 < Real.exp s * ξ := mul_pos (Real.exp_pos s) hξ
    simp only [Set.indicator_of_mem (show ξ ∈ Ioi (0 : ℝ) from hξ),
      Set.indicator_of_mem (show Real.exp s * ξ ∈ Ioi (0 : ℝ) from hmul_pos),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
    ring
  · have hmul_np : ¬(0 < Real.exp s * ξ) := fun h => hξ (pos_of_mul_pos_right h (Real.exp_pos s).le)
    simp only [Set.indicator_of_notMem (show ξ ∉ Ioi (0 : ℝ) from hξ),
      Set.indicator_of_notMem (show Real.exp s * ξ ∉ Ioi (0 : ℝ) from hmul_np), mul_zero]

private theorem chiralKernelVec_coeFn (w : UpperHalfPoint) :
    (chiralKernelVec w : ℝ → ℂ) =ᵐ[chiralMomentumMeasure] chiralKernelFn w :=
  (chiralKernelFn_memLp w).coeFn_toLp

private theorem chiralDilationOneParticle_oneParticleMap_coeFn (s : ℝ) (f : ChiralTestFn) :
    (chiralDilationOneParticle s (chiralOneParticleMap f) : ℝ → ℂ) =ᵐ[chiralMomentumMeasure]
      fun ξ : ℝ => ((Real.exp s : ℝ) : ℂ) * chiralMomentumFn f (Real.exp s * ξ) := by
  let ψs : ChiralOneParticleSpace :=
    (chiralDilationOneParticle_oneParticleMap_memLp s f).toLp
      (fun ξ => ((Real.exp s : ℝ) : ℂ) * chiralMomentumFn f (Real.exp s * ξ))
  have heq : chiralDilationOneParticle s (chiralOneParticleMap f) = ψs := by
    apply ext_inner_left ℂ
    intro v
    refine dense_span_chiralKernelVec.induction ?_
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) v
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      have hL : inner ℂ (chiralKernelVec w) (chiralDilationOneParticle s (chiralOneParticleMap f)) =
          ((Real.exp (-s) : ℝ) : ℂ) *
            inner ℂ (chiralKernelVec (dilationUpperHalf (-s) w)) (chiralOneParticleMap f) := by
        have hunit : inner ℂ (chiralKernelVec w)
            (chiralDilationOneParticle s (chiralOneParticleMap f)) =
            inner ℂ (chiralDilationOneParticle (-s) (chiralKernelVec w))
              (chiralOneParticleMap f) := by
          rw [← (chiralDilationOneParticle (-s)).inner_map_map]
          congr 1
          change chiralMobiusOneParticle (dilationSL2R (-s))
            (chiralMobiusOneParticle (dilationSL2R s) (chiralOneParticleMap f)) = _
          rw [← chiralMobiusOneParticle_mul, ← dilationSL2R_add, neg_add_cancel,
            dilationSL2R_zero, chiralMobiusOneParticle_one]
        rw [hunit, chiralDilationOneParticle_kernelVec (-s) w, inner_smul_left,
          Complex.conj_ofReal]
      rw [hL, chiralOneParticle_inner_eq, chiralOneParticle_inner_eq]
      have hcoe_w := ae_Ioi_of_ae_chiralMomentum (chiralKernelVec_coeFn w)
      have hcoe_ws := ae_Ioi_of_ae_chiralMomentum
        (chiralKernelVec_coeFn (dilationUpperHalf (-s) w))
      have hcoe_f := ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn f)
      have hcoe_ψs := ae_Ioi_of_ae_chiralMomentum
        (chiralDilationOneParticle_oneParticleMap_memLp s f).coeFn_toLp
      have h1 : ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ : ℝ) : ℂ) *
          (starRingEnd ℂ ((chiralKernelVec (dilationUpperHalf (-s) w) : ℝ → ℂ) ξ) *
            (chiralOneParticleMap f : ℝ → ℂ) ξ) =
          ∫ η in Ioi (0 : ℝ), ((2 * Real.pi * η : ℝ) : ℂ) *
            (starRingEnd ℂ (chiralKernelFn (dilationUpperHalf (-s) w) η) *
              chiralMomentumFn f η) := by
        refine integral_congr_ae ?_
        filter_upwards [hcoe_ws, hcoe_f] with η h1 h2; rw [h1, h2]
      have h2 : ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ : ℝ) : ℂ) *
          (starRingEnd ℂ ((chiralKernelVec w : ℝ → ℂ) ξ) * (ψs : ℝ → ℂ) ξ) =
          ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ : ℝ) : ℂ) *
            (starRingEnd ℂ (chiralKernelFn w ξ) *
              (((Real.exp s : ℝ) : ℂ) * chiralMomentumFn f (Real.exp s * ξ))) := by
        refine integral_congr_ae ?_
        filter_upwards [hcoe_w, hcoe_ψs] with ξ h1 h2; rw [h1, h2]
      rw [h1, h2]
      let g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun η : ℝ =>
        ((2 * Real.pi * η : ℝ) : ℂ) *
          (starRingEnd ℂ (chiralKernelFn (dilationUpperHalf (-s) w) η) * chiralMomentumFn f η))
      have hcomp := Measure.integral_comp_mul_left g (Real.exp s)
      rw [abs_inv, abs_of_pos (Real.exp_pos s), ← Real.exp_neg, Complex.real_smul] at hcomp
      have hR_eq : ∫ η in Ioi (0 : ℝ), ((2 * Real.pi * η : ℝ) : ℂ) *
          (starRingEnd ℂ (chiralKernelFn (dilationUpperHalf (-s) w) η) * chiralMomentumFn f η) =
          ∫ η : ℝ, g η := (integral_indicator measurableSet_Ioi).symm
      rw [hR_eq, ← hcomp]
      have hL_ind : ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ : ℝ) : ℂ) *
          (starRingEnd ℂ (chiralKernelFn w ξ) *
            (((Real.exp s : ℝ) : ℂ) * chiralMomentumFn f (Real.exp s * ξ))) =
          ∫ ξ : ℝ, g (Real.exp s * ξ) := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        by_cases hξ : 0 < ξ
        · have hmul_pos : 0 < Real.exp s * ξ := mul_pos (Real.exp_pos s) hξ
          simp only [g, Set.indicator_of_mem (show ξ ∈ Ioi (0 : ℝ) from hξ),
            Set.indicator_of_mem (show Real.exp s * ξ ∈ Ioi (0 : ℝ) from hmul_pos)]
          have hk_eq : chiralKernelFn (dilationUpperHalf (-s) w) (Real.exp s * ξ) =
              chiralKernelFn w ξ := by
            unfold chiralKernelFn dilationUpperHalf
            congr 1
            simp only [map_mul, Complex.conj_ofReal]
            have hcancel : Complex.exp (s : ℂ) * Complex.exp (-(s : ℂ)) = 1 := by
              rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
            push_cast
            linear_combination -2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I *
              starRingEnd ℂ w.val * hcancel
          rw [hk_eq]
          simp only [Complex.ofReal_mul]
          ring
        · have hmul_np : ¬(0 < Real.exp s * ξ) :=
            fun h => hξ (pos_of_mul_pos_right h (Real.exp_pos s).le)
          simp only [g, Set.indicator_of_notMem (show ξ ∉ Ioi (0 : ℝ) from hξ),
            Set.indicator_of_notMem (show Real.exp s * ξ ∉ Ioi (0 : ℝ) from hmul_np)]
      rw [hL_ind]
    | zero => simp
    | add a b _ _ iha ihb => rw [inner_add_left, inner_add_left, iha, ihb]
    | smul c a _ ih => rw [inner_smul_left, inner_smul_left, ih]
  rw [heq]
  exact (chiralDilationOneParticle_oneParticleMap_memLp s f).coeFn_toLp

private def reflectUpperHalf (w : UpperHalfPoint) : UpperHalfPoint :=
  ⟨-starRingEnd ℂ w.val, by
    rw [Complex.neg_im, Complex.conj_im, neg_neg]
    exact w.property⟩

private theorem chiralReflectionOneParticle_kernelVec (w : UpperHalfPoint) :
    chiralReflectionOneParticle.toFun (chiralKernelVec w) =
      -(chiralKernelVec (reflectUpperHalf w)) := by
  apply Lp.ext
  filter_upwards [chiralReflectionFun_coeFn (chiralKernelVec w),
    chiralKernelVec_coeFn w,
    chiralKernelVec_coeFn (reflectUpperHalf w),
    Lp.coeFn_neg (chiralKernelVec (reflectUpperHalf w))] with ξ h1 h2 h3 hneg
  change (chiralReflectionFun (chiralKernelVec w) : ℝ → ℂ) ξ =
    ((-(chiralKernelVec (reflectUpperHalf w)) : ChiralOneParticleSpace) : ℝ → ℂ) ξ
  rw [h1, h2, hneg, Pi.neg_apply, h3]
  unfold chiralKernelFn reflectUpperHalf
  rw [← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
  ring

private theorem chiralReflectionOneParticle_comm_dilation (s : ℝ) (ψ : ChiralOneParticleSpace) :
    chiralReflectionOneParticle.toFun (chiralDilationOneParticle s ψ) =
      chiralDilationOneParticle s (chiralReflectionOneParticle.toFun ψ) := by
  refine dense_span_chiralKernelVec.induction ?_
    (isClosed_eq (chiralReflectionOneParticle.continuous.comp
        (chiralDilationOneParticle s).continuous)
      ((chiralDilationOneParticle s).continuous.comp
        chiralReflectionOneParticle.continuous)) ψ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [chiralDilationOneParticle_kernelVec, chiralReflectionOneParticle_kernelVec, map_neg,
      chiralDilationOneParticle_kernelVec]
    change (antiunitaryEquiv chiralReflectionOneParticle)
      (((Real.exp s : ℝ) : ℂ) • chiralKernelVec (dilationUpperHalf s w)) = _
    rw [map_smulₛₗ, Complex.conj_ofReal]
    change ((Real.exp s : ℝ) : ℂ) •
        chiralReflectionOneParticle.toFun (chiralKernelVec (dilationUpperHalf s w)) = _
    rw [chiralReflectionOneParticle_kernelVec, smul_neg]
    have hpt : reflectUpperHalf (dilationUpperHalf s w) =
        dilationUpperHalf s (reflectUpperHalf w) := by
      apply Subtype.ext
      simp only [reflectUpperHalf, dilationUpperHalf, map_mul, Complex.conj_ofReal, mul_neg]
    rw [hpt]
  | zero =>
    change (antiunitaryEquiv chiralReflectionOneParticle) (chiralDilationOneParticle s 0) =
      chiralDilationOneParticle s ((antiunitaryEquiv chiralReflectionOneParticle) 0)
    rw [map_zero, map_zero, map_zero]
  | add a b _ _ iha ihb =>
    change (antiunitaryEquiv chiralReflectionOneParticle) (chiralDilationOneParticle s (a + b)) =
      chiralDilationOneParticle s ((antiunitaryEquiv chiralReflectionOneParticle) (a + b))
    rw [map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) iha ihb
  | smul c a _ ih =>
    change (antiunitaryEquiv chiralReflectionOneParticle) (chiralDilationOneParticle s (c • a)) =
      chiralDilationOneParticle s ((antiunitaryEquiv chiralReflectionOneParticle) (c • a))
    rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul]
    exact congrArg (starRingEnd ℂ c • ·) ih

private theorem chiralReflectionFock_comm_dilation (s : ℝ) (Ψ : ChiralFockSpace) :
    chiralReflectionFock.toFun (chiralMobiusFockEquiv (dilationSL2R s) Ψ) =
      chiralMobiusFockEquiv (dilationSL2R s) (chiralReflectionFock.toFun Ψ) := by
  refine dense_span_expVec_chiral.induction ?_
    (isClosed_eq (chiralReflectionFock.continuous.comp
        (chiralMobiusFockEquiv (dilationSL2R s)).continuous)
      ((chiralMobiusFockEquiv (dilationSL2R s)).continuous.comp
        chiralReflectionFock.continuous)) Ψ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    change FockAntiunitary.lift ChiralOneParticleSpace chiralReflectionOneParticle
        (secondQuantization ChiralOneParticleSpace (chiralDilationOneParticle s).toLinearIsometry
          (expVec w)) =
      secondQuantization ChiralOneParticleSpace (chiralDilationOneParticle s).toLinearIsometry
        (FockAntiunitary.lift ChiralOneParticleSpace chiralReflectionOneParticle (expVec w))
    rw [secondQuantization_expVec, lift_expVec, lift_expVec, secondQuantization_expVec]
    exact congrArg expVec (chiralReflectionOneParticle_comm_dilation s w)
  | zero =>
    change (antiunitaryEquiv chiralReflectionFock) (chiralMobiusFockEquiv (dilationSL2R s) 0) =
      chiralMobiusFockEquiv (dilationSL2R s) ((antiunitaryEquiv chiralReflectionFock) 0)
    rw [map_zero, map_zero, map_zero]
  | add a b _ _ iha ihb =>
    change (antiunitaryEquiv chiralReflectionFock)
        (chiralMobiusFockEquiv (dilationSL2R s) (a + b)) =
      chiralMobiusFockEquiv (dilationSL2R s) ((antiunitaryEquiv chiralReflectionFock) (a + b))
    rw [map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) iha ihb
  | smul c a _ ih =>
    change (antiunitaryEquiv chiralReflectionFock)
        (chiralMobiusFockEquiv (dilationSL2R s) (c • a)) =
      chiralMobiusFockEquiv (dilationSL2R s) ((antiunitaryEquiv chiralReflectionFock) (c • a))
    rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul]
    exact congrArg (starRingEnd ℂ c • ·) ih

private theorem chiralReflectionFock_comm_dilationPVM (t : ℝ) (Ψ : ChiralFockSpace) :
    chiralReflectionFock.toFun (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm Ψ) =
      ((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralReflectionFock.toFun Ψ) := by
  rw [stoneGroupB_chiralDilationPVM]
  exact chiralReflectionFock_comm_dilation (-2 * Real.pi * t) Ψ

private theorem chiralReflectionFock_vacuum :
    chiralReflectionFock.toFun chiralVacuum = chiralVacuum := by
  change FockAntiunitary.lift ChiralOneParticleSpace chiralReflectionOneParticle
    (vacuum ChiralOneParticleSpace) = vacuum ChiralOneParticleSpace
  rw [← expVec_zero, lift_expVec]
  congr 1
  exact (antiunitaryEquiv chiralReflectionOneParticle).map_zero

private def reflectTestFn (f : ChiralTestFn) : ChiralTestFn where
  toFun x := -f (-x)
  smooth' := (f.smooth'.comp contDiff_neg).neg
  decay' k n := by
    obtain ⟨C, hC⟩ := f.decay' k n
    refine ⟨C, fun x => ?_⟩
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (-(fun t : ℝ => f (-t))) x‖ ≤ C
    rw [iteratedFDeriv_neg_apply, norm_neg]
    have hfs : ContDiff ℝ (↑(⊤ : ℕ∞)) (f : ℝ → ℝ) := f.smooth'
    have hneg_norm : ‖iteratedFDeriv ℝ n (fun t : ℝ => f (-t)) x‖ =
        ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) (-x)‖ := by
      have h1 := congrFun (iteratedFDeriv_comp_const_smul (-1 : ℝ)
        (hfs.of_le (by simp : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞)))) x
      have heq : (fun t : ℝ => f (-t)) = fun t : ℝ => f ((-1 : ℝ) • t) := by
        funext t; simp
      rw [heq, h1, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, neg_one_smul]
    rw [hneg_norm]
    have hC' : ‖-x‖ ^ k * ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) (-x)‖ ≤ C := hC (-x)
    simpa only [norm_neg] using hC'

private theorem reflectTestFn_apply (f : ChiralTestFn) (x : ℝ) :
    reflectTestFn f x = -f (-x) := rfl

private theorem chiralReflectionOneParticle_oneParticleMap (f : ChiralTestFn) :
    chiralReflectionOneParticle.toFun (chiralOneParticleMap f) =
      chiralOneParticleMap (reflectTestFn f) := by
  apply Lp.ext
  filter_upwards [chiralReflectionFun_coeFn (chiralOneParticleMap f),
    chiralOneParticleMap_coeFn f, chiralOneParticleMap_coeFn (reflectTestFn f)] with ξ h1 h2 h3
  change (chiralReflectionFun (chiralOneParticleMap f) : ℝ → ℂ) ξ =
    (chiralOneParticleMap (reflectTestFn f) : ℝ → ℂ) ξ
  rw [h1, h2, h3]
  unfold chiralMomentumFn
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq', ← integral_conj, ← integral_neg]
  let F : ℝ → ℂ := fun y =>
    -(starRingEnd ℂ (Complex.exp (((2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) •
      (toComplexSchwartz1D f) y))
  have hneg_sub : ∫ y : ℝ, F y = ∫ x : ℝ, F (-x) := by
    have hcomp := Measure.integral_comp_mul_left F (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    exact hcomp.symm
  change ∫ y : ℝ, F y = _
  rw [hneg_sub]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [F]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, map_mul, toComplexSchwartz1D_apply,
    reflectTestFn_apply, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
    Complex.ofReal_neg, mul_neg, map_neg]
  have hexp : -(-((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I := by ring
  rw [hexp]

private theorem antiunitaryConj_chiralReflectionFock_segalUnitaryGroup
    (v : ChiralOneParticleSpace) (t : ℝ) :
    antiunitaryConj chiralReflectionFock (((segalUnitaryGroup v).U t).toClm) =
      ((segalUnitaryGroup (chiralReflectionOneParticle.toFun v)).U (-t)).toClm := by
  let Θ := chiralReflectionFock
  let Θ₁ := chiralReflectionOneParticle
  apply ContinuousLinearMap.ext
  intro x
  refine dense_span_expVec_chiral.induction ?_
    (isClosed_eq (antiunitaryConj Θ (((segalUnitaryGroup v).U t).toClm)).continuous
      ((segalUnitaryGroup (Θ₁.toFun v)).U (-t)).toClm.continuous) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [antiunitaryConj_apply]
    have hΘw : Θ.toFun (expVec w) = expVec (Θ₁.toFun w) := lift_expVec Θ₁ w
    rw [hΘw, segalUnitaryGroup_expVec v (Θ₁.toFun w) t, segalUnitaryGroup_expVec (Θ₁.toFun v) w (-t)]
    change (antiunitaryEquiv Θ) (_ • expVec _) = _
    rw [map_smulₛₗ]
    change _ • FockAntiunitary.lift ChiralOneParticleSpace Θ₁
      (expVec (Θ₁.toFun w + (Complex.I * (t : ℂ)) • v)) = _
    rw [lift_expVec]
    have hvec : Θ₁.toFun (Θ₁.toFun w + (Complex.I * (t : ℂ)) • v) =
        w + (Complex.I * ((-t : ℝ) : ℂ)) • Θ₁.toFun v := by
      change (antiunitaryEquiv Θ₁) (Θ₁.toFun w + (Complex.I * (t : ℂ)) • v) = _
      rw [map_add, map_smulₛₗ]
      change Θ₁.toFun (Θ₁.toFun w) + starRingEnd ℂ (Complex.I * (t : ℂ)) • Θ₁.toFun v = _
      rw [Θ₁.involution, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2
      push_cast; ring
    have hcoef : starRingEnd ℂ (Complex.exp ((-(t ^ 2 / 2 * ‖v‖ ^ 2) : ℝ) +
        Complex.I * (t : ℂ) * inner ℂ v (Θ₁.toFun w))) =
        Complex.exp ((-((-t) ^ 2 / 2 * ‖Θ₁.toFun v‖ ^ 2) : ℝ) +
          Complex.I * ((-t : ℝ) : ℂ) * inner ℂ (Θ₁.toFun v) w) := by
      rw [← Complex.exp_conj, map_add, Complex.conj_ofReal, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Θ₁.norm_map, neg_sq]
      have hinn : starRingEnd ℂ (inner ℂ v (Θ₁.toFun w)) = inner ℂ (Θ₁.toFun v) w := by
        rw [inner_conj_symm]
        have h := Θ₁.antiunitary v (Θ₁.toFun w)
        rw [Θ₁.involution] at h
        exact h.symm
      rw [hinn]
      congr 1
      push_cast; ring
    rw [hvec, hcoef]
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, ih]

private theorem antiunitaryConj_chiralReflectionFock_regionAlg_Ioi :
    antiunitaryConj chiralReflectionFock '' (chiralRegionAlg (Ioi (0 : ℝ)) : Set _) =
      (chiralRegionAlg (Iio (0 : ℝ)) : Set _) := by
  let Θ := chiralReflectionFock
  have hsub (O₁ O₂ : Set ℝ) (hneg : ∀ x, x ∈ O₁ → -x ∈ O₂) :
      antiunitaryConj Θ '' (chiralRegionAlg O₁ : Set _) ⊆ (chiralRegionAlg O₂ : Set _) := by
    let S : StarSubalgebra ℂ (ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
      { carrier := {A | antiunitaryConj Θ A ∈ chiralRegionAlg O₂}
        mul_mem' := fun {a b} ha hb => by
          change antiunitaryConj Θ (a * b) ∈ chiralRegionAlg O₂
          rw [antiunitaryConj_mul]; exact mul_mem ha hb
        one_mem' := by
          change antiunitaryConj Θ 1 ∈ chiralRegionAlg O₂
          have h1 : antiunitaryConj Θ (1 : ChiralFockSpace →L[ℂ] ChiralFockSpace) = 1 := by
            ext x; simp [antiunitaryConj_apply, Θ.involution]
          rw [h1]; exact one_mem _
        add_mem' := fun {a b} ha hb => by
          change antiunitaryConj Θ (a + b) ∈ chiralRegionAlg O₂
          have hadd : antiunitaryConj Θ (a + b) = antiunitaryConj Θ a + antiunitaryConj Θ b := by
            ext x
            change (antiunitaryEquiv Θ) (a (Θ.toFun x) + b (Θ.toFun x)) = _
            rw [map_add]; rfl
          rw [hadd]; exact add_mem ha hb
        zero_mem' := by
          change antiunitaryConj Θ 0 ∈ chiralRegionAlg O₂
          have h0 : antiunitaryConj Θ (0 : ChiralFockSpace →L[ℂ] ChiralFockSpace) = 0 := by
            ext x
            change (antiunitaryEquiv Θ) 0 = 0
            exact map_zero _
          rw [h0]; exact zero_mem _
        algebraMap_mem' := fun c => by
          change antiunitaryConj Θ (algebraMap ℂ _ c) ∈ chiralRegionAlg O₂
          have hc : antiunitaryConj Θ (algebraMap ℂ _ c) =
              algebraMap ℂ (ChiralFockSpace →L[ℂ] ChiralFockSpace) (starRingEnd ℂ c) := by
            ext x
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
            change (antiunitaryEquiv Θ) (c • (1 : ChiralFockSpace →L[ℂ] ChiralFockSpace)
              (Θ.toFun x)) = starRingEnd ℂ c • x
            rw [map_smulₛₗ]
            change starRingEnd ℂ c • Θ.toFun (Θ.toFun x) = starRingEnd ℂ c • x
            rw [Θ.involution]
          rw [hc]
          exact algebraMap_mem (chiralRegionAlg O₂) (starRingEnd ℂ c)
        star_mem' := fun {a} ha => by
          change antiunitaryConj Θ (star a) ∈ chiralRegionAlg O₂
          rw [antiunitaryConj_star]; exact star_mem ha }
    have hS_cl : IsClosed (S : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) :=
      (segalLocalAlgebra_closed _).preimage (antiunitaryConj_continuous Θ)
    have hle : chiralRegionAlg O₁ ≤ S := by
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hS_cl
      rintro _ ⟨_, ⟨f, hf_cs, hf_supp, rfl⟩, t, rfl⟩
      change antiunitaryConj Θ (((segalUnitaryGroup (chiralOneParticleMap f)).U t).toClm) ∈
        chiralRegionAlg O₂
      rw [antiunitaryConj_chiralReflectionFock_segalUnitaryGroup,
        chiralReflectionOneParticle_oneParticleMap]
      have hrf_cs : HasCompactSupport (reflectTestFn f : ℝ → ℝ) := by
        have hfn : (reflectTestFn f : ℝ → ℝ) = fun x => -(f (Homeomorph.neg ℝ x)) := rfl
        rw [hfn]
        exact (hf_cs.comp_homeomorph (Homeomorph.neg ℝ)).neg
      have hrf_supp : tsupport (reflectTestFn f : ℝ → ℝ) ⊆ O₂ := by
        have hsup : Function.support (reflectTestFn f : ℝ → ℝ) =
            (Homeomorph.neg ℝ) ⁻¹' Function.support (f : ℝ → ℝ) := by
          ext x
          change -f (-x) ≠ 0 ↔ f (-x) ≠ 0
          exact neg_ne_zero
        have hts : tsupport (reflectTestFn f : ℝ → ℝ) =
            (Homeomorph.neg ℝ) ⁻¹' tsupport (f : ℝ → ℝ) := by
          rw [tsupport, tsupport, hsup, (Homeomorph.neg ℝ).preimage_closure]
        intro x hx
        rw [hts] at hx
        have hmx : -x ∈ tsupport (f : ℝ → ℝ) := hx
        simpa only [neg_neg] using hneg (-x) (hf_supp hmx)
      exact segalLocalAlgebra_generator_mem (K := chiralRegionOneParticle O₂) _
        ⟨reflectTestFn f, hrf_cs, hrf_supp, rfl⟩ (-t)
    rintro _ ⟨a, ha, rfl⟩
    exact hle ha
  apply Set.Subset.antisymm
  · exact hsub (Ioi 0) (Iio 0) fun x hx => show -x < 0 from neg_lt_zero.mpr hx
  · intro A hA
    have hmem : antiunitaryConj Θ A ∈ chiralRegionAlg (Ioi (0 : ℝ)) :=
      hsub (Iio 0) (Ioi 0) (fun x hx => show 0 < -x from neg_pos.mpr hx) ⟨A, hA, rfl⟩
    exact ⟨antiunitaryConj Θ A, hmem, antiunitaryConj_involutive Θ A⟩

private theorem antiunitaryConj_chiralReflectionFock_regionVN_Ioi :
    antiunitaryConj chiralReflectionFock '' (chiralRegionVN (Ioi (0 : ℝ)) : Set _) =
      (chiralRegionVN (Iio (0 : ℝ)) : Set _) := by
  change antiunitaryConj chiralReflectionFock ''
      Set.centralizer (Set.centralizer (chiralRegionAlg (Ioi (0 : ℝ)) : Set _)) =
    Set.centralizer (Set.centralizer (chiralRegionAlg (Iio (0 : ℝ)) : Set _))
  rw [antiunitaryConj_centralizer, antiunitaryConj_centralizer,
    antiunitaryConj_chiralReflectionFock_regionAlg_Ioi]

private def chiralDilationTransform (g : ℝ → ℂ) (z : ℂ) (ξ : ℝ) : ℂ :=
  Complex.exp z *
    ∫ x : ℝ, Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z * (x : ℂ)) * g x

private theorem chiralDilationPhase_re (z : ℂ) (ξ x : ℝ) :
    ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z * (x : ℂ)).re) =
      -(2 * Real.pi * ξ * Real.exp z.re * Real.sin z.im * x) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.exp_re, Complex.exp_im]
  ring

private theorem chiralDilationPhase_norm_le_one {z : ℂ} (hz0 : 0 ≤ z.im) (hzp : z.im ≤ Real.pi)
    {ξ x : ℝ} (hξ : 0 ≤ ξ) (hx : 0 ≤ x) :
    ‖Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z * (x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, chiralDilationPhase_re, Real.exp_le_one_iff]
  have hsin : 0 ≤ Real.sin z.im := Real.sin_nonneg_of_nonneg_of_le_pi hz0 hzp
  have hnn : 0 ≤ 2 * Real.pi * ξ * Real.exp z.re * Real.sin z.im * x := by
    have hexp : 0 ≤ Real.exp z.re := (Real.exp_pos _).le
    positivity
  linarith

private theorem integral_deriv_eq_zero_of_compactSupport {H H' : ℝ → ℂ}
    (hcs : HasCompactSupport H) (hH' : Continuous H')
    (hderiv : ∀ x : ℝ, HasDerivAt H (H' x) x) :
    ∫ x : ℝ, H' x = 0 := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hcs.isCompact.isBounded
  let R : ℝ := max R₀ 1 + 1
  have hR : 1 < R := by dsimp [R]; linarith [le_max_right R₀ 1]
  have hzero_out (x : ℝ) (hx : x ∉ Icc (-R) R) : H x = 0 := by
    by_contra hne
    have hm := hR₀ (subset_tsupport H hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    apply hx
    exact abs_le.mp (hm.trans (by dsimp [R]; linarith [le_max_left R₀ 1]))
  have hH'_supp : ∀ x ∉ Ioc (-R) R, H' x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport H := by
      intro hmem
      have hm := hR₀ hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
      apply hx
      have hlt : |x| < R := lt_of_le_of_lt hm (by dsimp [R]; linarith [le_max_left R₀ 1])
      exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
    have hev : H =ᶠ[𝓝 x] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hd0 : HasDerivAt H 0 x := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
    exact (hderiv x).unique hd0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R) hH'_supp]
  have hint_eq : ∫ x in Ioc (-R) R, H' x = ∫ x in (-R)..R, H' x :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hH'.intervalIntegrable _ _)]
  have hR1 : H R = 0 := by
    by_contra hne
    have hm := hR₀ (subset_tsupport H hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)] at hm
    dsimp [R] at hm; linarith [le_max_left R₀ 1]
  have hR2 : H (-R) = 0 := by
    by_contra hne
    have hm := hR₀ (subset_tsupport H hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by linarith)] at hm
    dsimp [R] at hm; linarith [le_max_left R₀ 1]
  rw [hR1, hR2, sub_self]

private theorem chiralDilationTransform_ibp {g : ℝ → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hcs : HasCompactSupport g) (z : ℂ) (ξ : ℝ) :
    (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z) *
      chiralDilationTransform g z ξ =
      -chiralDilationTransform (deriv g) z ξ := by
  let α : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z
  let H : ℝ → ℂ := fun x => Complex.exp (α * (x : ℂ)) * g x
  let H' : ℝ → ℂ := fun x => α * (Complex.exp (α * (x : ℂ)) * g x) +
    Complex.exp (α * (x : ℂ)) * deriv g x
  have hcsH : HasCompactSupport H := hcs.mul_left
  have hdg : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hH'c : Continuous H' := by
    dsimp only [H']
    exact (continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul hg.continuous)).add
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul hdg)
  have hderiv (x : ℝ) : HasDerivAt H (H' x) x := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (x : ℂ)) * α) x := by
      have hl : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
        simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' x).ofReal_comp.const_mul α
      exact hl.cexp
    have h2 : HasDerivAt g (deriv g x) x :=
      (hg.differentiable (by simp)).differentiableAt.hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [H']; ring
  have h0 := integral_deriv_eq_zero_of_compactSupport hcsH hH'c hderiv
  have hint1 : Integrable (fun x : ℝ => Complex.exp (α * (x : ℂ)) * g x) volume :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul hg.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  have hint2 : Integrable (fun x : ℝ => Complex.exp (α * (x : ℂ)) * deriv g x) volume :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul hdg).integrable_of_hasCompactSupport
      (hcs.deriv).mul_left
  dsimp only [H'] at h0
  rw [integral_add (hint1.const_mul α) hint2, integral_const_mul] at h0
  unfold chiralDilationTransform
  have heq : α * ∫ x : ℝ, Complex.exp (α * (x : ℂ)) * g x =
      -(∫ x : ℝ, Complex.exp (α * (x : ℂ)) * deriv g x) :=
    eq_neg_of_add_eq_zero_left h0
  change α * (Complex.exp z * ∫ x : ℝ, Complex.exp (α * (x : ℂ)) * g x) =
    -(Complex.exp z * ∫ x : ℝ, Complex.exp (α * (x : ℂ)) * deriv g x)
  calc α * (Complex.exp z * ∫ x : ℝ, Complex.exp (α * (x : ℂ)) * g x)
      = Complex.exp z * (α * ∫ x : ℝ, Complex.exp (α * (x : ℂ)) * g x) := by ring
    _ = Complex.exp z * (-(∫ x : ℝ, Complex.exp (α * (x : ℂ)) * deriv g x)) := by rw [heq]
    _ = -(Complex.exp z * ∫ x : ℝ, Complex.exp (α * (x : ℂ)) * deriv g x) := by ring

private theorem chiralDilationTransform_norm_bound {g : ℝ → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hcs : HasCompactSupport g) (hW : tsupport g ⊆ Ioi (0 : ℝ)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ), |z.re| ≤ R → 0 ≤ z.im → z.im ≤ Real.pi →
      ∀ ξ : ℝ, 0 < ξ → (1 + (2 * Real.pi * ξ) ^ 2) * ‖chiralDilationTransform g z ξ‖ ≤ C := by
  have hg1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hg2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hg1).2
  have hcs2 : HasCompactSupport (deriv (deriv g)) := hcs.deriv.deriv
  have hW2 : tsupport (deriv (deriv g)) ⊆ Ioi (0 : ℝ) := fun x hx =>
    hW (tsupport_deriv_subset (tsupport_deriv_subset hx))
  have hbound_raw (h : ℝ → ℂ) (hh : Continuous h) (hcs_h : HasCompactSupport h)
      (hW_h : tsupport h ⊆ Ioi (0 : ℝ)) (z : ℂ) (hz0 : 0 ≤ z.im) (hzp : z.im ≤ Real.pi)
      (ξ : ℝ) (hξ : 0 < ξ) :
      ‖chiralDilationTransform h z ξ‖ ≤ Real.exp z.re * ∫ x : ℝ, ‖h x‖ := by
    unfold chiralDilationTransform
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_L : Integrable (fun x : ℝ =>
        ‖Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z * (x : ℂ)) * h x‖)
        volume :=
      (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul hh).norm).integrable_of_hasCompactSupport
        (hcs_h.mul_left.norm)
    have hint_R : Integrable (fun x : ℝ => ‖h x‖) volume :=
      hh.norm.integrable_of_hasCompactSupport hcs_h.norm
    refine integral_mono hint_L hint_R fun x => ?_
    by_cases hx : h x = 0
    · simp [hx]
    · have hxpos : 0 < x := hW_h (subset_tsupport h hx)
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (chiralDilationPhase_norm_le_one hz0 hzp hξ.le hxpos.le) (norm_nonneg _)
  let I0 : ℝ := ∫ x : ℝ, ‖g x‖
  let I2 : ℝ := ∫ x : ℝ, ‖deriv (deriv g) x‖
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => norm_nonneg _
  refine ⟨Real.exp R * (I0 + I2), by positivity, fun z hzR hz0 hzp ξ hξ => ?_⟩
  have h0 : ‖chiralDilationTransform g z ξ‖ ≤ Real.exp z.re * I0 :=
    hbound_raw g hg.continuous hcs hW z hz0 hzp ξ hξ
  have hibp2 : ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z) ^ 2) *
      chiralDilationTransform g z ξ = chiralDilationTransform (deriv (deriv g)) z ξ := by
    have h1 := chiralDilationTransform_ibp hg hcs z ξ
    have h2 := chiralDilationTransform_ibp hg1 hcs.deriv z ξ
    calc ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z) ^ 2) *
          chiralDilationTransform g z ξ
        = (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z) *
          ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z) *
            chiralDilationTransform g z ξ) := by ring
      _ = (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z) *
          (-chiralDilationTransform (deriv g) z ξ) := by rw [h1]
      _ = -((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z) *
          chiralDilationTransform (deriv g) z ξ) := by ring
      _ = -(-chiralDilationTransform (deriv (deriv g)) z ξ) := by rw [h2]
      _ = chiralDilationTransform (deriv (deriv g)) z ξ := neg_neg _
  have h2_norm : (2 * Real.pi * ξ) ^ 2 * Real.exp z.re ^ 2 * ‖chiralDilationTransform g z ξ‖ ≤
      Real.exp z.re * I2 := by
    have hn := congrArg norm hibp2
    rw [norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_exp, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ξ), mul_pow] at hn
    rw [hn]
    exact hbound_raw (deriv (deriv g)) hg2.continuous hcs2 hW2 z hz0 hzp ξ hξ
  have h2 : (2 * Real.pi * ξ) ^ 2 * ‖chiralDilationTransform g z ξ‖ ≤ Real.exp (-z.re) * I2 := by
    have hexp_pos : 0 < Real.exp z.re := Real.exp_pos z.re
    have hmul : Real.exp z.re ^ 2 * ((2 * Real.pi * ξ) ^ 2 * ‖chiralDilationTransform g z ξ‖) ≤
        Real.exp z.re ^ 2 * (Real.exp (-z.re) * I2) := by
      have hR_eq : Real.exp z.re ^ 2 * (Real.exp (-z.re) * I2) = Real.exp z.re * I2 := by
        calc Real.exp z.re ^ 2 * (Real.exp (-z.re) * I2)
            = Real.exp z.re * (Real.exp z.re * Real.exp (-z.re)) * I2 := by ring
          _ = Real.exp z.re * I2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [hR_eq]
      linarith [h2_norm]
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hexp_pos)
  have hzre_le : Real.exp z.re ≤ Real.exp R := Real.exp_le_exp.mpr (abs_le.mp hzR).2
  have hneg_le : Real.exp (-z.re) ≤ Real.exp R :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hzR).1])
  calc (1 + (2 * Real.pi * ξ) ^ 2) * ‖chiralDilationTransform g z ξ‖
      = ‖chiralDilationTransform g z ξ‖ + (2 * Real.pi * ξ) ^ 2 * ‖chiralDilationTransform g z ξ‖ := by
        ring
    _ ≤ Real.exp z.re * I0 + Real.exp (-z.re) * I2 := add_le_add h0 h2
    _ ≤ Real.exp R * I0 + Real.exp R * I2 :=
        add_le_add (mul_le_mul_of_nonneg_right hzre_le hI0) (mul_le_mul_of_nonneg_right hneg_le hI2)
    _ = Real.exp R * (I0 + I2) := by ring

private theorem integrableOn_chiralWeight_inv_sq_poly :
    IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2)
      (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun ξ : ℝ => 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) :=
    (continuous_const.mul continuous_id).mul
      ((Continuous.inv₀ (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
        fun ξ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).pow 2)
  have h1 : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2)
      (Ioc (0 : ℝ) 1) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2)
      (Ioi (1 : ℝ)) volume := by
    have hbase : IntegrableOn (fun ξ : ℝ => ((2 * Real.pi) ^ 3)⁻¹ * ξ ^ (-3 : ℝ))
        (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
    refine hbase.mono' hcont.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun ξ hξ => ?_
    have hξpos : 0 < ξ := lt_trans zero_lt_one hξ
    rw [Real.norm_of_nonneg (by positivity)]
    have h1le : (2 * Real.pi * ξ) ^ 2 ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by linarith
    have hinv : (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ ≤ ((2 * Real.pi * ξ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) h1le
    have hsq : ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 ≤ (((2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    have heq : 2 * Real.pi * ξ * (((2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 =
        ((2 * Real.pi) ^ 3)⁻¹ * ξ ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hξpos.le]
      norm_cast
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hξpos.ne']
    calc 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2
        ≤ 2 * Real.pi * ξ * (((2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 := by gcongr
      _ = ((2 * Real.pi) ^ 3)⁻¹ * ξ ^ (-3 : ℝ) := heq
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

private theorem chiralDilationTransform_continuous_xi {g : ℝ → ℂ} (hg : Continuous g)
    (hcs : HasCompactSupport g) (z : ℂ) :
    Continuous (chiralDilationTransform g z) := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hcs.isCompact.isBounded
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsup : ∀ x ∉ Icc (-R) R, g x = 0 := fun x hx => by
    by_contra hne
    have hm := hR₀ (subset_tsupport g hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact hx (abs_le.mp (hm.trans (le_max_left R₀ 1)))
  unfold chiralDilationTransform
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]
  intro ξ₀
  have hcont_on : ContinuousOn (fun ξ : ℝ => ∫ x : ℝ,
      Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z * (x : ℂ)) * g x)
      (Metric.closedBall ξ₀ 1) := by
    let B : ℝ := Real.exp (2 * Real.pi * (|ξ₀| + 1) * Real.exp z.re * R)
    refine continuousOn_of_dominated (bound := fun x => B * ‖g x‖) ?_ ?_
      ((hg.norm.integrable_of_hasCompactSupport hcs.norm).const_mul B) ?_
    · intro ξ _
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul hg).aestronglyMeasurable
    · intro ξ hξ
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hxg : g x = 0
      · simp [hxg]
      · have hxR : |x| ≤ R := by
          have hm := hR₀ (subset_tsupport g hxg)
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
          exact hm.trans (le_max_left R₀ 1)
        have hξR : |ξ| ≤ |ξ₀| + 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq] at hξ
          have htri := abs_sub_abs_le_abs_sub ξ ξ₀
          linarith
        rw [norm_mul, Complex.norm_exp, chiralDilationPhase_re]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have h1 : -(2 * Real.pi * ξ * Real.exp z.re * Real.sin z.im * x) ≤
            |2 * Real.pi * ξ * Real.exp z.re * Real.sin z.im * x| := neg_le_abs _
        have h2 : |2 * Real.pi * ξ * Real.exp z.re * Real.sin z.im * x| ≤
            2 * Real.pi * (|ξ₀| + 1) * Real.exp z.re * R := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
            abs_of_pos (Real.exp_pos z.re)]
          have hsin : |Real.sin z.im| ≤ 1 := Real.abs_sin_le_one z.im
          have ha : |ξ| * Real.exp z.re * |Real.sin z.im| ≤ (|ξ₀| + 1) * Real.exp z.re := by
            calc |ξ| * Real.exp z.re * |Real.sin z.im|
                ≤ |ξ| * Real.exp z.re * 1 := by gcongr
              _ = |ξ| * Real.exp z.re := mul_one _
              _ ≤ (|ξ₀| + 1) * Real.exp z.re := by gcongr
          have hb : 2 * Real.pi * |ξ| * Real.exp z.re * |Real.sin z.im| * |x| ≤
              2 * Real.pi * ((|ξ₀| + 1) * Real.exp z.re) * R := by
            calc 2 * Real.pi * |ξ| * Real.exp z.re * |Real.sin z.im| * |x|
                = 2 * Real.pi * (|ξ| * Real.exp z.re * |Real.sin z.im|) * |x| := by ring
              _ ≤ 2 * Real.pi * ((|ξ₀| + 1) * Real.exp z.re) * R := by gcongr
          linarith
        exact h1.trans h2
    · refine Filter.Eventually.of_forall fun x => ?_
      have hc : Continuous (fun ξ : ℝ =>
          Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z * (x : ℂ)) * g x) := by
        fun_prop
      exact hc.continuousOn
  exact hcont_on.continuousAt (Metric.closedBall_mem_nhds ξ₀ zero_lt_one)

private theorem chiralDilationTransform_hasDerivAt_z_raw {g : ℝ → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hcs : HasCompactSupport g) (ξ : ℝ) (z₀ : ℂ) :
    HasDerivAt (fun w : ℂ => chiralDilationTransform g w ξ)
      (Complex.exp z₀ *
        ((∫ x : ℝ, Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z₀ * (x : ℂ)) *
            g x) +
         (∫ x : ℝ, (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z₀ * (x : ℂ)) *
            Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z₀ * (x : ℂ)) *
            g x))) z₀ := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hcs.isCompact.isBounded
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let M : ℝ := |z₀.re| + 1
  let B : ℝ := 2 * Real.pi * |ξ| * Real.exp M * R * Real.exp (2 * Real.pi * |ξ| * Real.exp M * R)
  have hint_z0 : Integrable (fun x : ℝ =>
      Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z₀ * (x : ℂ)) * g x)
      volume :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul hg.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (F := fun w x =>
      Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp w * (x : ℂ)) * g x)
    (F' := fun w x =>
      (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp w * (x : ℂ)) *
        Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp w * (x : ℂ)) * g x)
    (bound := fun x => B * ‖g x‖)
    (μ := volume)
    (Eventually.of_forall fun w =>
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul hg.continuous).aestronglyMeasurable)
    hint_z0
    ((((continuous_const.mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      hg.continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x w hw => by
      by_cases hxg : g x = 0
      · simp [hxg]
      · have hxR : |x| ≤ R := by
          have hm := hR₀ (subset_tsupport g hxg)
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
          exact hm.trans (le_max_left R₀ 1)
        have hwre : w.re ≤ M := by
          rw [Metric.mem_ball, dist_eq_norm] at hw
          have hre : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
            simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
          have htri := abs_add_le (w.re - z₀.re) z₀.re
          have heq : w.re - z₀.re + z₀.re = w.re := by ring
          rw [heq] at htri
          dsimp [M]; linarith [le_abs_self w.re]
        have hexp_le : Real.exp w.re ≤ Real.exp M := Real.exp_le_exp.mpr hwre
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_exp, Complex.norm_real,
          Complex.norm_exp, chiralDilationPhase_re, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        have hph : -(2 * Real.pi * ξ * Real.exp w.re * Real.sin w.im * x) ≤
            2 * Real.pi * |ξ| * Real.exp M * R := by
          have h1 : -(2 * Real.pi * ξ * Real.exp w.re * Real.sin w.im * x) ≤
              |2 * Real.pi * ξ * Real.exp w.re * Real.sin w.im * x| := neg_le_abs _
          have h2 : |2 * Real.pi * ξ * Real.exp w.re * Real.sin w.im * x| ≤
              2 * Real.pi * |ξ| * Real.exp M * R := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
              abs_of_pos (Real.exp_pos w.re)]
            have hsin : |Real.sin w.im| ≤ 1 := Real.abs_sin_le_one w.im
            have ha : Real.exp w.re * |Real.sin w.im| ≤ Real.exp M := by
              calc Real.exp w.re * |Real.sin w.im| ≤ Real.exp w.re * 1 := by gcongr
                _ = Real.exp w.re := mul_one _
                _ ≤ Real.exp M := hexp_le
            calc 2 * Real.pi * |ξ| * Real.exp w.re * |Real.sin w.im| * |x|
                = 2 * Real.pi * |ξ| * (Real.exp w.re * |Real.sin w.im|) * |x| := by ring
              _ ≤ 2 * Real.pi * |ξ| * Real.exp M * R := by gcongr
          exact h1.trans h2
        have hpre : 2 * Real.pi * |ξ| * Real.exp w.re * |x| ≤
            2 * Real.pi * |ξ| * Real.exp M * R := by gcongr
        have hexp2 : Real.exp (-(2 * Real.pi * ξ * Real.exp w.re * Real.sin w.im * x)) ≤
            Real.exp (2 * Real.pi * |ξ| * Real.exp M * R) := Real.exp_le_exp.mpr hph
        have hprod : 2 * Real.pi * |ξ| * Real.exp w.re * |x| *
            Real.exp (-(2 * Real.pi * ξ * Real.exp w.re * Real.sin w.im * x)) ≤ B :=
          mul_le_mul hpre hexp2 (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _))
    ((hg.continuous.norm.integrable_of_hasCompactSupport hcs.norm).const_mul B)
    (Filter.Eventually.of_forall fun x w _ => by
      have hexp : HasDerivAt (fun u : ℂ =>
          ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp u * (x : ℂ))
          (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp w * (x : ℂ)) w :=
        ((Complex.hasDerivAt_exp w).const_mul
          (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)).mul_const (x : ℂ)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hexp.cexp.mul_const (g x))
  have hprod := (Complex.hasDerivAt_exp z₀).mul hd_int.2
  refine hprod.congr_deriv ?_
  ring

private theorem chiralDilationTransform_ibp_z {g : ℝ → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hcs : HasCompactSupport g) (ξ : ℝ) (z₀ : ℂ) :
    let α : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Complex.exp z₀
    (∫ x : ℝ, Complex.exp (α * (x : ℂ)) * g x) +
      (∫ x : ℝ, (α * (x : ℂ)) * Complex.exp (α * (x : ℂ)) * g x) =
      -(∫ x : ℝ, Complex.exp (α * (x : ℂ)) * ((x : ℂ) * deriv g x)) := by
  intro α
  let H : ℝ → ℂ := fun x => Complex.exp (α * (x : ℂ)) * ((x : ℂ) * g x)
  let H' : ℝ → ℂ := fun x =>
    α * (x : ℂ) * Complex.exp (α * (x : ℂ)) * g x +
    Complex.exp (α * (x : ℂ)) * g x +
    Complex.exp (α * (x : ℂ)) * ((x : ℂ) * deriv g x)
  have hcsH : HasCompactSupport H := (hcs.mul_left).mul_left
  have hdg : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have he : Continuous (fun x : ℝ => Complex.exp (α * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hH'c : Continuous H' :=
    ((((continuous_const.mul Complex.continuous_ofReal).mul he).mul hg.continuous).add
      (he.mul hg.continuous)).add (he.mul (Complex.continuous_ofReal.mul hdg))
  have hderivH (x : ℝ) : HasDerivAt H (H' x) x := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (x : ℂ)) * α) x := by
      have hl : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
        simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' x).ofReal_comp.const_mul α
      exact hl.cexp
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * g t) (g x + (x : ℂ) * deriv g x) x := by
      have hd : HasDerivAt g (deriv g x) x :=
        (hg.differentiable (by simp)).differentiableAt.hasDerivAt
      exact ((hasDerivAt_id' x).ofReal_comp.mul hd).congr_deriv (by simp)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [H']; ring
  have h0 := integral_deriv_eq_zero_of_compactSupport hcsH hH'c hderivH
  have hi1 : Integrable (fun x : ℝ => α * (x : ℂ) * Complex.exp (α * (x : ℂ)) * g x) volume :=
    ((((continuous_const.mul Complex.continuous_ofReal).mul he).mul
      hg.continuous)).integrable_of_hasCompactSupport hcs.mul_left
  have hi2 : Integrable (fun x : ℝ => Complex.exp (α * (x : ℂ)) * g x) volume :=
    (he.mul hg.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have hi3 : Integrable (fun x : ℝ => Complex.exp (α * (x : ℂ)) * ((x : ℂ) * deriv g x)) volume :=
    (he.mul (Complex.continuous_ofReal.mul hdg)).integrable_of_hasCompactSupport
      ((hcs.deriv).mul_left).mul_left
  have hsp1 : ∫ x : ℝ, H' x =
      (∫ x : ℝ, (α * (x : ℂ) * Complex.exp (α * (x : ℂ)) * g x +
        Complex.exp (α * (x : ℂ)) * g x)) +
      (∫ x : ℝ, Complex.exp (α * (x : ℂ)) * ((x : ℂ) * deriv g x)) :=
    integral_add (f := fun x : ℝ => α * (x : ℂ) * Complex.exp (α * (x : ℂ)) * g x +
        Complex.exp (α * (x : ℂ)) * g x)
      (g := fun x : ℝ => Complex.exp (α * (x : ℂ)) * ((x : ℂ) * deriv g x)) (hi1.add hi2) hi3
  have hsp2 : ∫ x : ℝ, (α * (x : ℂ) * Complex.exp (α * (x : ℂ)) * g x +
        Complex.exp (α * (x : ℂ)) * g x) =
      (∫ x : ℝ, α * (x : ℂ) * Complex.exp (α * (x : ℂ)) * g x) +
      (∫ x : ℝ, Complex.exp (α * (x : ℂ)) * g x) :=
    integral_add (f := fun x : ℝ => α * (x : ℂ) * Complex.exp (α * (x : ℂ)) * g x)
      (g := fun x : ℝ => Complex.exp (α * (x : ℂ)) * g x) hi1 hi2
  rw [hsp1, hsp2] at h0
  rw [add_comm]
  exact eq_neg_of_add_eq_zero_left h0

private theorem chiralDilationTransform_hasDerivAt_z {g : ℝ → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hcs : HasCompactSupport g) (ξ : ℝ) (z₀ : ℂ) :
    HasDerivAt (fun w : ℂ => chiralDilationTransform g w ξ)
      (-chiralDilationTransform (fun x => (x : ℂ) * deriv g x) z₀ ξ) z₀ := by
  refine (chiralDilationTransform_hasDerivAt_z_raw hg hcs ξ z₀).congr_deriv ?_
  have hibp := chiralDilationTransform_ibp_z hg hcs ξ z₀
  unfold chiralDilationTransform
  rw [hibp, mul_neg]

private theorem chiralDilationTransform_memLp {g : ℝ → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hcs : HasCompactSupport g) (hW : tsupport g ⊆ Ioi (0 : ℝ))
    {z : ℂ} (hz0 : 0 ≤ z.im) (hzp : z.im ≤ Real.pi) :
    MemLp (chiralDilationTransform g z) 2 chiralMomentumMeasure := by
  have hcont := chiralDilationTransform_continuous_xi hg.continuous hcs z
  refine memLp_chiral_of_integrableOn hcont.aestronglyMeasurable ?_
  obtain ⟨C, hC0, hC⟩ := chiralDilationTransform_norm_bound hg hcs hW (abs_nonneg z.re)
  refine (integrableOn_chiralWeight_inv_sq_poly.const_mul (C ^ 2)).mono'
    ((continuous_const.mul continuous_id).mul (hcont.norm.pow 2)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun ξ hξ => ?_
  have hξpos : 0 < ξ := hξ
  rw [Real.norm_of_nonneg (by positivity)]
  have hb : ‖chiralDilationTransform g z ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
    have h1 := hC z le_rfl hz0 hzp ξ hξpos
    have hden : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hden, mul_comm]
    exact h1
  have hsq : ‖chiralDilationTransform g z ξ‖ ^ 2 ≤
      C ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  calc 2 * Real.pi * ξ * ‖chiralDilationTransform g z ξ‖ ^ 2
      ≤ 2 * Real.pi * ξ * (C ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by gcongr
    _ = C ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by ring

private def chiralDilationStripVec (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ)) (hW : tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ))
    (z : ℂ) : ChiralOneParticleSpace :=
  if h : 0 ≤ z.im ∧ z.im ≤ Real.pi then
    (chiralDilationTransform_memLp (g := (toComplexSchwartz1D f : ℝ → ℂ))
      (toComplexSchwartz1D f).smooth'
      (hsupp.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero _).trans hW) h.1 h.2).toLp
      (chiralDilationTransform (toComplexSchwartz1D f) z)
  else 0

private theorem chiralDilationStripVec_of_mem (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ)) (hW : tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ))
    {z : ℂ} (hz : 0 ≤ z.im ∧ z.im ≤ Real.pi) :
    chiralDilationStripVec f hsupp hW z =
      (chiralDilationTransform_memLp (g := (toComplexSchwartz1D f : ℝ → ℂ))
        (toComplexSchwartz1D f).smooth'
        (hsupp.comp_left Complex.ofReal_zero)
        ((tsupport_comp_subset Complex.ofReal_zero _).trans hW) hz.1 hz.2).toLp
        (chiralDilationTransform (toComplexSchwartz1D f) z) := by
  unfold chiralDilationStripVec
  split_ifs
  rfl

private theorem chiralDilationStripVec_real (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ)) (hW : tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ))
    (σ : ℝ) :
    chiralDilationStripVec f hsupp hW (σ : ℂ) =
      chiralDilationOneParticle σ (chiralOneParticleMap f) := by
  have hz : 0 ≤ (σ : ℂ).im ∧ (σ : ℂ).im ≤ Real.pi := by simp [Real.pi_pos.le]
  let hm := chiralDilationTransform_memLp (g := (toComplexSchwartz1D f : ℝ → ℂ))
    (toComplexSchwartz1D f).smooth'
    (hsupp.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero _).trans hW) hz.1 hz.2
  have hvec : chiralDilationStripVec f hsupp hW (σ : ℂ) =
      hm.toLp (chiralDilationTransform (toComplexSchwartz1D f) (σ : ℂ)) :=
    chiralDilationStripVec_of_mem f hsupp hW hz
  rw [hvec]
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, chiralDilationOneParticle_oneParticleMap_coeFn σ f] with ξ h1 h2
  change (hm.toLp (chiralDilationTransform (toComplexSchwartz1D f : ℝ → ℂ) (σ : ℂ)) : ℝ → ℂ) ξ =
    (chiralDilationOneParticle σ (chiralOneParticleMap f) : ℝ → ℂ) ξ
  rw [h1, h2]
  unfold chiralDilationTransform chiralMomentumFn
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← Complex.ofReal_exp]
  refine congrArg (((Real.exp σ : ℝ) : ℂ) * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply]
  refine congrArg (· * ((f x : ℝ) : ℂ)) (congrArg Complex.exp ?_)
  push_cast
  ring

private theorem chiralDilationStripVec_pi (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ)) (hW : tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ)) :
    chiralDilationStripVec f hsupp hW ((Real.pi : ℂ) * Complex.I) =
      chiralReflectionOneParticle.toFun (chiralOneParticleMap f) := by
  have hz : 0 ≤ ((Real.pi : ℂ) * Complex.I).im ∧ ((Real.pi : ℂ) * Complex.I).im ≤ Real.pi := by
    simp [Real.pi_pos.le]
  let hm := chiralDilationTransform_memLp (g := (toComplexSchwartz1D f : ℝ → ℂ))
    (toComplexSchwartz1D f).smooth'
    (hsupp.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero _).trans hW) hz.1 hz.2
  have hvec : chiralDilationStripVec f hsupp hW ((Real.pi : ℂ) * Complex.I) =
      hm.toLp (chiralDilationTransform (toComplexSchwartz1D f) ((Real.pi : ℂ) * Complex.I)) :=
    chiralDilationStripVec_of_mem f hsupp hW hz
  rw [hvec]
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, chiralReflectionFun_coeFn (chiralOneParticleMap f),
    chiralOneParticleMap_coeFn f] with ξ h1 h2 h3
  change (hm.toLp (chiralDilationTransform (toComplexSchwartz1D f : ℝ → ℂ)
      ((Real.pi : ℂ) * Complex.I)) : ℝ → ℂ) ξ =
    (chiralReflectionFun (chiralOneParticleMap f) : ℝ → ℂ) ξ
  rw [h1, h2, h3]
  unfold chiralDilationTransform chiralMomentumFn
  rw [Complex.exp_pi_mul_I, neg_one_mul, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    ← integral_conj]
  refine congrArg (-(·)) (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply,
    map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  refine congrArg (· * ((f x : ℝ) : ℂ)) (congrArg Complex.exp ?_)
  simp only [Complex.conj_I]
  push_cast
  ring

private theorem continuousOn_chiralDilationStripVec (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ)) (hW : tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ)) :
    ContinuousOn (chiralDilationStripVec f hsupp hW)
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi} := by
  let g : ℝ → ℂ := toComplexSchwartz1D f
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := (toComplexSchwartz1D f).smooth'
  have hcs : HasCompactSupport g := hsupp.comp_left Complex.ofReal_zero
  have hWg : tsupport g ⊆ Ioi (0 : ℝ) := (tsupport_comp_subset Complex.ofReal_zero _).trans hW
  intro z₀ hz₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let R : ℝ := |z₀.re| + 1
  obtain ⟨C, hC0, hC⟩ := chiralDilationTransform_norm_bound hg hcs hWg (by positivity : 0 ≤ R)
  have hsq : Tendsto (fun z : ℂ =>
      ∫ ξ in Ioi (0 : ℝ), 2 * Real.pi * ξ *
        ‖chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ‖ ^ 2)
      (𝓝[{z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi}] z₀) (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (fun ξ : ℝ => (2 * C) ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2))
      (F := fun z ξ => 2 * Real.pi * ξ *
        ‖chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun z =>
        ((continuous_const.mul continuous_id).mul
          (((chiralDilationTransform_continuous_xi hg.continuous hcs z).sub
            (chiralDilationTransform_continuous_xi hg.continuous hcs z₀)).norm.pow 2)).aestronglyMeasurable)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ zero_lt_one),
          self_mem_nhdsWithin (s := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi})] with z hzball hzstrip
        have hz1 : 0 ≤ z.im := hzstrip.1
        have hz2 : z.im ≤ Real.pi := hzstrip.2
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun ξ hξ => ?_
        have hξpos : 0 < ξ := hξ
        have hzR : |z.re| ≤ R := by
          rw [Metric.mem_ball, dist_eq_norm] at hzball
          have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
            simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
          have htri := abs_add_le (z.re - z₀.re) z₀.re
          have heq : z.re - z₀.re + z₀.re = z.re := by ring
          rw [heq] at htri
          dsimp [R]; linarith
        have hden : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
        have hb1 : ‖chiralDilationTransform g z ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hden, mul_comm]
          exact hC z hzR hz1 hz2 ξ hξpos
        have hb2 : ‖chiralDilationTransform g z₀ ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hden, mul_comm]
          exact hC z₀ (by dsimp [R]; linarith) hz₀.1 hz₀.2 ξ hξpos
        have htri : ‖chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ‖ ≤
            (2 * C) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          calc _ ≤ ‖chiralDilationTransform g z ξ‖ + ‖chiralDilationTransform g z₀ ξ‖ :=
                norm_sub_le _ _
            _ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ + C * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ :=
                add_le_add hb1 hb2
            _ = (2 * C) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by ring
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq' : ‖chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ‖ ^ 2 ≤
            (2 * C) ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2
        calc 2 * Real.pi * ξ * ‖chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ‖ ^ 2
            ≤ 2 * Real.pi * ξ * ((2 * C) ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by gcongr
          _ = (2 * C) ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by ring)
      (integrableOn_chiralWeight_inv_sq_poly.const_mul ((2 * C) ^ 2))
      (ae_of_all _ fun ξ => by
        have hc := (chiralDilationTransform_hasDerivAt_z hg hcs ξ z₀).continuousAt.tendsto
        have hsub : Tendsto (fun z : ℂ =>
            chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ)
            (𝓝[{z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi}] z₀) (𝓝 0) := by
          simpa only [sub_self] using
            (hc.mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi}))).sub
              (tendsto_const_nhds (x := chiralDilationTransform g z₀ ξ))
        simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
          (hsub.norm.pow 2).const_mul (2 * Real.pi * ξ))
    simpa only [integral_zero] using hdom
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hnorm_sq : ‖chiralDilationStripVec f hsupp hW z - chiralDilationStripVec f hsupp hW z₀‖ ^ 2 =
      ∫ ξ in Ioi (0 : ℝ), 2 * Real.pi * ξ *
        ‖chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ‖ ^ 2 := by
    rw [chiralDilationStripVec_of_mem f hsupp hW hz, chiralDilationStripVec_of_mem f hsupp hW hz₀]
    have hm1 := chiralDilationTransform_memLp hg hcs hWg hz.1 hz.2
    have hm0 := chiralDilationTransform_memLp hg hcs hWg hz₀.1 hz₀.2
    let d : ChiralOneParticleSpace :=
      (hm1.sub hm0).toLp (chiralDilationTransform g z - chiralDilationTransform g z₀)
    have hdiff_eq : (hm1.toLp (chiralDilationTransform g z) -
        hm0.toLp (chiralDilationTransform g z₀) : ChiralOneParticleSpace) = d :=
      (MemLp.toLp_sub hm1 hm0).symm
    rw [hdiff_eq]
    have hself : (inner ℂ d d).re = ‖d‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) d
    rw [← hself, chiralOneParticle_inner_eq]
    have hcoe := ae_Ioi_of_ae_chiralMomentum (hm1.sub hm0).coeFn_toLp
    have hcongr : ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ : ℝ) : ℂ) *
        (starRingEnd ℂ ((d : ℝ → ℂ) ξ) * (d : ℝ → ℂ) ξ) =
        ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ *
          ‖chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with ξ hξ
      change ((2 * Real.pi * ξ : ℝ) : ℂ) *
          (starRingEnd ℂ (((hm1.sub hm0).toLp _ : ℝ → ℂ) ξ) *
            (((hm1.sub hm0).toLp _ : ℝ → ℂ) ξ)) = _
      rw [hξ, Pi.sub_apply, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  dsimp only [Function.comp_def]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem differentiableAt_chiralDilationStripVec (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ)) (hW : tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ))
    {z₀ : ℂ} (hz0 : 0 < z₀.im) (hzp : z₀.im < Real.pi) :
    DifferentiableAt ℂ (chiralDilationStripVec f hsupp hW) z₀ := by
  let g : ℝ → ℂ := toComplexSchwartz1D f
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := (toComplexSchwartz1D f).smooth'
  have hcs : HasCompactSupport g := hsupp.comp_left Complex.ofReal_zero
  have hWg : tsupport g ⊆ Ioi (0 : ℝ) := (tsupport_comp_subset Complex.ofReal_zero _).trans hW
  let g1 : ℝ → ℂ := fun x => (x : ℂ) * deriv g x
  have hg1 : ContDiff ℝ (↑(⊤ : ℕ∞)) g1 :=
    Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp hg).2
  have hcs1 : HasCompactSupport g1 := hcs.deriv.mul_left
  have hWg1 : tsupport g1 ⊆ Ioi (0 : ℝ) := fun x hx =>
    hWg (tsupport_deriv_subset (tsupport_mul_subset_right hx))
  let r : ℝ := min 1 (min (z₀.im / 2) ((Real.pi - z₀.im) / 2))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (half_pos hz0) (half_pos (sub_pos.mpr hzp)))
  let R : ℝ := |z₀.re| + 1
  obtain ⟨D, hD0, hD⟩ := chiralDilationTransform_norm_bound hg1 hcs1 hWg1 (by positivity : 0 ≤ R)
  have hball_sub : ∀ w ∈ Metric.ball z₀ r, |w.re| ≤ R ∧ 0 ≤ w.im ∧ w.im ≤ Real.pi := by
    intro w hw
    have hd : ‖w - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
    have him : |w.im - z₀.im| ≤ ‖w - z₀‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w - z₀)
    have hr1 : r ≤ 1 := min_le_left _ _
    have hr2 : r ≤ z₀.im / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr3 : r ≤ (Real.pi - z₀.im) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have htri : |w.re| ≤ |w.re - z₀.re| + |z₀.re| := by
      simpa [sub_add_cancel] using abs_add_le (w.re - z₀.re) z₀.re
    refine ⟨by dsimp [R]; linarith, ?_, ?_⟩
    · linarith [(abs_le.mp (him.trans (hd.le.trans hr2))).1]
    · linarith [(abs_le.mp (him.trans (hd.le.trans hr3))).2]
  have hderiv_mem : MemLp (fun ξ => -chiralDilationTransform g1 z₀ ξ) 2 chiralMomentumMeasure :=
    (chiralDilationTransform_memLp hg1 hcs1 hWg1 hz0.le hzp.le).neg
  let v' : ChiralOneParticleSpace := hderiv_mem.toLp (fun ξ => -chiralDilationTransform g1 z₀ ξ)
  suffices hhas : HasDerivAt (chiralDilationStripVec f hsupp hW) v' z₀ from hhas.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun z : ℂ =>
      ∫ ξ in Ioi (0 : ℝ), 2 * Real.pi * ξ *
        ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ) -
          (-chiralDilationTransform g1 z₀ ξ)‖ ^ 2)
      (𝓝[≠] z₀) (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (fun ξ : ℝ => (2 * D) ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2))
      (F := fun z ξ => 2 * Real.pi * ξ *
        ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ) -
          (-chiralDilationTransform g1 z₀ ξ)‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun z =>
        ((continuous_const.mul continuous_id).mul
          (((continuous_const.mul
            ((chiralDilationTransform_continuous_xi hg.continuous hcs z).sub
              (chiralDilationTransform_continuous_xi hg.continuous hcs z₀))).sub
            (chiralDilationTransform_continuous_xi hg1.continuous hcs1 z₀).neg).norm.pow 2)).aestronglyMeasurable)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr),
          self_mem_nhdsWithin] with z hzball hzne
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun ξ hξ => ?_
        have hξpos : 0 < ξ := hξ
        have hden : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
        have hmv := (convex_ball z₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun w => chiralDilationTransform g w ξ)
          (f' := fun w => -chiralDilationTransform g1 w ξ)
          (C := D * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹)
          (fun w _ => (chiralDilationTransform_hasDerivAt_z hg hcs ξ w).hasDerivWithinAt)
          (fun w hw => by
            obtain ⟨h1, h2, h3⟩ := hball_sub w hw
            rw [norm_neg, ← div_eq_mul_inv, le_div_iff₀ hden, mul_comm]
            exact hD w h1 h2 h3 ξ hξpos)
          (Metric.mem_ball_self hr) hzball
        have hne : ‖z - z₀‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hzne))
        have hq : ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ)‖ ≤
            D * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          rw [norm_mul, norm_inv]
          calc ‖z - z₀‖⁻¹ * ‖chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ‖
              ≤ ‖z - z₀‖⁻¹ * (D * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ * ‖z - z₀‖) :=
                mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (norm_nonneg _))
            _ = D * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by field_simp [hne]
        have hb0 : ‖-chiralDilationTransform g1 z₀ ξ‖ ≤ D * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          rw [norm_neg, ← div_eq_mul_inv, le_div_iff₀ hden, mul_comm]
          exact hD z₀ (by dsimp [R]; linarith) hz0.le hzp.le ξ hξpos
        have htri : ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ) -
            (-chiralDilationTransform g1 z₀ ξ)‖ ≤
            (2 * D) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          calc _ ≤ ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ)‖ +
                ‖-chiralDilationTransform g1 z₀ ξ‖ := norm_sub_le _ _
            _ ≤ D * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ + D * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ :=
                add_le_add hq hb0
            _ = (2 * D) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by ring
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq' : ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ) -
            (-chiralDilationTransform g1 z₀ ξ)‖ ^ 2 ≤
            (2 * D) ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2
        calc 2 * Real.pi * ξ *
              ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ) -
                (-chiralDilationTransform g1 z₀ ξ)‖ ^ 2
            ≤ 2 * Real.pi * ξ * ((2 * D) ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by gcongr
          _ = (2 * D) ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by ring)
      (integrableOn_chiralWeight_inv_sq_poly.const_mul ((2 * D) ^ 2))
      (ae_of_all _ fun ξ => by
        have hd := hasDerivAt_iff_tendsto_slope.mp (chiralDilationTransform_hasDerivAt_z hg hcs ξ z₀)
        have h1 := ((tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2).const_mul (2 * Real.pi * ξ)
        simpa only [slope_def_field, smul_eq_mul, div_eq_inv_mul,
          zero_pow (by decide : 2 ≠ 0), mul_zero] using h1)
    simpa only [integral_zero] using hdom
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr),
    self_mem_nhdsWithin] with z hzball _
  obtain ⟨_, hz1, hz2⟩ := hball_sub z hzball
  have hz_mem : 0 ≤ z.im ∧ z.im ≤ Real.pi := ⟨hz1, hz2⟩
  have hz₀_mem : 0 ≤ z₀.im ∧ z₀.im ≤ Real.pi := ⟨hz0.le, hzp.le⟩
  have hnorm_sq : ‖slope (chiralDilationStripVec f hsupp hW) z₀ z - v'‖ ^ 2 =
      ∫ ξ in Ioi (0 : ℝ), 2 * Real.pi * ξ *
        ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ) -
          (-chiralDilationTransform g1 z₀ ξ)‖ ^ 2 := by
    rw [slope_def_module, chiralDilationStripVec_of_mem f hsupp hW hz_mem,
      chiralDilationStripVec_of_mem f hsupp hW hz₀_mem]
    have hm1 := chiralDilationTransform_memLp hg hcs hWg hz1 hz2
    have hm0 := chiralDilationTransform_memLp hg hcs hWg hz0.le hzp.le
    have hmem := ((hm1.sub hm0).const_smul (z - z₀)⁻¹).sub hderiv_mem
    have heq_lp : (z - z₀)⁻¹ • (hm1.toLp (chiralDilationTransform g z) -
        hm0.toLp (chiralDilationTransform g z₀)) - v' = hmem.toLp _ := by
      dsimp only [v']
      rw [← MemLp.toLp_sub hm1 hm0, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
    rw [heq_lp]
    have hself : (inner ℂ (hmem.toLp _) (hmem.toLp _)).re = ‖hmem.toLp _‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← hself, chiralOneParticle_inner_eq]
    have hcoe := ae_Ioi_of_ae_chiralMomentum hmem.coeFn_toLp
    have hcongr : ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ : ℝ) : ℂ) *
        (starRingEnd ℂ ((hmem.toLp _ : ℝ → ℂ) ξ) * ((hmem.toLp _ : ℝ → ℂ) ξ)) =
        ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ *
          ‖(z - z₀)⁻¹ * (chiralDilationTransform g z ξ - chiralDilationTransform g z₀ ξ) -
            (-chiralDilationTransform g1 z₀ ξ)‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with ξ hξ
      rw [hξ, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  dsimp only [Function.comp_def]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private def compactHalfLineGenerators : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
  {A | ∃ f : ChiralTestFn, HasCompactSupport (f : ℝ → ℝ) ∧
    tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ) ∧
    ∃ t : ℝ, A = ((segalUnitaryGroup (chiralOneParticleMap f)).U t).toClm}

private def compactHalfLineAlg : StarSubalgebra ℂ (ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
  StarAlgebra.adjoin ℂ compactHalfLineGenerators

private theorem compactHalfLineAlg_le_regionAlg :
    compactHalfLineAlg ≤ chiralRegionAlg (Ioi (0 : ℝ)) := by
  refine StarAlgebra.adjoin_le ?_
  rintro A ⟨f, hsupp, hW, t, rfl⟩
  exact segalLocalAlgebra_generator_mem (K := chiralRegionOneParticle (Ioi (0 : ℝ)))
    (chiralOneParticleMap f) ⟨f, hsupp, hW, rfl⟩ t

private theorem compactHalfLineAlg_le_regionVN :
    (compactHalfLineAlg : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) ⊆
      (chiralRegionVN (Ioi (0 : ℝ)) : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) :=
  fun _ ha => le_bicommutantVN _ (compactHalfLineAlg_le_regionAlg ha)

private theorem chiralRegionAlg_Ioi_le_compactClosure :
    chiralRegionAlg (Ioi (0 : ℝ)) ≤ compactHalfLineAlg.topologicalClosure := by
  refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
    (StarSubalgebra.isClosed_topologicalClosure compactHalfLineAlg)
  rintro _ ⟨_, ⟨f, hsupp, hW, rfl⟩, t, rfl⟩
  exact StarSubalgebra.le_topologicalClosure compactHalfLineAlg
    (StarAlgebra.subset_adjoin ℂ compactHalfLineGenerators ⟨f, hsupp, hW, t, rfl⟩)

private theorem compactHalfLineAlg_cyclic :
    Dense {x : ChiralFockSpace | ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace,
      a ∈ compactHalfLineAlg ∧ x = a chiralVacuum} := by
  have hd : DenseRange (VacuumAlgebraCyclicity.evaluation
      (chiralRegionAlg (Ioi (0 : ℝ))) chiralVacuum) :=
    segalLocalAlgebra_denseRange_vacuum (chiralRegionOneParticle (Ioi (0 : ℝ)))
      (chiralRegionOneParticle_dense_of_open_nonempty isOpen_Ioi ⟨1, show (0 : ℝ) < 1 from one_pos⟩)
  rw [dense_iff_closure_eq]
  ext ψ
  simp only [Set.mem_univ, iff_true]
  have hsub_cl : Set.range (VacuumAlgebraCyclicity.evaluation
        (chiralRegionAlg (Ioi (0 : ℝ))) chiralVacuum) ⊆
      closure {x : ChiralFockSpace | ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace,
        a ∈ compactHalfLineAlg ∧ x = a chiralVacuum} := by
    rintro _ ⟨a, rfl⟩
    have ha_cl : (a : ChiralFockSpace →L[ℂ] ChiralFockSpace) ∈
        closure (compactHalfLineAlg : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) :=
      chiralRegionAlg_Ioi_le_compactClosure a.property
    have hcont : Continuous (fun T : ChiralFockSpace →L[ℂ] ChiralFockSpace => T chiralVacuum) :=
      (ContinuousLinearMap.apply ℂ ChiralFockSpace chiralVacuum).continuous
    have hmem := image_closure_subset_closure_image hcont ⟨a.val, ha_cl, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨T, hT, rfl⟩
  have h1 := closure_minimal hsub_cl isClosed_closure
  rw [hd.closure_eq] at h1
  exact h1 (Set.mem_univ ψ)

private def ChiralHasWeylActionPair (A : ChiralFockSpace →L[ℂ] ChiralFockSpace) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → ChiralTestFn),
    (∀ k, HasCompactSupport (f k : ℝ → ℝ) ∧ tsupport (f k : ℝ → ℝ) ⊆ Ioi (0 : ℝ)) ∧
    (∀ w : ChiralOneParticleSpace,
      A (expVec w) = ∑ k : Fin n,
        (c k * Complex.exp ((-(‖chiralOneParticleMap (f k)‖ ^ 2 / 2) : ℝ) +
          Complex.I * inner ℂ (chiralOneParticleMap (f k)) w)) •
          expVec (w + Complex.I • chiralOneParticleMap (f k))) ∧
    (∀ w : ChiralOneParticleSpace,
      (star A) (expVec w) = ∑ k : Fin n,
        ((starRingEnd ℂ) (c k) *
          Complex.exp ((-(‖chiralOneParticleMap (f k)‖ ^ 2 / 2) : ℝ) -
            Complex.I * inner ℂ (chiralOneParticleMap (f k)) w)) •
          expVec (w - Complex.I • chiralOneParticleMap (f k)))

private theorem chiralOneParticleMap_zero : chiralOneParticleMap 0 = 0 := by
  have h := chiralOneParticleMap_sum (∅ : Finset ℕ) (fun _ => (0 : ChiralTestFn))
  simpa only [Finset.sum_empty] using h

private theorem chiral_norm_add_sq_half_complex {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (u v : h) :
    ((-(‖u + v‖ ^ 2 / 2) : ℝ) : ℂ) - Complex.I * ((inner ℂ u v).im : ℂ) =
      ((-(‖u‖ ^ 2 / 2) : ℝ) : ℂ) + ((-(‖v‖ ^ 2 / 2) : ℝ) : ℂ) - inner ℂ u v := by
  have hre : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (inner ℂ u v).re := by
    rw [norm_add_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    ring
  rw [hre]
  have hdec := Complex.re_add_im (inner ℂ u v)
  push_cast
  linear_combination -hdec

private theorem chiral_weyl_mul_coeff_add {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (c₁ c₂ : ℂ) (u v w : h) :
    c₂ * Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) *
      (c₁ * Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v))) =
    c₁ * c₂ * Complex.exp (-Complex.I * ((inner ℂ u v).im : ℂ)) *
      Complex.exp ((-(‖u + v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ (u + v) w) := by
  have hid := chiral_norm_add_sq_half_complex u v
  have hi2 : Complex.I * (Complex.I * inner ℂ u v) = -inner ℂ u v := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hexp : ((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) +
      ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v)) =
      (-Complex.I * ((inner ℂ u v).im : ℂ)) +
      ((-(‖u + v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ (u + v) w) := by
    rw [inner_add_right, inner_smul_right, inner_add_left]
    linear_combination -hid + hi2
  calc c₂ * Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) *
        (c₁ * Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v)))
      = c₁ * c₂ * (Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) *
          Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v))) := by
        ring
    _ = c₁ * c₂ * Complex.exp (((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) +
          ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v))) := by
        rw [← Complex.exp_add]
    _ = c₁ * c₂ * Complex.exp ((-Complex.I * ((inner ℂ u v).im : ℂ)) +
          ((-(‖u + v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ (u + v) w)) := by
        rw [hexp]
    _ = c₁ * c₂ * Complex.exp (-Complex.I * ((inner ℂ u v).im : ℂ)) *
          Complex.exp ((-(‖u + v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ (u + v) w) := by
        rw [Complex.exp_add]; ring

private theorem chiral_weyl_mul_coeff_sub {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (c₁ c₂ : ℂ) (u v w : h) :
    (starRingEnd ℂ) c₁ * Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) *
      ((starRingEnd ℂ) c₂ *
        Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u))) =
    (starRingEnd ℂ) (c₁ * c₂ * Complex.exp (-Complex.I * ((inner ℂ u v).im : ℂ))) *
      Complex.exp ((-(‖u + v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ (u + v) w) := by
  have hid2 := chiral_norm_add_sq_half_complex v u
  rw [add_comm v u] at hid2
  have him_sym : (inner ℂ v u).im = -(inner ℂ u v).im := by
    rw [← inner_conj_symm, Complex.conj_im]
  rw [him_sym] at hid2
  have hi2 : Complex.I * (Complex.I * inner ℂ v u) = -inner ℂ v u := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hexp : ((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) +
      ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u)) =
      (Complex.I * ((inner ℂ u v).im : ℂ)) +
      ((-(‖u + v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ (u + v) w) := by
    rw [inner_sub_right, inner_smul_right, inner_add_left]
    push_cast at hid2 ⊢
    linear_combination -hid2 + hi2
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  calc (starRingEnd ℂ) c₁ * Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) *
        ((starRingEnd ℂ) c₂ *
          Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u)))
      = (starRingEnd ℂ) c₁ * (starRingEnd ℂ) c₂ *
          (Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) *
            Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u))) := by
        ring
    _ = (starRingEnd ℂ) c₁ * (starRingEnd ℂ) c₂ *
          Complex.exp (((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) +
            ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u))) := by
        rw [← Complex.exp_add]
    _ = (starRingEnd ℂ) c₁ * (starRingEnd ℂ) c₂ *
          Complex.exp ((Complex.I * ((inner ℂ u v).im : ℂ)) +
            ((-(‖u + v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ (u + v) w)) := by
        rw [hexp]
    _ = (starRingEnd ℂ) c₁ * (starRingEnd ℂ) c₂ *
          Complex.exp (Complex.I * ((inner ℂ u v).im : ℂ)) *
          Complex.exp ((-(‖u + v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ (u + v) w) := by
        rw [Complex.exp_add]; ring

private theorem chiral_sum_fin_mul {α : Type*} [AddCommMonoid α] (n₁ n₂ : ℕ)
    (g : Fin n₁ → Fin n₂ → α) :
    ∑ i : Fin n₁, ∑ j : Fin n₂, g i j =
      ∑ k : Fin (n₁ * n₂),
        g ((finProdFinEquiv (m := n₁) (n := n₂)).symm k).1
          ((finProdFinEquiv (m := n₁) (n := n₂)).symm k).2 := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (finProdFinEquiv (m := n₁) (n := n₂)).symm
    (fun ij : Fin n₁ × Fin n₂ => g ij.1 ij.2)).symm

private theorem compactHalfLineAlg_hasWeylActionPair
    {a : ChiralFockSpace →L[ℂ] ChiralFockSpace} (ha : a ∈ compactHalfLineAlg) :
    ChiralHasWeylActionPair a := by
  have h1 : ChiralHasWeylActionPair (1 : ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
    ⟨1, fun _ => 1, fun _ => 0, fun _ => ⟨HasCompactSupport.zero, by simp⟩,
      fun w => by simp [chiralOneParticleMap_zero],
      fun w => by simp [chiralOneParticleMap_zero]⟩
  have h0 : ChiralHasWeylActionPair (0 : ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
    ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0,
      fun _ => by simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl,
      fun _ => by simp only [star_zero, Finset.univ_eq_empty, Finset.sum_empty]; rfl⟩
  have hadd : ∀ {A B : ChiralFockSpace →L[ℂ] ChiralFockSpace},
      ChiralHasWeylActionPair A → ChiralHasWeylActionPair B →
      ChiralHasWeylActionPair (A + B) := by
    rintro A B ⟨n₁, c₁, f₁, hf₁, hA1, hA2⟩ ⟨n₂, c₂, f₂, hf₂, hB1, hB2⟩
    let c : Fin (n₁ + n₂) → ℂ := fun k =>
      if h : k.val < n₁ then c₁ ⟨k.val, h⟩ else c₂ ⟨k.val - n₁, by omega⟩
    let f : Fin (n₁ + n₂) → ChiralTestFn := fun k =>
      if h : k.val < n₁ then f₁ ⟨k.val, h⟩ else f₂ ⟨k.val - n₁, by omega⟩
    have hcL (i : Fin n₁) : c (Fin.castAdd n₂ i) = c₁ i := by
      simp only [c, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
    have hcR (j : Fin n₂) : c (Fin.natAdd n₁ j) = c₂ j := by
      simp only [c, Fin.val_natAdd, show ¬(n₁ + j.val < n₁) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
    have hfL (i : Fin n₁) : f (Fin.castAdd n₂ i) = f₁ i := by
      simp only [f, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
    have hfR (j : Fin n₂) : f (Fin.natAdd n₁ j) = f₂ j := by
      simp only [f, Fin.val_natAdd, show ¬(n₁ + j.val < n₁) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
    refine ⟨n₁ + n₂, c, f, fun k => ?_, fun w => ?_, fun w => ?_⟩
    · by_cases hk : k.val < n₁
      · simp only [f, hk, ↓reduceDIte]; exact hf₁ ⟨k.val, hk⟩
      · simp only [f, hk, ↓reduceDIte]; exact hf₂ ⟨k.val - n₁, by omega⟩
    · change A (expVec w) + B (expVec w) = _
      rw [hA1 w, hB1 w, Fin.sum_univ_add]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => by rw [hcL i, hfL i])
        (Finset.sum_congr rfl fun j _ => by rw [hcR j, hfR j])
    · rw [star_add]
      change (star A) (expVec w) + (star B) (expVec w) = _
      rw [hA2 w, hB2 w, Fin.sum_univ_add]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => by rw [hcL i, hfL i])
        (Finset.sum_congr rfl fun j _ => by rw [hcR j, hfR j])
  have hsmul : ∀ (z : ℂ) {A : ChiralFockSpace →L[ℂ] ChiralFockSpace},
      ChiralHasWeylActionPair A → ChiralHasWeylActionPair (z • A) := by
    rintro z A ⟨n, c, f, hf, hA1, hA2⟩
    refine ⟨n, fun k => z * c k, f, hf, fun w => ?_, fun w => ?_⟩
    · change z • A (expVec w) = _
      rw [hA1 w, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_assoc]
    · rw [star_smul]
      change (starRingEnd ℂ) z • (star A) (expVec w) = _
      rw [hA2 w, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, map_mul, mul_assoc]
  have hstar : ∀ {A : ChiralFockSpace →L[ℂ] ChiralFockSpace},
      ChiralHasWeylActionPair A → ChiralHasWeylActionPair (star A) := by
    rintro A ⟨n, c, f, hf, hA1, hA2⟩
    refine ⟨n, fun k => (starRingEnd ℂ) (c k), fun k => -f k, fun k => ?_, fun w => ?_, fun w => ?_⟩
    · exact ⟨(hf k).1.neg, (tsupport_neg (f k : ℝ → ℝ)).subset.trans (hf k).2⟩
    · rw [hA2 w]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [chiralOneParticleMap_neg, norm_neg, inner_neg_left, smul_neg, sub_eq_add_neg, mul_neg,
        sub_eq_add_neg]
    · rw [star_star, hA1 w]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [starRingEnd_self_apply, chiralOneParticleMap_neg, norm_neg, inner_neg_left,
        mul_neg, sub_neg_eq_add, smul_neg, sub_neg_eq_add]
  have hmul : ∀ {A B : ChiralFockSpace →L[ℂ] ChiralFockSpace},
      ChiralHasWeylActionPair A → ChiralHasWeylActionPair B →
      ChiralHasWeylActionPair (A * B) := by
    rintro A B ⟨n₁, c₁, f₁, hf₁, hA1, hA2⟩ ⟨n₂, c₂, f₂, hf₂, hB1, hB2⟩
    let e := (finProdFinEquiv (m := n₁) (n := n₂)).symm
    let c' : Fin (n₁ * n₂) → ℂ := fun k =>
      c₁ (e k).1 * c₂ (e k).2 *
        Complex.exp (-Complex.I *
          ((inner ℂ (chiralOneParticleMap (f₁ (e k).1))
            (chiralOneParticleMap (f₂ (e k).2))).im : ℂ))
    let f' : Fin (n₁ * n₂) → ChiralTestFn := fun k => f₁ (e k).1 + f₂ (e k).2
    refine ⟨n₁ * n₂, c', f', fun k => ?_, fun w => ?_, fun w => ?_⟩
    · exact ⟨(hf₁ (e k).1).1.add (hf₂ (e k).2).1,
        (tsupport_add _ _).trans (Set.union_subset (hf₁ (e k).1).2 (hf₂ (e k).2).2)⟩
    · change A (B (expVec w)) = _
      rw [hB1 w, map_sum]
      have hstep (j : Fin n₂) :
          A ((c₂ j * Complex.exp ((-(‖chiralOneParticleMap (f₂ j)‖ ^ 2 / 2) : ℝ) +
              Complex.I * inner ℂ (chiralOneParticleMap (f₂ j)) w)) •
            expVec (w + Complex.I • chiralOneParticleMap (f₂ j))) =
          ∑ i : Fin n₁,
            (c₁ i * c₂ j *
              Complex.exp (-Complex.I *
                ((inner ℂ (chiralOneParticleMap (f₁ i))
                  (chiralOneParticleMap (f₂ j))).im : ℂ)) *
              Complex.exp ((-(‖chiralOneParticleMap (f₁ i + f₂ j)‖ ^ 2 / 2) : ℝ) +
                Complex.I * inner ℂ (chiralOneParticleMap (f₁ i + f₂ j)) w)) •
              expVec (w + Complex.I • chiralOneParticleMap (f₁ i + f₂ j)) := by
        rw [map_smul, hA1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, chiralOneParticleMap_add, smul_add, ← add_assoc,
          chiral_weyl_mul_coeff_add (c₁ i) (c₂ j)
            (chiralOneParticleMap (f₁ i)) (chiralOneParticleMap (f₂ j)) w,
          add_right_comm w (Complex.I • chiralOneParticleMap (f₂ j))]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      exact chiral_sum_fin_mul n₁ n₂ fun i j =>
        (c₁ i * c₂ j *
          Complex.exp (-Complex.I *
            ((inner ℂ (chiralOneParticleMap (f₁ i))
              (chiralOneParticleMap (f₂ j))).im : ℂ)) *
          Complex.exp ((-(‖chiralOneParticleMap (f₁ i + f₂ j)‖ ^ 2 / 2) : ℝ) +
            Complex.I * inner ℂ (chiralOneParticleMap (f₁ i + f₂ j)) w)) •
          expVec (w + Complex.I • chiralOneParticleMap (f₁ i + f₂ j))
    · rw [star_mul]
      change (star B) ((star A) (expVec w)) = _
      rw [hA2 w, map_sum]
      have hstep (i : Fin n₁) :
          (star B) (((starRingEnd ℂ) (c₁ i) *
              Complex.exp ((-(‖chiralOneParticleMap (f₁ i)‖ ^ 2 / 2) : ℝ) -
                Complex.I * inner ℂ (chiralOneParticleMap (f₁ i)) w)) •
            expVec (w - Complex.I • chiralOneParticleMap (f₁ i))) =
          ∑ j : Fin n₂,
            ((starRingEnd ℂ) (c₁ i * c₂ j *
              Complex.exp (-Complex.I *
                ((inner ℂ (chiralOneParticleMap (f₁ i))
                  (chiralOneParticleMap (f₂ j))).im : ℂ))) *
              Complex.exp ((-(‖chiralOneParticleMap (f₁ i + f₂ j)‖ ^ 2 / 2) : ℝ) -
                Complex.I * inner ℂ (chiralOneParticleMap (f₁ i + f₂ j)) w)) •
              expVec (w - Complex.I • chiralOneParticleMap (f₁ i + f₂ j)) := by
        rw [map_smul, hB2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, chiralOneParticleMap_add, smul_add, ← sub_sub,
          chiral_weyl_mul_coeff_sub (c₁ i) (c₂ j)
            (chiralOneParticleMap (f₁ i)) (chiralOneParticleMap (f₂ j)) w]
      simp_rw [hstep]
      exact chiral_sum_fin_mul n₁ n₂ fun i j =>
        ((starRingEnd ℂ) (c₁ i * c₂ j *
          Complex.exp (-Complex.I *
            ((inner ℂ (chiralOneParticleMap (f₁ i))
              (chiralOneParticleMap (f₂ j))).im : ℂ))) *
          Complex.exp ((-(‖chiralOneParticleMap (f₁ i + f₂ j)‖ ^ 2 / 2) : ℝ) -
            Complex.I * inner ℂ (chiralOneParticleMap (f₁ i + f₂ j)) w)) •
          expVec (w - Complex.I • chiralOneParticleMap (f₁ i + f₂ j))
  let S : StarSubalgebra ℂ (ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
    { carrier := {A | ChiralHasWeylActionPair A}
      mul_mem' := fun ha hb => hmul ha hb
      one_mem' := h1
      add_mem' := fun ha hb => hadd ha hb
      zero_mem' := h0
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact hsmul c h1
      star_mem' := fun ha => hstar ha }
  have hle : compactHalfLineAlg ≤ S := by
    refine StarAlgebra.adjoin_le ?_
    rintro A ⟨f, hsupp, hW, t, rfl⟩
    refine ⟨1, fun _ => 1, fun _ => t • f, fun _ => ?_, fun w => ?_, fun w => ?_⟩
    · exact ⟨hsupp.smul_left,
        (tsupport_smul_subset_right (fun _ : ℝ => t) (f : ℝ → ℝ)).trans hW⟩
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
        chiralOneParticleMap_smul]
      rw [segalUnitaryGroup_expVec (chiralOneParticleMap f) w t,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left, Complex.conj_ofReal, smul_smul]
      congr 2
      · congr 1
        · push_cast; ring
        · ring
    · rw [segalUnitaryGroup_star]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one, one_mul,
        chiralOneParticleMap_smul]
      rw [segalUnitaryGroup_expVec (chiralOneParticleMap f) w (-t),
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left, Complex.conj_ofReal, smul_smul, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul]
      congr 2
      · congr 1
        · push_cast; ring
        · push_cast; ring
      · congr 2; push_cast; ring
  exact hle ha

private theorem chiral_continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem compactHalfLine_mem_halfGraph
    {a : ChiralFockSpace →L[ℂ] ChiralFockSpace} (ha : a ∈ compactHalfLineAlg) :
    (a chiralVacuum, chiralReflectionFock.toFun ((star a) chiralVacuum)) ∈
      (borelRealSpectralCalculus chiralDilationPVM).halfGraph := by
  obtain ⟨n, c, f, hf, hA1, hA2⟩ := compactHalfLineAlg_hasWeylActionPair ha
  let F : ℂ → ChiralFockSpace := fun z =>
    ∑ k : Fin n, (c k * Complex.exp ((-(‖chiralOneParticleMap (f k)‖ ^ 2 / 2) : ℝ))) •
      expVec (Complex.I • chiralDilationStripVec (f k) (hf k).1 (hf k).2 z)
  refine halfGraph_of_weak_strip chiralDilationPVM (F := F) ?_ ?_ ?_ ?_
  · intro v
    have hfun : (fun z => inner ℂ v (F z)) = fun z =>
        ∑ k : Fin n, (c k * Complex.exp ((-(‖chiralOneParticleMap (f k)‖ ^ 2 / 2) : ℝ))) *
          inner ℂ v
            (expVec (Complex.I • chiralDilationStripVec (f k) (hf k).1 (hf k).2 z)) := by
      funext z
      dsimp only [F]
      rw [inner_sum (𝕜 := ℂ)]
      exact Finset.sum_congr rfl fun k _ => inner_smul_right _ _ _
    rw [hfun]
    refine chiral_continuousOn_sum_finset _ fun k _ => continuousOn_const.mul ?_
    have h1 := (continuousOn_chiralDilationStripVec (f k) (hf k).1 (hf k).2).const_smul Complex.I
    exact continuousOn_const.inner (continuous_expVec.comp_continuousOn h1)
  · intro v z hz0 hzp
    have hfun : (fun w => inner ℂ v (F w)) = fun w =>
        ∑ k : Fin n, (c k * Complex.exp ((-(‖chiralOneParticleMap (f k)‖ ^ 2 / 2) : ℝ))) *
          inner ℂ v
            (expVec (Complex.I • chiralDilationStripVec (f k) (hf k).1 (hf k).2 w)) := by
      funext w
      dsimp only [F]
      rw [inner_sum (𝕜 := ℂ)]
      exact Finset.sum_congr rfl fun k _ => inner_smul_right _ _ _
    rw [hfun]
    let U : Set ℂ := {w : ℂ | 0 < w.im} ∩ {w : ℂ | w.im < Real.pi}
    have hUopen : IsOpen U :=
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im (continuous_const : Continuous fun _ : ℂ => Real.pi))
    refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.const_mul ?_ _
    refine differentiableAt_inner_expVec hUopen ⟨hz0, hzp⟩ (fun w hw => ?_) v
    exact (differentiableAt_chiralDilationStripVec (f k) (hf k).1 (hf k).2 hw.1 hw.2).const_smul
      Complex.I
  · intro σ
    rw [chiralDilationCalculus_unitary]
    have hneg : -2 * Real.pi * (-σ / (2 * Real.pi)) = σ := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    rw [hneg]
    have ha0 : a chiralVacuum = ∑ k : Fin n,
        (c k * Complex.exp ((-(‖chiralOneParticleMap (f k)‖ ^ 2 / 2) : ℝ))) •
          expVec (Complex.I • chiralOneParticleMap (f k)) := by
      change a (vacuum ChiralOneParticleSpace) = _
      rw [← expVec_zero, hA1 0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_zero_right (𝕜 := ℂ), mul_zero, add_zero, zero_add]
    rw [ha0, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    change _ = _ • secondQuantization ChiralOneParticleSpace
      (chiralDilationOneParticle σ).toLinearIsometry
      (expVec (Complex.I • chiralOneParticleMap (f k)))
    rw [secondQuantization_expVec, map_smul, chiralDilationStripVec_real]
    rfl
  · have hstar0 : (star a) chiralVacuum = ∑ k : Fin n,
        ((starRingEnd ℂ) (c k) *
          Complex.exp ((-(‖chiralOneParticleMap (f k)‖ ^ 2 / 2) : ℝ))) •
          expVec (-(Complex.I • chiralOneParticleMap (f k))) := by
      change (star a) (vacuum ChiralOneParticleSpace) = _
      rw [← expVec_zero, hA2 0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_zero_right (𝕜 := ℂ), mul_zero, sub_zero, zero_sub]
    rw [hstar0]
    change F ((Real.pi : ℂ) * Complex.I) = (antiunitaryEquiv chiralReflectionFock) _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smulₛₗ]
    change _ = ((starRingEnd ℂ) ((starRingEnd ℂ) (c k) *
        Complex.exp ((-(‖chiralOneParticleMap (f k)‖ ^ 2 / 2) : ℝ)))) •
      FockAntiunitary.lift ChiralOneParticleSpace chiralReflectionOneParticle
        (expVec (-(Complex.I • chiralOneParticleMap (f k))))
    rw [map_mul, starRingEnd_self_apply, ← Complex.exp_conj, Complex.conj_ofReal, lift_expVec]
    have hJneg : chiralReflectionOneParticle.toFun
        (-(Complex.I • chiralOneParticleMap (f k))) =
        Complex.I • chiralReflectionOneParticle.toFun (chiralOneParticleMap (f k)) := by
      change (antiunitaryEquiv chiralReflectionOneParticle)
        (-(Complex.I • chiralOneParticleMap (f k))) = _
      rw [map_neg, map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
      rfl
    rw [hJneg, chiralDilationStripVec_pi]

private theorem dilation_conj_compactHalfLineAlg (s : ℝ)
    {a : ChiralFockSpace →L[ℂ] ChiralFockSpace} (ha : a ∈ compactHalfLineAlg) :
    (chiralMobiusFockEquiv (dilationSL2R s)).conjStarAlgEquiv a ∈ compactHalfLineAlg := by
  let e := (chiralMobiusFockEquiv (dilationSL2R s)).conjStarAlgEquiv
  have hgen : e '' compactHalfLineGenerators ⊆ compactHalfLineGenerators := by
    rintro _ ⟨_, ⟨f, hsupp, hW, t, rfl⟩, rfl⟩
    obtain ⟨g, hg_cs, hg_supp, hfg⟩ := exists_chiralTestFn_mobius_transport (dilationSL2R s) f
      hsupp (fun y _ => by simp [dilationSL2R, (Real.exp_pos _).ne'])
    have hfg' : chiralDilationOneParticle s (chiralOneParticleMap f) = chiralOneParticleMap g := hfg
    have hconj : e (((segalUnitaryGroup (chiralOneParticleMap f)).U t).toClm) =
        ((segalUnitaryGroup (chiralOneParticleMap g)).U t).toClm := by
      have h1 := secondQuantizationEquiv_conj_segalUnitaryGroup (h := ChiralOneParticleSpace)
        (chiralDilationOneParticle s) (chiralOneParticleMap f) t
      change (secondQuantizationEquiv (chiralDilationOneParticle s)).conjStarAlgEquiv
        (((segalUnitaryGroup (chiralOneParticleMap f)).U t).toClm) = _
      rw [h1, hfg']
    refine ⟨g, hg_cs, hg_supp.trans ?_, t, hconj⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [mobiusReal_dilation]
    exact mul_pos (Real.exp_pos s) (hW hy)
  have hle : compactHalfLineAlg.map (e : _ →⋆ₐ[ℂ] _) ≤ compactHalfLineAlg := by
    rw [compactHalfLineAlg, StarAlgHom.map_adjoin]
    exact StarAlgebra.adjoin_le (hgen.trans (StarAlgebra.subset_adjoin ℂ _))
  exact hle ⟨a, ha, rfl⟩

private def halfLineRealSubspace : Submodule ℝ ChiralFockSpace :=
  ({ carrier := {x | ∃ a ∈ compactHalfLineAlg, star a = a ∧ x = a chiralVacuum}
     add_mem' := by
       rintro _ _ ⟨a, ha, hsa, rfl⟩ ⟨b, hb, hsb, rfl⟩
       exact ⟨a + b, add_mem ha hb, by rw [star_add, hsa, hsb], rfl⟩
     zero_mem' := ⟨0, zero_mem _, star_zero _, rfl⟩
     smul_mem' := by
       rintro r _ ⟨a, ha, hsa, rfl⟩
       refine ⟨(r : ℂ) • a, compactHalfLineAlg.smul_mem ha (r : ℂ), ?_, ?_⟩
       · rw [star_smul, Complex.star_def, Complex.conj_ofReal, hsa]
       · change r • a _ = ((r : ℂ) • a) _
         exact (Complex.coe_smul r (a _)).symm } :
    Submodule ℝ ChiralFockSpace).topologicalClosure

private theorem half_add_sub_eq {E : Type*} [AddCommGroup E] [Module ℂ E] (a b : E) :
    (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b + ((1 / 2 : ℂ) • a - (1 / 2 : ℂ) • b) = a := by
  have h : (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b + ((1 / 2 : ℂ) • a - (1 / 2 : ℂ) • b) =
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • a := by abel
  rw [h, ← add_smul]
  norm_num

private theorem half_add_sub_eq_snd {E : Type*} [AddCommGroup E] [Module ℂ E] (a b : E) :
    (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b + ((1 / 2 : ℂ) • b - (1 / 2 : ℂ) • a) = b := by
  rw [add_comm ((1 / 2 : ℂ) • a)]
  exact half_add_sub_eq b a

private theorem halfLineRealSubspace_eq_standard :
    ∀ x : ChiralFockSpace,
      (x, chiralReflectionFock.toFun x) ∈
        (borelRealSpectralCalculus chiralDilationPVM).halfGraph →
      x ∈ halfLineRealSubspace := by
  have : Nontrivial ChiralFockSpace := segalFockNontrivial
  let E := chiralDilationPVM
  let D := borelRealSpectralCalculus E
  let J := chiralReflectionFock
  let K0 : Submodule ℝ ChiralFockSpace :=
    { carrier := {x | ∃ a ∈ compactHalfLineAlg, star a = a ∧ x = a chiralVacuum}
      add_mem' := by
        rintro _ _ ⟨a, ha, hsa, rfl⟩ ⟨b, hb, hsb, rfl⟩
        exact ⟨a + b, add_mem ha hb, by rw [star_add, hsa, hsb], rfl⟩
      zero_mem' := ⟨0, zero_mem _, star_zero _, rfl⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, hsa, rfl⟩
        refine ⟨(r : ℂ) • a, compactHalfLineAlg.smul_mem ha (r : ℂ), ?_, ?_⟩
        · rw [star_smul, Complex.star_def, Complex.conj_ofReal, hsa]
        · change r • a _ = ((r : ℂ) • a) _
          exact (Complex.coe_smul r (a _)).symm }
  refine longo_borchers_standard_subspace_eq E J chiralReflectionFock_comm_dilationPVM
    halfLineRealSubspace (Submodule.isClosed_topologicalClosure _) ?_ ?_ ?_
  · intro x hx
    apply halfGraph_of_proj_Icc_eq E
    intro n
    let P := (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
    let T := D.calculus (halfExponentialCutoff n)
    have hclosed : IsClosed {y : ChiralFockSpace | P (J.toFun y) = P (T y)} :=
      isClosed_eq (P.continuous.comp J.continuous) (P.continuous.comp T.continuous)
    have hsub : (K0 : Set ChiralFockSpace) ⊆ {y : ChiralFockSpace | P (J.toFun y) = P (T y)} := by
      rintro _ ⟨a, ha, hsa, rfl⟩
      have hhg := compactHalfLine_mem_halfGraph ha
      rw [hsa] at hhg
      exact halfGraph_proj_Icc_eq E hhg n
    exact closure_minimal hsub hclosed hx
  · intro t x hx
    have hcont : Continuous (fun y : ChiralFockSpace => D.unitary t y) := (D.unitary t).continuous
    have hsub : D.unitary t '' (K0 : Set ChiralFockSpace) ⊆ (K0 : Set ChiralFockSpace) := by
      rintro _ ⟨_, ⟨a, ha, hsa, rfl⟩, rfl⟩
      let M := dilationSL2R (-2 * Real.pi * t)
      let b := (chiralMobiusFockEquiv M).conjStarAlgEquiv a
      refine ⟨b, dilation_conj_compactHalfLineAlg (-2 * Real.pi * t) ha, ?_, ?_⟩
      · dsimp only [b]; rw [← map_star, hsa]
      · rw [chiralDilationCalculus_unitary]
        change chiralMobiusFockEquiv M (a chiralVacuum) =
          chiralMobiusFockEquiv M (a ((chiralMobiusFockEquiv M).symm chiralVacuum))
        congr 2
        exact (secondQuantization_vacuum (h := ChiralOneParticleSpace) _).symm
    exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)
  · rw [dense_iff_closure_eq]
    ext ψ
    simp only [Set.mem_univ, iff_true]
    have hsub : {x : ChiralFockSpace | ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace,
        a ∈ compactHalfLineAlg ∧ x = a chiralVacuum} ⊆
        {z : ChiralFockSpace | ∃ u ∈ halfLineRealSubspace, ∃ v ∈ halfLineRealSubspace,
          z = u + Complex.I • v} := by
      rintro _ ⟨a, ha, rfl⟩
      let a₁ : ChiralFockSpace →L[ℂ] ChiralFockSpace := ((1 / 2 : ℂ)) • (a + star a)
      let a₂ : ChiralFockSpace →L[ℂ] ChiralFockSpace := ((1 / (2 * Complex.I) : ℂ)) • (a - star a)
      have ha₁ : a₁ ∈ compactHalfLineAlg :=
        compactHalfLineAlg.smul_mem (add_mem ha (star_mem ha)) _
      have ha₂ : a₂ ∈ compactHalfLineAlg :=
        compactHalfLineAlg.smul_mem (sub_mem ha (star_mem ha)) _
      have hs₁ : star a₁ = a₁ := by
        dsimp only [a₁]
        rw [star_smul, star_add, star_star, add_comm]
        congr 1; simp
      have hs₂ : star a₂ = a₂ := by
        dsimp only [a₂]
        rw [star_smul, star_sub, star_star, Complex.star_def]
        have hcoef : (starRingEnd ℂ) (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
          simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]; ring
        rw [hcoef, neg_smul, ← smul_neg, neg_sub]
      refine ⟨a₁ chiralVacuum, subset_closure ⟨a₁, ha₁, hs₁, rfl⟩,
        a₂ chiralVacuum, subset_closure ⟨a₂, ha₂, hs₂, rfl⟩, ?_⟩
      have hdecomp : a = a₁ + Complex.I • a₂ := by
        dsimp only [a₁, a₂]
        ext v
        change a v = (1 / 2 : ℂ) • (a v + (star a) v) +
          Complex.I • ((1 / (2 * Complex.I) : ℂ) • (a v - (star a) v))
        simp only [smul_add, smul_sub, smul_smul]
        have hc1 : Complex.I * (1 / (2 * Complex.I)) = (1 / 2 : ℂ) := by
          field_simp [Complex.I_ne_zero]
        rw [hc1]
        exact (half_add_sub_eq (a v) ((star a) v)).symm
      rw [hdecomp]; rfl
    have h1 := closure_mono hsub
    rw [compactHalfLineAlg_cyclic.closure_eq] at h1
    exact h1 (Set.mem_univ ψ)

private theorem halfLineVN_mem_halfGraph
    {a : ChiralFockSpace →L[ℂ] ChiralFockSpace} (ha : a ∈ chiralRegionVN (Ioi (0 : ℝ))) :
    (a chiralVacuum, chiralReflectionFock.toFun ((star a) chiralVacuum)) ∈
      (borelRealSpectralCalculus chiralDilationPVM).halfGraph := by
  have : Nontrivial ChiralFockSpace := segalFockNontrivial
  let E := chiralDilationPVM
  let D := borelRealSpectralCalculus E
  let J := chiralReflectionFock
  let Ω := chiralVacuum
  have hpair_core : ∀ b ∈ compactHalfLineAlg, star b = b →
      inner ℂ (J.toFun ((star a) Ω)) (b Ω) = inner ℂ (a Ω) (J.toFun (b Ω)) := by
    intro b hb hsb
    let c := antiunitaryConj J b
    have hcL : c ∈ chiralRegionAlg (Iio (0 : ℝ)) := by
      have hmem : c ∈ antiunitaryConj J '' (chiralRegionAlg (Ioi (0 : ℝ)) : Set _) :=
        ⟨b, compactHalfLineAlg_le_regionAlg hb, rfl⟩
      rwa [antiunitaryConj_chiralReflectionFock_regionAlg_Ioi] at hmem
    have hsc : star c = c := by dsimp only [c]; rw [← antiunitaryConj_star, hsb]
    have hccomm : c * a = a * c := by
      have hloc := chiralRegionVN_locality
        (Set.disjoint_left.mpr fun x hx hy => lt_asymm (show 0 < x from hx) (show x < 0 from hy))
        ha (le_bicommutantVN _ hcL)
      exact hloc.eq.symm
    have hcΩ : c Ω = J.toFun (b Ω) := by
      change J.toFun (b (J.toFun Ω)) = J.toFun (b Ω)
      rw [chiralReflectionFock_vacuum]
    have h1 : inner ℂ (J.toFun ((star a) Ω)) (b Ω) = inner ℂ (J.toFun (b Ω)) ((star a) Ω) := by
      have h := J.antiunitary ((star a) Ω) (J.toFun (b Ω))
      rwa [J.involution] at h
    rw [h1, ← hcΩ, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right a (c Ω) Ω]
    change inner ℂ ((a * c) Ω) Ω = inner ℂ (a Ω) (c Ω)
    rw [← hccomm]
    change inner ℂ (c (a Ω)) Ω = inner ℂ (a Ω) (c Ω)
    rw [← ContinuousLinearMap.adjoint_inner_right c (a Ω) Ω,
      ← ContinuousLinearMap.star_eq_adjoint, hsc]
  have hpair_K : ∀ y ∈ halfLineRealSubspace,
      inner ℂ (J.toFun ((star a) Ω)) y = inner ℂ (a Ω) (J.toFun y) := by
    intro y hy
    have hcl : IsClosed {z : ChiralFockSpace |
        inner ℂ (J.toFun ((star a) Ω)) z = inner ℂ (a Ω) (J.toFun z)} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner J.continuous)
    exact closure_minimal (by rintro _ ⟨b, hb, hsb, rfl⟩; exact hpair_core b hb hsb) hcl hy
  apply halfGraph_of_proj_Icc_eq E
  intro n
  let S := Icc (-(n : ℝ)) n
  let P := (E.proj S measurableSet_Icc).toClm
  let T := D.calculus (halfExponentialCutoff n)
  apply ext_inner_right ℂ
  intro v
  let w := P v
  let S0 := J.toFun (P (T v))
  have hw_hg : (w, J.toFun S0) ∈ D.halfGraph := by
    dsimp only [S0]; rw [J.involution]; exact proj_Icc_mem_halfGraph E n v
  have hS0_hg : (S0, J.toFun w) ∈ D.halfGraph :=
    borel_halfGraph_symmetric E J chiralReflectionFock_comm_dilationPVM hw_hg
  let y₁ : ChiralFockSpace := w + S0
  let y₂ : ChiralFockSpace := Complex.I • (w - S0)
  have hy₁_hg : (y₁, J.toFun y₁) ∈ D.halfGraph := by
    have hJy₁ : J.toFun y₁ = J.toFun w + J.toFun S0 := J.map_add w S0
    rw [hJy₁, add_comm (J.toFun w)]
    exact (hw_hg.add hS0_hg).congr fun k =>
      (map_add (D.calculus (halfExponentialCutoff k)) w S0).symm
  have hy₂_hg : (y₂, J.toFun y₂) ∈ D.halfGraph := by
    have hJy₂ : J.toFun y₂ = Complex.I • (J.toFun S0 - J.toFun w) := by
      change (antiunitaryEquiv J) (Complex.I • (w - S0)) = _
      rw [map_smulₛₗ, Complex.conj_I, map_sub, neg_smul, ← smul_neg, neg_sub]; rfl
    rw [hJy₂]
    exact ((hw_hg.sub hS0_hg).const_smul Complex.I).congr fun k => by rw [← map_sub, ← map_smul]
  have hy₁_K : y₁ ∈ halfLineRealSubspace := halfLineRealSubspace_eq_standard y₁ hy₁_hg
  have hy₂_K : y₂ ∈ halfLineRealSubspace := halfLineRealSubspace_eq_standard y₂ hy₂_hg
  have hw_dec : w = ((1 / 2 : ℂ)) • y₁ - ((Complex.I / 2 : ℂ)) • y₂ := by
    dsimp only [y₁, y₂]
    have hi : -(Complex.I / 2 : ℂ) * Complex.I = (1 / 2 : ℂ) := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [sub_eq_add_neg, ← neg_smul, smul_smul, hi, smul_add, smul_sub]
    exact (half_add_sub_eq w S0).symm
  have hPT_dec : P (T v) = ((1 / 2 : ℂ)) • J.toFun y₁ - ((Complex.I / 2 : ℂ)) • J.toFun y₂ := by
    have hJy₁ : J.toFun y₁ = J.toFun w + P (T v) := by
      dsimp only [y₁, S0]; rw [J.map_add, J.involution]
    have hJy₂ : J.toFun y₂ = Complex.I • (P (T v) - J.toFun w) := by
      change (antiunitaryEquiv J) (Complex.I • (w - S0)) = _
      rw [map_smulₛₗ, Complex.conj_I, map_sub, neg_smul, ← smul_neg, neg_sub]
      change Complex.I • (J.toFun S0 - J.toFun w) = _
      dsimp only [S0]; rw [J.involution]
    have hi : -(Complex.I / 2 : ℂ) * Complex.I = (1 / 2 : ℂ) := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [hJy₁, hJy₂, sub_eq_add_neg, ← neg_smul, smul_smul, hi, smul_add, smul_sub]
    exact (half_add_sub_eq_snd (J.toFun w) (P (T v))).symm
  have hL : inner ℂ (P (J.toFun ((star a) Ω))) v = inner ℂ (J.toFun ((star a) Ω)) w :=
    (E.proj S measurableSet_Icc).self_adjoint _ _
  have hTsa : star T = T := by
    have hst : star (halfExponentialCutoff n) = halfExponentialCutoff n := by
      ext r; exact Complex.conj_ofReal _
    change star (D.calculus (halfExponentialCutoff n)) = D.calculus (halfExponentialCutoff n)
    rw [← map_star, hst]
  have hPcommT : P.comp T = T.comp P := by
    have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
          halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff n).norm_coe_le_norm r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    have h2 := BorelPVM.offDiagOpB_proj_right_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
          halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff n).norm_coe_le_norm r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    exact h1.trans h2.symm
  have hR : inner ℂ (P (T (a Ω))) v = inner ℂ (a Ω) (P (T v)) := by
    rw [(E.proj S measurableSet_Icc).self_adjoint (T (a Ω)) v]
    have hTadj : inner ℂ (T (a Ω)) (P v) = inner ℂ (a Ω) (T (P v)) := by
      have h := ContinuousLinearMap.adjoint_inner_left T (P v) (a Ω)
      rw [← ContinuousLinearMap.star_eq_adjoint, hTsa] at h
      exact h
    rw [hTadj]
    congr 1
    exact (congrArg (fun L : ChiralFockSpace →L[ℂ] ChiralFockSpace => L v) hPcommT).symm
  rw [hL, hR, hw_dec, hPT_dec, inner_sub_right, inner_sub_right,
    inner_smul_right (𝕜 := ℂ) _ y₁, inner_smul_right (𝕜 := ℂ) _ y₂,
    inner_smul_right (𝕜 := ℂ) _ (J.toFun y₁), inner_smul_right (𝕜 := ℂ) _ (J.toFun y₂),
    hpair_K y₁ hy₁_K, hpair_K y₂ hy₂_K]

private theorem halfLine_tomita_graph :
    closure {p : ChiralFockSpace × ChiralFockSpace |
      ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace,
        a ∈ chiralRegionVN (Ioi (0 : ℝ)) ∧
        p = (a chiralVacuum, (star a) chiralVacuum)} =
      {p | ∃ q : ChiralFockSpace,
        (p.1, q) ∈ (borelRealSpectralCalculus chiralDilationPVM).halfGraph ∧
        p.2 = (antiunitaryEquiv chiralReflectionFock) q} := by
  have : Nontrivial ChiralFockSpace := segalFockNontrivial
  let E := chiralDilationPVM
  let D := borelRealSpectralCalculus E
  let J := chiralReflectionFock
  let Ω : ChiralFockSpace := chiralVacuum
  let G_alg : Set (ChiralFockSpace × ChiralFockSpace) :=
    closure {p | ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace,
      a ∈ chiralRegionVN (Ioi (0 : ℝ)) ∧ p = (a Ω, (star a) Ω)}
  let G_geo : Set (ChiralFockSpace × ChiralFockSpace) :=
    {p | ∃ q : ChiralFockSpace, (p.1, q) ∈ D.halfGraph ∧ p.2 = (antiunitaryEquiv J) q}
  have hgeo_cl : IsClosed G_geo := by
    have heq : G_geo = ⋂ n : ℕ, {p : ChiralFockSpace × ChiralFockSpace |
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (J.toFun p.2) =
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) p.1)} := by
      ext ⟨x, y⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, G_geo]
      constructor
      · rintro ⟨q, hq, hy⟩ n
        have hJq : J.toFun y = q := by rw [hy]; exact J.involution q
        rw [hJq]; exact halfGraph_proj_Icc_eq E hq n
      · intro h; exact ⟨J.toFun y, halfGraph_of_proj_Icc_eq E h, (J.involution y).symm⟩
    rw [heq]
    refine isClosed_iInter fun n => isClosed_eq
      ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.continuous.comp
        (J.continuous.comp continuous_snd))
      ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.continuous.comp
        ((D.calculus (halfExponentialCutoff n)).continuous.comp continuous_fst))
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ hgeo_cl
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨J.toFun ((star a) Ω), halfLineVN_mem_halfGraph ha, (J.involution _).symm⟩
  · rintro ⟨x, y⟩ ⟨q, hq, rfl⟩
    have hsym : (J.toFun q, J.toFun x) ∈ D.halfGraph := by
      have hq' : (x, J.toFun (J.toFun q)) ∈ D.halfGraph := by rwa [J.involution]
      exact borel_halfGraph_symmetric E J chiralReflectionFock_comm_dilationPVM hq'
    let x₁ : ChiralFockSpace := ((1 / 2 : ℂ)) • (x + J.toFun q)
    let x₂ : ChiralFockSpace := ((1 / (2 * Complex.I) : ℂ)) • (x - J.toFun q)
    have hx₁_hg : (x₁, J.toFun x₁) ∈ D.halfGraph := by
      have hJx₁ : J.toFun x₁ = ((1 / 2 : ℂ)) • (q + J.toFun x) := by
        change (antiunitaryEquiv J) (((1 / 2 : ℂ)) • (x + J.toFun q)) = _
        rw [map_smulₛₗ, map_add]
        change (starRingEnd ℂ) (1 / 2 : ℂ) • (J.toFun x + J.toFun (J.toFun q)) = _
        have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
          simp only [map_div₀, map_one, map_ofNat]
        rw [hhalf, J.involution, add_comm]
      rw [hJx₁]
      exact ((hq.add hsym).const_smul (1 / 2 : ℂ)).congr fun k => by rw [← map_add, ← map_smul]
    have hx₂_hg : (x₂, J.toFun x₂) ∈ D.halfGraph := by
      have hJx₂ : J.toFun x₂ = ((1 / (2 * Complex.I) : ℂ)) • (q - J.toFun x) := by
        change (antiunitaryEquiv J) (((1 / (2 * Complex.I) : ℂ)) • (x - J.toFun q)) = _
        rw [map_smulₛₗ, map_sub]
        change (starRingEnd ℂ) (1 / (2 * Complex.I)) • (J.toFun x - J.toFun (J.toFun q)) = _
        rw [J.involution]
        have hcoef : (starRingEnd ℂ) (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
          simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]; ring
        rw [hcoef, neg_smul, ← smul_neg, neg_sub]
      rw [hJx₂]
      exact ((hq.sub hsym).const_smul (1 / (2 * Complex.I) : ℂ)).congr fun k => by
        rw [← map_sub, ← map_smul]
    have hx₁_K : x₁ ∈ halfLineRealSubspace := halfLineRealSubspace_eq_standard x₁ hx₁_hg
    have hx₂_K : x₂ ∈ halfLineRealSubspace := halfLineRealSubspace_eq_standard x₂ hx₂_hg
    have hdiag (u : ChiralFockSpace) (hu : u ∈ halfLineRealSubspace) : (u, u) ∈ G_alg := by
      have hcl : IsClosed {z : ChiralFockSpace | (z, z) ∈ G_alg} :=
        isClosed_closure.preimage (continuous_id.prodMk continuous_id)
      refine closure_minimal ?_ hcl hu
      rintro _ ⟨b, hb, hsb, rfl⟩
      exact subset_closure ⟨b, compactHalfLineAlg_le_regionVN hb, by rw [hsb]⟩
    have himag (u : ChiralFockSpace) (hu : u ∈ halfLineRealSubspace) :
        (Complex.I • u, -Complex.I • u) ∈ G_alg := by
      have hcl : IsClosed {z : ChiralFockSpace | (Complex.I • z, -Complex.I • z) ∈ G_alg} :=
        isClosed_closure.preimage ((continuous_const_smul Complex.I).prodMk
          (continuous_const_smul (-Complex.I)))
      refine closure_minimal ?_ hcl hu
      rintro _ ⟨b, hb, hsb, rfl⟩
      refine subset_closure ⟨Complex.I • b,
        (chiralRegionVN (Ioi (0 : ℝ))).smul_mem (compactHalfLineAlg_le_regionVN hb) Complex.I, ?_⟩
      apply Prod.ext
      · rfl
      · change -Complex.I • b Ω = (star (Complex.I • b)) Ω
        rw [star_smul, Complex.star_def, Complex.conj_I, hsb]; rfl
    have hadd_alg : ∀ p₁ ∈ G_alg, ∀ p₂ ∈ G_alg, p₁ + p₂ ∈ G_alg := by
      let G0 : Submodule ℝ (ChiralFockSpace × ChiralFockSpace) :=
        { carrier := {p | ∃ a : ChiralFockSpace →L[ℂ] ChiralFockSpace,
            a ∈ chiralRegionVN (Ioi (0 : ℝ)) ∧ p = (a Ω, (star a) Ω)}
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            refine ⟨a + b, add_mem ha hb, Prod.ext rfl ?_⟩
            change (star a) Ω + (star b) Ω = (star (a + b)) Ω
            rw [star_add]; rfl
          zero_mem' := by
            refine ⟨0, zero_mem _, Prod.ext rfl ?_⟩
            change (0 : ChiralFockSpace) = (star (0 : ChiralFockSpace →L[ℂ] ChiralFockSpace)) Ω
            rw [star_zero]; rfl
          smul_mem' := by
            rintro r _ ⟨a, ha, rfl⟩
            refine ⟨(r : ℂ) • a, (chiralRegionVN (Ioi (0 : ℝ))).smul_mem ha (r : ℂ),
              Prod.ext ?_ ?_⟩
            · change r • a Ω = ((r : ℂ) • a) Ω
              exact (Complex.coe_smul r (a Ω)).symm
            · change r • (star a) Ω = (star ((r : ℂ) • a)) Ω
              rw [star_smul, Complex.star_def, Complex.conj_ofReal]
              exact (Complex.coe_smul r ((star a) Ω)).symm }
      intro p₁ hp₁ p₂ hp₂
      exact G0.topologicalClosure.add_mem hp₁ hp₂
    have hpair_eq : (x₁, x₁) + (Complex.I • x₂, -Complex.I • x₂) =
        (x, (antiunitaryEquiv J) q) := by
      have hc1 : Complex.I * (1 / (2 * Complex.I)) = (1 / 2 : ℂ) := by
        field_simp [Complex.I_ne_zero]
      apply Prod.ext
      · change x₁ + Complex.I • x₂ = x
        dsimp only [x₁, x₂]
        rw [smul_add, smul_smul, hc1, smul_sub]
        exact half_add_sub_eq x (J.toFun q)
      · change x₁ + -Complex.I • x₂ = J.toFun q
        dsimp only [x₁, x₂]
        rw [neg_smul, smul_add, smul_smul, hc1, smul_sub, neg_sub]
        exact half_add_sub_eq_snd x (J.toFun q)
    rw [← hpair_eq]
    exact hadd_alg _ (hdiag x₁ hx₁_K) _ (himag x₂ hx₂_K)

private def halfLineStandardModularData : StandardModularData ChiralFockSpace where
  M := chiralRegionVN (Ioi (0 : ℝ))
  xi := chiralVacuum
  norm_xi := vacuum_norm ChiralOneParticleSpace
  cyclic := chiralRegionVN_vacuum_cyclic isOpen_Ioi ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  separating := chiralRegionVN_vacuum_separating
    ⟨Iio 0, isOpen_Iio, ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩,
      Set.disjoint_left.mpr fun x hx hy => lt_asymm (show 0 < x from hx) (show x < 0 from hy)⟩
  D := borelRealSpectralCalculus chiralDilationPVM
  J := antiunitaryEquiv chiralReflectionFock
  conjugation := chiralReflectionFock.involution
  tomita_graph := halfLine_tomita_graph

theorem halfLine_bisognano_wichmann :
    ∃ S : StandardModularData ChiralFockSpace,
      S.M = chiralRegionVN (Ioi (0 : ℝ)) ∧
      S.xi = chiralVacuum ∧
      (∀ (t : ℝ) (x : ChiralFockSpace),
        S.D.unitary t x =
          chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t)) x) ∧
      (∀ x : ChiralFockSpace, S.J x = chiralReflectionFock.toFun x) :=
  ⟨halfLineStandardModularData, rfl, rfl, chiralDilationCalculus_unitary, fun _ => rfl⟩

theorem halfLine_haag_duality :
    ((chiralRegionVN (Ioi (0 : ℝ))).commutant : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) =
      (chiralRegionVN (Iio (0 : ℝ)) : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) := by
  have h1 := PhysProof.Analysis.ModularTheory.FiniteGNSBridge.jConjugate_image_eq_commutant
    halfLineStandardModularData
  have h2 : halfLineStandardModularData.jConjugate = antiunitaryConj chiralReflectionFock := by
    funext a; ext x; rfl
  change ((halfLineStandardModularData.M.commutant : VonNeumannAlgebra ChiralFockSpace) :
      Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) = _
  rw [← h1, h2]
  exact antiunitaryConj_chiralReflectionFock_regionVN_Ioi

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
  have : Nontrivial ChiralFockSpace := segalFockNontrivial
  obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ :=
    borel_kms_strip_of_standardModularData chiralDilationPVM chiralReflectionFock
      halfLineStandardModularData rfl rfl chiralReflectionFock_comm_dilationPVM
      chiralDilationCalculus_unitary_vacuum ha hb
  have hconj (s : ℝ) :
      halfLineStandardModularData.D.unitary (-s / (2 * Real.pi)) * b *
        halfLineStandardModularData.D.unitary (s / (2 * Real.pi)) =
      (chiralMobiusFockEquiv (dilationSL2R s)).conjStarAlgEquiv b := by
    have h1 : -2 * Real.pi * (-s / (2 * Real.pi)) = s := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
    have h2 : -2 * Real.pi * (s / (2 * Real.pi)) = -s := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
    ext x
    change (borelRealSpectralCalculus chiralDilationPVM).unitary (-s / (2 * Real.pi))
        (b ((borelRealSpectralCalculus chiralDilationPVM).unitary (s / (2 * Real.pi)) x)) =
      chiralMobiusFockEquiv (dilationSL2R s) (b ((chiralMobiusFockEquiv (dilationSL2R s)).symm x))
    rw [chiralDilationCalculus_unitary, chiralDilationCalculus_unitary, h1, h2]
    have hinv : chiralMobiusFockEquiv (dilationSL2R (-s)) x =
        (chiralMobiusFockEquiv (dilationSL2R s)).symm x := by
      have hsym := (chiralMobiusFockEquiv (dilationSL2R s)).apply_symm_apply x
      have hmul : chiralMobiusFockEquiv (dilationSL2R s)
          (chiralMobiusFockEquiv (dilationSL2R (-s)) x) = x := by
        rw [← chiralMobiusFockEquiv_mul, ← dilationSL2R_add, add_neg_cancel, dilationSL2R_zero,
          chiralMobiusFockEquiv_one]
      exact (chiralMobiusFockEquiv (dilationSL2R s)).injective (hmul.trans hsym.symm)
    exact congrArg (chiralMobiusFockEquiv (dilationSL2R s)) (congrArg b hinv)
  have hxi : halfLineStandardModularData.xi = chiralVacuum := rfl
  refine ⟨F, hcont, hdiff, hbdd, fun s => ?_, fun s => ?_⟩
  · rw [hbot s, hconj s, hxi]
  · rw [htop s, hconj s, hxi]

private def xMulTestFn (f : ChiralTestFn) : ChiralTestFn :=
  SchwartzMap.smulLeftCLM ℝ (id : ℝ → ℝ) f

private theorem xMulTestFn_apply (f : ChiralTestFn) (x : ℝ) :
    xMulTestFn f x = x * f x := by
  unfold xMulTestFn
  rw [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id]
  rfl

private def xMulDerivTestFn (f : ChiralTestFn) : ChiralTestFn :=
  xMulTestFn (derivSchwartz1D f)

private theorem xMulDerivTestFn_apply (f : ChiralTestFn) (x : ℝ) :
    xMulDerivTestFn f x = x * deriv (f : ℝ → ℝ) x := by
  unfold xMulDerivTestFn
  rw [xMulTestFn_apply]
  rfl

private theorem chiralMomentumFn_integral_eq (u : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn u ξ =
      ∫ x : ℝ, Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (u x : ℂ) := by
  unfold chiralMomentumFn
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply]
  congr 2; push_cast; ring

private theorem hasDerivAt_chiralMomentumFn (f : ChiralTestFn) (ξ₀ : ℝ) :
    HasDerivAt (chiralMomentumFn f)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I * chiralMomentumFn (xMulTestFn f) ξ₀) ξ₀ := by
  let g : ChiralTestFn := xMulTestFn f
  have hfun : chiralMomentumFn f = fun ξ =>
      ∫ x : ℝ, Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (f x : ℂ) :=
    funext (chiralMomentumFn_integral_eq f)
  rw [hfun, chiralMomentumFn_integral_eq g ξ₀, ← integral_const_mul]
  have hbound_int : Integrable (fun x : ℝ => 2 * Real.pi * ‖g x‖) volume :=
    g.integrable.norm.const_mul (2 * Real.pi)
  have hf_int : Integrable (fun x : ℝ =>
      Complex.exp (((2 * Real.pi * x * ξ₀ : ℝ) : ℂ) * Complex.I) * (f x : ℂ)) volume := by
    refine f.integrable.norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).mul (Complex.continuous_ofReal.comp f.continuous)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ξ₀ zero_lt_one)
    (F := fun ξ x => Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (f x : ℂ))
    (F' := fun ξ x => ((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      (Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (g x : ℂ)))
    (bound := fun x => 2 * Real.pi * ‖g x‖)
    (μ := volume)
    (Eventually.of_forall fun ξ =>
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).mul (Complex.continuous_ofReal.comp f.continuous)).aestronglyMeasurable)
    hf_int
    ((continuous_const.mul
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).mul (Complex.continuous_ofReal.comp g.continuous))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ξ _ => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)])
    hbound_int
    (Filter.Eventually.of_forall fun x ξ _ => by
      have hl : HasDerivAt (fun w : ℝ => ((2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) ξ := by
        have h1 : HasDerivAt (fun w : ℝ => 2 * Real.pi * x * w) (2 * Real.pi * x) ξ := by
          simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul (2 * Real.pi * x)
        exact h1.ofReal_comp.mul_const Complex.I
      refine (hl.cexp.mul_const (f x : ℂ)).congr_deriv ?_
      have hgx : g x = x * f x := xMulTestFn_apply f x
      rw [hgx]; push_cast; ring)
  exact hd.2

private theorem chiralMomentumFn_xMulDeriv (f : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn (xMulDerivTestFn f) ξ =
      -(chiralMomentumFn f ξ +
        (ξ : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * chiralMomentumFn (xMulTestFn f) ξ)) := by
  let g : ChiralTestFn := xMulTestFn f
  let h : ChiralTestFn := xMulDerivTestFn f
  let α : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  let F : ℝ → ℂ := fun x => Complex.exp (α * (x : ℂ)) * (g x : ℂ)
  let F' : ℝ → ℂ := fun x =>
    α * (Complex.exp (α * (x : ℂ)) * (g x : ℂ)) +
    Complex.exp (α * (x : ℂ)) * (f x : ℂ) +
    Complex.exp (α * (x : ℂ)) * (h x : ℂ)
  have hderiv (x : ℝ) : HasDerivAt F (F' x) x := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (x : ℂ)) * α) x := by
      have hl : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
        simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' x).ofReal_comp.const_mul α
      exact hl.cexp
    have h2 : HasDerivAt (fun t : ℝ => (g t : ℂ)) ((f x : ℂ) + (h x : ℂ)) x := by
      have hd_r : HasDerivAt (fun t : ℝ => t * f t) (1 * f x + x * deriv (f : ℝ → ℝ) x) x :=
        (hasDerivAt_id' x).mul (f.differentiableAt (x := x)).hasDerivAt
      have hd_r' : HasDerivAt (fun t : ℝ => g t) (f x + h x) x := by
        have heq : (fun t : ℝ => g t) = fun t => t * f t := funext (xMulTestFn_apply f)
        rw [heq]
        refine hd_r.congr_deriv ?_
        rw [one_mul]
        exact congrArg (f x + ·) (xMulDerivTestFn_apply f x).symm
      simpa only [Complex.ofReal_add] using hd_r'.ofReal_comp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']; ring
  have hint_exp (u : ChiralTestFn) :
      Integrable (fun x : ℝ => Complex.exp (α * (x : ℂ)) * (u x : ℂ)) volume := by
    refine u.integrable.norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp u.continuous)).aestronglyMeasurable
    · have hexp : α * (x : ℂ) = ((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]; push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hzero_lim (L : Filter ℝ) (hL : Tendsto (fun x : ℝ => |x|) L atTop) :
      Tendsto F L (𝓝 0) := by
    obtain ⟨C, hC⟩ := g.decay' 1 0
    let M : ℝ := max C 0
    have hbound : ∀ᶠ x in L, ‖F x‖ ≤ M / |x| := by
      filter_upwards [(tendsto_atTop.mp hL) 1] with x hx
      have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
      have hgx : |x| * ‖g x‖ ≤ M := by
        have h1 := hC x
        rw [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_zero] at h1
        exact h1.trans (le_max_left _ _)
      have hexp : α * (x : ℂ) = ((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]; push_cast; ring
      dsimp only [F]
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        le_div_iff₀ hxpos, mul_comm]
      exact hgx
    exact squeeze_zero_norm' hbound (tendsto_const_nhds.div_atTop hL)
  have h0 := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (((hint_exp g).const_mul α).add (hint_exp f) |>.add (hint_exp h))
    (hzero_lim atBot tendsto_abs_atBot_atTop) (hzero_lim atTop tendsto_abs_atTop_atTop)
  rw [sub_self] at h0
  have hsplit1 : ∫ x : ℝ, F' x =
      (∫ x : ℝ, (α * (Complex.exp (α * (x : ℂ)) * (g x : ℂ)) +
        Complex.exp (α * (x : ℂ)) * (f x : ℂ))) +
      (∫ x : ℝ, Complex.exp (α * (x : ℂ)) * (h x : ℂ)) :=
    integral_add (((hint_exp g).const_mul α).add (hint_exp f)) (hint_exp h)
  have hsplit2 : ∫ x : ℝ, (α * (Complex.exp (α * (x : ℂ)) * (g x : ℂ)) +
        Complex.exp (α * (x : ℂ)) * (f x : ℂ)) =
      (∫ x : ℝ, α * (Complex.exp (α * (x : ℂ)) * (g x : ℂ))) +
      (∫ x : ℝ, Complex.exp (α * (x : ℂ)) * (f x : ℂ)) :=
    integral_add ((hint_exp g).const_mul α) (hint_exp f)
  rw [hsplit1, hsplit2, integral_const_mul] at h0
  have heq_m (u : ChiralTestFn) :
      ∫ x : ℝ, Complex.exp (α * (x : ℂ)) * (u x : ℂ) = chiralMomentumFn u ξ := by
    rw [chiralMomentumFn_integral_eq u ξ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [α]; congr 2; push_cast; ring
  rw [heq_m g, heq_m f, heq_m h] at h0
  have hα : α * chiralMomentumFn g ξ =
      (ξ : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * chiralMomentumFn g ξ) := by
    dsimp only [α]; push_cast; ring
  rw [hα] at h0
  linear_combination h0

private theorem hasDerivAt_chiralDilationOneParticle (f : ChiralTestFn) :
    HasDerivAt (fun s : ℝ => chiralDilationOneParticle s (chiralOneParticleMap f))
      (-(chiralOneParticleMap (xMulDerivTestFn f))) 0 := by
  let φ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D f)
  let ψ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D (xMulTestFn f))
  let F : ℝ → ℝ → ℂ := fun s ξ => ((Real.exp s : ℝ) : ℂ) * φ (Real.exp s * ξ)
  let F' : ℝ → ℝ → ℂ := fun s ξ => ((Real.exp s : ℝ) : ℂ) *
    (φ (Real.exp s * ξ) +
      ((Real.exp s * ξ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ (Real.exp s * ξ)))
  have hF_deriv (ξ s : ℝ) : HasDerivAt (fun t : ℝ => F t ξ) (F' s ξ) s := by
    have he : HasDerivAt (fun t : ℝ => ((Real.exp t : ℝ) : ℂ)) ((Real.exp s : ℝ) : ℂ) s :=
      (Real.hasDerivAt_exp s).ofReal_comp
    have harg : HasDerivAt (fun t : ℝ => Real.exp t * ξ) (Real.exp s * ξ) s :=
      (Real.hasDerivAt_exp s).mul_const ξ
    have hφd : HasDerivAt (fun η : ℝ => φ η)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ (Real.exp s * ξ)) (Real.exp s * ξ) :=
      hasDerivAt_chiralMomentumFn f (Real.exp s * ξ)
    have hcomp : HasDerivAt (fun t : ℝ => φ (Real.exp t * ξ))
        (((Real.exp s * ξ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ (Real.exp s * ξ))) s := by
      have h := hφd.scomp s harg
      change HasDerivAt (fun t : ℝ => φ (Real.exp t * ξ))
        ((Real.exp s * ξ) • (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ (Real.exp s * ξ))) s at h
      rwa [Complex.real_smul] at h
    refine (he.mul hcomp).congr_deriv ?_
    dsimp only [F']; ring
  have hF'_0 (ξ : ℝ) : F' 0 ξ = -chiralMomentumFn (xMulDerivTestFn f) ξ := by
    dsimp only [F']
    rw [Real.exp_zero, Complex.ofReal_one, one_mul, one_mul, chiralMomentumFn_xMulDeriv f ξ,
      neg_neg]
    rfl
  obtain ⟨C0, hC0⟩ := φ.decay' 0 0
  obtain ⟨C2, hC2⟩ := φ.decay' 2 0
  obtain ⟨D1, hD1⟩ := ψ.decay' 1 0
  obtain ⟨D3, hD3⟩ := ψ.decay' 3 0
  let M : ℝ := 4 * Real.pi ^ 2 * Real.exp 1 *
    ((max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0)) * Real.exp 2
  have hMnn : 0 ≤ M := by positivity
  have hF'_bound (s : ℝ) (hs : |s| ≤ 1) (ξ : ℝ) (hξ : 0 < ξ) :
      ‖F' s ξ‖ ≤ M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
    let η : ℝ := Real.exp s * ξ
    have hηpos : 0 < η := mul_pos (Real.exp_pos s) hξ
    have hφ0 : ‖φ η‖ ≤ max C0 0 := by
      have h := hC0 η; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hφ2 : η ^ 2 * ‖φ η‖ ≤ max C2 0 := by
      have h := hC2 η; rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hψ1 : η * ‖ψ η‖ ≤ max D1 0 := by
      have h := hD1 η; rw [pow_one, Real.norm_eq_abs, abs_of_pos hηpos, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hψ3 : η ^ 3 * ‖ψ η‖ ≤ max D3 0 := by
      have h := hD3 η; rw [Real.norm_eq_abs, abs_of_pos hηpos, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hinner_bd : (1 + η ^ 2) *
        ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖ ≤
        (max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0) := by
      have htri : ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖ ≤
          ‖φ η‖ + 2 * Real.pi * (η * ‖ψ η‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_of_nonneg hηpos.le, Real.norm_of_nonneg (by positivity)]
        linarith
      calc (1 + η ^ 2) * ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖
          ≤ (1 + η ^ 2) * (‖φ η‖ + 2 * Real.pi * (η * ‖ψ η‖)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (‖φ η‖ + η ^ 2 * ‖φ η‖) + 2 * Real.pi * (η * ‖ψ η‖ + η ^ 3 * ‖ψ η‖) := by ring
        _ ≤ (max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0) := by gcongr
    have hexp_le : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hs).2
    have hexp_ge : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.mpr (abs_le.mp hs).1
    have hden_cmp : 1 + (2 * Real.pi * ξ) ^ 2 ≤ (4 * Real.pi ^ 2 * Real.exp 2) * (1 + η ^ 2) := by
      have hpi1 : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hsq_exp : 1 ≤ Real.exp 2 * Real.exp s ^ 2 := by
        have h1 : Real.exp (-1) ^ 2 ≤ Real.exp s ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_ge 2
        have h2 : Real.exp 2 * Real.exp (-1) ^ 2 = 1 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (2 : ℝ)]
      have hηsq : η ^ 2 = Real.exp s ^ 2 * ξ ^ 2 := by dsimp [η]; ring
      rw [hηsq]
      nlinarith [sq_nonneg ξ, Real.pi_pos]
    have hden_pos : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
    have hden_eta : 0 < 1 + η ^ 2 := by positivity
    have h1 : ‖F' s ξ‖ ≤ Real.exp 1 *
        ((max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0)) * (1 + η ^ 2)⁻¹ := by
      dsimp only [F']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
        ← div_eq_mul_inv, le_div_iff₀ hden_eta]
      calc Real.exp s * ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖ * (1 + η ^ 2)
          = Real.exp s * ((1 + η ^ 2) *
              ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖) := by ring
        _ ≤ Real.exp 1 * ((max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0)) :=
            mul_le_mul hexp_le hinner_bd (by positivity) (Real.exp_pos _).le
    have h2 : (1 + η ^ 2)⁻¹ ≤ (4 * Real.pi ^ 2 * Real.exp 2) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
      rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hden_eta hden_pos, one_mul]
      linarith [hden_cmp]
    calc ‖F' s ξ‖
        ≤ Real.exp 1 * ((max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0)) *
            ((4 * Real.pi ^ 2 * Real.exp 2) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by dsimp [M]; ring
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun s : ℝ =>
      ∫ ξ in Ioi (0 : ℝ), 2 * Real.pi * ξ *
        ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (fun ξ : ℝ => (2 * M) ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2))
      (F := fun (s : ℝ) (ξ : ℝ) => 2 * Real.pi * ξ * ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (l := 𝓝[≠] (0 : ℝ))
      (Eventually.of_forall fun (s : ℝ) => by
        have hF_c (t : ℝ) : Continuous (F t) :=
          continuous_const.mul (φ.continuous.comp (continuous_const.mul continuous_id))
        have hF'_c : Continuous (F' 0) := by
          have heq : F' 0 = fun ξ => -chiralMomentumFn (xMulDerivTestFn f) ξ := funext hF'_0
          rw [heq]
          exact (fourierInv (toComplexSchwartz1D (xMulDerivTestFn f))).continuous.neg
        exact ((continuous_const.mul continuous_id).mul
          (((continuous_const.mul ((hF_c s).sub (hF_c 0))).sub hF'_c).norm.pow 2)).aestronglyMeasurable)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
          self_mem_nhdsWithin] with s hsball hsne
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun ξ hξ => ?_
        have hξpos : 0 < ξ := hξ
        have hmv := (convex_ball (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t => F t ξ) (f' := fun t => F' t ξ)
          (C := M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹)
          (fun t _ => (hF_deriv ξ t).hasDerivWithinAt)
          (fun t ht => hF'_bound t (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le) ξ hξpos)
          (Metric.mem_ball_self zero_lt_one) hsball
        have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hsne
        have hne : |s| ≠ 0 := abs_ne_zero.mpr hs0
        have hq : ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ)‖ ≤ M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          have hmv' : ‖F s ξ - F 0 ξ‖ ≤ M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ * |s| := by
            simpa only [sub_zero, Real.norm_eq_abs] using hmv
          calc |s|⁻¹ * ‖F s ξ - F 0 ξ‖
              ≤ |s|⁻¹ * (M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ * |s|) :=
                mul_le_mul_of_nonneg_left hmv' (inv_nonneg.mpr (abs_nonneg _))
            _ = M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by field_simp [hne]
        have hb0 := hF'_bound 0 (by simp) ξ hξpos
        have htri : ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ≤
            (2 * M) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          calc _ ≤ ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ)‖ + ‖F' 0 ξ‖ := norm_sub_le _ _
            _ ≤ M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ + M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ :=
                add_le_add hq hb0
            _ = (2 * M) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by ring
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq' : ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2 ≤
            (2 * M) ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2
        calc 2 * Real.pi * ξ * ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2
            ≤ 2 * Real.pi * ξ * ((2 * M) ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by gcongr
          _ = (2 * M) ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by ring)
      (integrableOn_chiralWeight_inv_sq_poly.const_mul ((2 * M) ^ 2))
      (ae_of_all _ fun ξ => by
        have hd := hasDerivAt_iff_tendsto_slope.mp (hF_deriv ξ 0)
        have h1 : Tendsto (fun s : ℝ => 2 * Real.pi * ξ * ‖slope (fun t => F t ξ) 0 s - F' 0 ξ‖ ^ 2)
            (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
            ((tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2).const_mul (2 * Real.pi * ξ)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp only [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv])
    simpa only [integral_zero] using hdom
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  have hnorm_sq : ‖slope (fun t => chiralDilationOneParticle t (chiralOneParticleMap f)) 0 s -
      (-(chiralOneParticleMap (xMulDerivTestFn f)))‖ ^ 2 =
      ∫ ξ in Ioi (0 : ℝ), 2 * Real.pi * ξ * ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2 := by
    let v : ChiralOneParticleSpace :=
      slope (fun t => chiralDilationOneParticle t (chiralOneParticleMap f)) 0 s -
        (-(chiralOneParticleMap (xMulDerivTestFn f)))
    have hself : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [← hself, chiralOneParticle_inner_eq]
    have hcoe_v : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
        (v : ℝ → ℂ) ξ = (s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ := by
      have h1 := ae_Ioi_of_ae_chiralMomentum (chiralDilationOneParticle_oneParticleMap_coeFn s f)
      have h0 := ae_Ioi_of_ae_chiralMomentum (chiralDilationOneParticle_oneParticleMap_coeFn 0 f)
      have hd := ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn (xMulDerivTestFn f))
      have hsub1 := ae_Ioi_of_ae_chiralMomentum
        (Lp.coeFn_sub (chiralDilationOneParticle s (chiralOneParticleMap f))
          (chiralDilationOneParticle 0 (chiralOneParticleMap f)))
      have hsm := ae_Ioi_of_ae_chiralMomentum
        (Lp.coeFn_smul (s⁻¹ : ℝ)
          (chiralDilationOneParticle s (chiralOneParticleMap f) -
            chiralDilationOneParticle 0 (chiralOneParticleMap f)))
      have hneg := ae_Ioi_of_ae_chiralMomentum
        (Lp.coeFn_neg (chiralOneParticleMap (xMulDerivTestFn f)))
      have hsub2 := ae_Ioi_of_ae_chiralMomentum
        (Lp.coeFn_sub
          ((s⁻¹ : ℝ) • (chiralDilationOneParticle s (chiralOneParticleMap f) -
            chiralDilationOneParticle 0 (chiralOneParticleMap f)))
          (-(chiralOneParticleMap (xMulDerivTestFn f))))
      filter_upwards [h1, h0, hd, hsub1, hsm, hneg, hsub2] with
        ξ h1ξ h0ξ hdξ hs1 hsmξ hnξ hs2
      have hv_eq : v = (s⁻¹ : ℝ) • (chiralDilationOneParticle s (chiralOneParticleMap f) -
          chiralDilationOneParticle 0 (chiralOneParticleMap f)) -
          (-(chiralOneParticleMap (xMulDerivTestFn f))) := by
        dsimp only [v]; rw [slope_def_module, sub_zero]
      rw [hv_eq, hs2, Pi.sub_apply, hsmξ, Pi.smul_apply, hs1, Pi.sub_apply, hnξ, Pi.neg_apply,
        h1ξ, h0ξ, hdξ, Complex.real_smul, Complex.ofReal_inv, hF'_0 ξ]
      rfl
    have hcongr : ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ : ℝ) : ℂ) *
        (starRingEnd ℂ ((v : ℝ → ℂ) ξ) * (v : ℝ → ℂ) ξ) =
        ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ *
          ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe_v] with ξ hξ
      rw [hξ, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  dsimp only [Function.comp_def]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem im_inner_neg_xMulDeriv (f : ChiralTestFn) :
    (inner ℂ (chiralOneParticleMap f) (-(chiralOneParticleMap (xMulDerivTestFn f)))).im =
      ∫ x : ℝ, x * chiralEnergyDensity f x := by
  rw [inner_neg_right, Complex.neg_im, chiralOneParticleMap_im_inner f (xMulDerivTestFn f),
    integral_mul_deriv_eq_neg_integral_deriv_mul f (xMulDerivTestFn f)]
  have hneg_int : ∫ x : ℝ, -deriv (f : ℝ → ℝ) x * xMulDerivTestFn f x =
      -(∫ x : ℝ, deriv (f : ℝ → ℝ) x * xMulDerivTestFn f x) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  have heq : ∫ x : ℝ, deriv (f : ℝ → ℝ) x * xMulDerivTestFn f x =
      2 * ∫ x : ℝ, x * chiralEnergyDensity f x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [xMulDerivTestFn_apply, chiralEnergyDensity]
    change deriv (f : ℝ → ℝ) x * (x * deriv (f : ℝ → ℝ) x) =
      2 * (x * (1 / 2 * deriv (f : ℝ → ℝ) x ^ 2))
    ring
  rw [hneg_int, heq]; ring

private theorem chiralWeylState_eq_expVec (f : ChiralTestFn) :
    chiralWeylState f =
      Complex.exp ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ)) •
        expVec (Complex.I • chiralOneParticleMap f) := by
  unfold chiralWeylState chiralWeylUnitary chiralVacuum
  rw [← expVec_zero, segalUnitaryGroup_expVec]
  simp only [one_pow, one_div, Complex.ofReal_one, mul_one, inner_zero_right, mul_zero, add_zero,
    zero_add]
  congr 2
  push_cast; ring

private theorem chiralWeylState_dilation_characteristic (f : ChiralTestFn) (t : ℝ) :
    inner ℂ (chiralWeylState f)
        (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralWeylState f)) =
      Complex.exp
        (inner ℂ (chiralOneParticleMap f)
          (chiralDilationOneParticle (-2 * Real.pi * t) (chiralOneParticleMap f)) -
          ((‖chiralOneParticleMap f‖ ^ 2 : ℝ) : ℂ)) := by
  rw [stoneGroupB_chiralDilationPVM, chiralWeylState_eq_expVec f]
  change inner ℂ (Complex.exp ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ)) •
      expVec (Complex.I • chiralOneParticleMap f))
    (secondQuantization ChiralOneParticleSpace
      (chiralDilationOneParticle (-2 * Real.pi * t)).toLinearIsometry
      (Complex.exp ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ)) •
        expVec (Complex.I • chiralOneParticleMap f))) = _
  rw [map_smul, secondQuantization_expVec, map_smul, inner_smul_left, inner_smul_right,
    inner_expVec, inner_smul_left, inner_smul_right, Complex.conj_I, neg_mul,
    ← mul_assoc Complex.I Complex.I, Complex.I_mul_I, neg_one_mul, neg_neg,
    ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  change ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ) : ℂ) +
      ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ) : ℂ) +
      inner ℂ (chiralOneParticleMap f)
        (chiralDilationOneParticle (-2 * Real.pi * t) (chiralOneParticleMap f)) = _
  push_cast; ring

private theorem chiralWeylState_dilation_moments (f : ChiralTestFn) :
    let μ := BorelPVM.scalarPVMMeasureB chiralDilationPVM (chiralWeylState f)
    let E := 2 * Real.pi * ∫ x : ℝ, x * chiralEnergyDensity f x
    Integrable (fun s : ℝ => s) μ ∧
    Integrable (fun s : ℝ => s ^ 2) μ ∧
    -(∫ s : ℝ, s ∂μ) = E ∧
    (∫ s : ℝ, s ^ 2 ∂μ) ≤
      E ^ 2 + 4 * Real.pi ^ 2 * ‖chiralOneParticleMap (xMulDerivTestFn f)‖ ^ 2 := by
  intro μ E
  let u : ChiralOneParticleSpace := chiralOneParticleMap f
  let v : ChiralOneParticleSpace := chiralOneParticleMap (xMulDerivTestFn f)
  let vNeg : ChiralOneParticleSpace := -v
  let U1 : ℝ → ChiralOneParticleSpace ≃ₗᵢ[ℂ] ChiralOneParticleSpace := chiralDilationOneParticle
  have hU1_mul (σ s : ℝ) (x : ChiralOneParticleSpace) : U1 (σ + s) x = U1 σ (U1 s x) := by
    change chiralMobiusOneParticle (dilationSL2R (σ + s)) x =
      chiralMobiusOneParticle (dilationSL2R σ) (chiralMobiusOneParticle (dilationSL2R s) x)
    rw [dilationSL2R_add, chiralMobiusOneParticle_mul]
  have hU1_zero (x : ChiralOneParticleSpace) : U1 0 x = x := by
    change chiralMobiusOneParticle (dilationSL2R 0) x = x
    rw [dilationSL2R_zero, chiralMobiusOneParticle_one]
  have hU1_deriv (σ : ℝ) : HasDerivAt (fun s : ℝ => U1 s u) (U1 σ vNeg) σ := by
    have h0 : HasDerivAt (fun s : ℝ => U1 s u) vNeg 0 := hasDerivAt_chiralDilationOneParticle f
    have hcomp : HasDerivAt (fun s : ℝ => U1 σ (U1 (s - σ) u)) (U1 σ vNeg) σ := by
      have hlin : HasDerivAt (fun s : ℝ => s - σ) 1 σ := (hasDerivAt_id σ).sub_const σ
      have h0' : HasDerivAt (fun s : ℝ => U1 s u) vNeg (σ - σ) := by
        simpa only [sub_self] using h0
      have h1 : HasDerivAt (fun s : ℝ => U1 (s - σ) u) vNeg σ := by
        have hs := HasDerivAt.scomp (h := fun s : ℝ => s - σ) σ h0' hlin
        change HasDerivAt (fun s : ℝ => U1 (s - σ) u) ((1 : ℝ) • vNeg) σ at hs
        rwa [one_smul] at hs
      exact ((U1 σ).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        σ h1
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only; rw [← hU1_mul, add_sub_cancel]
  let α : ℝ → ℂ := fun σ => inner ℂ u (U1 σ u)
  let α' : ℝ → ℂ := fun σ => inner ℂ u (U1 σ vNeg)
  have hα_deriv (σ : ℝ) : HasDerivAt α (α' σ) σ :=
    ((innerSL ℂ u).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ (hU1_deriv σ)
  have hα'_eq (σ : ℝ) : α' σ = inner ℂ (U1 (-σ) u) vNeg := by
    dsimp only [α']
    rw [← (U1 (-σ)).inner_map_map u (U1 σ vNeg), ← hU1_mul, neg_add_cancel, hU1_zero]
  have hα'_deriv0 : HasDerivAt α' (inner ℂ (-vNeg) vNeg) 0 := by
    have hfun : α' = fun σ => (starRingEnd ℂ) (inner ℂ vNeg (U1 (-σ) u)) := by
      funext σ; rw [hα'_eq σ, inner_conj_symm]
    rw [hfun]
    have hneg : HasDerivAt (fun s : ℝ => U1 (-s) u) (-vNeg) 0 := by
      have h0' : HasDerivAt (fun s : ℝ => U1 s u) (U1 0 vNeg) (-0) := by
        simpa only [neg_zero] using hU1_deriv 0
      have h1 := h0'.scomp 0 (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun s : ℝ => U1 (-s) u) ((-1 : ℝ) • U1 0 vNeg) 0 at h1
      rwa [hU1_zero, neg_one_smul] at h1
    have hinner := ((innerSL ℂ vNeg).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hneg
    have hconj := (Complex.conjCLE.hasFDerivAt).comp_hasDerivAt 0 hinner
    refine hconj.congr_deriv ?_
    change (starRingEnd ℂ) (inner ℂ vNeg (-vNeg)) = inner ℂ (-vNeg) vNeg
    exact inner_conj_symm (-vNeg) vNeg
  have hre_uv0 : (inner ℂ u vNeg).re = 0 := by
    have heven : ∀ σ : ℝ, (α (-σ)).re = (α σ).re := fun σ => by
      dsimp only [α]
      have h1 : inner ℂ u (U1 (-σ) u) = inner ℂ (U1 σ u) u := by
        rw [← (U1 σ).inner_map_map, ← hU1_mul, add_neg_cancel, hU1_zero]
      rw [h1, ← inner_conj_symm, Complex.conj_re]
    have hslope_pos : Tendsto (fun σ : ℝ => ((α σ).re - (α 0).re) / σ) (𝓝[≠] (0 : ℝ))
        (𝓝 ((inner ℂ u vNeg).re)) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp (hα_deriv 0))
      have h0eq : (α' 0).re = (inner ℂ u vNeg).re := by dsimp only [α']; rw [hU1_zero]
      rw [h0eq] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ _
      simp only [Function.comp_def, slope_def_module, sub_zero, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.sub_re, div_eq_inv_mul]
    have hslope_neg : Tendsto (fun σ : ℝ => ((α σ).re - (α 0).re) / σ) (𝓝[≠] (0 : ℝ))
        (𝓝 (-((inner ℂ u vNeg).re))) := by
      have hneg_map : Tendsto (fun σ : ℝ => -σ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(by simpa only [neg_zero] using
          (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact neg_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hσ)
      have h2 := (hslope_pos.comp hneg_map).neg
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ _
      simp only [Function.comp_def, heven σ, div_neg, neg_neg]
    linarith [tendsto_nhds_unique hslope_pos hslope_neg]
  let φ : ℝ → ℂ := fun t => Complex.exp (α (-2 * Real.pi * t) - ((‖u‖ ^ 2 : ℝ) : ℂ))
  let φ' : ℝ → ℂ := fun t => φ t * (((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * t))
  have hφ_eq (t : ℝ) :
      inner ℂ (chiralWeylState f)
          (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralWeylState f)) = φ t :=
    chiralWeylState_dilation_characteristic f t
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 * Real.pi)
    have hαt : HasDerivAt (fun s : ℝ => α (-2 * Real.pi * s))
        (((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * t)) t := by
      have h := (hα_deriv (-2 * Real.pi * t)).scomp t hlin
      change HasDerivAt (fun s : ℝ => α (-2 * Real.pi * s))
        ((-2 * Real.pi) • α' (-2 * Real.pi * t)) t at h
      rwa [Complex.real_smul] at h
    exact (hαt.sub_const ((‖u‖ ^ 2 : ℝ) : ℂ)).cexp
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ, α]
    rw [mul_zero, hU1_zero, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    change Complex.exp (((‖u‖ : ℂ) ^ 2) - ((‖u‖ : ℂ) ^ 2)) = 1
    rw [sub_self, Complex.exp_zero]
  have hφ'0 : φ' 0 = (-(E : ℂ)) * Complex.I := by
    dsimp only [φ', α']
    rw [hφ0, one_mul, mul_zero, hU1_zero]
    have huv : inner ℂ u vNeg = ((inner ℂ u vNeg).im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre_uv0]
      · simp
    rw [huv]
    have hE_eq : E = 2 * Real.pi * (inner ℂ u vNeg).im := by
      dsimp only [E, vNeg, v, u]
      rw [im_inner_neg_xMulDeriv f]
    rw [hE_eq]
    push_cast; ring
  have hφ'0_re : (φ' 0).re = 0 := by rw [hφ'0]; simp
  let L : ℝ := E ^ 2 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2
  have hφ''0 : HasDerivAt φ' ((-(L : ℝ) : ℂ)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * Real.pi)
    have hα't : HasDerivAt (fun s : ℝ => α' (-2 * Real.pi * s))
        (((-2 * Real.pi : ℝ) : ℂ) * inner ℂ (-vNeg) vNeg) 0 := by
      have h0' : HasDerivAt α' (inner ℂ (-vNeg) vNeg) (-2 * Real.pi * 0) := by
        simpa only [mul_zero] using hα'_deriv0
      have h := h0'.scomp 0 hlin
      change HasDerivAt (fun s : ℝ => α' (-2 * Real.pi * s))
        ((-2 * Real.pi) • inner ℂ (-vNeg) vNeg) 0 at h
      rwa [Complex.real_smul] at h
    have hprod := (hφ_deriv 0).mul (hα't.const_mul ((-2 * Real.pi : ℝ) : ℂ))
    refine hprod.congr_deriv ?_
    have ha0 : ((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * 0) = φ' 0 := by
      dsimp only [φ']; rw [hφ0, one_mul]
    have hvv : inner ℂ (-vNeg) vNeg = -((‖v‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [vNeg]
      rw [neg_neg, inner_neg_right, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [ha0, hφ'0, hφ0, hvv]
    dsimp only [L]
    push_cast
    linear_combination (E : ℂ) ^ 2 * Complex.I_sq
  let F : ℝ → ℝ := fun t => 2 - 2 * (φ t).re
  let G : ℝ → ℝ := fun t => -2 * (φ' t).re
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hG0 : G 0 = 0 := by simp [G, hφ'0_re]
  have hFG (t : ℝ) : HasDerivAt F (G t) t := by
    have hre : HasDerivAt (fun s : ℝ => (φ s).re) ((φ' t).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
    refine ((hasDerivAt_const t (2 : ℝ)).sub (hre.const_mul 2)).congr_deriv ?_
    dsimp only [G]; ring
  have hG_diff : HasDerivAt G (2 * L) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hφ''0
    refine (hre.const_mul (-2 : ℝ)).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re]; ring
  have hF_lim : Tendsto (fun t : ℝ => F t / t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
    have hslope : Tendsto (fun c : ℝ => (G c / c) / 2) (𝓝[≠] 0) (𝓝 L) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp hG_diff
      have hs' : Tendsto (fun c : ℝ => G c / c) (𝓝[≠] 0) (𝓝 (2 * L)) := by
        refine hs.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with c _
        simp [slope_def_field, hG0]
      have hd := hs'.div_const 2
      have hdiv : 2 * L / 2 = L := by ring
      rwa [hdiv] at hd
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := hslope ε hε
    refine ⟨δ, hδ, fun {t} htne htdist => ?_⟩
    have htab : |t| < δ := by simpa [Real.dist_eq] using htdist
    rcases lt_or_gt_of_ne htne with hneg | hpos
    · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s) hneg
        (fun s _ => (hFG s).continuousAt.continuousWithinAt) (fun s _ => hFG s)
        (fun s _ => (continuous_pow 2).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_pow 2 s).congr_deriv (by norm_num))
      have hc_ne : c ≠ 0 := hc.2.ne
      have hcdist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]
        have hab : -t < δ := by rwa [abs_of_neg hneg] at htab
        linarith [hc.1]
      have heq : F t / t ^ 2 = (G c / c) / 2 := by
        rw [hF0, zero_pow (by decide : 2 ≠ 0), zero_sub, zero_sub] at hrat
        rw [div_div, div_eq_div_iff (pow_ne_zero 2 htne) (mul_ne_zero hc_ne two_ne_zero)]
        linarith
      rw [heq]; exact hδ_spec hc_ne hcdist
    · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s) hpos
        (fun s _ => (hFG s).continuousAt.continuousWithinAt) (fun s _ => hFG s)
        (fun s _ => (continuous_pow 2).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_pow 2 s).congr_deriv (by norm_num))
      have hc_ne : c ≠ 0 := hc.1.ne'
      have hcdist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        have hab : t < δ := by rwa [abs_of_pos hpos] at htab
        linarith [hc.2]
      have heq : F t / t ^ 2 = (G c / c) / 2 := by
        rw [hF0, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero] at hrat
        rw [div_div, div_eq_div_iff (pow_ne_zero 2 htne) (mul_ne_zero hc_ne two_ne_zero)]
        linarith
      rw [heq]; exact hδ_spec hc_ne hcdist
  have h2_mem : Tendsto (fun t : ℝ =>
      (2 - 2 * (inner ℂ (chiralWeylState f)
        (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralWeylState f))).re) / t ^ 2)
      (𝓝[≠] 0) (𝓝 L) := hF_lim.congr fun t => by rw [hφ_eq t]
  have hd_mem : HasDerivAt (fun t : ℝ =>
      inner ℂ (chiralWeylState f)
        (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralWeylState f)))
      (φ' 0) 0 := (hφ_deriv 0).congr_of_eventuallyEq (Eventually.of_forall hφ_eq)
  obtain ⟨_, hint1, _, hmom1⟩ := mem_generator_domain_and_moment_of_second_diff_tendsto
    chiralDilationPVM (chiralWeylState_norm f) h2_mem hd_mem
  have hmom1_eq : -(∫ s : ℝ, s ∂μ) = E := by
    rw [hmom1, hφ'0]
    simp
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [Measure.real, BorelPVM.scalarPVMMeasureB_univ, chiralWeylState_norm, mul_one,
      ENNReal.toReal_ofReal zero_le_one]
  have hφ_re (t : ℝ) : (φ t).re = ∫ s : ℝ, Real.cos (t * s) ∂μ := by
    rw [← hφ_eq t, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.offDiagOpB_inner,
      BorelPVM.offDiagIntegralB_self]
    have hint_e : Integrable (fun s : ℝ => PhysProof.expFun t s) μ := by
      refine (integrable_const (1 : ℝ)).mono' (by unfold PhysProof.expFun; fun_prop)
        (ae_of_all _ fun s => ?_)
      unfold PhysProof.expFun
      have h : Complex.I * (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    have hre_int := Complex.reCLM.integral_comp_comm hint_e
    change (∫ s : ℝ, PhysProof.expFun t s ∂μ).re = _
    rw [← Complex.reCLM_apply, ← hre_int]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change (PhysProof.expFun t s).re = Real.cos (t * s)
    unfold PhysProof.expFun
    have h : Complex.I * (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I_re]
  have hF_int (t : ℝ) : F t = ∫ s : ℝ, (2 - 2 * Real.cos (t * s)) ∂μ := by
    have hint_cos : Integrable (fun s : ℝ => Real.cos (t * s)) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun s => by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * s))
    rw [integral_sub (integrable_const (2 : ℝ)) (hint_cos.const_mul 2), integral_const,
      integral_const_mul, smul_eq_mul, hμ_univ, one_mul, ← hφ_re t]
  let tk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have htk_pos (k : ℕ) : 0 < tk k := by dsimp [tk]; positivity
  have htk_lim : Tendsto tk atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => (htk_pos k).ne'⟩
  have hpt_lim (s : ℝ) :
      Tendsto (fun k : ℕ => ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2))
        atTop (𝓝 (ENNReal.ofReal (s ^ 2))) := by
    have hsin_deriv : HasDerivAt (fun t : ℝ => Real.sin (t * s / 2)) (s / 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t * s / 2) (s / 2) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const s).div_const 2
      exact hlin.sin.congr_deriv (by simp)
    have hslope' : Tendsto (fun t : ℝ => Real.sin (t * s / 2) / t) (𝓝[≠] 0) (𝓝 (s / 2)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hsin_deriv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field]
    have hsq : Tendsto (fun t : ℝ => 4 * (Real.sin (t * s / 2) / t) ^ 2) (𝓝[≠] 0) (𝓝 (s ^ 2)) := by
      have h := (hslope'.pow 2).const_mul 4
      have heq : 4 * (s / 2) ^ 2 = s ^ 2 := by ring
      rwa [heq] at h
    have hreal : Tendsto (fun k : ℕ => (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2)
        atTop (𝓝 (s ^ 2)) := by
      refine (hsq.comp htk_lim).congr fun k => ?_
      have hcos : 2 - 2 * Real.cos (tk k * s) = 4 * Real.sin (tk k * s / 2) ^ 2 := by
        have h1 := Real.cos_two_mul' (tk k * s / 2)
        rw [show 2 * (tk k * s / 2) = tk k * s by ring] at h1
        linarith [Real.sin_sq_add_cos_sq (tk k * s / 2)]
      rw [Function.comp_apply, hcos]; ring
    exact (ENNReal.continuous_ofReal.tendsto (s ^ 2)).comp hreal
  have hlint_k (k : ℕ) :
      ∫⁻ s : ℝ, ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) ∂μ =
        ENNReal.ofReal (F (tk k) / tk k ^ 2) := by
    have hnn (s : ℝ) : 0 ≤ (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2 :=
      div_nonneg (by linarith [Real.cos_le_one (tk k * s)]) (sq_nonneg _)
    have hint_k : Integrable (fun s : ℝ => (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) μ := by
      refine (integrable_const (4 / tk k ^ 2)).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (hnn s)]
      exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (tk k * s)]) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ hnn),
      integral_div, hF_int (tk k)]
  have hfatou : ∫⁻ s : ℝ, ENNReal.ofReal (s ^ 2) ∂μ ≤ ENNReal.ofReal L := by
    have hliminf_eq : (fun s : ℝ => ENNReal.ofReal (s ^ 2)) =
        fun s => Filter.liminf
          (fun k : ℕ => ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2)) atTop := by
      funext s; exact (hpt_lim s).liminf_eq.symm
    rw [hliminf_eq]
    refine (MeasureTheory.lintegral_liminf_le fun k => by fun_prop).trans ?_
    have hlim_val : Tendsto (fun k : ℕ =>
        ∫⁻ s : ℝ, ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) ∂μ)
        atTop (𝓝 (ENNReal.ofReal L)) := by
      simp_rw [hlint_k]
      exact (ENNReal.continuous_ofReal.tendsto L).comp (hF_lim.comp htk_lim)
    exact hlim_val.liminf_eq.le
  have hint2 : Integrable (fun s : ℝ => s ^ 2) μ := by
    refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun s : ℝ => ‖s ^ 2‖ₑ) = fun s => ENNReal.ofReal (s ^ 2) := by
      funext s; rw [Real.eNorm_eq_ofReal (sq_nonneg s)]
    rw [heq]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hmom2 : (∫ s : ℝ, s ^ 2 ∂μ) ≤ L := by
    have hof : ENNReal.ofReal (∫ s : ℝ, s ^ 2 ∂μ) ≤ ENNReal.ofReal L := by
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun s => sq_nonneg s)]
      exact hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [L]; positivity)).mp hof
  exact ⟨hint1, hint2, hmom1_eq, hmom2⟩

private theorem chiralEnergyDensity_nonneg (f : ChiralTestFn) (x : ℝ) :
    0 ≤ chiralEnergyDensity f x := by
  unfold chiralEnergyDensity; positivity

private theorem integrable_mul_chiralEnergyDensity (f : ChiralTestFn) :
    Integrable (fun x : ℝ => x * chiralEnergyDensity f x) volume := by
  have hrew : (fun x : ℝ => x * chiralEnergyDensity f x) =
      fun x => (1 / 2 : ℝ) * (xMulDerivTestFn f x * derivSchwartz1D f x) := by
    funext x
    rw [xMulDerivTestFn_apply, chiralEnergyDensity]
    change x * (1 / 2 * deriv (f : ℝ → ℝ) x ^ 2) = 1 / 2 * (x * deriv (f : ℝ → ℝ) x * deriv (f : ℝ → ℝ) x)
    ring
  rw [hrew]
  exact (integrable_schwartz_mul (xMulDerivTestFn f) (derivSchwartz1D f)).const_mul (1 / 2)

theorem halfLine_coherent_arakiRelativeEntropy (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioi (0 : ℝ)) :
    chiralWeylUnitary f ∈ chiralRegionVN (Ioi (0 : ℝ)) ∧
    0 ≤ chiralHalfLineModularEnergy 0 f ∧
    arakiRelativeEntropy (halfLineCutRelativeData f) =
      ENNReal.ofReal (2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (halfLineCutRelativeData f) < ⊤ ∧
    (arakiRelativeEntropy (halfLineCutRelativeData f) = 0 ↔ f = 0) := by
  have huM : chiralWeylUnitary f ∈ chiralRegionVN (Ioi (0 : ℝ)) :=
    le_bicommutantVN _ (segalLocalAlgebra_generator_mem (K := chiralRegionOneParticle (Ioi (0 : ℝ)))
      _ ⟨f, hsupp.1, hsupp.2, rfl⟩ 1)
  have hnn : 0 ≤ chiralHalfLineModularEnergy 0 f := by
    unfold chiralHalfLineModularEnergy
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx => ?_)
    have hxpos : 0 < x := hx
    have hsub : 0 ≤ x - 0 := by linarith
    exact mul_nonneg hsub (chiralEnergyDensity_nonneg f x)
  have hsupp_int : ∫ x : ℝ, x * chiralEnergyDensity f x =
      ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hnot : x ∉ tsupport (f : ℝ → ℝ) := fun hm => hx (hsupp.2 hm)
    have hev : (f : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hd0 : deriv (f : ℝ → ℝ) x = 0 := by rw [hev.deriv_eq, deriv_const]
    simp [chiralEnergyDensity, hd0]
  obtain ⟨hint1, _, hmom1, _⟩ := chiralWeylState_dilation_moments f
  have hent_unit := arakiRelativeEntropy_unitary_eq_neg_integral halfLineStandardModularData
    chiralDilationPVM rfl (chiralWeylUnitary f) huM (chiralWeylUnitary_star_mul f)
    (chiralWeylUnitary_mul_star f) hint1
  have hent_eq : arakiRelativeEntropy (unitaryExcitationRelativeData halfLineStandardModularData
        (chiralWeylUnitary f) huM (chiralWeylUnitary_star_mul f)
        (chiralWeylUnitary_mul_star f)) =
      ENNReal.ofReal (-(∫ s : ℝ, s ∂(BorelPVM.scalarPVMMeasureB chiralDilationPVM
        (chiralWeylState f)))) := hent_unit.2.1
  have hsame : arakiRelativeEntropy (halfLineCutRelativeData f) =
      arakiRelativeEntropy (unitaryExcitationRelativeData halfLineStandardModularData
        (chiralWeylUnitary f) huM (chiralWeylUnitary_star_mul f)
        (chiralWeylUnitary_mul_star f)) :=
    arakiRelativeEntropy_eq_of_same_data rfl rfl rfl
  have heq : arakiRelativeEntropy (halfLineCutRelativeData f) =
      ENNReal.ofReal (2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x) := by
    rw [hsame, hent_eq, hmom1, hsupp_int]
  refine ⟨huM, hnn, heq, heq.symm ▸ ENNReal.ofReal_lt_top, ?_⟩
  constructor
  · intro h0
    rw [heq] at h0
    have hval_nn : 0 ≤ 2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x := by
      simpa only [chiralHalfLineModularEnergy, sub_zero] using hnn
    have hval0 : 2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x = 0 :=
      le_antisymm ((ENNReal.ofReal_eq_zero).mp h0) hval_nn
    have hint0 : ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x = 0 :=
      (mul_eq_zero.mp hval0).resolve_left (by positivity)
    have hcont_g : Continuous (fun x : ℝ => x * chiralEnergyDensity f x) := by
      unfold chiralEnergyDensity
      exact continuous_id.mul
        (continuous_const.mul ((derivSchwartz1D f).continuous.pow 2))
    have hae0 : (fun x : ℝ => x * chiralEnergyDensity f x) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae _ (integrable_mul_chiralEnergyDensity f).integrableOn]
      · exact hint0
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun x hx =>
          mul_nonneg (le_of_lt hx) (chiralEnergyDensity_nonneg f x)
    have hzero_Ioi : ∀ x ∈ Ioi (0 : ℝ), x * chiralEnergyDensity f x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < x * chiralEnergyDensity f x :=
        lt_of_le_of_ne (mul_nonneg (le_of_lt hx) (chiralEnergyDensity_nonneg f x)) (Ne.symm hne)
      have hopen : IsOpen ({y : ℝ | 0 < y * chiralEnergyDensity f y} ∩ Ioi (0 : ℝ)) :=
        (isOpen_lt continuous_const hcont_g).inter isOpen_Ioi
      have hmeas_pos : 0 < volume ({y : ℝ | 0 < y * chiralEnergyDensity f y} ∩ Ioi (0 : ℝ)) :=
        hopen.measure_pos volume ⟨x, hpos, hx⟩
      have hmeas_zero : volume ({y : ℝ | 0 < y * chiralEnergyDensity f y} ∩ Ioi (0 : ℝ)) = 0 := by
        have hae0' : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), y * chiralEnergyDensity f y = 0 := hae0
        rw [ae_restrict_iff' measurableSet_Ioi] at hae0'
        have hnull : volume {y : ℝ | ¬ (y ∈ Ioi (0 : ℝ) → y * chiralEnergyDensity f y = 0)} = 0 :=
          hae0'
        refine measure_mono_null (fun y hy => ?_) hnull
        intro himp
        exact hy.1.ne' (himp hy.2)
      exact hmeas_pos.ne' hmeas_zero
    have hderiv_all : ∀ x : ℝ, deriv (f : ℝ → ℝ) x = 0 := by
      intro x
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · have hnot : x ∉ tsupport (f : ℝ → ℝ) := fun hm => lt_asymm hlt (hsupp.2 hm)
        have hev : (f : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
        rw [hev.deriv_eq, deriv_const]
      · have hnot : (0 : ℝ) ∉ tsupport (f : ℝ → ℝ) := fun hm => lt_irrefl (0 : ℝ) (hsupp.2 hm)
        have hev : (f : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        rw [hev.deriv_eq, deriv_const]
      · have hx0 := hzero_Ioi x hgt
        have hT0 : chiralEnergyDensity f x = 0 := (mul_eq_zero.mp hx0).resolve_left hgt.ne'
        unfold chiralEnergyDensity at hT0
        have hsq0 : deriv (f : ℝ → ℝ) x ^ 2 = 0 := (mul_eq_zero.mp hT0).resolve_left (by norm_num)
        exact sq_eq_zero_iff.mp hsq0
    have hconst : ∀ x : ℝ, f x = f 0 := fun x =>
      is_const_of_deriv_eq_zero (fun t => f.differentiableAt) hderiv_all x 0
    have hf0 : f 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl (0 : ℝ) (hsupp.2 hm)
    ext x
    rw [hconst x, hf0]
    rfl
  · rintro rfl
    rw [heq]
    have hzero : ∀ x : ℝ, x * chiralEnergyDensity (0 : ChiralTestFn) x = 0 := fun x => by
      simp [chiralEnergyDensity]
    simp [hzero]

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
