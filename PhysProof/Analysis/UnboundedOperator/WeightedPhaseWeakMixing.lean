import PhysProof.Analysis.UnboundedOperator.PhaseMultiplicationOnL2
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weak decay of spatial phase multipliers — Establishes that for an arbitrary measurable density, finite almost everywhere. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace PhysProof.UnboundedOperator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integrable_weighted_inner (ρ : V → ℝ≥0∞) (hρ : Measurable ρ)
    (hfinite : ∀ᵐ p ∂volume, ρ p < ∞)
    (f g : Lp ℂ 2 (volume.withDensity ρ)) :
    Integrable (fun p => (ρ p).toReal • inner ℂ (f p) (g p)) volume :=
  (integrable_withDensity_iff_integrable_smul' hρ hfinite).mp
    (L2.integrable_inner f g)

theorem inner_phaseL2_eq_weighted_integral (ρ : V → ℝ≥0∞) (hρ : Measurable ρ)
    (hfinite : ∀ᵐ p ∂volume, ρ p < ∞) (ω : V → ℝ) (hω : Measurable ω)
    (f g : Lp ℂ 2 (volume.withDensity ρ)) (t : ℝ) :
    inner ℂ f (phaseL2 ω hω t g) =
      ∫ p, phaseSymbol ω t p * ((ρ p).toReal • inner ℂ (f p) (g p)) := by
  rw [L2.inner_def]
  calc
    _ = ∫ p, phaseSymbol ω t p * inner ℂ (f p) (g p) ∂volume.withDensity ρ := by
      apply integral_congr_ae
      filter_upwards [phaseL2_coeFn ω hω t g] with p hp
      rw [hp, ← smul_eq_mul, inner_smul_right]
    _ = ∫ p, (ρ p).toReal • (phaseSymbol ω t p * inner ℂ (f p) (g p)) :=
      integral_withDensity_eq_integral_toReal_smul hρ hfinite _
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        simp only [Algebra.smul_def]
        ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem tendsto_neg_smul_cocompact (e : V) (he : e ≠ 0) :
    Tendsto (fun t : ℝ => (-t) • e) atTop (cocompact V) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simpa only [norm_smul, norm_neg] using
    tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr he)

theorem tendsto_inner_phaseL2_atTop (ρ : V → ℝ≥0∞) (hρ : Measurable ρ)
    (hfinite : ∀ᵐ p ∂volume, ρ p < ∞) (e : V) (he : e ≠ 0)
    (f g : Lp ℂ 2 (volume.withDensity ρ)) :
    Tendsto (fun t : ℝ => inner ℂ f
      (phaseL2 (fun p => 2 * Real.pi * inner ℝ p e) (by fun_prop) t g))
      atTop (𝓝 0) := by
  have hRL := (tendsto_integral_exp_inner_smul_cocompact
    (fun p => (ρ p).toReal • inner ℂ (f p) (g p))).comp
      (tendsto_neg_smul_cocompact e he)
  convert hRL using 1
  ext t
  rw [inner_phaseL2_eq_weighted_integral ρ hρ hfinite]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    simp only [Circle.smul_def, Real.fourierChar_apply,
      inner_smul_right, phaseSymbol, smul_eq_mul]
    congr 2
    push_cast
    ring

private def intervalPacket : Lp ℂ 2 ((volume : Measure ℝ).withDensity (fun _ => 1)) :=
  indicatorConstLp 2 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    (by simp only [withDensity_const, one_smul]; simp) 1

private theorem intervalPacket_inner_self : inner ℂ intervalPacket intervalPacket = 1 := by
  rw [intervalPacket, L2.inner_indicatorConstLp_one_indicatorConstLp_one
    measurableSet_Icc measurableSet_Icc
      (by simp only [withDensity_const, one_smul]; simp)
      (by simp only [withDensity_const, one_smul]; simp)]
  norm_num [Measure.real, Real.volume_Icc, withDensity_const]

private theorem intervalPacket_ne_zero : intervalPacket ≠ 0 := by
  intro h
  have := intervalPacket_inner_self
  rw [h, inner_zero_left] at this
  exact zero_ne_one this

private theorem intervalPacket_mixing :
    Tendsto (fun t : ℝ => inner ℂ intervalPacket
      (phaseL2 (fun p : ℝ => 2 * Real.pi * inner ℝ p (1 : ℝ))
        (by fun_prop) t intervalPacket)) atTop (𝓝 0) := by
  exact tendsto_inner_phaseL2_atTop (V := ℝ) (fun _ => 1) measurable_const
    (by simp) 1 one_ne_zero intervalPacket intervalPacket

private theorem intervalPacket_zero_frequency_not_mixing :
    ¬ Tendsto (fun t : ℝ => inner ℂ intervalPacket
      (phaseL2 (fun _ : ℝ => 0) measurable_const t intervalPacket)) atTop (𝓝 0) := by
  have hfix (t : ℝ) : phaseL2 (fun _ : ℝ => 0) measurable_const t intervalPacket =
      intervalPacket := by
    apply Lp.ext
    filter_upwards [phaseL2_coeFn (fun _ : ℝ => 0) measurable_const t intervalPacket]
      with p hp
    simpa only [phaseSymbol, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      one_mul] using hp
  simp only [hfix, intervalPacket_inner_self]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

example (f g : Lp ℂ 2 (volume.withDensity
    ((Set.Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞))))) :
    Tendsto (fun t : ℝ => inner ℂ f
      (phaseL2 (fun p : ℝ => 2 * Real.pi * inner ℝ p (1 : ℝ))
        (by fun_prop) t g)) atTop (𝓝 0) := by
  apply tendsto_inner_phaseL2_atTop _
    (measurable_const.indicator measurableSet_Ici) _ 1 one_ne_zero f g
  exact Filter.Eventually.of_forall fun p => by
    by_cases hp : p ∈ Set.Ici (0 : ℝ) <;> simp [Set.indicator, hp]

assert_pure_kernel integrable_weighted_inner
assert_pure_kernel inner_phaseL2_eq_weighted_integral
assert_pure_kernel tendsto_neg_smul_cocompact
assert_pure_kernel tendsto_inner_phaseL2_atTop
assert_pure_kernel intervalPacket_inner_self
assert_pure_kernel intervalPacket_ne_zero
assert_pure_kernel intervalPacket_mixing
assert_pure_kernel intervalPacket_zero_frequency_not_mixing

end PhysProof.UnboundedOperator
