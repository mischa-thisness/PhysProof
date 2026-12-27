import PhysProof.Foundations.Pregeometry.FourDimensionalLayerKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Concentration on the light cone: double integrals of a continuous function against `N q w(N p q)` over a square tend to the total mass of `w` times the integral over the edge `p = 0`. -/

noncomputable section

open MeasureTheory Set Filter Topology

namespace PhysProof.Pregeometry.FourDimensionalLayer

theorem square_swap {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (R : ℝ) :
    (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, F p q) =
      ∫ q in (0 : ℝ)..R, ∫ p in (0 : ℝ)..R, F p q := by
  refine intervalIntegral_intervalIntegral_swap ?_
  have hK : IsCompact (uIcc (0 : ℝ) R ×ˢ uIcc (0 : ℝ) R) := isCompact_uIcc.prod isCompact_uIcc
  exact (hF.continuousOn.integrableOn_compact hK).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem inner_eq_Ioi (w : ℝ → ℝ) (F : ℝ × ℝ → ℝ) {R N q : ℝ} (hR : 0 ≤ R) (hN : 0 < N)
    (hq : 0 < q) :
    (∫ p in (0 : ℝ)..R, F (p, q) * (N * q * w (N * p * q))) =
      ∫ x in Ioi (0 : ℝ), (Iic R).indicator (fun p => F (p, q)) (x / (N * q)) * w x := by
  have hb : 0 < N * q := mul_pos hN hq
  have h := integral_comp_mul_left_Ioi'
    (fun x => (Iic R).indicator (fun p => F (p, q)) (x / (N * q)) * w x) 0 hb
  rw [mul_zero] at h
  have hset : Ioi (0 : ℝ) ∩ Iic R = Ioc 0 R := Ioi_inter_Iic
  rw [← h, smul_eq_mul, ← integral_const_mul, intervalIntegral.integral_of_le hR, ← hset,
    ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun p _ => ?_
  have hdiv : N * q * p / (N * q) = p := mul_div_cancel_left₀ p hb.ne'
  have harg : N * p * q = N * q * p := by ring
  by_cases hpR : p ∈ Iic R
  · simp only [hdiv, indicator_of_mem hpR, harg]
    ring
  · simp only [hdiv, indicator_of_notMem hpR]
    ring

theorem abs_inner_le {w : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {R N q B : ℝ} (hR : 0 ≤ R) (hN : 0 < N)
    (hq : 0 < q) (hw : IntegrableOn w (Ioi 0)) (hw0 : ∀ x, 0 ≤ w x)
    (hB : ∀ p, 0 ≤ p → p ≤ R → |F (p, q)| ≤ B) :
    |∫ p in (0 : ℝ)..R, F (p, q) * (N * q * w (N * p * q))| ≤
      B * ∫ x in Ioi (0 : ℝ), w x := by
  have hb : 0 < N * q := mul_pos hN hq
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl hR)
  rw [inner_eq_Ioi w F hR hN hq, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.const_mul B) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, Real.norm_eq_abs (w x), abs_of_nonneg (hw0 x)]
  refine mul_le_mul_of_nonneg_right ?_ (hw0 x)
  by_cases hxR : x / (N * q) ∈ Iic R
  · rw [indicator_of_mem hxR, Real.norm_eq_abs]
    exact hB _ (div_nonneg (le_of_lt hx) hb.le) hxR
  · rw [indicator_of_notMem hxR, norm_zero]
    exact hB0

theorem tendsto_inner {w : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {R q : ℝ} (hR : 0 < R)
    (hq : 0 < q) (hF : Continuous F) (hwc : Continuous w) (hw : IntegrableOn w (Ioi 0))
    (hw0 : ∀ x, 0 ≤ w x) :
    Tendsto (fun N : ℝ => ∫ p in (0 : ℝ)..R, F (p, q) * (N * q * w (N * p * q))) atTop
      (𝓝 (F (0, q) * ∫ x in Ioi (0 : ℝ), w x)) := by
  have hFq : Continuous (fun p : ℝ => F (p, q)) := hF.comp (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hFq.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR.le⟩)
  have heq : (fun N : ℝ => ∫ x in Ioi (0 : ℝ),
      (Iic R).indicator (fun p => F (p, q)) (x / (N * q)) * w x) =ᶠ[atTop]
      (fun N : ℝ => ∫ p in (0 : ℝ)..R, F (p, q) * (N * q * w (N * p * q))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact (inner_eq_Ioi w F hR.le hN hq).symm
  refine Tendsto.congr' heq ?_
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B * w x) ?_ ?_
    (hw.const_mul B) ?_
  · refine Eventually.of_forall fun N => ?_
    have hm : Measurable ((Iic R).indicator (fun p => F (p, q))) :=
      hFq.measurable.indicator measurableSet_Iic
    exact ((hm.comp (measurable_id.div_const (N * q))).mul hwc.measurable).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, Real.norm_eq_abs (w x), abs_of_nonneg (hw0 x)]
    refine mul_le_mul_of_nonneg_right ?_ (hw0 x)
    by_cases hxR : x / (N * q) ∈ Iic R
    · rw [indicator_of_mem hxR]
      exact hB _ ⟨div_nonneg (le_of_lt hx) (mul_pos hN hq).le, hxR⟩
    · rw [indicator_of_notMem hxR, norm_zero]
      exact hB0
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x _ => ?_)
    have hlim : Tendsto (fun N : ℝ => x / (N * q)) atTop (𝓝 0) :=
      (tendsto_id.atTop_mul_const hq).const_div_atTop x
    have hF0 : Tendsto (fun N : ℝ => F (x / (N * q), q)) atTop (𝓝 (F (0, q))) :=
      (hFq.tendsto 0).comp hlim
    refine Tendsto.mul_const (w x) (hF0.congr' ?_)
    filter_upwards [hlim.eventually (Iic_mem_nhds hR)] with N hN
    rw [indicator_of_mem hN]

def coneMass (w : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (R N : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, F (p, q) * (N * q * w (N * p * q))

theorem coneMass_swap {w : ℝ → ℝ} {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hwc : Continuous w)
    (R N : ℝ) :
    coneMass w F R N =
      ∫ q in (0 : ℝ)..R, ∫ p in (0 : ℝ)..R, F (p, q) * (N * q * w (N * p * q)) := by
  refine square_swap (F := fun p q => F (p, q) * (N * q * w (N * p * q))) ?_ R
  change Continuous fun x : ℝ × ℝ => F (x.1, x.2) * (N * x.2 * w (N * x.1 * x.2))
  exact (hF.comp (by fun_prop)).mul ((by fun_prop : Continuous fun x : ℝ × ℝ => N * x.2).mul
    (hwc.comp (by fun_prop)))

theorem abs_coneMass_le {w : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {R N B : ℝ} (hR : 0 ≤ R) (hN : 0 < N)
    (hF : Continuous F) (hwc : Continuous w) (hw : IntegrableOn w (Ioi 0)) (hw0 : ∀ x, 0 ≤ w x)
    (hB : ∀ p q, 0 ≤ p → p ≤ R → 0 ≤ q → q ≤ R → |F (p, q)| ≤ B) :
    |coneMass w F R N| ≤ B * (∫ x in Ioi (0 : ℝ), w x) * R := by
  rw [coneMass_swap hF hwc, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
    (C := B * ∫ x in Ioi (0 : ℝ), w x)
    (f := fun q => ∫ p in (0 : ℝ)..R, F (p, q) * (N * q * w (N * p * q))) (fun q hq => by
      rw [uIoc_of_le hR] at hq
      rw [Real.norm_eq_abs]
      exact abs_inner_le hR hN hq.1 hw hw0 fun p h0 h1 => hB p q h0 h1 hq.1.le hq.2)
  rwa [sub_zero, abs_of_nonneg hR] at h

theorem tendsto_coneMass {w : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hF : Continuous F) (hwc : Continuous w) (hw : IntegrableOn w (Ioi 0))
    (hw0 : ∀ x, 0 ≤ w x) :
    Tendsto (coneMass w F R) atTop
      (𝓝 ((∫ x in Ioi (0 : ℝ), w x) * ∫ q in (0 : ℝ)..R, F (0, q))) := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := R))).exists_bound_of_continuousOn hF.continuousOn
  have hB' : ∀ p q, 0 ≤ p → p ≤ R → 0 ≤ q → q ≤ R → |F (p, q)| ≤ B :=
    fun p q h1 h2 h3 h4 => hB (p, q) ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hlim : (∫ x in Ioi (0 : ℝ), w x) * ∫ q in (0 : ℝ)..R, F (0, q) =
      ∫ q in (0 : ℝ)..R, F (0, q) * ∫ x in Ioi (0 : ℝ), w x := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  rw [hlim, show coneMass w F R = fun N => ∫ q in (0 : ℝ)..R, ∫ p in (0 : ℝ)..R,
    F (p, q) * (N * q * w (N * p * q)) from funext fun N => coneMass_swap hF hwc R N]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => B * ∫ x in Ioi (0 : ℝ), w x) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun N => ?_
    have hc : Continuous fun q : ℝ => ∫ p in (0 : ℝ)..R, F (p, q) * (N * q * w (N * p * q)) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 R
      change Continuous fun x : ℝ × ℝ => F (x.2, x.1) * (N * x.1 * w (N * x.2 * x.1))
      exact (hF.comp (by fun_prop)).mul ((by fun_prop : Continuous fun x : ℝ × ℝ => N * x.1).mul
        (hwc.comp (by fun_prop)))
    exact hc.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    refine Eventually.of_forall fun q hq => ?_
    rw [uIoc_of_le hR.le] at hq
    rw [Real.norm_eq_abs]
    exact abs_inner_le hR.le hN hq.1 hw hw0 fun p h0 h1 => hB' p q h0 h1 hq.1.le hq.2
  · refine Eventually.of_forall fun q hq => ?_
    rw [uIoc_of_le hR.le] at hq
    exact tendsto_inner hR hq.1 hF hwc hw hw0

end PhysProof.Pregeometry.FourDimensionalLayer
