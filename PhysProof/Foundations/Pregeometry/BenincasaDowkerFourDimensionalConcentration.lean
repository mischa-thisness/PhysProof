import PhysProof.Linter
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Gaussian Concentration on a Light Ray — Weights in the product of the two null coordinates concentrate a compactly supported function on one edge of the quadrant, with a bound uniform in the scale. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Filter Topology

noncomputable section

def gaussMoment (n : ℕ) : ℝ := ∫ w in Ioi (0 : ℝ), w ^ n * Real.exp (-w ^ 2)

theorem gaussMoment_eq (n : ℕ) : gaussMoment n = 1 / 2 * Real.Gamma (((n : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (n : ℝ)) (by norm_num)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
  rw [← h, gaussMoment]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [Real.rpow_natCast, Real.rpow_two]

theorem gaussMoment_zero : gaussMoment 0 = Real.sqrt Real.pi / 2 := by
  rw [gaussMoment_eq, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
  ring

theorem gaussMoment_two : gaussMoment 2 = Real.sqrt Real.pi / 4 := by
  rw [gaussMoment_eq, show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

theorem gaussMoment_nonneg (n : ℕ) : 0 ≤ gaussMoment n :=
  setIntegral_nonneg measurableSet_Ioi fun _ hw =>
    mul_nonneg (pow_nonneg (le_of_lt hw) _) (Real.exp_pos _).le

theorem integrableOn_gaussWeight (n : ℕ) :
    IntegrableOn (fun w : ℝ => w ^ n * Real.exp (-w ^ 2)) (Ioi 0) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
  refine (h.integrableOn (s := Ioi 0)).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, neg_mul, one_mul]

def rayAverage (n : ℕ) (G : ℝ × ℝ → ℝ) (b x : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), (b * x) ^ (n + 1) * y ^ n * Real.exp (-(b * x * y) ^ 2) * G (x, y)

theorem rayAverage_eq (n : ℕ) (G : ℝ × ℝ → ℝ) {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    rayAverage n G b x =
      ∫ w in Ioi (0 : ℝ), w ^ n * Real.exp (-w ^ 2) * G (x, w / (b * x)) := by
  have hbx : 0 < b * x := mul_pos hb hx
  have h := integral_comp_mul_left_Ioi'
    (fun w : ℝ => w ^ n * Real.exp (-w ^ 2) * G (x, w / (b * x))) 0 hbx
  rw [mul_zero] at h
  rw [← h, smul_eq_mul, ← integral_const_mul, rayAverage]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  have hd : b * x * y / (b * x) = y := by field_simp
  simp only [hd]
  ring

theorem abs_rayAverage_le (n : ℕ) {G : ℝ × ℝ → ℝ} {C : ℝ}
    {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (hC : ∀ y, |G (x, y)| ≤ C) :
    |rayAverage n G b x| ≤ C * gaussMoment n := by
  rw [rayAverage_eq n G hb hx, gaussMoment, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_gaussWeight n).const_mul C) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_)
  have h0 : 0 ≤ w ^ n * Real.exp (-w ^ 2) :=
    mul_nonneg (pow_nonneg (le_of_lt hw) _) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) h0

theorem tendsto_rayAverage (n : ℕ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) {C : ℝ}
    (hC : ∀ p, |G p| ≤ C) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun b => rayAverage n G b x) atTop (𝓝 (gaussMoment n * G (x, 0))) := by
  have hlim : Tendsto (fun b : ℝ => ∫ w in Ioi (0 : ℝ),
      w ^ n * Real.exp (-w ^ 2) * G (x, w / (b * x))) atTop
      (𝓝 (∫ w in Ioi (0 : ℝ), w ^ n * Real.exp (-w ^ 2) * G (x, 0))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => C * (w ^ n * Real.exp (-w ^ 2))) ?_ ?_
      ((integrableOn_gaussWeight n).const_mul C) ?_
    · refine Eventually.of_forall fun b => Continuous.aestronglyMeasurable ?_
      fun_prop
    · refine Eventually.of_forall fun b => ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_)
      have h0 : 0 ≤ w ^ n * Real.exp (-w ^ 2) :=
        mul_nonneg (pow_nonneg (le_of_lt hw) _) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) h0
    · refine Eventually.of_forall fun w => ?_
      have h1 : Tendsto (fun b : ℝ => w / (b * x)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hx)
      have h2 : Tendsto (fun b : ℝ => G (x, w / (b * x))) atTop (𝓝 (G (x, 0))) :=
        (hG.tendsto (x, 0)).comp (tendsto_const_nhds.prodMk_nhds h1)
      exact h2.const_mul _
  rw [integral_mul_const] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  exact (rayAverage_eq n G hb hx).symm

theorem measurable_rayAverage (n : ℕ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) (b : ℝ) :
    StronglyMeasurable (rayAverage n G b) := by
  have h : Continuous (fun p : ℝ × ℝ =>
      (b * p.1) ^ (n + 1) * p.2 ^ n * Real.exp (-(b * p.1 * p.2) ^ 2) * G (p.1, p.2)) := by
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))

theorem rayBound_integrable (n : ℕ) (C R : ℝ) :
    Integrable ((Icc (0 : ℝ) R).indicator fun _ => C * gaussMoment n)
      (volume.restrict (Ioi 0)) := by
  have h : IntegrableOn (fun _ : ℝ => C * gaussMoment n) (Icc (0 : ℝ) R) volume :=
    integrableOn_const (by simp)
  exact (h.integrable_indicator measurableSet_Icc).integrableOn

theorem rayAverage_le_indicator (n : ℕ) {G : ℝ × ℝ → ℝ} {C R : ℝ}
    (hC : ∀ p, |G p| ≤ C) (hR : ∀ x y, R < |x| → G (x, y) = 0) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖rayAverage n G b x‖ ≤ (Icc (0 : ℝ) R).indicator (fun _ => C * gaussMoment n) x := by
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 < x := hx
  by_cases hxR : x ≤ R
  · rw [indicator_of_mem (show x ∈ Icc (0 : ℝ) R from ⟨hx0.le, hxR⟩)]
    exact abs_rayAverage_le n hb hx0 fun y => hC _
  · rw [indicator_of_notMem (fun h : x ∈ Icc (0 : ℝ) R => hxR h.2)]
    have hz : rayAverage n G b x = 0 := by
      have : ∀ y, G (x, y) = 0 := fun y => hR x y (by rw [abs_of_pos hx0]; exact not_le.mp hxR)
      simp [rayAverage, this]
    rw [hz, norm_zero]

theorem abs_integral_rayAverage_le (n : ℕ) {G : ℝ × ℝ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R)
    (hC : ∀ p, |G p| ≤ C) (hR : ∀ x y, R < |x| → G (x, y) = 0) {b : ℝ} (hb : 0 < b) :
    |∫ x in Ioi (0 : ℝ), rayAverage n G b x| ≤ R * (C * gaussMoment n) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (rayBound_integrable n C R)
    (rayAverage_le_indicator n hC hR hb)).trans ?_
  have hC0 : 0 ≤ C * gaussMoment n :=
    mul_nonneg ((abs_nonneg _).trans (hC 0)) (gaussMoment_nonneg n)
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  rw [setIntegral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hC0
  refine (measureReal_mono (inter_subset_left) (by simp)).trans ?_
  simp [hR0]

theorem tendsto_integral_rayAverage (n : ℕ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) {C R : ℝ}
    (hC : ∀ p, |G p| ≤ C) (hR : ∀ x y, R < |x| → G (x, y) = 0) :
    Tendsto (fun b => ∫ x in Ioi (0 : ℝ), rayAverage n G b x) atTop
      (𝓝 (gaussMoment n * ∫ x in Ioi (0 : ℝ), G (x, 0))) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Icc (0 : ℝ) R).indicator fun _ => C * gaussMoment n) ?_ ?_ (rayBound_integrable n C R) ?_
  · exact Eventually.of_forall fun b => (measurable_rayAverage n hG b).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact rayAverage_le_indicator n hC hR hb
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    exact tendsto_rayAverage n hG hC hx

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry gaussMoment_two
assert_pure_kernel gaussMoment_two
assert_no_sorry abs_integral_rayAverage_le
assert_pure_kernel abs_integral_rayAverage_le
assert_no_sorry tendsto_integral_rayAverage
assert_pure_kernel tendsto_integral_rayAverage
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
