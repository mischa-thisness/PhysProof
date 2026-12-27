import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The volume of a causal interval in flat 3+1D is `π/24 · (t² - |x|²)²`: a Lorentz boost, written as three shears, moves the interval to rest, where it is a double cone. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace PhysProof.Pregeometry.FourDimensionalInterval

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def timeShear (a : ℝ) (u : E3) (z : ℝ × E3) : ℝ × E3 := (z.1 + a * ⟪u, z.2⟫, z.2)

def spaceShear (b : ℝ) (u : E3) (z : ℝ × E3) : ℝ × E3 := (z.1, z.2 + (b * z.1) • u)

theorem measurePreserving_spaceShear (b : ℝ) (u : E3) :
    MeasurePreserving (spaceShear b u) ((volume : Measure ℝ).prod (volume : Measure E3))
      ((volume : Measure ℝ).prod (volume : Measure E3)) := by
  have hc : Continuous fun p : ℝ × E3 => p.2 + (b * p.1) • u :=
    continuous_snd.add ((continuous_const.mul continuous_fst).smul continuous_const)
  have hm : Measurable (Function.uncurry fun (t : ℝ) (x : E3) => x + (b * t) • u) := hc.measurable
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product hm
    (Eventually.of_forall fun t => map_add_right_eq_self volume ((b * t) • u))

theorem measurePreserving_timeShear (a : ℝ) (u : E3) :
    MeasurePreserving (timeShear a u) ((volume : Measure ℝ).prod (volume : Measure E3))
      ((volume : Measure ℝ).prod (volume : Measure E3)) := by
  have hc : Continuous fun p : E3 × ℝ => p.2 + a * ⟪u, p.1⟫ :=
    continuous_snd.add (continuous_const.mul (continuous_const.inner continuous_fst))
  have hm : Measurable (Function.uncurry fun (x : E3) (t : ℝ) => t + a * ⟪u, x⟫) := hc.measurable
  have h : MeasurePreserving (fun p : E3 × ℝ => (p.1, p.2 + a * ⟪u, p.1⟫))
      ((volume : Measure E3).prod (volume : Measure ℝ))
      ((volume : Measure E3).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id (volume : Measure E3)).skew_product hm
      (Eventually.of_forall fun x => map_add_right_eq_self volume (a * ⟪u, x⟫))
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

def boost (g k : ℝ) (u : E3) (z : ℝ × E3) : ℝ × E3 :=
  (g * z.1 + k * ⟪u, z.2⟫, z.2 + ((g - 1) * ⟪u, z.2⟫ + k * z.1) • u)

theorem boost_eq_shears {g k : ℝ} (hg : 1 ≤ g) (hgk : g ^ 2 - k ^ 2 = 1) {u : E3} (hu : ‖u‖ = 1) :
    boost g k u = timeShear (k / (g + 1)) u ∘ spaceShear k u ∘ timeShear (k / (g + 1)) u := by
  have hg1 : g + 1 ≠ 0 := by linarith
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h1 : k * (k / (g + 1)) = g - 1 := by
    field_simp
    linarith
  funext z
  simp only [Function.comp_apply, timeShear, spaceShear, boost, inner_add_right,
    real_inner_smul_right, huu, mul_one]
  rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · have h2 : k / (g + 1) * (g + 1) = k := div_mul_cancel₀ k hg1
    linear_combination (-(z.1) - k / (g + 1) * ⟪u, z.2⟫) * h1 - ⟪u, z.2⟫ * h2
  · congr 2
    linear_combination -⟪u, z.2⟫ * h1

theorem measurePreserving_boost {g k : ℝ} (hg : 1 ≤ g) (hgk : g ^ 2 - k ^ 2 = 1) {u : E3}
    (hu : ‖u‖ = 1) :
    MeasurePreserving (boost g k u) ((volume : Measure ℝ).prod (volume : Measure E3))
      ((volume : Measure ℝ).prod (volume : Measure E3)) := by
  rw [boost_eq_shears hg hgk hu]
  exact (measurePreserving_timeShear _ u).comp
    ((measurePreserving_spaceShear k u).comp (measurePreserving_timeShear _ u))

theorem boost_cone_iff {g k : ℝ} (hg : 1 ≤ g) (hk : 0 ≤ k) (hgk : g ^ 2 - k ^ 2 = 1) {u : E3}
    (hu : ‖u‖ = 1) (z : ℝ × E3) : ‖(boost g k u z).2‖ ≤ (boost g k u z).1 ↔ ‖z.2‖ ≤ z.1 := by
  have hkg : k < g := by nlinarith
  have hc : |⟪u, z.2⟫| ≤ ‖z.2‖ := by
    have h := abs_real_inner_le_norm u z.2
    rwa [hu, one_mul] at h
  have hc' := abs_le.1 hc
  have hn := norm_nonneg z.2
  have hq : (boost g k u z).1 ^ 2 - ‖(boost g k u z).2‖ ^ 2 = z.1 ^ 2 - ‖z.2‖ ^ 2 := by
    simp only [boost]
    rw [norm_add_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm u z.2]
    linear_combination (z.1 ^ 2 - ⟪u, z.2⟫ ^ 2) * hgk
  constructor
  · intro h
    have h0 : 0 ≤ (boost g k u z).1 := (norm_nonneg _).trans h
    have hsq : ‖z.2‖ ^ 2 ≤ z.1 ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
      linarith
    have habs : ‖z.2‖ ≤ |z.1| := by
      have h1 := sq_le_sq.1 hsq
      rwa [abs_of_nonneg hn] at h1
    rcases le_or_gt 0 z.1 with hz | hz
    · rwa [abs_of_nonneg hz] at habs
    · rw [abs_of_neg hz] at habs
      have h2 : (boost g k u z).1 = g * z.1 + k * ⟪u, z.2⟫ := rfl
      have h3 : k * ⟪u, z.2⟫ ≤ k * -z.1 := mul_le_mul_of_nonneg_left (hc'.2.trans habs) hk
      have h4 : (g - k) * z.1 < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hkg) hz
      linarith
  · intro h
    have h0 : 0 ≤ z.1 := hn.trans h
    have h1 : 0 ≤ (boost g k u z).1 := by
      change 0 ≤ g * z.1 + k * ⟪u, z.2⟫
      have h3 : k * -z.1 ≤ k * ⟪u, z.2⟫ :=
        mul_le_mul_of_nonneg_left (by linarith [hc'.1]) hk
      have h4 : 0 ≤ (g - k) * z.1 := mul_nonneg (sub_pos.2 hkg).le h0
      linarith
    refine le_of_sq_le_sq ?_ h1
    have h5 := pow_le_pow_left₀ hn h 2
    linarith

def pastInterval (t : ℝ) (x : E3) : Set (ℝ × E3) :=
  {z | ‖z.2 - x‖ ≤ z.1 + t ∧ ‖z.2‖ ≤ -z.1}

theorem measurableSet_pastInterval (t : ℝ) (x : E3) : MeasurableSet (pastInterval t x) := by
  have h1 : IsClosed {z : ℝ × E3 | ‖z.2 - x‖ ≤ z.1 + t} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {z : ℝ × E3 | ‖z.2‖ ≤ -z.1} := isClosed_le (by fun_prop) (by fun_prop)
  exact (h1.inter h2).measurableSet

theorem boost_preimage {t s τ : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) (ht : 0 < t)
    (h : τ ^ 2 = t ^ 2 - s ^ 2) {u : E3} (hu : ‖u‖ = 1) :
    boost (t / τ) (s / τ) u ⁻¹' pastInterval τ 0 = pastInterval t (s • u) := by
  have hg : 1 ≤ t / τ := by
    rw [le_div_iff₀ hτ, one_mul]
    nlinarith
  have hk : 0 ≤ s / τ := by positivity
  have hgk : (t / τ) ^ 2 - (s / τ) ^ 2 = 1 := by
    field_simp
    linarith
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have e1 : t / τ * t - s / τ * s = τ := by
    field_simp
    linarith
  have e2 : t / τ * s = s / τ * t := by ring
  ext z
  have h1 := boost_cone_iff hg hk hgk hu (z.1 + t, z.2 - s • u)
  have h2 := boost_cone_iff hg hk hgk hu (-z.1, -z.2)
  have b1 : boost (t / τ) (s / τ) u (z.1 + t, z.2 - s • u) =
      ((boost (t / τ) (s / τ) u z).1 + τ, (boost (t / τ) (s / τ) u z).2) := by
    simp only [boost, inner_sub_right, real_inner_smul_right, huu, mul_one]
    rw [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · linear_combination e1
    · rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
      congr 2
      linear_combination -e2
  have b2 : boost (t / τ) (s / τ) u (-z.1, -z.2) =
      (-(boost (t / τ) (s / τ) u z).1, -(boost (t / τ) (s / τ) u z).2) := by
    simp only [boost, inner_neg_right]
    rw [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · ring
    · rw [neg_add, ← neg_smul]
      congr 2
      ring
  rw [b1] at h1
  rw [b2] at h2
  simp only [norm_neg] at h2
  simp only [mem_preimage, pastInterval, mem_ofPred_eq, sub_zero]
  exact and_congr h1 h2

theorem integral_rest {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ r in (-τ)..0, (min (r + τ) (-r)) ^ 3 * (Real.pi * 4 / 3)) = Real.pi / 24 * τ ^ 4 := by
  have hc : Continuous fun r : ℝ => (min (r + τ) (-r)) ^ 3 * (Real.pi * 4 / 3) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := -(τ / 2))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : (∫ r in (-τ)..(-(τ / 2)), (min (r + τ) (-r)) ^ 3 * (Real.pi * 4 / 3)) =
      ∫ r in (-τ)..(-(τ / 2)), (r + τ) ^ 3 * (Real.pi * 4 / 3) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by linarith)] at hr
    rw [min_eq_left (by linarith [hr.2])]
  have h2 : (∫ r in (-(τ / 2))..0, (min (r + τ) (-r)) ^ 3 * (Real.pi * 4 / 3)) =
      ∫ r in (-(τ / 2))..0, (-r) ^ 3 * (Real.pi * 4 / 3) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by linarith)] at hr
    rw [min_eq_right (by linarith [hr.1])]
  have h3 : (∫ r in (-τ)..(-(τ / 2)), (r + τ) ^ 3) = (τ / 2) ^ 4 / 4 := by
    rw [intervalIntegral.integral_comp_add_right (fun r => r ^ 3) τ, integral_pow]
    push_cast
    ring
  have h4 : (∫ r in (-(τ / 2))..0, (-r) ^ 3) = (τ / 2) ^ 4 / 4 := by
    rw [intervalIntegral.integral_comp_neg (fun r => r ^ 3), integral_pow]
    push_cast
    ring
  rw [h1, h2, intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, h3, h4]
  ring

theorem volume_rest {τ : ℝ} (hτ : 0 ≤ τ) :
    ((volume : Measure ℝ).prod (volume : Measure E3)) (pastInterval τ 0) =
      ENNReal.ofReal (Real.pi / 24 * τ ^ 4) := by
  let h : ℝ → ℝ := (Ioc (-τ) 0).indicator fun r => (min (r + τ) (-r)) ^ 3 * (Real.pi * 4 / 3)
  have hc : Continuous fun r : ℝ => (min (r + τ) (-r)) ^ 3 * (Real.pi * 4 / 3) := by fun_prop
  have hcoef : 0 ≤ Real.pi * 4 / 3 := by positivity
  have hi : Integrable h := by
    refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h0 : 0 ≤ᵐ[volume] h := Eventually.of_forall fun r =>
    indicator_nonneg (fun r hr => mul_nonneg
      (pow_nonneg (le_min (by linarith [hr.1]) (by linarith [hr.2])) 3) hcoef) r
  have hslice : ∀ r : ℝ, (volume : Measure E3) (Prod.mk r ⁻¹' pastInterval τ 0) =
      ENNReal.ofReal (h r) := by
    intro r
    have hset : Prod.mk r ⁻¹' pastInterval τ 0 = closedBall (0 : E3) (min (r + τ) (-r)) := by
      ext x
      simp only [mem_preimage, pastInterval, mem_ofPred_eq, sub_zero, mem_closedBall_zero_iff,
        le_min_iff]
    rw [hset, EuclideanSpace.volume_closedBall_fin_three]
    by_cases hr : r ∈ Ioc (-τ) 0
    · have hm : 0 ≤ min (r + τ) (-r) := le_min (by linarith [hr.1]) (by linarith [hr.2])
      simp only [h, indicator_of_mem hr]
      rw [ENNReal.ofReal_mul (pow_nonneg hm 3), ENNReal.ofReal_pow hm]
    · have hm : min (r + τ) (-r) ≤ 0 := by
        by_contra hcon
        rw [not_le, lt_min_iff] at hcon
        exact hr ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      simp only [h, indicator_of_notMem hr]
      rw [ENNReal.ofReal_of_nonpos hm, ENNReal.ofReal_zero]
      simp
  rw [Measure.prod_apply (measurableSet_pastInterval τ 0)]
  simp only [hslice]
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_rest hτ]

theorem volume_lightlike (t : ℝ) (x : E3) (h : ‖x‖ = t) :
    ((volume : Measure ℝ).prod (volume : Measure E3)) (pastInterval t x) = 0 := by
  have hsub : pastInterval t x ⊆ {z | z.1 = -‖z.2‖} := by
    rintro z ⟨h1, h2⟩
    have h3 : ‖x‖ ≤ ‖z.2 - x‖ + ‖z.2‖ := by
      have h4 := norm_sub_le z.2 (z.2 - x)
      rw [sub_sub_cancel] at h4
      linarith
    change z.1 = -‖z.2‖
    linarith
  refine measure_mono_null hsub ?_
  have hms : MeasurableSet {z : ℝ × E3 | z.1 = -‖z.2‖} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [Measure.prod_apply_symm hms]
  have hz : ∀ y : E3, (volume : Measure ℝ) ((fun r => (r, y)) ⁻¹' {z : ℝ × E3 | z.1 = -‖z.2‖}) =
      0 := fun y => by
    have hs : (fun r : ℝ => (r, y)) ⁻¹' {z : ℝ × E3 | z.1 = -‖z.2‖} = {-‖y‖} := by
      ext r
      simp
    rw [hs, Real.volume_singleton]
  simp only [hz, lintegral_zero]

theorem volume_pastInterval {t : ℝ} {x : E3} (h : ‖x‖ ≤ t) :
    (volume : Measure (ℝ × E3)) (pastInterval t x) =
      ENNReal.ofReal (Real.pi / 24 * (t ^ 2 - ‖x‖ ^ 2) ^ 2) := by
  rw [Measure.volume_eq_prod]
  rcases h.eq_or_lt with h | h
  · rw [volume_lightlike t x h, h, sub_self]
    simp
  have hn := norm_nonneg x
  have ht : 0 < t := hn.trans_lt h
  have hd : 0 < t ^ 2 - ‖x‖ ^ 2 := by nlinarith
  have hτ : 0 < √(t ^ 2 - ‖x‖ ^ 2) := Real.sqrt_pos.2 hd
  have hτ2 : √(t ^ 2 - ‖x‖ ^ 2) ^ 2 = t ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt hd.le
  obtain ⟨u, hu, hx⟩ : ∃ u : E3, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
    rcases eq_or_ne x 0 with h0 | h0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h0]⟩
    · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
      · rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]
  have hg : 1 ≤ t / √(t ^ 2 - ‖x‖ ^ 2) := by
    rw [le_div_iff₀ hτ, one_mul]
    nlinarith
  have hgk : (t / √(t ^ 2 - ‖x‖ ^ 2)) ^ 2 - (‖x‖ / √(t ^ 2 - ‖x‖ ^ 2)) ^ 2 = 1 := by
    rw [div_pow, div_pow, hτ2, ← sub_div, div_self hd.ne']
  have hpre := boost_preimage hτ hn ht hτ2 hu
  rw [← hx] at hpre
  rw [← hpre, (measurePreserving_boost hg hgk hu).measure_preimage
    (measurableSet_pastInterval _ 0).nullMeasurableSet, volume_rest hτ.le]
  congr 2
  rw [show √(t ^ 2 - ‖x‖ ^ 2) ^ 4 = (√(t ^ 2 - ‖x‖ ^ 2) ^ 2) ^ 2 by ring, hτ2]

end PhysProof.Pregeometry.FourDimensionalInterval
