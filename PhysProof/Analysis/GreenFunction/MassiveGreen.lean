import Mathlib

/-! Massive Euclidean Green Function — The heat-kernel integral for the massive propagator in four dimensions, its size and decay, its finite total mass, and its spatial momentum form. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal RealInnerProductSpace

namespace PhysProof.MassiveGreen

section halfLine

theorem integral_Ioi_zero_of_hasDerivAt {F f : ℝ → ℝ} {l₀ l₁ : ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt F (f x) x) (h₀ : Tendsto F (𝓝[>] 0) (𝓝 l₀))
    (h₁ : Tendsto F atTop (𝓝 l₁)) (hf : ∀ x, 0 < x → 0 ≤ f x) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi 0, f x = l₁ - l₀ := by
  have hG : ∀ x, 0 < x → Function.update F 0 l₀ x = F x := fun x hx =>
    Function.update_of_ne hx.ne' _ _
  have hcont : ContinuousWithinAt (Function.update F 0 l₀) (Ici 0) 0 := by
    rw [continuousWithinAt_update_same, Ici_sdiff_left]
    exact h₀
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (Function.update F 0 l₀) (f x) x := by
    intro x hx
    refine (hd x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < x from hx)] with y hy
    exact hG y hy
  have hlim : Tendsto (Function.update F 0 l₀) atTop (𝓝 l₁) := by
    refine h₁.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact (hG y hy).symm
  have hint : IntegrableOn f (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun x hx => hf x hx) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim, Function.update_self]

theorem tendsto_div_atTop_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ => c / s) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc

theorem integral_inv_sq_mul_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹ * rexp (-(c / s))) (Ioi 0) ∧
      ∫ s in Ioi 0, (s ^ 2)⁻¹ * rexp (-(c / s)) = 1 / c := by
  have h := integral_Ioi_zero_of_hasDerivAt (F := fun s => rexp (-(c / s)) / c)
    (f := fun s => (s ^ 2)⁻¹ * rexp (-(c / s))) (l₀ := 0) (l₁ := 1 / c) ?_ ?_ ?_ ?_
  · simpa using h
  · intro x hx
    have h1 : HasDerivAt (fun s : ℝ => -(c / s)) (c / x ^ 2) x := by
      have h2 := ((hasDerivAt_inv hx.ne').const_mul c).neg
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      · field_simp
      · simp [div_eq_mul_inv]
    refine (h1.exp.div_const c).congr_deriv ?_
    field_simp
  · have h1 : Tendsto (fun s : ℝ => rexp (-(c / s))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_div_atTop_of_pos hc)
    simpa using h1.div_const c
  · have h1 : Tendsto (fun s : ℝ => -(c / s)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun s : ℝ => c / s) atTop
        (𝓝 0)).neg
    have h2 := (continuous_exp.tendsto 0).comp h1
    rw [exp_zero] at h2
    exact h2.div_const c
  · intro x hx
    positivity

end halfLine

section subordination

def gaussPrimitive (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, rexp (-1 * t ^ 2)

theorem hasDerivAt_gaussPrimitive (z : ℝ) :
    HasDerivAt gaussPrimitive (rexp (-1 * z ^ 2)) z :=
  ((by fun_prop : Continuous fun t : ℝ => rexp (-1 * t ^ 2)).integral_hasStrictDerivAt
    0 z).hasDerivAt

theorem tendsto_gaussPrimitive_atTop : Tendsto gaussPrimitive atTop (𝓝 (√π / 2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrable_exp_neg_mul_sq (one_pos : (0 : ℝ) < 1)).integrableOn tendsto_id
  rw [integral_gaussian_Ioi, div_one] at h
  exact h

theorem gaussPrimitive_neg (z : ℝ) : gaussPrimitive (-z) = -gaussPrimitive z := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := z)
    (fun t : ℝ => rexp (-1 * t ^ 2))
  simp only [even_two.neg_pow, neg_zero] at h
  unfold gaussPrimitive
  rw [h, intervalIntegral.integral_symm]

theorem tendsto_gaussPrimitive_atBot : Tendsto gaussPrimitive atBot (𝓝 (-(√π / 2))) := by
  have h := (tendsto_gaussPrimitive_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun z => ?_
  simp [gaussPrimitive_neg]

attribute [local irreducible] gaussPrimitive in
theorem subordination {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    IntegrableOn (fun s : ℝ => (√(4 * π * s))⁻¹ * rexp (-(a ^ 2 / (4 * s)) - ω ^ 2 * s)) (Ioi 0) ∧
      ∫ s in Ioi 0, (√(4 * π * s))⁻¹ * rexp (-(a ^ 2 / (4 * s)) - ω ^ 2 * s) =
        rexp (-(ω * a)) / (2 * ω) := by
  have hπ : 0 < √π := sqrt_pos.mpr pi_pos
  let F : ℝ → ℝ := fun s => (2 * √π * ω)⁻¹ *
    (rexp (ω * a) * gaussPrimitive (ω * √s + a / 2 * (√s)⁻¹) +
      rexp (-(ω * a)) * gaussPrimitive (ω * √s - a / 2 * (√s)⁻¹))
  have hsqrt0 : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsqrtinv : Tendsto (fun s : ℝ => a / 2 * (√s)⁻¹) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.mpr ⟨hsqrt0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sqrt_pos.mpr hs
  have hlin0 : Tendsto (fun s : ℝ => ω * √s) (𝓝[>] 0) (𝓝 0) := by
    simpa using hsqrt0.const_mul ω
  have hinvtop : Tendsto (fun s : ℝ => a / 2 * (√s)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul (a / 2)
  have hlintop : Tendsto (fun s : ℝ => ω * √s) atTop atTop :=
    tendsto_sqrt_atTop.const_mul_atTop hω
  have h := integral_Ioi_zero_of_hasDerivAt (F := F)
    (f := fun s => (√(4 * π * s))⁻¹ * rexp (-(a ^ 2 / (4 * s)) - ω ^ 2 * s))
    (l₀ := (2 * √π * ω)⁻¹ * (rexp (ω * a) * (√π / 2) + rexp (-(ω * a)) * (-(√π / 2))))
    (l₁ := (2 * √π * ω)⁻¹ * (rexp (ω * a) * (√π / 2) + rexp (-(ω * a)) * (√π / 2))) ?_ ?_ ?_ ?_
  · refine ⟨h.1, h.2.trans ?_⟩
    field_simp
    ring
  · intro s hs
    have hu : 0 < √s := sqrt_pos.mpr hs
    have hus : √s ^ 2 = s := sq_sqrt hs.le
    have d0 : HasDerivAt (fun s : ℝ => √s) (1 / (2 * √s)) s := hasDerivAt_sqrt hs.ne'
    have d1 : HasDerivAt (fun s : ℝ => (√s)⁻¹) (-(1 / (2 * √s)) / √s ^ 2) s := d0.inv hu.ne'
    have ip : HasDerivAt (fun s : ℝ => ω * √s + a / 2 * (√s)⁻¹)
        (ω * (1 / (2 * √s)) + a / 2 * (-(1 / (2 * √s)) / √s ^ 2)) s :=
      (d0.const_mul ω).add (d1.const_mul (a / 2))
    have im : HasDerivAt (fun s : ℝ => ω * √s - a / 2 * (√s)⁻¹)
        (ω * (1 / (2 * √s)) - a / 2 * (-(1 / (2 * √s)) / √s ^ 2)) s :=
      (d0.const_mul ω).sub (d1.const_mul (a / 2))
    have dp : HasDerivAt (fun s : ℝ => gaussPrimitive (ω * √s + a / 2 * (√s)⁻¹))
        (rexp (-1 * (ω * √s + a / 2 * (√s)⁻¹) ^ 2) *
          (ω * (1 / (2 * √s)) + a / 2 * (-(1 / (2 * √s)) / √s ^ 2))) s :=
      HasDerivAt.comp (h₂ := gaussPrimitive) (h := fun s : ℝ => ω * √s + a / 2 * (√s)⁻¹) s
        (hasDerivAt_gaussPrimitive _) ip
    have dm : HasDerivAt (fun s : ℝ => gaussPrimitive (ω * √s - a / 2 * (√s)⁻¹))
        (rexp (-1 * (ω * √s - a / 2 * (√s)⁻¹) ^ 2) *
          (ω * (1 / (2 * √s)) - a / 2 * (-(1 / (2 * √s)) / √s ^ 2))) s :=
      HasDerivAt.comp (h₂ := gaussPrimitive) (h := fun s : ℝ => ω * √s - a / 2 * (√s)⁻¹) s
        (hasDerivAt_gaussPrimitive _) im
    have hF : HasDerivAt F ((2 * √π * ω)⁻¹ *
        (rexp (ω * a) * (rexp (-1 * (ω * √s + a / 2 * (√s)⁻¹) ^ 2) *
            (ω * (1 / (2 * √s)) + a / 2 * (-(1 / (2 * √s)) / √s ^ 2))) +
          rexp (-(ω * a)) * (rexp (-1 * (ω * √s - a / 2 * (√s)⁻¹) ^ 2) *
            (ω * (1 / (2 * √s)) - a / 2 * (-(1 / (2 * √s)) / √s ^ 2))))) s :=
      ((dp.const_mul (rexp (ω * a))).add
        (dm.const_mul (rexp (-(ω * a))))).const_mul (2 * √π * ω)⁻¹
    refine hF.congr_deriv ?_
    have huv : √s * (√s)⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
    have hv2 : (√s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, hus]
    have hq : a ^ 2 / (4 * s) = a ^ 2 / 4 * s⁻¹ := by rw [← div_div, div_eq_mul_inv (a ^ 2 / 4)]
    have ep : rexp (ω * a) * rexp (-1 * (ω * √s + a / 2 * (√s)⁻¹) ^ 2) =
        rexp (-(a ^ 2 / (4 * s)) - ω ^ 2 * s) := by
      rw [← exp_add, hq]
      congr 1
      linear_combination (-ω ^ 2) * hus + (-(a ^ 2 / 4)) * hv2 + (-(ω * a)) * huv
    have em : rexp (-(ω * a)) * rexp (-1 * (ω * √s - a / 2 * (√s)⁻¹) ^ 2) =
        rexp (-(a ^ 2 / (4 * s)) - ω ^ 2 * s) := by
      rw [← exp_add, hq]
      congr 1
      linear_combination (-ω ^ 2) * hus + (-(a ^ 2 / 4)) * hv2 + (ω * a) * huv
    have hs4 : √(4 * π * s) = 2 * √π * √s := by
      rw [sqrt_mul (by positivity), sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [← mul_assoc (rexp (ω * a)), ← mul_assoc (rexp (-(ω * a))), ep, em, hs4]
    generalize rexp (-(a ^ 2 / (4 * s)) - ω ^ 2 * s) = e
    generalize √s = u at hu
    field_simp
    ring
  · have hp : Tendsto (fun s : ℝ => ω * √s + a / 2 * (√s)⁻¹) (𝓝[>] 0) atTop :=
      hlin0.add_atTop hsqrtinv
    have hm : Tendsto (fun s : ℝ => ω * √s - a / 2 * (√s)⁻¹) (𝓝[>] 0) atBot := by
      simp only [sub_eq_add_neg]
      exact hlin0.add_atBot (tendsto_neg_atTop_atBot.comp hsqrtinv)
    exact (((tendsto_gaussPrimitive_atTop.comp hp).const_mul _).add
      ((tendsto_gaussPrimitive_atBot.comp hm).const_mul _)).const_mul _
  · have hp : Tendsto (fun s : ℝ => ω * √s + a / 2 * (√s)⁻¹) atTop atTop :=
      hlintop.atTop_add hinvtop
    have hm : Tendsto (fun s : ℝ => ω * √s - a / 2 * (√s)⁻¹) atTop atTop := by
      simpa only [sub_eq_add_neg] using hlintop.atTop_add hinvtop.neg
    exact (((tendsto_gaussPrimitive_atTop.comp hp).const_mul _).add
      ((tendsto_gaussPrimitive_atTop.comp hm).const_mul _)).const_mul _
  · intro s _
    positivity

end subordination

section green

def heatWeight (m q s : ℝ) : ℝ := ((4 * π * s) ^ 2)⁻¹ * rexp (-(q / (4 * s)) - m ^ 2 * s)

def green (m q : ℝ) : ℝ := ∫ s in Ioi 0, heatWeight m q s

variable {m : ℝ}

theorem heatWeight_nonneg (m q s : ℝ) : 0 ≤ heatWeight m q s := by
  unfold heatWeight
  positivity

theorem measurable_heatWeight (m : ℝ) : Measurable fun x : ℝ × ℝ => heatWeight m x.1 x.2 := by
  unfold heatWeight
  fun_prop

theorem green_nonneg (m q : ℝ) : 0 ≤ green m q :=
  integral_nonneg fun s => heatWeight_nonneg m q s

theorem measurable_green (m : ℝ) : Measurable (green m) :=
  ((measurable_heatWeight m).stronglyMeasurable.integral_prod_right).measurable

theorem heatWeight_le (hm : 0 ≤ m) {q v t s : ℝ} (ht : 0 ≤ t) (hq : v ^ 2 + t ^ 2 ≤ q)
    (hs : 0 < s) :
    heatWeight m q s ≤
      rexp (-(m * t)) * (16 * π ^ 2)⁻¹ * ((s ^ 2)⁻¹ * rexp (-(v ^ 2 / 4 / s))) := by
  have h1 : -(q / (4 * s)) - m ^ 2 * s ≤ -(m * t) + -(v ^ 2 / 4 / s) := by
    have h2 : (v ^ 2 + t ^ 2) / (4 * s) ≤ q / (4 * s) :=
      div_le_div_of_nonneg_right hq (by positivity)
    have h3 : m * t ≤ t ^ 2 / (4 * s) + m ^ 2 * s := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t - 2 * m * s)]
    have h4 : (v ^ 2 + t ^ 2) / (4 * s) = v ^ 2 / 4 / s + t ^ 2 / (4 * s) := by
      field_simp
    linarith
  calc heatWeight m q s
      ≤ ((4 * π * s) ^ 2)⁻¹ * rexp (-(m * t) + -(v ^ 2 / 4 / s)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr h1) (by positivity)
    _ = _ := by
        rw [exp_add]
        field_simp
        ring

theorem integrableOn_heatWeight (hm : 0 ≤ m) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (heatWeight m q) (Ioi 0) := by
  have hv : 0 < √q := sqrt_pos.mpr hq
  have hi := (integral_inv_sq_mul_exp (c := √q ^ 2 / 4) (by positivity)).1.const_mul
    (rexp (-(m * 0)) * (16 * π ^ 2)⁻¹)
  refine Integrable.mono' hi
    (((measurable_heatWeight m).comp measurable_prodMk_left).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_of_nonneg (heatWeight_nonneg m q s)]
  exact heatWeight_le hm le_rfl (by rw [sq_sqrt hq.le]; simp) hs

theorem green_le (hm : 0 ≤ m) {q v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) (hq : v ^ 2 + t ^ 2 ≤ q) :
    green m q ≤ rexp (-(m * t)) / (4 * π ^ 2 * v ^ 2) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  obtain ⟨h1, h2⟩ := integral_inv_sq_mul_exp (c := v ^ 2 / 4) (by positivity)
  calc green m q
      ≤ ∫ s in Ioi 0, rexp (-(m * t)) * (16 * π ^ 2)⁻¹ *
          ((s ^ 2)⁻¹ * rexp (-(v ^ 2 / 4 / s))) :=
        setIntegral_mono_on (integrableOn_heatWeight hm hq0) (h1.const_mul _) measurableSet_Ioi
          fun s hs => heatWeight_le hm ht hq hs
    _ = _ := by
        rw [integral_const_mul, h2]
        field_simp
        ring

theorem green_pos (hm : 0 ≤ m) {q : ℝ} (hq : 0 < q) : 0 < green m q := by
  unfold green
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun s => heatWeight_nonneg m q s) (integrableOn_heatWeight hm hq)]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (heatWeight m q) ∩ Ioi 0 := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    refine ⟨ne_of_gt ?_, hs⟩
    unfold heatWeight
    positivity
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp

theorem tendsto_green_atTop (hm : 0 ≤ m) : Tendsto (green m) atTop (𝓝 0) := by
  have h : Tendsto (fun q : ℝ => (4 * π ^ 2)⁻¹ * q⁻¹) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((4 * π ^ 2)⁻¹)
    rwa [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun q => green_nonneg m q) ?_ h
  filter_upwards [eventually_gt_atTop 0] with q hq
  refine (green_le hm (sqrt_pos.mpr hq) le_rfl (by rw [sq_sqrt hq.le]; simp)).trans_eq ?_
  rw [sq_sqrt hq.le, mul_zero, neg_zero, exp_zero, one_div, mul_inv]

theorem ofReal_green_le (m q : ℝ) :
    ENNReal.ofReal (green m q) ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (heatWeight m q s) := by
  by_cases h : IntegrableOn (heatWeight m q) (Ioi 0)
  · exact (ofReal_integral_eq_lintegral_ofReal h
      (Eventually.of_forall fun s => heatWeight_nonneg m q s)).le
  · rw [green, integral_undef h, ENNReal.ofReal_zero]
    exact zero_le

theorem lintegral_heatWeight {s : ℝ} (hs : 0 < s) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 4), ENNReal.ofReal (heatWeight m (‖x‖ ^ 2) s) =
      ENNReal.ofReal (rexp (-m ^ 2 * s)) := by
  have hb : 0 < (4 * s)⁻¹ := by positivity
  have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 4)) hb
  rw [finrank_euclideanSpace_fin, show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num,
    rpow_natCast, div_inv_eq_mul] at hI
  have hint : Integrable fun x : EuclideanSpace ℝ (Fin 4) => rexp (-(4 * s)⁻¹ * ‖x‖ ^ 2) := by
    by_contra h
    rw [integral_undef h] at hI
    have : (0 : ℝ) < (π * (4 * s)) ^ 2 := by positivity
    exact this.ne hI
  have hform : ∀ x : EuclideanSpace ℝ (Fin 4), heatWeight m (‖x‖ ^ 2) s =
      ((4 * π * s) ^ 2)⁻¹ * rexp (-m ^ 2 * s) * rexp (-(4 * s)⁻¹ * ‖x‖ ^ 2) := by
    intro x
    have he : rexp (-(‖x‖ ^ 2 / (4 * s)) - m ^ 2 * s) =
        rexp (-m ^ 2 * s) * rexp (-(4 * s)⁻¹ * ‖x‖ ^ 2) := by
      rw [← exp_add]
      congr 1
      rw [div_eq_mul_inv]
      ring
    rw [heatWeight, he]
    ring
  simp only [hform]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (Eventually.of_forall fun x => by positivity), integral_const_mul, hI]
  congr 1
  field_simp

theorem lintegral_green_lt_top (hm : 0 < m) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 4), ENNReal.ofReal (green m (‖x‖ ^ 2)) < ∞ := by
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin 4) × ℝ =>
      ENNReal.ofReal (heatWeight m (‖z.1‖ ^ 2) z.2) :=
    ((measurable_heatWeight m).comp (by fun_prop :
      Measurable fun z : EuclideanSpace ℝ (Fin 4) × ℝ => (‖z.1‖ ^ 2, z.2))).ennreal_ofReal
  have hexp : IntegrableOn (fun s : ℝ => rexp (-m ^ 2 * s)) (Ioi 0) := by
    have h := exp_neg_integrableOn_Ioi 0 (show 0 < m ^ 2 by positivity)
    simpa only [neg_mul] using h
  calc ∫⁻ x : EuclideanSpace ℝ (Fin 4), ENNReal.ofReal (green m (‖x‖ ^ 2))
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin 4), ∫⁻ s in Ioi 0,
          ENNReal.ofReal (heatWeight m (‖x‖ ^ 2) s) := lintegral_mono fun x => ofReal_green_le _ _
    _ = ∫⁻ s in Ioi 0, ∫⁻ x : EuclideanSpace ℝ (Fin 4),
          ENNReal.ofReal (heatWeight m (‖x‖ ^ 2) s) := lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ s in Ioi 0, ENNReal.ofReal (rexp (-m ^ 2 * s)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun s hs => lintegral_heatWeight hs
    _ < ∞ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hexp
          (Eventually.of_forall fun s => (exp_pos _).le)]
        exact ENNReal.ofReal_lt_top

end green

section momentum

abbrev Momentum := EuclideanSpace ℝ (Fin 3)

variable {m : ℝ}

def energy (m : ℝ) (p : Momentum) : ℝ := √(‖p‖ ^ 2 + m ^ 2)

theorem energy_pos (hm : 0 < m) (p : Momentum) : 0 < energy m p := by
  unfold energy
  positivity

theorem energy_sq (p : Momentum) : energy m p ^ 2 = ‖p‖ ^ 2 + m ^ 2 :=
  sq_sqrt (by positivity)

theorem continuous_energy (m : ℝ) : Continuous (energy m) := by
  unfold energy
  fun_prop

def mixed (m a : ℝ) (y : Momentum) (s : ℝ) (p : Momentum) : ℂ :=
  (((√(4 * π * s))⁻¹ * rexp (-(a ^ 2 / (4 * s)) - energy m p ^ 2 * s) * ((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ⟪y, p⟫)

theorem measurable_mixed (m a : ℝ) (y : Momentum) :
    Measurable fun z : ℝ × Momentum => mixed m a y z.1 z.2 := by
  have h := (continuous_energy m).measurable
  unfold mixed
  refine Measurable.mul ?_ (by fun_prop)
  refine Complex.measurable_ofReal.comp ?_
  fun_prop

theorem norm_mixed (m a : ℝ) (y : Momentum) (s : ℝ) (p : Momentum) :
    ‖mixed m a y s p‖ =
      (√(4 * π * s))⁻¹ * rexp (-(a ^ 2 / (4 * s)) - energy m p ^ 2 * s) * ((2 * π) ^ 3)⁻¹ := by
  unfold mixed
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    norm_of_nonneg (by positivity)]

theorem sqrt_factor {s : ℝ} (hs : 0 < s) :
    (√(4 * π * s))⁻¹ * ((2 * π) ^ 3)⁻¹ * (π / s) ^ ((3 : ℝ) / 2) = ((4 * π * s) ^ 2)⁻¹ := by
  have hr : 0 < √(4 * π * s) := sqrt_pos.mpr (by positivity)
  have hr2 : √(4 * π * s) ^ 2 = 4 * π * s := sq_sqrt (by positivity)
  have h1 : √(π / s) = √(4 * π * s) / (2 * s) := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, hr2]
    field_simp
    ring
  have h2 : (π / s) ^ ((3 : ℝ) / 2) = √(π / s) ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity)]
    norm_num
  rw [h2, h1, div_pow, show √(4 * π * s) ^ 3 = √(4 * π * s) * (4 * π * s) by
    rw [pow_succ, hr2]
    ring]
  field_simp
  ring

theorem integral_mixed_momentum (a : ℝ) (y : Momentum) {s : ℝ} (hs : 0 < s) :
    ∫ p, mixed m a y s p = (heatWeight m (a ^ 2 + ‖y‖ ^ 2) s : ℂ) := by
  have hI := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Momentum)
    (b := (s : ℂ)) (by simpa using hs) Complex.I y
  rw [finrank_euclideanSpace_fin] at hI
  have hform : ∀ p : Momentum, mixed m a y s p =
      (((√(4 * π * s))⁻¹ * ((2 * π) ^ 3)⁻¹ * rexp (-(a ^ 2 / (4 * s)) - m ^ 2 * s) : ℝ) : ℂ) *
        Complex.exp (-(s : ℂ) * ‖p‖ ^ 2 + Complex.I * ⟪y, p⟫) := by
    intro p
    have he : rexp (-(a ^ 2 / (4 * s)) - energy m p ^ 2 * s) =
        rexp (-(a ^ 2 / (4 * s)) - m ^ 2 * s) * rexp (-s * ‖p‖ ^ 2) := by
      rw [← exp_add, energy_sq]
      congr 1
      ring
    rw [mixed, he, Complex.exp_add]
    push_cast
    ring
  have hpow : ((π : ℂ) / (s : ℂ)) ^ (((3 : ℕ) : ℂ) / 2) = (((π / s) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hexp : Complex.exp (Complex.I ^ 2 * ‖y‖ ^ 2 / (4 * (s : ℂ))) =
      ((rexp (-(‖y‖ ^ 2 / (4 * s))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.I_sq]
    congr 1
    push_cast
    ring
  simp only [hform]
  rw [integral_const_mul, hI, hpow, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [heatWeight, ← sqrt_factor hs, show -((a ^ 2 + ‖y‖ ^ 2) / (4 * s)) - m ^ 2 * s =
    (-(a ^ 2 / (4 * s)) - m ^ 2 * s) + -(‖y‖ ^ 2 / (4 * s)) by ring, exp_add]
  ring

theorem integral_mixed_scale (hm : 0 < m) {a : ℝ} (ha : 0 < a) (y p : Momentum) :
    ∫ s in Ioi 0, mixed m a y s p =
      ((rexp (-(energy m p * a)) / (2 * energy m p) * ((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ⟪y, p⟫) := by
  unfold mixed
  rw [integral_mul_const, integral_complex_ofReal, integral_mul_const,
    (subordination ha (energy_pos hm p)).2]

theorem integral_norm_mixed (a : ℝ) (y : Momentum) {s : ℝ} (hs : 0 < s) :
    ∫ p, ‖mixed m a y s p‖ = heatWeight m (a ^ 2) s := by
  have h := integral_mixed_momentum (m := m) a 0 hs
  have h0 : ∀ p, mixed m a 0 s p = ((‖mixed m a y s p‖ : ℝ) : ℂ) := by
    intro p
    rw [norm_mixed, mixed, inner_zero_left]
    simp
  simp only [h0] at h
  rw [integral_complex_ofReal] at h
  simpa using Complex.ofReal_injective h

theorem integrable_mixed_momentum (a : ℝ) (y : Momentum) {s : ℝ} (hs : 0 < s) :
    Integrable (mixed m a y s) := by
  have h := integral_norm_mixed (m := m) a y hs
  have hpos : 0 < heatWeight m (a ^ 2) s := by
    unfold heatWeight
    positivity
  have hn : Integrable fun p => ‖mixed m a y s p‖ := by
    by_contra hc
    rw [integral_undef hc] at h
    exact hpos.ne h
  exact (integrable_norm_iff
    ((measurable_mixed m a y).comp measurable_prodMk_left).aestronglyMeasurable).mp hn

theorem integrable_mixed (hm : 0 < m) {a : ℝ} (ha : 0 < a) (y : Momentum) :
    Integrable (fun z : ℝ × Momentum => mixed m a y z.1 z.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  rw [integrable_prod_iff (measurable_mixed m a y).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact integrable_mixed_momentum a y hs
  · refine (integrableOn_heatWeight hm.le (show 0 < a ^ 2 by positivity)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (integral_norm_mixed a y hs).symm

def momentumWeight (m : ℝ) (p : Momentum) : ℝ := (2 * energy m p)⁻¹ * ((2 * π) ^ 3)⁻¹

theorem green_eq_momentum (hm : 0 < m) {a : ℝ} (ha : 0 < a) (y : Momentum) :
    Integrable (fun p => ((momentumWeight m p * rexp (-(energy m p * a)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ⟪y, p⟫)) ∧
      (green m (a ^ 2 + ‖y‖ ^ 2) : ℂ) =
        ∫ p, ((momentumWeight m p * rexp (-(energy m p * a)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ⟪y, p⟫) := by
  have hI := integrable_mixed hm ha y
  have hform : ∀ p, ∫ s in Ioi 0, mixed m a y s p =
      ((momentumWeight m p * rexp (-(energy m p * a)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ⟪y, p⟫) := by
    intro p
    rw [integral_mixed_scale hm ha]
    congr 2
    unfold momentumWeight
    ring
  constructor
  · exact hI.integral_prod_right.congr (Eventually.of_forall hform)
  · calc (green m (a ^ 2 + ‖y‖ ^ 2) : ℂ)
        = ∫ s in Ioi 0, (heatWeight m (a ^ 2 + ‖y‖ ^ 2) s : ℂ) := integral_complex_ofReal.symm
      _ = ∫ s in Ioi 0, ∫ p, mixed m a y s p :=
          setIntegral_congr_fun measurableSet_Ioi fun s hs => (integral_mixed_momentum a y hs).symm
      _ = ∫ p, ∫ s in Ioi 0, mixed m a y s p := integral_integral_swap hI
      _ = _ := integral_congr_ae (Eventually.of_forall hform)

end momentum

attribute [irreducible] green

end PhysProof.MassiveGreen
