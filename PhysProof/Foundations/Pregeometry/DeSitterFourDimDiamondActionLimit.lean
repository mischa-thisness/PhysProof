import PhysProof.Foundations.Pregeometry.FlatFourDimDiamondActionLimit
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalCurvatureLimit

/-! 4D de Sitter Diamond Action Limit — (√ρ)⁻¹-scaled mean 4D BD action on curved 4D de Sitter diamonds tends to (1/2)∫R dV + A_waist as ρ → ∞; mean on de Sitter diamonds only, single sets and general spacetimes stay open. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.PoissonSpatial
open PhysProof.Pregeometry.DeSitterFourDimensional
open PhysProof.Pregeometry.FlatFourDimDiamondActionLimit
open PhysProof.MyrheimMeyer4DSprinkling
open PhysProof.MyrheimMeyer4DPoissonConsistency
open PhysProof.SpacetimePointDictionary

namespace PhysProof.Pregeometry.DeSitterFourDimDiamondActionLimit

section Definitions

def scaledMeanAction4DOn (μ : Measure Event4) [IsFiniteMeasure μ] [NeZero μ] (ρ : ℝ≥0) : ℝ :=
  if (ρ : ℝ) = 0 then 0
  else (Real.sqrt (ρ : ℝ))⁻¹ * ∫ s, sprinkledAction4d s ∂finiteVolumeLaw ρ μ

def unnormalizedAction4d (S : Finset Event4) : ℝ :=
  (S.card : ℝ) - causalSetIntervalCount4 0 S + 9 * causalSetIntervalCount4 1 S -
    16 * causalSetIntervalCount4 2 S + 8 * causalSetIntervalCount4 3 S

def scaledUnnormalizedMeanAction4DOn (μ : Measure Event4) [IsFiniteMeasure μ] [NeZero μ]
    (ρ : ℝ≥0) : ℝ :=
  if (ρ : ℝ) = 0 then 0
  else (Real.sqrt (ρ : ℝ))⁻¹ *
    ∫ s, unnormalizedAction4d (sprinkledFinset4 s) ∂finiteVolumeLaw ρ μ

def deSitter4DiamondInvariant (p q : Event4) : ℝ :=
  ((q.1 - p.1) ^ 2 - ‖q.2 - p.2‖ ^ 2) / (4 * p.1 * q.1)

def deSitter4DiamondWaistArea (H : ℝ) (p q : Event4) : ℝ :=
  let σ := deSitter4DiamondInvariant p q
  (4 * Real.pi / H ^ 2) * (σ / (1 + σ))

def causalDiamondWaist (p q : Event4) : Set Event4 :=
  {z : Event4 | ‖z.2 - p.2‖ = z.1 - p.1 ∧ ‖q.2 - z.2‖ = q.1 - z.1}

def deSitter4UprightWaistMetricArea (H p₀ q₀ : ℝ) (c : Space3) : ℝ :=
  4 * Real.pi * deSitter4Metric H (event4ToCoordinates ((p₀ + q₀) / 2, c)) 1 1 *
    ((q₀ - p₀) / 2) ^ 2

def deSitter4CentralProperDuration (H p₀ q₀ : ℝ) : ℝ :=
  ∫ t in p₀..q₀, Real.sqrt (-(deSitter4Metric H (event4ToCoordinates (t, (0 : Space3))) 0 0))

def deSitter4UprightPast (H τ : ℝ) : Event4 := (-Real.exp (H * τ), 0)

def deSitter4UprightFuture (H τ : ℝ) : Event4 := (-Real.exp (-(H * τ)), 0)

theorem deSitter4UprightFuture_neg (H τ : ℝ) : (deSitter4UprightFuture H τ).1 < 0 :=
  neg_lt_zero.mpr (Real.exp_pos _)

theorem deSitter4UprightPast_mem_chronologicalPast {H τ : ℝ} (hH : 0 < H) (hτ : 0 < τ) :
    deSitter4UprightPast H τ ∈ chronologicalPast (deSitter4UprightFuture H τ) := by
  change ‖(0 : Space3) - 0‖ < -Real.exp (-(H * τ)) - (-Real.exp (H * τ))
  rw [sub_self, norm_zero]
  have hlt : -(H * τ) < H * τ := by nlinarith
  linarith [Real.exp_lt_exp.mpr hlt]

end Definitions

private theorem ds4_abs_log_le_two_div_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.log x| ≤ 2 / Real.sqrt x ∧ 0 < Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  refine ⟨?_, hsx⟩
  rw [abs_of_nonpos hlog_np]
  have h1 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hsx)
  have h2 : -Real.log x = 2 * Real.log (1 / Real.sqrt x) := by
    rw [one_div, Real.log_inv, Real.log_sqrt hx0.le]
    ring
  linarith [show 2 * (1 / Real.sqrt x) = 2 / Real.sqrt x by ring]

private theorem ds4_abs_log_le_four_div_fourth_root {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.log x| ≤ 4 / Real.sqrt (Real.sqrt x) ∧ 0 < Real.sqrt (Real.sqrt x) := by
  let y : ℝ := Real.sqrt (Real.sqrt x)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hy : 0 < y := Real.sqrt_pos.mpr hsx
  have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  refine ⟨?_, hy⟩
  rw [abs_of_nonpos hlog_np]
  have h1 : Real.log (1 / y) ≤ 1 / y - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hy)
  have h2 : -Real.log x = 4 * Real.log (1 / y) := by
    simp only [y]
    rw [one_div, Real.log_inv, Real.log_sqrt hsx.le, Real.log_sqrt hx0.le]
    ring
  linarith [show 4 * (1 / y) = 4 / y by ring]

private theorem ds4_sqrt_mul_log_sq_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.sqrt x * (Real.log x) ^ 2 ≤ 16 := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hy : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsx
  have hlog := (ds4_abs_log_le_four_div_fourth_root hx0 hx1).1
  have hsq : (Real.log x) ^ 2 ≤ (4 / Real.sqrt (Real.sqrt x)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (Real.log x)) hlog 2
    simpa only [sq_abs] using h
  have hmul := mul_le_mul_of_nonneg_left hsq hsx.le
  have hsimp : Real.sqrt x * (4 / Real.sqrt (Real.sqrt x)) ^ 2 = 16 := by
    rw [div_pow, Real.sq_sqrt hsx.le]
    field_simp [hsx.ne']
    norm_num
  linarith

private theorem ds4_tendsto_integral_Ioo_left {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hint : IntegrableOn f (Ioo (0 : ℝ) a)) :
    Tendsto (fun ε : ℝ => ∫ r in ε..a, f r) (𝓝[>] 0) (𝓝 (∫ r in Ioo (0 : ℝ) a, f r)) := by
  have h1 : Tendsto (fun ε : ℝ => ∫ r in Ioo (0 : ℝ) a, (Ioc ε a).indicator f r) (𝓝[>] 0)
      (𝓝 (∫ r in Ioo (0 : ℝ) a, f r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖f r‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun ε => hint.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun r =>
        norm_indicator_le_norm_self f r
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr.1] with ε hε
      rw [indicator_of_mem (show r ∈ Ioc ε a from ⟨hε.2, hr.2.le⟩)]
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
  rw [intervalIntegral.integral_of_le hε.2.le, setIntegral_indicator measurableSet_Ioc]
  have heq : Ioo (0 : ℝ) a ∩ Ioc ε a = Ioo ε a := by
    ext r
    simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hε.1.trans h1, h2⟩, h1, h2.le⟩
  rw [heq, integral_Ioc_eq_integral_Ioo]

private theorem ds4_integrableOn_inv_sqrt {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => if 0 < r ∧ 0 < Real.sqrt r then (Real.sqrt r)⁻¹ else 0)
      (Ioo (0 : ℝ) a) := by
  refine (?_ : IntegrableOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioo (0 : ℝ) a)).congr_fun
    (fun r hr => (ite_eq_left (⟨hr.1, Real.sqrt_pos.mpr hr.1⟩ : 0 < r ∧ 0 < Real.sqrt r)).symm)
    measurableSet_Ioo
  have h1 : IntegrableOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioc (0 : ℝ) a) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (I := 2 * Real.sqrt a) (a := fun n : ℕ => a / ((n : ℝ) + 2)) (l := atTop) ?_ ?_ ?_
    · intro n
      have han : 0 < a / ((n : ℝ) + 2) := by positivity
      have hcont : ContinuousOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Icc (a / ((n : ℝ) + 2)) a) :=
        Real.continuous_sqrt.continuousOn.inv₀ fun r hr =>
          (Real.sqrt_pos.mpr (han.trans_le hr.1)).ne'
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · refine Eventually.of_forall fun n => ?_
      have han : 0 < a / ((n : ℝ) + 2) := by positivity
      have hle : a / ((n : ℝ) + 2) ≤ a := div_le_self ha.le (by linarith)
      have hder : ∀ r ∈ uIcc (a / ((n : ℝ) + 2)) a,
          HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (Real.sqrt r)⁻¹ r := by
        intro r hr
        rw [uIcc_of_le hle] at hr
        have hr0 : 0 < r := han.trans_le hr.1
        have hd := ((hasDerivAt_id r).sqrt hr0.ne').const_mul 2
        refine hd.congr_deriv ?_
        have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
        simp only [id_eq]
        field_simp [hsr]
      have hcont : ContinuousOn (fun r : ℝ => (Real.sqrt r)⁻¹) (uIcc (a / ((n : ℝ) + 2)) a) := by
        rw [uIcc_of_le hle]
        exact Real.continuous_sqrt.continuousOn.inv₀ fun r hr =>
          (Real.sqrt_pos.mpr (han.trans_le hr.1)).ne'
      have heq : ∫ r in Ioc (a / ((n : ℝ) + 2)) a, ‖(Real.sqrt r)⁻¹‖ =
          ∫ r in (a / ((n : ℝ) + 2))..a, (Real.sqrt r)⁻¹ := by
        rw [intervalIntegral.integral_of_le hle]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg r))]
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
      have hnn : 0 ≤ 2 * Real.sqrt (a / ((n : ℝ) + 2)) := by positivity
      linarith
  exact h1.mono_set Ioo_subset_Ioc_self

private theorem ds4_integral_Ioo_inv_sqrt {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioo (0 : ℝ) a, (if 0 < r ∧ 0 < Real.sqrt r then (Real.sqrt r)⁻¹ else 0) =
      2 * Real.sqrt a := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr =>
    ite_eq_left ⟨hr.1, Real.sqrt_pos.mpr hr.1⟩]
  have hint : IntegrableOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioo (0 : ℝ) a) :=
    (ds4_integrableOn_inv_sqrt ha).congr_fun
      (fun r hr => ite_eq_left ⟨hr.1, Real.sqrt_pos.mpr hr.1⟩) measurableSet_Ioo
  have hlim1 := ds4_tendsto_integral_Ioo_left ha hint
  have hlim2 : Tendsto (fun ε : ℝ => 2 * Real.sqrt a - 2 * Real.sqrt ε) (𝓝[>] 0)
      (𝓝 (2 * Real.sqrt a)) := by
    have h0 : Tendsto (fun ε : ℝ => 2 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => 2 * Real.sqrt ε) := continuous_const.mul Real.continuous_sqrt
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have heq : (fun ε : ℝ => ∫ r in ε..a, (Real.sqrt r)⁻¹) =ᶠ[𝓝[>] 0]
      fun ε => 2 * Real.sqrt a - 2 * Real.sqrt ε := by
    filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
    have hder : ∀ r ∈ uIcc ε a, HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (Real.sqrt r)⁻¹ r := by
      intro r hr
      rw [uIcc_of_le hε.2.le] at hr
      have hr0 : 0 < r := hε.1.trans_le hr.1
      refine (((hasDerivAt_id r).sqrt hr0.ne').const_mul 2).congr_deriv ?_
      have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
      simp only [id_eq]
      field_simp [hsr]
    have hcont : ContinuousOn (fun r : ℝ => (Real.sqrt r)⁻¹) (uIcc ε a) := by
      rw [uIcc_of_le hε.2.le]
      exact Real.continuous_sqrt.continuousOn.inv₀ fun r hr =>
        (Real.sqrt_pos.mpr (hε.1.trans_le hr.1)).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

private theorem ds4_integral_Ioo_sqrt {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioo (0 : ℝ) a, (if 0 ≤ r then Real.sqrt r else 0) = 2 / 3 * (a * Real.sqrt a) := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr => ite_eq_left hr.1.le]
  have hint : IntegrableOn Real.sqrt (Ioo (0 : ℝ) a) :=
    (Real.continuous_sqrt.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hlim1 := ds4_tendsto_integral_Ioo_left ha hint
  have hlim2 : Tendsto (fun ε : ℝ => 2 / 3 * (a * Real.sqrt a) - 2 / 3 * (ε * Real.sqrt ε))
      (𝓝[>] 0) (𝓝 (2 / 3 * (a * Real.sqrt a))) := by
    have h0 : Tendsto (fun ε : ℝ => 2 / 3 * (ε * Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => 2 / 3 * (ε * Real.sqrt ε)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have heq : (fun ε : ℝ => ∫ r in ε..a, Real.sqrt r) =ᶠ[𝓝[>] 0]
      fun ε => 2 / 3 * (a * Real.sqrt a) - 2 / 3 * (ε * Real.sqrt ε) := by
    filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
    have hder : ∀ r ∈ uIcc ε a,
        HasDerivAt (fun t : ℝ => 2 / 3 * (t * Real.sqrt t)) (Real.sqrt r) r := by
      intro r hr
      rw [uIcc_of_le hε.2.le] at hr
      have hr0 : 0 < r := hε.1.trans_le hr.1
      have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
      have hd := ((hasDerivAt_id r).mul ((hasDerivAt_id r).sqrt hr0.ne')).const_mul (2 / 3 : ℝ)
      refine hd.congr_deriv ?_
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
      simp only [id_eq]
      field_simp [hsr]
      nlinarith
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Real.continuous_sqrt.intervalIntegrable ε a)
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

private theorem ds4_integrableOn_log {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IntegrableOn (fun r : ℝ => if 0 < r then Real.log r else 0) (Ioo (0 : ℝ) a) := by
  refine (?_ : IntegrableOn Real.log (Ioo (0 : ℝ) a)).congr_fun
    (fun r hr => (ite_eq_left hr.1).symm) measurableSet_Ioo
  have hinv : IntegrableOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioo (0 : ℝ) a) :=
    (ds4_integrableOn_inv_sqrt ha).congr_fun
      (fun r hr => ite_eq_left ⟨hr.1, Real.sqrt_pos.mpr hr.1⟩) measurableSet_Ioo
  refine (hinv.const_mul 2).mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  have h := (ds4_abs_log_le_two_div_sqrt hr.1 (hr.2.le.trans ha1)).1
  rw [div_eq_mul_inv] at h
  exact h

private theorem ds4_integral_Ioo_log {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ r in Ioo (0 : ℝ) a, (if 0 < r then Real.log r else 0) = a * Real.log a - a := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr => ite_eq_left hr.1]
  have hint : IntegrableOn Real.log (Ioo (0 : ℝ) a) :=
    (ds4_integrableOn_log ha ha1).congr_fun (fun r hr => ite_eq_left hr.1) measurableSet_Ioo
  have hlim1 := ds4_tendsto_integral_Ioo_left ha hint
  have hlim2 : Tendsto (fun ε : ℝ => (a * Real.log a - a) - (ε * Real.log ε - ε))
      (𝓝[>] 0) (𝓝 (a * Real.log a - a)) := by
    have h0 : Tendsto (fun ε : ℝ => ε * Real.log ε - ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => ε * Real.log ε - ε) :=
        Real.continuous_mul_log.sub continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have heq : (fun ε : ℝ => ∫ r in ε..a, Real.log r) =ᶠ[𝓝[>] 0]
      fun ε => (a * Real.log a - a) - (ε * Real.log ε - ε) := by
    filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
    have hder : ∀ r ∈ uIcc ε a, HasDerivAt (fun t : ℝ => t * Real.log t - t) (Real.log r) r := by
      intro r hr
      rw [uIcc_of_le hε.2.le] at hr
      have hr0 : 0 < r := hε.1.trans_le hr.1
      have hd := ((hasDerivAt_id r).mul (Real.hasDerivAt_log hr0.ne')).sub (hasDerivAt_id r)
      refine hd.congr_deriv ?_
      simp only [id_eq]
      field_simp [hr0.ne']
      ring
    have hcont : ContinuousOn Real.log (uIcc ε a) := by
      rw [uIcc_of_le hε.2.le]
      exact Real.continuousOn_log.mono fun r hr => (hε.1.trans_le hr.1).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

private theorem ds4_g_core_nonneg {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) :
    0 ≤ q - p ^ 2 / q + 2 * p * Real.log (p / q) := by
  have hq0 : 0 < q := hp0.trans_le hpq
  let x : ℝ := q / p
  have hx1 : 1 ≤ x := (one_le_div hp0).mpr hpq
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hmono : ∀ t ∈ Icc (1 : ℝ) x, HasDerivAt (fun u : ℝ => u - u⁻¹ - 2 * Real.log u)
      ((1 - t⁻¹) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hd := ((hasDerivAt_id t).sub (hasDerivAt_inv ht0.ne')).sub
      ((Real.hasDerivAt_log ht0.ne').const_mul 2)
    refine hd.congr_deriv ?_
    field_simp [ht0.ne']
    ring
  have hnonneg_x : 0 ≤ x - x⁻¹ - 2 * Real.log x := by
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
      (by
        refine ((continuousOn_id.sub (continuousOn_inv₀.mono fun t (ht : t ∈ Icc (1 : ℝ) x) =>
          (zero_lt_one.trans_le ht.1).ne')).sub
          (continuousOn_const.mul (Real.continuousOn_log.mono fun t (ht : t ∈ Icc (1 : ℝ) x) =>
            (zero_lt_one.trans_le ht.1).ne'))))
      (fun t ht => (hmono t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hmono t (interior_subset ht)).deriv]
        exact sq_nonneg _)
    have h0 := hm ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
    simpa only [inv_one, sub_self, Real.log_one, mul_zero, sub_zero] using h0
  have hfac : q - p ^ 2 / q + 2 * p * Real.log (p / q) = p * (x - x⁻¹ - 2 * Real.log x) := by
    have hinv : p / q = x⁻¹ := by simp only [x, inv_div]
    rw [hinv, Real.log_inv]
    simp only [x]
    field_simp [hp0.ne', hq0.ne']
    ring
  rw [hfac]
  exact mul_nonneg hp0.le hnonneg_x

private theorem ds4_g_tilde_bounds {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    (0 ≤ 4 * Real.pi / (1 - p) ^ 4 * (q - p ^ 2 / q + 2 * p * Real.log (p / q)) ∧
    4 * Real.pi / (1 - p) ^ 4 * (q - p ^ 2 / q + 2 * p * Real.log (p / q)) ≤
      4 * Real.pi * q / (1 - q) ^ 4) ∧ p < 1 := by
  have hq0 : 0 < q := hp0.trans hpq
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hcore_nn := ds4_g_core_nonneg hp0 hpq.le
  have hlog_neg : Real.log (p / q) ≤ 0 :=
    Real.log_nonpos (div_pos hp0 hq0).le ((div_le_one hq0).mpr hpq.le)
  have hcore_le : q - p ^ 2 / q + 2 * p * Real.log (p / q) ≤ q := by
    have h1 : 0 ≤ p ^ 2 / q := by positivity
    nlinarith
  have hpow_le : (1 - q) ^ 4 ≤ (1 - p) ^ 4 := pow_le_pow_left₀ h1q.le (by linarith) 4
  have hfac_le : 4 * Real.pi / (1 - p) ^ 4 ≤ 4 * Real.pi / (1 - q) ^ 4 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos h1q 4) hpow_le
  refine ⟨⟨mul_nonneg (by positivity) hcore_nn, ?_⟩, hpq.trans hq1⟩
  calc 4 * Real.pi / (1 - p) ^ 4 * (q - p ^ 2 / q + 2 * p * Real.log (p / q))
      ≤ 4 * Real.pi / (1 - q) ^ 4 * q :=
        mul_le_mul hfac_le hcore_le hcore_nn (by positivity)
    _ = 4 * Real.pi * q / (1 - q) ^ 4 := by ring

private theorem ds4_g_tilde_integrable {q : ℝ} (hq1 : q < 1) :
    IntegrableOn (fun r : ℝ =>
      if 0 < r ∧ r < 1 ∧ 0 < q then
        4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
      else 0) (Ioo (0 : ℝ) q) := by
  refine (?_ : IntegrableOn (fun r : ℝ =>
    4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q)))
    (Ioo (0 : ℝ) q)).congr_fun
    (fun r hr => (ite_eq_left
      (⟨hr.1, hr.2.trans hq1, hr.1.trans hr.2⟩ : 0 < r ∧ r < 1 ∧ 0 < q)).symm)
    measurableSet_Ioo
  have hm : Measurable (fun r : ℝ =>
      4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) := by
    fun_prop
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
    (C := 4 * Real.pi * q / (1 - q) ^ 4)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  obtain ⟨⟨hnn, hle⟩, _⟩ := ds4_g_tilde_bounds hr.1 hr.2 hq1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

private theorem ds4_g_tilde_integral {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ r in Ioo (0 : ℝ) q,
      (if 0 < r ∧ r < 1 ∧ 0 < q then
        4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
      else 0) = ds4VolP q := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr => ite_eq_left ⟨hr.1, hr.2.trans hq1, hq0⟩]
  let g : ℝ → ℝ := fun r =>
    4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
  let G : ℝ → ℝ := fun r =>
    4 * Real.pi / 3 *
      (r ^ 2 * (3 - r) / (1 - r) ^ 3 * Real.log (r / q) +
        (q - q⁻¹) / (1 - r) ^ 3 +
        (3 * q⁻¹ - 1) / (1 - r) ^ 2 +
        (1 - 3 * q⁻¹) / (1 - r) -
        Real.log (1 - r))
  have hint : IntegrableOn g (Ioo (0 : ℝ) q) :=
    (ds4_g_tilde_integrable hq1).congr_fun
      (fun r hr => ite_eq_left ⟨hr.1, hr.2.trans hq1, hq0⟩) measurableSet_Ioo
  have hlim1 := ds4_tendsto_integral_Ioo_left hq0 hint
  have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
  have hG0_lim : Tendsto G (𝓝[>] 0) (𝓝 (4 * Real.pi / 3 * (q - q⁻¹))) := by
    have hlog0 : Tendsto (fun r : ℝ => r ^ 2 * (3 - r) / (1 - r) ^ 3 * Real.log (r / q))
        (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      have hrat : Tendsto (fun r : ℝ => r * (3 - r) / (1 - r) ^ 3) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun r : ℝ => r * (3 - r) / (1 - r) ^ 3) 0 :=
          (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).div
            ((continuousAt_const.sub continuousAt_id).pow 3) (pow_ne_zero 3 h10)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hrat2 : Tendsto (fun r : ℝ => r ^ 2 * (3 - r) / (1 - r) ^ 3 * (-Real.log q))
          (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun r : ℝ => r ^ 2 * (3 - r) / (1 - r) ^ 3 * (-Real.log q)) 0 :=
          (((continuousAt_id.pow 2).mul (continuousAt_const.sub continuousAt_id)).div
            ((continuousAt_const.sub continuousAt_id).pow 3) (pow_ne_zero 3 h10)).mul continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hsum : Tendsto (fun r : ℝ =>
          r * (3 - r) / (1 - r) ^ 3 * (r * Real.log r) +
            r ^ 2 * (3 - r) / (1 - r) ^ 3 * (-Real.log q)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hrat.mul hmul).add hrat2
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      rw [Real.log_div hr0.ne' hq0.ne']
      ring
    have hrest : Tendsto (fun r : ℝ =>
        (q - q⁻¹) / (1 - r) ^ 3 + (3 * q⁻¹ - 1) / (1 - r) ^ 2 +
          (1 - 3 * q⁻¹) / (1 - r) - Real.log (1 - r)) (𝓝[>] 0) (𝓝 (q - q⁻¹)) := by
      have hc : ContinuousAt (fun r : ℝ =>
          (q - q⁻¹) / (1 - r) ^ 3 + (3 * q⁻¹ - 1) / (1 - r) ^ 2 +
            (1 - 3 * q⁻¹) / (1 - r) - Real.log (1 - r)) 0 := by
        have h1 : ContinuousAt (fun r : ℝ => (q - q⁻¹) / (1 - r) ^ 3) 0 :=
          continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 3) (pow_ne_zero 3 h10)
        have h2 : ContinuousAt (fun r : ℝ => (3 * q⁻¹ - 1) / (1 - r) ^ 2) 0 :=
          continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 h10)
        have h3 : ContinuousAt (fun r : ℝ => (1 - 3 * q⁻¹) / (1 - r)) 0 :=
          continuousAt_const.div (continuousAt_const.sub continuousAt_id) h10
        have h4 : ContinuousAt (fun r : ℝ => Real.log (1 - r)) 0 :=
          (Real.continuousAt_log h10).comp (continuousAt_const.sub continuousAt_id)
        exact ((h1.add h2).add h3).sub h4
      have hval : (q - q⁻¹) / (1 - (0 : ℝ)) ^ 3 + (3 * q⁻¹ - 1) / (1 - 0) ^ 2 +
          (1 - 3 * q⁻¹) / (1 - 0) - Real.log (1 - 0) = q - q⁻¹ := by
        norm_num
        ring
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at ht
    have hall := (hlog0.add hrest).const_mul (4 * Real.pi / 3)
    rw [zero_add] at hall
    refine hall.congr fun r => ?_
    simp only [G]
    ring
  have hGq_sub : G q - 4 * Real.pi / 3 * (q - q⁻¹) = ds4VolP q := by
    have h1q : 1 - q ≠ 0 := by linarith
    simp only [G, ds4VolP, div_self hq0.ne', Real.log_one, mul_zero, zero_add]
    field_simp [hq0.ne', h1q]
    ring
  have hlim2 : Tendsto (fun ε : ℝ => G q - G ε) (𝓝[>] 0) (𝓝 (ds4VolP q)) := by
    rw [← hGq_sub]
    exact tendsto_const_nhds.sub hG0_lim
  have heq : (fun ε : ℝ => ∫ r in ε..q, g r) =ᶠ[𝓝[>] 0] fun ε => G q - G ε := by
    filter_upwards [Ioo_mem_nhdsGT hq0] with ε hε
    have hder : ∀ r ∈ uIcc ε q, HasDerivAt G (g r) r := by
      intro r hr
      rw [uIcc_of_le hε.2.le] at hr
      have hr0 : 0 < r := hε.1.trans_le hr.1
      have h1r : 0 < 1 - r := by linarith [hr.2]
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
      have hnum : HasDerivAt (fun t : ℝ => t ^ 2 * (3 - t)) (6 * r - 3 * r ^ 2) r := by
        have hd := (hasDerivAt_pow 2 r).mul ((hasDerivAt_const r (3 : ℝ)).sub (hasDerivAt_id r))
        refine hd.congr_deriv ?_
        norm_num; ring
      have hden3 : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (-3 * (1 - r) ^ 2) r := by
        have hd := hsub.pow 3
        refine hd.congr_deriv ?_
        ring
      have hden2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - r)) r := by
        have hd := hsub.pow 2
        refine hd.congr_deriv ?_
        ring
      have hfrac : HasDerivAt (fun t : ℝ => t ^ 2 * (3 - t) / (1 - t) ^ 3)
          (6 * r / (1 - r) ^ 4) r := by
        have hd := hnum.div hden3 (pow_ne_zero 3 h1r.ne')
        refine hd.congr_deriv ?_
        field_simp [h1r.ne']
        ring
      have hlogrq : HasDerivAt (fun t : ℝ => Real.log (t / q)) (r⁻¹) r := by
        have hd := ((hasDerivAt_id r).div_const q).log (div_pos hr0 hq0).ne'
        refine hd.congr_deriv ?_
        simp only [id_eq]
        field_simp [hr0.ne', hq0.ne']
      have ht1 := hfrac.mul hlogrq
      have ht2 : HasDerivAt (fun t : ℝ => (q - q⁻¹) / (1 - t) ^ 3)
          (3 * (q - q⁻¹) / (1 - r) ^ 4) r := by
        have hd := (hasDerivAt_const r (q - q⁻¹)).div hden3 (pow_ne_zero 3 h1r.ne')
        refine hd.congr_deriv ?_
        field_simp [h1r.ne']
        ring
      have ht3 : HasDerivAt (fun t : ℝ => (3 * q⁻¹ - 1) / (1 - t) ^ 2)
          (2 * (3 * q⁻¹ - 1) / (1 - r) ^ 3) r := by
        have hd := (hasDerivAt_const r (3 * q⁻¹ - 1)).div hden2 (pow_ne_zero 2 h1r.ne')
        refine hd.congr_deriv ?_
        field_simp [h1r.ne']
        ring
      have ht4 : HasDerivAt (fun t : ℝ => (1 - 3 * q⁻¹) / (1 - t))
          ((1 - 3 * q⁻¹) / (1 - r) ^ 2) r := by
        have hd := (hasDerivAt_const r (1 - 3 * q⁻¹)).div hsub h1r.ne'
        refine hd.congr_deriv ?_
        field_simp [h1r.ne']
        ring
      have ht5 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - r)) r :=
        (hsub.log h1r.ne').congr_deriv (by ring)
      have hall := ((((ht1.add ht2).add ht3).add ht4).sub ht5).const_mul (4 * Real.pi / 3)
      refine hall.congr_deriv ?_
      simp only [g]
      field_simp [hr0.ne', hq0.ne', h1r.ne']
      ring
    have hcont : ContinuousOn g (uIcc ε q) := by
      rw [uIcc_of_le hε.2.le]
      refine (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 4)
        fun r (hr : r ∈ Icc ε q) =>
          pow_ne_zero 4 (show (1 : ℝ) - r ≠ 0 by linarith [hr.2])).mul ?_
      exact (continuousOn_const.sub ((continuousOn_id.pow 2).div_const q)).add
        ((continuousOn_const.mul continuousOn_id).mul
          (Real.continuousOn_log.comp (continuousOn_id.div_const q) fun r (hr : r ∈ Icc ε q) =>
            (div_pos (hε.1.trans_le hr.1) hq0).ne'))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

private theorem ds4_inv_one_sub_pow_four_approx {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    |((1 - p) ^ 4)⁻¹ - (1 + 4 * p + 10 * p ^ 2)| ≤ 1024 * p ^ 3 ∧ p < 1 := by
  have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  refine ⟨?_, by linarith⟩
  have hpow_ge : (1 / 16 : ℝ) ≤ (1 - p) ^ 4 := by
    calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
      _ ≤ (1 - p) ^ 4 := pow_le_pow_left₀ (by norm_num) h1p 4
  have hdiff : ((1 - p) ^ 4)⁻¹ - (1 + 4 * p + 10 * p ^ 2) =
      p ^ 3 * (20 - 45 * p + 36 * p ^ 2 - 10 * p ^ 3) / (1 - p) ^ 4 := by
    field_simp [h1p_pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (pow_pos h1p_pos 4), abs_mul, abs_of_nonneg (pow_nonneg hp0 3)]
  have hpoly : |20 - 45 * p + 36 * p ^ 2 - 10 * p ^ 3| ≤ 64 := by
    rw [abs_le]
    have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith
    have hp3 : p ^ 3 ≤ 1 / 8 := by nlinarith
    have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
    have hp3_nn : 0 ≤ p ^ 3 := pow_nonneg hp0 3
    constructor <;> nlinarith
  rw [div_le_iff₀ (pow_pos h1p_pos 4)]
  have h1 : p ^ 3 * |20 - 45 * p + 36 * p ^ 2 - 10 * p ^ 3| ≤ p ^ 3 * 64 :=
    mul_le_mul_of_nonneg_left hpoly (pow_nonneg hp0 3)
  have h2 : p ^ 3 * 64 ≤ 1024 * p ^ 3 * (1 - p) ^ 4 := by nlinarith [pow_nonneg hp0 3]
  linarith

private theorem ds4_action_profile_integrable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IntegrableOn
      (fun p : ℝ =>
        ∫ r in Ioo p q,
          (if 0 < r ∧ r < 1 ∧ 0 < q then
            4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
          else 0) *
            (if 0 < p ∧ p < 1 ∧ 0 < r then
              4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
            else 0))
      (Ioo (0 : ℝ) q) := by
  have hcon_p : ∀ p ∈ Ioo (0 : ℝ) q,
      (∫ r in Ioo p q,
        (if 0 < r ∧ r < 1 ∧ 0 < q then
          4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
        else 0) *
          (if 0 < p ∧ p < 1 ∧ 0 < r then
            4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
          else 0)) =
      ∫ r in Ioo p q,
        (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
          (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) :=
    fun p hp => setIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [ite_eq_left ⟨hp.1.trans hr.1, hr.2.trans hq1, hq0⟩,
        ite_eq_left ⟨hp.1, hp.2.trans hq1, hp.1.trans hr.1⟩]
  refine (?_ : IntegrableOn
    (fun p : ℝ =>
      ∫ r in Ioo p q,
        (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
          (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))))
    (Ioo (0 : ℝ) q)).congr_fun (fun p hp => (hcon_p p hp).symm) measurableSet_Ioo
  let Mq : ℝ := 4 * Real.pi * q / (1 - q) ^ 4
  have h1q : 0 < 1 - q := by linarith
  have hMq : 0 < Mq := by positivity
  have hgt_bd : ∀ r ∈ Ioo (0 : ℝ) q, ∀ p ∈ Ioo (0 : ℝ) r,
      0 ≤ 4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r)) ∧
      4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r)) ≤ Mq := by
    intro r hr p hp
    obtain ⟨⟨hnn, hle⟩, _⟩ := ds4_g_tilde_bounds hp.1 hp.2 (hr.2.trans hq1)
    have hpow : (1 - q) ^ 4 ≤ (1 - r) ^ 4 := pow_le_pow_left₀ h1q.le (by linarith [hr.2]) 4
    have hle2 : 4 * Real.pi * r / (1 - r) ^ 4 ≤ 4 * Real.pi * q / (1 - q) ^ 4 :=
      div_le_div₀ (by positivity) (by nlinarith [Real.pi_pos, hr.2]) (pow_pos h1q 4) hpow
    exact ⟨hnn, hle.trans hle2⟩
  have hFq_meas : Measurable (fun p : ℝ =>
      ∫ r in Ioo p q,
        (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
          (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r)))) := by
    have htri : MeasurableSet {pr : ℝ × ℝ | pr.1 < pr.2 ∧ pr.2 < q} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)
    have hm2 : Measurable (fun pr : ℝ × ℝ =>
        ({pr : ℝ × ℝ | pr.1 < pr.2 ∧ pr.2 < q}).indicator
          (fun pr =>
            (4 * Real.pi / (1 - pr.2) ^ 4 * (q - pr.2 ^ 2 / q + 2 * pr.2 * Real.log (pr.2 / q))) *
            (4 * Real.pi / (1 - pr.1) ^ 4 * (pr.2 - pr.1 ^ 2 / pr.2 + 2 * pr.1 * Real.log (pr.1 / pr.2))))
          pr) := Measurable.indicator (by fun_prop) htri
    have hunc : StronglyMeasurable (Function.uncurry fun p r : ℝ =>
        ({pr : ℝ × ℝ | pr.1 < pr.2 ∧ pr.2 < q}).indicator
          (fun pr =>
            (4 * Real.pi / (1 - pr.2) ^ 4 * (q - pr.2 ^ 2 / q + 2 * pr.2 * Real.log (pr.2 / q))) *
            (4 * Real.pi / (1 - pr.1) ^ 4 * (pr.2 - pr.1 ^ 2 / pr.2 + 2 * pr.1 * Real.log (pr.1 / pr.2))))
          (p, r)) := hm2.stronglyMeasurable
    have hsm2 := hunc.integral_prod_right (ν := volume)
    have hcon : (fun p : ℝ => ∫ r : ℝ,
        ({pr : ℝ × ℝ | pr.1 < pr.2 ∧ pr.2 < q}).indicator
          (fun pr =>
            (4 * Real.pi / (1 - pr.2) ^ 4 * (q - pr.2 ^ 2 / q + 2 * pr.2 * Real.log (pr.2 / q))) *
            (4 * Real.pi / (1 - pr.1) ^ 4 * (pr.2 - pr.1 ^ 2 / pr.2 + 2 * pr.1 * Real.log (pr.1 / pr.2))))
          (p, r)) = fun p =>
        ∫ r in Ioo p q,
          (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
            (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) := by
      funext p
      rw [← integral_indicator measurableSet_Ioo]
      rfl
    rw [← hcon]
    exact hsm2.measurable
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := q * Mq ^ 2)).mono'
    hFq_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hnn : 0 ≤ ∫ r in Ioo p q,
      (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
        (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) :=
    setIntegral_nonneg measurableSet_Ioo fun r hr =>
      mul_nonneg (ds4_g_tilde_bounds (hp.1.trans hr.1) hr.2 hq1).1.1
        (hgt_bd r ⟨hp.1.trans hr.1, hr.2⟩ p ⟨hp.1, hr.1⟩).1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hint_pr : IntegrableOn (fun r : ℝ =>
      (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
        (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r)))) (Ioo p q) := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Mq ^ 2)).mono'
      (by fun_prop : Measurable fun r : ℝ =>
        (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
          (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1 := (ds4_g_tilde_bounds (hp.1.trans hr.1) hr.2 hq1).1
    have h2 := hgt_bd r ⟨hp.1.trans hr.1, hr.2⟩ p ⟨hp.1, hr.1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1), sq Mq]
    exact mul_le_mul h1.2 h2.2 h2.1 hMq.le
  have hle : (∫ r in Ioo p q,
      (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
        (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r)))) ≤
      ∫ _r in Ioo p q, Mq ^ 2 := by
    refine setIntegral_mono_on hint_pr (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo fun r hr => ?_
    have h1 := (ds4_g_tilde_bounds (hp.1.trans hr.1) hr.2 hq1).1
    have h2 := hgt_bd r ⟨hp.1.trans hr.1, hr.2⟩ p ⟨hp.1, hr.1⟩
    rw [sq Mq]
    exact mul_le_mul h1.2 h2.2 h2.1 hMq.le
  calc _ ≤ ∫ _r in Ioo p q, Mq ^ 2 := hle
    _ = (q - p) * Mq ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [hp.2])]
    _ ≤ q * Mq ^ 2 := by nlinarith [hp.1, sq_nonneg Mq]

private theorem ds4_double_1d_fubini {q ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hρ : 0 < ρ) :
    (∫ r in Ioo (0 : ℝ) q,
      (if 0 < r ∧ r < 1 ∧ 0 < q then
        4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
      else 0) *
        ∫ p in Ioo (0 : ℝ) r,
          (if 0 < p ∧ p < 1 ∧ 0 < r then
            4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
          else 0) *
            layerKernel (ρ * ds4VolP p)) =
    ∫ p in Ioo (0 : ℝ) q,
      layerKernel (ρ * ds4VolP p) *
        ∫ r in Ioo p q,
          (if 0 < r ∧ r < 1 ∧ 0 < q then
            4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
          else 0) *
            (if 0 < p ∧ p < 1 ∧ 0 < r then
              4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
            else 0) := by
  have hL_ite : (∫ r in Ioo (0 : ℝ) q,
      (if 0 < r ∧ r < 1 ∧ 0 < q then
        4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
      else 0) *
        ∫ p in Ioo (0 : ℝ) r,
          (if 0 < p ∧ p < 1 ∧ 0 < r then
            4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
          else 0) *
            layerKernel (ρ * ds4VolP p)) =
      ∫ r in Ioo (0 : ℝ) q,
        (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
          ∫ p in Ioo (0 : ℝ) r,
            (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) *
              layerKernel (ρ * ds4VolP p) :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [ite_eq_left ⟨hr.1, hr.2.trans hq1, hq0⟩]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun p hp => by
        rw [ite_eq_left ⟨hp.1, (hp.2.trans hr.2).trans hq1, hr.1⟩]
  have hR_ite : (∫ p in Ioo (0 : ℝ) q,
      layerKernel (ρ * ds4VolP p) *
        ∫ r in Ioo p q,
          (if 0 < r ∧ r < 1 ∧ 0 < q then
            4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
          else 0) *
            (if 0 < p ∧ p < 1 ∧ 0 < r then
              4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
            else 0)) =
      ∫ p in Ioo (0 : ℝ) q,
        layerKernel (ρ * ds4VolP p) *
          ∫ r in Ioo p q,
            (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
              (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) :=
    setIntegral_congr_fun measurableSet_Ioo fun p hp => by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by
        rw [ite_eq_left ⟨hp.1.trans hr.1, hr.2.trans hq1, hq0⟩,
          ite_eq_left ⟨hp.1, hp.2.trans hq1, hp.1.trans hr.1⟩]
  rw [hL_ite, hR_ite]
  let Mq : ℝ := 4 * Real.pi * q / (1 - q) ^ 4
  have h1q : 0 < 1 - q := by linarith
  have hMq : 0 < Mq := by positivity
  let K : ℝ × ℝ → ℝ := fun pr =>
    if pr.1 < pr.2 then
      (4 * Real.pi / (1 - pr.2) ^ 4 * (q - pr.2 ^ 2 / q + 2 * pr.2 * Real.log (pr.2 / q))) *
      (4 * Real.pi / (1 - pr.1) ^ 4 * (pr.2 - pr.1 ^ 2 / pr.2 + 2 * pr.1 * Real.log (pr.1 / pr.2))) *
      layerKernel (ρ * ds4VolP pr.1)
    else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    unfold layerKernel layerPolynomial ds4VolP
    fun_prop
  have hfinIoo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) q)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hK_int : Integrable K
      ((volume.restrict (Ioo (0 : ℝ) q)).prod (volume.restrict (Ioo (0 : ℝ) q))) := by
    refine (integrable_const (Mq ^ 2 * 150)).mono' hK_meas.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with pr hpr
    dsimp only [K]
    split_ifs with hlt
    · have h1 := (ds4_g_tilde_bounds hpr.2.1 hpr.2.2 hq1).1
      obtain ⟨⟨h2_nn, h2_le0⟩, _⟩ := ds4_g_tilde_bounds hpr.1.1 hlt (hpr.2.2.trans hq1)
      have hpow : (1 - q) ^ 4 ≤ (1 - pr.2) ^ 4 :=
        pow_le_pow_left₀ h1q.le (by linarith [hpr.2.2]) 4
      have h2_le : 4 * Real.pi / (1 - pr.1) ^ 4 *
          (pr.2 - pr.1 ^ 2 / pr.2 + 2 * pr.1 * Real.log (pr.1 / pr.2)) ≤ Mq :=
        h2_le0.trans (div_le_div₀ (by positivity) (by nlinarith [Real.pi_pos, hpr.2.2])
          (pow_pos h1q 4) hpow)
      have hv_nn : 0 ≤ ds4VolP pr.1 := by
        have h1p : 0 < 1 - pr.1 := by linarith [hpr.1.2]
        have hlog : Real.log (1 - pr.1) ≤ -pr.1 := by linarith [Real.log_le_sub_one_of_pos h1p]
        unfold ds4VolP
        have : 0 ≤ -Real.log (1 - pr.1) - pr.1 := by linarith
        positivity
      have hlk : |layerKernel (ρ * ds4VolP pr.1)| ≤ 150 := by
        let x : ℝ := ρ * ds4VolP pr.1 / 2
        have hx : 0 ≤ x := by positivity
        have he0 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
        have he1 : x ≤ Real.exp x := by
          simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx 1
        have he2 : x ^ 2 / 2 ≤ Real.exp x := by
          simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx 2
        have he3 : x ^ 3 / 6 ≤ Real.exp x := by
          simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx 3
        have hξ2 : ρ * ds4VolP pr.1 = 2 * x := by simp only [x]; ring
        rw [layerKernel, abs_mul, abs_of_pos (Real.exp_pos _), layerPolynomial, hξ2]
        have hpoly : |1 - 9 * (2 * x) + 8 * (2 * x) ^ 2 - 4 / 3 * (2 * x) ^ 3| ≤
            150 * Real.exp x := by
          rw [abs_le]; constructor <;> nlinarith
        have hexp : Real.exp x * Real.exp (-(2 * x)) = Real.exp (-x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc |1 - 9 * (2 * x) + 8 * (2 * x) ^ 2 - 4 / 3 * (2 * x) ^ 3| * Real.exp (-(2 * x))
            ≤ (150 * Real.exp x) * Real.exp (-(2 * x)) :=
              mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
          _ = 150 * Real.exp (-x) := by rw [mul_assoc, hexp]
          _ ≤ 150 := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2_nn, sq Mq]
      exact mul_le_mul (mul_le_mul h1.2 h2_le h2_nn hMq.le) hlk (abs_nonneg _) (by positivity)
    · rw [norm_zero]; positivity
  have hL : (∫ r in Ioo (0 : ℝ) q,
      (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
        ∫ p in Ioo (0 : ℝ) r,
          (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) *
            layerKernel (ρ * ds4VolP p)) =
      ∫ r in Ioo (0 : ℝ) q, ∫ p in Ioo (0 : ℝ) q, K (p, r) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hsub : Ioo (0 : ℝ) r ⊆ Ioo (0 : ℝ) q := fun p hp => ⟨hp.1, hp.2.trans hr.2⟩
    rw [← integral_const_mul]
    have hind : (∫ p in Ioo (0 : ℝ) q, K (p, r)) =
        ∫ p in Ioo (0 : ℝ) q,
          (Ioo (0 : ℝ) r).indicator (fun p =>
            (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
            ((4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) *
              layerKernel (ρ * ds4VolP p))) p := by
      refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      dsimp only [K]
      by_cases hlt : p < r
      · rw [ite_eq_left hlt, indicator_of_mem (s := Ioo (0 : ℝ) r) ⟨hp.1, hlt⟩]; ring
      · rw [ite_eq_right hlt, indicator_of_notMem (s := Ioo (0 : ℝ) r) fun h => hlt h.2]
    rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  have hR : (∫ p in Ioo (0 : ℝ) q,
      layerKernel (ρ * ds4VolP p) *
        ∫ r in Ioo p q,
          (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
            (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r)))) =
      ∫ p in Ioo (0 : ℝ) q, ∫ r in Ioo (0 : ℝ) q, K (p, r) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    have hsub : Ioo p q ⊆ Ioo (0 : ℝ) q := fun r hr => ⟨hp.1.trans hr.1, hr.2⟩
    rw [← integral_const_mul]
    have hind : (∫ r in Ioo (0 : ℝ) q, K (p, r)) =
        ∫ r in Ioo (0 : ℝ) q,
          (Ioo p q).indicator (fun r =>
            layerKernel (ρ * ds4VolP p) *
            ((4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
              (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))))) r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      dsimp only [K]
      by_cases hlt : p < r
      · rw [ite_eq_left hlt, indicator_of_mem (s := Ioo p q) ⟨hlt, hr.2⟩]; ring
      · rw [ite_eq_right hlt, indicator_of_notMem (s := Ioo p q) fun h => hlt h.1]
    rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  rw [hL, hR, ← integral_prod_symm K hK_int, integral_prod K hK_int]

private theorem ds4_action_core_err_bound {R : ℝ → ℝ} {p C_poly C_log : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hC_poly_nn : 0 ≤ C_poly) (hC_log_nn : 0 ≤ C_log)
    (hR : ∀ r ∈ Ioo (0 : ℝ) p, |R r / r| ≤ C_poly + C_log * |Real.log r|) :
    |-(∫ r in Ioo (0 : ℝ) p, r * R r) +
      p ^ 2 * (∫ r in Ioo (0 : ℝ) p, if 0 < r then R r / r else 0) -
      (2 * p * Real.log p) * (∫ r in Ioo (0 : ℝ) p, R r) +
      (2 * p) * (∫ r in Ioo (0 : ℝ) p, if 0 < r then R r * Real.log r else 0)| ≤
    ((2 / 5 : ℝ) * (C_poly + 2 * C_log) + 2 * (C_poly + 2 * C_log) +
      (16 / 3 : ℝ) * (C_poly + 4 * C_log) + (4 / 3 : ℝ) * (2 * C_poly + 16 * C_log)) *
      (p ^ 2 * Real.sqrt p) := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr => ite_eq_left hr.1,
    setIntegral_congr_fun measurableSet_Ioo fun r hr => ite_eq_left hr.1]
  have hR_sqrt : ∀ r ∈ Ioo (0 : ℝ) p, |R r / r| ≤ (C_poly + 2 * C_log) * (Real.sqrt r)⁻¹ := by
    intro r hr
    have h1 := hR r hr
    have hlog := (ds4_abs_log_le_two_div_sqrt hr.1 (hr.2.le.trans hp1)).1
    have hs1 : 1 ≤ (Real.sqrt r)⁻¹ := by
      have hsr : Real.sqrt r ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hr.2.le.trans hp1)
      exact (one_le_inv₀ (Real.sqrt_pos.mpr hr.1)).mpr hsr
    rw [div_eq_mul_inv] at hlog
    nlinarith
  have hR_bd : ∀ r ∈ Ioo (0 : ℝ) p, |R r| ≤ (C_poly + 2 * C_log) * Real.sqrt r := by
    intro r hr
    have h1 := hR_sqrt r hr
    have habs : |R r| = r * |R r / r| := by
      rw [abs_div, abs_of_pos hr.1, mul_div_cancel₀ _ hr.1.ne']
    have hmul := mul_le_mul_of_nonneg_left h1 hr.1.le
    rw [← habs] at hmul
    have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'
    have hsimp : r * ((C_poly + 2 * C_log) * (Real.sqrt r)⁻¹) =
        (C_poly + 2 * C_log) * Real.sqrt r := by
      field_simp [hsr]; rw [Real.sq_sqrt hr.1.le]; ring
    linarith
  have hE1 : |∫ r in Ioo (0 : ℝ) p, r * R r| ≤
      (2 / 5 : ℝ) * (C_poly + 2 * C_log) * (p ^ 2 * Real.sqrt p) := by
    have hle_direct : ∫ r in Ioo (0 : ℝ) p, r * Real.sqrt r = 2 / 5 * (p ^ 2 * Real.sqrt p) := by
      have hint_rs : IntegrableOn (fun r => r * Real.sqrt r) (Ioo (0 : ℝ) p) :=
        ((continuous_id.mul Real.continuous_sqrt).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hlim1 := ds4_tendsto_integral_Ioo_left hp0 hint_rs
      have hlim2 : Tendsto (fun ε : ℝ =>
          2 / 5 * (p ^ 2 * Real.sqrt p) - 2 / 5 * (ε ^ 2 * Real.sqrt ε))
          (𝓝[>] 0) (𝓝 (2 / 5 * (p ^ 2 * Real.sqrt p))) := by
        have h0 : Tendsto (fun ε : ℝ => 2 / 5 * (ε ^ 2 * Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun ε : ℝ => 2 / 5 * (ε ^ 2 * Real.sqrt ε)) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      have heq_s : (fun ε : ℝ => ∫ r in ε..p, r * Real.sqrt r) =ᶠ[𝓝[>] 0]
          fun ε => 2 / 5 * (p ^ 2 * Real.sqrt p) - 2 / 5 * (ε ^ 2 * Real.sqrt ε) := by
        filter_upwards [Ioo_mem_nhdsGT hp0] with ε hε
        have hder : ∀ r ∈ uIcc ε p,
            HasDerivAt (fun t : ℝ => 2 / 5 * (t ^ 2 * Real.sqrt t)) (r * Real.sqrt r) r := by
          intro r hr
          rw [uIcc_of_le hε.2.le] at hr
          have hr0 : 0 < r := hε.1.trans_le hr.1
          have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
          have hd := ((hasDerivAt_pow 2 r).mul ((hasDerivAt_id r).sqrt hr0.ne')).const_mul
            (2 / 5 : ℝ)
          refine hd.congr_deriv ?_
          have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
          simp only [id_eq, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
          field_simp [hsr]
          nlinarith [Real.sq_sqrt hr0.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((continuous_id.mul Real.continuous_sqrt).intervalIntegrable ε p)
      exact tendsto_nhds_unique (hlim1.congr' heq_s) hlim2
    have hdom2 : IntegrableOn (fun r => (C_poly + 2 * C_log) * (r * Real.sqrt r))
        (Ioo (0 : ℝ) p) :=
      (((continuous_id.mul Real.continuous_sqrt).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self).const_mul (C_poly + 2 * C_log)
    have hle2 : |∫ r in Ioo (0 : ℝ) p, r * R r| ≤
        ∫ r in Ioo (0 : ℝ) p, (C_poly + 2 * C_log) * (r * Real.sqrt r) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hdom2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      have h1 := hR_bd r hr
      calc r * |R r| ≤ r * ((C_poly + 2 * C_log) * Real.sqrt r) :=
            mul_le_mul_of_nonneg_left h1 hr.1.le
        _ = (C_poly + 2 * C_log) * (r * Real.sqrt r) := by ring
    rw [integral_const_mul, hle_direct] at hle2
    linarith
  have hE2 : |p ^ 2 * ∫ r in Ioo (0 : ℝ) p, R r / r| ≤
      2 * (C_poly + 2 * C_log) * (p ^ 2 * Real.sqrt p) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg p), ← Real.norm_eq_abs]
    have hinv_int : IntegrableOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioo (0 : ℝ) p) :=
      (ds4_integrableOn_inv_sqrt hp0).congr_fun
        (fun r hr => ite_eq_left ⟨hr.1, Real.sqrt_pos.mpr hr.1⟩) measurableSet_Ioo
    have hinv_val : ∫ r in Ioo (0 : ℝ) p, (Real.sqrt r)⁻¹ = 2 * Real.sqrt p := by
      rw [← ds4_integral_Ioo_inv_sqrt hp0]
      exact setIntegral_congr_fun measurableSet_Ioo fun r hr =>
        (ite_eq_left ⟨hr.1, Real.sqrt_pos.mpr hr.1⟩).symm
    have hle : ‖∫ r in Ioo (0 : ℝ) p, R r / r‖ ≤
        ∫ r in Ioo (0 : ℝ) p, (C_poly + 2 * C_log) * (Real.sqrt r)⁻¹ := by
      refine norm_integral_le_of_norm_le (hinv_int.const_mul (C_poly + 2 * C_log)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs]
      exact hR_sqrt r hr
    rw [integral_const_mul, hinv_val] at hle
    have hm := mul_le_mul_of_nonneg_left hle (sq_nonneg p)
    linarith
  have hE3 : |(2 * p * Real.log p) * ∫ r in Ioo (0 : ℝ) p, R r| ≤
      (16 / 3 : ℝ) * (C_poly + 4 * C_log) * (p ^ 2 * Real.sqrt p) := by
    let Y : ℝ := Real.sqrt (Real.sqrt p)
    have hY : 0 < Y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp0)
    have hY_le1 : Y ≤ 1 := by
      have hs : Real.sqrt p ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp1
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs
    have hlogp : |Real.log p| ≤ 4 / Y := (ds4_abs_log_le_four_div_fourth_root hp0 hp1).1
    have hR_Y : ∀ r ∈ Ioo (0 : ℝ) p, |R r| ≤ (C_poly + 4 * C_log) * Y * Real.sqrt r := by
      intro r hr
      let y : ℝ := Real.sqrt (Real.sqrt r)
      have hy : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hr.1)
      have hy_le_Y : y ≤ Y := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hr.2.le)
      have hy2 : y ^ 2 = Real.sqrt r := Real.sq_sqrt (Real.sqrt_nonneg r)
      have hy4 : y ^ 4 = r := by
        calc y ^ 4 = (y ^ 2) ^ 2 := by ring
          _ = (Real.sqrt r) ^ 2 := by rw [hy2]
          _ = r := Real.sq_sqrt hr.1.le
      have h1 := hR r hr
      have hlogr := (ds4_abs_log_le_four_div_fourth_root hr.1 (hr.2.le.trans hp1)).1
      have hmul : |R r| ≤ r * (C_poly + C_log * (4 / y)) := by
        have habs : |R r| = r * |R r / r| := by
          rw [abs_div, abs_of_pos hr.1, mul_div_cancel₀ _ hr.1.ne']
        have h1' : |R r / r| ≤ C_poly + C_log * (4 / y) := h1.trans (by nlinarith [hlogr])
        have hm := mul_le_mul_of_nonneg_left h1' hr.1.le
        rwa [← habs] at hm
      have hr_le : r ≤ Y * Real.sqrt r := by
        rw [← hy2, ← hy4]
        have hy1 : y ≤ 1 := hy_le_Y.trans hY_le1
        have hy_sq_le : y ^ 2 ≤ y := by nlinarith [hy.le]
        have hy_sq_leY : y ^ 2 ≤ Y := hy_sq_le.trans hy_le_Y
        nlinarith [sq_nonneg y]
      have hr_div_y : r * (4 / y) ≤ 4 * Y * Real.sqrt r := by
        have heq : r * (4 / y) = 4 * y * Real.sqrt r := by
          rw [← hy2, ← hy4]; field_simp [hy.ne']
        rw [heq]
        nlinarith [Real.sqrt_nonneg r]
      nlinarith
    have hsqrt_val : ∫ r in Ioo (0 : ℝ) p, Real.sqrt r = 2 / 3 * (p * Real.sqrt p) := by
      rw [← ds4_integral_Ioo_sqrt hp0]
      exact setIntegral_congr_fun measurableSet_Ioo fun r hr => (ite_eq_left hr.1.le).symm
    have hint_dom : IntegrableOn (fun r => (C_poly + 4 * C_log) * Y * Real.sqrt r)
        (Ioo (0 : ℝ) p) :=
      ((Real.continuous_sqrt.continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self).const_mul ((C_poly + 4 * C_log) * Y)
    have hle : |∫ r in Ioo (0 : ℝ) p, R r| ≤
        (C_poly + 4 * C_log) * Y * (2 / 3 * (p * Real.sqrt p)) := by
      rw [← Real.norm_eq_abs, ← hsqrt_val, ← integral_const_mul]
      refine norm_integral_le_of_norm_le hint_dom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs]
      exact hR_Y r hr
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos, abs_of_pos hp0]
    have hpref : 2 * p * |Real.log p| ≤ 8 * p / Y := by
      have hm := mul_le_mul_of_nonneg_left hlogp (by positivity : 0 ≤ 2 * p)
      linarith [show 2 * p * (4 / Y) = 8 * p / Y by ring]
    have hprod := mul_le_mul hpref hle (abs_nonneg _) (by positivity)
    have hcancel : 8 * p / Y * ((C_poly + 4 * C_log) * Y * (2 / 3 * (p * Real.sqrt p))) =
        (16 / 3 : ℝ) * (C_poly + 4 * C_log) * (p ^ 2 * Real.sqrt p) := by
      field_simp [hY.ne']
      ring
    linarith
  have hE4 : |(2 * p) * ∫ r in Ioo (0 : ℝ) p, R r * Real.log r| ≤
      (4 / 3 : ℝ) * (2 * C_poly + 16 * C_log) * (p ^ 2 * Real.sqrt p) := by
    have hsqrt_val : ∫ r in Ioo (0 : ℝ) p, Real.sqrt r = 2 / 3 * (p * Real.sqrt p) := by
      rw [← ds4_integral_Ioo_sqrt hp0]
      exact setIntegral_congr_fun measurableSet_Ioo fun r hr => (ite_eq_left hr.1.le).symm
    have hdom : IntegrableOn (fun r => (2 * C_poly + 16 * C_log) * Real.sqrt r)
        (Ioo (0 : ℝ) p) :=
      ((Real.continuous_sqrt.continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self).const_mul (2 * C_poly + 16 * C_log)
    have hle : |∫ r in Ioo (0 : ℝ) p, R r * Real.log r| ≤
        (2 * C_poly + 16 * C_log) * (2 / 3 * (p * Real.sqrt p)) := by
      rw [← Real.norm_eq_abs, ← hsqrt_val, ← integral_const_mul]
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      have hr1 : r ≤ 1 := hr.2.le.trans hp1
      have h1 := hR r hr
      have hR_lin : |R r| ≤ C_poly * r + C_log * (r * |Real.log r|) := by
        have habs : |R r| = r * |R r / r| := by
          rw [abs_div, abs_of_pos hr.1, mul_div_cancel₀ _ hr.1.ne']
        have hm := mul_le_mul_of_nonneg_left h1 hr.1.le
        rw [← habs] at hm
        linarith
      have hb1 : r * |Real.log r| ≤ 2 * Real.sqrt r := by
        have hl := (ds4_abs_log_le_two_div_sqrt hr.1 hr1).1
        have hm := mul_le_mul_of_nonneg_left hl hr.1.le
        have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'
        have hsimp : r * (2 / Real.sqrt r) = 2 * Real.sqrt r := by
          field_simp [hsr]; rw [Real.sq_sqrt hr.1.le]
        linarith
      have hb2 : r * (Real.log r) ^ 2 ≤ 16 * Real.sqrt r := by
        have hl2 := ds4_sqrt_mul_log_sq_le hr.1 hr1
        have hm := mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg r)
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.1.le
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hR_lin (abs_nonneg (Real.log r))
      have hsqa : |Real.log r| * |Real.log r| = (Real.log r) ^ 2 := by
        rw [← sq, sq_abs]
      have hstep : (C_poly * r + C_log * (r * |Real.log r|)) * |Real.log r| =
          C_poly * (r * |Real.log r|) + C_log * (r * (Real.log r) ^ 2) := by
        calc (C_poly * r + C_log * (r * |Real.log r|)) * |Real.log r|
            = C_poly * (r * |Real.log r|) + C_log * (r * (|Real.log r| * |Real.log r|)) := by ring
          _ = C_poly * (r * |Real.log r|) + C_log * (r * (Real.log r) ^ 2) := by rw [hsqa]
      nlinarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * p)]
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * p)
    linarith
  have htri1 := abs_add_le
    (-(∫ r in Ioo (0 : ℝ) p, r * R r) + p ^ 2 * (∫ r in Ioo (0 : ℝ) p, R r / r) -
      (2 * p * Real.log p) * (∫ r in Ioo (0 : ℝ) p, R r))
    ((2 * p) * (∫ r in Ioo (0 : ℝ) p, R r * Real.log r))
  have htri2 := abs_sub
    (-(∫ r in Ioo (0 : ℝ) p, r * R r) + p ^ 2 * (∫ r in Ioo (0 : ℝ) p, R r / r))
    ((2 * p * Real.log p) * (∫ r in Ioo (0 : ℝ) p, R r))
  have htri3 := abs_add_le (-(∫ r in Ioo (0 : ℝ) p, r * R r))
    (p ^ 2 * (∫ r in Ioo (0 : ℝ) p, R r / r))
  rw [abs_neg] at htri3
  linarith

private theorem ds4_g_tilde_residual_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let gq : ℝ → ℝ := fun r =>
      if 0 < r ∧ r < 1 then
        4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
      else 0
    let Aq : ℝ := 4 * Real.pi * q
    let C_poly : ℝ := 4 * Real.pi / (1 - q) ^ 4 * (15 * q + 1 + 2 * |Real.log q|)
    let C_log : ℝ := 8 * Real.pi / (1 - q) ^ 4
    (∀ r ∈ Ioo (0 : ℝ) q, |(gq r - Aq) / r| ≤ C_poly + C_log * |Real.log r|) ∧
    (∀ r ∈ Ioo (0 : ℝ) q, Real.sqrt r * |(gq r - Aq) / r| ≤ C_poly + 2 * C_log) := by
  intro gq Aq C_poly C_log
  have h1q : 0 < 1 - q := by linarith
  have hC_poly_nn : 0 ≤ C_poly := by positivity
  have hC_log_nn : 0 ≤ C_log := by positivity
  have hdiv : ∀ r ∈ Ioo (0 : ℝ) q,
      |(gq r - Aq) / r| ≤ C_poly + C_log * |Real.log r| := by
    intro r hr
    have h1r : 0 < 1 - r := by linarith [hr.2]
    have hRq_div : (gq r - Aq) / r = 4 * Real.pi / (1 - r) ^ 4 *
        (q * (4 - 6 * r + 4 * r ^ 2 - r ^ 3) - r / q + 2 * Real.log r - 2 * Real.log q) := by
      dsimp only [gq, Aq]
      rw [ite_eq_left ⟨hr.1, hr.2.trans hq1⟩, Real.log_div hr.1.ne' hq0.ne']
      field_simp [hr.1.ne', hq0.ne', h1r.ne']
      ring
    rw [hRq_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi / (1 - r) ^ 4)]
    have hfac : 4 * Real.pi / (1 - r) ^ 4 ≤ 4 * Real.pi / (1 - q) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos h1q 4)
        (pow_le_pow_left₀ h1q.le (by linarith [hr.2]) 4)
    have hr1 : r < 1 := hr.2.trans hq1
    have hpoly : |q * (4 - 6 * r + 4 * r ^ 2 - r ^ 3) - r / q + 2 * Real.log r - 2 * Real.log q| ≤
        (15 * q + 1 + 2 * |Real.log q|) + 2 * |Real.log r| := by
      have h1 : |4 - 6 * r + 4 * r ^ 2 - r ^ 3| ≤ 15 := by
        rw [abs_le]
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1]
        have hr3 : r ^ 3 ≤ 1 := by nlinarith [hr.1]
        constructor <;> nlinarith [hr.1]
      have h2 : |r / q| ≤ 1 := by
        rw [abs_of_pos (div_pos hr.1 hq0)]
        exact (div_le_one hq0).mpr hr.2.le
      have t1 := abs_sub (q * (4 - 6 * r + 4 * r ^ 2 - r ^ 3) - r / q + 2 * Real.log r)
        (2 * Real.log q)
      have t2 := abs_add_le (q * (4 - 6 * r + 4 * r ^ 2 - r ^ 3) - r / q) (2 * Real.log r)
      have t3 := abs_sub (q * (4 - 6 * r + 4 * r ^ 2 - r ^ 3)) (r / q)
      rw [abs_mul, abs_of_pos (a := q) hq0] at t3
      rw [abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos] at t1 t2
      nlinarith
    have hstep : 4 * Real.pi / (1 - r) ^ 4 *
        |q * (4 - 6 * r + 4 * r ^ 2 - r ^ 3) - r / q + 2 * Real.log r - 2 * Real.log q| ≤
        4 * Real.pi / (1 - q) ^ 4 * ((15 * q + 1 + 2 * |Real.log q|) + 2 * |Real.log r|) :=
      mul_le_mul hfac hpoly (abs_nonneg _) (by positivity)
    dsimp only [C_poly, C_log]
    linarith [show 4 * Real.pi / (1 - q) ^ 4 * ((15 * q + 1 + 2 * |Real.log q|) + 2 * |Real.log r|) =
      4 * Real.pi / (1 - q) ^ 4 * (15 * q + 1 + 2 * |Real.log q|) +
        8 * Real.pi / (1 - q) ^ 4 * |Real.log r| by ring]
  refine ⟨hdiv, fun r hr => ?_⟩
  have h1 := hdiv r hr
  have hlog := (ds4_abs_log_le_two_div_sqrt hr.1 (hr.2.le.trans hq1.le)).1
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
  have hsr_le1 : Real.sqrt r ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hr.2.le.trans hq1.le)
  have hlog_mul : Real.sqrt r * |Real.log r| ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_left hlog hsr_pos.le
    rwa [mul_div_cancel₀ _ hsr_pos.ne'] at hm
  have hm := mul_le_mul_of_nonneg_left h1 hsr_pos.le
  nlinarith

private theorem ds4_action_core_approx {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (d₀ d₁ d₂ C_in : ℝ), 0 ≤ C_in ∧ ∀ p ∈ Ioo (0 : ℝ) (min (q / 2) (1 / 2)),
      |(∫ r in Ioo p q,
          if 0 < r ∧ r < 1 then
            (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
              (r - p ^ 2 / r + 2 * p * Real.log (p / r))
          else 0) -
        (d₀ + d₁ * p + d₂ * p ^ 2 +
          (2 * ds4VolP q * p + 4 * Real.pi * q * p ^ 2) * Real.log p)| ≤
        C_in * (p ^ 2 * Real.sqrt p) := by
  let gq : ℝ → ℝ := fun r =>
    4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
  let Vq : ℝ := ds4VolP q
  let Aq : ℝ := 4 * Real.pi * q
  let Mq : ℝ := 4 * Real.pi * q / (1 - q) ^ 4
  let p₀ : ℝ := min (q / 2) (1 / 2)
  have h1q : 0 < 1 - q := by linarith
  have hMq : 0 < Mq := by positivity
  have hp₀ : 0 < p₀ := lt_min (by positivity) (by norm_num)
  have hp₀_le_q : p₀ ≤ q := (min_le_left _ _).trans (by linarith)
  have hp₀_half : p₀ ≤ 1 / 2 := min_le_right _ _
  let Rq : ℝ → ℝ := fun r => gq r - Aq
  let C_poly : ℝ := 4 * Real.pi / (1 - q) ^ 4 * (15 * q + 1 + 2 * |Real.log q|)
  let C_log : ℝ := 8 * Real.pi / (1 - q) ^ 4
  have hC_poly_nn : 0 ≤ C_poly := by positivity
  have hC_log_nn : 0 ≤ C_log := by positivity
  obtain ⟨hRq_div_bd0, hRq_div_sqrt0⟩ := ds4_g_tilde_residual_bound hq0 hq1
  have hRq_div_bd : ∀ r ∈ Ioo (0 : ℝ) q, |Rq r / r| ≤ C_poly + C_log * |Real.log r| := fun r hr => by
    have h := hRq_div_bd0 r hr
    dsimp only at h
    rwa [ite_eq_left ⟨hr.1, hr.2.trans hq1⟩] at h
  have hRq_div_sqrt : ∀ r ∈ Ioo (0 : ℝ) q,
      |Rq r / r| ≤ (C_poly + 2 * C_log) * (Real.sqrt r)⁻¹ := fun r hr => by
    have h := hRq_div_sqrt0 r hr
    dsimp only at h
    rw [ite_eq_left ⟨hr.1, hr.2.trans hq1⟩] at h
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hr.1), mul_comm]
    exact h
  have hgq_int : IntegrableOn gq (Ioo (0 : ℝ) q) :=
    (ds4_g_tilde_integrable hq1).congr_fun
      (fun r hr => ite_eq_left ⟨hr.1, hr.2.trans hq1, hq0⟩) measurableSet_Ioo
  have hr_gq_int : IntegrableOn (fun r => r * gq r) (Ioo (0 : ℝ) q) := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := q * Mq)).mono'
      (measurable_id.aestronglyMeasurable.mul hgq_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1 := (ds4_g_tilde_bounds hr.1 hr.2 hq1).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1, abs_of_nonneg h1.1]
    exact mul_le_mul hr.2.le h1.2 h1.1 hq0.le
  have hlog_int_q : IntegrableOn Real.log (Ioo (0 : ℝ) q) :=
    (ds4_integrableOn_log hq0 hq1.le).congr_fun (fun r hr => ite_eq_left hr.1) measurableSet_Ioo
  have hgq_log_int : IntegrableOn (fun r => gq r * Real.log r) (Ioo (0 : ℝ) q) := by
    refine (hlog_int_q.norm.const_mul Mq).mono'
      (hgq_int.aestronglyMeasurable.mul Real.measurable_log.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1 := (ds4_g_tilde_bounds hr.1 hr.2 hq1).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h1.2 (abs_nonneg _)
  have hinv_int_q : IntegrableOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioo (0 : ℝ) q) :=
    (ds4_integrableOn_inv_sqrt hq0).congr_fun
      (fun r hr => ite_eq_left ⟨hr.1, Real.sqrt_pos.mpr hr.1⟩) measurableSet_Ioo
  have hRq_div_int : IntegrableOn (fun r => Rq r / r) (Ioo (0 : ℝ) q) := by
    refine (hinv_int_q.const_mul (C_poly + 2 * C_log)).mono'
      (by dsimp only [Rq, gq]; fun_prop : Measurable fun r : ℝ => Rq r / r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    exact hRq_div_sqrt r hr
  have hRq_int : IntegrableOn Rq (Ioo (0 : ℝ) q) :=
    hgq_int.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hRq_log_int : IntegrableOn (fun r => Rq r * Real.log r) (Ioo (0 : ℝ) q) := by
    have heq : (fun r => Rq r * Real.log r) = fun r => gq r * Real.log r - Aq * Real.log r := by
      funext r; dsimp only [Rq]; ring
    rw [heq]
    exact hgq_log_int.sub (hlog_int_q.const_mul Aq)
  let c₁ : ℝ := ∫ r in Ioo (0 : ℝ) q, r * gq r
  let c_ln : ℝ := ∫ r in Ioo (0 : ℝ) q, gq r * Real.log r
  let c_inv : ℝ := ∫ r in Ioo (0 : ℝ) q, Rq r / r
  let d₀ : ℝ := c₁
  let d₁ : ℝ := -2 * c_ln
  let d₂ : ℝ := -(Aq / 2) - Aq * Real.log q - c_inv - 2 * Aq
  have hsplit_int : ∀ {h : ℝ → ℝ} {p : ℝ}, 0 < p → p < q → IntegrableOn h (Ioo (0 : ℝ) q) →
      ∫ r in Ioo p q, h r = (∫ r in Ioo (0 : ℝ) q, h r) - ∫ r in Ioo (0 : ℝ) p, h r := by
    intro h p hp0 hpq hint
    have hu : Ioo (0 : ℝ) p ∪ Ico p q = Ioo (0 : ℝ) q := Ioo_union_Ico_eq_Ioo hp0 hpq.le
    have hdisj : Disjoint (Ioo (0 : ℝ) p) (Ico p q) :=
      disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
    have hadd := setIntegral_union hdisj measurableSet_Ico
      (hint.mono_set (Ioo_subset_Ioo_right hpq.le))
      (hint.mono_set fun r hr => ⟨hp0.trans_le hr.1, hr.2⟩)
    rw [hu, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm] at hadd
    linarith
  let K_in : ℝ := (2 / 5 : ℝ) * (C_poly + 2 * C_log) + 2 * (C_poly + 2 * C_log) +
    (16 / 3 : ℝ) * (C_poly + 4 * C_log) + (4 / 3 : ℝ) * (2 * C_poly + 16 * C_log)
  refine ⟨d₀, d₁, d₂, K_in, by positivity, fun p hp => ?_⟩
  have hp0 : 0 < p := hp.1
  have hp_lt_q : p < q := hp.2.trans_le hp₀_le_q
  have hp_le_1 : p ≤ 1 := hp.2.le.trans (hp₀_half.trans (by norm_num))
  have hsub_pq : Ioo p q ⊆ Ioo (0 : ℝ) q := fun r hr => ⟨hp.1.trans hr.1, hr.2⟩
  have hsub_0p : Ioo (0 : ℝ) p ⊆ Ioo (0 : ℝ) q := Ioo_subset_Ioo_right hp_lt_q.le
  have hI_div_int : IntegrableOn (fun r => gq r / r) (Ioo p q) := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Mq / p)).mono'
      (by dsimp only [gq]; fun_prop : Measurable fun r : ℝ => gq r / r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1 := (ds4_g_tilde_bounds (hp.1.trans hr.1) hr.2 hq1).1
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h1.1, abs_of_pos (hp.1.trans hr.1)]
    exact div_le_div₀ hMq.le h1.2 hp.1 hr.1.le
  have hexpand : ∫ r in Ioo p q, gq r * (r - p ^ 2 / r + 2 * p * Real.log (p / r)) =
      (∫ r in Ioo p q, r * gq r) -
      p ^ 2 * (∫ r in Ioo p q, gq r / r) +
      (2 * p * Real.log p) * (∫ r in Ioo p q, gq r) -
      (2 * p) * (∫ r in Ioo p q, gq r * Real.log r) := by
    have hcon : EqOn (fun r => gq r * (r - p ^ 2 / r + 2 * p * Real.log (p / r)))
        (fun r => ((r * gq r - p ^ 2 * (gq r / r)) + (2 * p * Real.log p) * gq r) -
          (2 * p) * (gq r * Real.log r)) (Ioo p q) := by
      intro r hr
      dsimp only
      rw [Real.log_div hp.1.ne' (hp.1.trans hr.1).ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcon]
    have i1 := hr_gq_int.mono_set hsub_pq
    have i2 : IntegrableOn (fun r => p ^ 2 * (gq r / r)) (Ioo p q) := hI_div_int.const_mul (p ^ 2)
    have i3 : IntegrableOn (fun r => 2 * p * Real.log p * gq r) (Ioo p q) :=
      (hgq_int.mono_set hsub_pq).const_mul (2 * p * Real.log p)
    have i4 : IntegrableOn (fun r => 2 * p * (gq r * Real.log r)) (Ioo p q) :=
      (hgq_log_int.mono_set hsub_pq).const_mul (2 * p)
    have i12 : IntegrableOn (fun r => r * gq r - p ^ 2 * (gq r / r)) (Ioo p q) := i1.sub i2
    have i123 : IntegrableOn
        (fun r => r * gq r - p ^ 2 * (gq r / r) + 2 * p * Real.log p * gq r) (Ioo p q) :=
      i12.add i3
    rw [integral_sub i123 i4, integral_add i12 i3, integral_sub i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hI1 : (∫ r in Ioo p q, r * gq r) =
      c₁ - Aq / 2 * p ^ 2 - ∫ r in Ioo (0 : ℝ) p, r * Rq r := by
    rw [hsplit_int hp.1 hp_lt_q hr_gq_int]
    have hsplit_r : ∫ r in Ioo (0 : ℝ) p, r * gq r =
        (∫ r in Ioo (0 : ℝ) p, r * Aq) + ∫ r in Ioo (0 : ℝ) p, r * Rq r := by
      have hcon : (fun r => r * gq r) = fun r => r * Aq + r * Rq r := by
        funext r; dsimp only [Rq]; ring
      rw [hcon]
      have ia : IntegrableOn (fun r => r * Aq) (Ioo (0 : ℝ) p) :=
        ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have ib : IntegrableOn (fun r => r * Rq r) (Ioo (0 : ℝ) p) := by
        have heq : (fun r => r * Rq r) = fun r => r * gq r - r * Aq := by
          funext r; dsimp only [Rq]; ring
        rw [heq]
        exact (hr_gq_int.mono_set hsub_0p).sub ia
      exact integral_add ia ib
    have hlin : ∫ r in Ioo (0 : ℝ) p, r * Aq = Aq / 2 * p ^ 2 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp.1.le,
        intervalIntegral.integral_mul_const]
      have hp1 := integral_pow (a := (0 : ℝ)) (b := p) 1
      simp only [pow_one, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hp1
      rw [hp1]; ring
    rw [hsplit_r, hlin]; ring
  have hI0 : (∫ r in Ioo p q, gq r) =
      Vq - Aq * p - ∫ r in Ioo (0 : ℝ) p, Rq r := by
    have hgt_val : ∫ r in Ioo (0 : ℝ) q, gq r = Vq := by
      dsimp only [Vq]
      rw [← ds4_g_tilde_integral hq0 hq1]
      exact setIntegral_congr_fun measurableSet_Ioo fun r hr =>
        (ite_eq_left (⟨hr.1, hr.2.trans hq1, hq0⟩ : 0 < r ∧ r < 1 ∧ 0 < q)).symm
    rw [hsplit_int hp.1 hp_lt_q hgq_int, hgt_val]
    have hsplit_0 : ∫ r in Ioo (0 : ℝ) p, gq r =
        (∫ _r in Ioo (0 : ℝ) p, Aq) + ∫ r in Ioo (0 : ℝ) p, Rq r := by
      have hcon : gq = fun r => Aq + Rq r := by funext r; dsimp only [Rq]; ring
      rw [hcon]
      exact integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hRq_int.mono_set hsub_0p)
    have hconst : ∫ _r in Ioo (0 : ℝ) p, Aq = Aq * p := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [hp.1])]
      ring
    rw [hsplit_0, hconst]; ring
  have hIln : (∫ r in Ioo p q, gq r * Real.log r) =
      c_ln - Aq * (p * Real.log p - p) - ∫ r in Ioo (0 : ℝ) p, Rq r * Real.log r := by
    rw [hsplit_int hp.1 hp_lt_q hgq_log_int]
    have hlog_int_p : IntegrableOn Real.log (Ioo (0 : ℝ) p) :=
      (ds4_integrableOn_log hp.1 hp_le_1).congr_fun (fun r hr => ite_eq_left hr.1) measurableSet_Ioo
    have hlog_val_p : ∫ r in Ioo (0 : ℝ) p, Real.log r = p * Real.log p - p := by
      rw [← ds4_integral_Ioo_log hp.1 hp_le_1]
      exact setIntegral_congr_fun measurableSet_Ioo fun r hr => (ite_eq_left hr.1).symm
    have hsplit_ln : ∫ r in Ioo (0 : ℝ) p, gq r * Real.log r =
        (∫ r in Ioo (0 : ℝ) p, Aq * Real.log r) +
          ∫ r in Ioo (0 : ℝ) p, Rq r * Real.log r := by
      have hcon : (fun r => gq r * Real.log r) = fun r => Aq * Real.log r + Rq r * Real.log r := by
        funext r; dsimp only [Rq]; ring
      rw [hcon]
      exact integral_add (hlog_int_p.const_mul Aq) (hRq_log_int.mono_set hsub_0p)
    rw [hsplit_ln, integral_const_mul, hlog_val_p]
    ring
  have hIinv : (∫ r in Ioo p q, gq r / r) =
      Aq * (Real.log q - Real.log p) + c_inv - ∫ r in Ioo (0 : ℝ) p, Rq r / r := by
    have hsplit_inv : ∫ r in Ioo p q, gq r / r =
        (∫ r in Ioo p q, Aq / r) + ∫ r in Ioo p q, Rq r / r := by
      have hcon : (fun r => gq r / r) = fun r => Aq / r + Rq r / r := by
        funext r; dsimp only [Rq]; ring
      rw [hcon]
      have h1 : IntegrableOn (fun r => Aq / r) (Ioo p q) := by
        have hc : ContinuousOn (fun r => Aq / r) (Icc p q) :=
          continuousOn_const.div continuousOn_id fun r (hr : r ∈ Icc p q) => (hp.1.trans_le hr.1).ne'
        exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      exact integral_add h1 (hRq_div_int.mono_set hsub_pq)
    have hlog_pq : ∫ r in Ioo p q, Aq / r = Aq * (Real.log q - Real.log p) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp_lt_q.le]
      have heq_mul : (fun r : ℝ => Aq / r) = fun r => Aq * r⁻¹ := by
        funext r; rw [div_eq_mul_inv]
      rw [heq_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hp.1 hq0, Real.log_div hq0.ne' hp.1.ne']
    rw [hsplit_inv, hlog_pq, hsplit_int hp.1 hp_lt_q hRq_div_int]
    ring
  have hdiff_eq : (∫ r in Ioo p q, gq r * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) -
      (d₀ + d₁ * p + d₂ * p ^ 2 + (2 * Vq * p + Aq * p ^ 2) * Real.log p) =
      -(∫ r in Ioo (0 : ℝ) p, r * Rq r) +
      p ^ 2 * (∫ r in Ioo (0 : ℝ) p, Rq r / r) -
      (2 * p * Real.log p) * (∫ r in Ioo (0 : ℝ) p, Rq r) +
      (2 * p) * (∫ r in Ioo (0 : ℝ) p, Rq r * Real.log r) := by
    rw [hexpand, hI1, hI0, hIln, hIinv]
    dsimp only [d₀, d₁, d₂]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr =>
    ite_eq_left ⟨hp.1.trans hr.1, hr.2.trans hq1⟩]
  change |(∫ r in Ioo p q, gq r * (r - p ^ 2 / r + 2 * p * Real.log (p / r))) -
    (d₀ + d₁ * p + d₂ * p ^ 2 + (2 * Vq * p + Aq * p ^ 2) * Real.log p)| ≤ _
  rw [hdiff_eq]
  have herr := ds4_action_core_err_bound hp0 hp_le_1 hC_poly_nn hC_log_nn fun r hr =>
    hRq_div_bd r (hsub_0p hr)
  rwa [setIntegral_congr_fun measurableSet_Ioo fun r hr => ite_eq_left hr.1,
    setIntegral_congr_fun measurableSet_Ioo fun r hr => ite_eq_left hr.1] at herr

private theorem ds4_double_1d_master_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto
      (fun ρ : ℝ =>
        if 0 ≤ ρ then
          bdElementCoefficient 4 * Real.sqrt ρ *
            (ds4VolP q -
              ρ * ∫ r in Ioo (0 : ℝ) q,
                (if 0 < r ∧ r < 1 ∧ 0 < q then
                  4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
                else 0) *
                  ∫ p in Ioo (0 : ℝ) r,
                    (if 0 < p ∧ p < 1 ∧ 0 < r then
                      4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
                    else 0) *
                      layerKernel (ρ * ds4VolP p))
        else 0)
      atTop
      (𝓝 (6 * ds4VolP q + 4 * Real.pi * q)) := by
  let Fq : ℝ → ℝ := fun p =>
    ∫ r in Ioo p q,
      (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
        (4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r)))
  let Vq : ℝ := ds4VolP q
  let Aq : ℝ := 4 * Real.pi * q
  let p₀ : ℝ := min (q / 2) (1 / 2)
  have hp₀ : 0 < p₀ := lt_min (by positivity) (by norm_num)
  have hp₀_le_q : p₀ ≤ q := (min_le_left _ _).trans (by linarith)
  have hp₀_half : p₀ ≤ 1 / 2 := min_le_right _ _
  have hFq_int : IntegrableOn Fq (Ioo (0 : ℝ) q) :=
    (ds4_action_profile_integrable hq0 hq1).congr_fun
      (fun p hp => setIntegral_congr_fun measurableSet_Ioo fun r hr => by
        rw [ite_eq_left ⟨hp.1.trans hr.1, hr.2.trans hq1, hq0⟩,
          ite_eq_left ⟨hp.1, hp.2.trans hq1, hp.1.trans hr.1⟩])
      measurableSet_Ioo
  obtain ⟨d₀, d₁, d₂, C_in, hC_in_nn, hC_in0⟩ := ds4_action_core_approx hq0 hq1
  have hC_in : ∀ p ∈ Ioo (0 : ℝ) (min (q / 2) (1 / 2)),
      |(∫ r in Ioo p q,
          (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
            (r - p ^ 2 / r + 2 * p * Real.log (p / r))) -
        (d₀ + d₁ * p + d₂ * p ^ 2 +
          (2 * ds4VolP q * p + 4 * Real.pi * q * p ^ 2) * Real.log p)| ≤
        C_in * (p ^ 2 * Real.sqrt p) := fun p hp => by
    have h := hC_in0 p hp
    rwa [setIntegral_congr_fun measurableSet_Ioo fun r hr =>
      ite_eq_left ⟨hp.1.trans hr.1, hr.2.trans hq1⟩] at h
  let A₀ : ℝ := 4 * Real.pi * d₀
  let A₁ : ℝ := 4 * Real.pi * (4 * d₀ + d₁)
  let A₂ : ℝ := 4 * Real.pi * (10 * d₀ + 4 * d₁ + d₂)
  let B₁ : ℝ := 8 * Real.pi * Vq
  let B₂ : ℝ := 32 * Real.pi * Vq + 4 * Real.pi * Aq
  let P0 : ℝ := |d₀| + |d₁| + |d₂| + 2 * (2 * |Vq| + |Aq|)
  let C_tot : ℝ := 4 * Real.pi * (16 * C_in + 1024 * P0 + 10 * |d₁| + 14 * |d₂| +
    20 * (2 * |Vq|) + 28 * |Aq|)
  have hFq_approx : ∀ p ∈ Ioo (0 : ℝ) p₀,
      |Fq p - (A₀ + A₁ * p + A₂ * p ^ 2 + (B₁ * p + B₂ * p ^ 2) * Real.log p)| ≤
        C_tot * (p ^ 2 * Real.sqrt p) := by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hp_half : p ≤ 1 / 2 := hp.2.le.trans hp₀_half
    have hp1 : p ≤ 1 := hp_half.trans (by norm_num)
    have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
    have h1p_pos : 0 < 1 - p := by linarith
    have hpow_le16 : ((1 - p) ^ 4)⁻¹ ≤ 16 := by
      have hge : (1 / 16 : ℝ) ≤ (1 - p) ^ 4 := by
        calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
          _ ≤ (1 - p) ^ 4 := pow_le_pow_left₀ (by norm_num) h1p 4
      rw [inv_le_comm₀ (pow_pos h1p_pos 4) (by norm_num : (0 : ℝ) < 16)]
      linarith
    have hFq_fac : Fq p = 4 * Real.pi * ((1 - p) ^ 4)⁻¹ *
        ∫ r in Ioo p q,
          (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
            (r - p ^ 2 / r + 2 * p * Real.log (p / r)) := by
      dsimp only [Fq]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      ring
    let S : ℝ := ∫ r in Ioo p q,
      (4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))) *
        (r - p ^ 2 / r + 2 * p * Real.log (p / r))
    let P : ℝ := d₀ + d₁ * p + d₂ * p ^ 2 + (2 * Vq * p + Aq * p ^ 2) * Real.log p
    have hSP : |S - P| ≤ C_in * (p ^ 2 * Real.sqrt p) := hC_in p hp
    have hP_bd : |P| ≤ P0 := by
      have hplog : |p * Real.log p| ≤ 2 := by
        have hl := (ds4_abs_log_le_two_div_sqrt hp.1 hp1).1
        have hsr : Real.sqrt p ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp1
        rw [abs_mul, abs_of_pos hp.1]
        have hm := mul_le_mul_of_nonneg_left hl hp.1.le
        have hsr_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
        have hsimp : p * (2 / Real.sqrt p) = 2 * Real.sqrt p := by
          field_simp [hsr_ne]; rw [Real.sq_sqrt hp.1.le]
        linarith
      have h1 : |d₀ + d₁ * p + d₂ * p ^ 2| ≤ |d₀| + |d₁| + |d₂| := by
        have hp2 : p ^ 2 ≤ 1 := by nlinarith
        have t1 := abs_add_le (d₀ + d₁ * p) (d₂ * p ^ 2)
        have t2 := abs_add_le d₀ (d₁ * p)
        rw [abs_mul, abs_of_pos hp.1] at t2
        rw [abs_mul, abs_of_nonneg (sq_nonneg p)] at t1
        nlinarith [sq_nonneg p, abs_nonneg d₁, abs_nonneg d₂]
      have h2 : |(2 * Vq * p + Aq * p ^ 2) * Real.log p| ≤ 2 * (2 * |Vq| + |Aq|) := by
        have heq : (2 * Vq * p + Aq * p ^ 2) * Real.log p = (2 * Vq + Aq * p) * (p * Real.log p) := by
          ring
        rw [heq, abs_mul]
        have hcoeff : |2 * Vq + Aq * p| ≤ 2 * |Vq| + |Aq| := by
          have t := abs_add_le (2 * Vq) (Aq * p)
          have h2v : |2 * Vq| = 2 * |Vq| := by rw [abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos]
          have hap : |Aq * p| = |Aq| * p := by rw [abs_mul, abs_of_pos hp.1]
          rw [h2v, hap] at t
          nlinarith [abs_nonneg Aq]
        have hm := mul_le_mul hcoeff hplog (abs_nonneg _) (by positivity)
        linarith
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hpoly_rem : |(1 + 4 * p + 10 * p ^ 2) * P -
        (d₀ + (4 * d₀ + d₁) * p + (10 * d₀ + 4 * d₁ + d₂) * p ^ 2 +
          (2 * Vq * p + (8 * Vq + Aq) * p ^ 2) * Real.log p)| ≤
        (10 * |d₁| + 14 * |d₂| + 20 * (2 * |Vq|) + 28 * |Aq|) * (p ^ 2 * Real.sqrt p) := by
      have hexp : (1 + 4 * p + 10 * p ^ 2) * P -
          (d₀ + (4 * d₀ + d₁) * p + (10 * d₀ + 4 * d₁ + d₂) * p ^ 2 +
            (2 * Vq * p + (8 * Vq + Aq) * p ^ 2) * Real.log p) =
          10 * d₁ * p ^ 3 + d₂ * (4 * p ^ 3 + 10 * p ^ 4) +
          (2 * Vq) * (10 * p ^ 3 * Real.log p) + Aq * (4 * p ^ 3 * Real.log p + 10 * p ^ 4 * Real.log p) := by
        dsimp only [P]; ring
      rw [hexp]
      have hsr : Real.sqrt p ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp1
      have hp3 : p ^ 3 ≤ p ^ 2 * Real.sqrt p := by
        have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.1.le
        have : p ≤ Real.sqrt p := by nlinarith [Real.sqrt_nonneg p]
        nlinarith [sq_nonneg p]
      have hp4 : p ^ 4 ≤ p ^ 2 * Real.sqrt p := by
        have h43 : p ^ 4 ≤ p ^ 3 := by nlinarith [pow_nonneg hp0.le 3]
        linarith
      have hlogp : |Real.log p| ≤ 2 / Real.sqrt p := (ds4_abs_log_le_two_div_sqrt hp.1 hp1).1
      have hp3log : |p ^ 3 * Real.log p| ≤ 2 * (p ^ 2 * Real.sqrt p) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hp.1.le 3)]
        have hm := mul_le_mul_of_nonneg_left hlogp (pow_nonneg hp.1.le 3)
        have hsr_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
        have hsimp : p ^ 3 * (2 / Real.sqrt p) = 2 * (p ^ 2 * Real.sqrt p) := by
          field_simp [hsr_ne]; rw [Real.sq_sqrt hp.1.le]
        linarith
      have hp4log : |p ^ 4 * Real.log p| ≤ 2 * (p ^ 2 * Real.sqrt p) := by
        rw [show p ^ 4 * Real.log p = p * (p ^ 3 * Real.log p) by ring, abs_mul,
          abs_of_pos hp.1]
        have hm := mul_le_mul_of_nonneg_left hp3log hp.1.le
        nlinarith [show 0 ≤ p ^ 2 * Real.sqrt p by positivity]
      have t1 := abs_add_le
        (10 * d₁ * p ^ 3 + d₂ * (4 * p ^ 3 + 10 * p ^ 4) + (2 * Vq) * (10 * p ^ 3 * Real.log p))
        (Aq * (4 * p ^ 3 * Real.log p + 10 * p ^ 4 * Real.log p))
      have t2 := abs_add_le
        (10 * d₁ * p ^ 3 + d₂ * (4 * p ^ 3 + 10 * p ^ 4))
        ((2 * Vq) * (10 * p ^ 3 * Real.log p))
      have t3 := abs_add_le (10 * d₁ * p ^ 3) (d₂ * (4 * p ^ 3 + 10 * p ^ 4))
      have a1 : |10 * d₁ * p ^ 3| ≤ 10 * |d₁| * (p ^ 2 * Real.sqrt p) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_of_nonneg (pow_nonneg hp.1.le 3)]
        exact mul_le_mul_of_nonneg_left hp3 (by positivity)
      have a2 : |d₂ * (4 * p ^ 3 + 10 * p ^ 4)| ≤ 14 * |d₂| * (p ^ 2 * Real.sqrt p) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * p ^ 3 + 10 * p ^ 4)]
        nlinarith [abs_nonneg d₂]
      have a3 : |(2 * Vq) * (10 * p ^ 3 * Real.log p)| ≤
          20 * (2 * |Vq|) * (p ^ 2 * Real.sqrt p) := by
        rw [show (2 * Vq) * (10 * p ^ 3 * Real.log p) = (2 * Vq) * (10 * (p ^ 3 * Real.log p)) by ring,
          abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        have hm := mul_le_mul_of_nonneg_left hp3log (by positivity : 0 ≤ 2 * |Vq| * 10)
        linarith
      have a4 : |Aq * (4 * p ^ 3 * Real.log p + 10 * p ^ 4 * Real.log p)| ≤
          28 * |Aq| * (p ^ 2 * Real.sqrt p) := by
        rw [abs_mul]
        have hi : |4 * p ^ 3 * Real.log p + 10 * p ^ 4 * Real.log p| ≤
            28 * (p ^ 2 * Real.sqrt p) := by
          have u := abs_add_le (4 * (p ^ 3 * Real.log p)) (10 * (p ^ 4 * Real.log p))
          have u1 : |4 * (p ^ 3 * Real.log p)| = 4 * |p ^ 3 * Real.log p| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have u2 : |10 * (p ^ 4 * Real.log p)| = 10 * |p ^ 4 * Real.log p| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
          rw [u1, u2] at u
          have heq : 4 * p ^ 3 * Real.log p + 10 * p ^ 4 * Real.log p =
              4 * (p ^ 3 * Real.log p) + 10 * (p ^ 4 * Real.log p) := by ring
          rw [heq]
          linarith
        have hm := mul_le_mul_of_nonneg_left hi (abs_nonneg Aq)
        linarith
      linarith
    have hsplit_all : Fq p - (A₀ + A₁ * p + A₂ * p ^ 2 + (B₁ * p + B₂ * p ^ 2) * Real.log p) =
        4 * Real.pi *
          (((1 - p) ^ 4)⁻¹ * (S - P) +
           (((1 - p) ^ 4)⁻¹ - (1 + 4 * p + 10 * p ^ 2)) * P +
           ((1 + 4 * p + 10 * p ^ 2) * P -
            (d₀ + (4 * d₀ + d₁) * p + (10 * d₀ + 4 * d₁ + d₂) * p ^ 2 +
              (2 * Vq * p + (8 * Vq + Aq) * p ^ 2) * Real.log p))) := by
      rw [hFq_fac]
      dsimp only [S, A₀, A₁, A₂, B₁, B₂]
      ring
    rw [hsplit_all, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    have hb1 : |((1 - p) ^ 4)⁻¹ * (S - P)| ≤ 16 * C_in * (p ^ 2 * Real.sqrt p) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos h1p_pos 4))]
      have hm := mul_le_mul hpow_le16 hSP (abs_nonneg _) (by norm_num)
      linarith
    have hb2 : |(((1 - p) ^ 4)⁻¹ - (1 + 4 * p + 10 * p ^ 2)) * P| ≤
        1024 * P0 * (p ^ 2 * Real.sqrt p) := by
      rw [abs_mul]
      have hinv := (ds4_inv_one_sub_pow_four_approx hp.1.le hp_half).1
      have hp3 : p ^ 3 ≤ p ^ 2 * Real.sqrt p := by
        have hsr : Real.sqrt p ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp1
        have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.1.le
        have : p ≤ Real.sqrt p := by nlinarith [Real.sqrt_nonneg p]
        nlinarith [sq_nonneg p]
      have h1 : |((1 - p) ^ 4)⁻¹ - (1 + 4 * p + 10 * p ^ 2)| ≤ 1024 * (p ^ 2 * Real.sqrt p) :=
        hinv.trans (by nlinarith)
      have hm := mul_le_mul h1 hP_bd (abs_nonneg _) (by positivity)
      linarith
    have htri1 := abs_add_le
      (((1 - p) ^ 4)⁻¹ * (S - P) + (((1 - p) ^ 4)⁻¹ - (1 + 4 * p + 10 * p ^ 2)) * P)
      ((1 + 4 * p + 10 * p ^ 2) * P -
        (d₀ + (4 * d₀ + d₁) * p + (10 * d₀ + 4 * d₁ + d₂) * p ^ 2 +
          (2 * Vq * p + (8 * Vq + Aq) * p ^ 2) * Real.log p))
    have htri2 := abs_add_le (((1 - p) ^ 4)⁻¹ * (S - P))
      ((((1 - p) ^ 4)⁻¹ - (1 + 4 * p + 10 * p ^ 2)) * P)
    dsimp only [C_tot]
    nlinarith [Real.pi_pos]
  have hmaster := ds4_master_tendsto (F := Fq) (p₀ := p₀) (pmax := q)
    (A₀ := A₀) (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) (C := C_tot)
    hp₀ hp₀_le_q hq1 (by positivity) hFq_int hFq_approx
  have hneg := hmaster.neg
  have hlim_eq : -((B₁ - B₂) / (4 * Real.pi)) = 6 * Vq + Aq := by
    dsimp only [B₁, B₂]
    field_simp [Real.pi_pos.ne']
    ring
  rw [hlim_eq] at hneg
  refine hneg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  unfold ds4MasterOp
  rw [ite_eq_left hρ.le, bdElementCoefficient_four, ds4_double_1d_fubini hq0 hq1 hρ]
  have hB1_div : B₁ / (8 * Real.pi) = Vq := by
    dsimp only [B₁]
    field_simp [Real.pi_pos.ne']
  rw [hB1_div]
  have hFq_eq : ∀ p ∈ Ioo (0 : ℝ) q,
      ∫ r in Ioo p q,
        (if 0 < r ∧ r < 1 ∧ 0 < q then
          4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
        else 0) *
          (if 0 < p ∧ p < 1 ∧ 0 < r then
            4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
          else 0) = Fq p := fun p hp =>
    setIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [ite_eq_left ⟨hp.1.trans hr.1, hr.2.trans hq1, hq0⟩,
        ite_eq_left ⟨hp.1, hp.2.trans hq1, hp.1.trans hr.1⟩]
  have hR_eq : (∫ p in Ioo (0 : ℝ) q,
      layerKernel (ρ * ds4VolP p) *
        ∫ r in Ioo p q,
          (if 0 < r ∧ r < 1 ∧ 0 < q then
            4 * Real.pi / (1 - r) ^ 4 * (q - r ^ 2 / q + 2 * r * Real.log (r / q))
          else 0) *
            (if 0 < p ∧ p < 1 ∧ 0 < r then
              4 * Real.pi / (1 - p) ^ 4 * (r - p ^ 2 / r + 2 * p * Real.log (p / r))
            else 0)) =
      ∫ p in Ioo (0 : ℝ) q, layerKernel (ρ * ds4VolP p) * Fq p :=
    setIntegral_congr_fun measurableSet_Ioo fun p hp => by rw [hFq_eq p hp]
  rw [hR_eq]
  ring

private theorem ds4_invariant_pos {p q : Event4} (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q) :
    p.1 < 0 ∧ 0 < deSitter4DiamondInvariant p q ∧
      deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) ∈ Ioo (0 : ℝ) 1 := by
  have hlt : ‖q.2 - p.2‖ < q.1 - p.1 := hpq
  have hp1 : p.1 < 0 := by linarith [norm_nonneg (q.2 - p.2)]
  have hnum : 0 < (q.1 - p.1) ^ 2 - ‖q.2 - p.2‖ ^ 2 := by nlinarith [norm_nonneg (q.2 - p.2)]
  have hden : 0 < 4 * p.1 * q.1 := by nlinarith
  have hσ : 0 < deSitter4DiamondInvariant p q := div_pos hnum hden
  refine ⟨hp1, hσ, div_pos hσ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem ds4_invariant_symm (u v : Event4) :
    deSitter4DiamondInvariant u v = deSitter4DiamondInvariant v u := by
  unfold deSitter4DiamondInvariant
  rw [norm_sub_rev]
  ring

private theorem ds4_diamondVolume_one_eq_ds4VolP {p q : Event4} (hq : q.1 < 0)
    (hpq : p ∈ chronologicalPast q) :
    deSitter4DiamondVolume 1 p q =
      ds4VolP (deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q)) ∧
    0 < deSitter4DiamondInvariant p q := by
  have hσ := (ds4_invariant_pos hq hpq).2.1
  refine ⟨?_, hσ⟩
  have h1σ : 0 < 1 + deSitter4DiamondInvariant p q := by linarith
  have hsub : 1 - deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) =
      (1 + deSitter4DiamondInvariant p q)⁻¹ := by
    field_simp [h1σ.ne']
    ring
  unfold deSitter4DiamondVolume ds4VolP deSitter4DiamondInvariant
  rw [one_pow, mul_one]
  change 4 * Real.pi / 3 * (Real.log (1 + deSitter4DiamondInvariant p q) -
      deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q)) =
    4 * Real.pi / 3 * (-Real.log (1 - deSitter4DiamondInvariant p q /
      (1 + deSitter4DiamondInvariant p q)) -
      deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q))
  rw [hsub, Real.log_inv, neg_neg]

private theorem ds4_scaleTranslate_image_openInterval {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    (y x : Event4) :
    (fun z : Event4 => (lam * z.1, a + lam • z.2)) '' openInterval y x =
      openInterval (lam * y.1, a + lam • y.2) (lam * x.1, a + lam • x.2) := by
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change ‖a + lam • z.2 - (a + lam • y.2)‖ < lam * z.1 - lam * y.1
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub]
      exact mul_lt_mul_of_pos_left h1 hlam
    · change ‖a + lam • x.2 - (a + lam • z.2)‖ < lam * x.1 - lam * z.1
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub]
      exact mul_lt_mul_of_pos_left h2 hlam
  · rintro ⟨h1, h2⟩
    refine ⟨(lam⁻¹ * w.1, lam⁻¹ • (w.2 - a)), ⟨?_, ?_⟩, ?_⟩
    · change ‖lam⁻¹ • (w.2 - a) - y.2‖ < lam⁻¹ * w.1 - y.1
      have hs : lam⁻¹ • (w.2 - a) - y.2 = lam⁻¹ • (w.2 - (a + lam • y.2)) := by
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hlam.ne']; ring
      rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      have h1' : ‖w.2 - (a + lam • y.2)‖ < lam * (lam⁻¹ * w.1 - y.1) := by
        have hraw : ‖w.2 - (a + lam • y.2)‖ < w.1 - lam * y.1 := h1
        have heq : w.1 - lam * y.1 = lam * (lam⁻¹ * w.1 - y.1) := by field_simp [hlam.ne']
        rwa [← heq]
      have hmul := mul_lt_mul_of_pos_left h1' (inv_pos.mpr hlam)
      rwa [inv_mul_cancel_left₀ hlam.ne'] at hmul
    · change ‖x.2 - lam⁻¹ • (w.2 - a)‖ < x.1 - lam⁻¹ * w.1
      have hs : x.2 - lam⁻¹ • (w.2 - a) = lam⁻¹ • ((a + lam • x.2) - w.2) := by
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hlam.ne']; ring
      rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      have h2' : ‖a + lam • x.2 - w.2‖ < lam * (x.1 - lam⁻¹ * w.1) := by
        have hraw : ‖a + lam • x.2 - w.2‖ < lam * x.1 - w.1 := h2
        have heq : lam * x.1 - w.1 = lam * (x.1 - lam⁻¹ * w.1) := by field_simp [hlam.ne']
        rwa [← heq]
      have hmul := mul_lt_mul_of_pos_left h2' (inv_pos.mpr hlam)
      rwa [inv_mul_cancel_left₀ hlam.ne'] at hmul
    · refine Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) ?_
      change a + lam • (lam⁻¹ • (w.2 - a)) = w.2
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]

private theorem ds4_invariant_scaleTranslate {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    (u v : Event4) :
    deSitter4DiamondInvariant (lam * u.1, a + lam • u.2) (lam * v.1, a + lam • v.2) =
      deSitter4DiamondInvariant u v := by
  unfold deSitter4DiamondInvariant
  dsimp only
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
  field_simp [hlam.ne']

private theorem ds4_integral_scaleTranslate {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    {S : Set Event4} (hS : MeasurableSet S) {F : Event4 → ℝ} (hF : Measurable F) :
    ∫ w in (fun z : Event4 => (lam * z.1, a + lam • z.2)) '' S, F w ∂deSitter4Measure 1 =
      ∫ z in S, F (lam * z.1, a + lam • z.2) ∂deSitter4Measure 1 := by
  let Φ : Event4 → Event4 := fun z => (lam * z.1, a + lam • z.2)
  let he : Homeomorph Event4 Event4 :=
    (Homeomorph.smulOfNeZero lam hlam.ne').trans (Homeomorph.addLeft ((0 : ℝ), a))
  have hΦ_eq : (he : Event4 → Event4) = Φ := by
    funext z; ext <;> simp [he, Φ]
  have hmeas_img : ∀ {U : Set Event4}, MeasurableSet U →
      deSitter4Measure 1 (Φ '' U) = deSitter4Measure 1 U := by
    intro U hU
    have himg_m : MeasurableSet (Φ '' U) := by
      rw [← hΦ_eq]; exact he.measurableEmbedding.measurableSet_image.mpr hU
    have hderiv : ∀ z : Event4, HasFDerivAt Φ (lam • ContinuousLinearMap.id ℝ Event4) z := by
      intro z
      have hlin : Φ = fun w : Event4 => ((0 : ℝ), a) + lam • w := by
        funext w; ext <;> simp [Φ]
      rw [hlin]
      exact ((hasFDerivAt_id z).const_smul lam).const_add ((0 : ℝ), a)
    have hdet : LinearMap.det (lam • ContinuousLinearMap.id ℝ Event4).toLinearMap = lam ^ 4 := by
      change LinearMap.det (lam • (LinearMap.id : Event4 →ₗ[ℝ] Event4)) = lam ^ 4
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      have hdim : Module.finrank ℝ Event4 = 4 := by
        rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      rw [hdim]
    have hinj : Function.Injective Φ := by rw [← hΦ_eq]; exact he.injective
    have := volume_event_isAddHaar
    rw [deSitter4Measure, withDensity_apply _ himg_m, withDensity_apply _ hU,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU
        (fun z _ => (hderiv z).hasFDerivWithinAt) hinj.injOn]
    refine setLIntegral_congr_fun hU fun z _ => ?_
    rw [ContinuousLinearMap.det, hdet, abs_of_pos (pow_pos hlam 4),
      ← ENNReal.ofReal_mul (pow_nonneg hlam.le 4)]
    congr 1
    simp only [Φ, one_mul, mul_pow]
    by_cases hz : z.1 = 0
    · simp [hz]
    · field_simp [hlam.ne', hz]
  have hΦ_meas : Measurable Φ := by rw [← hΦ_eq]; exact he.measurable
  have hmap : ((deSitter4Measure 1).restrict S).map Φ =
      (deSitter4Measure 1).restrict (Φ '' S) := by
    refine Measure.ext fun T hT => ?_
    have himg_S : MeasurableSet (Φ '' S) := by
      rw [← hΦ_eq]; exact he.measurableEmbedding.measurableSet_image.mpr hS
    rw [Measure.map_apply hΦ_meas hT, Measure.restrict_apply (hΦ_meas hT),
      Measure.restrict_apply hT]
    have hpre : Φ '' (Φ ⁻¹' T ∩ S) = T ∩ Φ '' S := by
      ext w
      constructor
      · rintro ⟨z, ⟨hzT, hzS⟩, rfl⟩; exact ⟨hzT, z, hzS, rfl⟩
      · rintro ⟨hwT, z, hzS, rfl⟩; exact ⟨z, ⟨hwT, hzS⟩, rfl⟩
    rw [← hmeas_img ((hΦ_meas hT).inter hS), hpre]
  rw [← hmap, integral_map hΦ_meas.aemeasurable hF.aestronglyMeasurable]

private theorem ds4_inv_basic {z : Event4} (hz : z ∈ pastCone) :
    0 < z.1 ^ 2 - ‖z.2‖ ^ 2 ∧
    (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z ∈ pastCone ∧
    (((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).1 ^ 2 - ‖((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).2‖ ^ 2) =
      (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ ∧
    ((((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).1 ^ 2 - ‖((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).2‖ ^ 2)⁻¹ •
      ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z)) = z := by
  have h1 : ‖z.2‖ < -z.1 := hz
  have hq : 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2]
  have hmem : (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z ∈ pastCone := by
    change ‖(z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z.2‖ < -((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ * z.1)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_neg]
    exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hq)
  have hq_inv : ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).1 ^ 2 - ‖((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).2‖ ^ 2 =
      (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hq.le), mul_pow, ← mul_sub]
    field_simp [hq.ne']
  refine ⟨hq, hmem, hq_inv, ?_⟩
  rw [hq_inv, inv_inv, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]

private theorem ds4_inv_invariant {u v : Event4} (hu : u ∈ pastCone) (hv : v ∈ pastCone) :
    deSitter4DiamondInvariant ((u.1 ^ 2 - ‖u.2‖ ^ 2)⁻¹ • u) ((v.1 ^ 2 - ‖v.2‖ ^ 2)⁻¹ • v) =
      deSitter4DiamondInvariant u v ∧
    0 < u.1 ^ 2 - ‖u.2‖ ^ 2 ∧ 0 < v.1 ^ 2 - ‖v.2‖ ^ 2 := by
  have hqu := (ds4_inv_basic hu).1
  have hqv := (ds4_inv_basic hv).1
  refine ⟨?_, hqu, hqv⟩
  have hu1 : u.1 ≠ 0 := by have : ‖u.2‖ < -u.1 := hu; linarith [norm_nonneg u.2]
  have hv1 : v.1 ≠ 0 := by have : ‖v.2‖ < -v.1 := hv; linarith [norm_nonneg v.2]
  let qu := u.1 ^ 2 - ‖u.2‖ ^ 2
  let qv := v.1 ^ 2 - ‖v.2‖ ^ 2
  have hnum : (((v.1 ^ 2 - ‖v.2‖ ^ 2)⁻¹ • v).1 - ((u.1 ^ 2 - ‖u.2‖ ^ 2)⁻¹ • u).1) ^ 2 -
      ‖((v.1 ^ 2 - ‖v.2‖ ^ 2)⁻¹ • v).2 - ((u.1 ^ 2 - ‖u.2‖ ^ 2)⁻¹ • u).2‖ ^ 2 =
      ((v.1 - u.1) ^ 2 - ‖v.2 - u.2‖ ^ 2) / (qu * qv) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hqu.le), Real.norm_of_nonneg (inv_nonneg.mpr hqv.le),
      inner_smul_left, inner_smul_right, conj_trivial]
    dsimp only [qu, qv]
    field_simp [hqu.ne', hqv.ne']
    ring
  unfold deSitter4DiamondInvariant
  rw [hnum]
  simp only [Prod.smul_fst, smul_eq_mul]
  dsimp only [qu, qv]
  field_simp [hqu.ne', hqv.ne', hu1, hv1]

private theorem ds4_inv_chronologicalPast {u v : Event4} (hu : u ∈ pastCone) (hv : v ∈ pastCone)
    (huv : u ∈ chronologicalPast v) :
    (v.1 ^ 2 - ‖v.2‖ ^ 2)⁻¹ • v ∈ chronologicalPast ((u.1 ^ 2 - ‖u.2‖ ^ 2)⁻¹ • u) ∧
    0 < u.1 ^ 2 - ‖u.2‖ ^ 2 ∧ 0 < v.1 ^ 2 - ‖v.2‖ ^ 2 := by
  let qu := u.1 ^ 2 - ‖u.2‖ ^ 2
  let qv := v.1 ^ 2 - ‖v.2‖ ^ 2
  have hqu : 0 < qu := (ds4_inv_basic hu).1
  have hqv : 0 < qv := (ds4_inv_basic hv).1
  refine ⟨?_, hqu, hqv⟩
  have hlt : ‖v.2 - u.2‖ < v.1 - u.1 := huv
  have hqvu : 0 < (v.1 - u.1) ^ 2 - ‖v.2 - u.2‖ ^ 2 := by nlinarith [norm_nonneg (v.2 - u.2)]
  have hqinv : 0 < ((qu⁻¹ • u).1 - (qv⁻¹ • v).1) ^ 2 - ‖(qu⁻¹ • u).2 - (qv⁻¹ • v).2‖ ^ 2 := by
    have hnum : ((qu⁻¹ • u).1 - (qv⁻¹ • v).1) ^ 2 - ‖(qu⁻¹ • u).2 - (qv⁻¹ • v).2‖ ^ 2 =
        ((v.1 - u.1) ^ 2 - ‖v.2 - u.2‖ ^ 2) / (qu * qv) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hqu.le), Real.norm_of_nonneg (inv_nonneg.mpr hqv.le),
        inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm v.2 u.2]
      dsimp only [qu, qv] at hqu hqv ⊢
      field_simp [hqu.ne', hqv.ne']
      ring
    rw [hnum]
    exact div_pos hqvu (mul_pos hqu hqv)
  have htime : (qv⁻¹ • v).1 < (qu⁻¹ • u).1 := by
    change qv⁻¹ * v.1 < qu⁻¹ * u.1
    rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hqv hqu]
    let w : Event4 := v - u
    have hw1 : 0 < w.1 := by change 0 < v.1 - u.1; linarith [norm_nonneg (v.2 - u.2)]
    have hw2 : ‖w.2‖ < w.1 := hlt
    have hv2 : ‖v.2‖ < -v.1 := hv
    have hv1 : v.1 < 0 := by linarith [norm_nonneg v.2]
    have hqu_eq : qu = qv + (w.1 ^ 2 - ‖w.2‖ ^ 2) - 2 * (v.1 * w.1 - inner ℝ v.2 w.2) := by
      have hu1 : u.1 = v.1 - w.1 := by simp [w]
      have hu2 : u.2 = v.2 - w.2 := by simp [w]
      dsimp only [qu, qv]
      rw [hu1, hu2, norm_sub_sq_real]
      ring
    have hcs : |inner ℝ v.2 w.2| ≤ ‖v.2‖ * ‖w.2‖ := abs_real_inner_le_norm v.2 w.2
    have hinner_lb : -(2 * (-v.1) * (‖v.2‖ * ‖w.2‖)) ≤ -2 * v.1 * inner ℝ v.2 w.2 := by
      have hle : -(‖v.2‖ * ‖w.2‖) ≤ inner ℝ v.2 w.2 := neg_le_of_abs_le hcs
      nlinarith
    have hamgm : 2 * (-v.1) * ‖v.2‖ ≤ v.1 ^ 2 + ‖v.2‖ ^ 2 := by
      nlinarith [sq_nonneg (-v.1 - ‖v.2‖)]
    have hstep : 2 * (-v.1) * (‖v.2‖ * ‖w.2‖) ≤ w.1 * (v.1 ^ 2 + ‖v.2‖ ^ 2) := by
      have h0 : 0 ≤ 2 * (-v.1) * ‖v.2‖ := by nlinarith [norm_nonneg v.2]
      have h1 : 2 * (-v.1) * (‖v.2‖ * ‖w.2‖) = (2 * (-v.1) * ‖v.2‖) * ‖w.2‖ := by ring
      rw [h1, mul_comm w.1]
      exact (mul_le_mul_of_nonneg_left hw2.le h0).trans (mul_le_mul_of_nonneg_right hamgm hw1.le)
    have hdiff : u.1 * qv - v.1 * qu =
        (-v.1) * (w.1 ^ 2 - ‖w.2‖ ^ 2) +
          (w.1 * (v.1 ^ 2 + ‖v.2‖ ^ 2) - 2 * v.1 * inner ℝ v.2 w.2) := by
      have hu1 : u.1 = v.1 - w.1 := by simp [w]
      rw [hqu_eq, hu1]; dsimp only [qv]; ring
    nlinarith [show 0 < w.1 ^ 2 - ‖w.2‖ ^ 2 by nlinarith [norm_nonneg w.2]]
  change ‖(qu⁻¹ • u).2 - (qv⁻¹ • v).2‖ < (qu⁻¹ • u).1 - (qv⁻¹ • v).1
  nlinarith [norm_nonneg ((qu⁻¹ • u).2 - (qv⁻¹ • v).2)]

private theorem ds4_inv_image_openInterval {y x : Event4} (hx : x ∈ pastCone)
    (hyx : y ∈ chronologicalPast x) :
    (fun z : Event4 =>
      if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) ''
      openInterval y x =
      openInterval ((x.1 ^ 2 - ‖x.2‖ ^ 2)⁻¹ • x) ((y.1 ^ 2 - ‖y.2‖ ^ 2)⁻¹ • y) ∧
    0 < x.1 ^ 2 - ‖x.2‖ ^ 2 ∧ 0 < y.1 ^ 2 - ‖y.2‖ ^ 2 := by
  let inv : Event4 → Event4 := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z
  have hmem_cone : ∀ {a b : Event4}, b ∈ pastCone → a ∈ chronologicalPast b → a ∈ pastCone := by
    intro a b hb hab
    have htri : ‖a.2‖ ≤ ‖b.2‖ + ‖b.2 - a.2‖ := by
      have := norm_sub_le b.2 (b.2 - a.2); simpa using this
    have hb' : ‖b.2‖ < -b.1 := hb
    have hab' : ‖b.2 - a.2‖ < b.1 - a.1 := hab
    change ‖a.2‖ < -a.1; linarith
  have hy : y ∈ pastCone := hmem_cone hx hyx
  refine ⟨?_, (ds4_inv_basic hx).1, (ds4_inv_basic hy).1⟩
  have himg_ite : (fun z : Event4 =>
      if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) '' openInterval y x =
      inv '' openInterval y x :=
    Set.image_congr fun z hz => ite_eq_left (ds4_inv_basic (hmem_cone hx hz.2)).1
  rw [himg_ite]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzp := hmem_cone hx hz.2
    exact ⟨(ds4_inv_chronologicalPast hzp hx hz.2).1, (ds4_inv_chronologicalPast hy hzp hz.1).1⟩
  · intro hw
    have hwp := hmem_cone (ds4_inv_basic hy).2.1 hw.2
    refine ⟨inv w, ⟨?_, ?_⟩, (ds4_inv_basic hwp).2.2.2⟩
    · have h := (ds4_inv_chronologicalPast hwp (ds4_inv_basic hy).2.1 hw.2).1
      rwa [(ds4_inv_basic hy).2.2.2] at h
    · have h := (ds4_inv_chronologicalPast (ds4_inv_basic hx).2.1 hwp hw.1).1
      rwa [(ds4_inv_basic hx).2.2.2] at h

private theorem ds4_inv_setIntegral {S : Set Event4} (hS : MeasurableSet S) (hSp : S ⊆ pastCone)
    {F : Event4 → ℝ} (hF : Measurable F) :
    ∫ w in (fun z : Event4 =>
        if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) '' S,
        F w ∂deSitter4Measure 1 =
      ∫ z in S, F (if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0)
        ∂deSitter4Measure 1 := by
  let inv : Event4 → Event4 := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z
  have himg_ite : (fun z : Event4 =>
      if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) '' S = inv '' S :=
    Set.image_congr fun z hz => ite_eq_left (ds4_inv_basic (hSp hz)).1
  rw [himg_ite, setIntegral_congr_fun hS fun z hz => by rw [ite_eq_left (ds4_inv_basic (hSp hz)).1]]
  have hinv_meas : Measurable inv := by dsimp only [inv]; fun_prop
  have hmeas_img : ∀ {U : Set Event4}, MeasurableSet U → U ⊆ pastCone →
      deSitter4Measure 1 (inv '' U) = deSitter4Measure 1 U := by
    intro U hU hUp
    have himg_eq : inv '' U = pastCone ∩ inv ⁻¹' U := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(ds4_inv_basic (hUp hz)).2.1, ?_⟩
        change inv (inv z) ∈ U
        dsimp only [inv]
        rw [(ds4_inv_basic (hUp hz)).2.2.2]
        exact hz
      · rintro ⟨hwp, hwU⟩
        exact ⟨inv w, hwU, (ds4_inv_basic hwp).2.2.2⟩
    have himg_m : MeasurableSet (inv '' U) := by
      rw [himg_eq]; exact isOpen_pastCone.measurableSet.inter (hinv_meas hU)
    have hinj : Set.InjOn inv U := fun u hu v hv huv => by
      have h := congrArg inv huv
      dsimp only [inv] at h
      rwa [(ds4_inv_basic (hUp hu)).2.2.2, (ds4_inv_basic (hUp hv)).2.2.2] at h
    let refl : Event4 → (Event4 →L[ℝ] Event4) := fun z =>
      ContinuousLinearMap.id ℝ Event4 -
        (((2 / (z.1 ^ 2 - ‖z.2‖ ^ 2) : ℝ) •
          ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight z.1 -
            (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))).smulRight z)
    have hderiv : ∀ z ∈ U, HasFDerivWithinAt inv
        ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • refl z) U z := by
      intro z hz
      have hq := (ds4_inv_basic (hUp hz)).1
      have h1 : HasFDerivAt (fun w : Event4 => w.1 ^ 2)
          ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ Space3) z := by
        have hp := (hasDerivAt_pow 2 z.1).hasFDerivAt.comp z
          (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt
        refine hp.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
        change h.1 • ((2 : ℕ) * z.1 ^ (2 - 1)) = (2 * z.1) * h.1
        simp only [smul_eq_mul, Nat.cast_ofNat]; ring
      have h2 : HasFDerivAt (fun w : Event4 => ‖w.2‖ ^ 2)
          ((2 : ℝ) • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) z := by
        have hi := ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt (x := z)).inner ℝ
          ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt (x := z))
        have hfun : (fun w : Event4 => inner ℝ (ContinuousLinearMap.snd ℝ ℝ Space3 w)
            (ContinuousLinearMap.snd ℝ ℝ Space3 w)) = fun w : Event4 => ‖w.2‖ ^ 2 :=
          funext fun w => real_inner_self_eq_norm_sq w.2
        rw [hfun] at hi
        refine hi.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
        change inner ℝ z.2 h.2 + inner ℝ h.2 z.2 = 2 * inner ℝ z.2 h.2
        rw [real_inner_comm h.2 z.2]; ring
      have hq_d : HasFDerivAt (fun w : Event4 => w.1 ^ 2 - ‖w.2‖ ^ 2)
          ((2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight z.1 -
            (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) z := by
        refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
        change (2 * z.1) * h.1 - 2 * inner ℝ z.2 h.2 = 2 * (h.1 * z.1 - inner ℝ z.2 h.2); ring
      have hsm := ((hasDerivAt_inv hq.ne').hasFDerivAt.comp z hq_d).smul (hasFDerivAt_id z)
      refine (hsm.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)).hasFDerivWithinAt
      change (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • h +
          ((2 * (h.1 * z.1 - inner ℝ z.2 h.2)) • (-((z.1 ^ 2 - ‖z.2‖ ^ 2) ^ 2)⁻¹)) • z =
          (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • refl z h
      have hrefl : refl z h = h - (2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 - ‖z.2‖ ^ 2)) • z := by
        simp only [refl]
        change h - ((2 / (z.1 ^ 2 - ‖z.2‖ ^ 2)) * (h.1 * z.1 - inner ℝ z.2 h.2)) • z = _
        congr 2; ring
      rw [hrefl, smul_sub, smul_smul, sub_eq_add_neg ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • h), ← neg_smul]
      congr 2; simp only [smul_eq_mul]; field_simp [hq.ne']
    have hdet : ∀ z ∈ U, |LinearMap.det ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • refl z).toLinearMap| =
        (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ ^ 4 := by
      intro z hz
      have hq := (ds4_inv_basic (hUp hz)).1
      have hcomp : (refl z).toLinearMap.comp (refl z).toLinearMap = LinearMap.id := by
        have hrefl : ∀ h : Event4, refl z h =
            h - (2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 - ‖z.2‖ ^ 2)) • z := fun h => by
          simp only [refl]
          change h - ((2 / (z.1 ^ 2 - ‖z.2‖ ^ 2)) * (h.1 * z.1 - inner ℝ z.2 h.2)) • z = _
          congr 2; ring
        refine LinearMap.ext fun h => Prod.ext ?_ ?_
        · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hrefl, LinearMap.id_apply,
            Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.snd_sub, Prod.smul_snd,
            inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hq.ne']; ring
        · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hrefl, LinearMap.id_apply,
            Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.snd_sub, Prod.smul_snd,
            inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hc : 2 * (z.1 * (h.1 - 2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 - ‖z.2‖ ^ 2) * z.1) -
              (inner ℝ z.2 h.2 - 2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 - ‖z.2‖ ^ 2) * ‖z.2‖ ^ 2)) /
              (z.1 ^ 2 - ‖z.2‖ ^ 2) =
              -(2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 - ‖z.2‖ ^ 2)) := by
            field_simp [hq.ne']; ring
          rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
      have hsq : (LinearMap.det (refl z).toLinearMap) ^ 2 = 1 := by
        have h := congrArg LinearMap.det hcomp
        rw [LinearMap.det_comp, LinearMap.det_id] at h; nlinarith
      have habs : |LinearMap.det (refl z).toLinearMap| = 1 := by
        have h1 : |LinearMap.det (refl z).toLinearMap| ^ 2 = 1 := by rw [sq_abs, hsq]
        nlinarith [abs_nonneg (LinearMap.det (refl z).toLinearMap)]
      change |LinearMap.det ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • (refl z).toLinearMap)| = _
      rw [LinearMap.det_smul, abs_mul, habs, mul_one]
      have hdim : Module.finrank ℝ Event4 = 4 := by
        rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      rw [hdim, abs_of_pos (pow_pos (inv_pos.mpr hq) 4)]
    have := volume_event_isAddHaar
    rw [deSitter4Measure, withDensity_apply _ himg_m, withDensity_apply _ hU,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hderiv hinj]
    refine setLIntegral_congr_fun hU fun z hz => ?_
    have hq := (ds4_inv_basic (hUp hz)).1
    have hz1 : z.1 ≠ 0 := by have : ‖z.2‖ < -z.1 := hUp hz; linarith [norm_nonneg z.2]
    rw [ContinuousLinearMap.det, hdet z hz,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hq.le) 4)]
    congr 1
    simp only [inv, Prod.smul_fst, smul_eq_mul, one_mul, mul_pow]
    field_simp [hq.ne', hz1]
  have hmap : ((deSitter4Measure 1).restrict S).map inv =
      (deSitter4Measure 1).restrict (inv '' S) := by
    refine Measure.ext fun T hT => ?_
    rw [Measure.map_apply hinv_meas hT, Measure.restrict_apply (hinv_meas hT),
      Measure.restrict_apply hT]
    have hpre : inv '' (inv ⁻¹' T ∩ S) = T ∩ inv '' S := by
      ext w
      constructor
      · rintro ⟨z, ⟨hzT, hzS⟩, rfl⟩; exact ⟨hzT, z, hzS, rfl⟩
      · rintro ⟨hwT, z, hzS, rfl⟩; exact ⟨z, ⟨hwT, hzS⟩, rfl⟩
    rw [← hmeas_img ((hinv_meas hT).inter hS) (inter_subset_right.trans hSp), hpre]
  rw [← hmap, integral_map hinv_meas.aemeasurable hF.aestronglyMeasurable]

private theorem ds4_integral_Ioi_eq_Ioo_frac (g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), g u =
      ∫ s in Ioo (0 : ℝ) 1,
        if s < 1 then (Real.sqrt 2 / (1 - s) ^ 2) * g (Real.sqrt 2 * (s / (1 - s))) else 0 := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs => ite_eq_left hs.2]
  let h : ℝ → ℝ := fun s => Real.sqrt 2 * (s / (1 - s))
  let h' : ℝ → ℝ := fun s => Real.sqrt 2 / (1 - s) ^ 2
  have himg : h '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioo, mem_Ioi, h]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact mul_pos (Real.sqrt_pos.mpr two_pos) (div_pos hs0 (sub_pos.mpr hs1))
    · intro hu
      let a : ℝ := u / Real.sqrt 2
      have ha : 0 < a := div_pos hu (Real.sqrt_pos.mpr two_pos)
      refine ⟨a / (1 + a), ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have h1a : 1 + a ≠ 0 := by linarith
      have hsub : 1 - a / (1 + a) = (1 + a)⁻¹ := by field_simp [h1a]; ring
      rw [hsub, div_inv_eq_mul, div_mul_cancel₀ _ h1a]
      exact mul_div_cancel₀ u (Real.sqrt_pos.mpr two_pos).ne'
  have hinj : InjOn h (Ioo (0 : ℝ) 1) := fun s hs t ht hst => by
    have h1 : s / (1 - s) = t / (1 - t) := mul_left_cancel₀ (Real.sqrt_pos.mpr two_pos).ne' hst
    rw [div_eq_div_iff (sub_pos.mpr hs.2).ne' (sub_pos.mpr ht.2).ne'] at h1
    linarith
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt h (h' s) (Ioo (0 : ℝ) 1) s := fun s hs => by
    have hs1 : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hd : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - s) ^ 2) s := by
      have h1 := (hasDerivAt_id s).div ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) hs1
      exact h1.congr_deriv (by simp only [id_eq, Pi.sub_apply]; field_simp [hs1]; ring)
    exact ((hd.const_mul (Real.sqrt 2)).congr_deriv (by dsimp only [h']; ring)).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [abs_of_pos (div_pos (Real.sqrt_pos.mpr two_pos) (sq_pos_of_pos (sub_pos.mpr hs.2))), smul_eq_mul]

private theorem ds4_upright_unit_st_integral {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |f s| ≤ M) :
    ∫ y in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
        f (if 0 < deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) then
          deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) /
            (1 + deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)))
          else 0) ∂deSitter4Measure 1 =
      4 * Real.pi * ∫ s in Ioo (0 : ℝ) (T / (2 + T)), ∫ t in Ioo (0 : ℝ) (T / (2 + T)),
        if 0 < 1 - s * t then (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) else 0 := by
  have hα1_top : T / (2 + T) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hL_ite : (∫ y in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
      f (if 0 < deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) then
        deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) /
          (1 + deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)))
        else 0) ∂deSitter4Measure 1) =
      ∫ y in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
        f (deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) /
          (1 + deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)))) ∂deSitter4Measure 1 :=
    setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun y hy => by
      rw [ite_eq_left (ds4_invariant_pos (by norm_num : (-1 : ℝ) < 0) hy.2).2.1]
  have hR_ite : (∫ s in Ioo (0 : ℝ) (T / (2 + T)), ∫ t in Ioo (0 : ℝ) (T / (2 + T)),
      if 0 < 1 - s * t then (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) else 0) =
      ∫ s in Ioo (0 : ℝ) (T / (2 + T)), ∫ t in Ioo (0 : ℝ) (T / (2 + T)),
        (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs =>
      setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        ite_eq_left (by nlinarith [hs.1, hs.2, ht.1, ht.2, hα1_top] : 0 < 1 - s * t)
  rw [hL_ite, hR_ite]
  let p0 : Event4 := ((-1 - T : ℝ), (0 : Space3))
  let x0 : Event4 := ((-1 : ℝ), (0 : Space3))
  let D : Set Event4 := openInterval p0 x0
  let α : ℝ := T / (2 + T)
  have hα0 : 0 < α := div_pos hT (by linarith)
  have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hDm : MeasurableSet D := (isOpen_openInterval p0 x0).measurableSet
  let G : Event4 → ℝ := fun y =>
    f (deSitter4DiamondInvariant y x0 / (1 + deSitter4DiamondInvariant y x0))
  have hGm : Measurable G := by
    dsimp only [G, deSitter4DiamondInvariant]
    exact hf.comp (by fun_prop)
  let H : Event4 → ℝ := fun z => D.indicator (fun y => (y.1 ^ 4)⁻¹ * G y) (x0 + z)
  have hHm : Measurable H := by
    dsimp only [H]
    exact (((measurable_fst.pow_const 4).inv.mul hGm).indicator hDm).comp
      (measurable_const.add measurable_id)
  let M0 : ℝ := max M 0
  have hHb : ∀ z, |H z| ≤ M0 := fun z => by
    dsimp only [H]
    by_cases hz : x0 + z ∈ D
    · rw [indicator_of_mem hz, abs_mul]
      have hy1 : (x0 + z).1 < -1 := by linarith [hz.2, norm_nonneg (x0.2 - (x0 + z).2)]
      have hpow : 1 ≤ ((x0 + z).1) ^ 4 := by
        have h4 : (1 : ℝ) ^ 4 ≤ (-((x0 + z).1)) ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
        linarith [show (-((x0 + z).1)) ^ 4 = ((x0 + z).1) ^ 4 by ring]
      have hinv_le : |((x0 + z).1 ^ 4)⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ hpow
      have hcp : x0 + z ∈ chronologicalPast x0 := hz.2
      have hparam := (ds4_invariant_pos (by norm_num : x0.1 < 0) hcp).2.2
      exact (mul_le_mul hinv_le ((hM _ hparam).trans (le_max_left _ _)) (abs_nonneg _)
        zero_le_one).trans (by rw [one_mul])
    · rw [indicator_of_notMem hz, abs_zero]; exact le_max_right _ _
  have hHz : ∀ z : Event4, (T < |z.1| ∨ T < ‖z.2‖) → H z = 0 := fun z hz => by
    dsimp only [H]
    refine indicator_of_notMem (fun hmem => ?_) _
    have h1 : ‖(x0 + z).2 - p0.2‖ < (x0 + z).1 - p0.1 := hmem.1
    have h2 : ‖x0.2 - (x0 + z).2‖ < x0.1 - (x0 + z).1 := hmem.2
    have hz1 : -T < z.1 ∧ z.1 < 0 := by
      simp only [x0, p0, Prod.fst_add] at h1 h2
      exact ⟨by linarith [norm_nonneg ((x0 + z).2 - p0.2)],
        by linarith [norm_nonneg (x0.2 - (x0 + z).2)]⟩
    have hz2 : ‖z.2‖ < T := by
      simp only [x0, Prod.fst_add, Prod.snd_add, sub_add_cancel_left, norm_neg] at h2
      linarith
    rcases hz with hz | hz
    · rw [abs_of_neg hz1.2] at hz; linarith
    · linarith
  have hLHS : ∫ y in D, G y ∂deSitter4Measure 1 = ∫ z in pastCone, H z := by
    rw [← integral_indicator hDm, deSitter4Measure,
      integral_withDensity_eq_integral_toReal_smul
        (Measurable.ennreal_ofReal (by fun_prop))
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : (fun y : Event4 =>
        (ENNReal.ofReal ((1 * y.1) ^ 4)⁻¹).toReal • D.indicator G y) =
        D.indicator (fun y => (y.1 ^ 4)⁻¹ * G y) := by
      funext y
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    rw [hcongr]
    have hh := volume_event_isAddHaar
    rw [← integral_add_left_eq_self _ x0, ← integral_indicator isOpen_pastCone.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hp : z ∈ pastCone
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      refine indicator_of_notMem (fun hmem => hp ?_) _
      have h2 : ‖x0.2 - (x0 + z).2‖ < x0.1 - (x0 + z).1 := hmem.2
      change ‖z.2‖ < -z.1
      simpa only [x0, Prod.fst_add, Prod.snd_add, sub_add_cancel_left, norm_neg] using h2
  let e0 : Sphere2 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  have hH_rad : ∀ (t r : ℝ) (ω : Sphere2), H (t, r • (ω : Space3)) = H (t, r • (e0 : Space3)) := by
    intro t r ω
    have hnorm : ‖r • (ω : Space3)‖ = ‖r • (e0 : Space3)‖ := by
      rw [norm_smul_sphere, norm_smul_sphere]
    have hmem_iff : x0 + (t, r • (ω : Space3)) ∈ D ↔ x0 + (t, r • (e0 : Space3)) ∈ D := by
      simp only [D, openInterval, p0, x0, mem_ofPred_eq, Prod.fst_add,
        Prod.snd_add, zero_add, sub_zero, zero_sub, norm_neg, hnorm]
    dsimp only [H]
    by_cases hm : x0 + (t, r • (e0 : Space3)) ∈ D
    · rw [indicator_of_mem (hmem_iff.mpr hm), indicator_of_mem hm]
      simp only [G, deSitter4DiamondInvariant, x0, Prod.fst_add, Prod.snd_add, zero_add,
        zero_sub, norm_neg, hnorm]
    · rw [indicator_of_notMem (fun h => hm (hmem_iff.mp h)), indicator_of_notMem hm]
  have hbox_int : ∀ {β : Type} [TopologicalSpace β] [T2Space β] [MeasurableSpace β]
      [OpensMeasurableSpace β] {μ : Measure β} [IsFiniteMeasureOnCompacts μ]
      {e : β → Event4} (he : Continuous e) {w : β → ℝ} (hw : Continuous w)
      {K : Set β} (hK : IsCompact K) (hKm : MeasurableSet K) (hz : ∀ a, a ∉ K → H (e a) = 0),
      Integrable (fun a => w a * coneIntegrand H (e a)) μ := by
    intro β _ _ _ _ μ _ e he w hw K hK hKm hz
    obtain ⟨W, hW⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
    have hmeas : Measurable fun a => w a * coneIntegrand H (e a) :=
      hw.measurable.mul ((hHm.indicator isOpen_pastCone.measurableSet).comp he.measurable)
    have hind : (fun a => w a * coneIntegrand H (e a)) =
        K.indicator fun a => w a * coneIntegrand H (e a) := by
      funext a
      by_cases ha : a ∈ K
      · rw [indicator_of_mem ha]
      · rw [indicator_of_notMem ha, coneIntegrand]
        by_cases hp : e a ∈ pastCone
        · rw [indicator_of_mem hp, hz a ha, mul_zero]
        · rw [indicator_of_notMem hp, mul_zero]
    rw [hind]
    have : IsFiniteMeasure (μ.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine (integrable_indicator_iff hKm).mpr (Integrable.of_bound hmeas.aestronglyMeasurable
      (max W 0 * M0) ?_)
    filter_upwards [ae_restrict_mem hKm] with a ha
    rw [Real.norm_eq_abs, abs_mul]
    have hca : |coneIntegrand H (e a)| ≤ M0 := by
      unfold coneIntegrand
      by_cases hp : e a ∈ pastCone
      · rw [indicator_of_mem hp]; exact hHb (e a)
      · rw [indicator_of_notMem hp, abs_zero]; exact le_max_right _ _
    exact mul_le_mul ((hW a ha).trans (le_max_left _ _)) hca (abs_nonneg _) (le_max_right _ _)
  have i1 : Integrable (coneIntegrand H) := by
    simpa only [one_mul, id] using hbox_int (μ := (volume : Measure Event4)) continuous_id
      (w := fun _ => 1) continuous_const
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_closedBall (0 : Space3) T))
      (measurableSet_Icc.prod measurableSet_closedBall) fun z hzK => hHz _ (by
        by_contra hc; rw [not_or, not_lt, not_lt] at hc
        exact hzK ⟨abs_le.mp hc.1, mem_closedBall_zero_iff.mpr hc.2⟩)
  have i2 : ∀ t : ℝ, Integrable (fun y : Space3 => coneIntegrand H (t, y)) := fun t => by
    simpa only [one_mul] using hbox_int (μ := (volume : Measure Space3))
      (e := fun y : Space3 => (t, y)) (by fun_prop) (w := fun _ => 1) continuous_const
      (isCompact_closedBall (0 : Space3) T) measurableSet_closedBall fun y hy => hHz _ (Or.inr (by
        by_contra hc; exact hy (mem_closedBall_zero_iff.mpr (not_lt.mp hc))))
  have i3 : ∀ (t : ℝ) (ω : Sphere2),
      Integrable (fun r : ℝ => r ^ 2 * coneIntegrand H (t, r • (ω : Space3))) := fun t ω =>
    hbox_int (e := fun r : ℝ => (t, r • (ω : Space3))) (by fun_prop) (w := fun r => r ^ 2)
      (by fun_prop) (isCompact_Icc (a := -T) (b := T)) measurableSet_Icc fun r hr =>
      hHz _ (Or.inr (by by_contra hc; rw [not_lt, norm_smul_sphere] at hc; exact hr (abs_le.mp hc)))
  have i5 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2 * coneIntegrand H (p.1, p.2 • (e0 : Space3)))
      ((volume : Measure ℝ).prod volume) :=
    hbox_int (e := fun p : ℝ × ℝ => (p.1, p.2 • (e0 : Space3))) (by fun_prop)
      (w := fun p => p.2 ^ 2) (by fun_prop)
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := -T) (b := T)))
      (measurableSet_Icc.prod measurableSet_Icc) fun p hp => hHz _ (by
        by_contra hc; rw [not_or, not_lt, not_lt, norm_smul_sphere] at hc
        exact hp ⟨abs_le.mp hc.1, abs_le.mp hc.2⟩)
  have h2eq : 2 * ∫ y in D, G y ∂deSitter4Measure 1 =
      4 * Real.pi * ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        (v - u) ^ 2 / 2 * H ((nullMap (u, v)).1, (nullMap (u, v)).2 • (e0 : Space3)) := by
    rw [hLHS, ← integral_indicator isOpen_pastCone.measurableSet]
    change 2 * ∫ z, coneIntegrand H z = _
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact i1),
      ← integral_const_mul]
    have hstep1 : (fun t : ℝ => 2 * ∫ y : Space3, coneIntegrand H (t, y)) =
        fun t => 4 * Real.pi * ∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (e0 : Space3)) := by
      funext t
      rw [← integral_polar_signed (i2 t) (i3 t)]
      have hc : (fun ω : Sphere2 => ∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (ω : Space3))) =
          fun _ => ∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (e0 : Space3)) := by
        funext ω
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        have hpc : (t, r • (ω : Space3)) ∈ pastCone ↔ (t, r • (e0 : Space3)) ∈ pastCone := by
          simp only [pastCone, mem_ofPred_eq, norm_smul_sphere]
        dsimp only [coneIntegrand]
        by_cases hp : (t, r • (e0 : Space3)) ∈ pastCone
        · rw [indicator_of_mem (hpc.mpr hp), indicator_of_mem hp, hH_rad]
        · rw [indicator_of_notMem (fun h => hp (hpc.mp h)), indicator_of_notMem hp]
      rw [hc, integral_const, smul_eq_mul, sphereMeasure_real_univ]
    rw [hstep1, integral_const_mul, ← integral_prod _ i5]
    congr 1
    have h5' : Integrable (fun p : ℝ × ℝ =>
        (nullMap p).2 ^ 2 * coneIntegrand H ((nullMap p).1, (nullMap p).2 • (e0 : Space3)))
        volume := by
      have h := i5; rw [← Measure.volume_eq_prod, ← map_nullMap_volume] at h
      exact h.comp_measurable continuous_nullMap.measurable
    have hchange : ∫ p : ℝ × ℝ, p.2 ^ 2 * coneIntegrand H (p.1, p.2 • (e0 : Space3)) =
        ∫ p : ℝ × ℝ, (nullMap p).2 ^ 2 *
          coneIntegrand H ((nullMap p).1, (nullMap p).2 • (e0 : Space3)) := by
      conv_lhs => rw [← map_nullMap_volume]
      refine integral_map continuous_nullMap.measurable.aemeasurable ?_
      rw [map_nullMap_volume, Measure.volume_eq_prod]; exact i5.aestronglyMeasurable
    have hind : (fun p : ℝ × ℝ => (nullMap p).2 ^ 2 *
        coneIntegrand H ((nullMap p).1, (nullMap p).2 • (e0 : Space3))) =
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator fun p => (p.2 - p.1) ^ 2 / 2 *
          H ((nullMap p).1, (nullMap p).2 • (e0 : Space3)) := by
      funext p
      by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
      · rw [indicator_of_mem hp, coneIntegrand, indicator_of_mem ((nullMap_mem_pastCone e0 p).mpr hp)]
        congr 1; simp only [nullMap]; rw [mul_pow, invSqrtTwo_sq]; ring
      · rw [indicator_of_notMem hp, coneIntegrand,
          indicator_of_notMem (fun h => hp ((nullMap_mem_pastCone e0 p).mp h)), mul_zero]
    rw [← Measure.volume_eq_prod, hchange, hind, integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.volume_eq_prod]
    rw [hind] at h5'
    refine setIntegral_prod _ ?_
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioi)).mp h5'
  have h2eq' : 2 * ∫ y in D, G y ∂deSitter4Measure 1 =
      2 * (4 * Real.pi * ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
        (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t)) := by
    rw [h2eq]
    have hst : ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        (v - u) ^ 2 / 2 * H ((nullMap (u, v)).1, (nullMap (u, v)).2 • (e0 : Space3)) =
        2 * ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
          (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) := by
      rw [ds4_integral_Ioi_eq_Ioo_frac,
        setIntegral_congr_fun measurableSet_Ioo fun s hs => ite_eq_left hs.2]
      have hinner : ∀ s ∈ Ioo (0 : ℝ) 1,
          Real.sqrt 2 / (1 - s) ^ 2 *
            ∫ v in Ioi (0 : ℝ), (v - Real.sqrt 2 * (s / (1 - s))) ^ 2 / 2 *
              H ((nullMap (Real.sqrt 2 * (s / (1 - s)), v)).1,
                 (nullMap (Real.sqrt 2 * (s / (1 - s)), v)).2 • (e0 : Space3)) =
          (Ioo (0 : ℝ) α).indicator (fun s =>
            2 * ∫ t in Ioo (0 : ℝ) α, (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t)) s := by
        intro s hs
        rw [ds4_integral_Ioi_eq_Ioo_frac,
          setIntegral_congr_fun measurableSet_Ioo fun t ht => ite_eq_left ht.2,
          ← integral_const_mul]
        have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
        have hcon : ∀ t ∈ Ioo (0 : ℝ) 1,
            Real.sqrt 2 / (1 - s) ^ 2 *
              (Real.sqrt 2 / (1 - t) ^ 2 *
                ((Real.sqrt 2 * (t / (1 - t)) - Real.sqrt 2 * (s / (1 - s))) ^ 2 / 2 *
                  H ((nullMap (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t)))).1,
                     (nullMap (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t)))).2 •
                       (e0 : Space3)))) =
            (Ioo (0 : ℝ) α).indicator (fun _ =>
              (Ioo (0 : ℝ) α).indicator (fun t =>
                2 * ((t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t))) t) s := by
          intro t ht
          have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
          have hp1 : 0 < 1 - s * t := by nlinarith [hs.1, hs.2, ht.1, ht.2]
          have hi : invSqrtTwo * Real.sqrt 2 = 1 :=
            inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'
          have hpt : x0 + ((nullMap (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t)))).1,
              (nullMap (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t)))).2 •
                (e0 : Space3)) = ds4PointST (e0 : Space3) s t := by
            refine Prod.ext ?_ ?_
            · simp only [x0, nullMap, ds4PointST, Prod.fst_add]
              rw [← mul_add, ← mul_assoc, hi, one_mul]; ring
            · simp only [x0, nullMap, ds4PointST, Prod.snd_add, zero_add]
              congr 1; rw [← mul_sub, ← mul_assoc, hi, one_mul]
          have hmem_iff : ds4PointST (e0 : Space3) s t ∈ D ↔ s < α ∧ t < α := by
            simp only [D, openInterval, p0, x0, mem_ofPred_eq, ds4PointST,
              sub_zero, zero_sub, norm_neg, norm_smul_sphere]
            have hu_pos : 0 < s / (1 - s) := div_pos hs.1 hs1
            have hv_pos : 0 < t / (1 - t) := div_pos ht.1 ht1
            have h2_always : |t / (1 - t) - s / (1 - s)| <
                -1 - -(1 + s / (1 - s) + t / (1 - t)) := by
              rw [abs_lt]; constructor <;> linarith
            rw [and_iff_left h2_always, abs_lt]
            constructor
            · rintro ⟨h1, h2⟩
              have hlt_s : 2 * (s / (1 - s)) < T := by linarith
              have hlt_t : 2 * (t / (1 - t)) < T := by linarith
              have hs_lt : s < α := by
                dsimp only [α]; rw [lt_div_iff₀ (by linarith)]
                have := (div_lt_iff₀ hs1).mp (show s / (1 - s) < T / 2 by linarith); linarith
              have ht_lt : t < α := by
                dsimp only [α]; rw [lt_div_iff₀ (by linarith)]
                have := (div_lt_iff₀ ht1).mp (show t / (1 - t) < T / 2 by linarith); linarith
              exact ⟨hs_lt, ht_lt⟩
            · rintro ⟨hs_lt, ht_lt⟩
              have hs2 : 2 * (s / (1 - s)) < T := by
                dsimp only [α] at hs_lt; rw [lt_div_iff₀ (by linarith)] at hs_lt
                have : s / (1 - s) < T / 2 := (div_lt_iff₀ hs1).mpr (by linarith); linarith
              have ht2 : 2 * (t / (1 - t)) < T := by
                dsimp only [α] at ht_lt; rw [lt_div_iff₀ (by linarith)] at ht_lt
                have : t / (1 - t) < T / 2 := (div_lt_iff₀ ht1).mpr (by linarith); linarith
              constructor <;> linarith
          dsimp only [H]
          rw [hpt]
          by_cases hst_mem : s < α ∧ t < α
          · rw [indicator_of_mem (hmem_iff.mpr hst_mem),
              indicator_of_mem (show s ∈ Ioo 0 α from ⟨hs.1, hst_mem.1⟩),
              indicator_of_mem (show t ∈ Ioo 0 α from ⟨ht.1, hst_mem.2⟩)]
            have hfst : (ds4PointST (e0 : Space3) s t).1 = -((1 - s * t) / ((1 - s) * (1 - t))) := by
              simp only [ds4PointST]; field_simp [hs1.ne', ht1.ne']; ring
            have hparam : deSitter4DiamondInvariant (ds4PointST (e0 : Space3) s t) x0 /
                (1 + deSitter4DiamondInvariant (ds4PointST (e0 : Space3) s t) x0) = s * t := by
              have hinv_eq : deSitter4DiamondInvariant (ds4PointST (e0 : Space3) s t) x0 =
                  s * t / (1 - s * t) := by
                unfold deSitter4DiamondInvariant
                rw [hfst]
                simp only [x0, ds4PointST, zero_sub, norm_neg, norm_smul_sphere, sq_abs]
                field_simp [hs1.ne', ht1.ne', hp1.ne']
                ring
              rw [hinv_eq]
              field_simp [hp1.ne']
              ring
            dsimp only [G]
            rw [hparam, hfst]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
            have hsub : Real.sqrt 2 * (t / (1 - t)) - Real.sqrt 2 * (s / (1 - s)) =
                Real.sqrt 2 * ((t - s) / ((1 - s) * (1 - t))) := by
              field_simp [hs1.ne', ht1.ne']; ring
            rw [hsub, mul_pow, hsq2]
            have hprod : Real.sqrt 2 / (1 - s) ^ 2 * (Real.sqrt 2 / (1 - t) ^ 2) =
                2 / ((1 - s) ^ 2 * (1 - t) ^ 2) := by
              rw [div_mul_div_comm, ← sq, hsq2]
            calc Real.sqrt 2 / (1 - s) ^ 2 * (Real.sqrt 2 / (1 - t) ^ 2 *
                  (2 * ((t - s) / ((1 - s) * (1 - t))) ^ 2 / 2 *
                    (((-((1 - s * t) / ((1 - s) * (1 - t)))) ^ 4)⁻¹ * f (s * t))))
                = (Real.sqrt 2 / (1 - s) ^ 2 * (Real.sqrt 2 / (1 - t) ^ 2)) *
                    ((t - s) / ((1 - s) * (1 - t))) ^ 2 *
                    ((-((1 - s * t) / ((1 - s) * (1 - t)))) ^ 4)⁻¹ * f (s * t) := by ring
              _ = 2 / ((1 - s) ^ 2 * (1 - t) ^ 2) * ((t - s) / ((1 - s) * (1 - t))) ^ 2 *
                    ((-((1 - s * t) / ((1 - s) * (1 - t)))) ^ 4)⁻¹ * f (s * t) := by rw [hprod]
              _ = 2 * ((t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t)) := by
                  field_simp [hs1.ne', ht1.ne', hp1.ne']
          · rw [indicator_of_notMem (fun h => hst_mem (hmem_iff.mp h)), mul_zero, mul_zero, mul_zero]
            by_cases hsα : s < α
            · have htα : t ∉ Ioo (0 : ℝ) α := fun h => hst_mem ⟨hsα, h.2⟩
              rw [indicator_of_mem (show s ∈ Ioo 0 α from ⟨hs.1, hsα⟩), indicator_of_notMem htα]
            · have hsα' : s ∉ Ioo (0 : ℝ) α := fun h => hsα h.2
              rw [indicator_of_notMem hsα']
        rw [setIntegral_congr_fun measurableSet_Ioo hcon]
        by_cases hsα : s ∈ Ioo (0 : ℝ) α
        · rw [indicator_of_mem hsα]
          simp only [indicator_of_mem hsα]
          rw [setIntegral_indicator measurableSet_Ioo,
            inter_eq_right.mpr (Ioo_subset_Ioo_right hα1.le), integral_const_mul]
        · rw [indicator_of_notMem hsα]
          simp only [indicator_of_notMem hsα, integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hinner,
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right hα1.le), integral_const_mul]
    rw [hst]; ring
  linarith

private theorem ds4_st_square_to_1d_p {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |f s| ≤ M) :
    4 * Real.pi * ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
        (if 0 < 1 - s * t then (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) else 0) =
      ∫ p in Ioo (0 : ℝ) (α ^ 2),
        (if 0 < p ∧ p < 1 ∧ 0 < α ^ 2 then
          4 * Real.pi / (1 - p) ^ 4 *
            (α ^ 2 - p ^ 2 / α ^ 2 + 2 * p * Real.log (p / α ^ 2))
        else 0) * f p := by
  have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
  have hL_ite : (∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
      if 0 < 1 - s * t then (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) else 0) =
      ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α, (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs =>
      setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        ite_eq_left (by nlinarith [hs.1, hs.2, ht.1, ht.2, hα1] : 0 < 1 - s * t)
  have hR_ite : (∫ p in Ioo (0 : ℝ) (α ^ 2),
      (if 0 < p ∧ p < 1 ∧ 0 < α ^ 2 then
        4 * Real.pi / (1 - p) ^ 4 * (α ^ 2 - p ^ 2 / α ^ 2 + 2 * p * Real.log (p / α ^ 2))
      else 0) * f p) =
      ∫ p in Ioo (0 : ℝ) (α ^ 2),
        (4 * Real.pi / (1 - p) ^ 4 * (α ^ 2 - p ^ 2 / α ^ 2 + 2 * p * Real.log (p / α ^ 2))) * f p :=
    setIntegral_congr_fun measurableSet_Ioo fun p hp => by
      rw [ite_eq_left ⟨hp.1, by nlinarith [hp.2, hα0, hα1], sq_pos_of_pos hα0⟩]
  rw [hL_ite, hR_ite]
  let M0 : ℝ := max M 0
  have hsq_int : IntegrableOn (fun w : ℝ × ℝ => (w.2 - w.1) ^ 2 / (1 - w.1 * w.2) ^ 4 * f (w.1 * w.2))
      (Ioo (0 : ℝ) α ×ˢ Ioo (0 : ℝ) α) := by
    have hmeas : Measurable fun w : ℝ × ℝ =>
        (w.2 - w.1) ^ 2 / (1 - w.1 * w.2) ^ 4 * f (w.1 * w.2) :=
      (by fun_prop : Measurable fun w : ℝ × ℝ => (w.2 - w.1) ^ 2 / (1 - w.1 * w.2) ^ 4).mul
        (hf.comp (measurable_fst.mul measurable_snd))
    have hvol_sq : (volume : Measure (ℝ × ℝ)) (Ioo (0 : ℝ) α ×ˢ Ioo (0 : ℝ) α) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne
    refine (integrableOn_const (hs := hvol_sq)
      (C := α ^ 2 / (1 - α ^ 2) ^ 4 * M0)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (pow_pos (by nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2, hα1] : 0 < 1 - w.1 * w.2) 4)]
    have hdiff : (w.2 - w.1) ^ 2 ≤ α ^ 2 := by
      have h1 : |w.2 - w.1| ≤ α := abs_le.mpr ⟨by linarith [hw.1.2, hw.2.1], by linarith [hw.1.1, hw.2.2]⟩
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa only [sq_abs] using h2
    have hden : (1 - α ^ 2) ^ 4 ≤ (1 - w.1 * w.2) ^ 4 :=
      pow_le_pow_left₀ h1α2.le (by nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]) 4
    have hrat : (w.2 - w.1) ^ 2 / (1 - w.1 * w.2) ^ 4 ≤ α ^ 2 / (1 - α ^ 2) ^ 4 :=
      div_le_div₀ (sq_nonneg α) hdiff (pow_pos h1α2 4) hden
    have hmem : w.1 * w.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hw.1.1 hw.2.1, by nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2, hα1]⟩
    exact mul_le_mul hrat ((hM _ hmem).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hswap1 : ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
      (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) =
      ∫ t in Ioo (0 : ℝ) α, ∫ s in Ioo (0 : ℝ) α,
        (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) :=
    integral_integral_swap (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hsq_int)
  rw [hswap1]
  let K : ℝ × ℝ → ℝ := fun tp =>
    (Ioo (0 : ℝ) (α * tp.1)).indicator (fun p =>
      (tp.1 - p / tp.1) ^ 2 / (tp.1 * (1 - p) ^ 4) * f p) tp.2
  have hsub_inner : ∀ t ∈ Ioo (0 : ℝ) α,
      (∫ s in Ioo (0 : ℝ) α, (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t)) =
      ∫ p in Ioo (0 : ℝ) (α ^ 2), K (t, p) := by
    intro t ht
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun p : ℝ => (t - p / t) ^ 2 / (1 - p) ^ 4 * f p) (a := (0 : ℝ)) (b := α) ht.1.ne'
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hcon : ∀ s ∈ Ioo (0 : ℝ) α,
        (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) =
        (t - t * s / t) ^ 2 / (1 - t * s) ^ 4 * f (t * s) := fun s _ => by
      rw [mul_div_cancel_left₀ s ht.1.ne', mul_comm s t]
    rw [setIntegral_congr_fun measurableSet_Ioo hcon,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα0.le,
      hcomp, intervalIntegral.integral_of_le (mul_pos ht.1 hα0).le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul, mul_comm t α]
    have heq_sub : Ioo (0 : ℝ) (α ^ 2) ∩ Ioo (0 : ℝ) (α * t) = Ioo (0 : ℝ) (α * t) :=
      inter_eq_right.mpr (Ioo_subset_Ioo_right (by nlinarith [ht.2]))
    rw [← heq_sub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun p _ => ?_
    dsimp only [K]
    by_cases hp : p ∈ Ioo (0 : ℝ) (α * t)
    · rw [indicator_of_mem hp, indicator_of_mem hp]; simp only [div_eq_mul_inv, mul_inv]; ring
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  rw [setIntegral_congr_fun measurableSet_Ioo hsub_inner]
  have hK_int : Integrable K (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) α)).prod
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) (α ^ 2)))) := by
    have hS : MeasurableSet {tp : ℝ × ℝ | 0 < tp.2 ∧ tp.2 < α * tp.1} :=
      (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ => (0 : ℝ)) measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((measurable_const : Measurable fun _ : ℝ × ℝ => α).mul measurable_fst))
    have hK_eq : K = {tp : ℝ × ℝ | 0 < tp.2 ∧ tp.2 < α * tp.1}.indicator
        (fun tp => (tp.1 - tp.2 / tp.1) ^ 2 / (tp.1 * (1 - tp.2) ^ 4) * f tp.2) := by
      funext tp
      by_cases h : tp.2 ∈ Ioo (0 : ℝ) (α * tp.1)
      · dsimp only [K]
        rw [indicator_of_mem h,
          indicator_of_mem (show tp ∈ {tp : ℝ × ℝ | 0 < tp.2 ∧ tp.2 < α * tp.1} from h)]
      · dsimp only [K]
        rw [indicator_of_notMem h,
          indicator_of_notMem (show tp ∉ {tp : ℝ × ℝ | 0 < tp.2 ∧ tp.2 < α * tp.1} from h)]
    have hKm : Measurable K := by
      rw [hK_eq]
      exact ((by fun_prop : Measurable fun tp : ℝ × ℝ =>
        (tp.1 - tp.2 / tp.1) ^ 2 / (tp.1 * (1 - tp.2) ^ 4)).mul
        (hf.comp measurable_snd)).indicator hS
    refine ⟨hKm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hKm.eNorm.aemeasurable]
    have hM0_nn : 0 ≤ M0 := le_max_right M 0
    have hinner_bd : ∀ t ∈ Ioo (0 : ℝ) α,
        ∫⁻ p in Ioo (0 : ℝ) (α ^ 2), ‖K (t, p)‖ₑ ≤
          ENNReal.ofReal (α ^ 3 / (1 - α ^ 2) ^ 4 * M0) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hsub : Ioo (0 : ℝ) (α * t) ⊆ Ioo (0 : ℝ) (α ^ 2) :=
        Ioo_subset_Ioo_right (by nlinarith [ht.2])
      calc ∫⁻ p in Ioo (0 : ℝ) (α ^ 2), ‖K (t, p)‖ₑ
          ≤ ∫⁻ p in Ioo (0 : ℝ) (α ^ 2),
              (Ioo (0 : ℝ) (α * t)).indicator
                (fun _ => ENNReal.ofReal (α ^ 2 / (t * (1 - α ^ 2) ^ 4) * M0)) p := by
            refine setLIntegral_mono' measurableSet_Ioo fun p hp => ?_
            dsimp only [K]
            by_cases hpt : p ∈ Ioo (0 : ℝ) (α * t)
            · rw [indicator_of_mem hpt, indicator_of_mem hpt, Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpt_lt : p / t < α := (div_lt_iff₀ ht.1).mpr (by linarith [hpt.2])
              have hdiff : (t - p / t) ^ 2 ≤ α ^ 2 := by
                have h1 : |t - p / t| ≤ α := abs_le.mpr
                  ⟨by linarith [ht.1, hpt_lt], by linarith [ht.2, div_pos hpt.1 ht.1]⟩
                have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
                simpa only [sq_abs] using h2
              have hp1 : 0 < 1 - p := by nlinarith [hp.2, h1α2]
              have hden : t * (1 - α ^ 2) ^ 4 ≤ t * (1 - p) ^ 4 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1α2.le (by linarith [hp.2]) 4) ht.1.le
              rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg _),
                abs_of_pos (mul_pos ht.1 (pow_pos hp1 4))]
              exact mul_le_mul (div_le_div₀ (sq_nonneg α) hdiff (mul_pos ht.1 (pow_pos h1α2 4)) hden)
                ((hM p ⟨hp.1, hp.2.trans (by nlinarith)⟩).trans (le_max_left _ _))
                (abs_nonneg _) (by positivity)
            · rw [indicator_of_notMem hpt, indicator_of_notMem hpt, eNorm_zero]
        _ = ENNReal.ofReal (α ^ 2 / (t * (1 - α ^ 2) ^ 4) * M0) *
              volume (Ioo (0 : ℝ) (α * t)) := by
            rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub,
              setLIntegral_const]
        _ = ENNReal.ofReal (α ^ 3 / (1 - α ^ 2) ^ 4 * M0) := by
            rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [ht.1.ne']
    calc ∫⁻ t in Ioo (0 : ℝ) α, ∫⁻ p in Ioo (0 : ℝ) (α ^ 2), ‖K (t, p)‖ₑ
        ≤ ∫⁻ _t in Ioo (0 : ℝ) α, ENNReal.ofReal (α ^ 3 / (1 - α ^ 2) ^ 4 * M0) :=
          setLIntegral_mono' measurableSet_Ioo hinner_bd
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  rw [integral_integral_swap hK_int, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  have h1p : 0 < 1 - p := by nlinarith [hp.2, h1α2]
  have hpα_lt : p / α < α := (div_lt_iff₀ hα0).mpr (by linarith [hp.2])
  have hpα_pos : 0 < p / α := div_pos hp.1 hα0
  have hinner_t : (∫ t in Ioo (0 : ℝ) α, K (t, p)) =
      (1 / (1 - p) ^ 4 * f p) * ∫ t in Ioo (p / α) α, (t - p / t) ^ 2 / t := by
    have hcon : EqOn (fun t => K (t, p))
        ((Ioo (p / α) α).indicator fun t =>
          (1 / (1 - p) ^ 4 * f p) * ((t - p / t) ^ 2 / t)) (Ioo (0 : ℝ) α) := by
      intro t ht
      dsimp only [K]
      have hiff : p ∈ Ioo (0 : ℝ) (α * t) ↔ t ∈ Ioo (p / α) α := by
        simp only [mem_Ioo, hp.1, true_and, ht.2, and_true, div_lt_iff₀ hα0, mul_comm t α]
      by_cases h : t ∈ Ioo (p / α) α
      · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h]
        field_simp [ht.1.ne', h1p.ne']
      · rw [indicator_of_notMem (fun hm => h (hiff.mp hm)), indicator_of_notMem h]
    have hsub_t : Ioo (p / α) α ⊆ Ioo (0 : ℝ) α := fun t ht => ⟨hpα_pos.trans ht.1, ht.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hsub_t, integral_const_mul]
  have hftc : ∫ t in Ioo (p / α) α, (t - p / t) ^ 2 / t =
      α ^ 2 - p ^ 2 / α ^ 2 + 2 * p * Real.log (p / α ^ 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpα_lt.le]
    let G : ℝ → ℝ := fun t => t ^ 2 / 2 - 2 * p * Real.log t - p ^ 2 / (2 * t ^ 2)
    have hder : ∀ t ∈ uIcc (p / α) α, HasDerivAt G ((t - p / t) ^ 2 / t) t := by
      intro t ht
      rw [uIcc_of_le hpα_lt.le] at ht
      have ht0 : 0 < t := hpα_pos.trans_le ht.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2
        exact this.congr_deriv (by simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring)
      have h2 : HasDerivAt (fun x : ℝ => 2 * p * Real.log x) (2 * p / t) t := by
        have := (Real.hasDerivAt_log ht0.ne').const_mul (2 * p)
        exact this.congr_deriv (by ring)
      have h3 : HasDerivAt (fun x : ℝ => p ^ 2 / (2 * x ^ 2)) (-(p ^ 2) / t ^ 3) t := by
        have hd : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
          have := (hasDerivAt_pow 2 t).const_mul 2
          exact this.congr_deriv (by simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring)
        exact ((hasDerivAt_const t (p ^ 2)).div hd (by positivity)).congr_deriv
          (by field_simp [ht0.ne']; ring)
      exact ((h1.sub h2).sub h3).congr_deriv (by field_simp [ht0.ne']; ring)
    have hcont : ContinuousOn (fun t : ℝ => (t - p / t) ^ 2 / t) (uIcc (p / α) α) := by
      rw [uIcc_of_le hpα_lt.le]
      have hne : ∀ t ∈ Icc (p / α) α, t ≠ 0 := fun t ht => (hpα_pos.trans_le ht.1).ne'
      exact ((continuousOn_id.sub (continuousOn_const.div continuousOn_id hne)).pow 2).div
        continuousOn_id hne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    dsimp only [G]
    rw [Real.log_div hp.1.ne' hα0.ne', Real.log_div hp.1.ne' (pow_ne_zero 2 hα0.ne'),
      Real.log_pow]
    push_cast
    field_simp [hα0.ne', hp.1.ne']
    ring
  rw [hinner_t, hftc]
  ring

private theorem ds4_upright_unit_pushforward {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |f s| ≤ M) :
    let qT := (T / (2 + T)) ^ 2
    (∫ y in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
        f (if 0 < deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) then
          deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) /
            (1 + deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)))
          else 0) ∂deSitter4Measure 1 =
      ∫ p in Ioo (0 : ℝ) qT,
        (if 0 < p ∧ p < 1 ∧ 0 < qT then
          4 * Real.pi / (1 - p) ^ 4 * (qT - p ^ 2 / qT + 2 * p * Real.log (p / qT))
        else 0) * f p) ∧
    (∫ x in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
        f (if 0 < deSitter4DiamondInvariant ((-1 - T : ℝ), (0 : Space3)) x then
          deSitter4DiamondInvariant ((-1 - T : ℝ), (0 : Space3)) x /
            (1 + deSitter4DiamondInvariant ((-1 - T : ℝ), (0 : Space3)) x)
          else 0) ∂deSitter4Measure 1 =
      ∫ p in Ioo (0 : ℝ) qT,
        (if 0 < p ∧ p < 1 ∧ 0 < qT then
          4 * Real.pi / (1 - p) ^ 4 * (qT - p ^ 2 / qT + 2 * p * Real.log (p / qT))
        else 0) * f p) := by
  intro qT
  have hα0 : 0 < T / (2 + T) := div_pos hT (by linarith)
  have hα1 : T / (2 + T) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hright : ∫ y in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
      f (if 0 < deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) then
        deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) /
          (1 + deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)))
        else 0) ∂deSitter4Measure 1 =
      ∫ p in Ioo (0 : ℝ) qT,
        (if 0 < p ∧ p < 1 ∧ 0 < qT then
          4 * Real.pi / (1 - p) ^ 4 * (qT - p ^ 2 / qT + 2 * p * Real.log (p / qT))
        else 0) * f p := by
    rw [ds4_upright_unit_st_integral hT hf hM, ds4_st_square_to_1d_p hα0 hα1 hf hM]
  refine ⟨hright, ?_⟩
  let p0 : Event4 := ((-1 - T : ℝ), (0 : Space3))
  let x0 : Event4 := ((-1 : ℝ), (0 : Space3))
  let inv : Event4 → Event4 := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z
  have hx0_cone : x0 ∈ pastCone := by change ‖(0 : Space3)‖ < -(-1 : ℝ); simp
  have hp0x0 : p0 ∈ chronologicalPast x0 := by
    change ‖(0 : Space3) - 0‖ < -1 - (-1 - T); simp [hT]
  have hp0_cone : p0 ∈ pastCone := by change ‖(0 : Space3)‖ < -(-1 - T); simp; linarith
  have hsub : openInterval p0 x0 ⊆ pastCone := fun z hz => by
    have h2 : ‖(0 : Space3) - z.2‖ < -1 - z.1 := hz.2
    simp only [zero_sub, norm_neg] at h2
    change ‖z.2‖ < -z.1; linarith
  have hinv_x0 : inv x0 = x0 := by
    refine Prod.ext ?_ ?_ <;> simp [inv, x0]
  have hinv_p0 : inv p0 = ((-(1 + T)⁻¹ : ℝ), (0 : Space3)) := by
    refine Prod.ext ?_ ?_
    · simp only [inv, p0, norm_zero, Prod.smul_fst, smul_eq_mul]
      have h1T : 1 + T ≠ 0 := by linarith
      have hsq : (-1 - T) ^ 2 - (0 : ℝ) ^ 2 = (1 + T) ^ 2 := by ring
      rw [hsq]
      field_simp [h1T]
      ring
    · simp [inv, p0]
  have h1T : 0 < 1 + T := by linarith
  have hsc_x0 : ((1 + T) * (inv x0).1, (0 : Space3) + (1 + T) • (inv x0).2) = p0 := by
    rw [hinv_x0]; refine Prod.ext ?_ ?_ <;> simp [x0, p0]; ring
  have hsc_p0 : ((1 + T) * (inv p0).1, (0 : Space3) + (1 + T) • (inv p0).2) = x0 := by
    rw [hinv_p0]; refine Prod.ext ?_ ?_
    · simp only [x0]; field_simp [h1T.ne']
    · simp [x0]
  have hF_meas : Measurable fun x : Event4 =>
      f (deSitter4DiamondInvariant p0 x / (1 + deSitter4DiamondInvariant p0 x)) :=
    hf.comp (by unfold deSitter4DiamondInvariant; fun_prop)
  have himg1 : (fun z : Event4 => ((1 + T) * z.1, (0 : Space3) + (1 + T) • z.2)) ''
      openInterval (inv x0) (inv p0) = openInterval p0 x0 := by
    rw [ds4_scaleTranslate_image_openInterval h1T 0, hsc_x0, hsc_p0]
  have himg2 : (fun z : Event4 =>
      if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) ''
      openInterval p0 x0 = openInterval (inv x0) (inv p0) :=
    (ds4_inv_image_openInterval hx0_cone hp0x0).1
  have hstep : ∫ x in openInterval p0 x0,
      f (deSitter4DiamondInvariant p0 x / (1 + deSitter4DiamondInvariant p0 x)) ∂deSitter4Measure 1 =
      ∫ y in openInterval p0 x0,
        f (deSitter4DiamondInvariant y x0 / (1 + deSitter4DiamondInvariant y x0)) ∂deSitter4Measure 1 := by
    have hF2 : Measurable fun z : Event4 =>
        f (deSitter4DiamondInvariant p0 ((1 + T) * z.1, (0 : Space3) + (1 + T) • z.2) /
          (1 + deSitter4DiamondInvariant p0 ((1 + T) * z.1, (0 : Space3) + (1 + T) • z.2))) :=
      hF_meas.comp (by fun_prop)
    have h1 := ds4_integral_scaleTranslate h1T 0 (isOpen_openInterval (inv x0) (inv p0)).measurableSet hF_meas
    rw [himg1] at h1
    have h2 := ds4_inv_setIntegral (isOpen_openInterval p0 x0).measurableSet hsub hF2
    rw [himg2] at h2
    rw [h1, h2]
    refine setIntegral_congr_fun (isOpen_openInterval p0 x0).measurableSet fun y hy => ?_
    rw [ite_eq_left (ds4_inv_basic (hsub hy)).1]
    have hinv_eq : deSitter4DiamondInvariant p0
        ((1 + T) * (inv y).1, (0 : Space3) + (1 + T) • (inv y).2) =
        deSitter4DiamondInvariant y x0 := by
      rw [← hsc_x0, ds4_invariant_scaleTranslate h1T 0, (ds4_inv_invariant hx0_cone (hsub hy)).1,
        ds4_invariant_symm]
    rw [hinv_eq]
  have hx_ite : (∫ x in openInterval p0 x0,
      f (if 0 < deSitter4DiamondInvariant p0 x then
        deSitter4DiamondInvariant p0 x / (1 + deSitter4DiamondInvariant p0 x) else 0)
      ∂deSitter4Measure 1) =
      ∫ x in openInterval p0 x0,
        f (deSitter4DiamondInvariant p0 x / (1 + deSitter4DiamondInvariant p0 x))
        ∂deSitter4Measure 1 :=
    setIntegral_congr_fun (isOpen_openInterval p0 x0).measurableSet fun x hx => by
      have hx1 : x.1 < 0 := (ds4_invariant_pos (by norm_num : x0.1 < 0) hx.2).1
      rw [ite_eq_left (ds4_invariant_pos hx1 hx.1).2.1]
  have hy_ite : (∫ y in openInterval p0 x0,
      f (if 0 < deSitter4DiamondInvariant y x0 then
        deSitter4DiamondInvariant y x0 / (1 + deSitter4DiamondInvariant y x0) else 0)
      ∂deSitter4Measure 1) =
      ∫ y in openInterval p0 x0,
        f (deSitter4DiamondInvariant y x0 / (1 + deSitter4DiamondInvariant y x0))
        ∂deSitter4Measure 1 :=
    setIntegral_congr_fun (isOpen_openInterval p0 x0).measurableSet fun y hy => by
      rw [ite_eq_left (ds4_invariant_pos (by norm_num : x0.1 < 0) hy.2).2.1]
  rw [hx_ite, hstep, ← hy_ite, hright]

private theorem ds4_diamond_pushforward {p q : Event4} (hq : q.1 < 0)
    (hpq : p ∈ chronologicalPast q) {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |f s| ≤ M) :
    let qD := if 0 < deSitter4DiamondInvariant p q then
      deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) else 0
    (∫ y in openInterval p q,
        f (if 0 < deSitter4DiamondInvariant y q then
          deSitter4DiamondInvariant y q / (1 + deSitter4DiamondInvariant y q) else 0)
        ∂deSitter4Measure 1 =
      ∫ s in Ioo (0 : ℝ) qD,
        (if 0 < s ∧ s < 1 ∧ 0 < qD then
          4 * Real.pi / (1 - s) ^ 4 * (qD - s ^ 2 / qD + 2 * s * Real.log (s / qD))
        else 0) * f s) ∧
    (∫ x in openInterval p q,
        f (if 0 < deSitter4DiamondInvariant p x then
          deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x) else 0)
        ∂deSitter4Measure 1 =
      ∫ s in Ioo (0 : ℝ) qD,
        (if 0 < s ∧ s < 1 ∧ 0 < qD then
          4 * Real.pi / (1 - s) ^ 4 * (qD - s ^ 2 / qD + 2 * s * Real.log (s / qD))
        else 0) * f s) := by
  intro qD
  have hqD_def : qD = deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) :=
    ite_eq_left (ds4_invariant_pos hq hpq).2.1
  have hL1_ite : (∫ y in openInterval p q,
      f (if 0 < deSitter4DiamondInvariant y q then
        deSitter4DiamondInvariant y q / (1 + deSitter4DiamondInvariant y q) else 0)
      ∂deSitter4Measure 1) =
      ∫ y in openInterval p q,
        f (deSitter4DiamondInvariant y q / (1 + deSitter4DiamondInvariant y q))
        ∂deSitter4Measure 1 :=
    setIntegral_congr_fun (isOpen_openInterval p q).measurableSet fun y hy => by
      rw [ite_eq_left (ds4_invariant_pos hq hy.2).2.1]
  have hL2_ite : (∫ x in openInterval p q,
      f (if 0 < deSitter4DiamondInvariant p x then
        deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x) else 0)
      ∂deSitter4Measure 1) =
      ∫ x in openInterval p q,
        f (deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x))
        ∂deSitter4Measure 1 :=
    setIntegral_congr_fun (isOpen_openInterval p q).measurableSet fun x hx => by
      have hx1 : x.1 < 0 := (ds4_invariant_pos hq hx.2).1
      rw [ite_eq_left (ds4_invariant_pos hx1 hx.1).2.1]
  rw [hL1_ite, hL2_ite]
  let lam : ℝ := -q.1
  have hlam : 0 < lam := neg_pos.mpr hq
  let T : ℝ := (q.1 - p.1) / lam
  let dvec : Space3 := lam⁻¹ • (p.2 - q.2)
  have hpq_lt : ‖q.2 - p.2‖ < q.1 - p.1 := hpq
  have hT_pos : 0 < T := div_pos (by linarith [norm_nonneg (q.2 - p.2)]) hlam
  have hd_lt : ‖dvec‖ < T := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), norm_sub_rev, inv_mul_eq_div]
    exact div_lt_div_of_pos_right hpq_lt hlam
  let p1 : Event4 := (-1 - T, dvec)
  let q1 : Event4 := (-1, 0)
  have hmap_p : (lam * p1.1, q.2 + lam • p1.2) = p := by
    refine Prod.ext ?_ ?_
    · change lam * (-1 - (q.1 - p.1) / lam) = p.1; field_simp [hlam.ne']; simp only [lam]; ring
    · change q.2 + lam • (lam⁻¹ • (p.2 - q.2)) = p.2
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hmap_q : (lam * q1.1, q.2 + lam • q1.2) = q := by
    refine Prod.ext ?_ ?_
    · change lam * (-1) = q.1; simp only [lam]; ring
    · change q.2 + lam • (0 : Space3) = q.2; simp
  have himg1 : (fun z : Event4 => (lam * z.1, q.2 + lam • z.2)) '' openInterval p1 q1 =
      openInterval p q := by
    rw [ds4_scaleTranslate_image_openInterval hlam q.2, hmap_p, hmap_q]
  have hinv_1 : deSitter4DiamondInvariant p1 q1 = deSitter4DiamondInvariant p q := by
    have hi := ds4_invariant_scaleTranslate hlam q.2 p1 q1
    rw [hmap_p, hmap_q] at hi
    exact hi.symm
  have hFR_meas : ∀ b : Event4, Measurable fun y : Event4 =>
      f (deSitter4DiamondInvariant y b / (1 + deSitter4DiamondInvariant y b)) := fun b =>
    hf.comp (by unfold deSitter4DiamondInvariant; fun_prop)
  have hFL_meas : ∀ a : Event4, Measurable fun x : Event4 =>
      f (deSitter4DiamondInvariant a x / (1 + deSitter4DiamondInvariant a x)) := fun a =>
    hf.comp (by unfold deSitter4DiamondInvariant; fun_prop)
  have hred1_R : ∫ y in openInterval p q,
      f (deSitter4DiamondInvariant y q / (1 + deSitter4DiamondInvariant y q)) ∂deSitter4Measure 1 =
      ∫ y in openInterval p1 q1,
        f (deSitter4DiamondInvariant y q1 / (1 + deSitter4DiamondInvariant y q1)) ∂deSitter4Measure 1 := by
    rw [← himg1, ds4_integral_scaleTranslate hlam q.2 (isOpen_openInterval p1 q1).measurableSet (hFR_meas q)]
    refine setIntegral_congr_fun (isOpen_openInterval p1 q1).measurableSet fun y _ => ?_
    have hi := ds4_invariant_scaleTranslate hlam q.2 y q1
    rw [hmap_q] at hi
    rw [hi]
  have hred1_L : ∫ x in openInterval p q,
      f (deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x)) ∂deSitter4Measure 1 =
      ∫ x in openInterval p1 q1,
        f (deSitter4DiamondInvariant p1 x / (1 + deSitter4DiamondInvariant p1 x)) ∂deSitter4Measure 1 := by
    rw [← himg1, ds4_integral_scaleTranslate hlam q.2 (isOpen_openInterval p1 q1).measurableSet (hFL_meas p)]
    refine setIntegral_congr_fun (isOpen_openInterval p1 q1).measurableSet fun x _ => ?_
    have hi := ds4_invariant_scaleTranslate hlam q.2 p1 x
    rw [hmap_p] at hi
    rw [hi]
  rw [hred1_R, hred1_L]
  by_cases hd0 : dvec = 0
  · have hqD_eq : qD = (T / (2 + T)) ^ 2 := by
      have hsig : deSitter4DiamondInvariant p q = T ^ 2 / (4 * (1 + T)) := by
        rw [← hinv_1]
        unfold deSitter4DiamondInvariant
        simp only [p1, q1, hd0, sub_self, norm_zero]
        have h1T : 1 + T ≠ 0 := by linarith
        have h1Tn : -1 - T ≠ 0 := by linarith
        field_simp [h1T, h1Tn]; ring
      rw [hqD_def, hsig]
      have h1T : 1 + T ≠ 0 := by linarith
      have h2T : 2 + T ≠ 0 := by linarith
      have hden : 1 + T ^ 2 / (4 * (1 + T)) = (2 + T) ^ 2 / (4 * (1 + T)) := by
        field_simp [h1T]; ring
      rw [hden]
      field_simp [h1T, h2T]
    rw [hqD_eq]
    obtain ⟨hupR, hupL⟩ := ds4_upright_unit_pushforward hT_pos hf hM
    refine ⟨?_, ?_⟩
    · rw [← hupR]
      simp only [p1, q1, hd0]
      exact setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun y hy => by
        rw [ite_eq_left (ds4_invariant_pos (by norm_num : (-1 : ℝ) < 0) hy.2).2.1]
    · rw [← hupL]
      simp only [p1, q1, hd0]
      exact setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun x hx => by
        have hx1 : x.1 < 0 :=
          (ds4_invariant_pos (q := ((-1 : ℝ), (0 : Space3))) (by norm_num) hx.2).1
        rw [ite_eq_left (ds4_invariant_pos (p := ((-1 - T : ℝ), (0 : Space3))) hx1 hx.1).2.1]
  · let d : ℝ := ‖dvec‖
    have hd_pos : 0 < d := norm_pos_iff.mpr hd0
    have hdisc_pos : 0 < ((T - d) * (T + d + 2)) * ((T + d) * (T - d + 2)) := by
      have h1 : 0 < T - d := sub_pos.mpr hd_lt
      have h2 : 0 < T + d + 2 := by linarith
      have h3 : 0 < T + d := by linarith
      have h4 : 0 < T - d + 2 := by linarith
      positivity
    let B : ℝ := T ^ 2 + 2 * T - d ^ 2
    let r : ℝ := Real.sqrt (((T - d) * (T + d + 2)) * ((T + d) * (T - d + 2)))
    have hr_sq : r ^ 2 = B ^ 2 - 4 * d ^ 2 := by
      have hsq := Real.sq_sqrt hdisc_pos.le
      change r ^ 2 = _ at hsq; rw [hsq]; dsimp only [B]; ring
    have hB_gt : 2 * d < B := by dsimp only [B]; nlinarith [sub_pos.mpr hd_lt]
    have hr_lt_B : r < B := by nlinarith [Real.sqrt_pos.mpr hdisc_pos]
    let α : ℝ := (B - r) / (2 * d)
    have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
    have hα_lt1 : α < 1 := by
      rw [div_lt_one (by linarith)]
      have h1 : (B - 2 * d) ^ 2 < r ^ 2 := by rw [hr_sq]; nlinarith
      nlinarith [Real.sqrt_pos.mpr hdisc_pos]
    have hquad : d * α ^ 2 - B * α + d = 0 := by
      dsimp only [α]; field_simp [hd_pos.ne']; linarith [hr_sq]
    let avec : Space3 := (α / d) • dvec
    have havec_norm : ‖avec‖ = α := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα_pos.le hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
    let p2 : Event4 := ((1 : ℝ) * p1.1, avec + (1 : ℝ) • p1.2)
    let q2 : Event4 := ((1 : ℝ) * q1.1, avec + (1 : ℝ) • q1.2)
    have hq2_cone : q2 ∈ pastCone := by
      change ‖avec + (1 : ℝ) • (0 : Space3)‖ < -(1 * (-1 : ℝ))
      simp only [smul_zero, add_zero, havec_norm]; linarith
    have hp2q2 : p2 ∈ chronologicalPast q2 := by
      change ‖(avec + (1 : ℝ) • (0 : Space3)) - (avec + (1 : ℝ) • dvec)‖ < 1 * (-1 : ℝ) - 1 * (-1 - T)
      simp only [one_smul, add_sub_add_left_eq_sub, zero_sub, norm_neg]; linarith
    have hsub2 : openInterval p2 q2 ⊆ pastCone := fun z hz => by
      have htri : ‖z.2‖ ≤ ‖q2.2‖ + ‖q2.2 - z.2‖ := by
        have := norm_sub_le q2.2 (q2.2 - z.2); simpa using this
      have hq2c : ‖q2.2‖ < -q2.1 := hq2_cone
      have hlt : ‖q2.2 - z.2‖ < q2.1 - z.1 := hz.2
      change ‖z.2‖ < -z.1; linarith
    have hp2_cone : p2 ∈ pastCone := by
      have htri : ‖p2.2‖ ≤ ‖q2.2‖ + ‖q2.2 - p2.2‖ := by
        have := norm_sub_le q2.2 (q2.2 - p2.2); simpa using this
      have hq2c : ‖q2.2‖ < -q2.1 := hq2_cone
      have hlt : ‖q2.2 - p2.2‖ < q2.1 - p2.1 := hp2q2
      change ‖p2.2‖ < -p2.1; linarith
    let inv : Event4 → Event4 := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z
    let p3 : Event4 := inv q2
    let q3 : Event4 := inv p2
    have hsame_space : p3.2 = q3.2 := by
      have hqq2 : q2.1 ^ 2 - ‖q2.2‖ ^ 2 = 1 - α ^ 2 := by
        simp only [q2, q1, one_mul, smul_zero, add_zero, havec_norm]; ring
      have hqp2 : p2.1 ^ 2 - ‖p2.2‖ ^ 2 = (1 + T) ^ 2 - (d + α) ^ 2 := by
        have hv : avec + dvec = ((d + α) / d) • dvec := by
          dsimp only [avec]
          rw [show (α / d) • dvec + dvec = (α / d) • dvec + (1 : ℝ) • dvec by rw [one_smul], ← add_smul]
          congr 1; field_simp [hd_pos.ne']; ring
        have hnorm_hv : ‖((d + α) / d) • dvec‖ = d + α := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (show 0 ≤ d + α by linarith) hd_pos.le)]
          exact div_mul_cancel₀ (d + α) hd_pos.ne'
        simp only [p2, p1, one_mul, one_smul, hv, hnorm_hv]
        ring
      have h1 : 0 < 1 - α ^ 2 := by nlinarith
      have h2 : 0 < (1 + T) ^ 2 - (d + α) ^ 2 := by rw [← hqp2]; exact (ds4_inv_basic hp2_cone).1
      have hv : avec + dvec = ((d + α) / d) • dvec := by
        dsimp only [avec]
        rw [show (α / d) • dvec + dvec = (α / d) • dvec + (1 : ℝ) • dvec by rw [one_smul], ← add_smul]
        congr 1; field_simp [hd_pos.ne']; ring
      change (q2.1 ^ 2 - ‖q2.2‖ ^ 2)⁻¹ • (avec + (1 : ℝ) • (0 : Space3)) =
        (p2.1 ^ 2 - ‖p2.2‖ ^ 2)⁻¹ • (avec + (1 : ℝ) • dvec)
      rw [hqq2, hqp2, smul_zero, add_zero, one_smul, hv]
      have hrel : α * ((1 + T) ^ 2 - (d + α) ^ 2) = (d + α) * (1 - α ^ 2) := by
        have hq' : d * α ^ 2 - (T ^ 2 + 2 * T - d ^ 2) * α + d = 0 := hquad
        linear_combination -hq'
      have hcoeff : (1 - α ^ 2)⁻¹ * (α / d) = ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ * ((d + α) / d) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_comm (1 - α ^ 2)⁻¹, mul_comm ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹,
          ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h1.ne' h2.ne']
        exact hrel
      change (1 - α ^ 2)⁻¹ • ((α / d) • dvec) =
        ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ • (((d + α) / d) • dvec)
      rw [smul_smul (1 - α ^ 2)⁻¹ (α / d) dvec,
        smul_smul ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ ((d + α) / d) dvec, hcoeff]
    have hq3_cone : q3 ∈ pastCone := (ds4_inv_basic hp2_cone).2.1
    have hp3q3 : p3 ∈ chronologicalPast q3 := (ds4_inv_chronologicalPast hp2_cone hq2_cone hp2q2).1
    have hq3_neg : q3.1 < 0 := by have : ‖q3.2‖ < -q3.1 := hq3_cone; linarith [norm_nonneg q3.2]
    let lam3 : ℝ := -q3.1
    have hlam3 : 0 < lam3 := neg_pos.mpr hq3_neg
    let T3 : ℝ := (q3.1 - p3.1) / lam3
    have hp3q3_lt : ‖q3.2 - p3.2‖ < q3.1 - p3.1 := hp3q3
    have hT3_pos : 0 < T3 := div_pos (by linarith [norm_nonneg (q3.2 - p3.2)]) hlam3
    have hmap3_p : (lam3 * (-1 - T3 : ℝ), q3.2 + lam3 • (0 : Space3)) = p3 := by
      refine Prod.ext ?_ ?_
      · change lam3 * (-1 - (q3.1 - p3.1) / lam3) = p3.1; field_simp [hlam3.ne']; simp only [lam3]; ring
      · simp [hsame_space]
    have hmap3_q : (lam3 * (-1 : ℝ), q3.2 + lam3 • (0 : Space3)) = q3 := by
      refine Prod.ext ?_ ?_
      · change lam3 * (-1) = q3.1; simp only [lam3]; ring
      · simp
    have hqD_eq : qD = (T3 / (2 + T3)) ^ 2 := by
      have hinv_eq : deSitter4DiamondInvariant p q =
          deSitter4DiamondInvariant ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)) := by
        rw [← hinv_1, ← ds4_invariant_scaleTranslate one_pos avec p1 q1]
        change deSitter4DiamondInvariant p2 q2 = _
        rw [← (ds4_inv_invariant hp2_cone hq2_cone).1, ds4_invariant_symm]
        change deSitter4DiamondInvariant p3 q3 = _
        have hi := ds4_invariant_scaleTranslate hlam3 q3.2
          ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3))
        rw [hmap3_p, hmap3_q] at hi
        exact hi
      have hsig3 : deSitter4DiamondInvariant p q = T3 ^ 2 / (4 * (1 + T3)) := by
        rw [hinv_eq]
        unfold deSitter4DiamondInvariant
        simp only [sub_self, norm_zero]
        have h1T3 : 1 + T3 ≠ 0 := by linarith
        have h1T3n : -1 - T3 ≠ 0 := by linarith
        field_simp [h1T3, h1T3n]; ring
      rw [hqD_def, hsig3]
      have h1T3 : 1 + T3 ≠ 0 := by linarith
      have h2T3 : 2 + T3 ≠ 0 := by linarith
      have hden3 : 1 + T3 ^ 2 / (4 * (1 + T3)) = (2 + T3) ^ 2 / (4 * (1 + T3)) := by
        field_simp [h1T3]; ring
      rw [hden3]
      field_simp [h1T3, h2T3]
    have himg2 : (fun z : Event4 => ((1 : ℝ) * z.1, avec + (1 : ℝ) • z.2)) '' openInterval p1 q1 =
        openInterval p2 q2 := ds4_scaleTranslate_image_openInterval one_pos avec p1 q1
    have himg3 : (fun z : Event4 =>
        if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) ''
        openInterval p2 q2 = openInterval p3 q3 :=
      (ds4_inv_image_openInterval hq2_cone hp2q2).1
    have himg4 : (fun z : Event4 => (lam3 * z.1, q3.2 + lam3 • z.2)) ''
        openInterval ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)) = openInterval p3 q3 := by
      rw [ds4_scaleTranslate_image_openInterval hlam3 q3.2, hmap3_p, hmap3_q]
    obtain ⟨hupR, hupL⟩ := ds4_upright_unit_pushforward hT3_pos hf hM
    rw [hqD_eq]
    refine ⟨?_, ?_⟩
    · have htr : ∫ y in openInterval p1 q1,
          f (deSitter4DiamondInvariant y q1 / (1 + deSitter4DiamondInvariant y q1)) ∂deSitter4Measure 1 =
          ∫ y in openInterval p2 q2,
            f (deSitter4DiamondInvariant y q2 / (1 + deSitter4DiamondInvariant y q2)) ∂deSitter4Measure 1 := by
        rw [← himg2, ds4_integral_scaleTranslate one_pos avec (isOpen_openInterval p1 q1).measurableSet (hFR_meas q2)]
        refine setIntegral_congr_fun (isOpen_openInterval p1 q1).measurableSet fun y _ => ?_
        rw [ds4_invariant_scaleTranslate one_pos avec]
      have hinv_s : ∫ y in openInterval p2 q2,
          f (deSitter4DiamondInvariant y q2 / (1 + deSitter4DiamondInvariant y q2)) ∂deSitter4Measure 1 =
          ∫ x in openInterval p3 q3,
            f (deSitter4DiamondInvariant p3 x / (1 + deSitter4DiamondInvariant p3 x)) ∂deSitter4Measure 1 := by
        rw [← himg3, ds4_inv_setIntegral (isOpen_openInterval p2 q2).measurableSet hsub2 (hFL_meas p3)]
        refine setIntegral_congr_fun (isOpen_openInterval p2 q2).measurableSet fun y hy => ?_
        rw [ite_eq_left (ds4_inv_basic (hsub2 hy)).1,
          (ds4_inv_invariant hq2_cone (hsub2 hy)).1, ds4_invariant_symm]
      have hsc3 : ∫ x in openInterval p3 q3,
          f (deSitter4DiamondInvariant p3 x / (1 + deSitter4DiamondInvariant p3 x)) ∂deSitter4Measure 1 =
          ∫ x in openInterval ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
            f (deSitter4DiamondInvariant ((-1 - T3 : ℝ), (0 : Space3)) x /
              (1 + deSitter4DiamondInvariant ((-1 - T3 : ℝ), (0 : Space3)) x)) ∂deSitter4Measure 1 := by
        rw [← himg4, ds4_integral_scaleTranslate hlam3 q3.2 (isOpen_openInterval _ _).measurableSet (hFL_meas p3)]
        refine setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun x _ => ?_
        have hi := ds4_invariant_scaleTranslate hlam3 q3.2 ((-1 - T3 : ℝ), (0 : Space3)) x
        rw [hmap3_p] at hi
        rw [hi]
      rw [htr, hinv_s, hsc3, ← hupL]
      exact setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun x hx => by
        have hx1 : x.1 < 0 :=
          (ds4_invariant_pos (q := ((-1 : ℝ), (0 : Space3))) (by norm_num) hx.2).1
        rw [ite_eq_left (ds4_invariant_pos (p := ((-1 - T3 : ℝ), (0 : Space3))) hx1 hx.1).2.1]
    · have htr : ∫ x in openInterval p1 q1,
          f (deSitter4DiamondInvariant p1 x / (1 + deSitter4DiamondInvariant p1 x)) ∂deSitter4Measure 1 =
          ∫ x in openInterval p2 q2,
            f (deSitter4DiamondInvariant p2 x / (1 + deSitter4DiamondInvariant p2 x)) ∂deSitter4Measure 1 := by
        rw [← himg2, ds4_integral_scaleTranslate one_pos avec (isOpen_openInterval p1 q1).measurableSet (hFL_meas p2)]
        refine setIntegral_congr_fun (isOpen_openInterval p1 q1).measurableSet fun x _ => ?_
        rw [ds4_invariant_scaleTranslate one_pos avec]
      have hinv_s : ∫ x in openInterval p2 q2,
          f (deSitter4DiamondInvariant p2 x / (1 + deSitter4DiamondInvariant p2 x)) ∂deSitter4Measure 1 =
          ∫ y in openInterval p3 q3,
            f (deSitter4DiamondInvariant y q3 / (1 + deSitter4DiamondInvariant y q3)) ∂deSitter4Measure 1 := by
        rw [← himg3, ds4_inv_setIntegral (isOpen_openInterval p2 q2).measurableSet hsub2 (hFR_meas q3)]
        refine setIntegral_congr_fun (isOpen_openInterval p2 q2).measurableSet fun x hx => ?_
        rw [ite_eq_left (ds4_inv_basic (hsub2 hx)).1,
          (ds4_inv_invariant (hsub2 hx) hp2_cone).1, ds4_invariant_symm]
      have hsc3 : ∫ y in openInterval p3 q3,
          f (deSitter4DiamondInvariant y q3 / (1 + deSitter4DiamondInvariant y q3)) ∂deSitter4Measure 1 =
          ∫ y in openInterval ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
            f (deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)) /
              (1 + deSitter4DiamondInvariant y ((-1 : ℝ), (0 : Space3)))) ∂deSitter4Measure 1 := by
        rw [← himg4, ds4_integral_scaleTranslate hlam3 q3.2 (isOpen_openInterval _ _).measurableSet (hFR_meas q3)]
        refine setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun y _ => ?_
        have hi := ds4_invariant_scaleTranslate hlam3 q3.2 y ((-1 : ℝ), (0 : Space3))
        rw [hmap3_q] at hi
        rw [hi]
      rw [htr, hinv_s, hsc3, ← hupR]
      exact setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun y hy => by
        rw [ite_eq_left (ds4_invariant_pos (by norm_num : (-1 : ℝ) < 0) hy.2).2.1]

private theorem ds4_layerKernel_abs_le {u : ℝ} (hu : 0 ≤ u) : |layerKernel u| ≤ 34 := by
  have hexp := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one] at hexp
  have h0 : (1 : ℝ) ≤ Real.exp u := by linarith [sq_nonneg u, pow_nonneg hu 3]
  have h1 : u ≤ Real.exp u := by linarith [sq_nonneg u, pow_nonneg hu 3]
  have h2 : u ^ 2 ≤ 2 * Real.exp u := by linarith [pow_nonneg hu 3]
  have h3 : u ^ 3 ≤ 6 * Real.exp u := by linarith [sq_nonneg u]
  have hpoly : |layerPolynomial u| ≤ 34 * Real.exp u := by
    unfold layerPolynomial
    have t1 := abs_sub (1 - 9 * u + 8 * u ^ 2) (4 / 3 * u ^ 3)
    have t2 := abs_add_le (1 - 9 * u) (8 * u ^ 2)
    have t3 := abs_sub (1 : ℝ) (9 * u)
    rw [abs_of_nonneg (by positivity : 0 ≤ 4 / 3 * u ^ 3)] at t1
    rw [abs_of_nonneg (by positivity : 0 ≤ 8 * u ^ 2)] at t2
    rw [abs_of_nonneg (by positivity : 0 ≤ 9 * u), abs_one] at t3
    linarith
  unfold layerKernel
  rw [abs_mul, abs_of_pos (Real.exp_pos (-u))]
  have hm := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-u)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
  exact hm

private theorem ds4_ae_no_null_pairs {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0)
    (hpq : p ∈ chronologicalPast q) :
    let μH := (deSitter4Measure H).restrict (openInterval p q)
    letI : IsFiniteMeasure μH := isFiniteMeasure_deSitter4Measure_openInterval hH hq
    letI : NeZero μH := neZero_deSitter4Measure_openInterval hH hq hpq
    ∀ᵐ x ∂placementLaw ((μH univ)⁻¹ • μH), ∀ i j : ℕ, i ≠ j → x j ∉ nullCone4 (x i) := by
  intro μH
  let : IsFiniteMeasure μH := isFiniteMeasure_deSitter4Measure_openInterval hH hq
  let : NeZero μH := neZero_deSitter4Measure_openInterval hH hq hpq
  let P : Measure Event4 := (μH univ)⁻¹ • μH
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (NeZero.ne (μH univ)) (measure_ne_top μH univ)]
  have hP_null : ∀ z : Event4, P (nullCone4 z) = 0 := fun z => by
    have hd : deSitter4Measure H (nullCone4 z) = 0 := by
      rw [deSitter4Measure, withDensity_apply _ (measurableSet_nullCone4 z),
        Measure.restrict_eq_zero.mpr (volume_nullCone4 z), lintegral_zero_measure]
    have hm : μH (nullCone4 z) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans hd.le) bot_le
    simp [P, hm]
  have hpair : ∀ i j : ℕ, i ≠ j → ∀ᵐ x ∂placementLaw P, x j ∉ nullCone4 (x i) := by
    intro i j hne
    obtain ⟨l, rfl⟩ := exists_skipIndex hne.symm
    have hE_meas : MeasurableSet {x : ℕ → Event4 | x (skipIndex i l) ∈ nullCone4 (x i)} := by
      change MeasurableSet {x : ℕ → Event4 |
        ‖(x (skipIndex i l)).2 - (x i).2‖ = (x (skipIndex i l)).1 - (x i).1}
      exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
    rw [ae_iff]
    simp only [not_not]
    change placementLaw P {x : ℕ → Event4 | x (skipIndex i l) ∈ nullCone4 (x i)} = 0
    rw [← map_insertPoint P i, Measure.map_apply (measurable_insertPoint i) hE_meas]
    have hpre : insertPoint i ⁻¹' {x : ℕ → Event4 | x (skipIndex i l) ∈ nullCone4 (x i)} =
        {u : Event4 × (ℕ → Event4) | u.2 l ∈ nullCone4 u.1} := by
      ext u; simp [insertPoint_self, insertPoint_skip]
    have hpre_m : MeasurableSet {u : Event4 × (ℕ → Event4) | u.2 l ∈ nullCone4 u.1} := by
      rw [← hpre]; exact (measurable_insertPoint i) hE_meas
    rw [hpre, Measure.prod_apply hpre_m]
    have hsec : ∀ z : Event4,
        placementLaw P (Prod.mk z ⁻¹' {u : Event4 × (ℕ → Event4) | u.2 l ∈ nullCone4 u.1}) = 0 := by
      intro z
      change (Measure.infinitePi fun _ : ℕ => P) (Function.eval l ⁻¹' nullCone4 z) = 0
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => P) l).measure_preimage
        (measurableSet_nullCone4 z).nullMeasurableSet, hP_null z]
    simp_rw [hsec, lintegral_zero]
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hne : i = j
  · exact Eventually.of_forall fun _ h => (h hne).elim
  · filter_upwards [hpair i j hne] with x hx _
    exact hx

private theorem ds4_sprinkled_card_and_intervalCount_eq_ae (n : ℕ) {x : ℕ → Event4}
    (hno : ∀ i j : ℕ, i ≠ j → x j ∉ nullCone4 (x i)) :
    ((sprinkledFinset4 (n, x)).card : ℝ) = (n : ℝ) ∧
    ∀ k : ℕ, sprinkledIntervalCount4 k (n, x) =
      ∑ j ∈ Finset.range n,
        sprinkledLayerSum (fun y => openInterval y (x j)) k
          ((chronologicalPast (x j)).indicator (fun _ => (1 : ℝ))) (n, x) := by
  classical
  have hinj : Function.Injective x := fun i j hij => by
    by_contra hne
    refine hno i j hne ?_
    change ‖(x j).2 - (x i).2‖ = (x j).1 - (x i).1
    rw [hij, sub_self, sub_self, norm_zero]
  have hpref_inj : Function.Injective (samplePrefix4 n x) := fun a b hab =>
    Fin.ext (hinj hab)
  have hcard : (sprinkledFinset4 (n, x)).card = n := by
    unfold sprinkledFinset4
    rw [Finset.card_image_of_injective _ hpref_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨by exact_mod_cast hcard, fun k => ?_⟩
  have hprec_iff : ∀ {a b : ℕ}, a ≠ b →
      ((Precedes4 (x a) (x b) ∧ x a ≠ x b) ↔ x a ∈ chronologicalPast (x b)) := by
    intro a b hab
    constructor
    · rintro ⟨hp, _⟩
      have hne : ‖(x b).2 - (x a).2‖ ≠ (x b).1 - (x a).1 := hno a b hab
      exact lt_of_le_of_ne hp hne
    · intro hlt
      exact ⟨le_of_lt hlt, fun heq => hab (hinj heq)⟩
  unfold sprinkledIntervalCount4 causalSetIntervalCount4 sprinkledFinset4
  rw [Finset.sum_image (fun _ _ _ _ h => hpref_inj h)]
  have hinner_img : ∀ i : Fin n,
      (∑ y ∈ (Finset.univ : Finset (Fin n)).image (samplePrefix4 n x),
        if Precedes4 (samplePrefix4 n x i) y ∧ samplePrefix4 n x i ≠ y then
          if (((Finset.univ : Finset (Fin n)).image (samplePrefix4 n x)).filter
              (fun z => z ≠ samplePrefix4 n x i ∧ z ≠ y ∧
                Precedes4 (samplePrefix4 n x i) z ∧ Precedes4 z y)).card = k
          then (1 : ℝ) else 0
        else 0) =
      ∑ j : Fin n,
        if Precedes4 (x i.1) (x j.1) ∧ x i.1 ≠ x j.1 then
          if (((Finset.univ : Finset (Fin n)).image (samplePrefix4 n x)).filter
              (fun z => z ≠ x i.1 ∧ z ≠ x j.1 ∧
                Precedes4 (x i.1) z ∧ Precedes4 z (x j.1))).card = k
          then (1 : ℝ) else 0
        else 0 := fun i => Finset.sum_image (fun _ _ _ _ h => hpref_inj h)
  simp_rw [hinner_img]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i : Fin n,
    if Precedes4 (x i.1) (x j) ∧ x i.1 ≠ x j then
      if (((Finset.univ : Finset (Fin n)).image (samplePrefix4 n x)).filter
          (fun z => z ≠ x i.1 ∧ z ≠ x j ∧ Precedes4 (x i.1) z ∧ Precedes4 z (x j))).card = k
      then (1 : ℝ) else 0
    else 0) n]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    if Precedes4 (x i) (x j) ∧ x i ≠ x j then
      if (((Finset.univ : Finset (Fin n)).image (samplePrefix4 n x)).filter
          (fun z => z ≠ x i ∧ z ≠ x j ∧ Precedes4 (x i) z ∧ Precedes4 z (x j))).card = k
      then (1 : ℝ) else 0
    else 0) n]
  unfold sprinkledLayerSum layerWeight
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (x i ∈ chronologicalPast (x i)) := by
      change ¬ (‖(x i).2 - (x i).2‖ < (x i).1 - (x i).1); simp
    simp [hnot]
  · have hiff := hprec_iff hij
    by_cases hcp : x i ∈ chronologicalPast (x j)
    · rw [ite_eq_left (hiff.mpr hcp), indicator_of_mem hcp, one_mul]
      have hcnt_eq :
          ((((Finset.univ : Finset (Fin n)).image (samplePrefix4 n x)).filter
            (fun z => z ≠ x i ∧ z ≠ x j ∧ Precedes4 (x i) z ∧ Precedes4 z (x j))).card : ℝ) =
          countIn (openInterval (x i) (x j)) (n, x) := by
        unfold countIn
        have hsum_flt : ∑ l ∈ Finset.range n,
            (openInterval (x i) (x j)).indicator (fun _ => (1 : ℝ)) (x l) =
            (((Finset.range n).filter (fun l => x l ∈ openInterval (x i) (x j))).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : x l ∈ openInterval (x i) (x j) <;> simp [hl]
        rw [hsum_flt]
        congr 1
        refine Finset.card_bij
          (fun z hz => ((Finset.mem_image.mp (Finset.mem_filter.mp hz).1).choose : Fin n).1)
          ?_ ?_ ?_
        · intro z hz
          have hz_img := (Finset.mem_filter.mp hz).1
          have hz_p := (Finset.mem_filter.mp hz).2
          let l : Fin n := (Finset.mem_image.mp hz_img).choose
          have hl_eq : x l.1 = z := (Finset.mem_image.mp hz_img).choose_spec.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l.2, ?_⟩
          have hli : i ≠ l.1 := fun h => hz_p.1 (by rw [← hl_eq, h])
          have hlj : l.1 ≠ j := fun h => hz_p.2.1 (by rw [← hl_eq, h])
          have h1 : x i ∈ chronologicalPast (x l.1) :=
            (hprec_iff hli).mp ⟨by rw [hl_eq]; exact hz_p.2.2.1,
              fun h => hz_p.1 (by rw [← hl_eq]; exact h.symm)⟩
          have h2 : x l.1 ∈ chronologicalPast (x j) :=
            (hprec_iff hlj).mp ⟨by rw [hl_eq]; exact hz_p.2.2.2,
              fun h => hz_p.2.1 (by rw [← hl_eq]; exact h)⟩
          exact ⟨h1, h2⟩
        · intro z₁ hz₁ z₂ hz₂ hEq
          have h1 : x ((Finset.mem_image.mp (Finset.mem_filter.mp hz₁).1).choose.1) = z₁ :=
            (Finset.mem_image.mp (Finset.mem_filter.mp hz₁).1).choose_spec.2
          have h2 : x ((Finset.mem_image.mp (Finset.mem_filter.mp hz₂).1).choose.1) = z₂ :=
            (Finset.mem_image.mp (Finset.mem_filter.mp hz₂).1).choose_spec.2
          rw [← h1, ← h2, hEq]
        · intro l hl
          have hlr := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
          have hlo := (Finset.mem_filter.mp hl).2
          have hne_i : x l ≠ x i := fun h => by
            have h1 : ‖(x l).2 - (x i).2‖ < (x l).1 - (x i).1 := hlo.1
            rw [h, sub_self, sub_self, norm_zero] at h1; exact lt_irrefl 0 h1
          have hne_j : x l ≠ x j := fun h => by
            have h2 : ‖(x j).2 - (x l).2‖ < (x j).1 - (x l).1 := hlo.2
            rw [h, sub_self, sub_self, norm_zero] at h2; exact lt_irrefl 0 h2
          have hmem : x l ∈ ((Finset.univ : Finset (Fin n)).image (samplePrefix4 n x)).filter
              (fun z => z ≠ x i ∧ z ≠ x j ∧ Precedes4 (x i) z ∧ Precedes4 z (x j)) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨l, hlr⟩, Finset.mem_univ _, rfl⟩,
              hne_i, hne_j, le_of_lt hlo.1, le_of_lt hlo.2⟩
          refine ⟨x l, hmem, ?_⟩
          have heq := (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1).choose_spec.2
          exact hinj heq
      rw [← hcnt_eq]
      simp only [Nat.cast_inj]
    · rw [ite_eq_right (fun h => hcp (hiff.mp h)), indicator_of_notMem hcp, zero_mul]

private theorem ds4_measurable_pairLayerSum (k n : ℕ) :
    Measurable (fun q : Event4 × (ℕ → Event4) =>
      sprinkledLayerSum (fun y => openInterval y q.1) k
        ((chronologicalPast q.1).indicator (fun _ => (1 : ℝ))) (n, q.2)) ∧
    ∀ (x : Event4) (seq : ℕ → Event4),
      |sprinkledLayerSum (fun y => openInterval y x) k
        ((chronologicalPast x).indicator (fun _ => (1 : ℝ))) (n, seq)| ≤ (n : ℝ) := by
  have hcp_open : IsOpen {u : Event4 × Event4 | u.1 ∈ chronologicalPast u.2} := by
    change IsOpen {u : Event4 × Event4 | ‖u.2.2 - u.1.2‖ < u.2.1 - u.1.1}
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hoi_open : IsOpen {u : (Event4 × Event4) × Event4 | u.2 ∈ openInterval u.1.1 u.1.2} := by
    change IsOpen {u : (Event4 × Event4) × Event4 |
      ‖u.2.2 - u.1.1.2‖ < u.2.1 - u.1.1.1 ∧ ‖u.1.2.2 - u.2.2‖ < u.1.2.1 - u.2.1}
    exact (isOpen_lt
        (by fun_prop : Continuous fun u : (Event4 × Event4) × Event4 => ‖u.2.2 - u.1.1.2‖)
        (by fun_prop : Continuous fun u : (Event4 × Event4) × Event4 => u.2.1 - u.1.1.1)).inter
      (isOpen_lt
        (by fun_prop : Continuous fun u : (Event4 × Event4) × Event4 => ‖u.1.2.2 - u.2.2‖)
        (by fun_prop : Continuous fun u : (Event4 × Event4) × Event4 => u.1.2.1 - u.2.1))
  refine ⟨?_, fun x seq => ?_⟩
  · refine Finset.measurable_sum (Finset.range n) fun i _ => ?_
    have hind : Measurable fun q : Event4 × (ℕ → Event4) =>
        (chronologicalPast q.1).indicator (fun _ => (1 : ℝ)) (q.2 i) := by
      have heq : (fun q : Event4 × (ℕ → Event4) =>
          (chronologicalPast q.1).indicator (fun _ => (1 : ℝ)) (q.2 i)) =
          fun q => {u : Event4 × Event4 | u.1 ∈ chronologicalPast u.2}.indicator (fun _ => (1 : ℝ))
            (q.2 i, q.1) := by
        funext q; by_cases h : q.2 i ∈ chronologicalPast q.1 <;> simp [h]
      rw [heq]
      exact (measurable_const.indicator hcp_open.measurableSet).comp
        (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
    have hcnt : Measurable fun q : Event4 × (ℕ → Event4) =>
        countIn (openInterval (q.2 i) q.1) (n, q.2) := by
      have heq : (fun q : Event4 × (ℕ → Event4) => countIn (openInterval (q.2 i) q.1) (n, q.2)) =
          fun q => ∑ l ∈ Finset.range n,
            {u : (Event4 × Event4) × Event4 | u.2 ∈ openInterval u.1.1 u.1.2}.indicator
              (fun _ => (1 : ℝ)) ((q.2 i, q.1), q.2 l) := by
        funext q; unfold countIn
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : q.2 l ∈ openInterval (q.2 i) q.1 <;> simp [h]
      rw [heq]
      refine Finset.measurable_sum (Finset.range n) fun l _ =>
        (measurable_const.indicator hoi_open.measurableSet).comp
          ((((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst).prodMk
            ((measurable_pi_apply l).comp measurable_snd))
    exact hind.mul (Measurable.ite (hcnt (measurableSet_singleton (k : ℝ)))
      measurable_const measurable_const)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => abs_layerWeight_le _ k (C := 1) (fun y => by
      by_cases h : y ∈ chronologicalPast x <;> simp [h]) _ _).trans (le_of_eq ?_)
    simp

private theorem ds4_expected_pairLayerSum (r : ℝ≥0) (P : Measure Event4)
    [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (fun s : ℕ × (ℕ → Event4) =>
      ∑ j ∈ Finset.range s.1, sprinkledLayerSum (fun y => openInterval y (s.2 j)) k
        ((chronologicalPast (s.2 j)).indicator (fun _ => (1 : ℝ))) (s.1, s.2)) (spatialLaw r P) ∧
    ∫ s, (∑ j ∈ Finset.range s.1, sprinkledLayerSum (fun y => openInterval y (s.2 j)) k
        ((chronologicalPast (s.2 j)).indicator (fun _ => (1 : ℝ))) (s.1, s.2)) ∂spatialLaw r P =
      (r : ℝ) ^ 2 * ∫ x, ∫ y, (chronologicalPast x).indicator (fun _ => (1 : ℝ)) y *
        (((r : ℝ) * P.real (openInterval y x)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((r : ℝ) * P.real (openInterval y x)))) ∂P ∂P := by
  let Φ : ℕ → Event4 → (ℕ → Event4) → ℝ := fun n x seq =>
    sprinkledLayerSum (fun y => openInterval y x) k
      ((chronologicalPast x).indicator (fun _ => (1 : ℝ))) (n, seq)
  let G : ℕ × (ℕ → Event4) → ℝ := fun s => ∑ j ∈ Finset.range s.1, Φ s.1 (s.2 j) s.2
  have hΦ_meas : ∀ n : ℕ, Measurable fun q : Event4 × (ℕ → Event4) => Φ n q.1 q.2 := fun n =>
    (ds4_measurable_pairLayerSum k n).1
  have hΦ_bd : ∀ n x seq, |Φ n x seq| ≤ (n : ℝ) := fun n x seq =>
    (ds4_measurable_pairLayerSum k n).2 x seq
  have hΦ_slice_meas : ∀ (n j : ℕ), Measurable fun seq : ℕ → Event4 => Φ n (seq j) seq := by
    intro n j
    have hcomp : Measurable fun seq : ℕ → Event4 => (seq j, seq) :=
      (measurable_pi_apply j).prodMk measurable_id
    have h1 := (hΦ_meas n).comp hcomp
    have heq : ((fun q : Event4 × (ℕ → Event4) => Φ n q.1 q.2) ∘
        fun seq : ℕ → Event4 => (seq j, seq)) = fun seq => Φ n (seq j) seq := by
      funext seq; dsimp only [Function.comp_apply]
    exact heq ▸ h1
  have hG_meas : Measurable G := by
    refine measurable_from_prod_countable_right fun n => ?_
    change Measurable fun seq : ℕ → Event4 => ∑ j ∈ Finset.range n, Φ n (seq j) seq
    exact Finset.measurable_sum (Finset.range n) fun j _ => hΦ_slice_meas n j
  have hG_int : Integrable G (spatialLaw r P) := by
    change Integrable G ((poissonMeasure r).prod (placementLaw P))
    have hsq_int : Integrable (fun s : ℕ × (ℕ → Event4) => (s.1 : ℝ) ^ 2)
        ((poissonMeasure r).prod (placementLaw P)) :=
      (MyrheimMeyerPoisson.integrable_size_square r).comp_fst (placementLaw P)
    refine hsq_int.mono' hG_meas.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => hΦ_bd s.1 (s.2 j) s.2).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  have hslice : ∀ m : ℕ, ∫ seq, G (m + 1, seq) ∂placementLaw P =
      ((m + 1 : ℕ) : ℝ) * ∫ u : Event4 × (ℕ → Event4), Φ m u.1 u.2 ∂(P.prod (placementLaw P)) := by
    intro m
    have hint_j : ∀ j ∈ Finset.range (m + 1),
        Integrable (fun seq : ℕ → Event4 => Φ (m + 1) (seq j) seq) (placementLaw P) := fun j _ =>
      Integrable.of_bound (hΦ_slice_meas (m + 1) j).aestronglyMeasurable
        ((m + 1 : ℕ) : ℝ) (Eventually.of_forall fun seq => hΦ_bd (m + 1) (seq j) seq)
    dsimp only [G]
    rw [integral_finsetSum _ hint_j]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ∫ seq, Φ (m + 1) (seq j) seq ∂placementLaw P =
          ∫ u : Event4 × (ℕ → Event4), Φ m u.1 u.2 ∂(P.prod (placementLaw P)) := by
      intro j hj
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      conv_lhs => rw [← map_insertPoint P j]
      rw [integral_map (measurable_insertPoint j).aemeasurable
        (hΦ_slice_meas (m + 1) j).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hnot_self : u.1 ∉ chronologicalPast u.1 := by
        change ¬ (‖u.1.2 - u.1.2‖ < u.1.1 - u.1.1); simp
      have hnot_oi : ∀ y : Event4, u.1 ∉ openInterval y u.1 := fun y h => hnot_self h.2
      dsimp only [Φ, sprinkledLayerSum]
      rw [insertPoint_self]
      have hsum := sum_insertPoint (fun y => layerWeight (fun w => openInterval w u.1) k
        ((chronologicalPast u.1).indicator (fun _ => (1 : ℝ))) y (m + 1, insertPoint j u)) hj' u
      rw [hsum]
      have hhead : layerWeight (fun w => openInterval w u.1) k
          ((chronologicalPast u.1).indicator (fun _ => (1 : ℝ))) u.1 (m + 1, insertPoint j u) = 0 := by
        simp [layerWeight, hnot_self]
      rw [hhead, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcnt_skip : countIn (openInterval (u.2 i) u.1) (m + 1, insertPoint j u) =
          countIn (openInterval (u.2 i) u.1) (m, u.2) := by
        have hs := sum_insertPoint ((openInterval (u.2 i) u.1).indicator (fun _ => (1 : ℝ))) hj' u
        rw [indicator_of_notMem (hnot_oi (u.2 i)), zero_add] at hs
        exact hs
      simp only [layerWeight, hcnt_skip]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let J : ℕ → ℝ := fun m => ∫ u : Event4 × (ℕ → Event4), Φ m u.1 u.2 ∂(P.prod (placementLaw P))
  let T : ℕ → ℝ := fun n => ∫ seq, G (n, seq) ∂placementLaw P
  have hΦ_prod_meas : Measurable fun w : ℕ × (Event4 × (ℕ → Event4)) => Φ w.1 w.2.1 w.2.2 :=
    measurable_from_prod_countable_right hΦ_meas
  have hΦ_prod_int : Integrable (fun w : ℕ × (Event4 × (ℕ → Event4)) => Φ w.1 w.2.1 w.2.2)
      ((poissonMeasure r).prod (P.prod (placementLaw P))) :=
    ((PoissonCount.integrable_count r).comp_fst (P.prod (placementLaw P))).mono'
      hΦ_prod_meas.aestronglyMeasurable (Eventually.of_forall fun w => hΦ_bd w.1 w.2.1 w.2.2)
  have hTJ : ∫ n, T n ∂poissonMeasure r = (r : ℝ) * ∫ m, J m ∂poissonMeasure r := by
    have sJ := (hasSum_integral_poissonMeasure hΦ_prod_int.integral_prod_left).mul_left (r : ℝ)
    have sT := hasSum_integral_poissonMeasure hG_int.integral_prod_left
    have hshift : HasSum (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) /
        ((m + 1).factorial : ℝ)) • T (m + 1)) ((r : ℝ) * ∫ m, J m ∂poissonMeasure r) := by
      have hfun : (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) /
          ((m + 1).factorial : ℝ)) • T (m + 1)) = fun m => (r : ℝ) *
            ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) • J m) := by
        funext m
        have h := PoissonCount.weighted_mass_succ r m
        simp only [smul_eq_mul, T, hslice, J]
        rw [← mul_assoc, h, mul_assoc]
      rw [hfun]; exact sJ
    have hshift' := (hasSum_nat_add_iff (f := fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • T n) 1).mp hshift
    have hT0 : T 0 = 0 := by simp [T, G]
    rw [Finset.sum_range_one, hT0, smul_zero, add_zero] at hshift'
    exact sT.unique hshift'
  have hJy : ∫ m, J m ∂poissonMeasure r =
      ∫ x, (∫ ω, sprinkledLayerSum (fun y => openInterval y x) k
        ((chronologicalPast x).indicator (fun _ => (1 : ℝ))) ω ∂spatialLaw r P) ∂P := by
    have hJm : ∀ m, J m = ∫ x, (∫ seq, Φ m x seq ∂placementLaw P) ∂P := fun m =>
      integral_prod _ (Integrable.of_bound (hΦ_meas m).aestronglyMeasurable (m : ℝ)
        (Eventually.of_forall fun u => hΦ_bd m u.1 u.2))
    simp_rw [hJm]
    have hswap_int : Integrable (fun q : ℕ × Event4 => ∫ seq, Φ q.1 q.2 seq ∂placementLaw P)
        ((poissonMeasure r).prod P) := by
      have hsm_meas : Measurable fun w : (ℕ × Event4) × (ℕ → Event4) => Φ w.1.1 w.1.2 w.2 := by
        have hcomp : Measurable fun w : (ℕ × Event4) × (ℕ → Event4) => (w.1.1, (w.1.2, w.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        have h1 := hΦ_prod_meas.comp hcomp
        have heq : ((fun w : ℕ × (Event4 × (ℕ → Event4)) => Φ w.1 w.2.1 w.2.2) ∘
            fun w : (ℕ × Event4) × (ℕ → Event4) => (w.1.1, (w.1.2, w.2))) =
            fun w => Φ w.1.1 w.1.2 w.2 := by
          funext w; dsimp only [Function.comp_apply]
        exact heq ▸ h1
      have hsm : StronglyMeasurable fun w : (ℕ × Event4) × (ℕ → Event4) => Φ w.1.1 w.1.2 w.2 :=
        hsm_meas.stronglyMeasurable
      refine ((PoissonCount.integrable_count r).comp_fst P).mono'
        (hsm.integral_prod_right' (ν := placementLaw P)).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun seq =>
        hΦ_bd q.1 q.2 seq)).trans (le_of_eq ?_)
      rw [probReal_univ, mul_one]
    rw [integral_integral_swap hswap_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hx_meas : Measurable fun ω : ℕ × (ℕ → Event4) => Φ ω.1 x ω.2 := by
      have hcomp : Measurable fun ω : ℕ × (ℕ → Event4) => (ω.1, (x, ω.2)) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      have h1 := hΦ_prod_meas.comp hcomp
      have heq : ((fun w : ℕ × (Event4 × (ℕ → Event4)) => Φ w.1 w.2.1 w.2.2) ∘
          fun ω : ℕ × (ℕ → Event4) => (ω.1, (x, ω.2))) = fun ω => Φ ω.1 x ω.2 := by
        funext ω; dsimp only [Function.comp_apply]
      exact heq ▸ h1
    have hx_int : Integrable (fun ω : ℕ × (ℕ → Event4) => Φ ω.1 x ω.2) (spatialLaw r P) :=
      ((PoissonCount.integrable_count r).comp_fst (placementLaw P)).mono'
        hx_meas.aestronglyMeasurable (Eventually.of_forall fun ω => hΦ_bd ω.1 x ω.2)
    exact (integral_prod _ hx_int).symm
  have hinner_exp : ∀ x : Event4,
      (∫ ω, sprinkledLayerSum (fun y => openInterval y x) k
        ((chronologicalPast x).indicator (fun _ => (1 : ℝ))) ω ∂spatialLaw r P) =
      (r : ℝ) * ∫ y, (chronologicalPast x).indicator (fun _ => (1 : ℝ)) y *
        (((r : ℝ) * P.real (openInterval y x)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((r : ℝ) * P.real (openInterval y x)))) ∂P := fun x => by
    have hA : MeasurableSet {u : Event4 × Event4 | u.2 ∈ openInterval u.1 x} := by
      change MeasurableSet {u : Event4 × Event4 |
        ‖u.2.2 - u.1.2‖ < u.2.1 - u.1.1 ∧ ‖x.2 - u.2.2‖ < x.1 - u.2.1}
      have hc1 : Continuous fun u : Event4 × Event4 => ‖u.2.2 - u.1.2‖ :=
        ((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).norm
      have hc2 : Continuous fun u : Event4 × Event4 => u.2.1 - u.1.1 :=
        (continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)
      have hc3 : Continuous fun u : Event4 × Event4 => ‖x.2 - u.2.2‖ :=
        (continuous_const.sub (continuous_snd.comp continuous_snd)).norm
      have hc4 : Continuous fun u : Event4 × Event4 => x.1 - u.2.1 :=
        continuous_const.sub (continuous_fst.comp continuous_snd)
      exact ((isOpen_lt hc1 hc2).inter (isOpen_lt hc3 hc4)).measurableSet
    have hirr : ∀ y : Event4, y ∉ openInterval y x := fun y h => by
      have h1 : ‖y.2 - y.2‖ < y.1 - y.1 := h.1; simp at h1
    have hcp : MeasurableSet (chronologicalPast x) :=
      (isOpen_lt (continuous_const.sub continuous_snd).norm
        (continuous_const.sub continuous_fst)).measurableSet
    exact expected_sprinkledLayerSum r P hA hirr k (measurable_const.indicator hcp)
      (C := 1) fun y => by by_cases h : y ∈ chronologicalPast x <;> simp [h]
  refine ⟨hG_int, ?_⟩
  rw [spatialLaw, integral_prod _ hG_int]
  change ∫ n, T n ∂poissonMeasure r = _
  rw [hTJ, hJy]
  simp_rw [hinner_exp]
  rw [integral_const_mul, ← mul_assoc, ← sq]

private theorem ds4_expected_card_and_intervalCount4 {H : ℝ} (hH : 0 < H) {p q : Event4}
    (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q) (ρ : ℝ≥0) (k : ℕ) :
    let μH := (deSitter4Measure H).restrict (openInterval p q)
    letI : IsFiniteMeasure μH := isFiniteMeasure_deSitter4Measure_openInterval hH hq
    letI : NeZero μH := neZero_deSitter4Measure_openInterval hH hq hpq
    Integrable (fun s => ((sprinkledFinset4 s).card : ℝ)) (finiteVolumeLaw ρ μH) ∧
    (∫ s, ((sprinkledFinset4 s).card : ℝ) ∂finiteVolumeLaw ρ μH = (ρ : ℝ) * μH.real univ) ∧
    Integrable (sprinkledIntervalCount4 k) (finiteVolumeLaw ρ μH) ∧
    (∫ s, sprinkledIntervalCount4 k s ∂finiteVolumeLaw ρ μH =
      (ρ : ℝ) ^ 2 * ∫ x in openInterval p q, ∫ y in openInterval p x,
        (((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
          Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)))
        ∂deSitter4Measure H ∂deSitter4Measure H) := by
  intro μH
  let : IsFiniteMeasure μH := isFiniteMeasure_deSitter4Measure_openInterval hH hq
  let : NeZero μH := neZero_deSitter4Measure_openInterval hH hq hpq
  let P : Measure Event4 := (μH univ)⁻¹ • μH
  let r : ℝ≥0 := ρ * (μH univ).toNNReal
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (NeZero.ne (μH univ)) (measure_ne_top μH univ)]
  have hr_eq : (r : ℝ) = (ρ : ℝ) * μH.real univ := by
    simp only [r, NNReal.coe_mul, measureReal_def]; rfl
  have hμ_pos : 0 < μH.real univ :=
    ENNReal.toReal_pos (NeZero.ne (μH univ)) (measure_ne_top μH univ)
  have hae_no := ds4_ae_no_null_pairs hH hq hpq
  have hae_sp : ∀ᵐ s ∂spatialLaw r P, ∀ i j : ℕ, i ≠ j → s.2 j ∉ nullCone4 (s.2 i) := by
    rw [spatialLaw, Measure.ae_prod_iff_ae_ae]
    · exact Eventually.of_forall fun _ => hae_no
    · change MeasurableSet {s : ℕ × (ℕ → Event4) | ∀ i j : ℕ, i ≠ j → s.2 j ∉ nullCone4 (s.2 i)}
      have hset : {s : ℕ × (ℕ → Event4) | ∀ i j : ℕ, i ≠ j → s.2 j ∉ nullCone4 (s.2 i)} =
          ⋂ (i : ℕ) (j : ℕ) (_ : i ≠ j),
            {s : ℕ × (ℕ → Event4) | s.2 j ∉ nullCone4 (s.2 i)} := by
        ext s; simp
      rw [hset]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
      have h1 : Measurable fun s : ℕ × (ℕ → Event4) => ‖(s.2 j).2 - (s.2 i).2‖ :=
        ((measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)).sub
          (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))).norm
      have h2 : Measurable fun s : ℕ × (ℕ → Event4) => (s.2 j).1 - (s.2 i).1 :=
        (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).sub
          (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
      exact (measurableSet_eq_fun h1 h2).compl
  have hcard_ae : (fun s : ℕ × (ℕ → Event4) => ((sprinkledFinset4 s).card : ℝ)) =ᵐ[spatialLaw r P]
      fun s => (s.1 : ℝ) := by
    filter_upwards [hae_sp] with ⟨n, x⟩ hs
    exact (ds4_sprinkled_card_and_intervalCount_eq_ae n hs).1
  have hcard_int : Integrable (fun s => ((sprinkledFinset4 s).card : ℝ)) (spatialLaw r P) :=
    ((PoissonCount.integrable_count r).comp_fst (placementLaw P)).congr hcard_ae.symm
  have hcard_val : ∫ s, ((sprinkledFinset4 s).card : ℝ) ∂spatialLaw r P = (ρ : ℝ) * μH.real univ := by
    rw [integral_congr_ae hcard_ae, spatialLaw, integral_prod _
      ((PoissonCount.integrable_count r).comp_fst (placementLaw P))]
    simp_rw [integral_const, probReal_univ, one_smul]
    rw [PoissonCount.integral_count, hr_eq]
  have ⟨hG_int, hG_val⟩ := ds4_expected_pairLayerSum r P k
  have hG_ae : sprinkledIntervalCount4 k =ᵐ[spatialLaw r P] fun s : ℕ × (ℕ → Event4) =>
      ∑ j ∈ Finset.range s.1, sprinkledLayerSum (fun y => openInterval y (s.2 j)) k
        ((chronologicalPast (s.2 j)).indicator (fun _ => (1 : ℝ))) (s.1, s.2) := by
    filter_upwards [hae_sp] with ⟨n, x⟩ hs
    exact (ds4_sprinkled_card_and_intervalCount_eq_ae n hs).2 k
  have hcnt_int : Integrable (sprinkledIntervalCount4 k) (spatialLaw r P) :=
    hG_int.congr hG_ae.symm
  have hP_smul : ∀ f : Event4 → ℝ, (r : ℝ) * ∫ z, f z ∂P =
      (ρ : ℝ) * ∫ z in openInterval p q, f z ∂deSitter4Measure H := fun f => by
    dsimp only [P]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, hr_eq]
    have hne : μH.real univ ≠ 0 := hμ_pos.ne'
    change (ρ : ℝ) * μH.real univ * ((μH.real univ)⁻¹ * ∫ z in openInterval p q, f z ∂deSitter4Measure H) = _
    field_simp [hne]
  have hP_real : ∀ B : Set Event4, (r : ℝ) * P.real B = (ρ : ℝ) * μH.real B := fun B => by
    dsimp only [P]
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, hr_eq]
    have hne : μH.real univ ≠ 0 := hμ_pos.ne'
    change (ρ : ℝ) * μH.real univ * ((μH.real univ)⁻¹ * μH.real B) = _
    field_simp [hne]
  refine ⟨hcard_int, hcard_val, hcnt_int, ?_⟩
  change ∫ s, sprinkledIntervalCount4 k s ∂spatialLaw r P = _
  rw [integral_congr_ae hG_ae, hG_val]
  have hstep : (r : ℝ) ^ 2 * ∫ x, ∫ y, (chronologicalPast x).indicator (fun _ => (1 : ℝ)) y *
      (((r : ℝ) * P.real (openInterval y x)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((r : ℝ) * P.real (openInterval y x)))) ∂P ∂P =
      (r : ℝ) * ∫ x, (ρ : ℝ) * ∫ y in openInterval p q,
        (chronologicalPast x).indicator (fun _ => (1 : ℝ)) y *
          (((ρ : ℝ) * μH.real (openInterval y x)) ^ k / (k.factorial : ℝ) *
            Real.exp (-((ρ : ℝ) * μH.real (openInterval y x)))) ∂deSitter4Measure H ∂P := by
    rw [sq, mul_assoc, ← integral_const_mul]
    refine congrArg ((r : ℝ) * ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp_rw [hP_real]; exact hP_smul _
  rw [hstep]
  calc (r : ℝ) * ∫ x, (ρ : ℝ) * ∫ y in openInterval p q,
          (chronologicalPast x).indicator (fun _ => (1 : ℝ)) y *
            (((ρ : ℝ) * μH.real (openInterval y x)) ^ k / (k.factorial : ℝ) *
              Real.exp (-((ρ : ℝ) * μH.real (openInterval y x)))) ∂deSitter4Measure H ∂P
      = (ρ : ℝ) * ∫ x in openInterval p q, (ρ : ℝ) * ∫ y in openInterval p q,
          (chronologicalPast x).indicator (fun _ => (1 : ℝ)) y *
            (((ρ : ℝ) * μH.real (openInterval y x)) ^ k / (k.factorial : ℝ) *
              Real.exp (-((ρ : ℝ) * μH.real (openInterval y x)))) ∂deSitter4Measure H
          ∂deSitter4Measure H := hP_smul _
    _ = (ρ : ℝ) ^ 2 * ∫ x in openInterval p q, ∫ y in openInterval p x,
          (((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
            Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)))
          ∂deSitter4Measure H ∂deSitter4Measure H := by
        rw [integral_const_mul, ← mul_assoc, ← sq]
        refine congrArg ((ρ : ℝ) ^ 2 * ·) ?_
        refine setIntegral_congr_fun (isOpen_openInterval p q).measurableSet fun x hx => ?_
        have hcp_m : MeasurableSet (chronologicalPast x) :=
          (isOpen_lt (continuous_const.sub continuous_snd).norm
            (continuous_const.sub continuous_fst)).measurableSet
        have hind_mul : (fun y : Event4 =>
            (chronologicalPast x).indicator (fun _ => (1 : ℝ)) y *
              (((ρ : ℝ) * μH.real (openInterval y x)) ^ k / (k.factorial : ℝ) *
                Real.exp (-((ρ : ℝ) * μH.real (openInterval y x))))) =
            (chronologicalPast x).indicator fun y =>
              ((ρ : ℝ) * μH.real (openInterval y x)) ^ k / (k.factorial : ℝ) *
                Real.exp (-((ρ : ℝ) * μH.real (openInterval y x))) := by
          funext y
          by_cases h : y ∈ chronologicalPast x
          · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
          · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
        rw [hind_mul, setIntegral_indicator hcp_m]
        have hinter : openInterval p q ∩ chronologicalPast x = openInterval p x := by
          ext y
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩
            have htri : ‖q.2 - y.2‖ ≤ ‖q.2 - x.2‖ + ‖x.2 - y.2‖ := by
              have := norm_add_le (q.2 - x.2) (x.2 - y.2); simpa [sub_add_sub_cancel] using this
            have hx2 : ‖q.2 - x.2‖ < q.1 - x.1 := hx.2
            have hy2 : ‖x.2 - y.2‖ < x.1 - y.1 := h2
            exact ⟨⟨h1, by linarith⟩, h2⟩
        rw [hinter]
        refine setIntegral_congr_fun (isOpen_openInterval p x).measurableSet fun y hy => ?_
        have hsub_oi : openInterval y x ⊆ openInterval p q := fun z hz => by
          have h1 : ‖z.2 - p.2‖ ≤ ‖z.2 - y.2‖ + ‖y.2 - p.2‖ := by
            have := norm_add_le (z.2 - y.2) (y.2 - p.2); simpa [sub_add_sub_cancel] using this
          have h2 : ‖q.2 - z.2‖ ≤ ‖q.2 - x.2‖ + ‖x.2 - z.2‖ := by
            have := norm_add_le (q.2 - x.2) (x.2 - z.2); simpa [sub_add_sub_cancel] using this
          have hy1 : ‖y.2 - p.2‖ < y.1 - p.1 := hy.1
          have hz1 : ‖z.2 - y.2‖ < z.1 - y.1 := hz.1
          have hx2 : ‖q.2 - x.2‖ < q.1 - x.1 := hx.2
          have hz2 : ‖x.2 - z.2‖ < x.1 - z.1 := hz.2
          exact ⟨by linarith, by linarith⟩
        have hμ_oi : μH.real (openInterval y x) = deSitter4DiamondVolume H y x := by
          dsimp only [μH]
          rw [measureReal_def, Measure.restrict_apply (isOpen_openInterval y x).measurableSet,
            inter_eq_left.mpr hsub_oi]
          have hx1 : x.1 < 0 := (ds4_invariant_pos hq hx.2).1
          exact deSitter4Measure_openInterval_eq hH hx1 hy.2
        rw [hμ_oi]

private theorem ds4_measurable_1d_g_integral {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun r : ℝ => ∫ s in Ioo (0 : ℝ) r,
      (if 0 < s ∧ s < 1 ∧ 0 < r then
        4 * Real.pi / (1 - s) ^ 4 * (r - s ^ 2 / r + 2 * s * Real.log (s / r))
      else 0) * f s := by
  let K : ℝ → ℝ → ℝ := fun r s =>
    (Ioo (0 : ℝ) r).indicator (fun s =>
      (if 0 < s ∧ s < 1 ∧ 0 < r then
        4 * Real.pi / (1 - s) ^ 4 * (r - s ^ 2 / r + 2 * s * Real.log (s / r))
      else 0) * f s) s
  have hK_eq : (fun r : ℝ => ∫ s in Ioo (0 : ℝ) r,
        (if 0 < s ∧ s < 1 ∧ 0 < r then
          4 * Real.pi / (1 - s) ^ 4 * (r - s ^ 2 / r + 2 * s * Real.log (s / r))
        else 0) * f s) =
      fun r => ∫ s, K r s := funext fun r => (integral_indicator measurableSet_Ioo).symm
  rw [hK_eq]
  have hS : MeasurableSet {u : ℝ × ℝ | 0 < u.2 ∧ u.2 < u.1} :=
    (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ => (0 : ℝ)) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hS2 : MeasurableSet {u : ℝ × ℝ | 0 < u.2 ∧ u.2 < 1 ∧ 0 < u.1} :=
    (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ => (0 : ℝ)) measurable_snd).inter
      ((measurableSet_lt measurable_snd (measurable_const : Measurable fun _ : ℝ × ℝ => (1 : ℝ))).inter
        (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ => (0 : ℝ)) measurable_fst))
  have hunc : StronglyMeasurable (Function.uncurry K) := by
    have heq : Function.uncurry K = {u : ℝ × ℝ | 0 < u.2 ∧ u.2 < u.1}.indicator
        (fun u => (if u ∈ {u : ℝ × ℝ | 0 < u.2 ∧ u.2 < 1 ∧ 0 < u.1} then
          4 * Real.pi / (1 - u.2) ^ 4 *
            (u.1 - u.2 ^ 2 / u.1 + 2 * u.2 * Real.log (u.2 / u.1))
          else 0) * f u.2) := by
      funext u; dsimp only [Function.uncurry, K]
      by_cases h : u.2 ∈ Ioo (0 : ℝ) u.1
      · rw [indicator_of_mem h, indicator_of_mem (show u ∈ {u : ℝ × ℝ | 0 < u.2 ∧ u.2 < u.1} from h)]
        rfl
      · rw [indicator_of_notMem h,
          indicator_of_notMem (show u ∉ {u : ℝ × ℝ | 0 < u.2 ∧ u.2 < u.1} from h)]
    rw [heq]
    have hkern : Measurable fun u : ℝ × ℝ =>
        if u ∈ {u : ℝ × ℝ | 0 < u.2 ∧ u.2 < 1 ∧ 0 < u.1} then
          4 * Real.pi / (1 - u.2) ^ 4 *
            (u.1 - u.2 ^ 2 / u.1 + 2 * u.2 * Real.log (u.2 / u.1))
        else 0 :=
      Measurable.ite hS2 (by fun_prop) measurable_const
    exact ((hkern.mul (hf.comp measurable_snd)).indicator hS).stronglyMeasurable
  exact (hunc.integral_prod_right (ν := (volume : Measure ℝ))).measurable

private theorem ds4_volP_monotoneOn {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    MonotoneOn ds4VolP (Icc a b) := by
  have hd : ∀ t ∈ Ico a b, HasDerivAt ds4VolP (4 * Real.pi / 3 * (t / (1 - t))) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact (((hsub.log h1t.ne').neg.sub (hasDerivAt_id t)).const_mul (4 * Real.pi / 3)).congr_deriv
      (by field_simp [h1t.ne']; ring)
  have hcont : ContinuousOn ds4VolP (Icc a b) := by
    unfold ds4VolP
    exact continuousOn_const.mul (((Real.continuousOn_log.comp
      (continuous_const.sub continuous_id).continuousOn
      fun t (ht : t ∈ Icc a b) => ne_of_gt (by linarith [ht.2] : 0 < 1 - t)).neg).sub continuousOn_id)
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hd t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ⟨ht.1.le, ht.2⟩).deriv]
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have ht0 : 0 < t := ha.trans ht.1
      positivity)

private theorem ds4_double_integral_to_1d {p q : Event4} (hq : q.1 < 0)
    (hpq : p ∈ chronologicalPast q) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    let qD := if 0 < deSitter4DiamondInvariant p q then
      deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) else 0
    ∫ x in openInterval p q, ∫ y in openInterval p x,
        layerKernel (ρ₁ * deSitter4DiamondVolume 1 y x)
        ∂deSitter4Measure 1 ∂deSitter4Measure 1 =
      ∫ r in Ioo (0 : ℝ) qD,
        (if 0 < r ∧ r < 1 ∧ 0 < qD then
          4 * Real.pi / (1 - r) ^ 4 * (qD - r ^ 2 / qD + 2 * r * Real.log (r / qD))
        else 0) *
          ∫ s in Ioo (0 : ℝ) r,
            (if 0 < s ∧ s < 1 ∧ 0 < r then
              4 * Real.pi / (1 - s) ^ 4 * (r - s ^ 2 / r + 2 * s * Real.log (s / r))
            else 0) *
              layerKernel (ρ₁ * ds4VolP s) := by
  intro qD
  have hqD_def : qD = deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) :=
    ite_eq_left (ds4_invariant_pos hq hpq).2.1
  have hqD : qD ∈ Ioo (0 : ℝ) 1 := by rw [hqD_def]; exact (ds4_invariant_pos hq hpq).2.2
  have hfin1 : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval p q)) :=
    isFiniteMeasure_deSitter4Measure_openInterval one_pos hq
  let fk : ℝ → ℝ := fun s => layerKernel (ρ₁ * ds4VolP s)
  have hfk_m : Measurable fk := by
    dsimp only [fk, layerKernel, layerPolynomial, ds4VolP]; fun_prop
  have hfk_bd : ∀ s ∈ Ioo (0 : ℝ) 1, |fk s| ≤ 34 := fun s hs => by
    have hvol_nn : 0 ≤ ds4VolP s := by
      unfold ds4VolP
      have hl := Real.log_le_sub_one_of_pos (sub_pos.mpr hs.2)
      nlinarith [Real.pi_pos]
    exact ds4_layerKernel_abs_le (mul_nonneg hρ₁.le hvol_nn)
  let h_inner : ℝ → ℝ := fun r =>
    if r ∈ Ioo (0 : ℝ) qD then
      ∫ s in Ioo (0 : ℝ) r,
        (if 0 < s ∧ s < 1 ∧ 0 < r then
          4 * Real.pi / (1 - s) ^ 4 * (r - s ^ 2 / r + 2 * s * Real.log (s / r))
        else 0) * fk s
    else 0
  have h_inner_m : Measurable h_inner :=
    Measurable.ite measurableSet_Ioo (ds4_measurable_1d_g_integral hfk_m) measurable_const
  have h_inner_bd : ∀ r ∈ Ioo (0 : ℝ) 1, |h_inner r| ≤ 34 * ds4VolP qD := fun r _ => by
    dsimp only [h_inner]
    by_cases hr : r ∈ Ioo (0 : ℝ) qD
    · rw [ite_eq_left hr, ← Real.norm_eq_abs]
      have hr1 : r < 1 := hr.2.trans hqD.2
      have hdom : IntegrableOn (fun s =>
          (if 0 < s ∧ s < 1 ∧ 0 < r then
            4 * Real.pi / (1 - s) ^ 4 * (r - s ^ 2 / r + 2 * s * Real.log (s / r))
          else 0) * 34)
          (Ioo (0 : ℝ) r) := (ds4_g_tilde_integrable hr1).mul_const 34
      refine (norm_integral_le_of_norm_le hdom ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [ite_eq_left ⟨hs.1, hs.2.trans hr1, hr.1⟩]
        have hg := (ds4_g_tilde_bounds hs.1 hs.2 hr1).1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg.1]
        exact mul_le_mul_of_nonneg_left (hfk_bd s ⟨hs.1, hs.2.trans hr1⟩) hg.1
      · rw [integral_mul_const, ds4_g_tilde_integral hr.1 hr1]
        have hmono := ds4_volP_monotoneOn hr.1 hqD.2 (left_mem_Icc.mpr hr.2.le)
          (right_mem_Icc.mpr hr.2.le) hr.2.le
        linarith
    · rw [ite_eq_right hr, abs_zero]
      have hvol_nn : 0 ≤ ds4VolP qD := by
        unfold ds4VolP; have hl := Real.log_le_sub_one_of_pos (sub_pos.mpr hqD.2)
        nlinarith [Real.pi_pos]
      positivity
  have hstep_x : EqOn (fun x : Event4 => ∫ y in openInterval p x,
        layerKernel (ρ₁ * deSitter4DiamondVolume 1 y x) ∂deSitter4Measure 1)
      (fun x : Event4 => h_inner (if 0 < deSitter4DiamondInvariant p x then
        deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x) else 0))
      (openInterval p q) := by
    intro x hx
    dsimp only
    have hx1 : x.1 < 0 := (ds4_invariant_pos hq hx.2).1
    have hσpx : 0 < deSitter4DiamondInvariant p x := (ds4_invariant_pos hx1 hx.1).2.1
    rw [ite_eq_left hσpx]
    have hr_mem := (ds4_invariant_pos hx1 hx.1).2.2
    have hr_lt_qD : deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x) < qD := by
      have hsub : openInterval p x ⊆ openInterval p q := fun z hz => by
        have htri : ‖q.2 - z.2‖ ≤ ‖q.2 - x.2‖ + ‖x.2 - z.2‖ := by
          have := norm_add_le (q.2 - x.2) (x.2 - z.2); simpa [sub_add_sub_cancel] using this
        exact ⟨hz.1, by linarith [hx.2, hz.2]⟩
      have hsub_ne : openInterval x q ⊆ openInterval p q \ openInterval p x := fun z hz => by
        have htri : ‖z.2 - p.2‖ ≤ ‖z.2 - x.2‖ + ‖x.2 - p.2‖ := by
          have := norm_add_le (z.2 - x.2) (x.2 - p.2); simpa [sub_add_sub_cancel] using this
        refine ⟨⟨by linarith [hx.1, hz.1], hz.2⟩, fun hzx => ?_⟩
        have h1 : ‖z.2 - x.2‖ < z.1 - x.1 := hz.1
        have h2 : ‖x.2 - z.2‖ < x.1 - z.1 := hzx.2
        linarith [norm_nonneg (z.2 - x.2), norm_nonneg (x.2 - z.2)]
      have hpos_diff : 0 < deSitter4Measure 1 (openInterval x q) :=
        pos_iff_ne_zero.mpr (by
          let := neZero_deSitter4Measure_openInterval one_pos hq hx.2
          simpa [Measure.restrict_apply_univ] using NeZero.ne
            (((deSitter4Measure 1).restrict (openInterval x q)) univ))
      have hlt_top : deSitter4Measure 1 (openInterval p q) ≠ ⊤ := by
        simpa [Measure.restrict_apply_univ] using measure_ne_top
          ((deSitter4Measure 1).restrict (openInterval p q)) univ
      have hlt_meas : deSitter4Measure 1 (openInterval p x) < deSitter4Measure 1 (openInterval p q) := by
        have hsplit := measure_add_measure_compl (μ := (deSitter4Measure 1).restrict (openInterval p q))
          (isOpen_openInterval p x).measurableSet
        have hpos_compl : 0 < deSitter4Measure 1 (openInterval p q \ openInterval p x) :=
          lt_of_lt_of_le hpos_diff (measure_mono hsub_ne)
        have hadd : deSitter4Measure 1 (openInterval p x) +
            deSitter4Measure 1 (openInterval p q \ openInterval p x) =
            deSitter4Measure 1 (openInterval p q) := by
          simpa [Measure.restrict_apply (isOpen_openInterval p x).measurableSet,
            Measure.restrict_apply (isOpen_openInterval p x).measurableSet.compl,
            inter_eq_left.mpr hsub, sdiff_eq, inter_comm] using hsplit
        rw [← hadd]
        exact ENNReal.lt_add_right (ne_top_of_le_ne_top hlt_top (measure_mono hsub)) hpos_compl.ne'
      have hlt_vol : ds4VolP (deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x)) <
          ds4VolP qD := by
        rw [hqD_def, ← (ds4_diamondVolume_one_eq_ds4VolP hx1 hx.1).1,
          ← (ds4_diamondVolume_one_eq_ds4VolP hq hpq).1,
          ← deSitter4Measure_openInterval_eq one_pos hx1 hx.1,
          ← deSitter4Measure_openInterval_eq one_pos hq hpq]
        exact (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top hlt_top (measure_mono hsub))
          hlt_top).mpr hlt_meas
      by_contra hge
      have hge' : qD ≤ deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x) :=
        not_lt.mp hge
      have hmono := ds4_volP_monotoneOn hqD.1 hr_mem.2 (left_mem_Icc.mpr hge')
        (right_mem_Icc.mpr hge') hge'
      linarith
    dsimp only [h_inner]
    rw [ite_eq_left ⟨hr_mem.1, hr_lt_qD⟩]
    have hcon : EqOn (fun y : Event4 => layerKernel (ρ₁ * deSitter4DiamondVolume 1 y x))
        (fun y : Event4 => fk (if 0 < deSitter4DiamondInvariant y x then
          deSitter4DiamondInvariant y x / (1 + deSitter4DiamondInvariant y x) else 0))
        (openInterval p x) := fun y hy => by
      dsimp only [fk]
      rw [ite_eq_left (ds4_invariant_pos hx1 hy.2).2.1,
        (ds4_diamondVolume_one_eq_ds4VolP hx1 hy.2).1]
    rw [setIntegral_congr_fun (isOpen_openInterval p x).measurableSet hcon]
    have hpf := (ds4_diamond_pushforward hx1 hx.1 hfk_m hfk_bd).1
    rwa [ite_eq_left hσpx] at hpf
  rw [setIntegral_congr_fun (isOpen_openInterval p q).measurableSet hstep_x,
    (ds4_diamond_pushforward hq hpq h_inner_m h_inner_bd).2]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr' : r ∈ Ioo (0 : ℝ) qD := hr
  dsimp only [h_inner, fk]
  rw [ite_eq_left hr']

private theorem ds4_scaledMeanAction4DOn_eq_double_1d {H : ℝ} (hH : 0 < H) {p q : Event4}
    (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q) {ρ : ℝ≥0} (hρ : 0 < (ρ : ℝ)) :
    let μH := (deSitter4Measure H).restrict (openInterval p q)
    letI : IsFiniteMeasure μH := isFiniteMeasure_deSitter4Measure_openInterval hH hq
    letI : NeZero μH := neZero_deSitter4Measure_openInterval hH hq hpq
    let qD := if 0 < deSitter4DiamondInvariant p q then
      deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) else 0
    let ρ₁ := (ρ : ℝ) / H ^ 4
    scaledMeanAction4DOn μH ρ =
      (H ^ 2)⁻¹ * (bdElementCoefficient 4 * Real.sqrt ρ₁ *
        (ds4VolP qD -
          ρ₁ * ∫ r in Ioo (0 : ℝ) qD,
            (if 0 < r ∧ r < 1 ∧ 0 < qD then
              4 * Real.pi / (1 - r) ^ 4 * (qD - r ^ 2 / qD + 2 * r * Real.log (r / qD))
            else 0) *
              ∫ s in Ioo (0 : ℝ) r,
                (if 0 < s ∧ s < 1 ∧ 0 < r then
                  4 * Real.pi / (1 - s) ^ 4 * (r - s ^ 2 / r + 2 * s * Real.log (s / r))
                else 0) *
                  layerKernel (ρ₁ * ds4VolP s))) ∧ 0 ≤ ρ₁ := by
  intro μH qD ρ₁
  let : IsFiniteMeasure μH := isFiniteMeasure_deSitter4Measure_openInterval hH hq
  let : NeZero μH := neZero_deSitter4Measure_openInterval hH hq hpq
  have hqD_def : qD = deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) :=
    ite_eq_left (ds4_invariant_pos hq hpq).2.1
  have hqD : qD ∈ Ioo (0 : ℝ) 1 := by rw [hqD_def]; exact (ds4_invariant_pos hq hpq).2.2
  have hρ₁ : 0 < ρ₁ := div_pos hρ (pow_pos hH 4)
  refine ⟨?_, hρ₁.le⟩
  have hexp_k := fun k => ds4_expected_card_and_intervalCount4 hH hq hpq ρ k
  have haction_int : ∫ s, sprinkledAction4d s ∂finiteVolumeLaw ρ μH =
      bdElementCoefficient 4 * ((ρ : ℝ) * μH.real univ) +
        ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
          ((ρ : ℝ) ^ 2 * ∫ x in openInterval p q, ∫ y in openInterval p x,
            (((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
              Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)))
            ∂deSitter4Measure H ∂deSitter4Measure H) := by
    change ∫ s, bdElementCoefficient 4 * ((sprinkledFinset4 s).card : ℝ) +
        ∑ k ∈ Finset.range 4, bdCoefficient 4 k * sprinkledIntervalCount4 k s
        ∂finiteVolumeLaw ρ μH = _
    rw [integral_add ((hexp_k 0).1.const_mul _)
      (integrable_finsetSum (Finset.range 4) fun k _ => ((hexp_k k).2.2.1).const_mul _),
      integral_const_mul, (hexp_k 0).2.1,
      integral_finsetSum (Finset.range 4) fun k _ => ((hexp_k k).2.2.1).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (hexp_k k).2.2.2]
  have hmeas_H : deSitter4Measure H = ENNReal.ofReal (H ^ 4)⁻¹ • deSitter4Measure 1 := by
    refine Measure.ext fun S hS => ?_
    rw [smul_apply, smul_eq_mul, deSitter4Measure, deSitter4Measure,
      withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hS fun z _ => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hH.le 4))]
    congr 1; rw [one_mul, mul_pow, mul_inv]
  have hvol_H : ∀ a b : Event4, deSitter4DiamondVolume H a b = (H ^ 4)⁻¹ * deSitter4DiamondVolume 1 a b := by
    intro a b; unfold deSitter4DiamondVolume; field_simp [hH.ne']
  have hfin1 : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval p q)) :=
    isFiniteMeasure_deSitter4Measure_openInterval one_pos hq
  have hpois_le1 : ∀ (k : ℕ) {u : ℝ}, 0 ≤ u → u ^ k / (k.factorial : ℝ) * Real.exp (-u) ≤ 1 := by
    intro k u hu
    have hterm := Real.pow_div_factorial_le_exp u hu k
    have hm := mul_le_mul_of_nonneg_right hterm (Real.exp_pos (-u)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  have hterm_int_k : ∀ k : ℕ,
      IntegrableOn (fun x : Event4 => ∫ y in openInterval p x,
        (((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
          Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x)))) ∂deSitter4Measure 1)
        (openInterval p q) (deSitter4Measure 1) := by
    intro k
    let fk : ℝ → ℝ := fun s =>
      ((ρ₁ * ds4VolP s) ^ k / (k.factorial : ℝ) * Real.exp (-(ρ₁ * ds4VolP s)))
    have hfk_m : Measurable fk := by dsimp only [fk, ds4VolP]; fun_prop
    have hfk_bd : ∀ s ∈ Ioo (0 : ℝ) 1, |fk s| ≤ 1 := fun s hs => by
      have hu : 0 ≤ ρ₁ * ds4VolP s := by
        have hvol_nn : 0 ≤ ds4VolP s := by
          unfold ds4VolP; have hl := Real.log_le_sub_one_of_pos (sub_pos.mpr hs.2)
          nlinarith [Real.pi_pos]
        exact mul_nonneg hρ₁.le hvol_nn
      dsimp only [fk]
      rw [abs_of_nonneg (by positivity)]
      exact hpois_le1 k hu
    have hinner_eq : EqOn (fun x : Event4 => ∫ y in openInterval p x,
          (((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
            Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x)))) ∂deSitter4Measure 1)
        (fun x : Event4 => ∫ s in Ioo (0 : ℝ)
            (deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x)),
          (if 0 < s ∧ s < 1 ∧
              0 < deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x) then
            4 * Real.pi / (1 - s) ^ 4 *
              ((deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x)) -
                s ^ 2 / (deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x)) +
                2 * s * Real.log (s / (deSitter4DiamondInvariant p x /
                  (1 + deSitter4DiamondInvariant p x))))
          else 0) * fk s)
        (openInterval p q) := by
      intro x hx
      dsimp only
      have hx1 : x.1 < 0 := (ds4_invariant_pos hq hx.2).1
      have hcon : EqOn (fun y : Event4 =>
            ((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
              Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x))))
          (fun y : Event4 => fk (if 0 < deSitter4DiamondInvariant y x then
            deSitter4DiamondInvariant y x / (1 + deSitter4DiamondInvariant y x) else 0))
          (openInterval p x) := fun y hy => by
        dsimp only [fk]
        rw [ite_eq_left (ds4_invariant_pos hx1 hy.2).2.1,
          (ds4_diamondVolume_one_eq_ds4VolP hx1 hy.2).1]
      rw [setIntegral_congr_fun (isOpen_openInterval p x).measurableSet hcon]
      have hpf := (ds4_diamond_pushforward hx1 hx.1 hfk_m hfk_bd).1
      rwa [ite_eq_left (ds4_invariant_pos hx1 hx.1).2.1] at hpf
    have hparam_m : Measurable fun x : Event4 =>
        deSitter4DiamondInvariant p x / (1 + deSitter4DiamondInvariant p x) := by
      unfold deSitter4DiamondInvariant; fun_prop
    refine Integrable.of_bound ?_ (deSitter4DiamondVolume 1 p q) ?_
    · refine ((ds4_measurable_1d_g_integral hfk_m).comp hparam_m).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (isOpen_openInterval p q).measurableSet] with x hx
      exact (hinner_eq hx).symm
    · filter_upwards [ae_restrict_mem (isOpen_openInterval p q).measurableSet] with x hx
      have hsub : openInterval p x ⊆ openInterval p q := fun z hz => by
        have htri : ‖q.2 - z.2‖ ≤ ‖q.2 - x.2‖ + ‖x.2 - z.2‖ := by
          have := norm_add_le (q.2 - x.2) (x.2 - z.2); simpa [sub_add_sub_cancel] using this
        exact ⟨hz.1, by linarith [hx.2, hz.2]⟩
      have hfinx : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval p x)) :=
        isFiniteMeasure_deSitter4Measure_openInterval one_pos (ds4_invariant_pos hq hx.2).1
      refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
      · filter_upwards [ae_restrict_mem (isOpen_openInterval p x).measurableSet] with y hy
        have hx1 : x.1 < 0 := (ds4_invariant_pos hq hx.2).1
        rw [(ds4_diamondVolume_one_eq_ds4VolP hx1 hy.2).1, Real.norm_eq_abs]
        exact hfk_bd _ (ds4_invariant_pos hx1 hy.2).2.2
      · rw [one_mul, measureReal_def, Measure.restrict_apply_univ]
        have hle := ENNReal.toReal_mono
          (measure_ne_top ((deSitter4Measure 1).restrict (openInterval p q)) univ)
          (by simpa [Measure.restrict_apply_univ] using measure_mono (μ := deSitter4Measure 1) hsub)
        rw [Measure.restrict_apply_univ, deSitter4Measure_openInterval_eq one_pos hq hpq] at hle
        exact hle
  have hsum_combine : ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
      ((ρ : ℝ) ^ 2 * ∫ x in openInterval p q, ∫ y in openInterval p x,
        (((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
          Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)))
        ∂deSitter4Measure H ∂deSitter4Measure H) =
      -(4 / Real.sqrt 6) * (ρ₁ ^ 2 * ∫ x in openInterval p q, ∫ y in openInterval p x,
        layerKernel (ρ₁ * deSitter4DiamondVolume 1 y x) ∂deSitter4Measure 1 ∂deSitter4Measure 1) := by
    have hsmul_int : ∀ k : ℕ,
        (ρ : ℝ) ^ 2 * ∫ x in openInterval p q, ∫ y in openInterval p x,
          (((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
            Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)))
          ∂deSitter4Measure H ∂deSitter4Measure H =
        ρ₁ ^ 2 * ∫ x in openInterval p q, ∫ y in openInterval p x,
          (((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
            Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x))))
          ∂deSitter4Measure 1 ∂deSitter4Measure 1 := fun k => by
      have harg : ∀ y x : Event4, (ρ : ℝ) * deSitter4DiamondVolume H y x =
          ρ₁ * deSitter4DiamondVolume 1 y x := fun y x => by
        rw [hvol_H]; dsimp only [ρ₁]; ring
      simp_rw [harg, hmeas_H, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hH.le 4)), smul_eq_mul,
        integral_const_mul]
      dsimp only [ρ₁]; ring
    simp_rw [hsmul_int]
    have hpull : ∑ k ∈ Finset.range 4, bdCoefficient 4 k * (ρ₁ ^ 2 *
          ∫ x in openInterval p q, ∫ y in openInterval p x,
            ((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
              Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x)))
            ∂deSitter4Measure 1 ∂deSitter4Measure 1) =
        ρ₁ ^ 2 * ∫ x in openInterval p q,
          (∑ k ∈ Finset.range 4, bdCoefficient 4 k * ∫ y in openInterval p x,
            ((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
              Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x)))
            ∂deSitter4Measure 1) ∂deSitter4Measure 1 := by
      rw [integral_finsetSum (Finset.range 4) fun k _ => (hterm_int_k k).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]; ring
    rw [hpull]
    have hinner_sum : ∀ x ∈ openInterval p q,
        (∑ k ∈ Finset.range 4, bdCoefficient 4 k * ∫ y in openInterval p x,
          ((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
            Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x))) ∂deSitter4Measure 1) =
        -(4 / Real.sqrt 6) * ∫ y in openInterval p x,
          layerKernel (ρ₁ * deSitter4DiamondVolume 1 y x) ∂deSitter4Measure 1 := by
      intro x hx
      have hfinx : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval p x)) :=
        isFiniteMeasure_deSitter4Measure_openInterval one_pos (ds4_invariant_pos hq hx.2).1
      have hint_y : ∀ k ∈ Finset.range 4, IntegrableOn (fun y => bdCoefficient 4 k *
          ((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
            Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x))))
          (openInterval p x) (deSitter4Measure 1) := fun k _ => by
        refine Integrable.of_bound ?_ (|bdCoefficient 4 k|) ?_
        · exact (by unfold deSitter4DiamondVolume; fun_prop : Measurable fun y : Event4 =>
            bdCoefficient 4 k * ((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
              Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (isOpen_openInterval p x).measurableSet] with y hy
          have hx1 : x.1 < 0 := (ds4_invariant_pos hq hx.2).1
          have hvol_nn : 0 ≤ deSitter4DiamondVolume 1 y x := by
            rw [← deSitter4Measure_openInterval_eq one_pos hx1 hy.2]; exact ENNReal.toReal_nonneg
          have hu : 0 ≤ ρ₁ * deSitter4DiamondVolume 1 y x := mul_nonneg hρ₁.le hvol_nn
          have hnn : 0 ≤ (ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
              Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x)) := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_of_le_one_right (abs_nonneg _) (hpois_le1 k hu)
      have h1 : (∑ k ∈ Finset.range 4, bdCoefficient 4 k * ∫ y in openInterval p x,
            ((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
              Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x))) ∂deSitter4Measure 1) =
          ∫ y in openInterval p x, ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
            ((ρ₁ * deSitter4DiamondVolume 1 y x) ^ k / (k.factorial : ℝ) *
              Real.exp (-(ρ₁ * deSitter4DiamondVolume 1 y x))) ∂deSitter4Measure 1 := by
        rw [integral_finsetSum (Finset.range 4) hint_y]
        refine Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
      rw [h1, ← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_openInterval p x).measurableSet fun y _ => ?_
      have hk := layerKernel_eq_sum_bdCoefficient (ρ₁ * deSitter4DiamondVolume 1 y x)
      linarith
    rw [setIntegral_congr_fun (isOpen_openInterval p q).measurableSet hinner_sum,
      integral_const_mul]
    ring
  let I : ℝ := ∫ r in Ioo (0 : ℝ) qD,
    (if 0 < r ∧ r < 1 ∧ 0 < qD then
      4 * Real.pi / (1 - r) ^ 4 * (qD - r ^ 2 / qD + 2 * r * Real.log (r / qD))
    else 0) *
      ∫ s in Ioo (0 : ℝ) r,
        (if 0 < s ∧ s < 1 ∧ 0 < r then
          4 * Real.pi / (1 - s) ^ 4 * (r - s ^ 2 / r + 2 * s * Real.log (s / r))
        else 0) *
          layerKernel (ρ₁ * ds4VolP s)
  have h1d : ∫ x in openInterval p q, ∫ y in openInterval p x,
      layerKernel (ρ₁ * deSitter4DiamondVolume 1 y x) ∂deSitter4Measure 1 ∂deSitter4Measure 1 = I :=
    ds4_double_integral_to_1d hq hpq hρ₁
  unfold scaledMeanAction4DOn
  rw [ite_eq_right hρ.ne', haction_int, hsum_combine, h1d, bdElementCoefficient_four]
  have hvol_eq : μH.real univ = (H ^ 4)⁻¹ * ds4VolP qD := by
    dsimp only [μH]
    rw [measureReal_def, Measure.restrict_apply_univ, deSitter4Measure_openInterval_eq hH hq hpq,
      hvol_H, hqD_def, (ds4_diamondVolume_one_eq_ds4VolP hq hpq).1]
  rw [hvol_eq]
  have hsqrt_ρ₁ : Real.sqrt ρ₁ = Real.sqrt (ρ : ℝ) / H ^ 2 := by
    dsimp only [ρ₁]
    rw [Real.sqrt_div hρ.le, show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg H)]
  have hsr : Real.sqrt (ρ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsr_sq : Real.sqrt (ρ : ℝ) ^ 2 = (ρ : ℝ) := Real.sq_sqrt hρ.le
  change (Real.sqrt (ρ : ℝ))⁻¹ *
      (4 / Real.sqrt 6 * ((ρ : ℝ) * ((H ^ 4)⁻¹ * ds4VolP qD)) + -(4 / Real.sqrt 6) * (ρ₁ ^ 2 * I)) =
    (H ^ 2)⁻¹ * (4 / Real.sqrt 6 * Real.sqrt ρ₁ * (ds4VolP qD - ρ₁ * I))
  rw [hsqrt_ρ₁]
  dsimp only [ρ₁]
  field_simp [hH.ne', hsr, hs6]
  rw [hsr_sq]
  ring

private theorem ds4_flat_limit_vol_ratio :
    Tendsto
      (fun x : ℝ => if 0 < x then (2 * Real.log (Real.cosh x) - Real.tanh x ^ 2) / x ^ 4 else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hle_tanh : ∀ t : ℝ, 0 ≤ t → Real.tanh t ≤ t := fun t ht => by
    have hder : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x - Real.tanh x) (Real.tanh u ^ 2) u := fun u => by
      have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
      have ht_d : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
        have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc
        have heq : Real.sinh / Real.cosh = Real.tanh :=
          funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
        rw [heq] at h
        refine h.congr_deriv ?_
        have hcs := Real.cosh_sq_sub_sinh_sq u
        field_simp [hc]; linarith
      refine ((hasDerivAt_id u).sub ht_d).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
      have hcs := Real.cosh_sq_sub_sinh_sq u
      field_simp [hc]; linarith
    have hmono : Monotone (fun x : ℝ => x - Real.tanh x) :=
      monotone_of_deriv_nonneg (fun u => (hder u).differentiableAt)
        (fun u => by rw [(hder u).deriv]; exact sq_nonneg _)
    have h0 := hmono ht
    simp only [Real.tanh_zero, sub_zero] at h0
    linarith
  have hge_sinh : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
    have hder : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Real.sinh x - x) (Real.cosh u - 1) u := fun u =>
      (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    have hmono : Monotone (fun x : ℝ => Real.sinh x - x) :=
      monotone_of_deriv_nonneg (fun u => (hder u).differentiableAt)
        (fun u => by rw [(hder u).deriv]; linarith [Real.one_le_cosh u])
    have h0 := hmono ht
    simp only [Real.sinh_zero, sub_zero] at h0
    linarith
  have hbound : ∀ x : ℝ, 0 < x →
      1 / 2 / Real.cosh x ^ 3 ≤ (2 * Real.log (Real.cosh x) - Real.tanh x ^ 2) / x ^ 4 ∧
      (2 * Real.log (Real.cosh x) - Real.tanh x ^ 2) / x ^ 4 ≤ 1 / 2 := by
    intro x hx
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.cosh t) - Real.tanh t ^ 2
    have hF_der : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt F (2 * Real.tanh t ^ 3) t := fun t _ => by
      have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
      have h1 : HasDerivAt (fun u => 2 * Real.log (Real.cosh u)) (2 * Real.tanh t) t := by
        have h := ((Real.hasDerivAt_cosh t).log hc).const_mul 2
        refine h.congr_deriv ?_
        rw [Real.tanh_eq_sinh_div_cosh]
      have ht_d : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
        have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
        have heq : Real.sinh / Real.cosh = Real.tanh :=
          funext fun u => (Real.tanh_eq_sinh_div_cosh u).symm
        rw [heq] at h
        refine h.congr_deriv ?_
        have hcs := Real.cosh_sq_sub_sinh_sq t
        field_simp [hc]; linarith
      have h2 : HasDerivAt (fun u => Real.tanh u ^ 2) (2 * Real.tanh t / Real.cosh t ^ 2) t := by
        have h := ht_d.pow 2
        refine h.congr_deriv ?_
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring
      refine (h1.sub h2).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
      have hcs : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
      field_simp [hc]
      rw [hcs]; ring
    have hF_eq : F x = ∫ t in (0 : ℝ)..x, 2 * Real.tanh t ^ 3 := by
      have hcont : Continuous fun t : ℝ => 2 * Real.tanh t ^ 3 := by
        have heq : (fun t : ℝ => 2 * Real.tanh t ^ 3) = fun t => 2 * (Real.sinh t / Real.cosh t) ^ 3 :=
          funext fun t => by rw [Real.tanh_eq_sinh_div_cosh]
        rw [heq]
        exact continuous_const.mul ((Real.continuous_sinh.div Real.continuous_cosh
          fun t => (Real.cosh_pos t).ne').pow 3)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_der
        (hcont.intervalIntegrable 0 x)
      have hF0 : F 0 = 0 := by simp [F]
      linarith
    have hcont_tanh : Continuous fun t : ℝ => 2 * Real.tanh t ^ 3 := by
      have heq : (fun t : ℝ => 2 * Real.tanh t ^ 3) = fun t => 2 * (Real.sinh t / Real.cosh t) ^ 3 :=
        funext fun t => by rw [Real.tanh_eq_sinh_div_cosh]
      rw [heq]
      exact continuous_const.mul ((Real.continuous_sinh.div Real.continuous_cosh
        fun t => (Real.cosh_pos t).ne').pow 3)
    have hupper : F x ≤ x ^ 4 / 2 := by
      rw [hF_eq]
      have hcont_cube : Continuous fun t : ℝ => 2 * t ^ 3 :=
        continuous_const.mul (continuous_pow 3)
      have hle := intervalIntegral.integral_mono_on (μ := volume) hx.le
        (hcont_tanh.intervalIntegrable 0 x)
        (hcont_cube.intervalIntegrable 0 x) fun t ht => by
          have ht0 : 0 ≤ Real.tanh t := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_nonneg (le_trans ht.1 (hge_sinh t ht.1)) (Real.cosh_pos t).le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 (hle_tanh t ht.1) 3) two_pos.le
      have hint : ∫ t in (0 : ℝ)..x, 2 * t ^ 3 = x ^ 4 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        norm_num; ring
      linarith
    have hlower : x ^ 4 / 2 / Real.cosh x ^ 3 ≤ F x := by
      rw [hF_eq]
      have hcont_low : Continuous fun t : ℝ => 2 * (t ^ 3 / Real.cosh x ^ 3) :=
        continuous_const.mul ((continuous_pow 3).div_const (Real.cosh x ^ 3))
      have hle := intervalIntegral.integral_mono_on (μ := volume) hx.le
        (hcont_low.intervalIntegrable 0 x)
        (hcont_tanh.intervalIntegrable 0 x) fun t ht => by
          have hcm : Real.cosh t ≤ Real.cosh x := by
            have hd : ∀ u : ℝ, HasDerivAt Real.cosh (Real.sinh u) u := Real.hasDerivAt_cosh
            have hm : MonotoneOn Real.cosh (Ici 0) :=
              monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
                (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
                (fun u hu => by
                  rw [(hd u).deriv]; rw [interior_Ici] at hu
                  exact le_trans hu.out.le (hge_sinh u hu.out.le))
            exact hm ht.1 hx.le ht.2
          have ht_ge : t / Real.cosh x ≤ Real.tanh t := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact (div_le_div_of_nonneg_left ht.1 (Real.cosh_pos t) hcm).trans
              (div_le_div_of_nonneg_right (hge_sinh t ht.1) (Real.cosh_pos t).le)
          have h3 := pow_le_pow_left₀ (div_nonneg ht.1 (Real.cosh_pos x).le) ht_ge 3
          rw [div_pow] at h3
          exact mul_le_mul_of_nonneg_left h3 two_pos.le
      have hint : ∫ t in (0 : ℝ)..x, 2 * (t ^ 3 / Real.cosh x ^ 3) = x ^ 4 / 2 / Real.cosh x ^ 3 := by
        have heq : (fun t : ℝ => 2 * (t ^ 3 / Real.cosh x ^ 3)) =
            fun t => (2 / Real.cosh x ^ 3) * t ^ 3 := funext fun t => by ring
        rw [heq, intervalIntegral.integral_const_mul, integral_pow]
        norm_num; ring
      linarith
    have hx4 : 0 < x ^ 4 := pow_pos hx 4
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hx4]
      have : 1 / 2 / Real.cosh x ^ 3 * x ^ 4 = x ^ 4 / 2 / Real.cosh x ^ 3 := by ring
      linarith
    · rw [div_le_iff₀ hx4]; linarith
  have hlow_lim : Tendsto (fun x : ℝ => 1 / 2 / Real.cosh x ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun x : ℝ => 1 / 2 / Real.cosh x ^ 3) 0 :=
      continuousAt_const.div ((Real.continuous_cosh.continuousAt).pow 3)
        (pow_ne_zero 3 (Real.cosh_pos 0).ne')
    simpa [Real.cosh_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hres := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun x hx => (hbound x hx).1)
    (eventually_nhdsWithin_of_forall fun x hx => (hbound x hx).2)
  refine hres.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (ite_eq_left hx).symm

section Headlines

theorem desitter4d_diamond_mean_action_limit
    {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hq
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
      neZero_deSitter4Measure_openInterval hH hq hpq
    (1 / 2 : ℝ) *
        PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
          (event4ToCoordinates '' openInterval p q) (deSitter4Metric H) =
      6 * H ^ 2 * (deSitter4Measure H).real (openInterval p q) ∧
    (deSitter4Measure H).real (openInterval p q) = deSitter4DiamondVolume H p q ∧
    Tendsto
      (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
      atTop
      (𝓝 ((1 / 2 : ℝ) *
            PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
              (event4ToCoordinates '' openInterval p q) (deSitter4Metric H) +
          deSitter4DiamondWaistArea H p q)) := by
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hq
  let : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
    neZero_deSitter4Measure_openInterval hH hq hpq
  have hS_meas : MeasurableSet (event4ToCoordinates '' openInterval p q) :=
    event4ToCoordinates.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (isOpen_openInterval p q).measurableSet
  have hvol_eq : (deSitter4Measure H).real (openInterval p q) = deSitter4DiamondVolume H p q := by
    rw [measureReal_def]
    exact deSitter4Measure_openInterval_eq hH hq hpq
  have heh : (1 / 2 : ℝ) *
      PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
        (event4ToCoordinates '' openInterval p q) (deSitter4Metric H) =
      6 * H ^ 2 * (deSitter4Measure H).real (openInterval p q) := by
    unfold PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
    have hcon : EqOn
        (fun x => PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H) x *
          PhysProof.CurvedDivergenceTheorem.volDensity (deSitter4Metric H) x)
        (fun x => (12 * H ^ 2) *
          PhysProof.CurvedDivergenceTheorem.volDensity (deSitter4Metric H) x)
        (event4ToCoordinates '' openInterval p q) := by
      rintro x ⟨z, hz, rfl⟩
      have hz1 : z.1 < 0 := (ds4_invariant_pos hq hz.2).1
      have hx0 : event4ToCoordinates z 0 < 0 := by rwa [event4ToCoordinates_zero]
      dsimp only
      rw [scalarCurvature_deSitter4Metric hH hx0]
    rw [setIntegral_congr_fun hS_meas hcon, integral_const_mul]
    have hvol_int : ∫ x in event4ToCoordinates '' openInterval p q,
        PhysProof.CurvedDivergenceTheorem.volDensity (deSitter4Metric H) x =
        (deSitter4Measure H).real (openInterval p q) := by
      have hvd_eq : PhysProof.CurvedDivergenceTheorem.volDensity (deSitter4Metric H) =
          PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity (deSitter4Metric H) := rfl
      rw [hvd_eq]
      have hvd_nn : ∀ x, 0 ≤ PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity
          (deSitter4Metric H) x := fun x => Real.sqrt_nonneg _
      have hvd_meas : Measurable
          (PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity (deSitter4Metric H)) := by
        unfold PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity deSitter4Metric
        have hdet_m : Measurable fun x : PhysProof.EinsteinFromClausius.Coordinates =>
            (deSitter4Metric H x).det := by
          have hd : ∀ x : PhysProof.EinsteinFromClausius.Coordinates,
              (deSitter4Metric H x).det = -(((H * x 0) ^ 2)⁻¹ ^ 4) := fun x => by
            unfold deSitter4Metric
            rw [Matrix.det_smul, Fintype.card_fin,
              PhysProof.Pregeometry.CurvedVolumeMetricRecovery.minkowskiMat_det (d := 4)]
            ring
          simp_rw [hd]; fun_prop
        exact (hdet_m.abs).sqrt
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hvd_nn)
        hvd_meas.aestronglyMeasurable]
      change (PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume
        (deSitter4Metric H) (event4ToCoordinates '' openInterval p q)).toReal = _
      rw [← deSitter4Measure_eq_lorentzianVolume H (isOpen_openInterval p q).measurableSet,
        measureReal_def]
    rw [hvol_int]; ring
  refine ⟨heh, hvol_eq, ?_⟩
  let qD := deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q)
  have hqD := (ds4_invariant_pos hq hpq).2.2
  have hmaster := (ds4_double_1d_master_tendsto hqD.1 hqD.2).comp
    ((NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (pow_pos hH 4))
  have hscaled := hmaster.const_mul (H ^ 2)⁻¹
  have hlim_eq : (H ^ 2)⁻¹ * (6 * ds4VolP qD + 4 * Real.pi * qD) =
      (1 / 2 : ℝ) *
        PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
          (event4ToCoordinates '' openInterval p q) (deSitter4Metric H) +
        deSitter4DiamondWaistArea H p q := by
    rw [heh, hvol_eq]
    have hvol_H : deSitter4DiamondVolume H p q = (H ^ 4)⁻¹ * ds4VolP qD := by
      rw [← (ds4_diamondVolume_one_eq_ds4VolP hq hpq).1]
      unfold deSitter4DiamondVolume; field_simp [hH.ne']
    rw [hvol_H]
    unfold deSitter4DiamondWaistArea
    dsimp only [qD]
    field_simp [hH.ne']
  rw [hlim_eq] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with ρ hρ
  have hρ_pos : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr hρ
  have hρ₁_nn : 0 ≤ (ρ : ℝ) / H ^ 4 := div_nonneg hρ_pos.le (pow_nonneg hH.le 4)
  have heq_s := (ds4_scaledMeanAction4DOn_eq_double_1d hH hq hpq hρ_pos).1
  dsimp only [Function.comp_apply, id_eq] at heq_s ⊢
  rw [ite_eq_left (ds4_invariant_pos hq hpq).2.1] at heq_s
  rw [ite_eq_left hρ₁_nn]
  exact heq_s.symm

theorem desitter4d_upright_diamond_mean_action_limit
    {H τ : ℝ} (hH : 0 < H) (hτ : 0 < τ) :
    let p := deSitter4UprightPast H τ
    let q := deSitter4UprightFuture H τ
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH (deSitter4UprightFuture_neg H τ)
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
      neZero_deSitter4Measure_openInterval hH (deSitter4UprightFuture_neg H τ)
        (deSitter4UprightPast_mem_chronologicalPast hH hτ)
    deSitter4CentralProperDuration H p.1 q.1 = 2 * τ ∧
    causalDiamondWaist p q =
      {z : Event4 | z.1 = -Real.cosh (H * τ) ∧ ‖z.2‖ = Real.sinh (H * τ)} ∧
    deSitter4DiamondWaistArea H p q = deSitter4UprightWaistMetricArea H p.1 q.1 0 ∧
    deSitter4DiamondWaistArea H p q = 4 * Real.pi / H ^ 2 * Real.tanh (H * τ) ^ 2 ∧
    deSitter4DiamondVolume H p q =
      4 * Real.pi / (3 * H ^ 4) * (2 * Real.log (Real.cosh (H * τ)) - Real.tanh (H * τ) ^ 2) ∧
    6 * H ^ 2 * deSitter4DiamondVolume H p q + deSitter4DiamondWaistArea H p q =
      4 * Real.pi / H ^ 2 * (4 * Real.log (Real.cosh (H * τ)) - Real.tanh (H * τ) ^ 2) ∧
    Tendsto
      (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
      atTop
      (𝓝 (4 * Real.pi / H ^ 2 * (4 * Real.log (Real.cosh (H * τ)) - Real.tanh (H * τ) ^ 2))) := by
  intro p q
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH (deSitter4UprightFuture_neg H τ)
  let : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
    neZero_deSitter4Measure_openInterval hH (deSitter4UprightFuture_neg H τ)
      (deSitter4UprightPast_mem_chronologicalPast hH hτ)
  have hq : q.1 < 0 := deSitter4UprightFuture_neg H τ
  have hpq : p ∈ chronologicalPast q := deSitter4UprightPast_mem_chronologicalPast hH hτ
  have hle_pq : p.1 ≤ q.1 := by
    change -Real.exp (H * τ) ≤ -Real.exp (-(H * τ))
    linarith [Real.exp_le_exp.mpr (show -(H * τ) ≤ H * τ by nlinarith)]
  have hdur : deSitter4CentralProperDuration H p.1 q.1 = 2 * τ := by
    unfold deSitter4CentralProperDuration
    have hcon : EqOn (fun t : ℝ => Real.sqrt
          (-(deSitter4Metric H (event4ToCoordinates (t, (0 : Space3))) 0 0)))
        (fun t : ℝ => -(H * t)⁻¹) (uIcc p.1 q.1) := by
      intro t ht
      rw [uIcc_of_le hle_pq] at ht
      have ht_neg : t < 0 := ht.2.trans_lt hq
      have hmet : deSitter4Metric H (event4ToCoordinates (t, (0 : Space3))) 0 0 =
          -((H * t) ^ 2)⁻¹ := by
        unfold deSitter4Metric
        simp only [Matrix.smul_apply, smul_eq_mul, event4ToCoordinates_zero,
          PhysProof.CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
          PhysProof.CurvedNullToTensor.minkowskiDiag]
        norm_num
      have hnn : 0 ≤ -(H * t)⁻¹ := by
        have hnt : 0 < -(H * t) := by nlinarith
        rw [show -(H * t)⁻¹ = (-(H * t))⁻¹ by ring]
        exact inv_nonneg.mpr hnt.le
      dsimp only
      rw [hmet, neg_neg, show ((H * t) ^ 2)⁻¹ = (-(H * t)⁻¹) ^ 2 by ring, Real.sqrt_sq hnn]
    rw [intervalIntegral.integral_congr hcon]
    have hder : ∀ t ∈ uIcc p.1 q.1,
        HasDerivAt (fun s : ℝ => -(1 / H) * Real.log (-s)) (-(H * t)⁻¹) t := by
      intro t ht
      rw [uIcc_of_le hle_pq] at ht
      have ht_neg : t < 0 := ht.2.trans_lt hq
      have h1 := ((Real.hasDerivAt_log (neg_ne_zero.mpr ht_neg.ne)).comp t
        (hasDerivAt_id t).neg).const_mul (-(1 / H))
      refine h1.congr_deriv ?_
      field_simp [hH.ne', ht_neg.ne]
    have hcont : ContinuousOn (fun t : ℝ => -(H * t)⁻¹) (uIcc p.1 q.1) := by
      rw [uIcc_of_le hle_pq]
      exact ((continuousOn_const.mul continuousOn_id).inv₀ fun t ht =>
        mul_ne_zero hH.ne' (ht.2.trans_lt hq).ne).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    simp only [p, q, deSitter4UprightPast, deSitter4UprightFuture, neg_neg, Real.log_exp]
    field_simp [hH.ne']
    ring
  have hwaist_set : causalDiamondWaist p q =
      {z : Event4 | z.1 = -Real.cosh (H * τ) ∧ ‖z.2‖ = Real.sinh (H * τ)} := by
    ext z
    simp only [causalDiamondWaist, p, q, deSitter4UprightPast, deSitter4UprightFuture,
      sub_zero, zero_sub, norm_neg, mem_ofPred_eq, Real.cosh_eq, Real.sinh_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hinv : deSitter4DiamondInvariant p q = Real.sinh (H * τ) ^ 2 := by
    unfold deSitter4DiamondInvariant
    simp only [p, q, deSitter4UprightPast, deSitter4UprightFuture, sub_self, norm_zero,
      Real.sinh_eq]
    have hprod : Real.exp (H * τ) * Real.exp (-(H * τ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he1 : Real.exp (H * τ) ≠ 0 := (Real.exp_pos _).ne'
    have he2 : Real.exp (-(H * τ)) ≠ 0 := (Real.exp_pos _).ne'
    have hden : 4 * -Real.exp (H * τ) * -Real.exp (-(H * τ)) = 4 := by
      calc 4 * -Real.exp (H * τ) * -Real.exp (-(H * τ))
          = 4 * (Real.exp (H * τ) * Real.exp (-(H * τ))) := by ring
        _ = 4 := by rw [hprod]; ring
    rw [hden]
    ring
  have h1σ : 1 + deSitter4DiamondInvariant p q = Real.cosh (H * τ) ^ 2 := by
    rw [hinv, Real.cosh_sq']
  have hratio : deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) =
      Real.tanh (H * τ) ^ 2 := by
    rw [h1σ, hinv, Real.tanh_eq_sinh_div_cosh, div_pow]
  have hwaist_tanh : deSitter4DiamondWaistArea H p q =
      4 * Real.pi / H ^ 2 * Real.tanh (H * τ) ^ 2 := by
    unfold deSitter4DiamondWaistArea
    dsimp only
    rw [hratio]
  have hwaist_met : deSitter4DiamondWaistArea H p q = deSitter4UprightWaistMetricArea H p.1 q.1 0 := by
    rw [hwaist_tanh]
    unfold deSitter4UprightWaistMetricArea deSitter4Metric
    simp only [p, q, deSitter4UprightPast, deSitter4UprightFuture, Matrix.smul_apply, smul_eq_mul,
      event4ToCoordinates_zero, PhysProof.CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
      PhysProof.CurvedNullToTensor.minkowskiDiag]
    have hmid : (-Real.exp (H * τ) + -Real.exp (-(H * τ))) / 2 = -Real.cosh (H * τ) := by
      rw [Real.cosh_eq]; ring
    have hrad : (-Real.exp (-(H * τ)) - -Real.exp (H * τ)) / 2 = Real.sinh (H * τ) := by
      rw [Real.sinh_eq]; ring
    rw [hmid, hrad, Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh (H * τ) ≠ 0 := (Real.cosh_pos _).ne'
    norm_num
    field_simp [hH.ne', hc]
  have hvol_tanh : deSitter4DiamondVolume H p q =
      4 * Real.pi / (3 * H ^ 4) * (2 * Real.log (Real.cosh (H * τ)) - Real.tanh (H * τ) ^ 2) := by
    unfold deSitter4DiamondVolume
    change 4 * Real.pi / (3 * H ^ 4) * (Real.log (1 + deSitter4DiamondInvariant p q) -
      deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q)) = _
    rw [hratio, h1σ, Real.log_pow]
    push_cast; rfl
  have hsum_eq : 6 * H ^ 2 * deSitter4DiamondVolume H p q + deSitter4DiamondWaistArea H p q =
      4 * Real.pi / H ^ 2 * (4 * Real.log (Real.cosh (H * τ)) - Real.tanh (H * τ) ^ 2) := by
    rw [hvol_tanh, hwaist_tanh]
    field_simp [hH.ne']
    ring
  obtain ⟨heh, hvol, htend⟩ := desitter4d_diamond_mean_action_limit hH hq hpq
  rw [heh, hvol, hsum_eq] at htend
  exact ⟨hdur, hwaist_set, hwaist_met, hwaist_tanh, hvol_tanh, hsum_eq, htend⟩

theorem desitter4d_diamond_action_witnesses_and_controls :
    (∀ (D : Diamond4) (ρ : ℝ≥0),
      scaledMeanAction4DOn ((volume : Measure Event4).restrict D.region) ρ =
        scaledMeanAction4D D ρ) ∧
    (let p₁ := deSitter4UprightPast 1 1
     let q₁ := deSitter4UprightFuture 1 1
     let bulk₁ := (1 / 2 : ℝ) *
       PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
         (event4ToCoordinates '' openInterval p₁ q₁) (deSitter4Metric 1)
     let waist₁ := deSitter4DiamondWaistArea 1 p₁ q₁
     letI : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval p₁ q₁)) :=
       isFiniteMeasure_deSitter4Measure_openInterval one_pos (deSitter4UprightFuture_neg 1 1)
     letI : NeZero ((deSitter4Measure 1).restrict (openInterval p₁ q₁)) :=
       neZero_deSitter4Measure_openInterval one_pos (deSitter4UprightFuture_neg 1 1)
         (deSitter4UprightPast_mem_chronologicalPast one_pos one_pos)
     0 < bulk₁ ∧ 0 < waist₁ ∧
     diamondJointArea (heightTwoTauDiamond 1 one_pos) < bulk₁ + waist₁ ∧
     bulk₁ + waist₁ < 4 * Real.pi + 4 * Real.pi / 3 ∧
     Tendsto (scaledMeanAction4DOn ((deSitter4Measure 1).restrict (openInterval p₁ q₁)))
       atTop (𝓝 (bulk₁ + waist₁))) ∧
    (letI : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval witnessTiltedPast witnessTip)) :=
       isFiniteMeasure_deSitter4Measure_openInterval one_pos witness_tilted_hypotheses.2.1
     letI : NeZero ((deSitter4Measure 1).restrict (openInterval witnessTiltedPast witnessTip)) :=
       neZero_deSitter4Measure_openInterval one_pos witness_tilted_hypotheses.2.1
         witness_tilted_hypotheses.2.2.1
     0 < ‖witnessTip.2 - witnessTiltedPast.2‖ ∧
     deSitter4DiamondInvariant witnessTiltedPast witnessTip = 1 / 4 ∧
     deSitter4DiamondWaistArea 1 witnessTiltedPast witnessTip = 4 * Real.pi / 5 ∧
     Tendsto
       (scaledMeanAction4DOn ((deSitter4Measure 1).restrict (openInterval witnessTiltedPast witnessTip)))
       atTop (𝓝 (8 * Real.pi * Real.log (5 / 4) - 4 * Real.pi / 5))) ∧
    (∀ {τ : ℝ} (hτ : 0 < τ),
      Tendsto
        (fun H : ℝ =>
          (deSitter4Measure H).real
            (openInterval (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((volume : Measure Event4).real (heightTwoTauDiamond τ hτ).region)) ∧
      Tendsto
        (fun H : ℝ =>
          (1 / 2 : ℝ) *
            PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
              (event4ToCoordinates ''
                openInterval (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ))
              (deSitter4Metric H))
        (𝓝[>] (0 : ℝ))
        (𝓝 0) ∧
      Tendsto
        (fun H : ℝ =>
          deSitter4DiamondWaistArea H (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (diamondJointArea (heightTwoTauDiamond τ hτ)))) ∧
    (∀ {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q),
      letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
        isFiniteMeasure_deSitter4Measure_openInterval hH hq
      letI : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
        neZero_deSitter4Measure_openInterval hH hq hpq
      let bulk := (1 / 2 : ℝ) *
        PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
          (event4ToCoordinates '' openInterval p q) (deSitter4Metric H)
      let waist := deSitter4DiamondWaistArea H p q
      0 < 6 * H ^ 2 * deSitter4DiamondVolume H p q ∧
      0 < waist ∧
      6 * H ^ 2 * deSitter4DiamondVolume H p q <
        6 * H ^ 2 * deSitter4DiamondVolume H p q + waist ∧
      ¬ Tendsto (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
          atTop (𝓝 bulk) ∧
      ¬ Tendsto (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
          atTop (𝓝 waist) ∧
      ¬ Tendsto (scaledUnnormalizedMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
          atTop (𝓝 (bulk + waist))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D ρ
    unfold scaledMeanAction4DOn scaledMeanAction4D
    rw [poissonLaw4_eq_finiteVolume]
  · intro p₁ q₁ bulk₁ waist₁
    let : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval p₁ q₁)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos (deSitter4UprightFuture_neg 1 1)
    let : NeZero ((deSitter4Measure 1).restrict (openInterval p₁ q₁)) :=
      neZero_deSitter4Measure_openInterval one_pos (deSitter4UprightFuture_neg 1 1)
        (deSitter4UprightPast_mem_chronologicalPast one_pos one_pos)
    have hq₁ : q₁.1 < 0 := deSitter4UprightFuture_neg 1 1
    have hp₁q₁ : p₁ ∈ chronologicalPast q₁ := deSitter4UprightPast_mem_chronologicalPast one_pos one_pos
    obtain ⟨heh, hvol, htend⟩ := desitter4d_diamond_mean_action_limit one_pos hq₁ hp₁q₁
    obtain ⟨_, _, _, hwaist_t, hvol_t, hsum_t, _⟩ :=
      desitter4d_upright_diamond_mean_action_limit one_pos one_pos
    have hbulk_eq : bulk₁ = 8 * Real.pi * (2 * Real.log (Real.cosh 1) - Real.tanh 1 ^ 2) := by
      dsimp only [bulk₁]; rw [heh, hvol, hvol_t]; ring
    have hwaist_eq : waist₁ = 4 * Real.pi * Real.tanh 1 ^ 2 := by
      dsimp only [waist₁]; rw [hwaist_t]; ring
    have hsum_eq : bulk₁ + waist₁ = 4 * Real.pi * (4 * Real.log (Real.cosh 1) - Real.tanh 1 ^ 2) := by
      rw [hbulk_eq, hwaist_eq]; ring
    have he_lo : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_hi : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv_lo : (1 / 2.72 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he_hi
    have hinv_hi : Real.exp (-1) < (1 / 2.71 : ℝ) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he_lo
    have hc_lo : (1.53 : ℝ) < Real.cosh 1 := by rw [Real.cosh_eq]; linarith
    have hc_hi : Real.cosh 1 < (1.55 : ℝ) := by rw [Real.cosh_eq]; linarith
    have hs_lo : (1.17 : ℝ) < Real.sinh 1 := by rw [Real.sinh_eq]; linarith
    have hs_hi : Real.sinh 1 < (1.18 : ℝ) := by rw [Real.sinh_eq]; linarith
    have ht_lo : (0.56 : ℝ) < Real.tanh 1 ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, lt_div_iff₀ (sq_pos_of_pos (Real.cosh_pos 1))]
      nlinarith
    have ht_hi : Real.tanh 1 ^ 2 < (0.60 : ℝ) := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_iff₀ (sq_pos_of_pos (Real.cosh_pos 1))]
      nlinarith
    have hlog_lo : 2 * (Real.cosh 1 - 1) / (Real.cosh 1 + 1) ≤ Real.log (Real.cosh 1) := by
      have hder : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt (fun t : ℝ => Real.log t - 2 * (t - 1) / (t + 1))
            ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := fun x hx => by
        have hx1 : x + 1 ≠ 0 := by linarith [hx.out]
        have h2 : HasDerivAt (fun t : ℝ => 2 * (t - 1) / (t + 1)) (4 / (x + 1) ^ 2) x := by
          have h := (((hasDerivAt_id x).sub_const 1).const_mul 2).div ((hasDerivAt_id x).add_const 1) hx1
          exact h.congr_deriv (by simp only [id_eq]; field_simp [hx1]; ring)
        exact ((Real.hasDerivAt_log hx.out.ne').sub h2).congr_deriv
          (by field_simp [hx.out.ne', hx1]; ring)
      have hmono : MonotoneOn (fun t : ℝ => Real.log t - 2 * (t - 1) / (t + 1)) (Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          ((Real.continuousOn_log.mono fun x (hx : x ∈ Ici (1 : ℝ)) =>
            show x ≠ 0 by have h1 : 1 ≤ x := hx; linarith).sub
            ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
              (continuousOn_id.add continuousOn_const) fun x (hx : x ∈ Ici (1 : ℝ)) =>
                show x + 1 ≠ 0 by have h1 : 1 ≤ x := hx; linarith))
          (fun x hx => by
            have hx1 : 1 < x := by rwa [interior_Ici] at hx
            exact (hder x (lt_trans zero_lt_one hx1)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx1 : 1 < x := by rwa [interior_Ici] at hx
            rw [(hder x (lt_trans zero_lt_one hx1)).deriv]
            have hx0 : 0 < x := lt_trans zero_lt_one hx1
            positivity)
      have h1 := hmono (Set.mem_Ici.mpr (le_refl (1 : ℝ)))
        (Set.mem_Ici.mpr (by linarith : (1 : ℝ) ≤ Real.cosh 1))
        (by linarith)
      simp only [Real.log_one, sub_self, mul_zero, zero_div] at h1
      linarith
    have hlog_hi : Real.log (Real.cosh 1) ≤ (Real.cosh 1 ^ 2 - 1) / (2 * Real.cosh 1) := by
      have hder : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / (2 * t) - Real.log t)
            ((x - 1) ^ 2 / (2 * x ^ 2)) x := fun x hx => by
        have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / (2 * t))
            ((x ^ 2 + 1) / (2 * x ^ 2)) x := by
          have h := ((hasDerivAt_pow 2 x).sub_const 1).div ((hasDerivAt_id x).const_mul 2)
            (mul_ne_zero two_ne_zero hx.out.ne')
          refine h.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
          field_simp [hx.out.ne']; ring
        exact (h1.sub (Real.hasDerivAt_log hx.out.ne')).congr_deriv
          (by field_simp [hx.out.ne']; ring)
      have hmono : MonotoneOn (fun t : ℝ => (t ^ 2 - 1) / (2 * t) - Real.log t) (Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          ((((continuousOn_id.pow 2).sub continuousOn_const).div
            (continuousOn_const.mul continuousOn_id) fun x (hx : x ∈ Ici (1 : ℝ)) =>
              show 2 * x ≠ 0 by have h1 : 1 ≤ x := hx; linarith).sub
            (Real.continuousOn_log.mono fun x (hx : x ∈ Ici (1 : ℝ)) =>
              show x ≠ 0 by have h1 : 1 ≤ x := hx; linarith))
          (fun x hx => by
            have hx1 : 1 < x := by rwa [interior_Ici] at hx
            exact (hder x (lt_trans zero_lt_one hx1)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx1 : 1 < x := by rwa [interior_Ici] at hx
            rw [(hder x (lt_trans zero_lt_one hx1)).deriv]
            have hx0 : 0 < x := lt_trans zero_lt_one hx1
            positivity)
      have h1 := hmono (Set.mem_Ici.mpr (le_refl (1 : ℝ)))
        (Set.mem_Ici.mpr (by linarith : (1 : ℝ) ≤ Real.cosh 1))
        (by linarith)
      simp only [one_pow, sub_self, zero_div, Real.log_one] at h1
      linarith
    have hlog_gt : (0.41 : ℝ) < Real.log (Real.cosh 1) := by
      have h1 : (0.41 : ℝ) < 2 * (Real.cosh 1 - 1) / (Real.cosh 1 + 1) := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith
      linarith
    have hlog_lt : Real.log (Real.cosh 1) < (0.46 : ℝ) := by
      have h1 : (Real.cosh 1 ^ 2 - 1) / (2 * Real.cosh 1) < (0.46 : ℝ) := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have hflat_area : diamondJointArea (heightTwoTauDiamond 1 one_pos) = 4 * Real.pi := by
      unfold diamondJointArea heightTwoTauDiamond centeredDiamond4 Diamond4.properTime
        Diamond4.deltaT Diamond4.deltaX
      simp only [sub_self, norm_zero, sq, mul_zero, sub_zero, mul_one]
      have h1 : (2 : ℝ) / 2 - -2 / 2 = 2 := by norm_num
      rw [h1, Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    refine ⟨?_, ?_, ?_, ?_, htend⟩
    · rw [hbulk_eq]; nlinarith [Real.pi_pos]
    · rw [hwaist_eq]; nlinarith [Real.pi_pos]
    · rw [hflat_area, hsum_eq]; nlinarith [Real.pi_pos]
    · rw [hsum_eq]; nlinarith [Real.pi_pos]
  · let : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval witnessTiltedPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos witness_tilted_hypotheses.2.1
    let : NeZero ((deSitter4Measure 1).restrict (openInterval witnessTiltedPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval one_pos witness_tilted_hypotheses.2.1
        witness_tilted_hypotheses.2.2.1
    have hq := witness_tilted_hypotheses.2.1
    have hpq := witness_tilted_hypotheses.2.2.1
    have hnorm : ‖witnessTip.2 - witnessTiltedPast.2‖ = 1 := by
      simp only [witnessTip, witnessTiltedPast, zero_sub, norm_neg, PiLp.norm_single, norm_one]
    have hσ : deSitter4DiamondInvariant witnessTiltedPast witnessTip = 1 / 4 := by
      unfold deSitter4DiamondInvariant
      rw [hnorm]
      simp only [witnessTip, witnessTiltedPast]
      norm_num
    have hwaist : deSitter4DiamondWaistArea 1 witnessTiltedPast witnessTip = 4 * Real.pi / 5 := by
      unfold deSitter4DiamondWaistArea
      dsimp only
      rw [hσ]; ring
    obtain ⟨heh, hvol, htend⟩ := desitter4d_diamond_mean_action_limit one_pos hq hpq
    have hlim : (1 / 2 : ℝ) *
        PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
          (event4ToCoordinates '' openInterval witnessTiltedPast witnessTip) (deSitter4Metric 1) +
        deSitter4DiamondWaistArea 1 witnessTiltedPast witnessTip =
        8 * Real.pi * Real.log (5 / 4) - 4 * Real.pi / 5 := by
      rw [heh, hvol, hwaist]
      unfold deSitter4DiamondVolume
      change 6 * 1 ^ 2 * (4 * Real.pi / (3 * 1 ^ 4) *
        (Real.log (1 + deSitter4DiamondInvariant witnessTiltedPast witnessTip) -
          deSitter4DiamondInvariant witnessTiltedPast witnessTip /
            (1 + deSitter4DiamondInvariant witnessTiltedPast witnessTip))) + 4 * Real.pi / 5 = _
      rw [hσ]
      norm_num
      ring
    rw [hlim] at htend
    exact ⟨witness_tilted_hypotheses.2.2.2, hσ, hwaist, htend⟩
  · intro τ hτ
    have hscale : Tendsto (fun H : ℝ => H * τ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun H hH => mul_pos hH hτ⟩
      have hc : Continuous fun H : ℝ => H * τ := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hflat_vol : (volume : Measure Event4).real (heightTwoTauDiamond τ hτ).region =
        2 * Real.pi / 3 * τ ^ 4 := by
      rw [Diamond4.volume_real_region]
      unfold heightTwoTauDiamond centeredDiamond4 Diamond4.properTime
        Diamond4.deltaT Diamond4.deltaX
      simp only [sub_self, norm_zero, sq, mul_zero, sub_zero]
      have h1 : 2 * τ / 2 - -(2 * τ) / 2 = 2 * τ := by ring
      rw [h1, Real.sqrt_mul_self (by positivity : 0 ≤ 2 * τ)]
      ring
    have hflat_area : diamondJointArea (heightTwoTauDiamond τ hτ) = 4 * Real.pi * τ ^ 2 := by
      unfold diamondJointArea heightTwoTauDiamond centeredDiamond4 Diamond4.properTime
        Diamond4.deltaT Diamond4.deltaX
      simp only [sub_self, norm_zero, sq, mul_zero, sub_zero]
      have h1 : 2 * τ / 2 - -(2 * τ) / 2 = 2 * τ := by ring
      rw [h1, Real.sqrt_mul_self (by positivity : 0 ≤ 2 * τ)]
      ring
    have hvol_lim : Tendsto (fun H : ℝ => (deSitter4Measure H).real
        (openInterval (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((volume : Measure Event4).real (heightTwoTauDiamond τ hτ).region)) := by
      have h1 := (ds4_flat_limit_vol_ratio.comp hscale).const_mul (4 * Real.pi / 3 * τ ^ 4)
      have hlim_eq : 4 * Real.pi / 3 * τ ^ 4 * (1 / 2 : ℝ) =
          (volume : Measure Event4).real (heightTwoTauDiamond τ hτ).region := by
        rw [hflat_vol]; ring
      rw [hlim_eq] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with H hH
      have hH0 : 0 < H := hH
      obtain ⟨_, hvol_m, _⟩ := desitter4d_diamond_mean_action_limit hH0
        (deSitter4UprightFuture_neg H τ) (deSitter4UprightPast_mem_chronologicalPast hH0 hτ)
      obtain ⟨_, _, _, _, hvol_t, _, _⟩ := desitter4d_upright_diamond_mean_action_limit hH0 hτ
      rw [hvol_m, hvol_t]
      dsimp only [Function.comp_apply]
      rw [ite_eq_left (mul_pos hH0 hτ)]
      field_simp [hH0.ne', hτ.ne']
    have heh_lim : Tendsto (fun H : ℝ => (1 / 2 : ℝ) *
        PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
          (event4ToCoordinates ''
            openInterval (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ))
          (deSitter4Metric H)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun H : ℝ => 6 * H ^ 2 * (deSitter4Measure H).real
          (openInterval (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun H : ℝ => 6 * H ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous fun H : ℝ => 6 * H ^ 2 := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using h0.mul hvol_lim
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with H hH
      have hH0 : 0 < H := hH
      exact (desitter4d_diamond_mean_action_limit hH0
        (deSitter4UprightFuture_neg H τ) (deSitter4UprightPast_mem_chronologicalPast hH0 hτ)).1.symm
    have hwaist_lim : Tendsto (fun H : ℝ => deSitter4DiamondWaistArea H
        (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ))
        (𝓝[>] (0 : ℝ)) (𝓝 (diamondJointArea (heightTwoTauDiamond τ hτ))) := by
      have htanh_ratio : Tendsto (fun x : ℝ => Real.tanh x / x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hsinh : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hd := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
          simpa [Real.sinh_zero, Real.cosh_zero, div_eq_inv_mul] using hd
        have hcosh : Tendsto Real.cosh (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa [Real.cosh_zero] using (Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
        have hdiv := hsinh.div hcosh one_ne_zero
        rw [div_one] at hdiv
        refine hdiv.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
        have hx0 : 0 < x := hx
        dsimp only [Pi.div_apply]
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hx0.ne', (Real.cosh_pos x).ne']
      have h1 := ((htanh_ratio.comp hscale).pow 2).const_mul (4 * Real.pi * τ ^ 2)
      rw [one_pow, mul_one, ← hflat_area] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with H hH
      have hH0 : 0 < H := hH
      obtain ⟨_, _, _, hwaist_t, _, _, _⟩ := desitter4d_upright_diamond_mean_action_limit hH0 hτ
      rw [hwaist_t, hflat_area]
      dsimp only [Function.comp_apply]
      field_simp [hH0.ne', hτ.ne']
    exact ⟨hvol_lim, heh_lim, hwaist_lim⟩
  · intro H hH p q hq hpq bulk waist
    let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hq
    let : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
      neZero_deSitter4Measure_openInterval hH hq hpq
    obtain ⟨heh, hvol, htend⟩ := desitter4d_diamond_mean_action_limit hH hq hpq
    have hσ := (ds4_invariant_pos hq hpq).2.1
    have h1σ : 0 < 1 + deSitter4DiamondInvariant p q := by linarith
    have hvol_pos : 0 < deSitter4DiamondVolume H p q := by
      unfold deSitter4DiamondVolume
      change 0 < 4 * Real.pi / (3 * H ^ 4) * (Real.log (1 + deSitter4DiamondInvariant p q) -
        deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q))
      have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1σ)
        (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))
      rw [Real.log_inv] at hlt
      have hdiff : deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) =
          1 - (1 + deSitter4DiamondInvariant p q)⁻¹ := by
        field_simp [h1σ.ne']; ring
      have hpos_br : 0 < Real.log (1 + deSitter4DiamondInvariant p q) -
          deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q) := by linarith
      positivity
    have hbulk_pos : 0 < 6 * H ^ 2 * deSitter4DiamondVolume H p q := by positivity
    have hbulk_eq : bulk = 6 * H ^ 2 * deSitter4DiamondVolume H p q := by
      dsimp only [bulk]; rw [heh, hvol]
    have hwaist_pos : 0 < waist := by
      dsimp only [waist]; unfold deSitter4DiamondWaistArea; positivity
    have hlt_bw : 6 * H ^ 2 * deSitter4DiamondVolume H p q <
        6 * H ^ 2 * deSitter4DiamondVolume H p q + waist := by linarith
    have hnot_bulk : ¬ Tendsto
        (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
        atTop (𝓝 bulk) := fun h => by
      have heq := tendsto_nhds_unique htend h
      change bulk + waist = bulk at heq
      linarith
    have hnot_waist : ¬ Tendsto
        (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
        atTop (𝓝 waist) := fun h => by
      have heq := tendsto_nhds_unique htend h
      change bulk + waist = waist at heq
      linarith
    have hnot_unnorm : ¬ Tendsto
        (scaledUnnormalizedMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
        atTop (𝓝 (bulk + waist)) := by
      have hpt : ∀ S : Finset Event4,
          causalSetAction4d S = 4 / Real.sqrt 6 * unnormalizedAction4d S := fun S => by
        obtain ⟨c0, c1, c2, c3, -⟩ := bdCoefficient_four_values
        unfold causalSetAction4d unnormalizedAction4d
        rw [bdElementCoefficient_four, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2, c3]
        ring
      have hscale_unnorm : ∀ ρ : ℝ≥0,
          scaledUnnormalizedMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)) ρ =
            Real.sqrt 6 / 4 *
              scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)) ρ := by
        intro ρ
        unfold scaledUnnormalizedMeanAction4DOn scaledMeanAction4DOn
        by_cases hρ : (ρ : ℝ) = 0
        · simp [hρ]
        · rw [ite_eq_right hρ, ite_eq_right hρ]
          have hfun : (fun s : ℕ × (ℕ → Event4) => unnormalizedAction4d (sprinkledFinset4 s)) =
              fun s => Real.sqrt 6 / 4 * sprinkledAction4d s := by
            funext s
            unfold sprinkledAction4d
            rw [hpt]
            have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hs6]
          rw [hfun, integral_const_mul]
          ring
      have hunnorm_tend : Tendsto
          (scaledUnnormalizedMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
          atTop (𝓝 (Real.sqrt 6 / 4 * (bulk + waist))) := by
        have h1 := htend.const_mul (Real.sqrt 6 / 4)
        exact h1.congr fun ρ => (hscale_unnorm ρ).symm
      intro hbad
      have heq := tendsto_nhds_unique hunnorm_tend hbad
      have hbw_pos : 0 < bulk + waist := by linarith
      have hrt : Real.sqrt 6 = 4 := by nlinarith
      have hsq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact ⟨hbulk_pos, hwaist_pos, hlt_bw, hnot_bulk, hnot_waist, hnot_unnorm⟩

end Headlines

assert_no_sorry desitter4d_diamond_mean_action_limit
assert_no_sorry desitter4d_upright_diamond_mean_action_limit
assert_no_sorry desitter4d_diamond_action_witnesses_and_controls

assert_pure_kernel scaledMeanAction4DOn
assert_pure_kernel unnormalizedAction4d
assert_pure_kernel scaledUnnormalizedMeanAction4DOn
assert_pure_kernel deSitter4DiamondInvariant
assert_pure_kernel deSitter4DiamondWaistArea
assert_pure_kernel causalDiamondWaist
assert_pure_kernel deSitter4UprightWaistMetricArea
assert_pure_kernel deSitter4CentralProperDuration
assert_pure_kernel deSitter4UprightPast
assert_pure_kernel deSitter4UprightFuture
assert_pure_kernel deSitter4UprightFuture_neg
assert_pure_kernel deSitter4UprightPast_mem_chronologicalPast
assert_pure_kernel desitter4d_diamond_mean_action_limit
assert_pure_kernel desitter4d_upright_diamond_mean_action_limit
assert_pure_kernel desitter4d_diamond_action_witnesses_and_controls

assert_statement_coupled desitter4d_diamond_mean_action_limit
  [scaledMeanAction4DOn, PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn,
    deSitter4Metric, deSitter4Measure, deSitter4DiamondVolume, deSitter4DiamondWaistArea]
assert_statement_coupled desitter4d_upright_diamond_mean_action_limit
  [deSitter4UprightPast, deSitter4UprightFuture, deSitter4CentralProperDuration,
    causalDiamondWaist, deSitter4DiamondWaistArea, deSitter4UprightWaistMetricArea,
    deSitter4DiamondVolume, scaledMeanAction4DOn, deSitter4Measure]
assert_statement_coupled desitter4d_diamond_action_witnesses_and_controls
  [scaledMeanAction4DOn, scaledMeanAction4D, deSitter4UprightPast, deSitter4UprightFuture,
    PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn, deSitter4Metric,
    deSitter4DiamondWaistArea, diamondJointArea, heightTwoTauDiamond, witnessTiltedPast,
    witnessTip, deSitter4DiamondInvariant, deSitter4Measure, deSitter4DiamondVolume,
    scaledUnnormalizedMeanAction4DOn]

end PhysProof.Pregeometry.DeSitterFourDimDiamondActionLimit
