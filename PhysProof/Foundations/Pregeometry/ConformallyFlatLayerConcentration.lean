import PhysProof.Foundations.Pregeometry.ConformallyFlatLayerKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Util.AssertNoSorry

/-! Concentration of the 2D layer kernel near the light cone: for a positive C¹ density `a`, `ρ ∫∫ F G(ρ V)` tends to `-F(0,0)/(2 a(0,0))`, and the boundary terms of the parts integration vanish. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.Pregeometry.ConformallyFlatLayer

theorem tendsto_concentration {g m γ : ℝ → ℝ} {C : ℝ} (hg : Continuous g)
    (hgb : ∀ ξ, 0 ≤ ξ → |g ξ| ≤ C * Real.exp (-ξ / 2)) (hm : Continuous m) (hγ : Continuous γ)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < γ s) :
    Tendsto (fun ρ : ℝ => ρ * ∫ s in (0 : ℝ)..1, m s * g (ρ * (s * γ s))) atTop
      (𝓝 (m 0 / γ 0 * ∫ ξ in Ioi (0 : ℝ), g ξ)) := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0mem⟩ hγ.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hm.continuousOn (s := Icc 0 1))
  have hc : 0 < γ s₀ := hpos s₀ hs₀
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0mem)
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hgb 0 le_rfl)
    simpa using h
  have hrew : (fun ρ : ℝ => ∫ ξ in Ioi (0 : ℝ),
      (Ioc (0 : ℝ) ρ).indicator (fun ξ => m (ξ / ρ) * g (ξ * γ (ξ / ρ))) ξ) =ᶠ[atTop]
      fun ρ : ℝ => ρ * ∫ s in (0 : ℝ)..1, m s * g (ρ * (s * γ s)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    have h := intervalIntegral.integral_comp_div (a := 0) (b := ρ)
      (fun s => m s * g (ρ * (s * γ s))) hρ.ne'
    rw [zero_div, div_self hρ.ne', smul_eq_mul] at h
    rw [← h, intervalIntegral.integral_of_le hρ.le, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
    have he : ρ * (ξ / ρ * γ (ξ / ρ)) = ξ * γ (ξ / ρ) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hρ.ne']
    simp only [he]
  have hlim : m 0 / γ 0 * ∫ ξ in Ioi (0 : ℝ), g ξ =
      ∫ ξ in Ioi (0 : ℝ), m 0 * g (ξ * γ 0) := by
    rw [integral_const_mul, integral_comp_mul_right_Ioi g 0 (hpos 0 h0mem), zero_mul, smul_eq_mul]
    ring
  rw [hlim]
  refine Tendsto.congr' hrew ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ => M * C * Real.exp (-(γ s₀ / 2) * ξ)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ρ => ?_
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    exact ((hm.comp (continuous_id.div_const ρ)).mul
      (hg.comp (continuous_id.mul (hγ.comp (continuous_id.div_const ρ))))).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ξ hξ => ?_)
    have hξ0 : (0 : ℝ) < ξ := hξ
    by_cases hmem : ξ ∈ Ioc (0 : ℝ) ρ
    · rw [indicator_of_mem hmem, norm_mul, mul_assoc]
      have hq : ξ / ρ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hρ).2 hmem.2⟩
      have hle : γ s₀ ≤ γ (ξ / ρ) := hmin hq
      refine mul_le_mul (hM _ hq) ?_ (norm_nonneg _) hM0
      refine (hgb _ (mul_nonneg hξ0.le (hpos _ hq).le)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
      have := mul_le_mul_of_nonneg_left hle hξ0.le
      linarith
    · rw [indicator_of_notMem hmem, norm_zero]
      positivity
  · exact (exp_neg_integrableOn_Ioi 0 (half_pos hc)).const_mul (M * C)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ξ hξ => ?_)
    have hξ0 : (0 : ℝ) < ξ := hξ
    have hdiv : Tendsto (fun ρ : ℝ => ξ / ρ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hcont : Continuous fun x : ℝ => m x * g (ξ * γ x) :=
      hm.mul (hg.comp (continuous_const.mul hγ))
    have hlim' : Tendsto (fun ρ : ℝ => m (ξ / ρ) * g (ξ * γ (ξ / ρ))) atTop
        (𝓝 (m 0 * g (ξ * γ 0))) := (hcont.tendsto 0).comp hdiv
    refine hlim'.congr' ?_
    filter_upwards [eventually_ge_atTop ξ] with ρ hρ
    rw [indicator_of_mem (show ξ ∈ Ioc (0 : ℝ) ρ from ⟨hξ0, hρ⟩)]

theorem continuous_layerG : Continuous layerG := by
  unfold layerG
  fun_prop

theorem continuous_layerG1 : Continuous layerG1 := by
  unfold layerG1
  fun_prop

private theorem exp_split (ξ : ℝ) : Real.exp (-ξ) = Real.exp (-ξ / 2) * Real.exp (-(ξ / 2)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem poly_bound {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (4 + 4 * (ξ / 2) + 2 * (ξ / 2) ^ 2) * Real.exp (-(ξ / 2)) ≤ 4 := by
  have h := Real.quadratic_le_exp_of_nonneg (div_nonneg hξ zero_le_two)
  have hp := Real.exp_pos (-(ξ / 2))
  have hm : Real.exp (ξ / 2) * Real.exp (-(ξ / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

theorem abs_layerG_le {ξ : ℝ} (hξ : 0 ≤ ξ) : |layerG ξ| ≤ 4 * Real.exp (-ξ / 2) := by
  have h1 : |layerG ξ| ≤ Real.exp (-ξ) * (4 + 4 * (ξ / 2) + 2 * (ξ / 2) ^ 2) := by
    have hp := Real.exp_pos (-ξ)
    rw [layerG, mul_div_assoc, abs_mul, abs_of_pos hp]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hp.le <;> nlinarith [sq_nonneg ξ]
  refine h1.trans ?_
  rw [exp_split ξ]
  nlinarith [poly_bound hξ, Real.exp_pos (-ξ / 2)]

theorem abs_mul_layerG1_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |ξ * layerG1 ξ| ≤ 4 * Real.exp (-ξ / 2) := by
  have h1 : |ξ * layerG1 ξ| ≤ Real.exp (-ξ) * (4 + 4 * (ξ / 2) + 2 * (ξ / 2) ^ 2) := by
    have hp := Real.exp_pos (-ξ)
    rw [layerG1, mul_left_comm, abs_mul, abs_of_pos hp]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hp.le <;> nlinarith [sq_nonneg ξ]
  refine h1.trans ?_
  rw [exp_split ξ]
  nlinarith [poly_bound hξ, Real.exp_pos (-ξ / 2)]

private theorem integrableOn_of_layer_bound {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g)
    (hgb : ∀ ξ, 0 ≤ ξ → |g ξ| ≤ C * Real.exp (-ξ / 2)) : IntegrableOn g (Ioi 0) := by
  have hexp : IntegrableOn (fun ξ : ℝ => C * Real.exp (-(1 / 2) * ξ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine Integrable.mono' hexp hg.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ξ hξ => ?_)
  refine (hgb ξ (le_of_lt hξ)).trans (le_of_eq ?_)
  congr 2
  ring

private theorem tendsto_layerH_atTop : Tendsto layerH atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg.div_const 2
  rw [neg_zero, zero_div] at h
  refine h.congr fun ξ => ?_
  simp only [layerH, pow_one]

theorem integral_layerG : ∫ ξ in Ioi (0 : ℝ), layerG ξ = 0 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun ξ _ => hasDerivAt_layerH ξ)
    (integrableOn_of_layer_bound continuous_layerG fun _ => abs_layerG_le) tendsto_layerH_atTop]
  simp [layerH]

theorem integral_mul_layerG1 : ∫ ξ in Ioi (0 : ℝ), ξ * layerG1 ξ = 0 := by
  have hder : ∀ ξ ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => x * layerG x - layerH x) (ξ * layerG1 ξ) ξ := by
    intro ξ _
    refine (((hasDerivAt_id' ξ).fun_mul (hasDerivAt_layerG ξ)).fun_sub
      (hasDerivAt_layerH ξ)).congr_deriv ?_
    ring
  have hlim : Tendsto (fun x => x * layerG x - layerH x) atTop (𝓝 0) := by
    have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).sub
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).div_const 2).sub tendsto_layerH_atTop
    simp only [sub_zero, zero_div] at h
    refine h.congr fun x => ?_
    simp only [layerG, pow_one]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder
    (integrableOn_of_layer_bound (continuous_id.mul continuous_layerG1)
      fun _ => abs_mul_layerG1_le) hlim]
  simp [layerH]

def slopeMean (b : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ := ∫ σ in (0 : ℝ)..1, b (σ * s, t)

def slopeVol (b : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..t, b (σ * s, τ)

theorem continuous_slopeMean {b : ℝ × ℝ → ℝ} (hb : Continuous b) :
    Continuous fun p : ℝ × ℝ => slopeMean b p.1 p.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (σ : ℝ) => b (σ * p.1, p.2)) ?_ 0 1
  exact hb.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2 * q.1.1, q.1.2))

theorem continuous_slopeVol {b : ℝ × ℝ → ℝ} (hb : Continuous b) :
    Continuous fun p : ℝ × ℝ => slopeVol b p.1 p.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (σ : ℝ) => ∫ τ in (0 : ℝ)..p.2, b (σ * p.1, τ)) ?_ 0 1
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (q : (ℝ × ℝ) × ℝ) (τ : ℝ) => b (q.2 * q.1.1, τ)) (s := fun q => q.1.2) ?_
    (by fun_prop)
  exact hb.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2 * q.1.1.1, q.2))

theorem boxVol_eq_mul_slopeVol (b : ℝ × ℝ → ℝ) (s t : ℝ) :
    boxVol b s t = s * slopeVol b s t := by
  have h := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1) (c := s)
    (f := fun x => ∫ τ in (0 : ℝ)..t, b (x, τ))
  rw [zero_mul, one_mul] at h
  exact h.symm

private theorem swap_interval {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem slopeVol_eq_integral {b : ℝ × ℝ → ℝ} (hb : Continuous b) (s t : ℝ) :
    slopeVol b s t = ∫ τ in (0 : ℝ)..t, slopeMean b s τ :=
  swap_interval (F := fun σ τ => b (σ * s, τ))
    (hb.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 * s, q.2))) 0 1 0 t

theorem boxVol_swap {b : ℝ × ℝ → ℝ} (hb : Continuous b) (s t : ℝ) :
    boxVol b s t = boxVol (fun p => b (p.2, p.1)) t s :=
  swap_interval (F := fun x y => b (x, y)) hb 0 s 0 t

theorem hasDerivAt_slopeVol {b : ℝ × ℝ → ℝ} (hb : Continuous b) (s t : ℝ) :
    HasDerivAt (fun τ => slopeVol b s τ) (slopeMean b s t) t := by
  have hc : Continuous fun τ => slopeMean b s τ :=
    (continuous_slopeMean hb).comp (by fun_prop : Continuous fun τ : ℝ => (s, τ))
  have h := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have heq : (fun τ => slopeVol b s τ) = fun u => ∫ τ in (0 : ℝ)..u, slopeMean b s τ :=
    funext fun τ => slopeVol_eq_integral hb s τ
  rw [heq]
  exact h

private def dt (b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ b p (0, 1)

private theorem continuous_dt {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ 1 b) : Continuous (dt b) :=
  (hb.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem hasDerivAt_dt {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ 1 b) (s t : ℝ) :
    HasDerivAt (fun τ => b (s, τ)) (dt b (s, t)) t :=
  (hb.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

private theorem hasDerivAt_slopeMean {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ 1 b) (s t : ℝ) :
    HasDerivAt (fun τ => slopeMean b s τ) (slopeMean (dt b) s t) t := by
  have hd := continuous_dt hb
  have heq : (fun τ => slopeMean b s τ) = fun τ => slopeMean b s 0 + slopeVol (dt b) s τ := by
    funext τ
    have hinner : ∀ σ : ℝ, ∫ u in (0 : ℝ)..τ, dt b (σ * s, u) = b (σ * s, τ) - b (σ * s, 0) :=
      fun σ => intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hasDerivAt_dt hb (σ * s) u)
        ((hd.comp (by fun_prop : Continuous fun u : ℝ => (σ * s, u))).intervalIntegrable 0 τ)
    have hc : ∀ u : ℝ, IntervalIntegrable (fun σ : ℝ => b (σ * s, u)) volume 0 1 := fun u =>
      (hb.continuous.comp (by fun_prop : Continuous fun σ : ℝ => (σ * s, u))).intervalIntegrable 0 1
    simp only [slopeVol, hinner]
    rw [intervalIntegral.integral_sub (hc τ) (hc 0)]
    simp only [slopeMean]
    ring
  rw [heq]
  exact (hasDerivAt_slopeVol hd s t).const_add _

theorem slopeMean_pos {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p) (s t : ℝ) :
    0 < slopeMean a s t :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((ha.comp (by fun_prop : Continuous fun σ : ℝ => (σ * s, t))).intervalIntegrable 0 1)
    (fun σ => hpos (σ * s, t)) zero_lt_one

theorem slopeVol_pos {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p) (s : ℝ) {t : ℝ}
    (ht : 0 < t) : 0 < slopeVol a s t := by
  rw [slopeVol_eq_integral ha]
  exact intervalIntegral.intervalIntegral_pos_of_pos
    (((continuous_slopeMean ha).comp
      (by fun_prop : Continuous fun τ : ℝ => (s, τ))).intervalIntegrable 0 t)
    (fun τ => slopeMean_pos ha hpos s τ) ht

theorem slopeMean_zero_left (a : ℝ × ℝ → ℝ) (t : ℝ) : slopeMean a 0 t = a (0, t) := by
  simp [slopeMean]

theorem slopeVol_zero_right (a : ℝ × ℝ → ℝ) (s : ℝ) : slopeVol a s 0 = 0 := by
  simp [slopeVol]

private theorem continuous_left {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (t : ℝ) : Continuous fun s : ℝ => f s t :=
  hf.comp (Continuous.prodMk_left t)

private theorem continuous_right {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (s : ℝ) : Continuous fun t : ℝ => f s t :=
  hf.comp (Continuous.prodMk_right s)

attribute [local irreducible] slopeMean slopeVol dt

theorem slopeVol_bounds {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p) :
    ∃ c Γ : ℝ, 0 < c ∧ 0 < Γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      c * t ≤ slopeVol a s t ∧ slopeVol a s t ≤ Γ * t := by
  have hcont := continuous_slopeMean ha
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨p, -, hp⟩ := hK.exists_isMinOn hne hcont.continuousOn
  obtain ⟨q, -, hq⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  refine ⟨slopeMean a p.1 p.2, slopeMean a q.1 q.2, slopeMean_pos ha hpos _ _,
    slopeMean_pos ha hpos _ _, fun s hs t ht => ?_⟩
  have hint : IntervalIntegrable (fun τ => slopeMean a s τ) volume 0 t :=
    (continuous_right (f := slopeMean a) hcont s).intervalIntegrable 0 t
  have hconst : ∀ k : ℝ, ∫ _ in (0 : ℝ)..t, k = k * t := fun k => by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [slopeVol_eq_integral ha]
  constructor
  · rw [← hconst]
    exact intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hint
      fun τ hτ => hp (show (s, τ) ∈ _ from ⟨hs, hτ.1, hτ.2.trans ht.2⟩)
  · rw [← hconst (slopeMean a q.1 q.2)]
    exact intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
      fun τ hτ => hq (show (s, τ) ∈ _ from ⟨hs, hτ.1, hτ.2.trans ht.2⟩)

private theorem abs_exp_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |Real.exp (-ξ)| ≤ 1 * Real.exp (-ξ / 2) := by
  rw [one_mul, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (by linarith)

theorem tendsto_boundary_layerG {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p)
    {m : ℝ → ℝ} (hm : Continuous m) :
    Tendsto (fun ρ : ℝ => ρ * ∫ s in (0 : ℝ)..1, m s * layerG (ρ * boxVol a s 1)) atTop
      (𝓝 0) := by
  have h := tendsto_concentration continuous_layerG (fun _ => abs_layerG_le) hm
    (continuous_left (f := slopeVol a) (continuous_slopeVol ha) 1)
    (fun s _ => slopeVol_pos ha hpos s zero_lt_one)
  rw [integral_layerG, mul_zero] at h
  simp only [boxVol_eq_mul_slopeVol]
  exact h

theorem tendsto_boundary_layerG_swap {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p)
    {m : ℝ → ℝ} (hm : Continuous m) :
    Tendsto (fun ρ : ℝ => ρ * ∫ t in (0 : ℝ)..1, m t * layerG (ρ * boxVol a 1 t)) atTop
      (𝓝 0) := by
  simp only [fun t => boxVol_swap ha 1 t]
  exact tendsto_boundary_layerG (ha.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, p.1)))
    (fun p => hpos _) hm

theorem tendsto_boundary_layerG1 {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p)
    {m : ℝ → ℝ} (hm : Continuous m) :
    Tendsto (fun ρ : ℝ => ρ ^ 2 * ∫ s in (0 : ℝ)..1, s * m s * layerG1 (ρ * boxVol a s 1)) atTop
      (𝓝 0) := by
  have hγ : Continuous fun s : ℝ => slopeVol a s 1 :=
    continuous_left (f := slopeVol a) (continuous_slopeVol ha) 1
  have hγpos : ∀ s : ℝ, 0 < slopeVol a s 1 := fun s => slopeVol_pos ha hpos s zero_lt_one
  have h := tendsto_concentration (g := fun ξ => ξ * layerG1 ξ)
    (continuous_id.mul continuous_layerG1) (fun _ => abs_mul_layerG1_le)
    (hm.div hγ fun s => (hγpos s).ne') hγ (fun s _ => hγpos s)
  rw [integral_mul_layerG1, mul_zero] at h
  refine h.congr fun ρ => ?_
  rw [pow_two, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hne := (hγpos s).ne'
  simp only [boxVol_eq_mul_slopeVol]
  field_simp

theorem tendsto_corner_layerG {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p) :
    Tendsto (fun ρ : ℝ => ρ * layerG (ρ * boxVol a 1 1)) atTop (𝓝 0) := by
  have hA : 0 < boxVol a 1 1 := by
    rw [boxVol_eq_mul_slopeVol, one_mul]
    exact slopeVol_pos ha hpos 1 zero_lt_one
  have hlin : Tendsto (fun ρ : ℝ => ρ * boxVol a 1 1) atTop atTop :=
    tendsto_id.atTop_mul_const hA
  have h := ((((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).sub
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).comp hlin).div_const (2 * boxVol a 1 1))
  rw [sub_zero, zero_div] at h
  refine h.congr fun ρ => ?_
  simp only [Function.comp_apply, layerG, pow_one]
  field_simp

private theorem layer_ibp_inner {a F : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hpos : ∀ p, 0 < a p)
    (hF : ContDiff ℝ 1 F) (ρ s : ℝ) :
    ρ * ∫ t in (0 : ℝ)..1, F (s, t) * layerG (ρ * boxVol a s t) =
      -(1 / 2) * (F (s, 1) / slopeMean a s 1 *
          (ρ * slopeVol a s 1 * Real.exp (-(ρ * (s * slopeVol a s 1))))) +
        1 / 2 * ∫ t in (0 : ℝ)..1,
          (dt F (s, t) * slopeMean a s t - F (s, t) * slopeMean (dt a) s t) /
              slopeMean a s t ^ 2 *
            (ρ * slopeVol a s t * Real.exp (-(ρ * (s * slopeVol a s t)))) := by
  have hα : Continuous fun t => slopeMean a s t :=
    continuous_right (f := slopeMean a) (continuous_slopeMean ha.continuous) s
  have hα' : Continuous fun t => slopeMean (dt a) s t :=
    continuous_right (f := slopeMean (dt a)) (continuous_slopeMean (continuous_dt ha)) s
  have hγ : Continuous fun t => slopeVol a s t :=
    continuous_right (f := slopeVol a) (continuous_slopeVol ha.continuous) s
  have hFc : Continuous fun t => F (s, t) :=
    continuous_right (f := fun x y => F (x, y)) hF.continuous s
  have hFt : Continuous fun t => dt F (s, t) :=
    continuous_right (f := fun x y => dt F (x, y)) (continuous_dt hF) s
  have hne : ∀ t, slopeMean a s t ≠ 0 := fun t => (slopeMean_pos ha.continuous hpos s t).ne'
  have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ => F (s, τ) / slopeMean a s τ)
      ((dt F (s, t) * slopeMean a s t - F (s, t) * slopeMean (dt a) s t) /
        slopeMean a s t ^ 2) t := fun t _ =>
    (hasDerivAt_dt hF s t).fun_div (hasDerivAt_slopeMean ha s t) (hne t)
  have hv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun τ => ρ * slopeVol a s τ * Real.exp (-(ρ * (s * slopeVol a s τ))))
      (-2 * (ρ * (slopeMean a s t * layerG (ρ * (s * slopeVol a s t))))) t := by
    intro t _
    have h1 := hasDerivAt_slopeVol ha.continuous s t
    refine ((h1.const_mul ρ).fun_mul (((h1.const_mul s).const_mul ρ).fun_neg.exp)).congr_deriv ?_
    simp only [layerG]
    ring
  have hu'c : Continuous fun t => (dt F (s, t) * slopeMean a s t -
      F (s, t) * slopeMean (dt a) s t) / slopeMean a s t ^ 2 :=
    ((hFt.mul hα).sub (hFc.mul hα')).div (hα.pow 2) fun t => pow_ne_zero 2 (hne t)
  have hGc : Continuous fun t => layerG (ρ * (s * slopeVol a s t)) :=
    continuous_layerG.comp (continuous_const.mul (continuous_const.mul hγ))
  have hv'c : Continuous fun t =>
      -2 * (ρ * (slopeMean a s t * layerG (ρ * (s * slopeVol a s t)))) :=
    continuous_const.mul (continuous_const.mul (hα.mul hGc))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'c.intervalIntegrable 0 1) (hv'c.intervalIntegrable 0 1)
  rw [slopeVol_zero_right] at hibp
  simp only [mul_zero, zero_mul, sub_zero] at hibp
  have hL : ρ * ∫ t in (0 : ℝ)..1, F (s, t) * layerG (ρ * boxVol a s t) =
      -(1 / 2) * ∫ t in (0 : ℝ)..1, F (s, t) / slopeMean a s t *
        (-2 * (ρ * (slopeMean a s t * layerG (ρ * (s * slopeVol a s t))))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := hne t
    simp only [boxVol_eq_mul_slopeVol]
    field_simp
  rw [hL, hibp]
  ring

theorem tendsto_layerG_double {a F : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hpos : ∀ p, 0 < a p)
    (hF : ContDiff ℝ 1 F) :
    Tendsto (fun ρ : ℝ => ρ * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        F (s, t) * layerG (ρ * boxVol a s t)) atTop
      (𝓝 (-(1 / 2) * F (0, 0) / a (0, 0))) := by
  have hα := continuous_slopeMean ha.continuous
  have hα' := continuous_slopeMean (continuous_dt ha)
  have hγ := continuous_slopeVol ha.continuous
  have hne : ∀ p : ℝ × ℝ, slopeMean a p.1 p.2 ≠ 0 := fun p =>
    (slopeMean_pos ha.continuous hpos p.1 p.2).ne'
  let B : ℝ × ℝ → ℝ := fun p => (dt F p * slopeMean a p.1 p.2 -
    F p * slopeMean (dt a) p.1 p.2) / slopeMean a p.1 p.2 ^ 2
  let e : ℝ → ℝ × ℝ → ℝ := fun ρ p =>
    ρ * slopeVol a p.1 p.2 * Real.exp (-(ρ * (p.1 * slopeVol a p.1 p.2)))
  have hB : Continuous B :=
    (((continuous_dt hF).mul hα).sub (hF.continuous.mul hα')).div (hα.pow 2)
      fun p => pow_ne_zero 2 (hne p)
  have he : ∀ ρ, Continuous (e ρ) := fun ρ =>
    (continuous_const.mul hγ).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.mul hγ)).neg)
  have hsplit : ∀ ρ : ℝ, ρ * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      F (s, t) * layerG (ρ * boxVol a s t) =
      -(1 / 2) * (ρ * ∫ s in (0 : ℝ)..1, F (s, 1) / slopeMean a s 1 * slopeVol a s 1 *
        Real.exp (-(ρ * (s * slopeVol a s 1)))) +
      1 / 2 * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, B (s, t) * e ρ (s, t) := by
    intro ρ
    have hBe : Continuous (Function.uncurry fun s t => B (s, t) * e ρ (s, t)) :=
      hB.mul (he ρ)
    have hc1 : Continuous fun s : ℝ => ∫ t in (0 : ℝ)..1, B (s, t) * e ρ (s, t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hBe 0 1
    have hc2 : Continuous fun s : ℝ => F (s, 1) / slopeMean a s 1 * e ρ (s, 1) :=
      continuous_left (f := fun x y => F (x, y) / slopeMean a x y * e ρ (x, y))
        ((hF.continuous.div hα hne).mul (he ρ)) 1
    have hi1 : IntervalIntegrable
        (fun s : ℝ => -(1 / 2) * (F (s, 1) / slopeMean a s 1 * e ρ (s, 1))) volume 0 1 :=
      (continuous_const.mul hc2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun s : ℝ => 1 / 2 * ∫ t in (0 : ℝ)..1, B (s, t) * e ρ (s, t)) volume 0 1 :=
      (continuous_const.mul hc1).intervalIntegrable 0 1
    have hadd := intervalIntegral.integral_add hi1 hi2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hadd
    have hpt : ρ * ∫ s in (0 : ℝ)..1, F (s, 1) / slopeMean a s 1 * slopeVol a s 1 *
        Real.exp (-(ρ * (s * slopeVol a s 1))) =
        ∫ s in (0 : ℝ)..1, F (s, 1) / slopeMean a s 1 * e ρ (s, 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [e]
      ring
    rw [hpt, ← swap_interval hBe 0 1 0 1, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_congr
      fun s _ => layer_ibp_inner ha hpos hF ρ s).trans hadd
  have hfirst : Tendsto (fun ρ : ℝ => ρ * ∫ s in (0 : ℝ)..1,
      F (s, 1) / slopeMean a s 1 * slopeVol a s 1 * Real.exp (-(ρ * (s * slopeVol a s 1)))) atTop
      (𝓝 (F (0, 1) / a (0, 1))) := by
    have hγ1 : Continuous fun s : ℝ => slopeVol a s 1 :=
      continuous_left (f := slopeVol a) hγ 1
    have hm1 : Continuous fun s : ℝ => F (s, 1) / slopeMean a s 1 * slopeVol a s 1 :=
      continuous_left (f := fun x y => F (x, y) / slopeMean a x y * slopeVol a x y)
        ((hF.continuous.div hα hne).mul hγ) 1
    have h := tendsto_concentration (g := fun ξ => Real.exp (-ξ))
      (m := fun s => F (s, 1) / slopeMean a s 1 * slopeVol a s 1)
      (γ := fun s => slopeVol a s 1)
      (Real.continuous_exp.comp continuous_neg) (fun _ => abs_exp_le)
      hm1 hγ1
      (fun s _ => slopeVol_pos ha.continuous hpos s zero_lt_one)
    rw [integral_exp_neg_Ioi_zero, mul_one,
      mul_div_cancel_right₀ _ (slopeVol_pos ha.continuous hpos 0 zero_lt_one).ne',
      slopeMean_zero_left] at h
    exact h
  obtain ⟨c, Γ, hc, hΓ, hbd⟩ := slopeVol_bounds ha.continuous hpos
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hB.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
  have hsecond : Tendsto (fun ρ : ℝ => ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      B (s, t) * e ρ (s, t)) atTop (𝓝 (∫ t in (0 : ℝ)..1, B (0, t))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => M * Γ / c) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun ρ => Continuous.aestronglyMeasurable ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t s => B (s, t) * e ρ (s, t)) ?_ 0 1
      exact (hB.mul (he ρ)).comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, q.1))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hκ : 0 < ρ * c * t := mul_pos (mul_pos hρ hc) ht.1
      have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => -(M * Γ / c) *
          Real.exp (-(ρ * c * t * x)))
          (M * (ρ * (Γ * t) * Real.exp (-(ρ * c * t * s)))) s := by
        intro s _
        refine ((((hasDerivAt_id' s).const_mul (ρ * c * t)).fun_neg.exp).const_mul
          (-(M * Γ / c))).congr_deriv ?_
        field_simp
      have hbc : Continuous fun s : ℝ => M * (ρ * (Γ * t) * Real.exp (-(ρ * c * t * s))) := by
        fun_prop
      have hle : ‖∫ s in (0 : ℝ)..1, B (s, t) * e ρ (s, t)‖ ≤
          ∫ s in (0 : ℝ)..1, M * (ρ * (Γ * t) * Real.exp (-(ρ * c * t * s))) := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun s hs => ?_) (hbc.intervalIntegrable 0 1)
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        obtain ⟨hlow, hup⟩ := hbd s hsI t htI
        have hγ0 : 0 ≤ slopeVol a s t := (mul_nonneg hc.le htI.1).trans hlow
        rw [norm_mul]
        refine mul_le_mul (hM (s, t) ⟨hsI, htI⟩) ?_ (norm_nonneg _) hM0
        have henn : 0 ≤ e ρ (s, t) :=
          mul_nonneg (mul_nonneg hρ.le hγ0) (Real.exp_pos _).le
        rw [Real.norm_of_nonneg henn]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hup hρ.le) (Real.exp_le_exp.2 ?_)
          (Real.exp_pos _).le (mul_nonneg hρ.le (mul_nonneg hΓ.le htI.1))
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hsI.1) hρ.le
        have h2 : ρ * (s * (c * t)) = ρ * c * t * s := by ring
        rw [h2] at h1
        exact neg_le_neg h1
      refine hle.trans ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hbc.intervalIntegrable 0 1),
        mul_zero, neg_zero, Real.exp_zero]
      have hq : 0 ≤ M * Γ / c := by positivity
      nlinarith [mul_nonneg hq (Real.exp_pos (-(ρ * c * t * 1))).le]
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have hγt : Continuous fun s : ℝ => slopeVol a s t :=
        continuous_left (f := slopeVol a) hγ t
      have hmt : Continuous fun s : ℝ => B (s, t) * slopeVol a s t :=
        continuous_left (f := fun x y => B (x, y) * slopeVol a x y) (hB.mul hγ) t
      have h := tendsto_concentration (g := fun ξ => Real.exp (-ξ))
        (m := fun s => B (s, t) * slopeVol a s t) (γ := fun s => slopeVol a s t)
        (Real.continuous_exp.comp continuous_neg) (fun _ => abs_exp_le)
        hmt hγt
        (fun s _ => slopeVol_pos ha.continuous hpos s ht.1)
      rw [integral_exp_neg_Ioi_zero, mul_one,
        mul_div_cancel_right₀ _ (slopeVol_pos ha.continuous hpos 0 ht.1).ne'] at h
      refine h.congr fun ρ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [e]
      ring
  have hB0 : Continuous fun t : ℝ => B (0, t) :=
    continuous_right (f := fun x y => B (x, y)) hB 0
  have hftc : ∫ t in (0 : ℝ)..1, B (0, t) = F (0, 1) / a (0, 1) - F (0, 0) / a (0, 0) := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ => F (0, τ) / slopeMean a 0 τ) (B (0, t)) t := fun t _ =>
      (hasDerivAt_dt hF 0 t).fun_div (hasDerivAt_slopeMean ha 0 t) (hne (0, t))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hB0.intervalIntegrable 0 1), slopeMean_zero_left, slopeMean_zero_left]
  rw [hftc] at hsecond
  have hall := (hfirst.const_mul (-(1 / 2))).add (hsecond.const_mul (1 / 2))
  have hval : -(1 / 2) * (F (0, 1) / a (0, 1)) +
      1 / 2 * (F (0, 1) / a (0, 1) - F (0, 0) / a (0, 0)) =
      -(1 / 2) * F (0, 0) / a (0, 0) := by ring
  rw [hval] at hall
  exact hall.congr fun ρ => (hsplit ρ).symm

end PhysProof.Pregeometry.ConformallyFlatLayer

assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.tendsto_concentration
assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.tendsto_layerG_double
assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.tendsto_boundary_layerG
assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.tendsto_boundary_layerG_swap
assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.tendsto_boundary_layerG1
assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.tendsto_corner_layerG
