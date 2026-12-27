import PhysProof.Foundations.Pregeometry.ConformallyFlatLayerKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Util.AssertNoSorry

/-! Finite-density identity for the 2D layer mean — Exact integration by parts for a smooth positive volume density on the plane. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace PhysProof.Pregeometry.ConformallyFlatLayer

def dS (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

def dT (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

theorem contDiff_dS {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dS f) :=
  (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp (hf.fderiv_right (by simp))

theorem contDiff_dT {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dT f) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp (hf.fderiv_right (by simp))

theorem hasDerivAt_dS {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun x => f (x, t)) (dS f (s, t)) s :=
  ((hf.differentiable (by simp)) (s, t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

theorem hasDerivAt_dT {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun y => f (s, y)) (dT f (s, t)) t :=
  ((hf.differentiable (by simp)) (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

def avgS (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ σ in (0 : ℝ)..1, f (σ * p.1, p.2)

def avgT (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ τ in (0 : ℝ)..1, f (p.1, τ * p.2)

theorem contDiff_avgS {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (avgS f) := by
  have hg : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ) (σ : ℝ) => f (σ * p.1, p.2)) :=
    hf.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst))
  have h := ContDiff.parametric_integral (μ := volume) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)) measure_Ioc_lt_top.ne hg
  have hfun : avgS f = fun p => ∫ σ in Ioc (0 : ℝ) 1, f (σ * p.1, p.2) := by
    funext p
    exact intervalIntegral.integral_of_le zero_le_one
  rw [hfun]
  exact h

theorem contDiff_avgT {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (avgT f) := by
  have hg : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ) (σ : ℝ) => f (p.1, σ * p.2)) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  have h := ContDiff.parametric_integral (μ := volume) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)) measure_Ioc_lt_top.ne hg
  have hfun : avgT f = fun p => ∫ σ in Ioc (0 : ℝ) 1, f (p.1, σ * p.2) := by
    funext p
    exact intervalIntegral.integral_of_le zero_le_one
  rw [hfun]
  exact h

theorem hasDerivAt_avgS_line {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (avgS f) (s, t) v =
      ∫ σ in (0 : ℝ)..1, fderiv ℝ f (σ * s, t) (σ * v.1, v.2) := by
  have hg : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ) (σ : ℝ) => f (σ * p.1, p.2)) :=
    hf.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst))
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := (volume : Measure ℝ))
    (x₀ := (s, t)) (u := univ) univ_mem (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 1)).ne Ioc_subset_Icc_self
    (hg.of_le (mod_cast le_top)).contDiffOn
  have hfun : avgS f = fun p => ∫ σ in Ioc (0 : ℝ) 1, f (σ * p.1, p.2) := by
    funext p
    exact intervalIntegral.integral_of_le zero_le_one
  have hin : ∀ σ : ℝ, HasFDerivAt (fun p : ℝ × ℝ => f (σ * p.1, p.2))
      ((fderiv ℝ f (σ * s, t)).comp
        (σ • (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ) +
          (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, t) := by
    intro σ
    have hlin : HasFDerivAt (fun p : ℝ × ℝ => (σ * p.1, p.2))
        (σ • (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ) +
          (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      ((hasFDerivAt_fst.const_mul σ).prodMk hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
    exact HasFDerivAt.comp (s, t) (f := fun p : ℝ × ℝ => (σ * p.1, p.2))
      ((hf.differentiable (by simp)) (σ * s, t)).hasFDerivAt hlin
  have hcont : Continuous fun σ : ℝ => fderiv ℝ (fun p : ℝ × ℝ => f (σ * p.1, p.2)) (s, t) := by
    have he : (fun σ : ℝ => fderiv ℝ (fun p : ℝ × ℝ => f (σ * p.1, p.2)) (s, t)) =
        fun σ => (fderiv ℝ f (σ * s, t)).comp
          (σ • (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ) +
            (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      funext σ
      exact (hin σ).fderiv
    rw [he]
    have hc1 : Continuous fun σ : ℝ => fderiv ℝ f (σ * s, t) :=
      (hf.continuous_fderiv (by simp)).comp (by fun_prop)
    exact hc1.clm_comp ((continuous_id.smul continuous_const).add continuous_const)
  have hd' : HasFDerivAt (avgS f)
      (∫ σ in Ioc (0 : ℝ) 1, fderiv ℝ (fun p : ℝ × ℝ => f (σ * p.1, p.2)) (s, t)) (s, t) := by
    rw [hfun]
    exact hd
  rw [hd'.fderiv, ContinuousLinearMap.integral_apply
    ((hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self),
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change fderiv ℝ (fun p : ℝ × ℝ => f (σ * p.1, p.2)) (s, t) v = _
  have hv : ((σ * v.1, v.2) : ℝ × ℝ) = σ • (v.1, 0) + (0, v.2) := by
    ext <;> simp
  change _ = fderiv ℝ f (σ * s, t) (σ * v.1, v.2)
  rw [(hin σ).fderiv, hv, map_add, map_smul]
  simp

theorem dT_avgS {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    dT (avgS f) (s, t) = avgS (dT f) (s, t) := by
  rw [dT, hasDerivAt_avgS_line hf]
  simp [avgS, dT]

theorem dS_avgS_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    dS (avgS f) (0, t) = dS f (0, t) / 2 := by
  rw [dS, hasDerivAt_avgS_line hf]
  have h : ∀ σ : ℝ, fderiv ℝ f (σ * 0, t) (σ * (1 : ℝ), (0 : ℝ)) = σ * dS f (0, t) := by
    intro σ
    have hv : ((σ * (1 : ℝ), (0 : ℝ)) : ℝ × ℝ) = σ • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [hv, map_smul, mul_zero, smul_eq_mul]
    rfl
  refine (intervalIntegral.integral_congr (g := fun σ => σ * dS f (0, t))
    fun σ _ => h σ).trans ?_
  have hid : ∫ σ in (0 : ℝ)..1, σ = 1 / 2 := by
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun σ : ℝ => σ ^ 2 / 2) (f' := fun σ : ℝ => σ)
      (fun σ _ => ((hasDerivAt_pow 2 σ).div_const 2).congr_deriv (by simp))
      (continuous_id.intervalIntegrable 0 1)
    rw [h2]
    norm_num
  rw [intervalIntegral.integral_mul_const, hid]
  ring

theorem avgS_zero (f : ℝ × ℝ → ℝ) (t : ℝ) : avgS f (0, t) = f (0, t) := by
  simp [avgS]

theorem avgT_zero (f : ℝ × ℝ → ℝ) (s : ℝ) : avgT f (s, 0) = f (s, 0) := by
  simp [avgT]

theorem avgS_pos {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hpos : ∀ p, 0 < f p) (p : ℝ × ℝ) :
    0 < avgS f p :=
  intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) 0 1) (fun _ => hpos _) zero_lt_one

theorem avgT_pos {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hpos : ∀ p, 0 < f p) (p : ℝ × ℝ) :
    0 < avgT f p :=
  intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) 0 1) (fun _ => hpos _) zero_lt_one

theorem mul_avgT (f : ℝ × ℝ → ℝ) (s t : ℝ) :
    t * avgT f (s, t) = ∫ y in (0 : ℝ)..t, f (s, y) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (fun y => f (s, y)) t
  simpa [avgT] using h

theorem mul_avgS (f : ℝ × ℝ → ℝ) (s t : ℝ) :
    s * avgS f (s, t) = ∫ x in (0 : ℝ)..s, f (x, t) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (fun x => f (x, t)) s
  simpa [avgS] using h

theorem hasDerivAt_primitive {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u => ∫ y in (0 : ℝ)..u, g y) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

theorem interval_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F (x, y) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  refine intervalIntegral_intervalIntegral_swap (F := fun x y => F (x, y)) ?_
  have hsub : (Ι a b ×ˢ Ι c d : Set (ℝ × ℝ)) ⊆ [[a, b]] ×ˢ [[c, d]] :=
    prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set hsub

section Density

variable {a : ℝ × ℝ → ℝ}

def volAvg (a : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := avgT (avgS a)

theorem boxVol_eq_right (ha : Continuous a) (s t : ℝ) :
    boxVol a s t = ∫ y in (0 : ℝ)..t, s * avgS a (s, y) := by
  rw [boxVol, interval_swap ha]
  exact intervalIntegral.integral_congr fun y _ => (mul_avgS a s y).symm

theorem boxVol_eq_left (s t : ℝ) :
    boxVol a s t = ∫ x in (0 : ℝ)..s, t * avgT a (x, t) :=
  intervalIntegral.integral_congr fun x _ => (mul_avgT a x t).symm

theorem boxVol_eq_mul (ha : Continuous a) (s t : ℝ) :
    boxVol a s t = s * (t * volAvg a (s, t)) := by
  rw [boxVol_eq_right ha, intervalIntegral.integral_const_mul, volAvg, mul_avgT]

theorem hasDerivAt_boxVol_t (ha : ContDiff ℝ ∞ a) (s t : ℝ) :
    HasDerivAt (fun y => boxVol a s y) (s * avgS a (s, t)) t := by
  have hc := (contDiff_avgS ha).continuous
  have h := hasDerivAt_primitive (g := fun y => s * avgS a (s, y)) (by fun_prop) t
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact boxVol_eq_right ha.continuous s y

theorem hasDerivAt_boxVol_s (ha : ContDiff ℝ ∞ a) (s t : ℝ) :
    HasDerivAt (fun x => boxVol a x t) (t * avgT a (s, t)) s := by
  have hc := (contDiff_avgT ha).continuous
  have h := hasDerivAt_primitive (g := fun x => t * avgT a (x, t)) (by fun_prop) s
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact boxVol_eq_left x t

theorem continuous_boxVol (ha : ContDiff ℝ ∞ a) :
    Continuous fun p : ℝ × ℝ => boxVol a p.1 p.2 := by
  have hc : Continuous (volAvg a) := (contDiff_avgT (contDiff_avgS ha)).continuous
  have he : (fun p : ℝ × ℝ => boxVol a p.1 p.2) = fun p => p.1 * (p.2 * volAvg a p) := by
    funext p
    exact boxVol_eq_mul ha.continuous p.1 p.2
  rw [he]
  fun_prop

theorem boxVol_zero_left (t : ℝ) : boxVol a 0 t = 0 := by
  simp [boxVol]

theorem hasDerivAt_mul_volAvg (ha : ContDiff ℝ ∞ a) (s t : ℝ) :
    HasDerivAt (fun y => y * volAvg a (s, y)) (avgS a (s, t)) t := by
  have hc := (contDiff_avgS ha).continuous
  have h := hasDerivAt_primitive (g := fun y => avgS a (s, y)) (by fun_prop) t
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact mul_avgT (avgS a) s y

def firstPrimitive (a : ℝ × ℝ → ℝ) (ρ s t : ℝ) : ℝ :=
  ρ * (t * volAvg a (s, t)) * layerG1 (ρ * boxVol a s t)

theorem hasDerivAt_firstPrimitive (ha : ContDiff ℝ ∞ a) (ρ s t : ℝ) :
    HasDerivAt (fun y => firstPrimitive a ρ s y)
      (ρ * avgS a (s, t) * layerK (ρ * boxVol a s t)) t := by
  have h1 := (hasDerivAt_mul_volAvg ha s t).const_mul ρ
  have h2 := (hasDerivAt_layerG1 (ρ * boxVol a s t)).comp t
    ((hasDerivAt_boxVol_t ha s t).const_mul ρ)
  refine (h1.mul h2).congr_deriv ?_
  rw [layerK_eq]
  simp only [Function.comp_apply]
  rw [boxVol_eq_mul ha.continuous s t]
  ring

theorem hasDerivAt_layerG_boxVol_s (ha : ContDiff ℝ ∞ a) (ρ s t : ℝ) :
    HasDerivAt (fun x => layerG (ρ * boxVol a x t))
      (ρ * (t * avgT a (s, t)) * layerG1 (ρ * boxVol a s t)) s := by
  have h := (hasDerivAt_layerG (ρ * boxVol a s t)).comp s
    ((hasDerivAt_boxVol_s ha s t).const_mul ρ)
  refine h.congr_deriv ?_
  ring

@[fun_prop]
private theorem continuous_layerG_aux : Continuous layerG := by
  unfold layerG
  fun_prop

@[fun_prop]
private theorem continuous_layerG1_aux : Continuous layerG1 := by
  unfold layerG1
  fun_prop

@[fun_prop]
private theorem continuous_layerK_aux : Continuous layerK := by
  unfold layerK
  fun_prop

theorem ibp_s (ha : ContDiff ℝ ∞ a) {W : ℝ × ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (ρ t : ℝ) :
    ∫ s in (0 : ℝ)..1, W (s, t) *
        (ρ * (t * avgT a (s, t)) * layerG1 (ρ * boxVol a s t)) =
      W (1, t) * layerG (ρ * boxVol a 1 t) + W (0, t) / 2 -
        ∫ s in (0 : ℝ)..1, dS W (s, t) * layerG (ρ * boxVol a s t) := by
  have hWc := hW.continuous
  have hdc := (contDiff_dS hW).continuous
  have hac := (contDiff_avgT ha).continuous
  have hbc : Continuous fun s => boxVol a s t := by
    have hc := (continuous_boxVol ha).comp (by fun_prop : Continuous fun s : ℝ => (s, t))
    exact hc
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun s => W (s, t)) (v := fun s => layerG (ρ * boxVol a s t))
    (u' := fun s => dS W (s, t))
    (v' := fun s => ρ * (t * avgT a (s, t)) * layerG1 (ρ * boxVol a s t))
    (fun s _ => hasDerivAt_dS hW s t) (fun s _ => hasDerivAt_layerG_boxVol_s ha ρ s t)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [h, boxVol_zero_left]
  have h0 : layerG (ρ * 0) = -(1 / 2) := by
    norm_num [layerG]
  rw [h0]
  ring

theorem ibp_t (ha : ContDiff ℝ ∞ a) {W : ℝ × ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (ρ s : ℝ) :
    ∫ t in (0 : ℝ)..1, W (s, t) * (ρ * avgS a (s, t) * layerK (ρ * boxVol a s t)) =
      W (s, 1) * firstPrimitive a ρ s 1 -
        ∫ t in (0 : ℝ)..1, dT W (s, t) * firstPrimitive a ρ s t := by
  have hWc := hW.continuous
  have hdc := (contDiff_dT hW).continuous
  have hac := (contDiff_avgS ha).continuous
  have hbc : Continuous fun t => boxVol a s t := by
    have hc := (continuous_boxVol ha).comp (by fun_prop : Continuous fun t : ℝ => (s, t))
    exact hc
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun t => W (s, t)) (v := fun t => firstPrimitive a ρ s t)
    (u' := fun t => dT W (s, t))
    (v' := fun t => ρ * avgS a (s, t) * layerK (ρ * boxVol a s t))
    (fun t _ => hasDerivAt_dT hW s t) (fun t _ => hasDerivAt_firstPrimitive ha ρ s t)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [h]
  have h0 : firstPrimitive a ρ s 0 = 0 := by
    simp [firstPrimitive]
  rw [h0, mul_zero, sub_zero]

def ratioS (a φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := φ p * a p / avgS a p

def ratioT (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := volAvg a p / avgT a p

def edgeS (a φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ratioS a φ p * ratioT a p

def edgeT (a φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dT (ratioS a φ) p * ratioT a p

variable {φ : ℝ × ℝ → ℝ}

theorem contDiff_ratioS (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (ratioS a φ) :=
  (hφ.mul ha).div (contDiff_avgS ha) fun p => (avgS_pos ha.continuous hpos p).ne'

theorem contDiff_ratioT (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ContDiff ℝ ∞ (ratioT a) :=
  (contDiff_avgT (contDiff_avgS ha)).div (contDiff_avgT ha)
    fun p => (avgT_pos ha.continuous hpos p).ne'

theorem contDiff_edgeS (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (edgeS a φ) :=
  (contDiff_ratioS ha hpos hφ).mul (contDiff_ratioT ha hpos)

theorem contDiff_edgeT (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (edgeT a φ) :=
  (contDiff_dT (contDiff_ratioS ha hpos hφ)).mul (contDiff_ratioT ha hpos)

theorem ratioS_zero (hpos : ∀ p, 0 < a p) (t : ℝ) : ratioS a φ (0, t) = φ (0, t) := by
  rw [ratioS, avgS_zero, mul_div_assoc, div_self (hpos _).ne', mul_one]

theorem ratioT_zero (ha : Continuous a) (hpos : ∀ p, 0 < a p) (t : ℝ) :
    ratioT a (0, t) = 1 := by
  have h : volAvg a (0, t) = avgT a (0, t) := by
    simp only [volAvg, avgT, avgS_zero]
  rw [ratioT, h, div_self (avgT_pos ha hpos _).ne']

theorem firstPrimitive_eq (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) (ρ s t : ℝ) :
    firstPrimitive a ρ s t =
      ratioT a (s, t) * (ρ * (t * avgT a (s, t)) * layerG1 (ρ * boxVol a s t)) := by
  have h := (avgT_pos ha.continuous hpos (s, t)).ne'
  have h' : volAvg a (s, t) = volAvg a (s, t) / avgT a (s, t) * avgT a (s, t) :=
    (div_mul_cancel₀ _ h).symm
  rw [firstPrimitive, ratioT]
  conv_lhs => rw [h']
  ring

theorem dT_ratioS_zero (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) (hφ : ContDiff ℝ ∞ φ)
    (t : ℝ) : dT (ratioS a φ) (0, t) = dT φ (0, t) := by
  have h1 := hasDerivAt_dT (contDiff_ratioS ha hpos hφ) 0 t
  have h2 := hasDerivAt_dT hφ 0 t
  have he : (fun y => ratioS a φ (0, y)) = fun y => φ (0, y) := by
    funext y
    exact ratioS_zero hpos y
  rw [he] at h1
  exact h1.unique h2

theorem integral_dT (hφ : ContDiff ℝ ∞ φ) :
    ∫ t in (0 : ℝ)..1, dT φ (0, t) = φ (0, 1) - φ (0, 0) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => φ (0, t))
    (fun t _ => hasDerivAt_dT hφ 0 t)
    (Continuous.intervalIntegrable
      ((contDiff_dT hφ).continuous.comp
        (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))) 0 1)

theorem layerMean_identity (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) (hφ : ContDiff ℝ ∞ φ)
    (ρ : ℝ) :
    layerMean a φ ρ = 4 * (ρ * (edgeS a φ (1, 1) * layerG (ρ * boxVol a 1 1)) -
      ρ * (∫ s in (0 : ℝ)..1, dS (edgeS a φ) (s, 1) * layerG (ρ * boxVol a s 1)) -
      ρ * (∫ t in (0 : ℝ)..1, edgeT a φ (1, t) * layerG (ρ * boxVol a 1 t)) +
      ρ * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        dS (edgeT a φ) (s, t) * layerG (ρ * boxVol a s t)) := by
  have hrS := contDiff_ratioS ha hpos hφ
  have hrT := contDiff_ratioT ha hpos
  have heS := contDiff_edgeS ha hpos hφ
  have heT := contDiff_edgeT ha hpos hφ
  have hbc := continuous_boxVol ha
  have hacT := (contDiff_avgT ha).continuous
  have hrTc := hrT.continuous
  have hdrc := (contDiff_dT hrS).continuous
  have hrSc := hrS.continuous
  have hvc : Continuous (volAvg a) := (contDiff_avgT (contDiff_avgS ha)).continuous
  have hfp : Continuous fun p : ℝ × ℝ => firstPrimitive a ρ p.1 p.2 := by
    unfold firstPrimitive
    fun_prop
  have hinner : ∀ s : ℝ, ρ * (∫ t in (0 : ℝ)..1, φ (s, t) * a (s, t) *
      layerK (ρ * boxVol a s t)) = ratioS a φ (s, 1) * firstPrimitive a ρ s 1 -
        ∫ t in (0 : ℝ)..1, dT (ratioS a φ) (s, t) * firstPrimitive a ρ s t := by
    intro s
    rw [← ibp_t ha hrS ρ s, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h : ratioS a φ (s, t) * avgS a (s, t) = φ (s, t) * a (s, t) :=
      div_mul_cancel₀ _ (avgS_pos ha.continuous hpos (s, t)).ne'
    change ρ * (φ (s, t) * a (s, t) * layerK (ρ * boxVol a s t)) =
      ratioS a φ (s, t) * (ρ * avgS a (s, t) * layerK (ρ * boxVol a s t))
    linear_combination (-(ρ * layerK (ρ * boxVol a s t))) * h
  have hsum : ρ * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, φ (s, t) * a (s, t) *
      layerK (ρ * boxVol a s t)) =
      (∫ s in (0 : ℝ)..1, ratioS a φ (s, 1) * firstPrimitive a ρ s 1) -
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          dT (ratioS a φ) (s, t) * firstPrimitive a ρ s t := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [hinner]
    refine intervalIntegral.integral_sub ?_ ?_
    · refine Continuous.intervalIntegrable ?_ 0 1
      have hl : Continuous fun s : ℝ => (s, (1 : ℝ)) := by fun_prop
      have hc1 := hrSc.comp hl
      have hc2 := hfp.comp hl
      exact hc1.mul hc2
    · refine Continuous.intervalIntegrable ?_ 0 1
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      exact hdrc.mul hfp
  have hfirst : (∫ s in (0 : ℝ)..1, ratioS a φ (s, 1) * firstPrimitive a ρ s 1) =
      edgeS a φ (1, 1) * layerG (ρ * boxVol a 1 1) + φ (0, 1) / 2 -
        ∫ s in (0 : ℝ)..1, dS (edgeS a φ) (s, 1) * layerG (ρ * boxVol a s 1) := by
    have h0 : edgeS a φ (0, 1) = φ (0, 1) := by
      rw [edgeS, ratioS_zero hpos, ratioT_zero ha.continuous hpos, mul_one]
    rw [← h0, ← ibp_s ha heS ρ 1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [firstPrimitive_eq ha hpos, edgeS]
    ring
  have hsecond : ∀ t : ℝ, (∫ s in (0 : ℝ)..1,
      dT (ratioS a φ) (s, t) * firstPrimitive a ρ s t) =
      edgeT a φ (1, t) * layerG (ρ * boxVol a 1 t) + dT φ (0, t) / 2 -
        ∫ s in (0 : ℝ)..1, dS (edgeT a φ) (s, t) * layerG (ρ * boxVol a s t) := by
    intro t
    have h0 : edgeT a φ (0, t) = dT φ (0, t) := by
      rw [edgeT, dT_ratioS_zero ha hpos hφ, ratioT_zero ha.continuous hpos, mul_one]
    rw [← h0, ← ibp_s ha heT ρ t]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [firstPrimitive_eq ha hpos, edgeT]
    ring
  have hlast : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      dT (ratioS a φ) (s, t) * firstPrimitive a ρ s t) =
      (∫ t in (0 : ℝ)..1, edgeT a φ (1, t) * layerG (ρ * boxVol a 1 t)) +
        (φ (0, 1) - φ (0, 0)) / 2 -
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          dS (edgeT a φ) (s, t) * layerG (ρ * boxVol a s t) := by
    have hdeT := (contDiff_dS heT).continuous
    have heTc := heT.continuous
    have hF : Continuous fun p : ℝ × ℝ =>
        dT (ratioS a φ) p * firstPrimitive a ρ p.1 p.2 := hdrc.mul hfp
    have hG : Continuous fun p : ℝ × ℝ =>
        dS (edgeT a φ) p * layerG (ρ * boxVol a p.1 p.2) := by fun_prop
    have hi1 : IntervalIntegrable (fun t => edgeT a φ (1, t) * layerG (ρ * boxVol a 1 t))
        volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      have hb1 : Continuous fun t => boxVol a 1 t := by
        have hc := hbc.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t))
        exact hc
      fun_prop
    have hi2 : IntervalIntegrable (fun t => dT φ (0, t) / 2) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      have hdf := (contDiff_dT hφ).continuous
      fun_prop
    have hi3 : IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..1,
        dS (edgeT a φ) (s, t) * layerG (ρ * boxVol a s t)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      exact hG.comp continuous_swap
    have hsw1 : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        dT (ratioS a φ) (s, t) * firstPrimitive a ρ s t) =
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          dT (ratioS a φ) (s, t) * firstPrimitive a ρ s t := interval_swap hF 0 1 0 1
    have hsw2 : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        dS (edgeT a φ) (s, t) * layerG (ρ * boxVol a s t)) =
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          dS (edgeT a φ) (s, t) * layerG (ρ * boxVol a s t) := interval_swap hG 0 1 0 1
    rw [hsw1, hsw2]
    simp only [hsecond]
    refine (intervalIntegral.integral_sub (hi1.add hi2) hi3).trans ?_
    refine congrArg₂ (· - ·) ((intervalIntegral.integral_add hi1 hi2).trans ?_) rfl
    rw [intervalIntegral.integral_div, integral_dT hφ]
  have hmean : layerMean a φ ρ = -2 * ρ * φ (0, 0) + 4 * ρ *
      (ρ * (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, φ (s, t) * a (s, t) *
        layerK (ρ * boxVol a s t))) := by
    rw [layerMean]
    ring
  rw [hmean, hsum, hfirst, hlast]
  ring

theorem dS_edgeT_origin (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) (hφ : ContDiff ℝ ∞ φ) :
    dS (edgeT a φ) (0, 0) = mixedST φ (0, 0) +
      φ (0, 0) * mixedST (fun p => Real.log (a p)) (0, 0) / 2 := by
  have hda := contDiff_dT ha
  have hav := contDiff_avgS ha
  have hav' := contDiff_avgS hda
  have hdT : ∀ s : ℝ, dT (ratioS a φ) (s, 0) =
      ((dT φ (s, 0) * a (s, 0) + φ (s, 0) * dT a (s, 0)) * avgS a (s, 0) -
        φ (s, 0) * a (s, 0) * avgS (dT a) (s, 0)) / avgS a (s, 0) ^ 2 := by
    intro s
    have h1 := hasDerivAt_dT (contDiff_ratioS ha hpos hφ) s 0
    have h2 := ((hasDerivAt_dT hφ s 0).fun_mul (hasDerivAt_dT ha s 0)).div
      (hasDerivAt_dT hav s 0) (avgS_pos ha.continuous hpos (s, 0)).ne'
    have h3 := h1.unique h2
    rw [dT_avgS ha] at h3
    exact h3
  have hP : (fun s => edgeT a φ (s, 0)) = fun s => dT φ (s, 0) +
      φ (s, 0) * dT a (s, 0) / a (s, 0) -
        φ (s, 0) * avgS (dT a) (s, 0) / avgS a (s, 0) := by
    funext s
    have h1 := (hpos (s, 0)).ne'
    have h2 := (avgS_pos ha.continuous hpos (s, 0)).ne'
    rw [edgeT, hdT, ratioT, volAvg, avgT_zero, avgT_zero]
    field_simp
  have h1 := hasDerivAt_dS (contDiff_edgeT ha hpos hφ) 0 0
  rw [hP] at h1
  have e0 : avgS a (0, 0) = a (0, 0) := avgS_zero a 0
  have e1 : avgS (dT a) (0, 0) = dT a (0, 0) := avgS_zero (dT a) 0
  have hne := (hpos (0, 0)).ne'
  have h2 := ((hasDerivAt_dS (contDiff_dT hφ) 0 0).add
    (((hasDerivAt_dS hφ 0 0).fun_mul (hasDerivAt_dS hda 0 0)).div
      (hasDerivAt_dS ha 0 0) hne)).sub
    (((hasDerivAt_dS hφ 0 0).fun_mul (hasDerivAt_dS hav' 0 0)).div
      (hasDerivAt_dS hav 0 0) (by rw [e0]; exact hne))
  have h3 : dS (edgeT a φ) (0, 0) = dS (dT φ) (0, 0) +
      ((dS φ (0, 0) * dT a (0, 0) + φ (0, 0) * dS (dT a) (0, 0)) * a (0, 0) -
        φ (0, 0) * dT a (0, 0) * dS a (0, 0)) / a (0, 0) ^ 2 -
      ((dS φ (0, 0) * avgS (dT a) (0, 0) + φ (0, 0) * dS (avgS (dT a)) (0, 0)) *
          avgS a (0, 0) -
        φ (0, 0) * avgS (dT a) (0, 0) * dS (avgS a) (0, 0)) / avgS a (0, 0) ^ 2 :=
    h1.unique h2
  have hlogT : (fun q => fderiv ℝ (fun p => Real.log (a p)) q (0, 1)) =
      fun q => dT a q / a q := by
    funext q
    have h := ((ha.differentiable (by simp)) q).hasFDerivAt.log (hpos q).ne'
    rw [h.fderiv]
    simp [dT, div_eq_inv_mul]
  have hlogsm : ContDiff ℝ ∞ (fun q => dT a q / a q) := hda.div ha fun p => (hpos p).ne'
  have h4 : dS (fun q => dT a q / a q) (0, 0) =
      (dS (dT a) (0, 0) * a (0, 0) - dT a (0, 0) * dS a (0, 0)) / a (0, 0) ^ 2 :=
    (hasDerivAt_dS hlogsm 0 0).unique ((hasDerivAt_dS hda 0 0).div (hasDerivAt_dS ha 0 0) hne)
  have hmix : mixedST (fun p => Real.log (a p)) (0, 0) = dS (fun q => dT a q / a q) (0, 0) := by
    rw [mixedST, hlogT]
    rfl
  have hmixφ : mixedST φ (0, 0) = dS (dT φ) (0, 0) := rfl
  rw [hmix, hmixφ, h3, h4, dS_avgS_zero ha, dS_avgS_zero hda]
  simp only [e0, e1]
  field_simp
  ring

end Density

end PhysProof.Pregeometry.ConformallyFlatLayer

assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.layerMean_identity
assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.dS_edgeT_origin
