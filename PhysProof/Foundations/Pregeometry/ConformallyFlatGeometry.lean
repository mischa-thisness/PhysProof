import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit
import PhysProof.Foundations.Pregeometry.ConformallyFlatLayerKernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Geometry of the conformally flat 1+1D metric `w · (-dt² + dx²)` on a causal diamond: wave operator, scalar curvature, volume measure and past volumes in the null chart at the future tip. Conformally flat 1+1D metrics only. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff unitInterval ENNReal NNReal

namespace PhysProof.Pregeometry.ConformallyFlatDiamond

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open BenincasaDowkerTwoDimensionalIntegrals BenincasaDowkerTwoDimensionalLimit
open ConformallyFlatLayer

def minkBox (φ : Event → ℝ) (p : Event) : ℝ :=
  -fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (1, 0) +
    fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (0, 1)

def curvedBox (w φ : Event → ℝ) (p : Event) : ℝ := (w p)⁻¹ * minkBox φ p

def scalarCurvature (w : Event → ℝ) (p : Event) : ℝ :=
  -curvedBox w (fun q => Real.log (w q)) p

theorem fderiv_fderiv_apply {φ : Event → ℝ} {p : Event} (h : ContDiffAt ℝ 2 φ p) (v u : Event) :
    fderiv ℝ (fun q => fderiv ℝ φ q u) p v = fderiv ℝ (fderiv ℝ φ) p v u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const u p)
  rw [h1.fderiv]
  simp

theorem minkBox_eq {φ : Event → ℝ} {p : Event} (h : ContDiffAt ℝ 2 φ p) :
    minkBox φ p = -fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1) := by
  rw [minkBox, fderiv_fderiv_apply h, fderiv_fderiv_apply h]

theorem minkBox_comp_fst {g g1 : ℝ → ℝ} {g2 : ℝ} {p : Event}
    (h1 : ∀ᶠ x in 𝓝 p.1, HasDerivAt g (g1 x) x) (h2 : HasDerivAt g1 g2 p.1) :
    minkBox (fun q => g q.1) p = -g2 := by
  have hev : ∀ᶠ q : Event in 𝓝 p, HasDerivAt g (g1 q.1) q.1 :=
    (continuous_fst.tendsto p).eventually h1
  have hd : ∀ q : Event, HasDerivAt g (g1 q.1) q.1 →
      fderiv ℝ (fun r : Event => g r.1) q = g1 q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    fun q hq => (hq.comp_hasFDerivAt q hasFDerivAt_fst).fderiv
  have hA : (fun q : Event => fderiv ℝ (fun r : Event => g r.1) q (1, 0)) =ᶠ[𝓝 p]
      fun q => g1 q.1 := by
    filter_upwards [hev] with q hq
    rw [hd q hq]
    simp
  have hB : (fun q : Event => fderiv ℝ (fun r : Event => g r.1) q (0, 1)) =ᶠ[𝓝 p]
      fun _ => (0 : ℝ) := by
    filter_upwards [hev] with q hq
    rw [hd q hq]
    simp
  have h3 : fderiv ℝ (fun q : Event => g1 q.1) p = g2 • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (h2.comp_hasFDerivAt p hasFDerivAt_fst).fderiv
  rw [minkBox, hA.fderiv_eq, hB.fderiv_eq, h3]
  simp

theorem scalarCurvature_flat (p : Event) : scalarCurvature (fun _ => 1) p = 0 := by
  simp [scalarCurvature, curvedBox, minkBox]

def deSitterFactor (p : Event) : ℝ := (p.1 ^ 2)⁻¹

theorem scalarCurvature_deSitter {p : Event} (hp : p.1 < 0) :
    scalarCurvature deSitterFactor p = 2 := by
  have hlog : (fun q : Event => Real.log (deSitterFactor q)) =
      fun q => (fun x : ℝ => -(2 * Real.log x)) q.1 := by
    ext q
    simp [deSitterFactor, Real.log_inv, Real.log_pow]
  have h1 : ∀ᶠ x in 𝓝 p.1, HasDerivAt (fun x : ℝ => -(2 * Real.log x)) (-(2 * x⁻¹)) x := by
    filter_upwards [eventually_ne_nhds hp.ne] with x hx
    exact ((Real.hasDerivAt_log hx).const_mul 2).neg
  have h2 : HasDerivAt (fun x : ℝ => -(2 * x⁻¹)) (-(2 * -(p.1 ^ 2)⁻¹)) p.1 :=
    ((hasDerivAt_inv hp.ne).const_mul 2).neg
  have hne : p.1 ≠ 0 := hp.ne
  rw [scalarCurvature, curvedBox, hlog, minkBox_comp_fst h1 h2, deSitterFactor]
  field_simp

def tipU (D : Diamond) : Event := (-(D.widthU / 2), -(D.widthU / 2))

def tipV (D : Diamond) : Event := (-(D.widthV / 2), D.widthV / 2)

def tipChart (D : Diamond) (q : Event) : Event := D.place (1 - q.1, 1 - q.2)

def tipLin (D : Diamond) : Event →L[ℝ] Event :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (tipU D) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (tipV D)

theorem tipLin_apply (D : Diamond) (q : Event) :
    tipLin D q = q.1 • tipU D + q.2 • tipV D := by
  simp [tipLin]

theorem tipChart_eq (D : Diamond) (q : Event) : tipChart D q = D.future + tipLin D q := by
  have h1 := D.place_one
  have ht1 := congrArg Prod.fst h1
  have hx1 := congrArg Prod.snd h1
  rw [tipLin_apply]
  apply Prod.ext <;>
    simp only [tipChart, tipU, tipV, Diamond.place, Diamond.linearPart, Diamond.scaling,
      nullEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ht1 hx1 ⊢ <;>
    linarith

theorem tipChart_zero (D : Diamond) : tipChart D (0, 0) = D.future := by
  simp [tipChart, D.place_one]

theorem hasFDerivAt_tipChart (D : Diamond) (q : Event) :
    HasFDerivAt (tipChart D) (tipLin D) q := by
  have h : tipChart D = fun q => D.future + tipLin D q := funext (tipChart_eq D)
  rw [h]
  exact (tipLin D).hasFDerivAt.const_add D.future

theorem contDiff_tipChart (D : Diamond) : ContDiff ℝ ∞ (tipChart D) := by
  have h : tipChart D = fun q => D.future + tipLin D q := funext (tipChart_eq D)
  rw [h]
  exact contDiff_const.add (tipLin D).contDiff

theorem mixedST_tipChart (D : Diamond) {φ : Event → ℝ} (hφ : ContDiff ℝ 2 φ) :
    mixedST (fun q => φ (tipChart D q)) (0, 0) =
      -(D.widthU * D.widthV / 4) * minkBox φ D.future := by
  have hin : (fun q : Event => fderiv ℝ (fun r => φ (tipChart D r)) q (0, 1)) =
      fun q => (fun y => fderiv ℝ φ y (tipV D)) (tipChart D q) := by
    ext q
    have h := ((hφ.differentiable two_ne_zero (tipChart D q)).hasFDerivAt.comp q
      (hasFDerivAt_tipChart D q)).fderiv
    change fderiv ℝ (φ ∘ tipChart D) q (0, 1) = _
    rw [h, ContinuousLinearMap.comp_apply, tipLin_apply]
    simp
  have hC := hφ.contDiffAt (x := D.future)
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (tipV D)) (tipChart D (0, 0)) := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ φ) (tipChart D (0, 0)) :=
      ((hφ.contDiffAt (x := tipChart D (0, 0))).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const _)
  have hout := (hd.hasFDerivAt.comp ((0, 0) : Event) (hasFDerivAt_tipChart D (0, 0))).fderiv
  rw [mixedST, hin]
  change fderiv ℝ ((fun y => fderiv ℝ φ y (tipV D)) ∘ tipChart D) (0, 0) (1, 0) = _
  rw [hout, ContinuousLinearMap.comp_apply, tipLin_apply, tipChart_zero]
  simp only [one_smul, zero_smul, add_zero]
  rw [fderiv_fderiv_apply hC, minkBox_eq hC]
  set L := fderiv ℝ (fderiv ℝ φ) D.future
  have hsym : L (1, 0) (0, 1) = L (0, 1) (1, 0) :=
    (hC.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have hu : tipU D = (-(D.widthU / 2)) • ((1 : ℝ), (0 : ℝ)) +
      (-(D.widthU / 2)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [tipU]
  have hv : tipV D = (-(D.widthV / 2)) • ((1 : ℝ), (0 : ℝ)) +
      (D.widthV / 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [tipV]
  rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
  ring

def tipDensity (D : Diamond) (w : Event → ℝ) (q : Event) : ℝ :=
  (volume : Measure Event).real D.region * w (tipChart D q)

theorem tipDensity_pos (D : Diamond) {w : Event → ℝ} (hw : ∀ p, 0 < w p) (q : Event) :
    0 < tipDensity D w q :=
  mul_pos (region_volume_real_pos D) (hw _)

theorem contDiff_tipDensity (D : Diamond) {w : Event → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (tipDensity D w) :=
  contDiff_const.mul (hw.comp (contDiff_tipChart D))

theorem curvedTipValue_eq (D : Diamond) {w φ : Event → ℝ} (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ p, 0 < w p) (hφ : ContDiff ℝ ∞ φ) :
    -(2 / tipDensity D w (0, 0)) * (mixedST (fun q => φ (tipChart D q)) (0, 0) +
        φ (tipChart D (0, 0)) / 2 * mixedST (fun q => Real.log (tipDensity D w q)) (0, 0)) =
      curvedBox w φ D.future - scalarCurvature w D.future / 2 * φ D.future := by
  have hV := region_volume_real_pos D
  have hle : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hlogw : ContDiff ℝ 2 (fun q => Real.log (w q)) :=
    (hw.of_le hle).log fun p => (hpos p).ne'
  have hlogc : ContDiff ℝ 2 (fun q =>
      Real.log ((volume : Measure Event).real D.region) + Real.log (w q)) :=
    contDiff_const.add hlogw
  have hmb : minkBox (fun q => Real.log ((volume : Measure Event).real D.region) +
      Real.log (w q)) D.future = minkBox (fun q => Real.log (w q)) D.future := by
    simp only [minkBox, fderiv_const_add]
  have hlog : (fun q => Real.log (tipDensity D w q)) = fun q => (fun y =>
      Real.log ((volume : Measure Event).real D.region) + Real.log (w y)) (tipChart D q) := by
    ext q
    exact Real.log_mul hV.ne' (hpos _).ne'
  rw [hlog, mixedST_tipChart D hlogc, mixedST_tipChart D (hφ.of_le hle), hmb]
  simp only [tipDensity, tipChart_zero, scalarCurvature, curvedBox]
  rw [diamond_region_volume_real D]
  have h1 := D.widthU_pos.ne'
  have h2 := D.widthV_pos.ne'
  have h3 := (hpos D.future).ne'
  field_simp
  ring

theorem setIntegral_region_eq (D : Diamond) (f : Event → ℝ) :
    (∫ y in D.region, f y) =
      (volume : Measure Event).real D.region * ∫ p : NullPoint, f (D.event p) := by
  have h1 : (∫ y, f y ∂D.law) = ∫ p : NullPoint, f (D.event p) :=
    (D.measurable_event.measurableEmbedding D.event_injective).integral_map f
  rw [D.law_uniform, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h1
  have hne : (volume D.region).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨D.region_volume_ne_zero, D.region_volume_ne_top⟩
  rw [← h1, ← mul_assoc, measureReal_def, mul_inv_cancel₀ hne, one_mul]

theorem integral_nullPoint_eq {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p : NullPoint, F (1 - (p.1 : ℝ), 1 - (p.2 : ℝ))) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F (s, t) := by
  have hcont : Continuous (fun p : I × I => F (1 - (p.1 : ℝ), 1 - (p.2 : ℝ))) := by fun_prop
  have hint : Integrable (fun p : I × I => F (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)))
      ((volume : Measure I).prod (volume : Measure I)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ x : I, (∫ y : I, F (1 - (x : ℝ), 1 - (y : ℝ))) =
      ∫ t in (0 : ℝ)..1, F (1 - (x : ℝ), t) := fun x => by
    rw [integral_unitInterval_eq (fun y : ℝ => F (1 - (x : ℝ), 1 - y)),
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => F (1 - (x : ℝ), y)) 1]
    simp
  simp_rw [hinner]
  rw [integral_unitInterval_eq (fun x : ℝ => ∫ t in (0 : ℝ)..1, F (1 - x, t)),
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => ∫ t in (0 : ℝ)..1, F (x, t)) 1]
  simp

theorem tipChart_event (D : Diamond) (p : NullPoint) :
    tipChart D (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)) = D.event p := by
  simp [tipChart, Diamond.event]

theorem setIntegral_region_eq_double (D : Diamond) {f : Event → ℝ} (hf : Continuous f) :
    (∫ y in D.region, f y) = (volume : Measure Event).real D.region *
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (tipChart D (s, t)) := by
  have hF : Continuous (fun q : ℝ × ℝ => f (tipChart D q)) :=
    hf.comp (contDiff_tipChart D).continuous
  rw [setIntegral_region_eq, ← integral_nullPoint_eq hF]
  simp only [tipChart_event]

def pastDiamond (D : Diamond) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : Diamond where
  past := tipChart D (s, t)
  future := D.future
  timelike := by
    have h := (D.place_chronological_iff (1 - s, 1 - t) (1, 1)).2
      ⟨by dsimp; linarith, by dsimp; linarith⟩
    rwa [D.place_one] at h

theorem pastDiamond_widthU (D : Diamond) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (pastDiamond D s t hs ht).widthU = s * D.widthU := by
  have h := D.place_u (1 - s, 1 - t)
  change D.future.1 + D.future.2 -
    ((D.place (1 - s, 1 - t)).1 + (D.place (1 - s, 1 - t)).2) = s * D.widthU
  rw [h]
  simp only [Diamond.widthU]
  ring

theorem pastDiamond_widthV (D : Diamond) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (pastDiamond D s t hs ht).widthV = t * D.widthV := by
  have h := D.place_v (1 - s, 1 - t)
  change D.future.1 - D.future.2 -
    ((D.place (1 - s, 1 - t)).1 - (D.place (1 - s, 1 - t)).2) = t * D.widthV
  rw [h]
  simp only [Diamond.widthV]
  ring

theorem tipChart_pastDiamond (D : Diamond) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    tipChart (pastDiamond D s t hs ht) (x, y) = tipChart D (s * x, t * y) := by
  rw [tipChart_eq, tipChart_eq, tipLin_apply, tipLin_apply]
  simp only [tipU, tipV, pastDiamond_widthU D hs ht, pastDiamond_widthV D hs ht]
  change D.future + _ = D.future + _
  congr 1
  ext <;> simp <;> ring

theorem setIntegral_pastDiamond_eq_boxVol (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ y in (pastDiamond D s t hs ht).region, w y) = boxVol (tipDensity D w) s t := by
  rw [setIntegral_region_eq_double _ hw, diamond_region_volume_real, pastDiamond_widthU,
    pastDiamond_widthV]
  simp only [tipChart_pastDiamond]
  have hin : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, w (tipChart D (s * x, t * y))) =
      t⁻¹ * ∫ y in (0 : ℝ)..t, w (tipChart D (s * x, y)) := fun x => by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun y : ℝ => w (tipChart D (s * x, y))) t
    rw [mul_zero, mul_one] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  simp only [hin]
  have hout := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun x : ℝ => ∫ y in (0 : ℝ)..t, w (tipChart D (x, y))) s
  rw [mul_zero, mul_one] at hout
  rw [intervalIntegral.integral_const_mul]
  simp only [boxVol, tipDensity, intervalIntegral.integral_const_mul]
  rw [← hout, diamond_region_volume_real]
  field_simp

theorem continuous_boxVol {a : ℝ × ℝ → ℝ} (ha : Continuous a) :
    Continuous (fun q : ℝ × ℝ => boxVol a q.1 q.2) := by
  have hin : Continuous (fun r : (ℝ × ℝ) × ℝ => ∫ y in (0 : ℝ)..r.1.2, a (r.2, y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (r : (ℝ × ℝ) × ℝ) (y : ℝ) => a (r.2, y))
    · exact ha.comp (by fun_prop)
    · fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (q : ℝ × ℝ) (x : ℝ) => ∫ y in (0 : ℝ)..q.2, a (x, y)) hin continuous_fst

theorem isCompact_region (D : Diamond) : IsCompact D.region := by
  rw [← D.range_event]
  have h : Continuous D.event := by
    have h2 : D.event = fun p : NullPoint => tipChart D (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)) :=
      funext fun p => (tipChart_event D p).symm
    rw [h2]
    exact (contDiff_tipChart D).continuous.comp (by fun_prop)
  exact isCompact_range h

def curvedVolume (D : Diamond) (w : Event → ℝ) : Measure Event :=
  ((volume : Measure Event).restrict D.region).withDensity (fun p => ENNReal.ofReal (w p))

theorem isFiniteMeasure_curvedVolume (D : Diamond) {w : Event → ℝ} (hw : Continuous w) :
    IsFiniteMeasure (curvedVolume D w) :=
  isFiniteMeasure_withDensity_ofReal (hw.continuousOn.integrableOn_compact (isCompact_region D)).2

theorem integral_curvedVolume (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (f : Event → ℝ) :
    (∫ y, f y ∂curvedVolume D w) = ∫ y in D.region, w y * f y := by
  rw [curvedVolume, integral_withDensity_eq_integral_toReal_smul
    (hw.measurable.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (hpos y).le, smul_eq_mul]

theorem curvedVolume_real (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) {A : Set Event} (hA : MeasurableSet A) :
    (curvedVolume D w).real A = ∫ y in D.region ∩ A, w y := by
  rw [← integral_indicator_one hA, integral_curvedVolume D hw hpos, ← setIntegral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ A <;> simp [hy]

theorem curvedVolume_ne_zero (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) : curvedVolume D w ≠ 0 := by
  intro h
  have h1 := (withDensity_eq_zero_iff (hw.measurable.ennreal_ofReal.aemeasurable)).1 h
  have h2 : ∀ᵐ _y ∂(volume : Measure Event).restrict D.region, False := by
    filter_upwards [h1] with y hy
    exact (ENNReal.ofReal_pos.2 (hpos y)).ne' hy
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h2
  exact D.region_volume_ne_zero h2

theorem region_inter_past (D : Diamond) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : s ≤ 1)
    (ht1 : t ≤ 1) :
    D.region ∩ (pastDiamond D s t hs ht).region = (pastDiamond D s t hs ht).region := by
  refine inter_eq_right.2 fun z hz => ⟨?_, hz.2⟩
  have h0 : Precedes D.past (tipChart D (s, t)) := by
    have h := (D.place_precedes_iff (0, 0) (1 - s, 1 - t)).2
      ⟨by dsimp; linarith, by dsimp; linarith⟩
    rwa [D.place_zero] at h
  have h1 : Precedes (tipChart D (s, t)) z := hz.1
  rw [precedes_iff_null] at h0 h1 ⊢
  exact ⟨h0.1.trans h1.1, h0.2.trans h1.2⟩

theorem curvedVolume_real_past (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : s ≤ 1) (ht1 : t ≤ 1) :
    (curvedVolume D w).real {z | Precedes (tipChart D (s, t)) z ∧ Precedes z D.future} =
      boxVol (tipDensity D w) s t := by
  change (curvedVolume D w).real (pastDiamond D s t hs ht).region = _
  rw [curvedVolume_real D hw hpos (pastDiamond D s t hs ht).region_measurable,
    region_inter_past D hs ht hs1 ht1, setIntegral_pastDiamond_eq_boxVol D hw hs ht]

assert_no_sorry scalarCurvature_deSitter
assert_no_sorry curvedTipValue_eq
assert_no_sorry curvedVolume_real_past
assert_pure_kernel scalarCurvature_deSitter
assert_pure_kernel curvedTipValue_eq
assert_pure_kernel curvedVolume_real_past

end PhysProof.Pregeometry.ConformallyFlatDiamond
