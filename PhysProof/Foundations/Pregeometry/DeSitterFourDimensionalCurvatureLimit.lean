import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalExpectation
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalAsymptotics
import PhysProof.Foundations.Pregeometry.EinsteinHilbertVariation
import PhysProof.Physics.Gravity.SpacetimePointDictionary
import Mathlib.Util.AssertNoSorry

/-! 4D de Sitter Benincasa–Dowker Limit — Mean of 4D BD operator on flat-slice de Sitter tends to □φ - Rφ/2 (and -6H² on 1) at one tip; one spacetime, mean over many sets, one tip; no single set, not yet the action. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ContDiff NNReal ENNReal
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.PoissonSpatial
open PhysProof.SpacetimePointDictionary

namespace PhysProof.Pregeometry.DeSitterFourDimensional

def deSitter4Metric (H : ℝ) (x : PhysProof.EinsteinFromClausius.Coordinates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ((H * x 0) ^ 2)⁻¹ • PhysProof.CurvedNullToTensor.minkowskiMat

def deSitter4Measure (H : ℝ) : Measure Event4 :=
  (volume : Measure Event4).withDensity fun y => ENNReal.ofReal ((H * y.1) ^ 4)⁻¹

def deSitter4DiamondVolume (H : ℝ) (y x : Event4) : ℝ :=
  let σ := ((x.1 - y.1) ^ 2 - ‖x.2 - y.2‖ ^ 2) / (4 * y.1 * x.1)
  (4 * Real.pi / (3 * H ^ 4)) * (Real.log (1 + σ) - σ / (1 + σ))

theorem isOpen_openInterval (p x : Event4) : IsOpen (openInterval p x) := by
  have h1 : IsOpen {z : Event4 | ‖z.2 - p.2‖ < z.1 - p.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {z : Event4 | ‖x.2 - z.2‖ < x.1 - z.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem midpoint_mem_openInterval {p x : Event4} (hpx : p ∈ chronologicalPast x) :
    (((p.1 + x.1) / 2 : ℝ), (1 / 2 : ℝ) • (p.2 + x.2)) ∈ openInterval p x := by
  have hlt : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
  have hsub1 : (1 / 2 : ℝ) • (p.2 + x.2) - p.2 = (1 / 2 : ℝ) • (x.2 - p.2) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hsub2 : x.2 - (1 / 2 : ℝ) • (p.2 + x.2) = (1 / 2 : ℝ) • (x.2 - p.2) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hnorm : ‖(1 / 2 : ℝ) • (x.2 - p.2)‖ = (1 / 2 : ℝ) * ‖x.2 - p.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  constructor
  · change ‖(1 / 2 : ℝ) • (p.2 + x.2) - p.2‖ < (p.1 + x.1) / 2 - p.1
    rw [hsub1, hnorm]
    linarith
  · change ‖x.2 - (1 / 2 : ℝ) • (p.2 + x.2)‖ < x.1 - (p.1 + x.1) / 2
    rw [hsub2, hnorm]
    linarith

theorem openInterval_subset_box {p x : Event4} :
    openInterval p x ⊆ Set.Icc p.1 x.1 ×ˢ Metric.closedBall p.2 (x.1 - p.1) := by
  intro z hz
  obtain ⟨h1, h2⟩ := hz
  have hn1 : 0 ≤ ‖z.2 - p.2‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖x.2 - z.2‖ := norm_nonneg _
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith

theorem isFiniteMeasure_deSitter4Measure_openInterval {H : ℝ} (hH : 0 < H) {p x : Event4}
    (hx : x.1 < 0) :
    IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, deSitter4Measure,
    withDensity_apply _ (isOpen_openInterval p x).measurableSet]
  have hle : ∀ z ∈ openInterval p x,
      ENNReal.ofReal ((H * z.1) ^ 4)⁻¹ ≤ ENNReal.ofReal ((H * x.1) ^ 4)⁻¹ := by
    intro z hz
    have hzx : z.1 < x.1 := by
      have hn : 0 ≤ ‖x.2 - z.2‖ := norm_nonneg _
      linarith [hz.2]
    have h1 : 0 < -(H * x.1) := by nlinarith
    have h2 : -(H * x.1) < -(H * z.1) := by nlinarith
    have hpow : (H * x.1) ^ 4 ≤ (H * z.1) ^ 4 := by
      have hsq : (-(H * x.1)) ^ 4 ≤ (-(H * z.1)) ^ 4 :=
        pow_le_pow_left₀ h1.le h2.le 4
      linarith [show (-(H * x.1)) ^ 4 = (H * x.1) ^ 4 by ring,
        show (-(H * z.1)) ^ 4 = (H * z.1) ^ 4 by ring]
    have hpos : 0 < (H * x.1) ^ 4 := by
      have : (-(H * x.1)) ^ 4 = (H * x.1) ^ 4 := by ring
      rw [← this]
      exact pow_pos h1 4
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hpos hpow)
  have hbound :
      (∫⁻ z in openInterval p x, ENNReal.ofReal ((H * z.1) ^ 4)⁻¹) ≤
        ENNReal.ofReal ((H * x.1) ^ 4)⁻¹ * volume (openInterval p x) := by
    calc
      (∫⁻ z in openInterval p x, ENNReal.ofReal ((H * z.1) ^ 4)⁻¹)
          ≤ ∫⁻ _ in openInterval p x, ENNReal.ofReal ((H * x.1) ^ 4)⁻¹ :=
        setLIntegral_mono' (isOpen_openInterval p x).measurableSet hle
      _ = ENNReal.ofReal ((H * x.1) ^ 4)⁻¹ * volume (openInterval p x) := by
        rw [setLIntegral_const]
  have hbox : IsCompact (Set.Icc p.1 x.1 ×ˢ Metric.closedBall p.2 (x.1 - p.1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hvol_lt : volume (openInterval p x) < ⊤ :=
    (measure_mono openInterval_subset_box).trans_lt hbox.measure_lt_top
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt)

theorem neZero_deSitter4Measure_openInterval {H : ℝ} (hH : 0 < H) {p x : Event4}
    (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) :
    NeZero ((deSitter4Measure H).restrict (openInterval p x)) := by
  refine ⟨fun hzero => ?_⟩
  have huniv : deSitter4Measure H (openInterval p x) = 0 := by
    have := congrArg (fun m => m Set.univ) hzero
    simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using this
  rw [deSitter4Measure, withDensity_apply _ (isOpen_openInterval p x).measurableSet] at huniv
  have hmeas : Measurable fun y : Event4 => ENNReal.ofReal ((H * y.1) ^ 4)⁻¹ := by
    fun_prop
  have hae : (fun y : Event4 => ENNReal.ofReal ((H * y.1) ^ 4)⁻¹) =ᵐ[
      (volume : Measure Event4).restrict (openInterval p x)] 0 :=
    (lintegral_eq_zero_iff hmeas).mp huniv
  have hpos_ae : ∀ᵐ y ∂((volume : Measure Event4).restrict (openInterval p x)),
      ENNReal.ofReal ((H * y.1) ^ 4)⁻¹ ≠ 0 := by
    filter_upwards [ae_restrict_mem (isOpen_openInterval p x).measurableSet] with y hy
    have hyx : y.1 < x.1 := by
      have hn : 0 ≤ ‖x.2 - y.2‖ := norm_nonneg _
      linarith [hy.2]
    have h1 : 0 < -(H * y.1) := by nlinarith
    have hpow : 0 < (H * y.1) ^ 4 := by
      have : (-(H * y.1)) ^ 4 = (H * y.1) ^ 4 := by ring
      rw [← this]
      exact pow_pos h1 4
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hpow)).ne'
  have hfalse : ∀ᵐ _ ∂((volume : Measure Event4).restrict (openInterval p x)), False := by
    filter_upwards [hae, hpos_ae] with y hy0 hyne
    exact hyne hy0
  have hvol0 : volume (openInterval p x) = 0 := by
    have : ((volume : Measure Event4).restrict (openInterval p x)) Set.univ = 0 := by
      simpa only [not_false_eq_true, ofPred_true] using ae_iff.mp hfalse
    simpa only [Measure.restrict_apply_univ] using this
  have hne : (openInterval p x).Nonempty := ⟨_, midpoint_mem_openInterval hpx⟩
  exact (isOpen_openInterval p x).measure_ne_zero volume hne hvol0

private def ds4MetricScaleInv (H t : ℝ) : ℝ := ((H * t) ^ 2)⁻¹

private def ds4VolScaleInv (H t : ℝ) : ℝ := ((H * t) ^ 4)⁻¹

private theorem deSitter4Metric_det (H : ℝ) (x : PhysProof.EinsteinFromClausius.Coordinates) :
    (deSitter4Metric H x).det = -(ds4MetricScaleInv H (x 0) ^ 4) := by
  unfold ds4MetricScaleInv
  rw [deSitter4Metric, Matrix.det_smul, Fintype.card_fin,
    PhysProof.Pregeometry.CurvedVolumeMetricRecovery.minkowskiMat_det]
  ring

private theorem deSitter4Metric_inv {H : ℝ} (hH : H ≠ 0)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 ≠ 0) :
    (deSitter4Metric H x)⁻¹ = (H * x 0) ^ 2 • PhysProof.CurvedNullToTensor.minkowskiMat := by
  refine Matrix.inv_eq_right_inv ?_
  rw [deSitter4Metric, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    PhysProof.CurvedNullToTensor.minkowskiMat_mul_self,
    inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero hH hx)), one_smul]

theorem deSitter4Metric_isMetricOn {H : ℝ} (hH : 0 < H) :
    PhysProof.CoordinateCurvature.IsMetricOn (deSitter4Metric H)
      {x : PhysProof.EinsteinFromClausius.Coordinates | x 0 < 0} := by
  refine ⟨isOpen_lt (continuous_apply 0) continuous_const, ?_, ?_, ?_⟩
  · intro a b
    have h0 : ContDiffOn ℝ ∞ (fun x : PhysProof.EinsteinFromClausius.Coordinates => x 0)
        {x | x 0 < 0} :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) :
        PhysProof.EinsteinFromClausius.Coordinates →L[ℝ] ℝ).contDiff).contDiffOn
    have hfac : ContDiffOn ℝ ∞
        (fun x : PhysProof.EinsteinFromClausius.Coordinates => ((H * x 0) ^ 2)⁻¹)
        {x | x 0 < 0} :=
      ((contDiffOn_const.mul h0).pow 2).inv fun x hx =>
        pow_ne_zero 2 (mul_ne_zero hH.ne' (ne_of_lt hx))
    exact hfac.mul contDiffOn_const
  · intro x _
    ext a b
    simp [deSitter4Metric, PhysProof.CurvedNullToTensor.minkowskiMat,
      PhysProof.CurvedNullToTensor.minkowskiDiag_symm]
  · intro x hx
    rw [deSitter4Metric_det]
    unfold ds4MetricScaleInv
    exact neg_ne_zero.mpr (pow_ne_zero 4 (inv_ne_zero (pow_ne_zero 2 (mul_ne_zero hH.ne' hx.ne))))

private theorem volDensity_deSitter4Metric (H : ℝ)
    (x : PhysProof.EinsteinFromClausius.Coordinates) :
    PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity (deSitter4Metric H) x =
      ds4VolScaleInv H (x 0) := by
  rw [PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity, deSitter4Metric_det, abs_neg]
  unfold ds4MetricScaleInv ds4VolScaleInv
  have hsq : ((H * x 0) ^ 2)⁻¹ ^ 4 = (((H * x 0) ^ 2)⁻¹ ^ 2) ^ 2 := by ring
  have hnn : 0 ≤ ((H * x 0) ^ 2)⁻¹ ^ 2 := sq_nonneg _
  rw [hsq, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hnn]
  ring

theorem deSitter4Measure_eq_lorentzianVolume (H : ℝ) {S : Set Event4} (hS : MeasurableSet S) :
    deSitter4Measure H S =
      PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume
        (deSitter4Metric H) (event4ToCoordinates '' S) := by
  rw [deSitter4Measure, withDensity_apply _ hS,
    PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume]
  have hemb : MeasurableEmbedding event4ToCoordinates :=
    event4ToCoordinates.toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving event4ToCoordinates volume volume :=
    event4ToCoordinates_measurePreserving
  rw [← hmp.setLIntegral_comp_emb hemb (fun q => ENNReal.ofReal
    (PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity (deSitter4Metric H) q)) S]
  refine setLIntegral_congr_fun hS fun y _ => ?_
  rw [volDensity_deSitter4Metric, ds4VolScaleInv, event4ToCoordinates_zero]

private def ds4ScaleTranslate (lam : ℝ) (a : Space3) (z : Event4) : Event4 :=
  (lam * z.1, a + lam • z.2)

private theorem ds4ScaleTranslate_apply (lam : ℝ) (a : Space3) (z : Event4) :
    ds4ScaleTranslate lam a z = (lam * z.1, a + lam • z.2) := rfl

private theorem deSitter4Measure_openInterval_const_H {H : ℝ} (hH : 0 < H) (y x : Event4) :
    deSitter4Measure H (openInterval y x) =
      ENNReal.ofReal (H ^ 4)⁻¹ * deSitter4Measure 1 (openInterval y x) := by
  have hS := (isOpen_openInterval y x).measurableSet
  rw [deSitter4Measure, deSitter4Measure, withDensity_apply _ hS, withDensity_apply _ hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hS fun z _ => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hH.le 4))]
  congr 1
  rw [one_mul, mul_pow, mul_inv]

private theorem deSitter4Measure_scaleTranslate_image {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    {S : Set Event4} (hS : MeasurableSet S) :
    deSitter4Measure 1 (ds4ScaleTranslate lam a '' S) = deSitter4Measure 1 S := by
  have hlin : ∀ z : Event4, ds4ScaleTranslate lam a z = (0, a) + lam • z := fun z => by
    ext <;> simp [ds4ScaleTranslate]
  have hf_eq : ds4ScaleTranslate lam a = fun z : Event4 => (0, a) + lam • z :=
    funext hlin
  have hinj : Function.Injective (ds4ScaleTranslate lam a) := by
    intro u v huv
    rw [hlin, hlin] at huv
    exact smul_right_injective Event4 hlam.ne' (add_left_cancel huv)
  have hderiv : ∀ z : Event4,
      HasFDerivAt (ds4ScaleTranslate lam a) (lam • ContinuousLinearMap.id ℝ Event4) z := by
    intro z
    rw [hf_eq]
    exact ((hasFDerivAt_id z).const_smul lam).const_add (0, a)
  have hdet : LinearMap.det (lam • ContinuousLinearMap.id ℝ Event4).toLinearMap = lam ^ 4 := by
    change LinearMap.det (lam • (LinearMap.id : Event4 →ₗ[ℝ] Event4)) = lam ^ 4
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hdim : Module.finrank ℝ Event4 = 4 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    rw [hdim]
  have himg_meas : MeasurableSet (ds4ScaleTranslate lam a '' S) := by
    let he : Homeomorph Event4 Event4 :=
      (Homeomorph.smulOfNeZero lam hlam.ne').trans (Homeomorph.addLeft ((0 : ℝ), a))
    have heq : (he : Event4 → Event4) = ds4ScaleTranslate lam a := by
      funext z
      ext <;> simp [he, ds4ScaleTranslate]
    rw [← heq]
    exact he.measurableEmbedding.measurableSet_image.mpr hS
  have := volume_event_isAddHaar
  rw [deSitter4Measure, withDensity_apply _ himg_meas, withDensity_apply _ hS]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z _ => (hderiv z).hasFDerivWithinAt) hinj.injOn]
  refine setLIntegral_congr_fun hS fun z _ => ?_
  rw [ContinuousLinearMap.det, hdet, abs_of_pos (pow_pos hlam 4),
    ← ENNReal.ofReal_mul (pow_nonneg hlam.le 4)]
  congr 1
  simp only [ds4ScaleTranslate, one_mul, mul_pow]
  by_cases hz : z.1 = 0
  · simp [hz]
  · field_simp [hlam.ne', hz]

private theorem ds4ScaleTranslate_image_openInterval {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    (y x : Event4) :
    ds4ScaleTranslate lam a '' openInterval y x =
      openInterval (ds4ScaleTranslate lam a y) (ds4ScaleTranslate lam a x) := by
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    constructor
    · change ‖a + lam • z.2 - (a + lam • y.2)‖ < lam * z.1 - lam * y.1
      have hs : a + lam • z.2 - (a + lam • y.2) = lam • (z.2 - y.2) := by
        rw [add_sub_add_left_eq_sub, ← smul_sub]
      rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub]
      exact mul_lt_mul_of_pos_left h1 hlam
    · change ‖a + lam • x.2 - (a + lam • z.2)‖ < lam * x.1 - lam * z.1
      have hs : a + lam • x.2 - (a + lam • z.2) = lam • (x.2 - z.2) := by
        rw [add_sub_add_left_eq_sub, ← smul_sub]
      rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub]
      exact mul_lt_mul_of_pos_left h2 hlam
  · rintro ⟨h1, h2⟩
    refine ⟨(lam⁻¹ * w.1, lam⁻¹ • (w.2 - a)), ⟨?_, ?_⟩, ?_⟩
    · change ‖lam⁻¹ • (w.2 - a) - y.2‖ < lam⁻¹ * w.1 - y.1
      have hs : lam⁻¹ • (w.2 - a) - y.2 = lam⁻¹ • (w.2 - (a + lam • y.2)) := by
        ext i
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hlam.ne']
        ring
      rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      have h1' : ‖w.2 - (a + lam • y.2)‖ < lam * (lam⁻¹ * w.1 - y.1) := by
        have h1raw : ‖w.2 - (a + lam • y.2)‖ < w.1 - lam * y.1 := h1
        have heq : w.1 - lam * y.1 = lam * (lam⁻¹ * w.1 - y.1) := by
          field_simp [hlam.ne']
        rwa [← heq]
      have hmul := mul_lt_mul_of_pos_left h1' (inv_pos.mpr hlam)
      rwa [inv_mul_cancel_left₀ hlam.ne'] at hmul
    · change ‖x.2 - lam⁻¹ • (w.2 - a)‖ < x.1 - lam⁻¹ * w.1
      have hs : x.2 - lam⁻¹ • (w.2 - a) = lam⁻¹ • ((a + lam • x.2) - w.2) := by
        ext i
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hlam.ne']
        ring
      rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      have h2' : ‖a + lam • x.2 - w.2‖ < lam * (x.1 - lam⁻¹ * w.1) := by
        have h2raw : ‖a + lam • x.2 - w.2‖ < lam * x.1 - w.1 := h2
        have heq : lam * x.1 - w.1 = lam * (x.1 - lam⁻¹ * w.1) := by
          field_simp [hlam.ne']
        rwa [← heq]
      have hmul := mul_lt_mul_of_pos_left h2' (inv_pos.mpr hlam)
      rwa [inv_mul_cancel_left₀ hlam.ne'] at hmul
    · refine Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) ?_
      change a + lam • (lam⁻¹ • (w.2 - a)) = w.2
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]

private def minkQ (z : Event4) : ℝ := z.1 ^ 2 - ‖z.2‖ ^ 2

private def minkB (u v : Event4) : ℝ := u.1 * v.1 - inner ℝ u.2 v.2

private def ds4Inv (z : Event4) : Event4 := (minkQ z)⁻¹ • z

private theorem minkQ_pos_of_mem_pastCone {z : Event4} (hz : z ∈ pastCone) : 0 < minkQ z := by
  have h1 : ‖z.2‖ < -z.1 := hz
  have h0 : 0 ≤ ‖z.2‖ := norm_nonneg _
  unfold minkQ
  nlinarith

private theorem ds4Inv_mem_pastCone {z : Event4} (hz : z ∈ pastCone) : ds4Inv z ∈ pastCone := by
  have hq : 0 < minkQ z := minkQ_pos_of_mem_pastCone hz
  have h1 : ‖z.2‖ < -z.1 := hz
  change ‖(minkQ z)⁻¹ • z.2‖ < -((minkQ z)⁻¹ * z.1)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_neg]
  exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hq)

private def minkQInv (z : Event4) : ℝ := (minkQ z)⁻¹

private def minkQDiv (u v : Event4) : ℝ := minkQ (u - v) / (minkQ u * minkQ v)

private theorem minkQ_ds4Inv {z : Event4} (hz : z ∈ pastCone) :
    minkQ (ds4Inv z) = minkQInv z := by
  have hq : 0 < minkQ z := minkQ_pos_of_mem_pastCone hz
  unfold minkQInv minkQ ds4Inv
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hq.le), mul_pow, ← mul_sub]
  have hne : minkQ z ≠ 0 := hq.ne'
  change (minkQ z)⁻¹ ^ 2 * minkQ z = (minkQ z)⁻¹
  field_simp [hne]

private theorem ds4Inv_ds4Inv {z : Event4} (hz : z ∈ pastCone) : ds4Inv (ds4Inv z) = z := by
  have hq : 0 < minkQ z := minkQ_pos_of_mem_pastCone hz
  change (minkQ (ds4Inv z))⁻¹ • ds4Inv z = z
  rw [minkQ_ds4Inv hz, minkQInv, inv_inv, ds4Inv, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]

private theorem minkQ_sub (u v : Event4) :
    minkQ (u - v) = minkQ u + minkQ v - 2 * minkB u v := by
  unfold minkQ minkB
  simp only [Prod.fst_sub, Prod.snd_sub, norm_sub_sq_real]
  ring

private theorem minkQ_ds4Inv_sub {u v : Event4} (hu : u ∈ pastCone) (hv : v ∈ pastCone) :
    minkQ (ds4Inv u - ds4Inv v) = minkQDiv u v := by
  have hqu : minkQ u ≠ 0 := (minkQ_pos_of_mem_pastCone hu).ne'
  have hqv : minkQ v ≠ 0 := (minkQ_pos_of_mem_pastCone hv).ne'
  rw [minkQ_sub, minkQ_ds4Inv hu, minkQ_ds4Inv hv, minkQInv, minkQInv, minkQDiv, minkQ_sub]
  have hb : minkB (ds4Inv u) (ds4Inv v) = minkB u v / (minkQ u * minkQ v) := by
    unfold minkB ds4Inv
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, inner_smul_right,
      conj_trivial]
    field_simp [hqu, hqv]
  rw [hb]
  field_simp [hqu, hqv]
  ring

private theorem ds4Inv_chronologicalPast_fwd {u v : Event4} (hu : u ∈ pastCone) (hv : v ∈ pastCone)
    (huv : u ∈ chronologicalPast v) : ds4Inv v ∈ chronologicalPast (ds4Inv u) := by
  have hqu : 0 < minkQ u := minkQ_pos_of_mem_pastCone hu
  have hqv : 0 < minkQ v := minkQ_pos_of_mem_pastCone hv
  have hlt : ‖v.2 - u.2‖ < v.1 - u.1 := huv
  have hqvu : 0 < minkQ (v - u) := by
    unfold minkQ
    simp only [Prod.fst_sub, Prod.snd_sub]
    have h0 : 0 ≤ ‖v.2 - u.2‖ := norm_nonneg _
    nlinarith
  have hqinv : 0 < minkQ (ds4Inv u - ds4Inv v) := by
    rw [minkQ_ds4Inv_sub hu hv, minkQDiv]
    have hsym : minkQ (u - v) = minkQ (v - u) := by
      unfold minkQ
      simp only [Prod.fst_sub, Prod.snd_sub, norm_sub_rev]
      ring
    rw [hsym]
    exact div_pos hqvu (mul_pos hqu hqv)
  have htime : (ds4Inv v).1 < (ds4Inv u).1 := by
    change (minkQ v)⁻¹ * v.1 < (minkQ u)⁻¹ * u.1
    rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hqv hqu]
    let w : Event4 := v - u
    have hw1 : 0 < w.1 := by
      have h0 : 0 ≤ ‖v.2 - u.2‖ := norm_nonneg _
      change 0 < v.1 - u.1
      linarith
    have hw2 : ‖w.2‖ < w.1 := hlt
    have hv1 : v.1 < 0 := by
      have h0 : 0 ≤ ‖v.2‖ := norm_nonneg _
      have h : ‖v.2‖ < -v.1 := hv
      linarith
    have hv2 : ‖v.2‖ < -v.1 := hv
    have hu_eq : u = v - w := by simp [w]
    have hqu_eq : minkQ u = minkQ v + minkQ w - 2 * minkB v w := by
      rw [hu_eq, minkQ_sub]
    have hcs : |inner ℝ v.2 w.2| ≤ ‖v.2‖ * ‖w.2‖ := abs_real_inner_le_norm v.2 w.2
    have hinner_lb : -(2 * (-v.1) * (‖v.2‖ * ‖w.2‖)) ≤ -2 * v.1 * inner ℝ v.2 w.2 := by
      have hle : -(‖v.2‖ * ‖w.2‖) ≤ inner ℝ v.2 w.2 := neg_le_of_abs_le hcs
      have hle' : inner ℝ v.2 w.2 ≤ ‖v.2‖ * ‖w.2‖ := (le_abs_self _).trans hcs
      nlinarith
    have hamgm : 2 * (-v.1) * ‖v.2‖ ≤ v.1 ^ 2 + ‖v.2‖ ^ 2 := by
      nlinarith [sq_nonneg (-v.1 - ‖v.2‖)]
    have hstep : 2 * (-v.1) * (‖v.2‖ * ‖w.2‖) ≤ w.1 * (v.1 ^ 2 + ‖v.2‖ ^ 2) := by
      have h0 : 0 ≤ 2 * (-v.1) * ‖v.2‖ := by nlinarith [norm_nonneg v.2]
      have h1 : 2 * (-v.1) * (‖v.2‖ * ‖w.2‖) = (2 * (-v.1) * ‖v.2‖) * ‖w.2‖ := by ring
      rw [h1, mul_comm w.1]
      exact (mul_le_mul_of_nonneg_left hw2.le h0).trans (mul_le_mul_of_nonneg_right hamgm hw1.le)
    have hdiff : u.1 * minkQ v - v.1 * minkQ u =
        (-v.1) * minkQ w + (w.1 * (v.1 ^ 2 + ‖v.2‖ ^ 2) - 2 * v.1 * inner ℝ v.2 w.2) := by
      rw [hqu_eq]
      have hu1 : u.1 = v.1 - w.1 := by simp [w]
      rw [hu1]
      unfold minkQ minkB
      ring
    nlinarith
  have hsq : ‖(ds4Inv u).2 - (ds4Inv v).2‖ ^ 2 < ((ds4Inv u).1 - (ds4Inv v).1) ^ 2 := by
    unfold minkQ at hqinv
    simp only [Prod.fst_sub, Prod.snd_sub] at hqinv
    linarith
  change ‖(ds4Inv u).2 - (ds4Inv v).2‖ < (ds4Inv u).1 - (ds4Inv v).1
  nlinarith [norm_nonneg ((ds4Inv u).2 - (ds4Inv v).2)]

private theorem ds4Inv_image_openInterval {y x : Event4} (hx : x ∈ pastCone)
    (hyx : y ∈ chronologicalPast x) :
    ds4Inv '' openInterval y x = openInterval (ds4Inv x) (ds4Inv y) := by
  have hy : y ∈ pastCone := by
    have h1 : ‖x.2 - y.2‖ < x.1 - y.1 := hyx
    have h2 : ‖x.2‖ < -x.1 := hx
    have htri : ‖y.2‖ ≤ ‖x.2‖ + ‖x.2 - y.2‖ := by
      have := norm_sub_le x.2 (x.2 - y.2)
      simpa using this
    change ‖y.2‖ < -y.1
    linarith
  have hsub : ∀ z ∈ openInterval y x, z ∈ pastCone := by
    intro z hz
    have h1 : ‖x.2 - z.2‖ < x.1 - z.1 := hz.2
    have h2 : ‖x.2‖ < -x.1 := hx
    have htri : ‖z.2‖ ≤ ‖x.2‖ + ‖x.2 - z.2‖ := by
      have := norm_sub_le x.2 (x.2 - z.2)
      simpa using this
    change ‖z.2‖ < -z.1
    linarith
  have hsub_inv : ∀ w ∈ openInterval (ds4Inv x) (ds4Inv y), w ∈ pastCone := by
    intro w hw
    have h1 : ‖(ds4Inv y).2 - w.2‖ < (ds4Inv y).1 - w.1 := hw.2
    have h2 : ‖(ds4Inv y).2‖ < -(ds4Inv y).1 := ds4Inv_mem_pastCone hy
    have htri : ‖w.2‖ ≤ ‖(ds4Inv y).2‖ + ‖(ds4Inv y).2 - w.2‖ := by
      have := norm_sub_le (ds4Inv y).2 ((ds4Inv y).2 - w.2)
      simpa using this
    change ‖w.2‖ < -w.1
    linarith
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzp := hsub z hz
    exact ⟨ds4Inv_chronologicalPast_fwd hzp hx hz.2, ds4Inv_chronologicalPast_fwd hy hzp hz.1⟩
  · intro hw
    have hwp := hsub_inv w hw
    refine ⟨ds4Inv w, ⟨?_, ?_⟩, ds4Inv_ds4Inv hwp⟩
    · have h := ds4Inv_chronologicalPast_fwd hwp (ds4Inv_mem_pastCone hy) hw.2
      rw [ds4Inv_ds4Inv hy] at h
      exact h
    · have h := ds4Inv_chronologicalPast_fwd (ds4Inv_mem_pastCone hx) hwp hw.1
      rw [ds4Inv_ds4Inv hx] at h
      exact h

private def ds4InvRefl (z : Event4) : Event4 →L[ℝ] Event4 :=
  ContinuousLinearMap.id ℝ Event4 -
    (((2 / minkQ z : ℝ) •
      ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight z.1 -
        (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))).smulRight z)

private def ds4InvReflCoeff (z h : Event4) : ℝ := 2 * minkB z h / minkQ z

private theorem ds4InvRefl_apply (z h : Event4) :
    ds4InvRefl z h = h - ds4InvReflCoeff z h • z := by
  simp only [ds4InvRefl, ds4InvReflCoeff, minkB]
  change h - ((2 / minkQ z) * (h.1 * z.1 - inner ℝ z.2 h.2)) • z = _
  congr 1
  congr 1
  ring

private theorem ds4InvRefl_comp_self {z : Event4} (hz : z ∈ pastCone) :
    (ds4InvRefl z).toLinearMap.comp (ds4InvRefl z).toLinearMap = LinearMap.id := by
  have hq : minkQ z ≠ 0 := (minkQ_pos_of_mem_pastCone hz).ne'
  refine LinearMap.ext fun h => Prod.ext ?_ ?_
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ds4InvRefl_apply, ds4InvReflCoeff,
      LinearMap.id_apply, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, minkB, Prod.snd_sub,
      Prod.smul_snd, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    unfold minkQ at hq ⊢
    field_simp [hq]
    ring
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ds4InvRefl_apply, ds4InvReflCoeff,
      LinearMap.id_apply, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, minkB, Prod.snd_sub,
      Prod.smul_snd, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoeff : 2 * (z.1 * (h.1 - 2 * (z.1 * h.1 - inner ℝ z.2 h.2) / minkQ z * z.1) -
        (inner ℝ z.2 h.2 - 2 * (z.1 * h.1 - inner ℝ z.2 h.2) / minkQ z * ‖z.2‖ ^ 2)) / minkQ z =
        -(2 * (z.1 * h.1 - inner ℝ z.2 h.2) / minkQ z) := by
      unfold minkQ at hq ⊢
      field_simp [hq]
      ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem hasFDerivAt_ds4Inv {z : Event4} (hz : z ∈ pastCone) :
    HasFDerivAt ds4Inv (minkQInv z • ds4InvRefl z) z := by
  have hq : minkQ z ≠ 0 := (minkQ_pos_of_mem_pastCone hz).ne'
  have h1 : HasFDerivAt (fun w : Event4 => w.1 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ Space3) z := by
    have hp := (hasDerivAt_pow 2 z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt
    refine hp.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    change h.1 • ((2 : ℕ) * z.1 ^ (2 - 1)) = (2 * z.1) * h.1
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  have h2 : HasFDerivAt (fun w : Event4 => ‖w.2‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) z := by
    have hi := ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt (x := z)).inner ℝ
      ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt (x := z))
    have hfun : (fun w : Event4 => inner ℝ (ContinuousLinearMap.snd ℝ ℝ Space3 w)
        (ContinuousLinearMap.snd ℝ ℝ Space3 w)) = fun w : Event4 => ‖w.2‖ ^ 2 := by
      funext w
      exact real_inner_self_eq_norm_sq w.2
    rw [hfun] at hi
    refine hi.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    change inner ℝ z.2 h.2 + inner ℝ h.2 z.2 = 2 * inner ℝ z.2 h.2
    rw [real_inner_comm h.2 z.2]
    ring
  have hq_deriv : HasFDerivAt minkQ
      ((2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight z.1 -
        (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) z := by
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    change (2 * z.1) * h.1 - 2 * inner ℝ z.2 h.2 = 2 * (h.1 * z.1 - inner ℝ z.2 h.2)
    ring
  have hinv_deriv := (hasDerivAt_inv hq).hasFDerivAt.comp z hq_deriv
  have hsmul := hinv_deriv.smul (hasFDerivAt_id z)
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  change (minkQ z)⁻¹ • h +
      ((2 * (h.1 * z.1 - inner ℝ z.2 h.2)) • (-(minkQ z ^ 2)⁻¹)) • z =
      (minkQ z)⁻¹ • ds4InvRefl z h
  rw [ds4InvRefl_apply, ds4InvReflCoeff, smul_sub, smul_smul,
    sub_eq_add_neg ((minkQ z)⁻¹ • h), ← neg_smul]
  congr 1
  congr 1
  simp only [smul_eq_mul, minkB]
  field_simp [hq]

private theorem abs_det_ds4Inv {z : Event4} (hz : z ∈ pastCone) :
    |LinearMap.det (minkQInv z • ds4InvRefl z).toLinearMap| = minkQInv z ^ 4 := by
  have hq : 0 < minkQ z := minkQ_pos_of_mem_pastCone hz
  have hsq : (LinearMap.det (ds4InvRefl z).toLinearMap) ^ 2 = 1 := by
    have h := congrArg LinearMap.det (ds4InvRefl_comp_self hz)
    rw [LinearMap.det_comp, LinearMap.det_id] at h
    nlinarith
  have habs : |LinearMap.det (ds4InvRefl z).toLinearMap| = 1 := by
    have h1 : |LinearMap.det (ds4InvRefl z).toLinearMap| ^ 2 = 1 := by rw [sq_abs, hsq]
    nlinarith [abs_nonneg (LinearMap.det (ds4InvRefl z).toLinearMap)]
  change |LinearMap.det ((minkQ z)⁻¹ • (ds4InvRefl z).toLinearMap)| = (minkQ z)⁻¹ ^ 4
  rw [LinearMap.det_smul, abs_mul, habs, mul_one]
  have hdim : Module.finrank ℝ Event4 = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  rw [hdim, abs_of_pos (pow_pos (inv_pos.mpr hq) 4)]

private theorem deSitter4Measure_ds4Inv_openInterval {y x : Event4} (hx : x ∈ pastCone)
    (hyx : y ∈ chronologicalPast x) :
    deSitter4Measure 1 (openInterval (ds4Inv x) (ds4Inv y)) =
      deSitter4Measure 1 (openInterval y x) := by
  have hsub : openInterval y x ⊆ pastCone := by
    intro z hz
    have h1 : ‖x.2 - z.2‖ < x.1 - z.1 := hz.2
    have h2 : ‖x.2‖ < -x.1 := hx
    have htri : ‖z.2‖ ≤ ‖x.2‖ + ‖x.2 - z.2‖ := by
      have := norm_sub_le x.2 (x.2 - z.2)
      simpa using this
    change ‖z.2‖ < -z.1
    linarith
  have hinj : Set.InjOn ds4Inv (openInterval y x) := by
    intro u hu v hv huv
    have h := congrArg ds4Inv huv
    rwa [ds4Inv_ds4Inv (hsub hu), ds4Inv_ds4Inv (hsub hv)] at h
  have := volume_event_isAddHaar
  have hS := (isOpen_openInterval y x).measurableSet
  have hS' := (isOpen_openInterval (ds4Inv x) (ds4Inv y)).measurableSet
  rw [deSitter4Measure, withDensity_apply _ hS', withDensity_apply _ hS,
    ← ds4Inv_image_openInterval hx hyx]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z hz => (hasFDerivAt_ds4Inv (hsub hz)).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hS fun z hz => ?_
  have hzp := hsub hz
  have hq : 0 < minkQ z := minkQ_pos_of_mem_pastCone hzp
  have hz1 : z.1 ≠ 0 := by
    have : ‖z.2‖ < -z.1 := hzp
    linarith [norm_nonneg z.2]
  rw [ContinuousLinearMap.det, abs_det_ds4Inv hzp, minkQInv,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hq.le) 4)]
  congr 1
  simp only [ds4Inv, Prod.smul_fst, smul_eq_mul, one_mul, mul_pow]
  field_simp [hq.ne', hz1]

private theorem deSitter4Measure_upright_unit {T : ℝ} (hT : 0 < T) :
    (deSitter4Measure 1 (openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)))).toReal =
      deSitter4DiamondVolume 1 ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)) := by
  let y0 : Event4 := ((-1 - T : ℝ), (0 : Space3))
  let x0 : Event4 := ((-1 : ℝ), (0 : Space3))
  have hopen := isOpen_openInterval y0 x0
  have hslice : ∀ t : ℝ,
      volume ((fun z : Space3 => (t, z)) ⁻¹' openInterval y0 x0) =
        ENNReal.ofReal (if t ∈ Set.Ioo (-1 - T) (-1) then
          (4 * Real.pi / 3) * (min (t + 1 + T) (-1 - t)) ^ 3 else 0) := by
    intro t
    by_cases ht : t ∈ Set.Ioo (-1 - T) (-1)
    · rw [ite_eq_left ht]
      have hset : (fun z : Space3 => (t, z)) ⁻¹' openInterval y0 x0 =
          Metric.ball (0 : Space3) (min (t + 1 + T) (-1 - t)) := by
        ext z
        simp only [openInterval, y0, x0, mem_preimage, mem_ofPred_eq, sub_zero, zero_sub, norm_neg,
          Metric.mem_ball, dist_zero_right, lt_min_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hr : 0 ≤ min (t + 1 + T) (-1 - t) := le_min (by linarith [ht.1]) (by linarith [ht.2])
      rw [hset, EuclideanSpace.volume_ball_fin_three,
        ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
      congr 1
      ring
    · rw [ite_eq_right ht, ENNReal.ofReal_zero]
      have hemp : (fun z : Space3 => (t, z)) ⁻¹' openInterval y0 x0 = ∅ := by
        ext z
        simp only [openInterval, y0, x0, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        have h0' : 0 ≤ ‖z - 0‖ := norm_nonneg _
        have h0'' : 0 ≤ ‖(0 : Space3) - z‖ := norm_nonneg _
        exact ht ⟨by linarith, by linarith⟩
      rw [hemp, measure_empty]
  have hmeas_l : deSitter4Measure 1 (openInterval y0 x0) =
      ∫⁻ t in Set.Ioo (-1 - T) (-1),
        ENNReal.ofReal ((t ^ 4)⁻¹ * ((4 * Real.pi / 3) * (min (t + 1 + T) (-1 - t)) ^ 3)) := by
    rw [deSitter4Measure, withDensity_apply _ hopen.measurableSet,
      Measure.volume_eq_prod,
      ← lintegral_indicator hopen.measurableSet,
      lintegral_prod]
    swap
    · exact (Measurable.ennreal_ofReal (by fun_prop)).indicator hopen.measurableSet |>.aemeasurable
    have hinner : ∀ t : ℝ,
        (∫⁻ z : Space3, (openInterval y0 x0).indicator
          (fun w : Event4 => ENNReal.ofReal ((1 * w.1) ^ 4)⁻¹) (t, z)) =
        (Set.Ioo (-1 - T) (-1)).indicator
          (fun t => ENNReal.ofReal ((t ^ 4)⁻¹ *
            ((4 * Real.pi / 3) * (min (t + 1 + T) (-1 - t)) ^ 3))) t := by
      intro t
      have hconst : (fun z : Space3 => (openInterval y0 x0).indicator
          (fun w : Event4 => ENNReal.ofReal ((1 * w.1) ^ 4)⁻¹) (t, z)) =
          ((fun z : Space3 => (t, z)) ⁻¹' openInterval y0 x0).indicator
            (fun _ => ENNReal.ofReal (t ^ 4)⁻¹) := by
        funext z
        by_cases hz : (t, z) ∈ openInterval y0 x0
        · simp [hz]
        · simp [hz]
      have hpre_meas : MeasurableSet ((fun z : Space3 => (t, z)) ⁻¹' openInterval y0 x0) :=
        (hopen.preimage (continuous_const.prodMk continuous_id)).measurableSet
      rw [hconst, lintegral_indicator hpre_meas, setLIntegral_const, hslice t]
      by_cases ht : t ∈ Set.Ioo (-1 - T) (-1)
      · rw [ite_eq_left ht, indicator_of_mem ht, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      · rw [ite_eq_right ht, indicator_of_notMem ht, ENNReal.ofReal_zero, mul_zero]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ioo]
  let f : ℝ → ℝ := fun t => (t ^ 4)⁻¹ * ((4 * Real.pi / 3) * (min (t + 1 + T) (-1 - t)) ^ 3)
  have hf_cont : ContinuousOn f (Set.Icc (-1 - T) (-1)) := by
    have hne : ∀ t ∈ Set.Icc (-1 - T) (-1), t ^ 4 ≠ 0 := fun t ht =>
      pow_ne_zero 4 (by linarith [ht.2])
    have hmin_cont : Continuous fun t : ℝ => min (t + 1 + T) (-1 - t) :=
      (by fun_prop : Continuous fun t : ℝ => t + 1 + T).min (by fun_prop)
    exact (ContinuousOn.inv₀ (by fun_prop) hne).mul
      (continuousOn_const.mul (hmin_cont.continuousOn.pow 3))
  have hf_nn : ∀ t ∈ Set.Ioo (-1 - T) (-1), 0 ≤ f t := fun t ht => by
    have hr : 0 ≤ min (t + 1 + T) (-1 - t) := le_min (by linarith [ht.1]) (by linarith [ht.2])
    unfold f
    positivity
  have hf_int : IntegrableOn f (Set.Ioo (-1 - T) (-1)) volume :=
    (hf_cont.integrableOn_Icc (μ := (volume : Measure ℝ))).mono_set Ioo_subset_Icc_self
  have htoReal : (deSitter4Measure 1 (openInterval y0 x0)).toReal =
      ∫ t in (-1 - T)..(-1), f t := by
    rw [hmeas_l, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hf_nn),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
  rw [htoReal]
  let a : ℝ := 1 + T
  let m : ℝ := 1 + T / 2
  have ha : 1 < a := by simp only [a]; linarith
  have hm : 1 < m := by simp only [m]; linarith
  have hm_lt_a : m < a := by simp only [a, m]; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
    (a := -1 - T) (b := -m) (c := -1)
    ((hf_cont.mono (Set.Icc_subset_Icc_right (by linarith [hm]))).intervalIntegrable_of_Icc
      (μ := (volume : Measure ℝ)) (by simp only [m]; linarith))
    ((hf_cont.mono (Set.Icc_subset_Icc_left (by linarith [hm]))).intervalIntegrable_of_Icc
      (μ := (volume : Measure ℝ)) (by simp only [m]; linarith))
  rw [← hsplit]
  let g1 : ℝ → ℝ := fun t => (t ^ 4)⁻¹ * ((4 * Real.pi / 3) * (t + a) ^ 3)
  let g2 : ℝ → ℝ := fun t => (t ^ 4)⁻¹ * ((4 * Real.pi / 3) * (-1 - t) ^ 3)
  have h1_eq : ∫ t in (-1 - T)..(-m), f t = ∫ t in (-1 - T)..(-m), g1 t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by simp only [m]; linarith)] at ht
    have hmin : min (t + 1 + T) (-1 - t) = t + a := by
      rw [min_eq_left (by simp only [m] at ht; linarith [ht.2])]
      simp only [a]; ring
    simp only [f, g1, hmin]
  have h2_eq : ∫ t in (-m)..(-1), f t = ∫ t in (-m)..(-1), g2 t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by simp only [m]; linarith)] at ht
    have hmin : min (t + 1 + T) (-1 - t) = -1 - t :=
      min_eq_right (by simp only [m] at ht; linarith [ht.1])
    simp only [f, g2, hmin]
  rw [h1_eq, h2_eq]
  let F1 : ℝ → ℝ := fun t =>
    (4 * Real.pi / 3) * (Real.log (-t) - 3 * a / t - 3 * a ^ 2 / (2 * t ^ 2) - a ^ 3 / (3 * t ^ 3))
  let F2 : ℝ → ℝ := fun t =>
    (4 * Real.pi / 3) * (-Real.log (-t) + 3 / t + 3 / (2 * t ^ 2) + 1 / (3 * t ^ 3))
  have hF1 : ∀ t ∈ Set.uIcc (-1 - T) (-m), HasDerivAt F1 (g1 t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by simp only [m]; linarith)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.2]
    have hlog : HasDerivAt (fun s => Real.log (-s)) (t⁻¹) t := by
      have := (Real.hasDerivAt_log (neg_ne_zero.mpr ht0)).comp t (hasDerivAt_id t).neg
      exact this.congr_deriv (by field_simp [ht0])
    have hd1 : HasDerivAt (fun s => 3 * a / s) (-(3 * a) / t ^ 2) t := by
      have := (hasDerivAt_inv ht0).const_mul (3 * a)
      simpa only [div_eq_mul_inv] using this.congr_deriv (by field_simp [ht0])
    have hd2 : HasDerivAt (fun s => 3 * a ^ 2 / (2 * s ^ 2)) (-(3 * a ^ 2) / t ^ 3) t := by
      have hpow : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul 2)
        exact this.congr_deriv (by ring)
      exact ((hasDerivAt_const t (3 * a ^ 2)).div hpow
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0))).congr_deriv (by field_simp [ht0]; ring)
    have hd3 : HasDerivAt (fun s => a ^ 3 / (3 * s ^ 3)) (-(a ^ 3) / t ^ 4) t := by
      have hpow : HasDerivAt (fun s : ℝ => 3 * s ^ 3) (9 * t ^ 2) t := by
        have := ((hasDerivAt_pow 3 t).const_mul 3)
        exact this.congr_deriv (by ring)
      exact ((hasDerivAt_const t (a ^ 3)).div hpow
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht0))).congr_deriv (by field_simp [ht0]; ring)
    have hall := (((hlog.sub hd1).sub hd2).sub hd3).const_mul (4 * Real.pi / 3)
    exact hall.congr_deriv (by unfold g1; field_simp [ht0]; ring)
  have hF2 : ∀ t ∈ Set.uIcc (-m) (-1), HasDerivAt F2 (g2 t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by simp only [m]; linarith)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.2]
    have hlog : HasDerivAt (fun s => -Real.log (-s)) (-(t⁻¹)) t := by
      have := ((Real.hasDerivAt_log (neg_ne_zero.mpr ht0)).comp t (hasDerivAt_id t).neg).neg
      exact this.congr_deriv (by field_simp [ht0])
    have hd1 : HasDerivAt (fun s => 3 / s) (-3 / t ^ 2) t := by
      have := (hasDerivAt_inv ht0).const_mul (3 : ℝ)
      simpa only [div_eq_mul_inv] using this.congr_deriv (by field_simp [ht0])
    have hd2 : HasDerivAt (fun s => 3 / (2 * s ^ 2)) (-3 / t ^ 3) t := by
      have hpow : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul 2)
        exact this.congr_deriv (by ring)
      exact ((hasDerivAt_const t (3 : ℝ)).div hpow
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0))).congr_deriv (by field_simp [ht0]; ring)
    have hd3 : HasDerivAt (fun s => 1 / (3 * s ^ 3)) (-1 / t ^ 4) t := by
      have hpow : HasDerivAt (fun s : ℝ => 3 * s ^ 3) (9 * t ^ 2) t := by
        have := ((hasDerivAt_pow 3 t).const_mul 3)
        exact this.congr_deriv (by ring)
      exact ((hasDerivAt_const t (1 : ℝ)).div hpow
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht0))).congr_deriv (by field_simp [ht0]; ring)
    have hall := (((hlog.add hd1).add hd2).add hd3).const_mul (4 * Real.pi / 3)
    exact hall.congr_deriv (by unfold g2; field_simp [ht0]; ring)
  have hg1_int : IntervalIntegrable g1 volume (-1 - T) (-m) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by simp only [m]; linarith)]
    exact (ContinuousOn.inv₀ (by fun_prop) fun t ht => pow_ne_zero 4 (by linarith [ht.2])).mul
      (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow 3))
  have hg2_int : IntervalIntegrable g2 volume (-m) (-1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by simp only [m]; linarith)]
    exact (ContinuousOn.inv₀ (by fun_prop) fun t ht => pow_ne_zero 4 (by linarith [ht.2])).mul
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 3))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1 hg1_int,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 hg2_int]
  unfold deSitter4DiamondVolume
  simp only [sub_zero, norm_zero, sq, mul_zero, one_pow, mul_one]
  have h1T_ne : 1 + T ≠ 0 := by linarith
  have h1Tn_ne : -1 - T ≠ 0 := by linarith
  have hsig : 1 + ((-1 : ℝ) - (-1 - T)) * ((-1 : ℝ) - (-1 - T)) / (4 * (-1 - T) * (-1)) =
      m ^ 2 / a := by
    simp only [a, m]
    field_simp [h1T_ne, h1Tn_ne]
    ring
  have hlog_eq : Real.log (m ^ 2 / a) = 2 * Real.log m - Real.log a := by
    rw [Real.log_div (pow_ne_zero 2 (by linarith)) (by linarith), Real.log_pow]
    push_cast
    ring
  have ha_eq : -(-1 - T) = a := by simp only [a]; ring
  have hneg1 : -(-1 : ℝ) = 1 := by norm_num
  have hnegm : -(-m) = m := neg_neg m
  simp only [F1, F2, ha_eq, hneg1, hnegm, Real.log_one]
  rw [hsig, hlog_eq]
  have ha0 : a ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  have h1T : -1 - T = -a := by simp only [a]; ring
  rw [h1T]
  have hrat :
      (3 * a / m - 3 * a ^ 2 / (2 * m ^ 2) + a ^ 3 / (3 * m ^ 3)) -
      (-3 * a / (-a) - 3 * a ^ 2 / (2 * (-a) ^ 2) - a ^ 3 / (3 * (-a) ^ 3)) +
      (3 / (-1 : ℝ) + 3 / (2 * (-1 : ℝ) ^ 2) + 1 / (3 * (-1 : ℝ) ^ 3)) -
      (3 / (-m) + 3 / (2 * (-m) ^ 2) + 1 / (3 * (-m) ^ 3)) =
      -(((-1 : ℝ) - -a) * ((-1 : ℝ) - -a) / (4 * -a * -1) / (m ^ 2 / a)) := by
    have hm_eq : m = (a + 1) / 2 := by simp only [a, m]; ring
    rw [hm_eq]
    have ha1 : a + 1 ≠ 0 := by linarith
    field_simp [ha0, ha1]
    ring
  have hneg_simp1 : -(3 * a / (-m)) = 3 * a / m := by ring
  have hneg_simp2 : -(3 * a ^ 2 / (2 * (-m) ^ 2)) = -(3 * a ^ 2 / (2 * m ^ 2)) := by ring
  have hneg_simp3 : -(a ^ 3 / (3 * (-m) ^ 3)) = a ^ 3 / (3 * m ^ 3) := by ring
  linear_combination (4 * Real.pi / 3) * (hrat + hneg_simp1 + hneg_simp2 + hneg_simp3)

theorem deSitter4Measure_openInterval_eq {H : ℝ} (hH : 0 < H) {y x : Event4}
    (hx : x.1 < 0) (hyx : y ∈ chronologicalPast x) :
    (deSitter4Measure H (openInterval y x)).toReal = deSitter4DiamondVolume H y x := by
  have hscale_H := deSitter4Measure_openInterval_const_H hH y x
  rw [hscale_H, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hH.le 4))]
  have hvol_H : deSitter4DiamondVolume H y x = (H ^ 4)⁻¹ * deSitter4DiamondVolume 1 y x := by
    unfold deSitter4DiamondVolume
    field_simp [hH.ne']
  rw [hvol_H]
  congr 1
  let lam : ℝ := -x.1
  have hlam : 0 < lam := neg_pos.mpr hx
  let T : ℝ := (x.1 - y.1) / lam
  let dvec : Space3 := lam⁻¹ • (y.2 - x.2)
  have hyx_lt : ‖x.2 - y.2‖ < x.1 - y.1 := hyx
  have hT_pos : 0 < T := div_pos (by linarith [norm_nonneg (x.2 - y.2)]) hlam
  have hd_lt : ‖dvec‖ < T := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), norm_sub_rev,
      inv_mul_eq_div]
    exact div_lt_div_of_pos_right hyx_lt hlam
  let y1 : Event4 := (-1 - T, dvec)
  let x1 : Event4 := (-1, 0)
  have hmap_y : ds4ScaleTranslate lam x.2 y1 = y := by
    refine Prod.ext ?_ ?_
    · change lam * (-1 - (x.1 - y.1) / lam) = y.1
      field_simp [hlam.ne']
      simp only [lam]; ring
    · change x.2 + lam • (lam⁻¹ • (y.2 - x.2)) = y.2
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hmap_x : ds4ScaleTranslate lam x.2 x1 = x := by
    refine Prod.ext ?_ ?_
    · change lam * (-1) = x.1
      simp only [lam]; ring
    · change x.2 + lam • (0 : Space3) = x.2
      simp
  have hmeas_red : deSitter4Measure 1 (openInterval y x) =
      deSitter4Measure 1 (openInterval y1 x1) := by
    have himg : ds4ScaleTranslate lam x.2 '' openInterval y1 x1 = openInterval y x := by
      rw [ds4ScaleTranslate_image_openInterval hlam x.2 y1 x1, hmap_y, hmap_x]
    rw [← himg]
    exact deSitter4Measure_scaleTranslate_image hlam x.2 (isOpen_openInterval y1 x1).measurableSet
  have hvol_red : deSitter4DiamondVolume 1 y x = deSitter4DiamondVolume 1 y1 x1 := by
    unfold deSitter4DiamondVolume
    have hsig : ((x.1 - y.1) ^ 2 - ‖x.2 - y.2‖ ^ 2) / (4 * y.1 * x.1) =
        ((x1.1 - y1.1) ^ 2 - ‖x1.2 - y1.2‖ ^ 2) / (4 * y1.1 * x1.1) := by
      have hy1_eq : y.1 = -lam * (1 + T) := by
        simp only [T, lam]
        field_simp [hx.ne]
        ring
      have hx1_eq : x.1 = -lam := by simp only [lam]; ring
      have hxy_eq : x.1 - y.1 = lam * T := by
        simp only [T]
        field_simp [hlam.ne']
      have hnorm_eq : ‖y.2 - x.2‖ = ‖x.2 - y.2‖ := norm_sub_rev _ _
      simp only [x1, y1, zero_sub, norm_neg, dvec, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), hnorm_eq]
      rw [hxy_eq, hy1_eq, hx1_eq]
      have hy1_pos : 1 + T ≠ 0 := by linarith
      have hy1_neg : -1 - T ≠ 0 := by linarith
      field_simp [hlam.ne', hy1_pos, hy1_neg]
      ring
    rw [hsig]
  rw [hmeas_red, hvol_red]
  by_cases hd0 : dvec = 0
  · simp only [y1, x1, hd0]
    exact deSitter4Measure_upright_unit hT_pos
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
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc_pos
    have hr_sq : r ^ 2 = B ^ 2 - 4 * d ^ 2 := by
      have hsq := Real.sq_sqrt hdisc_pos.le
      change r ^ 2 = _ at hsq
      rw [hsq]
      simp only [B]
      ring
    have hB_gt : 2 * d < B := by
      have h1 : 0 < T - d := sub_pos.mpr hd_lt
      simp only [B]
      nlinarith
    have hr_lt_B : r < B := by nlinarith
    let α : ℝ := (B - r) / (2 * d)
    have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
    have hα_lt_one : α < 1 := by
      rw [div_lt_one (by linarith)]
      have h1 : (B - 2 * d) ^ 2 < r ^ 2 := by
        rw [hr_sq]
        nlinarith
      nlinarith
    have hquad : d * α ^ 2 - B * α + d = 0 := by
      simp only [α]
      field_simp [hd_pos.ne']
      linarith [hr_sq]
    let avec : Space3 := (α / d) • dvec
    have havec_norm : ‖avec‖ = α := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα_pos.le hd_pos.le),
        div_mul_cancel₀ _ hd_pos.ne']
    let y2 : Event4 := ds4ScaleTranslate 1 avec y1
    let x2 : Event4 := ds4ScaleTranslate 1 avec x1
    have hmeas_tr : deSitter4Measure 1 (openInterval y1 x1) =
        deSitter4Measure 1 (openInterval y2 x2) := by
      rw [← ds4ScaleTranslate_image_openInterval one_pos avec y1 x1]
      exact (deSitter4Measure_scaleTranslate_image one_pos avec
        (isOpen_openInterval y1 x1).measurableSet).symm
    have hx2_cone : x2 ∈ pastCone := by
      change ‖avec + (1 : ℝ) • (0 : Space3)‖ < -(1 * (-1 : ℝ))
      simp only [smul_zero, add_zero, havec_norm]
      linarith
    have hy2x2 : y2 ∈ chronologicalPast x2 := by
      change ‖(avec + (1 : ℝ) • (0 : Space3)) - (avec + (1 : ℝ) • dvec)‖ <
        1 * (-1 : ℝ) - 1 * (-1 - T)
      simp only [one_smul, add_sub_add_left_eq_sub, zero_sub, norm_neg]
      linarith [hd_lt]
    have hmeas_inv : deSitter4Measure 1 (openInterval y2 x2) =
        deSitter4Measure 1 (openInterval (ds4Inv x2) (ds4Inv y2)) :=
      (deSitter4Measure_ds4Inv_openInterval hx2_cone hy2x2).symm
    have hqx2 : minkQ x2 = 1 - α ^ 2 := by
      unfold minkQ x2 ds4ScaleTranslate x1
      simp only [one_mul, smul_zero, add_zero, havec_norm]
      ring
    have hqy2 : minkQ y2 = (1 + T) ^ 2 - (d + α) ^ 2 := by
      unfold minkQ y2 ds4ScaleTranslate y1
      simp only [one_mul, one_smul, avec]
      have hvec : (α / d) • dvec + dvec = ((d + α) / d) • dvec := by
        rw [show (α / d) • dvec + dvec = (α / d) • dvec + (1 : ℝ) • dvec by rw [one_smul],
          ← add_smul]
        congr 1
        field_simp [hd_pos.ne']
        ring
      rw [hvec, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hd_pos.le),
        div_mul_cancel₀ _ hd_pos.ne']
      ring
    have hqx2_pos : 0 < 1 - α ^ 2 := by nlinarith
    have hqy2_pos : 0 < (1 + T) ^ 2 - (d + α) ^ 2 := by
      rw [← hqy2]
      have hy2_cone : y2 ∈ pastCone := by
        have htri : ‖y2.2‖ ≤ ‖x2.2‖ + ‖x2.2 - y2.2‖ := by
          have := norm_sub_le x2.2 (x2.2 - y2.2)
          simpa using this
        have hx2c : ‖x2.2‖ < -x2.1 := hx2_cone
        have hlt : ‖x2.2 - y2.2‖ < x2.1 - y2.1 := hy2x2
        change ‖y2.2‖ < -y2.1
        linarith
      exact minkQ_pos_of_mem_pastCone hy2_cone
    have hsame_space : (ds4Inv x2).2 = (ds4Inv y2).2 := by
      change (minkQ x2)⁻¹ • (avec + (1 : ℝ) • (0 : Space3)) =
        (minkQ y2)⁻¹ • (avec + (1 : ℝ) • dvec)
      rw [hqx2, hqy2, smul_zero, add_zero, one_smul]
      have hvec : avec + dvec = ((d + α) / d) • dvec := by
        simp only [avec]
        rw [show (α / d) • dvec + dvec = (α / d) • dvec + (1 : ℝ) • dvec by rw [one_smul],
          ← add_smul]
        congr 1
        field_simp [hd_pos.ne']
        ring
      rw [hvec]
      change (1 - α ^ 2)⁻¹ • ((α / d) • dvec) =
        ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ • (((d + α) / d) • dvec)
      have hrel : α * ((1 + T) ^ 2 - (d + α) ^ 2) = (d + α) * (1 - α ^ 2) := by
        have hq' : d * α ^ 2 - (T ^ 2 + 2 * T - d ^ 2) * α + d = 0 := hquad
        linear_combination -hq'
      have h1 : (1 - α ^ 2)⁻¹ * (α / d) = ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ * ((d + α) / d) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_comm (1 - α ^ 2)⁻¹, mul_comm ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹,
          ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_eq_div_iff hqx2_pos.ne' hqy2_pos.ne']
        exact hrel
      rw [smul_smul (1 - α ^ 2)⁻¹ (α / d) dvec,
        smul_smul ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ ((d + α) / d) dvec]
      exact congrArg (fun c : ℝ => c • dvec) h1
    let y3 := ds4Inv x2
    let x3 := ds4Inv y2
    have hx3_cone : x3 ∈ pastCone := by
      have hy2_cone : y2 ∈ pastCone := by
        have htri : ‖y2.2‖ ≤ ‖x2.2‖ + ‖x2.2 - y2.2‖ := by
          have := norm_sub_le x2.2 (x2.2 - y2.2)
          simpa using this
        have hx2c : ‖x2.2‖ < -x2.1 := hx2_cone
        have hlt : ‖x2.2 - y2.2‖ < x2.1 - y2.1 := hy2x2
        change ‖y2.2‖ < -y2.1
        linarith
      exact ds4Inv_mem_pastCone hy2_cone
    have hy3x3 : y3 ∈ chronologicalPast x3 := by
      have hy2_cone : y2 ∈ pastCone := by
        have htri : ‖y2.2‖ ≤ ‖x2.2‖ + ‖x2.2 - y2.2‖ := by
          have := norm_sub_le x2.2 (x2.2 - y2.2)
          simpa using this
        have hx2c : ‖x2.2‖ < -x2.1 := hx2_cone
        have hlt : ‖x2.2 - y2.2‖ < x2.1 - y2.1 := hy2x2
        change ‖y2.2‖ < -y2.1
        linarith
      exact ds4Inv_chronologicalPast_fwd hy2_cone hx2_cone hy2x2
    have hx3_neg : x3.1 < 0 := by
      have : ‖x3.2‖ < -x3.1 := hx3_cone
      linarith [norm_nonneg x3.2]
    let lam3 : ℝ := -x3.1
    have hlam3 : 0 < lam3 := neg_pos.mpr hx3_neg
    let T3 : ℝ := (x3.1 - y3.1) / lam3
    have hy3x3_lt : ‖x3.2 - y3.2‖ < x3.1 - y3.1 := hy3x3
    have hT3_pos : 0 < T3 := div_pos (by linarith [norm_nonneg (x3.2 - y3.2)]) hlam3
    have hmap3_y : ds4ScaleTranslate lam3 x3.2 ((-1 - T3 : ℝ), (0 : Space3)) = y3 := by
      refine Prod.ext ?_ ?_
      · change lam3 * (-1 - (x3.1 - y3.1) / lam3) = y3.1
        field_simp [hlam3.ne']
        simp only [lam3]; ring
      · change x3.2 + lam3 • (0 : Space3) = y3.2
        simp [hsame_space, x3, y3]
    have hmap3_x : ds4ScaleTranslate lam3 x3.2 ((-1 : ℝ), (0 : Space3)) = x3 := by
      refine Prod.ext ?_ ?_
      · change lam3 * (-1) = x3.1
        simp only [lam3]; ring
      · change x3.2 + lam3 • (0 : Space3) = x3.2
        simp
    have hmeas_up : deSitter4Measure 1 (openInterval y3 x3) =
        deSitter4Measure 1
          (openInterval ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3))) := by
      have himg : ds4ScaleTranslate lam3 x3.2 ''
          openInterval ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)) =
          openInterval y3 x3 := by
        rw [ds4ScaleTranslate_image_openInterval hlam3 x3.2, hmap3_y, hmap3_x]
      rw [← himg]
      exact deSitter4Measure_scaleTranslate_image hlam3 x3.2
        (isOpen_openInterval _ _).measurableSet
    rw [hmeas_tr, hmeas_inv, hmeas_up, deSitter4Measure_upright_unit hT3_pos]
    unfold deSitter4DiamondVolume
    have hsig_eq : (((-1 : ℝ) - (-1 - T3)) ^ 2 - ‖(0 : Space3) - 0‖ ^ 2) /
        (4 * (-1 - T3) * (-1)) =
        ((x1.1 - y1.1) ^ 2 - ‖x1.2 - y1.2‖ ^ 2) / (4 * y1.1 * x1.1) := by
      have h1 : (((-1 : ℝ) - (-1 - T3)) ^ 2 - ‖(0 : Space3) - 0‖ ^ 2) /
          (4 * (-1 - T3) * (-1)) = minkQ (x3 - y3) / (4 * y3.1 * x3.1) := by
        unfold minkQ
        simp only [Prod.fst_sub, Prod.snd_sub, norm_zero, hsame_space, sub_self, x3, y3]
        have hy3_eq : y3.1 = -lam3 * (1 + T3) := by
          simp only [T3, lam3]
          field_simp [hx3_neg.ne]
          ring
        have hx3_eq : x3.1 = -lam3 := by simp only [lam3]; ring
        have hxy3 : x3.1 - y3.1 = lam3 * T3 := by
          simp only [T3]
          field_simp [hlam3.ne']
        have h1T3 : 1 + T3 ≠ 0 := by linarith
        have h1T3' : -1 - T3 ≠ 0 := by linarith
        rw [hxy3, hy3_eq, hx3_eq]
        field_simp [hlam3.ne', h1T3, h1T3']
        ring
      have h2 : minkQ (x3 - y3) / (4 * y3.1 * x3.1) = minkQ (y2 - x2) / (4 * y2.1 * x2.1) := by
        have hy2_cone : y2 ∈ pastCone := by
          have htri : ‖y2.2‖ ≤ ‖x2.2‖ + ‖x2.2 - y2.2‖ := by
            have := norm_sub_le x2.2 (x2.2 - y2.2)
            simpa using this
          have hx2c : ‖x2.2‖ < -x2.1 := hx2_cone
          have hlt : ‖x2.2 - y2.2‖ < x2.1 - y2.1 := hy2x2
          change ‖y2.2‖ < -y2.1
          linarith
        have hq2 : minkQ (x3 - y3) = minkQ (y2 - x2) / (minkQ y2 * minkQ x2) := by
          simpa only [minkQDiv] using minkQ_ds4Inv_sub hy2_cone hx2_cone
        have hq2x : minkQ x2 ≠ 0 := (minkQ_pos_of_mem_pastCone hx2_cone).ne'
        have hq2y : minkQ y2 ≠ 0 := (minkQ_pos_of_mem_pastCone hy2_cone).ne'
        have hx21 : x2.1 ≠ 0 := by simp [x2, x1, ds4ScaleTranslate]
        have hy21 : y2.1 ≠ 0 := by simp [y2, y1, ds4ScaleTranslate]; linarith
        rw [hq2]
        simp only [x3, y3, ds4Inv, Prod.smul_fst, smul_eq_mul]
        field_simp [hq2x, hq2y, hx21, hy21]
      have h3 : minkQ (y2 - x2) / (4 * y2.1 * x2.1) =
          ((x1.1 - y1.1) ^ 2 - ‖x1.2 - y1.2‖ ^ 2) / (4 * y1.1 * x1.1) := by
        unfold minkQ y2 x2 ds4ScaleTranslate
        simp only [Prod.fst_sub, Prod.snd_sub, one_mul, one_smul, add_sub_add_left_eq_sub,
          norm_sub_rev]
        ring_nf
      rw [h1, h2, h3]
    rw [hsig_eq]

private theorem pd_coord_comp {f : ℝ → ℝ} {d : ℝ}
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hf : HasDerivAt f d (x 0)) (c : Fin 4) :
    PhysProof.CoordinateCurvature.pd c (fun y => f (y 0)) x = if c = 0 then d else 0 := by
  let L : PhysProof.EinsteinFromClausius.Coordinates →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)
  have hcomp : HasFDerivAt (fun y : PhysProof.EinsteinFromClausius.Coordinates => f (y 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp L) x :=
    hf.hasFDerivAt.comp x L.hasFDerivAt
  rw [PhysProof.CoordinateCurvature.pd, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, L, ContinuousLinearMap.proj_apply]
  by_cases hc : c = 0
  · subst hc
    simp
  · simp [hc]

private theorem pd_deSitter4Metric {H : ℝ} (hH : H ≠ 0)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 ≠ 0) (c a b : Fin 4) :
    PhysProof.CoordinateCurvature.pd c (fun y => deSitter4Metric H y a b) x =
      (if c = 0 then -2 / (H ^ 2 * x 0 ^ 3) else 0) *
        PhysProof.CurvedNullToTensor.minkowskiDiag a b := by
  have hd : HasDerivAt (fun t : ℝ => ((H * t) ^ 2)⁻¹ *
      PhysProof.CurvedNullToTensor.minkowskiDiag a b)
      (-2 / (H ^ 2 * x 0 ^ 3) * PhysProof.CurvedNullToTensor.minkowskiDiag a b) (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ => (H * t) ^ 2) (2 * H ^ 2 * x 0) (x 0) := by
      have := ((hasDerivAt_id (x 0)).const_mul H).pow 2
      exact this.congr_deriv (by simp only [id_eq]; ring)
    have h2 : HasDerivAt (fun t : ℝ => ((H * t) ^ 2)⁻¹)
        (-(2 * H ^ 2 * x 0) / ((H * x 0) ^ 2) ^ 2) (x 0) :=
      h1.inv (pow_ne_zero 2 (mul_ne_zero hH hx))
    refine (h2.mul_const (PhysProof.CurvedNullToTensor.minkowskiDiag a b)).congr_deriv ?_
    field_simp [hH, hx]
  have heq : (fun y : PhysProof.EinsteinFromClausius.Coordinates => deSitter4Metric H y a b) =
      fun y => ((H * y 0) ^ 2)⁻¹ * PhysProof.CurvedNullToTensor.minkowskiDiag a b := by
    funext y
    simp [deSitter4Metric, PhysProof.CurvedNullToTensor.minkowskiMat]
  rw [heq, pd_coord_comp hd]
  split_ifs <;> ring

private def ds4ChristoffelCoeff (a b c : Fin 4) : ℝ :=
  (if b = 0 then (if a = c then 1 else 0) else 0) +
    (if c = 0 then (if a = b then 1 else 0) else 0) +
    (if a = 0 then PhysProof.CurvedNullToTensor.minkowskiDiag b c else 0)

private theorem christoffel_deSitter4Metric {H : ℝ} (hH : H ≠ 0)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 ≠ 0) (a b c : Fin 4) :
    PhysProof.CoordinateCurvature.christoffel (deSitter4Metric H) a b c x =
      -(x 0)⁻¹ * ds4ChristoffelCoeff a b c := by
  unfold PhysProof.CoordinateCurvature.christoffel
  rw [deSitter4Metric_inv hH hx]
  simp only [Matrix.smul_apply, smul_eq_mul, PhysProof.CurvedNullToTensor.minkowskiMat,
    Matrix.of_apply, pd_deSitter4Metric hH hx]
  have hterm : ∀ d : Fin 4,
      (H * x 0) ^ 2 * PhysProof.CurvedNullToTensor.minkowskiDiag a d *
        ((if b = 0 then -2 / (H ^ 2 * x 0 ^ 3) else 0) *
            PhysProof.CurvedNullToTensor.minkowskiDiag c d +
          (if c = 0 then -2 / (H ^ 2 * x 0 ^ 3) else 0) *
            PhysProof.CurvedNullToTensor.minkowskiDiag b d -
          (if d = 0 then -2 / (H ^ 2 * x 0 ^ 3) else 0) *
            PhysProof.CurvedNullToTensor.minkowskiDiag b c) =
      -2 * (x 0)⁻¹ * (PhysProof.CurvedNullToTensor.minkowskiDiag a d *
        ((if b = 0 then PhysProof.CurvedNullToTensor.minkowskiDiag c d else 0) +
          (if c = 0 then PhysProof.CurvedNullToTensor.minkowskiDiag b d else 0) -
          (if d = 0 then PhysProof.CurvedNullToTensor.minkowskiDiag b c else 0))) := by
    intro d
    split_ifs <;> field_simp [hH, hx] <;> ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hsum : ∑ d : Fin 4, PhysProof.CurvedNullToTensor.minkowskiDiag a d *
      ((if b = 0 then PhysProof.CurvedNullToTensor.minkowskiDiag c d else 0) +
        (if c = 0 then PhysProof.CurvedNullToTensor.minkowskiDiag b d else 0) -
        (if d = 0 then PhysProof.CurvedNullToTensor.minkowskiDiag b c else 0)) =
      ds4ChristoffelCoeff a b c := by
    unfold ds4ChristoffelCoeff PhysProof.CurvedNullToTensor.minkowskiDiag
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  rw [hsum]
  ring

private theorem pd_christoffel_deSitter4Metric {H : ℝ} (hH : H ≠ 0)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 ≠ 0) (c a d b : Fin 4) :
    PhysProof.CoordinateCurvature.pd c
        (PhysProof.CoordinateCurvature.christoffel (deSitter4Metric H) a d b) x =
      (if c = 0 then (x 0 ^ 2)⁻¹ else 0) * ds4ChristoffelCoeff a d b := by
  have hU : IsOpen {y : PhysProof.EinsteinFromClausius.Coordinates | y 0 ≠ 0} :=
    isOpen_ne.preimage (continuous_apply 0)
  rw [PhysProof.CoordinateCurvature.pd_congr hU
    (fun y hy => christoffel_deSitter4Metric hH hy a d b) hx c]
  have hd : HasDerivAt (fun t : ℝ => -t⁻¹ * ds4ChristoffelCoeff a d b)
      ((x 0 ^ 2)⁻¹ * ds4ChristoffelCoeff a d b) (x 0) := by
    have h1 := ((hasDerivAt_inv hx).neg).mul_const (ds4ChristoffelCoeff a d b)
    exact h1.congr_deriv (by ring)
  rw [pd_coord_comp hd]
  split_ifs <;> ring

private theorem riemann_deSitter4Metric {H : ℝ} (hH : H ≠ 0)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 ≠ 0) (a b c d : Fin 4) :
    PhysProof.CoordinateCurvature.riemann (deSitter4Metric H) a b c d x =
      (x 0 ^ 2)⁻¹ *
        ((if c = 0 then ds4ChristoffelCoeff a d b else 0) -
          (if d = 0 then ds4ChristoffelCoeff a c b else 0) +
          ∑ e : Fin 4, (ds4ChristoffelCoeff a c e * ds4ChristoffelCoeff e d b -
            ds4ChristoffelCoeff a d e * ds4ChristoffelCoeff e c b)) := by
  unfold PhysProof.CoordinateCurvature.riemann
  simp only [pd_christoffel_deSitter4Metric hH hx, christoffel_deSitter4Metric hH hx]
  have hsq : ∀ u v : ℝ, (-(x 0)⁻¹ * u) * (-(x 0)⁻¹ * v) = (x 0 ^ 2)⁻¹ * (u * v) := fun u v => by
    field_simp [hx]
  simp_rw [hsq, ← mul_sub, ← Finset.mul_sum]
  split_ifs <;> ring

private theorem ricci_deSitter4Metric {H : ℝ} (hH : H ≠ 0)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 ≠ 0) (b d : Fin 4) :
    PhysProof.CoordinateCurvature.ricci (deSitter4Metric H) b d x =
      3 * (x 0 ^ 2)⁻¹ * PhysProof.CurvedNullToTensor.minkowskiDiag b d := by
  unfold PhysProof.CoordinateCurvature.ricci
  simp_rw [riemann_deSitter4Metric hH hx]
  rw [← Finset.mul_sum]
  have hsum : ∑ a : Fin 4,
      ((if a = 0 then ds4ChristoffelCoeff a d b else 0) -
        (if d = 0 then ds4ChristoffelCoeff a a b else 0) +
        ∑ e : Fin 4, (ds4ChristoffelCoeff a a e * ds4ChristoffelCoeff e d b -
          ds4ChristoffelCoeff a d e * ds4ChristoffelCoeff e a b)) =
      3 * PhysProof.CurvedNullToTensor.minkowskiDiag b d := by
    unfold ds4ChristoffelCoeff PhysProof.CurvedNullToTensor.minkowskiDiag
    fin_cases b <;> fin_cases d <;> norm_num [Fin.sum_univ_four]
  rw [hsum]
  ring

theorem scalarCurvature_deSitter4Metric {H : ℝ} (hH : 0 < H)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 < 0) :
    PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H) x = 12 * H ^ 2 := by
  unfold PhysProof.CoordinateCurvature.scalarCurvature
  rw [deSitter4Metric_inv hH.ne' hx.ne]
  simp only [Matrix.smul_apply, smul_eq_mul, PhysProof.CurvedNullToTensor.minkowskiMat,
    Matrix.of_apply, ricci_deSitter4Metric hH.ne' hx.ne]
  have hterm : ∀ b d : Fin 4,
      (H * x 0) ^ 2 * PhysProof.CurvedNullToTensor.minkowskiDiag b d *
        (3 * (x 0 ^ 2)⁻¹ * PhysProof.CurvedNullToTensor.minkowskiDiag b d) =
      3 * H ^ 2 * (PhysProof.CurvedNullToTensor.minkowskiDiag b d) ^ 2 := by
    intro b d
    have hx0 := hx.ne
    field_simp [hx0]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ b : Fin 4, ∑ d : Fin 4,
      (PhysProof.CurvedNullToTensor.minkowskiDiag b d) ^ 2 = 4 := by
    unfold PhysProof.CurvedNullToTensor.minkowskiDiag
    norm_num [Fin.sum_univ_four]
  rw [hsum]
  ring

theorem covariantDalembertian_deSitter4Metric {H : ℝ} (hH : 0 < H)
    (ψ : PhysProof.EinsteinFromClausius.Coordinates → ℝ)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 < 0) :
    PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H) ψ x =
      (H * x 0) ^ 2 *
        (-PhysProof.CoordinateCurvature.pd 0 (PhysProof.CoordinateCurvature.pd 0 ψ) x +
          ∑ i : Fin 3,
            PhysProof.CoordinateCurvature.pd i.succ
              (PhysProof.CoordinateCurvature.pd i.succ ψ) x) +
        2 * H ^ 2 * x 0 * PhysProof.CoordinateCurvature.pd 0 ψ x := by
  unfold PhysProof.CurvedFieldConservation.covariantDalembertian
  rw [deSitter4Metric_inv hH.ne' hx.ne]
  simp only [Matrix.smul_apply, smul_eq_mul, PhysProof.CurvedNullToTensor.minkowskiMat,
    Matrix.of_apply, christoffel_deSitter4Metric hH.ne' hx.ne]
  have hx0 : x 0 ≠ 0 := hx.ne
  simp only [Fin.sum_univ_four, Fin.sum_univ_three,
    PhysProof.CurvedNullToTensor.minkowskiDiag, ds4ChristoffelCoeff]
  norm_num
  field_simp [hx0]
  ring

private theorem openInterval_subset_chronologicalPast (p x : Event4) :
    openInterval p x ⊆ chronologicalPast x := fun _ hz => hz.2

private theorem openInterval_subset_of_mem_openInterval {p x y : Event4}
    (hy : y ∈ openInterval p x) : openInterval y x ⊆ openInterval p x := by
  intro z hz
  have h1 : ‖z.2 - p.2‖ ≤ ‖z.2 - y.2‖ + ‖y.2 - p.2‖ := by
    have := norm_add_le (z.2 - y.2) (y.2 - p.2)
    simpa [sub_add_sub_cancel] using this
  exact ⟨by linarith [hy.1, hz.1], hz.2⟩

private theorem openInterval_inter_chronologicalPast {p x₀ y : Event4}
    (hy : y ∈ openInterval p x₀) :
    openInterval p x₀ ∩ chronologicalPast y = openInterval p y := by
  ext z
  simp only [mem_inter_iff, openInterval, chronologicalPast, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    have htri : ‖x₀.2 - z.2‖ ≤ ‖x₀.2 - y.2‖ + ‖y.2 - z.2‖ := by
      have := norm_add_le (x₀.2 - y.2) (y.2 - z.2)
      simpa [sub_add_sub_cancel] using this
    exact ⟨⟨h1, by linarith [hy.2, h2]⟩, h2⟩

private theorem openInterval_subset_of_mem_left {p x₀ y z : Event4}
    (hy : y ∈ openInterval p x₀) (hz : z ∈ openInterval p y) :
    openInterval z y ⊆ openInterval p x₀ := by
  intro w hw
  have h1 : ‖w.2 - p.2‖ ≤ ‖w.2 - z.2‖ + ‖z.2 - p.2‖ := by
    have := norm_add_le (w.2 - z.2) (z.2 - p.2)
    simpa [sub_add_sub_cancel] using this
  have h2 : ‖x₀.2 - w.2‖ ≤ ‖x₀.2 - y.2‖ + ‖y.2 - w.2‖ := by
    have := norm_add_le (x₀.2 - y.2) (y.2 - w.2)
    simpa [sub_add_sub_cancel] using this
  exact ⟨by linarith [hz.1, hw.1], by linarith [hy.2, hw.2]⟩

private theorem deSitter4Measure_openInterval_finite_eq_toReal {H : ℝ} (hH : 0 < H)
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) :
    (deSitter4Measure H).real (openInterval p x) = deSitter4DiamondVolume H p x := by
  exact deSitter4Measure_openInterval_eq hH hx hpx

private theorem ae_forall_mem_of_restrict {μ : Measure Event4} {D : Set Event4}
    (hD : MeasurableSet D) [IsFiniteMeasure (μ.restrict D)] [NeZero (μ.restrict D)] (ρ : ℝ≥0) :
    ∀ᵐ s ∂finiteVolumeLaw ρ (μ.restrict D), ∀ i : ℕ, s.2 i ∈ D := by
  let μD : Measure Event4 := μ.restrict D
  let m : ENNReal := μD Set.univ
  let P : Measure Event4 := m⁻¹ • μD
  have hPprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (fun h => NeZero.ne μD (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  have hPc : P Dᶜ = 0 := by
    simp only [P, μD, smul_apply, smul_eq_mul, Measure.restrict_apply hD.compl,
      compl_inter_self, measure_empty, mul_zero]
  have hpi : ∀ i : ℕ, ∀ᵐ seq ∂placementLaw P, seq i ∈ D := by
    intro i
    have hmap : (placementLaw P).map (fun seq : ℕ → Event4 => seq i) = P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).map_eq
    rw [ae_iff]
    have hpre : {seq : ℕ → Event4 | ¬ seq i ∈ D} = (fun seq : ℕ → Event4 => seq i) ⁻¹' Dᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hD.compl, hmap, hPc]
  have hall : ∀ᵐ seq ∂placementLaw P, ∀ i : ℕ, seq i ∈ D := ae_all_iff.mpr hpi
  have hsnd : Measure.map Prod.snd (finiteVolumeLaw ρ μD) = placementLaw P := by
    unfold finiteVolumeLaw spatialLaw
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmeas : MeasurableSet {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D} := by
    have : {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D} =
        ⋂ i : ℕ, (fun seq : ℕ → Event4 => seq i) ⁻¹' D := by
      ext seq; simp
    rw [this]
    exact MeasurableSet.iInter fun i => hD.preimage (measurable_pi_apply i)
  rw [ae_iff] at hall ⊢
  change (finiteVolumeLaw ρ μD) (Prod.snd ⁻¹' {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D}ᶜ) = 0
  rw [← Measure.map_apply measurable_snd hmeas.compl, hsnd]
  exact hall

private def ds4KernelFactor : ℝ := 4 / Real.sqrt 6

private def ds4ScaledBdOp (H : ℝ) (p x : Event4) (φ : Event4 → ℝ) (ρ : ℝ) : ℝ :=
  ds4KernelFactor * Real.sqrt ρ *
    (ρ * ∫ y in openInterval p x,
        layerKernel (ρ * deSitter4DiamondVolume H y x) * φ y ∂deSitter4Measure H - φ x)

private def ds4UnitPast (p x : Event4) : Event4 :=
  (-1 - (x.1 - p.1) / (-x.1), (-x.1)⁻¹ • (p.2 - x.2))

private theorem expected_sprinkledOperator_deSitter4_eq_integral
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x)
    {φ : Event4 → ℝ} (hφm : Measurable φ) {C : ℝ} (hC : ∀ y ∈ openInterval p x, |φ y| ≤ C)
    (ρ : ℝ≥0) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    ∫ s, sprinkledOperator (ρ : ℝ) φ x s
      ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)) =
      ds4ScaledBdOp H p x φ (ρ : ℝ) := by
  unfold ds4ScaledBdOp ds4KernelFactor
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let φD : Event4 → ℝ := D.indicator φ
  let C0 : ℝ := max C 0
  have hφDm : Measurable φD := hφm.indicator hDm
  have hC0 : ∀ y, |φD y| ≤ C0 := fun y => by
    by_cases hy : y ∈ D
    · simp only [φD, indicator_of_mem hy]
      exact (hC y hy).trans (le_max_left _ _)
    · simp only [φD, indicator_of_notMem hy, abs_zero]
      exact le_max_right _ _
  have hae_mem := ae_forall_mem_of_restrict (μ := deSitter4Measure H) hDm ρ
  have hcongr_op : (fun s => sprinkledOperator (ρ : ℝ) φ x s) =ᵐ[finiteVolumeLaw ρ μD]
      fun s => -(Real.sqrt (ρ : ℝ) * (bdElementCoefficient 4 * φ x +
        ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
          sprinkledLayerSum (fun y => openInterval y x) k φD s)) := by
    filter_upwards [hae_mem] with s hs
    unfold sprinkledOperator
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    unfold sprinkledLayerSum
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold layerWeight
    have hsi : s.2 i ∈ D := hs i
    have hsp : s.2 i ∈ chronologicalPast x := openInterval_subset_chronologicalPast p x hsi
    simp only [φD, indicator_of_mem hsi, indicator_of_mem hsp]
  rw [integral_congr_ae hcongr_op]
  have hint_k : ∀ k : ℕ, Integrable (fun s => bdCoefficient 4 k *
      sprinkledLayerSum (fun y => openInterval y x) k φD s) (finiteVolumeLaw ρ μD) := fun k =>
    (integrable_sprinkledLayerSum _ _ (measurableSet_openInterval_pair x) k hφDm hC0).const_mul _
  rw [integral_neg, integral_const_mul,
    integral_add (integrable_const _) (integrable_finsetSum _ fun k _ => hint_k k),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun k _ => hint_k k]
  let m : ENNReal := μD Set.univ
  have hm0 : m ≠ 0 := fun h => NeZero.ne μD (Measure.measure_univ_eq_zero.mp h)
  have hmt : m ≠ ⊤ := measure_ne_top _ _
  have hmr : m.toReal ≠ 0 := (ENNReal.toReal_pos hm0 hmt).ne'
  have hfac : ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹).toReal = (ρ : ℝ) := by
    have hrate : ((ρ * m.toNNReal : ℝ≥0) : ℝ) = (ρ : ℝ) * m.toReal := by
      rw [NNReal.coe_mul]; rfl
    rw [hrate, ENNReal.toReal_inv, mul_assoc, mul_inv_cancel₀ hmr, mul_one]
  have hlayer : ∀ k : ℕ,
      ∫ s, sprinkledLayerSum (fun y => openInterval y x) k φD s ∂finiteVolumeLaw ρ μD =
        (ρ : ℝ) * ∫ y in D,
          ((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
            Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)) * φ y ∂deSitter4Measure H := by
    intro k
    rw [finiteVolumeLaw, expected_sprinkledLayerSum _ _ (measurableSet_openInterval_pair x)
      (notMem_openInterval_self x) k hφDm hC0, integral_smul_measure, smul_eq_mul, ← mul_assoc]
    change ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹).toReal * _ = _
    rw [hfac]
    congr 1
    refine setIntegral_congr_fun hDm fun y hy => ?_
    have hsub : openInterval y x ⊆ D := openInterval_subset_of_mem_openInterval hy
    have hvol : ((ρ * (μD Set.univ).toNNReal : ℝ≥0) : ℝ) *
        ((μD Set.univ)⁻¹ • μD).real (openInterval y x) =
        (ρ : ℝ) * deSitter4DiamondVolume H y x := by
      change ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹ • μD).real (openInterval y x) = _
      rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac, Measure.real,
        Measure.restrict_eq_self _ hsub, deSitter4Measure_openInterval_eq hH hx hy.2]
    simp only [φD, indicator_of_mem hy]
    rw [hvol]
    ring
  simp_rw [integral_const_mul, hlayer]
  have hV_nonneg : ∀ y ∈ D, 0 ≤ deSitter4DiamondVolume H y x := fun y hy => by
    rw [← deSitter4Measure_openInterval_eq hH hx hy.2]
    exact ENNReal.toReal_nonneg
  have hV_meas : Measurable (fun y : Event4 => deSitter4DiamondVolume H y x) := by
    unfold deSitter4DiamondVolume
    fun_prop
  have hint_y : ∀ k : ℕ, IntegrableOn (fun y : Event4 =>
      ((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
        Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)) * φ y) D (deSitter4Measure H) := by
    intro k
    refine Integrable.of_bound ?_ C0 ?_
    · exact (((((measurable_const.mul hV_meas).pow_const k).div_const _).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas).neg)).mul
        hφm).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hDm] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hw : 0 ≤ (ρ : ℝ) * deSitter4DiamondVolume H y x :=
        mul_nonneg ρ.coe_nonneg (hV_nonneg y hy)
      have hexp_le : ((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
          Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)) ≤ 1 := by
        have h1 := Real.pow_div_factorial_le_exp ((ρ : ℝ) * deSitter4DiamondVolume H y x) hw k
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).mpr h1
      have hterm_nn : 0 ≤ ((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
          Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)) := by positivity
      have h1 : |((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ)| *
          |Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x))| ≤ 1 := by
        rw [← abs_mul, abs_of_nonneg hterm_nn]
        exact hexp_le
      calc |((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ)| *
            |Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x))| * |φ y|
          ≤ 1 * C0 := mul_le_mul h1 ((hC y hy).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
        _ = C0 := one_mul C0
  have hsum : ∑ k ∈ Finset.range 4, bdCoefficient 4 k * ((ρ : ℝ) * ∫ y in D,
      ((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
        Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)) * φ y ∂deSitter4Measure H) =
      -(4 / Real.sqrt 6 * ((ρ : ℝ) * ∫ y in D,
        layerKernel ((ρ : ℝ) * deSitter4DiamondVolume H y x) * φ y ∂deSitter4Measure H)) := by
    have h1 : ∀ k ∈ Finset.range 4, bdCoefficient 4 k * ((ρ : ℝ) * ∫ y in D,
        ((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
          Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)) * φ y ∂deSitter4Measure H) =
        ∫ y in D, (ρ : ℝ) * (bdCoefficient 4 k * (((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k /
          (k.factorial : ℝ) * Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)) * φ y))
          ∂deSitter4Measure H := by
      intro k _
      rw [integral_const_mul, integral_const_mul]
      ring
    rw [Finset.sum_congr rfl h1, ← integral_finsetSum _ fun k _ =>
      ((hint_y k).const_mul (bdCoefficient 4 k)).const_mul (ρ : ℝ),
      ← integral_const_mul, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun hDm fun y _ => ?_
    have h2 := layerKernel_eq_sum_bdCoefficient ((ρ : ℝ) * deSitter4DiamondVolume H y x)
    rw [← Finset.mul_sum]
    have h4 : ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
        (((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
          Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)) * φ y) =
        (∑ k ∈ Finset.range 4, bdCoefficient 4 k *
          (((ρ : ℝ) * deSitter4DiamondVolume H y x) ^ k / (k.factorial : ℝ) *
            Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H y x)))) * φ y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4]
    linear_combination ((ρ : ℝ) * φ y) * h2
  rw [hsum, bdElementCoefficient_four]
  ring

private theorem expected_sprinkledOperator_deSitter4_interior_eq_integral
    {H : ℝ} (hH : 0 < H) {p x₀ y : Event4} (hx₀ : x₀.1 < 0) (hpx₀ : p ∈ chronologicalPast x₀)
    (hy : y ∈ openInterval p x₀) (ρ : ℝ≥0) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x₀)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx₀
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x₀)) :=
      neZero_deSitter4Measure_openInterval hH hx₀ hpx₀
    ∫ s, sprinkledOperator (ρ : ℝ) ((openInterval p x₀).indicator (fun _ => (1 : ℝ))) y s
      ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x₀)) =
      ds4ScaledBdOp H p y (fun _ => (1 : ℝ)) (ρ : ℝ) := by
  unfold ds4ScaledBdOp ds4KernelFactor
  simp only [mul_one]
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x₀)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx₀
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x₀)) :=
    neZero_deSitter4Measure_openInterval hH hx₀ hpx₀
  have hy_neg : y.1 < 0 := by
    have hn : 0 ≤ ‖x₀.2 - y.2‖ := norm_nonneg _
    linarith [hy.2, hx₀]
  let D : Set Event4 := openInterval p x₀
  have hDm : MeasurableSet D := (isOpen_openInterval p x₀).measurableSet
  have hpm : MeasurableSet (chronologicalPast y) := (isOpen_chronologicalPast y).measurableSet
  have hpym : MeasurableSet (openInterval p y) := (isOpen_openInterval p y).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let φ0 : Event4 → ℝ := D.indicator (fun _ => (1 : ℝ))
  have hφ0m : Measurable ((chronologicalPast y).indicator φ0) :=
    (measurable_const.indicator hDm).indicator hpm
  have hC1 : ∀ z, |(chronologicalPast y).indicator φ0 z| ≤ 1 := fun z => by
    by_cases hz1 : z ∈ chronologicalPast y
    · rw [indicator_of_mem hz1]
      by_cases hz2 : z ∈ D
      · simp [φ0, hz2]
      · simp [φ0, hz2]
    · simp [hz1]
  have hint_k : ∀ k : ℕ, Integrable (fun s => bdCoefficient 4 k *
      sprinkledLayerSum (fun z => openInterval z y) k ((chronologicalPast y).indicator φ0) s)
      (finiteVolumeLaw ρ μD) := fun k =>
    (integrable_sprinkledLayerSum _ _ (measurableSet_openInterval_pair y) k hφ0m hC1).const_mul _
  unfold sprinkledOperator
  rw [integral_neg, integral_const_mul,
    integral_add (integrable_const _) (integrable_finsetSum _ fun k _ => hint_k k),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun k _ => hint_k k]
  let m : ENNReal := μD Set.univ
  have hm0 : m ≠ 0 := fun h => NeZero.ne μD (Measure.measure_univ_eq_zero.mp h)
  have hmt : m ≠ ⊤ := measure_ne_top _ _
  have hmr : m.toReal ≠ 0 := (ENNReal.toReal_pos hm0 hmt).ne'
  have hfac : ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹).toReal = (ρ : ℝ) := by
    have hrate : ((ρ * m.toNNReal : ℝ≥0) : ℝ) = (ρ : ℝ) * m.toReal := by
      rw [NNReal.coe_mul]; rfl
    rw [hrate, ENNReal.toReal_inv, mul_assoc, mul_inv_cancel₀ hmr, mul_one]
  have hsub_py : openInterval p y ⊆ D := by
    rw [← openInterval_inter_chronologicalPast hy]
    exact Set.inter_subset_left
  have hlayer : ∀ k : ℕ,
      ∫ s, sprinkledLayerSum (fun z => openInterval z y) k ((chronologicalPast y).indicator φ0) s
          ∂finiteVolumeLaw ρ μD =
        (ρ : ℝ) * ∫ z in openInterval p y,
          ((ρ : ℝ) * deSitter4DiamondVolume H z y) ^ k / (k.factorial : ℝ) *
            Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H z y)) ∂deSitter4Measure H := by
    intro k
    rw [finiteVolumeLaw, expected_sprinkledLayerSum _ _ (measurableSet_openInterval_pair y)
      (notMem_openInterval_self y) k hφ0m hC1, integral_smul_measure, smul_eq_mul, ← mul_assoc]
    change ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹).toReal * _ = _
    rw [hfac]
    congr 1
    rw [← integral_indicator hpym]
    have hzero : ∀ z ∈ D, z ∉ openInterval p y →
        (chronologicalPast y).indicator φ0 z *
          (((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹ • μD).real (openInterval z y)) ^ k /
            (k.factorial : ℝ) *
          Real.exp (-(((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹ • μD).real (openInterval z y))) = 0 := by
      intro z hzD hznot
      have hnotp : z ∉ chronologicalPast y := fun hp =>
        hznot (by rw [← openInterval_inter_chronologicalPast hy]; exact ⟨hzD, hp⟩)
      simp [indicator_of_notMem hnotp]
    have hEqOn : EqOn
        (fun z => (chronologicalPast y).indicator φ0 z *
          ((((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹ • μD).real (openInterval z y)) ^ k /
            (k.factorial : ℝ) *
          Real.exp (-(((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹ • μD).real (openInterval z y)))))
        ((openInterval p y).indicator fun z =>
          ((ρ : ℝ) * deSitter4DiamondVolume H z y) ^ k / (k.factorial : ℝ) *
            Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H z y))) D := by
      intro z hzD
      by_cases hzy : z ∈ openInterval p y
      · have hsub : openInterval z y ⊆ D := openInterval_subset_of_mem_left hy hzy
        have hvol : ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹ • μD).real (openInterval z y) =
            (ρ : ℝ) * deSitter4DiamondVolume H z y := by
          rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac, Measure.real,
            Measure.restrict_eq_self _ hsub, deSitter4Measure_openInterval_eq hH hy_neg hzy.2]
        have hzyp : z ∈ chronologicalPast y := hzy.2
        have hφ0z : φ0 z = 1 := indicator_of_mem hzD _
        dsimp only
        rw [indicator_of_mem hzy, indicator_of_mem hzyp, hφ0z, one_mul, hvol]
      · have hnotp : z ∉ chronologicalPast y := fun hp =>
          hzy (by rw [← openInterval_inter_chronologicalPast hy]; exact ⟨hzD, hp⟩)
        simp only [indicator_of_notMem hzy, indicator_of_notMem hnotp, zero_mul]
    rw [setIntegral_congr_fun hDm hEqOn, setIntegral_indicator hpym,
      Set.inter_eq_right.mpr hsub_py, integral_indicator hpym]
  simp_rw [integral_const_mul, hlayer]
  have hfin_py : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p y)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hy_neg
  have hV_nonneg : ∀ z ∈ openInterval p y, 0 ≤ deSitter4DiamondVolume H z y := fun z hz => by
    rw [← deSitter4Measure_openInterval_eq hH hy_neg hz.2]
    exact ENNReal.toReal_nonneg
  have hV_meas : Measurable (fun z : Event4 => deSitter4DiamondVolume H z y) := by
    unfold deSitter4DiamondVolume
    fun_prop
  have hint_z : ∀ k : ℕ, IntegrableOn (fun z : Event4 =>
      ((ρ : ℝ) * deSitter4DiamondVolume H z y) ^ k / (k.factorial : ℝ) *
        Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H z y))) (openInterval p y)
      (deSitter4Measure H) := by
    intro k
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((((measurable_const.mul hV_meas).pow_const k).div_const _).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul hV_meas).neg)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hpym] with z hz
      rw [Real.norm_eq_abs]
      have hw : 0 ≤ (ρ : ℝ) * deSitter4DiamondVolume H z y :=
        mul_nonneg ρ.coe_nonneg (hV_nonneg z hz)
      have hnn : 0 ≤ ((ρ : ℝ) * deSitter4DiamondVolume H z y) ^ k / (k.factorial : ℝ) *
          Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H z y)) := by positivity
      rw [abs_of_nonneg hnn, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr
        (Real.pow_div_factorial_le_exp ((ρ : ℝ) * deSitter4DiamondVolume H z y) hw k)
  have hsum : ∑ k ∈ Finset.range 4, bdCoefficient 4 k * ((ρ : ℝ) * ∫ z in openInterval p y,
      ((ρ : ℝ) * deSitter4DiamondVolume H z y) ^ k / (k.factorial : ℝ) *
        Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H z y)) ∂deSitter4Measure H) =
      -(4 / Real.sqrt 6 * ((ρ : ℝ) * ∫ z in openInterval p y,
        layerKernel ((ρ : ℝ) * deSitter4DiamondVolume H z y) ∂deSitter4Measure H)) := by
    have h1 : ∀ k ∈ Finset.range 4, bdCoefficient 4 k * ((ρ : ℝ) * ∫ z in openInterval p y,
        ((ρ : ℝ) * deSitter4DiamondVolume H z y) ^ k / (k.factorial : ℝ) *
          Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H z y)) ∂deSitter4Measure H) =
        ∫ z in openInterval p y, (ρ : ℝ) * (bdCoefficient 4 k *
          (((ρ : ℝ) * deSitter4DiamondVolume H z y) ^ k / (k.factorial : ℝ) *
            Real.exp (-((ρ : ℝ) * deSitter4DiamondVolume H z y)))) ∂deSitter4Measure H := by
      intro k _
      rw [integral_const_mul, integral_const_mul]
      ring
    rw [Finset.sum_congr rfl h1, ← integral_finsetSum _ fun k _ =>
      ((hint_z k).const_mul (bdCoefficient 4 k)).const_mul (ρ : ℝ),
      ← integral_const_mul, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun hpym fun z _ => ?_
    have h2 := layerKernel_eq_sum_bdCoefficient ((ρ : ℝ) * deSitter4DiamondVolume H z y)
    rw [← Finset.mul_sum]
    linear_combination (ρ : ℝ) * h2
  have hφy : φ0 y = 1 := indicator_of_mem hy _
  rw [hsum, bdElementCoefficient_four]
  change -(Real.sqrt (ρ : ℝ) * (4 / Real.sqrt 6 * φ0 y +
    -(4 / Real.sqrt 6 * ((ρ : ℝ) * ∫ z in openInterval p y,
      layerKernel ((ρ : ℝ) * deSitter4DiamondVolume H z y) ∂deSitter4Measure H)))) = _
  rw [hφy]
  ring

private def ds4ScaleTranslateHomeo {lam : ℝ} (hlam : 0 < lam) (a : Space3) :
    Event4 ≃ₜ Event4 where
  toFun := ds4ScaleTranslate lam a
  invFun w := (lam⁻¹ * w.1, lam⁻¹ • (w.2 - a))
  left_inv z := by
    refine Prod.ext (inv_mul_cancel_left₀ hlam.ne' z.1) ?_
    change lam⁻¹ • (a + lam • z.2 - a) = z.2
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  right_inv w := by
    refine Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) ?_
    change a + lam • (lam⁻¹ • (w.2 - a)) = w.2
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  continuous_toFun := by unfold ds4ScaleTranslate; fun_prop
  continuous_invFun := by fun_prop

private theorem measurableEmbedding_ds4ScaleTranslate {lam : ℝ} (hlam : 0 < lam) (a : Space3) :
    MeasurableEmbedding (ds4ScaleTranslate lam a) :=
  (ds4ScaleTranslateHomeo hlam a).measurableEmbedding

private theorem deSitter4Measure_scaleTranslate_measurePreserving {lam : ℝ} (hlam : 0 < lam)
    (a : Space3) :
    MeasurePreserving (ds4ScaleTranslate lam a) (deSitter4Measure 1) (deSitter4Measure 1) := by
  let he := ds4ScaleTranslateHomeo hlam a
  refine ⟨he.continuous.measurable, ?_⟩
  refine Measure.ext fun S hS => ?_
  change (Measure.map he (deSitter4Measure 1)) S = deSitter4Measure 1 S
  rw [Measure.map_apply he.continuous.measurable hS]
  have hpre : ds4ScaleTranslate lam a '' (ds4ScaleTranslate lam a ⁻¹' S) = S :=
    Set.image_preimage_eq S he.surjective
  have hpre_meas : MeasurableSet (ds4ScaleTranslate lam a ⁻¹' S) :=
    hS.preimage he.continuous.measurable
  change (deSitter4Measure 1) (ds4ScaleTranslate lam a ⁻¹' S) = deSitter4Measure 1 S
  rw [← deSitter4Measure_scaleTranslate_image hlam a hpre_meas, hpre]

private theorem deSitter4DiamondVolume_scaleTranslate {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    (y x : Event4) :
    deSitter4DiamondVolume 1 (ds4ScaleTranslate lam a y) (ds4ScaleTranslate lam a x) =
      deSitter4DiamondVolume 1 y x := by
  unfold deSitter4DiamondVolume ds4ScaleTranslate
  have hsig : ((lam * x.1 - lam * y.1) ^ 2 - ‖a + lam • x.2 - (a + lam • y.2)‖ ^ 2) /
      (4 * (lam * y.1) * (lam * x.1)) =
      ((x.1 - y.1) ^ 2 - ‖x.2 - y.2‖ ^ 2) / (4 * y.1 * x.1) := by
    have hs : a + lam • x.2 - (a + lam • y.2) = lam • (x.2 - y.2) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, ← mul_sub, mul_pow, ← mul_sub]
    by_cases hyx : y.1 * x.1 = 0
    · rcases mul_eq_zero.mp hyx with hy0 | hx0
      · simp [hy0]
      · simp [hx0]
    · have hy0 : y.1 ≠ 0 := left_ne_zero_of_mul hyx
      have hx0 : x.1 ≠ 0 := right_ne_zero_of_mul hyx
      field_simp [hlam.ne', hy0, hx0]
  rw [hsig]

private theorem deSitter4_bd_integral_rescale {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (φ : Event4 → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ds4ScaledBdOp H p x φ ρ =
      H ^ 2 * ds4ScaledBdOp 1 (ds4UnitPast p x) (-1, 0)
        (fun z => φ (ds4ScaleTranslate (-x.1) x.2 z)) (ρ / H ^ 4) := by
  unfold ds4ScaledBdOp ds4KernelFactor ds4UnitPast
  let lam : ℝ := -x.1
  let p1 : Event4 := (-1 - (x.1 - p.1) / lam, lam⁻¹ • (p.2 - x.2))
  let x1 : Event4 := (-1, 0)
  let ρ1 : ℝ := ρ / H ^ 4
  let ψ : Event4 → ℝ := fun z => φ (ds4ScaleTranslate lam x.2 z)
  change 4 / Real.sqrt 6 * Real.sqrt ρ *
      (ρ * ∫ y in openInterval p x,
          layerKernel (ρ * deSitter4DiamondVolume H y x) * φ y ∂deSitter4Measure H - φ x) =
    H ^ 2 * (4 / Real.sqrt 6 * Real.sqrt ρ1 *
      (ρ1 * ∫ z in openInterval p1 x1,
          layerKernel (ρ1 * deSitter4DiamondVolume 1 z x1) * ψ z ∂deSitter4Measure 1 -
        ψ x1))
  have hlam : 0 < lam := neg_pos.mpr hx
  have hmap_p : ds4ScaleTranslate lam x.2 p1 = p := by
    refine Prod.ext ?_ ?_
    · change lam * (-1 - (x.1 - p.1) / lam) = p.1
      field_simp [hlam.ne']
      simp only [lam]; ring
    · change x.2 + lam • (lam⁻¹ • (p.2 - x.2)) = p.2
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hmap_x : ds4ScaleTranslate lam x.2 x1 = x := by
    refine Prod.ext ?_ ?_
    · change lam * (-1) = x.1
      simp only [lam]; ring
    · change x.2 + lam • (0 : Space3) = x.2
      simp
  have hψx1 : ψ x1 = φ x := by simp only [ψ, hmap_x]
  have hmeas_H : deSitter4Measure H = ENNReal.ofReal (H ^ 4)⁻¹ • deSitter4Measure 1 := by
    refine Measure.ext fun S hS => ?_
    simp only [smul_apply, smul_eq_mul, deSitter4Measure, withDensity_apply _ hS]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hS fun z _ => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hH.le 4))]
    congr 1
    rw [one_mul, mul_pow, mul_inv]
  have himg : ds4ScaleTranslate lam x.2 '' openInterval p1 x1 = openInterval p x := by
    rw [ds4ScaleTranslate_image_openInterval hlam x.2 p1 x1, hmap_p, hmap_x]
  have hemb : MeasurableEmbedding (ds4ScaleTranslate lam x.2) :=
    measurableEmbedding_ds4ScaleTranslate hlam x.2
  have hmp := deSitter4Measure_scaleTranslate_measurePreserving hlam x.2
  have hint_eq : ∫ y in openInterval p x,
      layerKernel (ρ * deSitter4DiamondVolume H y x) * φ y ∂deSitter4Measure H =
      (H ^ 4)⁻¹ * ∫ z in openInterval p1 x1,
        layerKernel (ρ1 * deSitter4DiamondVolume 1 z x1) * ψ z ∂deSitter4Measure 1 := by
    have hcomp_eq : (fun z : Event4 =>
        (openInterval p x).indicator
          (fun y => layerKernel (ρ * deSitter4DiamondVolume H y x) * φ y)
          (ds4ScaleTranslate lam x.2 z)) =
        (openInterval p1 x1).indicator
          (fun z => layerKernel (ρ1 * deSitter4DiamondVolume 1 z x1) * ψ z) := by
      funext z
      have hiff : ds4ScaleTranslate lam x.2 z ∈ openInterval p x ↔ z ∈ openInterval p1 x1 := by
        rw [← himg, hemb.injective.mem_set_image]
      by_cases hz : z ∈ openInterval p1 x1
      · rw [indicator_of_mem (hiff.mpr hz), indicator_of_mem hz]
        have hH_vol : deSitter4DiamondVolume H (ds4ScaleTranslate lam x.2 z) x =
            (H ^ 4)⁻¹ * deSitter4DiamondVolume 1 (ds4ScaleTranslate lam x.2 z) x := by
          unfold deSitter4DiamondVolume
          field_simp [hH.ne']
        have hV : ρ * deSitter4DiamondVolume H (ds4ScaleTranslate lam x.2 z) x =
            ρ1 * deSitter4DiamondVolume 1 z x1 := by
          have hvol_eq := deSitter4DiamondVolume_scaleTranslate hlam x.2 z x1
          rw [hmap_x] at hvol_eq
          rw [hH_vol, hvol_eq]
          simp only [ρ1]
          field_simp [hH.ne']
        rw [hV]
      · rw [indicator_of_notMem (mt hiff.mp hz), indicator_of_notMem hz]
    rw [← integral_indicator (isOpen_openInterval p x).measurableSet,
      ← integral_indicator (isOpen_openInterval p1 x1).measurableSet,
      hmeas_H, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hH.le 4)), smul_eq_mul, ← hcomp_eq]
    congr 1
    exact (hmp.integral_comp hemb _).symm
  rw [hint_eq, hψx1]
  have hsqrt : Real.sqrt ρ1 = Real.sqrt ρ / H ^ 2 := by
    simp only [ρ1]
    rw [Real.sqrt_div hρ, show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg H)]
  rw [hsqrt]
  simp only [ρ1]
  field_simp [hH.ne']

private theorem covariantDalembertian_rescale {H : ℝ} (hH : 0 < H) {x : Event4} (hx : x.1 < 0)
    {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let lam : ℝ := -x.1
    let x1 : Event4 := (-1, 0)
    let ψ : Event4 → ℝ := fun z => φ (ds4ScaleTranslate lam x.2 z)
    H ^ 2 * (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric 1)
        (fun q => ψ (event4ToCoordinates.symm q)) (event4ToCoordinates x1) - 6 * ψ x1) =
      PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
        (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
        PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
          (event4ToCoordinates x) / 2 * φ x := by
  intro lam x1 ψ
  have hlam : 0 < lam := neg_pos.mpr hx
  have hx1_coord : event4ToCoordinates x1 0 = -1 := event4ToCoordinates_zero x1
  have hx_coord : event4ToCoordinates x 0 = x.1 := event4ToCoordinates_zero x
  have hmap_x : ds4ScaleTranslate lam x.2 x1 = x := by
    refine Prod.ext ?_ ?_
    · change lam * (-1) = x.1
      simp only [lam]; ring
    · change x.2 + lam • (0 : Space3) = x.2
      simp
  have hψx1 : ψ x1 = φ x := by simp only [ψ, hmap_x]
  let Φ : PhysProof.EinsteinFromClausius.Coordinates → ℝ :=
    fun q => φ (event4ToCoordinates.symm q)
  let Ψ : PhysProof.EinsteinFromClausius.Coordinates → ℝ :=
    fun q => ψ (event4ToCoordinates.symm q)
  have hΦ_smooth : ContDiff ℝ ∞ Φ := hφ.comp event4ToCoordinates.symm.contDiff
  let A : PhysProof.EinsteinFromClausius.Coordinates →
      PhysProof.EinsteinFromClausius.Coordinates :=
    fun q => (fun i => if i = 0 then (0 : ℝ) else event4ToCoordinates x i) + lam • q
  have hΨ_eq : Ψ = fun q => Φ (A q) := by
    funext q
    simp only [Ψ, Φ, ψ]
    congr 1
    apply event4ToCoordinates.injective
    rw [event4ToCoordinates.apply_symm_apply]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (ds4ScaleTranslate lam x.2 (event4ToCoordinates.symm q)).1 =
        (0 : ℝ) + lam * q 0
      rw [zero_add, ds4ScaleTranslate]
      congr 1
    · change (ds4ScaleTranslate lam x.2 (event4ToCoordinates.symm q)).2 j =
        (if j.succ = 0 then (0 : ℝ) else event4ToCoordinates x j.succ) + lam * q j.succ
      rw [ite_eq_right (fun h => absurd h (Fin.succ_ne_zero j)), event4ToCoordinates_succ,
        ds4ScaleTranslate]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      congr 2
  have hAx1 : A (event4ToCoordinates x1) = event4ToCoordinates x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [A, x1, event4ToCoordinates_zero, lam]
    · change (if j.succ = 0 then (0 : ℝ) else event4ToCoordinates x j.succ) +
          lam * event4ToCoordinates x1 j.succ = event4ToCoordinates x j.succ
      rw [ite_eq_right (fun h => absurd h (Fin.succ_ne_zero j)), event4ToCoordinates_succ]
      simp [x1, event4ToCoordinates_succ]
  have hA_deriv : ∀ q, HasFDerivAt A (lam • ContinuousLinearMap.id ℝ _) q := fun q =>
    ((hasFDerivAt_id q).const_smul lam).const_add _
  have hpd1 : ∀ (c : Fin 4) (q : PhysProof.EinsteinFromClausius.Coordinates),
      PhysProof.CoordinateCurvature.pd c Ψ q =
        lam * PhysProof.CoordinateCurvature.pd c Φ (A q) := by
    intro c q
    rw [hΨ_eq]
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (A q)) (A q) :=
      ((contDiff_infty_iff_fderiv.mp hΦ_smooth).1 (A q)).hasFDerivAt
    have hcomp := hΦd.comp q (hA_deriv q)
    rw [PhysProof.CoordinateCurvature.pd, PhysProof.CoordinateCurvature.pd]
    change fderiv ℝ (Φ ∘ A) q (Pi.single c 1) = lam * fderiv ℝ Φ (A q) (Pi.single c 1)
    rw [hcomp.fderiv]
    change fderiv ℝ Φ (A q) (lam • Pi.single c 1) = lam * fderiv ℝ Φ (A q) (Pi.single c 1)
    rw [map_smul, smul_eq_mul]
  have hpd2 : ∀ (c : Fin 4),
      PhysProof.CoordinateCurvature.pd c (PhysProof.CoordinateCurvature.pd c Ψ)
          (event4ToCoordinates x1) =
        lam ^ 2 * PhysProof.CoordinateCurvature.pd c (PhysProof.CoordinateCurvature.pd c Φ)
          (event4ToCoordinates x) := by
    intro c
    have hfun : PhysProof.CoordinateCurvature.pd c Ψ =
        fun q => lam * (PhysProof.CoordinateCurvature.pd c Φ ∘ A) q := funext (hpd1 c)
    rw [hfun]
    have hΦc_smooth : ContDiff ℝ ∞ (PhysProof.CoordinateCurvature.pd c Φ) :=
      (contDiff_infty_iff_fderiv.mp hΦ_smooth).2.clm_apply contDiff_const
    have hΦcd : HasFDerivAt (PhysProof.CoordinateCurvature.pd c Φ)
        (fderiv ℝ (PhysProof.CoordinateCurvature.pd c Φ) (event4ToCoordinates x))
        (event4ToCoordinates x) :=
      ((contDiff_infty_iff_fderiv.mp hΦc_smooth).1 _).hasFDerivAt
    have hcomp := ((hAx1 ▸ hΦcd).comp (event4ToCoordinates x1)
      (hA_deriv (event4ToCoordinates x1))).const_mul lam
    rw [PhysProof.CoordinateCurvature.pd, PhysProof.CoordinateCurvature.pd, hcomp.fderiv]
    change lam * (fderiv ℝ (PhysProof.CoordinateCurvature.pd c Φ) (A (event4ToCoordinates x1))
      (lam • Pi.single c 1)) = _
    rw [hAx1, map_smul, smul_eq_mul]
    ring
  rw [covariantDalembertian_deSitter4Metric one_pos Ψ (by rw [hx1_coord]; norm_num),
    covariantDalembertian_deSitter4Metric hH Φ (by rw [hx_coord]; exact hx),
    scalarCurvature_deSitter4Metric hH (by rw [hx_coord]; exact hx),
    hx1_coord, hx_coord, hψx1]
  simp_rw [hpd2, hpd1 0, hAx1]
  rw [← Finset.mul_sum]
  simp only [lam]
  ring

private theorem ds4PointST_fst_eq (dir : Space3) {s t : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) :
    (ds4PointST dir s t).1 = -((1 - s * t) / ((1 - s) * (1 - t))) := by
  unfold ds4PointST
  have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [hs', ht']
  ring

private theorem ds4PointST_mem_past (dir : Sphere2) {s t : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ds4PointST (dir : Space3) s t ∈ chronologicalPast ((-1 : ℝ), (0 : Space3)) := by
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have ha : 0 < s / (1 - s) := div_pos hs.1 hs1
  have hb : 0 < t / (1 - t) := div_pos ht.1 ht1
  change ‖(0 : Space3) - (t / (1 - t) - s / (1 - s)) • (dir : Space3)‖ <
    (-1 : ℝ) - (-(1 + s / (1 - s) + t / (1 - t)))
  rw [zero_sub, norm_neg, norm_smul_sphere, abs_lt]
  constructor <;> linarith

private theorem deSitter4DiamondVolume_ds4PointST (dir : Sphere2) {s t : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deSitter4DiamondVolume 1 (ds4PointST (dir : Space3) s t) ((-1 : ℝ), (0 : Space3)) =
      ds4VolP (s * t) := by
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hp1 : 0 < 1 - s * t := by nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hnorm : ‖(0 : Space3) - (t / (1 - t) - s / (1 - s)) • (dir : Space3)‖ =
      |t / (1 - t) - s / (1 - s)| := by
    rw [zero_sub, norm_neg, norm_smul_sphere]
  have hfst : (ds4PointST (dir : Space3) s t).1 = -((1 - s * t) / ((1 - s) * (1 - t))) :=
    ds4PointST_fst_eq (dir : Space3) hs.2.ne ht.2.ne
  have hsig : (((-1 : ℝ) - (ds4PointST (dir : Space3) s t).1) ^ 2 -
      ‖(0 : Space3) - (ds4PointST (dir : Space3) s t).2‖ ^ 2) /
      (4 * (ds4PointST (dir : Space3) s t).1 * (-1)) = s * t / (1 - s * t) := by
    have hdiff : (-1 : ℝ) - (ds4PointST (dir : Space3) s t).1 = s / (1 - s) + t / (1 - t) := by
      unfold ds4PointST; ring
    have h2 : (ds4PointST (dir : Space3) s t).2 =
        (t / (1 - t) - s / (1 - s)) • (dir : Space3) := rfl
    rw [hdiff, h2, hnorm, sq_abs, hfst]
    field_simp [hs1.ne', ht1.ne', hp1.ne']
    ring
  unfold deSitter4DiamondVolume ds4VolP
  dsimp only
  rw [hsig]
  have h1p : 1 + s * t / (1 - s * t) = (1 - s * t)⁻¹ := by
    field_simp [hp1.ne']
    ring
  have hfrac : s * t / (1 - s * t) / (1 + s * t / (1 - s * t)) = s * t := by
    rw [h1p]
    field_simp [hp1.ne']
  rw [hfrac, h1p, Real.log_inv]
  ring

private theorem cone_integral_of_bound {H : Event4 → ℝ} (hHm : Measurable H) {C R : ℝ}
    (hHb : ∀ z, |H z| ≤ C) (hHz : ∀ z : Event4, (R < |z.1| ∨ R < ‖z.2‖) → H z = 0) :
    2 * ∫ z in pastCone, H z =
      ∫ dir : Sphere2, (∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ),
        (v - u) ^ 2 / 2 * H (nullPoint (dir : Space3) (u, v))) ∂sphereMeasure := by
  let C0 : ℝ := max C 0
  have hC0 : ∀ z, |H z| ≤ C0 := fun z => (hHb z).trans (le_max_left _ _)
  have hcone_m : Measurable (coneIntegrand H) := hHm.indicator isOpen_pastCone.measurableSet
  have hbox_int : ∀ {α : Type} [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
      [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
      {e : α → Event4} (he : Continuous e) {w : α → ℝ} (hw : Continuous w)
      {K : Set α} (hK : IsCompact K) (hKm : MeasurableSet K) (hz : ∀ a, a ∉ K → H (e a) = 0),
      Integrable (fun a => w a * coneIntegrand H (e a)) μ := by
    intro α _ _ _ _ μ _ e he w hw K hK hKm hz
    obtain ⟨W, hW⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
    let M : ℝ := max W 0 * C0
    have hmeas : Measurable fun a => w a * coneIntegrand H (e a) :=
      hw.measurable.mul (hcone_m.comp he.measurable)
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
    have hsub : Integrable (fun a => w a * coneIntegrand H (e a)) (μ.restrict K) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem hKm] with a ha
      rw [Real.norm_eq_abs, abs_mul]
      have hwa : |w a| ≤ max W 0 := (hW a ha).trans (le_max_left _ _)
      have hca : |coneIntegrand H (e a)| ≤ C0 := by
        unfold coneIntegrand
        by_cases hp : e a ∈ pastCone
        · rw [indicator_of_mem hp]; exact hC0 (e a)
        · rw [indicator_of_notMem hp, abs_zero]; exact le_max_right _ _
      exact mul_le_mul hwa hca (abs_nonneg _) (le_max_right _ _)
    exact (integrable_indicator_iff hKm).mpr hsub
  have i1 : Integrable (coneIntegrand H) := by
    have h := hbox_int (μ := (volume : Measure Event4)) continuous_id (w := fun _ => 1)
      continuous_const
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_closedBall (0 : Space3) R))
      (measurableSet_Icc.prod measurableSet_closedBall) fun z hzK => by
        refine hHz _ ?_
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hzK ⟨abs_le.mp hcon.1, mem_closedBall_zero_iff.mpr hcon.2⟩
    simpa only [one_mul, id] using h
  have i2 : ∀ t : ℝ, Integrable (fun y : Space3 => coneIntegrand H (t, y)) := fun t => by
    have h := hbox_int (μ := (volume : Measure Space3))
      (e := fun y : Space3 => (t, y)) (by fun_prop) (w := fun _ => 1) continuous_const
      (isCompact_closedBall (0 : Space3) R) measurableSet_closedBall fun y hy => by
        refine hHz _ (Or.inr ?_)
        by_contra hcon
        exact hy (mem_closedBall_zero_iff.mpr (not_lt.mp hcon))
    simpa only [one_mul] using h
  have i3 : ∀ (t : ℝ) (dir : Sphere2),
      Integrable (fun r : ℝ => r ^ 2 * coneIntegrand H (t, r • (dir : Space3))) := fun t dir =>
    hbox_int (e := fun r : ℝ => (t, r • (dir : Space3))) (by fun_prop) (w := fun r => r ^ 2)
      (by fun_prop) (isCompact_Icc (a := -R) (b := R)) measurableSet_Icc fun r hr => by
        refine hHz _ (Or.inr ?_)
        by_contra hcon
        rw [not_lt, norm_smul_sphere] at hcon
        exact hr (abs_le.mp hcon)
  have i4 : Integrable (fun q : (ℝ × Sphere2) × ℝ =>
      q.2 ^ 2 * coneIntegrand H (q.1.1, q.2 • (q.1.2 : Space3)))
      (((volume : Measure ℝ).prod sphereMeasure).prod volume) :=
    hbox_int (e := fun q : (ℝ × Sphere2) × ℝ => (q.1.1, q.2 • (q.1.2 : Space3))) (by fun_prop)
      (w := fun q => q.2 ^ 2) (by fun_prop)
      (((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ).prod
        (isCompact_Icc (a := -R) (b := R)))
      ((measurableSet_Icc.prod MeasurableSet.univ).prod measurableSet_Icc) fun q hq => by
        refine hHz _ ?_
        by_contra hcon
        rw [not_or, not_lt, not_lt, norm_smul_sphere] at hcon
        exact hq ⟨⟨abs_le.mp hcon.1, mem_univ _⟩, abs_le.mp hcon.2⟩
  have i5 : ∀ dir : Sphere2, Integrable (fun p : ℝ × ℝ =>
      p.2 ^ 2 * coneIntegrand H (p.1, p.2 • (dir : Space3)))
      ((volume : Measure ℝ).prod volume) := fun dir =>
    hbox_int (e := fun p : ℝ × ℝ => (p.1, p.2 • (dir : Space3))) (by fun_prop)
      (w := fun p => p.2 ^ 2) (by fun_prop)
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R)))
      (measurableSet_Icc.prod measurableSet_Icc) fun p hp => by
        refine hHz _ ?_
        by_contra hcon
        rw [not_or, not_lt, not_lt, norm_smul_sphere] at hcon
        exact hp ⟨abs_le.mp hcon.1, abs_le.mp hcon.2⟩
  have hplane : ∀ dir : Sphere2,
      ∫ p : ℝ × ℝ, p.2 ^ 2 * coneIntegrand H (p.1, p.2 • (dir : Space3)) =
        ∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ),
          (v - u) ^ 2 / 2 * H (nullPoint (dir : Space3) (u, v)) := by
    intro dir
    have hint : Integrable (fun p : ℝ × ℝ =>
        p.2 ^ 2 * coneIntegrand H (p.1, p.2 • (dir : Space3))) := by
      rw [Measure.volume_eq_prod]
      exact i5 dir
    have hint' : Integrable (fun p : ℝ × ℝ => (nullMap p).2 ^ 2 *
        coneIntegrand H ((nullMap p).1, (nullMap p).2 • (dir : Space3))) := by
      have h := hint
      rw [← map_nullMap_volume] at h
      exact h.comp_measurable continuous_nullMap.measurable
    have hchange : ∫ p : ℝ × ℝ, p.2 ^ 2 * coneIntegrand H (p.1, p.2 • (dir : Space3)) =
        ∫ p : ℝ × ℝ, (nullMap p).2 ^ 2 *
          coneIntegrand H ((nullMap p).1, (nullMap p).2 • (dir : Space3)) := by
      conv_lhs => rw [← map_nullMap_volume]
      refine integral_map continuous_nullMap.measurable.aemeasurable ?_
      rw [map_nullMap_volume]
      exact hint.aestronglyMeasurable
    have hind : (fun p : ℝ × ℝ => (nullMap p).2 ^ 2 *
        coneIntegrand H ((nullMap p).1, (nullMap p).2 • (dir : Space3))) =
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator fun p => (p.2 - p.1) ^ 2 / 2 *
          H (nullPoint (dir : Space3) p) := by
      funext p
      by_cases hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
      · rw [indicator_of_mem hp, coneIntegrand,
          indicator_of_mem ((nullMap_mem_pastCone dir p).mpr hp)]
        congr 1
        simp only [nullMap]
        rw [mul_pow, invSqrtTwo_sq]
        ring
      · rw [indicator_of_notMem hp, coneIntegrand,
          indicator_of_notMem (fun h => hp ((nullMap_mem_pastCone dir p).mp h)), mul_zero]
    have hms : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      measurableSet_Ioi.prod measurableSet_Ioi
    rw [hind] at hint'
    rw [hchange, hind, integral_indicator hms, Measure.volume_eq_prod]
    refine setIntegral_prod _ ?_
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hms).mp hint'
  calc 2 * ∫ z in pastCone, H z
      = 2 * ∫ z, coneIntegrand H z := by
        rw [coneIntegrand, integral_indicator isOpen_pastCone.measurableSet]
    _ = 2 * ∫ t : ℝ, ∫ y : Space3, coneIntegrand H (t, y) := by
        rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact i1)]
    _ = ∫ t : ℝ, ∫ dir : Sphere2, (∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (dir : Space3)))
          ∂sphereMeasure := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        exact (integral_polar_signed (i2 t) (i3 t)).symm
    _ = ∫ dir : Sphere2, (∫ t : ℝ, ∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (dir : Space3)))
          ∂sphereMeasure :=
        integral_integral_swap (f := fun (t : ℝ) (dir : Sphere2) =>
          ∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (dir : Space3))) i4.integral_prod_left
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun dir => ?_)
        simp only
        rw [← hplane dir, Measure.volume_eq_prod]
        exact (integral_prod _ (i5 dir)).symm

private def ds4FracSubst (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Real.sqrt 2 / (1 - s) ^ 2) * F (Real.sqrt 2 * (s / (1 - s)))

private theorem integral_Ioi_eq_Ioo_frac (F : ℝ → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), F u = ∫ s in Set.Ioo (0 : ℝ) 1, ds4FracSubst F s := by
  unfold ds4FracSubst
  let g : ℝ → ℝ := fun s => Real.sqrt 2 * (s / (1 - s))
  let g' : ℝ → ℝ := fun s => Real.sqrt 2 / (1 - s) ^ 2
  have himg : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, g]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact mul_pos (Real.sqrt_pos.mpr two_pos) (div_pos hs0 (sub_pos.mpr hs1))
    · intro hu
      let a : ℝ := u / Real.sqrt 2
      have ha : 0 < a := div_pos hu (Real.sqrt_pos.mpr two_pos)
      refine ⟨a / (1 + a),
        ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have h1a : 1 + a ≠ 0 := by linarith
      have hsub : 1 - a / (1 + a) = (1 + a)⁻¹ := by field_simp [h1a]; ring
      rw [hsub, div_inv_eq_mul, div_mul_cancel₀ _ h1a]
      simp only [a]
      exact mul_div_cancel₀ u (Real.sqrt_pos.mpr two_pos).ne'
  have hinj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := by
    intro s hs t ht hst
    have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hs1 : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have h1 : s / (1 - s) = t / (1 - t) := mul_left_cancel₀ hsqrt hst
    rw [div_eq_div_iff hs1 ht1] at h1
    linarith
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Set.Ioo (0 : ℝ) 1) s := by
    intro s hs
    have hs1 : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hd : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - s) ^ 2) s := by
      have h1 := (hasDerivAt_id s).div ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) hs1
      exact h1.congr_deriv (by simp only [id_eq, Pi.sub_apply]; field_simp [hs1]; ring)
    exact ((hd.const_mul (Real.sqrt 2)).congr_deriv (by simp only [g']; ring)).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hpos : 0 < g' s := div_pos (Real.sqrt_pos.mpr two_pos) (sq_pos_of_pos (sub_pos.mpr hs.2))
  rw [abs_of_pos hpos, smul_eq_mul]

private def ds4STIntegrand (D : Set Event4) (G : Event4 → ℝ) (dir : Sphere2) (s t : ℝ) : ℝ :=
  D.indicator G (ds4PointST (dir : Space3) s t) * ((t - s) ^ 2 / (1 - s * t) ^ 4)

private theorem integral_openInterval_deSitter4_eq_st {T : ℝ} {dvec : Space3}
    {G : Event4 → ℝ} (hGm : Measurable G) {C : ℝ}
    (hGb : ∀ y ∈ openInterval (-1 - T, dvec) (-1, 0), |G y| ≤ C) :
    ∫ y in openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)), G y ∂deSitter4Measure 1 =
      ∫ dir : Sphere2, (∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1,
        ds4STIntegrand (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))) G dir s t)
        ∂sphereMeasure := by
  unfold ds4STIntegrand
  let p1 : Event4 := ((-1 - T : ℝ), dvec)
  let x1 : Event4 := ((-1 : ℝ), (0 : Space3))
  let D : Set Event4 := openInterval p1 x1
  have hDm : MeasurableSet D := (isOpen_openInterval p1 x1).measurableSet
  let H : Event4 → ℝ := fun z => D.indicator (fun y => (y.1 ^ 4)⁻¹ * G y) (x1 + z)
  have hHm : Measurable H := by
    have h1 : Measurable fun y : Event4 => (y.1 ^ 4)⁻¹ * G y :=
      ((measurable_fst.pow_const 4).inv).mul hGm
    exact (h1.indicator hDm).comp (measurable_const.add measurable_id)
  have hHb : ∀ z, |H z| ≤ max C 0 := fun z => by
    unfold H
    by_cases hz : x1 + z ∈ D
    · rw [indicator_of_mem hz, abs_mul]
      have hy1 : (x1 + z).1 < -1 := by
        have hn : 0 ≤ ‖x1.2 - (x1 + z).2‖ := norm_nonneg _
        linarith [hz.2]
      have hpow : 1 ≤ ((x1 + z).1) ^ 4 := by
        have hneg : 1 ≤ -((x1 + z).1) := by linarith
        have h4 : (1 : ℝ) ^ 4 ≤ (-((x1 + z).1)) ^ 4 := pow_le_pow_left₀ zero_le_one hneg 4
        linarith [show (-((x1 + z).1)) ^ 4 = ((x1 + z).1) ^ 4 by ring]
      have hinv_le : |((x1 + z).1 ^ 4)⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ hpow
      calc |((x1 + z).1 ^ 4)⁻¹| * |G (x1 + z)|
          ≤ 1 * max C 0 := mul_le_mul hinv_le ((hGb _ hz).trans (le_max_left _ _))
            (abs_nonneg _) zero_le_one
        _ = max C 0 := one_mul _
    · rw [indicator_of_notMem hz, abs_zero]
      exact le_max_right _ _
  have hHz : ∀ z : Event4, (T < |z.1| ∨ T < ‖z.2‖) → H z = 0 := by
    intro z hz
    unfold H
    refine indicator_of_notMem (fun hmem => ?_) _
    have h1 : ‖(x1 + z).2 - p1.2‖ < (x1 + z).1 - p1.1 := hmem.1
    have h2 : ‖x1.2 - (x1 + z).2‖ < x1.1 - (x1 + z).1 := hmem.2
    have hn1 : 0 ≤ ‖(x1 + z).2 - p1.2‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖x1.2 - (x1 + z).2‖ := norm_nonneg _
    have hz1 : -T < z.1 ∧ z.1 < 0 := by
      simp only [x1, p1, Prod.fst_add] at h1 h2
      constructor <;> linarith
    have hz2 : ‖z.2‖ < T := by
      simp only [x1, Prod.fst_add, Prod.snd_add, sub_add_cancel_left, norm_neg] at h2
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
    rw [← integral_add_left_eq_self _ x1, ← integral_indicator isOpen_pastCone.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hp : z ∈ pastCone
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      refine indicator_of_notMem (fun hmem => hp ?_) _
      have h2 : ‖x1.2 - (x1 + z).2‖ < x1.1 - (x1 + z).1 := hmem.2
      simp only [Prod.fst_add, Prod.snd_add, sub_add_cancel_left, norm_neg] at h2
      exact h2
  have hcone := cone_integral_of_bound hHm hHb hHz
  rw [hLHS]
  have h2eq : 2 * ∫ z in pastCone, H z =
      2 * ∫ dir : Sphere2, (∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1,
        D.indicator G (ds4PointST (dir : Space3) s t) *
          ((t - s) ^ 2 / (1 - s * t) ^ 4)) ∂sphereMeasure := by
    rw [hcone, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun dir => ?_)
    dsimp only
    rw [integral_Ioi_eq_Ioo_frac, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    dsimp only [ds4FracSubst]
    rw [integral_Ioi_eq_Ioo_frac, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    dsimp only [ds4FracSubst]
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hp1 : 0 < 1 - s * t := by nlinarith [hs.1, hs.2, ht.1, ht.2]
    have hpt : x1 + nullPoint (dir : Space3)
        (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t))) =
        ds4PointST (dir : Space3) s t := by
      have hi : invSqrtTwo * Real.sqrt 2 = 1 :=
        inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'
      refine Prod.ext ?_ ?_
      · simp only [x1, nullPoint, nullMap, ds4PointST, Prod.fst_add]
        have h1 : invSqrtTwo * (Real.sqrt 2 * (s / (1 - s)) + Real.sqrt 2 * (t / (1 - t))) =
            s / (1 - s) + t / (1 - t) := by
          rw [← mul_add, ← mul_assoc, hi, one_mul]
        rw [h1]
        ring
      · simp only [x1, nullPoint, nullMap, ds4PointST, Prod.snd_add, zero_add]
        congr 1
        rw [← mul_sub, ← mul_assoc, hi, one_mul]
    simp only [H, hpt]
    by_cases hmem : ds4PointST (dir : Space3) s t ∈ D
    · rw [indicator_of_mem hmem, indicator_of_mem hmem,
        ds4PointST_fst_eq _ hs.2.ne ht.2.ne]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      have hnum : (Real.sqrt 2 * (t / (1 - t)) - Real.sqrt 2 * (s / (1 - s))) ^ 2 =
          2 * ((t - s) / ((1 - s) * (1 - t))) ^ 2 := by
        have hsub : Real.sqrt 2 * (t / (1 - t)) - Real.sqrt 2 * (s / (1 - s)) =
            Real.sqrt 2 * ((t - s) / ((1 - s) * (1 - t))) := by
          field_simp [hs1.ne', ht1.ne']
          ring
        rw [hsub, mul_pow, hsq2]
      rw [hnum]
      have hprod : Real.sqrt 2 / (1 - s) ^ 2 * (Real.sqrt 2 / (1 - t) ^ 2) =
          2 / ((1 - s) ^ 2 * (1 - t) ^ 2) := by
        rw [div_mul_div_comm, ← sq, hsq2]
      have hlhs : Real.sqrt 2 / (1 - s) ^ 2 *
          (Real.sqrt 2 / (1 - t) ^ 2 *
            (2 * ((t - s) / ((1 - s) * (1 - t))) ^ 2 / 2 *
              (((-((1 - s * t) / ((1 - s) * (1 - t)))) ^ 4)⁻¹ *
                G (ds4PointST (dir : Space3) s t)))) =
          (Real.sqrt 2 / (1 - s) ^ 2 * (Real.sqrt 2 / (1 - t) ^ 2)) *
            ((t - s) / ((1 - s) * (1 - t))) ^ 2 *
            ((-((1 - s * t) / ((1 - s) * (1 - t)))) ^ 4)⁻¹ *
            G (ds4PointST (dir : Space3) s t) := by ring
      rw [hlhs, hprod]
      field_simp [hs1.ne', ht1.ne', hp1.ne']
    · simp only [indicator_of_notMem hmem, mul_zero, zero_mul]
  linarith

private theorem ds4VolP_strictMono : StrictMonoOn ds4VolP (Set.Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
  · refine continuousOn_const.mul ?_
    refine ((Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun x (hx : x ∈ Set.Ico (0 : ℝ) 1) => sub_ne_zero.mpr hx.2.ne').neg).sub continuousOn_id
  · intro x hx
    rw [interior_Ico] at hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h1 : HasDerivAt (fun t : ℝ => -Real.log (1 - t) - t) (x / (1 - x)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
        hsub.log hx1.ne'
      have hneg := (hlog.neg).sub (hasDerivAt_id x)
      refine hneg.congr_deriv ?_
      field_simp [hx1.ne']
      ring
    have hd : HasDerivAt ds4VolP (4 * Real.pi / 3 * (x / (1 - x))) x :=
      h1.const_mul (4 * Real.pi / 3)
    rw [hd.deriv]
    exact mul_pos (by positivity) (div_pos hx.1 hx1)

private theorem ds4VolP_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < ds4VolP q := by
  have h0 : ds4VolP 0 = 0 := by unfold ds4VolP; simp
  rw [← h0]
  exact ds4VolP_strictMono ⟨le_refl 0, zero_lt_one⟩ ⟨hq0.le, hq1⟩ hq0

private theorem abs_layerKernel_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |layerKernel ξ| ≤ 150 * Real.exp (-(ξ / 2)) := by
  let x : ℝ := ξ / 2
  have hx : 0 ≤ x := by positivity
  have he0 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have he1 : x ≤ Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx 1
    simpa [Nat.factorial] using this
  have he2 : x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx 2
    simpa [Nat.factorial] using this
  have he3 : x ^ 3 / 6 ≤ Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx 3
    simpa [Nat.factorial] using this
  have hpoly : |layerPolynomial ξ| ≤ 150 * Real.exp x := by
    have hξx : ξ = 2 * x := by simp only [x]; ring
    rw [layerPolynomial, hξx]
    have h1 : |1 - 9 * (2 * x) + 8 * (2 * x) ^ 2 - 4 / 3 * (2 * x) ^ 3| ≤
        1 + 18 * x + 32 * x ^ 2 + 32 / 3 * x ^ 3 := by
      have ha1 : |1 - 9 * (2 * x) + 8 * (2 * x) ^ 2 - 4 / 3 * (2 * x) ^ 3| ≤
          |1 - 9 * (2 * x) + 8 * (2 * x) ^ 2| + |4 / 3 * (2 * x) ^ 3| := abs_sub _ _
      have ha2 : |1 - 9 * (2 * x) + 8 * (2 * x) ^ 2| ≤
          |1 - 9 * (2 * x)| + |8 * (2 * x) ^ 2| := abs_add_le _ _
      have ha3 : |1 - 9 * (2 * x)| ≤ |(1 : ℝ)| + |9 * (2 * x)| := abs_sub _ _
      have hp1 : |9 * (2 * x)| = 18 * x := by rw [abs_of_nonneg (by positivity)]; ring
      have hp2 : |8 * (2 * x) ^ 2| = 32 * x ^ 2 := by rw [abs_of_nonneg (by positivity)]; ring
      have hp3 : |4 / 3 * (2 * x) ^ 3| = 32 / 3 * x ^ 3 := by
        rw [abs_of_nonneg (by positivity)]; ring
      linarith [abs_one (α := ℝ)]
    linarith
  rw [layerKernel, abs_mul, abs_of_pos (Real.exp_pos (-ξ))]
  have hexp : Real.exp x * Real.exp (-ξ) = Real.exp (-(ξ / 2)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [x]; ring
  calc |layerPolynomial ξ| * Real.exp (-ξ)
      ≤ (150 * Real.exp x) * Real.exp (-ξ) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = 150 * Real.exp (-(ξ / 2)) := by rw [mul_assoc, hexp]

private theorem sqrt_mul_exp_neg_le {ρ V₀ : ℝ} (hρ : 0 ≤ ρ) (hV₀ : 0 < V₀) :
    Real.sqrt ρ * ρ * Real.exp (-(ρ * V₀ / 2)) ≤ 1 + 8 / V₀ ^ 2 := by
  have h1 : Real.sqrt ρ * ρ ≤ 1 + ρ ^ 2 := by
    by_cases h : ρ ≤ 1
    · have hs : Real.sqrt ρ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h
      nlinarith [Real.sqrt_nonneg ρ, sq_nonneg ρ]
    · push Not at h
      have hs : Real.sqrt ρ ≤ ρ := by
        calc Real.sqrt ρ ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = ρ := Real.sqrt_sq hρ
      nlinarith [Real.sqrt_nonneg ρ]
  have he1 : Real.exp (-(ρ * V₀ / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he2 : ρ ^ 2 * Real.exp (-(ρ * V₀ / 2)) ≤ 8 / V₀ ^ 2 := by
    have hp := Real.pow_div_factorial_le_exp (ρ * V₀ / 2) (by positivity) 2
    simp only [Nat.factorial] at hp
    have hinv : Real.exp (-(ρ * V₀ / 2)) = (Real.exp (ρ * V₀ / 2))⁻¹ := Real.exp_neg _
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hmul : (8 / V₀ ^ 2) * ((ρ * V₀ / 2) ^ 2 / 2) = ρ ^ 2 := by field_simp [hV₀.ne']; ring
    calc ρ ^ 2 = (8 / V₀ ^ 2) * ((ρ * V₀ / 2) ^ 2 / 2) := hmul.symm
      _ ≤ (8 / V₀ ^ 2) * Real.exp (ρ * V₀ / 2) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(ρ * V₀ / 2))).le
  linarith

private def ds4SqrtExpDecay (V₀ ρ : ℝ) : ℝ :=
  Real.sqrt ρ * ρ * Real.exp (-(ρ * V₀ / 2))

private def ds4TailTerm (T : ℝ) (dvec : Space3) (q₀ : ℝ) (φ : Event4 → ℝ) (ρ : ℝ) : ℝ :=
  ds4KernelFactor * Real.sqrt ρ *
    (ρ * ∫ y in openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)) ∩
        {y | ds4VolP q₀ ≤ deSitter4DiamondVolume 1 y (-1, 0)},
      layerKernel (ρ * deSitter4DiamondVolume 1 y (-1, 0)) * φ y ∂deSitter4Measure 1)

private theorem tendsto_sqrt_mul_exp_neg_zero {V₀ : ℝ} (hV₀ : 0 < V₀) :
    Tendsto (ds4SqrtExpDecay V₀) atTop (𝓝 0) := by
  unfold ds4SqrtExpDecay
  have hc : 0 < V₀ / 2 := by positivity
  have hlin : Tendsto (fun ρ : ℝ => (V₀ / 2) * ρ) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h0 : Tendsto (fun ρ : ℝ => Real.exp (-(ρ * V₀ / 2))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hlin
    refine h.congr fun ρ => ?_
    simp only [Function.comp_apply, pow_zero, one_mul]
    congr 1; ring
  have h2 : Tendsto (fun ρ : ℝ => ρ ^ 2 * Real.exp (-(ρ * V₀ / 2))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hlin).div_const ((V₀ / 2) ^ 2)
    rw [zero_div] at h
    refine h.congr fun ρ => ?_
    simp only [Function.comp_apply]
    have hne : (V₀ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have heq : -((V₀ / 2) * ρ) = -(ρ * V₀ / 2) := by ring
    rw [heq, mul_pow]
    field_simp [hne]
  have hsum : Tendsto (fun ρ : ℝ => (1 + ρ ^ 2) * Real.exp (-(ρ * V₀ / 2))) atTop (𝓝 0) := by
    simpa only [add_mul, one_mul, add_zero] using h0.add h2
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg ρ) hρ) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    have h1 : Real.sqrt ρ * ρ ≤ 1 + ρ ^ 2 := by
      by_cases h : ρ ≤ 1
      · have hs : Real.sqrt ρ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h
        nlinarith [Real.sqrt_nonneg ρ, sq_nonneg ρ]
      · push Not at h
        have hs : Real.sqrt ρ ≤ ρ := by
          calc Real.sqrt ρ ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = ρ := Real.sqrt_sq hρ
        nlinarith [Real.sqrt_nonneg ρ]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private theorem ds4_tail_integral_bound {T : ℝ} {dvec : Space3} (hd : ‖dvec‖ < T)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) {φ : Event4 → ℝ}
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y ∈ openInterval (-1 - T, dvec) (-1, 0), |φ y| ≤ C)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |ds4TailTerm T dvec q₀ φ ρ| ≤
      ds4KernelFactor * (150 * C * deSitter4DiamondVolume 1 (-1 - T, dvec) (-1, 0)) *
        ds4SqrtExpDecay (ds4VolP q₀) ρ := by
  unfold ds4TailTerm ds4KernelFactor ds4SqrtExpDecay
  let D : Set Event4 := openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))
  let D_far : Set Event4 := D ∩ {y | ds4VolP q₀ ≤ deSitter4DiamondVolume 1 y (-1, 0)}
  have hx1 : ((-1 : ℝ), (0 : Space3)).1 < 0 := by norm_num
  have hpx1 : ((-1 - T : ℝ), dvec) ∈ chronologicalPast ((-1 : ℝ), (0 : Space3)) := by
    change ‖(0 : Space3) - dvec‖ < (-1 : ℝ) - (-1 - T)
    rw [zero_sub, norm_neg]
    linarith
  have hfin : IsFiniteMeasure ((deSitter4Measure 1).restrict D) :=
    isFiniteMeasure_deSitter4Measure_openInterval one_pos hx1
  have hD_lt : (deSitter4Measure 1) D < ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_lt_top ((deSitter4Measure 1).restrict D) Set.univ
  have hD_far_lt : (deSitter4Measure 1) D_far < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt hD_lt
  have hB : 0 ≤ 150 * Real.exp (-(ρ * ds4VolP q₀ / 2)) * C := by positivity
  have hint_bound : ‖∫ y in D_far, layerKernel (ρ * deSitter4DiamondVolume 1 y (-1, 0)) * φ y
      ∂deSitter4Measure 1‖ ≤
      150 * Real.exp (-(ρ * ds4VolP q₀ / 2)) * C * (deSitter4Measure 1).real D_far := by
    refine norm_setIntegral_le_of_norm_le_const hD_far_lt fun y hy => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hVge : ds4VolP q₀ ≤ deSitter4DiamondVolume 1 y (-1, 0) := hy.2
    have hVnn : 0 ≤ deSitter4DiamondVolume 1 y (-1, 0) := (ds4VolP_pos hq₀ hq₀1).le.trans hVge
    have hk1 := abs_layerKernel_le (mul_nonneg hρ hVnn)
    have hk2 : Real.exp (-(ρ * deSitter4DiamondVolume 1 y (-1, 0) / 2)) ≤
        Real.exp (-(ρ * ds4VolP q₀ / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hk : |layerKernel (ρ * deSitter4DiamondVolume 1 y (-1, 0))| ≤
        150 * Real.exp (-(ρ * ds4VolP q₀ / 2)) := hk1.trans (by linarith)
    exact mul_le_mul hk (hC y hy.1) (abs_nonneg _) (by positivity)
  have hmeas_le : (deSitter4Measure 1).real D_far ≤
      deSitter4DiamondVolume 1 (-1 - T, dvec) (-1, 0) := by
    rw [← deSitter4Measure_openInterval_eq one_pos hx1 hpx1]
    exact measureReal_mono Set.inter_subset_left hD_lt.ne
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.sqrt 6),
    abs_of_nonneg (Real.sqrt_nonneg ρ), abs_of_nonneg hρ, ← Real.norm_eq_abs]
  have h1 : ‖∫ y in D_far, layerKernel (ρ * deSitter4DiamondVolume 1 y (-1, 0)) * φ y
      ∂deSitter4Measure 1‖ ≤
      150 * Real.exp (-(ρ * ds4VolP q₀ / 2)) * C *
        deSitter4DiamondVolume 1 (-1 - T, dvec) (-1, 0) :=
    hint_bound.trans (mul_le_mul_of_nonneg_left hmeas_le hB)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / Real.sqrt 6 * Real.sqrt ρ * ρ)
  linarith

private theorem ds4_tail_integral_tendsto_zero {T : ℝ} {dvec : Space3} (hd : ‖dvec‖ < T)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) {φ : Event4 → ℝ}
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y ∈ openInterval (-1 - T, dvec) (-1, 0), |φ y| ≤ C) :
    Tendsto (ds4TailTerm T dvec q₀ φ) atTop (𝓝 0) := by
  have hlim := (tendsto_sqrt_mul_exp_neg_zero (ds4VolP_pos hq₀ hq₀1)).const_mul
    (ds4KernelFactor * (150 * C * deSitter4DiamondVolume 1 (-1 - T, dvec) (-1, 0)))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
  rw [Real.norm_eq_abs]
  exact ds4_tail_integral_bound hd hq₀ hq₀1 hC0 hC hρ

private def ds4Profile (D : Set Event4) (φ : Event4 → ℝ) (q : ℝ) : ℝ :=
  (8 * Real.pi)⁻¹ * ∫ dir : Sphere2, (∫ t in Set.Ioo q 1,
    D.indicator φ (ds4PointST (dir : Space3) (q / t) t) *
      ((t - q / t) ^ 2 / (t * (1 - q) ^ 4))) ∂sphereMeasure

private theorem integral_Ioo_kernel_weight_abs_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ t in Set.Ioo q 1, ds4RadialKernel q t ≤ 1 := by
  unfold ds4RadialKernel
  have hle : ∀ t ∈ Set.Ioo q 1, (t - q / t) ^ 2 / t ≤ t + q ^ 2 / t ^ 3 := by
    intro t ht
    have ht0 : 0 < t := hq0.trans ht.1
    have hqt : 0 ≤ 2 * (q / t) := by positivity
    have heq : (t - q / t) ^ 2 / t = t - 2 * (q / t) + q ^ 2 / t ^ 3 := by
      field_simp [ht0.ne']; ring
    linarith
  have hcont1 : ContinuousOn (fun t : ℝ => (t - q / t) ^ 2 / t) (Set.Icc q 1) := by
    refine ContinuousOn.div ?_ continuousOn_id fun t (ht : t ∈ Set.Icc q 1) =>
      (hq0.trans_le ht.1).ne'
    exact (continuousOn_id.sub (continuousOn_const.div continuousOn_id
      fun t (ht : t ∈ Set.Icc q 1) => (hq0.trans_le ht.1).ne')).pow 2
  have hcont2 : ContinuousOn (fun t : ℝ => t + q ^ 2 / t ^ 3) (Set.Icc q 1) :=
    continuousOn_id.add (continuousOn_const.div (continuousOn_id.pow 3)
      fun t ht => pow_ne_zero 3 (hq0.trans_le ht.1).ne')
  have hi1 : IntegrableOn (fun t : ℝ => (t - q / t) ^ 2 / t) (Set.Ioo q 1) :=
    (hcont1.integrableOn_Icc (μ := (volume : Measure ℝ))).mono_set Set.Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun t : ℝ => t + q ^ 2 / t ^ 3) (Set.Ioo q 1) :=
    (hcont2.integrableOn_Icc (μ := (volume : Measure ℝ))).mono_set Set.Ioo_subset_Icc_self
  have hmono : ∫ t in Set.Ioo q 1, (t - q / t) ^ 2 / t ≤
      ∫ t in Set.Ioo q 1, (t + q ^ 2 / t ^ 3) :=
    setIntegral_mono_on hi1 hi2 measurableSet_Ioo hle
  have hval : ∫ t in Set.Ioo q 1, (t + q ^ 2 / t ^ 3) = 1 - q ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq1.le]
    have hd : ∀ t ∈ Set.uIcc q 1,
        HasDerivAt (fun x : ℝ => x ^ 2 / 2 - q ^ 2 / (2 * x ^ 2)) (t + q ^ 2 / t ^ 3) t := by
      intro t ht
      rw [Set.uIcc_of_le hq1.le] at ht
      have ht0 : 0 < t := hq0.trans_le ht.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => q ^ 2 / (2 * x ^ 2)) (-(q ^ 2 / t ^ 3)) t := by
        have hden : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
          simpa using ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv (by ring)
        have hdiv := (hasDerivAt_const t (q ^ 2)).div hden (by positivity)
        refine hdiv.congr_deriv ?_
        field_simp [ht0.ne']; ring
      exact (h1.sub h2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont2.intervalIntegrable_of_Icc hq1.le)]
    field_simp [hq0.ne']; ring
  linarith [sq_nonneg q]

private theorem integral_openInterval_near_eq_profile {T : ℝ} {dvec : Space3}
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) {φ : Event4 → ℝ} (hφm : Measurable φ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y ∈ openInterval (-1 - T, dvec) (-1, 0), |φ y| ≤ C)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let D : Set Event4 := openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))
    let D_near : Set Event4 := D ∩ {y | deSitter4DiamondVolume 1 y (-1, 0) < ds4VolP q₀}
    ∫ y in D_near, layerKernel (ρ * deSitter4DiamondVolume 1 y (-1, 0)) * φ y
        ∂deSitter4Measure 1 =
      8 * Real.pi * ∫ q in Set.Ioo (0 : ℝ) q₀,
        ds4Profile D φ q * layerKernel (ρ * ds4VolP q) := by
  intro D D_near
  have hDm : MeasurableSet D := (isOpen_openInterval _ _).measurableSet
  have hV_meas : Measurable (fun y : Event4 => deSitter4DiamondVolume 1 y (-1, 0)) := by
    unfold deSitter4DiamondVolume; fun_prop
  have hD_near_m : MeasurableSet D_near :=
    hDm.inter (measurableSet_lt hV_meas measurable_const)
  let G : Event4 → ℝ := D_near.indicator
    fun y => layerKernel (ρ * deSitter4DiamondVolume 1 y (-1, 0)) * φ y
  have hGm : Measurable G :=
    (((continuous_cubicKernel.measurable.comp (measurable_const.mul hV_meas)).mul hφm).indicator
      hD_near_m)
  have hGb : ∀ y ∈ D, |G y| ≤ 150 * C := fun y hy => by
    unfold G
    by_cases hn : y ∈ D_near
    · rw [indicator_of_mem hn, abs_mul]
      have hx1 : ((-1 : ℝ), (0 : Space3)).1 < 0 := by norm_num
      have hVnn : 0 ≤ deSitter4DiamondVolume 1 y (-1, 0) := by
        rw [← deSitter4Measure_openInterval_eq one_pos hx1 hy.2]
        exact ENNReal.toReal_nonneg
      have hk := (abs_layerKernel_le (mul_nonneg hρ hVnn)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) (by norm_num))
      rw [mul_one] at hk
      exact mul_le_mul hk (hC y hy) (abs_nonneg _) (by norm_num)
    · rw [indicator_of_notMem hn, abs_zero]
      positivity
  have hnear_eq : ∫ y in D_near, layerKernel (ρ * deSitter4DiamondVolume 1 y (-1, 0)) * φ y
      ∂deSitter4Measure 1 = ∫ y in D, G y ∂deSitter4Measure 1 := by
    rw [setIntegral_indicator hD_near_m, Set.inter_eq_right.mpr Set.inter_subset_left]
  rw [hnear_eq, integral_openInterval_deSitter4_eq_st hGm hGb]
  dsimp only [ds4STIntegrand]
  let F : Sphere2 → ℝ → ℝ → ℝ := fun dir q t =>
    (Set.Ioo q 1).indicator (fun t =>
      D.indicator φ (ds4PointST (dir : Space3) (q / t) t) *
        ((t - q / t) ^ 2 / (t * (1 - q) ^ 4)) * layerKernel (ρ * ds4VolP q)) t
  have hF_meas : Measurable (fun p : (Sphere2 × ℝ) × ℝ => F p.1.1 p.1.2 p.2) := by
    unfold F
    have hpt : Measurable (fun p : (Sphere2 × ℝ) × ℝ =>
        ds4PointST (p.1.1 : Space3) (p.1.2 / p.2) p.2) := by
      unfold ds4PointST; fun_prop
    have hds4VolP_m : Measurable ds4VolP := by unfold ds4VolP; fun_prop
    have hkern : Measurable (fun p : (Sphere2 × ℝ) × ℝ =>
        layerKernel (ρ * ds4VolP p.1.2)) :=
      continuous_cubicKernel.measurable.comp
        (measurable_const.mul (hds4VolP_m.comp (measurable_snd.comp measurable_fst)))
    have hbody : Measurable (fun p : (Sphere2 × ℝ) × ℝ =>
        D.indicator φ (ds4PointST (p.1.1 : Space3) (p.1.2 / p.2) p.2) *
          ((p.2 - p.1.2 / p.2) ^ 2 / (p.2 * (1 - p.1.2) ^ 4)) *
          layerKernel (ρ * ds4VolP p.1.2)) :=
      (((hφm.indicator hDm).comp hpt).mul (by fun_prop)).mul hkern
    have hset : MeasurableSet {p : (Sphere2 × ℝ) × ℝ | p.2 ∈ Set.Ioo p.1.2 1} :=
      (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)
    have heq : (fun p : (Sphere2 × ℝ) × ℝ => F p.1.1 p.1.2 p.2) =
        {p : (Sphere2 × ℝ) × ℝ | p.2 ∈ Set.Ioo p.1.2 1}.indicator (fun p =>
          D.indicator φ (ds4PointST (p.1.1 : Space3) (p.1.2 / p.2) p.2) *
            ((p.2 - p.1.2 / p.2) ^ 2 / (p.2 * (1 - p.1.2) ^ 4)) *
            layerKernel (ρ * ds4VolP p.1.2)) := by
      funext p
      by_cases hp : p.2 ∈ Set.Ioo p.1.2 1
      · rw [indicator_of_mem (show p ∈ {p : (Sphere2 × ℝ) × ℝ | p.2 ∈ Set.Ioo p.1.2 1} from hp)]
        simp only [F, indicator_of_mem hp]
      · rw [indicator_of_notMem
          (show p ∉ {p : (Sphere2 × ℝ) × ℝ | p.2 ∈ Set.Ioo p.1.2 1} from hp)]
        simp only [F, indicator_of_notMem hp]
    rw [heq]
    exact hbody.indicator hset
  let M₀ : ℝ := 150 * C / (1 - q₀) ^ 4
  have hM₀_nn : 0 ≤ M₀ := by
    have h1q : 0 < 1 - q₀ := sub_pos.mpr hq₀1
    positivity
  have hF_bound : ∀ dir : Sphere2, ∀ q ∈ Set.Ioo (0 : ℝ) q₀, ∀ t : ℝ,
      |F dir q t| ≤ M₀ * (Set.Ioo q 1).indicator (fun t => (t - q / t) ^ 2 / t) t := by
    intro dir q hq t
    unfold F
    by_cases ht : t ∈ Set.Ioo q 1
    · rw [indicator_of_mem ht, indicator_of_mem ht, abs_mul, abs_mul]
      have hq1 : q < 1 := hq.2.trans hq₀1
      have ht0 : 0 < t := hq.1.trans ht.1
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      have h1q0 : 0 < 1 - q₀ := sub_pos.mpr hq₀1
      have hφ_le : |D.indicator φ (ds4PointST (dir : Space3) (q / t) t)| ≤ C := by
        by_cases hm : ds4PointST (dir : Space3) (q / t) t ∈ D
        · rw [indicator_of_mem hm]; exact hC _ hm
        · rw [indicator_of_notMem hm, abs_zero]; exact hC0
      have hk_le : |layerKernel (ρ * ds4VolP q)| ≤ 150 := by
        have hVnn : 0 ≤ ds4VolP q := (ds4VolP_pos hq.1 hq1).le
        exact (abs_layerKernel_le (mul_nonneg hρ hVnn)).trans
          (by linarith [Real.exp_le_one_iff.mpr (show -(ρ * ds4VolP q / 2) ≤ 0 by nlinarith)])
      have hpow : (1 - q) ^ 4 ≥ (1 - q₀) ^ 4 := pow_le_pow_left₀ h1q0.le (by linarith [hq.2]) 4
      have hinv_le : ((1 - q) ^ 4)⁻¹ ≤ ((1 - q₀) ^ 4)⁻¹ :=
        inv_anti₀ (pow_pos h1q0 4) hpow
      have hwt_nn : 0 ≤ (t - q / t) ^ 2 / (t * (1 - q) ^ 4) := by positivity
      rw [abs_of_nonneg hwt_nn]
      have hsplit : (t - q / t) ^ 2 / (t * (1 - q) ^ 4) =
          ((1 - q) ^ 4)⁻¹ * ((t - q / t) ^ 2 / t) := by
        field_simp [ht0.ne', h1q.ne']
      rw [hsplit]
      have h1 : |D.indicator φ (ds4PointST (dir : Space3) (q / t) t)| *
            (((1 - q) ^ 4)⁻¹ * ((t - q / t) ^ 2 / t)) *
            |layerKernel (ρ * ds4VolP q)| ≤
          C * (((1 - q₀) ^ 4)⁻¹ * ((t - q / t) ^ 2 / t)) * 150 := by
        have ha : |D.indicator φ (ds4PointST (dir : Space3) (q / t) t)| *
              (((1 - q) ^ 4)⁻¹ * ((t - q / t) ^ 2 / t)) ≤
            C * (((1 - q₀) ^ 4)⁻¹ * ((t - q / t) ^ 2 / t)) :=
          mul_le_mul hφ_le (mul_le_mul_of_nonneg_right hinv_le (by positivity))
            (by positivity) hC0
        exact mul_le_mul ha hk_le (abs_nonneg _) (by positivity)
      calc _ ≤ C * (((1 - q₀) ^ 4)⁻¹ * ((t - q / t) ^ 2 / t)) * 150 := h1
        _ = M₀ * ((t - q / t) ^ 2 / t) := by simp only [M₀]; ring
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, abs_zero, mul_zero]
  have hwt_int : ∀ q ∈ Set.Ioo (0 : ℝ) q₀,
      IntegrableOn (fun t : ℝ => (Set.Ioo q 1).indicator (fun t => (t - q / t) ^ 2 / t) t)
        (Set.Ioo (0 : ℝ) 1) ∧
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (Set.Ioo q 1).indicator (fun t => (t - q / t) ^ 2 / t) t ≤ 1 := by
    intro q hq
    have hq1 : q < 1 := hq.2.trans hq₀1
    have hsub : Set.Ioo q 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨hq.1.trans ht.1, ht.2⟩
    have hcont : ContinuousOn (fun t : ℝ => (t - q / t) ^ 2 / t) (Set.Icc q 1) := by
      refine ContinuousOn.div ?_ continuousOn_id fun t (ht : t ∈ Set.Icc q 1) =>
        (hq.1.trans_le ht.1).ne'
      exact (continuousOn_id.sub (continuousOn_const.div continuousOn_id
        fun t (ht : t ∈ Set.Icc q 1) => (hq.1.trans_le ht.1).ne')).pow 2
    have hi : IntegrableOn (fun t : ℝ => (t - q / t) ^ 2 / t) (Set.Ioo q 1) :=
      (hcont.integrableOn_Icc (μ := (volume : Measure ℝ))).mono_set Set.Ioo_subset_Icc_self
    refine ⟨?_, ?_⟩
    · exact ((integrable_indicator_iff measurableSet_Ioo).mpr hi).integrableOn
    · rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
      exact integral_Ioo_kernel_weight_abs_le hq.1 hq1
  have hF_int_qt : ∀ dir : Sphere2,
      Integrable (fun p : ℝ × ℝ => F dir p.1 p.2)
        ((volume.restrict (Set.Ioo (0 : ℝ) q₀)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    intro dir
    have hm : Measurable (fun p : ℝ × ℝ => F dir p.1 p.2) :=
      hF_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have hmi : Measurable (fun t : ℝ => F dir q t) :=
        hm.comp (measurable_const.prodMk measurable_id)
      exact ((hwt_int q hq).1.const_mul M₀).mono' hmi.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hF_bound dir q hq t)
    · have hmeas_n : Measurable (fun q : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1, ‖F dir q t‖) :=
        hm.norm.stronglyMeasurable.integral_prod_right'.measurable
      refine Integrable.of_bound hmeas_n.aestronglyMeasurable M₀ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hmi : Measurable (fun t : ℝ => F dir q t) :=
        hm.comp (measurable_const.prodMk measurable_id)
      have hint_f : IntegrableOn (fun t : ℝ => F dir q t) (Set.Ioo (0 : ℝ) 1) :=
        ((hwt_int q hq).1.const_mul M₀).mono' hmi.aestronglyMeasurable
          (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hF_bound dir q hq t)
      calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F dir q t‖
          ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
              M₀ * (Set.Ioo q 1).indicator (fun t => (t - q / t) ^ 2 / t) t :=
            setIntegral_mono_on hint_f.norm ((hwt_int q hq).1.const_mul M₀) measurableSet_Ioo
              fun t _ => by rw [Real.norm_eq_abs]; exact hF_bound dir q hq t
        _ = M₀ * ∫ t in Set.Ioo (0 : ℝ) 1,
              (Set.Ioo q 1).indicator (fun t => (t - q / t) ^ 2 / t) t := integral_const_mul _ _
        _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left (hwt_int q hq).2 hM₀_nn
        _ = M₀ := mul_one _
  have hinner : ∀ dir : Sphere2,
      ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1,
          D.indicator G (ds4PointST (dir : Space3) s t) * ((t - s) ^ 2 / (1 - s * t) ^ 4) =
        ∫ q in Set.Ioo (0 : ℝ) q₀, ∫ t in Set.Ioo q 1, F dir q t := by
    intro dir
    let Hst : ℝ × ℝ → ℝ := fun p =>
      D.indicator G (ds4PointST (dir : Space3) p.1 p.2) *
        ((p.2 - p.1) ^ 2 / (1 - p.1 * p.2) ^ 4)
    have hHst_meas : Measurable Hst := by
      have hpt : Measurable (fun p : ℝ × ℝ => ds4PointST (dir : Space3) p.1 p.2) := by
        unfold ds4PointST; fun_prop
      exact ((hGm.indicator hDm).comp hpt).mul (by fun_prop)
    have hHst_int : Integrable Hst
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      refine Integrable.of_bound hHst_meas.aestronglyMeasurable M₀ ?_
      have hae_sq : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (0 : ℝ) 1))), p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hae_sq] with p hp
      obtain ⟨hs, ht⟩ := hp
      rw [Real.norm_eq_abs]
      dsimp only [Hst]
      by_cases hmem : ds4PointST (dir : Space3) p.1 p.2 ∈ D_near
      · have hDmem : ds4PointST (dir : Space3) p.1 p.2 ∈ D := hmem.1
        have hVeq := deSitter4DiamondVolume_ds4PointST dir hs ht
        have hltV : ds4VolP (p.1 * p.2) < ds4VolP q₀ := by rw [← hVeq]; exact hmem.2
        have hst_lt : p.1 * p.2 < q₀ := by
          by_contra hge
          push Not at hge
          have hst1 : p.1 * p.2 < 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
          have hle := ds4VolP_strictMono.monotoneOn ⟨hq₀.le, hq₀1⟩
            ⟨mul_nonneg hs.1.le ht.1.le, hst1⟩ hge
          linarith
        rw [indicator_of_mem hDmem, abs_mul]
        have hG_le : |G (ds4PointST (dir : Space3) p.1 p.2)| ≤ 150 * C := hGb _ hDmem
        have h1q0 : 0 < 1 - q₀ := sub_pos.mpr hq₀1
        have h1st : 0 < 1 - p.1 * p.2 := by linarith
        have hwt_nn : 0 ≤ (p.2 - p.1) ^ 2 / (1 - p.1 * p.2) ^ 4 := by positivity
        rw [abs_of_nonneg hwt_nn]
        have hnum : (p.2 - p.1) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
        have hden : (1 - q₀) ^ 4 ≤ (1 - p.1 * p.2) ^ 4 :=
          pow_le_pow_left₀ h1q0.le (by linarith) 4
        have hfrac : (p.2 - p.1) ^ 2 / (1 - p.1 * p.2) ^ 4 ≤ 1 / (1 - q₀) ^ 4 :=
          div_le_div₀ zero_le_one hnum (pow_pos h1q0 4) hden
        calc |G (ds4PointST (dir : Space3) p.1 p.2)| * ((p.2 - p.1) ^ 2 / (1 - p.1 * p.2) ^ 4)
            ≤ (150 * C) * (1 / (1 - q₀) ^ 4) :=
              mul_le_mul hG_le hfrac hwt_nn (by positivity)
          _ = M₀ := by simp only [M₀]; ring
      · have hzero : D.indicator G (ds4PointST (dir : Space3) p.1 p.2) = 0 := by
          by_cases hDmem : ds4PointST (dir : Space3) p.1 p.2 ∈ D
          · rw [indicator_of_mem hDmem]
            exact indicator_of_notMem hmem _
          · exact indicator_of_notMem hDmem _
        rw [hzero, zero_mul, abs_zero]
        exact hM₀_nn
    have hswap1 : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1, Hst (s, t) =
        ∫ t in Set.Ioo (0 : ℝ) 1, ∫ s in Set.Ioo (0 : ℝ) 1, Hst (s, t) :=
      integral_integral_swap hHst_int
    have hchg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∫ s in Set.Ioo (0 : ℝ) 1, Hst (s, t) = ∫ q in Set.Ioo (0 : ℝ) q₀, F dir q t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have himg : (fun s : ℝ => t * s) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) t := by
        ext q
        simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
          exact ⟨mul_pos ht0 hs0, by nlinarith⟩
        · intro ⟨hq0', hqt⟩
          exact ⟨q / t, ⟨div_pos hq0' ht0, (div_lt_one ht0).mpr hqt⟩, mul_div_cancel₀ q ht0.ne'⟩
      have hinj : Set.InjOn (fun s : ℝ => t * s) (Set.Ioo (0 : ℝ) 1) :=
        fun a _ b _ hab => mul_left_cancel₀ ht0.ne' hab
      have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivWithinAt (fun x : ℝ => t * x) t (Set.Ioo (0 : ℝ) 1) s := fun s _ => by
        simpa using ((hasDerivAt_id s).const_mul t).hasDerivWithinAt
      have hsubst : ∫ q in Set.Ioo (0 : ℝ) t, t⁻¹ * Hst (q / t, t) =
          ∫ s in Set.Ioo (0 : ℝ) 1, Hst (s, t) := by
        rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        rw [abs_of_pos ht0, smul_eq_mul, mul_div_cancel_left₀ s ht0.ne',
          ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
      rw [← hsubst, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      by_cases hqt : q ∈ Set.Ioo (0 : ℝ) t
      · by_cases hqq0 : q ∈ Set.Ioo (0 : ℝ) q₀
        · rw [indicator_of_mem hqt, indicator_of_mem hqq0]
          have hqt_mem : t ∈ Set.Ioo q 1 := ⟨hqt.2, ht.2⟩
          have hs_mem : q / t ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos hqt.1 ht0, (div_lt_one ht0).mpr hqt.2⟩
          have hVeq := deSitter4DiamondVolume_ds4PointST dir hs_mem ht
          rw [div_mul_cancel₀ q ht0.ne'] at hVeq
          have hltV : deSitter4DiamondVolume 1 (ds4PointST (dir : Space3) (q / t) t) (-1, 0) <
              ds4VolP q₀ := by
            rw [hVeq]
            exact ds4VolP_strictMono ⟨hqq0.1.le, hqq0.2.trans hq₀1⟩ ⟨hq₀.le, hq₀1⟩ hqq0.2
          dsimp only [Hst, F]
          rw [indicator_of_mem hqt_mem]
          by_cases hDmem : ds4PointST (dir : Space3) (q / t) t ∈ D
          · rw [indicator_of_mem hDmem, indicator_of_mem hDmem]
            have hdn : ds4PointST (dir : Space3) (q / t) t ∈ D_near := ⟨hDmem, hltV⟩
            have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr (hqq0.2.trans hq₀1)).ne'
            simp only [G, indicator_of_mem hdn, hVeq, div_mul_cancel₀ q ht0.ne']
            field_simp [ht0.ne', h1q_ne]
          · simp only [indicator_of_notMem hDmem, zero_mul, mul_zero]
        · rw [indicator_of_mem hqt, indicator_of_notMem hqq0]
          have hge : q₀ ≤ q := by
            by_contra hlt
            push Not at hlt
            exact hqq0 ⟨hqt.1, hlt⟩
          have hs_mem : q / t ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos hqt.1 ht0, (div_lt_one ht0).mpr hqt.2⟩
          have hVeq := deSitter4DiamondVolume_ds4PointST dir hs_mem ht
          rw [div_mul_cancel₀ q ht0.ne'] at hVeq
          have hnot_near : ds4PointST (dir : Space3) (q / t) t ∉ D_near := fun h => by
            have hq1 : q < 1 := hqt.2.trans ht.2
            have hle := ds4VolP_strictMono.monotoneOn ⟨hq₀.le, hq₀1⟩ ⟨hqt.1.le, hq1⟩ hge
            have h2 : deSitter4DiamondVolume 1 (ds4PointST (dir : Space3) (q / t) t) (-1, 0) <
                ds4VolP q₀ := h.2
            rw [hVeq] at h2
            linarith
          dsimp only [Hst]
          by_cases hDmem : ds4PointST (dir : Space3) (q / t) t ∈ D
          · simp only [indicator_of_mem hDmem, G, indicator_of_notMem hnot_near, zero_mul, mul_zero]
          · simp only [indicator_of_notMem hDmem, zero_mul, mul_zero]
      · rw [indicator_of_notMem hqt]
        by_cases hqq0 : q ∈ Set.Ioo (0 : ℝ) q₀
        · rw [indicator_of_mem hqq0]
          have hnot : t ∉ Set.Ioo q 1 := fun h => hqt ⟨hqq0.1, h.1⟩
          simp only [F, indicator_of_notMem hnot]
        · rw [indicator_of_notMem hqq0]
    have hsw : Integrable (Function.uncurry fun t q => F dir q t)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) q₀))) :=
      (hF_int_qt dir).swap
    rw [hswap1, setIntegral_congr_fun measurableSet_Ioo hchg, integral_integral_swap hsw]
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    have hsub : Set.Ioo q 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨hq.1.trans ht.1, ht.2⟩
    have hcongr_t : EqOn (fun t => F dir q t)
        ((Set.Ioo q 1).indicator fun t => F dir q t) (Set.Ioo (0 : ℝ) 1) := fun t _ => by
      by_cases ht : t ∈ Set.Ioo q 1
      · rw [indicator_of_mem ht]
      · simp only [F, indicator_of_notMem ht]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_t,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have houter : ∫ dir : Sphere2, (∫ q in Set.Ioo (0 : ℝ) q₀, ∫ t in Set.Ioo q 1, F dir q t)
      ∂sphereMeasure =
      ∫ q in Set.Ioo (0 : ℝ) q₀, ∫ dir : Sphere2, (∫ t in Set.Ioo q 1, F dir q t)
        ∂sphereMeasure := by
    let J : Sphere2 × ℝ → ℝ := fun p => ∫ t in Set.Ioo (0 : ℝ) 1, F p.1 p.2 t
    have hJ_meas : StronglyMeasurable J :=
      hF_meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    have hJ_int : Integrable J (sphereMeasure.prod (volume.restrict (Set.Ioo (0 : ℝ) q₀))) := by
      refine Integrable.of_bound hJ_meas.aestronglyMeasurable M₀ ?_
      have hae_J : ∀ᵐ p : Sphere2 × ℝ ∂(sphereMeasure.prod (volume.restrict (Set.Ioo (0 : ℝ) q₀))),
          p ∈ (Set.univ : Set Sphere2) ×ˢ Set.Ioo (0 : ℝ) q₀ := by
        rw [← Measure.restrict_univ (μ := sphereMeasure), Measure.prod_restrict]
        exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)
      filter_upwards [hae_J] with p hp
      have hq : p.2 ∈ Set.Ioo (0 : ℝ) q₀ := hp.2
      rw [Real.norm_eq_abs]
      dsimp only [J]
      have hmi : Measurable (fun t : ℝ => F p.1 p.2 t) :=
        hF_meas.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
      have hint_f : IntegrableOn (fun t : ℝ => F p.1 p.2 t) (Set.Ioo (0 : ℝ) 1) :=
        ((hwt_int p.2 hq).1.const_mul M₀).mono' hmi.aestronglyMeasurable
          (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hF_bound p.1 p.2 hq t)
      calc |∫ t in Set.Ioo (0 : ℝ) 1, F p.1 p.2 t|
          ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |F p.1 p.2 t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
              M₀ * (Set.Ioo p.2 1).indicator (fun t => (t - p.2 / t) ^ 2 / t) t :=
            setIntegral_mono_on hint_f.abs ((hwt_int p.2 hq).1.const_mul M₀) measurableSet_Ioo
              fun t _ => hF_bound p.1 p.2 hq t
        _ = M₀ * ∫ t in Set.Ioo (0 : ℝ) 1,
              (Set.Ioo p.2 1).indicator (fun t => (t - p.2 / t) ^ 2 / t) t := integral_const_mul _ _
        _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left (hwt_int p.2 hq).2 hM₀_nn
        _ = M₀ := mul_one _
    have hJe : ∀ dir : Sphere2, ∀ q ∈ Set.Ioo (0 : ℝ) q₀,
        J (dir, q) = ∫ t in Set.Ioo q 1, F dir q t := by
      intro dir q hq
      have hsub : Set.Ioo q 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨hq.1.trans ht.1, ht.2⟩
      have hcongr_t : EqOn (fun t => F dir q t)
          ((Set.Ioo q 1).indicator fun t => F dir q t) (Set.Ioo (0 : ℝ) 1) := fun t _ => by
        by_cases ht : t ∈ Set.Ioo q 1
        · rw [indicator_of_mem ht]
        · simp only [F, indicator_of_notMem ht]
      dsimp only [J]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_t,
        setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
    calc ∫ dir : Sphere2, (∫ q in Set.Ioo (0 : ℝ) q₀, ∫ t in Set.Ioo q 1, F dir q t)
            ∂sphereMeasure
        = ∫ dir : Sphere2, (∫ q in Set.Ioo (0 : ℝ) q₀, J (dir, q)) ∂sphereMeasure :=
          integral_congr_ae (Eventually.of_forall fun dir =>
            setIntegral_congr_fun measurableSet_Ioo fun q hq => (hJe dir q hq).symm)
      _ = ∫ q in Set.Ioo (0 : ℝ) q₀, ∫ dir : Sphere2, J (dir, q) ∂sphereMeasure :=
          integral_integral_swap hJ_int
      _ = ∫ q in Set.Ioo (0 : ℝ) q₀, ∫ dir : Sphere2, (∫ t in Set.Ioo q 1, F dir q t)
            ∂sphereMeasure :=
          setIntegral_congr_fun measurableSet_Ioo fun q hq =>
            integral_congr_ae (Eventually.of_forall fun dir => hJe dir q hq)
  rw [integral_congr_ae (Eventually.of_forall hinner), houter, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun q _ => ?_
  unfold ds4Profile
  have hpi : 8 * Real.pi ≠ 0 := by positivity
  rw [← mul_assoc (8 * Real.pi), ← mul_assoc (8 * Real.pi), mul_inv_cancel₀ hpi, one_mul,
    ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun dir => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [F, indicator_of_mem ht]

private theorem aestronglyMeasurable_ds4Profile {D : Set Event4} (hDm : MeasurableSet D)
    {φ : Event4 → ℝ} (hφm : Measurable φ) (q₀ : ℝ) :
    AEStronglyMeasurable (ds4Profile D φ) (volume.restrict (Set.Ioo (0 : ℝ) q₀)) := by
  let pq : (ℝ × Sphere2) × ℝ → ℝ := fun p => p.1.1
  let pdir : (ℝ × Sphere2) × ℝ → Space3 := fun p => (p.1.2 : Space3)
  let pt : (ℝ × Sphere2) × ℝ → ℝ := fun p => p.2
  have hpq : Measurable pq := measurable_fst.comp measurable_fst
  have hpdir : Measurable pdir := measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
  have hpt_m : Measurable pt := measurable_snd
  have hst : Measurable (fun p : (ℝ × Sphere2) × ℝ =>
      ds4PointST (pdir p) (pq p / pt p) (pt p)) := by
    have hs : Measurable (fun p : (ℝ × Sphere2) × ℝ => (pq p / pt p) / (1 - pq p / pt p)) :=
      (hpq.div hpt_m).div (measurable_const.sub (hpq.div hpt_m))
    have ht : Measurable (fun p : (ℝ × Sphere2) × ℝ => pt p / (1 - pt p)) :=
      hpt_m.div (measurable_const.sub hpt_m)
    exact (((measurable_const.add hs).add ht).neg).prodMk ((ht.sub hs).smul hpdir)
  have hwt : Measurable (fun p : (ℝ × Sphere2) × ℝ =>
      (pt p - pq p / pt p) ^ 2 / (pt p * (1 - pq p) ^ 4)) :=
    ((hpt_m.sub (hpq.div hpt_m)).pow_const 2).div
      (hpt_m.mul ((measurable_const.sub hpq).pow_const 4))
  have hbody : Measurable (fun p : (ℝ × Sphere2) × ℝ =>
      D.indicator φ (ds4PointST (pdir p) (pq p / pt p) (pt p)) *
        ((pt p - pq p / pt p) ^ 2 / (pt p * (1 - pq p) ^ 4))) :=
    ((hφm.indicator hDm).comp hst).mul hwt
  have hset : MeasurableSet {p : (ℝ × Sphere2) × ℝ | pt p ∈ Set.Ioo (pq p) 1} :=
    (measurableSet_lt hpq hpt_m).inter (measurableSet_lt hpt_m measurable_const)
  let K : (ℝ × Sphere2) × ℝ → ℝ :=
    {p : (ℝ × Sphere2) × ℝ | pt p ∈ Set.Ioo (pq p) 1}.indicator (fun p =>
      D.indicator φ (ds4PointST (pdir p) (pq p / pt p) (pt p)) *
        ((pt p - pq p / pt p) ^ 2 / (pt p * (1 - pq p) ^ 4)))
  have hKm : Measurable K := hbody.indicator hset
  have h1 : StronglyMeasurable (fun p : ℝ × Sphere2 => ∫ t, K (p, t)) :=
    hKm.stronglyMeasurable.integral_prod_right'
  have h2 : StronglyMeasurable (fun q : ℝ =>
      (8 * Real.pi)⁻¹ * ∫ dir : Sphere2, (∫ t, K ((q, dir), t)) ∂sphereMeasure) :=
    (h1.integral_prod_right' (ν := sphereMeasure)).const_mul (8 * Real.pi)⁻¹
  have hK_ind : ∀ q dir, (∫ t, K ((q, dir), t)) =
      ∫ t in Set.Ioo q 1, D.indicator φ (ds4PointST (dir : Space3) (q / t) t) *
        ((t - q / t) ^ 2 / (t * (1 - q) ^ 4)) := by
    intro q dir
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioo q 1
    · rw [indicator_of_mem ht]
      exact indicator_of_mem (show ((q, dir), t) ∈ {p : (ℝ × Sphere2) × ℝ |
        pt p ∈ Set.Ioo (pq p) 1} from ht) _
    · rw [indicator_of_notMem ht]
      exact indicator_of_notMem (show ((q, dir), t) ∉ {p : (ℝ × Sphere2) × ℝ |
        pt p ∈ Set.Ioo (pq p) 1} from ht) _
  have hEq : (fun q : ℝ =>
      (8 * Real.pi)⁻¹ * ∫ dir : Sphere2, (∫ t, K ((q, dir), t)) ∂sphereMeasure) =
      ds4Profile D φ := by
    funext q
    unfold ds4Profile
    simp_rw [hK_ind]
  rw [← hEq]
  exact h2.aestronglyMeasurable

private def sphereNeg (dir : Sphere2) : Sphere2 :=
  ⟨-(dir : Space3), by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp dir.property⟩

private theorem integral_sphere_neg {f : Sphere2 → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ dir : Sphere2, |f dir| ≤ C) :
    ∫ dir : Sphere2, f (sphereNeg dir) ∂sphereMeasure = ∫ dir : Sphere2, f dir ∂sphereMeasure := by
  let e0 : Sphere2 := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))]⟩
  let u : Space3 → Sphere2 := fun x =>
    if hx : x = 0 then e0
    else ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hum : Measurable u := by
    have heq : (fun x : Space3 => (u x : Space3)) =
        fun x => if x = 0 then (e0 : Space3) else ‖x‖⁻¹ • x := by
      funext x
      by_cases hx : x = 0
      · simp [u, hx]
      · simp [u, hx]
    have hval : Measurable (fun x : Space3 => (u x : Space3)) := by
      rw [heq]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        ((measurable_norm.inv).smul measurable_id)
    exact hval.subtype_mk
  let g : Space3 → ℝ := (closedBall (0 : Space3) 1 \ {(0 : Space3)}).indicator (f ∘ u)
  have hgm : Measurable g :=
    (hf.comp hum).indicator (measurableSet_closedBall.diff (measurableSet_singleton 0))
  have hg_int : Integrable g := by
    let C0 : ℝ := max C 0
    have hfinB : IsFiniteMeasure (volume.restrict (closedBall (0 : Space3) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hsub : Integrable g (volume.restrict (closedBall (0 : Space3) 1)) := by
      refine Integrable.of_bound hgm.aestronglyMeasurable C0 ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ closedBall (0 : Space3) 1 \ {(0 : Space3)}
      · simp only [g, indicator_of_mem hx, Function.comp_apply]
        exact (hC _).trans (le_max_left _ _)
      · simp only [g, indicator_of_notMem hx, abs_zero]
        exact le_max_right _ _
    have hind : (closedBall (0 : Space3) 1).indicator g = g := by
      funext x
      by_cases hb : x ∈ closedBall (0 : Space3) 1
      · rw [indicator_of_mem hb]
      · rw [indicator_of_notMem hb]
        exact (indicator_of_notMem
          (fun (hx : x ∈ closedBall (0 : Space3) 1 \ {(0 : Space3)}) => hb hx.1) _).symm
    rw [← hind]
    exact (integrable_indicator_iff measurableSet_closedBall).mpr hsub
  have hg_eval : ∀ (dir : Sphere2) (r : ℝ), 0 < r →
      g (r • (dir : Space3)) = (Set.Iic (1 : ℝ)).indicator (fun _ => f dir) r := by
    intro dir r hr
    have hdir : ‖(dir : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp dir.property
    have hnorm : ‖r • (dir : Space3)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, hdir, mul_one]
    have hne : r • (dir : Space3) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; linarith
    by_cases hr1 : r ≤ 1
    · have hb : r • (dir : Space3) ∈ closedBall (0 : Space3) 1 \ {(0 : Space3)} :=
        ⟨by rw [mem_closedBall_zero_iff, hnorm]; exact hr1, hne⟩
      dsimp only [g]
      rw [indicator_of_mem hb, indicator_of_mem (show r ∈ Set.Iic 1 from hr1)]
      dsimp only [Function.comp_apply, u]
      rw [dite_eq_right (fun h => absurd h hne)]
      congr 1
      apply Subtype.ext
      change ‖r • (dir : Space3)‖⁻¹ • (r • (dir : Space3)) = (dir : Space3)
      rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    · have hb : r • (dir : Space3) ∉ closedBall (0 : Space3) 1 \ {(0 : Space3)} := fun h => by
        have h1 := mem_closedBall_zero_iff.mp h.1
        rw [hnorm] at h1; exact hr1 h1
      dsimp only [g]
      rw [indicator_of_notMem hb, indicator_of_notMem (show r ∉ Set.Iic 1 from hr1)]
  have hg_neg_eval : ∀ (dir : Sphere2) (r : ℝ), 0 < r →
      g (-(r • (dir : Space3))) = (Set.Iic (1 : ℝ)).indicator (fun _ => f (sphereNeg dir)) r := by
    intro dir r hr
    have heq : -(r • (dir : Space3)) = r • (sphereNeg dir : Space3) := by
      simp [sphereNeg, smul_neg]
    rw [heq]
    exact hg_eval (sphereNeg dir) r hr
  have hr_int : ∫ r in Set.Ioi (0 : ℝ), (Set.Iic (1 : ℝ)).indicator (fun r : ℝ => r ^ 2) r =
      1 / 3 := by
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  have hp1 : ∫ x, g x = (1 / 3) * ∫ dir : Sphere2, f dir ∂sphereMeasure := by
    rw [integral_polar hg_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun dir => ?_)
    have hcongr : EqOn (fun r : ℝ => r ^ 2 * g (r • (dir : Space3)))
        (fun r : ℝ => (Set.Iic (1 : ℝ)).indicator (fun r : ℝ => r ^ 2) r * f dir)
        (Set.Ioi (0 : ℝ)) := fun r hr => by
      dsimp only
      rw [hg_eval dir r hr]
      by_cases h1 : r ≤ 1 <;> simp [h1]
    dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, hr_int]
  have hp2 : ∫ x, g (-x) = (1 / 3) * ∫ dir : Sphere2, f (sphereNeg dir) ∂sphereMeasure := by
    rw [integral_polar hg_int.comp_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun dir => ?_)
    have hcongr : EqOn (fun r : ℝ => r ^ 2 * g (-(r • (dir : Space3))))
        (fun r : ℝ => (Set.Iic (1 : ℝ)).indicator (fun r : ℝ => r ^ 2) r * f (sphereNeg dir))
        (Set.Ioi (0 : ℝ)) := fun r hr => by
      dsimp only
      rw [hg_neg_eval dir r hr]
      by_cases h1 : r ≤ 1 <;> simp [h1]
    dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, hr_int]
  have hneg := integral_neg_eq_self g volume
  linarith

private def ds4SquareCutoff (δ : ℝ) : ℝ := (δ / 4) / (1 + δ / 4)

private def ds4CollarRadius (T : ℝ) (dvec : Space3) (dir : Sphere2) (q : ℝ) : ℝ :=
  let u := inner ℝ (dir : Space3) dvec
  let b0 := T ^ 2 - ‖dvec‖ ^ 2
  let A := b0 + 2 * (T - u)
  let B := b0 + q * (b0 + 4 * T + 4)
  let C := q * (b0 + 2 * (T + u))
  (B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)

private theorem ds4SquareCutoff_mem_Ioo {δ : ℝ} (hδ : 0 < δ) :
    ds4SquareCutoff δ ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold ds4SquareCutoff
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem ds4PointST_mem_openInterval_iff {T : ℝ} {dvec : Space3} (dir : Sphere2)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let a := s / (1 - s)
    let b := t / (1 - t)
    let u := inner ℝ (dir : Space3) dvec
    ds4PointST (dir : Space3) s t ∈ openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)) ↔
      a + b < T ∧
        0 < (T ^ 2 - ‖dvec‖ ^ 2) - 2 * (T + u) * a - 2 * (T - u) * b + 4 * a * b := by
  intro a b u
  have hpast := ds4PointST_mem_past dir hs ht
  have hdir1 : ‖(dir : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp dir.property
  have hnorm_sq : ‖(b - a) • (dir : Space3) - dvec‖ ^ 2 =
      (b - a) ^ 2 - 2 * (b - a) * u + ‖dvec‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hdir1, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_left, RCLike.conj_to_real]
    ring
  constructor
  · intro hmem
    have h1 : ‖(b - a) • (dir : Space3) - dvec‖ < T - (a + b) := by
      have hm := hmem.1
      change ‖(b - a) • (dir : Space3) - dvec‖ < -(1 + a + b) - (-1 - T) at hm
      linarith
    have hpos : 0 < T - (a + b) := (norm_nonneg _).trans_lt h1
    have hsq : ‖(b - a) • (dir : Space3) - dvec‖ ^ 2 < (T - (a + b)) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg ((b - a) • (dir : Space3) - dvec)]) h1
    rw [hnorm_sq] at hsq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hab, hquad⟩
    refine ⟨?_, hpast⟩
    change ‖(b - a) • (dir : Space3) - dvec‖ < -(1 + a + b) - (-1 - T)
    have hpos : 0 < T - (a + b) := by linarith
    have hsq : ‖(b - a) • (dir : Space3) - dvec‖ ^ 2 < (T - (a + b)) ^ 2 := by
      rw [hnorm_sq]; linarith
    have hlt := lt_of_pow_lt_pow_left₀ 2 hpos.le hsq
    linarith

private theorem ds4PointST_mem_openInterval_of_lt_square {T δ : ℝ} {dvec : Space3}
    (hδ : 0 < δ) (hTd : δ ≤ T - ‖dvec‖) (dir : Sphere2)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (ds4SquareCutoff δ))
    (ht : t ∈ Set.Ioo (0 : ℝ) (ds4SquareCutoff δ)) :
    ds4PointST (dir : Space3) s t ∈ openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)) := by
  have hS := ds4SquareCutoff_mem_Ioo hδ
  have hs1 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hS.2⟩
  have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hS.2⟩
  have ha : s / (1 - s) < δ / 4 := by
    have h1 : 1 - ds4SquareCutoff δ = (1 + δ / 4)⁻¹ := by
      unfold ds4SquareCutoff; field_simp [show 1 + δ / 4 ≠ 0 by linarith]; ring
    have h2 : ds4SquareCutoff δ / (1 - ds4SquareCutoff δ) = δ / 4 := by
      rw [h1]; unfold ds4SquareCutoff; field_simp [show 1 + δ / 4 ≠ 0 by linarith]
    rw [← h2]
    have h1s : 0 < 1 - s := sub_pos.mpr hs1.2
    have h1S : 0 < 1 - ds4SquareCutoff δ := sub_pos.mpr hS.2
    rw [div_lt_div_iff₀ h1s h1S]
    nlinarith [hs.2]
  have hb : t / (1 - t) < δ / 4 := by
    have h1 : 1 - ds4SquareCutoff δ = (1 + δ / 4)⁻¹ := by
      unfold ds4SquareCutoff; field_simp [show 1 + δ / 4 ≠ 0 by linarith]; ring
    have h2 : ds4SquareCutoff δ / (1 - ds4SquareCutoff δ) = δ / 4 := by
      rw [h1]; unfold ds4SquareCutoff; field_simp [show 1 + δ / 4 ≠ 0 by linarith]
    rw [← h2]
    have h1t : 0 < 1 - t := sub_pos.mpr ht1.2
    have h1S : 0 < 1 - ds4SquareCutoff δ := sub_pos.mpr hS.2
    rw [div_lt_div_iff₀ h1t h1S]
    nlinarith [ht.2]
  refine ⟨?_, ds4PointST_mem_past dir hs1 ht1⟩
  change ‖(t / (1 - t) - s / (1 - s)) • (dir : Space3) - dvec‖ <
    -(1 + s / (1 - s) + t / (1 - t)) - (-1 - T)
  have htri : ‖(t / (1 - t) - s / (1 - s)) • (dir : Space3) - dvec‖ ≤
      |t / (1 - t) - s / (1 - s)| + ‖dvec‖ := by
    calc ‖(t / (1 - t) - s / (1 - s)) • (dir : Space3) - dvec‖
        ≤ ‖(t / (1 - t) - s / (1 - s)) • (dir : Space3)‖ + ‖dvec‖ := norm_sub_le _ _
      _ = |t / (1 - t) - s / (1 - s)| + ‖dvec‖ := by rw [norm_smul_sphere]
  have ha0 : 0 < s / (1 - s) := div_pos hs1.1 (sub_pos.mpr hs1.2)
  have hb0 : 0 < t / (1 - t) := div_pos ht1.1 (sub_pos.mpr ht1.2)
  have habs : |t / (1 - t) - s / (1 - s)| < δ / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private def ds4PointQT (dir : Space3) (q t : ℝ) : Event4 :=
  ds4PointST dir (q / t) t

private def ds4InvOneSubPow4 (q : ℝ) : ℝ :=
  ((1 - q) ^ 4)⁻¹

private theorem ds4PointST_mem_openInterval_wing_iff {T δ : ℝ} {dvec : Space3}
    (hδ : 0 < δ) (hTd : δ ≤ T - ‖dvec‖) (dir : Sphere2)
    {q : ℝ} (hq0 : 0 < q) (hqS : q < (ds4SquareCutoff δ) ^ 2) (hqd : q < δ / (δ + 2)) :
    let S₀ := ds4SquareCutoff δ
    let tp := ds4CollarRadius T dvec dir q
    S₀ < tp ∧ tp < 1 ∧
      ∀ t ∈ Set.Ioo S₀ 1,
        ds4PointQT (dir : Space3) q t ∈
            openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)) ↔ t < tp := by
  intro S₀ tp
  unfold ds4PointQT
  have hS := ds4SquareCutoff_mem_Ioo hδ
  have hS0 : 0 < S₀ := hS.1
  have hS1 : S₀ < 1 := hS.2
  have hd_nn : 0 ≤ ‖dvec‖ := norm_nonneg dvec
  have hT_pos : 0 < T := by linarith
  let u := inner ℝ (dir : Space3) dvec
  have hu_le : |u| ≤ ‖dvec‖ := by
    have hcs := abs_real_inner_le_norm (dir : Space3) dvec
    rw [mem_sphere_zero_iff_norm.mp dir.property, one_mul] at hcs
    exact hcs
  have hu1 : -‖dvec‖ ≤ u := (abs_le.mp hu_le).1
  have hu2 : u ≤ ‖dvec‖ := (abs_le.mp hu_le).2
  have hTmu : δ ≤ T - u := by linarith
  have hTpu : δ ≤ T + u := by linarith
  let b0 := T ^ 2 - ‖dvec‖ ^ 2
  have hb0 : 0 < b0 := by nlinarith
  let A := b0 + 2 * (T - u)
  let B := b0 + q * (b0 + 4 * T + 4)
  let C := q * (b0 + 2 * (T + u))
  have hA : 0 < A := by linarith
  let Q : ℝ → ℝ := fun t => -A * t ^ 2 + B * t - C
  have hQ_ident : ∀ t ∈ Set.Ioo q 1,
      let a := (q / t) / (1 - q / t)
      let b := t / (1 - t)
      Q t = (t - q) * (1 - t) * (b0 - 2 * (T + u) * a - 2 * (T - u) * b + 4 * a * b) := by
    intro t ht
    have ht0 : 0 < t := hq0.trans ht.1
    have htq : 0 < t - q := sub_pos.mpr ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1qt : 1 - q / t = (t - q) / t := by field_simp [ht0.ne']
    have ha_eq : (q / t) / (1 - q / t) = q / (t - q) := by
      rw [h1qt]; field_simp [ht0.ne', htq.ne']
    dsimp only [Q, A, B, C]
    rw [ha_eq]
    field_simp [htq.ne', h1t.ne']
    ring
  have hq_lt_S : q < S₀ := by nlinarith
  have hQS : 0 < Q S₀ := by
    have hmem : ds4PointST (dir : Space3) (q / S₀) S₀ ∈
        openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)) := by
      have ha_lt : (q / S₀) / (1 - q / S₀) < δ / 4 := by
        have hqs_lt : q / S₀ < S₀ := (div_lt_iff₀ hS0).mpr (by nlinarith)
        have h1 : 1 - S₀ = (1 + δ / 4)⁻¹ := by
          simp only [S₀, ds4SquareCutoff]; field_simp [show 1 + δ / 4 ≠ 0 by linarith]; ring
        have h2 : S₀ / (1 - S₀) = δ / 4 := by
          rw [h1]; simp only [S₀, ds4SquareCutoff]; field_simp [show 1 + δ / 4 ≠ 0 by linarith]
        rw [← h2]
        have h1s : 0 < 1 - q / S₀ := sub_pos.mpr (hqs_lt.trans hS1)
        have h1S : 0 < 1 - S₀ := sub_pos.mpr hS1
        rw [div_lt_div_iff₀ h1s h1S]
        nlinarith
      have hb_eq : S₀ / (1 - S₀) = δ / 4 := by
        have h1 : 1 - S₀ = (1 + δ / 4)⁻¹ := by
          simp only [S₀, ds4SquareCutoff]; field_simp [show 1 + δ / 4 ≠ 0 by linarith]; ring
        rw [h1]; simp only [S₀, ds4SquareCutoff]; field_simp [show 1 + δ / 4 ≠ 0 by linarith]
      have hqs_mem : q / S₀ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hq0 hS0, ((div_lt_iff₀ hS0).mpr (by nlinarith)).trans hS1⟩
      refine ⟨?_, ds4PointST_mem_past dir hqs_mem hS⟩
      change ‖(S₀ / (1 - S₀) - (q / S₀) / (1 - q / S₀)) • (dir : Space3) - dvec‖ <
        -(1 + (q / S₀) / (1 - q / S₀) + S₀ / (1 - S₀)) - (-1 - T)
      have htri : ‖(S₀ / (1 - S₀) - (q / S₀) / (1 - q / S₀)) • (dir : Space3) - dvec‖ ≤
          |S₀ / (1 - S₀) - (q / S₀) / (1 - q / S₀)| + ‖dvec‖ := by
        calc _ ≤ ‖(S₀ / (1 - S₀) - (q / S₀) / (1 - q / S₀)) • (dir : Space3)‖ + ‖dvec‖ :=
              norm_sub_le _ _
          _ = _ := by rw [norm_smul_sphere]
      have ha0 : 0 < (q / S₀) / (1 - q / S₀) := div_pos hqs_mem.1 (sub_pos.mpr hqs_mem.2)
      have habs : |S₀ / (1 - S₀) - (q / S₀) / (1 - q / S₀)| < δ / 4 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hqs_mem : q / S₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hq0 hS0, ((div_lt_iff₀ hS0).mpr (by nlinarith)).trans hS1⟩
    have hquad := ((ds4PointST_mem_openInterval_iff dir hqs_mem hS).mp hmem).2
    rw [hQ_ident S₀ ⟨hq_lt_S, hS1⟩]
    exact mul_pos (mul_pos (sub_pos.mpr hq_lt_S) (sub_pos.mpr hS1)) hquad
  have hQ1 : Q 1 < 0 := by
    have h1 : Q 1 = -2 * (T - u) + q * (2 * (T - u) + 4) := by
      dsimp only [Q, A, B, C]; ring
    rw [h1]
    have hq_tu : q < (T - u) / ((T - u) + 2) := by
      have hmono : δ / (δ + 2) ≤ (T - u) / ((T - u) + 2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact hqd.trans_le hmono
    have hmul := (lt_div_iff₀ (by linarith : 0 < (T - u) + 2)).mp hq_tu
    linarith
  have hdisc : 0 < B ^ 2 - 4 * A * C := by
    have hsq : 4 * A * Q S₀ = (B ^ 2 - 4 * A * C) - (2 * A * S₀ - B) ^ 2 := by
      dsimp only [Q]; ring
    nlinarith [sq_nonneg (2 * A * S₀ - B)]
  let S_rad := Real.sqrt (B ^ 2 - 4 * A * C)
  let r1 := (B - S_rad) / (2 * A)
  have htp_eq : tp = (B + S_rad) / (2 * A) := rfl
  have hfact : ∀ t : ℝ, Q t = A * (tp - t) * (t - r1) := by
    intro t
    have hsq : S_rad ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hdisc.le
    rw [htp_eq]
    dsimp only [Q, r1]
    field_simp [hA.ne']
    linear_combination -hsq
  have hr1_lt_tp : r1 < tp := by
    rw [htp_eq]
    dsimp only [r1]
    have hs : 0 < S_rad := Real.sqrt_pos.mpr hdisc
    have : 0 < 2 * A := by positivity
    rw [div_lt_div_iff_of_pos_right this]
    linarith
  have hQ_pos_iff : ∀ t : ℝ, 0 < Q t ↔ r1 < t ∧ t < tp := by
    intro t
    rw [hfact t]
    constructor
    · intro h
      by_cases h1 : t < tp
      · refine ⟨?_, h1⟩
        have hpos : 0 < A * (tp - t) := mul_pos hA (sub_pos.mpr h1)
        by_contra hle; push Not at hle
        have : A * (tp - t) * (t - r1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
        linarith
      · push Not at h1
        have hnonpos : A * (tp - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
        have hpos2 : 0 < t - r1 := by linarith
        have : A * (tp - t) * (t - r1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnonpos hpos2.le
        linarith
    · rintro ⟨h1, h2⟩
      exact mul_pos (mul_pos hA (sub_pos.mpr h2)) (sub_pos.mpr h1)
  have hS_between := (hQ_pos_iff S₀).mp hQS
  have htp_lt1 : tp < 1 := by
    by_contra hge; push Not at hge
    have h1 : Q 1 ≥ 0 := by
      rw [hfact 1]
      exact mul_nonneg (mul_nonneg hA.le (by linarith)) (by linarith [hS_between.1, hS1])
    linarith
  refine ⟨hS_between.2, htp_lt1, fun t ht => ?_⟩
  have hqs_mem : q / t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hq0 (hS0.trans ht.1), (div_lt_one (hS0.trans ht.1)).mpr (hq_lt_S.trans ht.1)⟩
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hS0.trans ht.1, ht.2⟩
  have hiff0 := ds4PointST_mem_openInterval_iff (T := T) (dvec := dvec) dir hqs_mem ht_mem
  dsimp only at hiff0
  rw [hiff0]
  have hQ_sign : 0 < (T ^ 2 - ‖dvec‖ ^ 2) - 2 * (T + u) * (q / t / (1 - q / t)) -
      2 * (T - u) * (t / (1 - t)) + 4 * (q / t / (1 - q / t)) * (t / (1 - t)) ↔ t < tp := by
    have hpos_fac : 0 < (t - q) * (1 - t) := mul_pos (by linarith [ht.1]) (sub_pos.mpr ht.2)
    have hQeq := hQ_ident t ⟨hq_lt_S.trans ht.1, ht.2⟩
    constructor
    · intro h
      have hQp : 0 < Q t := by rw [hQeq]; exact mul_pos hpos_fac h
      exact ((hQ_pos_iff t).mp hQp).2
    · intro hlt
      have hQp : 0 < Q t := (hQ_pos_iff t).mpr ⟨hS_between.1.trans ht.1, hlt⟩
      rw [hQeq] at hQp
      exact pos_of_mul_pos_right hQp hpos_fac.le
  constructor
  · intro h; exact hQ_sign.mp h.2
  · intro hlt
    have hquad := hQ_sign.mpr hlt
    refine ⟨?_, hquad⟩
    let a := (q / t) / (1 - q / t)
    let b := t / (1 - t)
    have ha_lt : a < δ / 4 := by
      have hqs_lt : q / t < S₀ := (div_lt_iff₀ (hS0.trans ht.1)).mpr (by nlinarith [ht.1])
      have h1 : 1 - S₀ = (1 + δ / 4)⁻¹ := by
        simp only [S₀, ds4SquareCutoff]; field_simp [show 1 + δ / 4 ≠ 0 by linarith]; ring
      have h2 : S₀ / (1 - S₀) = δ / 4 := by
        rw [h1]; simp only [S₀, ds4SquareCutoff]; field_simp [show 1 + δ / 4 ≠ 0 by linarith]
      rw [← h2]
      have h1s : 0 < 1 - q / t := sub_pos.mpr hqs_mem.2
      have h1S : 0 < 1 - S₀ := sub_pos.mpr hS1
      dsimp only [a]
      rw [div_lt_div_iff₀ h1s h1S]
      nlinarith
    have hden_pos : 0 < 2 * (T - u) - 4 * a := by linarith
    have hstep : 0 < (2 * (T - u) - 4 * a) * (T - a - b) := by
      have hid : (2 * (T - u) - 4 * a) * (T - a - b) =
          (T - u - 2 * a) ^ 2 + (‖dvec‖ ^ 2 - u ^ 2) +
            ((T ^ 2 - ‖dvec‖ ^ 2) - 2 * (T + u) * a - 2 * (T - u) * b + 4 * a * b) := by ring
      rw [hid]
      have hu_sq : u ^ 2 ≤ ‖dvec‖ ^ 2 := by nlinarith [hu1, hu2]
      nlinarith [sq_nonneg (T - u - 2 * a)]
    have hTab : 0 < T - a - b := pos_of_mul_pos_right hstep hden_pos.le
    linarith

private def ds4SquareLow (δ q : ℝ) : ℝ := q / ds4SquareCutoff δ

private theorem ds4Profile_split {T δ : ℝ} {dvec : Space3} (hδ : 0 < δ) (hTd : δ ≤ T - ‖dvec‖)
    {φ : Event4 → ℝ} (hφm : Measurable φ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y ∈ openInterval (-1 - T, dvec) (-1, 0), |φ y| ≤ C)
    {q : ℝ} (hq0 : 0 < q) (hqS : q < (ds4SquareCutoff δ) ^ 2) (hqd : q < δ / (δ + 2)) :
    let D : Set Event4 := openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))
    let S₀ := ds4SquareCutoff δ
    ds4Profile D φ q =
      (8 * Real.pi)⁻¹ * ds4InvOneSubPow4 q *
        (∫ dir : Sphere2, (∫ t in Set.Ioo (ds4SquareLow δ q) S₀,
            φ (ds4PointQT (dir : Space3) q t) * ds4RadialKernel q t) ∂sphereMeasure +
         2 * ∫ dir : Sphere2, (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q),
            φ (ds4PointQT (dir : Space3) q t) * ds4RadialKernel q t) ∂sphereMeasure) := by
  intro D S₀
  unfold ds4SquareLow ds4InvOneSubPow4 ds4PointQT ds4RadialKernel
  have hS := ds4SquareCutoff_mem_Ioo hδ
  have hS0 : 0 < S₀ := hS.1
  have hS1 : S₀ < 1 := hS.2
  have hq1 : q < 1 := by nlinarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hq_lt_qS : q < q / S₀ := by rw [lt_div_iff₀ hS0]; nlinarith
  have hqS_lt_S : q / S₀ < S₀ := (div_lt_iff₀ hS0).mpr (by nlinarith)
  have hDm : MeasurableSet D := (isOpen_openInterval _ _).measurableSet
  let f : Sphere2 → ℝ → ℝ := fun dir t =>
    D.indicator φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t)
  have hf_meas : ∀ dir : Sphere2, Measurable (f dir) := fun dir => by
    have hpt : Measurable (fun t : ℝ => ds4PointST (dir : Space3) (q / t) t) := by
      unfold ds4PointST; fun_prop
    exact ((hφm.indicator hDm).comp hpt).mul (by fun_prop)
  have hf_int : ∀ dir : Sphere2, IntegrableOn (f dir) (Set.Ioo q 1) := fun dir => by
    have hcont : ContinuousOn (fun t : ℝ => (t - q / t) ^ 2 / t) (Set.Icc q 1) := by
      refine ContinuousOn.div ?_ continuousOn_id fun t (ht : t ∈ Set.Icc q 1) =>
        (hq0.trans_le ht.1).ne'
      exact (continuousOn_id.sub (continuousOn_const.div continuousOn_id
        fun t (ht : t ∈ Set.Icc q 1) => (hq0.trans_le ht.1).ne')).pow 2
    have hi : IntegrableOn (fun t : ℝ => C * ((t - q / t) ^ 2 / t)) (Set.Ioo q 1) :=
      ((hcont.integrableOn_Icc (μ := (volume : Measure ℝ))).mono_set
        Set.Ioo_subset_Icc_self).const_mul C
    refine hi.mono' (hf_meas dir).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have ht0 : 0 < t := hq0.trans ht.1
    have hwt : 0 ≤ (t - q / t) ^ 2 / t := by positivity
    rw [abs_of_nonneg hwt]
    have hφb : |D.indicator φ (ds4PointST (dir : Space3) (q / t) t)| ≤ C := by
      by_cases hm : ds4PointST (dir : Space3) (q / t) t ∈ D
      · rw [indicator_of_mem hm]; exact hC _ hm
      · rw [indicator_of_notMem hm, abs_zero]; exact hC0
    exact mul_le_mul_of_nonneg_right hφb hwt
  have hsplit_dir : ∀ dir : Sphere2,
      ∫ t in Set.Ioo q 1, f dir t =
        (∫ t in Set.Ioo q (q / S₀), f dir t) +
        (∫ t in Set.Ioo (q / S₀) S₀, f dir t) +
        (∫ t in Set.Ioo S₀ 1, f dir t) := by
    intro dir
    have h1 : ∫ t in Set.Ioo q 1, f dir t =
        (∫ t in Set.Ioo q S₀, f dir t) + ∫ t in Set.Ioo S₀ 1, f dir t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl S₀)) measurableSet_Ioc
          ((hf_int dir).mono_set (fun t ht => ⟨ht.1, ht.2.trans hS1⟩) |> fun h =>
            (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h)
          ((hf_int dir).mono_set (fun t ht => ⟨(hq_lt_qS.trans hqS_lt_S).trans ht.1, ht.2⟩) |>
            fun h => (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h),
        Set.Ioc_union_Ioc_eq_Ioc (hq_lt_qS.trans hqS_lt_S).le hS1.le]
    have h2 : ∫ t in Set.Ioo q S₀, f dir t =
        (∫ t in Set.Ioo q (q / S₀), f dir t) + ∫ t in Set.Ioo (q / S₀) S₀, f dir t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl (q / S₀))) measurableSet_Ioc
          ((hf_int dir).mono_set (fun t ht => ⟨ht.1, ht.2.trans (hqS_lt_S.trans hS1)⟩) |>
            fun h => (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h)
          ((hf_int dir).mono_set (fun t ht => ⟨hq_lt_qS.trans ht.1, ht.2.trans hS1⟩) |>
            fun h => (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h),
        Set.Ioc_union_Ioc_eq_Ioc hq_lt_qS.le hqS_lt_S.le]
    rw [h1, h2]
  have hlower_eq : ∀ dir : Sphere2,
      ∫ t in Set.Ioo q (q / S₀), f dir t = ∫ u in Set.Ioo S₀ 1, f (sphereNeg dir) u := by
    intro dir
    have himg : (fun u : ℝ => q / u) '' Set.Ioo S₀ 1 = Set.Ioo q (q / S₀) := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨u, ⟨huS, hu1⟩, rfl⟩
        exact ⟨(lt_div_iff₀ (hS0.trans huS)).mpr (by nlinarith),
          div_lt_div_of_pos_left hq0 hS0 huS⟩
      · intro ⟨hqt, htqS⟩
        refine ⟨q / t, ⟨?_, ?_⟩, div_div_cancel₀ hq0.ne'⟩
        · rw [lt_div_iff₀ (hq0.trans hqt)]
          have := (lt_div_iff₀ hS0).mp htqS
          linarith
        · exact (div_lt_one (hq0.trans hqt)).mpr hqt
    have hinj : Set.InjOn (fun u : ℝ => q / u) (Set.Ioo S₀ 1) := by
      intro a ha b hb hab
      have ha0 : a ≠ 0 := (hS0.trans ha.1).ne'
      have hb0 : b ≠ 0 := (hS0.trans hb.1).ne'
      rw [div_eq_div_iff ha0 hb0] at hab
      exact mul_left_cancel₀ hq0.ne' hab.symm
    have hderiv : ∀ u ∈ Set.Ioo S₀ 1,
        HasDerivWithinAt (fun x : ℝ => q / x) (-(q / u ^ 2)) (Set.Ioo S₀ 1) u := fun u hu => by
      have hu0 : u ≠ 0 := (hS0.trans hu.1).ne'
      have h := (hasDerivAt_const u q).div (hasDerivAt_id u) hu0
      exact (h.congr_deriv (by simp only [id_eq]; field_simp [hu0]; ring)).hasDerivWithinAt
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hS0.trans hu.1
    rw [abs_neg, abs_of_pos (div_pos hq0 (sq_pos_of_pos hu0)), smul_eq_mul]
    have hpt : ds4PointST (dir : Space3) (q / (q / u)) (q / u) =
        ds4PointST (sphereNeg dir : Space3) (q / u) u := by
      rw [div_div_cancel₀ hq0.ne']
      unfold ds4PointST sphereNeg
      refine Prod.ext (by ring) ?_
      simp only [smul_neg, ← neg_smul]
      congr 1; ring
    dsimp only [f]
    rw [hpt, div_div_cancel₀ hq0.ne']
    have hwt : q / u ^ 2 * ((q / u - u) ^ 2 / (q / u)) = (u - q / u) ^ 2 / u := by
      field_simp [hq0.ne', hu0.ne']; ring
    rw [mul_left_comm, hwt]
  have hmid_eq : ∀ dir : Sphere2,
      ∫ t in Set.Ioo (q / S₀) S₀, f dir t =
        ∫ t in Set.Ioo (q / S₀) S₀,
          φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t) := by
    intro dir
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hqs : q / t ∈ Set.Ioo (0 : ℝ) S₀ :=
      ⟨div_pos hq0 (hq0.trans (hq_lt_qS.trans ht.1)),
        (div_lt_iff₀ (hq0.trans (hq_lt_qS.trans ht.1))).mpr
          (by have := (div_lt_iff₀ hS0).mp ht.1; linarith)⟩
    have ht' : t ∈ Set.Ioo (0 : ℝ) S₀ := ⟨hq0.trans (hq_lt_qS.trans ht.1), ht.2⟩
    have hmem := ds4PointST_mem_openInterval_of_lt_square hδ hTd dir hqs ht'
    dsimp only [f]
    rw [indicator_of_mem hmem]
  have hwing_eq : ∀ dir : Sphere2,
      ∫ t in Set.Ioo S₀ 1, f dir t =
        ∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q),
          φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t) := by
    intro dir
    obtain ⟨hStp, htp1, hiff⟩ := ds4PointST_mem_openInterval_wing_iff hδ hTd dir hq0 hqS hqd
    have hsub : Set.Ioo S₀ (ds4CollarRadius T dvec dir q) ⊆ Set.Ioo S₀ 1 :=
      fun t ht => ⟨ht.1, ht.2.trans htp1⟩
    have hcongr : EqOn (f dir)
        ((Set.Ioo S₀ (ds4CollarRadius T dvec dir q)).indicator fun t =>
          φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t)) (Set.Ioo S₀ 1) := by
      intro t ht
      by_cases hlt : t < ds4CollarRadius T dvec dir q
      · have hmem : ds4PointST (dir : Space3) (q / t) t ∈ D := (hiff t ht).mpr hlt
        rw [indicator_of_mem (show t ∈ Set.Ioo S₀ (ds4CollarRadius T dvec dir q) from ⟨ht.1, hlt⟩)]
        dsimp only [f]
        rw [indicator_of_mem hmem]
      · have hnot : ds4PointST (dir : Space3) (q / t) t ∉ D := fun hm => hlt ((hiff t ht).mp hm)
        rw [indicator_of_notMem
          (show t ∉ Set.Ioo S₀ (ds4CollarRadius T dvec dir q) from fun h => hlt h.2)]
        dsimp only [f]
        rw [indicator_of_notMem hnot, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have hpiece_int : ∀ (a b : ℝ), q ≤ a → b ≤ 1 →
      Measurable (fun dir : Sphere2 => ∫ t in Set.Ioo a b, f dir t) ∧
      (∀ dir : Sphere2, |∫ t in Set.Ioo a b, f dir t| ≤ C) ∧
      Integrable (fun dir : Sphere2 => ∫ t in Set.Ioo a b, f dir t) sphereMeasure := by
    intro a b ha hb
    have hjoint : Measurable (fun p : Sphere2 × ℝ => f p.1 p.2) := by
      have hpt : Measurable (fun p : Sphere2 × ℝ => ds4PointST (p.1 : Space3) (q / p.2) p.2) := by
        unfold ds4PointST; fun_prop
      exact ((hφm.indicator hDm).comp hpt).mul (by fun_prop)
    have hm : Measurable (fun dir : Sphere2 => ∫ t in Set.Ioo a b, f dir t) :=
      (hjoint.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioo a b))).measurable
    have hbd : ∀ dir : Sphere2, |∫ t in Set.Ioo a b, f dir t| ≤ C := by
      intro dir
      have hsub : Set.Ioo a b ⊆ Set.Ioo q 1 := fun t ht => ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
      have hcont : ContinuousOn (fun t : ℝ => (t - q / t) ^ 2 / t) (Set.Icc q 1) := by
        refine ContinuousOn.div ?_ continuousOn_id fun t (ht : t ∈ Set.Icc q 1) =>
          (hq0.trans_le ht.1).ne'
        exact (continuousOn_id.sub (continuousOn_const.div continuousOn_id
          fun t (ht : t ∈ Set.Icc q 1) => (hq0.trans_le ht.1).ne')).pow 2
      have hiw : IntegrableOn (fun t : ℝ => (t - q / t) ^ 2 / t) (Set.Ioo q 1) :=
        (hcont.integrableOn_Icc (μ := (volume : Measure ℝ))).mono_set Set.Ioo_subset_Icc_self
      calc |∫ t in Set.Ioo a b, f dir t|
          ≤ ∫ t in Set.Ioo a b, |f dir t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioo a b, C * ((t - q / t) ^ 2 / t) := by
            refine setIntegral_mono_on ((hf_int dir).mono_set hsub).abs
              ((hiw.mono_set hsub).const_mul C) measurableSet_Ioo fun t ht => ?_
            dsimp only [f]
            have ht0 : 0 < t := hq0.trans (hsub ht).1
            have hwt0 : 0 ≤ (t - q / t) ^ 2 / t := by positivity
            rw [abs_mul, abs_of_nonneg hwt0]
            have hφb : |D.indicator φ (ds4PointST (dir : Space3) (q / t) t)| ≤ C := by
              by_cases hmem : ds4PointST (dir : Space3) (q / t) t ∈ D
              · rw [indicator_of_mem hmem]; exact hC _ hmem
              · rw [indicator_of_notMem hmem, abs_zero]; exact hC0
            exact mul_le_mul_of_nonneg_right hφb hwt0
        _ = C * ∫ t in Set.Ioo a b, (t - q / t) ^ 2 / t := integral_const_mul _ _
        _ ≤ C * ∫ t in Set.Ioo q 1, (t - q / t) ^ 2 / t :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hiw
              (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                  have : 0 < t := hq0.trans ht.1; positivity)
              (Eventually.of_forall hsub)) hC0
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (integral_Ioo_kernel_weight_abs_le hq0 hq1) hC0
        _ = C := mul_one _
    exact ⟨hm, hbd, Integrable.of_bound hm.aestronglyMeasurable C
      (Eventually.of_forall fun dir => by rw [Real.norm_eq_abs]; exact hbd dir)⟩
  have hp_low := hpiece_int q (q / S₀) (le_refl q) (hqS_lt_S.trans hS1).le
  have hp_mid := hpiece_int (q / S₀) S₀ hq_lt_qS.le hS1.le
  have hp_hi := hpiece_int S₀ 1 (hq_lt_qS.trans hqS_lt_S).le (le_refl 1)
  have hneg_eq : ∫ dir : Sphere2, (∫ t in Set.Ioo q (q / S₀), f dir t) ∂sphereMeasure =
      ∫ dir : Sphere2, (∫ t in Set.Ioo S₀ 1, f dir t) ∂sphereMeasure := by
    simp_rw [hlower_eq]
    exact integral_sphere_neg hp_hi.1 hp_hi.2.1
  unfold ds4Profile
  have hfactor : ∀ dir : Sphere2,
      ∫ t in Set.Ioo q 1, D.indicator φ (ds4PointST (dir : Space3) (q / t) t) *
        ((t - q / t) ^ 2 / (t * (1 - q) ^ 4)) =
      ((1 - q) ^ 4)⁻¹ * ∫ t in Set.Ioo q 1, f dir t := by
    intro dir
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := hq0.trans ht.1
    dsimp only [f]
    field_simp [ht0.ne', h1q.ne']
  simp_rw [hfactor]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  simp_rw [hsplit_dir]
  have h12 : Integrable (fun dir : Sphere2 =>
      (∫ t in Set.Ioo q (q / S₀), f dir t) + ∫ t in Set.Ioo (q / S₀) S₀, f dir t) sphereMeasure :=
    hp_low.2.2.add hp_mid.2.2
  rw [integral_add h12 hp_hi.2.2, integral_add hp_low.2.2 hp_mid.2.2, hneg_eq]
  simp_rw [hmid_eq, hwing_eq]
  ring

private theorem integral_Ioo_kernel_weight_exact {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Set.Ioo a b, ds4RadialKernel q t =
      (b ^ 2 - a ^ 2) / 2 - 2 * q * Real.log (b / a) -
        q ^ 2 / 2 * (1 / b ^ 2 - 1 / a ^ 2) := by
  unfold ds4RadialKernel
  have hb : 0 < b := ha.trans_le hab
  have hcont : ContinuousOn (fun t : ℝ => (t - q / t) ^ 2 / t) (Set.Icc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id fun t (ht : t ∈ Set.Icc a b) =>
      (ha.trans_le ht.1).ne'
    exact (continuousOn_id.sub (continuousOn_const.div continuousOn_id
      fun t (ht : t ∈ Set.Icc a b) => (ha.trans_le ht.1).ne')).pow 2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 2 * q * Real.log x - q ^ 2 / (2 * x ^ 2))
        ((t - q / t) ^ 2 / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 2 * q * Real.log x) (2 * q * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul (2 * q)
    have h3 : HasDerivAt (fun x : ℝ => q ^ 2 / (2 * x ^ 2)) (-(q ^ 2 / t ^ 3)) t := by
      have hden : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv (by ring)
      have hdiv := (hasDerivAt_const t (q ^ 2)).div hden (by positivity)
      refine hdiv.congr_deriv ?_
      field_simp [ht0.ne']; ring
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    field_simp [ht0.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hab),
    Real.log_div hb.ne' ha.ne']
  field_simp [ha.ne', hb.ne']
  ring

private theorem sqrt_one_add_approx {x : ℝ} (h1x : 0 ≤ 1 + x) (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)| ≤ |x| ^ 3 := by
  have hx1 : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ 1 / 2 := (abs_le.mp hx).2
  let P : ℝ := 1 + x / 2 - x ^ 2 / 8
  have hP : 1 / 2 < P := by dsimp only [P]; nlinarith
  have hS : 1 / 2 < Real.sqrt (1 + x) := by
    have h1 : (1 / 2 : ℝ) ^ 2 < 1 + x := by linarith
    have h2 : Real.sqrt ((1 / 2 : ℝ) ^ 2) < Real.sqrt (1 + x) :=
      Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)] at h2
  have hsum : 1 < Real.sqrt (1 + x) + P := by linarith
  have hdiff : (Real.sqrt (1 + x) - P) * (Real.sqrt (1 + x) + P) = x ^ 3 * (8 - x) / 64 := by
    have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt h1x
    dsimp only [P]
    nlinarith [hsq]
  have habs_mul : |Real.sqrt (1 + x) - P| * (Real.sqrt (1 + x) + P) =
      |x| ^ 3 * |8 - x| / 64 := by
    rw [← abs_of_pos (by linarith : 0 < Real.sqrt (1 + x) + P), ← abs_mul, hdiff, abs_div,
      abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
  have h8x : |8 - x| ≤ 64 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum : |x| ^ 3 * |8 - x| / 64 ≤ |x| ^ 3 := by
    have := mul_le_mul_of_nonneg_left h8x (pow_nonneg (abs_nonneg x) 3)
    linarith
  nlinarith [abs_nonneg (Real.sqrt (1 + x) - P)]

private theorem log_one_add_approx {y : ℝ} (h1y : 0 < 1 + y) (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - y| ≤ 2 * y ^ 2 := by
  have hy1 : -(1 / 2 : ℝ) ≤ y := (abs_le.mp hy).1
  have hy2 : y ≤ 1 / 2 := (abs_le.mp hy).2
  have hup : Real.log (1 + y) ≤ y := by
    have := Real.log_le_sub_one_of_pos h1y
    linarith
  have hlow : -(2 * y ^ 2) ≤ Real.log (1 + y) - y := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1y)
    rw [Real.log_inv] at hinv
    have hstep : -(y / (1 + y)) = (1 + y)⁻¹ - 1 := by field_simp [h1y.ne']; ring
    have hge : y / (1 + y) ≤ Real.log (1 + y) := by linarith
    have hdiff : y / (1 + y) - y = -(y ^ 2 / (1 + y)) := by field_simp [h1y.ne']; ring
    have hbound : y ^ 2 / (1 + y) ≤ 2 * y ^ 2 := by
      rw [div_le_iff₀ h1y]
      nlinarith [sq_nonneg y]
    linarith
  exact abs_le.mpr ⟨hlow, by nlinarith [sq_nonneg y]⟩

private theorem inv_one_sub_pow4_approx {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    |ds4InvOneSubPow4 q - (1 + 4 * q + 10 * q ^ 2)| ≤ 2000 * q ^ 3 := by
  unfold ds4InvOneSubPow4
  have h1q : 0 < 1 - q := by linarith
  have hid : ((1 - q) ^ 4)⁻¹ - (1 + 4 * q + 10 * q ^ 2) =
      q ^ 3 * (20 - 45 * q + 36 * q ^ 2 - 10 * q ^ 3) / (1 - q) ^ 4 := by
    field_simp [h1q.ne']; ring
  rw [hid, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hq0 3),
    abs_of_pos (pow_pos h1q 4), div_le_iff₀ (pow_pos h1q 4)]
  have hden : (1 / 16 : ℝ) ≤ (1 - q) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 / 2 ≤ 1 - q) 4
    norm_num at this; exact this
  have hnum : |20 - 45 * q + 36 * q ^ 2 - 10 * q ^ 3| ≤ 125 := by
    have hq2 : q ^ 2 ≤ 1 := by nlinarith
    have hq3 : q ^ 3 ≤ 1 := by nlinarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  nlinarith [pow_nonneg hq0 3]

private theorem inv_one_sub_pow4_deg1_approx {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    |ds4InvOneSubPow4 q - (1 + 4 * q)| ≤ 800 * q ^ 2 := by
  unfold ds4InvOneSubPow4
  have h1q : 0 < 1 - q := by linarith
  have hid : ((1 - q) ^ 4)⁻¹ - (1 + 4 * q) =
      q ^ 2 * (10 - 20 * q + 15 * q ^ 2 - 4 * q ^ 3) / (1 - q) ^ 4 := by
    field_simp [h1q.ne']; ring
  rw [hid, abs_div, abs_mul, abs_of_nonneg (sq_nonneg q),
    abs_of_pos (pow_pos h1q 4), div_le_iff₀ (pow_pos h1q 4)]
  have hden : (1 / 16 : ℝ) ≤ (1 - q) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 / 2 ≤ 1 - q) 4
    norm_num at this; exact this
  have hnum : |10 - 20 * q + 15 * q ^ 2 - 4 * q ^ 3| ≤ 50 := by
    have hq2 : q ^ 2 ≤ 1 := by nlinarith
    have hq3 : q ^ 3 ≤ 1 := by nlinarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  nlinarith [sq_nonneg q]

private theorem sqrt_mul_log_inv_le {q : ℝ} (hq0 : 0 < q) :
    Real.sqrt q * Real.log (1 / q) ≤ 2 := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have h1 : Real.log (1 / Real.sqrt q) ≤ 1 / Real.sqrt q - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / q) = 2 * Real.log (1 / Real.sqrt q) := by
    have hsq : (1 / Real.sqrt q) ^ 2 = 1 / q := by
      rw [div_pow, one_pow, Real.sq_sqrt hq0.le]
    rw [← hsq, Real.log_pow]
    push_cast; ring
  rw [h2]
  have hmul : Real.sqrt q * (1 / Real.sqrt q) = 1 := by field_simp [hs.ne']
  nlinarith

private theorem poly2_mul_approx {x y a0 a1 a2 b0 b1 b2 Cx Cy M q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM : 0 ≤ M) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (ha0 : |a0| ≤ M) (ha1 : |a1| ≤ M) (ha2 : |a2| ≤ M)
    (hb0 : |b0| ≤ M) (hb1 : |b1| ≤ M) (hb2 : |b2| ≤ M)
    (hx : |x - (a0 + a1 * q + a2 * q ^ 2)| ≤ Cx * q ^ 3)
    (hy : |y - (b0 + b1 * q + b2 * q ^ 2)| ≤ Cy * q ^ 3) :
    |x * y - (a0 * b0 + (a0 * b1 + a1 * b0) * q + (a0 * b2 + a1 * b1 + a2 * b0) * q ^ 2)| ≤
      (Cx * (3 * M + Cy) + 3 * M * Cy + 3 * M ^ 2) * q ^ 3 := by
  let Px := a0 + a1 * q + a2 * q ^ 2
  let Py := b0 + b1 * q + b2 * q ^ 2
  let rx := x - Px
  let ry := y - Py
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hq3 : q ^ 3 ≤ 1 := by nlinarith
  have hPx : |Px| ≤ 3 * M := by
    have h1 : |Px| ≤ |a0| + |a1 * q| + |a2 * q ^ 2| := by
      have := abs_add_le (a0 + a1 * q) (a2 * q ^ 2)
      have := abs_add_le a0 (a1 * q)
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sq_nonneg q)] at h1
    nlinarith
  have hPy : |Py| ≤ 3 * M := by
    have h1 : |Py| ≤ |b0| + |b1 * q| + |b2 * q ^ 2| := by
      have := abs_add_le (b0 + b1 * q) (b2 * q ^ 2)
      have := abs_add_le b0 (b1 * q)
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sq_nonneg q)] at h1
    nlinarith
  have hy_abs : |y| ≤ 3 * M + Cy := by
    have h1 : |y| ≤ |Py| + |ry| := by
      have := abs_add_le Py ry
      simpa [ry] using this
    nlinarith
  have htail : |a1 * b2 + a2 * b1 + a2 * b2 * q| ≤ 3 * M ^ 2 := by
    have h1 : |a1 * b2 + a2 * b1 + a2 * b2 * q| ≤ |a1 * b2| + |a2 * b1| + |a2 * b2 * q| := by
      have := abs_add_le (a1 * b2 + a2 * b1) (a2 * b2 * q)
      have := abs_add_le (a1 * b2) (a2 * b1)
      linarith
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0] at h1
    have h12 : |a1| * |b2| ≤ M ^ 2 := by nlinarith [abs_nonneg a1, abs_nonneg b2]
    have h21 : |a2| * |b1| ≤ M ^ 2 := by nlinarith [abs_nonneg a2, abs_nonneg b1]
    have h22 : |a2| * |b2| ≤ M ^ 2 := by nlinarith [abs_nonneg a2, abs_nonneg b2]
    nlinarith
  have hid : x * y - (a0 * b0 + (a0 * b1 + a1 * b0) * q + (a0 * b2 + a1 * b1 + a2 * b0) * q ^ 2) =
      rx * y + Px * ry + (a1 * b2 + a2 * b1 + a2 * b2 * q) * q ^ 3 := by
    dsimp only [rx, ry, Px, Py]; ring
  rw [hid]
  have htri : |rx * y + Px * ry + (a1 * b2 + a2 * b1 + a2 * b2 * q) * q ^ 3| ≤
      |rx| * |y| + |Px| * |ry| + |a1 * b2 + a2 * b1 + a2 * b2 * q| * q ^ 3 := by
    have h1 := abs_add_le (rx * y + Px * ry) ((a1 * b2 + a2 * b1 + a2 * b2 * q) * q ^ 3)
    have h2 := abs_add_le (rx * y) (Px * ry)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 3)] at h1
    rw [abs_mul, abs_mul] at h2
    linarith
  have ht1 : |rx| * |y| ≤ (Cx * q ^ 3) * (3 * M + Cy) :=
    mul_le_mul hx hy_abs (abs_nonneg y) (by positivity)
  have ht2 : |Px| * |ry| ≤ (3 * M) * (Cy * q ^ 3) :=
    mul_le_mul hPx hy (abs_nonneg ry) (by positivity)
  have ht3 : |a1 * b2 + a2 * b1 + a2 * b2 * q| * q ^ 3 ≤ (3 * M ^ 2) * q ^ 3 :=
    mul_le_mul_of_nonneg_right htail (pow_nonneg hq0 3)
  linarith

private def ds4CollarT0 (T : ℝ) (dvec : Space3) (dir : Sphere2) : ℝ :=
  let u := inner ℝ (dir : Space3) dvec
  let b0 := T ^ 2 - ‖dvec‖ ^ 2
  b0 / (b0 + 2 * (T - u))

private def ds4CollarT1 (T : ℝ) (dvec : Space3) (dir : Sphere2) : ℝ :=
  let u := inner ℝ (dir : Space3) dvec
  let b0 := T ^ 2 - ‖dvec‖ ^ 2
  let A := b0 + 2 * (T - u)
  let B1 := b0 + 4 * T + 4
  let C1 := b0 + 2 * (T + u)
  let α := (2 * b0 * B1 - 4 * A * C1) / b0 ^ 2
  (B1 + b0 * α / 2) / (2 * A)

private def ds4CollarT2 (T : ℝ) (dvec : Space3) (dir : Sphere2) : ℝ :=
  let u := inner ℝ (dir : Space3) dvec
  let b0 := T ^ 2 - ‖dvec‖ ^ 2
  let A := b0 + 2 * (T - u)
  let B1 := b0 + 4 * T + 4
  let C1 := b0 + 2 * (T + u)
  let α := (2 * b0 * B1 - 4 * A * C1) / b0 ^ 2
  let β := B1 ^ 2 / b0 ^ 2
  b0 * (β / 2 - α ^ 2 / 8) / (2 * A)

private theorem ds4CollarRadius_approx {δ Tmax : ℝ} (hδ : 0 < δ) (hδT : δ ≤ Tmax) :
    ∃ q1 K1 K3 tmin : ℝ, 0 < q1 ∧ q1 ≤ 1 / 2 ∧ 0 < tmin ∧ 0 ≤ K1 ∧ 0 ≤ K3 ∧
      ∀ (T : ℝ) (dvec : Space3), δ ≤ T - ‖dvec‖ → T ≤ Tmax →
        ∀ (dir : Sphere2),
          tmin ≤ ds4CollarT0 T dvec dir ∧ ds4CollarT0 T dvec dir ≤ 1 ∧
            |ds4CollarT1 T dvec dir| ≤ K1 ∧ |ds4CollarT2 T dvec dir| ≤ K1 ∧
            ∀ q ∈ Set.Ioo (0 : ℝ) q1,
              |ds4CollarRadius T dvec dir q -
                (ds4CollarT0 T dvec dir + ds4CollarT1 T dvec dir * q +
                  ds4CollarT2 T dvec dir * q ^ 2)| ≤ K3 * q ^ 3 ∧
              |ds4CollarRadius T dvec dir q - ds4CollarT0 T dvec dir| ≤
                ds4CollarT0 T dvec dir / 2 := by
  have hTmax : 0 < Tmax := hδ.trans_le hδT
  let M_ab : ℝ := (2 * Tmax ^ 2 * (Tmax ^ 2 + 4 * Tmax + 4) +
      4 * (Tmax ^ 2 + 4 * Tmax) ^ 2 + (Tmax ^ 2 + 4 * Tmax + 4) ^ 2) / δ ^ 4 + 1
  have hM_ab : 1 ≤ M_ab := by
    have : 0 ≤ (2 * Tmax ^ 2 * (Tmax ^ 2 + 4 * Tmax + 4) +
        4 * (Tmax ^ 2 + 4 * Tmax) ^ 2 + (Tmax ^ 2 + 4 * Tmax + 4) ^ 2) / δ ^ 4 := by positivity
    linarith
  let tmin : ℝ := δ ^ 2 / (Tmax ^ 2 + 4 * Tmax)
  have htmin : 0 < tmin := by positivity
  let K1 : ℝ := (Tmax ^ 2 + 4 * Tmax + 4 + Tmax ^ 2 * (M_ab + M_ab ^ 2)) / (2 * δ ^ 2) + 1
  have hK1 : 0 ≤ K1 := by positivity
  let K3 : ℝ := Tmax ^ 2 * (8 * M_ab ^ 3 + M_ab ^ 2) / (2 * δ ^ 2) + 1
  have hK3 : 0 ≤ K3 := by positivity
  let q1 : ℝ := min (1 / (4 * M_ab)) (tmin / (4 * (K1 + K3 + 1)))
  have hq1_pos : 0 < q1 := lt_min (by positivity) (by positivity)
  have hq1_le_half : q1 ≤ 1 / 2 := by
    have h1 : q1 ≤ 1 / (4 * M_ab) := min_le_left _ _
    have h2 : 1 / (4 * M_ab) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  refine ⟨q1, K1, K3, tmin, hq1_pos, hq1_le_half, htmin, hK1, hK3, fun T dvec hTd hTmax_le dir => ?_⟩
  let u := inner ℝ (dir : Space3) dvec
  let b0 := T ^ 2 - ‖dvec‖ ^ 2
  let A := b0 + 2 * (T - u)
  let B1 := b0 + 4 * T + 4
  let C1 := b0 + 2 * (T + u)
  let α := (2 * b0 * B1 - 4 * A * C1) / b0 ^ 2
  let β := B1 ^ 2 / b0 ^ 2
  let t0 := b0 / A
  let t1 := (B1 + b0 * α / 2) / (2 * A)
  let t2 := b0 * (β / 2 - α ^ 2 / 8) / (2 * A)
  change tmin ≤ t0 ∧ t0 ≤ 1 ∧ |t1| ≤ K1 ∧ |t2| ≤ K1 ∧
    ∀ q ∈ Set.Ioo (0 : ℝ) q1,
      |ds4CollarRadius T dvec dir q - (t0 + t1 * q + t2 * q ^ 2)| ≤ K3 * q ^ 3 ∧
      |ds4CollarRadius T dvec dir q - t0| ≤ t0 / 2
  have hd_nn : 0 ≤ ‖dvec‖ := norm_nonneg dvec
  have hT_ge : δ ≤ T := by linarith
  have hT_pos : 0 < T := hδ.trans_le hT_ge
  have hu_le : |u| ≤ ‖dvec‖ := by
    have hcs := abs_real_inner_le_norm (dir : Space3) dvec
    rw [mem_sphere_zero_iff_norm.mp dir.property, one_mul] at hcs
    exact hcs
  have hu1 : -‖dvec‖ ≤ u := (abs_le.mp hu_le).1
  have hu2 : u ≤ ‖dvec‖ := (abs_le.mp hu_le).2
  have hTmu_ge : δ ≤ T - u := by linarith
  have hTmu_le : T - u ≤ 2 * Tmax := by linarith
  have hTpu_ge : δ ≤ T + u := by linarith
  have hTpu_le : T + u ≤ 2 * Tmax := by linarith
  have hb0_ge : δ ^ 2 ≤ b0 := by dsimp only [b0]; nlinarith
  have hb0_le : b0 ≤ Tmax ^ 2 := by dsimp only [b0]; nlinarith
  have hb0_pos : 0 < b0 := (sq_pos_of_pos hδ).trans_le hb0_ge
  have hA_ge : δ ^ 2 ≤ A := by dsimp only [A]; linarith
  have hA_le : A ≤ Tmax ^ 2 + 4 * Tmax := by dsimp only [A]; linarith
  have hA_pos : 0 < A := (sq_pos_of_pos hδ).trans_le hA_ge
  have hB1_pos : 0 < B1 := by dsimp only [B1]; linarith
  have hB1_le : B1 ≤ Tmax ^ 2 + 4 * Tmax + 4 := by dsimp only [B1]; linarith
  have hC1_pos : 0 < C1 := by dsimp only [C1]; linarith
  have hC1_le : C1 ≤ Tmax ^ 2 + 4 * Tmax := by dsimp only [C1]; linarith
  have hα_le : |α| ≤ M_ab := by
    dsimp only [α]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hb0_pos)]
    have hnum : |2 * b0 * B1 - 4 * A * C1| ≤
        2 * Tmax ^ 2 * (Tmax ^ 2 + 4 * Tmax + 4) + 4 * (Tmax ^ 2 + 4 * Tmax) ^ 2 := by
      have h1 := abs_sub (2 * b0 * B1) (4 * A * C1)
      rw [abs_of_pos (by positivity : 0 < 2 * b0 * B1),
        abs_of_pos (by positivity : 0 < 4 * A * C1)] at h1
      have h2 : 2 * b0 * B1 ≤ 2 * Tmax ^ 2 * (Tmax ^ 2 + 4 * Tmax + 4) := by nlinarith
      have h3 : 4 * A * C1 ≤ 4 * (Tmax ^ 2 + 4 * Tmax) ^ 2 := by nlinarith
      linarith
    have hden : δ ^ 4 ≤ b0 ^ 2 := by nlinarith
    have hdiv : |2 * b0 * B1 - 4 * A * C1| / b0 ^ 2 ≤
        (2 * Tmax ^ 2 * (Tmax ^ 2 + 4 * Tmax + 4) + 4 * (Tmax ^ 2 + 4 * Tmax) ^ 2) / δ ^ 4 :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hpos2 : 0 ≤ (Tmax ^ 2 + 4 * Tmax + 4) ^ 2 / δ ^ 4 := by positivity
    dsimp only [M_ab]
    rw [add_div, add_div] at *
    linarith
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have hβ_le : β ≤ M_ab := by
    dsimp only [β]
    have hnum : B1 ^ 2 ≤ (Tmax ^ 2 + 4 * Tmax + 4) ^ 2 := by nlinarith
    have hden : δ ^ 4 ≤ b0 ^ 2 := by nlinarith
    have hdiv : B1 ^ 2 / b0 ^ 2 ≤ (Tmax ^ 2 + 4 * Tmax + 4) ^ 2 / δ ^ 4 :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hpos1 : 0 ≤ (2 * Tmax ^ 2 * (Tmax ^ 2 + 4 * Tmax + 4) +
        4 * (Tmax ^ 2 + 4 * Tmax) ^ 2) / δ ^ 4 := by positivity
    dsimp only [M_ab]
    rw [add_div, add_div] at *
    linarith
  have ht0_ge : tmin ≤ t0 :=
    div_le_div₀ (by positivity) hb0_ge hA_pos hA_le
  have ht0_le : t0 ≤ 1 := (div_le_one hA_pos).mpr (by dsimp only [A]; linarith)
  have ht1_le : |t1| ≤ K1 := by
    dsimp only [t1]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * A)]
    have hnum : |B1 + b0 * α / 2| ≤ Tmax ^ 2 + 4 * Tmax + 4 + Tmax ^ 2 * (M_ab + M_ab ^ 2) := by
      have h1 := abs_add_le B1 (b0 * α / 2)
      rw [abs_of_pos hB1_pos, abs_div, abs_mul, abs_of_pos hb0_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith [sq_nonneg M_ab]
    have hdiv : |B1 + b0 * α / 2| / (2 * A) ≤
        (Tmax ^ 2 + 4 * Tmax + 4 + Tmax ^ 2 * (M_ab + M_ab ^ 2)) / (2 * δ ^ 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
    dsimp only [K1]; linarith
  have ht2_le : |t2| ≤ K1 := by
    dsimp only [t2]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * A)]
    have hnum : |b0 * (β / 2 - α ^ 2 / 8)| ≤
        Tmax ^ 2 + 4 * Tmax + 4 + Tmax ^ 2 * (M_ab + M_ab ^ 2) := by
      rw [abs_mul, abs_of_pos hb0_pos]
      have h1 : |β / 2 - α ^ 2 / 8| ≤ M_ab + M_ab ^ 2 := by
        have h2 := abs_sub (β / 2) (α ^ 2 / 8)
        rw [abs_of_nonneg (show 0 ≤ β / 2 by linarith),
          abs_of_nonneg (show 0 ≤ α ^ 2 / 8 by positivity)] at h2
        have hαsq : α ^ 2 ≤ M_ab ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg α) hα_le 2
        linarith [sq_nonneg M_ab]
      have hbm : b0 * |β / 2 - α ^ 2 / 8| ≤ Tmax ^ 2 * (M_ab + M_ab ^ 2) :=
        mul_le_mul hb0_le h1 (abs_nonneg _) (sq_nonneg Tmax)
      have hnn : 0 ≤ Tmax ^ 2 + 4 * Tmax + 4 := by positivity
      linarith
    have hdiv : |b0 * (β / 2 - α ^ 2 / 8)| / (2 * A) ≤
        (Tmax ^ 2 + 4 * Tmax + 4 + Tmax ^ 2 * (M_ab + M_ab ^ 2)) / (2 * δ ^ 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
    dsimp only [K1]; linarith
  refine ⟨ht0_ge, ht0_le, ht1_le, ht2_le, fun q hq => ?_⟩
  have hq0 : 0 < q := hq.1
  have hq_le1 : q ≤ 1 / (4 * M_ab) := hq.2.le.trans (min_le_left _ _)
  have hq_le2 : q ≤ tmin / (4 * (K1 + K3 + 1)) := hq.2.le.trans (min_le_right _ _)
  have hq_half : q ≤ 1 / 2 := hq.2.le.trans hq1_le_half
  let x : ℝ := α * q + β * q ^ 2
  have hx_le : |x| ≤ 2 * M_ab * q := by
    have h1 := abs_add_le (α * q) (β * q ^ 2)
    rw [abs_mul, abs_mul, abs_of_pos hq0, abs_of_nonneg (sq_nonneg q), abs_of_nonneg hβ_nn] at h1
    have hq2_le : q ^ 2 ≤ q := by nlinarith
    have haq : |α| * q ≤ M_ab * q := mul_le_mul_of_nonneg_right hα_le hq0.le
    have hbq : β * q ^ 2 ≤ M_ab * q :=
      (mul_le_mul_of_nonneg_left hq2_le hβ_nn).trans (mul_le_mul_of_nonneg_right hβ_le hq0.le)
    change |α * q + β * q ^ 2| ≤ 2 * M_ab * q
    linarith
  have hx_half : |x| ≤ 1 / 2 := by
    have hmul : 2 * M_ab * q ≤ 2 * M_ab * (1 / (4 * M_ab)) :=
      mul_le_mul_of_nonneg_left hq_le1 (by linarith)
    have hsimp : 2 * M_ab * (1 / (4 * M_ab)) = 1 / 2 := by field_simp [show M_ab ≠ 0 by linarith]; ring
    linarith
  have hdisc_eq : (b0 + q * B1) ^ 2 - 4 * A * (q * C1) = b0 ^ 2 * (1 + x) := by
    dsimp only [x, α, β]
    field_simp [hb0_pos.ne']
    ring
  have hsqrt_eq : Real.sqrt ((b0 + q * B1) ^ 2 - 4 * A * (q * C1)) =
      b0 * Real.sqrt (1 + x) := by
    rw [hdisc_eq, Real.sqrt_mul (sq_nonneg b0), Real.sqrt_sq hb0_pos.le]
  have hrad_diff : ds4CollarRadius T dvec dir q - (t0 + t1 * q + t2 * q ^ 2) =
      b0 / (2 * A) * ((Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)) -
        (α * β / 4 * q ^ 3 + β ^ 2 / 8 * q ^ 4)) := by
    have hcr : ds4CollarRadius T dvec dir q =
        ((b0 + q * B1) + Real.sqrt ((b0 + q * B1) ^ 2 - 4 * A * (q * C1))) / (2 * A) := rfl
    rw [hcr, hsqrt_eq]
    dsimp only [t0, t1, t2, x]
    field_simp [hA_pos.ne']
    ring
  have happrox : |ds4CollarRadius T dvec dir q - (t0 + t1 * q + t2 * q ^ 2)| ≤ K3 * q ^ 3 := by
    rw [hrad_diff, abs_mul, abs_of_pos (by positivity : 0 < b0 / (2 * A))]
    have hsq_err := sqrt_one_add_approx (by linarith [(abs_le.mp hx_half).1]) hx_half
    have hx3 : |x| ^ 3 ≤ 8 * M_ab ^ 3 * q ^ 3 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg x) hx_le 3
      calc |x| ^ 3 ≤ (2 * M_ab * q) ^ 3 := h1
        _ = 8 * M_ab ^ 3 * q ^ 3 := by ring
    have hrem : |α * β / 4 * q ^ 3 + β ^ 2 / 8 * q ^ 4| ≤ M_ab ^ 2 * q ^ 3 := by
      have h1 := abs_add_le (α * β / 4 * q ^ 3) (β ^ 2 / 8 * q ^ 4)
      have h2 : |α * β / 4 * q ^ 3| = |α| * β / 4 * q ^ 3 := by
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hβ_nn, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (pow_pos hq0 3)]
      have h3 : |β ^ 2 / 8 * q ^ 4| = β ^ 2 / 8 * q ^ 4 :=
        abs_of_nonneg (by positivity)
      rw [h2, h3] at h1
      have h4 : |α| * β ≤ M_ab ^ 2 := by
        have := mul_le_mul hα_le hβ_le hβ_nn (by linarith)
        linarith [show M_ab * M_ab = M_ab ^ 2 by ring]
      have h5 : β ^ 2 ≤ M_ab ^ 2 := pow_le_pow_left₀ hβ_nn hβ_le 2
      have hq3_nn : 0 ≤ q ^ 3 := pow_nonneg hq0.le 3
      have hq4_le : q ^ 4 ≤ q ^ 3 := by
        have : q ^ 4 = q ^ 3 * q := by ring
        rw [this]
        exact mul_le_of_le_one_right hq3_nn (by linarith)
      have ht1 : |α| * β / 4 * q ^ 3 ≤ M_ab ^ 2 / 4 * q ^ 3 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (by norm_num)) hq3_nn
      have ht2 : β ^ 2 / 8 * q ^ 4 ≤ M_ab ^ 2 / 8 * q ^ 3 := by
        have ha : β ^ 2 / 8 * q ^ 4 ≤ M_ab ^ 2 / 8 * q ^ 4 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h5 (by norm_num)) (pow_nonneg hq0.le 4)
        exact ha.trans (mul_le_mul_of_nonneg_left hq4_le (by positivity))
      have hM2_nn : 0 ≤ M_ab ^ 2 * q ^ 3 := mul_nonneg (sq_nonneg M_ab) hq3_nn
      linarith
    have hbr : |(Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)) -
        (α * β / 4 * q ^ 3 + β ^ 2 / 8 * q ^ 4)| ≤ (8 * M_ab ^ 3 + M_ab ^ 2) * q ^ 3 := by
      have := abs_sub (Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8))
        (α * β / 4 * q ^ 3 + β ^ 2 / 8 * q ^ 4)
      linarith
    have hfac : b0 / (2 * A) ≤ Tmax ^ 2 / (2 * δ ^ 2) :=
      div_le_div₀ (by positivity) hb0_le (by positivity) (by linarith)
    have hprod := mul_le_mul hfac hbr (abs_nonneg _) (by positivity)
    have hK3_eq : Tmax ^ 2 / (2 * δ ^ 2) * ((8 * M_ab ^ 3 + M_ab ^ 2) * q ^ 3) ≤ K3 * q ^ 3 := by
      dsimp only [K3]
      have hrew : Tmax ^ 2 / (2 * δ ^ 2) * ((8 * M_ab ^ 3 + M_ab ^ 2) * q ^ 3) =
          Tmax ^ 2 * (8 * M_ab ^ 3 + M_ab ^ 2) / (2 * δ ^ 2) * q ^ 3 := by ring
      rw [hrew, add_mul, one_mul]
      linarith [pow_pos hq0 3]
    exact hprod.trans hK3_eq
  refine ⟨happrox, ?_⟩
  have hdiff_le : |ds4CollarRadius T dvec dir q - t0| ≤ (2 * K1 + K3) * q := by
    have htri : |ds4CollarRadius T dvec dir q - t0| ≤
        |ds4CollarRadius T dvec dir q - (t0 + t1 * q + t2 * q ^ 2)| +
        |t1 * q| + |t2 * q ^ 2| := by
      have h1 := abs_add_le (ds4CollarRadius T dvec dir q - (t0 + t1 * q + t2 * q ^ 2))
        (t1 * q + t2 * q ^ 2)
      have h2 := abs_add_le (t1 * q) (t2 * q ^ 2)
      have heq : ds4CollarRadius T dvec dir q - (t0 + t1 * q + t2 * q ^ 2) +
          (t1 * q + t2 * q ^ 2) = ds4CollarRadius T dvec dir q - t0 := by ring
      rw [heq] at h1; linarith
    rw [abs_mul, abs_mul, abs_of_pos hq0, abs_of_nonneg (sq_nonneg q)] at htri
    have hq2 : q ^ 2 ≤ q := by rw [sq]; exact mul_le_of_le_one_right hq0.le (by linarith)
    have hq3 : q ^ 3 ≤ q := by
      rw [show q ^ 3 = q * q ^ 2 by ring]
      exact mul_le_of_le_one_right hq0.le (hq2.trans (by linarith))
    have ht1q : |t1| * q ≤ K1 * q := mul_le_mul_of_nonneg_right ht1_le hq0.le
    have ht2q : |t2| * q ^ 2 ≤ K1 * q :=
      (mul_le_mul_of_nonneg_left hq2 (abs_nonneg t2)).trans (mul_le_mul_of_nonneg_right ht2_le hq0.le)
    have hK3q : K3 * q ^ 3 ≤ K3 * q := mul_le_mul_of_nonneg_left hq3 hK3
    linarith
  have hmul : (2 * K1 + K3) * q ≤ tmin / 2 := by
    have hstep := mul_le_mul_of_nonneg_left hq_le2 (by linarith : 0 ≤ 2 * K1 + K3)
    have hbound : (2 * K1 + K3) * (tmin / (4 * (K1 + K3 + 1))) ≤ tmin / 2 := by
      have hpos : 0 < 4 * (K1 + K3 + 1) := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ hpos two_pos]
      calc (2 * K1 + K3) * tmin * 2 = (4 * K1 + 2 * K3) * tmin := by ring
        _ ≤ (4 * (K1 + K3 + 1)) * tmin := mul_le_mul_of_nonneg_right (by linarith) htmin.le
        _ = tmin * (4 * (K1 + K3 + 1)) := by ring
    exact hstep.trans hbound
  linarith

private theorem ds4Collar_wing_const_one_approx
    {tmin K1 K3 S₀ q t0 t1 t2 tp : ℝ}
    (htmin : 0 < tmin) (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3) (hS0 : 0 < S₀)
    (hq0 : 0 < q) (hq1 : q < 1)
    (ht0_ge : tmin ≤ t0) (ht0_le : t0 ≤ 1)
    (ht1_le : |t1| ≤ K1) (ht2_le : |t2| ≤ K1)
    (hStp : S₀ < tp) (htp1 : tp < 1)
    (htp_poly : |tp - (t0 + t1 * q + t2 * q ^ 2)| ≤ K3 * q ^ 3)
    (htp_half : |tp - t0| ≤ t0 / 2) :
    let M_p := max K1 1
    let C_sq := K3 * (3 * M_p + K3) + 3 * M_p * K3 + 3 * M_p ^ 2
    let C_log := K1 / tmin + K3 / tmin + 2 * (2 * K1 + K3) ^ 2 / tmin ^ 2
    let C_inv := 8 * (2 * K1 + K3) / tmin ^ 4
    let C_w := C_sq / 2 + 2 * C_log + C_inv / 2
    |(∫ t in Set.Ioo S₀ tp, (1 : ℝ) * ds4RadialKernel q t) -
      (((t0 ^ 2 - S₀ ^ 2) / 2) +
        (t0 * t1 - 2 * (Real.log t0 - Real.log S₀)) * q +
        ((t1 ^ 2 + 2 * t0 * t2) / 2 - 2 * (t1 / t0) -
          (1 / t0 ^ 2 - 1 / S₀ ^ 2) / 2) * q ^ 2)| ≤ C_w * q ^ 3 := by
  intro M_p C_sq C_log C_inv C_w
  have hMp : 1 ≤ M_p := le_max_right _ _
  have ht0p : 0 < t0 := htmin.trans_le ht0_ge
  have htp0 : 0 < tp := hS0.trans hStp
  have htp_pos : t0 / 2 ≤ tp := by
    have := (abs_le.mp htp_half).1
    linarith
  have hval : ∫ t in Set.Ioo S₀ tp, (1 : ℝ) * ds4RadialKernel q t =
      (tp ^ 2 - S₀ ^ 2) / 2 - 2 * q * (Real.log tp - Real.log S₀) -
        q ^ 2 / 2 * (1 / tp ^ 2 - 1 / S₀ ^ 2) := by
    simp only [one_mul]
    rw [integral_Ioo_kernel_weight_exact hS0 hStp.le, Real.log_div htp0.ne' hS0.ne']
  rw [hval]
  have hsq_app : |tp ^ 2 - (t0 ^ 2 + (2 * t0 * t1) * q +
      (t1 ^ 2 + 2 * t0 * t2) * q ^ 2)| ≤ C_sq * q ^ 3 := by
    have h := poly2_mul_approx hq0.le hq1.le (by positivity : 0 ≤ M_p) hK3 hK3
      (by rw [abs_of_pos ht0p]; exact ht0_le.trans hMp) (ht1_le.trans (le_max_left _ _))
      (ht2_le.trans (le_max_left _ _))
      (by rw [abs_of_pos ht0p]; exact ht0_le.trans hMp) (ht1_le.trans (le_max_left _ _))
      (ht2_le.trans (le_max_left _ _)) htp_poly htp_poly
    have heq1 : tp * tp = tp ^ 2 := by ring
    have heq2 : t0 * t0 + (t0 * t1 + t1 * t0) * q +
        (t0 * t2 + t1 * t1 + t2 * t0) * q ^ 2 =
        t0 ^ 2 + (2 * t0 * t1) * q + (t1 ^ 2 + 2 * t0 * t2) * q ^ 2 := by ring
    rw [heq1, heq2] at h
    exact h
  have hq2_le : q ^ 2 ≤ q := by rw [sq]; exact mul_le_of_le_one_right hq0.le hq1.le
  have hq3_le_q : q ^ 3 ≤ q := by
    rw [show q ^ 3 = q * q ^ 2 by ring]
    exact mul_le_of_le_one_right hq0.le (hq2_le.trans hq1.le)
  have hq3_le_q2 : q ^ 3 ≤ q ^ 2 := by
    rw [show q ^ 3 = q ^ 2 * q by ring]
    exact mul_le_of_le_one_right (sq_nonneg q) hq1.le
  have hdiff_le : |tp - t0| ≤ (2 * K1 + K3) * q := by
    have htri := abs_add_le (tp - (t0 + t1 * q + t2 * q ^ 2)) (t1 * q + t2 * q ^ 2)
    have htri2 := abs_add_le (t1 * q) (t2 * q ^ 2)
    have heq : tp - (t0 + t1 * q + t2 * q ^ 2) + (t1 * q + t2 * q ^ 2) = tp - t0 := by ring
    rw [heq] at htri
    rw [abs_mul, abs_mul, abs_of_pos hq0, abs_of_nonneg (sq_nonneg q)] at htri2
    have h1 : |t1| * q ≤ K1 * q := mul_le_mul_of_nonneg_right ht1_le hq0.le
    have h2 : |t2| * q ^ 2 ≤ K1 * q :=
      (mul_le_mul_of_nonneg_left hq2_le (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right ht2_le hq0.le)
    have h3 : K3 * q ^ 3 ≤ K3 * q := mul_le_mul_of_nonneg_left hq3_le_q hK3
    linarith
  have hlog_app : |Real.log tp - (Real.log t0 + (t1 / t0) * q)| ≤ C_log * q ^ 2 := by
    let y := (tp - t0) / t0
    have h1y : 1 + y = tp / t0 := by dsimp only [y]; field_simp [ht0p.ne']; ring
    have hy_half : |y| ≤ 1 / 2 := by
      dsimp only [y]
      rw [abs_div, abs_of_pos ht0p, div_le_iff₀ ht0p]
      linarith
    have hlog_split : Real.log tp - Real.log t0 = Real.log (1 + y) := by
      rw [h1y, Real.log_div htp0.ne' ht0p.ne']
    have hlog_y := log_one_add_approx (by linarith [(abs_le.mp hy_half).1]) hy_half
    have hy_le : |y| ≤ (2 * K1 + K3) / tmin * q := by
      dsimp only [y]
      rw [abs_div, abs_of_pos ht0p]
      calc |tp - t0| / t0 ≤ ((2 * K1 + K3) * q) / tmin :=
            div_le_div₀ (by positivity) hdiff_le htmin ht0_ge
        _ = (2 * K1 + K3) / tmin * q := by ring
    have hy2 : 2 * y ^ 2 ≤ 2 * (2 * K1 + K3) ^ 2 / tmin ^ 2 * q ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg y) hy_le 2
      rw [sq_abs] at hsq
      have hm := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)
      have hrew : 2 * ((2 * K1 + K3) / tmin * q) ^ 2 =
          2 * (2 * K1 + K3) ^ 2 / tmin ^ 2 * q ^ 2 := by ring
      linarith
    have hyt1 : |y - (t1 / t0) * q| ≤ (K1 / tmin + K3 / tmin) * q ^ 2 := by
      have heq : y - (t1 / t0) * q =
          ((tp - (t0 + t1 * q + t2 * q ^ 2)) + t2 * q ^ 2) / t0 := by
        dsimp only [y]; field_simp [ht0p.ne']; ring
      rw [heq, abs_div, abs_of_pos ht0p]
      have hnum : |(tp - (t0 + t1 * q + t2 * q ^ 2)) + t2 * q ^ 2| ≤ (K1 + K3) * q ^ 2 := by
        have h1 := abs_add_le (tp - (t0 + t1 * q + t2 * q ^ 2)) (t2 * q ^ 2)
        rw [abs_mul, abs_of_nonneg (sq_nonneg q)] at h1
        have h2 : |t2| * q ^ 2 ≤ K1 * q ^ 2 := mul_le_mul_of_nonneg_right ht2_le (sq_nonneg q)
        have h3 : K3 * q ^ 3 ≤ K3 * q ^ 2 := mul_le_mul_of_nonneg_left hq3_le_q2 hK3
        linarith
      calc _ ≤ ((K1 + K3) * q ^ 2) / tmin := div_le_div₀ (by positivity) hnum htmin ht0_ge
        _ = (K1 / tmin + K3 / tmin) * q ^ 2 := by ring
    have htri := abs_add_le (Real.log (1 + y) - y) (y - (t1 / t0) * q)
    have heq : Real.log (1 + y) - y + (y - (t1 / t0) * q) =
        Real.log tp - (Real.log t0 + (t1 / t0) * q) := by
      rw [← hlog_split]; ring
    rw [heq] at htri
    have hClog_eq : (K1 / tmin + K3 / tmin) * q ^ 2 +
        2 * (2 * K1 + K3) ^ 2 / tmin ^ 2 * q ^ 2 = C_log * q ^ 2 := by
      dsimp only [C_log]; ring
    linarith
  have hinv_app : |1 / tp ^ 2 - 1 / t0 ^ 2| ≤ C_inv * q := by
    have hid : 1 / tp ^ 2 - 1 / t0 ^ 2 = -(tp - t0) * (tp + t0) / (tp ^ 2 * t0 ^ 2) := by
      field_simp [htp0.ne', ht0p.ne']; ring
    rw [hid, abs_div, abs_mul, abs_neg,
      abs_of_pos (add_pos htp0 ht0p),
      abs_of_pos (mul_pos (sq_pos_of_pos htp0) (sq_pos_of_pos ht0p))]
    have hsum_le : tp + t0 ≤ 2 := by linarith
    have hden_ge : tmin ^ 4 / 4 ≤ tp ^ 2 * t0 ^ 2 := by
      have h1 : tmin / 2 ≤ tp := by linarith
      have h2 : (tmin / 2) ^ 2 ≤ tp ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : tmin ^ 2 ≤ t0 ^ 2 := pow_le_pow_left₀ htmin.le ht0_ge 2
      have h4 := mul_le_mul h2 h3 (sq_nonneg tmin) (sq_nonneg tp)
      linarith [show (tmin / 2) ^ 2 * tmin ^ 2 = tmin ^ 4 / 4 by ring]
    calc |tp - t0| * (tp + t0) / (tp ^ 2 * t0 ^ 2)
        ≤ ((2 * K1 + K3) * q * 2) / (tmin ^ 4 / 4) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hdiff_le hsum_le (add_pos htp0 ht0p).le (by positivity))
            (by positivity) hden_ge
      _ = C_inv * q := by dsimp only [C_inv]; field_simp [htmin.ne']; ring
  have hcomb : ((tp ^ 2 - S₀ ^ 2) / 2 - 2 * q * (Real.log tp - Real.log S₀) -
        q ^ 2 / 2 * (1 / tp ^ 2 - 1 / S₀ ^ 2)) -
      (((t0 ^ 2 - S₀ ^ 2) / 2) +
        (t0 * t1 - 2 * (Real.log t0 - Real.log S₀)) * q +
        ((t1 ^ 2 + 2 * t0 * t2) / 2 - 2 * (t1 / t0) -
          (1 / t0 ^ 2 - 1 / S₀ ^ 2) / 2) * q ^ 2) =
      (tp ^ 2 - (t0 ^ 2 + (2 * t0 * t1) * q + (t1 ^ 2 + 2 * t0 * t2) * q ^ 2)) / 2 -
      2 * q * (Real.log tp - (Real.log t0 + (t1 / t0) * q)) -
      q ^ 2 / 2 * (1 / tp ^ 2 - 1 / t0 ^ 2) := by ring
  rw [hcomb]
  have h1 := abs_sub ((tp ^ 2 - (t0 ^ 2 + (2 * t0 * t1) * q +
      (t1 ^ 2 + 2 * t0 * t2) * q ^ 2)) / 2 -
      2 * q * (Real.log tp - (Real.log t0 + (t1 / t0) * q)))
    (q ^ 2 / 2 * (1 / tp ^ 2 - 1 / t0 ^ 2))
  have h2 := abs_sub ((tp ^ 2 - (t0 ^ 2 + (2 * t0 * t1) * q +
      (t1 ^ 2 + 2 * t0 * t2) * q ^ 2)) / 2)
    (2 * q * (Real.log tp - (Real.log t0 + (t1 / t0) * q)))
  rw [abs_div, abs_of_pos (a := (2 : ℝ)) two_pos, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * q)] at h2
  rw [abs_mul, abs_of_pos (by positivity : 0 < q ^ 2 / 2)] at h1
  have hb2 : 2 * q * |Real.log tp - (Real.log t0 + (t1 / t0) * q)| ≤ 2 * C_log * q ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hlog_app (by positivity : 0 ≤ 2 * q)
    linarith [show 2 * q * (C_log * q ^ 2) = 2 * C_log * q ^ 3 by ring]
  have hb3 : q ^ 2 / 2 * |1 / tp ^ 2 - 1 / t0 ^ 2| ≤ C_inv / 2 * q ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hinv_app (by positivity : 0 ≤ q ^ 2 / 2)
    linarith [show q ^ 2 / 2 * (C_inv * q) = C_inv / 2 * q ^ 3 by ring]
  have hCw_eq : C_sq * q ^ 3 / 2 + 2 * C_log * q ^ 3 + C_inv / 2 * q ^ 3 = C_w * q ^ 3 := by
    dsimp only [C_w]; ring
  linarith

private theorem ds4Profile_const_one_approx {δ Tmax : ℝ} (hδ : 0 < δ) (hδT : δ ≤ Tmax) :
    ∃ q₀ M_coeff C_E : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ 0 ≤ M_coeff ∧ 0 ≤ C_E ∧
      ∀ (T : ℝ) (dvec : Space3), δ ≤ T - ‖dvec‖ → T ≤ Tmax →
        ∃ a₀ a₁ a₂ : ℝ, |a₀| ≤ M_coeff ∧ |a₁| ≤ M_coeff ∧ |a₂| ≤ M_coeff ∧
          ∀ q ∈ Set.Ioo (0 : ℝ) q₀,
            |ds4Profile (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)))
                (fun _ => (1 : ℝ)) q -
              (a₀ + a₁ * q + a₂ * q ^ 2 + ((-1 : ℝ) * q + (-4 : ℝ) * q ^ 2) *
                Real.log (1 / q))| ≤ C_E * (q ^ 2 * Real.sqrt q) := by
  obtain ⟨q1, K1, K3, tmin, hq1_pos, hq1_half, htmin, hK1, hK3, hrad⟩ :=
    ds4CollarRadius_approx hδ hδT
  let S₀ := ds4SquareCutoff δ
  have hS := ds4SquareCutoff_mem_Ioo hδ
  have hS0 : 0 < S₀ := hS.1
  have hS1 : S₀ < 1 := hS.2
  let q₀ : ℝ := min q1 (min (S₀ ^ 2) (δ / (δ + 2)))
  have hq₀_pos : 0 < q₀ := lt_min hq1_pos (lt_min (sq_pos_of_pos hS0) (by positivity))
  have hq₀_half : q₀ ≤ 1 / 2 := (min_le_left _ _).trans hq1_half
  have hq₀_lt1 : q₀ < 1 := hq₀_half.trans_lt (by norm_num)
  let M_p : ℝ := max K1 1
  have hMp : 1 ≤ M_p := le_max_right _ _
  let C_sq : ℝ := K3 * (3 * M_p + K3) + 3 * M_p * K3 + 3 * M_p ^ 2
  let C_inv : ℝ := 8 * (2 * K1 + K3) / tmin ^ 4
  let C_log : ℝ := K1 / tmin + K3 / tmin + 2 * (2 * K1 + K3) ^ 2 / tmin ^ 2
  let C_w : ℝ := C_sq / 2 + 2 * C_log + C_inv / 2
  let M_w : ℝ := 1 / 2 + S₀ ^ 2 / 2 + 2 * (|Real.log tmin| + |Real.log S₀| + K1 / tmin) +
    M_p ^ 2 + 3 * M_p ^ 2 / 2 + (1 / tmin ^ 2 + 1 / S₀ ^ 2) / 2 +
    (S₀ ^ 2 + 4 * |Real.log S₀| + 1 / S₀ ^ 2) / 2
  have hCw : 0 ≤ C_w := by positivity
  let M_comb : ℝ := max M_w 10
  have hMcomb : 10 ≤ M_comb := le_max_right _ _
  let M_coeff : ℝ := 3 * M_comb ^ 2
  have hMcoeff : 0 ≤ M_coeff := by positivity
  let C_E : ℝ := ((C_w * (3 * M_comb + 2000) + 3 * M_comb * 2000 + 3 * M_comb ^ 2) + 1600)
  have hCE : 0 ≤ C_E := by positivity
  refine ⟨q₀, M_coeff, C_E, hq₀_pos, hq₀_lt1, hMcoeff, hCE, fun T dvec hTd hTmax_le => ?_⟩
  let D : Set Event4 := openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))
  let t0f : Sphere2 → ℝ := ds4CollarT0 T dvec
  let t1f : Sphere2 → ℝ := ds4CollarT1 T dvec
  let t2f : Sphere2 → ℝ := ds4CollarT2 T dvec
  let w0f : Sphere2 → ℝ := fun dir => (t0f dir ^ 2 - S₀ ^ 2) / 2
  let w1f : Sphere2 → ℝ := fun dir => t0f dir * t1f dir - 2 * (Real.log (t0f dir) - Real.log S₀)
  let w2f : Sphere2 → ℝ := fun dir =>
    (t1f dir ^ 2 + 2 * t0f dir * t2f dir) / 2 - 2 * (t1f dir / t0f dir) -
      (1 / t0f dir ^ 2 - 1 / S₀ ^ 2) / 2
  have hrad_dir := hrad T dvec hTd hTmax_le
  have ht0_pos : ∀ dir : Sphere2, 0 < t0f dir := fun dir => htmin.trans_le (hrad_dir dir).1
  have hu_cont : Continuous (fun dir : Sphere2 => inner ℝ (dir : Space3) dvec) :=
    continuous_subtypeVal.inner continuous_const
  have hb0_pos : 0 < T ^ 2 - ‖dvec‖ ^ 2 := by
    have hd_nn : 0 ≤ ‖dvec‖ := norm_nonneg dvec
    nlinarith
  have hA_ne : ∀ dir : Sphere2,
      (T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T - inner ℝ (dir : Space3) dvec) ≠ 0 := fun dir => by
    have hcs := abs_real_inner_le_norm (dir : Space3) dvec
    rw [mem_sphere_zero_iff_norm.mp dir.property, one_mul] at hcs
    have := (abs_le.mp hcs).2
    linarith
  have ht0_cont : Continuous t0f := by
    unfold t0f ds4CollarT0
    exact continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_const.sub hu_cont))) hA_ne
  have ht1_cont : Continuous t1f := by
    unfold t1f ds4CollarT1
    refine Continuous.div ?_ (continuous_const.mul
      (continuous_const.add (continuous_const.mul (continuous_const.sub hu_cont))))
      (fun dir => mul_ne_zero two_ne_zero (hA_ne dir))
    have hA_c : Continuous (fun dir : Sphere2 =>
        (T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T - inner ℝ (dir : Space3) dvec)) :=
      continuous_const.add (continuous_const.mul (continuous_const.sub hu_cont))
    have hC1_c : Continuous (fun dir : Sphere2 =>
        (T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T + inner ℝ (dir : Space3) dvec)) :=
      continuous_const.add (continuous_const.mul (continuous_const.add hu_cont))
    exact continuous_const.add
      ((continuous_const.mul ((continuous_const.sub
        ((continuous_const.mul hA_c).mul hC1_c)).div_const _)).div_const _)
  have ht2_cont : Continuous t2f := by
    unfold t2f ds4CollarT2
    refine Continuous.div ?_ (continuous_const.mul
      (continuous_const.add (continuous_const.mul (continuous_const.sub hu_cont))))
      (fun dir => mul_ne_zero two_ne_zero (hA_ne dir))
    have hA_c : Continuous (fun dir : Sphere2 =>
        (T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T - inner ℝ (dir : Space3) dvec)) :=
      continuous_const.add (continuous_const.mul (continuous_const.sub hu_cont))
    have hC1_c : Continuous (fun dir : Sphere2 =>
        (T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T + inner ℝ (dir : Space3) dvec)) :=
      continuous_const.add (continuous_const.mul (continuous_const.add hu_cont))
    have hα_c : Continuous (fun dir : Sphere2 =>
        (2 * (T ^ 2 - ‖dvec‖ ^ 2) * ((T ^ 2 - ‖dvec‖ ^ 2) + 4 * T + 4) -
          4 * ((T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T - inner ℝ (dir : Space3) dvec)) *
            ((T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T + inner ℝ (dir : Space3) dvec))) /
          (T ^ 2 - ‖dvec‖ ^ 2) ^ 2) :=
      (continuous_const.sub ((continuous_const.mul hA_c).mul hC1_c)).div_const _
    exact continuous_const.mul (continuous_const.sub ((hα_c.pow 2).div_const _))
  have hw0_cont : Continuous w0f := ((ht0_cont.pow 2).sub continuous_const).div_const 2
  have hw1_cont : Continuous w1f :=
    (ht0_cont.mul ht1_cont).sub (continuous_const.mul
      ((ht0_cont.log fun dir => (ht0_pos dir).ne').sub continuous_const))
  have hw2_cont : Continuous w2f :=
    ((((ht1_cont.pow 2).add ((continuous_const.mul ht0_cont).mul ht2_cont)).div_const 2).sub
      (continuous_const.mul (ht1_cont.div ht0_cont fun dir => (ht0_pos dir).ne'))).sub
      (((continuous_const.div (ht0_cont.pow 2) fun dir => pow_ne_zero 2 (ht0_pos dir).ne').sub
        continuous_const).div_const 2)
  let c0 : ℝ := S₀ ^ 2 / 2 + (4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w0f dir ∂sphereMeasure
  let c1 : ℝ := -(2 * Real.log S₀) + (4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w1f dir ∂sphereMeasure
  let c2 : ℝ := -(1 / (2 * S₀ ^ 2)) + (4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w2f dir ∂sphereMeasure
  let a₀ : ℝ := c0
  let a₁ : ℝ := 4 * c0 + c1
  let a₂ : ℝ := 10 * c0 + 4 * c1 + c2
  have havg_bound : ∀ {g : Sphere2 → ℝ}, Continuous g → ∀ {B : ℝ}, 0 ≤ B →
      (∀ dir, |g dir| ≤ B) → |(4 * Real.pi)⁻¹ * ∫ dir : Sphere2, g dir ∂sphereMeasure| ≤ B := by
    intro g hg B hB hgb
    have hpi : 0 < 4 * Real.pi := by positivity
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpi)]
    have h1 : |∫ dir : Sphere2, g dir ∂sphereMeasure| ≤
        ∫ dir : Sphere2, |g dir| ∂sphereMeasure := abs_integral_le_integral_abs
    have h2 : ∫ dir : Sphere2, |g dir| ∂sphereMeasure ≤
        ∫ _ : Sphere2, B ∂sphereMeasure :=
      integral_mono (integrable_sphere_of_continuous hg).abs (integrable_const B) hgb
    rw [integral_const, sphereMeasure_real_univ, smul_eq_mul] at h2
    calc (4 * Real.pi)⁻¹ * |∫ dir : Sphere2, g dir ∂sphereMeasure|
        ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi * B) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_pos.mpr hpi).le
      _ = B := by field_simp [hpi.ne']
  have hc0_le : |c0| ≤ M_comb := by
    have hw0_b : ∀ dir : Sphere2, |w0f dir| ≤ 1 / 2 + S₀ ^ 2 / 2 := fun dir => by
      have ht := hrad_dir dir
      have ht0_sq : t0f dir ^ 2 ≤ 1 := by nlinarith [ht0_pos dir, ht.2.1]
      dsimp only [w0f]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (t0f dir)], by nlinarith [sq_nonneg S₀]⟩
    have h1 := abs_add_le (S₀ ^ 2 / 2) ((4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w0f dir ∂sphereMeasure)
    have h2 := havg_bound hw0_cont (by positivity) hw0_b
    rw [abs_of_nonneg (by positivity : 0 ≤ S₀ ^ 2 / 2)] at h1
    have h3 : S₀ ^ 2 / 2 + (1 / 2 + S₀ ^ 2 / 2) ≤ M_w := by
      dsimp only [M_w]
      have : 0 ≤ 2 * (|Real.log tmin| + |Real.log S₀| + K1 / tmin) + M_p ^ 2 +
          3 * M_p ^ 2 / 2 + (1 / tmin ^ 2 + 1 / S₀ ^ 2) / 2 +
          (4 * |Real.log S₀| + 1 / S₀ ^ 2) / 2 := by positivity
      linarith
    exact (h1.trans (by linarith)).trans (h3.trans (le_max_left _ _))
  have hc1_le : |c1| ≤ M_comb := by
    have hw1_b : ∀ dir : Sphere2,
        |w1f dir| ≤ M_p ^ 2 + 2 * (|Real.log tmin| + |Real.log S₀|) := fun dir => by
      have ht := hrad_dir dir
      have ht0_le1 : |t0f dir| ≤ M_p := by
        rw [abs_of_pos (ht0_pos dir)]; exact ht.2.1.trans hMp
      have ht1_le1 : |t1f dir| ≤ M_p := ht.2.2.1.trans (le_max_left _ _)
      have hlog_b : |Real.log (t0f dir)| ≤ |Real.log tmin| := by
        have h1 : Real.log tmin ≤ Real.log (t0f dir) := Real.log_le_log htmin ht.1
        have h2 : Real.log (t0f dir) ≤ 0 := Real.log_nonpos (ht0_pos dir).le ht.2.1
        have h3 : Real.log tmin ≤ 0 := h1.trans h2
        rw [abs_of_nonpos h2, abs_of_nonpos h3]; linarith
      dsimp only [w1f]
      have htri := abs_sub (t0f dir * t1f dir) (2 * (Real.log (t0f dir) - Real.log S₀))
      have htri2 := abs_sub (Real.log (t0f dir)) (Real.log S₀)
      rw [abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos] at htri
      have hprod : |t0f dir| * |t1f dir| ≤ M_p ^ 2 := by
        nlinarith [abs_nonneg (t0f dir), abs_nonneg (t1f dir)]
      linarith
    have h1 := abs_add_le (-(2 * Real.log S₀))
      ((4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w1f dir ∂sphereMeasure)
    have h2 := havg_bound hw1_cont (by positivity) hw1_b
    rw [abs_neg, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos] at h1
    have h3 : 2 * |Real.log S₀| + (M_p ^ 2 + 2 * (|Real.log tmin| + |Real.log S₀|)) ≤ M_w := by
      dsimp only [M_w]
      have : 0 ≤ 1 / 2 + S₀ ^ 2 / 2 + 2 * (K1 / tmin) + 3 * M_p ^ 2 / 2 +
          (1 / tmin ^ 2 + 1 / S₀ ^ 2) / 2 + (S₀ ^ 2 + 1 / S₀ ^ 2) / 2 := by positivity
      linarith
    exact (h1.trans (by linarith)).trans (h3.trans (le_max_left _ _))
  have hc2_le : |c2| ≤ M_comb := by
    have hw2_b : ∀ dir : Sphere2,
        |w2f dir| ≤ 3 * M_p ^ 2 / 2 + 2 * (K1 / tmin) + (1 / tmin ^ 2 + 1 / S₀ ^ 2) / 2 := by
      intro dir
      have ht := hrad_dir dir
      have ht0p := ht0_pos dir
      have ht0_ge' : tmin ≤ t0f dir := ht.1
      have ht1_K1 : |t1f dir| ≤ K1 := ht.2.2.1
      have ht1_le1 : |t1f dir| ≤ M_p := ht1_K1.trans (le_max_left _ _)
      have ht2_le1 : |t2f dir| ≤ M_p := ht.2.2.2.1.trans (le_max_left _ _)
      have ht0_le1 : |t0f dir| ≤ M_p := by rw [abs_of_pos ht0p]; exact ht.2.1.trans hMp
      have hterm1 : |(t1f dir ^ 2 + 2 * t0f dir * t2f dir) / 2| ≤ 3 * M_p ^ 2 / 2 := by
        rw [abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
        have h1 := abs_add_le (t1f dir ^ 2) (2 * t0f dir * t2f dir)
        rw [abs_pow, abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos] at h1
        have hs1 : |t1f dir| ^ 2 ≤ M_p ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht1_le1 2
        have hs2 : |t0f dir| * |t2f dir| ≤ M_p ^ 2 := by
          nlinarith [abs_nonneg (t0f dir), abs_nonneg (t2f dir)]
        linarith
      have hterm2 : |2 * (t1f dir / t0f dir)| ≤ 2 * (K1 / tmin) := by
        rw [abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos, abs_div, abs_of_pos ht0p]
        have := div_le_div₀ hK1 ht1_K1 htmin ht0_ge'
        linarith
      have hterm3 : |(1 / t0f dir ^ 2 - 1 / S₀ ^ 2) / 2| ≤ (1 / tmin ^ 2 + 1 / S₀ ^ 2) / 2 := by
        rw [abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
        have h1 := abs_sub (1 / t0f dir ^ 2) (1 / S₀ ^ 2)
        rw [abs_of_pos (by positivity : 0 < 1 / t0f dir ^ 2),
          abs_of_pos (by positivity : 0 < 1 / S₀ ^ 2)] at h1
        have h2 : 1 / t0f dir ^ 2 ≤ 1 / tmin ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos htmin)
            (pow_le_pow_left₀ htmin.le ht0_ge' 2)
        linarith
      dsimp only [w2f]
      have h1 := abs_sub ((t1f dir ^ 2 + 2 * t0f dir * t2f dir) / 2 - 2 * (t1f dir / t0f dir))
        ((1 / t0f dir ^ 2 - 1 / S₀ ^ 2) / 2)
      have h2 := abs_sub ((t1f dir ^ 2 + 2 * t0f dir * t2f dir) / 2) (2 * (t1f dir / t0f dir))
      linarith
    have h1 := abs_add_le (-(1 / (2 * S₀ ^ 2)))
      ((4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w2f dir ∂sphereMeasure)
    have h2 := havg_bound hw2_cont (by positivity) hw2_b
    rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * S₀ ^ 2))] at h1
    have h3 : 1 / (2 * S₀ ^ 2) + (3 * M_p ^ 2 / 2 + 2 * (K1 / tmin) +
        (1 / tmin ^ 2 + 1 / S₀ ^ 2) / 2) ≤ M_w := by
      have hrew : 1 / (2 * S₀ ^ 2) = (1 / S₀ ^ 2) / 2 := by ring
      rw [hrew]
      dsimp only [M_w]
      have : 0 ≤ 1 / 2 + S₀ ^ 2 / 2 + 2 * (|Real.log tmin| + |Real.log S₀|) + M_p ^ 2 +
          (S₀ ^ 2 + 4 * |Real.log S₀|) / 2 := by positivity
      linarith
    exact (h1.trans (by linarith)).trans (h3.trans (le_max_left _ _))
  have ha0_le : |a₀| ≤ M_coeff := by
    dsimp only [a₀, M_coeff]
    have : M_comb ≤ 3 * M_comb ^ 2 := by nlinarith
    exact hc0_le.trans this
  have ha1_le : |a₁| ≤ M_coeff := by
    dsimp only [a₁, M_coeff]
    have h1 := abs_add_le (4 * c0) c1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    nlinarith
  have ha2_le : |a₂| ≤ M_coeff := by
    dsimp only [a₂, M_coeff]
    have h1 := abs_add_le (10 * c0 + 4 * c1) c2
    have h2 := abs_add_le (10 * c0) (4 * c1)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
    nlinarith
  refine ⟨a₀, a₁, a₂, ha0_le, ha1_le, ha2_le, fun q hq => ?_⟩
  have hq0 : 0 < q := hq.1
  have hq_lt1 : q < q1 := hq.2.trans_le (min_le_left _ _)
  have hqS : q < S₀ ^ 2 := hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hqd : q < δ / (δ + 2) := hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq_half : q ≤ 1 / 2 := hq.2.le.trans hq₀_half
  have hq_lt_one : q < 1 := hq_half.trans_lt (by norm_num)
  have hsplit := ds4Profile_split (φ := fun _ => (1 : ℝ)) hδ hTd measurable_const zero_le_one
    (fun _ _ => by norm_num) hq0 hqS hqd
  dsimp only [ds4SquareLow, ds4InvOneSubPow4, ds4PointQT, ds4RadialKernel] at hsplit
  have hmid_val : ∫ dir : Sphere2, (∫ t in Set.Ioo (q / S₀) S₀,
      (1 : ℝ) * ((t - q / t) ^ 2 / t)) ∂sphereMeasure =
      4 * Real.pi * (S₀ ^ 2 - 4 * Real.log S₀ * q - 1 / S₀ ^ 2 * q ^ 2 -
        2 * q * Real.log (1 / q)) := by
    have hqS_pos : 0 < q / S₀ := div_pos hq0 hS0
    have hqS_le : q / S₀ ≤ S₀ := ((div_lt_iff₀ hS0).mpr (by nlinarith)).le
    have h1 : ∫ t in Set.Ioo (q / S₀) S₀, (t - q / t) ^ 2 / t =
        S₀ ^ 2 - 4 * Real.log S₀ * q - 1 / S₀ ^ 2 * q ^ 2 - 2 * q * Real.log (1 / q) := by
      have hex := integral_Ioo_kernel_weight_exact hqS_pos hqS_le (q := q)
      unfold ds4RadialKernel at hex
      rw [hex]
      have hlog : Real.log (S₀ / (q / S₀)) = 2 * Real.log S₀ + Real.log (1 / q) := by
        have hdiv : S₀ / (q / S₀) = S₀ ^ 2 * (1 / q) := by field_simp [hS0.ne', hq0.ne']
        rw [hdiv, Real.log_mul (pow_ne_zero 2 hS0.ne') (one_div_ne_zero hq0.ne'), Real.log_pow]
        push_cast; ring
      rw [hlog]
      field_simp [hS0.ne', hq0.ne']
      ring
    simp only [one_mul, h1, integral_const, sphereMeasure_real_univ, smul_eq_mul]
  have hwing_dir : ∀ dir : Sphere2,
      |(∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q), (1 : ℝ) * ((t - q / t) ^ 2 / t)) -
        (w0f dir + w1f dir * q + w2f dir * q ^ 2)| ≤ C_w * q ^ 3 := fun dir => by
    obtain ⟨hStp, htp1, _⟩ := ds4PointST_mem_openInterval_wing_iff hδ hTd dir hq0 hqS hqd
    obtain ⟨ht0_ge, ht0_le, ht1_le, ht2_le, htp_app⟩ := hrad_dir dir
    obtain ⟨htp_poly, htp_half⟩ := htp_app q ⟨hq0, hq_lt1⟩
    exact ds4Collar_wing_const_one_approx htmin hK1 hK3 hS0 hq0 hq_lt_one
      ht0_ge ht0_le ht1_le ht2_le hStp htp1 htp_poly htp_half
  have hwing_int_err : |(4 * Real.pi)⁻¹ * ∫ dir : Sphere2,
      (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q), (1 : ℝ) * ((t - q / t) ^ 2 / t))
        ∂sphereMeasure -
      ((4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w0f dir ∂sphereMeasure +
        (4 * Real.pi)⁻¹ * (∫ dir : Sphere2, w1f dir ∂sphereMeasure) * q +
        (4 * Real.pi)⁻¹ * (∫ dir : Sphere2, w2f dir ∂sphereMeasure) * q ^ 2)| ≤ C_w * q ^ 3 := by
    let g_err : Sphere2 → ℝ := fun dir =>
      (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q), (1 : ℝ) * ((t - q / t) ^ 2 / t)) -
        (w0f dir + w1f dir * q + w2f dir * q ^ 2)
    have htp_cont : Continuous (fun dir : Sphere2 => ds4CollarRadius T dvec dir q) := by
      unfold ds4CollarRadius
      have hA_c : Continuous (fun dir : Sphere2 =>
          (T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T - inner ℝ (dir : Space3) dvec)) :=
        continuous_const.add (continuous_const.mul (continuous_const.sub hu_cont))
      have hC_c : Continuous (fun dir : Sphere2 =>
          q * ((T ^ 2 - ‖dvec‖ ^ 2) + 2 * (T + inner ℝ (dir : Space3) dvec))) :=
        continuous_const.mul
          (continuous_const.add (continuous_const.mul (continuous_const.add hu_cont)))
      exact (continuous_const.add (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_const.mul hA_c).mul hC_c)))).div
        (continuous_const.mul hA_c) (fun dir => mul_ne_zero two_ne_zero (hA_ne dir))
    have hwing_cont : Continuous (fun dir : Sphere2 =>
        ∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q), (1 : ℝ) * ((t - q / t) ^ 2 / t)) := by
      have heq : (fun dir : Sphere2 =>
          ∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q), (1 : ℝ) * ((t - q / t) ^ 2 / t)) =
          fun dir => ((ds4CollarRadius T dvec dir q) ^ 2 - S₀ ^ 2) / 2 -
            2 * q * Real.log (ds4CollarRadius T dvec dir q / S₀) -
            q ^ 2 / 2 * (1 / (ds4CollarRadius T dvec dir q) ^ 2 - 1 / S₀ ^ 2) := by
        funext dir
        obtain ⟨hStp, _, _⟩ := ds4PointST_mem_openInterval_wing_iff hδ hTd dir hq0 hqS hqd
        simp only [one_mul]
        exact integral_Ioo_kernel_weight_exact hS0 hStp.le
      rw [heq]
      have htp_pos_all : ∀ dir : Sphere2, ds4CollarRadius T dvec dir q ≠ 0 := fun dir =>
        (hS0.trans (ds4PointST_mem_openInterval_wing_iff hδ hTd dir hq0 hqS hqd).1).ne'
      exact (((htp_cont.pow 2).sub continuous_const).div_const 2).sub
        (continuous_const.mul ((htp_cont.div_const S₀).log fun dir =>
          div_ne_zero (htp_pos_all dir) hS0.ne')) |> fun h =>
        h.sub (continuous_const.mul ((continuous_const.div (htp_cont.pow 2) fun dir =>
          pow_ne_zero 2 (htp_pos_all dir)).sub continuous_const))
    have hg_cont : Continuous g_err :=
      hwing_cont.sub ((hw0_cont.add (hw1_cont.mul continuous_const)).add
        (hw2_cont.mul continuous_const))
    have hsplit_g : (4 * Real.pi)⁻¹ * ∫ dir : Sphere2, g_err dir ∂sphereMeasure =
        (4 * Real.pi)⁻¹ * ∫ dir : Sphere2,
          (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q), (1 : ℝ) * ((t - q / t) ^ 2 / t))
            ∂sphereMeasure -
        ((4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w0f dir ∂sphereMeasure +
          (4 * Real.pi)⁻¹ * (∫ dir : Sphere2, w1f dir ∂sphereMeasure) * q +
          (4 * Real.pi)⁻¹ * (∫ dir : Sphere2, w2f dir ∂sphereMeasure) * q ^ 2) := by
      have i0 := integrable_sphere_of_continuous hw0_cont
      have i1 := (integrable_sphere_of_continuous hw1_cont).mul_const q
      have i2 := (integrable_sphere_of_continuous hw2_cont).mul_const (q ^ 2)
      have iw := integrable_sphere_of_continuous hwing_cont
      have i01 : Integrable (fun dir : Sphere2 => w0f dir + w1f dir * q) sphereMeasure := i0.add i1
      have i012 : Integrable (fun dir : Sphere2 => w0f dir + w1f dir * q + w2f dir * q ^ 2)
          sphereMeasure := i01.add i2
      dsimp only [g_err]
      rw [integral_sub iw i012, integral_add i01 i2, integral_add i0 i1,
        integral_mul_const, integral_mul_const]
      ring
    rw [← hsplit_g]
    exact havg_bound hg_cont (by positivity) hwing_dir
  let S_sm : ℝ := (S₀ ^ 2 - 4 * Real.log S₀ * q - 1 / S₀ ^ 2 * q ^ 2) / 2 +
    (4 * Real.pi)⁻¹ * ∫ dir : Sphere2,
      (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q), (1 : ℝ) * ((t - q / t) ^ 2 / t))
        ∂sphereMeasure
  have hprof_eq : ds4Profile D (fun _ => (1 : ℝ)) q =
      ((1 - q) ^ 4)⁻¹ * S_sm - ((1 - q) ^ 4)⁻¹ * (q * Real.log (1 / q)) := by
    rw [hsplit, hmid_val]
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    dsimp only [S_sm]
    field_simp [hpi]
    ring
  have hSsm_err : |S_sm - (c0 + c1 * q + c2 * q ^ 2)| ≤ C_w * q ^ 3 := by
    have heq : S_sm - (c0 + c1 * q + c2 * q ^ 2) =
        (4 * Real.pi)⁻¹ * ∫ dir : Sphere2,
          (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q), (1 : ℝ) * ((t - q / t) ^ 2 / t))
            ∂sphereMeasure -
        ((4 * Real.pi)⁻¹ * ∫ dir : Sphere2, w0f dir ∂sphereMeasure +
          (4 * Real.pi)⁻¹ * (∫ dir : Sphere2, w1f dir ∂sphereMeasure) * q +
          (4 * Real.pi)⁻¹ * (∫ dir : Sphere2, w2f dir ∂sphereMeasure) * q ^ 2) := by
      dsimp only [S_sm, c0, c1, c2]; ring
    rw [heq]
    exact hwing_int_err
  have hprod_sm := poly2_mul_approx hq0.le hq_lt_one.le (by linarith : 0 ≤ M_comb) hCw
    (by norm_num : (0 : ℝ) ≤ 2000) hc0_le hc1_le hc2_le
    (by rw [abs_of_pos one_pos]; linarith) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 10)]; linarith)
    hSsm_err (by simpa only [ds4InvOneSubPow4] using inv_one_sub_pow4_approx hq0.le hq_half)
  have hprod_eq : S_sm * ((1 - q) ^ 4)⁻¹ - (a₀ + a₁ * q + a₂ * q ^ 2) =
      ((1 - q) ^ 4)⁻¹ * S_sm - (a₀ + a₁ * q + a₂ * q ^ 2) := by ring
  have hsm_part : |((1 - q) ^ 4)⁻¹ * S_sm - (a₀ + a₁ * q + a₂ * q ^ 2)| ≤
      (C_w * (3 * M_comb + 2000) + 3 * M_comb * 2000 + 3 * M_comb ^ 2) * q ^ 3 := by
    rw [← hprod_eq]
    have hcoeff : c0 * 1 + (c0 * 4 + c1 * 1) * q + (c0 * 10 + c1 * 4 + c2 * 1) * q ^ 2 =
        a₀ + a₁ * q + a₂ * q ^ 2 := by dsimp only [a₀, a₁, a₂]; ring
    rwa [hcoeff] at hprod_sm
  have hlog_nn : 0 ≤ Real.log (1 / q) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hq0).mpr hq_lt_one.le)
  have hlog_part : |-(((1 - q) ^ 4)⁻¹ * (q * Real.log (1 / q))) -
      ((-1 : ℝ) * q + (-4 : ℝ) * q ^ 2) * Real.log (1 / q)| ≤
      1600 * (q ^ 2 * Real.sqrt q) := by
    have heq : -(((1 - q) ^ 4)⁻¹ * (q * Real.log (1 / q))) -
        ((-1 : ℝ) * q + (-4 : ℝ) * q ^ 2) * Real.log (1 / q) =
        -((((1 - q) ^ 4)⁻¹ - (1 + 4 * q)) * (q * Real.log (1 / q))) := by ring
    rw [heq, abs_neg, abs_mul, abs_mul, abs_of_pos hq0, abs_of_nonneg hlog_nn]
    have h1 := inv_one_sub_pow4_deg1_approx hq0.le hq_half
    unfold ds4InvOneSubPow4 at h1
    have h2 := sqrt_mul_log_inv_le hq0
    have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
    calc |((1 - q) ^ 4)⁻¹ - (1 + 4 * q)| * (q * Real.log (1 / q))
        ≤ (800 * q ^ 2) * (q * Real.log (1 / q)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hq0.le hlog_nn)
      _ = 800 * q ^ 2 * (Real.sqrt q * (Real.sqrt q * Real.log (1 / q))) := by
          rw [show q * Real.log (1 / q) = Real.sqrt q * (Real.sqrt q * Real.log (1 / q))
            by rw [← mul_assoc, hsq]]
      _ ≤ 800 * q ^ 2 * (Real.sqrt q * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg q))
            (by positivity)
      _ = 1600 * (q ^ 2 * Real.sqrt q) := by ring
  have hq3_le : q ^ 3 ≤ q ^ 2 * Real.sqrt q := by
    have hq2_le : q ^ 2 ≤ q := by rw [sq]; exact mul_le_of_le_one_right hq0.le hq_lt_one.le
    have h1 : q ≤ Real.sqrt q := by
      have := Real.sqrt_le_sqrt hq2_le
      rwa [Real.sqrt_sq hq0.le] at this
    calc q ^ 3 = q ^ 2 * q := by ring
      _ ≤ q ^ 2 * Real.sqrt q := mul_le_mul_of_nonneg_left h1 (sq_nonneg q)
  rw [hprof_eq]
  have htot : ((1 - q) ^ 4)⁻¹ * S_sm - ((1 - q) ^ 4)⁻¹ * (q * Real.log (1 / q)) -
      (a₀ + a₁ * q + a₂ * q ^ 2 + ((-1 : ℝ) * q + (-4 : ℝ) * q ^ 2) * Real.log (1 / q)) =
      (((1 - q) ^ 4)⁻¹ * S_sm - (a₀ + a₁ * q + a₂ * q ^ 2)) +
      (-(((1 - q) ^ 4)⁻¹ * (q * Real.log (1 / q))) -
        ((-1 : ℝ) * q + (-4 : ℝ) * q ^ 2) * Real.log (1 / q)) := by ring
  rw [htot]
  have htri := abs_add_le (((1 - q) ^ 4)⁻¹ * S_sm - (a₀ + a₁ * q + a₂ * q ^ 2))
    (-(((1 - q) ^ 4)⁻¹ * (q * Real.log (1 / q))) -
      ((-1 : ℝ) * q + (-4 : ℝ) * q ^ 2) * Real.log (1 / q))
  have hcoeff_nn : 0 ≤ C_w * (3 * M_comb + 2000) + 3 * M_comb * 2000 + 3 * M_comb ^ 2 := by
    positivity
  have hstep1 : (C_w * (3 * M_comb + 2000) + 3 * M_comb * 2000 + 3 * M_comb ^ 2) * q ^ 3 ≤
      (C_w * (3 * M_comb + 2000) + 3 * M_comb * 2000 + 3 * M_comb ^ 2) * (q ^ 2 * Real.sqrt q) :=
    mul_le_mul_of_nonneg_left hq3_le hcoeff_nn
  dsimp only [C_E]
  linarith

private def ds4NearTerm (G : ℝ → ℝ) (q₀ b₁ ρ : ℝ) : ℝ :=
  4 * Real.sqrt ρ / Real.sqrt 6 *
    (ρ * (8 * Real.pi * ∫ q in Set.Ioo (0 : ℝ) q₀, G q * layerKernel (ρ * ds4VolP q)) + b₁)

private def ds4AsympPoly (A₀ A₁ A₂ B₁ B₂ β : ℝ) : ℝ :=
  |A₀| * β + |A₁| * Real.sqrt β + |A₂| +
    |B₁| * (Real.sqrt β * (|Real.log (Real.sqrt β)| + 1)) +
    |B₂| * (|Real.log (Real.sqrt β)| + 2)

private def ds4AsympRhs (A₀ A₁ A₂ B₁ B₂ C_pull w₀ β : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) *
    (48000 * ds4AsympPoly A₀ A₁ A₂ B₁ B₂ β * Real.exp (-(β * w₀ ^ 2) / 2) +
      3072 * C_pull / Real.sqrt (Real.sqrt β))

private def ds4AsympRhsConst (A₀ A₁ A₂ B₁ B₂ C_pull w₀ : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) *
    (48000 * (|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) * (8 / w₀ ^ 4) + 3072 * C_pull)

private theorem deSitter4_bd_unit_split {T : ℝ} {dvec : Space3}
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) {φ : Event4 → ℝ} (hφm : Measurable φ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y ∈ openInterval (-1 - T, dvec) (-1, 0), |φ y| ≤ C)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let D : Set Event4 := openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))
    ds4ScaledBdOp 1 ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)) φ ρ =
      ds4NearTerm (ds4Profile D φ) q₀ (-φ (-1, 0)) ρ + ds4TailTerm T dvec q₀ φ ρ := by
  intro D
  unfold ds4ScaledBdOp ds4NearTerm ds4TailTerm ds4KernelFactor
  let D_far : Set Event4 := D ∩ {y | ds4VolP q₀ ≤ deSitter4DiamondVolume 1 y (-1, 0)}
  let D_near : Set Event4 := D ∩ {y | deSitter4DiamondVolume 1 y (-1, 0) < ds4VolP q₀}
  let F : Event4 → ℝ := fun y => layerKernel (ρ * deSitter4DiamondVolume 1 y (-1, 0)) * φ y
  have hDm : MeasurableSet D := (isOpen_openInterval _ _).measurableSet
  have hV_meas : Measurable (fun y : Event4 => deSitter4DiamondVolume 1 y (-1, 0)) := by
    unfold deSitter4DiamondVolume; fun_prop
  have hD_far_m : MeasurableSet D_far :=
    hDm.inter (measurableSet_le measurable_const hV_meas)
  have hFm : Measurable F :=
    (continuous_cubicKernel.measurable.comp (measurable_const.mul hV_meas)).mul hφm
  have : IsFiniteMeasure ((deSitter4Measure 1).restrict D) :=
    isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num)
  have hIntD : IntegrableOn F D (deSitter4Measure 1) := by
    refine Integrable.mono' (integrable_const (150 * C)) hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hDm] with y hy
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul]
    have hVnn : 0 ≤ deSitter4DiamondVolume 1 y (-1, 0) := by
      rw [← deSitter4Measure_openInterval_eq one_pos (by norm_num) hy.2]
      exact ENNReal.toReal_nonneg
    have hk := (abs_layerKernel_le (mul_nonneg hρ hVnn)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) (by norm_num))
    rw [mul_one] at hk
    exact mul_le_mul hk (hC y hy) (abs_nonneg _) (by positivity)
  have hD_eq : D = D_near ∪ D_far := by
    ext y
    simp only [D_near, D_far, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hy => (lt_or_ge _ _).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint D_near D_far :=
    Set.disjoint_left.mpr fun y h1 h2 => by
      have h1' : deSitter4DiamondVolume 1 y (-1, 0) < ds4VolP q₀ := h1.2
      have h2' : ds4VolP q₀ ≤ deSitter4DiamondVolume 1 y (-1, 0) := h2.2
      exact not_lt_of_ge h2' h1'
  have hsplit : ∫ y in D, F y ∂deSitter4Measure 1 =
      ∫ y in D_near, F y ∂deSitter4Measure 1 + ∫ y in D_far, F y ∂deSitter4Measure 1 := by
    conv_lhs => rw [hD_eq]
    exact setIntegral_union hdisj hD_far_m
      (hIntD.mono_set Set.inter_subset_left) (hIntD.mono_set Set.inter_subset_left)
  have hnear := integral_openInterval_near_eq_profile hq₀ hq₀1 hφm hC0 hC hρ
  dsimp only at hnear
  change 4 / Real.sqrt 6 * Real.sqrt ρ * (ρ * ∫ y in D, F y ∂deSitter4Measure 1 - φ (-1, 0)) = _
  rw [hsplit]
  dsimp only [F]
  rw [hnear]
  ring

private theorem deSitterVolScale_pos {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) :
    0 < deSitterVolScale q₀ := by
  unfold deSitterVolScale
  have hv := ds4VolP_pos hq₀ hq₀1
  unfold ds4VolP at hv
  have hpi : 0 < 4 * Real.pi / 3 := by positivity
  have hinner : 0 < -Real.log (1 - q₀) - q₀ := pos_of_mul_pos_right hv hpi.le
  exact Real.sqrt_pos.mpr (by linarith)

private theorem sq_mul_exp_neg_le {β w₀ : ℝ} (hβ : 0 ≤ β) (hw₀ : 0 < w₀) :
    β ^ 2 * Real.exp (-(β * w₀ ^ 2) / 2) ≤ 8 / w₀ ^ 4 := by
  let u := β * w₀ ^ 2 / 2
  have hu : 0 ≤ u := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hu 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
  have hu2 : u ^ 2 / 2 ≤ Real.exp u := by linarith
  have h1 : u ^ 2 * Real.exp (-u) ≤ 2 := by
    rw [Real.exp_neg]
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [mul_inv_le_iff₀ hexp]
    linarith
  have hu_eq : β ^ 2 * Real.exp (-(β * w₀ ^ 2) / 2) = 4 / w₀ ^ 4 * (u ^ 2 * Real.exp (-u)) := by
    dsimp only [u]
    rw [show -(β * w₀ ^ 2) / 2 = -(β * w₀ ^ 2 / 2) by ring]
    field_simp [hw₀.ne']
    ring
  rw [hu_eq]
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / w₀ ^ 4)
  linarith [show 4 / w₀ ^ 4 * 2 = 8 / w₀ ^ 4 by ring]

private theorem asymptotic_q_rhs_poly_le {A₀ A₁ A₂ B₁ B₂ β : ℝ} (hβ1 : 1 ≤ β) :
    ds4AsympPoly A₀ A₁ A₂ B₁ B₂ β ≤
      (|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) * β ^ 2 := by
  unfold ds4AsympPoly
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ1
  have h1 : 1 ≤ Real.sqrt β := by rw [Real.one_le_sqrt]; exact hβ1
  have h2 : Real.sqrt β ≤ β := by nlinarith [Real.mul_self_sqrt hβ0]
  have hlog_nn : 0 ≤ Real.log (Real.sqrt β) := Real.log_nonneg h1
  have hlog_le : Real.log (Real.sqrt β) ≤ β :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)).trans (by linarith)
  have habs_log : |Real.log (Real.sqrt β)| ≤ β := by rwa [abs_of_nonneg hlog_nn]
  have hβ_sq : β ≤ β ^ 2 := by nlinarith
  have h1_sq : 1 ≤ β ^ 2 := by nlinarith
  have ht0 : |A₀| * β ≤ |A₀| * β ^ 2 := mul_le_mul_of_nonneg_left hβ_sq (abs_nonneg _)
  have ht1 : |A₁| * Real.sqrt β ≤ |A₁| * β ^ 2 :=
    mul_le_mul_of_nonneg_left (h2.trans hβ_sq) (abs_nonneg _)
  have ht2 : |A₂| ≤ |A₂| * β ^ 2 := by nlinarith [abs_nonneg A₂]
  have ht3 : |B₁| * (Real.sqrt β * (|Real.log (Real.sqrt β)| + 1)) ≤ |B₁| * (2 * β ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hl : |Real.log (Real.sqrt β)| + 1 ≤ 2 * β := by linarith
    have hm := mul_le_mul h2 hl (by positivity) hβ0
    linarith [show β * (2 * β) = 2 * β ^ 2 by ring]
  have ht4 : |B₂| * (|Real.log (Real.sqrt β)| + 2) ≤ |B₂| * (3 * β ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith
  linarith

private theorem asymptotic_q_rhs_le_const {A₀ A₁ A₂ B₁ B₂ C_pull w₀ β : ℝ}
    (hw₀ : 0 < w₀) (hC_pull : 0 ≤ C_pull) (hβ1 : 1 ≤ β) :
    ds4AsympRhs A₀ A₁ A₂ B₁ B₂ C_pull w₀ β ≤ ds4AsympRhsConst A₀ A₁ A₂ B₁ B₂ C_pull w₀ := by
  unfold ds4AsympRhs ds4AsympRhsConst
  have hpoly := asymptotic_q_rhs_poly_le (A₀ := A₀) (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) hβ1
  have hexp := sq_mul_exp_neg_le (zero_le_one.trans hβ1) hw₀
  have hM : 0 ≤ |A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂| := by positivity
  have h1 : 48000 * ds4AsympPoly A₀ A₁ A₂ B₁ B₂ β * Real.exp (-(β * w₀ ^ 2) / 2) ≤
      48000 * (|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) * (8 / w₀ ^ 4) := by
    calc _ ≤ 48000 * ((|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) * β ^ 2) *
              Real.exp (-(β * w₀ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly (by norm_num)) (Real.exp_pos _).le
      _ = 48000 * (|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) *
            (β ^ 2 * Real.exp (-(β * w₀ ^ 2) / 2)) := by ring
      _ ≤ 48000 * (|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) * (8 / w₀ ^ 4) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
  have hss1 : 1 ≤ Real.sqrt (Real.sqrt β) := by
    rw [Real.one_le_sqrt, Real.one_le_sqrt]; exact hβ1
  have h2 : 3072 * C_pull / Real.sqrt (Real.sqrt β) ≤ 3072 * C_pull :=
    div_le_self (by positivity) hss1
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

private theorem asymptotic_q_tendsto_of_bound {G : ℝ → ℝ} {q₀ a₀ a₁ a₂ b₁ b₂ C_E : ℝ}
    (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) (hCE : 0 ≤ C_E)
    (hGmeas : AEStronglyMeasurable G (volume.restrict (Set.Ioo (0 : ℝ) q₀)))
    (hG : ∀ q ∈ Set.Ioo (0 : ℝ) q₀,
      |G q - (a₀ + a₁ * q + a₂ * q ^ 2 + (b₁ * q + b₂ * q ^ 2) * Real.log (1 / q))| ≤
        C_E * (q ^ 2 * Real.sqrt q)) :
    Tendsto (ds4NearTerm G q₀ b₁) atTop (𝓝 (2 * (b₂ - b₁))) := by
  unfold ds4NearTerm
  let w₀ := deSitterVolScale q₀
  have hw₀ : 0 < w₀ := deSitterVolScale_pos hq₀ hq₀1
  let A₀ := a₀
  let A₁ := a₁ - 2 / 3 * a₀
  let B₁ := b₁
  let B₂ := b₂ - b₁
  let A₂ := a₂ - a₁ + 1 / 12 * a₀ + 1 / 3 * b₁
  let C_pull := (C_E + 60 * (|A₀| + |A₁| + |A₂| + |B₁| + |B₂|) / (1 - q₀) ^ 3) / (1 - q₀)
  have h1q₀ : 0 < 1 - q₀ := by linarith
  have hC_pull : 0 ≤ C_pull := by positivity
  let M_AB := |A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|
  have hlim_exp : Tendsto (fun ρ : ℝ =>
      (ρ * (2 * Real.pi / 3)) ^ 2 * Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun ρ : ℝ => ρ * (2 * Real.pi / 3 * (w₀ ^ 2 / 2))) atTop atTop :=
      tendsto_id.atTop_mul_const (by positivity)
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hmul).const_mul (4 / w₀ ^ 4)
    rw [mul_zero] at h1
    refine h1.congr fun ρ => ?_
    dsimp only [Function.comp_apply]
    rw [show -((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2 = -(ρ * (2 * Real.pi / 3 * (w₀ ^ 2 / 2)))
      by ring]
    field_simp [hw₀.ne']
    ring
  have hlim_ss : Tendsto (fun ρ : ℝ => Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3))))
      atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B =>
      ⟨(max B 0) ^ 4 / (2 * Real.pi / 3), fun ρ hρ => ?_⟩
    have hpi : 0 < 2 * Real.pi / 3 := by positivity
    have h1 : (max B 0) ^ 4 ≤ ρ * (2 * Real.pi / 3) := (div_le_iff₀ hpi).mp hρ
    have h2 : (max B 0) ^ 2 ≤ Real.sqrt (ρ * (2 * Real.pi / 3)) := by
      have := Real.sqrt_le_sqrt h1
      rwa [show (max B 0) ^ 4 = ((max B 0) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)] at this
    have h3 : max B 0 ≤ Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3))) := by
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (le_max_right B 0)] at this
    exact (le_max_left B 0).trans h3
  have hlim_div : Tendsto (fun ρ : ℝ =>
      3072 * C_pull / Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim_ss
  have hlim_rhs : Tendsto (fun ρ : ℝ => (2 / Real.sqrt Real.pi) *
      (48000 * M_AB * ((ρ * (2 * Real.pi / 3)) ^ 2 *
        Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2)) +
      3072 * C_pull / Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3))))) atTop (𝓝 0) := by
    have h := ((hlim_exp.const_mul (48000 * M_AB)).add hlim_div).const_mul (2 / Real.sqrt Real.pi)
    simpa only [mul_zero, add_zero] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_ev := (Metric.tendsto_nhds.mp hlim_rhs) ε hε
  filter_upwards [h_ev, eventually_ge_atTop (3 / (2 * Real.pi))] with ρ hρ_eps hρ_ge
  have hβ1 : 1 ≤ ρ * (2 * Real.pi / 3) := by
    have hpi : 0 < 2 * Real.pi / 3 := by positivity
    have := mul_le_mul_of_nonneg_right hρ_ge hpi.le
    linarith [show 3 / (2 * Real.pi) * (2 * Real.pi / 3) = 1 by field_simp [Real.pi_ne_zero]]
  have hρ0 : 0 < ρ := by
    have : 0 < 3 / (2 * Real.pi) := by positivity
    linarith
  have hbd := asymptotic_q_bound hq₀ hq₀1 hCE hρ0 hGmeas hG
  dsimp only at hbd
  rw [Real.sqrt_div hρ0.le 6, ← mul_div_assoc, Real.sqrt_inv, ← div_eq_mul_inv,
    ← Real.log_sqrt (by positivity : 0 ≤ ρ * (2 * Real.pi / 3)),
    Real.sqrt_inv, Real.sqrt_inv, ← div_eq_mul_inv] at hbd
  have hpoly := asymptotic_q_rhs_poly_le (A₀ := A₀) (A₁ := A₁) (A₂ := A₂)
    (B₁ := B₁) (B₂ := B₂) hβ1
  unfold ds4AsympPoly at hpoly
  have hstep : (2 / Real.sqrt Real.pi) *
      (48000 * (|A₀| * (ρ * (2 * Real.pi / 3)) + |A₁| * Real.sqrt (ρ * (2 * Real.pi / 3)) +
        |A₂| + |B₁| * (Real.sqrt (ρ * (2 * Real.pi / 3)) *
          (|Real.log (Real.sqrt (ρ * (2 * Real.pi / 3)))| + 1)) +
        |B₂| * (|Real.log (Real.sqrt (ρ * (2 * Real.pi / 3)))| + 2)) *
        Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2) +
        3072 * C_pull / Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3)))) ≤
      (2 / Real.sqrt Real.pi) *
        (48000 * M_AB * ((ρ * (2 * Real.pi / 3)) ^ 2 *
          Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2)) +
        3072 * C_pull / Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3)))) := by
    have hexp_nn : 0 ≤ Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2) :=
      (Real.exp_pos _).le
    have h1 : 48000 * (|A₀| * (ρ * (2 * Real.pi / 3)) +
          |A₁| * Real.sqrt (ρ * (2 * Real.pi / 3)) + |A₂| +
          |B₁| * (Real.sqrt (ρ * (2 * Real.pi / 3)) *
            (|Real.log (Real.sqrt (ρ * (2 * Real.pi / 3)))| + 1)) +
          |B₂| * (|Real.log (Real.sqrt (ρ * (2 * Real.pi / 3)))| + 2)) *
          Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2) ≤
        48000 * M_AB * ((ρ * (2 * Real.pi / 3)) ^ 2 *
          Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2)) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (by norm_num : (0 : ℝ) ≤ 48000)) hexp_nn
      dsimp only [M_AB]
      linarith [show 48000 * ((|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) *
          (ρ * (2 * Real.pi / 3)) ^ 2) *
          Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2) =
          48000 * (|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) *
            ((ρ * (2 * Real.pi / 3)) ^ 2 *
              Real.exp (-((ρ * (2 * Real.pi / 3)) * w₀ ^ 2) / 2)) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 (le_refl _)) (by positivity)
  rw [Real.dist_eq] at hρ_eps ⊢
  rw [sub_zero, abs_of_nonneg (by positivity)] at hρ_eps
  exact (hbd.trans hstep).trans_lt hρ_eps

theorem expected_sprinkledOperator_deSitter4_const_one_tendsto
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 => ∫ s,
        sprinkledOperator (ρ : ℝ) (fun _ => (1 : ℝ)) x s
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop
      (𝓝 (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
              (event4ToCoordinates x) / 2))) := by
  have hR : PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
      (event4ToCoordinates x) = 12 * H ^ 2 :=
    scalarCurvature_deSitter4Metric hH (by rwa [event4ToCoordinates_zero])
  rw [hR, show -(12 * H ^ 2 / 2) = H ^ 2 * (2 * ((-4 : ℝ) - (-1)) + 0) by ring]
  let lam : ℝ := -x.1
  have hlam : 0 < lam := neg_pos.mpr hx
  let T : ℝ := (x.1 - p.1) / lam
  let dvec : Space3 := lam⁻¹ • (p.2 - x.2)
  have hnorm_lt : ‖dvec‖ < T := by
    have hp : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    dsimp only [dvec, T]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), norm_sub_rev,
      inv_mul_eq_div]
    exact div_lt_div_of_pos_right hp hlam
  let δ : ℝ := T - ‖dvec‖
  have hδ : 0 < δ := sub_pos.mpr hnorm_lt
  have hTd : δ ≤ T - ‖dvec‖ := le_refl _
  have hδT : δ ≤ T := by dsimp only [δ]; linarith [norm_nonneg dvec]
  obtain ⟨q₀, M_coeff, C_E, hq₀, hq₀1, _, hCE, hprof⟩ := ds4Profile_const_one_approx hδ hδT
  obtain ⟨a₀, a₁, a₂, _, _, _, hG⟩ := hprof T dvec hTd (le_refl T)
  have hmeas : AEStronglyMeasurable
      (ds4Profile (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))) (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioo (0 : ℝ) q₀)) :=
    aestronglyMeasurable_ds4Profile (isOpen_openInterval _ _).measurableSet measurable_const q₀
  have hnear_lim := asymptotic_q_tendsto_of_bound hq₀ hq₀1 hCE hmeas hG
  have htail_lim := ds4_tail_integral_tendsto_zero (φ := fun _ => (1 : ℝ)) hnorm_lt hq₀ hq₀1
    zero_le_one (fun _ _ => by norm_num)
  have hunit_lim : Tendsto (ds4ScaledBdOp 1 ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))
      (fun _ => (1 : ℝ))) atTop (𝓝 (2 * ((-4 : ℝ) - (-1)) + 0)) := by
    refine (hnear_lim.add htail_lim).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ₁ hρ₁
    exact (deSitter4_bd_unit_split (φ := fun _ => (1 : ℝ)) hq₀ hq₀1
      measurable_const zero_le_one (fun _ _ => by norm_num) hρ₁).symm
  have hρ_top : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) / H ^ 4) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B =>
      ⟨⟨max B 0 * H ^ 4, by positivity⟩, fun ρ hρ => ?_⟩
    have h1 : max B 0 * H ^ 4 ≤ (ρ : ℝ) := hρ
    exact (le_max_left B 0).trans ((le_div_iff₀ (pow_pos hH 4)).mpr h1)
  have hfull := (hunit_lim.comp hρ_top).const_mul (H ^ 2)
  refine hfull.congr fun ρ => ?_
  dsimp only [Function.comp_apply]
  rw [expected_sprinkledOperator_deSitter4_eq_integral hH hx hpx measurable_const
    (fun _ _ => by norm_num : ∀ y ∈ openInterval p x, |(1 : ℝ)| ≤ 1) ρ,
    deSitter4_bd_integral_rescale hH hx (fun _ => (1 : ℝ)) (NNReal.coe_nonneg ρ)]
  rfl

theorem expected_sprinkledOperator_deSitter4_const_one_tendsto_neg_six_mul_sq
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 => ∫ s,
        sprinkledOperator (ρ : ℝ) (fun _ => (1 : ℝ)) x s
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop
      (𝓝 (-(6 * H ^ 2))) := by
  have h := expected_sprinkledOperator_deSitter4_const_one_tendsto hH hx hpx
  have hR : PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
      (event4ToCoordinates x) = 12 * H ^ 2 :=
    scalarCurvature_deSitter4Metric hH (by rwa [event4ToCoordinates_zero])
  rw [hR, show -(12 * H ^ 2 / 2) = -(6 * H ^ 2) by ring] at h
  exact h

private theorem taylor3_bound_of_hasDerivAt {f f1 f2 f3 : ℝ → ℝ} {q M : ℝ}
    (hq : 0 ≤ q)
    (hf1 : ∀ x ∈ Set.Icc 0 q, HasDerivAt f (f1 x) x)
    (hf2 : ∀ x ∈ Set.Icc 0 q, HasDerivAt f1 (f2 x) x)
    (hf3 : ∀ x ∈ Set.Icc 0 q, HasDerivAt f2 (f3 x) x)
    (hc1 : ContinuousOn f1 (Set.Icc 0 q))
    (hc2 : ContinuousOn f2 (Set.Icc 0 q))
    (hc3 : ContinuousOn f3 (Set.Icc 0 q))
    (hM : ∀ x ∈ Set.Icc 0 q, |f3 x| ≤ M) :
    |f q - (f 0 + f1 0 * q + f2 0 / 2 * q ^ 2)| ≤ M * q ^ 3 / 6 := by
  have hstep1 : ∀ x ∈ Set.Icc 0 q, |f2 x - f2 0| ≤ M * x := by
    intro x hx
    have hsub : Set.Icc 0 x ⊆ Set.Icc 0 q := Set.Icc_subset_Icc_right hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hf3 t (hsub (by rwa [Set.uIcc_of_le hx.1] at ht)))
      ((hc3.mono hsub).intervalIntegrable_of_Icc hx.1)
    rw [← hftc, ← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f3) hx.1
    have h2 : ∫ t in (0 : ℝ)..x, ‖f3 t‖ ≤ ∫ _ in (0 : ℝ)..x, M := by
      refine intervalIntegral.integral_mono_on hx.1
        ((hc3.mono hsub).norm.intervalIntegrable_of_Icc hx.1)
        intervalIntegrable_const fun t ht => ?_
      rw [Real.norm_eq_abs]
      exact hM t (hsub ht)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    linarith [h1.trans h2]
  have hstep2 : ∀ x ∈ Set.Icc 0 q, |f1 x - f1 0 - f2 0 * x| ≤ M * x ^ 2 / 2 := by
    intro x hx
    have hsub : Set.Icc 0 x ⊆ Set.Icc 0 q := Set.Icc_subset_Icc_right hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := x) (f := fun t => f1 t - f2 0 * t) (f' := fun t => f2 t - f2 0)
      (fun t ht => by
        have ht' : t ∈ Set.Icc 0 q := hsub (by rwa [Set.uIcc_of_le hx.1] at ht)
        exact ((hf2 t ht').sub ((hasDerivAt_id t).const_mul (f2 0))).congr_deriv (by ring))
      (((hc2.mono hsub).sub continuousOn_const).intervalIntegrable_of_Icc hx.1)
    have hrew : f1 x - f1 0 - f2 0 * x = (f1 x - f2 0 * x) - (f1 0 - f2 0 * 0) := by ring
    rw [hrew, ← hftc, ← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t => f2 t - f2 0) hx.1
    have h2 : ∫ t in (0 : ℝ)..x, ‖f2 t - f2 0‖ ≤ ∫ t in (0 : ℝ)..x, M * t := by
      refine intervalIntegral.integral_mono_on hx.1
        (((hc2.mono hsub).sub continuousOn_const).norm.intervalIntegrable_of_Icc hx.1)
        ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable_of_Icc hx.1)
        fun t ht => ?_
      rw [Real.norm_eq_abs]
      exact hstep1 t (hsub ht)
    have hval : ∫ t in (0 : ℝ)..x, M * t = M * x ^ 2 / 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun u : ℝ => M * u ^ 2 / 2) (M * t) t := fun t _ =>
        (((hasDerivAt_pow 2 t).const_mul M).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable_of_Icc hx.1)]
      ring
    linarith [h1.trans h2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := q)
    (f := fun t => f t - f1 0 * t - f2 0 / 2 * t ^ 2)
    (f' := fun t => f1 t - f1 0 - f2 0 * t)
    (fun t ht => by
      have ht' : t ∈ Set.Icc 0 q := by rwa [Set.uIcc_of_le hq] at ht
      have hd := ((hf1 t ht').sub ((hasDerivAt_id t).const_mul (f1 0))).sub
        ((hasDerivAt_pow 2 t).const_mul (f2 0 / 2))
      exact hd.congr_deriv (by ring))
    (((hc1.sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)).intervalIntegrable_of_Icc hq)
  have hrew : f q - (f 0 + f1 0 * q + f2 0 / 2 * q ^ 2) =
      (f q - f1 0 * q - f2 0 / 2 * q ^ 2) - (f 0 - f1 0 * 0 - f2 0 / 2 * 0 ^ 2) := by ring
  rw [hrew, ← hftc, ← Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t => f1 t - f1 0 - f2 0 * t) hq
  have h2 : ∫ t in (0 : ℝ)..q, ‖f1 t - f1 0 - f2 0 * t‖ ≤
      ∫ t in (0 : ℝ)..q, M * t ^ 2 / 2 := by
    refine intervalIntegral.integral_mono_on hq
      (((hc1.sub continuousOn_const).sub
        (continuousOn_const.mul continuousOn_id)).norm.intervalIntegrable_of_Icc hq)
      (((continuous_const.mul (continuous_id.pow 2)).div_const
        2).continuousOn.intervalIntegrable_of_Icc hq)
      fun t ht => ?_
    rw [Real.norm_eq_abs]
    exact hstep2 t ht
  have hval : ∫ t in (0 : ℝ)..q, M * t ^ 2 / 2 = M * q ^ 3 / 6 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) q,
        HasDerivAt (fun u : ℝ => M * u ^ 3 / 6) (M * t ^ 2 / 2) t := fun t _ =>
      (((hasDerivAt_pow 3 t).const_mul M).div_const 6).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul (continuous_id.pow 2)).div_const
        2).continuousOn.intervalIntegrable_of_Icc hq)]
    ring
  linarith [h1.trans h2]

private theorem integral_Ioo_affine_unit {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ∫ t in Set.Ioo a b, g t = (b - a) * ∫ u in Set.Ioo (0 : ℝ) 1, g (a + u * (b - a)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h1 := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (c := b - a)
    (f := fun y => g (a + y))
  simp only [zero_mul, one_mul] at h1
  rw [h1, intervalIntegral.integral_comp_add_left (f := g) a, add_zero, add_sub_cancel]

private theorem ds4Wing_smooth_approx {T δ : ℝ} {dvec : Space3}
    (hδ : 0 < δ) (hTd : δ ≤ T - ‖dvec‖) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let S₀ := ds4SquareCutoff δ
    ∃ q_w W₀ W₁ W₂ C_W : ℝ, 0 < q_w ∧ q_w ≤ 1 / 2 ∧ 0 ≤ C_W ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) q_w,
        |(4 * Real.pi)⁻¹ * ds4InvOneSubPow4 q *
          (∫ dir : Sphere2,
            (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q),
              φ (ds4PointQT (dir : Space3) q t) * ds4RadialKernel q t)
            ∂sphereMeasure) -
          (W₀ + W₁ * q + W₂ * q ^ 2)| ≤ C_W * q ^ 3 := by
  intro S₀
  unfold ds4InvOneSubPow4 ds4PointQT ds4RadialKernel
  have hS := ds4SquareCutoff_mem_Ioo hδ
  have hS0 : 0 < S₀ := hS.1
  have hS1 : S₀ < 1 := hS.2
  have hb0_pos : 0 < T ^ 2 - ‖dvec‖ ^ 2 := by
    have hd_nn : 0 ≤ ‖dvec‖ := norm_nonneg dvec
    nlinarith
  let b0 : ℝ := T ^ 2 - ‖dvec‖ ^ 2
  let Afn : Space3 → ℝ := fun v => b0 + 2 * (T - inner ℝ v dvec)
  let Bfn : ℝ → ℝ := fun q => b0 + q * (b0 + 4 * T + 4)
  let Cfn : Space3 → ℝ → ℝ := fun v q => q * (b0 + 2 * (T + inner ℝ v dvec))
  let discFn : Space3 → ℝ → ℝ := fun v q => Bfn q ^ 2 - 4 * Afn v * Cfn v q
  let tpFn : Space3 → ℝ → ℝ := fun v q => (Bfn q + Real.sqrt (discFn v q)) / (2 * Afn v)
  let tVal : (Space3 × ℝ) → ℝ → ℝ := fun p q => S₀ + p.2 * (tpFn p.1 q - S₀)
  let F : (Space3 × ℝ) × ℝ → ℝ := fun x =>
    (tpFn x.1.1 x.2 - S₀) *
      φ (ds4PointST x.1.1 (x.2 / tVal x.1 x.2) (tVal x.1 x.2)) *
      ((tVal x.1 x.2 - x.2 / tVal x.1 x.2) ^ 2 / tVal x.1 x.2)
  have hA_cont : Continuous (fun x : (Space3 × ℝ) × ℝ => Afn x.1.1) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub
      ((continuous_fst.comp continuous_fst).inner continuous_const)))
  have hB_cont : Continuous (fun x : (Space3 × ℝ) × ℝ => Bfn x.2) :=
    continuous_const.add (continuous_snd.mul continuous_const)
  have hC_cont : Continuous (fun x : (Space3 × ℝ) × ℝ => Cfn x.1.1 x.2) :=
    continuous_snd.mul (continuous_const.add (continuous_const.mul (continuous_const.add
      ((continuous_fst.comp continuous_fst).inner continuous_const))))
  have hdisc_cont : Continuous (fun x : (Space3 × ℝ) × ℝ => discFn x.1.1 x.2) :=
    (hB_cont.pow 2).sub ((continuous_const.mul hA_cont).mul hC_cont)
  let U1 : Set ((Space3 × ℝ) × ℝ) := {x | 0 < Afn x.1.1 ∧ 0 < discFn x.1.1 x.2}
  have hU1_open : IsOpen U1 :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hA_cont).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hdisc_cont)
  have htp_cont : ContinuousOn (fun x : (Space3 × ℝ) × ℝ => tpFn x.1.1 x.2) U1 :=
    (hB_cont.continuousOn.add (Real.continuous_sqrt.comp hdisc_cont).continuousOn).div
      (continuousOn_const.mul hA_cont.continuousOn) fun x hx =>
        mul_ne_zero two_ne_zero hx.1.ne'
  have htVal_cont : ContinuousOn (fun x : (Space3 × ℝ) × ℝ => tVal x.1 x.2) U1 :=
    continuousOn_const.add
      ((continuous_snd.comp continuous_fst).continuousOn.mul (htp_cont.sub continuousOn_const))
  let U2 : Set ((Space3 × ℝ) × ℝ) := U1 ∩ (fun x => tVal x.1 x.2) ⁻¹' Set.Ioo (0 : ℝ) 1
  have hU2_open : IsOpen U2 := htVal_cont.isOpen_inter_preimage hU1_open isOpen_Ioo
  have hsVal_cont : ContinuousOn (fun x : (Space3 × ℝ) × ℝ => x.2 / tVal x.1 x.2) U2 :=
    continuous_snd.continuousOn.div (htVal_cont.mono Set.inter_subset_left) fun x hx =>
      hx.2.1.ne'
  let U : Set ((Space3 × ℝ) × ℝ) := U2 ∩ (fun x => x.2 / tVal x.1 x.2) ⁻¹' Set.Iio (1 : ℝ)
  have hU_open : IsOpen U := hsVal_cont.isOpen_inter_preimage hU2_open isOpen_Iio
  have hF_smooth : ContDiffOn ℝ ∞ F U := by
    have hv_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => x.1.1) U :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    have hu_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => x.1.2) U :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    have hq_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => x.2) U :=
      contDiff_snd.contDiffOn
    have hinner_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => inner ℝ x.1.1 dvec) U :=
      hv_sm.inner ℝ contDiffOn_const
    have hA_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => Afn x.1.1) U :=
      contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.sub hinner_sm))
    have hB_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => Bfn x.2) U :=
      contDiffOn_const.add (hq_sm.mul contDiffOn_const)
    have hC_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => Cfn x.1.1 x.2) U :=
      hq_sm.mul (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.add hinner_sm)))
    have hdisc_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => discFn x.1.1 x.2) U :=
      (hB_sm.pow 2).sub ((contDiffOn_const.mul hA_sm).mul hC_sm)
    have htp_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => tpFn x.1.1 x.2) U :=
      (hB_sm.add (hdisc_sm.sqrt fun x hx => hx.1.1.2.ne')).div
        (contDiffOn_const.mul hA_sm) fun x hx => mul_ne_zero two_ne_zero hx.1.1.1.ne'
    have htVal_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => tVal x.1 x.2) U :=
      contDiffOn_const.add (hu_sm.mul (htp_sm.sub contDiffOn_const))
    have hsVal_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ => x.2 / tVal x.1 x.2) U :=
      hq_sm.div htVal_sm fun x hx => hx.1.2.1.ne'
    have h1ms : ∀ x ∈ U, 1 - x.2 / tVal x.1 x.2 ≠ 0 := fun x hx =>
      (sub_pos.mpr hx.2).ne'
    have h1mt : ∀ x ∈ U, 1 - tVal x.1 x.2 ≠ 0 := fun x hx =>
      (sub_pos.mpr hx.1.2.2).ne'
    have hsfrac_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ =>
        (x.2 / tVal x.1 x.2) / (1 - x.2 / tVal x.1 x.2)) U :=
      hsVal_sm.div (contDiffOn_const.sub hsVal_sm) h1ms
    have htfrac_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ =>
        tVal x.1 x.2 / (1 - tVal x.1 x.2)) U :=
      htVal_sm.div (contDiffOn_const.sub htVal_sm) h1mt
    have hpt_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ =>
        ds4PointST x.1.1 (x.2 / tVal x.1 x.2) (tVal x.1 x.2)) U :=
      (((contDiffOn_const.add hsfrac_sm).add htfrac_sm).neg).prodMk
        ((htfrac_sm.sub hsfrac_sm).smul hv_sm)
    have hφ_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ =>
        φ (ds4PointST x.1.1 (x.2 / tVal x.1 x.2) (tVal x.1 x.2))) U :=
      hφ.comp_contDiffOn hpt_sm
    have hwt_sm : ContDiffOn ℝ ∞ (fun x : (Space3 × ℝ) × ℝ =>
        (tVal x.1 x.2 - x.2 / tVal x.1 x.2) ^ 2 / tVal x.1 x.2) U :=
      ((htVal_sm.sub hsVal_sm).pow 2).div htVal_sm fun x hx => hx.1.2.1.ne'
    exact ((htp_sm.sub contDiffOn_const).mul hφ_sm).mul hwt_sm
  let e_q : (Space3 × ℝ) × ℝ := ((0, 0), 1)
  let d1F : (Space3 × ℝ) × ℝ → ℝ := fun x => fderiv ℝ F x e_q
  let d2F : (Space3 × ℝ) × ℝ → ℝ := fun x => fderiv ℝ d1F x e_q
  let d3F : (Space3 × ℝ) × ℝ → ℝ := fun x => fderiv ℝ d2F x e_q
  have hd1_sm : ContDiffOn ℝ ∞ d1F U :=
    (hF_smooth.fderiv_of_isOpen hU_open (by simp)).clm_apply contDiffOn_const
  have hd2_sm : ContDiffOn ℝ ∞ d2F U :=
    (hd1_sm.fderiv_of_isOpen hU_open (by simp)).clm_apply contDiffOn_const
  have hd3_sm : ContDiffOn ℝ ∞ d3F U :=
    (hd2_sm.fderiv_of_isOpen hU_open (by simp)).clm_apply contDiffOn_const
  have hhasDeriv : ∀ {G : (Space3 × ℝ) × ℝ → ℝ}, ContDiffOn ℝ ∞ G U →
      ∀ {p : Space3 × ℝ} {r : ℝ}, (p, r) ∈ U →
        HasDerivAt (fun t => G (p, t)) (fderiv ℝ G (p, r) e_q) r := by
    intro G hG p r hpr
    have hdiff : DifferentiableAt ℝ G (p, r) :=
      (hG.differentiableOn (by simp) (p, r) hpr).differentiableAt (hU_open.mem_nhds hpr)
    have hline : HasDerivAt (fun t : ℝ => (p, t)) e_q r :=
      (hasDerivAt_const r p).prodMk (hasDerivAt_id r)
    exact hdiff.hasFDerivAt.comp_hasDerivAt r hline
  let K_E : Set (Space3 × ℝ) := Metric.sphere (0 : Space3) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hKE_comp : IsCompact K_E := (isCompact_sphere (0 : Space3) 1).prod isCompact_Icc
  have hKE_ne : K_E.Nonempty :=
    ⟨(EuclideanSpace.single 0 (1 : ℝ), 0), by
      refine ⟨?_, by norm_num⟩
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
      have h0 : 0 ≤ ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ := norm_nonneg _
      nlinarith⟩
  have hKE_zero : ∀ p ∈ K_E, (p, (0 : ℝ)) ∈ U := by
    intro p hp
    have hv_norm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
    have hcs := abs_real_inner_le_norm p.1 dvec
    rw [hv_norm, one_mul] at hcs
    have hcs_b := abs_le.mp hcs
    have hA_pos : 0 < Afn p.1 := by dsimp only [Afn, b0]; linarith
    have hdisc_eq : discFn p.1 0 = b0 ^ 2 := by dsimp only [discFn, Bfn, Cfn]; ring
    have hdisc_pos : 0 < discFn p.1 0 := by rw [hdisc_eq]; positivity
    have htp0 : tpFn p.1 0 = b0 / Afn p.1 := by
      dsimp only [tpFn]
      rw [hdisc_eq, Real.sqrt_sq hb0_pos.le]
      dsimp only [Bfn]
      field_simp [hA_pos.ne']
      ring
    have htp_gt_S₀ : S₀ < tpFn p.1 0 := by
      rw [htp0, lt_div_iff₀ hA_pos]
      have hS_eq : S₀ = δ / (δ + 4) := by
        dsimp only [S₀, ds4SquareCutoff]; field_simp [(by linarith : δ + 4 ≠ 0)]; ring
      rw [hS_eq, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < δ + 4)]
      have hTd1 : δ * (T + ‖dvec‖) ≤ b0 := by
        dsimp only [b0]; nlinarith [norm_nonneg dvec]
      dsimp only [Afn]
      nlinarith [norm_nonneg dvec]
    have htp_lt_one : tpFn p.1 0 < 1 := by
      rw [htp0, div_lt_one hA_pos]
      dsimp only [Afn]
      linarith
    have ht_lo : S₀ ≤ tVal p 0 := by
      dsimp only [tVal]
      have : 0 ≤ p.2 * (tpFn p.1 0 - S₀) := mul_nonneg hp.2.1 (sub_pos.mpr htp_gt_S₀).le
      linarith
    have ht_hi : tVal p 0 ≤ tpFn p.1 0 := by
      dsimp only [tVal]
      have : p.2 * (tpFn p.1 0 - S₀) ≤ 1 * (tpFn p.1 0 - S₀) :=
        mul_le_mul_of_nonneg_right hp.2.2 (sub_pos.mpr htp_gt_S₀).le
      linarith
    refine ⟨⟨⟨hA_pos, hdisc_pos⟩, hS0.trans_le ht_lo, ht_hi.trans_lt htp_lt_one⟩, ?_⟩
    simp only [Set.mem_preimage, Set.mem_Iio, zero_div]
    norm_num
  have htube : ∃ q_sm : ℝ, 0 < q_sm ∧ q_sm ≤ 1 / 2 ∧ K_E ×ˢ Set.Icc (0 : ℝ) q_sm ⊆ U := by
    have hrad : ∀ p : K_E, ∃ r : ℝ, 0 < r ∧
        Metric.ball p.1 r ×ˢ Metric.ball (0 : ℝ) r ⊆ U := fun p => by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (p.1, (0 : ℝ)) (hKE_zero p.1 p.2)
      refine ⟨r, hr, fun x hx => hball ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hx.1, Metric.mem_ball.mp hx.2⟩
    choose rad hrad_pos hrad_sub using hrad
    have hcov : K_E ⊆ ⋃ p : K_E, Metric.ball p.1 (rad p) := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrad_pos ⟨p, hp⟩)⟩
    obtain ⟨t, ht⟩ := hKE_comp.elim_finite_subcover (fun p : K_E => Metric.ball p.1 (rad p))
      (fun _ => Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨p0, hp0⟩ := hKE_ne
      obtain ⟨p, hp_mem, _⟩ := Set.mem_iUnion₂.mp (ht hp0)
      exact ⟨p, hp_mem⟩
    let r_min : ℝ := t.inf' ht_ne rad
    have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff ht_ne).mpr fun p _ => hrad_pos p
    refine ⟨min (r_min / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
      fun x hx => ?_⟩
    obtain ⟨p, hp_mem, hxp⟩ := Set.mem_iUnion₂.mp (ht hx.1)
    refine hrad_sub p ⟨hxp, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.2.1]
    have hle : r_min ≤ rad p := Finset.inf'_le rad hp_mem
    have hxle : x.2 ≤ r_min / 2 := hx.2.2.trans (min_le_left _ _)
    linarith
  obtain ⟨q_sm, hq_sm_pos, hq_sm_half, hK_sub_U⟩ := htube
  let q_w : ℝ := min q_sm (min (S₀ ^ 2) (δ / (δ + 2)))
  have hqw_pos : 0 < q_w := lt_min hq_sm_pos (lt_min (sq_pos_of_pos hS0) (by positivity))
  have hqw_half : q_w ≤ 1 / 2 := (min_le_left _ _).trans hq_sm_half
  have hK_prod_comp : IsCompact (K_E ×ˢ Set.Icc (0 : ℝ) q_sm) := hKE_comp.prod isCompact_Icc
  obtain ⟨M₃_raw, hM₃_raw⟩ := hK_prod_comp.exists_bound_of_continuousOn
    (hd3_sm.continuousOn.mono hK_sub_U)
  let M₃ : ℝ := max M₃_raw 0
  have hM₃_nn : 0 ≤ M₃ := le_max_right _ _
  have hM₃_bd : ∀ x ∈ K_E ×ˢ Set.Icc (0 : ℝ) q_sm, |d3F x| ≤ M₃ := fun x hx => by
    have := hM₃_raw x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μP : Measure (Sphere2 × ℝ) := sphereMeasure.prod μI
  have hμI_univ : μI.real Set.univ = 1 := by
    simp only [μI, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  have hμP_univ : μP.real Set.univ = 4 * Real.pi := by
    dsimp only [μP]
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    change sphereMeasure.real Set.univ * μI.real Set.univ = 4 * Real.pi
    rw [sphereMeasure_real_univ, hμI_univ, mul_one]
  have hInt_of_cont : ∀ {G : (Space3 × ℝ) × ℝ → ℝ}, ContinuousOn G U →
      ∀ {q : ℝ}, q ∈ Set.Icc (0 : ℝ) q_sm →
        Integrable (fun p : Sphere2 × ℝ => G ((p.1.1, p.2), q)) μP := by
    intro G hG q hq
    have hmap_cont : Continuous (fun p : Sphere2 × ℝ => ((p.1.1, p.2), q)) :=
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).prodMk continuous_const
    have hmap_sub : Set.MapsTo (fun p : Sphere2 × ℝ => ((p.1.1, p.2), q))
        ((Set.univ : Set Sphere2) ×ˢ Set.Icc (0 : ℝ) 1) (K_E ×ˢ Set.Icc (0 : ℝ) q_sm) := by
      intro p hp
      exact ⟨⟨p.1.property, hp.2⟩, hq⟩
    obtain ⟨B, hB⟩ := ((isCompact_univ : IsCompact (Set.univ : Set Sphere2)).prod
      isCompact_Icc).exists_bound_of_continuousOn
      ((hG.mono hK_sub_U).comp hmap_cont.continuousOn hmap_sub)
    have hset_m : MeasurableSet ((Set.univ : Set Sphere2) ×ˢ Set.Icc (0 : ℝ) 1) :=
      MeasurableSet.univ.prod measurableSet_Icc
    have hae_set : ∀ᵐ p : Sphere2 × ℝ ∂μP,
        p ∈ (Set.univ : Set Sphere2) ×ˢ Set.Icc (0 : ℝ) 1 := by
      have h1 : ∀ᵐ u : ℝ ∂μI, u ∈ Set.Icc (0 : ℝ) 1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact Set.Ioo_subset_Icc_self hu
      have h2 : μP (((Set.univ : Set Sphere2) ×ˢ Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
        have hcomp : ((Set.univ : Set Sphere2) ×ˢ Set.Icc (0 : ℝ) 1)ᶜ =
            (Set.univ : Set Sphere2) ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ := by
          ext ⟨dir, u⟩; simp
        rw [hcomp, Measure.prod_prod]
        have hμI0 : μI (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
          rw [ae_iff] at h1; exact h1
        rw [hμI0, mul_zero]
      exact ae_iff.mpr h2
    have hmeas : AEStronglyMeasurable (fun p : Sphere2 × ℝ => G ((p.1.1, p.2), q)) μP := by
      have hcont_on : ContinuousOn (fun p : Sphere2 × ℝ => G ((p.1.1, p.2), q))
          ((Set.univ : Set Sphere2) ×ˢ Set.Icc (0 : ℝ) 1) :=
        (hG.mono hK_sub_U).comp hmap_cont.continuousOn hmap_sub
      have hsm := hcont_on.aestronglyMeasurable hset_m (μ := μP)
      have hrest : μP.restrict ((Set.univ : Set Sphere2) ×ˢ Set.Icc (0 : ℝ) 1) = μP :=
        Measure.restrict_eq_self_of_ae_mem hae_set
      rwa [hrest] at hsm
    refine Integrable.mono' (integrable_const (max B 0)) hmeas ?_
    filter_upwards [hae_set] with p hp
    exact (hB p hp).trans (le_max_left _ _)
  let c0 : ℝ := (4 * Real.pi)⁻¹ * ∫ p : Sphere2 × ℝ, F ((p.1.1, p.2), 0) ∂μP
  let c1 : ℝ := (4 * Real.pi)⁻¹ * ∫ p : Sphere2 × ℝ, d1F ((p.1.1, p.2), 0) ∂μP
  let c2 : ℝ := (4 * Real.pi)⁻¹ * ∫ p : Sphere2 × ℝ, d2F ((p.1.1, p.2), 0) / 2 ∂μP
  let W₀ : ℝ := c0
  let W₁ : ℝ := 4 * c0 + c1
  let W₂ : ℝ := 10 * c0 + 4 * c1 + c2
  let M_c : ℝ := max (max |c0| (max |c1| |c2|)) 10
  have hMc : 10 ≤ M_c := le_max_right _ _
  let C_raw : ℝ := M₃ / 6
  have hCraw : 0 ≤ C_raw := by positivity
  let C_W : ℝ := C_raw * (3 * M_c + 2000) + 3 * M_c * 2000 + 3 * M_c ^ 2
  refine ⟨q_w, W₀, W₁, W₂, C_W, hqw_pos, hqw_half, by positivity, fun q hq => ?_⟩
  have hq0 : 0 < q := hq.1
  have hq_sm_le : q ≤ q_sm := hq.2.le.trans (min_le_left _ _)
  have hqS : q < S₀ ^ 2 := hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hqd : q < δ / (δ + 2) := hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq_half : q ≤ 1 / 2 := hq.2.le.trans hqw_half
  have hq_lt1 : q < 1 := hq_half.trans_lt (by norm_num)
  have hI_eq : ∫ dir : Sphere2,
      (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q),
        φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t)) ∂sphereMeasure =
      ∫ p : Sphere2 × ℝ, F ((p.1.1, p.2), q) ∂μP := by
    have hF_int := hInt_of_cont hF_smooth.continuousOn ⟨hq0.le, hq_sm_le⟩
    rw [integral_prod _ hF_int]
    refine integral_congr_ae (Eventually.of_forall fun dir => ?_)
    dsimp only
    obtain ⟨hStp, _, _⟩ := ds4PointST_mem_openInterval_wing_iff hδ hTd dir hq0 hqS hqd
    have htp_eq : ds4CollarRadius T dvec dir q = tpFn dir.1 q := rfl
    rw [htp_eq] at hStp ⊢
    rw [integral_Ioo_affine_unit hStp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    dsimp only [F, tVal]
    ring
  have hraw_err : |(4 * Real.pi)⁻¹ * (∫ p : Sphere2 × ℝ, F ((p.1.1, p.2), q) ∂μP) -
      (c0 + c1 * q + c2 * q ^ 2)| ≤ C_raw * q ^ 3 := by
    have hpi : 0 < 4 * Real.pi := by positivity
    have hIntF := hInt_of_cont hF_smooth.continuousOn ⟨hq0.le, hq_sm_le⟩
    have hInt0 := hInt_of_cont hF_smooth.continuousOn ⟨le_refl 0, hq_sm_pos.le⟩
    have hInt1 := (hInt_of_cont hd1_sm.continuousOn ⟨le_refl 0, hq_sm_pos.le⟩).mul_const q
    have hInt2 : Integrable (fun p : Sphere2 × ℝ => d2F ((p.1.1, p.2), 0) / 2 * q ^ 2) μP :=
      ((hInt_of_cont hd2_sm.continuousOn ⟨le_refl 0, hq_sm_pos.le⟩).div_const 2).mul_const (q ^ 2)
    have hInt01 : Integrable (fun p : Sphere2 × ℝ =>
        F ((p.1.1, p.2), 0) + d1F ((p.1.1, p.2), 0) * q) μP := hInt0.add hInt1
    have hInt012 : Integrable (fun p : Sphere2 × ℝ =>
        F ((p.1.1, p.2), 0) + d1F ((p.1.1, p.2), 0) * q + d2F ((p.1.1, p.2), 0) / 2 * q ^ 2) μP :=
      hInt01.add hInt2
    have hsub_eq : (4 * Real.pi)⁻¹ * (∫ p : Sphere2 × ℝ, F ((p.1.1, p.2), q) ∂μP) -
        (c0 + c1 * q + c2 * q ^ 2) =
        (4 * Real.pi)⁻¹ * ∫ p : Sphere2 × ℝ,
          (F ((p.1.1, p.2), q) - (F ((p.1.1, p.2), 0) + d1F ((p.1.1, p.2), 0) * q +
            d2F ((p.1.1, p.2), 0) / 2 * q ^ 2)) ∂μP := by
      rw [integral_sub hIntF hInt012, integral_add hInt01 hInt2, integral_add hInt0 hInt1,
        integral_mul_const, integral_mul_const]
      dsimp only [c0, c1, c2]
      ring
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hpi)]
    have hpt_bd : ∀ᵐ p : Sphere2 × ℝ ∂μP,
        |F ((p.1.1, p.2), q) - (F ((p.1.1, p.2), 0) + d1F ((p.1.1, p.2), 0) * q +
          d2F ((p.1.1, p.2), 0) / 2 * q ^ 2)| ≤ C_raw * q ^ 3 := by
      have hae_u : ∀ᵐ p : Sphere2 × ℝ ∂μP, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 : ∀ᵐ u : ℝ ∂μI, u ∈ Set.Icc (0 : ℝ) 1 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact Set.Ioo_subset_Icc_self hu
        have hμI0 : μI (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by rw [ae_iff] at h1; exact h1
        have h2 : μP ((Set.univ : Set Sphere2) ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
          rw [Measure.prod_prod, hμI0, mul_zero]
        refine ae_iff.mpr ?_
        have hsub : {p : Sphere2 × ℝ | ¬ p.2 ∈ Set.Icc (0 : ℝ) 1} =
            (Set.univ : Set Sphere2) ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ := by ext ⟨_, _⟩; simp
        rwa [hsub]
      filter_upwards [hae_u] with p hp
      have hpK : (p.1.1, p.2) ∈ K_E := ⟨p.1.property, hp⟩
      have hseg : ∀ r ∈ Set.Icc (0 : ℝ) q, ((p.1.1, p.2), r) ∈ U := fun r hr =>
        hK_sub_U ⟨hpK, ⟨hr.1, hr.2.trans hq_sm_le⟩⟩
      have hcont_seg : ∀ {G : (Space3 × ℝ) × ℝ → ℝ}, ContinuousOn G U →
          ContinuousOn (fun r => G ((p.1.1, p.2), r)) (Set.Icc (0 : ℝ) q) := fun hG =>
        hG.comp (continuous_const.prodMk continuous_id).continuousOn hseg
      have ht := taylor3_bound_of_hasDerivAt hq0.le
        (fun r hr => hhasDeriv hF_smooth (hseg r hr))
        (fun r hr => hhasDeriv hd1_sm (hseg r hr))
        (fun r hr => hhasDeriv hd2_sm (hseg r hr))
        (hcont_seg hd1_sm.continuousOn) (hcont_seg hd2_sm.continuousOn)
        (hcont_seg hd3_sm.continuousOn)
        (fun r hr => hM₃_bd _ ⟨hpK, ⟨hr.1, hr.2.trans hq_sm_le⟩⟩)
      dsimp only [C_raw]
      linarith
    have h1 := abs_integral_le_integral_abs (f := fun p : Sphere2 × ℝ =>
      F ((p.1.1, p.2), q) - (F ((p.1.1, p.2), 0) + d1F ((p.1.1, p.2), 0) * q +
        d2F ((p.1.1, p.2), 0) / 2 * q ^ 2)) (μ := μP)
    have h2 : ∫ p : Sphere2 × ℝ,
        |F ((p.1.1, p.2), q) - (F ((p.1.1, p.2), 0) + d1F ((p.1.1, p.2), 0) * q +
          d2F ((p.1.1, p.2), 0) / 2 * q ^ 2)| ∂μP ≤
        ∫ _ : Sphere2 × ℝ, (C_raw * q ^ 3) ∂μP :=
      integral_mono_ae (hIntF.sub hInt012).abs
        (integrable_const _) hpt_bd
    rw [integral_const, hμP_univ, smul_eq_mul] at h2
    calc (4 * Real.pi)⁻¹ * _ ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi * (C_raw * q ^ 3)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_pos.mpr hpi).le
      _ = C_raw * q ^ 3 := by field_simp [hpi.ne']
  have hprod := poly2_mul_approx hq0.le hq_lt1.le (by linarith : 0 ≤ M_c) hCraw
    (by norm_num : (0 : ℝ) ≤ 2000)
    ((le_max_left _ _).trans (le_max_left _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    (by rw [abs_of_pos one_pos]; linarith)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 10)]; linarith)
    hraw_err (by simpa only [ds4InvOneSubPow4] using inv_one_sub_pow4_approx hq0.le hq_half)
  rw [hI_eq]
  have heq : (4 * Real.pi)⁻¹ * ((1 - q) ^ 4)⁻¹ * ∫ p : Sphere2 × ℝ, F ((p.1.1, p.2), q) ∂μP -
      (W₀ + W₁ * q + W₂ * q ^ 2) =
      ((4 * Real.pi)⁻¹ * ∫ p : Sphere2 × ℝ, F ((p.1.1, p.2), q) ∂μP) * ((1 - q) ^ 4)⁻¹ -
        (c0 * 1 + (c0 * 4 + c1 * 1) * q + (c0 * 10 + c1 * 4 + c2 * 1) * q ^ 2) := by
    dsimp only [W₀, W₁, W₂]; ring
  rw [heq]
  exact hprod

private theorem exists_bound_on_openInterval {p x : Event4} {φ : Event4 → ℝ}
    (hφ : Continuous φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ openInterval p x, |φ y| ≤ C := by
  let R : ℝ := |x.1 - p.1| + ‖p.2‖ + 1
  let B : Set Event4 := Set.Icc p.1 x.1 ×ˢ Metric.closedBall (0 : Space3) R
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_closedBall (0 : Space3) R)
  obtain ⟨C0, hC0⟩ := hB.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C0 0, le_max_right _ _, fun y hy => ?_⟩
  have hy1 : y.1 ∈ Set.Icc p.1 x.1 := by
    have h1 : ‖y.2 - p.2‖ < y.1 - p.1 := hy.1
    have h2 : ‖x.2 - y.2‖ < x.1 - y.1 := hy.2
    exact ⟨by linarith [norm_nonneg (y.2 - p.2)], by linarith [norm_nonneg (x.2 - y.2)]⟩
  have hy2 : y.2 ∈ Metric.closedBall (0 : Space3) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y.2‖ ≤ ‖y.2 - p.2‖ + ‖p.2‖ := by
      have hsub : y.2 = (y.2 - p.2) + p.2 := by abel
      calc ‖y.2‖ = ‖(y.2 - p.2) + p.2‖ := congrArg norm hsub
        _ ≤ ‖y.2 - p.2‖ + ‖p.2‖ := norm_add_le (y.2 - p.2) p.2
    have h1 : ‖y.2 - p.2‖ < y.1 - p.1 := hy.1
    have hab : x.1 - p.1 ≤ |x.1 - p.1| := le_abs_self _
    dsimp only [R]
    linarith [hy1.2]
  have hbd := hC0 y ⟨hy1, hy2⟩
  rw [Real.norm_eq_abs] at hbd
  exact hbd.trans (le_max_left _ _)

private theorem covariantDalembertian_deSitter4Metric_one_eq_waveOperator
    {ψ : Event4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric 1)
        (fun q => ψ (event4ToCoordinates.symm q)) (event4ToCoordinates ((-1 : ℝ), (0 : Space3))) =
      waveOperator ψ (-1, 0) - 2 * fderiv ℝ ψ (-1, 0) (1, 0) := by
  let x1 : Event4 := (-1, 0)
  let x1c : PhysProof.EinsteinFromClausius.Coordinates := event4ToCoordinates x1
  let Ψ : PhysProof.EinsteinFromClausius.Coordinates → ℝ :=
    fun q => ψ (event4ToCoordinates.symm q)
  let E_eq := event4ToCoordinates.symm
  have hEx1 : E_eq x1c = x1 := event4ToCoordinates.symm_apply_apply x1
  have he0 : E_eq (Pi.single (0 : Fin 4) (1 : ℝ)) = ((1 : ℝ), (0 : Space3)) := by
    apply event4ToCoordinates.injective
    rw [event4ToCoordinates.apply_symm_apply]
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [event4ToCoordinates_zero]
    · simp [event4ToCoordinates_succ, Fin.succ_ne_zero i]
  have hes : ∀ i : Fin 3,
      E_eq (Pi.single i.succ (1 : ℝ)) = ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    apply event4ToCoordinates.injective
    rw [event4ToCoordinates.apply_symm_apply]
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [event4ToCoordinates_zero, (Fin.succ_ne_zero i).symm]
    · rw [event4ToCoordinates_succ]
      by_cases hki : k = i
      · subst hki; simp
      · have hne : k.succ ≠ i.succ := fun h => hki (Fin.succ_injective _ h)
        simp [hne, hki]
  have hpd1 : ∀ (c : Fin 4) (q : PhysProof.EinsteinFromClausius.Coordinates),
      PhysProof.CoordinateCurvature.pd c Ψ q = fderiv ℝ ψ (E_eq q) (E_eq (Pi.single c 1)) := by
    intro c q
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ (E_eq q)) (E_eq q) :=
      ((contDiff_infty_iff_fderiv.mp hψ).1 (E_eq q)).hasFDerivAt
    have hcomp : HasFDerivAt Ψ ((fderiv ℝ ψ (E_eq q)).comp E_eq.toContinuousLinearMap) q :=
      hψd.comp q E_eq.hasFDerivAt
    rw [PhysProof.CoordinateCurvature.pd, hcomp.fderiv]
    rfl
  have hpd2 : ∀ c : Fin 4,
      PhysProof.CoordinateCurvature.pd c (PhysProof.CoordinateCurvature.pd c Ψ) x1c =
        secondDerivative ψ x1 (E_eq (Pi.single c 1)) (E_eq (Pi.single c 1)) := by
    intro c
    let v : Event4 := E_eq (Pi.single c 1)
    have hfun : PhysProof.CoordinateCurvature.pd c Ψ =
        fun q => (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ ψ (E_eq q)) :=
      funext fun q => hpd1 c q
    rw [PhysProof.CoordinateCurvature.pd, hfun]
    have hψ1 : ContDiff ℝ ∞ (fderiv ℝ ψ) := (contDiff_infty_iff_fderiv.mp hψ).2
    have hfd1 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x1) x1 :=
      ((contDiff_infty_iff_fderiv.mp hψ1).1 x1).hasFDerivAt
    have hcomp1 : HasFDerivAt (fun q => fderiv ℝ ψ (E_eq q))
        ((fderiv ℝ (fderiv ℝ ψ) x1).comp E_eq.toContinuousLinearMap) x1c :=
      (hEx1 ▸ hfd1).comp x1c E_eq.hasFDerivAt
    have hcomp2 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x1c hcomp1
    change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ v) ∘ fun q => fderiv ℝ ψ (E_eq q)) x1c
      (Pi.single c 1) = _
    rw [hcomp2.fderiv]
    rfl
  have hx1_0 : x1c 0 = -1 := event4ToCoordinates_zero x1
  change PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric 1) Ψ x1c = _
  rw [covariantDalembertian_deSitter4Metric one_pos Ψ (by rw [hx1_0]; norm_num), hx1_0,
    hpd1 0 x1c, hEx1, he0, hpd2 0, he0]
  simp_rw [hpd2, hes]
  unfold waveOperator
  ring

private theorem ds4Profile_smooth_approx {T δ : ℝ} {dvec : Space3}
    (hδ : 0 < δ) (hTd : δ ≤ T - ‖dvec‖) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let D : Set Event4 := openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))
    let box_val : ℝ := waveOperator φ (-1, 0) - 2 * fderiv ℝ φ (-1, 0) (1, 0)
    ∃ q₀ a₀ a₁ a₂ C_E : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ 0 ≤ C_E ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) q₀,
        |ds4Profile D φ q -
          (a₀ + a₁ * q + a₂ * q ^ 2 +
            ((-φ (-1, 0)) * q + (-4 * φ (-1, 0) + box_val / 2) * q ^ 2) *
              Real.log (1 / q))| ≤ C_E * (q ^ 2 * Real.sqrt q) := by
  intro D box_val
  let S₀ : ℝ := ds4SquareCutoff δ
  have hS := ds4SquareCutoff_mem_Ioo hδ
  have hS0 : 0 < S₀ := hS.1
  have hS1 : S₀ < 1 := hS.2
  obtain ⟨A₀, A₁, A₂, C_sq, hCsq, hsq⟩ := ds4SquareProfile_smooth_approx hS0 hS1 hφ
  obtain ⟨q_w, W₀, W₁, W₂, C_W, hqw_pos, hqw_half, hCW, hwing⟩ := ds4Wing_smooth_approx hδ hTd hφ
  obtain ⟨M_φ, hMφ0, hMφ⟩ := exists_bound_on_openInterval (p := (-1 - T, dvec)) (x := (-1, 0))
    hφ.continuous
  let q₀ : ℝ := min q_w (min (S₀ ^ 2 / 2) (δ / (δ + 2)))
  have hq₀_pos : 0 < q₀ := lt_min hqw_pos (lt_min (by positivity) (by positivity))
  have hq₀_half : q₀ ≤ 1 / 2 := (min_le_left _ _).trans hqw_half
  have hq₀_lt1 : q₀ < 1 := hq₀_half.trans_lt (by norm_num)
  let a₀ : ℝ := (8 * Real.pi)⁻¹ * A₀ + W₀
  let a₁ : ℝ := (8 * Real.pi)⁻¹ * A₁ + W₁
  let a₂ : ℝ := (8 * Real.pi)⁻¹ * A₂ + W₂
  let C_E : ℝ := (8 * Real.pi)⁻¹ * C_sq + C_W
  refine ⟨q₀, a₀, a₁, a₂, C_E, hq₀_pos, hq₀_lt1, by positivity, fun q hq => ?_⟩
  have hq0 : 0 < q := hq.1
  have hq_w : q < q_w := hq.2.trans_le (min_le_left _ _)
  have hqS2 : q < S₀ ^ 2 / 2 := hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hqS : q < S₀ ^ 2 := by nlinarith [sq_pos_of_pos hS0]
  have hqd : q < δ / (δ + 2) := hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq_lt1 : q < 1 := hq.2.trans hq₀_lt1
  have hsplit := ds4Profile_split hδ hTd hφ.continuous.measurable hMφ0 hMφ hq0 hqS hqd
  dsimp only [ds4SquareLow, ds4InvOneSubPow4, ds4PointQT, ds4RadialKernel] at hsplit
  have hsq_eq : (8 * Real.pi)⁻¹ * ds4SquareProfile S₀ φ q =
      (8 * Real.pi)⁻¹ * ((1 - q) ^ 4)⁻¹ *
        ∫ dir : Sphere2, (∫ t in Set.Ioo (q / S₀) S₀,
          φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t)) ∂sphereMeasure := by
    unfold ds4SquareProfile ds4RadialKernel
    rw [inv_pow, mul_assoc]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun dir => ?_)
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    ring
  have hprof_eq : ds4Profile D φ q =
      (8 * Real.pi)⁻¹ * ds4SquareProfile S₀ φ q +
        (4 * Real.pi)⁻¹ * ((1 - q) ^ 4)⁻¹ *
          (∫ dir : Sphere2,
            (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q),
              φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t))
            ∂sphereMeasure) := by
    rw [hsplit, mul_add, ← hsq_eq]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hlog_eq : ((-φ (-1, 0)) * q + (-4 * φ (-1, 0) + box_val / 2) * q ^ 2) * Real.log (1 / q) =
      (8 * Real.pi)⁻¹ *
        ((8 * Real.pi * φ (-1, 0) * q +
          (32 * Real.pi * φ (-1, 0) - 4 * Real.pi * box_val) * q ^ 2) * Real.log q) := by
    rw [one_div, Real.log_inv]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have h1 := hsq q ⟨hq0, hqS2⟩
  have h2 := hwing q ⟨hq0, hq_w⟩
  dsimp only [ds4InvOneSubPow4, ds4PointQT, ds4RadialKernel] at h2
  have hq3_le : q ^ 3 ≤ q ^ 2 * Real.sqrt q := by
    have hq2_le : q ^ 2 ≤ q := by rw [sq]; exact mul_le_of_le_one_right hq0.le hq_lt1.le
    have hs : q ≤ Real.sqrt q := by
      have := Real.sqrt_le_sqrt hq2_le
      rwa [Real.sqrt_sq hq0.le] at this
    calc q ^ 3 = q ^ 2 * q := by ring
      _ ≤ q ^ 2 * Real.sqrt q := mul_le_mul_of_nonneg_left hs (sq_nonneg q)
  have hpi_pos : 0 < 8 * Real.pi := by positivity
  have hdiff_eq : ds4Profile D φ q -
      (a₀ + a₁ * q + a₂ * q ^ 2 +
        ((-φ (-1, 0)) * q + (-4 * φ (-1, 0) + box_val / 2) * q ^ 2) * Real.log (1 / q)) =
      (8 * Real.pi)⁻¹ * (ds4SquareProfile S₀ φ q -
        (A₀ + A₁ * q + A₂ * q ^ 2 +
          (8 * Real.pi * φ (-1, 0) * q +
            (32 * Real.pi * φ (-1, 0) - 4 * Real.pi * box_val) * q ^ 2) * Real.log q)) +
      ((4 * Real.pi)⁻¹ * ((1 - q) ^ 4)⁻¹ *
        (∫ dir : Sphere2,
          (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q),
            φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t))
          ∂sphereMeasure) - (W₀ + W₁ * q + W₂ * q ^ 2)) := by
    rw [hprof_eq, hlog_eq]
    dsimp only [a₀, a₁, a₂]
    ring
  rw [hdiff_eq]
  have htri := abs_add_le
    ((8 * Real.pi)⁻¹ * (ds4SquareProfile S₀ φ q -
      (A₀ + A₁ * q + A₂ * q ^ 2 +
        (8 * Real.pi * φ (-1, 0) * q +
          (32 * Real.pi * φ (-1, 0) - 4 * Real.pi * box_val) * q ^ 2) * Real.log q)))
    ((4 * Real.pi)⁻¹ * ((1 - q) ^ 4)⁻¹ *
      (∫ dir : Sphere2,
        (∫ t in Set.Ioo S₀ (ds4CollarRadius T dvec dir q),
          φ (ds4PointST (dir : Space3) (q / t) t) * ((t - q / t) ^ 2 / t))
        ∂sphereMeasure) - (W₀ + W₁ * q + W₂ * q ^ 2))
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpi_pos)] at htri
  have hb1 : (8 * Real.pi)⁻¹ * |ds4SquareProfile S₀ φ q -
      (A₀ + A₁ * q + A₂ * q ^ 2 +
        (8 * Real.pi * φ (-1, 0) * q +
          (32 * Real.pi * φ (-1, 0) - 4 * Real.pi * box_val) * q ^ 2) * Real.log q)| ≤
      (8 * Real.pi)⁻¹ * C_sq * (q ^ 2 * Real.sqrt q) := by
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hpi_pos).le
    linarith
  have hb2 : C_W * q ^ 3 ≤ C_W * (q ^ 2 * Real.sqrt q) := mul_le_mul_of_nonneg_left hq3_le hCW
  dsimp only [C_E]
  linarith

private theorem expected_sprinkledOperator_deSitter4_unit_tendsto
    {T : ℝ} {dvec : Space3} (hnorm_lt : ‖dvec‖ < T)
    {ψ : Event4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Tendsto (ds4ScaledBdOp 1 ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)) ψ)
      atTop (𝓝 (waveOperator ψ (-1, 0) - 2 * fderiv ℝ ψ (-1, 0) (1, 0) - 6 * ψ (-1, 0))) := by
  let δ : ℝ := T - ‖dvec‖
  have hδ : 0 < δ := sub_pos.mpr hnorm_lt
  have hTd : δ ≤ T - ‖dvec‖ := le_refl _
  obtain ⟨C_ψ, hCψ0, hCψ⟩ :=
    exists_bound_on_openInterval (p := (-1 - T, dvec)) (x := (-1, 0)) hψ.continuous
  obtain ⟨q₀, a₀, a₁, a₂, C_E, hq₀, hq₀1, hCE, hG⟩ := ds4Profile_smooth_approx hδ hTd hψ
  let box_val : ℝ := waveOperator ψ (-1, 0) - 2 * fderiv ℝ ψ (-1, 0) (1, 0)
  have hmeas : AEStronglyMeasurable
      (ds4Profile (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))) ψ)
      (volume.restrict (Set.Ioo (0 : ℝ) q₀)) :=
    aestronglyMeasurable_ds4Profile (isOpen_openInterval _ _).measurableSet
      hψ.continuous.measurable q₀
  have hnear_lim := asymptotic_q_tendsto_of_bound hq₀ hq₀1 hCE hmeas hG
  have htail_lim := ds4_tail_integral_tendsto_zero (φ := ψ) hnorm_lt hq₀ hq₀1 hCψ0 hCψ
  have hsum := hnear_lim.add htail_lim
  have hval : 2 * ((-4 * ψ (-1, 0) + box_val / 2) - (-ψ (-1, 0))) + 0 =
      waveOperator ψ (-1, 0) - 2 * fderiv ℝ ψ (-1, 0) (1, 0) - 6 * ψ (-1, 0) := by
    dsimp only [box_val]
    ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ₁ hρ₁
  exact (deSitter4_bd_unit_split (φ := ψ) hq₀ hq₀1
    hψ.continuous.measurable hCψ0 hCψ hρ₁).symm

theorem expected_sprinkledOperator_deSitter4_tendsto
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x)
    {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 => ∫ s,
        sprinkledOperator (ρ : ℝ) φ x s
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop
      (𝓝 (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
            (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
          PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2 * φ x)) := by
  let lam : ℝ := -x.1
  have hlam : 0 < lam := neg_pos.mpr hx
  let T : ℝ := (x.1 - p.1) / lam
  let dvec : Space3 := lam⁻¹ • (p.2 - x.2)
  let ψ : Event4 → ℝ := fun z => φ (ds4ScaleTranslate lam x.2 z)
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    have hmap : ContDiff ℝ ∞ (ds4ScaleTranslate lam x.2) :=
      (contDiff_const.mul contDiff_fst).prodMk
        (contDiff_const.add (contDiff_snd.const_smul lam))
    exact hφ.comp hmap
  have hnorm_lt : ‖dvec‖ < T := by
    have hp : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    dsimp only [dvec, T]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), norm_sub_rev,
      inv_mul_eq_div]
    exact div_lt_div_of_pos_right hp hlam
  obtain ⟨C_φ, _, hCφ⟩ := exists_bound_on_openInterval (p := p) (x := x) hφ.continuous
  have hunit_lim := expected_sprinkledOperator_deSitter4_unit_tendsto hnorm_lt hψ_smooth
  have hρ_top : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) / H ^ 4) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B =>
      ⟨⟨max B 0 * H ^ 4, by positivity⟩, fun ρ hρ => ?_⟩
    have h1 : max B 0 * H ^ 4 ≤ (ρ : ℝ) := hρ
    exact (le_max_left B 0).trans ((le_div_iff₀ (pow_pos hH 4)).mpr h1)
  have htarget : H ^ 2 *
      (waveOperator ψ (-1, 0) - 2 * fderiv ℝ ψ (-1, 0) (1, 0) - 6 * ψ (-1, 0)) =
      PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
          (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
        PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
          (event4ToCoordinates x) / 2 * φ x := by
    rw [← covariantDalembertian_rescale hH hx hφ,
      covariantDalembertian_deSitter4Metric_one_eq_waveOperator hψ_smooth]
  have hfull := (hunit_lim.comp hρ_top).const_mul (H ^ 2)
  rw [htarget] at hfull
  refine hfull.congr fun ρ => ?_
  dsimp only [Function.comp_apply]
  rw [expected_sprinkledOperator_deSitter4_eq_integral hH hx hpx hφ.continuous.measurable hCφ ρ,
    deSitter4_bd_integral_rescale hH hx φ (NNReal.coe_nonneg ρ)]
  rfl

private theorem deSitter4_const_one_uniform_bound {δ Tmax Vmax : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ Tmax) (hVmax : 0 ≤ Vmax) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : ℝ) (dvec : Space3), δ ≤ T - ‖dvec‖ → T ≤ Tmax →
        deSitter4DiamondVolume 1 (-1 - T, dvec) (-1, 0) ≤ Vmax →
        ∀ {ρ₁ : ℝ}, 3 / (2 * Real.pi) ≤ ρ₁ →
          |ds4ScaledBdOp 1 ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))
            (fun _ => (1 : ℝ)) ρ₁| ≤ K := by
  obtain ⟨q₀, M_coeff, C_E, hq₀, hq₀1, hMc, hCE, hprof⟩ := ds4Profile_const_one_approx hδ hδT
  let w₀ := deSitterVolScale q₀
  have hw₀ : 0 < w₀ := deSitterVolScale_pos hq₀ hq₀1
  have h1q₀ : 0 < 1 - q₀ := by linarith
  have hV₀ : 0 < ds4VolP q₀ := ds4VolP_pos hq₀ hq₀1
  let M_AB_max : ℝ := 6 * M_coeff + 14
  let C_pull_max : ℝ := (C_E + 60 * M_AB_max / (1 - q₀) ^ 3) / (1 - q₀)
  let K_asymp : ℝ := (2 / Real.sqrt Real.pi) *
    (48000 * M_AB_max * (8 / w₀ ^ 4) + 3072 * C_pull_max)
  let K_tail : ℝ := 4 / Real.sqrt 6 * (150 * 1 * Vmax) * (1 + 8 / ds4VolP q₀ ^ 2)
  refine ⟨6 + K_asymp + K_tail, by positivity, fun T dvec hTd hTmax_le hVle ρ₁ hρ₁ => ?_⟩
  have hnorm_lt : ‖dvec‖ < T := by linarith
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (by positivity) hρ₁
  have hβ1 : 1 ≤ ρ₁ * (2 * Real.pi / 3) := by
    have hpi : 0 < 2 * Real.pi / 3 := by positivity
    have := mul_le_mul_of_nonneg_right hρ₁ hpi.le
    linarith [show 3 / (2 * Real.pi) * (2 * Real.pi / 3) = 1 by field_simp [Real.pi_ne_zero]]
  obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hG⟩ := hprof T dvec hTd hTmax_le
  have hmeas : AEStronglyMeasurable
      (ds4Profile (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))) (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioo (0 : ℝ) q₀)) :=
    aestronglyMeasurable_ds4Profile (isOpen_openInterval _ _).measurableSet measurable_const q₀
  have hsplit := deSitter4_bd_unit_split (T := T) (dvec := dvec) (φ := fun _ => (1 : ℝ)) hq₀ hq₀1
    measurable_const zero_le_one (fun _ _ => by norm_num) hρ₁_pos.le
  dsimp only at hsplit
  have hnear_bd := asymptotic_q_bound hq₀ hq₀1 hCE hρ₁_pos hmeas hG
  dsimp only at hnear_bd
  rw [Real.sqrt_div hρ₁_pos.le 6, ← mul_div_assoc, Real.sqrt_inv, ← div_eq_mul_inv,
    ← Real.log_sqrt (by positivity : 0 ≤ ρ₁ * (2 * Real.pi / 3)),
    Real.sqrt_inv, Real.sqrt_inv, ← div_eq_mul_inv] at hnear_bd
  let A₀ := a₀
  let A₁ := a₁ - 2 / 3 * a₀
  let B₁ : ℝ := -1
  let B₂ : ℝ := -4 - (-1)
  let A₂ := a₂ - a₁ + 1 / 12 * a₀ + 1 / 3 * (-1)
  have hA₀ : |A₀| ≤ M_coeff := ha₀
  have hA₁ : |A₁| ≤ 2 * M_coeff := by
    dsimp only [A₁]
    have h1 := abs_sub a₁ (2 / 3 * a₀)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h1
    linarith
  have hA₂ : |A₂| ≤ 2 * M_coeff + 1 / 12 * M_coeff + 1 / 3 := by
    dsimp only [A₂]
    have h1 := abs_add_le (a₂ - a₁ + 1 / 12 * a₀) (1 / 3 * (-1))
    have h2 := abs_add_le (a₂ - a₁) (1 / 12 * a₀)
    have h3 := abs_sub a₂ a₁
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] at h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_neg, abs_one, mul_one] at h1
    linarith
  have hB₁ : |B₁| = 1 := by norm_num [B₁]
  have hB₂ : |B₂| = 3 := by norm_num [B₂]
  have hAB_le : |A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂| ≤ M_AB_max := by
    dsimp only [M_AB_max]; linarith
  have hAB_sum_le : |A₀| + |A₁| + |A₂| + |B₁| + |B₂| ≤ M_AB_max := by
    dsimp only [M_AB_max]; linarith
  let C_pull := (C_E + 60 * (|A₀| + |A₁| + |A₂| + |B₁| + |B₂|) / (1 - q₀) ^ 3) / (1 - q₀)
  have hC_pull_le : C_pull ≤ C_pull_max := by
    dsimp only [C_pull, C_pull_max]
    refine div_le_div_of_nonneg_right (add_le_add (le_refl C_E) ?_) h1q₀.le
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hrhs1 := asymptotic_q_rhs_le_const (A₀ := A₀) (A₁ := A₁) (A₂ := A₂)
    (B₁ := B₁) (B₂ := B₂) (C_pull := C_pull) hw₀ (by positivity) hβ1
  unfold ds4AsympRhs ds4AsympRhsConst ds4AsympPoly at hrhs1
  have hrhs2 : (2 / Real.sqrt Real.pi) *
      (48000 * (|A₀| + |A₁| + |A₂| + 2 * |B₁| + 3 * |B₂|) * (8 / w₀ ^ 4) + 3072 * C_pull) ≤
      K_asymp := by
    dsimp only [K_asymp]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by linarith)) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hAB_le (by norm_num)) (by positivity)
  have hnear_abs : |4 * Real.sqrt ρ₁ / Real.sqrt 6 *
      (ρ₁ * (8 * Real.pi * ∫ q in Set.Ioo (0 : ℝ) q₀,
        ds4Profile (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)))
          (fun _ => (1 : ℝ)) q * layerKernel (ρ₁ * ds4VolP q)) + (-1))| ≤ 6 + K_asymp := by
    have htri := abs_add_le
      (4 * Real.sqrt ρ₁ / Real.sqrt 6 *
        (ρ₁ * (8 * Real.pi * ∫ q in Set.Ioo (0 : ℝ) q₀,
          ds4Profile (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)))
            (fun _ => (1 : ℝ)) q * layerKernel (ρ₁ * ds4VolP q)) + (-1)) -
        2 * ((-4 : ℝ) - (-1))) (2 * ((-4 : ℝ) - (-1)))
    rw [sub_add_cancel] at htri
    have h6 : |2 * ((-4 : ℝ) - (-1))| = 6 := by norm_num
    have hnb : _ ≤ K_asymp := (hnear_bd.trans hrhs1).trans hrhs2
    linarith
  have htail_bd := ds4_tail_integral_bound (φ := fun _ => (1 : ℝ)) hnorm_lt hq₀ hq₀1
    zero_le_one (fun _ _ => by norm_num) hρ₁_pos.le
  dsimp only [ds4TailTerm, ds4KernelFactor, ds4SqrtExpDecay] at htail_bd
  have hexp_tail := sqrt_mul_exp_neg_le hρ₁_pos.le hV₀
  have htail_abs : |ds4TailTerm T dvec q₀ (fun _ => (1 : ℝ)) ρ₁| ≤ K_tail := by
    unfold ds4TailTerm ds4KernelFactor
    dsimp only [K_tail]
    have hV_nn : 0 ≤ deSitter4DiamondVolume 1 (-1 - T, dvec) (-1, 0) := by
      have hx1 : ((-1 : ℝ), (0 : Space3)).1 < 0 := by norm_num
      have hpx1 : ((-1 - T : ℝ), dvec) ∈ chronologicalPast ((-1 : ℝ), (0 : Space3)) := by
        change ‖(0 : Space3) - dvec‖ < (-1 : ℝ) - (-1 - T)
        rw [zero_sub, norm_neg]; linarith
      rw [← deSitter4Measure_openInterval_eq one_pos hx1 hpx1]
      exact ENNReal.toReal_nonneg
    have h1 : 4 / Real.sqrt 6 * (150 * 1 * deSitter4DiamondVolume 1 (-1 - T, dvec) (-1, 0)) *
        (Real.sqrt ρ₁ * ρ₁ * Real.exp (-(ρ₁ * ds4VolP q₀ / 2))) ≤
        4 / Real.sqrt 6 * (150 * 1 * Vmax) * (1 + 8 / ds4VolP q₀ ^ 2) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVle (by norm_num)) (by positivity))
        hexp_tail (by positivity) (by positivity)
    exact htail_bd.trans h1
  rw [hsplit]
  exact (abs_add_le _ _).trans (by
    change |ds4NearTerm (ds4Profile (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)))
      (fun _ => (1 : ℝ))) q₀ (-1) ρ₁| + |ds4TailTerm T dvec q₀ (fun _ => (1 : ℝ)) ρ₁| ≤ _
    unfold ds4NearTerm
    linarith)

theorem integral_expected_tipCurvature_deSitter4_tendsto_ehActionOn
    {H : ℝ} (hH : 0 < H) {p x₀ : Event4} (hx₀ : x₀.1 < 0) (hpx₀ : p ∈ chronologicalPast x₀)
    {K : Set PhysProof.EinsteinFromClausius.Coordinates} (hK : IsCompact K)
    (hKsub : K ⊆ event4ToCoordinates '' openInterval p x₀) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x₀)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx₀
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x₀)) :=
      neZero_deSitter4Measure_openInterval hH hx₀ hpx₀
    Tendsto
      (fun ρ : ℝ≥0 => ∫ q in K,
        (-2 : ℝ) * (∫ s,
          sprinkledOperator (ρ : ℝ)
            ((openInterval p x₀).indicator (fun _ => (1 : ℝ)))
            (event4ToCoordinates.symm q) s
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x₀))) *
        PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity (deSitter4Metric H) q)
      atTop
      (𝓝 (PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn K (deSitter4Metric H))) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x₀)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx₀
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x₀)) :=
    neZero_deSitter4Measure_openInterval hH hx₀ hpx₀
  by_cases hKne : K.Nonempty
  · have hmem_open : ∀ q ∈ K, event4ToCoordinates.symm q ∈ openInterval p x₀ := by
      intro q hq
      obtain ⟨y, hy, rfl⟩ := hKsub hq
      simpa using hy
    let yOf : PhysProof.EinsteinFromClausius.Coordinates → Event4 := event4ToCoordinates.symm
    have hyOf_fst : ∀ q, (yOf q).1 = q 0 := fun q => by
      dsimp only [yOf]
      rw [← event4ToCoordinates_zero, event4ToCoordinates.apply_symm_apply]
    have hq0_neg : ∀ q ∈ K, q 0 < 0 := by
      intro q hq
      have hy := hmem_open q hq
      have h0 : (yOf q).1 = q 0 := hyOf_fst q
      have hn : 0 ≤ ‖x₀.2 - (yOf q).2‖ := norm_nonneg _
      linarith [hy.2, hx₀]
    have hyOf_cont : Continuous yOf := event4ToCoordinates.toHomeomorph.symm.continuous
    let TOf : PhysProof.EinsteinFromClausius.Coordinates → ℝ :=
      fun q => (q 0 - p.1) / (-q 0)
    let dvecOf : PhysProof.EinsteinFromClausius.Coordinates → Space3 :=
      fun q => (-q 0)⁻¹ • (p.2 - (yOf q).2)
    let gapOf : PhysProof.EinsteinFromClausius.Coordinates → ℝ :=
      fun q => TOf q - ‖dvecOf q‖
    let vol1Of : PhysProof.EinsteinFromClausius.Coordinates → ℝ :=
      fun q => deSitter4DiamondVolume 1 (-1 - TOf q, dvecOf q) (-1, 0)
    let densOf : PhysProof.EinsteinFromClausius.Coordinates → ℝ :=
      fun q => PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity (deSitter4Metric H) q
    have hneg0_ne : ∀ q ∈ K, -q 0 ≠ 0 := fun q hq => (neg_pos.mpr (hq0_neg q hq)).ne'
    have hq0_cont : Continuous (fun q : PhysProof.EinsteinFromClausius.Coordinates => q 0) :=
      continuous_apply 0
    have hTOf_cont : ContinuousOn TOf K :=
      (hq0_cont.sub continuous_const).continuousOn.div hq0_cont.neg.continuousOn hneg0_ne
    have hdvecOf_cont : ContinuousOn dvecOf K :=
      (hq0_cont.neg.continuousOn.inv₀ hneg0_ne).smul
        (continuous_const.sub (continuous_snd.comp hyOf_cont)).continuousOn
    have hgapOf_cont : ContinuousOn gapOf K := hTOf_cont.sub hdvecOf_cont.norm
    have hgap_pos : ∀ q ∈ K, 0 < gapOf q := by
      intro q hq
      have hy := hmem_open q hq
      have hlam : 0 < -q 0 := neg_pos.mpr (hq0_neg q hq)
      have hp : ‖(yOf q).2 - p.2‖ < q 0 - p.1 := by
        have h1 : ‖(yOf q).2 - p.2‖ < (yOf q).1 - p.1 := hy.1
        rwa [hyOf_fst q] at h1
      dsimp only [gapOf, TOf, dvecOf]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), norm_sub_rev,
        inv_mul_eq_div]
      exact sub_pos.mpr (div_lt_div_of_pos_right hp hlam)
    have hvol1Of_cont : ContinuousOn vol1Of K := by
      unfold vol1Of deSitter4DiamondVolume
      refine continuousOn_const.mul ?_
      have hnum : ContinuousOn (fun q =>
          ((-1 : ℝ) - (-1 - TOf q)) ^ 2 - ‖(0 : Space3) - dvecOf q‖ ^ 2) K :=
        ((continuousOn_const.sub (continuousOn_const.sub hTOf_cont)).pow 2).sub
          ((continuousOn_const.sub hdvecOf_cont).norm.pow 2)
      have hden : ContinuousOn (fun q => 4 * (-1 - TOf q) * (-1 : ℝ)) K :=
        (continuousOn_const.mul (continuousOn_const.sub hTOf_cont)).mul continuousOn_const
      have hden_ne : ∀ q ∈ K, 4 * (-1 - TOf q) * (-1 : ℝ) ≠ 0 := fun q hq => by
        have hT0 : 0 < TOf q := by linarith [hgap_pos q hq, norm_nonneg (dvecOf q)]
        linarith
      have hsig_cont : ContinuousOn (fun q =>
          (((-1 : ℝ) - (-1 - TOf q)) ^ 2 - ‖(0 : Space3) - dvecOf q‖ ^ 2) /
            (4 * (-1 - TOf q) * (-1 : ℝ))) K := hnum.div hden hden_ne
      have h1sig_pos : ∀ q ∈ K,
          0 < 1 + (((-1 : ℝ) - (-1 - TOf q)) ^ 2 - ‖(0 : Space3) - dvecOf q‖ ^ 2) /
            (4 * (-1 - TOf q) * (-1 : ℝ)) := fun q hq => by
        have hg := hgap_pos q hq
        have hT0 : 0 < TOf q := by linarith [norm_nonneg (dvecOf q)]
        have hnum_p : 0 < ((-1 : ℝ) - (-1 - TOf q)) ^ 2 - ‖(0 : Space3) - dvecOf q‖ ^ 2 := by
          rw [zero_sub, norm_neg]
          have : (-1 : ℝ) - (-1 - TOf q) = TOf q := by ring
          rw [this]
          nlinarith [norm_nonneg (dvecOf q)]
        have hden_p : 0 < 4 * (-1 - TOf q) * (-1 : ℝ) := by linarith
        linarith [div_pos hnum_p hden_p]
      exact ((continuousOn_const.add hsig_cont).log fun q hq => (h1sig_pos q hq).ne').sub
        (hsig_cont.div (continuousOn_const.add hsig_cont) fun q hq => (h1sig_pos q hq).ne')
    have hdensOf_cont : ContinuousOn densOf K := by
      have heq : densOf = fun q => ((H * q 0) ^ 4)⁻¹ := funext fun q =>
        volDensity_deSitter4Metric H q
      rw [heq]
      exact ((continuousOn_const.mul hq0_cont.continuousOn).pow 4).inv₀ fun q hq =>
        pow_ne_zero 4 (mul_ne_zero hH.ne' (hq0_neg q hq).ne)
    obtain ⟨q_gap, hq_gap_mem, hq_gap_min⟩ := hK.exists_isMinOn hKne hgapOf_cont
    obtain ⟨q_T, hq_T_mem, hq_T_max⟩ := hK.exists_isMaxOn hKne hTOf_cont
    obtain ⟨q_V, hq_V_mem, hq_V_max⟩ := hK.exists_isMaxOn hKne hvol1Of_cont
    obtain ⟨q_D, hq_D_mem, hq_D_max⟩ := hK.exists_isMaxOn hKne hdensOf_cont
    let δ : ℝ := gapOf q_gap
    let Tmax : ℝ := TOf q_T
    let Vmax : ℝ := max (vol1Of q_V) 0
    let Dmax : ℝ := max (densOf q_D) 0
    have hδ : 0 < δ := hgap_pos q_gap hq_gap_mem
    have hδT : δ ≤ Tmax := by
      have h1 : gapOf q_gap ≤ TOf q_gap := by
        dsimp only [gapOf]; linarith [norm_nonneg (dvecOf q_gap)]
      exact h1.trans (hq_T_max hq_gap_mem)
    obtain ⟨K_unif, hK_unif_nn, hK_unif⟩ :=
      deSitter4_const_one_uniform_bound hδ hδT (le_max_right _ _ : 0 ≤ Vmax)
    let M_dom : ℝ := 2 * H ^ 2 * K_unif * Dmax
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    have hK_lt_top : volume K < ⊤ := hK.measure_lt_top
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_lt_top⟩
    unfold PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M_dom) ?_ ?_
      (integrable_const M_dom) ?_
    · refine Eventually.of_forall fun ρ => ?_
      let pairSet : Set (PhysProof.EinsteinFromClausius.Coordinates × Event4) :=
        {u | u.2 ∈ openInterval p (yOf u.1)}
      have hpairSet_open : IsOpen pairSet := by
        have h1 : IsOpen {u : PhysProof.EinsteinFromClausius.Coordinates × Event4 |
            ‖u.2.2 - p.2‖ < u.2.1 - p.1} := isOpen_lt (by fun_prop) (by fun_prop)
        have h2 : IsOpen {u : PhysProof.EinsteinFromClausius.Coordinates × Event4 |
            ‖(yOf u.1).2 - u.2.2‖ < (yOf u.1).1 - u.2.1} :=
          isOpen_lt ((continuous_snd.comp (hyOf_cont.comp continuous_fst)).sub
            (continuous_snd.comp continuous_snd)).norm
            ((continuous_fst.comp (hyOf_cont.comp continuous_fst)).sub
              (continuous_fst.comp continuous_snd))
        exact h1.inter h2
      have hV_pair : Measurable (fun u : PhysProof.EinsteinFromClausius.Coordinates × Event4 =>
          deSitter4DiamondVolume H u.2 (yOf u.1)) := by
        unfold deSitter4DiamondVolume
        have hy_m : Measurable (fun u : PhysProof.EinsteinFromClausius.Coordinates × Event4 =>
            yOf u.1) := hyOf_cont.measurable.comp measurable_fst
        have hz_m : Measurable (fun u : PhysProof.EinsteinFromClausius.Coordinates × Event4 =>
            u.2) := measurable_snd
        have hsig_m : Measurable (fun u : PhysProof.EinsteinFromClausius.Coordinates × Event4 =>
            (((yOf u.1).1 - u.2.1) ^ 2 - ‖(yOf u.1).2 - u.2.2‖ ^ 2) /
              (4 * u.2.1 * (yOf u.1).1)) :=
          ((((measurable_fst.comp hy_m).sub (measurable_fst.comp hz_m)).pow_const 2).sub
            (((measurable_snd.comp hy_m).sub (measurable_snd.comp hz_m)).norm.pow_const 2)).div
            ((measurable_const.mul (measurable_fst.comp hz_m)).mul (measurable_fst.comp hy_m))
        exact measurable_const.mul
          ((Real.measurable_log.comp (measurable_const.add hsig_m)).sub
            (hsig_m.div (measurable_const.add hsig_m)))
      let G_pair : PhysProof.EinsteinFromClausius.Coordinates × Event4 → ℝ :=
        pairSet.indicator fun u =>
          layerKernel ((ρ : ℝ) * deSitter4DiamondVolume H u.2 (yOf u.1))
      have hG_sm : StronglyMeasurable G_pair :=
        ((continuous_cubicKernel.measurable.comp (measurable_const.mul hV_pair)).indicator
          hpairSet_open.measurableSet).stronglyMeasurable
      have hG_unc : StronglyMeasurable (Function.uncurry fun q z => G_pair (q, z)) := by
        convert hG_sm using 1
        ext ⟨q, z⟩
        rfl
      have hint_sm : StronglyMeasurable (fun q =>
          ∫ z, G_pair (q, z) ∂((deSitter4Measure H).restrict (openInterval p x₀))) :=
        hG_unc.integral_prod_right
      have hdens_m : Measurable densOf := by
        have heq : densOf = fun q => ((H * q 0) ^ 4)⁻¹ := funext fun q =>
          volDensity_deSitter4Metric H q
        rw [heq]; fun_prop
      have h_rhs_sm : StronglyMeasurable (fun q =>
          (-2 : ℝ) * (4 / Real.sqrt 6 * Real.sqrt (ρ : ℝ) *
            ((ρ : ℝ) * (∫ z, G_pair (q, z)
              ∂((deSitter4Measure H).restrict (openInterval p x₀))) - 1)) * densOf q) :=
        (((stronglyMeasurable_const.mul
          ((stronglyMeasurable_const.mul hint_sm).sub stronglyMeasurable_const)).const_mul _).mul
          hdens_m.stronglyMeasurable)
      refine h_rhs_sm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem hK_meas] with q hq
      have hy := hmem_open q hq
      rw [expected_sprinkledOperator_deSitter4_interior_eq_integral hH hx₀ hpx₀ hy ρ]
      unfold ds4ScaledBdOp ds4KernelFactor
      simp only [mul_one]
      congr 3
      have hsub : openInterval p (yOf q) ⊆ openInterval p x₀ := fun z hz => by
        refine ⟨hz.1, ?_⟩
        have htri : ‖x₀.2 - z.2‖ ≤ ‖x₀.2 - (yOf q).2‖ + ‖(yOf q).2 - z.2‖ := by
          rw [show x₀.2 - z.2 = (x₀.2 - (yOf q).2) + ((yOf q).2 - z.2) by abel]
          exact norm_add_le _ _
        have h1 : ‖x₀.2 - (yOf q).2‖ < x₀.1 - (yOf q).1 := hy.2
        have h2 : ‖(yOf q).2 - z.2‖ < (yOf q).1 - z.1 := hz.2
        linarith
      have hpy_m : MeasurableSet (openInterval p (yOf q)) :=
        (isOpen_openInterval _ _).measurableSet
      rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator hpy_m]
      rfl
    · filter_upwards [eventually_ge_atTop (⟨3 / (2 * Real.pi) * H ^ 4, by positivity⟩ : ℝ≥0)]
        with ρ hρ
      filter_upwards [ae_restrict_mem hK_meas] with q hq
      have hy := hmem_open q hq
      have hq0 := hq0_neg q hq
      have hy0 : (yOf q).1 = q 0 := hyOf_fst q
      rw [Real.norm_eq_abs,
        expected_sprinkledOperator_deSitter4_interior_eq_integral hH hx₀ hpx₀ hy ρ,
        deSitter4_bd_integral_rescale hH (by rw [hy0]; exact hq0) (fun _ => (1 : ℝ))
          (NNReal.coe_nonneg ρ)]
      have hρ₁ : 3 / (2 * Real.pi) ≤ (ρ : ℝ) / H ^ 4 := by
        have h1 : 3 / (2 * Real.pi) * H ^ 4 ≤ (ρ : ℝ) := hρ
        exact (le_div_iff₀ (pow_pos hH 4)).mpr h1
      have hbd := hK_unif (TOf q) (dvecOf q) (hq_gap_min hq) (hq_T_max hq)
        ((hq_V_max hq).trans (le_max_left _ _)) hρ₁
      have hEq_p : ds4UnitPast p (yOf q) = (-1 - TOf q, dvecOf q) := by
        unfold ds4UnitPast; dsimp only [TOf, dvecOf]; rw [hy0]
      rw [hEq_p]
      have hdens_nn : 0 ≤ densOf q := by
        dsimp only [densOf]; rw [volDensity_deSitter4Metric]; unfold ds4VolScaleInv; positivity
      have hdens_le : densOf q ≤ Dmax := (hq_D_max hq).trans (le_max_left _ _)
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (a := (2 : ℝ)) two_pos, abs_mul,
        abs_of_pos (sq_pos_of_pos hH), abs_of_nonneg hdens_nn]
      dsimp only [M_dom]
      have hstep : 2 * (H ^ 2 * |ds4ScaledBdOp 1 ((-1 - TOf q : ℝ), dvecOf q)
          ((-1 : ℝ), (0 : Space3)) (fun _ => (1 : ℝ)) ((ρ : ℝ) / H ^ 4)|) ≤
          2 * H ^ 2 * K_unif := by
        have := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 2 * H ^ 2)
        linarith
      exact mul_le_mul hstep hdens_le hdens_nn (by positivity)
    · filter_upwards [ae_restrict_mem hK_meas] with q hq
      have hy := hmem_open q hq
      have hq0 := hq0_neg q hq
      have hy0 : (yOf q).1 = q 0 := hyOf_fst q
      have hlim_y := expected_sprinkledOperator_deSitter4_const_one_tendsto hH
        (p := p) (x := yOf q) (by rw [hy0]; exact hq0) hy.1
      have hlim_scaled := (hlim_y.const_mul (-2 : ℝ)).mul_const (densOf q)
      have htarget : (-2 : ℝ) * -(PhysProof.CoordinateCurvature.scalarCurvature
            (deSitter4Metric H) (event4ToCoordinates (yOf q)) / 2) * densOf q =
          PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H) q * densOf q := by
        have hev : event4ToCoordinates (yOf q) = q := event4ToCoordinates.apply_symm_apply q
        rw [hev]; ring
      rw [htarget] at hlim_scaled
      refine hlim_scaled.congr fun ρ => ?_
      rw [expected_sprinkledOperator_deSitter4_eq_integral hH (by rw [hy0]; exact hq0) hy.1
        measurable_const (fun _ _ => by norm_num : ∀ z ∈ openInterval p (yOf q), |(1 : ℝ)| ≤ 1) ρ,
        expected_sprinkledOperator_deSitter4_interior_eq_integral hH hx₀ hpx₀ hy ρ]
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    simp [PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn]

def witnessUprightPast : Event4 := (-2, 0)

def witnessTip : Event4 := (-1, 0)

def witnessTiltedPast : Event4 := (-3, EuclideanSpace.single 0 (1 : ℝ))

def witnessSmoothField (y : Event4) : ℝ := y.1 + 1 + (y.2 0) ^ 2

def witnessInteriorBox : Set PhysProof.EinsteinFromClausius.Coordinates :=
  Set.pi Set.univ fun i =>
    if i = 0 then Set.Icc (-(21 / 10 : ℝ)) (-(19 / 10 : ℝ))
    else Set.Icc (-(1 / 10 : ℝ)) (1 / 10 : ℝ)

theorem witness_upright_hypotheses :
    (0 : ℝ) < 1 ∧ witnessTip.1 < 0 ∧ witnessUprightPast ∈ chronologicalPast witnessTip := by
  refine ⟨by norm_num, by norm_num [witnessTip], ?_⟩
  change ‖(0 : Space3) - 0‖ < (-1 : ℝ) - (-2)
  norm_num

theorem witness_tilted_hypotheses :
    (0 : ℝ) < 2 ∧ witnessTip.1 < 0 ∧ witnessTiltedPast ∈ chronologicalPast witnessTip ∧
      0 < ‖witnessTip.2 - witnessTiltedPast.2‖ := by
  have hnorm : ‖witnessTip.2 - witnessTiltedPast.2‖ = 1 := by
    have hsq : ‖witnessTip.2 - witnessTiltedPast.2‖ ^ 2 = 1 := by
      simp only [witnessTip, witnessTiltedPast, zero_sub, norm_neg]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp
    have h0 : 0 ≤ ‖witnessTip.2 - witnessTiltedPast.2‖ := norm_nonneg _
    nlinarith
  refine ⟨by norm_num, by norm_num [witnessTip], ?_, ?_⟩
  · change ‖witnessTip.2 - witnessTiltedPast.2‖ < (-1 : ℝ) - (-3)
    rw [hnorm]
    norm_num
  · rw [hnorm]
    norm_num

theorem witness_smoothField_contDiff : ContDiff ℝ ∞ witnessSmoothField := by
  unfold witnessSmoothField
  have h0 : ContDiff ℝ ∞ (fun y : Event4 => y.2 0) :=
    ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
  exact (contDiff_fst.add contDiff_const).add (h0.pow 2)

theorem witness_interiorBox_hypotheses :
    IsCompact witnessInteriorBox ∧ witnessInteriorBox.Nonempty ∧
      witnessInteriorBox ⊆ event4ToCoordinates '' openInterval (-3, 0) witnessTip := by
  refine ⟨isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_Icc, ?_, ?_⟩
  · refine ⟨fun i => if i = 0 then -2 else 0, fun i _ => ?_⟩
    dsimp only
    split_ifs <;> constructor <;> norm_num
  · intro q hq
    refine ⟨event4ToCoordinates.symm q, ?_, event4ToCoordinates.apply_symm_apply q⟩
    have h0 : q 0 ∈ Set.Icc (-(21 / 10 : ℝ)) (-(19 / 10 : ℝ)) := by
      simpa [witnessInteriorBox] using hq 0 (Set.mem_univ 0)
    have hs : ∀ i : Fin 3, q i.succ ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10 : ℝ) := by
      intro i
      have hi : i.succ ≠ 0 := Fin.succ_ne_zero i
      simpa [witnessInteriorBox, hi] using hq i.succ (Set.mem_univ i.succ)
    have hsq : ‖(event4ToCoordinates.symm q).2‖ ^ 2 ≤ 3 / 100 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hcoord : ∀ i : Fin 3, (event4ToCoordinates.symm q).2 i = q i.succ := fun i => by
        have := event4ToCoordinates_succ (event4ToCoordinates.symm q) i
        simpa using this.symm
      have hb : ∀ i : Fin 3, (q i.succ) ^ 2 ≤ 1 / 100 := fun i => by
        have hsi := hs i
        nlinarith [hsi.1, hsi.2]
      simp only [hcoord]
      linarith [hb 0, hb 1, hb 2]
    have hnorm : ‖(event4ToCoordinates.symm q).2‖ < 1 / 2 := by
      have h0n : 0 ≤ ‖(event4ToCoordinates.symm q).2‖ := norm_nonneg _
      nlinarith
    have ht : (event4ToCoordinates.symm q).1 = q 0 := by
      have := event4ToCoordinates_zero (event4ToCoordinates.symm q)
      simpa using this.symm
    constructor
    · change ‖(event4ToCoordinates.symm q).2 - 0‖ < (event4ToCoordinates.symm q).1 - (-3)
      rw [sub_zero, ht]
      linarith [h0.1]
    · change ‖(0 : Space3) - (event4ToCoordinates.symm q).2‖ <
        (-1 : ℝ) - (event4ToCoordinates.symm q).1
      rw [zero_sub, norm_neg, ht]
      linarith [h0.2]

assert_no_sorry deSitter4Metric_isMetricOn
assert_pure_kernel deSitter4Metric_isMetricOn
assert_statement_coupled deSitter4Metric_isMetricOn
  [PhysProof.CoordinateCurvature.IsMetricOn, deSitter4Metric]
assert_no_sorry deSitter4Measure_eq_lorentzianVolume
assert_pure_kernel deSitter4Measure_eq_lorentzianVolume
assert_statement_coupled deSitter4Measure_eq_lorentzianVolume
  [deSitter4Measure, PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume,
    event4ToCoordinates]
assert_no_sorry deSitter4Measure_openInterval_eq
assert_pure_kernel deSitter4Measure_openInterval_eq
assert_statement_coupled deSitter4Measure_openInterval_eq
  [deSitter4Measure, deSitter4DiamondVolume, openInterval, chronologicalPast]
assert_no_sorry scalarCurvature_deSitter4Metric
assert_pure_kernel scalarCurvature_deSitter4Metric
assert_statement_coupled scalarCurvature_deSitter4Metric
  [PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]
assert_no_sorry covariantDalembertian_deSitter4Metric
assert_pure_kernel covariantDalembertian_deSitter4Metric
assert_statement_coupled covariantDalembertian_deSitter4Metric
  [PhysProof.CurvedFieldConservation.covariantDalembertian, deSitter4Metric]
assert_no_sorry expected_sprinkledOperator_deSitter4_const_one_tendsto
assert_pure_kernel expected_sprinkledOperator_deSitter4_const_one_tendsto
assert_statement_coupled expected_sprinkledOperator_deSitter4_const_one_tendsto
  [sprinkledOperator, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]
assert_no_sorry expected_sprinkledOperator_deSitter4_const_one_tendsto_neg_six_mul_sq
assert_pure_kernel expected_sprinkledOperator_deSitter4_const_one_tendsto_neg_six_mul_sq
assert_statement_coupled expected_sprinkledOperator_deSitter4_const_one_tendsto_neg_six_mul_sq
  [sprinkledOperator, finiteVolumeLaw, deSitter4Measure, openInterval]
assert_no_sorry expected_sprinkledOperator_deSitter4_tendsto
assert_pure_kernel expected_sprinkledOperator_deSitter4_tendsto
assert_statement_coupled expected_sprinkledOperator_deSitter4_tendsto
  [sprinkledOperator, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CurvedFieldConservation.covariantDalembertian,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]
assert_no_sorry integral_expected_tipCurvature_deSitter4_tendsto_ehActionOn
assert_pure_kernel integral_expected_tipCurvature_deSitter4_tendsto_ehActionOn
assert_statement_coupled integral_expected_tipCurvature_deSitter4_tendsto_ehActionOn
  [sprinkledOperator, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity,
    PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn, deSitter4Metric]
assert_pure_kernel isFiniteMeasure_deSitter4Measure_openInterval
assert_pure_kernel neZero_deSitter4Measure_openInterval
assert_pure_kernel witness_upright_hypotheses
assert_pure_kernel witness_tilted_hypotheses
assert_pure_kernel witness_smoothField_contDiff
assert_pure_kernel witness_interiorBox_hypotheses

end PhysProof.Pregeometry.DeSitterFourDimensional
