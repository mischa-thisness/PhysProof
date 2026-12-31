import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalExpectation
import PhysProof.Foundations.Pregeometry.EinsteinHilbertVariation
import PhysProof.Physics.Gravity.SpacetimePointDictionary
import Mathlib.Util.AssertNoSorry

/-! 4D de Sitter Benincasa–Dowker Limit — Mean of 4D BD operator on flat-slice de Sitter tends to □φ - Rφ/2 (and -6H² on 1) at one tip; one spacetime, mean over many sets, one tip; no single set, not yet the action. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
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

private theorem deSitter4Metric_det (H : ℝ) (x : PhysProof.EinsteinFromClausius.Coordinates) :
    (deSitter4Metric H x).det = -(((H * x 0) ^ 2)⁻¹ ^ 4) := by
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
    exact neg_ne_zero.mpr (pow_ne_zero 4 (inv_ne_zero (pow_ne_zero 2 (mul_ne_zero hH.ne' hx.ne))))

private theorem volDensity_deSitter4Metric (H : ℝ)
    (x : PhysProof.EinsteinFromClausius.Coordinates) :
    PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity (deSitter4Metric H) x =
      ((H * x 0) ^ 4)⁻¹ := by
  rw [PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity, deSitter4Metric_det, abs_neg]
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
  rw [volDensity_deSitter4Metric, event4ToCoordinates_zero]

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

private theorem minkQ_ds4Inv {z : Event4} (hz : z ∈ pastCone) :
    minkQ (ds4Inv z) = (minkQ z)⁻¹ := by
  have hq : 0 < minkQ z := minkQ_pos_of_mem_pastCone hz
  unfold minkQ ds4Inv
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hq.le), mul_pow, ← mul_sub]
  have hne : minkQ z ≠ 0 := hq.ne'
  change (minkQ z)⁻¹ ^ 2 * minkQ z = (minkQ z)⁻¹
  field_simp [hne]

private theorem ds4Inv_ds4Inv {z : Event4} (hz : z ∈ pastCone) : ds4Inv (ds4Inv z) = z := by
  have hq : 0 < minkQ z := minkQ_pos_of_mem_pastCone hz
  change (minkQ (ds4Inv z))⁻¹ • ds4Inv z = z
  rw [minkQ_ds4Inv hz, inv_inv, ds4Inv, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]

private theorem minkQ_sub (u v : Event4) :
    minkQ (u - v) = minkQ u + minkQ v - 2 * minkB u v := by
  unfold minkQ minkB
  simp only [Prod.fst_sub, Prod.snd_sub, norm_sub_sq_real]
  ring

private theorem minkQ_ds4Inv_sub {u v : Event4} (hu : u ∈ pastCone) (hv : v ∈ pastCone) :
    minkQ (ds4Inv u - ds4Inv v) = minkQ (u - v) / (minkQ u * minkQ v) := by
  have hqu : minkQ u ≠ 0 := (minkQ_pos_of_mem_pastCone hu).ne'
  have hqv : minkQ v ≠ 0 := (minkQ_pos_of_mem_pastCone hv).ne'
  rw [minkQ_sub, minkQ_ds4Inv hu, minkQ_ds4Inv hv, minkQ_sub]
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
    rw [minkQ_ds4Inv_sub hu hv]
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

private theorem ds4InvRefl_apply (z h : Event4) :
    ds4InvRefl z h = h - (2 * minkB z h / minkQ z) • z := by
  simp only [ds4InvRefl, minkB]
  change h - ((2 / minkQ z) * (h.1 * z.1 - inner ℝ z.2 h.2)) • z = _
  congr 1
  congr 1
  ring

private theorem ds4InvRefl_comp_self {z : Event4} (hz : z ∈ pastCone) :
    (ds4InvRefl z).toLinearMap.comp (ds4InvRefl z).toLinearMap = LinearMap.id := by
  have hq : minkQ z ≠ 0 := (minkQ_pos_of_mem_pastCone hz).ne'
  refine LinearMap.ext fun h => Prod.ext ?_ ?_
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ds4InvRefl_apply,
      LinearMap.id_apply, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, minkB, Prod.snd_sub,
      Prod.smul_snd, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    unfold minkQ at hq ⊢
    field_simp [hq]
    ring
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ds4InvRefl_apply,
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
    HasFDerivAt ds4Inv ((minkQ z)⁻¹ • ds4InvRefl z) z := by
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
  rw [ds4InvRefl_apply, smul_sub, smul_smul, sub_eq_add_neg ((minkQ z)⁻¹ • h), ← neg_smul]
  congr 1
  congr 1
  simp only [smul_eq_mul, minkB]
  field_simp [hq]

private theorem abs_det_ds4Inv {z : Event4} (hz : z ∈ pastCone) :
    |LinearMap.det ((minkQ z)⁻¹ • ds4InvRefl z).toLinearMap| = (minkQ z)⁻¹ ^ 4 := by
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
  rw [ContinuousLinearMap.det, abs_det_ds4Inv hzp,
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
        have hq2 : minkQ (x3 - y3) = minkQ (y2 - x2) / (minkQ y2 * minkQ x2) :=
          minkQ_ds4Inv_sub hy2_cone hx2_cone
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
  sorry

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
  sorry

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
  sorry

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
  sorry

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

assert_pure_kernel isFiniteMeasure_deSitter4Measure_openInterval
assert_pure_kernel neZero_deSitter4Measure_openInterval
assert_pure_kernel witness_upright_hypotheses
assert_pure_kernel witness_tilted_hypotheses
assert_pure_kernel witness_smoothField_contDiff
assert_pure_kernel witness_interiorBox_hypotheses

end PhysProof.Pregeometry.DeSitterFourDimensional
