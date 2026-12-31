import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalExpectation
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
      4 / Real.sqrt 6 * Real.sqrt (ρ : ℝ) *
        ((ρ : ℝ) * ∫ y in openInterval p x,
            layerKernel ((ρ : ℝ) * deSitter4DiamondVolume H y x) * φ y ∂deSitter4Measure H -
          φ x) := by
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
      4 / Real.sqrt 6 * Real.sqrt (ρ : ℝ) *
        ((ρ : ℝ) * ∫ z in openInterval p y,
            layerKernel ((ρ : ℝ) * deSitter4DiamondVolume H z y) ∂deSitter4Measure H - 1) := by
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
    let lam : ℝ := -x.1
    let p1 : Event4 := (-1 - (x.1 - p.1) / lam, lam⁻¹ • (p.2 - x.2))
    let x1 : Event4 := (-1, 0)
    let ρ1 : ℝ := ρ / H ^ 4
    let ψ : Event4 → ℝ := fun z => φ (ds4ScaleTranslate lam x.2 z)
    4 / Real.sqrt 6 * Real.sqrt ρ *
      (ρ * ∫ y in openInterval p x,
          layerKernel (ρ * deSitter4DiamondVolume H y x) * φ y ∂deSitter4Measure H - φ x) =
      H ^ 2 * (4 / Real.sqrt 6 * Real.sqrt ρ1 *
        (ρ1 * ∫ z in openInterval p1 x1,
            layerKernel (ρ1 * deSitter4DiamondVolume 1 z x1) * ψ z ∂deSitter4Measure 1 -
          ψ x1)) := by
  intro lam p1 x1 ρ1 ψ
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

private def ds4PointST (dir : Space3) (s t : ℝ) : Event4 :=
  (-(1 + s / (1 - s) + t / (1 - t)), (t / (1 - t) - s / (1 - s)) • dir)

private def ds4VolP (p : ℝ) : ℝ :=
  (4 * Real.pi / 3) * (-Real.log (1 - p) - p)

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

private theorem integral_Ioi_eq_Ioo_frac (F : ℝ → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), F u =
      ∫ s in Set.Ioo (0 : ℝ) 1, (Real.sqrt 2 / (1 - s) ^ 2) *
        F (Real.sqrt 2 * (s / (1 - s))) := by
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

private theorem integral_openInterval_deSitter4_eq_st {T : ℝ} {dvec : Space3}
    (hd : ‖dvec‖ < T) {G : Event4 → ℝ} (hGm : Measurable G) {C : ℝ}
    (hGb : ∀ y ∈ openInterval (-1 - T, dvec) (-1, 0), |G y| ≤ C) :
    ∫ y in openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3)), G y ∂deSitter4Measure 1 =
      ∫ dir : Sphere2, (∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1,
        (openInterval ((-1 - T : ℝ), dvec) ((-1 : ℝ), (0 : Space3))).indicator G
          (ds4PointST (dir : Space3) s t) *
          ((t - s) ^ 2 / (1 - s * t) ^ 4)) ∂sphereMeasure := by
  let p1 : Event4 := ((-1 - T : ℝ), dvec)
  let x1 : Event4 := ((-1 : ℝ), (0 : Space3))
  let D : Set Event4 := openInterval p1 x1
  have hDm : MeasurableSet D := (isOpen_openInterval p1 x1).measurableSet
  have hT : 0 < T := (norm_nonneg dvec).trans_lt hd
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
    rw [integral_Ioi_eq_Ioo_frac, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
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
  have h := expected_sprinkledOperator_deSitter4_const_one_tendsto hH hx hpx
  have hR : PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
      (event4ToCoordinates x) = 12 * H ^ 2 :=
    scalarCurvature_deSitter4Metric hH (by rwa [event4ToCoordinates_zero])
  rw [hR, show -(12 * H ^ 2 / 2) = -(6 * H ^ 2) by ring] at h
  exact h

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
