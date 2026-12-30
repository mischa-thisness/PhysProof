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

theorem deSitter4Metric_isMetricOn {H : ℝ} (hH : 0 < H) :
    PhysProof.CoordinateCurvature.IsMetricOn (deSitter4Metric H)
      {x : PhysProof.EinsteinFromClausius.Coordinates | x 0 < 0} := by
  sorry

theorem deSitter4Measure_eq_lorentzianVolume (H : ℝ) {S : Set Event4} (hS : MeasurableSet S) :
    deSitter4Measure H S =
      PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume
        (deSitter4Metric H) (event4ToCoordinates '' S) := by
  sorry

theorem deSitter4Measure_openInterval_eq {H : ℝ} (hH : 0 < H) {y x : Event4}
    (hx : x.1 < 0) (hyx : y ∈ chronologicalPast x) :
    (deSitter4Measure H (openInterval y x)).toReal = deSitter4DiamondVolume H y x := by
  sorry

theorem scalarCurvature_deSitter4Metric {H : ℝ} (hH : 0 < H)
    {x : PhysProof.EinsteinFromClausius.Coordinates} (hx : x 0 < 0) :
    PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H) x = 12 * H ^ 2 := by
  sorry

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
  sorry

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
