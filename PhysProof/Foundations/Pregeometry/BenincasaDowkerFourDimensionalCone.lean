import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalPolar
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Light-Cone Coordinates on the Past Cone — Twice the integral of a continuous compactly supported function over the past cone is a weighted integral over the directions and the quadrant of two null coordinates. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Metric Module

noncomputable section

abbrev Event4 : Type := ℝ × Space3

theorem volume_event_isAddHaar : (volume : Measure Event4).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def pastCone : Set Event4 := {z | ‖z.2‖ < -z.1}

theorem isOpen_pastCone : IsOpen pastCone :=
  isOpen_lt (by fun_prop) (by fun_prop)

def invSqrtTwo : ℝ := (Real.sqrt 2)⁻¹

theorem invSqrtTwo_pos : 0 < invSqrtTwo := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)

theorem invSqrtTwo_sq : invSqrtTwo ^ 2 = 1 / 2 := by
  rw [invSqrtTwo, inv_pow, Real.sq_sqrt two_pos.le, one_div]

def nullMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(invSqrtTwo * (p.1 + p.2)), invSqrtTwo * (p.2 - p.1))

theorem continuous_nullMap : Continuous nullMap := by
  unfold nullMap
  fun_prop

theorem map_nullMap_volume : Measure.map nullMap (volume : Measure (ℝ × ℝ)) = volume := by
  let c := invSqrtTwo
  let f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![-c, -c; -c, c]
  have hdet : LinearMap.det f = -1 := by
    simp only [f, LinearMap.det_toLin, Matrix.det_fin_two_of]
    have := invSqrtTwo_sq
    simp only [c]
    linarith
  have hf : (f : ℝ × ℝ → ℝ × ℝ) = nullMap := by
    funext p
    simp only [f, Matrix.toLin_finTwoProd_apply, nullMap, c]
    ext <;> simp only <;> ring
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ))
    (f := f) (by rw [hdet]; norm_num)
  rw [hdet, hf] at h
  simpa using h

def coneIntegrand (G : Event4 → ℝ) : Event4 → ℝ := pastCone.indicator G

theorem integrable_cone_pullback {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ] {G : Event4 → ℝ}
    (hG : Continuous G) {e : α → Event4} (he : Continuous e) {w : α → ℝ} (hw : Continuous w)
    {K : Set α} (hK : IsCompact K) (hz : ∀ a, a ∉ K → G (e a) = 0) :
    Integrable (fun a => w a * coneIntegrand G (e a)) μ := by
  have h1 : (fun a => w a * coneIntegrand G (e a)) =
      (e ⁻¹' pastCone).indicator fun a => w a * G (e a) := by
    funext a
    by_cases ha : e a ∈ pastCone
    · rw [indicator_of_mem (show a ∈ e ⁻¹' pastCone from ha), coneIntegrand, indicator_of_mem ha]
    · rw [indicator_of_notMem (show a ∉ e ⁻¹' pastCone from ha), coneIntegrand,
        indicator_of_notMem ha, mul_zero]
  rw [h1]
  refine Integrable.indicator ?_ (isOpen_pastCone.preimage he).measurableSet
  refine (hw.mul (hG.comp he)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun a ha => ?_)
  change w a * G (e a) = 0
  rw [hz a ha, mul_zero]

theorem norm_smul_sphere (r : ℝ) (ω : Sphere2) : ‖r • (ω : Space3)‖ = |r| := by
  rw [norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one, Real.norm_eq_abs]

theorem nullMap_mem_pastCone (ω : Sphere2) (p : ℝ × ℝ) :
    ((nullMap p).1, (nullMap p).2 • (ω : Space3)) ∈ pastCone ↔
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  have hc := invSqrtTwo_pos
  simp only [pastCone, mem_setOf_eq, norm_smul_sphere, nullMap, neg_neg, mem_prod, mem_Ioi]
  rw [abs_lt, neg_eq_neg_one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hcon
      nlinarith [mul_nonneg hc.le (not_lt.mp hcon |> sub_nonneg.mpr)]
    · by_contra hcon
      nlinarith [mul_nonneg hc.le (not_lt.mp hcon |> sub_nonneg.mpr)]
  · rintro ⟨h1, h2⟩
    have a1 := mul_pos hc h1
    have a2 := mul_pos hc h2
    constructor <;> nlinarith

theorem plane_integral (ω : Sphere2) {G : Event4 → ℝ} (hG : Continuous G) {R : ℝ}
    (hz : ∀ z : Event4, (R < |z.1| ∨ R < ‖z.2‖) → G z = 0) :
    ∫ p : ℝ × ℝ, p.2 ^ 2 * coneIntegrand G (p.1, p.2 • (ω : Space3)) =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), (v - u) ^ 2 / 2 *
        G ((nullMap (u, v)).1, (nullMap (u, v)).2 • (ω : Space3)) := by
  have hint : Integrable (fun p : ℝ × ℝ =>
      p.2 ^ 2 * coneIntegrand G (p.1, p.2 • (ω : Space3))) := by
    refine integrable_cone_pullback hG (e := fun p : ℝ × ℝ => (p.1, p.2 • (ω : Space3)))
      (by fun_prop) (w := fun p => p.2 ^ 2) (by fun_prop)
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) fun p hp => ?_
    refine hz _ ?_
    by_contra hcon
    rw [not_or, not_lt, not_lt, norm_smul_sphere] at hcon
    exact hp ⟨abs_le.mp hcon.1, abs_le.mp hcon.2⟩
  have hint' : Integrable (fun p : ℝ × ℝ => (nullMap p).2 ^ 2 *
      coneIntegrand G ((nullMap p).1, (nullMap p).2 • (ω : Space3))) := by
    have h := hint
    rw [← map_nullMap_volume] at h
    exact h.comp_measurable continuous_nullMap.measurable
  have hchange : ∫ p : ℝ × ℝ, p.2 ^ 2 * coneIntegrand G (p.1, p.2 • (ω : Space3)) =
      ∫ p : ℝ × ℝ, (nullMap p).2 ^ 2 *
        coneIntegrand G ((nullMap p).1, (nullMap p).2 • (ω : Space3)) := by
    conv_lhs => rw [← map_nullMap_volume]
    refine integral_map continuous_nullMap.measurable.aemeasurable ?_
    rw [map_nullMap_volume]
    exact hint.aestronglyMeasurable
  have hind : (fun p : ℝ × ℝ => (nullMap p).2 ^ 2 *
      coneIntegrand G ((nullMap p).1, (nullMap p).2 • (ω : Space3))) =
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator fun p => (p.2 - p.1) ^ 2 / 2 *
        G ((nullMap p).1, (nullMap p).2 • (ω : Space3)) := by
    funext p
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · rw [indicator_of_mem hp, coneIntegrand, indicator_of_mem ((nullMap_mem_pastCone ω p).mpr hp)]
      congr 1
      simp only [nullMap]
      rw [mul_pow, invSqrtTwo_sq]
      ring
    · rw [indicator_of_notMem hp, coneIntegrand,
        indicator_of_notMem (fun h => hp ((nullMap_mem_pastCone ω p).mp h)), mul_zero]
  have hms : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  rw [hind] at hint'
  rw [hchange, hind, integral_indicator hms, Measure.volume_eq_prod]
  refine setIntegral_prod _ ?_
  rw [← Measure.volume_eq_prod]
  exact (integrable_indicator_iff hms).mp hint'

theorem cone_integral {G : Event4 → ℝ} (hG : Continuous G) {R : ℝ}
    (hz : ∀ z : Event4, (R < |z.1| ∨ R < ‖z.2‖) → G z = 0) :
    2 * ∫ z in pastCone, G z = ∫ ω : Sphere2, (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
      (v - u) ^ 2 / 2 * G ((nullMap (u, v)).1, (nullMap (u, v)).2 • (ω : Space3)))
        ∂sphereMeasure := by
  have i1 : Integrable (coneIntegrand G) := by
    have h := integrable_cone_pullback (μ := (volume : Measure Event4)) hG (e := id) continuous_id
      (w := fun _ => 1) continuous_const
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_closedBall (0 : Space3) R)) fun z hzK => by
        refine hz _ ?_
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hzK ⟨abs_le.mp hcon.1, mem_closedBall_zero_iff.mpr hcon.2⟩
    simpa only [one_mul, id] using h
  have i2 : ∀ t : ℝ, Integrable (fun y : Space3 => coneIntegrand G (t, y)) := by
    intro t
    have h := integrable_cone_pullback (μ := (volume : Measure Space3)) hG
      (e := fun y : Space3 => (t, y)) (by fun_prop) (w := fun _ => 1) continuous_const
      (isCompact_closedBall (0 : Space3) R) fun y hy => by
        refine hz _ (Or.inr ?_)
        by_contra hcon
        exact hy (mem_closedBall_zero_iff.mpr (not_lt.mp hcon))
    simpa only [one_mul] using h
  have i3 : ∀ (t : ℝ) (ω : Sphere2),
      Integrable (fun r : ℝ => r ^ 2 * coneIntegrand G (t, r • (ω : Space3))) := by
    intro t ω
    refine integrable_cone_pullback hG (e := fun r : ℝ => (t, r • (ω : Space3))) (by fun_prop)
      (w := fun r => r ^ 2) (by fun_prop) (isCompact_Icc (a := -R) (b := R)) fun r hr => ?_
    refine hz _ (Or.inr ?_)
    by_contra hcon
    rw [not_lt, norm_smul_sphere] at hcon
    exact hr (abs_le.mp hcon)
  have i4 : Integrable (fun q : (ℝ × Sphere2) × ℝ =>
      q.2 ^ 2 * coneIntegrand G (q.1.1, q.2 • (q.1.2 : Space3)))
      (((volume : Measure ℝ).prod sphereMeasure).prod volume) := by
    refine integrable_cone_pullback hG
      (e := fun q : (ℝ × Sphere2) × ℝ => (q.1.1, q.2 • (q.1.2 : Space3))) (by fun_prop)
      (w := fun q => q.2 ^ 2) (by fun_prop)
      (((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ).prod
        (isCompact_Icc (a := -R) (b := R))) fun q hq => ?_
    refine hz _ ?_
    by_contra hcon
    rw [not_or, not_lt, not_lt, norm_smul_sphere] at hcon
    exact hq ⟨⟨abs_le.mp hcon.1, mem_univ _⟩, abs_le.mp hcon.2⟩
  have i5 : ∀ ω : Sphere2, Integrable (fun p : ℝ × ℝ =>
      p.2 ^ 2 * coneIntegrand G (p.1, p.2 • (ω : Space3)))
      ((volume : Measure ℝ).prod volume) := by
    intro ω
    refine integrable_cone_pullback hG (e := fun p : ℝ × ℝ => (p.1, p.2 • (ω : Space3)))
      (by fun_prop) (w := fun p => p.2 ^ 2) (by fun_prop)
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) fun p hp => ?_
    refine hz _ ?_
    by_contra hcon
    rw [not_or, not_lt, not_lt, norm_smul_sphere] at hcon
    exact hp ⟨abs_le.mp hcon.1, abs_le.mp hcon.2⟩
  calc 2 * ∫ z in pastCone, G z
      = 2 * ∫ z, coneIntegrand G z := by
        rw [coneIntegrand, integral_indicator isOpen_pastCone.measurableSet]
    _ = 2 * ∫ t : ℝ, ∫ y : Space3, coneIntegrand G (t, y) := by
        rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact i1)]
    _ = ∫ t : ℝ, ∫ ω : Sphere2, (∫ r : ℝ, r ^ 2 * coneIntegrand G (t, r • (ω : Space3)))
          ∂sphereMeasure := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        exact (integral_polar_signed (i2 t) (i3 t)).symm
    _ = ∫ ω : Sphere2, (∫ t : ℝ, ∫ r : ℝ, r ^ 2 * coneIntegrand G (t, r • (ω : Space3)))
          ∂sphereMeasure :=
        integral_integral_swap (f := fun (t : ℝ) (ω : Sphere2) =>
          ∫ r : ℝ, r ^ 2 * coneIntegrand G (t, r • (ω : Space3))) i4.integral_prod_left
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only
        rw [← plane_integral ω hG hz, Measure.volume_eq_prod]
        exact (integral_prod _ (i5 ω)).symm

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry map_nullMap_volume
assert_pure_kernel map_nullMap_volume
assert_no_sorry cone_integral
assert_pure_kernel cone_integral
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
