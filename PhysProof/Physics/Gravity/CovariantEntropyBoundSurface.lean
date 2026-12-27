import PhysProof.Linter
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.Gravity.CovariantEntropyBound
import PhysProof.Util.AssertPureKernel

/-! Classical Covariant Entropy Bound for a Light-Sheet — S(L) ≤ (A(B) - A(B'))/4G ≤ A(B)/4G for functions on finite generators that satisfy Raychaudhuri's equation and the FMW flux condition; no spacetime is constructed. -/

open MeasureTheory Set Filter Topology

namespace PhysProof.Physics.Gravity.CovariantEntropyBound

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FMWLightSheet (B : Type*) [MeasurableSpace B] (areaMeasure : Measure B) (GN : ℝ) where
  affineLength : B → ℝ
  areaFactor : B → ℝ → ℝ
  expansion : B → ℝ → ℝ
  shearSq : B → ℝ → ℝ
  energyFlux : B → ℝ → ℝ
  entropyFlux : B → ℝ → ℝ
  affineLength_measurable : Measurable affineLength
  areaFactor_measurable : Measurable (Function.uncurry areaFactor)
  entropyFlux_measurable : Measurable (Function.uncurry entropyFlux)
  generator : ∀ᵐ x ∂areaMeasure, IsFMWGenerator GN (affineLength x) (areaFactor x)
    (expansion x) (shearSq x) (energyFlux x) (entropyFlux x)

namespace FMWLightSheet

variable {B : Type*} [MeasurableSpace B] {μ : Measure B} {GN : ℝ}

def region (L : FMWLightSheet B μ GN) : Set (B × ℝ) :=
  {p | 0 < p.2 ∧ p.2 ≤ L.affineLength p.1}

noncomputable def entropy (L : FMWLightSheet B μ GN) : ℝ :=
  ∫ p in L.region, L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2 ∂(μ.prod volume)

noncomputable def initialArea (_ : FMWLightSheet B μ GN) : ℝ := μ.real univ

noncomputable def finalArea (L : FMWLightSheet B μ GN) : ℝ :=
  ∫ x, L.areaFactor x (L.affineLength x) ∂μ

theorem measurableSet_region (L : FMWLightSheet B μ GN) : MeasurableSet L.region := by
  have h1 : MeasurableSet {p : B × ℝ | (0 : ℝ) < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {p : B × ℝ | p.2 ≤ L.affineLength p.1} :=
    measurableSet_le measurable_snd (L.affineLength_measurable.comp measurable_fst)
  exact h1.inter h2

theorem region_indicator_section (L : FMWLightSheet B μ GN) (f : B × ℝ → ℝ) (x : B) :
    (fun t => L.region.indicator f (x, t)) =
      (Ioc 0 (L.affineLength x)).indicator (fun t => f (x, t)) := by
  funext t
  by_cases ht : t ∈ Ioc 0 (L.affineLength x)
  · have h2 : (x, t) ∈ L.region := ht
    rw [indicator_of_mem ht, indicator_of_mem h2]
  · have h2 : (x, t) ∉ L.region := ht
    rw [indicator_of_notMem ht, indicator_of_notMem h2]

theorem measurable_density (L : FMWLightSheet B μ GN) :
    Measurable (fun p : B × ℝ => L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2) :=
  L.entropyFlux_measurable.mul L.areaFactor_measurable

theorem ae_generator_bounds (L : FMWLightSheet B μ GN) :
    ∀ᵐ x ∂μ, 0 ≤ L.areaFactor x (L.affineLength x) ∧
      L.areaFactor x (L.affineLength x) ≤ 1 := by
  filter_upwards [L.generator] with x hx
  exact ⟨hx.area_end_nonneg, (hx.area_le_sqrt_area (right_mem_Icc.2 hx.length_pos.le)).trans
    (hx.sqrt_area_le_one (right_mem_Icc.2 hx.length_pos.le))⟩

variable [IsFiniteMeasure μ]

theorem integrable_indicator_density (L : FMWLightSheet B μ GN) :
    Integrable (L.region.indicator
      (fun p : B × ℝ => L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2)) (μ.prod volume) := by
  have hm : AEStronglyMeasurable (L.region.indicator
      (fun p : B × ℝ => L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2)) (μ.prod volume) :=
    (L.measurable_density.indicator L.measurableSet_region).aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [L.generator] with x hx
    rw [L.region_indicator_section]
    exact (integrable_indicator_iff measurableSet_Ioc).2 hx.integrableOn_entropy
  · refine Integrable.mono' (integrable_const (1 / (4 * GN))) hm.norm.integral_prod_right' ?_
    filter_upwards [L.generator] with x hx
    have hG := hx.newton_pos
    have h1 : (fun t => ‖L.region.indicator
        (fun p : B × ℝ => L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2) (x, t)‖) =
        (Ioc 0 (L.affineLength x)).indicator
          (fun t => |L.entropyFlux x t * L.areaFactor x t|) := by
      funext t
      have h2 := congrFun (L.region_indicator_section
        (fun p : B × ℝ => L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2) x) t
      simp only at h2
      rw [h2, norm_indicator_eq_indicator_norm]
      rfl
    rw [h1, Real.norm_of_nonneg (integral_nonneg fun t =>
      indicator_nonneg (fun _ _ => abs_nonneg _) t), integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hx.length_pos.le]
    refine hx.integral_abs_entropy_le.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [hx.area_end_nonneg]

theorem integrableOn_density (L : FMWLightSheet B μ GN) :
    IntegrableOn (fun p : B × ℝ => L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2) L.region
      (μ.prod volume) :=
  (integrable_indicator_iff L.measurableSet_region).1 L.integrable_indicator_density

theorem section_integral_ae (L : FMWLightSheet B μ GN) :
    (fun x => ∫ t, L.region.indicator
      (fun p : B × ℝ => L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2) (x, t)) =ᵐ[μ]
      fun x => ∫ t in 0..L.affineLength x, L.entropyFlux x t * L.areaFactor x t := by
  filter_upwards [L.generator] with x hx
  rw [L.region_indicator_section, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hx.length_pos.le]

theorem integrable_generator_entropy (L : FMWLightSheet B μ GN) :
    Integrable (fun x => ∫ t in 0..L.affineLength x, L.entropyFlux x t * L.areaFactor x t) μ :=
  L.integrable_indicator_density.integral_prod_left.congr L.section_integral_ae

theorem entropy_eq_iterated (L : FMWLightSheet B μ GN) :
    L.entropy =
      ∫ x, (∫ t in 0..L.affineLength x, L.entropyFlux x t * L.areaFactor x t) ∂μ := by
  rw [entropy, ← integral_indicator L.measurableSet_region,
    integral_prod _ L.integrable_indicator_density]
  exact integral_congr_ae L.section_integral_ae

theorem integrable_final_area (L : FMWLightSheet B μ GN) :
    Integrable (fun x => L.areaFactor x (L.affineLength x)) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (L.areaFactor_measurable.comp
    (measurable_id.prodMk L.affineLength_measurable)).aestronglyMeasurable ?_
  filter_upwards [L.ae_generator_bounds] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2

theorem finalArea_nonneg (L : FMWLightSheet B μ GN) : 0 ≤ L.finalArea :=
  integral_nonneg_of_ae (L.ae_generator_bounds.mono fun _ hx => hx.1)

theorem finalArea_le_initialArea (L : FMWLightSheet B μ GN) : L.finalArea ≤ L.initialArea := by
  have h1 := integral_mono_ae L.integrable_final_area (integrable_const (1 : ℝ))
    (L.ae_generator_bounds.mono fun _ hx => hx.2)
  simpa [initialArea, finalArea] using h1

theorem entropy_le_area_difference (L : FMWLightSheet B μ GN) :
    L.entropy ≤ (L.initialArea - L.finalArea) / (4 * GN) := by
  have h1 : ∫ x, (1 - L.areaFactor x (L.affineLength x)) / (4 * GN) ∂μ =
      (L.initialArea - L.finalArea) / (4 * GN) := by
    rw [integral_div, integral_sub (integrable_const _) L.integrable_final_area]
    simp [initialArea, finalArea]
  rw [L.entropy_eq_iterated, ← h1]
  refine integral_mono_ae L.integrable_generator_entropy
    (((integrable_const _).sub L.integrable_final_area).div_const _) ?_
  filter_upwards [L.generator] with x hx
  exact hx.generator_entropy_le_area_difference

end FMWLightSheet

theorem classical_covariant_entropy_bound_of_FMW_flux_condition
    {B : Type*} [MeasurableSpace B] {μ : Measure B} [IsFiniteMeasure μ] {GN : ℝ} (hG : 0 < GN)
    (L : FMWLightSheet B μ GN) :
    IntegrableOn (fun p : B × ℝ => L.entropyFlux p.1 p.2 * L.areaFactor p.1 p.2) L.region
        (μ.prod volume) ∧
      L.entropy ≤ (L.initialArea - L.finalArea) / (4 * GN) ∧
      (L.initialArea - L.finalArea) / (4 * GN) ≤ L.initialArea / (4 * GN) := by
  refine ⟨L.integrableOn_density, L.entropy_le_area_difference,
    div_le_div_of_nonneg_right ?_ (by positivity)⟩
  linarith [L.finalArea_nonneg]

end PhysProof.Physics.Gravity.CovariantEntropyBound

namespace PhysProof.Physics.Gravity.CovariantEntropyBound
assert_no_sorry FMWLightSheet.entropy_eq_iterated
assert_pure_kernel FMWLightSheet.entropy_eq_iterated
assert_no_sorry classical_covariant_entropy_bound_of_FMW_flux_condition
assert_pure_kernel classical_covariant_entropy_bound_of_FMW_flux_condition
end PhysProof.Physics.Gravity.CovariantEntropyBound
