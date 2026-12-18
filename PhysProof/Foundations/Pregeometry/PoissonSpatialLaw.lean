import PhysProof.Foundations.Pregeometry.PoissonSpatial
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The full regional law of finite spatial Poisson sampling — For the existing construction `spatialLaw r μ`, counting the retained positions in a measurable region `A` has Poisson. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysProof.Pregeometry.PoissonSpatial

theorem integrable_poisson_power (r : ℝ≥0) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Integrable (fun n : ℕ => z ^ n) (poissonMeasure r) := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_of_countable (fun n : ℕ => z ^ n)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun n => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz

theorem integral_poisson_power (r : ℝ≥0) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫ n : ℕ, z ^ n ∂poissonMeasure r) =
      Complex.exp ((r : ℂ) * (z - 1)) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).mul_left
    (Complex.exp (-(r : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at hs
  have he : -(r : ℂ) + (r : ℂ) * z = (r : ℂ) * (z - 1) := by ring
  rw [he] at hs
  apply (hasSum_integral_poissonMeasure (integrable_poisson_power r z hz)).unique
  apply hs.congr_fun
  intro n
  change ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial : ℝ) : ℂ) * z ^ n = _
  simp only [Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_pow]
  ring

theorem integrable_regional_character {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ) (hf : Measurable f) (t : ℝ) :
    Integrable (fun ω => Complex.exp ((t : ℂ) * (f ω : ℂ) * Complex.I)) P := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun ω => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

variable {X : Type*} [MeasurableSpace X]

theorem charFun_region_indicator (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (t : ℝ) :
    charFun (μ.map (A.indicator (fun _ => (1 : ℝ)))) t =
      1 + (μ.real A : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - 1) := by
  rw [charFun_apply_real, integral_map_of_stronglyMeasurable
    (measurable_const.indicator hA) (by fun_prop)]
  change (∫ x, Complex.exp ((t : ℂ) *
    ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * Complex.I) ∂μ) = _
  have he (x : X) :
      Complex.exp ((t : ℂ) * ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * Complex.I) =
        1 + A.indicator (fun _ => Complex.exp ((t : ℂ) * Complex.I) - 1) x := by
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  simp_rw [he]
  rw [integral_add (integrable_const (1 : ℂ)) ((integrable_const _).indicator hA)]
  simp only [integral_indicator_const _ hA, integral_const, probReal_univ,
    one_smul, add_right_inj]
  rfl

theorem charFun_position_indicator (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (i : ℕ) (t : ℝ) :
    charFun ((placementLaw μ).map
      (fun x : ℕ → X => A.indicator (fun _ => (1 : ℝ)) (x i))) t =
      1 + (μ.real A : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - 1) := by
  rw [← Function.comp_def, ← Measure.map_map (measurable_const.indicator hA)
    (measurable_pi_apply i)]
  rw [show (placementLaw μ).map (fun x : ℕ → X => x i) = μ from
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).map_eq]
  exact charFun_region_indicator μ A hA t

theorem charFun_count_fixed_size (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (n : ℕ) (t : ℝ) :
    charFun ((placementLaw μ).map (fun x : ℕ → X => countIn A (n, x))) t =
      (1 + (μ.real A : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - 1)) ^ n := by
  have hi : iIndepFun
      (fun (i : ℕ) (x : ℕ → X) => A.indicator (fun _ => (1 : ℝ)) (x i))
      (placementLaw μ) :=
    iIndepFun_infinitePi (fun _ : ℕ => measurable_const.indicator hA)
  have hm (i : ℕ) : Measurable
      (fun x : ℕ → X => A.indicator (fun _ => (1 : ℝ)) (x i)) :=
    (measurable_const.indicator hA).comp (measurable_pi_apply i)
  change charFun ((placementLaw μ).map (fun x : ℕ → X =>
    ∑ i ∈ Finset.range n, A.indicator (fun _ => (1 : ℝ)) (x i))) t = _
  rw [(hi.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (hm i).aemeasurable)]
  simp [charFun_position_indicator μ A hA]

theorem charFun_countIn (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (t : ℝ) :
    charFun ((spatialLaw r μ).map (countIn A)) t =
      Complex.exp ((r : ℂ) * (μ.real A : ℂ) *
        (Complex.exp ((t : ℂ) * Complex.I) - 1)) := by
  have hint := integrable_regional_character (spatialLaw r μ)
    (countIn A) (countIn_measurable A hA) t
  rw [charFun_apply_real, integral_map_of_stronglyMeasurable
    (countIn_measurable A hA) (by fun_prop), spatialLaw, integral_prod _ hint]
  have hfixed (n : ℕ) :
      (∫ x : ℕ → X, Complex.exp ((t : ℂ) * (countIn A (n, x) : ℂ) * Complex.I)
        ∂placementLaw μ) =
      (1 + (μ.real A : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - 1)) ^ n := by
    have hmeas : Measurable (fun x : ℕ → X => countIn A (n, x)) :=
      (countIn_measurable A hA).comp (measurable_const.prodMk measurable_id)
    rw [← charFun_count_fixed_size μ A hA n t, charFun_apply_real,
      integral_map_of_stronglyMeasurable hmeas (by fun_prop)]
  simp_rw [hfixed]
  rw [integral_poisson_power]
  · congr 1
    ring
  · rw [← charFun_region_indicator μ A hA t]
    exact norm_charFun_le_one t

theorem charFun_poisson_count (r : ℝ≥0) (t : ℝ) :
    charFun ((poissonMeasure r).map (fun n : ℕ => (n : ℝ))) t =
      Complex.exp ((r : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - 1)) := by
  rw [charFun_apply_real, integral_map_of_stronglyMeasurable
    (measurable_of_countable (fun n : ℕ => (n : ℝ))) (by fun_prop)]
  have he (n : ℕ) : Complex.exp ((t : ℂ) * ((n : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) ^ n := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [he]
  exact integral_poisson_power r _ (by simp [Complex.norm_exp_ofReal_mul_I])

theorem countIn_law (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) :
    (spatialLaw r μ).map (countIn A) =
      (poissonMeasure (r * (μ A).toNNReal)).map (fun n : ℕ => (n : ℝ)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_countIn r μ A hA, charFun_poisson_count]
  congr 1
  simp only [NNReal.coe_mul, Complex.ofReal_mul, measureReal_def, ENNReal.toReal]

noncomputable def fairBooleanPlacement : Measure Bool :=
  (PMF.ofFintype (fun _ : Bool => (1 / 2 : ℝ≥0∞))
    (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)).toMeasure

instance fairBooleanPlacement_isProbabilityMeasure : IsProbabilityMeasure fairBooleanPlacement :=
  inferInstanceAs (IsProbabilityMeasure (PMF.ofFintype (fun _ : Bool => (1 / 2 : ℝ≥0∞))
    (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)).toMeasure)

theorem fairBooleanPlacement_true : fairBooleanPlacement {true} = (1 / 2 : ℝ≥0∞) := by
  rw [fairBooleanPlacement, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
  simp [PMF.ofFintype_apply]

theorem fairBoolean_count_law :
    (spatialLaw 2 fairBooleanPlacement).map (countIn {true}) =
      (poissonMeasure 1).map (fun n : ℕ => (n : ℝ)) := by
  rw [countIn_law 2 fairBooleanPlacement {true} (measurableSet_singleton true),
    fairBooleanPlacement_true]
  norm_num [ENNReal.toNNReal_ofNat]

example (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] :
    (spatialLaw r μ).map (countIn Set.univ) =
      (poissonMeasure r).map (fun n : ℕ => (n : ℝ)) := by
  simpa using countIn_law r μ Set.univ MeasurableSet.univ

assert_pure_kernel integrable_poisson_power
assert_pure_kernel integral_poisson_power
assert_pure_kernel integrable_regional_character
assert_pure_kernel charFun_count_fixed_size
assert_pure_kernel charFun_countIn
assert_pure_kernel charFun_poisson_count
assert_pure_kernel countIn_law
assert_pure_kernel fairBoolean_count_law

end PhysProof.Pregeometry.PoissonSpatial
