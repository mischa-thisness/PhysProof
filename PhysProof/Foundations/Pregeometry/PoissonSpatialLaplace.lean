import PhysProof.Foundations.Pregeometry.PoissonSpatialCountingMeasure
import Mathlib.Probability.Independence.Integration

/-! Laplace functional of the constructed finite counting measure — Establishes that for every measurable nonnegative real mark `f`, the actual random measure has Laplace functional. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysProof.Pregeometry.PoissonSpatial

variable {X : Type*} [MeasurableSpace X]

theorem sampleCountingMeasure_integrable (f : X → ℝ) (hf : Measurable f)
    (ω : ℕ × (ℕ → X)) : Integrable f (sampleCountingMeasure ω) := by
  apply integrable_finsetSum_measure.2
  intro i _
  exact integrable_dirac' hf.stronglyMeasurable (by finiteness)

theorem sampleCountingMeasure_integral (f : X → ℝ) (hf : Measurable f)
    (ω : ℕ × (ℕ → X)) :
    (∫ x, f x ∂sampleCountingMeasure ω) = ∑ i ∈ Finset.range ω.1, f (ω.2 i) := by
  rw [sampleCountingMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl (fun i _ => integral_dirac' f _ hf.stronglyMeasurable)
  · intro i _
    exact integrable_dirac' hf.stronglyMeasurable (by finiteness)

theorem finiteMeasure_integral_measurable (f : X → ℝ) (hf : Measurable f)
    (hpos : ∀ x, 0 ≤ f x) :
    Measurable (fun ν : FiniteMeasure X => ∫ x, f x ∂(ν : Measure X)) := by
  have hm : Measurable (fun ν : FiniteMeasure X =>
      (∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure X)).toReal) :=
    ((Measure.measurable_lintegral hf.ennreal_ofReal).comp
      measurable_subtype_coe).ennreal_toReal
  convert hm using 1
  funext ν
  exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpos)
    hf.aestronglyMeasurable

noncomputable def laplaceObservable (f : X → ℝ) (ν : FiniteMeasure X) : ℝ :=
  Real.exp (-(∫ x, f x ∂(ν : Measure X)))

theorem laplaceObservable_of_not_integrable (f : X → ℝ) (ν : FiniteMeasure X)
    (h : ¬ Integrable f (ν : Measure X)) : laplaceObservable f ν = 1 := by
  simp [laplaceObservable, integral_undef h]

theorem laplaceObservable_measurable (f : X → ℝ) (hf : Measurable f)
    (hpos : ∀ x, 0 ≤ f x) : Measurable (laplaceObservable f) :=
  (finiteMeasure_integral_measurable f hf hpos).neg.exp

theorem laplaceObservable_bounds (f : X → ℝ) (hpos : ∀ x, 0 ≤ f x)
    (ν : FiniteMeasure X) : 0 < laplaceObservable f ν ∧ laplaceObservable f ν ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (integral_nonneg hpos)

theorem laplaceObservable_integrable (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) :
    Integrable (laplaceObservable f) (countingMeasureLaw r μ) := by
  apply (integrable_const (1 : ℝ)).mono'
    (laplaceObservable_measurable f hf hpos).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ν => by
    rw [Real.norm_eq_abs, abs_of_pos (laplaceObservable_bounds f hpos ν).1]
    exact (laplaceObservable_bounds f hpos ν).2

theorem sampleLaplace_integrable (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) :
    Integrable (fun ω => laplaceObservable f (sampleFiniteMeasure ω)) (spatialLaw r μ) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((laplaceObservable_measurable f hf hpos).comp
      sampleFiniteMeasure_measurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    change ‖laplaceObservable f (sampleFiniteMeasure ω)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (laplaceObservable_bounds f hpos _).1]
    exact (laplaceObservable_bounds f hpos _).2

theorem exponentialMark_integrable (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) :
    Integrable (fun x => Real.exp (-f x)) μ := by
  apply (integrable_const (1 : ℝ)).mono' hf.neg.exp.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hpos x))

theorem exponentialMark_mean_bounds (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) :
    0 ≤ (∫ x, Real.exp (-f x) ∂μ) ∧ (∫ x, Real.exp (-f x) ∂μ) ≤ 1 := by
  constructor
  · exact integral_nonneg (fun x => (Real.exp_pos _).le)
  · calc
      (∫ x, Real.exp (-f x) ∂μ) ≤ ∫ _ : X, (1 : ℝ) ∂μ :=
        integral_mono (exponentialMark_integrable μ f hf hpos) (integrable_const _)
          (fun x => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hpos x)))
      _ = 1 := by simp

theorem sampleLaplace_fixed_size (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) (n : ℕ) :
    (∫ x : ℕ → X, laplaceObservable f (sampleFiniteMeasure (n, x)) ∂placementLaw μ) =
      (∫ x, Real.exp (-f x) ∂μ) ^ n := by
  have hm : Measurable (fun x => Real.exp (-f x)) := hf.neg.exp
  have hi : iIndepFun (fun (i : ℕ) (x : ℕ → X) => Real.exp (-f (x i)))
      (placementLaw μ) := iIndepFun_infinitePi (fun _ => hm)
  have hcoord (i : ℕ) :
      (∫ x : ℕ → X, Real.exp (-f (x i)) ∂placementLaw μ) =
        ∫ x, Real.exp (-f x) ∂μ := by
    rw [← integral_map_of_stronglyMeasurable
      (φ := fun x : ℕ → X => x i) (f := fun x : X => Real.exp (-f x))
      (measurable_pi_apply i) hm.stronglyMeasurable]
    rw [placementLaw, Measure.infinitePi_map_eval]
  have hcoord_integrable (i : ℕ) :
      Integrable (fun x : ℕ → X => Real.exp (-f (x i))) (placementLaw μ) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).integrable_comp_of_integrable
      (exponentialMark_integrable μ f hf hpos)
  have hprod (x : ℕ → X) : laplaceObservable f (sampleFiniteMeasure (n, x)) =
      ∏ i : Fin n, Real.exp (-f (x i)) := by
    change Real.exp (-(∫ y, f y ∂sampleCountingMeasure (n, x))) = _
    rw [sampleCountingMeasure_integral f hf, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact (Fin.prod_univ_eq_prod_range _ n).symm
  simp_rw [hprod]
  rw [(hi.precomp Fin.val_injective).integral_fun_prod_eq_prod_integral
    (fun i => (hcoord_integrable i).aestronglyMeasurable)]
  simp [hcoord]

theorem integral_poisson_real_power (r : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ n : ℕ, a ^ n ∂poissonMeasure r) = Real.exp ((r : ℝ) * (a - 1)) := by
  have hz : ‖(a : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, abs_of_nonneg ha] using ha1
  have hi : (∫ n : ℕ, ((a : ℂ) ^ n).re ∂poissonMeasure r) =
      (∫ n : ℕ, (a : ℂ) ^ n ∂poissonMeasure r).re :=
    integral_re (integrable_poisson_power r (a : ℂ) hz)
  rw [integral_poisson_power r (a : ℂ) hz] at hi
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp] using hi

theorem countingMeasureLaw_laplace (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) :
    (∫ ν : FiniteMeasure X, Real.exp (-(∫ x, f x ∂(ν : Measure X)))
      ∂countingMeasureLaw r μ) =
      Real.exp ((r : ℝ) * ((∫ x, Real.exp (-f x) ∂μ) - 1)) := by
  change (∫ ν, laplaceObservable f ν ∂countingMeasureLaw r μ) = _
  rw [countingMeasureLaw, integral_map sampleFiniteMeasure_measurable.aemeasurable
    (laplaceObservable_measurable f hf hpos).aestronglyMeasurable]
  rw [spatialLaw, integral_prod _ (sampleLaplace_integrable r μ f hf hpos)]
  simp_rw [sampleLaplace_fixed_size μ f hf hpos]
  exact integral_poisson_real_power r _ (exponentialMark_mean_bounds μ f hf hpos).1
    (exponentialMark_mean_bounds μ f hf hpos).2

theorem countingMeasureLaw_laplace_bounds
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) :
    0 < (∫ ν, laplaceObservable f ν ∂countingMeasureLaw r μ) ∧
      (∫ ν, laplaceObservable f ν ∂countingMeasureLaw r μ) ≤ 1 := by
  simp only [laplaceObservable]
  rw [countingMeasureLaw_laplace r μ f hf hpos]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos r.property
      (sub_nonpos.mpr (exponentialMark_mean_bounds μ f hf hpos).2))⟩

theorem countingMeasureLaw_laplace_const_strict
    (r : ℝ≥0) (hr : 0 < r) (μ : Measure X) [IsProbabilityMeasure μ]
    (c : ℝ) (hc : 0 < c) :
    0 < (∫ ν : FiniteMeasure X, laplaceObservable (fun _ => c) ν ∂countingMeasureLaw r μ) ∧
      (∫ ν : FiniteMeasure X, laplaceObservable (fun _ => c) ν ∂countingMeasureLaw r μ) < 1 := by
  simp only [laplaceObservable]
  rw [countingMeasureLaw_laplace r μ (fun _ => c) measurable_const (fun _ => hc.le)]
  simp only [integral_const, probReal_univ, one_smul]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (by exact_mod_cast hr)
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))))⟩

example :
    0 < (∫ ν : FiniteMeasure Bool, laplaceObservable (fun _ => 1) ν
      ∂countingMeasureLaw 2 fairBooleanPlacement) ∧
    (∫ ν : FiniteMeasure Bool, laplaceObservable (fun _ => 1) ν
      ∂countingMeasureLaw 2 fairBooleanPlacement) < 1 :=
  countingMeasureLaw_laplace_const_strict 2 (by norm_num) fairBooleanPlacement 1 (by norm_num)

assert_pure_kernel sampleCountingMeasure_integrable
assert_pure_kernel sampleCountingMeasure_integral
assert_pure_kernel finiteMeasure_integral_measurable
assert_pure_kernel laplaceObservable_integrable
assert_pure_kernel sampleLaplace_integrable
assert_pure_kernel sampleLaplace_fixed_size
assert_pure_kernel integral_poisson_real_power
assert_pure_kernel countingMeasureLaw_laplace
assert_pure_kernel countingMeasureLaw_laplace_bounds
assert_pure_kernel countingMeasureLaw_laplace_const_strict

end PhysProof.Pregeometry.PoissonSpatial
