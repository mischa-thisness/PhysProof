import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.PoissonCount
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

/-! Finite spatial Poisson sampling — Sample a Poisson number `N` and, independently, a sequence of iid positions with law `μ`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysProof.Pregeometry.PoissonSpatial

variable {X : Type*} [MeasurableSpace X]

noncomputable def placementLaw (μ : Measure X) [IsProbabilityMeasure μ] : Measure (ℕ → X) :=
  Measure.infinitePi (fun _ : ℕ => μ)

instance placementLaw_isProbabilityMeasure (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (placementLaw μ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => μ)))

noncomputable def spatialLaw (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] :
    Measure (ℕ × (ℕ → X)) :=
  (poissonMeasure r).prod (placementLaw μ)

instance spatialLaw_isProbabilityMeasure (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (spatialLaw r μ) :=
  inferInstanceAs (IsProbabilityMeasure ((poissonMeasure r).prod (placementLaw μ)))

theorem positions_independent (μ : Measure X) [IsProbabilityMeasure μ] :
    iIndepFun (fun (i : ℕ) (x : ℕ → X) => x i) (placementLaw μ) :=
  iIndepFun_infinitePi (fun _ : ℕ => (measurable_id : Measurable (id : X → X)))

theorem count_independent_positions (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] :
    IndepFun (Prod.fst : ℕ × (ℕ → X) → ℕ) Prod.snd (spatialLaw r μ) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

theorem sample_size_law (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] :
    Measure.map Prod.fst (spatialLaw r μ) = poissonMeasure r := by
  simp [spatialLaw, Measure.map_fst_prod]

noncomputable def countIn (A : Set X) (ω : ℕ × (ℕ → X)) : ℝ :=
  ∑ i ∈ Finset.range ω.1, A.indicator (fun _ => (1 : ℝ)) (ω.2 i)

omit [MeasurableSpace X] in
theorem countIn_eq_card (A : Set X) [DecidablePred (· ∈ A)] (ω : ℕ × (ℕ → X)) :
    countIn A ω = ((Finset.range ω.1).filter (fun i => ω.2 i ∈ A)).card := by
  classical
  simp [countIn, Set.indicator, Finset.sum_boole]

omit [MeasurableSpace X] in
theorem countIn_nonneg (A : Set X) (ω : ℕ × (ℕ → X)) : 0 ≤ countIn A ω := by
  classical
  rw [countIn_eq_card]
  positivity

omit [MeasurableSpace X] in
theorem countIn_le (A : Set X) (ω : ℕ × (ℕ → X)) : countIn A ω ≤ (ω.1 : ℝ) := by
  classical
  rw [countIn_eq_card]
  exact_mod_cast (Finset.card_filter_le (Finset.range ω.1) (fun i => ω.2 i ∈ A)).trans_eq
    (Finset.card_range ω.1)

omit [MeasurableSpace X] in
theorem countIn_empty (ω : ℕ × (ℕ → X)) : countIn ∅ ω = 0 := by
  simp [countIn]

omit [MeasurableSpace X] in
theorem countIn_univ (ω : ℕ × (ℕ → X)) : countIn Set.univ ω = (ω.1 : ℝ) := by
  simp [countIn]

theorem countIn_measurable (A : Set X) (hA : MeasurableSet A) : Measurable (countIn A) := by
  apply measurable_from_prod_countable_right
  intro n
  exact Finset.measurable_sum (Finset.range n) fun i _ =>
    (measurable_const.indicator hA).comp (measurable_pi_apply i)

theorem countIn_integrable (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) : Integrable (countIn A) (spatialLaw r μ) := by
  apply ((PoissonCount.integrable_count r).comp_fst (placementLaw μ)).mono_nonneg
    (countIn_measurable A hA).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (countIn_nonneg A)
  · exact Filter.Eventually.of_forall (countIn_le A)

theorem position_indicator_integrable (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (i : ℕ) :
    Integrable (fun x : ℕ → X => A.indicator (fun _ => (1 : ℝ)) (x i)) (placementLaw μ) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).integrable_comp_of_integrable
    ((integrable_const (1 : ℝ)).indicator hA)

theorem expected_position_indicator (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (i : ℕ) :
    (∫ x : ℕ → X, A.indicator (fun _ => (1 : ℝ)) (x i) ∂placementLaw μ) = μ.real A := by
  rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply i)
    (measurable_const.indicator hA).stronglyMeasurable]
  rw [placementLaw, Measure.infinitePi_map_eval]
  exact integral_indicator_one hA

theorem expected_count_fixed_size (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (n : ℕ) :
    (∫ x : ℕ → X, countIn A (n, x) ∂placementLaw μ) = (n : ℝ) * μ.real A := by
  simp only [countIn]
  rw [integral_finsetSum _ (fun i _ => position_indicator_integrable μ A hA i)]
  simp [expected_position_indicator μ A hA]

theorem expected_count (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) :
    (∫ ω, countIn A ω ∂spatialLaw r μ) = (r : ℝ) * μ.real A := by
  rw [spatialLaw, integral_prod _ (countIn_integrable r μ A hA)]
  simp_rw [expected_count_fixed_size μ A hA]
  rw [integral_mul_const, PoissonCount.integral_count]

theorem expected_count_pos {r : ℝ≥0} (hr : 0 < r) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (hpos : 0 < μ.real A) :
    0 < ∫ ω, countIn A ω ∂spatialLaw r μ := by
  rw [expected_count r μ A hA]
  exact mul_pos (by exact_mod_cast hr) hpos

noncomputable def finiteVolumeLaw (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] : Measure (ℕ × (ℕ → X)) :=
  spatialLaw (density * (volume Set.univ).toNNReal) ((volume Set.univ)⁻¹ • volume)

instance finiteVolumeLaw_isProbabilityMeasure (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] :
    IsProbabilityMeasure (finiteVolumeLaw density volume) :=
  inferInstanceAs (IsProbabilityMeasure
    (spatialLaw (density * (volume Set.univ).toNNReal) ((volume Set.univ)⁻¹ • volume)))

theorem finiteVolume_count_integrable (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] (A : Set X) (hA : MeasurableSet A) :
    Integrable (countIn A) (finiteVolumeLaw density volume) :=
  countIn_integrable _ _ A hA

theorem expected_count_volume (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] (A : Set X) (hA : MeasurableSet A) :
    (∫ ω, countIn A ω ∂finiteVolumeLaw density volume) = (density : ℝ) * volume.real A := by
  rw [finiteVolumeLaw, expected_count _ _ A hA]
  simp only [NNReal.coe_mul, measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
  change (density : ℝ) * volume.real Set.univ *
    ((volume.real Set.univ)⁻¹ * volume.real A) = (density : ℝ) * volume.real A
  have hv : volume.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  field_simp [hv]

example (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ ω, countIn Set.univ ω ∂spatialLaw 2 μ) = 2 := by
  simpa using expected_count 2 μ Set.univ MeasurableSet.univ

assert_no_sorry expected_count
assert_pure_kernel positions_independent
assert_pure_kernel count_independent_positions
assert_pure_kernel sample_size_law
assert_pure_kernel countIn_eq_card
assert_pure_kernel countIn_integrable
assert_pure_kernel expected_count
assert_pure_kernel expected_count_pos
assert_pure_kernel finiteVolume_count_integrable
assert_pure_kernel expected_count_volume

end PhysProof.Pregeometry.PoissonSpatial
