import PhysProof.Foundations.Pregeometry.PoissonSpatialFiniteIndependence
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! A random finite counting measure from the spatial Poisson sample — Every sample defines the sum of Dirac measures at its retained positions. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysProof.Pregeometry.PoissonSpatial

variable {X : Type*} [MeasurableSpace X]

noncomputable def sampleCountingMeasure (ω : ℕ × (ℕ → X)) : Measure X :=
  ∑ i ∈ Finset.range ω.1, Measure.dirac (ω.2 i)

instance sampleCountingMeasure_isFiniteMeasure (ω : ℕ × (ℕ → X)) :
    IsFiniteMeasure (sampleCountingMeasure ω) := by
  unfold sampleCountingMeasure
  infer_instance

noncomputable def sampleFiniteMeasure (ω : ℕ × (ℕ → X)) : FiniteMeasure X :=
  ⟨sampleCountingMeasure ω, inferInstance⟩

theorem sampleCountingMeasure_total_mass (ω : ℕ × (ℕ → X)) :
    sampleCountingMeasure ω Set.univ = (ω.1 : ℝ≥0∞) := by
  simp [sampleCountingMeasure, Measure.finsetSum_apply]

theorem sampleCountingMeasure_eval (ω : ℕ × (ℕ → X))
    (A : Set X) (hA : MeasurableSet A) :
    (sampleCountingMeasure ω).real A = countIn A ω := by
  classical
  rw [measureReal_def, sampleCountingMeasure, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun i _ => measure_ne_top (Measure.dirac (ω.2 i)) A)]
  unfold countIn
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply' _ hA]
  by_cases hi : ω.2 i ∈ A <;> simp [Set.indicator, hi]

theorem sampleFiniteMeasure_total_mass (ω : ℕ × (ℕ → X)) :
    (sampleFiniteMeasure ω : Measure X) Set.univ = (ω.1 : ℝ≥0∞) :=
  sampleCountingMeasure_total_mass ω

theorem sampleFiniteMeasure_eval (ω : ℕ × (ℕ → X))
    (A : Set X) (hA : MeasurableSet A) :
    (sampleFiniteMeasure ω : Measure X).real A = countIn A ω :=
  sampleCountingMeasure_eval ω A hA

theorem sampleCountingMeasure_measurable :
    Measurable (sampleCountingMeasure : ℕ × (ℕ → X) → Measure X) := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun x : ℕ → X => ∑ i ∈ Finset.range n, Measure.dirac (x i))
  exact Finset.measurable_fun_sum _
    (fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i))

theorem sampleFiniteMeasure_measurable :
    Measurable (sampleFiniteMeasure : ℕ × (ℕ → X) → FiniteMeasure X) :=
  sampleCountingMeasure_measurable.subtype_mk

theorem finiteMeasure_eval_measurable (A : Set X) (hA : MeasurableSet A) :
    Measurable (fun ν : FiniteMeasure X => (ν : Measure X).real A) :=
  ((Measure.measurable_coe hA).comp measurable_subtype_coe).ennreal_toReal

noncomputable def countingMeasureLaw (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] :
    Measure (FiniteMeasure X) :=
  (spatialLaw r μ).map sampleFiniteMeasure

instance countingMeasureLaw_isProbabilityMeasure
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (countingMeasureLaw r μ) :=
  inferInstanceAs (IsProbabilityMeasure ((spatialLaw r μ).map sampleFiniteMeasure))

theorem countingMeasure_region_law
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) :
    (countingMeasureLaw r μ).map (fun ν : FiniteMeasure X => (ν : Measure X).real A) =
      (poissonMeasure (r * (μ A).toNNReal)).map (fun n : ℕ => (n : ℝ)) := by
  rw [countingMeasureLaw, Measure.map_map (finiteMeasure_eval_measurable A hA)
    sampleFiniteMeasure_measurable]
  simpa only [Function.comp_def, sampleFiniteMeasure_eval _ A hA] using countIn_law r μ A hA

theorem countingMeasure_family_law {ι : Type*} [Fintype ι]
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    (countingMeasureLaw r μ).map (fun (ν : FiniteMeasure X) i => (ν : Measure X).real (A i)) =
      Measure.pi (fun i => (poissonMeasure (r * (μ (A i)).toNNReal)).map
        (fun n : ℕ => (n : ℝ))) := by
  rw [countingMeasureLaw, Measure.map_map
    (Measurable.of_eval (fun i => finiteMeasure_eval_measurable (A i) (hA i)))
    sampleFiniteMeasure_measurable]
  simpa only [Function.comp_def, sampleFiniteMeasure_eval _ _ (hA _)] using
    countIn_family_law_of_pairwise_disjoint r μ A hA hdisj

theorem countingMeasure_iIndepFun {ι : Type*} [Finite ι]
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    iIndepFun (fun i (ν : FiniteMeasure X) => (ν : Measure X).real (A i))
      (countingMeasureLaw r μ) := by
  classical
  letI := Fintype.ofFinite ι
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (finiteMeasure_eval_measurable (A i) (hA i)).aemeasurable)).2
  rw [countingMeasure_family_law r μ A hA hdisj]
  simp only [countingMeasure_region_law r μ _ (hA _)]

theorem uniformThree_countingMeasure_law :
    (countingMeasureLaw 3 uniformThreePlacement).map
      (fun ν : FiniteMeasure (Fin 3) => fun i : Fin 3 => (ν : Measure (Fin 3)).real {i}) =
      Measure.pi (fun _ : Fin 3 => (poissonMeasure 1).map (fun n : ℕ => (n : ℝ))) := by
  rw [countingMeasure_family_law 3 uniformThreePlacement (fun i : Fin 3 => {i})
    (fun i => measurableSet_singleton i) (by intro i j hij; simpa using hij)]
  simp [uniformThreePlacement_singleton, ENNReal.toNNReal_ofNat]

theorem uniformThree_countingMeasure_all_one_pos :
    0 < ((countingMeasureLaw 3 uniformThreePlacement).map
      (fun ν : FiniteMeasure (Fin 3) => fun i : Fin 3 => (ν : Measure (Fin 3)).real {i})).real
        {fun _ : Fin 3 => (1 : ℝ)} := by
  rw [uniformThree_countingMeasure_law, ← uniformThree_counts_law]
  exact uniformThree_all_one_pos

example (x : X) : sampleCountingMeasure (2, fun _ => x) = (2 : ℕ) • Measure.dirac x := by
  simp [sampleCountingMeasure]

assert_pure_kernel sampleCountingMeasure_eval
assert_pure_kernel sampleCountingMeasure_total_mass
assert_pure_kernel sampleFiniteMeasure_measurable
assert_pure_kernel countingMeasure_region_law
assert_pure_kernel countingMeasure_family_law
assert_pure_kernel countingMeasure_iIndepFun
assert_pure_kernel uniformThree_countingMeasure_all_one_pos

end PhysProof.Pregeometry.PoissonSpatial
