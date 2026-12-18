import PhysProof.Foundations.Pregeometry.PoissonSpatialIndependence
import Mathlib.Probability.Distributions.Uniform

/-! Mutual independence of finite spatial Poisson counts — Establishes that for every finite family of pairwise-disjoint measurable regions. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysProof.Pregeometry.PoissonSpatial

variable {ι : Type*} [Fintype ι]

theorem norm_charFunDual_finite_le_one (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (L : StrongDual ℝ (ι → ℝ)) : ‖charFunDual ν L‖ ≤ 1 := by
  rw [charFunDual_eq_charFun_map_one]
  exact norm_charFun_le_one 1

variable {X : Type*} [MeasurableSpace X]

theorem charFunDual_disjoint_indicator_family [DecidableEq ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (μ.map (fun x i => (A i).indicator (fun _ => (1 : ℝ)) x)) L =
      1 + ∑ i, (μ.real (A i) : ℂ) *
        (Complex.exp ((L (Pi.single i 1) : ℂ) * Complex.I) - 1) := by
  have hm : Measurable (fun x i => (A i).indicator (fun _ => (1 : ℝ)) x) :=
    Measurable.of_eval (fun i => measurable_const.indicator (hA i))
  rw [charFunDual_apply, integral_map_of_stronglyMeasurable hm (by fun_prop)]
  have he (x : X) :
      Complex.exp ((L (fun i => (A i).indicator (fun _ => (1 : ℝ)) x) : ℂ) * Complex.I) =
      1 + ∑ i, (A i).indicator
        (fun _ => Complex.exp ((L (Pi.single i 1) : ℂ) * Complex.I) - 1) x := by
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i, hi⟩ := hx
      have hn (j : ι) (hji : j ≠ i) : x ∉ A j :=
        Set.disjoint_left.1 (hdisj hji.symm) hi
      have hv : (fun j => (A j).indicator (fun _ => (1 : ℝ)) x) = Pi.single i 1 := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [hi]
        · simp [hn j hji, hji]
      rw [hv, Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        exact Set.indicator_of_notMem (hn j hji) _
      · intro hi'
        exact (hi' (Finset.mem_univ i)).elim
    · have hn (i : ι) : x ∉ A i := fun hi => hx ⟨i, hi⟩
      have hv : (fun i => (A i).indicator (fun _ => (1 : ℝ)) x) = 0 := by
        funext i
        simp [hn i]
      rw [hv]
      simp [hn]
  simp_rw [he]
  have hint (i : ι) : Integrable ((A i).indicator
      (fun _ => Complex.exp ((L (Pi.single i 1) : ℂ) * Complex.I) - 1)) μ :=
    (integrable_const _).indicator (hA i)
  rw [integral_add (integrable_const (1 : ℂ)) (integrable_finsetSum _ (fun i _ => hint i)),
    integral_finsetSum _ (fun i _ => hint i)]
  simp only [integral_indicator_const _ (hA _), integral_const, probReal_univ, one_smul]
  rfl

theorem charFunDual_count_family_fixed_size
    (μ : Measure X) [IsProbabilityMeasure μ] (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual ((placementLaw μ).map
      (fun x : ℕ → X => fun i => countIn (A i) (n, x))) L =
      charFunDual (μ.map (fun x i => (A i).indicator (fun _ => (1 : ℝ)) x)) L ^ n := by
  let mark : X → ι → ℝ := fun x i => (A i).indicator (fun _ => (1 : ℝ)) x
  have hm : Measurable mark :=
    Measurable.of_eval (fun i => measurable_const.indicator (hA i))
  have hi : iIndepFun (fun (j : ℕ) (x : ℕ → X) => mark (x j)) (placementLaw μ) :=
    iIndepFun_infinitePi (fun _ : ℕ => hm)
  have hcoordmeas (j : ℕ) : Measurable (fun x : ℕ → X => mark (x j)) :=
    hm.comp (measurable_pi_apply j)
  have hvectors : (fun x : ℕ → X => fun i => countIn (A i) (n, x)) =
      fun x => ∑ j ∈ Finset.range n, mark (x j) := by
    funext x i
    simp [countIn, mark, Finset.sum_apply]
  rw [hvectors, (hi.restrict (Finset.range n)).charFunDual_map_fun_finsetSum_eq_prod
    (fun j _ => (hcoordmeas j).aemeasurable)]
  have hcoord (j : ℕ) :
      (placementLaw μ).map (fun x : ℕ → X => mark (x j)) = μ.map mark := by
    rw [← Function.comp_def, ← Measure.map_map hm (measurable_pi_apply j)]
    rw [show (placementLaw μ).map (fun x : ℕ → X => x j) = μ from
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).map_eq]
  simp [hcoord, mark]

theorem charFunDual_countIn_family [DecidableEq ι]
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual ((spatialLaw r μ).map (fun ω i => countIn (A i) ω)) L =
      Complex.exp (∑ i, (r : ℂ) * (μ.real (A i) : ℂ) *
        (Complex.exp ((L (Pi.single i 1) : ℂ) * Complex.I) - 1)) := by
  have hm : Measurable (fun ω i => countIn (A i) ω) :=
    Measurable.of_eval (fun i => countIn_measurable (A i) (hA i))
  have hint := integrable_regional_character (spatialLaw r μ)
    (fun ω => L (fun i => countIn (A i) ω)) (L.measurable.comp hm) 1
  simp only [Complex.ofReal_one, one_mul] at hint
  rw [charFunDual_apply, integral_map_of_stronglyMeasurable hm (by fun_prop),
    spatialLaw, integral_prod _ hint]
  have hfixed (n : ℕ) :
      (∫ x : ℕ → X, Complex.exp ((L (fun i => countIn (A i) (n, x)) : ℂ) *
        Complex.I) ∂placementLaw μ) =
      charFunDual (μ.map (fun x i => (A i).indicator (fun _ => (1 : ℝ)) x)) L ^ n := by
    have hmeas : Measurable (fun x : ℕ → X => fun i => countIn (A i) (n, x)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [← charFunDual_count_family_fixed_size μ A hA n L, charFunDual_apply,
      integral_map_of_stronglyMeasurable hmeas (by fun_prop)]
  simp_rw [hfixed]
  rw [integral_poisson_power r _ (norm_charFunDual_finite_le_one _ L),
    charFunDual_disjoint_indicator_family μ A hA hdisj L]
  congr 1
  simp only [add_sub_cancel_left, Finset.mul_sum, mul_assoc]

omit [Fintype ι] in
theorem countIn_iIndepFun_of_pairwise_disjoint [Finite ι]
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    iIndepFun (fun i => countIn (A i)) (spatialLaw r μ) := by
  classical
  letI := Fintype.ofFinite ι
  apply (iIndepFun_iff_charFunDual_pi
    (fun i => (countIn_measurable (A i) (hA i)).aemeasurable)).2
  intro L
  rw [charFunDual_countIn_family r μ A hA hdisj L, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [charFunDual_real_eq_charFun, charFun_countIn r μ (A i) (hA i)]
  rfl

theorem countIn_family_law_of_pairwise_disjoint
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    (spatialLaw r μ).map (fun ω i => countIn (A i) ω) =
      Measure.pi (fun i => (poissonMeasure (r * (μ (A i)).toNNReal)).map
        (fun n : ℕ => (n : ℝ))) := by
  have hind := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (countIn_measurable (A i) (hA i)).aemeasurable)).1
      (countIn_iIndepFun_of_pairwise_disjoint r μ A hA hdisj)
  simpa only [countIn_law r μ _ (hA _)] using hind

noncomputable def uniformThreePlacement : Measure (Fin 3) :=
  (PMF.ofFintype (fun _ : Fin 3 => (1 / 3 : ℝ≥0∞)) (by simp [ENNReal.mul_inv_cancel])).toMeasure

instance uniformThreePlacement_isProbabilityMeasure : IsProbabilityMeasure uniformThreePlacement :=
  inferInstanceAs (IsProbabilityMeasure
    (PMF.ofFintype (fun _ : Fin 3 => (1 / 3 : ℝ≥0∞)) (by simp [ENNReal.mul_inv_cancel])).toMeasure)

theorem uniformThreePlacement_singleton (i : Fin 3) :
    uniformThreePlacement {i} = (1 / 3 : ℝ≥0∞) := by
  rw [uniformThreePlacement, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  simp

theorem uniformThree_counts_law :
    (spatialLaw 3 uniformThreePlacement).map (fun ω => fun i : Fin 3 => countIn {i} ω) =
      Measure.pi (fun _ : Fin 3 => (poissonMeasure 1).map (fun n : ℕ => (n : ℝ))) := by
  rw [countIn_family_law_of_pairwise_disjoint 3 uniformThreePlacement
    (fun i : Fin 3 => {i}) (fun i => measurableSet_singleton i) (by
      intro i j hij
      simpa using hij)]
  simp [uniformThreePlacement_singleton, ENNReal.toNNReal_ofNat]

theorem uniformThree_all_one_pos :
    0 < ((spatialLaw 3 uniformThreePlacement).map
      (fun ω => fun i : Fin 3 => countIn {i} ω)).real {fun _ : Fin 3 => (1 : ℝ)} := by
  rw [uniformThree_counts_law, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_pos
  intro i _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (1 : ℝ))]
  have hpre : (fun n : ℕ => (n : ℝ)) ⁻¹' {1} = {1} := by
    ext n
    simp
  rw [hpre]
  exact poissonMeasure_real_singleton_pos 1 (by norm_num)

assert_pure_kernel charFunDual_disjoint_indicator_family
assert_pure_kernel charFunDual_count_family_fixed_size
assert_pure_kernel charFunDual_countIn_family
assert_pure_kernel countIn_iIndepFun_of_pairwise_disjoint
assert_pure_kernel countIn_family_law_of_pairwise_disjoint
assert_pure_kernel uniformThree_counts_law
assert_pure_kernel uniformThree_all_one_pos

end PhysProof.Pregeometry.PoissonSpatial
