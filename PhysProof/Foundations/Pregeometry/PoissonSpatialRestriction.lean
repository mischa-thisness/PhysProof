import PhysProof.Foundations.Pregeometry.PoissonSpatialLaplace
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.ConditionalProbability

/-! Restriction consistency for the actual random finite measure — The law of restriction to a positive-mass measurable region is the existing counting-measure construction. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

namespace PhysProof.Pregeometry.PoissonSpatial

variable {X : Type u} [MeasurableSpace X]

noncomputable def finiteMeasureEvaluations (ν : FiniteMeasure X)
    (A : {A : Set X // MeasurableSet A}) : ℝ := (ν : Measure X).real A.1

theorem finiteMeasureEvaluations_measurable :
    Measurable (finiteMeasureEvaluations (X := X)) :=
  Measurable.of_eval (fun A => finiteMeasure_eval_measurable A.1 A.2)

theorem finiteMeasureEvaluations_comap :
    MeasurableSpace.comap (finiteMeasureEvaluations (X := X)) inferInstance =
      (inferInstance : MeasurableSpace (FiniteMeasure X)) := by
  apply le_antisymm finiteMeasureEvaluations_measurable.comap_le
  let m := MeasurableSpace.comap (finiteMeasureEvaluations (X := X)) inferInstance
  have hE : @Measurable (FiniteMeasure X) _ m _ finiteMeasureEvaluations :=
    Measurable.of_comap_le le_rfl
  have hc : @Measurable (FiniteMeasure X) (Measure X) m _ Subtype.val := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have he := ((measurable_pi_apply ⟨A, hA⟩).comp hE).ennreal_ofReal
    convert he using 1
    funext ν
    exact (ENNReal.ofReal_toReal (measure_ne_top (ν : Measure X) A)).symm
  have hi : @Measurable (FiniteMeasure X) (FiniteMeasure X) m
      FiniteMeasure.instMeasurableSpace id := hc.subtype_mk
  simpa only [MeasurableSpace.comap_id] using hi.comap_le

theorem finiteMeasureLaw_ext
    (P Q : Measure (FiniteMeasure X)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (ι : Type u) [Fintype ι] (A : ι → Set X),
      (∀ i, MeasurableSet (A i)) →
      P.map (fun (ν : FiniteMeasure X) i => (ν : Measure X).real (A i)) =
        Q.map (fun (ν : FiniteMeasure X) i => (ν : Measure X).real (A i))) : P = Q := by
  let E := finiteMeasureEvaluations (X := X)
  have hm : Measurable E := finiteMeasureEvaluations_measurable
  have hp := isProjectiveLimit_map (P := P) hm.aemeasurable
  have hq : IsProjectiveLimit (Q.map E)
      (fun I => P.map (fun ν => I.restrict (E ν))) := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hm]
    exact (h I (fun A => A.1.1) (fun A => A.1.2)).symm
  have he : P.map E = Q.map E := hp.unique hq
  ext S hS
  have hS' := (le_of_eq (finiteMeasureEvaluations_comap (X := X)).symm) S hS
  obtain ⟨T, hT, rfl⟩ := hS'
  rw [← Measure.map_apply hm hT, ← Measure.map_apply hm hT, he]

theorem finiteMeasureLaw_ext_disjoint
    (P Q : Measure (FiniteMeasure X)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (ι : Type u) [Fintype ι] (A : ι → Set X),
      (∀ i, MeasurableSet (A i)) →
      Pairwise (fun i j => Disjoint (A i) (A j)) →
      P.map (fun (ν : FiniteMeasure X) i => (ν : Measure X).real (A i)) =
        Q.map (fun (ν : FiniteMeasure X) i => (ν : Measure X).real (A i))) : P = Q := by
  classical
  apply finiteMeasureLaw_ext P Q
  intro ι _ A hA
  let mark : X → (ι → Bool) := fun x i => if x ∈ A i then true else false
  have hm : Measurable mark := Measurable.of_eval (fun i =>
    Measurable.ite (hA i) measurable_const measurable_const)
  let cell : (ι → Bool) → Set X := fun b => mark ⁻¹' {b}
  have hc (b : ι → Bool) : MeasurableSet (cell b) := hm (measurableSet_singleton b)
  have hd : Pairwise (fun b c => Disjoint (cell b) (cell c)) := by
    intro b c hbc
    exact (Set.disjoint_singleton.mpr hbc).preimage mark
  let R : ((ι → Bool) → ℝ) → (ι → ℝ) := fun z i =>
    ∑ b ∈ Finset.univ.filter (fun b : ι → Bool => b i = true), z b
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    exact Finset.measurable_fun_sum _ (fun b _ => measurable_pi_apply b)
  have hsplit (i : ι) : A i =
      ⋃ b ∈ Finset.univ.filter (fun b : ι → Bool => b i = true), cell b := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      cell, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨mark x, by simp [mark, hx], rfl⟩
    · rintro ⟨b, hbi, hxb⟩
      have hx : mark x i = true := by rw [hxb]; exact hbi
      simpa [mark] using hx
  have heval : (fun (ν : FiniteMeasure X) i => (ν : Measure X).real (A i)) =
      R ∘ (fun (ν : FiniteMeasure X) b => (ν : Measure X).real (cell b)) := by
    funext ν i
    change (ν : Measure X).real (A i) =
      ∑ b ∈ Finset.univ.filter (fun b : ι → Bool => b i = true),
        (ν : Measure X).real (cell b)
    rw [hsplit i]
    exact measureReal_biUnion_finset (fun b _ c _ hbc => hd hbc) (fun b _ => hc b)
  have hcells : Measurable (fun (ν : FiniteMeasure X) b => (ν : Measure X).real (cell b)) :=
    Measurable.of_eval (fun b => finiteMeasure_eval_measurable (cell b) (hc b))
  rw [heval, ← Measure.map_map hR hcells, ← Measure.map_map hR hcells, h _ cell hc hd]

theorem finiteMeasure_restrict_measurable (A : Set X) (hA : MeasurableSet A) :
    Measurable (fun ν : FiniteMeasure X => ν.restrict A) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.restrict_apply hB]
  exact (Measure.measurable_coe (hB.inter hA)).comp measurable_subtype_coe

theorem conditional_regional_rate (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (B : Set X) :
    (r * (μ A).toNNReal) * (μ[|A] B).toNNReal = r * (μ (B ∩ A)).toNNReal := by
  have hrate := congrArg ENNReal.toNNReal (cond_mul_eq_inter hA B μ)
  simp only [ENNReal.toNNReal_mul, Set.inter_comm A B] at hrate
  rw [mul_assoc, mul_comm (μ A).toNNReal, hrate]

theorem countingMeasureLaw_restrict_of_nonzero
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    letI : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure hμA
    (countingMeasureLaw r μ).map (fun ν : FiniteMeasure X => ν.restrict A) =
      countingMeasureLaw (r * (μ A).toNNReal) μ[|A] := by
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure hμA
  have hm := finiteMeasure_restrict_measurable A hA
  apply finiteMeasureLaw_ext_disjoint
  intro ι _ B hB hd
  rw [Measure.map_map (Measurable.of_eval
    (fun i => finiteMeasure_eval_measurable (B i) (hB i))) hm]
  have heval : (fun ν : FiniteMeasure X => fun i =>
      ((ν.restrict A : FiniteMeasure X) : Measure X).real (B i)) =
      fun (ν : FiniteMeasure X) i => (ν : Measure X).real (B i ∩ A) := by
    funext ν i
    simp only [measureReal_def, FiniteMeasure.restrict_apply_measure _ _ (hB i)]
  change (countingMeasureLaw r μ).map
    (fun ν : FiniteMeasure X => fun i => (ν.restrict A : Measure X).real (B i)) = _
  rw [heval, countingMeasure_family_law r μ (fun i => B i ∩ A)
    (fun i => (hB i).inter hA)
    (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left),
    countingMeasure_family_law _ μ[|A] B hB hd]
  simp only [conditional_regional_rate r μ A hA]

theorem countIn_ae_zero_of_null (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (hμA : μ A = 0) :
    countIn A =ᵐ[spatialLaw r μ] 0 := by
  apply (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall (countIn_nonneg A)) (countIn_integrable r μ A hA)).1
  simp [expected_count r μ A hA, measureReal_def, hμA]

theorem countingMeasureLaw_restrict_of_null
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (hμA : μ A = 0) :
    (countingMeasureLaw r μ).map (fun ν : FiniteMeasure X => ν.restrict A) =
      Measure.dirac (0 : FiniteMeasure X) := by
  rw [countingMeasureLaw, Measure.map_map (finiteMeasure_restrict_measurable A hA)
    sampleFiniteMeasure_measurable]
  have hz : (fun ω => (sampleFiniteMeasure ω).restrict A) =ᵐ[spatialLaw r μ]
      fun _ => (0 : FiniteMeasure X) := by
    filter_upwards [countIn_ae_zero_of_null r μ A hA hμA] with ω hω
    apply (FiniteMeasure.restrict_eq_zero_iff _ A).2
    apply (FiniteMeasure.null_iff_toMeasure_null _ A).2
    change (sampleCountingMeasure ω) A = 0
    have hr : ((sampleCountingMeasure ω) A).toReal = 0 := by
      simpa only [← measureReal_def, sampleCountingMeasure_eval ω A hA, Pi.zero_apply] using hω
    exact (ENNReal.toReal_eq_zero_iff _).1 hr |>.resolve_right (measure_ne_top _ _)
  change (spatialLaw r μ).map (fun ω => (sampleFiniteMeasure ω).restrict A) = _
  rw [Measure.map_congr hz, Measure.map_const]
  simp

theorem uniformThree_twoSite_mass :
    uniformThreePlacement ({(2 : Fin 3)}ᶜ) = (2 / 3 : ℝ≥0∞) := by
  rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
    measure_univ, uniformThreePlacement_singleton]
  have h : (1 : ℝ≥0) - 1 / 3 = 2 / 3 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by exact_mod_cast (show (1 : ℝ) / 3 ≤ 1 by norm_num))]
    norm_num
  simpa only [ENNReal.coe_sub, ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using congrArg (fun q : ℝ≥0 => (q : ℝ≥0∞)) h

noncomputable def uniformTwoOfThreePlacement : Measure (Fin 3) :=
  uniformThreePlacement[|{(2 : Fin 3)}ᶜ]

instance uniformTwoOfThreePlacement_isProbabilityMeasure :
    IsProbabilityMeasure uniformTwoOfThreePlacement :=
  cond_isProbabilityMeasure (by rw [uniformThree_twoSite_mass]; norm_num)

theorem uniformThree_restriction_law :
    (countingMeasureLaw 3 uniformThreePlacement).map
        (fun ν : FiniteMeasure (Fin 3) => ν.restrict {(2 : Fin 3)}ᶜ) =
      countingMeasureLaw 2 uniformTwoOfThreePlacement := by
  have hr : (3 : ℝ≥0) * (uniformThreePlacement {(2 : Fin 3)}ᶜ).toNNReal = 2 := by
    rw [uniformThree_twoSite_mass]
    norm_num [ENNReal.toNNReal_ofNat]
  have h := countingMeasureLaw_restrict_of_nonzero 3 uniformThreePlacement
    {(2 : Fin 3)}ᶜ (measurableSet_singleton _).compl
    (by rw [uniformThree_twoSite_mass]; norm_num)
  simpa only [hr, uniformTwoOfThreePlacement] using h

theorem uniformThree_restriction_one_pos :
    0 < (((countingMeasureLaw 3 uniformThreePlacement).map
      (fun ν : FiniteMeasure (Fin 3) => ν.restrict {(2 : Fin 3)}ᶜ)).map
        (fun ν : FiniteMeasure (Fin 3) => (ν : Measure (Fin 3)).real Set.univ)).real {1} := by
  rw [uniformThree_restriction_law,
    countingMeasure_region_law 2 uniformTwoOfThreePlacement Set.univ MeasurableSet.univ]
  simp only [measure_univ, ENNReal.toNNReal_one, mul_one]
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton (1 : ℝ))]
  have hpre : (fun n : ℕ => (n : ℝ)) ⁻¹' {1} = {1} := by ext n; simp
  rw [hpre]
  exact poissonMeasure_real_singleton_pos 1 (by norm_num)

theorem dirac_true_restriction_false (r : ℝ≥0) :
    (countingMeasureLaw r (Measure.dirac true)).map
        (fun ν : FiniteMeasure Bool => ν.restrict {false}) =
      Measure.dirac (0 : FiniteMeasure Bool) :=
  countingMeasureLaw_restrict_of_null r (Measure.dirac true) {false}
    (measurableSet_singleton _) (by simp)

example : (0 : Fin 3) ∈ ({(2 : Fin 3)}ᶜ : Set (Fin 3)) ∧
    (1 : Fin 3) ∈ ({(2 : Fin 3)}ᶜ : Set (Fin 3)) ∧
    (2 : Fin 3) ∉ ({(2 : Fin 3)}ᶜ : Set (Fin 3)) := by decide

example : ({false} : Set Bool).Nonempty := ⟨false, rfl⟩

example (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    letI : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure hμA
    (countingMeasureLaw 0 μ).map (fun ν : FiniteMeasure X => ν.restrict A) =
      countingMeasureLaw 0 μ[|A] := by
  simpa only [zero_mul] using countingMeasureLaw_restrict_of_nonzero 0 μ A hA hμA

assert_pure_kernel finiteMeasureEvaluations_comap
assert_pure_kernel finiteMeasureLaw_ext
assert_pure_kernel finiteMeasureLaw_ext_disjoint
assert_pure_kernel finiteMeasure_restrict_measurable
assert_pure_kernel conditional_regional_rate
assert_pure_kernel countingMeasureLaw_restrict_of_nonzero
assert_pure_kernel countingMeasureLaw_restrict_of_null
assert_pure_kernel uniformThree_restriction_law
assert_pure_kernel uniformThree_restriction_one_pos
assert_pure_kernel dirac_true_restriction_false

end PhysProof.Pregeometry.PoissonSpatial
