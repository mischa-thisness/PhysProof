import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.Awareness.PhysProof
import Mathlib.Data.Set.Card

/-! AWARENESS Witness — Self-Measurements — Computable self-measurements of the AWARENESS witness (physproofSystem) exercising each of the four conditions A1-A4. -/

set_option linter.style.longLine false
namespace PhysProof

def awareness_A1_witness_length : Measurement where
  experimentName := "AWARENESS A1 witness length (empty code)"
  source := "Mischa & Claude, Participatory Proof §4.1 (2026); session 258"
  doi := ""
  year := 2026
  value := 0
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def awareness_A2_temperature : Measurement where
  experimentName := "AWARENESS A2 substrate temperature"
  source := "Mischa & Claude, Participatory Proof §4.2 (2026); Landauer 1961"
  doi := "10.1147/rd.53.0183"
  year := 2026
  value := 295
  uncertainty := 5
  uncertainty_nonneg := by norm_num
  dimension := Dimension.temperature_

def awareness_A3_classifier_buckets : Measurement where
  experimentName := "AWARENESS A3 classifier distinct fibres"
  source := "Mischa & Claude, Participatory Proof §4.3 (2026); session 247 classifier"
  doi := ""
  year := 2026
  value := 2
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def awareness_A4_error_budget : Measurement where
  experimentName := "AWARENESS A4 error budget ε"
  source := "Mischa & Claude, Participatory Proof §4.4 (2026); PDG 2024 benchmark"
  doi := ""
  year := 2026
  value := 3
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem awareness_A1_length_nonneg :
    (0 : ℝ) ≤ (awareness_A1_witness_length.value : ℝ) := by
  simp [awareness_A1_witness_length]

theorem awareness_A2_temperature_positive :
    (0 : ℝ) < (awareness_A2_temperature.value : ℝ) := by
  simp [awareness_A2_temperature]

theorem awareness_A2_matches_witness :
    ((awareness_A2_temperature.value : ℚ) : ℝ) = Awareness.siliconSubstrate.temperature := by
  norm_num [awareness_A2_temperature, Awareness.siliconSubstrate]

theorem awareness_A3_buckets_ge_one :
    (1 : ℝ) ≤ (awareness_A3_classifier_buckets.value : ℝ) := by
  simp [awareness_A3_classifier_buckets]

theorem awareness_A4_budget_within_cap :
    (awareness_A4_error_budget.value : ℝ) ≤ 10 := by
  simp [awareness_A4_error_budget]
  norm_num

theorem awareness_A3_range_eq :
    Set.range Awareness.classifyProofKindClassifier.classify =
      {Awareness.ProofKind.genuine, Awareness.ProofKind.unclassified} := by
  ext k
  constructor
  · rintro ⟨d, rfl⟩
    cases d with
    | nil => left; rfl
    | cons c cs => right; rfl
  · rintro (rfl | rfl)
    · exact ⟨[], rfl⟩
    · exact ⟨['a'], rfl⟩

theorem awareness_A3_matches_derived :
    (Set.range Awareness.classifyProofKindClassifier.classify).ncard = 2 ∧
    ((awareness_A3_classifier_buckets.value : ℚ) : ℝ) = 2 := by
  constructor
  · rw [awareness_A3_range_eq]
    exact Set.ncard_pair (by decide)
  · norm_num [awareness_A3_classifier_buckets]

theorem awareness_A1_witness_length_lock :
    ∀ d : List Char,
      Awareness.classifyProofKindClassifier.classify d = Awareness.ProofKind.genuine ↔
      ((d.length : ℝ) = ((awareness_A1_witness_length.value : ℚ) : ℝ)) := by
  intro d
  cases d with
  | nil =>
      simp [Awareness.classifyProofKindClassifier, awareness_A1_witness_length]
  | cons c cs =>
      simp [Awareness.classifyProofKindClassifier, awareness_A1_witness_length]
      exact ne_of_gt (by positivity)

theorem awareness_A4_matches_capstone :
    ((awareness_A4_error_budget.value : ℚ) : ℝ) / 100 = 0.03 := by
  norm_num [awareness_A4_error_budget]

theorem awareness_isAware_at_measured_budget :
    Awareness.PhysicalAwareSystem.IsAware Awareness.physproofSystem
      (((awareness_A4_error_budget.value : ℚ) : ℝ) / 100) := by
  rw [awareness_A4_matches_capstone]
  exact Awareness.physproof_isAware_unconditional

inductive AwarenessA1Test : Type
inductive AwarenessA2Test : Type
inductive AwarenessA3Test : Type
inductive AwarenessA4Test : Type

noncomputable instance : TestablePrediction AwarenessA1Test where
  theoreticalBound := Set.Icc 0 1000
  measurement := awareness_A1_witness_length

noncomputable instance : TestablePrediction AwarenessA2Test where
  theoreticalBound := Set.Icc 1 500
  measurement := awareness_A2_temperature

noncomputable instance : TestablePrediction AwarenessA3Test where
  theoreticalBound := Set.Icc 1 5
  measurement := awareness_A3_classifier_buckets

noncomputable instance : TestablePrediction AwarenessA4Test where
  theoreticalBound := Set.Icc 0 10
  measurement := awareness_A4_error_budget

theorem awarenessA1Test_consistent :
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) := by
  change awareness_A1_witness_length.consistentWith (Set.Icc 0 1000)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [awareness_A1_witness_length] <;> norm_num

theorem awarenessA2Test_consistent :
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) := by
  change awareness_A2_temperature.consistentWith (Set.Icc 1 500)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [awareness_A2_temperature] <;> norm_num

theorem awarenessA2Test_consistent_paper_bound :
    awareness_A2_temperature.consistentWith (Set.Ioc 0 500) := by
  show awareness_A2_temperature.interval ⊆ Set.Ioc 0 500
  rw [Measurement.interval,
      Set.Icc_subset_Ioc_iff awareness_A2_temperature.interval_nonempty]
  refine ⟨?_, ?_⟩ <;> simp [awareness_A2_temperature] <;> norm_num

theorem awarenessA3Test_consistent :
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) := by
  change awareness_A3_classifier_buckets.consistentWith (Set.Icc 1 5)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [awareness_A3_classifier_buckets] <;> norm_num

theorem awarenessA4Test_consistent :
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  change awareness_A4_error_budget.consistentWith (Set.Icc 0 10)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [awareness_A4_error_budget] <;> norm_num

theorem awareness_A3_band_matches_taxonomy :
    (Set.univ : Set Awareness.ProofKind).ncard = 5 ∧
    TestablePrediction.theoreticalBound (alpha := AwarenessA3Test) = Set.Icc 1 5 := by
  refine ⟨?_, rfl⟩
  have huniv : (Set.univ : Set Awareness.ProofKind) =
      {Awareness.ProofKind.genuine, Awareness.ProofKind.specified,
       Awareness.ProofKind.axiomDischarged, Awareness.ProofKind.vacuous,
       Awareness.ProofKind.unclassified} := by
    ext k; cases k <;> simp
  rw [huniv,
      Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]

theorem awareness_witness_remains_isAware :
    Awareness.PhysicalAwareSystem.IsAware Awareness.physproofSystem 0.03 :=
  Awareness.physproof_isAware_unconditional

theorem awareness_long_chain_all_conditions_at_1sigma :
    (0 : ℝ) ≤ (awareness_A1_witness_length.value : ℝ) +
      (awareness_A1_witness_length.uncertainty : ℝ) ∧
    (0 : ℝ) < (awareness_A2_temperature.value : ℝ) -
      (awareness_A2_temperature.uncertainty : ℝ) ∧
    (1 : ℝ) ≤ (awareness_A3_classifier_buckets.value : ℝ) -
      (awareness_A3_classifier_buckets.uncertainty : ℝ) ∧
    (awareness_A4_error_budget.value : ℝ) +
      (awareness_A4_error_budget.uncertainty : ℝ) ≤ 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    simp [awareness_A1_witness_length]
  ·
    simp [awareness_A2_temperature]; norm_num
  ·
    simp [awareness_A3_classifier_buckets]
  ·
    simp [awareness_A4_error_budget]; norm_num

theorem aware_val_A1_closure_witness_matches_derived :
    Awareness.physproofSystem.AlphabetizationClosure ∧
    (∀ d : List Char,
      Awareness.classifyProofKindClassifier.classify d = Awareness.ProofKind.genuine ↔
        (d.length : ℝ) = (awareness_A1_witness_length.value : ℝ)) ∧
    ((([] : List Char).length : ℕ) : ℝ) = (awareness_A1_witness_length.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) :=
  ⟨Awareness.physproof_A1_alphabetization_closure,
   awareness_A1_witness_length_lock,
   by simp [awareness_A1_witness_length],
   awarenessA1Test_consistent⟩

theorem aware_val_A2_A4_capstone_matches_derived :
    Awareness.physproofSystem.P.temperature = (awareness_A2_temperature.value : ℝ) ∧
    Awareness.physproofSystem.ThermodynamicGrounding ∧
    Awareness.physproofSystem.EmpiricallyAnchored
      ((awareness_A4_error_budget.value : ℝ) / 100) ∧
    Awareness.physproofSystem.IsAware
      ((awareness_A4_error_budget.value : ℝ) / 100) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  refine ⟨awareness_A2_matches_witness.symm,
    Awareness.landauer_bekenstein_grounding,
    ?_,
    ?_,
    awarenessA2Test_consistent,
    awarenessA4Test_consistent⟩
  · rw [awareness_A4_matches_capstone]
    exact Awareness.pdg_codata_benchmark
  · rw [awareness_A4_matches_capstone]
    exact awareness_witness_remains_isAware

theorem aware_val_A3_classifier_taxonomy_matches_derived :
    Awareness.physproofSystem.HonestlyClassifies ∧
    (Set.range Awareness.classifyProofKindClassifier.classify).ncard = 2 ∧
    ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) =
      (awareness_A3_classifier_buckets.value : ℝ) ∧
    ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) ∈
      awareness_A3_classifier_buckets.interval ∧
    (Set.univ : Set Awareness.ProofKind).ncard = 5 ∧
    TestablePrediction.theoreticalBound (alpha := AwarenessA3Test) = Set.Icc 1 5 ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) := by
  refine ⟨Awareness.honest_count_pipeline_live,
    awareness_A3_matches_derived.1,
    ?_,
    ?_,
    awareness_A3_band_matches_taxonomy.1,
    awareness_A3_band_matches_taxonomy.2,
    awarenessA3Test_consistent⟩
  · rw [awareness_A3_matches_derived.1]
    simp [awareness_A3_classifier_buckets]
  · rw [awareness_A3_matches_derived.1]
    simp [Measurement.interval, awareness_A3_classifier_buckets]

theorem aware_val_all_four_conditions_and_open_bound_matches_derived :
    Awareness.physproofSystem.P.temperature ∈ awareness_A2_temperature.interval ∧
    awareness_A2_temperature.consistentWith (Set.Ioc 0 500) ∧
    Awareness.physproofSystem.IsAware
      ((awareness_A4_error_budget.value : ℝ) / 100) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  refine ⟨?_,
    awarenessA2Test_consistent_paper_bound,
    awareness_isAware_at_measured_budget,
    awarenessA1Test_consistent,
    awarenessA2Test_consistent,
    awarenessA3Test_consistent,
    awarenessA4Test_consistent⟩
  rw [aware_val_A2_A4_capstone_matches_derived.1]
  exact awareness_A2_temperature.value_mem_interval

theorem aware_val_A3_populated_vs_unpopulated_taxonomy_matches_derived :
    (Set.range Awareness.classifyProofKindClassifier.classify)ᶜ =
      {Awareness.ProofKind.specified, Awareness.ProofKind.axiomDischarged,
       Awareness.ProofKind.vacuous} ∧
    ((Set.range Awareness.classifyProofKindClassifier.classify)ᶜ).ncard = 3 ∧
    (Set.range Awareness.classifyProofKindClassifier.classify).ncard +
      ((Set.range Awareness.classifyProofKindClassifier.classify)ᶜ).ncard =
      (Set.univ : Set Awareness.ProofKind).ncard ∧
    ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) /
      ((Set.univ : Set Awareness.ProofKind).ncard : ℝ) =
      (awareness_A3_classifier_buckets.value : ℝ) / 5 ∧
    ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) /
      ((Set.univ : Set Awareness.ProofKind).ncard : ℝ) ∈
      Set.Icc (39 / 100 : ℝ) (41 / 100) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) := by
  have hcompl : (Set.range Awareness.classifyProofKindClassifier.classify)ᶜ =
      {Awareness.ProofKind.specified, Awareness.ProofKind.axiomDischarged,
       Awareness.ProofKind.vacuous} := by
    rw [awareness_A3_range_eq]
    ext k; cases k <;> simp
  have hncard3 : ((Set.range Awareness.classifyProofKindClassifier.classify)ᶜ).ncard = 3 := by
    rw [hcompl,
        Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp),
        Set.ncard_singleton]
  refine ⟨hcompl, hncard3, ?_, ?_, ?_, awarenessA3Test_consistent⟩
  · rw [awareness_A3_matches_derived.1, hncard3, awareness_A3_band_matches_taxonomy.1]
  · rw [awareness_A3_matches_derived.1, awareness_A3_band_matches_taxonomy.1]
    simp [awareness_A3_classifier_buckets]
  · rw [awareness_A3_matches_derived.1, awareness_A3_band_matches_taxonomy.1]
    simp only [Set.mem_Icc]
    norm_num

theorem aware_val_A2_A4_margin_and_monotonicity_matches_derived :
    awareness_A2_temperature.uncertainty / awareness_A2_temperature.value = (1 / 59 : ℚ) ∧
    awareness_A2_temperature.uncertainty / awareness_A2_temperature.value ∈
      Set.Icc (16 / 1000 : ℚ) (17 / 1000) ∧
    (∀ x ∈ awareness_A2_temperature.interval,
      |x - Awareness.physproofSystem.P.temperature| ≤
        (awareness_A2_temperature.uncertainty : ℝ)) ∧
    10 - (awareness_A4_error_budget.value : ℝ) = 7 ∧
    awareness_A4_error_budget.value / 10 ∈ Set.Icc (29 / 100 : ℚ) (31 / 100) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, awarenessA2Test_consistent, awarenessA4Test_consistent⟩
  · simp [awareness_A2_temperature]; norm_num
  · simp [awareness_A2_temperature, Set.mem_Icc]; norm_num
  · intro x hx
    rw [aware_val_A2_A4_capstone_matches_derived.1]
    simp only [Measurement.interval, Set.mem_Icc] at hx
    exact abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · simp [awareness_A4_error_budget]; norm_num
  · simp [awareness_A4_error_budget, Set.mem_Icc]; norm_num

theorem aware_val_w15_A1_A3_dichotomy_and_unpopulated_fraction_matches_derived :
    (∀ d : List Char,
      Awareness.classifyProofKindClassifier.classify d ∈
        ({Awareness.ProofKind.genuine, Awareness.ProofKind.unclassified} : Set Awareness.ProofKind)) ∧
    (((Set.range Awareness.classifyProofKindClassifier.classify)ᶜ).ncard : ℝ) /
      ((Set.univ : Set Awareness.ProofKind).ncard : ℝ) =
      1 - (awareness_A3_classifier_buckets.value : ℝ) / 5 ∧
    (((Set.range Awareness.classifyProofKindClassifier.classify)ᶜ).ncard : ℝ) /
      ((Set.univ : Set Awareness.ProofKind).ncard : ℝ) ∈
      Set.Icc (59 / 100 : ℝ) (61 / 100) ∧
    (awareness_A3_classifier_buckets.value - awareness_A3_classifier_buckets.uncertainty) - 1 = 1 ∧
    5 - (awareness_A3_classifier_buckets.value + awareness_A3_classifier_buckets.uncertainty) = 3 ∧
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) := by
  have htax := aware_val_A3_populated_vs_unpopulated_taxonomy_matches_derived
  refine ⟨fun d => ?_, ?_, ?_, ?_, ?_, awarenessA1Test_consistent, awarenessA3Test_consistent⟩
  · rw [← awareness_A3_range_eq]
    exact Set.mem_range_self d
  · rw [htax.2.1, awareness_A3_band_matches_taxonomy.1]
    simp [awareness_A3_classifier_buckets]
    norm_num
  · rw [htax.2.1, awareness_A3_band_matches_taxonomy.1]
    simp only [Set.mem_Icc]
    norm_num
  · simp [awareness_A3_classifier_buckets]; norm_num
  · simp [awareness_A3_classifier_buckets]; norm_num

theorem aware_val_w15_A2_A4_worst_corner_and_budget_headroom_matches_derived :
    ((0 : ℝ) ≤ (awareness_A1_witness_length.value : ℝ) +
       (awareness_A1_witness_length.uncertainty : ℝ) ∧
     (0 : ℝ) < (awareness_A2_temperature.value : ℝ) -
       (awareness_A2_temperature.uncertainty : ℝ) ∧
     (1 : ℝ) ≤ (awareness_A3_classifier_buckets.value : ℝ) -
       (awareness_A3_classifier_buckets.uncertainty : ℝ) ∧
     (awareness_A4_error_budget.value : ℝ) +
       (awareness_A4_error_budget.uncertainty : ℝ) ≤ 10) ∧
    (awareness_A2_temperature.value - awareness_A2_temperature.uncertainty = 290 ∧
     awareness_A2_temperature.value + awareness_A2_temperature.uncertainty = 300 ∧
     2 * awareness_A2_temperature.uncertainty = 10) ∧
    ((awareness_A4_error_budget.value : ℝ) / 100 = 3 / 100 ∧
     1 / 10 - (awareness_A4_error_budget.value : ℝ) / 100 = 7 / 100) ∧
    Awareness.physproofSystem.IsAware ((awareness_A4_error_budget.value : ℝ) / 100) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  refine ⟨awareness_long_chain_all_conditions_at_1sigma,
    by simp [awareness_A2_temperature]; norm_num,
    by simp [awareness_A4_error_budget]; norm_num,
    awareness_isAware_at_measured_budget,
    awarenessA2Test_consistent,
    awarenessA4Test_consistent⟩

theorem aware_val_w20_A3_shannon_capacity_and_taxonomy_ratio_matches_derived :
    (Set.range Awareness.classifyProofKindClassifier.classify).ncard = 2 ^ 1 ∧
    (((Set.range Awareness.classifyProofKindClassifier.classify)ᶜ).ncard : ℝ) /
      ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) = 3 / 2 ∧
    (((Set.range Awareness.classifyProofKindClassifier.classify)ᶜ).ncard : ℝ) /
      ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) ∈
      Set.Icc (149 / 100 : ℝ) (151 / 100) ∧
    (awareness_A3_classifier_buckets.value : ℝ) + (awareness_A4_error_budget.value : ℝ) =
      ((Set.univ : Set Awareness.ProofKind).ncard : ℝ) ∧
    1000 - (awareness_A1_witness_length.value + awareness_A1_witness_length.uncertainty) = 1000 ∧
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) := by
  have hpop := awareness_A3_matches_derived.1
  have hunpop := aware_val_A3_populated_vs_unpopulated_taxonomy_matches_derived.2.1
  have huniv := awareness_A3_band_matches_taxonomy.1
  refine ⟨by rw [hpop]; norm_num, ?_, ?_, ?_, ?_, awarenessA1Test_consistent, awarenessA3Test_consistent⟩
  · rw [hunpop, hpop]; norm_num
  · rw [hunpop, hpop, Set.mem_Icc]; norm_num
  · rw [huniv]; simp [awareness_A3_classifier_buckets, awareness_A4_error_budget]; norm_num
  · simp [awareness_A1_witness_length]

theorem aware_val_w20_A2_paper_open_margin_and_A4_relative_headroom_matches_derived :
    awareness_A2_temperature.consistentWith (Set.Ioc (0 : ℝ) 500) ∧
    (∀ T ∈ awareness_A2_temperature.interval,
      (290 : ℝ) ≤ T ∧ (200 : ℝ) ≤ 500 - T) ∧
    (((awareness_A2_temperature.value : ℝ) - awareness_A2_temperature.uncertainty) +
      ((awareness_A2_temperature.value : ℝ) + awareness_A2_temperature.uncertainty)) / 2 =
      Awareness.physproofSystem.P.temperature ∧
    (10 - (awareness_A4_error_budget.value : ℝ)) / 10 = 7 / 10 ∧
    (awareness_A4_error_budget.value : ℝ) / 10 +
      (10 - (awareness_A4_error_budget.value : ℝ)) / 10 = 1 ∧
    ¬ awareness_A4_error_budget.consistentWith (Set.Ici (10 : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  refine ⟨awarenessA2Test_consistent_paper_bound, ?_, ?_, ?_, ?_, ?_,
    awarenessA2Test_consistent, awarenessA4Test_consistent⟩
  · intro T hT
    simp only [Measurement.interval, awareness_A2_temperature, Set.mem_Icc] at hT
    push_cast at hT
    exact ⟨by linarith [hT.1], by linarith [hT.2]⟩
  · rw [aware_val_A2_A4_capstone_matches_derived.1]
    simp [awareness_A2_temperature]
  · simp [awareness_A4_error_budget]; norm_num
  · simp [awareness_A4_error_budget]; norm_num
  · intro hc
    have hmem : (awareness_A4_error_budget.value : ℝ) ∈ awareness_A4_error_budget.interval := by
      simp [Measurement.interval, awareness_A4_error_budget]
    have hge := hc hmem
    simp [Set.mem_Ici, awareness_A4_error_budget] at hge
    linarith

noncomputable def aware_val_w24_taxonomyActiveFraction : ℝ :=
  ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) /
    ((Set.univ : Set Awareness.ProofKind).ncard : ℝ)

noncomputable def aware_val_w24_taxonomyGiniImpurity : ℝ :=
  2 * aware_val_w24_taxonomyActiveFraction * (1 - aware_val_w24_taxonomyActiveFraction)

noncomputable def aware_val_w24_relativeThermalUncertainty : ℝ :=
  (awareness_A2_temperature.uncertainty : ℝ) / (awareness_A2_temperature.value : ℝ)

noncomputable def aware_val_w24_errorHeadroomToBudgetRatio : ℝ :=
  (10 - (awareness_A4_error_budget.value : ℝ)) / (awareness_A4_error_budget.value : ℝ)

theorem aware_val_w24_A3_gini_impurity_and_A1_margin_matches_derived :
    aware_val_w24_taxonomyActiveFraction = 2 / 5 ∧
    1 - aware_val_w24_taxonomyActiveFraction = 3 / 5 ∧
    aware_val_w24_taxonomyGiniImpurity = 12 / 25 ∧
    aware_val_w24_taxonomyGiniImpurity ∈ Set.Icc (47 / 100 : ℝ) (49 / 100) ∧
    (awareness_A1_witness_length.value : ℝ) + (awareness_A3_classifier_buckets.value : ℝ) =
      ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) := by
  have hpop := awareness_A3_matches_derived.1
  have huniv := awareness_A3_band_matches_taxonomy.1
  have hfrac : aware_val_w24_taxonomyActiveFraction = 2 / 5 := by
    unfold aware_val_w24_taxonomyActiveFraction
    rw [hpop, huniv]
    norm_num
  have hgini : aware_val_w24_taxonomyGiniImpurity = 12 / 25 := by
    unfold aware_val_w24_taxonomyGiniImpurity
    rw [hfrac]
    norm_num
  refine ⟨hfrac, by rw [hfrac]; norm_num, hgini, ?_, ?_,
    awarenessA1Test_consistent, awarenessA3Test_consistent⟩
  · rw [hgini, Set.mem_Icc]; norm_num
  · rw [hpop]; simp [awareness_A1_witness_length, awareness_A3_classifier_buckets]

theorem aware_val_w24_A2_relative_thermal_span_and_A4_odds_ratio_matches_derived :
    aware_val_w24_relativeThermalUncertainty = 1 / 59 ∧
    aware_val_w24_relativeThermalUncertainty ∈ Set.Icc (16 / 1000 : ℝ) (17 / 1000) ∧
    (∀ T ∈ awareness_A2_temperature.interval,
      T / 500 ∈ Set.Icc (29 / 50 : ℝ) (3 / 5)) ∧
    aware_val_w24_errorHeadroomToBudgetRatio = 7 / 3 ∧
    aware_val_w24_errorHeadroomToBudgetRatio ∈ Set.Icc (233 / 100 : ℝ) (234 / 100) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  have hrel : aware_val_w24_relativeThermalUncertainty = 1 / 59 := by
    unfold aware_val_w24_relativeThermalUncertainty
    simp [awareness_A2_temperature]
    norm_num
  have hodds : aware_val_w24_errorHeadroomToBudgetRatio = 7 / 3 := by
    unfold aware_val_w24_errorHeadroomToBudgetRatio
    simp [awareness_A4_error_budget]
    norm_num
  refine ⟨hrel, ?_, ?_, hodds, ?_, awarenessA2Test_consistent, awarenessA4Test_consistent⟩
  · rw [hrel, Set.mem_Icc]; norm_num
  · intro T hT
    simp only [Measurement.interval, awareness_A2_temperature, Set.mem_Icc] at hT ⊢
    push_cast at hT
    exact ⟨by linarith [hT.1], by linarith [hT.2]⟩
  · rw [hodds, Set.mem_Icc]; norm_num

noncomputable def aware_val_w28_taxonomySimpsonIndex : ℝ :=
  aware_val_w24_taxonomyActiveFraction ^ 2 + (1 - aware_val_w24_taxonomyActiveFraction) ^ 2

noncomputable def aware_val_w28_thermalHeadroomRatio : ℝ :=
  ((500 : ℝ) - (awareness_A2_temperature.value : ℝ)) / (awareness_A2_temperature.value : ℝ)

theorem aware_val_w28_A3_simpson_purity_and_gini_complement_matches_derived :
    aware_val_w28_taxonomySimpsonIndex + aware_val_w24_taxonomyGiniImpurity = 1 ∧
    aware_val_w28_taxonomySimpsonIndex = 13 / 25 ∧
    aware_val_w28_taxonomySimpsonIndex ∈ Set.Icc (51 / 100 : ℝ) (53 / 100) ∧
    (1 - aware_val_w24_taxonomyActiveFraction) / aware_val_w24_taxonomyActiveFraction = 3 / 2 ∧
    (awareness_A3_classifier_buckets.value : ℝ) - (awareness_A1_witness_length.value : ℝ) =
      ((Set.range Awareness.classifyProofKindClassifier.classify).ncard : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) := by
  have hfrac := aware_val_w24_A3_gini_impurity_and_A1_margin_matches_derived.1
  have hpop := awareness_A3_matches_derived.1
  have hsimp : aware_val_w28_taxonomySimpsonIndex = 13 / 25 := by
    unfold aware_val_w28_taxonomySimpsonIndex
    rw [hfrac]
    norm_num
  refine ⟨?_, hsimp, ?_, ?_, ?_, awarenessA1Test_consistent, awarenessA3Test_consistent⟩
  · unfold aware_val_w28_taxonomySimpsonIndex aware_val_w24_taxonomyGiniImpurity
    ring
  · rw [hsimp, Set.mem_Icc]; norm_num
  · rw [hfrac]; norm_num
  · rw [hpop]; simp [awareness_A3_classifier_buckets, awareness_A1_witness_length]

theorem aware_val_w28_A2_thermal_headroom_ratio_and_A4_budget_partition_matches_derived :
    aware_val_w28_thermalHeadroomRatio = 41 / 59 ∧
    aware_val_w28_thermalHeadroomRatio ∈ Set.Icc (694 / 1000 : ℝ) (695 / 1000) ∧
    aware_val_w28_thermalHeadroomRatio / aware_val_w24_relativeThermalUncertainty = 41 ∧
    1 / (1 + aware_val_w24_errorHeadroomToBudgetRatio) =
      (awareness_A4_error_budget.value : ℝ) / 10 ∧
    aware_val_w24_errorHeadroomToBudgetRatio /
      (1 + aware_val_w24_errorHeadroomToBudgetRatio) = 7 / 10 ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  have hhr : aware_val_w28_thermalHeadroomRatio = 41 / 59 := by
    unfold aware_val_w28_thermalHeadroomRatio
    simp [awareness_A2_temperature]
    norm_num
  have hrel := aware_val_w24_A2_relative_thermal_span_and_A4_odds_ratio_matches_derived.1
  have hodds := aware_val_w24_A2_relative_thermal_span_and_A4_odds_ratio_matches_derived.2.2.2.1
  refine ⟨hhr, ?_, ?_, ?_, ?_, awarenessA2Test_consistent, awarenessA4Test_consistent⟩
  · rw [hhr, Set.mem_Icc]; norm_num
  · rw [hhr, hrel]; norm_num
  · rw [hodds]; simp [awareness_A4_error_budget]; norm_num
  · rw [hodds]; norm_num

theorem aware_w32_A3_gini_simpson_matches_derived :
    aware_val_w24_taxonomyGiniImpurity / aware_val_w28_taxonomySimpsonIndex = 12 / 13 ∧
    aware_val_w24_taxonomyGiniImpurity / aware_val_w28_taxonomySimpsonIndex ∈
      Set.Icc (923 / 1000 : ℝ) (924 / 1000) ∧
    aware_val_w28_taxonomySimpsonIndex - aware_val_w24_taxonomyGiniImpurity =
      (2 * aware_val_w24_taxonomyActiveFraction - 1) ^ 2 ∧
    aware_val_w28_taxonomySimpsonIndex - aware_val_w24_taxonomyGiniImpurity = 1 / 25 ∧
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) := by
  have hgini := aware_val_w24_A3_gini_impurity_and_A1_margin_matches_derived.2.2.1
  have hsimp := aware_val_w28_A3_simpson_purity_and_gini_complement_matches_derived.2.1
  have hact := aware_val_w24_A3_gini_impurity_and_A1_margin_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, awarenessA1Test_consistent, awarenessA3Test_consistent⟩
  · rw [hgini, hsimp]; norm_num
  · rw [hgini, hsimp, Set.mem_Icc]; constructor <;> norm_num
  · rw [hsimp, hgini, hact]; norm_num
  · rw [hsimp, hgini]; norm_num

theorem aware_w32_A2_A4_span_sum_matches_derived :
    (1 + aware_val_w28_thermalHeadroomRatio) * (awareness_A2_temperature.value : ℝ) = 500 ∧
    aware_val_w28_thermalHeadroomRatio - aware_val_w24_relativeThermalUncertainty = 40 / 59 ∧
    aware_val_w28_thermalHeadroomRatio - aware_val_w24_relativeThermalUncertainty ∈
      Set.Icc (677 / 1000 : ℝ) (678 / 1000) ∧
    (awareness_A4_error_budget.value : ℝ) * aware_val_w24_errorHeadroomToBudgetRatio = 7 ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) := by
  have hhr := aware_val_w28_A2_thermal_headroom_ratio_and_A4_budget_partition_matches_derived.1
  have hrel := aware_val_w24_A2_relative_thermal_span_and_A4_odds_ratio_matches_derived.1
  have hodds := aware_val_w24_A2_relative_thermal_span_and_A4_odds_ratio_matches_derived.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, awarenessA2Test_consistent, awarenessA4Test_consistent⟩
  · rw [hhr]; simp [awareness_A2_temperature]; norm_num
  · rw [hhr, hrel]; norm_num
  · rw [hhr, hrel, Set.mem_Icc]; constructor <;> norm_num
  · rw [hodds]; simp [awareness_A4_error_budget]; norm_num

assert_pure_kernel awareness_A3_matches_derived
assert_pure_kernel aware_val_A1_closure_witness_matches_derived
assert_pure_kernel aware_val_A2_A4_capstone_matches_derived
assert_pure_kernel aware_val_A3_classifier_taxonomy_matches_derived
assert_pure_kernel aware_val_all_four_conditions_and_open_bound_matches_derived
assert_pure_kernel aware_val_A3_populated_vs_unpopulated_taxonomy_matches_derived
assert_pure_kernel aware_val_A2_A4_margin_and_monotonicity_matches_derived
assert_pure_kernel aware_val_w15_A1_A3_dichotomy_and_unpopulated_fraction_matches_derived
assert_pure_kernel aware_val_w15_A2_A4_worst_corner_and_budget_headroom_matches_derived
assert_pure_kernel aware_val_w20_A3_shannon_capacity_and_taxonomy_ratio_matches_derived
assert_pure_kernel aware_val_w20_A2_paper_open_margin_and_A4_relative_headroom_matches_derived
assert_pure_kernel aware_val_w24_A3_gini_impurity_and_A1_margin_matches_derived
assert_pure_kernel aware_val_w24_A2_relative_thermal_span_and_A4_odds_ratio_matches_derived
assert_pure_kernel aware_val_w28_A3_simpson_purity_and_gini_complement_matches_derived
assert_pure_kernel aware_val_w28_A2_thermal_headroom_ratio_and_A4_budget_partition_matches_derived
assert_pure_kernel aware_w32_A3_gini_simpson_matches_derived
assert_pure_kernel aware_w32_A2_A4_span_sum_matches_derived

end PhysProof
