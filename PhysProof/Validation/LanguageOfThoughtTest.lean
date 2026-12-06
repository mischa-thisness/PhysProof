import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.Awareness.AlphabetRelativity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Language-of-Thought Validation (Kean et al. 2026) — Empirical anchor for the language-of-thought dissociation (Kean et al., PNAS 123(28) e2520095123, 2026). -/

set_option linter.style.longLine false

namespace PhysProof

open PhysProof.Awareness.AlphabetRelativity

def langNetSentencesEffect : ℚ := 15518 / 10000

def langNetNonwordsIntercept : ℚ := 7407 / 10000

def langNetInductionEffect : ℚ := 2601 / 10000

def langNetInductionIntercept : ℚ := 1408 / 10000

def langNetSyllogisticEffect : ℚ := -444 / 10000

def langNetSyllogisticIntercept : ℚ := 19361 / 10000

def langNetMatrixEffect : ℚ := 1533 / 10000

def langNetMatrixIntercept : ℚ := -2234 / 10000

theorem language_effect_brackets_induction :
    5 * langNetInductionEffect < langNetSentencesEffect ∧
    langNetSentencesEffect < 6 * langNetInductionEffect := by
  constructor <;>
    norm_num [langNetSentencesEffect, langNetInductionEffect]

theorem induction_condition_below_nonword_control :
    langNetInductionIntercept + langNetInductionEffect
      ≤ langNetNonwordsIntercept := by
  norm_num [langNetInductionIntercept, langNetInductionEffect,
    langNetNonwordsIntercept]

theorem deduction_effects_within_tenth_of_language :
    -((1 : ℚ) / 10) * langNetSentencesEffect ≤ langNetSyllogisticEffect ∧
    langNetSyllogisticEffect ≤ ((1 : ℚ) / 10) * langNetSentencesEffect ∧
    langNetMatrixEffect ≤ ((1 : ℚ) / 10) * langNetSentencesEffect := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [langNetSentencesEffect, langNetSyllogisticEffect,
      langNetMatrixEffect]

theorem syllogistic_deduction_effect_negative :
    langNetSyllogisticEffect < 0 := by
  norm_num [langNetSyllogisticEffect]

theorem syllogistic_intercept_exceeds_language_effect :
    langNetSentencesEffect < langNetSyllogisticIntercept := by
  norm_num [langNetSentencesEffect, langNetSyllogisticIntercept]

def lot_aphasia_SA_induction_problems : Measurement where
  experimentName := "Rule-induction problems solved, patient S.A. (profound aphasia)"
  source := "Kean et al., PNAS 123(28) e2520095123 (2026), Study 2"
  doi := "10.1073/pnas.2520095123"
  year := 2026
  value := 19
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lot_aphasia_GS_induction_problems : Measurement where
  experimentName := "Rule-induction problems solved, patient G.S. (profound aphasia)"
  source := "Kean et al., PNAS 123(28) e2520095123 (2026), Study 2"
  doi := "10.1073/pnas.2520095123"
  year := 2026
  value := 39
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lot_aphasia_SA_matrix_problems : Measurement where
  experimentName := "WASI-II matrix-reasoning problems solved, patient S.A."
  source := "Kean et al., PNAS 123(28) e2520095123 (2026), Study 2; WASI-II norms"
  doi := "10.1073/pnas.2520095123"
  year := 2026
  value := 25
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lot_aphasia_GS_matrix_problems : Measurement where
  experimentName := "WASI-II matrix-reasoning problems solved, patient G.S."
  source := "Kean et al., PNAS 123(28) e2520095123 (2026), Study 2; WASI-II norms"
  doi := "10.1073/pnas.2520095123"
  year := 2026
  value := 26
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lot_fmri_participants : Measurement where
  experimentName := "Number of fMRI participants, Study 1"
  source := "Kean et al., PNAS 123(28) e2520095123 (2026), Materials and Methods"
  doi := "10.1073/pnas.2520095123"
  year := 2026
  value := 29
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lot_aphasia_participants : Measurement where
  experimentName := "Number of profoundly aphasic participants, Study 2"
  source := "Kean et al., PNAS 123(28) e2520095123 (2026), Limitations (#1)"
  doi := "10.1073/pnas.2520095123"
  year := 2026
  value := 2
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lot_aphasia_controls : Measurement where
  experimentName := "Number of age-matched control participants, Study 2"
  source := "Kean et al., PNAS 123(28) e2520095123 (2026), Materials and Methods"
  doi := "10.1073/pnas.2520095123"
  year := 2026
  value := 40
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def matrixTScoreSA : ℚ := 73

def matrixTScoreGS : ℚ := 68

def matrixTScoreNorm : ℚ := 50

def matrixTScoreSD : ℚ := 10

theorem aphasia_matrix_above_population_mean :
    matrixTScoreNorm + (18 / 10) * matrixTScoreSD ≤ matrixTScoreSA ∧
    matrixTScoreNorm + (18 / 10) * matrixTScoreSD ≤ matrixTScoreGS := by
  constructor <;>
    norm_num [matrixTScoreNorm, matrixTScoreSD, matrixTScoreSA, matrixTScoreGS]

theorem aphasia_induction_above_seventy_percent :
    (7 : ℚ) / 10 < lot_aphasia_SA_induction_problems.value / 25 ∧
    (7 : ℚ) / 10 < lot_aphasia_GS_induction_problems.value / 40 := by
  constructor <;>
    norm_num [lot_aphasia_SA_induction_problems, lot_aphasia_GS_induction_problems]

theorem aphasia_matrix_above_eighty_percent :
    (8 : ℚ) / 10 < lot_aphasia_SA_matrix_problems.value / 30 ∧
    (8 : ℚ) / 10 < lot_aphasia_GS_matrix_problems.value / 30 := by
  constructor <;>
    norm_num [lot_aphasia_SA_matrix_problems, lot_aphasia_GS_matrix_problems]

inductive AphasicInductionExperiment : Type

noncomputable instance : TestablePrediction AphasicInductionExperiment where
  theoreticalBound := Set.Icc 28 40
  measurement := lot_aphasia_GS_induction_problems

theorem aphasic_induction_consistent :
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  change lot_aphasia_GS_induction_problems.consistentWith (Set.Icc 28 40)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lot_aphasia_GS_induction_problems] <;> norm_num

theorem lot_dissociation_falsifier :
    langNetSyllogisticEffect ≤ 0 ∧
    langNetMatrixEffect ≤ ((1 : ℚ) / 10) * langNetSentencesEffect ∧
    (7 : ℚ) / 10 < lot_aphasia_SA_induction_problems.value / 25 ∧
    (7 : ℚ) / 10 < lot_aphasia_GS_induction_problems.value / 40 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [langNetSyllogisticEffect, langNetMatrixEffect,
      langNetSentencesEffect, lot_aphasia_SA_induction_problems,
      lot_aphasia_GS_induction_problems]

def anchoringScope : List String :=
  [ "PROVED, independent of any measurement: A1-closure is fixed by the interpreter, not the encoder (AlphabetRelativity.isAware_not_determined_by_expressive_data)."
  , "MEASURED, independent of any theorem: the human language network is not engaged by inductive or deductive reasoning, and profound aphasia spares both (Kean et al. 2026)."
  , "NOT CLAIMED: that either establishes the other; that Lean is the human language of thought; that these measurements belong in the AWARENESS A4 benchmark." ]

theorem lot_val_fmri_dissociation_matches_derived :
    (5 * langNetInductionEffect < langNetSentencesEffect ∧
     langNetSentencesEffect < 6 * langNetInductionEffect) ∧
    langNetInductionIntercept + langNetInductionEffect ≤ langNetNonwordsIntercept ∧
    (-((1 : ℚ) / 10) * langNetSentencesEffect ≤ langNetSyllogisticEffect ∧
     langNetSyllogisticEffect ≤ ((1 : ℚ) / 10) * langNetSentencesEffect ∧
     langNetMatrixEffect ≤ ((1 : ℚ) / 10) * langNetSentencesEffect) :=
  ⟨language_effect_brackets_induction,
   induction_condition_below_nonword_control,
   deduction_effects_within_tenth_of_language⟩

theorem lot_val_aphasic_sparing_matches_derived :
    (matrixTScoreNorm + (18 / 10) * matrixTScoreSD ≤ matrixTScoreSA ∧
     matrixTScoreNorm + (18 / 10) * matrixTScoreSD ≤ matrixTScoreGS) ∧
    ((7 : ℚ) / 10 < lot_aphasia_SA_induction_problems.value / 25 ∧
     (7 : ℚ) / 10 < lot_aphasia_GS_induction_problems.value / 40) ∧
    ((8 : ℚ) / 10 < lot_aphasia_SA_matrix_problems.value / 30 ∧
     (8 : ℚ) / 10 < lot_aphasia_GS_matrix_problems.value / 30) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) :=
  ⟨aphasia_matrix_above_population_mean,
   aphasia_induction_above_seventy_percent,
   aphasia_matrix_above_eighty_percent,
   aphasic_induction_consistent⟩

def lot_w5_tScore_z (tScore : ℚ) : ℚ :=
  (tScore - matrixTScoreNorm) / matrixTScoreSD

theorem lot_w5_alphabet_relativity_and_falsifier_matches_derived :
    (execSystem.P = inertSystem.P ∧
     execSystem.A = inertSystem.A ∧
     execSystem.f.enc = inertSystem.f.enc ∧
     execSystem.f.f = inertSystem.f.f ∧
     execSystem.classifier = inertSystem.classifier ∧
     execSystem.benchmark = inertSystem.benchmark ∧
     Awareness.PhysicalAwareSystem.IsAware execSystem 0.03 ∧
     ¬ Awareness.PhysicalAwareSystem.IsAware inertSystem 0.03) ∧
    (execSystem.f.enc = inertSystem.f.enc ∧
     execSystem.f.f = inertSystem.f.f ∧
     Awareness.A1Rich execSystem ∧
     ¬ Awareness.A1Rich inertSystem) ∧
    langNetSyllogisticEffect < 0 ∧
    langNetSentencesEffect < langNetSyllogisticIntercept ∧
    (langNetSyllogisticEffect ≤ 0 ∧
     langNetMatrixEffect ≤ ((1 : ℚ) / 10) * langNetSentencesEffect ∧
     (7 : ℚ) / 10 < lot_aphasia_SA_induction_problems.value / 25 ∧
     (7 : ℚ) / 10 < lot_aphasia_GS_induction_problems.value / 40) :=
  ⟨isAware_not_determined_by_expressive_data,
   a1Rich_not_determined_by_expressive_data,
   syllogistic_deduction_effect_negative,
   syllogistic_intercept_exceeds_language_effect,
   lot_dissociation_falsifier⟩

theorem lot_w5_cohort_census_and_normed_scores_matches_derived :
    (lot_w5_tScore_z matrixTScoreSA = 23 / 10 ∧
     lot_w5_tScore_z matrixTScoreGS = 18 / 10) ∧
    (lot_aphasia_controls.value = 20 * lot_aphasia_participants.value ∧
     (17 : ℚ) < lot_fmri_participants.value) ∧
    lot_aphasia_GS_induction_problems.consistentWith (Set.Icc (28 : ℝ) 40) ∧
    lot_aphasia_SA_induction_problems.consistentWith (Set.Icc (18 : ℝ) 25) ∧
    lot_aphasia_SA_matrix_problems.consistentWith (Set.Icc (25 : ℝ) 30) ∧
    lot_aphasia_GS_matrix_problems.consistentWith (Set.Icc (25 : ℝ) 30) ∧
    lot_fmri_participants.consistentWith (Set.Icc (18 : ℝ) 50) ∧
    lot_aphasia_participants.consistentWith (Set.Icc (2 : ℝ) 20) ∧
    lot_aphasia_controls.consistentWith (Set.Icc (20 : ℝ) 100) := by
  refine ⟨⟨by norm_num [lot_w5_tScore_z, matrixTScoreSA, matrixTScoreNorm, matrixTScoreSD],
            by norm_num [lot_w5_tScore_z, matrixTScoreGS, matrixTScoreNorm, matrixTScoreSD]⟩,
          ⟨by norm_num [lot_aphasia_controls, lot_aphasia_participants],
           by norm_num [lot_fmri_participants]⟩,
          aphasic_induction_consistent, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [lot_aphasia_SA_induction_problems])
      (by norm_num [lot_aphasia_SA_induction_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [lot_aphasia_SA_matrix_problems])
      (by norm_num [lot_aphasia_SA_matrix_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [lot_aphasia_GS_matrix_problems])
      (by norm_num [lot_aphasia_GS_matrix_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [lot_fmri_participants])
      (by norm_num [lot_fmri_participants])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [lot_aphasia_participants])
      (by norm_num [lot_aphasia_participants])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [lot_aphasia_controls])
      (by norm_num [lot_aphasia_controls])

def lot_w4_conditionAbsoluteBOLD (intercept effect : ℚ) : ℚ :=
  intercept + effect

def lot_w4_itemAccuracy (solved total : ℚ) : ℚ :=
  solved / total

theorem lot_w4_bold_condition_levels_and_deduction_bounds_matches_derived :
    (lot_w4_conditionAbsoluteBOLD langNetNonwordsIntercept langNetSentencesEffect =
       22925 / 10000 ∧
     lot_w4_conditionAbsoluteBOLD langNetInductionIntercept langNetInductionEffect =
       4009 / 10000 ∧
     lot_w4_conditionAbsoluteBOLD langNetSyllogisticIntercept langNetSyllogisticEffect =
       18917 / 10000 ∧
     lot_w4_conditionAbsoluteBOLD langNetMatrixIntercept langNetMatrixEffect =
       -701 / 10000) ∧
    (lot_w4_conditionAbsoluteBOLD langNetMatrixIntercept langNetMatrixEffect < 0 ∧
     lot_w4_conditionAbsoluteBOLD langNetInductionIntercept langNetInductionEffect <
       langNetNonwordsIntercept ∧
     langNetSentencesEffect < langNetSyllogisticIntercept) ∧
    (langNetSentencesEffect ∈ Set.Icc (1 / 2 : ℚ) 3 ∧
     langNetSyllogisticEffect ∈ Set.Icc (-16 / 100 : ℚ) (16 / 100) ∧
     langNetMatrixEffect ∈ Set.Icc (-16 / 100 : ℚ) (16 / 100)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_,
           syllogistic_intercept_exceeds_language_effect⟩,
          ⟨?_, ?_, ?_⟩⟩ <;>
    norm_num [lot_w4_conditionAbsoluteBOLD, Set.mem_Icc,
      langNetNonwordsIntercept, langNetSentencesEffect,
      langNetInductionIntercept, langNetInductionEffect,
      langNetSyllogisticIntercept, langNetSyllogisticEffect,
      langNetMatrixIntercept, langNetMatrixEffect]

theorem lot_w4_aphasia_exact_accuracies_and_tscore_ordering_matches_derived :
    (lot_w4_itemAccuracy lot_aphasia_SA_induction_problems.value 25 = 19 / 25 ∧
     lot_w4_itemAccuracy lot_aphasia_GS_induction_problems.value 40 = 39 / 40 ∧
     lot_w4_itemAccuracy lot_aphasia_SA_matrix_problems.value 30 = 5 / 6 ∧
     lot_w4_itemAccuracy lot_aphasia_GS_matrix_problems.value 30 = 13 / 15) ∧
    (lot_w4_itemAccuracy lot_aphasia_SA_induction_problems.value 25 <
       lot_w4_itemAccuracy lot_aphasia_GS_induction_problems.value 40 ∧
     lot_w4_itemAccuracy lot_aphasia_SA_matrix_problems.value 30 <
       lot_w4_itemAccuracy lot_aphasia_GS_matrix_problems.value 30 ∧
     lot_w5_tScore_z matrixTScoreGS < lot_w5_tScore_z matrixTScoreSA) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, aphasic_induction_consistent⟩ <;>
    norm_num [lot_w4_itemAccuracy, lot_w5_tScore_z,
      lot_aphasia_SA_induction_problems, lot_aphasia_GS_induction_problems,
      lot_aphasia_SA_matrix_problems, lot_aphasia_GS_matrix_problems,
      matrixTScoreGS, matrixTScoreSA, matrixTScoreNorm, matrixTScoreSD]

theorem lot_s991_contrast_recovery_and_ratio_enclosure_matches_derived :
    (∀ intercept effect : ℚ,
      lot_w4_conditionAbsoluteBOLD intercept effect - intercept = effect) ∧
    langNetSentencesEffect / langNetInductionEffect = 15518 / 2601 ∧
    (langNetSentencesEffect / langNetInductionEffect) ∈
      Set.Icc (596 / 100 : ℚ) (597 / 100) ∧
    langNetSentencesEffect / langNetMatrixEffect = 15518 / 1533 ∧
    (langNetSentencesEffect / langNetMatrixEffect) ∈
      Set.Icc (1012 / 100 : ℚ) (1013 / 100) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨?_,
          by norm_num [langNetSentencesEffect, langNetInductionEffect],
          by rw [Set.mem_Icc]; norm_num [langNetSentencesEffect, langNetInductionEffect],
          by norm_num [langNetSentencesEffect, langNetMatrixEffect],
          by rw [Set.mem_Icc]; norm_num [langNetSentencesEffect, langNetMatrixEffect],
          aphasic_induction_consistent⟩
  intro intercept effect
  unfold lot_w4_conditionAbsoluteBOLD
  ring

theorem lot_s991_aphasia_pooled_accuracy_and_zscore_mean_matches_derived :
    lot_w4_itemAccuracy
      (lot_aphasia_SA_induction_problems.value + lot_aphasia_GS_induction_problems.value)
      (25 + 40) = 58 / 65 ∧
    (58 / 65 : ℚ) ∈ Set.Icc (89 / 100 : ℚ) (90 / 100) ∧
    lot_w4_itemAccuracy
      (lot_aphasia_SA_matrix_problems.value + lot_aphasia_GS_matrix_problems.value)
      (30 + 30) = 17 / 20 ∧
    (lot_w5_tScore_z matrixTScoreSA + lot_w5_tScore_z matrixTScoreGS) / 2 = 41 / 20 ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨by norm_num [lot_w4_itemAccuracy, lot_aphasia_SA_induction_problems,
                       lot_aphasia_GS_induction_problems],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [lot_w4_itemAccuracy, lot_aphasia_SA_matrix_problems,
                       lot_aphasia_GS_matrix_problems],
          by norm_num [lot_w5_tScore_z, matrixTScoreSA, matrixTScoreGS,
                       matrixTScoreNorm, matrixTScoreSD],
          aphasic_induction_consistent⟩

theorem lot_s995_tscore_reconstruction_and_syllogistic_contrast_matches_derived :
    (∀ t : ℚ, matrixTScoreNorm + lot_w5_tScore_z t * matrixTScoreSD = t) ∧
    lot_w5_tScore_z matrixTScoreSA - lot_w5_tScore_z matrixTScoreGS = 1 / 2 ∧
    (-langNetSyllogisticEffect) / langNetSentencesEffect = 222 / 7759 ∧
    (222 / 7759 : ℚ) ∈ Set.Icc (28 / 1000 : ℚ) (29 / 1000) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨?_,
          by norm_num [lot_w5_tScore_z, matrixTScoreSA, matrixTScoreGS,
                       matrixTScoreNorm, matrixTScoreSD],
          by norm_num [langNetSyllogisticEffect, langNetSentencesEffect],
          by rw [Set.mem_Icc]; norm_num,
          aphasic_induction_consistent⟩
  intro t
  unfold lot_w5_tScore_z matrixTScoreNorm matrixTScoreSD
  ring

theorem lot_s995_item_complement_and_study_sample_totals_matches_derived :
    (∀ solved : ℚ,
      lot_w4_itemAccuracy solved 25 + lot_w4_itemAccuracy (25 - solved) 25 = 1) ∧
    lot_w4_itemAccuracy (25 - lot_aphasia_SA_induction_problems.value) 25 = 6 / 25 ∧
    lot_w4_itemAccuracy (40 - lot_aphasia_GS_induction_problems.value) 40 = 1 / 40 ∧
    lot_fmri_participants.value + lot_aphasia_participants.value +
      lot_aphasia_controls.value = 71 ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨?_,
          by norm_num [lot_w4_itemAccuracy, lot_aphasia_SA_induction_problems],
          by norm_num [lot_w4_itemAccuracy, lot_aphasia_GS_induction_problems],
          by norm_num [lot_fmri_participants, lot_aphasia_participants, lot_aphasia_controls],
          aphasic_induction_consistent⟩
  intro solved
  unfold lot_w4_itemAccuracy
  ring

theorem lot_s999_bold_contrast_difference_and_deduction_span_matches_derived :
    (∀ intercept β₁ β₂ : ℚ,
      lot_w4_conditionAbsoluteBOLD intercept β₁ -
        lot_w4_conditionAbsoluteBOLD intercept β₂ = β₁ - β₂) ∧
    langNetSentencesEffect - langNetInductionEffect = 12917 / 10000 ∧
    langNetMatrixEffect - langNetSyllogisticEffect = 1977 / 10000 ∧
    (langNetMatrixEffect - langNetSyllogisticEffect) / langNetSentencesEffect = 1977 / 15518 ∧
    (1977 / 15518 : ℚ) ∈ Set.Icc (127 / 1000 : ℚ) (128 / 1000) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨?_,
          by norm_num [langNetSentencesEffect, langNetInductionEffect],
          by norm_num [langNetMatrixEffect, langNetSyllogisticEffect],
          by norm_num [langNetMatrixEffect, langNetSyllogisticEffect, langNetSentencesEffect],
          by rw [Set.mem_Icc]; norm_num,
          aphasic_induction_consistent⟩
  intro intercept β₁ β₂
  unfold lot_w4_conditionAbsoluteBOLD
  ring

theorem lot_s999_patient_composite_accuracy_and_control_cohort_ratio_matches_derived :
    lot_w4_itemAccuracy
      (lot_aphasia_SA_induction_problems.value + lot_aphasia_SA_matrix_problems.value)
      (25 + 30) = 4 / 5 ∧
    lot_w4_itemAccuracy
      (lot_aphasia_GS_induction_problems.value + lot_aphasia_GS_matrix_problems.value)
      (40 + 30) = 13 / 14 ∧
    (13 / 14 : ℚ) ∈ Set.Icc (92 / 100 : ℚ) (93 / 100) ∧
    lot_aphasia_controls.value / lot_aphasia_participants.value = 20 ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨by norm_num [lot_w4_itemAccuracy, lot_aphasia_SA_induction_problems,
                       lot_aphasia_SA_matrix_problems],
          by norm_num [lot_w4_itemAccuracy, lot_aphasia_GS_induction_problems,
                       lot_aphasia_GS_matrix_problems],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [lot_aphasia_controls, lot_aphasia_participants],
          aphasic_induction_consistent⟩

theorem lot_s1003_bold_shift_invariance_and_nonword_over_induction_margin_matches_derived :
    (∀ c intercept β : ℚ,
      lot_w4_conditionAbsoluteBOLD (intercept + c) (β - c) =
        lot_w4_conditionAbsoluteBOLD intercept β) ∧
    langNetNonwordsIntercept -
      lot_w4_conditionAbsoluteBOLD langNetInductionIntercept langNetInductionEffect =
      3398 / 10000 ∧
    (langNetNonwordsIntercept -
      lot_w4_conditionAbsoluteBOLD langNetInductionIntercept langNetInductionEffect) /
      langNetNonwordsIntercept = 3398 / 7407 ∧
    (3398 / 7407 : ℚ) ∈ Set.Icc (458 / 1000 : ℚ) (459 / 1000) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨by intro c intercept β; unfold lot_w4_conditionAbsoluteBOLD; ring,
          by norm_num [lot_w4_conditionAbsoluteBOLD, langNetNonwordsIntercept,
                       langNetInductionIntercept, langNetInductionEffect],
          by norm_num [lot_w4_conditionAbsoluteBOLD, langNetNonwordsIntercept,
                       langNetInductionIntercept, langNetInductionEffect],
          by rw [Set.mem_Icc]; norm_num,
          aphasic_induction_consistent⟩

theorem lot_s1003_item_accuracy_scaling_and_matrix_error_rates_matches_derived :
    (∀ c solved total : ℚ, c ≠ 0 →
      lot_w4_itemAccuracy (c * solved) (c * total) = lot_w4_itemAccuracy solved total) ∧
    lot_w4_itemAccuracy (30 - lot_aphasia_SA_matrix_problems.value) 30 = 1 / 6 ∧
    lot_w4_itemAccuracy (30 - lot_aphasia_GS_matrix_problems.value) 30 = 2 / 15 ∧
    (2 / 15 : ℚ) ∈ Set.Icc (13 / 100 : ℚ) (14 / 100) ∧
    lot_w4_itemAccuracy
      (60 - (lot_aphasia_SA_matrix_problems.value + lot_aphasia_GS_matrix_problems.value)) 60 =
      3 / 20 ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨?_,
          by norm_num [lot_w4_itemAccuracy, lot_aphasia_SA_matrix_problems],
          by norm_num [lot_w4_itemAccuracy, lot_aphasia_GS_matrix_problems],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [lot_w4_itemAccuracy, lot_aphasia_SA_matrix_problems,
                       lot_aphasia_GS_matrix_problems],
          aphasic_induction_consistent⟩
  intro c solved total hc
  unfold lot_w4_itemAccuracy
  exact mul_div_mul_left solved total hc

theorem lot_s1007_tscore_difference_scaling_and_patient_tscore_gap_matches_derived :
    (∀ t₁ t₂ : ℚ,
      lot_w5_tScore_z t₁ - lot_w5_tScore_z t₂ = (t₁ - t₂) / matrixTScoreSD) ∧
    matrixTScoreSA - matrixTScoreGS = 5 ∧
    lot_w5_tScore_z matrixTScoreSA - lot_w5_tScore_z matrixTScoreGS = 1 / 2 ∧
    matrixTScoreGS / matrixTScoreSA = 68 / 73 ∧
    (68 / 73 : ℚ) ∈ Set.Icc (93 / 100 : ℚ) (94 / 100) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨by intro t₁ t₂; unfold lot_w5_tScore_z matrixTScoreNorm matrixTScoreSD; ring,
          by norm_num [matrixTScoreSA, matrixTScoreGS],
          by norm_num [lot_w5_tScore_z, matrixTScoreSA, matrixTScoreGS,
                       matrixTScoreNorm, matrixTScoreSD],
          by norm_num [matrixTScoreSA, matrixTScoreGS],
          by rw [Set.mem_Icc]; norm_num,
          aphasic_induction_consistent⟩

theorem lot_s1007_bold_intercept_cancellation_and_syllogistic_matrix_gap_matches_derived :
    (∀ i e₁ e₂ : ℚ,
      lot_w4_conditionAbsoluteBOLD i e₁ - lot_w4_conditionAbsoluteBOLD i e₂ = e₁ - e₂) ∧
    lot_w4_conditionAbsoluteBOLD langNetSyllogisticIntercept langNetSyllogisticEffect -
      lot_w4_conditionAbsoluteBOLD langNetMatrixIntercept langNetMatrixEffect = 9809 / 5000 ∧
    (9809 / 5000 : ℚ) ∈ Set.Icc (196 / 100 : ℚ) (197 / 100) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨by intro i e₁ e₂; unfold lot_w4_conditionAbsoluteBOLD; ring,
          by norm_num [lot_w4_conditionAbsoluteBOLD, langNetSyllogisticIntercept,
                       langNetSyllogisticEffect, langNetMatrixIntercept, langNetMatrixEffect],
          by rw [Set.mem_Icc]; norm_num,
          aphasic_induction_consistent⟩

theorem lot_s1011_bold_convex_gap_matches_derived :
    (∀ w i₁ e₁ i₂ e₂ : ℚ,
      lot_w4_conditionAbsoluteBOLD (w * i₁ + (1 - w) * i₂) (w * e₁ + (1 - w) * e₂) =
        w * lot_w4_conditionAbsoluteBOLD i₁ e₁ + (1 - w) * lot_w4_conditionAbsoluteBOLD i₂ e₂) ∧
    lot_w4_conditionAbsoluteBOLD langNetNonwordsIntercept langNetSentencesEffect -
      lot_w4_conditionAbsoluteBOLD langNetMatrixIntercept langNetMatrixEffect = 11813 / 5000 ∧
    (11813 / 5000 : ℚ) ∈ Set.Icc (236 / 100 : ℚ) (237 / 100) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨by intro w i₁ e₁ i₂ e₂; unfold lot_w4_conditionAbsoluteBOLD; ring,
          by norm_num [lot_w4_conditionAbsoluteBOLD, langNetNonwordsIntercept,
                       langNetSentencesEffect, langNetMatrixIntercept, langNetMatrixEffect],
          by rw [Set.mem_Icc]; norm_num,
          aphasic_induction_consistent⟩

theorem lot_s1011_tscore_midpoint_matches_derived :
    (∀ t₁ t₂ : ℚ,
      lot_w5_tScore_z ((t₁ + t₂) / 2) = (lot_w5_tScore_z t₁ + lot_w5_tScore_z t₂) / 2) ∧
    (matrixTScoreSA + matrixTScoreGS) / 2 = 141 / 2 ∧
    lot_w5_tScore_z ((matrixTScoreSA + matrixTScoreGS) / 2) = 41 / 20 ∧
    (41 / 20 : ℚ) ∈ Set.Icc (2 : ℚ) (21 / 10) ∧
    lot_aphasia_GS_induction_problems.value / lot_aphasia_SA_induction_problems.value = 39 / 19 ∧
    (39 / 19 : ℚ) ∈ Set.Icc (205 / 100 : ℚ) (206 / 100) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) := by
  refine ⟨by intro t₁ t₂; unfold lot_w5_tScore_z matrixTScoreNorm matrixTScoreSD; ring,
          by norm_num [matrixTScoreSA, matrixTScoreGS],
          by norm_num [lot_w5_tScore_z, matrixTScoreNorm, matrixTScoreSD, matrixTScoreSA, matrixTScoreGS],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [lot_aphasia_GS_induction_problems, lot_aphasia_SA_induction_problems],
          by rw [Set.mem_Icc]; norm_num,
          aphasic_induction_consistent⟩

example : ¬ (6 * langNetInductionEffect < langNetSentencesEffect) := by
  norm_num [langNetInductionEffect, langNetSentencesEffect]

example :
    lot_aphasia_SA_induction_problems.dimension = Dimension.dimensionless ∧
    lot_fmri_participants.dimension = Dimension.dimensionless :=
  ⟨rfl, rfl⟩

example : anchoringScope.length = 3 := rfl

example : 0 < langNetInductionEffect := by norm_num [langNetInductionEffect]

assert_pure_kernel lot_val_fmri_dissociation_matches_derived
assert_pure_kernel lot_val_aphasic_sparing_matches_derived
assert_pure_kernel lot_w5_alphabet_relativity_and_falsifier_matches_derived
assert_pure_kernel lot_w5_cohort_census_and_normed_scores_matches_derived
assert_pure_kernel lot_w4_bold_condition_levels_and_deduction_bounds_matches_derived
assert_pure_kernel lot_w4_aphasia_exact_accuracies_and_tscore_ordering_matches_derived
assert_pure_kernel lot_s991_contrast_recovery_and_ratio_enclosure_matches_derived
assert_pure_kernel lot_s991_aphasia_pooled_accuracy_and_zscore_mean_matches_derived
assert_pure_kernel lot_s995_tscore_reconstruction_and_syllogistic_contrast_matches_derived
assert_pure_kernel lot_s995_item_complement_and_study_sample_totals_matches_derived
assert_pure_kernel lot_s999_bold_contrast_difference_and_deduction_span_matches_derived
assert_pure_kernel lot_s999_patient_composite_accuracy_and_control_cohort_ratio_matches_derived
assert_pure_kernel lot_s1003_bold_shift_invariance_and_nonword_over_induction_margin_matches_derived
assert_pure_kernel lot_s1003_item_accuracy_scaling_and_matrix_error_rates_matches_derived
assert_pure_kernel lot_s1007_tscore_difference_scaling_and_patient_tscore_gap_matches_derived
assert_pure_kernel lot_s1007_bold_intercept_cancellation_and_syllogistic_matrix_gap_matches_derived
assert_pure_kernel lot_s1011_bold_convex_gap_matches_derived
assert_pure_kernel lot_s1011_tscore_midpoint_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry language_effect_brackets_induction
assert_no_sorry induction_condition_below_nonword_control
assert_no_sorry deduction_effects_within_tenth_of_language
assert_no_sorry syllogistic_deduction_effect_negative
assert_no_sorry syllogistic_intercept_exceeds_language_effect
assert_no_sorry aphasia_matrix_above_population_mean
assert_no_sorry aphasia_induction_above_seventy_percent
assert_no_sorry aphasia_matrix_above_eighty_percent
assert_no_sorry aphasic_induction_consistent
assert_no_sorry lot_dissociation_falsifier
assert_no_sorry lot_val_fmri_dissociation_matches_derived
assert_no_sorry lot_val_aphasic_sparing_matches_derived
assert_no_sorry lot_w5_alphabet_relativity_and_falsifier_matches_derived
assert_no_sorry lot_w5_cohort_census_and_normed_scores_matches_derived
assert_no_sorry lot_w4_bold_condition_levels_and_deduction_bounds_matches_derived
assert_no_sorry lot_w4_aphasia_exact_accuracies_and_tscore_ordering_matches_derived
assert_no_sorry lot_s991_contrast_recovery_and_ratio_enclosure_matches_derived
assert_no_sorry lot_s991_aphasia_pooled_accuracy_and_zscore_mean_matches_derived
assert_no_sorry lot_s995_tscore_reconstruction_and_syllogistic_contrast_matches_derived
assert_no_sorry lot_s995_item_complement_and_study_sample_totals_matches_derived
assert_no_sorry lot_s999_bold_contrast_difference_and_deduction_span_matches_derived
assert_no_sorry lot_s999_patient_composite_accuracy_and_control_cohort_ratio_matches_derived
assert_no_sorry lot_s1003_bold_shift_invariance_and_nonword_over_induction_margin_matches_derived
assert_no_sorry lot_s1003_item_accuracy_scaling_and_matrix_error_rates_matches_derived
assert_no_sorry lot_s1007_tscore_difference_scaling_and_patient_tscore_gap_matches_derived
assert_no_sorry lot_s1007_bold_intercept_cancellation_and_syllogistic_matrix_gap_matches_derived
assert_no_sorry lot_s1011_bold_convex_gap_matches_derived
assert_no_sorry lot_s1011_tscore_midpoint_matches_derived
assert_pure_kernel language_effect_brackets_induction
assert_pure_kernel induction_condition_below_nonword_control
assert_pure_kernel deduction_effects_within_tenth_of_language
assert_pure_kernel syllogistic_deduction_effect_negative
assert_pure_kernel aphasia_matrix_above_population_mean
assert_pure_kernel aphasia_induction_above_seventy_percent
assert_pure_kernel lot_dissociation_falsifier
assert_pure_kernel lot_val_fmri_dissociation_matches_derived
assert_pure_kernel lot_val_aphasic_sparing_matches_derived
assert_pure_kernel lot_w5_alphabet_relativity_and_falsifier_matches_derived
assert_pure_kernel lot_w5_cohort_census_and_normed_scores_matches_derived
assert_pure_kernel lot_w4_bold_condition_levels_and_deduction_bounds_matches_derived
assert_pure_kernel lot_w4_aphasia_exact_accuracies_and_tscore_ordering_matches_derived
assert_pure_kernel lot_s991_contrast_recovery_and_ratio_enclosure_matches_derived
assert_pure_kernel lot_s991_aphasia_pooled_accuracy_and_zscore_mean_matches_derived
assert_pure_kernel lot_s995_tscore_reconstruction_and_syllogistic_contrast_matches_derived
assert_pure_kernel lot_s995_item_complement_and_study_sample_totals_matches_derived
assert_pure_kernel lot_s999_bold_contrast_difference_and_deduction_span_matches_derived
assert_pure_kernel lot_s999_patient_composite_accuracy_and_control_cohort_ratio_matches_derived
assert_pure_kernel lot_s1003_bold_shift_invariance_and_nonword_over_induction_margin_matches_derived
assert_pure_kernel lot_s1003_item_accuracy_scaling_and_matrix_error_rates_matches_derived
assert_pure_kernel lot_s1007_tscore_difference_scaling_and_patient_tscore_gap_matches_derived
assert_pure_kernel lot_s1007_bold_intercept_cancellation_and_syllogistic_matrix_gap_matches_derived
assert_pure_kernel lot_s1011_bold_convex_gap_matches_derived
assert_pure_kernel lot_s1011_tscore_midpoint_matches_derived
end PhysProof
