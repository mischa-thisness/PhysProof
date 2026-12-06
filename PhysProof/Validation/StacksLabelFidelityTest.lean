import PhysProof.Validation.VericodingTest
import PhysProof.Util.AssertPureKernel

/-! Stacks Label Fidelity (a third corpus) — A third corpus beside the two in `VericodingTest.lean`: a two-pass review of tag labels in Axiom Math's Lean formalization of the Stacks. -/

set_option linter.style.longLine false

namespace PhysProof

def stacksFidelity_core_lines : Measurement where
  experimentName := "AxiomMath/Stacks StacksCore, lines of Lean"
  source := "AxiomMath/Stacks at commit 5ed82d14634e8d9576bb844c7bd4e3da66d450e7; newline count over StacksCore/**/*.lean, PhysProof measurement 2026-11-12"
  doi := ""
  year := 2026
  value := 37374
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def stacksFidelity_frontier_lines : Measurement where
  experimentName := "AxiomMath/Stacks StacksFrontier, lines of Lean"
  source := "AxiomMath/Stacks at commit 5ed82d14634e8d9576bb844c7bd4e3da66d450e7; newline count over StacksFrontier/**/*.lean, PhysProof measurement 2026-11-12"
  doi := ""
  year := 2026
  value := 18018675
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem stacksFidelity_unreviewed_to_reviewed_line_ratio :
    480 * stacksFidelity_core_lines.value < stacksFidelity_frontier_lines.value ∧
    stacksFidelity_frontier_lines.value < 483 * stacksFidelity_core_lines.value := by
  constructor <;> norm_num [stacksFidelity_core_lines, stacksFidelity_frontier_lines]

theorem stacksFidelity_reviewed_line_share_bracket :
    (1 : ℚ) / 500 <
        stacksFidelity_core_lines.value /
          (stacksFidelity_core_lines.value + stacksFidelity_frontier_lines.value) ∧
    stacksFidelity_core_lines.value /
          (stacksFidelity_core_lines.value + stacksFidelity_frontier_lines.value) <
        1 / 400 := by
  constructor <;> norm_num [stacksFidelity_core_lines, stacksFidelity_frontier_lines]

def stacksFidelity_sample_total : Measurement where
  experimentName := "Stacks label review, sampled declarations, both tiers"
  source := "PhysProof hash-ordered sample of tagged theorem and lemma rows, AxiomMath/Stacks at 5ed82d14, drawn 2026-11-07"
  doi := ""
  year := 2026
  value := 32
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def stacksFidelity_frontier_sample : Measurement where
  experimentName := "Stacks label review, sampled declarations, StacksFrontier"
  source := "PhysProof hash-ordered sample, first 24 distinct StacksFrontier tags, AxiomMath/Stacks at 5ed82d14, drawn 2026-11-07"
  doi := ""
  year := 2026
  value := 24
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def stacksFidelity_core_sample : Measurement where
  experimentName := "Stacks label review, sampled declarations, StacksCore"
  source := "PhysProof hash-ordered sample, first 8 distinct StacksCore tags, AxiomMath/Stacks at 5ed82d14, drawn 2026-11-07"
  doi := ""
  year := 2026
  value := 8
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem stacksFidelity_sample_partition :
    stacksFidelity_frontier_sample.value + stacksFidelity_core_sample.value =
      stacksFidelity_sample_total.value := by
  norm_num [stacksFidelity_frontier_sample, stacksFidelity_core_sample,
    stacksFidelity_sample_total]

def stacksFidelity_frontier_overstated_agreed : Measurement where
  experimentName := "Stacks unreviewed tier, labels overstating scope, both review passes"
  source := "PhysProof two-pass agent review (2026-11-07 and 2026-11-12) of AxiomMath/Stacks at 5ed82d14 against the Stacks Project at a5811b23 (PhysProof-early archive: claude-stacks-label-fidelity-2026-11-12 two-pass-summary.json)"
  doi := ""
  year := 2026
  value := 5
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def stacksFidelity_frontier_overstated_either : Measurement where
  experimentName := "Stacks unreviewed tier, labels overstating scope, either review pass"
  source := "PhysProof two-pass agent review (2026-11-07 and 2026-11-12) of AxiomMath/Stacks at 5ed82d14 against the Stacks Project at a5811b23 (PhysProof-early archive: claude-stacks-label-fidelity-2026-11-12 two-pass-summary.json)"
  doi := ""
  year := 2026
  value := 6
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def stacksFidelity_core_overstated_either : Measurement where
  experimentName := "Stacks human-reviewed tier, labels overstating scope, either review pass"
  source := "PhysProof two-pass agent review (2026-11-07 and 2026-11-12) of AxiomMath/Stacks at 5ed82d14 against the Stacks Project at a5811b23 (PhysProof-early archive: claude-stacks-label-fidelity-2026-11-12 two-pass-summary.json)"
  doi := ""
  year := 2026
  value := 0
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem stacksFidelity_passes_nested :
    stacksFidelity_frontier_overstated_agreed.value ≤
        stacksFidelity_frontier_overstated_either.value ∧
    stacksFidelity_frontier_overstated_either.value ≤
        stacksFidelity_frontier_sample.value ∧
    stacksFidelity_frontier_overstated_either.value -
        stacksFidelity_frontier_overstated_agreed.value = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [stacksFidelity_frontier_overstated_agreed,
      stacksFidelity_frontier_overstated_either, stacksFidelity_frontier_sample]

theorem stacksFidelity_agreed_rate_bracket :
    stacksFidelity_frontier_overstated_agreed.value /
        stacksFidelity_frontier_sample.value = 5 / 24 ∧
    (20 : ℚ) / 100 < 5 / 24 ∧ (5 : ℚ) / 24 < 21 / 100 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [stacksFidelity_frontier_overstated_agreed, stacksFidelity_frontier_sample]

theorem stacksFidelity_either_rate :
    stacksFidelity_frontier_overstated_either.value /
        stacksFidelity_frontier_sample.value = 1 / 4 := by
  norm_num [stacksFidelity_frontier_overstated_either, stacksFidelity_frontier_sample]

theorem stacksFidelity_core_below_frontier :
    stacksFidelity_core_overstated_either.value <
      stacksFidelity_frontier_overstated_agreed.value := by
  norm_num [stacksFidelity_core_overstated_either, stacksFidelity_frontier_overstated_agreed]

def stacksFidelity_cohenKappa (both onlyA onlyB neither : ℚ) : ℚ :=
  let n := both + onlyA + onlyB + neither
  let observed := (both + neither) / n
  let chance :=
    ((both + onlyA) * (both + onlyB) + (neither + onlyB) * (neither + onlyA)) / (n * n)
  (observed - chance) / (1 - chance)

theorem stacksFidelity_reviewer_agreement :
    stacksFidelity_cohenKappa stacksFidelity_frontier_overstated_agreed.value 0
        (stacksFidelity_frontier_overstated_either.value -
          stacksFidelity_frontier_overstated_agreed.value)
        (stacksFidelity_frontier_sample.value -
          stacksFidelity_frontier_overstated_either.value) = 15 / 17 ∧
    (88 : ℚ) / 100 < 15 / 17 := by
  constructor <;>
    norm_num [stacksFidelity_cohenKappa, stacksFidelity_frontier_overstated_agreed,
      stacksFidelity_frontier_overstated_either, stacksFidelity_frontier_sample]

inductive StacksLabelOverstatementExperiment : Type

noncomputable instance : TestablePrediction StacksLabelOverstatementExperiment where
  theoreticalBound := Set.Icc 2 12
  measurement := stacksFidelity_frontier_overstated_agreed

theorem stacksFidelity_label_overstatement_consistent :
    TestablePrediction.isConsistent (alpha := StacksLabelOverstatementExperiment) := by
  change stacksFidelity_frontier_overstated_agreed.consistentWith (Set.Icc 2 12)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [stacksFidelity_frontier_overstated_agreed] <;> norm_num

theorem stacksFidelity_either_in_band :
    stacksFidelity_frontier_overstated_either.consistentWith (Set.Icc 2 12) := by
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [stacksFidelity_frontier_overstated_either] <;> norm_num

theorem stacksFidelity_falsifies_label_means_scope (T : Prop)
    (hT : T → stacksFidelity_frontier_overstated_agreed.value = 0) : ¬ T :=
  fun t => absurd (hT t) (by norm_num [stacksFidelity_frontier_overstated_agreed])

theorem stacksFidelity_three_corpora_above_fifteen_percent :
    (15 : ℚ) / 100 < physproofSpecFailures / physproofKernelAccepted ∧
    (15 : ℚ) / 100 < vericoding_weak_spec_share + vericoding_poor_translation_share ∧
    (15 : ℚ) / 100 <
      stacksFidelity_frontier_overstated_agreed.value / stacksFidelity_frontier_sample.value := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [physproofSpecFailures, physproofKernelAccepted, vericoding_weak_spec_share,
      vericoding_poor_translation_share, stacksFidelity_frontier_overstated_agreed,
      stacksFidelity_frontier_sample]

def stacksFidelityAnchoringScope : List String :=
  [ "MEASURED: line counts of the two tiers of AxiomMath/Stacks at commit 5ed82d14; a hash-ordered sample of 32 tagged theorem and lemma rows; and two review passes' verdicts on whether each label, read alone, claims more of its Stacks tag than the declaration proves (5 of 24 agreed and 1 disputed in the unreviewed tier, 0 of 8 in the reviewed tier)."
  , "LIMITS: the reviewers are AI agents of one model family and no mathematician checked an item; both passes read the same items, so their agreement is not a sampling interval; tagged definitions and add_to_stacks registrations were not sampled; nothing was compiled, so kernel acceptance is Axiom Math's claim."
  , "NOT CLAIMED: that any sampled statement is false (both passes judged all 32 sound); that the reviewed and unreviewed tiers differ (0 of 8 against 5 of 24 is not significant); that label overstatement is the same quantity as the spec-level failure of VericodingTest.lean; that the tier-wide rate exceeds 15 percent; or that any theorem in PhysProof depends on a Stacks declaration." ]

assert_pure_kernel stacksFidelity_unreviewed_to_reviewed_line_ratio
assert_pure_kernel stacksFidelity_reviewed_line_share_bracket
assert_pure_kernel stacksFidelity_sample_partition
assert_pure_kernel stacksFidelity_passes_nested
assert_pure_kernel stacksFidelity_agreed_rate_bracket
assert_pure_kernel stacksFidelity_either_rate
assert_pure_kernel stacksFidelity_core_below_frontier
assert_pure_kernel stacksFidelity_reviewer_agreement
assert_pure_kernel stacksFidelity_label_overstatement_consistent
assert_pure_kernel stacksFidelity_either_in_band
assert_pure_kernel stacksFidelity_falsifies_label_means_scope
assert_pure_kernel stacksFidelity_three_corpora_above_fifteen_percent

end PhysProof
