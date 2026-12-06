import PhysProof.Validation.TestablePrediction
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Vericoding Validation (Tegmark IPAM 2026) — Empirical anchor for The Extractable Fraction, Compiled, the paper compiled from Max Tegmark's IPAM lecture "Neural network. -/

set_option linter.style.longLine false

namespace PhysProof

def dafnybench_program_count : Measurement where
  experimentName := "DafnyBench program count"
  source := "Loughridge, Sun, Ahrenbach, Cassano, Sun, Sheng, Mudide, Misu, Amin & Tegmark, DafnyBench, arXiv:2406.08467 (2024)"
  doi := "10.48550/arXiv.2406.08467"
  year := 2024
  value := 782
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def vericoding_spec_count_total : Measurement where
  experimentName := "Vericoding benchmark specification count, all languages"
  source := "Bursuc et al., A benchmark for vericoding, arXiv:2509.22908 (2025)"
  doi := "10.48550/arXiv.2509.22908"
  year := 2025
  value := 12504
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def vericoding_spec_count_dafny : Measurement where
  experimentName := "Vericoding benchmark specification count, Dafny"
  source := "Bursuc et al., A benchmark for vericoding, arXiv:2509.22908 (2025)"
  doi := "10.48550/arXiv.2509.22908"
  year := 2025
  value := 3029
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def vericoding_spec_count_verus : Measurement where
  experimentName := "Vericoding benchmark specification count, Verus"
  source := "Bursuc et al., A benchmark for vericoding, arXiv:2509.22908 (2025)"
  doi := "10.48550/arXiv.2509.22908"
  year := 2025
  value := 2334
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def vericoding_spec_count_lean : Measurement where
  experimentName := "Vericoding benchmark specification count, Lean"
  source := "Bursuc et al., A benchmark for vericoding, arXiv:2509.22908 (2025)"
  doi := "10.48550/arXiv.2509.22908"
  year := 2025
  value := 7141
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem vericoding_counts_add :
    vericoding_spec_count_dafny.value + vericoding_spec_count_verus.value +
      vericoding_spec_count_lean.value = vericoding_spec_count_total.value := by
  norm_num [vericoding_spec_count_dafny, vericoding_spec_count_verus,
    vericoding_spec_count_lean, vericoding_spec_count_total]

theorem vericoding_lean_majority :
    vericoding_spec_count_total.value < 2 * vericoding_spec_count_lean.value := by
  norm_num [vericoding_spec_count_total, vericoding_spec_count_lean]

theorem vericoding_language_order :
    vericoding_spec_count_verus.value < vericoding_spec_count_dafny.value ∧
    vericoding_spec_count_dafny.value < vericoding_spec_count_lean.value := by
  constructor <;>
    norm_num [vericoding_spec_count_verus, vericoding_spec_count_dafny,
      vericoding_spec_count_lean]

theorem vericoding_dafny_exceeds_dafnybench :
    dafnybench_program_count.value < vericoding_spec_count_dafny.value := by
  norm_num [dafnybench_program_count, vericoding_spec_count_dafny]

def yao_lean_subset_count : Measurement where
  experimentName := "Yao 2026 Lean evaluation subset, specification count"
  source := "Yao, Automating Formal Verification with Agent-Guided Tree Search, arXiv:2605.27485 (2026)"
  doi := "10.48550/arXiv.2605.27485"
  year := 2026
  value := 423
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def yao_subset_bignum : Measurement where
  experimentName := "Yao 2026 subset, bignum specification count"
  source := "Yao, Automating Formal Verification with Agent-Guided Tree Search, arXiv:2605.27485 (2026)"
  doi := "10.48550/arXiv.2605.27485"
  year := 2026
  value := 62
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def yao_subset_verified_cogen : Measurement where
  experimentName := "Yao 2026 subset, verified_cogen specification count"
  source := "Yao, Automating Formal Verification with Agent-Guided Tree Search, arXiv:2605.27485 (2026)"
  doi := "10.48550/arXiv.2605.27485"
  year := 2026
  value := 172
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def yao_subset_verina : Measurement where
  experimentName := "Yao 2026 subset, verina specification count"
  source := "Yao, Automating Formal Verification with Agent-Guided Tree Search, arXiv:2605.27485 (2026)"
  doi := "10.48550/arXiv.2605.27485"
  year := 2026
  value := 189
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem yao_subset_counts_add :
    yao_subset_bignum.value + yao_subset_verified_cogen.value +
      yao_subset_verina.value = yao_lean_subset_count.value := by
  norm_num [yao_subset_bignum, yao_subset_verified_cogen, yao_subset_verina,
    yao_lean_subset_count]

theorem yao_subset_fraction_bracket :
    16 * yao_lean_subset_count.value < vericoding_spec_count_lean.value ∧
    vericoding_spec_count_lean.value < 17 * yao_lean_subset_count.value := by
  constructor <;> norm_num [yao_lean_subset_count, vericoding_spec_count_lean]

theorem yao_subset_order :
    yao_subset_bignum.value < yao_subset_verified_cogen.value ∧
    yao_subset_verified_cogen.value < yao_subset_verina.value := by
  constructor <;>
    norm_num [yao_subset_bignum, yao_subset_verified_cogen, yao_subset_verina]

def mips_task_count : Measurement where
  experimentName := "MIPS benchmark task count"
  source := "Michaud et al., Opening the AI black box: program synthesis via mechanistic interpretability, arXiv:2402.05110 (2024)"
  doi := "10.48550/arXiv.2402.05110"
  year := 2024
  value := 62
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mips_tasks_solved : Measurement where
  experimentName := "Number of tasks solved by MIPS"
  source := "Michaud et al., Opening the AI black box: program synthesis via mechanistic interpretability, arXiv:2402.05110 (2024)"
  doi := "10.48550/arXiv.2402.05110"
  year := 2024
  value := 32
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gpt4_tasks_solved : Measurement where
  experimentName := "Number of tasks solved by GPT-4 (MIPS benchmark)"
  source := "Michaud et al., Opening the AI black box: program synthesis via mechanistic interpretability, arXiv:2402.05110 (2024)"
  doi := "10.48550/arXiv.2402.05110"
  year := 2024
  value := 30
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mips_only_tasks : Measurement where
  experimentName := "Number of tasks solved by MIPS but not GPT-4"
  source := "Michaud et al., Opening the AI black box: program synthesis via mechanistic interpretability, arXiv:2402.05110 (2024)"
  doi := "10.48550/arXiv.2402.05110"
  year := 2024
  value := 13
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem mips_solved_over_half :
    mips_task_count.value < 2 * mips_tasks_solved.value := by
  norm_num [mips_task_count, mips_tasks_solved]

theorem mips_beats_gpt4 :
    gpt4_tasks_solved.value < mips_tasks_solved.value := by
  norm_num [gpt4_tasks_solved, mips_tasks_solved]

theorem mips_overlap_fits_gpt4 :
    mips_tasks_solved.value - mips_only_tasks.value ≤ gpt4_tasks_solved.value := by
  norm_num [mips_tasks_solved, mips_only_tasks, gpt4_tasks_solved]

theorem mips_gpt4_union_le_tasks :
    mips_tasks_solved.value + gpt4_tasks_solved.value -
      (mips_tasks_solved.value - mips_only_tasks.value) ≤ mips_task_count.value := by
  norm_num [mips_tasks_solved, gpt4_tasks_solved, mips_only_tasks, mips_task_count]

def feynman_equation_count : Measurement where
  experimentName := "Feynman Symbolic Regression Database, equation count (main set)"
  source := "Udrescu & Tegmark, AI Feynman, Science Advances 6, eaay2631 (2020)"
  doi := "10.1126/sciadv.aay2631"
  year := 2020
  value := 100
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def aifeynman_solved : Measurement where
  experimentName := "Number of Feynman equations recovered by AI Feynman"
  source := "Udrescu & Tegmark, AI Feynman, Science Advances 6, eaay2631 (2020)"
  doi := "10.1126/sciadv.aay2631"
  year := 2020
  value := 100
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def eureqa_solved : Measurement where
  experimentName := "Number of Feynman equations recovered by Eureqa"
  source := "Udrescu & Tegmark, AI Feynman, Science Advances 6, eaay2631 (2020)"
  doi := "10.1126/sciadv.aay2631"
  year := 2020
  value := 71
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bonus_count : Measurement where
  experimentName := "Feynman bonus set, equation count"
  source := "Udrescu & Tegmark, AI Feynman, Science Advances 6, eaay2631 (2020)"
  doi := "10.1126/sciadv.aay2631"
  year := 2020
  value := 20
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def aifeynman_bonus_solved : Measurement where
  experimentName := "Number of bonus equations recovered by AI Feynman"
  source := "Udrescu & Tegmark, AI Feynman, Science Advances 6, eaay2631 (2020)"
  doi := "10.1126/sciadv.aay2631"
  year := 2020
  value := 18
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def eureqa_bonus_solved : Measurement where
  experimentName := "Number of bonus equations recovered by Eureqa"
  source := "Udrescu & Tegmark, AI Feynman, Science Advances 6, eaay2631 (2020)"
  doi := "10.1126/sciadv.aay2631"
  year := 2020
  value := 3
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem aifeynman_complete :
    aifeynman_solved.value = feynman_equation_count.value := by
  norm_num [aifeynman_solved, feynman_equation_count]

theorem eureqa_gap :
    eureqa_solved.value + 29 = feynman_equation_count.value := by
  norm_num [eureqa_solved, feynman_equation_count]

theorem bonus_not_complete :
    aifeynman_bonus_solved.value < bonus_count.value := by
  norm_num [aifeynman_bonus_solved, bonus_count]

theorem eureqa_bonus_gap :
    6 * eureqa_bonus_solved.value = aifeynman_bonus_solved.value := by
  norm_num [eureqa_bonus_solved, aifeynman_bonus_solved]

def engels_month_tasks : Measurement where
  experimentName := "Months-of-the-year task count"
  source := "Engels, Michaud, Liao, Gurnee & Tegmark, ICLR 2025, arXiv:2405.14860, Table 1"
  doi := "10.48550/arXiv.2405.14860"
  year := 2025
  value := 144
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def engels_weekday_tasks : Measurement where
  experimentName := "Days-of-the-week task count"
  source := "Engels, Michaud, Liao, Gurnee & Tegmark, ICLR 2025, arXiv:2405.14860, Table 1"
  doi := "10.48550/arXiv.2405.14860"
  year := 2025
  value := 49
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def llama3_month_correct : Measurement where
  experimentName := "Number of month problems correct, Llama 3"
  source := "Engels, Michaud, Liao, Gurnee & Tegmark, ICLR 2025, arXiv:2405.14860, Table 1"
  doi := "10.48550/arXiv.2405.14860"
  year := 2025
  value := 143
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def llama3_weekday_correct : Measurement where
  experimentName := "Number of weekday problems correct, Llama 3"
  source := "Engels, Michaud, Liao, Gurnee & Tegmark, ICLR 2025, arXiv:2405.14860, Table 1"
  doi := "10.48550/arXiv.2405.14860"
  year := 2025
  value := 29
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mistral_month_correct : Measurement where
  experimentName := "Number of month problems correct, Mistral"
  source := "Engels, Michaud, Liao, Gurnee & Tegmark, ICLR 2025, arXiv:2405.14860, Table 1"
  doi := "10.48550/arXiv.2405.14860"
  year := 2025
  value := 125
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mistral_weekday_correct : Measurement where
  experimentName := "Number of weekday problems correct, Mistral"
  source := "Engels, Michaud, Liao, Gurnee & Tegmark, ICLR 2025, arXiv:2405.14860, Table 1"
  doi := "10.48550/arXiv.2405.14860"
  year := 2025
  value := 31
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gpt2_month_correct : Measurement where
  experimentName := "Number of month problems correct, GPT-2"
  source := "Engels, Michaud, Liao, Gurnee & Tegmark, ICLR 2025, arXiv:2405.14860, Table 1"
  doi := "10.48550/arXiv.2405.14860"
  year := 2025
  value := 10
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gpt2_weekday_correct : Measurement where
  experimentName := "Number of weekday problems correct, GPT-2"
  source := "Engels, Michaud, Liao, Gurnee & Tegmark, ICLR 2025, arXiv:2405.14860, Table 1"
  doi := "10.48550/arXiv.2405.14860"
  year := 2025
  value := 8
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem engels_task_grids :
    engels_month_tasks.value = 12 * 12 ∧ engels_weekday_tasks.value = 7 * 7 := by
  constructor <;> norm_num [engels_month_tasks, engels_weekday_tasks]

theorem engels_counts_within_tasks :
    llama3_month_correct.value ≤ engels_month_tasks.value ∧
    mistral_month_correct.value ≤ engels_month_tasks.value ∧
    gpt2_month_correct.value ≤ engels_month_tasks.value ∧
    llama3_weekday_correct.value ≤ engels_weekday_tasks.value ∧
    mistral_weekday_correct.value ≤ engels_weekday_tasks.value ∧
    gpt2_weekday_correct.value ≤ engels_weekday_tasks.value := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [llama3_month_correct, mistral_month_correct, gpt2_month_correct,
      llama3_weekday_correct, mistral_weekday_correct, gpt2_weekday_correct,
      engels_month_tasks, engels_weekday_tasks]

theorem engels_months_near_perfect :
    (140 : ℚ) ≤ llama3_month_correct.value := by
  norm_num [llama3_month_correct]

theorem engels_weekdays_below_two_thirds :
    llama3_weekday_correct.value * 3 < engels_weekday_tasks.value * 2 := by
  norm_num [llama3_weekday_correct, engels_weekday_tasks]

def engels_llama3_month_rate : ℚ :=
  llama3_month_correct.value / engels_month_tasks.value

theorem engels_llama3_month_rate_eq : engels_llama3_month_rate = 143 / 144 := by
  norm_num [engels_llama3_month_rate, llama3_month_correct, engels_month_tasks]

theorem engels_weekday_ranking_reverses :
    mistral_month_correct.value < llama3_month_correct.value ∧
    llama3_weekday_correct.value < mistral_weekday_correct.value := by
  constructor <;>
    norm_num [mistral_month_correct, llama3_month_correct,
      llama3_weekday_correct, mistral_weekday_correct]

theorem engels_gpt2_at_chance :
    gpt2_month_correct.value * 12 ≤ engels_month_tasks.value ∧
    engels_weekday_tasks.value ≤ gpt2_weekday_correct.value * 7 := by
  constructor <;>
    norm_num [gpt2_month_correct, engels_month_tasks, engels_weekday_tasks,
      gpt2_weekday_correct]

def faults_findings_total : Measurement where
  experimentName := "Faults in Our Formal Benchmarking, defect findings count"
  source := "Ammanamanchi, Bhat & Biderman, Faults in Our Formal Benchmarking, arXiv:2606.29493 (2026)"
  doi := "10.48550/arXiv.2606.29493"
  year := 2026
  value := 4833
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def faults_findings_certified : Measurement where
  experimentName := "Faults in Our Formal Benchmarking, certified findings count"
  source := "Ammanamanchi, Bhat & Biderman, Faults in Our Formal Benchmarking, arXiv:2606.29493 (2026)"
  doi := "10.48550/arXiv.2606.29493"
  year := 2026
  value := 398
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem faults_certified_rate_bracket :
    (8 : ℚ) / 100 < faults_findings_certified.value / faults_findings_total.value ∧
    faults_findings_certified.value / faults_findings_total.value < (9 : ℚ) / 100 := by
  constructor <;> norm_num [faults_findings_certified, faults_findings_total]

def physproof_done_headline : Measurement where
  experimentName := "PhysProof headline done count (genuine + specified + axiom-discharged)"
  source := "PhysProof .proof-kind-summary.json (headline_done) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 657
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_genuine : Measurement where
  experimentName := "PhysProof genuine proof count"
  source := "PhysProof .proof-kind-summary.json (counts.genuine) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 557
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_specified : Measurement where
  experimentName := "PhysProof specified (conditional-form) closure count"
  source := "PhysProof .proof-kind-summary.json (counts.specified) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 21
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_axiom_discharged : Measurement where
  experimentName := "PhysProof axiom-discharged closure count"
  source := "PhysProof .proof-kind-summary.json (counts.axiom_discharged) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 79
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_vacuous : Measurement where
  experimentName := "PhysProof vacuous closure count"
  source := "PhysProof .proof-kind-summary.json (counts.vacuous) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 3
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_warrant_empty : Measurement where
  experimentName := "PhysProof warrant-empty closure count"
  source := "PhysProof .proof-kind-summary.json (counts.warrant_empty) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 13
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_inhabitation_only : Measurement where
  experimentName := "PhysProof inhabitation-only closure count"
  source := "PhysProof .proof-kind-summary.json (counts.inhabitation_only) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 7
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_permanent_sorrys : Measurement where
  experimentName := "PhysProof permanent-by-design sorry count"
  source := "PhysProof-early archive (CLAUDE.md § Current Project State and sorry-db stats.permanent at commit 2a36cb2d5, 2026-09-03)"
  doi := ""
  year := 2026
  value := 26
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_open_sorrys : Measurement where
  experimentName := "PhysProof open sorry count"
  source := "PhysProof .proof-kind-summary.json (counts.open) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 7
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem physproof_headline_partition :
    physproof_genuine.value + physproof_specified.value +
      physproof_axiom_discharged.value = physproof_done_headline.value := by
  norm_num [physproof_genuine, physproof_specified, physproof_axiom_discharged,
    physproof_done_headline]

theorem physproof_extractable_fraction :
    (physproof_genuine.value / physproof_done_headline.value : ℚ) = 557 / 657 := by
  norm_num [physproof_genuine, physproof_done_headline]

theorem physproof_extractable_fraction_bracket :
    (84 : ℚ) / 100 < 557 / 657 ∧ (557 : ℚ) / 657 < 85 / 100 := by
  constructor <;> norm_num

def physproofSpecFailures : ℚ := 21 + 79 + 3 + 13 + 7

def physproofKernelAccepted : ℚ := 657 + 3 + 13 + 7

theorem physproof_spec_failures_from_records :
    physproof_specified.value + physproof_axiom_discharged.value +
      physproof_vacuous.value + physproof_warrant_empty.value +
      physproof_inhabitation_only.value = physproofSpecFailures := by
  norm_num [physproof_specified, physproof_axiom_discharged, physproof_vacuous,
    physproof_warrant_empty, physproof_inhabitation_only, physproofSpecFailures]

theorem physproof_kernel_accepted_from_records :
    physproof_done_headline.value + physproof_vacuous.value +
      physproof_warrant_empty.value + physproof_inhabitation_only.value =
      physproofKernelAccepted := by
  norm_num [physproof_done_headline, physproof_vacuous, physproof_warrant_empty,
    physproof_inhabitation_only, physproofKernelAccepted]

theorem physproof_spec_failure_rate :
    physproofSpecFailures / physproofKernelAccepted = 123 / 680 := by
  norm_num [physproofSpecFailures, physproofKernelAccepted]

theorem physproof_spec_failure_bracket :
    (18 : ℚ) / 100 < 123 / 680 ∧ (123 : ℚ) / 680 < 19 / 100 := by
  constructor <;> norm_num

theorem physproof_axiom_discharge_dominates :
    physproofSpecFailures < 2 * physproof_axiom_discharged.value := by
  norm_num [physproofSpecFailures, physproof_axiom_discharged]

theorem physproof_minor_buckets_small :
    physproof_vacuous.value + physproof_warrant_empty.value +
      physproof_inhabitation_only.value <
      physproof_specified.value + physproof_axiom_discharged.value := by
  norm_num [physproof_vacuous, physproof_warrant_empty, physproof_inhabitation_only,
    physproof_specified, physproof_axiom_discharged]

theorem physproof_sorry_tokens :
    physproof_open_sorrys.value + physproof_permanent_sorrys.value = 33 := by
  norm_num [physproof_open_sorrys, physproof_permanent_sorrys]

theorem physproof_permanent_exceed_open :
    physproof_open_sorrys.value < physproof_permanent_sorrys.value := by
  norm_num [physproof_open_sorrys, physproof_permanent_sorrys]

def dafnybench_claude3opus_rate : ℚ := 68 / 100

def dafnybench_union_rate_2025 : ℚ := 96 / 100

def vericoding_union_rate_dafny : ℚ := 822 / 1000

def vericoding_union_rate_verus : ℚ := 443 / 1000

def vericoding_union_rate_lean : ℚ := 268 / 1000

def vericoding_weak_spec_share : ℚ := 9 / 100

def vericoding_poor_translation_share : ℚ := 15 / 100

def yao_gpt54_k50_rate : ℚ := 950 / 1000

def yao_gpt54_single_call_rate : ℚ := 246 / 1000

def yao_six_model_union_rate : ℚ := 322 / 1000

theorem vericoding_success_spec_defect_rate :
    vericoding_weak_spec_share + vericoding_poor_translation_share = 24 / 100 := by
  norm_num [vericoding_weak_spec_share, vericoding_poor_translation_share]

theorem spec_failure_is_not_negligible :
    (15 : ℚ) / 100 < 123 / 680 ∧ (15 : ℚ) / 100 < 24 / 100 := by
  constructor <;> norm_num

theorem vericoding_union_rates_ordered :
    vericoding_union_rate_lean < vericoding_union_rate_verus ∧
    vericoding_union_rate_verus < vericoding_union_rate_dafny := by
  constructor <;>
    norm_num [vericoding_union_rate_lean, vericoding_union_rate_verus,
      vericoding_union_rate_dafny]

theorem lean_union_below_dafny_third :
    3 * vericoding_union_rate_lean < vericoding_union_rate_dafny := by
  norm_num [vericoding_union_rate_lean, vericoding_union_rate_dafny]

theorem dafnybench_rate_climb :
    dafnybench_claude3opus_rate < dafnybench_union_rate_2025 := by
  norm_num [dafnybench_claude3opus_rate, dafnybench_union_rate_2025]

theorem yao_search_multiplier :
    3 * yao_gpt54_single_call_rate < yao_gpt54_k50_rate ∧
    yao_gpt54_k50_rate < 4 * yao_gpt54_single_call_rate := by
  constructor <;> norm_num [yao_gpt54_single_call_rate, yao_gpt54_k50_rate]

theorem yao_union_below_search :
    yao_six_model_union_rate < yao_gpt54_k50_rate := by
  norm_num [yao_six_model_union_rate, yao_gpt54_k50_rate]

def physproof_spec_failures_count : Measurement where
  experimentName := "PhysProof spec-level failure count among kernel-accepted closures"
  source := "PhysProof .proof-kind-summary.json (specified + axiom_discharged + vacuous + warrant_empty + inhabitation_only) at commit 2a36cb2d5, 2026-09-03"
  doi := ""
  year := 2026
  value := 123
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem physproof_spec_failures_count_eq :
    physproof_spec_failures_count.value = physproofSpecFailures := by
  norm_num [physproof_spec_failures_count, physproofSpecFailures]

inductive SpecFailureExperiment : Type

noncomputable instance : TestablePrediction SpecFailureExperiment where
  theoreticalBound := Set.Icc 34 340
  measurement := physproof_spec_failures_count

theorem spec_failure_consistent :
    TestablePrediction.isConsistent (alpha := SpecFailureExperiment) := by
  change physproof_spec_failures_count.consistentWith (Set.Icc 34 340)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [physproof_spec_failures_count] <;> norm_num

theorem physproof_falsifies_free_spec (T : Prop)
    (hT : T → physproofSpecFailures = 0) : ¬ T :=
  fun t => absurd (hT t) (by norm_num [physproofSpecFailures])

theorem extractable_fraction_falsifier :
    physproof_genuine.value < physproof_done_headline.value ∧
    (15 : ℚ) / 100 < physproofSpecFailures / physproofKernelAccepted ∧
    (15 : ℚ) / 100 < vericoding_weak_spec_share + vericoding_poor_translation_share := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [physproof_genuine, physproof_done_headline, physproofSpecFailures,
      physproofKernelAccepted, vericoding_weak_spec_share,
      vericoding_poor_translation_share]

def vericodingAnchoringScope : List String :=
  [ "PROVED, independent of any measurement: the six Interpretability theorem modules of session 902 — a kernel checks a proof against a specification, never the specification against intent; none of them imports this file and this file imports none of them."
  , "MEASURED, independent of any theorem: the benchmark sizes and solve counts above, the published rates as printed, and PhysProof's own honest-count profile at commit 2a36cb2d5 (557 genuine of 657; 123 spec-level failures of 680 kernel-accepted)."
  , "NOT CLAIMED: that any benchmark number validates any theorem here; that the extractable fraction has a measured denominator — our proxy counts attempted exports, not intents; that the lecture's uncorroborated figures (\"one week\", \"five months\") are data." ]

theorem vericoding_extractable_fraction_matches_derived :
    physproof_genuine.value + physproof_specified.value +
      physproof_axiom_discharged.value = physproof_done_headline.value ∧
    physproof_genuine.value / physproof_done_headline.value = 557 / 657 ∧
    ((84 : ℚ) / 100 < physproof_genuine.value / physproof_done_headline.value ∧
     physproof_genuine.value / physproof_done_headline.value < 85 / 100) := by
  refine ⟨physproof_headline_partition, physproof_extractable_fraction, ?_⟩
  rw [physproof_extractable_fraction]
  exact physproof_extractable_fraction_bracket

theorem vericoding_spec_failure_rate_matches_derived :
    physproof_specified.value + physproof_axiom_discharged.value +
      physproof_vacuous.value + physproof_warrant_empty.value +
      physproof_inhabitation_only.value = physproofSpecFailures ∧
    physproof_done_headline.value + physproof_vacuous.value +
      physproof_warrant_empty.value + physproof_inhabitation_only.value =
      physproofKernelAccepted ∧
    physproofSpecFailures / physproofKernelAccepted = 123 / 680 ∧
    ((18 : ℚ) / 100 < physproofSpecFailures / physproofKernelAccepted ∧
     physproofSpecFailures / physproofKernelAccepted < 19 / 100) ∧
    TestablePrediction.isConsistent (alpha := SpecFailureExperiment) := by
  refine ⟨physproof_spec_failures_from_records,
          physproof_kernel_accepted_from_records,
          physproof_spec_failure_rate, ?_,
          spec_failure_consistent⟩
  rw [physproof_spec_failure_rate]
  exact physproof_spec_failure_bracket

def vericoding_w5_lean_subset_ratio : ℚ :=
  yao_lean_subset_count.value / vericoding_spec_count_lean.value

def vericoding_w5_certified_defect_rate : ℚ :=
  faults_findings_certified.value / faults_findings_total.value

def vericoding_w5_mips_gpt4_union : ℚ :=
  mips_tasks_solved.value + gpt4_tasks_solved.value -
    (mips_tasks_solved.value - mips_only_tasks.value)

theorem vericoding_w5_benchmark_and_subset_partition_matches_derived :
    vericoding_spec_count_dafny.value + vericoding_spec_count_verus.value +
      vericoding_spec_count_lean.value = vericoding_spec_count_total.value ∧
    yao_subset_bignum.value + yao_subset_verified_cogen.value +
      yao_subset_verina.value = yao_lean_subset_count.value ∧
    ((1 : ℚ) / 17 < vericoding_w5_lean_subset_ratio ∧
     vericoding_w5_lean_subset_ratio < 1 / 16) ∧
    ((8 : ℚ) / 100 < vericoding_w5_certified_defect_rate ∧
     vericoding_w5_certified_defect_rate < 9 / 100) ∧
    vericoding_spec_count_total.consistentWith (Set.Icc (12504 : ℝ) 12504) ∧
    yao_lean_subset_count.consistentWith (Set.Icc (423 : ℝ) 423) := by
  refine ⟨vericoding_counts_add, yao_subset_counts_add, ?_,
          faults_certified_rate_bracket, ?_, ?_⟩
  · constructor <;>
      norm_num [vericoding_w5_lean_subset_ratio, yao_lean_subset_count,
        vericoding_spec_count_lean]
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [vericoding_spec_count_total])
      (by simp [vericoding_spec_count_total])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [yao_lean_subset_count])
      (by simp [yao_lean_subset_count])

theorem vericoding_w5_mips_feynman_engels_matches_derived :
    (vericoding_w5_mips_gpt4_union = 43 ∧
     vericoding_w5_mips_gpt4_union ≤ mips_task_count.value) ∧
    (aifeynman_solved.value = feynman_equation_count.value ∧
     eureqa_solved.value + 29 = feynman_equation_count.value ∧
     6 * eureqa_bonus_solved.value = aifeynman_bonus_solved.value) ∧
    (engels_month_tasks.value = 12 * 12 ∧
     engels_weekday_tasks.value = 7 * 7 ∧
     engels_llama3_month_rate = 143 / 144) ∧
    aifeynman_solved.consistentWith (Set.Icc (100 : ℝ) 100) ∧
    engels_month_tasks.consistentWith (Set.Icc (144 : ℝ) 144) ∧
    engels_weekday_tasks.consistentWith (Set.Icc (49 : ℝ) 49) := by
  refine ⟨⟨by norm_num [vericoding_w5_mips_gpt4_union, mips_tasks_solved,
                gpt4_tasks_solved, mips_only_tasks],
            mips_gpt4_union_le_tasks⟩,
          ⟨aifeynman_complete, eureqa_gap, eureqa_bonus_gap⟩,
          ⟨engels_task_grids.1, engels_task_grids.2, engels_llama3_month_rate_eq⟩,
          ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [aifeynman_solved])
      (by simp [aifeynman_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [engels_month_tasks])
      (by simp [engels_month_tasks])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [engels_weekday_tasks])
      (by simp [engels_weekday_tasks])

def vericoding_w4_audited_extractable_share : ℚ :=
  1 - (vericoding_weak_spec_share + vericoding_poor_translation_share)

def vericoding_w4_kernel_extractable_rate : ℚ :=
  physproof_genuine.value / physproofKernelAccepted

theorem vericoding_w4_cross_corpus_defect_and_sorry_taxonomy_matches_derived :
    vericoding_w4_kernel_extractable_rate = 557 / 680 ∧
    vericoding_w4_kernel_extractable_rate +
      physproofSpecFailures / physproofKernelAccepted = 1 ∧
    vericoding_weak_spec_share + vericoding_poor_translation_share = 24 / 100 ∧
    vericoding_w4_audited_extractable_share = 76 / 100 ∧
    (physproof_genuine.value < physproof_done_headline.value ∧
     (15 : ℚ) / 100 < physproofSpecFailures / physproofKernelAccepted ∧
     (15 : ℚ) / 100 < vericoding_weak_spec_share + vericoding_poor_translation_share) ∧
    (physproofSpecFailures < 2 * physproof_axiom_discharged.value ∧
     physproof_vacuous.value + physproof_warrant_empty.value +
       physproof_inhabitation_only.value <
       physproof_specified.value + physproof_axiom_discharged.value) ∧
    (physproof_open_sorrys.value + physproof_permanent_sorrys.value = 33 ∧
     physproof_open_sorrys.value < physproof_permanent_sorrys.value) ∧
    physproof_genuine.consistentWith (Set.Icc (557 : ℝ) 557) ∧
    physproof_done_headline.consistentWith (Set.Icc (657 : ℝ) 657) ∧
    physproof_axiom_discharged.consistentWith (Set.Icc (79 : ℝ) 79) := by
  refine ⟨by norm_num [vericoding_w4_kernel_extractable_rate, physproof_genuine,
                physproofKernelAccepted],
          by norm_num [vericoding_w4_kernel_extractable_rate, physproof_genuine,
                physproofSpecFailures, physproofKernelAccepted],
          vericoding_success_spec_defect_rate,
          by norm_num [vericoding_w4_audited_extractable_share,
                vericoding_weak_spec_share, vericoding_poor_translation_share],
          extractable_fraction_falsifier,
          ⟨physproof_axiom_discharge_dominates,
           physproof_minor_buckets_small⟩,
          ⟨physproof_sorry_tokens, physproof_permanent_exceed_open⟩,
          ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_genuine])
      (by simp [physproof_genuine])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_done_headline])
      (by simp [physproof_done_headline])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_axiom_discharged])
      (by simp [physproof_axiom_discharged])

theorem vericoding_w4_language_obligation_inversion_and_search_gain_matches_derived :
    (vericoding_spec_count_total.value < 2 * vericoding_spec_count_lean.value ∧
     vericoding_spec_count_verus.value < vericoding_spec_count_dafny.value ∧
     vericoding_spec_count_dafny.value < vericoding_spec_count_lean.value ∧
     dafnybench_program_count.value < vericoding_spec_count_dafny.value) ∧
    (vericoding_union_rate_lean < vericoding_union_rate_verus ∧
     vericoding_union_rate_verus < vericoding_union_rate_dafny ∧
     3 * vericoding_union_rate_lean < vericoding_union_rate_dafny) ∧
    (dafnybench_claude3opus_rate < dafnybench_union_rate_2025 ∧
     (3 * yao_gpt54_single_call_rate < yao_gpt54_k50_rate ∧
      yao_gpt54_k50_rate < 4 * yao_gpt54_single_call_rate) ∧
     yao_six_model_union_rate < yao_gpt54_k50_rate ∧
     yao_subset_bignum.value < yao_subset_verified_cogen.value ∧
     yao_subset_verified_cogen.value < yao_subset_verina.value) ∧
    (mistral_month_correct.value < llama3_month_correct.value ∧
     llama3_weekday_correct.value < mistral_weekday_correct.value ∧
     (gpt2_month_correct.value * 12 ≤ engels_month_tasks.value ∧
      engels_weekday_tasks.value ≤ gpt2_weekday_correct.value * 7)) ∧
    dafnybench_program_count.consistentWith (Set.Icc (782 : ℝ) 782) ∧
    vericoding_spec_count_dafny.consistentWith (Set.Icc (3029 : ℝ) 3029) ∧
    vericoding_spec_count_verus.consistentWith (Set.Icc (2334 : ℝ) 2334) ∧
    vericoding_spec_count_lean.consistentWith (Set.Icc (7141 : ℝ) 7141) := by
  refine ⟨⟨vericoding_lean_majority,
           vericoding_language_order.1,
           vericoding_language_order.2,
           vericoding_dafny_exceeds_dafnybench⟩,
          ⟨vericoding_union_rates_ordered.1,
           vericoding_union_rates_ordered.2,
           lean_union_below_dafny_third⟩,
          ⟨dafnybench_rate_climb,
           yao_search_multiplier,
           yao_union_below_search,
           yao_subset_order.1,
           yao_subset_order.2⟩,
          ⟨engels_weekday_ranking_reverses.1,
           engels_weekday_ranking_reverses.2,
           engels_gpt2_at_chance⟩,
          ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [dafnybench_program_count])
      (by simp [dafnybench_program_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [vericoding_spec_count_dafny])
      (by simp [vericoding_spec_count_dafny])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [vericoding_spec_count_verus])
      (by simp [vericoding_spec_count_verus])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [vericoding_spec_count_lean])
      (by simp [vericoding_spec_count_lean])

def vericoding_w12_mips_gpt4_overlap : ℚ :=
  mips_tasks_solved.value - mips_only_tasks.value

def vericoding_w12_gpt4_only_tasks : ℚ :=
  gpt4_tasks_solved.value - vericoding_w12_mips_gpt4_overlap

def vericoding_w12_faults_uncertified : ℚ :=
  faults_findings_total.value - faults_findings_certified.value

theorem vericoding_w12_mips_overlap_and_feynman_bonus_rates_matches_derived :
    (vericoding_w12_mips_gpt4_overlap = 19 ∧
     vericoding_w12_gpt4_only_tasks = 11 ∧
     mips_only_tasks.value + vericoding_w12_mips_gpt4_overlap +
       vericoding_w12_gpt4_only_tasks = vericoding_w5_mips_gpt4_union ∧
     mips_task_count.value - vericoding_w5_mips_gpt4_union = 19 ∧
     mips_task_count.value < 2 * mips_tasks_solved.value ∧
     gpt4_tasks_solved.value < mips_tasks_solved.value ∧
     mips_tasks_solved.value - mips_only_tasks.value ≤ gpt4_tasks_solved.value) ∧
    (aifeynman_bonus_solved.value / bonus_count.value = 9 / 10 ∧
     eureqa_bonus_solved.value / bonus_count.value = 3 / 20 ∧
     aifeynman_bonus_solved.value / bonus_count.value -
       eureqa_bonus_solved.value / bonus_count.value = 3 / 4 ∧
     aifeynman_bonus_solved.value < bonus_count.value) ∧
    mips_task_count.consistentWith (Set.Icc (62 : ℝ) 62) ∧
    mips_tasks_solved.consistentWith (Set.Icc (32 : ℝ) 32) ∧
    gpt4_tasks_solved.consistentWith (Set.Icc (30 : ℝ) 30) ∧
    mips_only_tasks.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    feynman_equation_count.consistentWith (Set.Icc (100 : ℝ) 100) ∧
    eureqa_solved.consistentWith (Set.Icc (71 : ℝ) 71) ∧
    bonus_count.consistentWith (Set.Icc (20 : ℝ) 20) ∧
    aifeynman_bonus_solved.consistentWith (Set.Icc (18 : ℝ) 18) ∧
    eureqa_bonus_solved.consistentWith (Set.Icc (3 : ℝ) 3) := by
  refine ⟨⟨by norm_num [vericoding_w12_mips_gpt4_overlap, mips_tasks_solved, mips_only_tasks],
           by norm_num [vericoding_w12_gpt4_only_tasks, vericoding_w12_mips_gpt4_overlap,
                 gpt4_tasks_solved, mips_tasks_solved, mips_only_tasks],
           by norm_num [vericoding_w12_mips_gpt4_overlap, vericoding_w12_gpt4_only_tasks,
                 vericoding_w5_mips_gpt4_union, mips_tasks_solved, gpt4_tasks_solved,
                 mips_only_tasks],
           by norm_num [vericoding_w5_mips_gpt4_union, mips_task_count, mips_tasks_solved,
                 gpt4_tasks_solved, mips_only_tasks],
           mips_solved_over_half,
           mips_beats_gpt4,
           mips_overlap_fits_gpt4⟩,
          ⟨by norm_num [aifeynman_bonus_solved, bonus_count],
           by norm_num [eureqa_bonus_solved, bonus_count],
           by norm_num [aifeynman_bonus_solved, eureqa_bonus_solved, bonus_count],
           bonus_not_complete⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_task_count]) (by simp [mips_task_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_tasks_solved]) (by simp [mips_tasks_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gpt4_tasks_solved]) (by simp [gpt4_tasks_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_only_tasks]) (by simp [mips_only_tasks])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [feynman_equation_count]) (by simp [feynman_equation_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [eureqa_solved]) (by simp [eureqa_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [bonus_count]) (by simp [bonus_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [aifeynman_bonus_solved]) (by simp [aifeynman_bonus_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [eureqa_bonus_solved]) (by simp [eureqa_bonus_solved])

theorem vericoding_w12_engels_task_drop_and_faults_uncertified_matches_derived :
    ((140 : ℚ) ≤ llama3_month_correct.value ∧
     llama3_weekday_correct.value * 3 < engels_weekday_tasks.value * 2 ∧
     llama3_month_correct.value / engels_month_tasks.value -
       llama3_weekday_correct.value / engels_weekday_tasks.value = 2831 / 7056 ∧
     mistral_month_correct.value / engels_month_tasks.value -
       mistral_weekday_correct.value / engels_weekday_tasks.value = 1661 / 7056) ∧
    (vericoding_w12_faults_uncertified = 4435 ∧
     vericoding_w12_faults_uncertified / faults_findings_total.value +
       vericoding_w5_certified_defect_rate = 1 ∧
     (91 : ℚ) / 100 < vericoding_w12_faults_uncertified / faults_findings_total.value ∧
     vericoding_w12_faults_uncertified / faults_findings_total.value < 92 / 100) ∧
    faults_findings_total.consistentWith (Set.Icc (4833 : ℝ) 4833) ∧
    faults_findings_certified.consistentWith (Set.Icc (398 : ℝ) 398) ∧
    yao_subset_bignum.consistentWith (Set.Icc (62 : ℝ) 62) ∧
    yao_subset_verified_cogen.consistentWith (Set.Icc (172 : ℝ) 172) ∧
    yao_subset_verina.consistentWith (Set.Icc (189 : ℝ) 189) ∧
    physproof_specified.consistentWith (Set.Icc (21 : ℝ) 21) ∧
    physproof_vacuous.consistentWith (Set.Icc (3 : ℝ) 3) ∧
    physproof_warrant_empty.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    physproof_inhabitation_only.consistentWith (Set.Icc (7 : ℝ) 7) ∧
    physproof_permanent_sorrys.consistentWith (Set.Icc (26 : ℝ) 26) ∧
    physproof_open_sorrys.consistentWith (Set.Icc (7 : ℝ) 7) := by
  refine ⟨⟨engels_months_near_perfect,
           engels_weekdays_below_two_thirds,
           by norm_num [llama3_month_correct, engels_month_tasks,
                 llama3_weekday_correct, engels_weekday_tasks],
           by norm_num [mistral_month_correct, engels_month_tasks,
                 mistral_weekday_correct, engels_weekday_tasks]⟩,
          ⟨by norm_num [vericoding_w12_faults_uncertified,
                 faults_findings_total, faults_findings_certified],
           by norm_num [vericoding_w12_faults_uncertified, vericoding_w5_certified_defect_rate,
                 faults_findings_total, faults_findings_certified],
           by norm_num [vericoding_w12_faults_uncertified,
                 faults_findings_total, faults_findings_certified],
           by norm_num [vericoding_w12_faults_uncertified,
                 faults_findings_total, faults_findings_certified]⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [faults_findings_total]) (by simp [faults_findings_total])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [faults_findings_certified]) (by simp [faults_findings_certified])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [yao_subset_bignum]) (by simp [yao_subset_bignum])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [yao_subset_verified_cogen]) (by simp [yao_subset_verified_cogen])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [yao_subset_verina]) (by simp [yao_subset_verina])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_specified]) (by simp [physproof_specified])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_vacuous]) (by simp [physproof_vacuous])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_warrant_empty]) (by simp [physproof_warrant_empty])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_inhabitation_only]) (by simp [physproof_inhabitation_only])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_permanent_sorrys]) (by simp [physproof_permanent_sorrys])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_open_sorrys]) (by simp [physproof_open_sorrys])

def vericoding_w19_weighted_union_rate : ℚ :=
  (vericoding_spec_count_dafny.value * vericoding_union_rate_dafny +
   vericoding_spec_count_verus.value * vericoding_union_rate_verus +
   vericoding_spec_count_lean.value * vericoding_union_rate_lean) /
    vericoding_spec_count_total.value

def vericoding_w19_feynman_total_equations : ℚ :=
  feynman_equation_count.value + bonus_count.value

theorem vericoding_w19_language_share_partition_and_weighted_union_rate_matches_derived :
    (vericoding_spec_count_dafny.value / vericoding_spec_count_total.value +
       vericoding_spec_count_verus.value / vericoding_spec_count_total.value +
       vericoding_spec_count_lean.value / vericoding_spec_count_total.value = 1 ∧
     vericoding_spec_count_lean.value / vericoding_spec_count_total.value ∈
       Set.Icc (57 / 100 : ℚ) (58 / 100) ∧
     vericoding_spec_count_dafny.value / vericoding_spec_count_total.value ∈
       Set.Icc (24 / 100 : ℚ) (25 / 100) ∧
     vericoding_spec_count_verus.value / vericoding_spec_count_total.value ∈
       Set.Icc (18 / 100 : ℚ) (19 / 100)) ∧
    (vericoding_w19_weighted_union_rate = 1359397 / 3126000 ∧
     vericoding_w19_weighted_union_rate ∈ Set.Icc (43 / 100 : ℚ) (44 / 100)) ∧
    (yao_subset_bignum.value / yao_lean_subset_count.value +
       yao_subset_verified_cogen.value / yao_lean_subset_count.value +
       yao_subset_verina.value / yao_lean_subset_count.value = 1 ∧
     yao_subset_verina.value / yao_lean_subset_count.value = 21 / 47 ∧
     yao_subset_verina.value / yao_lean_subset_count.value ∈
       Set.Icc (44 / 100 : ℚ) (45 / 100)) ∧
    vericoding_spec_count_total.consistentWith (Set.Icc (12504 : ℝ) 12504) ∧
    vericoding_spec_count_dafny.consistentWith (Set.Icc (3029 : ℝ) 3029) ∧
    vericoding_spec_count_verus.consistentWith (Set.Icc (2334 : ℝ) 2334) ∧
    vericoding_spec_count_lean.consistentWith (Set.Icc (7141 : ℝ) 7141) ∧
    yao_lean_subset_count.consistentWith (Set.Icc (423 : ℝ) 423) := by
  refine ⟨⟨by norm_num [vericoding_spec_count_dafny, vericoding_spec_count_verus,
                 vericoding_spec_count_lean, vericoding_spec_count_total],
           by simp only [vericoding_spec_count_lean, vericoding_spec_count_total, Set.mem_Icc]
              constructor <;> norm_num,
           by simp only [vericoding_spec_count_dafny, vericoding_spec_count_total, Set.mem_Icc]
              constructor <;> norm_num,
           by simp only [vericoding_spec_count_verus, vericoding_spec_count_total, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [vericoding_w19_weighted_union_rate,
                 vericoding_spec_count_dafny, vericoding_spec_count_verus,
                 vericoding_spec_count_lean, vericoding_spec_count_total,
                 vericoding_union_rate_dafny, vericoding_union_rate_verus,
                 vericoding_union_rate_lean],
           by simp only [vericoding_w19_weighted_union_rate,
                 vericoding_spec_count_dafny, vericoding_spec_count_verus,
                 vericoding_spec_count_lean, vericoding_spec_count_total,
                 vericoding_union_rate_dafny, vericoding_union_rate_verus,
                 vericoding_union_rate_lean, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [yao_subset_bignum, yao_subset_verified_cogen,
                 yao_subset_verina, yao_lean_subset_count],
           by norm_num [yao_subset_verina, yao_lean_subset_count],
           by simp only [yao_subset_verina, yao_lean_subset_count, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [vericoding_spec_count_total]) (by simp [vericoding_spec_count_total])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [vericoding_spec_count_dafny]) (by simp [vericoding_spec_count_dafny])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [vericoding_spec_count_verus]) (by simp [vericoding_spec_count_verus])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [vericoding_spec_count_lean]) (by simp [vericoding_spec_count_lean])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [yao_lean_subset_count]) (by simp [yao_lean_subset_count])

theorem vericoding_w19_feynman_combined_recovery_and_failure_mode_shares_matches_derived :
    (vericoding_w19_feynman_total_equations = 120 ∧
     (aifeynman_solved.value + aifeynman_bonus_solved.value) /
       vericoding_w19_feynman_total_equations = 59 / 60 ∧
     (aifeynman_solved.value + aifeynman_bonus_solved.value) /
       vericoding_w19_feynman_total_equations ∈ Set.Icc (98 / 100 : ℚ) (99 / 100) ∧
     (eureqa_solved.value + eureqa_bonus_solved.value) /
       vericoding_w19_feynman_total_equations = 37 / 60 ∧
     (eureqa_solved.value + eureqa_bonus_solved.value) /
       vericoding_w19_feynman_total_equations ∈ Set.Icc (61 / 100 : ℚ) (62 / 100) ∧
     (aifeynman_solved.value + aifeynman_bonus_solved.value) /
       vericoding_w19_feynman_total_equations -
       (eureqa_solved.value + eureqa_bonus_solved.value) /
         vericoding_w19_feynman_total_equations = 11 / 30) ∧
    (physproof_specified.value / physproofSpecFailures +
       physproof_axiom_discharged.value / physproofSpecFailures +
       physproof_vacuous.value / physproofSpecFailures +
       physproof_warrant_empty.value / physproofSpecFailures +
       physproof_inhabitation_only.value / physproofSpecFailures = 1 ∧
     physproof_axiom_discharged.value / physproofSpecFailures ∈
       Set.Icc (64 / 100 : ℚ) (65 / 100) ∧
     physproof_specified.value / physproofSpecFailures = 7 / 41 ∧
     physproof_specified.value / physproofSpecFailures ∈
       Set.Icc (17 / 100 : ℚ) (18 / 100) ∧
     (physproof_vacuous.value + physproof_warrant_empty.value +
       physproof_inhabitation_only.value) / physproofSpecFailures ∈
       Set.Icc (18 / 100 : ℚ) (19 / 100)) ∧
    TestablePrediction.isConsistent (alpha := SpecFailureExperiment) ∧
    feynman_equation_count.consistentWith (Set.Icc (100 : ℝ) 100) ∧
    aifeynman_solved.consistentWith (Set.Icc (100 : ℝ) 100) ∧
    eureqa_solved.consistentWith (Set.Icc (71 : ℝ) 71) ∧
    bonus_count.consistentWith (Set.Icc (20 : ℝ) 20) ∧
    aifeynman_bonus_solved.consistentWith (Set.Icc (18 : ℝ) 18) ∧
    eureqa_bonus_solved.consistentWith (Set.Icc (3 : ℝ) 3) ∧
    physproof_spec_failures_count.consistentWith (Set.Icc (123 : ℝ) 123) := by
  refine ⟨⟨by norm_num [vericoding_w19_feynman_total_equations,
                 feynman_equation_count, bonus_count],
           by norm_num [vericoding_w19_feynman_total_equations,
                 aifeynman_solved, aifeynman_bonus_solved,
                 feynman_equation_count, bonus_count],
           by simp only [vericoding_w19_feynman_total_equations,
                 aifeynman_solved, aifeynman_bonus_solved,
                 feynman_equation_count, bonus_count, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w19_feynman_total_equations,
                 eureqa_solved, eureqa_bonus_solved,
                 feynman_equation_count, bonus_count],
           by simp only [vericoding_w19_feynman_total_equations,
                 eureqa_solved, eureqa_bonus_solved,
                 feynman_equation_count, bonus_count, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w19_feynman_total_equations,
                 aifeynman_solved, aifeynman_bonus_solved,
                 eureqa_solved, eureqa_bonus_solved,
                 feynman_equation_count, bonus_count]⟩,
          ⟨by norm_num [physproof_specified, physproof_axiom_discharged,
                 physproof_vacuous, physproof_warrant_empty,
                 physproof_inhabitation_only, physproofSpecFailures],
           by simp only [physproof_axiom_discharged, physproofSpecFailures, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [physproof_specified, physproofSpecFailures],
           by simp only [physproof_specified, physproofSpecFailures, Set.mem_Icc]
              constructor <;> norm_num,
           by simp only [physproof_vacuous, physproof_warrant_empty,
                 physproof_inhabitation_only, physproofSpecFailures, Set.mem_Icc]
              constructor <;> norm_num⟩,
          spec_failure_consistent, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [feynman_equation_count]) (by simp [feynman_equation_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [aifeynman_solved]) (by simp [aifeynman_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [eureqa_solved]) (by simp [eureqa_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [bonus_count]) (by simp [bonus_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [aifeynman_bonus_solved]) (by simp [aifeynman_bonus_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [eureqa_bonus_solved]) (by simp [eureqa_bonus_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_spec_failures_count]) (by simp [physproof_spec_failures_count])

def vericoding_w23_jaccardSimilarity (inter union_count : ℚ) : ℚ :=
  inter / union_count

def vericoding_w23_engels_combined_accuracy (month_ok weekday_ok : ℚ) : ℚ :=
  (month_ok + weekday_ok) / (engels_month_tasks.value + engels_weekday_tasks.value)

theorem vericoding_w23_mips_gpt4_jaccard_similarity_and_conditional_rescue_matches_derived :
    (∀ a_only b_only inter : ℚ, a_only + inter + b_only ≠ 0 →
      vericoding_w23_jaccardSimilarity inter (a_only + inter + b_only) +
        (a_only + b_only) / (a_only + inter + b_only) = 1) ∧
    (vericoding_w23_jaccardSimilarity
       vericoding_w12_mips_gpt4_overlap vericoding_w5_mips_gpt4_union = 19 / 43 ∧
     vericoding_w23_jaccardSimilarity
       vericoding_w12_mips_gpt4_overlap vericoding_w5_mips_gpt4_union ∈
       Set.Icc (441 / 1000 : ℚ) (442 / 1000) ∧
     (mips_only_tasks.value + vericoding_w12_gpt4_only_tasks) /
       vericoding_w5_mips_gpt4_union = 24 / 43 ∧
     (mips_only_tasks.value + vericoding_w12_gpt4_only_tasks) /
       vericoding_w5_mips_gpt4_union ∈ Set.Icc (558 / 1000 : ℚ) (559 / 1000)) ∧
    (mips_only_tasks.value / (mips_task_count.value - gpt4_tasks_solved.value) = 13 / 32 ∧
     mips_only_tasks.value / (mips_task_count.value - gpt4_tasks_solved.value) ∈
       Set.Icc (406 / 1000 : ℚ) (407 / 1000) ∧
     vericoding_w12_gpt4_only_tasks / (mips_task_count.value - mips_tasks_solved.value) =
       11 / 30 ∧
     vericoding_w12_gpt4_only_tasks / (mips_task_count.value - mips_tasks_solved.value) ∈
       Set.Icc (366 / 1000 : ℚ) (367 / 1000)) ∧
    mips_task_count.consistentWith (Set.Icc (62 : ℝ) 62) ∧
    mips_tasks_solved.consistentWith (Set.Icc (32 : ℝ) 32) ∧
    gpt4_tasks_solved.consistentWith (Set.Icc (30 : ℝ) 30) ∧
    mips_only_tasks.consistentWith (Set.Icc (13 : ℝ) 13) := by
  refine ⟨?_,
          ⟨by norm_num [vericoding_w23_jaccardSimilarity, vericoding_w12_mips_gpt4_overlap,
                 vericoding_w5_mips_gpt4_union, mips_tasks_solved, gpt4_tasks_solved,
                 mips_only_tasks],
           by simp only [vericoding_w23_jaccardSimilarity, vericoding_w12_mips_gpt4_overlap,
                 vericoding_w5_mips_gpt4_union, mips_tasks_solved, gpt4_tasks_solved,
                 mips_only_tasks, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w12_gpt4_only_tasks, vericoding_w12_mips_gpt4_overlap,
                 vericoding_w5_mips_gpt4_union, mips_tasks_solved, gpt4_tasks_solved,
                 mips_only_tasks],
           by simp only [vericoding_w12_gpt4_only_tasks, vericoding_w12_mips_gpt4_overlap,
                 vericoding_w5_mips_gpt4_union, mips_tasks_solved, gpt4_tasks_solved,
                 mips_only_tasks, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [mips_only_tasks, mips_task_count, gpt4_tasks_solved],
           by simp only [mips_only_tasks, mips_task_count, gpt4_tasks_solved, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w12_gpt4_only_tasks, vericoding_w12_mips_gpt4_overlap,
                 gpt4_tasks_solved, mips_tasks_solved, mips_only_tasks, mips_task_count],
           by simp only [vericoding_w12_gpt4_only_tasks, vericoding_w12_mips_gpt4_overlap,
                 gpt4_tasks_solved, mips_tasks_solved, mips_only_tasks, mips_task_count,
                 Set.mem_Icc]
              constructor <;> norm_num⟩,
          ?_, ?_, ?_, ?_⟩
  · intro a_only b_only inter hne
    unfold vericoding_w23_jaccardSimilarity
    field_simp
    ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_task_count]) (by simp [mips_task_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_tasks_solved]) (by simp [mips_tasks_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gpt4_tasks_solved]) (by simp [gpt4_tasks_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_only_tasks]) (by simp [mips_only_tasks])

theorem vericoding_w23_engels_pooled_accuracy_and_kernel_accepted_genuine_share_matches_derived :
    (engels_month_tasks.value + engels_weekday_tasks.value = 193 ∧
     vericoding_w23_engels_combined_accuracy
       llama3_month_correct.value llama3_weekday_correct.value = 172 / 193 ∧
     vericoding_w23_engels_combined_accuracy
       llama3_month_correct.value llama3_weekday_correct.value ∈
       Set.Icc (891 / 1000 : ℚ) (892 / 1000) ∧
     vericoding_w23_engels_combined_accuracy
       mistral_month_correct.value mistral_weekday_correct.value = 156 / 193 ∧
     vericoding_w23_engels_combined_accuracy
       mistral_month_correct.value mistral_weekday_correct.value ∈
       Set.Icc (808 / 1000 : ℚ) (809 / 1000) ∧
     vericoding_w23_engels_combined_accuracy
       gpt2_month_correct.value gpt2_weekday_correct.value = 18 / 193 ∧
     vericoding_w23_engels_combined_accuracy
       gpt2_month_correct.value gpt2_weekday_correct.value ∈
       Set.Icc (93 / 1000 : ℚ) (94 / 1000)) ∧
    (physproof_genuine.value + physproofSpecFailures = physproofKernelAccepted ∧
     physproof_genuine.value / physproofKernelAccepted = 557 / 680 ∧
     physproof_genuine.value / physproofKernelAccepted ∈
       Set.Icc (819 / 1000 : ℚ) (820 / 1000) ∧
     physproof_genuine.value / physproofKernelAccepted +
       physproofSpecFailures / physproofKernelAccepted = 1) ∧
    TestablePrediction.isConsistent (alpha := SpecFailureExperiment) ∧
    engels_month_tasks.consistentWith (Set.Icc (144 : ℝ) 144) ∧
    engels_weekday_tasks.consistentWith (Set.Icc (49 : ℝ) 49) ∧
    llama3_month_correct.consistentWith (Set.Icc (143 : ℝ) 143) ∧
    llama3_weekday_correct.consistentWith (Set.Icc (29 : ℝ) 29) ∧
    mistral_month_correct.consistentWith (Set.Icc (125 : ℝ) 125) ∧
    mistral_weekday_correct.consistentWith (Set.Icc (31 : ℝ) 31) ∧
    gpt2_month_correct.consistentWith (Set.Icc (10 : ℝ) 10) ∧
    gpt2_weekday_correct.consistentWith (Set.Icc (8 : ℝ) 8) ∧
    physproof_genuine.consistentWith (Set.Icc (557 : ℝ) 557) ∧
    physproof_done_headline.consistentWith (Set.Icc (657 : ℝ) 657) := by
  refine ⟨⟨by norm_num [engels_month_tasks, engels_weekday_tasks],
           by norm_num [vericoding_w23_engels_combined_accuracy,
                 llama3_month_correct, llama3_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks],
           by simp only [vericoding_w23_engels_combined_accuracy,
                 llama3_month_correct, llama3_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w23_engels_combined_accuracy,
                 mistral_month_correct, mistral_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks],
           by simp only [vericoding_w23_engels_combined_accuracy,
                 mistral_month_correct, mistral_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w23_engels_combined_accuracy,
                 gpt2_month_correct, gpt2_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks],
           by simp only [vericoding_w23_engels_combined_accuracy,
                 gpt2_month_correct, gpt2_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [physproof_genuine, physproofSpecFailures, physproofKernelAccepted],
           by norm_num [physproof_genuine, physproofKernelAccepted],
           by simp only [physproof_genuine, physproofKernelAccepted, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [physproof_genuine, physproofSpecFailures, physproofKernelAccepted]⟩,
          spec_failure_consistent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [engels_month_tasks]) (by simp [engels_month_tasks])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [engels_weekday_tasks]) (by simp [engels_weekday_tasks])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [llama3_month_correct]) (by simp [llama3_month_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [llama3_weekday_correct]) (by simp [llama3_weekday_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mistral_month_correct]) (by simp [mistral_month_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mistral_weekday_correct]) (by simp [mistral_weekday_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gpt2_month_correct]) (by simp [gpt2_month_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gpt2_weekday_correct]) (by simp [gpt2_weekday_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_genuine]) (by simp [physproof_genuine])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_done_headline]) (by simp [physproof_done_headline])

def vericoding_w27_diceSimilarity (inter count_a count_b : ℚ) : ℚ :=
  2 * inter / (count_a + count_b)

def vericoding_w27_searchErrorReduction (r_single r_search : ℚ) : ℚ :=
  (r_search - r_single) / (1 - r_single)

theorem vericoding_w27_mips_gpt4_dice_jaccard_conversion_and_yao_error_reduction_matches_derived :
    (∀ a_only b_only inter : ℚ,
      a_only + inter + b_only ≠ 0 →
      a_only + b_only + 2 * inter ≠ 0 →
      vericoding_w27_diceSimilarity inter (a_only + inter) (b_only + inter) *
        (1 + vericoding_w23_jaccardSimilarity inter (a_only + inter + b_only)) =
        2 * vericoding_w23_jaccardSimilarity inter (a_only + inter + b_only)) ∧
    (∀ r1 r2 : ℚ, 1 - r1 ≠ 0 →
      vericoding_w27_searchErrorReduction r1 r2 + (1 - r2) / (1 - r1) = 1) ∧
    (vericoding_w27_diceSimilarity
       vericoding_w12_mips_gpt4_overlap mips_tasks_solved.value gpt4_tasks_solved.value = 19 / 31 ∧
     vericoding_w27_diceSimilarity
       vericoding_w12_mips_gpt4_overlap mips_tasks_solved.value gpt4_tasks_solved.value ∈
       Set.Icc (612 / 1000 : ℚ) (613 / 1000)) ∧
    (vericoding_w27_searchErrorReduction
       yao_gpt54_single_call_rate yao_gpt54_k50_rate = 352 / 377 ∧
     vericoding_w27_searchErrorReduction
       yao_gpt54_single_call_rate yao_gpt54_k50_rate ∈
       Set.Icc (933 / 1000 : ℚ) (934 / 1000) ∧
     vericoding_w27_searchErrorReduction
       dafnybench_claude3opus_rate dafnybench_union_rate_2025 = 7 / 8) ∧
    mips_task_count.consistentWith (Set.Icc (62 : ℝ) 62) ∧
    mips_tasks_solved.consistentWith (Set.Icc (32 : ℝ) 32) ∧
    gpt4_tasks_solved.consistentWith (Set.Icc (30 : ℝ) 30) ∧
    mips_only_tasks.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    yao_lean_subset_count.consistentWith (Set.Icc (423 : ℝ) 423) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [vericoding_w27_diceSimilarity, vericoding_w12_mips_gpt4_overlap,
                 mips_tasks_solved, gpt4_tasks_solved, mips_only_tasks],
           by simp only [vericoding_w27_diceSimilarity, vericoding_w12_mips_gpt4_overlap,
                 mips_tasks_solved, gpt4_tasks_solved, mips_only_tasks, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [vericoding_w27_searchErrorReduction,
                 yao_gpt54_single_call_rate, yao_gpt54_k50_rate],
           by simp only [vericoding_w27_searchErrorReduction,
                 yao_gpt54_single_call_rate, yao_gpt54_k50_rate, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w27_searchErrorReduction,
                 dafnybench_claude3opus_rate, dafnybench_union_rate_2025]⟩,
          ?_, ?_, ?_, ?_, ?_⟩
  · intro a_only b_only inter hunion hsum
    unfold vericoding_w27_diceSimilarity vericoding_w23_jaccardSimilarity
    have hsum' : a_only + inter + (b_only + inter) ≠ 0 := by
      intro h
      apply hsum
      linarith
    field_simp
    ring
  · intro r1 r2 hr1
    unfold vericoding_w27_searchErrorReduction
    field_simp
    ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_task_count]) (by simp [mips_task_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_tasks_solved]) (by simp [mips_tasks_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gpt4_tasks_solved]) (by simp [gpt4_tasks_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_only_tasks]) (by simp [mips_only_tasks])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [yao_lean_subset_count]) (by simp [yao_lean_subset_count])

theorem vericoding_w27_corpus_weighted_unsolved_rate_and_headline_audit_partition_matches_derived :
    (1 - vericoding_w19_weighted_union_rate = 1766603 / 3126000 ∧
     1 - vericoding_w19_weighted_union_rate ∈ Set.Icc (565 / 1000 : ℚ) (566 / 1000)) ∧
    (physproof_genuine.value / physproof_done_headline.value +
       physproof_axiom_discharged.value / physproof_done_headline.value +
       physproof_specified.value / physproof_done_headline.value = 1 ∧
     physproof_axiom_discharged.value / physproof_done_headline.value = 79 / 657 ∧
     physproof_axiom_discharged.value / physproof_done_headline.value ∈
       Set.Icc (120 / 1000 : ℚ) (121 / 1000) ∧
     physproof_specified.value / physproof_done_headline.value = 7 / 219 ∧
     physproof_specified.value / physproof_done_headline.value ∈
       Set.Icc (31 / 1000 : ℚ) (32 / 1000)) ∧
    (physproof_permanent_sorrys.value /
       (physproof_permanent_sorrys.value + physproof_open_sorrys.value) +
       physproof_open_sorrys.value /
         (physproof_permanent_sorrys.value + physproof_open_sorrys.value) = 1 ∧
     physproof_permanent_sorrys.value /
       (physproof_permanent_sorrys.value + physproof_open_sorrys.value) = 26 / 33 ∧
     physproof_permanent_sorrys.value /
       (physproof_permanent_sorrys.value + physproof_open_sorrys.value) ∈
       Set.Icc (787 / 1000 : ℚ) (788 / 1000) ∧
     physproof_permanent_sorrys.value / physproof_open_sorrys.value ∈
       Set.Icc (371 / 100 : ℚ) (372 / 100)) ∧
    TestablePrediction.isConsistent (alpha := SpecFailureExperiment) ∧
    physproof_genuine.consistentWith (Set.Icc (557 : ℝ) 557) ∧
    physproof_done_headline.consistentWith (Set.Icc (657 : ℝ) 657) ∧
    physproof_axiom_discharged.consistentWith (Set.Icc (79 : ℝ) 79) ∧
    physproof_specified.consistentWith (Set.Icc (21 : ℝ) 21) ∧
    physproof_permanent_sorrys.consistentWith (Set.Icc (26 : ℝ) 26) ∧
    physproof_open_sorrys.consistentWith (Set.Icc (7 : ℝ) 7) := by
  refine ⟨⟨by norm_num [vericoding_w19_weighted_union_rate,
                 vericoding_spec_count_dafny, vericoding_spec_count_verus,
                 vericoding_spec_count_lean, vericoding_spec_count_total,
                 vericoding_union_rate_dafny, vericoding_union_rate_verus,
                 vericoding_union_rate_lean],
           by simp only [vericoding_w19_weighted_union_rate,
                 vericoding_spec_count_dafny, vericoding_spec_count_verus,
                 vericoding_spec_count_lean, vericoding_spec_count_total,
                 vericoding_union_rate_dafny, vericoding_union_rate_verus,
                 vericoding_union_rate_lean, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [physproof_genuine, physproof_axiom_discharged,
                 physproof_specified, physproof_done_headline],
           by norm_num [physproof_axiom_discharged, physproof_done_headline],
           by simp only [physproof_axiom_discharged, physproof_done_headline, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [physproof_specified, physproof_done_headline],
           by simp only [physproof_specified, physproof_done_headline, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [physproof_permanent_sorrys, physproof_open_sorrys],
           by norm_num [physproof_permanent_sorrys, physproof_open_sorrys],
           by simp only [physproof_permanent_sorrys, physproof_open_sorrys, Set.mem_Icc]
              constructor <;> norm_num,
           by simp only [physproof_permanent_sorrys, physproof_open_sorrys, Set.mem_Icc]
              constructor <;> norm_num⟩,
          spec_failure_consistent, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_genuine]) (by simp [physproof_genuine])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_done_headline]) (by simp [physproof_done_headline])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_axiom_discharged]) (by simp [physproof_axiom_discharged])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_specified]) (by simp [physproof_specified])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_permanent_sorrys]) (by simp [physproof_permanent_sorrys])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [physproof_open_sorrys]) (by simp [physproof_open_sorrys])

theorem vericoding_w31_dice_jaccard_matches_derived :
    (∀ count_a count_b inter : ℚ, count_a + count_b ≠ 0 →
      1 - vericoding_w27_diceSimilarity inter count_a count_b =
        (count_a + count_b - 2 * inter) / (count_a + count_b)) ∧
    (∀ inter union_c : ℚ, union_c ≠ 0 →
      1 - vericoding_w23_jaccardSimilarity inter union_c =
        (union_c - inter) / union_c) ∧
    (1 - vericoding_w27_diceSimilarity
       vericoding_w12_mips_gpt4_overlap mips_tasks_solved.value gpt4_tasks_solved.value = 12 / 31 ∧
     1 - vericoding_w27_diceSimilarity
       vericoding_w12_mips_gpt4_overlap mips_tasks_solved.value gpt4_tasks_solved.value ∈
       Set.Icc (387 / 1000 : ℚ) (388 / 1000) ∧
     vericoding_w27_diceSimilarity
       vericoding_w12_mips_gpt4_overlap mips_tasks_solved.value gpt4_tasks_solved.value -
       vericoding_w23_jaccardSimilarity
         vericoding_w12_mips_gpt4_overlap vericoding_w5_mips_gpt4_union = 228 / 1333 ∧
     vericoding_w27_diceSimilarity
       vericoding_w12_mips_gpt4_overlap mips_tasks_solved.value gpt4_tasks_solved.value -
       vericoding_w23_jaccardSimilarity
         vericoding_w12_mips_gpt4_overlap vericoding_w5_mips_gpt4_union ∈
       Set.Icc (171 / 1000 : ℚ) (172 / 1000)) ∧
    (vericoding_w27_searchErrorReduction
       (eureqa_bonus_solved.value / bonus_count.value)
       (aifeynman_bonus_solved.value / bonus_count.value) = 15 / 17 ∧
     vericoding_w27_searchErrorReduction
       (eureqa_bonus_solved.value / bonus_count.value)
       (aifeynman_bonus_solved.value / bonus_count.value) ∈
       Set.Icc (882 / 1000 : ℚ) (883 / 1000)) ∧
    mips_task_count.consistentWith (Set.Icc (62 : ℝ) 62) ∧
    mips_tasks_solved.consistentWith (Set.Icc (32 : ℝ) 32) ∧
    gpt4_tasks_solved.consistentWith (Set.Icc (30 : ℝ) 30) ∧
    mips_only_tasks.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    bonus_count.consistentWith (Set.Icc (20 : ℝ) 20) ∧
    aifeynman_bonus_solved.consistentWith (Set.Icc (18 : ℝ) 18) ∧
    eureqa_bonus_solved.consistentWith (Set.Icc (3 : ℝ) 3) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [vericoding_w27_diceSimilarity, vericoding_w12_mips_gpt4_overlap,
                 mips_tasks_solved, gpt4_tasks_solved, mips_only_tasks],
           by simp only [vericoding_w27_diceSimilarity, vericoding_w12_mips_gpt4_overlap,
                 mips_tasks_solved, gpt4_tasks_solved, mips_only_tasks, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w27_diceSimilarity, vericoding_w23_jaccardSimilarity,
                 vericoding_w12_mips_gpt4_overlap, vericoding_w5_mips_gpt4_union,
                 mips_tasks_solved, gpt4_tasks_solved, mips_only_tasks],
           by simp only [vericoding_w27_diceSimilarity, vericoding_w23_jaccardSimilarity,
                 vericoding_w12_mips_gpt4_overlap, vericoding_w5_mips_gpt4_union,
                 mips_tasks_solved, gpt4_tasks_solved, mips_only_tasks, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [vericoding_w27_searchErrorReduction,
                 eureqa_bonus_solved, aifeynman_bonus_solved, bonus_count],
           by simp only [vericoding_w27_searchErrorReduction,
                 eureqa_bonus_solved, aifeynman_bonus_solved, bonus_count, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro count_a count_b inter hsum
    unfold vericoding_w27_diceSimilarity
    field_simp
  · intro inter union_c hu
    unfold vericoding_w23_jaccardSimilarity
    field_simp
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_task_count]) (by simp [mips_task_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_tasks_solved]) (by simp [mips_tasks_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gpt4_tasks_solved]) (by simp [gpt4_tasks_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mips_only_tasks]) (by simp [mips_only_tasks])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [bonus_count]) (by simp [bonus_count])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [aifeynman_bonus_solved]) (by simp [aifeynman_bonus_solved])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [eureqa_bonus_solved]) (by simp [eureqa_bonus_solved])

theorem vericoding_w31_engels_errors_matches_derived :
    (∀ m w : ℚ,
      1 - vericoding_w23_engels_combined_accuracy m w =
        vericoding_w23_engels_combined_accuracy
          (engels_month_tasks.value - m) (engels_weekday_tasks.value - w)) ∧
    (∀ m1 w1 m2 w2 : ℚ,
      vericoding_w23_engels_combined_accuracy m1 w1 -
        vericoding_w23_engels_combined_accuracy m2 w2 =
        ((m1 - m2) + (w1 - w2)) / (engels_month_tasks.value + engels_weekday_tasks.value)) ∧
    (1 - vericoding_w23_engels_combined_accuracy
       llama3_month_correct.value llama3_weekday_correct.value = 21 / 193 ∧
     1 - vericoding_w23_engels_combined_accuracy
       llama3_month_correct.value llama3_weekday_correct.value ∈
       Set.Icc (108 / 1000 : ℚ) (109 / 1000) ∧
     1 - vericoding_w23_engels_combined_accuracy
       mistral_month_correct.value mistral_weekday_correct.value = 37 / 193 ∧
     1 - vericoding_w23_engels_combined_accuracy
       mistral_month_correct.value mistral_weekday_correct.value ∈
       Set.Icc (191 / 1000 : ℚ) (192 / 1000) ∧
     vericoding_w23_engels_combined_accuracy
       llama3_month_correct.value llama3_weekday_correct.value -
       vericoding_w23_engels_combined_accuracy
         mistral_month_correct.value mistral_weekday_correct.value = 16 / 193 ∧
     vericoding_w23_engels_combined_accuracy
       llama3_month_correct.value llama3_weekday_correct.value -
       vericoding_w23_engels_combined_accuracy
         mistral_month_correct.value mistral_weekday_correct.value ∈
       Set.Icc (82 / 1000 : ℚ) (83 / 1000)) ∧
    (vericoding_w27_searchErrorReduction
       yao_gpt54_single_call_rate yao_six_model_union_rate = 38 / 377 ∧
     vericoding_w27_searchErrorReduction
       yao_gpt54_single_call_rate yao_six_model_union_rate ∈
       Set.Icc (100 / 1000 : ℚ) (101 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := SpecFailureExperiment) ∧
    engels_month_tasks.consistentWith (Set.Icc (144 : ℝ) 144) ∧
    engels_weekday_tasks.consistentWith (Set.Icc (49 : ℝ) 49) ∧
    llama3_month_correct.consistentWith (Set.Icc (143 : ℝ) 143) ∧
    llama3_weekday_correct.consistentWith (Set.Icc (29 : ℝ) 29) ∧
    mistral_month_correct.consistentWith (Set.Icc (125 : ℝ) 125) ∧
    mistral_weekday_correct.consistentWith (Set.Icc (31 : ℝ) 31) ∧
    yao_lean_subset_count.consistentWith (Set.Icc (423 : ℝ) 423) := by
  refine ⟨fun m w => by
            unfold vericoding_w23_engels_combined_accuracy
            simp only [engels_month_tasks, engels_weekday_tasks]
            ring,
          fun m1 w1 m2 w2 => by
            unfold vericoding_w23_engels_combined_accuracy
            ring,
          ⟨by norm_num [vericoding_w23_engels_combined_accuracy,
                 llama3_month_correct, llama3_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks],
           by simp only [vericoding_w23_engels_combined_accuracy,
                 llama3_month_correct, llama3_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w23_engels_combined_accuracy,
                 mistral_month_correct, mistral_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks],
           by simp only [vericoding_w23_engels_combined_accuracy,
                 mistral_month_correct, mistral_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [vericoding_w23_engels_combined_accuracy,
                 llama3_month_correct, llama3_weekday_correct,
                 mistral_month_correct, mistral_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks],
           by simp only [vericoding_w23_engels_combined_accuracy,
                 llama3_month_correct, llama3_weekday_correct,
                 mistral_month_correct, mistral_weekday_correct,
                 engels_month_tasks, engels_weekday_tasks, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ⟨by norm_num [vericoding_w27_searchErrorReduction,
                 yao_gpt54_single_call_rate, yao_six_model_union_rate],
           by simp only [vericoding_w27_searchErrorReduction,
                 yao_gpt54_single_call_rate, yao_six_model_union_rate, Set.mem_Icc]
              constructor <;> norm_num⟩,
          spec_failure_consistent, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [engels_month_tasks]) (by simp [engels_month_tasks])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [engels_weekday_tasks]) (by simp [engels_weekday_tasks])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [llama3_month_correct]) (by simp [llama3_month_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [llama3_weekday_correct]) (by simp [llama3_weekday_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mistral_month_correct]) (by simp [mistral_month_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [mistral_weekday_correct]) (by simp [mistral_weekday_correct])
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [yao_lean_subset_count]) (by simp [yao_lean_subset_count])

example : 3029 + 2334 + 7141 = 12504 := by decide
example : 62 + 172 + 189 = 423 := by decide
example : 21 + 79 + 3 + 13 + 7 = 123 := by decide
example : 657 + 3 + 13 + 7 = 680 := by decide

example : ¬ ((85 : ℚ) / 100 < 557 / 657) := by norm_num

example : ¬ ((19 : ℚ) / 100 < 123 / 680) := by norm_num

example : (0 : ℝ) ∉ Set.Icc (34 : ℝ) 340 ∧ (680 : ℝ) ∉ Set.Icc (34 : ℝ) 340 := by
  constructor <;> norm_num [Set.mem_Icc]

example :
    dafnybench_program_count.dimension = Dimension.dimensionless ∧
    physproof_spec_failures_count.dimension = Dimension.dimensionless :=
  ⟨rfl, rfl⟩

example : vericodingAnchoringScope.length = 3 := rfl

example : (123 : ℚ) / 680 < 24 / 100 := by norm_num

assert_pure_kernel vericoding_extractable_fraction_matches_derived
assert_pure_kernel vericoding_spec_failure_rate_matches_derived
assert_pure_kernel vericoding_w5_benchmark_and_subset_partition_matches_derived
assert_pure_kernel vericoding_w5_mips_feynman_engels_matches_derived
assert_pure_kernel vericoding_w4_cross_corpus_defect_and_sorry_taxonomy_matches_derived
assert_pure_kernel vericoding_w4_language_obligation_inversion_and_search_gain_matches_derived
assert_pure_kernel vericoding_w12_mips_overlap_and_feynman_bonus_rates_matches_derived
assert_pure_kernel vericoding_w12_engels_task_drop_and_faults_uncertified_matches_derived
assert_pure_kernel vericoding_w19_language_share_partition_and_weighted_union_rate_matches_derived
assert_pure_kernel vericoding_w19_feynman_combined_recovery_and_failure_mode_shares_matches_derived
assert_pure_kernel vericoding_w23_mips_gpt4_jaccard_similarity_and_conditional_rescue_matches_derived
assert_pure_kernel vericoding_w23_engels_pooled_accuracy_and_kernel_accepted_genuine_share_matches_derived
assert_pure_kernel vericoding_w27_mips_gpt4_dice_jaccard_conversion_and_yao_error_reduction_matches_derived
assert_pure_kernel vericoding_w27_corpus_weighted_unsolved_rate_and_headline_audit_partition_matches_derived
assert_pure_kernel vericoding_w31_dice_jaccard_matches_derived
assert_pure_kernel vericoding_w31_engels_errors_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry vericoding_counts_add
assert_no_sorry vericoding_lean_majority
assert_no_sorry vericoding_language_order
assert_no_sorry vericoding_dafny_exceeds_dafnybench
assert_no_sorry yao_subset_counts_add
assert_no_sorry yao_subset_fraction_bracket
assert_no_sorry yao_subset_order
assert_no_sorry mips_solved_over_half
assert_no_sorry mips_beats_gpt4
assert_no_sorry mips_overlap_fits_gpt4
assert_no_sorry mips_gpt4_union_le_tasks
assert_no_sorry aifeynman_complete
assert_no_sorry eureqa_gap
assert_no_sorry bonus_not_complete
assert_no_sorry eureqa_bonus_gap
assert_no_sorry engels_task_grids
assert_no_sorry engels_counts_within_tasks
assert_no_sorry engels_months_near_perfect
assert_no_sorry engels_weekdays_below_two_thirds
assert_no_sorry engels_llama3_month_rate_eq
assert_no_sorry engels_weekday_ranking_reverses
assert_no_sorry engels_gpt2_at_chance
assert_no_sorry faults_certified_rate_bracket
assert_no_sorry physproof_headline_partition
assert_no_sorry physproof_extractable_fraction
assert_no_sorry physproof_extractable_fraction_bracket
assert_no_sorry physproof_spec_failures_from_records
assert_no_sorry physproof_kernel_accepted_from_records
assert_no_sorry physproof_spec_failure_rate
assert_no_sorry physproof_spec_failure_bracket
assert_no_sorry physproof_axiom_discharge_dominates
assert_no_sorry physproof_minor_buckets_small
assert_no_sorry physproof_sorry_tokens
assert_no_sorry physproof_permanent_exceed_open
assert_no_sorry vericoding_success_spec_defect_rate
assert_no_sorry spec_failure_is_not_negligible
assert_no_sorry vericoding_union_rates_ordered
assert_no_sorry lean_union_below_dafny_third
assert_no_sorry dafnybench_rate_climb
assert_no_sorry yao_search_multiplier
assert_no_sorry yao_union_below_search
assert_no_sorry physproof_spec_failures_count_eq
assert_no_sorry spec_failure_consistent
assert_no_sorry physproof_falsifies_free_spec
assert_no_sorry extractable_fraction_falsifier
assert_no_sorry vericoding_extractable_fraction_matches_derived
assert_no_sorry vericoding_spec_failure_rate_matches_derived
assert_no_sorry vericoding_w5_benchmark_and_subset_partition_matches_derived
assert_no_sorry vericoding_w5_mips_feynman_engels_matches_derived
assert_no_sorry vericoding_w4_cross_corpus_defect_and_sorry_taxonomy_matches_derived
assert_no_sorry vericoding_w4_language_obligation_inversion_and_search_gain_matches_derived
assert_no_sorry vericoding_w12_mips_overlap_and_feynman_bonus_rates_matches_derived
assert_no_sorry vericoding_w12_engels_task_drop_and_faults_uncertified_matches_derived
assert_no_sorry vericoding_w19_language_share_partition_and_weighted_union_rate_matches_derived
assert_no_sorry vericoding_w19_feynman_combined_recovery_and_failure_mode_shares_matches_derived
assert_no_sorry vericoding_w23_mips_gpt4_jaccard_similarity_and_conditional_rescue_matches_derived
assert_no_sorry vericoding_w23_engels_pooled_accuracy_and_kernel_accepted_genuine_share_matches_derived
assert_no_sorry vericoding_w27_mips_gpt4_dice_jaccard_conversion_and_yao_error_reduction_matches_derived
assert_no_sorry vericoding_w27_corpus_weighted_unsolved_rate_and_headline_audit_partition_matches_derived
assert_no_sorry vericoding_w31_dice_jaccard_matches_derived
assert_no_sorry vericoding_w31_engels_errors_matches_derived
assert_pure_kernel vericoding_counts_add
assert_pure_kernel vericoding_lean_majority
assert_pure_kernel vericoding_language_order
assert_pure_kernel vericoding_dafny_exceeds_dafnybench
assert_pure_kernel yao_subset_counts_add
assert_pure_kernel yao_subset_fraction_bracket
assert_pure_kernel yao_subset_order
assert_pure_kernel mips_solved_over_half
assert_pure_kernel mips_beats_gpt4
assert_pure_kernel mips_overlap_fits_gpt4
assert_pure_kernel mips_gpt4_union_le_tasks
assert_pure_kernel aifeynman_complete
assert_pure_kernel eureqa_gap
assert_pure_kernel bonus_not_complete
assert_pure_kernel eureqa_bonus_gap
assert_pure_kernel engels_task_grids
assert_pure_kernel engels_counts_within_tasks
assert_pure_kernel engels_months_near_perfect
assert_pure_kernel engels_weekdays_below_two_thirds
assert_pure_kernel engels_llama3_month_rate_eq
assert_pure_kernel engels_weekday_ranking_reverses
assert_pure_kernel engels_gpt2_at_chance
assert_pure_kernel faults_certified_rate_bracket
assert_pure_kernel physproof_headline_partition
assert_pure_kernel physproof_extractable_fraction
assert_pure_kernel physproof_extractable_fraction_bracket
assert_pure_kernel physproof_spec_failures_from_records
assert_pure_kernel physproof_kernel_accepted_from_records
assert_pure_kernel physproof_spec_failure_rate
assert_pure_kernel physproof_spec_failure_bracket
assert_pure_kernel physproof_axiom_discharge_dominates
assert_pure_kernel physproof_minor_buckets_small
assert_pure_kernel physproof_sorry_tokens
assert_pure_kernel physproof_permanent_exceed_open
assert_pure_kernel vericoding_success_spec_defect_rate
assert_pure_kernel spec_failure_is_not_negligible
assert_pure_kernel vericoding_union_rates_ordered
assert_pure_kernel lean_union_below_dafny_third
assert_pure_kernel dafnybench_rate_climb
assert_pure_kernel yao_search_multiplier
assert_pure_kernel yao_union_below_search
assert_pure_kernel physproof_spec_failures_count_eq
assert_pure_kernel spec_failure_consistent
assert_pure_kernel physproof_falsifies_free_spec
assert_pure_kernel extractable_fraction_falsifier
assert_pure_kernel vericoding_extractable_fraction_matches_derived
assert_pure_kernel vericoding_spec_failure_rate_matches_derived
assert_pure_kernel vericoding_w5_benchmark_and_subset_partition_matches_derived
assert_pure_kernel vericoding_w5_mips_feynman_engels_matches_derived
assert_pure_kernel vericoding_w4_cross_corpus_defect_and_sorry_taxonomy_matches_derived
assert_pure_kernel vericoding_w4_language_obligation_inversion_and_search_gain_matches_derived
assert_pure_kernel vericoding_w12_mips_overlap_and_feynman_bonus_rates_matches_derived
assert_pure_kernel vericoding_w12_engels_task_drop_and_faults_uncertified_matches_derived
assert_pure_kernel vericoding_w19_language_share_partition_and_weighted_union_rate_matches_derived
assert_pure_kernel vericoding_w19_feynman_combined_recovery_and_failure_mode_shares_matches_derived
assert_pure_kernel vericoding_w23_mips_gpt4_jaccard_similarity_and_conditional_rescue_matches_derived
assert_pure_kernel vericoding_w23_engels_pooled_accuracy_and_kernel_accepted_genuine_share_matches_derived
assert_pure_kernel vericoding_w27_mips_gpt4_dice_jaccard_conversion_and_yao_error_reduction_matches_derived
assert_pure_kernel vericoding_w27_corpus_weighted_unsolved_rate_and_headline_audit_partition_matches_derived
assert_pure_kernel vericoding_w31_dice_jaccard_matches_derived
assert_pure_kernel vericoding_w31_engels_errors_matches_derived
end PhysProof
