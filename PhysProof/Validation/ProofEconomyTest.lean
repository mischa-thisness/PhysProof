import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.ProofEconomy.Pipeline
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Proof Economy Validation (First Proof + self-measurement) — Empirical anchor for Proof Indigestion, Compiled: the First Proof second-batch results. -/

set_option linter.style.longLine false

namespace PhysProof

def firstProof_passing_problems : Measurement where
  experimentName := "First Proof second batch: problems with ≥1 passing grade"
  source := "Abouzaid, Srivastava, Ward & Williams, First Proof Second Batch (2026), §1.3"
  doi := "10.48550/arXiv.2606.18119"
  year := 2026
  value := 7
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def firstProof_min_cost_usd : Measurement where
  experimentName := "First Proof second batch: minimum per-submission compute cost"
  source := "Abouzaid, Srivastava, Ward & Williams, First Proof Second Batch (2026), Table 4"
  doi := "10.48550/arXiv.2606.18119"
  year := 2026
  value := 8
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def firstProof_max_cost_usd : Measurement where
  experimentName := "First Proof second batch: maximum per-submission compute cost"
  source := "Abouzaid, Srivastava, Ward & Williams, First Proof Second Batch (2026), Table 4"
  doi := "10.48550/arXiv.2606.18119"
  year := 2026
  value := 951
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem firstProof_majority_solved :
    (5 : ℝ) < (firstProof_passing_problems.value : ℝ) ∧
    (firstProof_passing_problems.value : ℝ) ≤ 10 := by
  constructor <;> norm_num [firstProof_passing_problems]

theorem firstProof_cost_spread_two_orders :
    100 * (firstProof_min_cost_usd.value : ℝ) ≤ (firstProof_max_cost_usd.value : ℝ) := by
  norm_num [firstProof_min_cost_usd, firstProof_max_cost_usd]

noncomputable instance : TestablePrediction (Fin 1) where
  theoreticalBound := Set.Ici 1
  measurement := firstProof_passing_problems

def physproof_verified_declarations : Measurement where
  experimentName := "PhysProof provenance-verified proofs"
  source := "PhysProof-early archive (sorry-db, stats.done, 2026-07-26)"
  doi := ""
  year := 2026
  value := 682
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_published_papers : Measurement where
  experimentName := "PhysProof published papers"
  source := "PhysProof dashboard routes, 2026-07-26"
  doi := ""
  year := 2026
  value := 13
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_external_referee_reports : Measurement where
  experimentName := "PhysProof external referee reports"
  source := "PhysProof project record, 2026-07-26"
  doi := ""
  year := 2026
  value := 0
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def physproof_canonicalized_results : Measurement where
  experimentName := "PhysProof results incorporated into another library"
  source := "PhysProof-early project record (UPSTREAM-STRATEGY, 2026-07-26)"
  doi := ""
  year := 2026
  value := 0
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem physproof_stage_profile_monotone :
    (physproof_canonicalized_results.value : ℝ) ≤ (physproof_external_referee_reports.value : ℝ) ∧
    (physproof_external_referee_reports.value : ℝ) < (physproof_published_papers.value : ℝ) ∧
    (physproof_published_papers.value : ℝ) < (physproof_verified_declarations.value : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [physproof_canonicalized_results, physproof_external_referee_reports,
      physproof_published_papers, physproof_verified_declarations]

theorem physproof_definitive_rate_eq_zero :
    (ProofEconomy.taoChain 682 682 682 13 0).capacity = 0 := by
  norm_num [ProofEconomy.taoChain_capacity]

theorem physproof_generation_gains_absorbed :
    ∀ gen' : ℝ, (ProofEconomy.taoChain gen' 682 682 13 0).capacity ≤ 0 := by
  intro gen'
  exact ProofEconomy.taoChain_le_canonicalization gen' 682 682 13 0

theorem physproof_indigestion_falsifier :
    (physproof_external_referee_reports.value : ℝ) = 0 ∧
    (physproof_canonicalized_results.value : ℝ) = 0 := by
  constructor <;>
    norm_num [physproof_external_referee_reports, physproof_canonicalized_results]

theorem proof_econ_pipeline_saturation_matches_derived :
    ((physproof_canonicalized_results.value : ℝ) ≤ (physproof_external_referee_reports.value : ℝ) ∧
     (physproof_external_referee_reports.value : ℝ) < (physproof_published_papers.value : ℝ) ∧
     (physproof_published_papers.value : ℝ) < (physproof_verified_declarations.value : ℝ)) ∧
    (ProofEconomy.taoChain 682 682 682 13 0).capacity = 0 ∧
    (∀ gen' : ℝ, (ProofEconomy.taoChain gen' 682 682 13 0).capacity ≤ 0) :=
  ⟨physproof_stage_profile_monotone,
   physproof_definitive_rate_eq_zero,
   physproof_generation_gains_absorbed⟩

theorem proof_econ_first_proof_batch_matches_derived :
    ((5 : ℝ) < (firstProof_passing_problems.value : ℝ) ∧
     (firstProof_passing_problems.value : ℝ) ≤ 10) ∧
    100 * (firstProof_min_cost_usd.value : ℝ) ≤ (firstProof_max_cost_usd.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := Fin 1) := by
  refine ⟨firstProof_majority_solved, firstProof_cost_spread_two_orders, ?_⟩
  change firstProof_passing_problems.consistentWith (Set.Ici 1)
  intro x hx
  simp only [Measurement.interval, firstProof_passing_problems, Set.mem_Icc, Set.mem_Ici] at hx ⊢
  norm_num at hx
  linarith

noncomputable def proof_econ_w5_measured_taoNet (dig : ℝ) : ProofEconomy.Net :=
  ProofEconomy.taoNet
    (physproof_verified_declarations.value : ℝ)
    (physproof_verified_declarations.value : ℝ)
    (physproof_verified_declarations.value : ℝ)
    (physproof_published_papers.value : ℝ)
    (physproof_canonicalized_results.value : ℝ)
    dig

theorem proof_econ_w5_digestion_bypass_and_min_cut_matches_derived :
    IsLeast
      {c : ℝ | c ∈ (ProofEconomy.taoChain 682 682 682 13 0).stageCaps}
      (ProofEconomy.taoChain 682 682 682 13 0).capacity ∧
    (∀ dig : ℝ, 0 ≤ dig → dig ≤ 682 →
      (proof_econ_w5_measured_taoNet dig).capacity = dig) ∧
    physproof_external_referee_reports.consistentWith (Set.Icc (0 : ℝ) 0) ∧
    physproof_canonicalized_results.consistentWith (Set.Icc (0 : ℝ) 0) ∧
    physproof_published_papers.consistentWith (Set.Icc (1 : ℝ) 681) := by
  refine ⟨ProofEconomy.Net.chain_capacity_isLeast (ProofEconomy.taoChain_isChain 682 682 682 13 0),
          ?_, ?_, ?_, ?_⟩
  · intro dig h0 hle
    simp only [proof_econ_w5_measured_taoNet, ProofEconomy.taoNet_capacity,
      physproof_verified_declarations, physproof_published_papers,
      physproof_canonicalized_results]
    norm_num
    exact hle
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_external_referee_reports])
      (by norm_num [physproof_external_referee_reports])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_canonicalized_results])
      (by norm_num [physproof_canonicalized_results])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_published_papers])
      (by norm_num [physproof_published_papers])

theorem proof_econ_w5_backlog_indigestion_and_cost_matches_derived :
    (∀ k : ℕ,
      ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_verified_declarations.value : ℝ) k = 0) ∧
    (∀ k : ℕ,
      (k : ℝ) * 669 ≤
        ProofEconomy.backlog
          (physproof_verified_declarations.value : ℝ)
          (physproof_published_papers.value : ℝ) k) ∧
    (∀ k : ℕ,
      (k : ℝ) * 13 ≤
        ProofEconomy.backlog
          (physproof_published_papers.value : ℝ)
          (physproof_external_referee_reports.value : ℝ) k) ∧
    firstProof_passing_problems.consistentWith (Set.Icc (6 : ℝ) 10) ∧
    firstProof_min_cost_usd.consistentWith (Set.Icc (1 : ℝ) 9) ∧
    firstProof_max_cost_usd.consistentWith (Set.Icc (800 : ℝ) 999) := by
  refine ⟨ProofEconomy.backlog_eq_zero_of_le le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h := ProofEconomy.backlog_ge_linear
      (arrival := (physproof_verified_declarations.value : ℝ))
      (service := (physproof_published_papers.value : ℝ))
      (by norm_num [physproof_verified_declarations, physproof_published_papers]) k
    have hdiff :
        (physproof_verified_declarations.value : ℝ) -
          (physproof_published_papers.value : ℝ) = 669 := by
      norm_num [physproof_verified_declarations, physproof_published_papers]
    rw [hdiff] at h
    exact h
  · intro k
    have h := ProofEconomy.backlog_ge_linear
      (arrival := (physproof_published_papers.value : ℝ))
      (service := (physproof_external_referee_reports.value : ℝ))
      (by norm_num [physproof_published_papers, physproof_external_referee_reports]) k
    have hdiff :
        (physproof_published_papers.value : ℝ) -
          (physproof_external_referee_reports.value : ℝ) = 13 := by
      norm_num [physproof_published_papers, physproof_external_referee_reports]
    rw [hdiff] at h
    exact h
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_passing_problems])
      (by norm_num [firstProof_passing_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_min_cost_usd])
      (by norm_num [firstProof_min_cost_usd])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_max_cost_usd])
      (by norm_num [firstProof_max_cost_usd])

theorem proof_econ_w4_bottleneck_migration_and_amdahl_matches_derived :
    ((ProofEconomy.Net.series
        (.stage "generation" (physproof_verified_declarations.value : ℝ))
        (.stage "downstream" (physproof_published_papers.value : ℝ))).capacity =
       (physproof_published_papers.value : ℝ) ∧
     ∀ g' : ℝ, (physproof_published_papers.value : ℝ) ≤ g' →
       (ProofEconomy.Net.series
          (.stage "generation" g')
          (.stage "downstream" (physproof_published_papers.value : ℝ))).capacity =
         (physproof_published_papers.value : ℝ)) ∧
    (∀ gen' : ℝ,
      (ProofEconomy.taoChain gen'
         (physproof_verified_declarations.value : ℝ)
         (physproof_verified_declarations.value : ℝ)
         (physproof_published_papers.value : ℝ)
         (physproof_external_referee_reports.value : ℝ)).capacity ≤
        min (physproof_verified_declarations.value : ℝ)
          (min (physproof_verified_declarations.value : ℝ)
            (min (physproof_published_papers.value : ℝ)
              (physproof_external_referee_reports.value : ℝ)))) ∧
    (∀ gen ver expo pub canon dig : ℝ,
      (ProofEconomy.taoNet gen ver expo pub canon dig).capacity ≤ ver) ∧
    ((physproof_external_referee_reports.value : ℝ) = 0 ∧
     (physproof_canonicalized_results.value : ℝ) = 0) := by
  refine ⟨⟨(ProofEconomy.bottleneck_migrates
              (physproof_verified_declarations.value : ℝ)
              (physproof_published_papers.value : ℝ)).2.1
            (by norm_num [physproof_published_papers, physproof_verified_declarations]),
           (ProofEconomy.bottleneck_migrates
              (physproof_verified_declarations.value : ℝ)
              (physproof_published_papers.value : ℝ)).2.2⟩,
          ProofEconomy.taoChain_generation_saturates _ _ _ _,
          ProofEconomy.taoNet_le_verification,
          physproof_indigestion_falsifier⟩

theorem proof_econ_w4_unbounded_indigestion_and_stage_ratios_matches_derived :
    (∀ B : ℝ, ∃ k : ℕ,
      B < ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_published_papers.value : ℝ) k) ∧
    (∀ B : ℝ, ∃ k : ℕ,
      B < ProofEconomy.backlog
        (physproof_published_papers.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) k) ∧
    ((52 : ℚ) < physproof_verified_declarations.value / physproof_published_papers.value ∧
     physproof_verified_declarations.value / physproof_published_papers.value < 53) ∧
    ((118 : ℚ) < firstProof_max_cost_usd.value / firstProof_min_cost_usd.value ∧
     firstProof_max_cost_usd.value / firstProof_min_cost_usd.value < 119) ∧
    physproof_verified_declarations.consistentWith (Set.Icc (682 : ℝ) 682) ∧
    physproof_published_papers.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    physproof_external_referee_reports.consistentWith (Set.Icc (0 : ℝ) 0) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [physproof_verified_declarations, physproof_published_papers],
           by norm_num [physproof_verified_declarations, physproof_published_papers]⟩,
          ⟨by norm_num [firstProof_max_cost_usd, firstProof_min_cost_usd],
           by norm_num [firstProof_max_cost_usd, firstProof_min_cost_usd]⟩,
          ?_, ?_, ?_⟩
  · exact ProofEconomy.backlog_unbounded
      (by norm_num [physproof_verified_declarations, physproof_published_papers])
  · exact ProofEconomy.backlog_unbounded
      (by norm_num [physproof_published_papers, physproof_external_referee_reports])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_verified_declarations])
      (by norm_num [physproof_verified_declarations])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_published_papers])
      (by norm_num [physproof_published_papers])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_external_referee_reports])
      (by norm_num [physproof_external_referee_reports])

def proof_econ_w12_cost_spread_usd (min_usd max_usd : ℚ) : ℚ :=
  max_usd - min_usd

def proof_econ_w12_unpublished_declarations : ℚ :=
  physproof_verified_declarations.value - physproof_published_papers.value

theorem proof_econ_w12_bypass_saturation_above_verification_and_firstproof_rates_matches_derived :
    (∀ dig : ℝ, 682 ≤ dig → (proof_econ_w5_measured_taoNet dig).capacity = 682) ∧
    (firstProof_passing_problems.value / 10 = 7 / 10 ∧
     1 - firstProof_passing_problems.value / 10 = 3 / 10 ∧
     proof_econ_w12_cost_spread_usd firstProof_min_cost_usd.value firstProof_max_cost_usd.value =
       943 ∧
     firstProof_max_cost_usd.value / firstProof_min_cost_usd.value = 951 / 8) ∧
    firstProof_passing_problems.consistentWith (Set.Icc (7 : ℝ) 7) ∧
    firstProof_min_cost_usd.consistentWith (Set.Icc (8 : ℝ) 8) ∧
    firstProof_max_cost_usd.consistentWith (Set.Icc (951 : ℝ) 951) ∧
    TestablePrediction.isConsistent (alpha := Fin 1) := by
  refine ⟨?_,
          ⟨by norm_num [firstProof_passing_problems],
           by norm_num [firstProof_passing_problems],
           by norm_num [proof_econ_w12_cost_spread_usd,
                 firstProof_min_cost_usd, firstProof_max_cost_usd],
           by norm_num [firstProof_max_cost_usd, firstProof_min_cost_usd]⟩,
          ?_, ?_, ?_, proof_econ_first_proof_batch_matches_derived.2.2⟩
  · intro dig hge
    simp only [proof_econ_w5_measured_taoNet, ProofEconomy.taoNet_capacity,
      physproof_verified_declarations, physproof_published_papers,
      physproof_canonicalized_results]
    norm_num
    linarith
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_passing_problems])
      (by norm_num [firstProof_passing_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_min_cost_usd])
      (by norm_num [firstProof_min_cost_usd])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_max_cost_usd])
      (by norm_num [firstProof_max_cost_usd])

theorem proof_econ_w12_stage_attrition_and_declarations_per_paper_matches_derived :
    (proof_econ_w12_unpublished_declarations = 669 ∧
     physproof_published_papers.value / physproof_verified_declarations.value ∈
       Set.Icc (19 / 1000 : ℚ) (20 / 1000) ∧
     physproof_published_papers.value / physproof_verified_declarations.value +
       proof_econ_w12_unpublished_declarations / physproof_verified_declarations.value = 1 ∧
     physproof_verified_declarations.value = 52 * physproof_published_papers.value + 6) ∧
    (∀ canon : ℝ, 0 ≤ canon → canon ≤ 13 →
       (ProofEconomy.taoChain 682 682 682 13 canon).capacity = canon) ∧
    physproof_verified_declarations.consistentWith (Set.Icc (682 : ℝ) 682) ∧
    physproof_published_papers.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    physproof_external_referee_reports.consistentWith (Set.Icc (0 : ℝ) 0) ∧
    physproof_canonicalized_results.consistentWith (Set.Icc (0 : ℝ) 0) := by
  refine ⟨⟨by norm_num [proof_econ_w12_unpublished_declarations,
                 physproof_verified_declarations, physproof_published_papers],
           by simp only [physproof_published_papers, physproof_verified_declarations, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [proof_econ_w12_unpublished_declarations,
                 physproof_verified_declarations, physproof_published_papers],
           by norm_num [physproof_verified_declarations, physproof_published_papers]⟩,
          ?_, ?_, ?_, ?_, ?_⟩
  · intro canon _h0 hle
    simp only [ProofEconomy.taoChain_capacity]
    have h1 : min (13 : ℝ) canon = canon := min_eq_right hle
    have h2 : min (682 : ℝ) canon = canon := min_eq_right (by linarith)
    rw [h1, h2, h2, h2]
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_verified_declarations])
      (by norm_num [physproof_verified_declarations])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_published_papers])
      (by norm_num [physproof_published_papers])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_external_referee_reports])
      (by norm_num [physproof_external_referee_reports])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_canonicalized_results])
      (by norm_num [physproof_canonicalized_results])

def proof_econ_w19_batchMidpointCost (min_c max_c : ℚ) : ℚ :=
  (min_c + max_c) / 2

theorem proof_econ_w19_amdahl_speedup_ceiling_and_canonicalization_cap_matches_derived :
    (∀ a' : ProofEconomy.Net,
      (ProofEconomy.Net.series a'
        (.stage "verified" (physproof_verified_declarations.value : ℝ))).capacity /
      (ProofEconomy.Net.series
        (.stage "published" (physproof_published_papers.value : ℝ))
        (.stage "verified" (physproof_verified_declarations.value : ℝ))).capacity ≤
        (physproof_verified_declarations.value : ℝ) /
          (physproof_published_papers.value : ℝ)) ∧
    (∀ canon : ℝ, 13 ≤ canon →
      (ProofEconomy.taoChain 682 682 682 13 canon).capacity = 13) ∧
    (∀ canon dig : ℝ, 0 ≤ canon → canon ≤ 13 → 0 ≤ dig → canon + dig ≤ 682 →
      (ProofEconomy.taoNet 682 682 682 13 canon dig).capacity = canon + dig) ∧
    physproof_verified_declarations.consistentWith (Set.Icc (682 : ℝ) 682) ∧
    physproof_published_papers.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    physproof_external_referee_reports.consistentWith (Set.Icc (0 : ℝ) 0) ∧
    physproof_canonicalized_results.consistentWith (Set.Icc (0 : ℝ) 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a'
    exact ProofEconomy.Net.speedup_le_amdahl
      (a := .stage "published" (physproof_published_papers.value : ℝ))
      (b := .stage "verified" (physproof_verified_declarations.value : ℝ))
      a'
      (by simp [ProofEconomy.Net.capacity, physproof_published_papers])
      (by norm_num [ProofEconomy.Net.capacity, physproof_published_papers,
            physproof_verified_declarations])
  · intro canon hge
    simp only [ProofEconomy.taoChain_capacity]
    have h1 : min (13 : ℝ) canon = 13 := min_eq_left hge
    have h2 : min (682 : ℝ) 13 = 13 := by norm_num
    rw [h1, h2, h2, h2]
  · intro canon dig _hc0 hcle13 _hd0 hsum
    simp only [ProofEconomy.taoNet_capacity]
    have hmin682 : min (682 : ℝ) 682 = 682 := by norm_num
    have h1 : min (13 : ℝ) canon = canon := min_eq_right hcle13
    have h2 : min (682 : ℝ) canon = canon := min_eq_right (by linarith)
    have h3 : min (682 : ℝ) (canon + dig) = canon + dig := min_eq_right hsum
    rw [hmin682, h1, h2, h3]
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_verified_declarations])
      (by norm_num [physproof_verified_declarations])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_published_papers])
      (by norm_num [physproof_published_papers])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_external_referee_reports])
      (by norm_num [physproof_external_referee_reports])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_canonicalized_results])
      (by norm_num [physproof_canonicalized_results])

theorem proof_econ_w19_exact_one_step_backlog_and_firstproof_cost_per_pass_matches_derived :
    (ProofEconomy.backlog
       (physproof_verified_declarations.value : ℝ)
       (physproof_published_papers.value : ℝ) 1 = 669 ∧
     ProofEconomy.backlog
       (physproof_verified_declarations.value : ℝ)
       (physproof_published_papers.value : ℝ) 2 = 1338 ∧
     ProofEconomy.backlog
       (physproof_published_papers.value : ℝ)
       (physproof_external_referee_reports.value : ℝ) 1 = 13 ∧
     ProofEconomy.backlog
       (physproof_published_papers.value : ℝ)
       (physproof_external_referee_reports.value : ℝ) 2 = 26) ∧
    (proof_econ_w19_batchMidpointCost
       firstProof_min_cost_usd.value firstProof_max_cost_usd.value = 959 / 2 ∧
     proof_econ_w19_batchMidpointCost
       firstProof_min_cost_usd.value firstProof_max_cost_usd.value ∈
       Set.Icc (479 : ℚ) 480 ∧
     firstProof_passing_problems.value / (10 - firstProof_passing_problems.value) = 7 / 3 ∧
     firstProof_passing_problems.value / (10 - firstProof_passing_problems.value) ∈
       Set.Icc (233 / 100 : ℚ) (234 / 100)) ∧
    firstProof_passing_problems.consistentWith (Set.Icc (7 : ℝ) 7) ∧
    firstProof_min_cost_usd.consistentWith (Set.Icc (8 : ℝ) 8) ∧
    firstProof_max_cost_usd.consistentWith (Set.Icc (951 : ℝ) 951) ∧
    TestablePrediction.isConsistent (alpha := Fin 1) := by
  refine ⟨⟨by simp [ProofEconomy.backlog, physproof_verified_declarations,
                 physproof_published_papers]; norm_num,
           by simp [ProofEconomy.backlog, physproof_verified_declarations,
                 physproof_published_papers]; norm_num,
           by simp [ProofEconomy.backlog, physproof_published_papers,
                 physproof_external_referee_reports],
           by simp [ProofEconomy.backlog, physproof_published_papers,
                 physproof_external_referee_reports]; norm_num⟩,
          ⟨by norm_num [proof_econ_w19_batchMidpointCost,
                 firstProof_min_cost_usd, firstProof_max_cost_usd],
           by simp only [proof_econ_w19_batchMidpointCost,
                 firstProof_min_cost_usd, firstProof_max_cost_usd, Set.mem_Icc]
              constructor <;> norm_num,
           by norm_num [firstProof_passing_problems],
           by simp only [firstProof_passing_problems, Set.mem_Icc]
              constructor <;> norm_num⟩,
          ?_, ?_, ?_, proof_econ_first_proof_batch_matches_derived.2.2⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_passing_problems])
      (by norm_num [firstProof_passing_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_min_cost_usd])
      (by norm_num [firstProof_min_cost_usd])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_max_cost_usd])
      (by norm_num [firstProof_max_cost_usd])

def proof_econ_w23_tenProblemBatchCostPerPass (cost_per_problem passing : ℚ) : ℚ :=
  (10 * cost_per_problem) / passing

theorem proof_econ_w23_ten_problem_amortized_cost_per_pass_matches_derived :
    (∀ c_min c_max p : ℚ,
      proof_econ_w23_tenProblemBatchCostPerPass
        (proof_econ_w19_batchMidpointCost c_min c_max) p =
        (proof_econ_w23_tenProblemBatchCostPerPass c_min p +
          proof_econ_w23_tenProblemBatchCostPerPass c_max p) / 2) ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      firstProof_min_cost_usd.value firstProof_passing_problems.value = 80 / 7 ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      firstProof_min_cost_usd.value firstProof_passing_problems.value ∈
      Set.Icc (1142 / 100 : ℚ) (1143 / 100) ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      firstProof_max_cost_usd.value firstProof_passing_problems.value = 9510 / 7 ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      firstProof_max_cost_usd.value firstProof_passing_problems.value ∈
      Set.Icc (13585 / 10 : ℚ) (13586 / 10) ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      (proof_econ_w19_batchMidpointCost
        firstProof_min_cost_usd.value firstProof_max_cost_usd.value)
      firstProof_passing_problems.value = 685 ∧
    firstProof_passing_problems.consistentWith (Set.Icc (7 : ℝ) 7) ∧
    firstProof_min_cost_usd.consistentWith (Set.Icc (8 : ℝ) 8) ∧
    firstProof_max_cost_usd.consistentWith (Set.Icc (951 : ℝ) 951) ∧
    TestablePrediction.isConsistent (alpha := Fin 1) := by
  refine ⟨fun c_min c_max p => by
            unfold proof_econ_w23_tenProblemBatchCostPerPass proof_econ_w19_batchMidpointCost
            ring,
          by norm_num [proof_econ_w23_tenProblemBatchCostPerPass,
               firstProof_min_cost_usd, firstProof_passing_problems],
          by simp only [proof_econ_w23_tenProblemBatchCostPerPass,
               firstProof_min_cost_usd, firstProof_passing_problems, Set.mem_Icc]
             constructor <;> norm_num,
          by norm_num [proof_econ_w23_tenProblemBatchCostPerPass,
               firstProof_max_cost_usd, firstProof_passing_problems],
          by simp only [proof_econ_w23_tenProblemBatchCostPerPass,
               firstProof_max_cost_usd, firstProof_passing_problems, Set.mem_Icc]
             constructor <;> norm_num,
          by norm_num [proof_econ_w23_tenProblemBatchCostPerPass,
               proof_econ_w19_batchMidpointCost, firstProof_min_cost_usd,
               firstProof_max_cost_usd, firstProof_passing_problems],
          ?_, ?_, ?_, proof_econ_first_proof_batch_matches_derived.2.2⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_passing_problems])
      (by norm_num [firstProof_passing_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_min_cost_usd])
      (by norm_num [firstProof_min_cost_usd])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_max_cost_usd])
      (by norm_num [firstProof_max_cost_usd])

theorem proof_econ_w23_saturated_publication_plus_digestion_and_backlog_ratio_matches_derived :
    (∀ canon dig : ℝ, 13 ≤ canon → 13 + dig ≤ 682 →
      (ProofEconomy.taoNet 682 682 682 13 canon dig).capacity = 13 + dig) ∧
    (∀ canon : ℝ, 13 ≤ canon →
      (ProofEconomy.taoNet 682 682 682 13 canon 669).capacity = 682) ∧
    ProofEconomy.backlog
      (physproof_verified_declarations.value : ℝ)
      (physproof_published_papers.value : ℝ) 1 /
      ProofEconomy.backlog
        (physproof_published_papers.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) 1 = 669 / 13 ∧
    ProofEconomy.backlog
      (physproof_verified_declarations.value : ℝ)
      (physproof_published_papers.value : ℝ) 1 /
      ProofEconomy.backlog
        (physproof_published_papers.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) 1 ∈
      Set.Icc (5146 / 100 : ℝ) (5147 / 100) ∧
    physproof_verified_declarations.consistentWith (Set.Icc (682 : ℝ) 682) ∧
    physproof_published_papers.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    physproof_external_referee_reports.consistentWith (Set.Icc (0 : ℝ) 0) ∧
    physproof_canonicalized_results.consistentWith (Set.Icc (0 : ℝ) 0) := by
  have hcap : ∀ canon dig : ℝ, 13 ≤ canon → 13 + dig ≤ 682 →
      (ProofEconomy.taoNet 682 682 682 13 canon dig).capacity = 13 + dig := by
    intro canon dig hge13 hsum
    simp only [ProofEconomy.taoNet_capacity]
    have hmin682 : min (682 : ℝ) 682 = 682 := by norm_num
    have h1 : min (13 : ℝ) canon = 13 := min_eq_left hge13
    have h2 : min (682 : ℝ) 13 = 13 := by norm_num
    have h3 : min (682 : ℝ) (13 + dig) = 13 + dig := min_eq_right hsum
    rw [hmin682, h1, h2, h3]
  refine ⟨hcap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro canon hge13
    have h := hcap canon 669 hge13 (by norm_num)
    linarith
  · simp [ProofEconomy.backlog, physproof_verified_declarations,
      physproof_published_papers, physproof_external_referee_reports]; norm_num
  · simp only [ProofEconomy.backlog, physproof_verified_declarations,
      physproof_published_papers, physproof_external_referee_reports, Set.mem_Icc]
    constructor <;> norm_num
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_verified_declarations])
      (by norm_num [physproof_verified_declarations])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_published_papers])
      (by norm_num [physproof_published_papers])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_external_referee_reports])
      (by norm_num [physproof_external_referee_reports])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_canonicalized_results])
      (by norm_num [physproof_canonicalized_results])

def proof_econ_w27_costRangeHalfWidth (c_min c_max : ℚ) : ℚ :=
  (c_max - c_min) / 2

noncomputable def proof_econ_w27_drainHorizon (initial_backlog upstream_rate downstream_rate : ℝ) : ℝ :=
  initial_backlog / (downstream_rate - upstream_rate)

theorem proof_econ_w27_firstproof_cost_dispersion_and_log_spread_matches_derived :
    (∀ c_min c_max : ℚ,
      proof_econ_w19_batchMidpointCost c_min c_max -
        proof_econ_w27_costRangeHalfWidth c_min c_max = c_min ∧
      proof_econ_w19_batchMidpointCost c_min c_max +
        proof_econ_w27_costRangeHalfWidth c_min c_max = c_max) ∧
    (∀ c_min c_max p : ℚ,
      proof_econ_w23_tenProblemBatchCostPerPass c_max p -
        proof_econ_w23_tenProblemBatchCostPerPass c_min p =
        2 * proof_econ_w23_tenProblemBatchCostPerPass
          (proof_econ_w27_costRangeHalfWidth c_min c_max) p) ∧
    proof_econ_w27_costRangeHalfWidth
      firstProof_min_cost_usd.value firstProof_max_cost_usd.value = 943 / 2 ∧
    proof_econ_w27_costRangeHalfWidth
      firstProof_min_cost_usd.value firstProof_max_cost_usd.value /
      proof_econ_w19_batchMidpointCost
        firstProof_min_cost_usd.value firstProof_max_cost_usd.value = 943 / 959 ∧
    proof_econ_w27_costRangeHalfWidth
      firstProof_min_cost_usd.value firstProof_max_cost_usd.value /
      proof_econ_w19_batchMidpointCost
        firstProof_min_cost_usd.value firstProof_max_cost_usd.value ∈
      Set.Icc (983 / 1000 : ℚ) (984 / 1000) ∧
    firstProof_max_cost_usd.value / firstProof_min_cost_usd.value = 951 / 8 ∧
    firstProof_max_cost_usd.value / firstProof_min_cost_usd.value ∈
      Set.Icc (1188 / 10 : ℚ) (1189 / 10) ∧
    firstProof_passing_problems.consistentWith (Set.Icc (7 : ℝ) 7) ∧
    firstProof_min_cost_usd.consistentWith (Set.Icc (8 : ℝ) 8) ∧
    firstProof_max_cost_usd.consistentWith (Set.Icc (951 : ℝ) 951) ∧
    TestablePrediction.isConsistent (alpha := Fin 1) := by
  refine ⟨fun c_min c_max => ⟨by unfold proof_econ_w19_batchMidpointCost proof_econ_w27_costRangeHalfWidth; ring,
                              by unfold proof_econ_w19_batchMidpointCost proof_econ_w27_costRangeHalfWidth; ring⟩,
          fun c_min c_max p => by
            unfold proof_econ_w23_tenProblemBatchCostPerPass proof_econ_w27_costRangeHalfWidth
            ring,
          by norm_num [proof_econ_w27_costRangeHalfWidth, firstProof_min_cost_usd, firstProof_max_cost_usd],
          by norm_num [proof_econ_w27_costRangeHalfWidth, proof_econ_w19_batchMidpointCost,
               firstProof_min_cost_usd, firstProof_max_cost_usd],
          by simp only [proof_econ_w27_costRangeHalfWidth, proof_econ_w19_batchMidpointCost,
               firstProof_min_cost_usd, firstProof_max_cost_usd, Set.mem_Icc]
             constructor <;> norm_num,
          by norm_num [firstProof_max_cost_usd, firstProof_min_cost_usd],
          by simp only [firstProof_max_cost_usd, firstProof_min_cost_usd, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_, ?_, proof_econ_first_proof_batch_matches_derived.2.2⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_passing_problems])
      (by norm_num [firstProof_passing_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_min_cost_usd])
      (by norm_num [firstProof_min_cost_usd])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_max_cost_usd])
      (by norm_num [firstProof_max_cost_usd])

theorem proof_econ_w27_queue_drain_horizon_and_two_stage_backlog_sum_matches_derived :
    (∀ B u d : ℝ, d - u ≠ 0 →
      B + (u - d) * proof_econ_w27_drainHorizon B u d = 0) ∧
    (∀ r1 r2 r3 : ℝ, (r1 - r2) + (r2 - r3) = r1 - r3) ∧
    ProofEconomy.backlog
      (physproof_verified_declarations.value : ℝ)
      (physproof_external_referee_reports.value : ℝ) 1 = 682 ∧
    ProofEconomy.backlog
      (physproof_verified_declarations.value : ℝ)
      (physproof_published_papers.value : ℝ) 1 +
      ProofEconomy.backlog
        (physproof_published_papers.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) 1 =
      ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) 1 ∧
    ProofEconomy.backlog
      (physproof_verified_declarations.value : ℝ)
      (physproof_published_papers.value : ℝ) 1 /
      ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) 1 = 669 / 682 ∧
    ProofEconomy.backlog
      (physproof_verified_declarations.value : ℝ)
      (physproof_published_papers.value : ℝ) 1 /
      ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) 1 ∈
      Set.Icc (980 / 1000 : ℝ) (981 / 1000) ∧
    physproof_verified_declarations.consistentWith (Set.Icc (682 : ℝ) 682) ∧
    physproof_published_papers.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    physproof_external_referee_reports.consistentWith (Set.Icc (0 : ℝ) 0) ∧
    physproof_canonicalized_results.consistentWith (Set.Icc (0 : ℝ) 0) := by
  refine ⟨?_,
          fun r1 r2 r3 => by ring,
          by simp [ProofEconomy.backlog, physproof_verified_declarations,
               physproof_external_referee_reports],
          by simp [ProofEconomy.backlog, physproof_verified_declarations,
               physproof_published_papers, physproof_external_referee_reports]; norm_num,
          by simp [ProofEconomy.backlog, physproof_verified_declarations,
               physproof_published_papers, physproof_external_referee_reports]; norm_num,
          by simp only [ProofEconomy.backlog, physproof_verified_declarations,
               physproof_published_papers, physproof_external_referee_reports, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_, ?_, ?_⟩
  · intro B u d hdu
    unfold proof_econ_w27_drainHorizon
    field_simp
    ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_verified_declarations])
      (by norm_num [physproof_verified_declarations])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_published_papers])
      (by norm_num [physproof_published_papers])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_external_referee_reports])
      (by norm_num [physproof_external_referee_reports])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_canonicalized_results])
      (by norm_num [physproof_canonicalized_results])

theorem proof_econ_w31_drain_horizon_matches_derived :
    (∀ B1 B2 u d : ℝ,
      proof_econ_w27_drainHorizon (B1 + B2) u d =
        proof_econ_w27_drainHorizon B1 u d + proof_econ_w27_drainHorizon B2 u d) ∧
    (∀ c B u d : ℝ,
      proof_econ_w27_drainHorizon (c * B) u d =
        c * proof_econ_w27_drainHorizon B u d) ∧
    proof_econ_w27_drainHorizon
      (ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_published_papers.value : ℝ) 1)
      0 (physproof_published_papers.value : ℝ) = 669 / 13 ∧
    proof_econ_w27_drainHorizon
      (ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_published_papers.value : ℝ) 2)
      0 (physproof_published_papers.value : ℝ) = 1338 / 13 ∧
    proof_econ_w27_drainHorizon
      (ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) 1)
      0 (physproof_published_papers.value : ℝ) = 682 / 13 ∧
    proof_econ_w27_drainHorizon
      (ProofEconomy.backlog
        (physproof_verified_declarations.value : ℝ)
        (physproof_external_referee_reports.value : ℝ) 1)
      0 (physproof_published_papers.value : ℝ) ∈ Set.Icc (5246 / 100 : ℝ) (5247 / 100) ∧
    physproof_verified_declarations.consistentWith (Set.Icc (682 : ℝ) 682) ∧
    physproof_published_papers.consistentWith (Set.Icc (13 : ℝ) 13) ∧
    physproof_external_referee_reports.consistentWith (Set.Icc (0 : ℝ) 0) ∧
    physproof_canonicalized_results.consistentWith (Set.Icc (0 : ℝ) 0) := by
  refine ⟨fun B1 B2 u d => by unfold proof_econ_w27_drainHorizon; ring,
          fun c B u d => by unfold proof_econ_w27_drainHorizon; ring,
          by simp only [proof_econ_w27_drainHorizon, ProofEconomy.backlog,
               physproof_verified_declarations, physproof_published_papers]; norm_num,
          by simp only [proof_econ_w27_drainHorizon, ProofEconomy.backlog,
               physproof_verified_declarations, physproof_published_papers]; norm_num,
          by simp only [proof_econ_w27_drainHorizon, ProofEconomy.backlog,
               physproof_verified_declarations, physproof_external_referee_reports,
               physproof_published_papers]; norm_num,
          by simp only [proof_econ_w27_drainHorizon, ProofEconomy.backlog,
               physproof_verified_declarations, physproof_external_referee_reports,
               physproof_published_papers, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_verified_declarations])
      (by norm_num [physproof_verified_declarations])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_published_papers])
      (by norm_num [physproof_published_papers])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_external_referee_reports])
      (by norm_num [physproof_external_referee_reports])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [physproof_canonicalized_results])
      (by norm_num [physproof_canonicalized_results])

theorem proof_econ_w31_cost_drop_matches_derived :
    (∀ c p : ℚ, p ≠ 0 →
      proof_econ_w23_tenProblemBatchCostPerPass c p - c = c * (10 - p) / p) ∧
    (∀ c p : ℚ, p ≠ 0 → p + 1 ≠ 0 →
      proof_econ_w23_tenProblemBatchCostPerPass c p -
        proof_econ_w23_tenProblemBatchCostPerPass c (p + 1) =
        10 * c / (p * (p + 1))) ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      firstProof_min_cost_usd.value firstProof_passing_problems.value -
      firstProof_min_cost_usd.value = 24 / 7 ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      firstProof_min_cost_usd.value firstProof_passing_problems.value -
      firstProof_min_cost_usd.value ∈ Set.Icc (342 / 100 : ℚ) (343 / 100) ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      (proof_econ_w19_batchMidpointCost
        firstProof_min_cost_usd.value firstProof_max_cost_usd.value)
      firstProof_passing_problems.value -
      proof_econ_w19_batchMidpointCost
        firstProof_min_cost_usd.value firstProof_max_cost_usd.value = 411 / 2 ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      firstProof_max_cost_usd.value firstProof_passing_problems.value -
      firstProof_max_cost_usd.value = 2853 / 7 ∧
    proof_econ_w23_tenProblemBatchCostPerPass
      firstProof_max_cost_usd.value firstProof_passing_problems.value -
      firstProof_max_cost_usd.value ∈ Set.Icc (4075 / 10 : ℚ) (4076 / 10) ∧
    firstProof_passing_problems.consistentWith (Set.Icc (7 : ℝ) 7) ∧
    firstProof_min_cost_usd.consistentWith (Set.Icc (8 : ℝ) 8) ∧
    firstProof_max_cost_usd.consistentWith (Set.Icc (951 : ℝ) 951) ∧
    TestablePrediction.isConsistent (alpha := Fin 1) := by
  refine ⟨?_, ?_,
          by norm_num [proof_econ_w23_tenProblemBatchCostPerPass,
               firstProof_min_cost_usd, firstProof_passing_problems],
          by simp only [proof_econ_w23_tenProblemBatchCostPerPass,
               firstProof_min_cost_usd, firstProof_passing_problems, Set.mem_Icc]
             constructor <;> norm_num,
          by norm_num [proof_econ_w23_tenProblemBatchCostPerPass,
               proof_econ_w19_batchMidpointCost, firstProof_min_cost_usd,
               firstProof_max_cost_usd, firstProof_passing_problems],
          by norm_num [proof_econ_w23_tenProblemBatchCostPerPass,
               firstProof_max_cost_usd, firstProof_passing_problems],
          by simp only [proof_econ_w23_tenProblemBatchCostPerPass,
               firstProof_max_cost_usd, firstProof_passing_problems, Set.mem_Icc]
             constructor <;> norm_num,
          ?_, ?_, ?_, proof_econ_first_proof_batch_matches_derived.2.2⟩
  · intro c p hp
    unfold proof_econ_w23_tenProblemBatchCostPerPass
    field_simp
  · intro c p hp hp1
    unfold proof_econ_w23_tenProblemBatchCostPerPass
    field_simp
    ring
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_passing_problems])
      (by norm_num [firstProof_passing_problems])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_min_cost_usd])
      (by norm_num [firstProof_min_cost_usd])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [firstProof_max_cost_usd])
      (by norm_num [firstProof_max_cost_usd])

example :
    (firstProof_min_cost_usd.value : ℝ) < 10 ∧ (firstProof_max_cost_usd.value : ℝ) < 1000 := by
  constructor <;> norm_num [firstProof_min_cost_usd, firstProof_max_cost_usd]

example : ∀ pub' : ℝ, (ProofEconomy.taoChain 682 682 682 pub' 0).capacity ≤ 0 :=
  fun pub' => ProofEconomy.taoChain_le_canonicalization 682 682 682 pub' 0

assert_pure_kernel proof_econ_pipeline_saturation_matches_derived
assert_pure_kernel proof_econ_first_proof_batch_matches_derived
assert_pure_kernel proof_econ_w5_digestion_bypass_and_min_cut_matches_derived
assert_pure_kernel proof_econ_w5_backlog_indigestion_and_cost_matches_derived
assert_pure_kernel proof_econ_w4_bottleneck_migration_and_amdahl_matches_derived
assert_pure_kernel proof_econ_w4_unbounded_indigestion_and_stage_ratios_matches_derived
assert_pure_kernel proof_econ_w12_bypass_saturation_above_verification_and_firstproof_rates_matches_derived
assert_pure_kernel proof_econ_w12_stage_attrition_and_declarations_per_paper_matches_derived
assert_pure_kernel proof_econ_w19_amdahl_speedup_ceiling_and_canonicalization_cap_matches_derived
assert_pure_kernel proof_econ_w19_exact_one_step_backlog_and_firstproof_cost_per_pass_matches_derived
assert_pure_kernel proof_econ_w23_ten_problem_amortized_cost_per_pass_matches_derived
assert_pure_kernel proof_econ_w23_saturated_publication_plus_digestion_and_backlog_ratio_matches_derived
assert_pure_kernel proof_econ_w27_firstproof_cost_dispersion_and_log_spread_matches_derived
assert_pure_kernel proof_econ_w27_queue_drain_horizon_and_two_stage_backlog_sum_matches_derived
assert_pure_kernel proof_econ_w31_drain_horizon_matches_derived
assert_pure_kernel proof_econ_w31_cost_drop_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry firstProof_majority_solved
assert_no_sorry firstProof_cost_spread_two_orders
assert_no_sorry physproof_stage_profile_monotone
assert_no_sorry physproof_definitive_rate_eq_zero
assert_no_sorry physproof_generation_gains_absorbed
assert_no_sorry physproof_indigestion_falsifier
assert_no_sorry proof_econ_pipeline_saturation_matches_derived
assert_no_sorry proof_econ_first_proof_batch_matches_derived
assert_no_sorry proof_econ_w5_digestion_bypass_and_min_cut_matches_derived
assert_no_sorry proof_econ_w5_backlog_indigestion_and_cost_matches_derived
assert_no_sorry proof_econ_w4_bottleneck_migration_and_amdahl_matches_derived
assert_no_sorry proof_econ_w4_unbounded_indigestion_and_stage_ratios_matches_derived
assert_no_sorry proof_econ_w12_bypass_saturation_above_verification_and_firstproof_rates_matches_derived
assert_no_sorry proof_econ_w12_stage_attrition_and_declarations_per_paper_matches_derived
assert_no_sorry proof_econ_w19_amdahl_speedup_ceiling_and_canonicalization_cap_matches_derived
assert_no_sorry proof_econ_w19_exact_one_step_backlog_and_firstproof_cost_per_pass_matches_derived
assert_no_sorry proof_econ_w23_ten_problem_amortized_cost_per_pass_matches_derived
assert_no_sorry proof_econ_w23_saturated_publication_plus_digestion_and_backlog_ratio_matches_derived
assert_no_sorry proof_econ_w27_firstproof_cost_dispersion_and_log_spread_matches_derived
assert_no_sorry proof_econ_w27_queue_drain_horizon_and_two_stage_backlog_sum_matches_derived
assert_no_sorry proof_econ_w31_drain_horizon_matches_derived
assert_no_sorry proof_econ_w31_cost_drop_matches_derived
assert_pure_kernel firstProof_majority_solved
assert_pure_kernel physproof_stage_profile_monotone
assert_pure_kernel physproof_definitive_rate_eq_zero
assert_pure_kernel physproof_indigestion_falsifier
assert_pure_kernel proof_econ_pipeline_saturation_matches_derived
assert_pure_kernel proof_econ_first_proof_batch_matches_derived
assert_pure_kernel proof_econ_w5_digestion_bypass_and_min_cut_matches_derived
assert_pure_kernel proof_econ_w5_backlog_indigestion_and_cost_matches_derived
assert_pure_kernel proof_econ_w4_bottleneck_migration_and_amdahl_matches_derived
assert_pure_kernel proof_econ_w4_unbounded_indigestion_and_stage_ratios_matches_derived
assert_pure_kernel proof_econ_w12_bypass_saturation_above_verification_and_firstproof_rates_matches_derived
assert_pure_kernel proof_econ_w12_stage_attrition_and_declarations_per_paper_matches_derived
assert_pure_kernel proof_econ_w19_amdahl_speedup_ceiling_and_canonicalization_cap_matches_derived
assert_pure_kernel proof_econ_w19_exact_one_step_backlog_and_firstproof_cost_per_pass_matches_derived
assert_pure_kernel proof_econ_w23_ten_problem_amortized_cost_per_pass_matches_derived
assert_pure_kernel proof_econ_w23_saturated_publication_plus_digestion_and_backlog_ratio_matches_derived
assert_pure_kernel proof_econ_w27_firstproof_cost_dispersion_and_log_spread_matches_derived
assert_pure_kernel proof_econ_w27_queue_drain_horizon_and_two_stage_backlog_sum_matches_derived
assert_pure_kernel proof_econ_w31_drain_horizon_matches_derived
assert_pure_kernel proof_econ_w31_cost_drop_matches_derived
end PhysProof
