import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Consistency
import PhysProof.Foundations.Complexity.RandomSAT
import PhysProof.Foundations.Complexity.RandomSATBridge
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! SAT Hardness Test — Empirical anchor for The Polynomial Haystack, Compiled, the session-904 paper on P versus NP as the polynomial-budget form of the verification asymmetry. -/

set_option linter.style.longLine false

namespace PhysProof

open PhysProof.RandomSAT

def sat3_source : String :=
  "PhysProof-early archive (sat-hardness runner, seed 20260910, model W (with replacement), n = 60, 200 instances per cell, DPLL with unit propagation and pure-literal elimination, decision cap 2·10⁶ (no instance censored); session 904, 2026-09-11; .sat-hardness.json summary_pins)"

def sat3_verifyCost (m : ℕ) : ℕ := 3 * m

def sat3_sat_count_n60_a30 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 3.0: satisfiable count of 200"
  source := sat3_source
  doi := ""
  year := 2026
  value := 200
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_sat_count_n60_a426 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 4.26: satisfiable count of 200"
  source := sat3_source
  doi := ""
  year := 2026
  value := 94
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_sat_count_n60_a55 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 5.5: satisfiable count of 200"
  source := sat3_source
  doi := ""
  year := 2026
  value := 0
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_sat_count_n60_a60 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 6.0: satisfiable count of 200"
  source := sat3_source
  doi := ""
  year := 2026
  value := 0
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_sat_count_n60_a70 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 7.0: satisfiable count of 200 (Popper cell)"
  source := sat3_source
  doi := ""
  year := 2026
  value := 0
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_sat_fraction_n60_a426 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 4.26: satisfiable fraction"
  source := sat3_source
  doi := ""
  year := 2026
  value := 47 / 100
  uncertainty := 71 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_sat_fraction_n60_a55 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 5.5: satisfiable fraction (rule-of-three interval)"
  source := sat3_source
  doi := ""
  year := 2026
  value := 3 / 400
  uncertainty := 3 / 400
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_decisions_n60_a30 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 3.0: median DPLL decisions"
  source := sat3_source
  doi := ""
  year := 2026
  value := 11
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_decisions_n60_a426 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 4.26: median DPLL decisions"
  source := sat3_source
  doi := ""
  year := 2026
  value := 55
  uncertainty := 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_decisions_n60_a55 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 5.5: median DPLL decisions"
  source := sat3_source
  doi := ""
  year := 2026
  value := 39
  uncertainty := 4
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_decisions_n60_a60 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 6.0: median DPLL decisions"
  source := sat3_source
  doi := ""
  year := 2026
  value := 30
  uncertainty := 3
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_decisions_n60_a70 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 7.0: median DPLL decisions"
  source := sat3_source
  doi := ""
  year := 2026
  value := 20
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_visits_n60_a30 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 3.0: median literal evaluations during search"
  source := sat3_source
  doi := ""
  year := 2026
  value := 53673 / 2
  uncertainty := 860
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_visits_n60_a426 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 4.26: median literal evaluations during search"
  source := sat3_source
  doi := ""
  year := 2026
  value := 206344
  uncertainty := 41000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_visits_n60_a60 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 6.0: median literal evaluations during search"
  source := sat3_source
  doi := ""
  year := 2026
  value := 279579 / 2
  uncertainty := 12000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_median_propagations_n60_a426 : Measurement where
  experimentName := "random 3-SAT model W, n = 60, α = 4.26: median unit propagations during search"
  source := sat3_source
  doi := ""
  year := 2026
  value := 974
  uncertainty := 200
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_alpha_half_n20 : Measurement where
  experimentName := "random 3-SAT model W, n = 20: clause density at which the satisfiable fraction crosses 1/2"
  source := sat3_source
  doi := ""
  year := 2026
  value := 252 / 55
  uncertainty := 82 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_alpha_half_n60 : Measurement where
  experimentName := "random 3-SAT model W, n = 60: clause density at which the satisfiable fraction crosses 1/2"
  source := sat3_source
  doi := ""
  year := 2026
  value := 339 / 80
  uncertainty := 38 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_alpha_half_n100 : Measurement where
  experimentName := "random 3-SAT model W, n = 100: clause density at which the satisfiable fraction crosses 1/2"
  source := sat3_source
  doi := ""
  year := 2026
  value := 1701 / 400
  uncertainty := 53 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sat3_scaling_slope_w : Measurement where
  experimentName := "random 3-SAT model W, α = 4.26, n = 20…100: slope of log₂(median decisions) per variable"
  source := sat3_source
  doi := ""
  year := 2026
  value := 389 / 5000
  uncertainty := 17 / 5000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive Sat3FirstMomentN60Test : Type

noncomputable instance : TestablePrediction Sat3FirstMomentN60Test where
  theoreticalBound := Set.Icc (0 : ℝ) (85 / 1000)
  measurement := sat3_sat_fraction_n60_a55

theorem sat3FirstMomentN60Test_consistent :
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) := by
  change sat3_sat_fraction_n60_a55.consistentWith (Set.Icc (0 : ℝ) (85 / 1000))
  apply Measurement.consistentWith_Icc
  · norm_num [sat3_sat_fraction_n60_a55]
  · norm_num [sat3_sat_fraction_n60_a55]

theorem sat3_bound_edge_is_theorem_backed : satProb 60 330 ≤ 85 / 1000 :=
  le_trans (satProb_le 60 330 (by norm_num)) (le_of_lt first_moment_n60_alpha55)

set_option exponentiation.threshold 1000 in
theorem sat3_expected_count_n60_a55_lt :
    200 * ((2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 330) < 1681 / 100 := by
  norm_num

def sat3_expected_sat_count_n60_a70 : ℚ := 200 * ((2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 420)

theorem sat3_expected_count_tiny : sat3_expected_sat_count_n60_a70 < 1 / 1000 := by
  unfold sat3_expected_sat_count_n60_a70
  exact first_moment_n60_alpha7

theorem sat3_markov_falsifier (k : ℕ) (hk : 1 ≤ k) :
    sat3_expected_sat_count_n60_a70 / k < 1 / 1000 := by
  have hE : 0 ≤ sat3_expected_sat_count_n60_a70 := by
    unfold sat3_expected_sat_count_n60_a70
    positivity
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  exact lt_of_le_of_lt (div_le_self hE hk') sat3_expected_count_tiny

theorem sat3_popper_cell_observed_zero : sat3_sat_count_n60_a70.value = 0 := rfl

theorem sat3_easy_hard_easy_n60 :
    sat3_median_decisions_n60_a30.disjointFrom sat3_median_decisions_n60_a426 ∧
    sat3_median_decisions_n60_a60.disjointFrom sat3_median_decisions_n60_a426 :=
  ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sat3_median_decisions_n60_a30, sat3_median_decisions_n60_a426]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sat3_median_decisions_n60_a60, sat3_median_decisions_n60_a426])⟩

theorem sat3_unsat_side_harder :
    sat3_median_decisions_n60_a30.disjointFrom sat3_median_decisions_n60_a60 :=
  Measurement.disjointFrom_of_upper_lt_lower _ _
    (by norm_num [sat3_median_decisions_n60_a30, sat3_median_decisions_n60_a60])

theorem sat3_unsat_side_decreases :
    sat3_median_decisions_n60_a55.disjointFrom sat3_median_decisions_n60_a426 ∧
    sat3_median_decisions_n60_a60.disjointFrom sat3_median_decisions_n60_a55 ∧
    sat3_median_decisions_n60_a70.disjointFrom sat3_median_decisions_n60_a60 :=
  ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sat3_median_decisions_n60_a55, sat3_median_decisions_n60_a426]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sat3_median_decisions_n60_a60, sat3_median_decisions_n60_a55]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sat3_median_decisions_n60_a70, sat3_median_decisions_n60_a60])⟩

theorem sat3_easy_hard_easy_visits_n60 :
    sat3_median_visits_n60_a30.disjointFrom sat3_median_visits_n60_a426 ∧
    sat3_median_visits_n60_a60.disjointFrom sat3_median_visits_n60_a426 :=
  ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sat3_median_visits_n60_a30, sat3_median_visits_n60_a426]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sat3_median_visits_n60_a60, sat3_median_visits_n60_a426])⟩

theorem sat3_falsifies_no_peak (T : Prop)
    (hT : T → sat3_median_decisions_n60_a426.value ≤ sat3_median_decisions_n60_a30.value) :
    ¬ T := fun t => by
  have h := hT t
  norm_num [sat3_median_decisions_n60_a426, sat3_median_decisions_n60_a30] at h

theorem sat3_a426_straddles_half : (1 / 2 : ℝ) ∈ sat3_sat_fraction_n60_a426.interval := by
  simp only [Measurement.interval, Set.mem_Icc, sat3_sat_fraction_n60_a426]
  norm_num

theorem sat3_verify_n60_a426 : sat3_verifyCost 256 = 768 := rfl

theorem sat3_p4_refuted_on_decisions :
    sat3_median_decisions_n60_a426.value + sat3_median_decisions_n60_a426.uncertainty <
      (sat3_verifyCost 256 : ℚ) := by
  norm_num [sat3_median_decisions_n60_a426, sat3_verifyCost]

theorem sat3_p4_refuted_on_propagations :
    sat3_median_propagations_n60_a426.value + sat3_median_propagations_n60_a426.uncertainty <
      100 * (sat3_verifyCost 256 : ℚ) := by
  norm_num [sat3_median_propagations_n60_a426, sat3_verifyCost]

theorem sat3_search_exceeds_verify_100x :
    100 * (sat3_verifyCost 256 : ℚ) <
      sat3_median_visits_n60_a426.value - sat3_median_visits_n60_a426.uncertainty := by
  norm_num [sat3_median_visits_n60_a426, sat3_verifyCost]

theorem sat3_visits_ratio_bracket :
    (215 : ℚ) < (sat3_median_visits_n60_a426.value - sat3_median_visits_n60_a426.uncertainty) /
        sat3_verifyCost 256 ∧
    (sat3_median_visits_n60_a426.value + sat3_median_visits_n60_a426.uncertainty) /
        sat3_verifyCost 256 < 323 := by
  constructor <;> norm_num [sat3_median_visits_n60_a426, sat3_verifyCost]

theorem sat3_crossover_drifts_down :
    sat3_alpha_half_n60.disjointFrom sat3_alpha_half_n20 :=
  Measurement.disjointFrom_of_upper_lt_lower _ _
    (by norm_num [sat3_alpha_half_n60, sat3_alpha_half_n20])

theorem sat3_crossover_flattens :
    (sat3_alpha_half_n60.value : ℝ) ∈ sat3_alpha_half_n100.interval := by
  simp only [Measurement.interval, Set.mem_Icc, sat3_alpha_half_n60, sat3_alpha_half_n100]
  norm_num

theorem sat3_slope_positive :
    0 < (sat3_scaling_slope_w.value : ℝ) - sat3_scaling_slope_w.uncertainty := by
  norm_num [sat3_scaling_slope_w]

theorem sat3_doubling_between_12_and_14 :
    (1 / 14 : ℝ) ≤ (sat3_scaling_slope_w.value : ℝ) - sat3_scaling_slope_w.uncertainty ∧
    (sat3_scaling_slope_w.value : ℝ) + sat3_scaling_slope_w.uncertainty ≤ 1 / 12 := by
  constructor <;> norm_num [sat3_scaling_slope_w]

def satHardnessAnchoringScope : List String :=
  [ "PROVED, independent of any measurement: P ⊆ NP over Mathlib's TM2 model; the 2^k certificate count and the decidability of bounded search; every polynomial eventually below 2^n; finitely many agreeing data points fix neither growth law; the with-replacement 3-SAT first-moment bound satProb n m ≤ 2^n (7/8)^m and its threshold constant in (5.19, 5.20); the brute-force crossovers n ≥ 399 (universe) and n ≥ 228 (lifetime laptop). None of these uses a number from this file."
  , "MEASURED, independent of any theorem: one DPLL solver's satisfiable counts and median costs on model W at n = 60 (seed 20260910, 200 instances per cell), the crossovers at n = 20, 60, 100 and the growth slope over n = 20…100. One cell is tested against a theorem (α = 5.5 against 2^60 (7/8)^330 < 0.085) and one against a Markov bound (α = 7); the pre-registered P4 was refuted on its own units and holds only like-for-like."
  , "NOT CLAIMED: that any measurement here bears on P vs NP — Complexity.agree_below_not_determine_growth is the theorem that says no finite table can; that model W's finite-size crossover 4.24 is the literature's threshold 4.27 or lies in the rigorous bracket [3.52, 4.4898], which belong to the distinct-variable model and to n → ∞; that 'search cost' means anything beyond this solver on this machine." ]

example : (3 : ℚ) / 400 - 3 / 400 = 0 ∧ (3 : ℚ) / 400 + 3 / 400 = 3 / 200 := by norm_num

example : (2 / 10 : ℝ) ∉ Set.Icc (0 : ℝ) (85 / 1000) := by norm_num [Set.mem_Icc]

example : (3 : ℕ) * 60 = 180 ∧ (426 : ℕ) * 60 / 100 = 255 ∧ (55 : ℕ) * 60 / 10 = 330 ∧
    (6 : ℕ) * 60 = 360 ∧ (7 : ℕ) * 60 = 420 := by decide

example : (426 * 60 + 50) / 100 = 256 := by decide

example : (4 * (47 / 100 : ℚ) * (53 / 100) / 200) < (71 / 1000) ^ 2 := by norm_num

example :
    sat3_sat_fraction_n60_a55.dimension = Dimension.dimensionless ∧
    sat3_median_visits_n60_a426.dimension = Dimension.dimensionless ∧
    sat3_scaling_slope_w.dimension = Dimension.dimensionless :=
  ⟨rfl, rfl, rfl⟩

example : satHardnessAnchoringScope.length = 3 := rfl

example : sat3_verifyCost 180 = 540 ∧ sat3_verifyCost 420 = 1260 := ⟨rfl, rfl⟩

theorem sat_hardness_first_moment_bound_matches_derived :
    satProb 60 330 ≤ (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 330 ∧
    satProb 60 330 ≤ 85 / 1000 ∧
    sat3_sat_fraction_n60_a55.value + sat3_sat_fraction_n60_a55.uncertainty = 15 / 1000 ∧
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) :=
  ⟨satProb_le 60 330 (by norm_num),
   sat3_bound_edge_is_theorem_backed,
   by unfold sat3_sat_fraction_n60_a55; norm_num,
   sat3FirstMomentN60Test_consistent⟩

theorem sat_hardness_verify_cost_asymmetry_matches_derived :
    sat3_verifyCost 256 = 768 ∧
    sat3_median_decisions_n60_a426.value + sat3_median_decisions_n60_a426.uncertainty <
      (sat3_verifyCost 256 : ℚ) ∧
    ((215 : ℚ) < (sat3_median_visits_n60_a426.value - sat3_median_visits_n60_a426.uncertainty) /
        sat3_verifyCost 256 ∧
     (sat3_median_visits_n60_a426.value + sat3_median_visits_n60_a426.uncertainty) /
        sat3_verifyCost 256 < 323) ∧
    sat3_median_visits_n60_a426.consistentWith
      (Set.Icc (215 * (sat3_verifyCost 256 : ℝ)) (323 * (sat3_verifyCost 256 : ℝ))) :=
  ⟨sat3_verify_n60_a426,
   sat3_p4_refuted_on_decisions,
   sat3_visits_ratio_bracket,
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_visits_n60_a426, sat3_verifyCost])
     (by norm_num [sat3_median_visits_n60_a426, sat3_verifyCost])⟩

theorem sat_hardness_phase_transition_profile_matches_derived :
    (sat3_median_decisions_n60_a30.disjointFrom sat3_median_decisions_n60_a426 ∧
     sat3_median_decisions_n60_a60.disjointFrom sat3_median_decisions_n60_a426) ∧
    (1 / 2 : ℝ) ∈ sat3_sat_fraction_n60_a426.interval ∧
    sat3_scaling_slope_w.consistentWith (Set.Icc (1 / 14 : ℝ) (1 / 12)) :=
  ⟨sat3_easy_hard_easy_n60,
   sat3_a426_straddles_half,
   Measurement.consistentWith_Icc _ _ _
     sat3_doubling_between_12_and_14.1
     sat3_doubling_between_12_and_14.2⟩

theorem sat_hardness_popper_cell_markov_matches_derived :
    satProb 60 420 ≤ (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 420 ∧
    200 * satProb 60 420 < 1 / 1000 ∧
    sat3_expected_sat_count_n60_a70 < 1 / 1000 ∧
    sat3_sat_count_n60_a70.value = 0 ∧
    sat3_sat_count_n60_a70.consistentWith (Set.Icc (0 : ℝ) (999 / 1000)) ∧
    sat3_verifyCost 420 = 1260 := by
  have hprob : satProb 60 420 ≤ (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 420 :=
    satProb_le 60 420 (by norm_num)
  have hexp : 200 * satProb 60 420 ≤ sat3_expected_sat_count_n60_a70 := by
    unfold sat3_expected_sat_count_n60_a70
    linarith
  refine ⟨hprob, lt_of_le_of_lt hexp sat3_expected_count_tiny,
          sat3_expected_count_tiny, sat3_popper_cell_observed_zero,
          Measurement.consistentWith_Icc _ _ _
            (by norm_num [sat3_sat_count_n60_a70])
            (by norm_num [sat3_sat_count_n60_a70]),
          rfl⟩

theorem sat_hardness_unsat_descent_and_crossover_matches_derived :
    (sat3_verifyCost 180 = 540 ∧ sat3_verifyCost 256 = 768 ∧
     sat3_verifyCost 330 = 990 ∧ sat3_verifyCost 360 = 1080 ∧
     sat3_verifyCost 420 = 1260) ∧
    (sat3_median_decisions_n60_a55.disjointFrom sat3_median_decisions_n60_a426 ∧
     sat3_median_decisions_n60_a60.disjointFrom sat3_median_decisions_n60_a55 ∧
     sat3_median_decisions_n60_a70.disjointFrom sat3_median_decisions_n60_a60) ∧
    (sat3_median_visits_n60_a30.disjointFrom sat3_median_visits_n60_a426 ∧
     sat3_median_visits_n60_a60.disjointFrom sat3_median_visits_n60_a426) ∧
    sat3_alpha_half_n60.disjointFrom sat3_alpha_half_n20 ∧
    (sat3_alpha_half_n60.value : ℝ) ∈ sat3_alpha_half_n100.interval :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
   sat3_unsat_side_decreases,
   sat3_easy_hard_easy_visits_n60,
   sat3_crossover_drifts_down,
   sat3_crossover_flattens⟩

theorem sat_hardness_alpha60_first_moment_and_counts_matches_derived :
    satProb 60 360 ≤ (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 360 ∧
    satProb 60 360 < 2 / 1000 ∧
    200 * satProb 60 360 < 2 / 5 ∧
    sat3_sat_count_n60_a426.value / 200 = sat3_sat_fraction_n60_a426.value ∧
    sat3_sat_count_n60_a55.consistentWith (Set.Icc (0 : ℝ) (1681 / 100)) ∧
    sat3_sat_count_n60_a60.value = 0 := by
  have hle : satProb 60 360 ≤ (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 360 :=
    satProb_le 60 360 (by norm_num)
  have hlt : satProb 60 360 < 2 / 1000 := lt_of_le_of_lt hle first_moment_n60_alpha6
  refine ⟨hle, hlt, by linarith,
          by unfold sat3_sat_count_n60_a426 sat3_sat_fraction_n60_a426; norm_num,
          Measurement.consistentWith_Icc _ _ _
            (by norm_num [sat3_sat_count_n60_a55])
            (by norm_num [sat3_sat_count_n60_a55]),
          rfl⟩

theorem sat_hardness_threshold_bracket_and_propagations_matches_derived :
    ((519 / 100 : ℝ) < Real.log 2 / Real.log (8 / 7) ∧
      Real.log 2 / Real.log (8 / 7) < 52 / 10) ∧
    (kkl_lower < mmz_cavity ∧ mmz_cavity < dkmp_upper ∧ dkmp_upper < first_moment_alpha) ∧
    sat3_median_propagations_n60_a426.value + sat3_median_propagations_n60_a426.uncertainty <
      100 * (sat3_verifyCost 256 : ℚ) ∧
    sat3_median_decisions_n60_a30.consistentWith (Set.Icc (0 : ℝ) 44) ∧
    sat3_median_decisions_n60_a426.consistentWith (Set.Icc (34 : ℝ) 2000000) ∧
    sat3_median_decisions_n60_a60.consistentWith (Set.Icc (13 : ℝ) 44) :=
  ⟨first_moment_constant_bracket,
   bracket_consistent,
   sat3_p4_refuted_on_propagations,
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a30])
     (by norm_num [sat3_median_decisions_n60_a30]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a426])
     (by norm_num [sat3_median_decisions_n60_a426]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a60])
     (by norm_num [sat3_median_decisions_n60_a60])⟩

theorem sat_hardness_clause_and_formula_combinatorics_matches_derived :
    (∀ (n : ℕ) (σ : Fin n → Bool),
      Fintype.card (Clause3 n) = (2 * n) ^ 3 ∧
      (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = false)).card = n ^ 3 ∧
      (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = true)).card = 7 * n ^ 3) ∧
    Fintype.card (Clause3 60) = 1728000 ∧
    (∀ (n m : ℕ) (σ : Fin n → Bool),
      Fintype.card (Formula n m) = ((2 * n) ^ 3) ^ m ∧
      (Finset.univ.filter (fun F : Formula n m => F.Sat σ)).card = (7 * n ^ 3) ^ m ∧
      (satisfiable n m).card ≤ 2 ^ n * (7 * n ^ 3) ^ m) ∧
    sat3_sat_count_n60_a30.value / 200 = 1 ∧
    sat3_sat_count_n60_a30.consistentWith (Set.Icc (200 : ℝ) 200) ∧
    sat3_sat_fraction_n60_a426.consistentWith (Set.Icc (399 / 1000 : ℝ) (541 / 1000)) :=
  ⟨fun n σ => ⟨card_Clause3 n, falsified_card σ, satisfied_card σ⟩,
   by rw [card_Clause3]; norm_num,
   fun n m σ => ⟨card_formula n m, sat_by_card σ, satisfiable_card_le n m⟩,
   by norm_num [sat3_sat_count_n60_a30],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_sat_count_n60_a30]) (by norm_num [sat3_sat_count_n60_a30]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_sat_fraction_n60_a426]) (by norm_num [sat3_sat_fraction_n60_a426])⟩

theorem sat_hardness_propagation_to_verify_and_crossover_brackets_matches_derived :
    ((1 : ℚ) <
      (sat3_median_propagations_n60_a426.value -
        sat3_median_propagations_n60_a426.uncertainty) / sat3_verifyCost 256 ∧
     (sat3_median_propagations_n60_a426.value +
        sat3_median_propagations_n60_a426.uncertainty) / sat3_verifyCost 256 < 2) ∧
    100 * (sat3_verifyCost 256 : ℚ) <
      sat3_median_visits_n60_a426.value - sat3_median_visits_n60_a426.uncertainty ∧
    sat3_median_decisions_n60_a30.disjointFrom sat3_median_decisions_n60_a60 ∧
    sat3_median_visits_n60_a30.disjointFrom sat3_median_visits_n60_a60 ∧
    sat3_median_propagations_n60_a426.consistentWith (Set.Icc (774 : ℝ) 1174) ∧
    sat3_alpha_half_n20.consistentWith (Set.Icc (24749 / 5500 : ℝ) (25651 / 5500)) ∧
    sat3_alpha_half_n60.consistentWith (Set.Icc (8399 / 2000 : ℝ) (8551 / 2000)) ∧
    sat3_alpha_half_n100.consistentWith (Set.Icc (8399 / 2000 : ℝ) (8611 / 2000)) :=
  ⟨⟨by norm_num [sat3_median_propagations_n60_a426, sat3_verifyCost],
    by norm_num [sat3_median_propagations_n60_a426, sat3_verifyCost]⟩,
   sat3_search_exceeds_verify_100x,
   sat3_unsat_side_harder,
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [sat3_median_visits_n60_a30, sat3_median_visits_n60_a60]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_propagations_n60_a426])
     (by norm_num [sat3_median_propagations_n60_a426]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_alpha_half_n20]) (by norm_num [sat3_alpha_half_n20]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_alpha_half_n60]) (by norm_num [sat3_alpha_half_n60]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_alpha_half_n100]) (by norm_num [sat3_alpha_half_n100])⟩

theorem sat_hardness_visits_per_decision_and_verify_linearity_matches_derived :
    (∀ m₁ m₂ k : ℕ,
      sat3_verifyCost (m₁ + m₂) = sat3_verifyCost m₁ + sat3_verifyCost m₂ ∧
      sat3_verifyCost (k * m₁) = k * sat3_verifyCost m₁) ∧
    (sat3_verifyCost 256 - sat3_verifyCost 180 = 228 ∧
     sat3_verifyCost 330 - sat3_verifyCost 256 = 222 ∧
     sat3_verifyCost 360 - sat3_verifyCost 330 = 90 ∧
     sat3_verifyCost 420 - sat3_verifyCost 360 = 180) ∧
    sat3_median_visits_n60_a426.value / sat3_median_decisions_n60_a426.value = 206344 / 55 ∧
    (sat3_median_visits_n60_a426.value / sat3_median_decisions_n60_a426.value) ∈
      Set.Icc (3751 : ℚ) 3752 ∧
    sat3_median_propagations_n60_a426.value / sat3_median_decisions_n60_a426.value = 974 / 55 ∧
    (sat3_median_propagations_n60_a426.value / sat3_median_decisions_n60_a426.value) ∈
      Set.Icc (17 : ℚ) 18 ∧
    sat3_median_decisions_n60_a426.consistentWith (Set.Icc (45 : ℝ) 65) ∧
    sat3_median_visits_n60_a426.consistentWith (Set.Icc (165344 : ℝ) 247344) ∧
    sat3_median_propagations_n60_a426.consistentWith (Set.Icc (774 : ℝ) 1174) :=
  ⟨fun m₁ m₂ k => by unfold sat3_verifyCost; constructor <;> ring,
   ⟨rfl, rfl, rfl, rfl⟩,
   by norm_num [sat3_median_visits_n60_a426, sat3_median_decisions_n60_a426],
   by norm_num [Set.mem_Icc, sat3_median_visits_n60_a426, sat3_median_decisions_n60_a426],
   by norm_num [sat3_median_propagations_n60_a426, sat3_median_decisions_n60_a426],
   by norm_num [Set.mem_Icc, sat3_median_propagations_n60_a426, sat3_median_decisions_n60_a426],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a426])
     (by norm_num [sat3_median_decisions_n60_a426]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_visits_n60_a426])
     (by norm_num [sat3_median_visits_n60_a426]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_propagations_n60_a426])
     (by norm_num [sat3_median_propagations_n60_a426])⟩

theorem sat_hardness_markov_scaling_and_unsat_decision_gaps_matches_derived :
    (∀ k : ℕ, 1 ≤ k → sat3_expected_sat_count_n60_a70 / k < 1 / 1000) ∧
    200 * satProb 60 330 < 1681 / 100 ∧
    (85 / 1000 : ℚ) - (sat3_sat_fraction_n60_a55.value + sat3_sat_fraction_n60_a55.uncertainty) =
      7 / 100 ∧
    ((sat3_median_decisions_n60_a426.value - sat3_median_decisions_n60_a426.uncertainty) -
      (sat3_median_decisions_n60_a55.value + sat3_median_decisions_n60_a55.uncertainty) = 2 ∧
     (sat3_median_decisions_n60_a55.value - sat3_median_decisions_n60_a55.uncertainty) -
      (sat3_median_decisions_n60_a60.value + sat3_median_decisions_n60_a60.uncertainty) = 2 ∧
     (sat3_median_decisions_n60_a60.value - sat3_median_decisions_n60_a60.uncertainty) -
      (sat3_median_decisions_n60_a70.value + sat3_median_decisions_n60_a70.uncertainty) = 6) ∧
    sat3_median_decisions_n60_a55.consistentWith (Set.Icc (35 : ℝ) 43) ∧
    sat3_median_decisions_n60_a70.consistentWith (Set.Icc (19 : ℝ) 21) ∧
    sat3_sat_fraction_n60_a55.consistentWith (Set.Icc (0 : ℝ) (15 / 1000)) := by
  have hle330 : satProb 60 330 ≤ (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 330 :=
    satProb_le 60 330 (by norm_num)
  have hlt330 : 200 * satProb 60 330 < 1681 / 100 :=
    lt_of_le_of_lt (by linarith [hle330]) sat3_expected_count_n60_a55_lt
  refine ⟨sat3_markov_falsifier, hlt330,
    by norm_num [sat3_sat_fraction_n60_a55],
    ⟨by norm_num [sat3_median_decisions_n60_a426, sat3_median_decisions_n60_a55],
     by norm_num [sat3_median_decisions_n60_a55, sat3_median_decisions_n60_a60],
     by norm_num [sat3_median_decisions_n60_a60, sat3_median_decisions_n60_a70]⟩,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sat3_median_decisions_n60_a55])
      (by norm_num [sat3_median_decisions_n60_a55]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sat3_median_decisions_n60_a70])
      (by norm_num [sat3_median_decisions_n60_a70]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sat3_sat_fraction_n60_a55])
      (by norm_num [sat3_sat_fraction_n60_a55])⟩

theorem sat_hardness_visits_to_verify_sweep_and_doubling_window_matches_derived :
    ((48 : ℚ) <
      (sat3_median_visits_n60_a30.value - sat3_median_visits_n60_a30.uncertainty) /
        sat3_verifyCost 180 ∧
     (sat3_median_visits_n60_a30.value + sat3_median_visits_n60_a30.uncertainty) /
        sat3_verifyCost 180 < 52) ∧
    ((118 : ℚ) <
      (sat3_median_visits_n60_a60.value - sat3_median_visits_n60_a60.uncertainty) /
        sat3_verifyCost 360 ∧
     (sat3_median_visits_n60_a60.value + sat3_median_visits_n60_a60.uncertainty) /
        sat3_verifyCost 360 < 141) ∧
    1 / sat3_scaling_slope_w.value = 5000 / 389 ∧
    1 / (sat3_scaling_slope_w.value + sat3_scaling_slope_w.uncertainty) = 2500 / 203 ∧
    1 / (sat3_scaling_slope_w.value - sat3_scaling_slope_w.uncertainty) = 1250 / 93 ∧
    (12 : ℚ) ≤ 1 / (sat3_scaling_slope_w.value + sat3_scaling_slope_w.uncertainty) ∧
    1 / (sat3_scaling_slope_w.value - sat3_scaling_slope_w.uncertainty) ≤ 14 ∧
    sat3_median_visits_n60_a30.consistentWith (Set.Icc (51953 / 2 : ℝ) (55393 / 2)) ∧
    sat3_median_visits_n60_a60.consistentWith (Set.Icc (255579 / 2 : ℝ) (303579 / 2)) ∧
    sat3_scaling_slope_w.consistentWith (Set.Icc (372 / 5000 : ℝ) (406 / 5000)) :=
  ⟨⟨by norm_num [sat3_median_visits_n60_a30, sat3_verifyCost],
    by norm_num [sat3_median_visits_n60_a30, sat3_verifyCost]⟩,
   ⟨by norm_num [sat3_median_visits_n60_a60, sat3_verifyCost],
    by norm_num [sat3_median_visits_n60_a60, sat3_verifyCost]⟩,
   by norm_num [sat3_scaling_slope_w],
   by norm_num [sat3_scaling_slope_w],
   by norm_num [sat3_scaling_slope_w],
   by norm_num [sat3_scaling_slope_w],
   by norm_num [sat3_scaling_slope_w],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_visits_n60_a30])
     (by norm_num [sat3_median_visits_n60_a30]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_visits_n60_a60])
     (by norm_num [sat3_median_visits_n60_a60]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_scaling_slope_w])
     (by norm_num [sat3_scaling_slope_w])⟩

theorem sat_hardness_first_moment_decay_hierarchy_and_crossover_shifts_matches_derived :
    (200 * satProb 60 420 < 1 / 1000 ∧
     200 * satProb 60 360 < 2 / 5 ∧
     200 * satProb 60 330 < 1681 / 100) ∧
    (mmz_cavity - kkl_lower = 7467 / 10000 ∧
     dkmp_upper - mmz_cavity = 2231 / 10000 ∧
     first_moment_alpha - dkmp_upper = 7012 / 10000) ∧
    sat3_alpha_half_n20.value - sat3_alpha_half_n60.value = 303 / 880 ∧
    sat3_alpha_half_n100.value - sat3_alpha_half_n60.value = 3 / 200 ∧
    (sat3_alpha_half_n60.value : ℝ) ∈ sat3_alpha_half_n100.interval ∧
    (sat3_alpha_half_n100.value : ℝ) ∈ sat3_alpha_half_n60.interval ∧
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) :=
  ⟨⟨sat_hardness_popper_cell_markov_matches_derived.2.1,
    sat_hardness_alpha60_first_moment_and_counts_matches_derived.2.2.1,
    sat_hardness_markov_scaling_and_unsat_decision_gaps_matches_derived.2.1⟩,
   ⟨by norm_num [mmz_cavity, kkl_lower],
    by norm_num [dkmp_upper, mmz_cavity],
    by norm_num [first_moment_alpha, dkmp_upper]⟩,
   by norm_num [sat3_alpha_half_n20, sat3_alpha_half_n60],
   by norm_num [sat3_alpha_half_n100, sat3_alpha_half_n60],
   sat3_crossover_flattens,
   by simp only [Measurement.interval, Set.mem_Icc, sat3_alpha_half_n60, sat3_alpha_half_n100]; norm_num,
   sat3FirstMomentN60Test_consistent⟩

theorem sat_hardness_easy_hard_easy_decision_visit_gaps_and_ratios_matches_derived :
    (sat3_median_decisions_n60_a426.value - sat3_median_decisions_n60_a426.uncertainty) -
      (sat3_median_decisions_n60_a30.value + sat3_median_decisions_n60_a30.uncertainty) = 33 ∧
    (sat3_median_decisions_n60_a426.value - sat3_median_decisions_n60_a426.uncertainty) -
      (sat3_median_decisions_n60_a60.value + sat3_median_decisions_n60_a60.uncertainty) = 12 ∧
    sat3_median_decisions_n60_a426.value / sat3_median_decisions_n60_a30.value = 5 ∧
    sat3_median_decisions_n60_a426.value / sat3_median_decisions_n60_a60.value = 11 / 6 ∧
    (sat3_median_visits_n60_a426.value - sat3_median_visits_n60_a426.uncertainty) -
      (sat3_median_visits_n60_a30.value + sat3_median_visits_n60_a30.uncertainty) = 275295 / 2 ∧
    (sat3_median_visits_n60_a426.value - sat3_median_visits_n60_a426.uncertainty) -
      (sat3_median_visits_n60_a60.value + sat3_median_visits_n60_a60.uncertainty) = 27109 / 2 ∧
    sat3_median_decisions_n60_a30.consistentWith (Set.Icc (10 : ℝ) 12) ∧
    sat3_median_decisions_n60_a426.consistentWith (Set.Icc (45 : ℝ) 65) ∧
    sat3_median_decisions_n60_a60.consistentWith (Set.Icc (27 : ℝ) 33) :=
  ⟨by norm_num [sat3_median_decisions_n60_a426, sat3_median_decisions_n60_a30],
   by norm_num [sat3_median_decisions_n60_a426, sat3_median_decisions_n60_a60],
   by norm_num [sat3_median_decisions_n60_a426, sat3_median_decisions_n60_a30],
   by norm_num [sat3_median_decisions_n60_a426, sat3_median_decisions_n60_a60],
   by norm_num [sat3_median_visits_n60_a426, sat3_median_visits_n60_a30],
   by norm_num [sat3_median_visits_n60_a426, sat3_median_visits_n60_a60],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a30]) (by norm_num [sat3_median_decisions_n60_a30]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a426]) (by norm_num [sat3_median_decisions_n60_a426]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a60]) (by norm_num [sat3_median_decisions_n60_a60])⟩

theorem sat_hardness_unsat_verify_excess_and_crossover_span_matches_derived :
    (sat3_verifyCost 180 : ℚ) -
      (sat3_median_decisions_n60_a30.value + sat3_median_decisions_n60_a30.uncertainty) = 528 ∧
    (sat3_verifyCost 256 : ℚ) -
      (sat3_median_decisions_n60_a426.value + sat3_median_decisions_n60_a426.uncertainty) = 703 ∧
    (sat3_verifyCost 330 : ℚ) -
      (sat3_median_decisions_n60_a55.value + sat3_median_decisions_n60_a55.uncertainty) = 947 ∧
    (sat3_verifyCost 360 : ℚ) -
      (sat3_median_decisions_n60_a60.value + sat3_median_decisions_n60_a60.uncertainty) = 1047 ∧
    (sat3_verifyCost 420 : ℚ) -
      (sat3_median_decisions_n60_a70.value + sat3_median_decisions_n60_a70.uncertainty) = 1239 ∧
    (sat3_alpha_half_n20.value - sat3_alpha_half_n20.uncertainty) -
      (sat3_alpha_half_n60.value + sat3_alpha_half_n60.uncertainty) = 987 / 4400 ∧
    sat3_median_decisions_n60_a55.consistentWith (Set.Icc (35 : ℝ) 43) ∧
    sat3_median_decisions_n60_a70.consistentWith (Set.Icc (19 : ℝ) 21) ∧
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) :=
  ⟨by norm_num [sat3_verifyCost, sat3_median_decisions_n60_a30],
   by norm_num [sat3_verifyCost, sat3_median_decisions_n60_a426],
   by norm_num [sat3_verifyCost, sat3_median_decisions_n60_a55],
   by norm_num [sat3_verifyCost, sat3_median_decisions_n60_a60],
   by norm_num [sat3_verifyCost, sat3_median_decisions_n60_a70],
   by norm_num [sat3_alpha_half_n20, sat3_alpha_half_n60],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a55]) (by norm_num [sat3_median_decisions_n60_a55]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a70]) (by norm_num [sat3_median_decisions_n60_a70]),
   sat3FirstMomentN60Test_consistent⟩

theorem sat_hardness_sq_decision_matches_derived :
    (∀ m : ℕ,
      sat3_verifyCost (2 * m) = 2 * sat3_verifyCost m ∧
      sat3_verifyCost (m + 1) - sat3_verifyCost m = 3) ∧
    sat3_verifyCost 360 = 2 * sat3_verifyCost 180 ∧
    (sat3_median_decisions_n60_a426.value + sat3_median_decisions_n60_a426.uncertainty) ^ 2 -
      (sat3_median_decisions_n60_a426.value - sat3_median_decisions_n60_a426.uncertainty) ^ 2 = 2200 ∧
    (sat3_median_decisions_n60_a55.value + sat3_median_decisions_n60_a55.uncertainty) ^ 2 -
      (sat3_median_decisions_n60_a55.value - sat3_median_decisions_n60_a55.uncertainty) ^ 2 = 624 ∧
    (sat3_median_decisions_n60_a60.value + sat3_median_decisions_n60_a60.uncertainty) ^ 2 -
      (sat3_median_decisions_n60_a60.value - sat3_median_decisions_n60_a60.uncertainty) ^ 2 = 360 ∧
    (sat3_median_decisions_n60_a70.value + sat3_median_decisions_n60_a70.uncertainty) ^ 2 -
      (sat3_median_decisions_n60_a70.value - sat3_median_decisions_n60_a70.uncertainty) ^ 2 = 80 ∧
    sat3_median_decisions_n60_a426.consistentWith (Set.Icc (45 : ℝ) 65) ∧
    sat3_median_decisions_n60_a60.consistentWith (Set.Icc (27 : ℝ) 33) :=
  ⟨fun m => by unfold sat3_verifyCost; omega,
   rfl,
   by norm_num [sat3_median_decisions_n60_a426],
   by norm_num [sat3_median_decisions_n60_a55],
   by norm_num [sat3_median_decisions_n60_a60],
   by norm_num [sat3_median_decisions_n60_a70],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a426]) (by norm_num [sat3_median_decisions_n60_a426]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_decisions_n60_a60]) (by norm_num [sat3_median_decisions_n60_a60])⟩

theorem sat_hardness_clause_ratio_matches_derived :
    (∀ (n : ℕ) (σ : Fin n → Bool),
      (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = true)).card +
        (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = false)).card =
        Fintype.card (Clause3 n) ∧
      (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = true)).card =
        7 * (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = false)).card) ∧
    (sat3_median_propagations_n60_a426.value - sat3_median_propagations_n60_a426.uncertainty) -
      (sat3_verifyCost 256 : ℚ) = 6 ∧
    (sat3_median_propagations_n60_a426.value + sat3_median_propagations_n60_a426.uncertainty) -
      (sat3_verifyCost 256 : ℚ) = 406 ∧
    first_moment_alpha - kkl_lower = 1671 / 1000 ∧
    sat3_median_propagations_n60_a426.consistentWith (Set.Icc (774 : ℝ) 1174) ∧
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) :=
  ⟨fun n σ => by
      rw [satisfied_card σ, falsified_card σ, card_Clause3 n]
      exact ⟨by ring, rfl⟩,
   by norm_num [sat3_median_propagations_n60_a426, sat3_verifyCost],
   by norm_num [sat3_median_propagations_n60_a426, sat3_verifyCost],
   by norm_num [first_moment_alpha, kkl_lower],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sat3_median_propagations_n60_a426])
     (by norm_num [sat3_median_propagations_n60_a426]),
   sat3FirstMomentN60Test_consistent⟩

theorem sat3_first_moment_limitingCenter_le :
    OAI.FixedClauseThreshold.limitingCenter 3 ≤ 26 / 5 := by
  let ρ : ℝ := 32 * (7 / 8 : ℝ) ^ 26
  have hρ0 : 0 ≤ ρ := by unfold ρ; positivity
  have hρ1 : ρ < 1 := by unfold ρ; norm_num
  have hdiv : Filter.Tendsto (fun n : ℕ => n / 5) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨5 * b, fun n hn => ?_⟩
    omega
  have hpow : Filter.Tendsto (fun n : ℕ => ρ ^ (n / 5)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hdiv
  have hrhs : Filter.Tendsto
      (fun n : ℕ => (26 / 5 : ℝ) + (OAI.FixedClauseThreshold.capMultiplier 3 : ℝ) * (16 * ρ ^ (n / 5)))
      Filter.atTop (nhds (26 / 5)) := by
    simpa using tendsto_const_nhds.add
      ((hpow.const_mul 16).const_mul (OAI.FixedClauseThreshold.capMultiplier 3 : ℝ))
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      OAI.FixedClauseThreshold.center n 3 ≤
        (26 / 5 : ℝ) + (OAI.FixedClauseThreshold.capMultiplier 3 : ℝ) * (16 * ρ ^ (n / 5)) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    let m : ℕ := ⌊(26 / 5 : ℝ) * (n : ℝ)⌋₊
    have hmn_real : (m : ℝ) ≤ (26 / 5 : ℝ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hcap : m ≤ OAI.FixedClauseThreshold.mainCap n 3 := by
      have hm_lt : (m : ℝ) ≤ 16 * (n : ℝ) := by linarith
      have hm_nat : m ≤ 16 * n := by exact_mod_cast hm_lt
      simpa [OAI.FixedClauseThreshold.mainCap, OAI.FixedClauseThreshold.capMultiplier] using hm_nat
    have hup := OAI.FixedClauseThreshold.center_upper_by_probability (n := n) (k := 3) (m := m)
      hn (by omega) hcap
    have hm_div : (m : ℝ) / (n : ℝ) ≤ 26 / 5 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact (div_le_iff₀ hn_pos).mpr hmn_real
    have hq_le : 26 * (n / 5) ≤ m := by
      apply Nat.le_floor
      have h5 : (5 * (n / 5) : ℕ) ≤ n := Nat.mul_div_le n 5
      have h5r : (5 : ℝ) * ((n / 5 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
      push_cast
      linarith
    have hn_le : n ≤ 5 * (n / 5) + 4 := by omega
    have hfm : OAI.FixedClauseThreshold.properSATProbability n 3 m ≤ 16 * ρ ^ (n / 5) := by
      have h1 := OAI.FixedClauseThreshold.first_moment_bound (n := n) (k := 3) (m := m) hn
      have h78 : (1 : ℝ) - (2 : ℝ)⁻¹ ^ (3 : ℕ) = 7 / 8 := by norm_num
      rw [h78] at h1
      have h2pow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (5 * (n / 5) + 4) :=
        pow_le_pow_right₀ (by norm_num) hn_le
      have h78pow : (7 / 8 : ℝ) ^ m ≤ (7 / 8 : ℝ) ^ (26 * (n / 5)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_le
      have hmul := mul_le_mul h2pow h78pow (by positivity) (by positivity)
      have heq : (2 : ℝ) ^ (5 * (n / 5) + 4) * (7 / 8 : ℝ) ^ (26 * (n / 5)) = 16 * ρ ^ (n / 5) := by
        unfold ρ
        rw [pow_add, pow_mul, pow_mul, mul_pow]
        norm_num
        ring
      linarith
    have hmul_cap := mul_le_mul_of_nonneg_left hfm
      (Nat.cast_nonneg (OAI.FixedClauseThreshold.capMultiplier 3) : (0 : ℝ) ≤ _)
    linarith
  exact le_of_tendsto_of_tendsto (OAI.FixedClauseThreshold.center_tendsto 3 (by norm_num)) hrhs hle

theorem sat3_properSATProbability_n60_a55_in_bound :
    OAI.FixedClauseThreshold.properSATProbability 60 3 330 ∈
      TestablePrediction.theoreticalBound (alpha := Sat3FirstMomentN60Test) := by
  change OAI.FixedClauseThreshold.properSATProbability 60 3 330 ∈ Set.Icc (0 : ℝ) (85 / 1000)
  refine ⟨OAI.FixedClauseThreshold.properSATProbability_nonneg 60 3 330, ?_⟩
  have hfm := OAI.FixedClauseThreshold.first_moment_bound (n := 60) (k := 3) (m := 330) (by norm_num)
  have h78 : (1 : ℝ) - (2 : ℝ)⁻¹ ^ (3 : ℕ) = 7 / 8 := by norm_num
  rw [h78] at hfm
  have hq : (((2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 330 : ℚ) : ℝ) < ((85 / 1000 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr first_moment_n60_alpha55
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_div, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat] at hq
  exact hfm.trans hq.le

theorem sat3_properSATProbability_n60_a70_le_expected :
    200 * OAI.FixedClauseThreshold.properSATProbability 60 3 420 ≤
      (sat3_expected_sat_count_n60_a70 : ℝ) := by
  have hfm := OAI.FixedClauseThreshold.first_moment_bound (n := 60) (k := 3) (m := 420) (by norm_num)
  have h78 : (1 : ℝ) - (2 : ℝ)⁻¹ ^ (3 : ℕ) = 7 / 8 := by norm_num
  rw [h78] at hfm
  have hcast : (sat3_expected_sat_count_n60_a70 : ℝ) =
      200 * ((2 : ℝ) ^ (60 : ℕ) * (7 / 8 : ℝ) ^ (420 : ℕ)) := by
    unfold sat3_expected_sat_count_n60_a70
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
  rw [hcast]
  exact mul_le_mul_of_nonneg_left hfm (by norm_num)

theorem sat3_empirical_asymptotic_threshold_bridge :
    OAI.FixedClauseThreshold.HasLimitingThreshold 3 ∧
    (0 < OAI.FixedClauseThreshold.limitingCenter 3 ∧
      OAI.FixedClauseThreshold.limitingCenter 3 ≤ 26 / 5) ∧
    OAI.FixedClauseThreshold.properSATProbability 60 3 330 ∈
      TestablePrediction.theoreticalBound (alpha := Sat3FirstMomentN60Test) ∧
    (200 * OAI.FixedClauseThreshold.properSATProbability 60 3 420 ≤
      (sat3_expected_sat_count_n60_a70 : ℝ) ∧
      (sat3_expected_sat_count_n60_a70 : ℝ) < 1 / 1000) ∧
    Filter.Tendsto
      (fun n : ℕ => OAI.FixedClauseThreshold.properSATProbability n 3 ⌊(55 / 10 : ℝ) * (n : ℝ)⌋₊)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun n : ℕ => OAI.FixedClauseThreshold.properSATProbability n 3 ⌊(7 : ℝ) * (n : ℝ)⌋₊)
      Filter.atTop (nhds 0) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n →
        ProbabilityTheory.variance
          (OAI.RandomKSAT.H : OAI.RandomKSAT.Stream n 3 → ℝ)
          (OAI.RandomKSAT.streamLaw n 3) ≤ C * n * OAI.RandomKSAT.ell 3 n) ∧
      (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n →
        ProbabilityTheory.variance
          (OAI.RandomKSAT.T B : OAI.RandomKSAT.Stream n 3 → ℝ)
          (OAI.RandomKSAT.streamLaw n 3) ≤ C * n * OAI.RandomKSAT.ell 3 n) ∧
      (∃ c : ℝ, 0 < c ∧
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n →
          c * n ≤ ProbabilityTheory.variance
            (OAI.RandomKSAT.H : OAI.RandomKSAT.Stream n 3 → ℝ)
            (OAI.RandomKSAT.streamLaw n 3)) ∧
        (∀ B : ℝ, OAI.RandomKSAT.U 3 < B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n →
          c * n ≤ ProbabilityTheory.variance
            (OAI.RandomKSAT.T B : OAI.RandomKSAT.Stream n 3 → ℝ)
            (OAI.RandomKSAT.streamLaw n 3)))) ∧
    sat3_sat_count_n60_a30.value = 200 ∧
    (1 / 2 : ℝ) ∈ sat3_sat_fraction_n60_a426.interval ∧
    sat3_sat_count_n60_a55.value = 0 ∧
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) ∧
    sat3_sat_count_n60_a70.value = 0 ∧
    (sat3_median_decisions_n60_a30.disjointFrom sat3_median_decisions_n60_a426 ∧
      sat3_median_decisions_n60_a60.disjointFrom sat3_median_decisions_n60_a426) :=
  ⟨PhysProof.RandomSAT.fixed_clause_limiting_threshold 3 (by norm_num),
   ⟨OAI.FixedClauseThreshold.limitingCenter_pos 3 (by norm_num),
    sat3_first_moment_limitingCenter_le⟩,
   sat3_properSATProbability_n60_a55_in_bound,
   ⟨sat3_properSATProbability_n60_a70_le_expected, by
     have hq : (sat3_expected_sat_count_n60_a70 : ℝ) < ((1 / 1000 : ℚ) : ℝ) :=
       Rat.cast_lt.mpr sat3_expected_count_tiny
     simpa using hq⟩,
   PhysProof.RandomSAT.fixed_clause_supercritical_limit 3 (by norm_num) (55 / 10)
     (lt_of_le_of_lt sat3_first_moment_limitingCenter_le (by norm_num)),
   PhysProof.RandomSAT.fixed_clause_supercritical_limit 3 (by norm_num) 7
     (lt_of_le_of_lt sat3_first_moment_limitingCenter_le (by norm_num)),
   PhysProof.RandomSAT.sat_threshold_variance_scaling 3 (by norm_num),
   rfl,
   sat3_a426_straddles_half,
   rfl,
   sat3FirstMomentN60Test_consistent,
   sat3_popper_cell_observed_zero,
   sat3_easy_hard_easy_n60⟩

end PhysProof

namespace PhysProof
assert_no_sorry sat3FirstMomentN60Test_consistent
assert_no_sorry sat3_bound_edge_is_theorem_backed
assert_no_sorry sat3_expected_count_n60_a55_lt
assert_no_sorry sat3_expected_count_tiny
assert_no_sorry sat3_markov_falsifier
assert_no_sorry sat3_popper_cell_observed_zero
assert_no_sorry sat3_easy_hard_easy_n60
assert_no_sorry sat3_unsat_side_harder
assert_no_sorry sat3_unsat_side_decreases
assert_no_sorry sat3_easy_hard_easy_visits_n60
assert_no_sorry sat3_falsifies_no_peak
assert_no_sorry sat3_a426_straddles_half
assert_no_sorry sat3_verify_n60_a426
assert_no_sorry sat3_p4_refuted_on_decisions
assert_no_sorry sat3_p4_refuted_on_propagations
assert_no_sorry sat3_search_exceeds_verify_100x
assert_no_sorry sat3_visits_ratio_bracket
assert_no_sorry sat3_crossover_drifts_down
assert_no_sorry sat3_crossover_flattens
assert_no_sorry sat3_slope_positive
assert_no_sorry sat3_doubling_between_12_and_14
assert_no_sorry sat_hardness_first_moment_bound_matches_derived
assert_no_sorry sat_hardness_verify_cost_asymmetry_matches_derived
assert_no_sorry sat_hardness_phase_transition_profile_matches_derived
assert_no_sorry sat_hardness_popper_cell_markov_matches_derived
assert_no_sorry sat_hardness_unsat_descent_and_crossover_matches_derived
assert_no_sorry sat_hardness_alpha60_first_moment_and_counts_matches_derived
assert_no_sorry sat_hardness_threshold_bracket_and_propagations_matches_derived
assert_no_sorry sat_hardness_clause_and_formula_combinatorics_matches_derived
assert_no_sorry sat_hardness_propagation_to_verify_and_crossover_brackets_matches_derived
assert_no_sorry sat_hardness_visits_per_decision_and_verify_linearity_matches_derived
assert_no_sorry sat_hardness_markov_scaling_and_unsat_decision_gaps_matches_derived
assert_no_sorry sat_hardness_visits_to_verify_sweep_and_doubling_window_matches_derived
assert_no_sorry sat_hardness_first_moment_decay_hierarchy_and_crossover_shifts_matches_derived
assert_no_sorry sat_hardness_easy_hard_easy_decision_visit_gaps_and_ratios_matches_derived
assert_no_sorry sat_hardness_unsat_verify_excess_and_crossover_span_matches_derived
assert_no_sorry sat_hardness_sq_decision_matches_derived
assert_no_sorry sat_hardness_clause_ratio_matches_derived
assert_no_sorry sat3_first_moment_limitingCenter_le
assert_no_sorry sat3_properSATProbability_n60_a55_in_bound
assert_no_sorry sat3_properSATProbability_n60_a70_le_expected
assert_no_sorry sat3_empirical_asymptotic_threshold_bridge
assert_pure_kernel sat3FirstMomentN60Test_consistent
assert_pure_kernel sat3_bound_edge_is_theorem_backed
assert_pure_kernel sat3_expected_count_n60_a55_lt
assert_pure_kernel sat3_expected_count_tiny
assert_pure_kernel sat3_markov_falsifier
assert_pure_kernel sat3_popper_cell_observed_zero
assert_pure_kernel sat3_easy_hard_easy_n60
assert_pure_kernel sat3_unsat_side_harder
assert_pure_kernel sat3_unsat_side_decreases
assert_pure_kernel sat3_easy_hard_easy_visits_n60
assert_pure_kernel sat3_falsifies_no_peak
assert_pure_kernel sat3_a426_straddles_half
assert_pure_kernel sat3_verify_n60_a426
assert_pure_kernel sat3_p4_refuted_on_decisions
assert_pure_kernel sat3_p4_refuted_on_propagations
assert_pure_kernel sat3_search_exceeds_verify_100x
assert_pure_kernel sat3_visits_ratio_bracket
assert_pure_kernel sat3_crossover_drifts_down
assert_pure_kernel sat3_crossover_flattens
assert_pure_kernel sat3_slope_positive
assert_pure_kernel sat3_doubling_between_12_and_14
assert_pure_kernel sat_hardness_first_moment_bound_matches_derived
assert_pure_kernel sat_hardness_verify_cost_asymmetry_matches_derived
assert_pure_kernel sat_hardness_phase_transition_profile_matches_derived
assert_pure_kernel sat_hardness_popper_cell_markov_matches_derived
assert_pure_kernel sat_hardness_unsat_descent_and_crossover_matches_derived
assert_pure_kernel sat_hardness_alpha60_first_moment_and_counts_matches_derived
assert_pure_kernel sat_hardness_threshold_bracket_and_propagations_matches_derived
assert_pure_kernel sat_hardness_clause_and_formula_combinatorics_matches_derived
assert_pure_kernel sat_hardness_propagation_to_verify_and_crossover_brackets_matches_derived
assert_pure_kernel sat_hardness_visits_per_decision_and_verify_linearity_matches_derived
assert_pure_kernel sat_hardness_markov_scaling_and_unsat_decision_gaps_matches_derived
assert_pure_kernel sat_hardness_visits_to_verify_sweep_and_doubling_window_matches_derived
assert_pure_kernel sat_hardness_first_moment_decay_hierarchy_and_crossover_shifts_matches_derived
assert_pure_kernel sat_hardness_easy_hard_easy_decision_visit_gaps_and_ratios_matches_derived
assert_pure_kernel sat_hardness_unsat_verify_excess_and_crossover_span_matches_derived
assert_pure_kernel sat_hardness_sq_decision_matches_derived
assert_pure_kernel sat_hardness_clause_ratio_matches_derived
assert_pure_kernel sat3_first_moment_limitingCenter_le
assert_pure_kernel sat3_properSATProbability_n60_a55_in_bound
assert_pure_kernel sat3_properSATProbability_n60_a70_le_expected
assert_pure_kernel sat3_empirical_asymptotic_threshold_bridge
end PhysProof
