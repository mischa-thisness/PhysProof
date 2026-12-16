import Mathlib.Util.AssertNoSorry
import OAI.Probability.RandomSAT.Main
import OAI.Probability.SATVariance.Main
import PhysProof.Util.AssertPureKernel

/-! Random k-SAT Sharp Threshold and Variance Bridge — Limiting satisfiability threshold and two-sided threshold variance scaling for all `k ≥ 3`. -/

namespace PhysProof.RandomSAT

noncomputable section

open MeasureTheory ProbabilityTheory

theorem fixed_clause_limiting_threshold (k : ℕ) (hk : 3 ≤ k) :
    OAI.FixedClauseThreshold.HasLimitingThreshold k :=
  OAI.FixedClauseThreshold.main k hk

theorem fixed_clause_supercritical_limit (k : ℕ) (hk : 3 ≤ k) (c : ℝ)
    (hc : OAI.FixedClauseThreshold.limitingCenter k < c) :
    Filter.Tendsto
      (fun n : ℕ => OAI.FixedClauseThreshold.properSATProbability n k ⌊c * (n : ℝ)⌋₊)
      Filter.atTop (nhds 0) :=
  OAI.FixedClauseThreshold.supercritical_limit k hk c hc

theorem sat_threshold_variance_scaling (k : ℕ) (hk : 3 ≤ k) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, k ≤ n →
      variance (OAI.RandomKSAT.H : OAI.RandomKSAT.Stream n k → ℝ)
        (OAI.RandomKSAT.streamLaw n k) ≤ C * n * OAI.RandomKSAT.ell k n) ∧
    (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, k ≤ n →
      variance (OAI.RandomKSAT.T B : OAI.RandomKSAT.Stream n k → ℝ)
        (OAI.RandomKSAT.streamLaw n k) ≤ C * n * OAI.RandomKSAT.ell k n) ∧
    (∃ c : ℝ, 0 < c ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → k ≤ n →
        c * n ≤ variance (OAI.RandomKSAT.H : OAI.RandomKSAT.Stream n k → ℝ)
          (OAI.RandomKSAT.streamLaw n k)) ∧
      (∀ B : ℝ, OAI.RandomKSAT.U k < B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → k ≤ n →
        c * n ≤ variance (OAI.RandomKSAT.T B : OAI.RandomKSAT.Stream n k → ℝ)
          (OAI.RandomKSAT.streamLaw n k))) :=
  OAI.RandomKSAT.variance_main k hk

assert_no_sorry fixed_clause_limiting_threshold
assert_pure_kernel fixed_clause_limiting_threshold
assert_no_sorry fixed_clause_supercritical_limit
assert_pure_kernel fixed_clause_supercritical_limit
assert_no_sorry sat_threshold_variance_scaling
assert_pure_kernel sat_threshold_variance_scaling

end

end PhysProof.RandomSAT
