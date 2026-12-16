import PhysProof.Validation.SATHardnessTest
import PhysProof.Foundations.Complexity.SATComputabilityBridge
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! 3-SAT Computability Empirical Bridge — Computable threshold coupled with n=60 benchmarks. -/

namespace PhysProof

theorem sat3_computable_threshold_empirical_bridge :
    OAI.FixedClauseThreshold.Computability.MainStatement ∧
    (∃ (q : ℕ → ℚ) (c : Nat.Partrec.Code),
      Computable q ∧
      (∀ r : ℕ, c.eval r = Part.some (Encodable.encode (q r))) ∧
      (∀ r : ℕ,
        |(q r : ℝ) - OAI.FixedClauseThreshold.limitingCenter 3| ≤ (2 ^ r : ℝ)⁻¹) ∧
      (∀ r : ℕ, 2 ≤ r → (q r : ℝ) < 55 / 10 ∧ (q r : ℝ) < 7)) ∧
    OAI.FixedClauseThreshold.properSATProbability 60 3 330 ∈
      TestablePrediction.theoreticalBound (alpha := Sat3FirstMomentN60Test) ∧
    Filter.Tendsto
      (fun n : ℕ => OAI.FixedClauseThreshold.properSATProbability n 3 ⌊(55 / 10 : ℝ) * (n : ℝ)⌋₊)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun n : ℕ => OAI.FixedClauseThreshold.properSATProbability n 3 ⌊(7 : ℝ) * (n : ℝ)⌋₊)
      Filter.atTop (nhds 0) ∧
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) := by
  obtain ⟨q, c, hq, heval, herr⟩ := OAI.FixedClauseThreshold.Computability.threshold_program
  refine ⟨PhysProof.RandomSAT.three_sat_threshold_computable,
    ⟨q, c, hq, heval, herr, fun r hr => ?_⟩,
    sat3_properSATProbability_n60_a55_in_bound,
    sat3_empirical_asymptotic_threshold_bridge.2.2.2.2.1,
    sat3_empirical_asymptotic_threshold_bridge.2.2.2.2.2.1,
    sat3FirstMomentN60Test_consistent⟩
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hinv : ((2 : ℝ) ^ r)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hpow
    simpa using h1
  have habs := (abs_le.mp (herr r)).2
  have hcenter := sat3_first_moment_limitingCenter_le
  exact ⟨by linarith, by linarith⟩

assert_no_sorry sat3_computable_threshold_empirical_bridge
assert_pure_kernel sat3_computable_threshold_empirical_bridge

end PhysProof
