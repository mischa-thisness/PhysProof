import PhysProof.Foundations.Complexity.RandomSAT
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Random 3-SAT First-Moment Upper Bound — Above log 2 / log (8/7) ≈ 5.19 clauses per variable, uniform 3-SAT with repeated variables allowed is unsatisfiable w.h.p. Not sharp; a threshold for this model is not proved here. -/

set_option linter.style.longLine false

namespace PhysProof.RandomSAT

open Filter Topology

theorem fm_satProb_nonneg (n m : ℕ) : 0 ≤ satProb n m := by
  unfold satProb
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fm_satProb_real_le (n m : ℕ) (hn : 0 < n) :
    (satProb n m : ℝ) ≤ (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m := by
  have h := satProb_le n m hn
  first
  | exact_mod_cast h
  | (have h' : ((satProb n m : ℚ) : ℝ) ≤ (((2 : ℚ) ^ n * (7 / 8 : ℚ) ^ m : ℚ) : ℝ) :=
        Rat.cast_le.mpr h
     push_cast at h'
     exact h')

theorem fm_pow_floor_le (α : ℝ) (n : ℕ) :
    (7 / 8 : ℝ) ^ ⌊α * n⌋₊ ≤ (7 / 8 : ℝ) ^ (α * n) / (7 / 8) := by
  have hb0 : (0 : ℝ) < 7 / 8 := by norm_num
  have hb1 : (7 / 8 : ℝ) ≤ 1 := by norm_num
  have hfl : α * n - 1 ≤ ((⌊α * n⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (α * n)
    linarith
  calc (7 / 8 : ℝ) ^ ⌊α * n⌋₊ = (7 / 8 : ℝ) ^ ((⌊α * n⌋₊ : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ (7 / 8 : ℝ) ^ (α * n - 1) := by
        first
        | exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hfl
        | exact Real.antitone_rpow_of_base_le_one hb0 hb1 hfl
    _ = (7 / 8 : ℝ) ^ (α * n) / (7 / 8 : ℝ) ^ (1 : ℝ) := Real.rpow_sub hb0 _ _
    _ = (7 / 8 : ℝ) ^ (α * n) / (7 / 8) := by rw [Real.rpow_one]

theorem three_sat_unsat_above_first_moment_partial (α : ℝ)
    (hα : Real.log 2 / Real.log (8 / 7) < α) :
    Filter.Tendsto (fun n : ℕ => (satProb n ⌊α * n⌋₊ : ℝ)) Filter.atTop (nhds 0) := by
  have hg : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (α * n) / (7 / 8))
      atTop (𝓝 0) := by
    have h := (first_moment_tendsto_zero α hα).div_const (7 / 8 : ℝ)
    rw [zero_div] at h
    exact h
  refine squeeze_zero' ?_ ?_ hg
  · exact Filter.eventually_atTop.2 ⟨0, fun n _ => Rat.cast_nonneg.mpr (fm_satProb_nonneg n _)⟩
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hn' : 0 < n := by omega
    show (satProb n ⌊α * n⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (α * n) / (7 / 8)
    calc (satProb n ⌊α * n⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ ⌊α * n⌋₊ :=
          fm_satProb_real_le n _ hn'
      _ ≤ (2 : ℝ) ^ n * ((7 / 8 : ℝ) ^ (α * n) / (7 / 8)) :=
          mul_le_mul_of_nonneg_left (fm_pow_floor_le α n) (by positivity)
      _ = (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (α * n) / (7 / 8) := (mul_div_assoc _ _ _).symm

theorem three_sat_unsat_above_5_2_partial :
    Filter.Tendsto (fun n : ℕ => (satProb n ⌊(52 / 10 : ℝ) * n⌋₊ : ℝ)) Filter.atTop (nhds 0) :=
  three_sat_unsat_above_first_moment_partial _ first_moment_constant_bracket.2

end PhysProof.RandomSAT

namespace PhysProof.RandomSAT
assert_no_sorry fm_satProb_nonneg
assert_no_sorry fm_satProb_real_le
assert_no_sorry fm_pow_floor_le
assert_no_sorry three_sat_unsat_above_first_moment_partial
assert_no_sorry three_sat_unsat_above_5_2_partial
assert_pure_kernel fm_satProb_nonneg
assert_pure_kernel fm_satProb_real_le
assert_pure_kernel fm_pow_floor_le
assert_pure_kernel three_sat_unsat_above_first_moment_partial
assert_pure_kernel three_sat_unsat_above_5_2_partial
end PhysProof.RandomSAT
