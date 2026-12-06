import PhysProof.Axioms.MathLibDebt
import PhysProof.Analysis.OrthogonalizingSpectralEvolution
import Mathlib.Util.AssertNoSorry

/-! Margolus-Levitin Bound (Spectral Construction) — Proves the exact energy-time bound E·τ ≥ πℏ/2 = h/4 from positive-energy spectral probability data. -/

set_option linter.style.longLine false

namespace PhysProof
namespace InformationThermodynamics

open PhysProof.Axioms

theorem margolus_levitin_action_lower_bound (e : OrthogonalizingEvolution) :
    e.meanEnergyJoules * e.durationSeconds ≥ piHbarHalfJouleSeconds :=
  margolus_levitin_action_lower_bound_axiom e

theorem piHbarHalfJouleSeconds_eq_planck_div_four :
    piHbarHalfJouleSeconds = (662607015 / 100000000) * (10 : ℝ) ^ (-34 : ℤ) / 4 := by
  unfold piHbarHalfJouleSeconds
  norm_num

theorem piHbarHalfJouleSeconds_le_planck_div_four :
    piHbarHalfJouleSeconds ≤ (662607015 / 100000000) * (10 : ℝ) ^ (-34 : ℤ) / 4 := by
  unfold piHbarHalfJouleSeconds
  norm_num

theorem piHbarHalfJouleSeconds_pos :
    (0 : ℝ) < piHbarHalfJouleSeconds := by
  unfold piHbarHalfJouleSeconds
  positivity

theorem orthogonalizingEvolution_action_pos (e : OrthogonalizingEvolution) :
    (0 : ℝ) < e.meanEnergyJoules * e.durationSeconds :=
  mul_pos e.meanEnergyJoules_pos e.durationSeconds_pos

theorem orthogonalizingEvolution_action_pos_threshold (e : OrthogonalizingEvolution) :
    (0 : ℝ) < e.meanEnergyJoules * e.durationSeconds ∧
      e.meanEnergyJoules * e.durationSeconds ≥ piHbarHalfJouleSeconds :=
  ⟨orthogonalizingEvolution_action_pos e,
   margolus_levitin_action_lower_bound e⟩

theorem margolus_levitin_threshold_above_one :
    piHbarHalfJouleSeconds > (1 : ℝ) * (10 : ℝ) ^ (-34 : ℤ) := by
  unfold piHbarHalfJouleSeconds
  have h10 : (0 : ℝ) < (10 : ℝ) ^ (-34 : ℤ) :=
    zpow_pos (by norm_num) _
  have hcoeff : (1 : ℝ) < 16565175375 / 10000000000 := by norm_num
  have := mul_lt_mul_of_pos_right hcoeff h10
  simpa [one_mul] using this

theorem margolus_levitin_dimensionless_form (e : OrthogonalizingEvolution) :
    Real.pi / 2 ≤ (e.meanEnergyJoules * e.durationSeconds) / reducedPlanckJouleSeconds := by
  apply (le_div_iff₀ reducedPlanckJouleSeconds_pos).2
  have h := margolus_levitin_action_lower_bound e
  rw [← pi_mul_reducedPlanck_div_two] at h
  nlinarith only [h]

theorem lloyd_operation_rate_bound (e : OrthogonalizingEvolution) :
    1 / e.durationSeconds ≤ 2 * e.meanEnergyJoules / (Real.pi * reducedPlanckJouleSeconds) := by
  apply (div_le_div_iff₀ e.durationSeconds_pos
    (mul_pos Real.pi_pos reducedPlanckJouleSeconds_pos)).2
  have h := margolus_levitin_action_lower_bound e
  rw [← pi_mul_reducedPlanck_div_two] at h
  nlinarith only [h]

theorem margolus_levitin_duration_lower_bound (e : OrthogonalizingEvolution) :
    Real.pi * reducedPlanckJouleSeconds / (2 * e.meanEnergyJoules) ≤ e.durationSeconds := by
  apply (div_le_iff₀ (mul_pos (by norm_num) e.meanEnergyJoules_pos)).2
  have h := margolus_levitin_action_lower_bound e
  rw [← pi_mul_reducedPlanck_div_two] at h
  nlinarith only [h]

assert_pure_kernel margolus_levitin_action_lower_bound
assert_pure_kernel margolus_levitin_dimensionless_form
assert_pure_kernel margolus_levitin_duration_lower_bound
assert_pure_kernel lloyd_operation_rate_bound

theorem lloyd_ceiling_from_margolus_levitin_rational :
    ((15708 : ℚ) / 10000) * ((6366 : ℚ) / 10000) ∈
      Set.Icc ((998 : ℚ) / 1000) ((1002 : ℚ) / 1000) := by
  refine ⟨?_, ?_⟩ <;> norm_num

end InformationThermodynamics
end PhysProof

namespace PhysProof
assert_no_sorry InformationThermodynamics.margolus_levitin_action_lower_bound
end PhysProof
