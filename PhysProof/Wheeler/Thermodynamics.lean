import PhysProof.Wheeler.Basic
import PhysProof.Foundations.InformationThermodynamics.MargolusLevitin
import Mathlib.Util.AssertNoSorry

/-! Thermodynamics — Wheeler's metaphor 7 imagines the universe as a computer "of infinite size, complexity. power. sophistication.". -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

open PhysProof.Axioms InformationThermodynamics

theorem wheeler_finite_energy_bounds_orthogonalization_time (e : OrthogonalizingEvolution) :
    piHbarHalfJouleSeconds / e.meanEnergyJoules ≤ e.durationSeconds := by
  have hE := e.meanEnergyJoules_pos
  have h := margolus_levitin_action_lower_bound e
  rw [div_le_iff₀ hE]
  linarith [h, mul_comm e.meanEnergyJoules e.durationSeconds]

theorem wheeler_orthogonalization_time_pos (e : OrthogonalizingEvolution) :
    0 < piHbarHalfJouleSeconds / e.meanEnergyJoules :=
  div_pos piHbarHalfJouleSeconds_pos e.meanEnergyJoules_pos

end PhysProof.Wheeler

namespace PhysProof.Wheeler
assert_no_sorry wheeler_finite_energy_bounds_orthogonalization_time
assert_no_sorry wheeler_orthogonalization_time_pos
assert_pure_kernel wheeler_finite_energy_bounds_orthogonalization_time
assert_pure_kernel wheeler_orthogonalization_time_pos
end PhysProof.Wheeler
