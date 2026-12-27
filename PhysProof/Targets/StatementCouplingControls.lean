import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Statement Coupling Controls — Planted `#guard_msgs` controls for `assert_statement_coupled`. -/

set_option linter.style.longLine false

namespace PhysProof.Targets.StatementCouplingControls

private def plantedDomain (n : Nat) : Prop := 0 < n + 1

private def plantedOther (n : Nat) : Prop := n < n + 2

private theorem planted_missing_domain (n : Nat) : plantedOther n :=
  Nat.lt_add_of_pos_right (by decide : 0 < 2)

private theorem planted_coupled_positive (n : Nat) (h : 0 < n) : plantedDomain n ∧ 1 ≤ n :=
  ⟨Nat.succ_pos n, h⟩

private theorem planted_coupled_chain_positive (n : Nat) (h : 0 < n) : plantedDomain n ∧ 1 ≤ n :=
  planted_coupled_positive n h

private theorem planted_coupled_have_alias_positive (n : Nat) (h : 0 < n) :
    plantedDomain n ∧ 1 ≤ n := by
  have h1 : 0 < n := h
  exact ⟨Nat.succ_pos n, h1⟩

/--
error: assert_statement_coupled failed for '_private.PhysProof.Targets.StatementCouplingControls.0.PhysProof.Targets.StatementCouplingControls.planted_missing_domain': missing required domain constant(s) in statement cone: _private.PhysProof.Targets.StatementCouplingControls.0.PhysProof.Targets.StatementCouplingControls.plantedDomain
-/
#guard_msgs (whitespace := lax) in
assert_statement_coupled planted_missing_domain [plantedDomain]

#guard_msgs in
assert_statement_coupled planted_coupled_positive [plantedDomain]

#guard_msgs in
assert_statement_coupled planted_coupled_chain_positive [plantedDomain]

#guard_msgs in
assert_statement_coupled planted_coupled_have_alias_positive [plantedDomain]

assert_no_sorry planted_missing_domain
assert_no_sorry planted_coupled_positive
assert_no_sorry planted_coupled_chain_positive
assert_no_sorry planted_coupled_have_alias_positive
assert_pure_kernel planted_missing_domain
assert_pure_kernel planted_coupled_positive
assert_pure_kernel planted_coupled_chain_positive
assert_pure_kernel planted_coupled_have_alias_positive

end PhysProof.Targets.StatementCouplingControls
