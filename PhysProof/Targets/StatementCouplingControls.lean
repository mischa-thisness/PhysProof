import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Targets.MassGapFromLattice
import PhysProof.Targets.DigitalPhysicsBootstrap
import PhysProof.Foundations.QuantumDarwinism.Envariance
import PhysProof.Targets.LatticeGapStatementAuditTargets
import PhysProof.Physics.QFT.Constructive.SymmetryRecovery
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Statement Coupling Controls — Compile-time `#guard_msgs` negative and positive controls pinning declared domain-symbol coupling and direct/forwarded unused-hypothesis rejection. -/

set_option linter.style.longLine false

namespace PhysProof.Targets.StatementCouplingControls

/--
error: assert_statement_coupled failed for 'PhysProof.wilsonAction_continuum_limit': missing required domain constant(s) in statement cone: PhysProof.wilsonAction; unused explicit Prop hypothesis/hypotheses: `_hg` (direct), `_ha` (direct)
-/
#guard_msgs (whitespace := lax) in
assert_statement_coupled PhysProof.wilsonAction_continuum_limit [PhysProof.wilsonAction]

/--
error: assert_statement_coupled failed for 'PhysProof.universe_is_typechecker': missing required domain constant(s) in statement cone: PhysProof.Metatheory.typeCheck
-/
#guard_msgs (whitespace := lax) in
assert_statement_coupled PhysProof.universe_is_typechecker [PhysProof.Metatheory.typeCheck]

/--
error: assert_statement_coupled failed for 'PhysProof.QuantumDarwinism.born_rule_from_envariance': unused explicit Prop hypothesis/hypotheses: `hd` (direct), `hprob_nonneg` (direct), `henv_axiom` (direct)
-/
#guard_msgs (whitespace := lax) in
assert_statement_coupled PhysProof.QuantumDarwinism.born_rule_from_envariance [PhysProof.QuantumDarwinism.EnvarianceAxiom]

/--
error: assert_statement_coupled failed for 'PhysProof.QuantumDarwinism.quantum_darwinism_implies_born_rule': unused explicit Prop hypothesis/hypotheses: `hd` (forwarded to dead slot in PhysProof.QuantumDarwinism.born_rule_from_envariance), `hprob_nonneg` (forwarded to dead slot in PhysProof.QuantumDarwinism.born_rule_from_envariance), `henv_axiom` (forwarded to dead slot in PhysProof.QuantumDarwinism.born_rule_from_envariance)
-/
#guard_msgs (whitespace := lax) in
assert_statement_coupled PhysProof.QuantumDarwinism.quantum_darwinism_implies_born_rule [PhysProof.QuantumDarwinism.EnvarianceAxiom]

private theorem forwardedArrowEnvarianceControl
    {H_S H_E : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    {d : ℕ} (hd : 0 < d) (sd : PhysProof.QuantumDarwinism.SchmidtDecomposition d H_S H_E)
    (prob : Fin d → ℝ) (hprob_nonneg : ∀ i, 0 ≤ prob i) (hprob_sum : ∑ i, prob i = 1)
    (hfine : PhysProof.QuantumDarwinism.FineGrainingAxiom d prob sd) :
    PhysProof.QuantumDarwinism.EnvarianceAxiom d prob sd →
      ∀ i : Fin d, prob i = (sd.coefficients i) ^ 2 :=
  fun henv => PhysProof.QuantumDarwinism.born_rule_from_envariance hd sd prob hprob_nonneg hprob_sum henv hfine

/--
error: assert_statement_coupled failed for '_private.PhysProof.Targets.StatementCouplingControls.0.PhysProof.Targets.StatementCouplingControls.forwardedArrowEnvarianceControl': unused explicit Prop hypothesis/hypotheses: `hd` (forwarded to dead slot in PhysProof.QuantumDarwinism.born_rule_from_envariance), `hprob_nonneg` (forwarded to dead slot in PhysProof.QuantumDarwinism.born_rule_from_envariance), `«arg#16»` (forwarded to dead slot in PhysProof.QuantumDarwinism.born_rule_from_envariance)
-/
#guard_msgs (whitespace := lax) in
assert_statement_coupled forwardedArrowEnvarianceControl [PhysProof.QuantumDarwinism.EnvarianceAxiom]

assert_no_sorry forwardedArrowEnvarianceControl
assert_pure_kernel forwardedArrowEnvarianceControl

#guard_msgs in
assert_statement_coupled
  PhysProof.Constructive.LatticeLimitStatementAudit.targets_near_continuum_iff
  [PhysProof.latticeMassGap, PhysProof.transferMatrix_secondEigenvalue]

#guard_msgs in
assert_statement_coupled
  PhysProof.Constructive.wilsonAction_classical_limit
  [Matrix.trace, NormedSpace.exp]

end PhysProof.Targets.StatementCouplingControls
