module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Probability.SATComputability.Main
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Random 3-SAT Threshold Computability Bridge — Turing-computable 2^(-r)-accurate rational approximation via Nat.Partrec.Code of the positive random 3-SAT phase transition threshold. -/

public section


namespace PhysProof.RandomSAT

noncomputable section

theorem three_sat_threshold_computable :
    OAI.FixedClauseThreshold.Computability.MainStatement :=
  OAI.FixedClauseThreshold.Computability.main

assert_no_sorry three_sat_threshold_computable
assert_pure_kernel three_sat_threshold_computable
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.RandomSAT

end
