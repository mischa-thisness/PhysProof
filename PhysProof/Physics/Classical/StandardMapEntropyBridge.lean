module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Dynamics.StandardMap.EntropyEndpoint
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Standard Map Positive Metric Entropy Bridge — Positive Kolmogorov-Sinai metric entropy for the Chirikov standard map at all sufficiently large coupling parameters. -/

public section


namespace PhysProof.Physics.Classical.StandardMapEntropy

noncomputable section

theorem standard_map_positive_metric_entropy :
    OAI.StandardMapEntropy.MainObligation :=
  OAI.StandardMapEntropy.main_entropy

assert_no_sorry standard_map_positive_metric_entropy
assert_pure_kernel standard_map_positive_metric_entropy
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Physics.Classical.StandardMapEntropy

end
