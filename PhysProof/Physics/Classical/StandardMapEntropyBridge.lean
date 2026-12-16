import Mathlib.Util.AssertNoSorry
import OAI.Dynamics.StandardMap.EntropyEndpoint
import PhysProof.Util.AssertPureKernel

/-! Standard Map Positive Metric Entropy Bridge — Positive Kolmogorov-Sinai metric entropy for the Chirikov standard map at all sufficiently large coupling parameters. -/

namespace PhysProof.Physics.Classical.StandardMapEntropy

noncomputable section

theorem standard_map_positive_metric_entropy :
    OAI.StandardMapEntropy.MainObligation :=
  OAI.StandardMapEntropy.main_entropy

assert_no_sorry standard_map_positive_metric_entropy
assert_pure_kernel standard_map_positive_metric_entropy

end

end PhysProof.Physics.Classical.StandardMapEntropy
