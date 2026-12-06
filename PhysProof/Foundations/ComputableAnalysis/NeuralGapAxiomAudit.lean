import PhysProof.Foundations.ComputableAnalysis.NeuralGapDetection
import PhysProof.Util.AssertPureKernel

/-! Spectral-gap n≤4 axiom certificate — A build-gated certificate that the n≤4 spectral-gap continuity theorems rest on the kernel axioms only. -/

open PhysProof

assert_pure_kernel spectralGapMatrix_continuous_for_n_le_4
assert_pure_kernel continuous_gapExtendedScalar_for_n_le_4
assert_pure_kernel continuous_gapExtended_for_n_le_4
