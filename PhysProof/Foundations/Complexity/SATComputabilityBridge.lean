import Mathlib.Util.AssertNoSorry
import OAI.Probability.SATComputability.Main
import PhysProof.Util.AssertPureKernel

/-! Random 3-SAT Threshold Computability Bridge — Turing-computable 2^(-r)-accurate rational approximation via Nat.Partrec.Code of the positive random 3-SAT phase transition threshold. -/

namespace PhysProof.RandomSAT

noncomputable section

theorem three_sat_threshold_computable :
    OAI.FixedClauseThreshold.Computability.MainStatement :=
  OAI.FixedClauseThreshold.Computability.main

assert_no_sorry three_sat_threshold_computable
assert_pure_kernel three_sat_threshold_computable

end

end PhysProof.RandomSAT
