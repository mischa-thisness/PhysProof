import Mathlib.Util.AssertNoSorry
import OAI.InformationTheory.QuantumCircuit.Parity
import PhysProof.Util.AssertPureKernel

/-! Constant-Depth Quantum Circuit Parity Lower Bound Bridge — Unconditional separation of parity from polynomial-ancilla constant-depth QAC circuits. -/

namespace PhysProof.Foundations.Complexity.QACParity

noncomputable section

theorem qac_parity_lower_bound : OAI.QAC.ParityStatement :=
  OAI.QAC.parity_lower_bound

assert_no_sorry qac_parity_lower_bound
assert_pure_kernel qac_parity_lower_bound

end

end PhysProof.Foundations.Complexity.QACParity
