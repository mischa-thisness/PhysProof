import Mathlib.Util.AssertNoSorry
import OAI.NumberTheory.SingleFold.Main
import PhysProof.Util.AssertPureKernel

/-! Single-Fold Diophantine Universality Bridge — Every recursively enumerable relation admits an exponential-free single-fold Diophantine representation. -/

namespace PhysProof.Foundations.Computability.SingleFold

noncomputable section

theorem single_fold_diophantine_universality : OAI.SingleFold.MainStatement :=
  OAI.SingleFold.main

theorem recursively_enumerable_single_fold {n : ℕ} {p : (Fin n → ℕ) → Prop}
    (hp : REPred p) : OAI.SingleFold.Compiler.SF p :=
  OAI.SingleFold.recursively_enumerable_sf hp

assert_no_sorry single_fold_diophantine_universality
assert_pure_kernel single_fold_diophantine_universality
assert_no_sorry recursively_enumerable_single_fold
assert_pure_kernel recursively_enumerable_single_fold

end

end PhysProof.Foundations.Computability.SingleFold
