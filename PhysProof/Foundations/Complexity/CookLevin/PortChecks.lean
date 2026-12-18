import PhysProof.Foundations.Complexity.CookLevin.NPTableau
import PhysProof.Util.AssertPureKernel

/-! Port Checks — Local tableau satisfiability is equivalent to machine acceptance. -/

namespace PhysProof.CookLevin
def xorCSP : LocalCSP Bool (Fin 2) Unit (Fin 2) where
  query _ i := i
  accepts _ bits := Bool.xor (bits 0) (bits 1)

example : xorCSP.Satisfiable := by
  refine ⟨fun i => decide (i = 0), ?_⟩
  intro e
  rfl

example : xorCSP.accepts () (fun _ => false) = false := rfl

assert_pure_kernel tableau_satisfiable_iff
assert_pure_kernel NPTableau.tests_satisfiable_iff
assert_pure_kernel LocalCSP.booleanize_satisfiable_iff
end PhysProof.CookLevin
