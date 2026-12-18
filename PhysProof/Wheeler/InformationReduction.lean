import PhysProof.Wheeler.Basic
import PhysProof.Wheeler.Architecture
import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import PhysProof.Util.AssertPureKernel

/-! Information Reduction — Wheeler's reductionist metaphors say the universe may "reduce entirely to information, symbols, computer-like rules" (8–9). -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

def nand (a b : Bool) : Bool := !(a && b)

theorem nand_functional_completeness :
    ∀ a b : Bool,
      (!a = nand a a) ∧
      ((a && b) = nand (nand a b) (nand a b)) ∧
      ((a || b) = nand (nand a a) (nand b b)) := by
  decide

def infoComputationEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem infoComputation_bijective (n : ℕ) :
    Function.Bijective (infoComputationEquiv n) :=
  (infoComputationEquiv n).bijective

theorem info_computation_card (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  simpa using homogeneous_array_card (S := Bool) n

example : nand true true = false := by decide
example : Function.Bijective (infoComputationEquiv 2) := infoComputation_bijective 2
example : Fintype.card (Fin 3 → Bool) = 8 := info_computation_card 3

end PhysProof.Wheeler

namespace PhysProof.Wheeler
assert_pure_kernel nand_functional_completeness
assert_pure_kernel infoComputation_bijective
assert_pure_kernel info_computation_card
end PhysProof.Wheeler
