module

/-! Degenerate-Statement Register — Lists the five project axioms whose statements as typed admit trivial witnesses pending restatement. -/

@[expose] public section

namespace PhysProof.Axioms

def degenerateStatementItems : List String :=
  [
    "compact_simple_classification",
    "wightman_forward_tube_analyticity_axiom",
    "OSHamiltonian_axiom",
    "borchers_wightman_hk_net",
    "borchers_wightman_hk_gap_transfer",
  ]

def degenerateStatementCount : Nat := degenerateStatementItems.length

end PhysProof.Axioms

example : PhysProof.Axioms.degenerateStatementCount = 5 := rfl

end
