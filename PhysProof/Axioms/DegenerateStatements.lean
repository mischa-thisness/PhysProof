module

/-! Degenerate-Statement Register — Lists the nine project axioms whose statements as typed admit trivial witnesses pending restatement. -/

@[expose] public section

namespace PhysProof.Axioms

def degenerateStatementItems : List String :=
  [
    "compact_simple_classification",
    "typeCheck_sound",
    "transferMatrix_spectral_square_root_exists",
    "wightman_forward_tube_analyticity_axiom",
    "OSHamiltonian_axiom",
    "mathlib_debt_limit_cluster_decomposition",
    "mathlib_debt_limit_temperedness",
    "borchers_wightman_hk_net",
    "borchers_wightman_hk_gap_transfer",
  ]

def degenerateStatementCount : Nat := degenerateStatementItems.length

end PhysProof.Axioms

example : PhysProof.Axioms.degenerateStatementCount = 9 := rfl

end
