import PhysProof.Physics.Quantum.GridPureRegion

/-! Entropy subadditivity for disjoint grid regions — The actual reduced state on a disjoint union can be split into the two region configuration spaces. -/

noncomputable section
namespace PhysProof.GridQuantumState
variable {L q : ℕ}

theorem vonNeumannEntropy_union_le_add (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) (hAB : Disjoint A B) :
    vonNeumannEntropy Ω (A ∪ B) ≤
      vonNeumannEntropy Ω A + vonNeumannEntropy Ω B := by
  have h := Sᵥₙ_subadditivity
    ((reducedMState Ω hΩ (A ∪ B)).relabel
      (regionPartitionEquiv A B (A ∪ B) hAB rfl))
  rw [Sᵥₙ_relabel, reducedMState_partition_traceRight,
    reducedMState_partition_traceLeft] at h
  exact h

example (c : Configuration L q) (A B : Finset (Vertex L)) :
    vonNeumannEntropy (productGround c) (A ∪ B) =
      vonNeumannEntropy (productGround c) A +
        vonNeumannEntropy (productGround c) B := by
  simp

example (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) :
    vonNeumannEntropy Ω A ≤
      vonNeumannEntropy Ω ∅ + vonNeumannEntropy Ω A := by
  simpa only [Finset.empty_union] using
    vonNeumannEntropy_union_le_add Ω hΩ ∅ A (by simp)

example :
    Disjoint ({(0, 1)} : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ ∧
    vonNeumannEntropy bellGridState
        (({(0, 1)} : Finset (Vertex 2)) ∪ ({(0, 1)} : Finset (Vertex 2))ᶜ) <
      vonNeumannEntropy bellGridState {(0, 1)} +
        vonNeumannEntropy bellGridState ({(0, 1)} : Finset (Vertex 2))ᶜ := by
  refine ⟨disjoint_compl_right, ?_⟩
  rw [Finset.union_compl, vonNeumannEntropy_univ _ bellGridState_norm,
    vonNeumannEntropy_compl _ bellGridState_norm, bellGridState_entropy]
  exact add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

assert_pure_kernel vonNeumannEntropy_union_le_add
end PhysProof.GridQuantumState
