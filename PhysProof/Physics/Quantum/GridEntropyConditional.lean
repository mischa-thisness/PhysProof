import PhysProof.Physics.Quantum.GridEntropyRegionDistance

/-! Bounds on actual grid conditional-entropy differences — For the same normalized global pure grid vector, S(A ∪ B) - S(B) lies between plus and minus S(A \ B). -/

noncomputable section
open scoped symmDiff
namespace PhysProof.GridQuantumState
variable {L q : ℕ}

theorem vonNeumannEntropy_conditional_antitone (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B C : Finset (Vertex L)) (hBC : B ⊆ C) (hAC : A ∩ C ⊆ B) :
    vonNeumannEntropy Ω (A ∪ C) - vonNeumannEntropy Ω C ≤
      vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B := by
  have h := vonNeumannEntropy_submodular Ω hΩ (A ∪ B) C
  have hu : (A ∪ B) ∪ C = A ∪ C := by
    rw [Finset.union_assoc, Finset.union_eq_right.mpr hBC]
  have hi : (A ∪ B) ∩ C = B := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBC,
      Finset.union_eq_right.mpr hAC]
  rw [hu, hi] at h
  linarith

theorem abs_vonNeumannEntropy_conditional_le_sdiff (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B| ≤
      vonNeumannEntropy Ω (A \ B) := by
  have hd : (A ∪ B) ∆ B = A \ B := by
    ext v
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    tauto
  simpa only [hd] using abs_vonNeumannEntropy_sub_le_symmDiff Ω hΩ (A ∪ B) B

theorem abs_vonNeumannEntropy_conditional_le_card_sdiff (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B| ≤
      (A \ B).card * Real.log q :=
  (abs_vonNeumannEntropy_conditional_le_sdiff Ω hΩ A B).trans
    (vonNeumannEntropy_le_volume Ω hΩ (A \ B))

example :
    let A : Finset (Vertex 2) := {(0, 1)}
    vonNeumannEntropy bellGridState (A ∪ Aᶜ) - vonNeumannEntropy bellGridState Aᶜ <
      vonNeumannEntropy bellGridState (A ∪ ∅) - vonNeumannEntropy bellGridState ∅ := by
  dsimp only
  rw [Finset.union_compl, Finset.union_empty,
    vonNeumannEntropy_univ _ bellGridState_norm,
    vonNeumannEntropy_empty _ bellGridState_norm,
    vonNeumannEntropy_compl _ bellGridState_norm, bellGridState_entropy]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

example :
    let A : Finset (Vertex 2) := {(0, 1)}
    vonNeumannEntropy bellGridState (A ∪ Aᶜ) - vonNeumannEntropy bellGridState Aᶜ ≤
      vonNeumannEntropy bellGridState (A ∪ ∅) - vonNeumannEntropy bellGridState ∅ := by
  exact vonNeumannEntropy_conditional_antitone _ bellGridState_norm _ ∅ _
    (by simp) (by simp)

example :
    let A : Finset (Vertex 2) := {(0, 1)}
    |vonNeumannEntropy bellGridState (A ∪ ∅) - vonNeumannEntropy bellGridState ∅| =
        (A \ ∅).card * Real.log 2 ∧
      |vonNeumannEntropy bellGridState (A ∪ Aᶜ) - vonNeumannEntropy bellGridState Aᶜ| =
        (A \ Aᶜ).card * Real.log 2 := by
  dsimp only
  have hp : 0 ≤ Real.log 2 := Real.log_natCast_nonneg 2
  simp [Finset.sdiff_eq_inter_compl, vonNeumannEntropy_empty _ bellGridState_norm,
    vonNeumannEntropy_univ _ bellGridState_norm,
    vonNeumannEntropy_compl _ bellGridState_norm, bellGridState_entropy, abs_of_nonneg hp]

example :
    let A : Finset (Vertex 2) := {(0, 1)}
    ¬ (vonNeumannEntropy bellGridState (A ∪ Finset.univ) -
        vonNeumannEntropy bellGridState Finset.univ ≤
      vonNeumannEntropy bellGridState (A ∪ Aᶜ) - vonNeumannEntropy bellGridState Aᶜ) := by
  dsimp only
  rw [Finset.union_eq_right.mpr (Finset.subset_univ _), Finset.union_compl,
    vonNeumannEntropy_univ _ bellGridState_norm,
    vonNeumannEntropy_compl _ bellGridState_norm, bellGridState_entropy]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

example :
    let A : Finset (Vertex 2) := {(0, 1)}
    ¬ (vonNeumannEntropy bellGridState (A ∪ ∅) - vonNeumannEntropy bellGridState ∅ ≤
      vonNeumannEntropy bellGridState (A ∪ Aᶜ) - vonNeumannEntropy bellGridState Aᶜ) := by
  dsimp only
  rw [Finset.union_empty, Finset.union_compl, vonNeumannEntropy_univ _ bellGridState_norm,
    vonNeumannEntropy_empty _ bellGridState_norm,
    vonNeumannEntropy_compl _ bellGridState_norm, bellGridState_entropy]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

example (c : Configuration L q) (A B : Finset (Vertex L)) :
    |vonNeumannEntropy (productGround c) (A ∪ B) -
      vonNeumannEntropy (productGround c) B| = 0 := by simp

example (Ω : State L q) (A B : Finset (Vertex L)) (hAB : A ⊆ B) :
    vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B = 0 := by
  rw [Finset.union_eq_right.mpr hAB, sub_self]

assert_pure_kernel vonNeumannEntropy_conditional_antitone
assert_pure_kernel abs_vonNeumannEntropy_conditional_le_sdiff
assert_pure_kernel abs_vonNeumannEntropy_conditional_le_card_sdiff
end PhysProof.GridQuantumState
