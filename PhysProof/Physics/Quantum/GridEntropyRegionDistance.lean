import PhysProof.Physics.Quantum.GridEntropySubmodularity

/-! Entropy bounds for changes of grid region — For the same normalized global pure grid vector, the absolute entropy difference between two regions is at most the entropy. -/

noncomputable section
open scoped symmDiff
namespace PhysProof.GridQuantumState
variable {L q : ℕ}

theorem vonNeumannEntropy_posimodular (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A \ B) + vonNeumannEntropy Ω (B \ A) ≤
      vonNeumannEntropy Ω A + vonNeumannEntropy Ω B := by
  have h := vonNeumannEntropy_submodular Ω hΩ A Bᶜ
  have hu : A ∪ Bᶜ = (B \ A)ᶜ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    tauto
  rw [hu, vonNeumannEntropy_compl Ω hΩ (B \ A),
    ← Finset.sdiff_eq_inter_compl, vonNeumannEntropy_compl Ω hΩ B] at h
  simpa only [add_comm] using h

theorem vonNeumannEntropy_symmDiff_le_add (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A ∆ B) ≤ vonNeumannEntropy Ω A + vonNeumannEntropy Ω B := by
  calc
    vonNeumannEntropy Ω (A ∆ B) =
        vonNeumannEntropy Ω ((A \ B) ∪ (B \ A)) := rfl
    _ ≤ vonNeumannEntropy Ω (A \ B) + vonNeumannEntropy Ω (B \ A) :=
      vonNeumannEntropy_union_le_add_general Ω hΩ _ _
    _ ≤ vonNeumannEntropy Ω A + vonNeumannEntropy Ω B :=
      vonNeumannEntropy_posimodular Ω hΩ A B

theorem abs_vonNeumannEntropy_sub_le_symmDiff (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    |vonNeumannEntropy Ω A - vonNeumannEntropy Ω B| ≤
      vonNeumannEntropy Ω (A ∆ B) := by
  have hA := vonNeumannEntropy_symmDiff_le_add Ω hΩ B (A ∆ B)
  have hB := vonNeumannEntropy_symmDiff_le_add Ω hΩ A (A ∆ B)
  have hcancel : B ∆ (A ∆ B) = A := by
    rw [symmDiff_comm A B, symmDiff_symmDiff_cancel_left]
  rw [hcancel] at hA
  rw [symmDiff_symmDiff_cancel_left] at hB
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem abs_vonNeumannEntropy_sub_le_card_symmDiff (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    |vonNeumannEntropy Ω A - vonNeumannEntropy Ω B| ≤
      (A ∆ B).card * Real.log q :=
  (abs_vonNeumannEntropy_sub_le_symmDiff Ω hΩ A B).trans
    (vonNeumannEntropy_le_volume Ω hΩ (A ∆ B))

theorem vonNeumannEntropy_symmDiff_triangle (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B C : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A ∆ C) ≤
      vonNeumannEntropy Ω (A ∆ B) + vonNeumannEntropy Ω (B ∆ C) := by
  have h := vonNeumannEntropy_symmDiff_le_add Ω hΩ (A ∆ B) (B ∆ C)
  simpa only [symmDiff_assoc, symmDiff_symmDiff_cancel_left] using h

example :
    let A : Finset (Vertex 2) := ∅
    let B : Finset (Vertex 2) := {(0, 1)}
    |vonNeumannEntropy bellGridState A - vonNeumannEntropy bellGridState B| =
        vonNeumannEntropy bellGridState (A ∆ B) ∧
      vonNeumannEntropy bellGridState (A ∆ B) = (A ∆ B).card * Real.log 2 ∧
      0 < vonNeumannEntropy bellGridState (A ∆ B) := by
  dsimp only
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [Finset.symmDiff_def, vonNeumannEntropy_empty _ bellGridState_norm,
    bellGridState_entropy, abs_of_nonneg hp.le, hp]

example :
    |vonNeumannEntropy bellGridState ∅ - vonNeumannEntropy bellGridState {(0, 1)}| ≤
      (∅ ∆ ({(0, 1)} : Finset (Vertex 2))).card * Real.log 2 :=
  abs_vonNeumannEntropy_sub_le_card_symmDiff bellGridState bellGridState_norm _ _

example (c : Configuration L q) (A B : Finset (Vertex L)) :
    vonNeumannEntropy (productGround c) (A ∆ B) = 0 := by simp

example (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A ∆ A) = 0 := by
  simpa only [symmDiff_self, Finset.bot_eq_empty] using vonNeumannEntropy_empty Ω hΩ

example (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A ∆ Aᶜ) = 0 := by
  simpa only [symmDiff_compl_self, Finset.top_eq_univ] using vonNeumannEntropy_univ Ω hΩ

assert_pure_kernel vonNeumannEntropy_posimodular
assert_pure_kernel vonNeumannEntropy_symmDiff_le_add
assert_pure_kernel abs_vonNeumannEntropy_sub_le_symmDiff
assert_pure_kernel abs_vonNeumannEntropy_sub_le_card_symmDiff
assert_pure_kernel vonNeumannEntropy_symmDiff_triangle
end PhysProof.GridQuantumState
