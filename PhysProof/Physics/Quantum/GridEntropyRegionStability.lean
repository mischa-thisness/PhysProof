import PhysProof.Physics.Quantum.GridEntropyConditional

/-! Region perturbations of actual grid information expressions — For one normalized global pure vector, change A to A' while holding B fixed. -/

noncomputable section
open scoped symmDiff
namespace PhysProof.GridQuantumState
variable {L q : ℕ}

private theorem union_symmDiff_union (A A' B : Finset (Vertex L)) :
    (A ∪ B) ∆ (A' ∪ B) = (A ∆ A') \ B := by
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem abs_vonNeumannEntropy_conditional_region_sub_le
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A A' B : Finset (Vertex L)) :
    |(vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B) -
      (vonNeumannEntropy Ω (A' ∪ B) - vonNeumannEntropy Ω B)| ≤
      vonNeumannEntropy Ω ((A ∆ A') \ B) := by
  have h := abs_vonNeumannEntropy_sub_le_symmDiff Ω hΩ (A ∪ B) (A' ∪ B)
  rw [union_symmDiff_union] at h
  convert h using 1
  congr 1
  ring

theorem abs_vonNeumannEntropy_conditional_region_sub_le_card
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A A' B : Finset (Vertex L)) :
    |(vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B) -
      (vonNeumannEntropy Ω (A' ∪ B) - vonNeumannEntropy Ω B)| ≤
      ((A ∆ A') \ B).card * Real.log q :=
  (abs_vonNeumannEntropy_conditional_region_sub_le Ω hΩ A A' B).trans
    (vonNeumannEntropy_le_volume Ω hΩ ((A ∆ A') \ B))

theorem abs_vonNeumannEntropy_mutual_region_sub_le
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A A' B : Finset (Vertex L)) :
    |(vonNeumannEntropy Ω A + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A ∪ B)) -
      (vonNeumannEntropy Ω A' + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A' ∪ B))| ≤
      vonNeumannEntropy Ω (A ∆ A') + vonNeumannEntropy Ω ((A ∆ A') \ B) := by
  have hA := abs_vonNeumannEntropy_sub_le_symmDiff Ω hΩ A A'
  have hU := abs_vonNeumannEntropy_sub_le_symmDiff Ω hΩ (A ∪ B) (A' ∪ B)
  rw [union_symmDiff_union] at hU
  obtain ⟨hAl, hAr⟩ := abs_le.mp hA
  obtain ⟨hUl, hUr⟩ := abs_le.mp hU
  apply abs_le.mpr
  constructor <;> linarith

theorem abs_vonNeumannEntropy_mutual_region_sub_le_card
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A A' B : Finset (Vertex L)) :
    |(vonNeumannEntropy Ω A + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A ∪ B)) -
      (vonNeumannEntropy Ω A' + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A' ∪ B))| ≤
      2 * (A ∆ A').card * Real.log q := by
  refine (abs_vonNeumannEntropy_mutual_region_sub_le Ω hΩ A A' B).trans ?_
  have hD := vonNeumannEntropy_le_volume Ω hΩ (A ∆ A')
  have hE := vonNeumannEntropy_le_volume Ω hΩ ((A ∆ A') \ B)
  have hc : (((A ∆ A') \ B).card : ℝ) ≤ (A ∆ A').card := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : (A ∆ A') \ B ⊆ A ∆ A')
  have hm := mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg q)
  nlinarith

example :
    let E : Finset (Vertex 2) := {(0, 1)}
    |(vonNeumannEntropy bellGridState ∅ + vonNeumannEntropy bellGridState Eᶜ -
        vonNeumannEntropy bellGridState (∅ ∪ Eᶜ)) -
      (vonNeumannEntropy bellGridState E + vonNeumannEntropy bellGridState Eᶜ -
        vonNeumannEntropy bellGridState (E ∪ Eᶜ))| =
      2 * (∅ ∆ E).card * Real.log 2 := by
  dsimp only
  have hp : 0 ≤ Real.log 2 := Real.log_natCast_nonneg 2
  simp [Finset.symmDiff_def, vonNeumannEntropy_empty _ bellGridState_norm,
    vonNeumannEntropy_univ _ bellGridState_norm,
    vonNeumannEntropy_compl _ bellGridState_norm, bellGridState_entropy]
  ring_nf
  simp [abs_of_nonneg hp]

example :
    let E : Finset (Vertex 2) := {(0, 1)}
    ((vonNeumannEntropy bellGridState (E ∪ ∅) - vonNeumannEntropy bellGridState ∅) -
      (vonNeumannEntropy bellGridState (∅ ∪ ∅) - vonNeumannEntropy bellGridState ∅)) =
        Real.log 2 ∧
    ((vonNeumannEntropy bellGridState (E ∪ Eᶜ) - vonNeumannEntropy bellGridState Eᶜ) -
      (vonNeumannEntropy bellGridState (∅ ∪ Eᶜ) - vonNeumannEntropy bellGridState Eᶜ)) =
        -Real.log 2 := by
  simp [vonNeumannEntropy_empty _ bellGridState_norm,
    vonNeumannEntropy_univ _ bellGridState_norm,
    vonNeumannEntropy_compl _ bellGridState_norm, bellGridState_entropy]

example :
    let E : Finset (Vertex 2) := {(0, 1)}
    ¬ (|(vonNeumannEntropy bellGridState ∅ + vonNeumannEntropy bellGridState E -
          vonNeumannEntropy bellGridState (∅ ∪ E)) -
        (vonNeumannEntropy bellGridState Finset.univ + vonNeumannEntropy bellGridState E -
          vonNeumannEntropy bellGridState (Finset.univ ∪ E))| ≤
      2 * vonNeumannEntropy bellGridState (∅ ∆ Finset.univ)) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [Finset.symmDiff_def,
    vonNeumannEntropy_empty _ bellGridState_norm,
    vonNeumannEntropy_univ _ bellGridState_norm, bellGridState_entropy,
    abs_of_pos hp, hp]

example :
    let E : Finset (Vertex 2) := {(0, 1)}
    ¬ (|(vonNeumannEntropy bellGridState (∅ ∪ E) - vonNeumannEntropy bellGridState E) -
        (vonNeumannEntropy bellGridState (Finset.univ ∪ E) - vonNeumannEntropy bellGridState E)| ≤
      2 * vonNeumannEntropy bellGridState (∅ ∆ Finset.univ)) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [Finset.symmDiff_def,
    vonNeumannEntropy_univ _ bellGridState_norm, bellGridState_entropy,
    abs_of_pos hp, hp]

example (c : Configuration L q) (A A' B : Finset (Vertex L)) :
    |(vonNeumannEntropy (productGround c) (A ∪ B) - vonNeumannEntropy (productGround c) B) -
      (vonNeumannEntropy (productGround c) (A' ∪ B) - vonNeumannEntropy (productGround c) B)| = 0 ∧
    |(vonNeumannEntropy (productGround c) A + vonNeumannEntropy (productGround c) B -
        vonNeumannEntropy (productGround c) (A ∪ B)) -
      (vonNeumannEntropy (productGround c) A' + vonNeumannEntropy (productGround c) B -
        vonNeumannEntropy (productGround c) (A' ∪ B))| = 0 := by simp

example (Ω : State L q) (A B : Finset (Vertex L)) :
    |(vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B) -
      (vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B)| = 0 ∧
    |(vonNeumannEntropy Ω A + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A ∪ B)) -
      (vonNeumannEntropy Ω A + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A ∪ B))| = 0 := by simp

example (Ω : State L q) (A A' B : Finset (Vertex L)) (hA : A ⊆ B) (hA' : A' ⊆ B) :
    |(vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B) -
      (vonNeumannEntropy Ω (A' ∪ B) - vonNeumannEntropy Ω B)| = 0 := by
  rw [Finset.union_eq_right.mpr hA, Finset.union_eq_right.mpr hA']
  simp

example :
    |(vonNeumannEntropy bellGridState ∅ + vonNeumannEntropy bellGridState {(0, 1)}ᶜ -
        vonNeumannEntropy bellGridState (∅ ∪ {(0, 1)}ᶜ)) -
      (vonNeumannEntropy bellGridState {(0, 1)} + vonNeumannEntropy bellGridState {(0, 1)}ᶜ -
        vonNeumannEntropy bellGridState ({(0, 1)} ∪ {(0, 1)}ᶜ))| ≤
      2 * (∅ ∆ ({(0, 1)} : Finset (Vertex 2))).card * Real.log 2 :=
  abs_vonNeumannEntropy_mutual_region_sub_le_card bellGridState bellGridState_norm _ _ _

assert_pure_kernel abs_vonNeumannEntropy_conditional_region_sub_le
assert_pure_kernel abs_vonNeumannEntropy_conditional_region_sub_le_card
assert_pure_kernel abs_vonNeumannEntropy_mutual_region_sub_le
assert_pure_kernel abs_vonNeumannEntropy_mutual_region_sub_le_card
end PhysProof.GridQuantumState
