import PhysProof.Algebra.LieGroup.OctonionQuaternionNormalSubgroup

/-! Connected normal subgroups of actual octonion automorphisms — A nontrivial connected normal subgroup meets the concrete quaternion fixer outside its center. -/

noncomputable section

namespace PhysProof.Octonion

theorem normal_connected_eq_top_of_ne_bot (N : Subgroup Aut)
    [N.Normal] [ConnectedSpace N] (hN : N ≠ ⊥) : N = ⊤ := by
  obtain ⟨f, hfN, hfnc⟩ := exists_noncentral_quaternion_inter N hN
  let M : Subgroup quaternionSubalgebraFixer := N.subgroupOf quaternionSubalgebraFixer
  have hM : M = ⊤ := quaternionFixer_normal_noncentral_eq_top M ⟨f, hfN, hfnc⟩
  apply normal_eq_top_of_quaternionFixer_le N
  intro g hg
  have hm : (⟨g, hg⟩ : quaternionSubalgebraFixer) ∈ M := by
    rw [hM]
    exact Subgroup.mem_top _
  exact hm

theorem normal_connected_eq_bot_or_top (N : Subgroup Aut)
    [N.Normal] [ConnectedSpace N] : N = ⊥ ∨ N = ⊤ := by
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · exact Or.inr (normal_connected_eq_top_of_ne_bot N hN)

example : ∃ N : Subgroup Aut, N.Normal ∧ ConnectedSpace N ∧ N ≠ ⊥ ∧ N = ⊤ := by
  letI : ConnectedSpace (⊤ : Subgroup Aut) :=
    Subtype.connectedSpace (show IsConnected (↑(⊤ : Subgroup Aut) : Set Aut) from
      isConnected_univ)
  have htop : (⊤ : Subgroup Aut) ≠ ⊥ := by
    intro h
    have hg : gradingAut ∈ (⊤ : Subgroup Aut) := Subgroup.mem_top _
    rw [h, Subgroup.mem_bot] at hg
    exact gradingAut_ne_one hg
  exact ⟨⊤, inferInstance, inferInstance, htop,
    normal_connected_eq_top_of_ne_bot ⊤ htop⟩

example : gradingAut ∉ (⊥ : Subgroup Aut) ∧ (⊥ : Subgroup Aut) ≠ ⊤ := by
  have hg : gradingAut ∉ (⊥ : Subgroup Aut) := by
    simpa only [Subgroup.mem_bot] using gradingAut_ne_one
  refine ⟨hg, ?_⟩
  intro he
  apply hg
  rw [he]
  exact Subgroup.mem_top _

end PhysProof.Octonion

assert_pure_kernel PhysProof.Octonion.normal_connected_eq_top_of_ne_bot
assert_pure_kernel PhysProof.Octonion.normal_connected_eq_bot_or_top
