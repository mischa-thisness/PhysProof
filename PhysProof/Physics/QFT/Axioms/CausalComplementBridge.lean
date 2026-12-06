import PhysProof.Physics.QFT.Axioms.CausalMixin
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Causal complement = spacelike separation, two vocabularies joined — A pure-kernel bridge between the two notions of "outside the light cone" the tree carries. -/

namespace PhysProof

theorem spacelikeSeparated_iff_lorentz (x y : MinkowskiSpace) :
    SpacelikeSeparated x y ↔ 0 < lorentzInner (x - y) (x - y) := by
  have hc : lorentzInner (y - x) (y - x) = lorentzInner (x - y) (x - y) :=
    (lorentzInner_sub_self_comm x y).symm
  constructor
  · rintro ⟨h1, h2⟩
    refine lt_of_not_ge fun hle => ?_
    rcases le_total (x 0) (y 0) with h | h
    · exact h1 (show MinkowskiPrecedes x y from ⟨h, hc ▸ hle⟩)
    · exact h2 (show MinkowskiPrecedes y x from ⟨h, hle⟩)
  · intro h
    exact ⟨fun hp => absurd (show MinkowskiPrecedes x y from hp).2 (not_le.2 (hc ▸ h)),
           fun hp => absurd (show MinkowskiPrecedes y x from hp).2 (not_le.2 h)⟩

theorem subset_causalComplement_iff (O₁ O₂ : Set MinkowskiSpace) :
    O₂ ⊆ causalComplement O₁ ↔ SpacelikeSeparatedRegions O₁ O₂ := by
  constructor
  · intro h y hy x hx
    exact spacelikeSeparated_symm ((spacelikeSeparated_iff_lorentz x y).2 (h hx y hy))
  · intro h x hx y hy
    exact (spacelikeSeparated_iff_lorentz x y).1 (spacelikeSeparated_symm (h y hy x hx))

theorem rightDoubleCone_leftDoubleCone_spacelikeSeparatedRegions {a : ℝ} (ha : 0 < a) :
    (rightDoubleCone a).Nonempty ∧ (leftDoubleCone a).Nonempty ∧
      SpacelikeSeparatedRegions (rightDoubleCone a) (leftDoubleCone a) := by
  obtain ⟨h1, h2, h3, -⟩ := rightDoubleCone_leftDoubleCone_causalCompletion_separated ha
  exact ⟨h1, h2, (subset_causalComplement_iff _ _).1 h3⟩

theorem timelike_pair_disjoint_not_causalComplement :
    Disjoint ({0} : Set MinkowskiSpace) {![1, 0, 0, 0]} ∧
      ¬ ({![1, 0, 0, 0]} : Set MinkowskiSpace) ⊆ causalComplement {0} := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_singleton]
    intro h
    have := congrFun h 0
    simp at this
  · intro h
    have := h (Set.mem_singleton _) 0 (Set.mem_singleton _)
    rw [lorentzInner_apply] at this
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons] at this

theorem null_pair_not_separated :
    ¬ ({![1, 1, 0, 0]} : Set MinkowskiSpace) ⊆ causalComplement {0} ∧
      ¬ SpacelikeSeparatedRegions ({0} : Set MinkowskiSpace) {![1, 1, 0, 0]} := by
  have hq : lorentzInner (![1, 1, 0, 0] - 0 : MinkowskiSpace) (![1, 1, 0, 0] - 0) = 0 := by
    rw [lorentzInner_apply]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (Set.mem_singleton _) 0 (Set.mem_singleton _)
    rw [hq] at this
    exact lt_irrefl _ this
  · have hs := h 0 (Set.mem_singleton _) ![1, 1, 0, 0] (Set.mem_singleton _)
    have := (spacelikeSeparated_iff_lorentz _ _).1 hs
    rw [lorentzInner_sub_self_comm, hq] at this
    exact lt_irrefl _ this

example : ({![0, 1, 0, 0]} : Set MinkowskiSpace) ⊆ causalComplement {0} := by
  refine (subset_causalComplement_iff _ _).2 ?_
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hx hy
  subst hx
  subst hy
  exact spacelikeSeparated_spatial_displacement

example : SpacelikeSeparatedRegions (rightDoubleCone 1) (leftDoubleCone 1) :=
  (rightDoubleCone_leftDoubleCone_spacelikeSeparatedRegions one_pos).2.2

assert_pure_kernel spacelikeSeparated_iff_lorentz
assert_pure_kernel subset_causalComplement_iff
assert_pure_kernel rightDoubleCone_leftDoubleCone_spacelikeSeparatedRegions
assert_pure_kernel timelike_pair_disjoint_not_causalComplement
assert_pure_kernel null_pair_not_separated

end PhysProof
