import PhysProof.Algebra.LieGroup.SOConnectivity
import PhysProof.Algebra.LieGroup.OctonionAutomorphismSimple

/-! A concrete compact-simple structure for G₂ — All seven fields are supplied by the constructed octonion automorphism group. -/

noncomputable section

namespace PhysProof

theorem G₂_compactSimple_constructed : CompactSimpleLieGroup G₂ where
  topGroup := Octonion.instIsTopologicalGroupAut
  compact := Octonion.instCompactSpaceAut
  connected := Octonion.aut_connected
  t2 := Octonion.instT2SpaceAut
  non_abelian := Octonion.not_commutative
  simple := fun N hN _ hconn => @Octonion.normal_connected_eq_bot_or_top N hN hconn
  noSmallSubgroups := Octonion.noSmallSubgroups

theorem G₂_center_finite_constructed : Set.Finite (Subgroup.center G₂ : Set G₂) :=
  @CompactSimpleLieGroup.center_finite G₂ instTopologicalSpaceG₂ instGroupG₂
    G₂_compactSimple_constructed

theorem G₂_center_eq_bot_constructed : Subgroup.center G₂ = ⊥ :=
  Octonion.center_aut_eq_bot

example : ∃ g h : G₂, g * h ≠ h * g :=
  ⟨Octonion.cycleAut, Octonion.halfTurnAut, Octonion.cycleAut_halfTurnAut_ne⟩

example : ∃ g : G₂, g ≠ 1 ∧ g ∉ Subgroup.center G₂ := by
  let g : G₂ := Octonion.gradingAut
  refine ⟨g, Octonion.gradingAut_ne_one, ?_⟩
  rw [G₂_center_eq_bot_constructed, Subgroup.mem_bot]
  exact Octonion.gradingAut_ne_one

assert_pure_kernel G₂_compactSimple_constructed
assert_pure_kernel G₂_center_finite_constructed
assert_pure_kernel G₂_center_eq_bot_constructed
assert_not_axiom G₂_compactSimple_constructed uses instCompactSimpleLieGroupG₂
assert_not_axiom G₂_center_finite_constructed uses instCompactSimpleLieGroupG₂
assert_not_axiom G₂_center_eq_bot_constructed uses instCompactSimpleLieGroupG₂

end PhysProof
