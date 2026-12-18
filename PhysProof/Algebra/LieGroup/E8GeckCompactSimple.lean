import PhysProof.Algebra.LieGroup.E8GeckCompactGroupSimplicity
import PhysProof.Algebra.LieGroup.CompactSimple

/-! E8 Geck Compact Simple — The carrier is the constructed identity component of the actual compact E8 Lie algebra's automorphism group. -/

noncomputable section
namespace PhysProof.E8GeckCompactSimple
open E8GeckCompactAutomorphism E8GeckCompactDerivation E8GeckCompactExponential
open E8GeckCompactGroupSimplicity
open scoped Topology

abbrev Carrier := IdentityAut

theorem noSmallSubgroups :
    ∃ U ∈ nhds (1 : Carrier), ∀ H : Subgroup Carrier, (H : Set Carrier) ⊆ U → H = ⊥ :=
  RealBanachAlgebra.noSmallSubgroups_of_faithful_hom
    operator continuous_operator operator_injective

instance compactSimple : CompactSimpleLieGroup Carrier where
  topGroup := identityAutTopologicalGroup
  compact := identityAutCompact
  connected := identityAutConnected
  t2 := identityAutT2
  non_abelian := by
    obtain ⟨g,h,hne⟩ := noncommuting_control
    exact fun hcomm => hne (hcomm g h)
  simple := fun N hN _ _ => by
    letI := hN
    exact normal_subgroup_dichotomy N
  noSmallSubgroups := noSmallSubgroups

theorem normal_control (N : Subgroup Carrier) [N.Normal] : N = ⊥ ∨ N = ⊤ :=
  normal_subgroup_dichotomy N

theorem center_control : Subgroup.center Carrier = ⊥ := center_eq_bot

theorem motion_control : ∃ t : ℝ,
    equiv (expAut (innerEquiv skewVector) t) cartanVector ≠ cartanVector :=
  nonidentity_motion_control

theorem identity_neighborhood_control : ¬ IsOpen ((⊥ : Subgroup Carrier) : Set Carrier) :=
  trivial_subgroup_not_open

theorem abelian_excluded (G : Type*) [TopologicalSpace G] [CommGroup G] :
    ¬ CompactSimpleLieGroup G := by
  intro h
  exact h.non_abelian mul_comm

assert_pure_kernel Carrier
assert_pure_kernel noSmallSubgroups
assert_pure_kernel compactSimple
assert_pure_kernel normal_control
assert_pure_kernel center_control
assert_pure_kernel motion_control
assert_pure_kernel identity_neighborhood_control
assert_pure_kernel abelian_excluded

end PhysProof.E8GeckCompactSimple
