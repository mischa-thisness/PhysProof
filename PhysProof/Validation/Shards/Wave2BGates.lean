import PhysProof.Linter
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.HeadlineScope
import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.ProbePremises
import PhysProof.Physics.CondensedMatter.CoulombRadiiBridge
import PhysProof.Physics.CondensedMatter.HardSphereBECBridge
import PhysProof.Physics.Classical.BoltzmannNonuniquenessBridge

/-! Sharded Wave 2B Verification Root — Kernel and linter gates for 3 Wave 2B OAIMath cones. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave2B

headline_scope PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): iterated (Z->inf, then m->inf) m^(1/3) Thomas-Fermi outer atomic radii limit b_TF = (81*pi^2/2)^(1/3) for normalized ground states of spin-1/2 neutral 3D Coulomb atoms.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): thermodynamic-limit macroscopic BEC (liminf >= c_0 > 0) on 3D periodic tori T_L^3 for all existing pure, mixed, and projection ground states of dilute hard-sphere bosons.")
  (grade := clauses "periodic T_L^3 T=0 BEC liminf>=c0; assumes groundSpace!=bot")
  (axioms := [])

headline_scope PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): two distinct admissible global renormalized solutions with strong early L1 continuity from one bounded-velocity datum for the 3D periodic hard-sphere Boltzmann equation.")
  (grade := whole)
  (axioms := [])

assert_headline_scope_count 3

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0219" "Neutral atom TF radii" PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
add_to_lit_ref BIB "OpenAIMath2026" "Coulomb outer radii" PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic

add_to_phys_tag "PP-0220" "3D hard-sphere BEC" PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states
add_to_lit_ref BIB "OpenAIMath2026" "All ground states BEC" PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states

add_to_phys_tag "PP-0221" "Boltzmann nonuniqueness" PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness
add_to_lit_ref BIB "OpenAIMath2026" "Hard-sphere kinetic PDE" PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
assert_pure_kernel PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states
assert_pure_kernel PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness

assert_premises_not_refutable PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states
assert_premises_not_refutable PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene in PhysProof
#lint only unusedPhysicsHyp in PhysProof

/--
info: PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic: premises not cheaply refutable; witnessed 0/2 (unwitnessed: OAI.NeutralAtom.Wavefunction, OAI.NeutralAtom.IsNormalizedGroundState)
3 headlines probed: 0 refutable, 0 bumped-universe, 0/2 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.Wave2B
