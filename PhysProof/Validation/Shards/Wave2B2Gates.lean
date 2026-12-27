module

public meta import PhysProof.Linter
public meta import PhysProof.Axioms.LiveAxiomInventory
public meta import PhysProof.Util.AssertPureKernel
public meta import PhysProof.Util.HeadlineScope
public meta import PhysProof.Util.PhysTagAttribute
public meta import PhysProof.Util.ProbePremises
public meta import PhysProof.Util.SorryCarriers
import all PhysProof.Physics.Classical.BoltzmannNonuniquenessBridge

/-! Sharded Wave 2B2 Verification Root — Module-sealed gates for Boltzmann nonuniqueness. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave2B2

headline_scope PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): two distinct admissible global renormalized solutions with strong early L1 continuity from one bounded-velocity datum for the 3D periodic hard-sphere Boltzmann equation.")
  (grade := whole)
  (axioms := [])

assert_headline_scope_count 1

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0221" "Boltzmann nonuniqueness" PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness
add_to_lit_ref BIB "OpenAIMath2026" "Hard-sphere kinetic PDE" PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness
assert_premises_not_refutable PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined
assert_sorry_thm_carriers_confined to
assert_headline_premises_witnessed

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene opaquePropField in PhysProof
#lint only unusedPhysicsHyp in PhysProof

/--
info: 1 headlines probed: 0 refutable, 0 bumped-universe, 0/0 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.Wave2B2
