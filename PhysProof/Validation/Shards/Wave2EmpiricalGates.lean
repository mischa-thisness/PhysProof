import PhysProof.Linter
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.HeadlineScope
import PhysProof.Util.ProbePremises
import PhysProof.Util.SorryCarriers
import PhysProof.Validation.CondensedMatter.LaughlinFQHEBridge
import PhysProof.Validation.SATComputabilityEmpiricalBridge

/-! Sharded Wave 2 Empirical Root — Kernel and linter gates for Wave 2 empirical bridges. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave2Empirical

assert_headline_scope_count 0

assert_pure_kernel PhysProof.laughlin_fock_concrete_gap_witness
assert_pure_kernel PhysProof.laughlin_fqhe_microscopic_empirical_bridge
assert_pure_kernel PhysProof.sat3_computable_threshold_empirical_bridge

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
info: 0 headlines probed: 0 refutable, 0 bumped-universe, 0/0 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.Wave2Empirical
