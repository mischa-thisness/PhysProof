import PhysProof.Linter
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.HeadlineScope
import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.ProbePremises
import PhysProof.Foundations.AlgorithmicInfo.UniversalHaltingUncomputability
import PhysProof.Foundations.AlgorithmicInfo.NewtonianSurvivalUncomputabilityBridge
import PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness

/-! Wave 4 Survival Gates — Shard gate for PP-0578 uniform softening convergence and cliff. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave4Survival

headline_scope PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability.newtonian_cutoff_cliff_sharp_threshold
  (pillar := "gravity-holography")
  (source := "Own bridge on OpenAI 2026 & Chaitin 1975: if G=1, m_i=1/n, d in {2,3}, i.i.d. stdGaussian starts on [0,1], Plummer r_min->0+ survival=1 matches singular 1/r^2 for 2<=n<=5, jumps uncomputably for n>=6.")
  (grade := special_case "if G=1, m_i=1/n, n>=2, 2D/3D stdGaussian, Plummer/1/r^2 ODEs")
  (not_verified := "Assumes G=1 inverse-square/Plummer ODEs (not derived), n>=2, equal masses 1/n, i.i.d. stdGaussian starts, unit time [0,1], and d in {2,3}; full GR stays open.")
  (axioms := [])

assert_headline_scope_count 1

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0578" "N-body cutoff cliff" PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability.newtonian_cutoff_cliff_sharp_threshold
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability.newtonian_cutoff_cliff_sharp_threshold
add_to_lit_ref BIB "OpenAIMath2026" "5->6 & Omega_U base" PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability.newtonian_cutoff_cliff_sharp_threshold
add_to_lit_ref BIB "Chaitin1975" "Omega_U uncomputable" PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability.newtonian_cutoff_cliff_sharp_threshold

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability.softened_converges_uniformly_to_newtonian_on_surviving
assert_pure_kernel PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability.newtonian_cutoff_cliff_sharp_threshold

assert_premises_not_refutable PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability.newtonian_cutoff_cliff_sharp_threshold

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined

#probe_headline_premises

#lint only vacuousDecl sorryInDef tierZeroHygiene opaquePropField barePropField checkUnivs universeBumpWitness impossibleInstance synTaut unusedPhysicsHyp unusedPhysicsDataBinder partialDomainJunk in PhysProof.Foundations.AlgorithmicInfo.NewtonianSurvivalUncomputabilityBridge

end PhysProof.Validation.Shards.Wave4Survival
