import PhysProof.Linter
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.HeadlineScope
import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.ProbePremises
import PhysProof.Util.SorryCarriers
import PhysProof.Foundations.AlgorithmicInfo.KraftBookBridge
import PhysProof.Foundations.AlgorithmicInfo.UniversalHaltingUncomputability
import PhysProof.Foundations.Pregeometry.DiscreteCurvatureOrbitBridge
import PhysProof.Foundations.Pregeometry.DiscreteCurvatureReggeBridge
import PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness

/-! Wave 4 Curvature & Cutoff Gates — Shard for curvature, halting, and Plummer completeness. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave4CurvatureKraft

headline_scope PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
  (pillar := "gravity-holography")
  (source := "OpenAI Math (Dec 2026): if dart maps (r,s) obey r^[10]=id, s involutive, (r o s)^[3]=id, and every edge has an endpoint fixing darts under r^[5] (valence div 5), connected orbits are finite.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Pregeometry.DiscreteCurvature.simplicial_positive_curvature_orbit_regge_deficit_pos
  (pillar := "gravity-holography")
  (source := "Own 2D Regge bridge on OpenAI 2026 & Regge 1961: if r^[10]=id, s^2=id, (r o s)^[3]=id, each edge hits r^[5]=id, orbit simple & loopless, then chi>=1 & for Euclidean EdgeLengths, total deficit>=2pi.")
  (grade := special_case "if 2D (10,5) simple dart orbit & Euclidean EdgeLengths")
  (not_verified := "Assumes global r^[10]=id, s^2=id, (r o s)^[3]=id, every edge hits r^[5]=id, orbit-local no-loops/simple-edges, Euclidean EdgeLengths; 3D/4D Regge and GR open.")
  (axioms := [])

headline_scope PhysProof.AlgorithmicInfo.universal_prefix_halting_prob_uncomputable
  (pillar := "compute-info-silicon")
  (source := "Chaitin (1975); own halting-problem reduction via left-c.e. sums: if a binary single-valued prefix-free R.E. machine is prefix-universal, its halting probability lies in (0, 1) and is uncomputable.")
  (grade := clauses "binary prefix-simulation universal machines")
  (not_verified := "Martin-Lof randomness, prefix complexity bounds H(Omega_n) >= n - O(1), non-binary alphabets, and non-prefix additively optimal machines stay open.")
  (axioms := [])

headline_scope PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_global_flow_and_conservation
  (pillar := "gravity-holography")
  (source := "Own ODE proof: if G>0, m_i>0, r_min>0 in flat R^d (assumed Plummer force, not derived), each state has a unique global differentiable trajectory conserving softened energy and linear momentum.")
  (grade := special_case "if G>0, m_i>0, r_min>0 assumed Plummer N-body ODE")
  (not_verified := "Assumes Plummer force (not derived); pointwise trajectory only (no z0-smooth flow map, angular momentum, singular 1/r blow-up, or GR horizons).")
  (axioms := [])

assert_headline_scope_count 4

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0556" "Discrete curv fin orbit" PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
add_to_lit_ref BIB "OpenAIMath2026" "No-adj non-div-5 orbits" PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit

add_to_phys_tag "PP-0575" "Discrete curv to Regge" PhysProof.Pregeometry.DiscreteCurvature.simplicial_positive_curvature_orbit_regge_deficit_pos
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.DiscreteCurvature.simplicial_positive_curvature_orbit_regge_deficit_pos
add_to_lit_ref BIB "OpenAIMath2026" "Finite-orbit base thm" PhysProof.Pregeometry.DiscreteCurvature.simplicial_positive_curvature_orbit_regge_deficit_pos
add_to_lit_ref BIB "Regge1961" "2D Regge angle deficit" PhysProof.Pregeometry.DiscreteCurvature.simplicial_positive_curvature_orbit_regge_deficit_pos

add_to_phys_tag "PP-0576" "Omega_U uncomputable" PhysProof.AlgorithmicInfo.universal_prefix_halting_prob_uncomputable
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.AlgorithmicInfo.universal_prefix_halting_prob_uncomputable
add_to_lit_ref BIB "Chaitin1975" "Halting prob Omega" PhysProof.AlgorithmicInfo.universal_prefix_halting_prob_uncomputable

add_to_phys_tag "PP-0577" "Softened N-body flow" PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_global_flow_and_conservation
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_global_flow_and_conservation

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
assert_pure_kernel PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_nonvacuous
assert_pure_kernel PhysProof.AlgorithmicInfo.KraftBook.kraftBook_combinators_sound
assert_pure_kernel PhysProof.AlgorithmicInfo.KraftBook.kraftBook_branch_sound
assert_pure_kernel PhysProof.AlgorithmicInfo.KraftBook.kraftBook_table_sound
assert_pure_kernel PhysProof.Pregeometry.DiscreteCurvature.simplicial_positive_curvature_orbit_regge_deficit_pos
assert_pure_kernel PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_regge_witnesses_and_controls
assert_pure_kernel PhysProof.AlgorithmicInfo.universal_prefix_halting_prob_uncomputable
assert_pure_kernel PhysProof.AlgorithmicInfo.exists_universal_prefixFreeREMachine
assert_pure_kernel PhysProof.AlgorithmicInfo.finite_prefix_machine_controls
assert_pure_kernel PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_global_flow_and_conservation
assert_pure_kernel PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_unit_survival_prob_eq_one
assert_pure_kernel PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_nontrivial_controls

assert_premises_not_refutable PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
assert_premises_not_refutable PhysProof.Pregeometry.DiscreteCurvature.simplicial_positive_curvature_orbit_regge_deficit_pos
assert_premises_not_refutable PhysProof.AlgorithmicInfo.universal_prefix_halting_prob_uncomputable
assert_premises_not_refutable PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_global_flow_and_conservation

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined

noncomputable def chosenUniversalMachine : PhysProof.AlgorithmicInfo.PrefixFreeREMachine :=
  Classical.choose PhysProof.AlgorithmicInfo.exists_universal_prefixFreeREMachine

theorem chosenUniversalMachine_isUniversal :
    chosenUniversalMachine.IsUniversal :=
  Classical.choose_spec PhysProof.AlgorithmicInfo.exists_universal_prefixFreeREMachine

register_nontrivial_witness
  PhysProof.Pregeometry.DiscreteCurvature.SimplicialPositiveCurvatureOrbit
  PhysProof.Pregeometry.DiscreteCurvature.icosahedron_simplicial_orbit
  PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_regge_witnesses_and_controls
  "60-dart regular icosahedron triangulation (12 deg-5 vertices, chi = 2, total deficit = 4 pi)"

register_nontrivial_witness
  PhysProof.AlgorithmicInfo.PrefixFreeREMachine
  PhysProof.Validation.Shards.Wave4CurvatureKraft.chosenUniversalMachine
  PhysProof.AlgorithmicInfo.exists_universal_uncomputable_halting_prob
  "universal prefix-free R.E. machine constructed by prefix-filtered enumeration of Nat.Partrec.Code"

register_nontrivial_witness
  PhysProof.AlgorithmicInfo.PrefixFreeREMachine.IsUniversal
  PhysProof.Validation.Shards.Wave4CurvatureKraft.chosenUniversalMachine_isUniversal
  PhysProof.AlgorithmicInfo.exists_universal_uncomputable_halting_prob
  "universality proof for chosenUniversalMachine simulating every PrefixFreeREMachine"

noncomputable def witnessSixBodyPhase :
    PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.Phase 6 3 :=
  Classical.choose
    PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_nontrivial_controls.2.1

register_nontrivial_witness
  PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.Phase
  PhysProof.Validation.Shards.Wave4CurvatureKraft.witnessSixBodyPhase
  PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness.softened_newtonian_nontrivial_controls
  "non-stationary 6-body 3D phase-space state with nonzero softened acceleration and f 1 != z_0"

#probe_headline_premises

#lint only vacuousDecl sorryInDef tierZeroHygiene opaquePropField barePropField checkUnivs universeBumpWitness impossibleInstance synTaut unusedPhysicsHyp unusedPhysicsDataBinder partialDomainJunk in PhysProof.Foundations.AlgorithmicInfo.KraftBookBridge
#lint only vacuousDecl sorryInDef tierZeroHygiene opaquePropField barePropField checkUnivs universeBumpWitness impossibleInstance synTaut unusedPhysicsHyp unusedPhysicsDataBinder partialDomainJunk in PhysProof.Foundations.Pregeometry.DiscreteCurvatureOrbitBridge
#lint only vacuousDecl sorryInDef tierZeroHygiene opaquePropField barePropField checkUnivs universeBumpWitness impossibleInstance synTaut unusedPhysicsHyp unusedPhysicsDataBinder partialDomainJunk in PhysProof.Foundations.Pregeometry.DiscreteCurvatureReggeBridge
#lint only vacuousDecl sorryInDef tierZeroHygiene opaquePropField barePropField checkUnivs universeBumpWitness impossibleInstance synTaut unusedPhysicsHyp unusedPhysicsDataBinder partialDomainJunk in PhysProof.Foundations.AlgorithmicInfo.UniversalHaltingUncomputability
#lint only vacuousDecl sorryInDef tierZeroHygiene opaquePropField barePropField checkUnivs universeBumpWitness impossibleInstance synTaut unusedPhysicsHyp unusedPhysicsDataBinder partialDomainJunk in PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness

end PhysProof.Validation.Shards.Wave4CurvatureKraft
