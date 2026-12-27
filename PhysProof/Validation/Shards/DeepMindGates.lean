import PhysProof.Linter
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.HeadlineScope
import PhysProof.Util.ProbePremises
import PhysProof.Util.SorryCarriers
import PhysProof.Util.PhysTagAttribute
import PhysProof.QuantumInfo.PetzRecovery
import PhysProof.QuantumInfo.UniversalPetzLogBound
import PhysProof.QuantumInfo.UniversalPetzRecovery
import PhysProof.Physics.Cosmology.CyclicUniverse.AlgebraicRecurrence
import PhysProof.Physics.Cosmology.CyclicUniverse.QuantumRecurrence
import PhysProof.Physics.Cosmology.CyclicUniverse.RothRecurrence
import PhysProof.Physics.Quantum.FiniteRecurrenceVersusShift
import PhysProof.ThirdParty.DeepMind.GaugePiThree.GaussConstraintSurface
import PhysProof.ThirdParty.DeepMind.GaugePiThree.MomentumMap
import PhysProof.ThirdParty.DeepMind.GaugePiThree.MomentumMapVariation
import PhysProof.ThirdParty.DeepMind.GaugePiThree.Space3Orientation
import PhysProof.ThirdParty.DeepMind.PaperLib.Analysis.Matrix.NumericalRange
import PhysProof.ThirdParty.DeepMind.PaperLib.Analysis.Matrix.PosSemidefProjection
import PhysProof.ThirdParty.DeepMind.PaperLib.Analysis.Matrix.SchattenNorm
import PhysProof.ThirdParty.DeepMind.PaperLib.Analysis.OperatorSpace.Choi
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.Quantum.PositiveDataProcessing
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.Quantum.PositiveMaps
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumChannel.Defs
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumEntropy.DataProcessing
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumEntropy.PositiveMap
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
import PhysProof.ThirdParty.DeepMind.PaperLib.LinearAlgebra.Matrix.DiagDominant
import PhysProof.ThirdParty.DeepMind.PaperLib.LinearAlgebra.Matrix.PartialTranspose.Basic
import PhysProof.ThirdParty.DeepMind.PaperLib.LinearAlgebra.Matrix.PartialTranspose.Copositive
import PhysProof.ThirdParty.DeepMind.PaperLib.LinearAlgebra.TraceNorm.DaySo
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.InverseSpeedLimit
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.MetricRecurrence
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.QuantumSetup
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.RandomHamiltonianGeometric
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.RandomHamiltonianLowerBound
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.RandomHamiltonianSetup
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.StateRecurrence
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.UnitaryRecurrence

/-! Sharded DeepMind Verification Root — Kernel and linter gates for standalone DeepMind cones. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.DeepMind

open scoped Matrix

headline_scope PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_iff
  (pillar := "quantum-info")
  (source := "Petz (1986, 1988): a channel keeps the relative entropy of two states exactly when the Petz map \
    recovers the first state.")
  (grade := clauses "finite dimension, states and images of full rank")
  (axioms := [])
  (not_verified := "Von Neumann algebras of infinite dimension, and states without full rank.")

headline_scope PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_log_average_recovery_bound
  (pillar := "quantum-info")
  (source := "Junge, Renner, Sutter, Wilde and Winter (2018), Theorem 2.1: the lost relative entropy is at least the average of -2 log F over the rotated Petz maps, F the root fidelity, with one fixed weight.")
  (grade := clauses "finite dimension, states and images of full rank")
  (axioms := [])
  (not_verified := "States without full rank, and infinite dimension.")

headline_scope PhysProof.QuantumInfo.UniversalPetzRecovery.fawzi_renner_universal_local_recovery_bound
  (pillar := "quantum-info")
  (source := "Fawzi and Renner (2015); Junge et al. (2018): a channel from B to BC, fixed by the BC marginal, rebuilds rho_ABC from rho_AB with -2 log F <= I(A:C|B), F the root fidelity.")
  (grade := clauses "finite dimension, three-part states of full rank")
  (axioms := [])
  (not_verified := "States without full rank, and infinite dimension.")

assert_headline_scope_count 3

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0273" "Petz recovery iff" PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_iff
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_iff
add_to_lit_ref DOI "10.1093/qmath/39.1.97" "Petz 1988 sufficiency" PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_iff

add_to_phys_tag "PP-0274" "Universal recovery" PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_log_average_recovery_bound
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_log_average_recovery_bound
add_to_lit_ref ARXIV "1509.07127" "Theorem 2.1" PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_log_average_recovery_bound

add_to_phys_tag "PP-0275" "Local recovery bound" PhysProof.QuantumInfo.UniversalPetzRecovery.fawzi_renner_universal_local_recovery_bound
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumInfo.UniversalPetzRecovery.fawzi_renner_universal_local_recovery_bound
add_to_lit_ref ARXIV "1410.0664" "Fawzi-Renner 2015" PhysProof.QuantumInfo.UniversalPetzRecovery.fawzi_renner_universal_local_recovery_bound
add_to_lit_ref ARXIV "1509.07127" "local recovery" PhysProof.QuantumInfo.UniversalPetzRecovery.fawzi_renner_universal_local_recovery_bound

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.rotatedPetzCPTP
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.petzRecoveryCPTP
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.rotatedPetzCPTP_recover_reference
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.twirledPetzCPTP
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_iff
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.uhlmannRootFidelity_le_one
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.rotated_petz_strip_family
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.rotated_petz_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.rotated_petz_recovery_iSup_bound
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.ssa_exact_recovery_iff
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.fawzi_renner_rotated_petz_bound
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_unitary_witness
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.petz_dephasing_strict_dpi_negative_control
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetzCPTP
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetzCPTP_recover_reference
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.integral_beta0_uhlmannRootFidelity_le_universal
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_universal_petz_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_log_average_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.integral_beta0_log_fidelity_le_log_universal
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.ssa_local_log_average_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.rotatedPetzCPTP_ssa_eq_liftLocal
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetzCPTP_ssa_eq_liftLocal
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.ssa_exact_recovery_local_iff
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.fawzi_renner_universal_local_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.ssa_tripartite_markov_witness
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.ssa_tripartite_nonmarkov_negative_control
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.rotatedPetzCPTP_id_prod_eq_id_prod
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetzCPTP_id_prod_eq_id_prod
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetz_reference_recovery_bound

assert_premises_not_refutable PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_iff
assert_premises_not_refutable PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_log_average_recovery_bound
assert_premises_not_refutable PhysProof.QuantumInfo.UniversalPetzRecovery.fawzi_renner_universal_local_recovery_bound

theorem qubitDiagThreeQuarter_nontrivial :
    PhysProof.QuantumInfo.PetzRecovery.qubitDiagThreeQuarter.m 0 0 ≠
      PhysProof.QuantumInfo.PetzRecovery.qubitDiagThreeQuarter.m 1 1 := by
  simp only [PhysProof.QuantumInfo.PetzRecovery.qubitDiagThreeQuarter, MState.m]
  norm_num

theorem qubitCompleteDephasing_nontrivial :
    PhysProof.QuantumInfo.PetzRecovery.qubitCompleteDephasing ≠ CPTPMap.id (dIn := Fin 2) := by
  intro h
  have h1 := congrArg (fun T : CPTPMap (Fin 2) (Fin 2) => (T PhysProof.QuantumInfo.PetzRecovery.qubitCoherentPosDef).m 0 1) h
  have h2 : (PhysProof.QuantumInfo.PetzRecovery.qubitCompleteDephasing PhysProof.QuantumInfo.PetzRecovery.qubitCoherentPosDef).m 0 1 = 0 := by
    change (∑ r : Fin 2, Matrix.single r r (1 : ℂ) * PhysProof.QuantumInfo.PetzRecovery.qubitCoherentPosDef.m *
      (Matrix.single r r (1 : ℂ))ᴴ) 0 1 = 0
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.single_apply]
  have h3 : PhysProof.QuantumInfo.PetzRecovery.qubitCoherentPosDef.m 0 1 = ((4⁻¹ : ℝ) : ℂ) :=
    PhysProof.QuantumInfo.PetzRecovery.qubitCoherentPosDef_entries.2.2
  simp only [h2, CPTPMap.id_MState, h3] at h1
  norm_num at h1

register_nontrivial_witness
  MState
  PhysProof.QuantumInfo.PetzRecovery.qubitDiagThreeQuarter
  PhysProof.Validation.Shards.DeepMind.qubitDiagThreeQuarter_nontrivial
  "qubit state of full rank with the probabilities 3/4 and 1/4"

register_nontrivial_witness
  CPTPMap
  PhysProof.QuantumInfo.PetzRecovery.qubitCompleteDephasing
  PhysProof.Validation.Shards.DeepMind.qubitCompleteDephasing_nontrivial
  "full dephasing of a qubit, which is not the identity channel"

assert_pure_kernel PhysProof.CyclicUniverse.tight_state_recurrence_upper_bound
assert_pure_kernel PhysProof.CyclicUniverse.tight_unitary_recurrence_upper_bound
assert_pure_kernel PhysProof.CyclicUniverse.random_hamiltonian_exponential_recurrence_lower_bound
assert_pure_kernel PhysProof.CyclicUniverse.norm_exp_I_sub_one_ge_four_mul_dist_round
assert_pure_kernel PhysProof.CyclicUniverse.phase_defect_le_of_psi_norm
assert_pure_kernel PhysProof.CyclicUniverse.algebraic_recurrence_norm_lower_bound
assert_pure_kernel PhysProof.CyclicUniverse.algebraic_recurrence_time_lower_bound
assert_pure_kernel PhysProof.CyclicUniverse.sqrt_two_recurrence_explicit_lower_bound
assert_pure_kernel PhysProof.CyclicUniverse.sqrt_two_recurrence_explicit_time_bound
assert_pure_kernel PhysProof.CyclicUniverse.liouville_breaks_polynomial_recurrence_lower_bound
assert_pure_kernel PhysProof.CyclicUniverse.roth_int_linear_form_lower_bound
assert_pure_kernel PhysProof.CyclicUniverse.roth_recurrence_norm_lower_bound
assert_pure_kernel PhysProof.CyclicUniverse.roth_recurrence_time_lower_bound
assert_pure_kernel PhysProof.CyclicUniverse.algebraic_energy_ratio_irrationalityExponent_eq_two
assert_pure_kernel PhysProof.CyclicUniverse.cbrt_two_recurrence_roth_lower_bound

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
info: 3 headlines probed: 0 refutable, 0 bumped-universe, 5/5 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.DeepMind
