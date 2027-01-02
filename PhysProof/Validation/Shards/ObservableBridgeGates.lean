import PhysProof.Linter
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.HeadlineScope
import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.ProbePremises
import PhysProof.Util.SorryCarriers
import PhysProof.Physics.Contracts.QuantumDynamics
import PhysProof.Physics.Contracts.ScaleCovariance
import PhysProof.Physics.Contracts.ThermoScaleContract
import PhysProof.Physics.Contracts.FlagshipBridges

/-! Sharded Observable Bridge Gates (15th Validation Shard) — Direct headline gates for 2-qubit Ising GKSL 1-local refutation, qubit-2 depolarizing CP threshold, and passive Duffing CertTree leaf-sampling refutation. -/

set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOfSpec false

namespace PhysProof.Validation.Shards.ObservableBridge

open PhysProof.Physics.Contracts.ScaleCovariance
open PhysProof.Physics.Contracts.ThermoScaleContract
open PhysProof.Physics.Contracts.QuantumDynamics
open PhysProof.Physics.Contracts.FlagshipBridges

noncomputable section

section PremiseWitnesses

private def witnessZeroHamDephasingGKSL : LindbladGKSLGenerator 4 where
  H := 0
  H_hermitian := by ext i j; simp
  jumps := [sigmaZ2_2Q]

private theorem witnessZeroHamDephasingGKSL_nontrivial :
    witnessZeroHamDephasingGKSL.jumps.length = 1 :=
  rfl

register_nontrivial_witness
  PhysProof.Physics.Contracts.QuantumDynamics.LindbladGKSLGenerator
  PhysProof.Validation.Shards.ObservableBridge.witnessZeroHamDephasingGKSL
  PhysProof.Validation.Shards.ObservableBridge.witnessZeroHamDephasingGKSL_nontrivial
  "2-qubit H=0 sigma_z2 pure-dephasing GKSL generator"

end PremiseWitnesses

headline_scope PhysProof.Physics.Contracts.FlagshipBridges.ising2Q_gksl_separates_all_oneLocal_hermitianJumps
  (pillar := "quantum-info")
  (source := "Own 4x4 GKSL separation on Lindblad (1976) form: Ising Z1Z2 coupling breaks trace symmetry on entangled MState, separating it from every 1-local Hermitian-jump generator.")
  (grade := refutes "1-local Hermitian-jump emulation of 2Q Ising GKSL")
  (not_verified := "Separates only 1-local-H Hermitian-jump generators with uniform rate; excludes non-Hermitian jumps (gauge-shifted H), mixed-sign rates, and semigroups.")
  (axioms := [])

headline_scope PhysProof.Physics.Contracts.FlagshipBridges.qubit2DepolarizingLinear_cp_threshold_and_tp
  (pillar := "quantum-info")
  (source := "Own 4x4 Choi-Kraus proof via Choi (1975) and Nielsen & Chuang (2010, Sec. 8.3.4): exact CP threshold 0 <= p <= 4/3 and universal trace preservation for the local qubit-2 depolarizing linear map.")
  (grade := special_case "local qubit-2 4x4 map id_1 otimes Delta_p only")
  (not_verified := "Fixed local single-qubit depolarization on qubit 2 over 4x4 matrices; excludes the 16-Kraus global 2-qubit channel and general qudit dimensions.")
  (axioms := [])

headline_scope PhysProof.Physics.Contracts.FlagshipBridges.duffing_sampled_leaf_insufficient_for_certTree
  (pillar := "classical-pde")
  (source := "Own CertTree negative control on DuffingCert: duffingPassiveSpec passes checkBallInDomain and a 4-split leaf checkLeafPath, yet checkCertTree_sound refutes every full CertTree.")
  (grade := refutes "sampled-leaf sufficiency for Q4.11 CertTrees")
  (not_verified := "Proves leaf-sampling insufficiency on passive Duffing (zeroMLP); does not audit trained neural controllers on CartPole4DCert or AcrobotHybrid4DCert.")
  (axioms := [])

assert_headline_scope_count 3

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0611" "Ising 2Q 1-local GKSL" PhysProof.Physics.Contracts.FlagshipBridges.ising2Q_gksl_separates_all_oneLocal_hermitianJumps
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Physics.Contracts.FlagshipBridges.ising2Q_gksl_separates_all_oneLocal_hermitianJumps
add_to_lit_ref BIB "Lindblad1976" "GKSL generator form" PhysProof.Physics.Contracts.FlagshipBridges.ising2Q_gksl_separates_all_oneLocal_hermitianJumps

add_to_phys_tag "PP-0612" "Qubit-2 depol CP iff" PhysProof.Physics.Contracts.FlagshipBridges.qubit2DepolarizingLinear_cp_threshold_and_tp
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Physics.Contracts.FlagshipBridges.qubit2DepolarizingLinear_cp_threshold_and_tp
add_to_lit_ref BIB "Choi1975" "Choi CP theorem" PhysProof.Physics.Contracts.FlagshipBridges.qubit2DepolarizingLinear_cp_threshold_and_tp
add_to_lit_ref BIB "NielsenChuang2010" "Sec. 8.3.4 depol map" PhysProof.Physics.Contracts.FlagshipBridges.qubit2DepolarizingLinear_cp_threshold_and_tp

add_to_phys_tag "PP-0613" "Duffing leaf vs tree" PhysProof.Physics.Contracts.FlagshipBridges.duffing_sampled_leaf_insufficient_for_certTree
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Physics.Contracts.FlagshipBridges.duffing_sampled_leaf_insufficient_for_certTree

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel ising2Q_gksl_separates_all_oneLocal_hermitianJumps
assert_pure_kernel ising2Q_gksl_separates_all_zeroHam_hermitianJumps
assert_pure_kernel qubit2DepolarizingLinear_cp_threshold_and_tp
assert_pure_kernel duffing_sampled_leaf_insufficient_for_certTree
assert_pure_kernel scaleCovariant_add_distinct_dim_impossible
assert_pure_kernel inhomogeneous_coord_plus_inv_time_not_scaleCovariant
assert_pure_kernel transportExcessWork_scaleCovariant
assert_pure_kernel finiteTimeLandauerFloor_scaleCovariant
assert_pure_kernel bare_entropy_plus_transportExcessWork_not_scaleCovariant
assert_pure_kernel LindbladGKSLGenerator.apply_hermitian
assert_pure_kernel hermitianJump_zeroHam_hs_selfAdjoint
assert_pure_kernel sigmaZZ2Q_not_one_local

assert_premises_not_refutable ising2Q_gksl_separates_all_oneLocal_hermitianJumps
assert_premises_not_refutable ising2Q_gksl_separates_all_zeroHam_hermitianJumps
assert_premises_not_refutable qubit2DepolarizingLinear_cp_threshold_and_tp
assert_premises_not_refutable duffing_sampled_leaf_insufficient_for_certTree
assert_premises_not_refutable scaleCovariant_add_distinct_dim_impossible
assert_premises_not_refutable hermitianJump_zeroHam_hs_selfAdjoint

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined
assert_sorry_thm_carriers_confined to
assert_headline_premises_witnessed

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene opaquePropField in PhysProof
#lint only unusedPhysicsHyp in PhysProof
#lint only partialDomainJunk unusedPhysicsDataBinder in PhysProof.Physics.Contracts

/--
info: 3 headlines probed: 0 refutable, 0 bumped-universe, 1/1 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end

end PhysProof.Validation.Shards.ObservableBridge
