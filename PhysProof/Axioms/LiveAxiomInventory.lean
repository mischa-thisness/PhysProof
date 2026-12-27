module

public meta import Lean.Util.CollectAxioms
public import PhysProof.Axioms.AxiomLists
public meta import PhysProof.Axioms.AxiomLists
public import PhysProof.Axioms.DegenerateStatements
public meta import PhysProof.Axioms.DegenerateStatements
public import Mathlib.Data.List.Basic
public meta import PhysProof.Linter
public meta import PhysProof.Util.AssertPureKernel
public meta import PhysProof.Util.AssertNativeCount
public meta import PhysProof.Util.ProjectScope

/-! Live Axiom Inventory — Partition of 17 live project, 0 vendored, and 0 native axioms. -/

public section

namespace PhysProof.Axioms

theorem unlistedLiveAxiomItems_eq_categories :
    unlistedLiveAxiomItems =
      constructiveQftUnlistedAxioms ++
      lieGutUnlistedAxioms ++
      gaugePrivateUnlistedAxioms ++
      metatheoryUnlistedAxioms ++
      foundationsUnlistedAxioms := by
  decide

theorem unlistedLiveAxiomCount_eq : unlistedLiveAxiomCount = 2 := by
  decide

theorem unlistedLiveAxiomItems_category_lengths :
    constructiveQftUnlistedAxioms.length = 1 ∧
    lieGutUnlistedAxioms.length = 1 ∧
    gaugePrivateUnlistedAxioms.length = 0 ∧
    metatheoryUnlistedAxioms.length = 0 ∧
    foundationsUnlistedAxioms.length = 0 := by
  decide

theorem unlistedLiveAxiomItems_nodup : unlistedLiveAxiomItems.Nodup := by
  decide

theorem activeMathlibDebtItems_nodup : activeMathlibDebtItems.Nodup := by
  decide

theorem frontierResearchAxiomNames_nodup : frontierResearchAxiomNames.Nodup := by
  decide

theorem retiredFrontierResearchItems_nodup : retiredFrontierResearchItems.Nodup := by
  decide

theorem activeFrontierResearchItems_length : activeFrontierResearchItems.length = 12 := by
  decide

theorem retiredFrontierResearchItems_length : retiredFrontierResearchItems.length = 47 := by
  decide

theorem retiredFrontierResearchItems_sub_frontier :
    ∀ x ∈ retiredFrontierResearchItems, x ∈ frontierResearchAxiomNames := by
  decide

theorem frontierResearchItems_partition (x : String) :
    x ∈ frontierResearchAxiomNames ↔
      (x ∈ activeFrontierResearchItems ∨ x ∈ retiredFrontierResearchItems) := by
  constructor
  · intro hx
    by_cases hr : x ∈ retiredFrontierResearchItems
    · exact Or.inr hr
    · left
      simp [activeFrontierResearchItems, hx, hr]
  · intro h
    cases h with
    | inl ha =>
      simp only [activeFrontierResearchItems, List.mem_filter] at ha
      exact ha.1
    | inr hr =>
      exact retiredFrontierResearchItems_sub_frontier x hr

theorem active_retired_frontier_disjoint :
    List.Disjoint activeFrontierResearchItems retiredFrontierResearchItems := by
  rw [List.Disjoint]; decide

theorem disjoint_unlisted_activeMathlibDebt :
    List.Disjoint unlistedLiveAxiomItems activeMathlibDebtItems := by
  rw [List.Disjoint]; decide

theorem disjoint_unlisted_mathlibDebtAll :
    List.Disjoint unlistedLiveAxiomItems mathlibDebtItems := by
  rw [List.Disjoint]; decide

theorem disjoint_unlisted_frontierResearch :
    List.Disjoint unlistedLiveAxiomItems frontierResearchAxiomNames := by
  rw [List.Disjoint]; decide

theorem disjoint_unlisted_activeFrontierResearch :
    List.Disjoint unlistedLiveAxiomItems activeFrontierResearchItems := by
  rw [List.Disjoint]; decide

theorem disjoint_activeMathlibDebt_frontierResearch :
    List.Disjoint activeMathlibDebtItems frontierResearchAxiomNames := by
  rw [List.Disjoint]; decide

theorem allLiveAxiomCount_eq : allLiveAxiomCount = 17 := by
  decide

theorem allLiveAxiomItems_nodup : allLiveAxiomItems.Nodup := by
  decide

theorem degenerateStatementItems_subset_allLive :
    ∀ x ∈ degenerateStatementItems, x ∈ allLiveAxiomItems := by
  decide

theorem degenerateStatementItems_stratum_counts :
    degenerateStatementItems.length = 4 ∧
    (degenerateStatementItems.filter (· ∈ activeMathlibDebtItems)).length = 2 ∧
    (degenerateStatementItems.filter (· ∈ activeFrontierResearchItems)).length = 0 ∧
    (degenerateStatementItems.filter (· ∈ unlistedLiveAxiomItems)).length = 2 := by
  decide

example : "gribov_no_global_gauge_axiom" ∉ unlistedLiveAxiomItems := by decide
example : "transferMatrix_spectral_square_root_exists" ∉ activeMathlibDebtItems := by decide
example : "FmsMechanismHolds.placeholder" ∉ activeFrontierResearchItems := by decide
example : "BekensteinVerificationBoundHolds.placeholder" ∉ activeFrontierResearchItems := by decide
example : "typeCheck_sound" ∉ unlistedLiveAxiomItems := by decide
example : "OSHamiltonian_axiom" ∈ unlistedLiveAxiomItems := by decide
example : "riemann_hypothesis_axiom" ∈ activeFrontierResearchItems := by decide
example : "MyrheimMeyer2dHolds.placeholder" ∉ activeFrontierResearchItems := by decide
example : "PageWoottersMechanismHolds.placeholder" ∉ activeFrontierResearchItems := by decide
example : "MeraEntanglementAreaLawHolds.placeholder" ∉ activeFrontierResearchItems := by decide
example :
    activeMathlibDebtItems.length +
      activeFrontierResearchItems.length +
      unlistedLiveAxiomItems.length = allLiveAxiomCount := by
  decide

end PhysProof.Axioms

namespace PhysProof.Axioms
assert_pure_kernel unlistedLiveAxiomItems_eq_categories
assert_pure_kernel unlistedLiveAxiomCount_eq
assert_pure_kernel unlistedLiveAxiomItems_category_lengths
assert_pure_kernel unlistedLiveAxiomItems_nodup
assert_pure_kernel activeMathlibDebtItems_nodup
assert_pure_kernel frontierResearchAxiomNames_nodup
assert_pure_kernel activeFrontierResearchItems_length
assert_pure_kernel frontierResearchItems_partition
assert_pure_kernel active_retired_frontier_disjoint
assert_pure_kernel disjoint_unlisted_activeMathlibDebt
assert_pure_kernel disjoint_unlisted_mathlibDebtAll
assert_pure_kernel disjoint_unlisted_frontierResearch
assert_pure_kernel disjoint_unlisted_activeFrontierResearch
assert_pure_kernel disjoint_activeMathlibDebt_frontierResearch
assert_pure_kernel allLiveAxiomCount_eq
assert_pure_kernel allLiveAxiomItems_nodup
assert_pure_kernel degenerateStatementItems_subset_allLive
assert_pure_kernel degenerateStatementItems_stratum_counts

end PhysProof.Axioms
end

public meta section

namespace PhysProof.Linter

public def pinnedNolintDecls : Array (String × Array String) := #[
  ("PhysProof.CA_deterministic", #["synTaut"]),
  ("PhysProof.CompactSimpleLieGroup", #["vacuousDecl"]),
  ("PhysProof.ConstructorTheory.Constructor", #["vacuousDecl"]),
  ("PhysProof.GaussianMeasure", #["vacuousDecl"]),
  ("PhysProof.LieAlgValued1Form", #["vacuousDecl"]),
  ("PhysProof.LieAlgValued2Form", #["vacuousDecl"]),
  ("PhysProof.LieGroupRep", #["vacuousDecl"]),
  ("PhysProof.Metatheory.SheafOfSorries.SheafOfSorriesAgenda", #["barePropField"]),
  ("PhysProof.PrefixFreeSet", #["vacuousDecl"]),
  ("PhysProof.Pregeometry.NegativeTwentyQuestions", #["vacuousDecl"]),
  ("PhysProof.Pregeometry.TwoComplex", #["checkUnivs"]),
  ("PhysProof.QuantumDarwinism.QDarwinismSetup", #["checkUnivs"]),
  ("PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr.closedN_const", #["vacuousDecl"]),
  ("PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr.closedN_sort", #["vacuousDecl"]),
  ("PhysProof.ThirdParty.DeepMind.Lean4Lean.VLevel.wf_zero", #["vacuousDecl"]),
  ("PhysProof.bf_tape_is_CA_configuration", #["synTaut"])
]

public def pinnedUnusedAnonPropHypDecls : Array String := #[
  "PhysProof.FredenhagenNet.collar_empty",
  "PhysProof.FreeScalarCPTWightman.cpt_intertwine",
  "PhysProof.GapAudit.boxological_alignment_not_verification_holds",
  "PhysProof.GapAudit.compression_is_not_understanding_holds",
  "PhysProof.GapAudit.deploy_tools_not_minds_is_ought_holds",
  "PhysProof.GapAudit.expert_talk_gate_has_no_verifier_holds",
  "PhysProof.GapAudit.first_person_voice_tension_holds",
  "PhysProof.GapAudit.is_implies_ought_gap_holds",
  "PhysProof.GapAudit.single_channel_report_independence_gap_holds",
  "PhysProof.GapAudit.structural_weightiness_gap_holds",
  "PhysProof.GapAudit.vagueness_ontological_gap_holds",
  "PhysProof.GapAudit.values_codification_meets_is_ought_holds",
  "PhysProof.UnitaryBundleLift.hasDerivWithinAt_exp_neg_smul",
  "PhysProof.band_omnibus",
  "PhysProof.raw_validation_omnibus",
  "PhysProof.refutation_omnibus",
  "PhysProof.validation_omnibus",
  "PhysProof.ym_cluster_decomposition",
  "PhysProof.ym_euclidean_covariance",
  "PhysProof.ym_reflection_positive",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.son_simple_axiom",
  "_private.PhysProof.Geometry.FiberBundle.HolonomyIdentification.0.PhysProof.UnitaryBundleLift.Identification.expCurve_coeff",
  "_private.PhysProof.Physics.GUT.SymmetryBreaking.0.PhysProof.inclSM_mem_stabilizer"
]

public def pinnedUnderscorePropHypDecls : Array String := #[
  "Papers.arxiv_2607_07692.dynkinBchExpr_deg",
  "PhysProof.Analysis.perronFrobenius_gap",
  "PhysProof.Analysis.positiveSelfAdjoint_sqrtExists",
  "PhysProof.Axioms.stepFun_tendsto_continuous_of_finite_borel_measure",
  "PhysProof.BoundedSelfAdjoint.cfcApply_neg",
  "PhysProof.BoundedTransformLift.integral_diagMeasure_gramSqrt",
  "PhysProof.BoundedTransformLift.sqrt_mul_truncGram_le_one",
  "PhysProof.ClusterExpansion.cluster_expansion_exponentialDecay",
  "PhysProof.ClusterExpansion.kpGeometricParameter_lt_one",
  "PhysProof.ClusterExpansion.kpMargin_pos",
  "PhysProof.ClusterExpansion.kpMargin_resilient",
  "PhysProof.Cognition.mixedCMC_two_step_relay",
  "PhysProof.Constructive.LimitKernelWeakStarProperty.bound_pos",
  "PhysProof.Constructive.LimitKernelWeakStarProperty.gap_pos",
  "PhysProof.Constructive.RenormalizationGroupStatementAudit.halvingSteps_invSq",
  "PhysProof.Constructive.os1VanishingRate_nonneg",
  "PhysProof.CoulombAtom.sorted_potential_stability",
  "PhysProof.FreeScalarRemoteBoxApproximationObstruction.eventually_remote_box_error_floor",
  "PhysProof.FreeScalarRemoteBoxGrowingBudget.eventually_remote_box_error_floor_of_weighted_budget",
  "PhysProof.GaugeLieAlgebra.gellMann_isospin_doublet_in_cartan",
  "PhysProof.GaugeLieAlgebra.gellMann_isospin_subspace_closed",
  "PhysProof.GaugeLieAlgebra.gellMann_uspin_doublet_in_cartan",
  "PhysProof.GaugeLieAlgebra.gellMann_vspin_doublet_in_cartan",
  "PhysProof.GaussianCharFunctionHolds.placeholder_unconditional",
  "PhysProof.MassShellLorentz.energy_sq",
  "PhysProof.MatrixHorizontalLift.restScheduleDeriv_restsAtEnds",
  "PhysProof.MatrixHorizontalLift.restSchedule_hasDerivAt",
  "PhysProof.Metatheory.Lean4LeanAdapter.closedN'_through_adapter",
  "PhysProof.Metatheory.Lean4LeanAdapter.isType_through_adapter",
  "PhysProof.Metatheory.Lean4LeanAdapter.weakN_through_adapter",
  "PhysProof.MetrologyDetectionChannel.response_gain_bounds",
  "PhysProof.OSSchwartz.IsOSReflectionPositive.self_smul_eq_zero",
  "PhysProof.OSReconstructionWithMassGapProperty.gap_pos",
  "PhysProof.Pregeometry.malament_theorem",
  "PhysProof.ProjectionValuedMeasure.cauchySeq_stepApprox_fixed",
  "PhysProof.ProjectionValuedMeasure.lintegral_simpleFun_scalarPVMMeasure",
  "PhysProof.QuantumDarwinism.born_rule_equal_coefficients",
  "PhysProof.QuantumDarwinism.casBroadcast_holevo",
  "PhysProof.QuantumDarwinism.envariance_equal_coefficients",
  "PhysProof.QuantumDarwinism.generic_quantum_darwinism",
  "PhysProof.QuantumDarwinism.no_broadcast_superposition",
  "PhysProof.QuantumDarwinism.synergy_I_univ",
  "PhysProof.SpecialUnitaryGroup.connected",
  "PhysProof.SpecialUnitaryGroup.liealgebra_dim",
  "PhysProof.SpecialUnitaryGroup.simply_connected",
  "PhysProof.SpectralCorrelationDecay.norm_sub_vacuum_le",
  "PhysProof.SpectralCorrelationDecay.norm_sub_vacuum_pow_nat_le",
  "PhysProof.UnboundedOperator.AnalyticOrbit.expOrbit_term_deriv_norm_le",
  "PhysProof.UnboundedOperator.essRange_gapSymbol",
  "PhysProof.UnitaryBundleLift.NormedTransportAtlas.PathChain.eval_rmul",
  "PhysProof.UnitaryBundleLift.norm_dysonSecondRev_le",
  "PhysProof.UnitaryBundleLift.norm_dysonSecond_le",
  "PhysProof.UnitaryBundleLift.norm_transport_sub_one_le'",
  "PhysProof.UnitaryBundleLift.prodErr_le_of_le",
  "PhysProof.UnitaryBundleLift.prodErr_le_of_le'",
  "PhysProof.UnitaryBundleLift.squareBound_le",
  "PhysProof.UnitaryBundleLift.transport_const_eq_exp",
  "PhysProof.WilsonBlockResampling.integrable_balanceIntegrand",
  "PhysProof.WilsonCovarianceComparison.abs_covarianceIntegrand_le",
  "PhysProof.WilsonStrongCouplingDecay.four_prefactor_le",
  "PhysProof.WilsonStrongCouplingDecayGeneral.small_coupling_half_of_le_threshold",
  "PhysProof.WilsonStrongCouplingDecayGeneral.small_coupling_of_lt_threshold",
  "PhysProof.antiSelfDual_is_yangMills",
  "PhysProof.bianchi_identity",
  "PhysProof.bisectNth_converges_to_ith_of_sturm_enum",
  "PhysProof.born_rule_preserved",
  "PhysProof.card_filter_lt_mu_eq",
  "PhysProof.concentrationBadSetN_measure_bound",
  "PhysProof.connectedCorrelation_excited_subspace",
  "PhysProof.continuous_iInf_sphere_of_jointly_continuous",
  "PhysProof.continuous_iSup_sphere_of_jointly_continuous",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_K_empty",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_affine",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_affine_subcase",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_k0",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_n1",
  "PhysProof.coordPolynomialFunction_uniform_relu_approximable_zero",
  "PhysProof.coordSubalgebra_separatesPoints_of_pos",
  "PhysProof.cpt_preserves_mass_gap",
  "PhysProof.cpt_preserves_mass_gap_of_conjPVM_fixed",
  "PhysProof.cpt_preserves_mass_gap_of_pvm_commutes",
  "PhysProof.cpt_translation_inner_product",
  "PhysProof.encodeBitmap_byte0_div4_pos",
  "PhysProof.exists_yarotsky_precision",
  "PhysProof.finite_lattice_gap_decidable",
  "PhysProof.first_variation_by_parts",
  "PhysProof.first_variation_formula",
  "PhysProof.gaussian_quadForm_integral_le",
  "PhysProof.givensRotation_det",
  "PhysProof.gribov_hypothesis_is_necessary",
  "PhysProof.hamilton_eulerLagrange_equiv",
  "PhysProof.hermitian_middle_eigenvalues_sum_continuous",
  "PhysProof.highest_weight_classification",
  "PhysProof.hille_yosida_reverse",
  "PhysProof.exists_selfAdjoint_unboundedOperator",
  "PhysProof.kernel_eval_ae_zero",
  "PhysProof.lattice_massGap_pos",
  "PhysProof.logSobolev_implies_spectral_gap",
  "PhysProof.mathlib_debt_spectralMeasure_vanishes_off_spectrum",
  "PhysProof.maxwellBianchi",
  "PhysProof.multivariate_UAT_relu_mlp_certified",
  "PhysProof.multivariate_continuous_to_shallow_relu_uat_axiom",
  "PhysProof.neural_certified_gap_detection",
  "PhysProof.neural_extends_bf_gap_detection_unconditional",
  "PhysProof.polyEvalBound_pointwise",
  "PhysProof.relu_squaring_of_yarotsky_k0",
  "PhysProof.relu_squaring_of_yarotsky_k1",
  "PhysProof.rotation_symmetry_implies_angular_momentum_conservation",
  "PhysProof.scanBody_wideTape_extract",
  "PhysProof.selfDual_is_yangMills",
  "PhysProof.exists_bandGap_model_of_massGap",
  "PhysProof.spectral_gap_implies_exponential_decay",
  "PhysProof.ssh_has_band_gap",
  "PhysProof.stones_theorem_bijection_nontrivial_axiom",
  "PhysProof.superk_epi0_excludes_minimalSU5_region",
  "PhysProof.superk_nuK_excludes_minimalSU5_region",
  "PhysProof.transferMatrix_eigenvalue_gap",
  "PhysProof.transferMatrix_largestEigenvalue_pos",
  "PhysProof.transferMatrix_secondEigenvalue_pos",
  "PhysProof.truncation_eigenvalue_upper_bound",
  "PhysProof.uniformPLApprox_at_last_inner_knot",
  "PhysProof.uniformPLApprox_eq_active_sum_on_subinterval",
  "PhysProof.universal_approximation_certified_unconditional",
  "PhysProof.universal_approximation_certified_unconditional.universal_approximation_certified_unconditional_general",
  "PhysProof.wilsonAction_continuum_limit",
  "TopologicalGroup.isCartanSubalgebra_complexifiedTorusSubalgebra",
  "TrianglePattern.triangleFamily_sameRole_commonRole_heq",
  "_private.PhysProof.Algebra.LieGroup.MatrixLieGroup.0.PhysProof.SpecialUnitaryGroup.su_n_simply_connected_axiom",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.givens_mul_preserves_col0",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.psu_simple_axiom",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.so3_conjugate_to_givens12",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.so3_pi_from_half_turn",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.so_connected",
  "_private.PhysProof.Algebra.LieGroup.SOConnectivity.0.PhysProof.son_simple_axiom",
  "_private.PhysProof.Algebra.LieGroup.SpecialOrthogonalGroup.0.PhysProof.SpecialOrthogonalGroup.surj_of_trace_neg1_case11",
  "_private.PhysProof.Algebra.LieGroup.SpecialOrthogonalGroup.0.PhysProof.SpecialOrthogonalGroup.surj_of_trace_neg1_case22",
  "_private.PhysProof.Analysis.Measure.MinlosConcentration.0.PhysProof.joint_kernel_bound_finite",
  "_private.PhysProof.Analysis.Measure.MinlosConcentration.0.PhysProof.tail_bound_uniform",
  "_private.PhysProof.Analysis.Measure.MinlosSupport.0.PhysProof.cexp_neg_sq_integrable_prob'",
  "_private.PhysProof.Analysis.Measure.MinlosSupport.0.PhysProof.exp_neg_sq_integrable_prob'",
  "_private.PhysProof.Analysis.Measure.MinlosSupport.0.PhysProof.mul_exp_neg_le_one'",
  "_private.PhysProof.Analysis.PerronFrobenius.0.PhysProof.Analysis.eigenvalue_le_norm",
  "_private.PhysProof.Analysis.PerronFrobenius.0.PhysProof.Analysis.norm_sub_smul_sq_le",
  "_private.PhysProof.Foundations.ItFromBit.GapCorrectnessStructure.0.PhysProof.scanBody_prefix_step",
  "_private.PhysProof.Physics.Classical.Hamiltonian.0.PhysProof.exists_subgradient",
  "_private.PhysProof.Physics.Classical.Hamiltonian.0.PhysProof.legendreTransform_bddAbove",
  "_private.PhysProof.Physics.CondensedMatter.BandGap.0.PhysProof.ssh1_eigenvalue_ge_t",
  "_private.PhysProof.Physics.CondensedMatter.BandGap.0.PhysProof.ssh1_eigenvalue_not_in_Ioo",
  "_private.PhysProof.Physics.CondensedMatter.BandGap.0.PhysProof.ssh_entry_01",
  "_private.PhysProof.Physics.CondensedMatter.BandGap.0.PhysProof.ssh_entry_12",
  "_private.PhysProof.Physics.QFT.Axioms.PoincareGroup.0.PhysProof.orthochronous_mul",
  "_private.PhysProof.Targets.MassGapFromLattice.0.PhysProof.transferMatrix_contraction_axiom",
  "_private.PhysProof.Targets.SpectralGapUndecidability.0.PhysProof.finite_lattice_gap_decidable_axiom",
  "_private.PhysProof.ThirdParty.DeepMind.GaugePiThree.NullhomotopicSubgroup.0.Papers.arxiv_2502_16151.exists_smooth_nullhomotopy_of_collar",
  "_private.PhysProof.ThirdParty.DeepMind.PaperLib.Analysis.UnboundedOperator.SelfAdjointExtensions.0.LinearPMap.cayleyGraph_singleValued",
  "_private.PhysProof.ThirdParty.DeepMind.PaperLib.Geometry.Lorentzian.LocalConeChart.0.Lorentzian.flatCone_perturbation_bounds",
  "_private.PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumEntropy.SandwichedRenyi.0.Matrix.beigi_right_bound"
]

elab "assert_nolint_and_underscore_hyps_confined" : command =>
  Lean.Elab.Command.liftTermElabM <|
    checkNolintAndUnderscoreHypsConfined pinnedNolintDecls pinnedUnusedAnonPropHypDecls
      pinnedUnderscorePropHypDecls

end PhysProof.Linter

namespace PhysProof.Axioms

def canonShortAxiomName (n : Lean.Name) : String :=
  let u := (Lean.privateToUserName? n).getD n |>.eraseMacroScopes
  match u with
  | .str (.str _ parent) "placeholder" => s!"{parent}.placeholder"
  | .str (.str _ "IsDefEq") child => s!"IsDefEq.{child}"
  | .str _ s => s
  | _ => u.toString

def collectEnvPhysProofAxioms (env : Lean.Environment) : Array (Lean.Name × String) := Id.run do
  let env := env.setExporting false
  let mut acc : Array (Lean.Name × String) := #[]
  for (name, cinfo) in env.checked.get.constants do
    if let .axiomInfo _ := cinfo then
      if !PhysProof.NativeCount.isGeneratedNativeAxiom env name then
        if PhysProof.ProjectScope.isPhysProofModuleDecl env name then
          let u := (Lean.privateToUserName? name).getD name
          acc := acc.push (u, canonShortAxiomName name)
  return acc

def collectEnvPhysProofAxiomsM : Lean.CoreM (Array (Lean.Name × String)) := do
  let env ← Lean.getEnv
  if !env.header.isModule then
    return collectEnvPhysProofAxioms env
  let mut acc : Array (Lean.Name × String) := #[]
  let mut seen : Lean.NameSet := {}
  for idx in [:env.header.moduleNames.size] do
    if env.header.moduleNames[idx]!.getRoot == `PhysProof then
      for cinfo in env.header.moduleData[idx]!.constants do
        if let .axiomInfo _ := cinfo then
          let name := cinfo.name
          if !seen.contains name && !PhysProof.NativeCount.isGeneratedNativeAxiom env name then
            let axs ← Lean.collectAxioms name
            if axs.contains name then
              seen := seen.insert name
              let u := (Lean.privateToUserName? name).getD name
              acc := acc.push (u, canonShortAxiomName name)
  for (name, cinfo) in env.constants.map₂ do
    if let .axiomInfo _ := cinfo then
      if !seen.contains name && !PhysProof.NativeCount.isGeneratedNativeAxiom env name then
        if PhysProof.ProjectScope.isPhysProofModuleDecl env name then
          let axs ← Lean.collectAxioms name
          if axs.contains name then
            seen := seen.insert name
            let u := (Lean.privateToUserName? name).getD name
            acc := acc.push (u, canonShortAxiomName name)
  return acc

elab "assert_imported_axioms_in_live_inventory" : command => do
  let envAxioms ← Lean.Elab.Command.liftCoreM collectEnvPhysProofAxiomsM
  let retiredAll := retiredMathlibDebtItems ++ retiredFrontierResearchItems
  let mut retiredFound : Array String := #[]
  let mut unlistedInEnv : Array String := #[]
  for (fullName, shortName) in envAxioms do
    if retiredAll.contains shortName then
      retiredFound := retiredFound.push s!"{shortName} ({fullName})"
    if !allLiveAxiomItems.contains shortName then
      unlistedInEnv := unlistedInEnv.push s!"{shortName} ({fullName})"
  unless retiredFound.isEmpty do
    Lean.throwError
      m!"assert_imported_axioms_in_live_inventory failed: retired axiom(s) still declared as \
       `axiom` in environment: {retiredFound.toList}"
  unless unlistedInEnv.isEmpty do
    Lean.throwError
      m!"assert_imported_axioms_in_live_inventory failed: `PhysProof.*` axiom(s) in \
       environment missing from `allLiveAxiomItems`: {unlistedInEnv.toList}"

private def verifyFullLiveAxiomInventorySync : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  if env.header.isModule then
    Lean.throwError
      "verifyFullLiveAxiomInventorySync failed: cannot run inside a `module` file without \
       private visibility"
  let envAxioms := collectEnvPhysProofAxioms env
  let envShorts := envAxioms.map Prod.snd
  let retiredAll := retiredMathlibDebtItems ++ retiredFrontierResearchItems
  let mut retiredFound : Array String := #[]
  let mut missingFromInventory : Array String := #[]
  for (fullName, shortName) in envAxioms do
    if retiredAll.contains shortName then
      retiredFound := retiredFound.push s!"{shortName} ({fullName})"
    if !allLiveAxiomItems.contains shortName then
      missingFromInventory := missingFromInventory.push s!"{shortName} ({fullName})"
  let staleDebt := activeMathlibDebtItems.filter fun s => !envShorts.contains s
  let staleFrontier := activeFrontierResearchItems.filter fun s => !envShorts.contains s
  let staleUnlisted := unlistedLiveAxiomItems.filter fun s => !envShorts.contains s
  let mut dupEnv : Array String := #[]
  let sortedEnv := envShorts.qsort (· < ·)
  for i in [:sortedEnv.size] do
    if i + 1 < sortedEnv.size && sortedEnv[i]! == sortedEnv[i + 1]! then
      dupEnv := dupEnv.push sortedEnv[i]!
  unless retiredFound.isEmpty do
    Lean.throwError
      m!"LiveAxiomInventory sync failed: retired entry/entries still declared as `axiom`: \
       {retiredFound.toList}"
  unless missingFromInventory.isEmpty do
    Lean.throwError
      m!"LiveAxiomInventory sync failed: environment `PhysProof.*` axiom(s) missing from \
       `allLiveAxiomItems`: {missingFromInventory.toList}"
  unless staleDebt.isEmpty && staleFrontier.isEmpty && staleUnlisted.isEmpty do
    Lean.throwError
      m!"LiveAxiomInventory sync failed: inventory entries not found as live `axiom`s in \
       environment — activeMathlibDebtItems: {staleDebt}, \
       activeFrontierResearchItems: {staleFrontier}, \
       unlistedLiveAxiomItems: {staleUnlisted}"
  unless dupEnv.isEmpty && envAxioms.size == allLiveAxiomItems.length do
    Lean.throwError
      m!"LiveAxiomInventory sync failed: expected {allLiveAxiomItems.length} distinct \
       `PhysProof.*` axioms, found {envAxioms.size} (duplicates: {dupEnv.toList})"

elab "assert_live_axiom_inventory_matches_env" : command =>
  verifyFullLiveAxiomInventorySync

elab "assert_live_axiom_inventory_synced" : command =>
  verifyFullLiveAxiomInventorySync

def collectEnvVendoredAxioms (env : Lean.Environment) : Array String := Id.run do
  let env := env.setExporting false
  let mut acc : Array String := #[]
  for (name, cinfo) in env.checked.get.constants do
    if let .axiomInfo _ := cinfo then
      if !PhysProof.NativeCount.isGeneratedNativeAxiom env name then
        if PhysProof.ProjectScope.isVendoredModuleDecl env name then
          acc := acc.push ((Lean.privateToUserName? name).getD name).toString
  return acc.qsort (· < ·)

def collectEnvVendoredAxiomsM : Lean.CoreM (Array String) := do
  let env ← Lean.getEnv
  if !env.header.isModule then
    return collectEnvVendoredAxioms env
  let mut acc : Array String := #[]
  let mut seen : Lean.NameSet := {}
  for idx in [:env.header.moduleNames.size] do
    if PhysProof.ProjectScope.vendoredModuleRoots.contains env.header.moduleNames[idx]!.getRoot then
      for cinfo in env.header.moduleData[idx]!.constants do
        if let .axiomInfo _ := cinfo then
          let name := cinfo.name
          if !seen.contains name && !PhysProof.NativeCount.isGeneratedNativeAxiom env name then
            let axs ← Lean.collectAxioms name
            if axs.contains name then
              seen := seen.insert name
              acc := acc.push ((Lean.privateToUserName? name).getD name).toString
  return acc.qsort (· < ·)

elab "assert_vendored_axiom_inventory_matches_env" : command => do
  let found ← Lean.Elab.Command.liftCoreM collectEnvVendoredAxiomsM
  let unlisted := found.filter fun s => !vendoredLiveAxiomItems.contains s
  let stale := vendoredLiveAxiomItems.filter fun s => !found.contains s
  unless unlisted.isEmpty do
    Lean.throwError
      m!"assert_vendored_axiom_inventory_matches_env failed: vendored axiom(s) missing from \
       `vendoredLiveAxiomItems`: {unlisted.toList}"
  unless stale.isEmpty do
    Lean.throwError
      m!"assert_vendored_axiom_inventory_matches_env failed: `vendoredLiveAxiomItems` lists \
       name(s) that are not axioms of a vendored module in this environment: {stale}"

private partial def constReachesSorryKenv (findConst : Lean.Name → Option Lean.ConstantInfo)
    (c : Lean.Name) : StateM (Std.HashMap Lean.Name Bool) Bool := do
  if c == ``sorryAx then
    return true
  if let some b := (← get)[c]? then
    return b
  modify (·.insert c false)
  let r ←
    match findConst c with
    | none => pure false
    | some ci =>
      let v? := ci.value? (allowOpaque := true)
      if ci.type.hasSorry || (v?.map (·.hasSorry)).getD false then
        pure true
      else
        let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
        used.anyM (constReachesSorryKenv findConst)
  modify (·.insert c r)
  return r

private def constantInfoReachesSorryKenv (findConst : Lean.Name → Option Lean.ConstantInfo)
    (ci : Lean.ConstantInfo) : StateM (Std.HashMap Lean.Name Bool) Bool := do
  if ci.name == ``sorryAx then
    return true
  let v? := ci.value? (allowOpaque := true)
  if ci.type.hasSorry || (v?.map (·.hasSorry)).getD false then
    return true
  let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
  used.anyM (constReachesSorryKenv findConst)

private def checkVendoredRootZeroSorry (root : Lean.Name) (cmdName label : String) :
    Lean.Elab.Command.CommandElabM Unit := do
  let origEnv ← Lean.getEnv
  if origEnv.header.isModule then
    let mut badDecls : Array String := #[]
    for idx in [:origEnv.header.moduleNames.size] do
      if origEnv.header.moduleNames[idx]!.getRoot == root then
        let mdata := origEnv.header.moduleData[idx]!
        for ci in mdata.constants do
          let axs ← Lean.Elab.Command.liftCoreM <| Lean.collectAxioms ci.name
          for a in axs do
            if a == ``sorryAx then
              badDecls := badDecls.push s!"{ci.name} (uses sorryAx)"
            else if !PhysProof.ProjectScope.standardAxioms.contains a then
              badDecls := badDecls.push s!"{ci.name} (uses non-standard axiom {a})"
    unless badDecls.isEmpty do
      let sorted := badDecls.qsort (· < ·)
      Lean.throwError
        m!"{cmdName} failed (module collectAxioms audit): `{root}` ({label}) must remain 0-sorry \
         and 0-custom-axiom, found: {sorted.toList}"
    return
  let env := origEnv.setExporting false
  let kenv := env.checked.get
  let targetMods := env.header.moduleNames.map (fun m => m.getRoot == root)
  let mainInRoot := env.header.mainModule.getRoot == root
  let sorryDecls : Array Lean.Name := Id.run <|
    (StateT.run' (s := ({} : Std.HashMap Lean.Name Bool)) do
      let mut sorrySet : Lean.NameSet := {}
      let mut out : Array Lean.Name := #[]
      for (name, ci) in kenv.constants do
        let inRoot :=
          match env.getModuleIdxFor? name with
          | some idx => targetMods[idx.toNat]?.getD false
          | none => mainInRoot
        if inRoot then
          if ← constReachesSorryKenv kenv.find? name then
            if !sorrySet.contains name then
              sorrySet := sorrySet.insert name
              out := out.push name
          else if ← constantInfoReachesSorryKenv kenv.find? ci then
            if !sorrySet.contains name then
              sorrySet := sorrySet.insert name
              out := out.push name
      for idx in [:env.header.moduleNames.size] do
        if targetMods[idx]! then
          let mdata := env.header.moduleData[idx]!
          for ci in mdata.constants do
            let alreadyCovered :=
              match env.getModuleIdxFor? ci.name with
              | some ownerIdx => ownerIdx.toNat == idx && (kenv.find? ci.name).isSome
              | none => false
            if !alreadyCovered then
              if ← constantInfoReachesSorryKenv kenv.find? ci then
                if !sorrySet.contains ci.name then
                  sorrySet := sorrySet.insert ci.name
                  out := out.push ci.name
      return out)
  unless sorryDecls.isEmpty do
    let sorted := sorryDecls.qsort (fun a b => a.toString < b.toString)
    Lean.throwError
      m!"{cmdName} failed: `{root}` ({label}) must remain 0-sorry, found: {sorted.toList}"

elab "assert_vendored_elliptic_pde_zero_sorry" : command =>
  checkVendoredRootZeroSorry `EllipticPdes "assert_vendored_elliptic_pde_zero_sorry"
    "`vendor/elliptic-pde/`"

elab "assert_vendored_openai_pi_exponent_zero_sorry" : command =>
  checkVendoredRootZeroSorry `OAI "assert_vendored_openai_pi_exponent_zero_sorry"
    "`vendor/openai-pi-exponent/`, `vendor/openai-math/`"

elab "assert_vendored_reconstruction_zero_sorry" : command => do
  checkVendoredRootZeroSorry `OSReconstruction "assert_vendored_reconstruction_zero_sorry"
    "`vendor/os-reconstruction/`"
  for root in [`GaussianField, `GeneralResults, `HeatKernel, `Lattice, `Nuclear, `SchwartzNuclear,
      `SmoothCircle] do
    checkVendoredRootZeroSorry root "assert_vendored_reconstruction_zero_sorry"
      "`vendor/gaussian-field/`"

def pinnedNativeAxiomCounts : Array (Lean.Name × Nat) := #[]

private def isBvDecideNativeAxiom (n : Lean.Name) : Bool :=
  match n.components.reverse with
  | _ :: tactic :: native :: _ => native == `_native && tactic == `bv_decide
  | _ => false

private def isGeneratedNativeAxiomShape (env : Lean.Environment) (n : Lean.Name)
    (ci : Lean.ConstantInfo) : Bool :=
  match ci with
  | .axiomInfo _ =>
    PhysProof.NativeCount.isGeneratedNativeAxiom env n ||
      match n.components.reverse with
      | ax :: tactic :: native :: _ =>
        native == `_native && PhysProof.NativeCount.isAxSuffix ax &&
          (tactic == `native_decide || tactic == `decide || tactic == `bv_decide)
      | _ => false
  | _ => false

private def directCompilerTrustConsts : List Lean.Name :=
  [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

private def exprUsesDirectCompilerTrust (e : Lean.Expr) : Bool :=
  e.getUsedConstants.any fun c => directCompilerTrustConsts.contains c

private partial def constReachesDirectTrustKenv
    (findConst : Lean.Name → Option Lean.ConstantInfo) (c : Lean.Name) :
    StateM (Std.HashMap Lean.Name Bool) Bool := do
  if directCompilerTrustConsts.contains c then
    return true
  if let some b := (← get)[c]? then
    return b
  modify (·.insert c false)
  let r ←
    match findConst c with
    | none => pure false
    | some ci =>
      let v? := ci.value? (allowOpaque := true)
      if exprUsesDirectCompilerTrust ci.type ||
          (v?.map exprUsesDirectCompilerTrust).getD false then
        pure true
      else
        let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
        used.anyM (constReachesDirectTrustKenv findConst)
  modify (·.insert c r)
  return r

private def constantInfoReachesDirectTrustKenv
    (findConst : Lean.Name → Option Lean.ConstantInfo)
    (ci : Lean.ConstantInfo) : StateM (Std.HashMap Lean.Name Bool) Bool := do
  if directCompilerTrustConsts.contains ci.name then
    return true
  let v? := ci.value? (allowOpaque := true)
  if exprUsesDirectCompilerTrust ci.type ||
      (v?.map exprUsesDirectCompilerTrust).getD false then
    return true
  let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
  used.anyM (constReachesDirectTrustKenv findConst)

private structure NativeAxiomScan where
  nativeByMod : Std.HashMap Lean.Name Nat := {}
  nativeTotal : Nat := 0
  bvNativeFound : Array Lean.Name := #[]
  directTrustFound : Array Lean.Name := #[]

private def scanProjectNativeAxioms (env : Lean.Environment) : NativeAxiomScan := Id.run <|
  (StateT.run' (s := ({} : Std.HashMap Lean.Name Bool)) do
    let env := env.setExporting false
    let kenv := env.checked.get
    let mut nativeByMod : Std.HashMap Lean.Name Nat := {}
    let mut nativeTotal : Nat := 0
    let mut bvNativeFound : Array Lean.Name := #[]
    let mut directTrustFound : Array Lean.Name := #[]
    let mut seen : Lean.NameSet := {}
    for (n, ci) in kenv.constants do
      let modName :=
        match env.getModuleIdxFor? n with
        | some idx => env.header.moduleNames[idx.toNat]!
        | none => env.header.mainModule
      if PhysProof.ProjectScope.projectModuleRoots.contains modName.getRoot then
        seen := seen.insert n
        if ← constReachesDirectTrustKenv kenv.find? n then
          directTrustFound := directTrustFound.push n
        if isGeneratedNativeAxiomShape env n ci then
          nativeTotal := nativeTotal + 1
          nativeByMod := nativeByMod.insert modName ((nativeByMod[modName]?.getD 0) + 1)
          if isBvDecideNativeAxiom n then
            bvNativeFound := bvNativeFound.push n
    for idx in [:env.header.moduleNames.size] do
      let modName := env.header.moduleNames[idx]!
      if PhysProof.ProjectScope.projectModuleRoots.contains modName.getRoot then
        let mdata := env.header.moduleData[idx]!
        for ci in mdata.constants do
          let alreadyCovered :=
            seen.contains ci.name &&
              match env.getModuleIdxFor? ci.name with
              | some ownerIdx => ownerIdx.toNat == idx
              | none => false
          if !alreadyCovered then
            if ← constantInfoReachesDirectTrustKenv kenv.find? ci then
              directTrustFound := directTrustFound.push ci.name
            if isGeneratedNativeAxiomShape env ci.name ci then
              nativeTotal := nativeTotal + 1
              nativeByMod := nativeByMod.insert modName ((nativeByMod[modName]?.getD 0) + 1)
              if isBvDecideNativeAxiom ci.name then
                bvNativeFound := bvNativeFound.push ci.name
    return { nativeByMod, nativeTotal, bvNativeFound, directTrustFound })

elab "assert_native_axioms_confined" : command => do
  let env ← Lean.getEnv
  if env.header.isModule then
    Lean.throwError
      "assert_native_axioms_confined failed: cannot run inside a `module` file without \
       private visibility"
  let scan := scanProjectNativeAxioms env
  unless scan.bvNativeFound.isEmpty do
    Lean.throwError
      m!"assert_native_axioms_confined failed: forbidden `bv_decide` native axiom(s) found: \
       {scan.bvNativeFound.toList}"
  unless scan.directTrustFound.isEmpty do
    Lean.throwError
      m!"assert_native_axioms_confined failed: forbidden direct compiler-trust constant \
       reference (`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`) in: \
       {scan.directTrustFound.toList}"
  let foundPairs := scan.nativeByMod.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let pinnedPairs := pinnedNativeAxiomCounts.qsort (fun a b => a.1.toString < b.1.toString)
  let pinnedTotal := pinnedPairs.foldl (fun acc p => acc + p.2) 0
  unless foundPairs == pinnedPairs && scan.nativeTotal == pinnedTotal do
    Lean.throwError
      m!"assert_native_axioms_confined failed: generated native axioms \
       (total={scan.nativeTotal}, pinned={pinnedTotal}) drifted — found: {foundPairs.toList}; \
       pinned: {pinnedPairs.toList}"

elab "assert_shard_zero_native_axioms" : command => do
  let env ← Lean.getEnv
  if env.header.isModule then
    let mut bad : Array String := #[]
    for idx in [:env.header.moduleNames.size] do
      if PhysProof.ProjectScope.projectModuleRoots.contains
          env.header.moduleNames[idx]!.getRoot then
        let mdata := env.header.moduleData[idx]!
        for ci in mdata.constants do
          let axs ← Lean.Elab.Command.liftCoreM <| Lean.collectAxioms ci.name
          for a in axs do
            if directCompilerTrustConsts.contains a || isBvDecideNativeAxiom a ||
                PhysProof.NativeCount.isGeneratedNativeAxiom env a ||
                a.components.any (· == `_native) then
              bad := bad.push s!"{ci.name} -> {a}"
    for (n, _) in env.constants.map₂ do
      let axs ← Lean.Elab.Command.liftCoreM <| Lean.collectAxioms n
      for a in axs do
        if directCompilerTrustConsts.contains a || isBvDecideNativeAxiom a ||
            PhysProof.NativeCount.isGeneratedNativeAxiom env a ||
            a.components.any (· == `_native) then
          bad := bad.push s!"{n} -> {a}"
    unless bad.isEmpty do
      Lean.throwError
        m!"assert_shard_zero_native_axioms failed (module collectAxioms audit): forbidden native \
         or compiler-trust axiom(s) found: {bad.toList}"
    return
  let scan := scanProjectNativeAxioms env
  unless scan.bvNativeFound.isEmpty do
    Lean.throwError
      m!"assert_shard_zero_native_axioms failed: forbidden `bv_decide` native axiom(s) found: \
       {scan.bvNativeFound.toList}"
  unless scan.directTrustFound.isEmpty do
    Lean.throwError
      m!"assert_shard_zero_native_axioms failed: forbidden direct compiler-trust constant \
       reference (`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`) in: \
       {scan.directTrustFound.toList}"
  unless scan.nativeTotal == 0 do
    let foundPairs := scan.nativeByMod.toArray.qsort (fun a b => a.1.toString < b.1.toString)
    Lean.throwError
      m!"assert_shard_zero_native_axioms failed: sharded verification root must have 0 \
       generated native axioms, found {scan.nativeTotal} across: {foundPairs.toList}"

private def shardIsStaticAnonBinder (bn : Lean.Name) : Bool :=
  bn.isAnonymous || bn.hasMacroScopes

private partial def shardHasCandUnderscoreOrAnon (e : Lean.Expr) : Bool :=
  match e.consumeMData with
  | .forallE bn _ body bi =>
    let clean := bn.eraseMacroScopes
    let isCand := bi.isExplicit && (
      (!bn.hasMacroScopes && !clean.isAnonymous && clean.toString.startsWith "_") ||
      shardIsStaticAnonBinder bn
    )
    isCand || shardHasCandUnderscoreOrAnon body
  | .letE _ _ _ body _ => shardHasCandUnderscoreOrAnon body
  | _ => false

private def shardHeadForallBinders (ty : Lean.Expr) (n : Nat) :
    Array (Lean.Name × Lean.BinderInfo) := Id.run do
  let mut acc : Array (Lean.Name × Lean.BinderInfo) := #[]
  let mut e := ty
  for _ in [:n] do
    match e.consumeMData with
    | .forallE bn _ body bi =>
      acc := acc.push (bn, bi)
      e := body
    | _ => break
  return acc

private partial def shardLambdaBoundedTelescopePastLets {α : Type} (e : Lean.Expr) (n : Nat)
    (acc : Array Lean.Expr) (k : Array Lean.Expr → Lean.Expr → Lean.Meta.MetaM α) :
    Lean.Meta.MetaM α := do
  if n == 0 then
    k acc e
  else
    match e.consumeMData with
    | .lam bn ty body bi =>
      Lean.Meta.withLocalDecl bn bi ty fun fvar =>
        shardLambdaBoundedTelescopePastLets (body.instantiate1 fvar) (n - 1) (acc.push fvar) k
    | .letE bn ty val body nonDep =>
      Lean.Meta.withLetDecl bn ty val (nondep := nonDep) fun fvar =>
        shardLambdaBoundedTelescopePastLets (body.instantiate1 fvar) n acc fun xs inner =>
          k xs (Lean.Expr.letE bn ty val (inner.abstract #[fvar]) nonDep)
    | _ =>
      k acc e

private def checkShardNolintAndUnderscoreHypsConfined : Lean.Meta.MetaM Unit := do
  let env ← Lean.getEnv
  let mut nolints : Array (String × Array String) := #[]
  let mut cands : Array (Lean.Name × Lean.TheoremVal) := #[]
  let mut stubCands : Array (Lean.Name × Lean.Expr) := #[]
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if modName.getRoot == `PhysProof then
      let mdata := env.header.moduleData[idx]!
      for ci in mdata.constants do
        let n := ci.name
        if let some arr := Batteries.Linter.nolintAttr.getParam? env n then
          if !arr.isEmpty then
            nolints := nolints.push (n.toString, (arr.map Lean.Name.toString).qsort (· < ·))
        if let .thmInfo val := ci then
          if shardHasCandUnderscoreOrAnon val.type then
            cands := cands.push (n, val)
        else if env.header.isModule then
          if let .axiomInfo val := ci then
            if shardHasCandUnderscoreOrAnon val.type then
              stubCands := stubCands.push (n, val.type)
  for (n, ci) in env.constants.map₂ do
    if let some arr := Batteries.Linter.nolintAttr.getParam? env n then
      if !arr.isEmpty then
        nolints := nolints.push (n.toString, (arr.map Lean.Name.toString).qsort (· < ·))
    if let .thmInfo val := ci then
      if shardHasCandUnderscoreOrAnon val.type then
        cands := cands.push (n, val)
  let mut forbiddenNolints : Array String := #[]
  for (ns, ls) in nolints do
    if ls.contains "unusedPhysicsHyp" || ls.contains "universeBumpWitness" ||
        ls.contains "tierZeroHygiene" || ls.contains "unusedPhysicsDataBinder" ||
        ls.contains "partialDomainJunk" || ls.contains "opaquePropField" then
      forbiddenNolints := forbiddenNolints.push s!"{ns} -> {ls}"
  unless forbiddenNolints.isEmpty do
    Lean.throwError "assert_shard_nolint_and_underscore_hyps_confined failed: forbidden @[nolint] \
      on unusedPhysicsHyp/universeBumpWitness/tierZeroHygiene/unusedPhysicsDataBinder/\
      partialDomainJunk/opaquePropField: {forbiddenNolints.toList}"
  let sortedPinnedNolints :=
    (PhysProof.Linter.pinnedNolintDecls.map fun (ns, ls) => (ns, ls.qsort (· < ·)))
  let unpinnedNolints :=
    (nolints.filter fun p => !sortedPinnedNolints.contains p).qsort (fun a b => a.1 < b.1)
  unless unpinnedNolints.isEmpty do
    Lean.throwError "assert_shard_nolint_and_underscore_hyps_confined failed: unpinned @[nolint] \
      declaration(s): {unpinnedNolints.toList}"
  let mut underscoreFound : Array String := #[]
  let mut anonUnusedFound : Array String := #[]
  for (n, val) in cands do
    if ← Batteries.Linter.isAutoDecl n then continue
    if val.value.hasSorry then continue
    let k := val.type.getNumHeadForalls
    let tyBinders := shardHeadForallBinders val.type k
    let (hasU, hasA) ← Lean.Meta.forallBoundedTelescope val.type (some k) fun xs _ => do
      let mut uFound := false
      let mut aFound := false
      for i in [:xs.size] do
        let (bn, bi) := tyBinders[i]!
        if bi.isExplicit then
          let d ← xs[i]!.fvarId!.getDecl
          let clean := bn.eraseMacroScopes
          if !bn.hasMacroScopes && !clean.isAnonymous && clean.toString.startsWith "_" then
            if ← Lean.Meta.isProp d.type then uFound := true
          else if shardIsStaticAnonBinder bn then
            if ← Lean.Meta.isProp d.type then aFound := true
      return (uFound, aFound)
    if hasU then underscoreFound := underscoreFound.push n.toString
    if hasA then
      let isUnusedA ← shardLambdaBoundedTelescopePastLets val.value k #[] fun xs body => do
        let concl ← Lean.Meta.instantiateForall val.type xs
        for i in [:xs.size] do
          let (bn, bi) := tyBinders[i]!
          if bi.isExplicit && shardIsStaticAnonBinder bn then
            let x := xs[i]!
            let d ← x.fvarId!.getDecl
            if ← Lean.Meta.isProp d.type then
              let usedInBody :=
                PhysProof.Linter.usedEssentially body x.fvarId! ||
                PhysProof.Linter.usedEssentially concl x.fvarId!
              let mut usedInLater := false
              for j in [i + 1 : xs.size] do
                let ld ← xs[j]!.fvarId!.getDecl
                if PhysProof.Linter.usedEssentially ld.type x.fvarId! then
                  usedInLater := true
              if !usedInBody && !usedInLater then
                return true
        return false
      if isUnusedA then anonUnusedFound := anonUnusedFound.push n.toString
  for (n, ty) in stubCands do
    if ← Batteries.Linter.isAutoDecl n then continue
    if !(← Lean.Meta.isProp ty) then continue
    let k := ty.getNumHeadForalls
    let tyBinders := shardHeadForallBinders ty k
    let hasU ← Lean.Meta.forallBoundedTelescope ty (some k) fun xs _ => do
      let mut uFound := false
      for i in [:xs.size] do
        let (bn, bi) := tyBinders[i]!
        if bi.isExplicit then
          let d ← xs[i]!.fvarId!.getDecl
          let clean := bn.eraseMacroScopes
          if !bn.hasMacroScopes && !clean.isAnonymous && clean.toString.startsWith "_" then
            if ← Lean.Meta.isProp d.type then uFound := true
      return uFound
    if hasU then underscoreFound := underscoreFound.push n.toString
  let pinnedUnder := PhysProof.Linter.pinnedUnderscorePropHypDecls
  let unpinnedUnder := (underscoreFound.filter fun s => !pinnedUnder.contains s).qsort (· < ·)
  unless unpinnedUnder.isEmpty do
    Lean.throwError
      "assert_shard_nolint_and_underscore_hyps_confined failed: unpinned `_`-prefixed \
       explicit Prop hypothesis declaration(s): {unpinnedUnder.toList}"
  let pinnedAnon := PhysProof.Linter.pinnedUnusedAnonPropHypDecls
  let unpinnedAnon := (anonUnusedFound.filter fun s => !pinnedAnon.contains s).qsort (· < ·)
  unless unpinnedAnon.isEmpty do
    Lean.throwError
      "assert_shard_nolint_and_underscore_hyps_confined failed: unpinned unused static \
       anonymous `(_ : P)` declaration(s): {unpinnedAnon.toList}"

elab "assert_shard_nolint_and_underscore_hyps_confined" : command =>
  Lean.Elab.Command.liftTermElabM checkShardNolintAndUnderscoreHypsConfined

end PhysProof.Axioms
end

namespace PhysProof.Axioms

assert_imported_axioms_in_live_inventory

end PhysProof.Axioms
