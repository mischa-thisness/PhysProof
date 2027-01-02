import PhysProof.All

/-! Root Verification Gates — Compile-time soundness, axiom, linter, premise, and registry completeness gates. -/

set_option linter.style.longLine false

assert_const_cooccurrence_confined PhysProof.HorizontalLiftExistsClaim
  PhysProof.HorizontalLiftUniqueClaim to
  PhysProof.HorizontalLiftChoice.live_pair_unsat
  PhysProof.HorizontalLiftChoice.live_unique_refutes_exists
assert_sorry_def_carriers_confined to
assert_sorry_thm_carriers_confined to
  PhysProof.GridAreaLaw.uniform_area_law_unconditional

assert_axiom_retired
  "PhysProof.ProjectionValuedMeasure.weighted_stepFun_L2_convergence"
assert_axiom_retired
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"

assert_axiom_carriers_confined
  PhysProof.constructive_yang_mills_existence_axiom to
  PhysProof.constructive_yang_mills_existence_axiom
  PhysProof.yang_mills_existence_and_mass_gap_of_axiom
  PhysProof.mass_gap_universality_unconditional
  PhysProof.grand_unified_bootstrap_unconditional
  PhysProof.grand_unified_proof_spin10_unconditional
  PhysProof.su5_embedding_anomaly_stabilizer_with_mass_gap_axiom

assert_axiom_retired "PhysProof.os_reconstruction_family_axiom"
assert_axiom_retired "PhysProof.Metatheory.typeCheck_sound"
assert_axiom_retired "PhysProof.Metatheory.SheafOfSorries.correspondence_falsifier_specified_to_H1"
assert_axiom_retired "PhysProof.Metatheory.SheafOfSorries.correspondence_falsifier_axiom_discharged_to_H2"
assert_axiom_retired "PhysProof.wightman_forward_tube_analyticity_axiom"
assert_axiom_retired "PhysProof.wightman_reconstruction_antiunitary_axiom"

assert_axiom_carriers_confined
  PhysProof.RiemannHypothesis.riemann_hypothesis_axiom to
  PhysProof.RiemannHypothesis.riemann_hypothesis_axiom
  PhysProof.RiemannHypothesis.berry_keating_operator_existence_axiom
  PhysProof.RiemannHypothesis.berryKeatingOperatorExistenceProperty
assert_axiom_carriers_confined
  PhysProof.RiemannHypothesis.MontgomeryPairCorrelationHolds.placeholder to
  PhysProof.RiemannHypothesis.MontgomeryPairCorrelationHolds.placeholder
  PhysProof.RiemannHypothesis.montgomeryPairCorrelation
assert_axiom_carriers_confined
  PhysProof.RiemannHypothesis.ConnesTraceFormulaHolds.placeholder to
  PhysProof.RiemannHypothesis.ConnesTraceFormulaHolds.placeholder
  PhysProof.RiemannHypothesis.connesTraceFormula

assert_axiom_retired "PhysProof.cubitt_perez_wolf_encoding"
assert_axiom_retired "PhysProof.cubitt_perez_wolf_encoding_computable"
assert_axiom_retired "PhysProof.cubitt_perez_wolf_encoding_halting"
assert_pure_kernel PhysProof.cubitt_perez_wolf_encoding
assert_pure_kernel PhysProof.cubitt_perez_wolf_encoding_computable
assert_pure_kernel PhysProof.cubitt_perez_wolf_encoding_halting
assert_pure_kernel PhysProof.cubittPerezWolfEncodingProperty
assert_pure_kernel PhysProof.spectral_gap_halting_reduction_unconditional
assert_pure_kernel PhysProof.gadgetDesc_hasSpectralGap_iff
assert_pure_kernel PhysProof.gadgetDesc_isGapless_iff
assert_pure_kernel PhysProof.cubitt_perez_wolf_encoding_isFrustrationFree
assert_pure_kernel PhysProof.cubitt_perez_wolf_encoding_isGapless
assert_pure_kernel PhysProof.cubitt_perez_wolf_encoding_gap_ge
assert_pure_kernel PhysProof.gapped_or_gapless_undecidable
assert_pure_kernel PhysProof.exists_gapped_not_certified
assert_pure_kernel PhysProof.SpectralGap.tiles_iff_halts

assert_axiom_retired "PhysProof.UnboundedOperator.nelson_analytic_vector_ess_self_adjoint_axiom"
assert_pure_kernel PhysProof.UnboundedOperator.nelson_analytic_vector_ess_self_adjoint_axiom
assert_pure_kernel PhysProof.UnboundedOperator.NelsonRoute.nelson_from_route
assert_pure_kernel PhysProof.UnboundedOperator.diagOp_isEssSelfAdjoint
assert_pure_kernel PhysProof.UnboundedOperator.numberOperator_isEssSelfAdjoint

assert_pure_kernel PhysProof.dirichlet_mode_quantized
assert_pure_kernel PhysProof.dirichlet_mode_wavenumber_ge
assert_pure_kernel PhysProof.QuantumDarwinism.energy_floor_diag
assert_pure_kernel PhysProof.QuantumDarwinism.energyExp_diagonal
assert_pure_kernel PhysProof.QuantumDarwinism.hBek_dualRail
assert_pure_kernel PhysProof.QuantumDarwinism.hBek_dualRail_casimir
assert_pure_kernel PhysProof.QuantumDarwinism.hBek_singleRail_uniform_casimir
assert_pure_kernel PhysProof.QuantumDarwinism.hBek_singleRail
assert_pure_kernel PhysProof.QuantumDarwinism.hBek_singleRail_gibbs
assert_pure_kernel PhysProof.QuantumDarwinism.dualRail_objectivity
assert_pure_kernel PhysProof.QuantumDarwinism.dualRail_objectivity_record
assert_pure_kernel PhysProof.QuantumDarwinism.singleRail_objectivity
assert_pure_kernel PhysProof.QuantumDarwinism.singleRail_objectivity_uniform
assert_pure_kernel PhysProof.QuantumDarwinism.singleRail_objectivity_corrected
assert_pure_kernel PhysProof.QuantumDarwinism.singleRail_dilute_breaks
assert_pure_kernel PhysProof.QuantumDarwinism.dualRail_dilute_holds
assert_pure_kernel PhysProof.QuantumDarwinism.dualRail_leak_breaks
assert_pure_kernel PhysProof.QuantumDarwinism.singleRail_leak_breaks
assert_pure_kernel PhysProof.QuantumDarwinism.dualRail_geometry_not_binding
assert_pure_kernel PhysProof.QuantumDarwinism.singleRail_uniform_geometry_not_binding
assert_pure_kernel PhysProof.QuantumDarwinism.singleRail_hBek_all_iff_regime

assert_pure_kernel PhysProof.BorelPVM.integralBoundedB_eq_offDiagOpB
assert_pure_kernel PhysProof.BorelPVM.offDiagOpB_tendsto_strong
assert_pure_kernel PhysProof.BorelPVM.unbOperatorB
assert_pure_kernel PhysProof.BorelPVM.inner_unbOpB
assert_pure_kernel PhysProof.BorelPVM.spectral_theoremB_operator
assert_pure_kernel PhysProof.BorelPVM.unbOperatorB_isSelfAdjoint
assert_pure_kernel PhysProof.BorelPVM.spectral_correspondenceB
assert_pure_kernel PhysProof.ProjectionValuedMeasure.pvmUnbOperator_eq_unbOperatorB
assert_pure_kernel PhysProof.ProjectionValuedMeasure.pvmUnbOperator_isSelfAdjoint
assert_pure_kernel PhysProof.ProjectionValuedMeasure.clampedIntegralUnbounded_eq_pvmUnbOperator
assert_pure_kernel PhysProof.pvmRepresentsC_iff_pvmRepresentsBorel
assert_pure_kernel PhysProof.SpectralMeasure.toBorelPVM_eq_lift
assert_pure_kernel PhysProof.SpectralMeasure.ofBorelCalculus
assert_pure_kernel PhysProof.pvmUnbFunctionalCalculus_eq_lift
assert_pure_kernel PhysProof.diagOpMax_eq_unbOperatorB

assert_axiom_retired "PhysProof.mathlib_debt_spectralMeasure_vanishes_off_spectrum"
assert_pure_kernel PhysProof.mathlib_debt_spectralMeasure_vanishes_off_spectrum
assert_pure_kernel PhysProof.BorelPVM.exists_band_proj_zero_of_mem_resolventSet
assert_pure_kernel PhysProof.BorelPVM.proj_Ioo_eq_zero_of_forall_mem_resolventSet
assert_pure_kernel PhysProof.UnboundedOperator.norm_le_of_mem_resolventSet
assert_pure_kernel PhysProof.bit_implies_it_unconditional
assert_pure_kernel PhysProof.eq_unbOperatorB_of_spectralMeasure
assert_pure_kernel PhysProof.diagGapOperator_eq_unbOperatorB
assert_pure_kernel PhysProof.diagOnBasis_eq_offDiagOpB
assert_pure_kernel PhysProof.BorelPVM.unbOperatorB_eq_ofContinuousLinearMap
assert_pure_kernel PhysProof.ProjectionValuedMeasure.pvmUnbOperator_eq_ofContinuousLinearMap
assert_pure_kernel PhysProof.BorelPVM.stepApprox_eq_offDiagOpB
assert_pure_kernel PhysProof.BorelPVM.cfcApply_eq_offDiagOpB_spectralBorelPVM
assert_pure_kernel PhysProof.spectralUnitaryOp_eq_pvmBorelOp
assert_pure_kernel PhysProof.BorelPVM.unbOperatorB_dirac_iIdℂ_not_selfAdjoint
assert_pure_kernel PhysProof.BorelPVM.inner_unbOpB_y_arbitrary_false
assert_pure_kernel PhysProof.BorelPVM.representsBW_iff_dom_tie
assert_pure_kernel PhysProof.tfc_eq_symTrunc
assert_pure_kernel PhysProof.truncFun_eq_symTrunc
assert_pure_kernel PhysProof.BoundedTransformLift.resolvent_eq_offDiagOpB_of_representsBW
assert_pure_kernel PhysProof.BoundedTransformLift.boundedTransformClm_eq_offDiagOpB

assert_pure_kernel PhysProof.BorelPVM.mem_resolventSet_of_proj_Ioo_eq_zero
assert_pure_kernel PhysProof.BorelPVM.mem_spectrum_unbOperatorB_idℂ_iff
assert_pure_kernel PhysProof.BorelPVM.offDiagOpB_unbOpB
assert_pure_kernel PhysProof.BorelPVM.unbOpB_offDiagOpB
assert_pure_kernel PhysProof.spectralMeasure_supportsSpectrum
assert_pure_kernel PhysProof.spectralMeasureB_supportsSpectrumB
assert_pure_kernel PhysProof.bit_implies_it_of_uniform_gap
assert_pure_kernel PhysProof.it_from_bit_bridge_unconditional
assert_pure_kernel PhysProof.it_from_bit_bridgeB_unconditional
assert_pure_kernel PhysProof.spectralMeasureB_vanishes_off_spectrum
assert_pure_kernel PhysProof.numberOperatorMax_spectralMeasure_vanishes_Ioo_zero_one

assert_axiom_retired "PhysProof.stones_theorem_bijection_nontrivial_axiom"
assert_pure_kernel PhysProof.stones_theorem_bijection_nontrivial_axiom
assert_pure_kernel PhysProof.stones_theorem_unconditional
assert_pure_kernel PhysProof.stonesEquivB
assert_pure_kernel PhysProof.BorelPVM.stoneGroupB
assert_pure_kernel PhysProof.BorelPVM.generator_stoneGroupB
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.eq_of_generator_eq
assert_pure_kernel PhysProof.spectralUnitaryGroup_eq_stoneUnitaryB

assert_pure_kernel PhysProof.BorelPVM.eq_unbOperatorB_of_representsBW
assert_pure_kernel PhysProof.BorelPVM.norm_unbOpB_sq
assert_pure_kernel PhysProof.BorelPVM.idOp_eq_unbOperatorB_dirac_one
assert_pure_kernel PhysProof.BorelPVM.idOp_ne_unbOperatorB_dirac_neg
assert_pure_kernel PhysProof.integrable_sq_of_bddAbove_clampIntegrals
assert_pure_kernel PhysProof.SpectralMeasure.representsBW_toBorelPVM
assert_pure_kernel PhysProof.SpectralMeasure.representsBorel_of_structure
assert_pure_kernel PhysProof.diagOpMax_representsBW
assert_pure_kernel PhysProof.diag_representsBW
assert_pure_kernel PhysProof.BorelPVM.local_proj_zero_of_resolvent
assert_pure_kernel PhysProof.SpectralMeasure.proj_eq_zero_of_off_spectrum
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.generator_injective
assert_pure_kernel PhysProof.BorelPVM.norm_offDiagOpB_sub_unbOpB_sq
assert_pure_kernel PhysProof.BorelPVM.offDiagOpB_tendsto_unbOpB_of_L2
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.hasDerivAt_apply
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.hasDerivAt_apply_generator
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.exists_generator_domain_eq_and_ne
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.exists_full_domain_nonzero_generator
assert_pure_kernel PhysProof.BorelPVM.unitaryGroup
assert_pure_kernel PhysProof.BorelPVM.unitaryGroup_generator
assert_pure_kernel PhysProof.BorelPVM.mem_unitaryGroup_generator_domain
assert_pure_kernel PhysProof.UnboundedOperator.IsSelfAdjoint.eq_of_symmetric_extension
assert_pure_kernel PhysProof.stones_theorem_forward_nativeBorel
assert_pure_kernel PhysProof.BorelPVM.expOp_eq_stoneOpB
assert_pure_kernel PhysProof.BorelPVM.unitaryGroup_eq_stoneGroupB

assert_axiom_retired "PhysProof.gaugeElement_inv_continuous_axiom"
assert_pure_kernel PhysProof.GaugeTransformation.continuous_gaugeElement_inv_smul
assert_pure_kernel PhysProof.GaugeTransformation.inv'
assert_pure_kernel PhysProof.instGroupGaugeTransformation
assert_pure_kernel PhysProof.hasContinuousDivision_of_local_coords
assert_pure_kernel PhysProof.gaugeElement_inv_continuous_hypothesis_yields_false
assert_pure_kernel PhysProof.division_hypothesis_is_necessary
assert_pure_kernel PhysProof.GaugeInvRefutation.principalBundleEquiv
assert_pure_kernel PhysProof.GaugeInvRefutation.cexGauge
assert_pure_kernel PhysProof.GaugeInvRefutation.rmul_doubling_not_continuous
assert_pure_kernel PhysProof.GaugeInvRefutation.cexBundle_not_hasContinuousDivision

assert_pure_kernel PhysProof.massShellRestrictionFn_timeTranslation
assert_pure_kernel PhysProof.massShellRestriction_nonzero
assert_pure_kernel PhysProof.FreeScalarSignDefect.fwdShellFn_timeShift
assert_pure_kernel PhysProof.FreeScalarSignDefect.L2_quot_tendsto
assert_pure_kernel PhysProof.FreeScalarSignDefect.massShellRestrictionFn_not_forwardPhase
assert_pure_kernel PhysProof.FreeScalarSignDefect.fwdShellFn_eq_conj
assert_pure_kernel PhysProof.FreeScalarSignDefect.pre_s919_free_scalar_axioms_inconsistent
assert_pure_kernel PhysProof.FreeScalarSignDefect.repaired_oneParticle_energy_ge

assert_axiom_retired "PhysProof.transferMatrix_contraction_axiom"
assert_pure_kernel PhysProof.transferMatrix_contraction
assert_pure_kernel PhysProof.transferMatrix_bounded
assert_pure_kernel PhysProof.transferMatrix_eigenvalue_le_one
assert_pure_kernel PhysProof.normalizedHaar_univ
assert_pure_kernel PhysProof.InformationThermodynamics.piHbarHalfJouleSeconds_eq_planck_div_four
assert_pure_kernel PhysProof.InformationThermodynamics.piHbarHalfJouleSeconds_le_planck_div_four
assert_axiom_retired "PhysProof.RiemannHypothesis.berry_keating_operator_existence_axiom"
assert_pure_kernel PhysProof.RiemannHypothesis.exists_operator_with_zetaZero_eigenvalues
assert_pure_kernel PhysProof.RiemannHypothesis.berryKeatingOperatorExistenceProperty_iff_riemannHypothesis
assert_axiom_retired "PhysProof.cameron_martin_withDensity_axiom"
assert_pure_kernel PhysProof.cameron_martin
assert_pure_kernel PhysProof.cameron_martin_withDensity
assert_axiom_retired "PhysProof.freeScalarField_separable_axiom"
assert_axiom_retired "PhysProof.freeScalarField_jointSpectralMeasure_axiom"
assert_axiom_retired "PhysProof.freeScalarField_spectralCondition_axiom"
assert_pure_kernel PhysProof.OneParticleSpace.separableSpace

assert_axiom_retired "PhysProof.bosonGramPerm_cons_laplace"
assert_axiom_retired "PhysProof.fermionDualMapExt"
assert_axiom_retired "PhysProof.fermionDualMapExt_ιMulti"
assert_axiom_retired "PhysProof.fermionDualMapExt_add"
assert_axiom_retired "PhysProof.fermionDualMapExt_smul"
assert_pure_kernel PhysProof.permSum_cons_laplace
assert_pure_kernel PhysProof.BoseFockSpace.ccr
assert_pure_kernel PhysProof.BoseFockSpace.creation_adjoint
assert_pure_kernel PhysProof.FermiFockSpace.car
assert_pure_kernel PhysProof.FermiFockSpace.pauli_exclusion
assert_axiom_retired "PhysProof.QuantumDarwinism.strongSubadditivity_axiom"
assert_pure_kernel PhysProof.QuantumDarwinism.strongSubadditivity_axiom
assert_pure_kernel PhysProof.QuantumDarwinism.strongSubadditivity
assert_pure_kernel PhysProof.QuantumDarwinism.toMState
assert_pure_kernel PhysProof.QuantumDarwinism.vonNeumannEntropy_eq_Sᵥₙ
assert_pure_kernel PhysProof.QuantumDarwinism.toMState_traceRight
assert_pure_kernel PhysProof.QuantumDarwinism.toMState_traceLeft
assert_pure_kernel PhysProof.QuantumDarwinism.toMState_BC
assert_axiom_retired "PhysProof.hermitian_eigenvalues₀_continuous"
assert_pure_kernel PhysProof.hermitian_eigenvalues₀_continuous
assert_pure_kernel PhysProof.WeylPerturbation.weyl
assert_pure_kernel PhysProof.continuous_gapExtendedScalar
assert_pure_kernel PhysProof.continuous_gapExtended
assert_pure_kernel PhysProof.spectralGapMatrix_continuous_unconditional
assert_pure_kernel PhysProof.continuous_gapExtendedScalar_unconditional
assert_pure_kernel PhysProof.continuous_gapExtended_unconditional
assert_axiom_retired "PhysProof.multivariate_continuous_to_shallow_relu_uat_axiom"
assert_pure_kernel PhysProof.multivariate_continuous_to_shallow_relu_uat_axiom
assert_pure_kernel PhysProof.ShallowRelu.approx_of_continuous
assert_pure_kernel PhysProof.coordPolynomialFunction_uniform_relu_approximable
assert_pure_kernel PhysProof.multivariate_UAT_relu_mlp_certified
assert_pure_kernel PhysProof.universal_approximation_certified_unconditional
assert_pure_kernel PhysProof.neural_extends_bf_gap_detection_unconditional
assert_axiom_retired "PhysProof.CybenkoLemma1.relu_discriminatory_axiom"
assert_pure_kernel PhysProof.CybenkoLemma1.relu_discriminatory_axiom
assert_pure_kernel PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace
assert_axiom_retired "PhysProof.instT2SpaceG₂"
assert_axiom_retired "PhysProof.instT2SpaceE₈"

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene opaquePropField in PhysProof

/--
error: -- Found 4 errors in 96198 declarations (plus 86436 automatically generated ones) in PhysProof with 1 linters

/- The `unusedPhysicsHyp` linter reports:
UNUSED EXPLICIT PROP HYPOTHESES FOUND IN COMPLETED THEOREMS. Verify that the conclusion was not discharged via a degenerate witness ignoring domain assumptions (cf. Stacks Tag 0780), or prefix intentionally unused hypotheses with `_`.
This linter can be disabled with `@[nolint unusedPhysicsHyp]`. -/
-- PhysProof.Foundations.QuantumDarwinism.Envariance
#check @PhysProof.QuantumDarwinism.born_rule_from_envariance /- completed theorem does not use explicit Prop hypothesis/hypotheses: `hd`, `hprob_nonneg`, `henv_axiom` -/

-- PhysProof.Geometry.FiberBundle.Curvature
#check @PhysProof.CurvatureForm.is_horizontal /- completed theorem does not use explicit Prop hypothesis/hypotheses: `hv` -/

-- PhysProof.Targets.DigitalPhysicsBootstrap
#check PhysProof.verified_digital_physics_bootstrap /- completed theorem does not use explicit Prop hypothesis/hypotheses: `h_sound` -/

-- PhysProof.ThirdParty.DeepMind.PaperLib.Topology.LocallyCompactGroupLie.Basic
#check @TopologicalGroup.contMDiff_openSubgroup_subtypeVal /- completed theorem does not use explicit Prop hypothesis/hypotheses: `hG` -/
-/
#guard_msgs (whitespace := lax) in
#lint only unusedPhysicsHyp in PhysProof

/--
error: -- Found 25 errors in 96198 declarations (plus 86436 automatically generated ones) in PhysProof with 1 linters

/- The `unusedPhysicsDataBinder` linter reports:
UNUSED EXPLICIT DATA/TYPE BINDERS FOUND. Bind physical objects genuinely into the specification or remove the vacuous parameter.
This linter can be disabled with `@[nolint unusedPhysicsDataBinder]`. -/
-- PhysProof.Analysis.Measure.MinlosConcentration
#check @PhysProof.kernel_eval_ae_zero /- explicit non-Prop data/type binder(s) never used in body or conclusion: `p` -/

-- PhysProof.Analysis.Measure.MinlosProjection
#check @PhysProof.extensionFun /- explicit non-Prop data/type binder(s) never used in body or conclusion: `p` -/

-- PhysProof.Analysis.SpectralGap.CorrelationDecay
#check @PhysProof.spectral_gap_implies_exponential_decay /- explicit non-Prop data/type binder(s) never used in body or conclusion: `E` -/

-- PhysProof.Analysis.UnboundedOperator.PVMIntegration
#check @PhysProof.ProjectionValuedMeasure.pvmIntegralMap /- explicit non-Prop data/type binder(s) never used in body or conclusion: `C` -/
#check @PhysProof.ProjectionValuedMeasure.cauchySeq_stepApprox_fixed /- explicit non-Prop data/type binder(s) never used in body or conclusion: `C` -/

-- PhysProof.Foundations.Metatheory.GapAudit.AwarenessGaps
#check PhysProof.GapAudit.boxological_alignment_not_verification_holds /- explicit non-Prop data/type binder(s) never used in body or conclusion: `P` -/
#check PhysProof.GapAudit.vagueness_ontological_gap_holds /- explicit non-Prop data/type binder(s) never used in body or conclusion: `bench` -/
#check PhysProof.GapAudit.single_channel_report_independence_gap_holds /- explicit non-Prop data/type binder(s) never used in body or conclusion: `ε` -/
#check PhysProof.GapAudit.first_person_voice_tension_holds /- explicit non-Prop data/type binder(s) never used in body or conclusion: `ε` -/

-- PhysProof.Foundations.Metatheory.GapAudit.MetatheoryGaps
#check PhysProof.GapAudit.expert_talk_gate_has_no_verifier_holds /- explicit non-Prop data/type binder(s) never used in body or conclusion: `verified` -/
#check PhysProof.GapAudit.values_codification_meets_is_ought_holds /- explicit non-Prop data/type binder(s) never used in body or conclusion: `describes` -/
#check PhysProof.GapAudit.deploy_tools_not_minds_is_ought_holds /- explicit non-Prop data/type binder(s) never used in body or conclusion: `verified` -/

-- PhysProof.Geometry.FiberBundle.AssociatedBundle
#check @PhysProof.CovariantDerivativeAssoc /- explicit non-Prop data/type binder(s) never used in body or conclusion: `PB` -/

-- PhysProof.Geometry.FiberBundle.Curvature
#check @PhysProof.covariantExteriorDerivative /- explicit non-Prop data/type binder(s) never used in body or conclusion: `PB` -/
#check @PhysProof.yangMillsActionBundle /- explicit non-Prop data/type binder(s) never used in body or conclusion: `PB` -/

-- PhysProof.Geometry.FiberBundle.HolonomyIdentification
#check @PhysProof.UnitaryBundleLift.Identification.expCurve_coeff✝ /- explicit non-Prop data/type binder(s) never used in body or conclusion: `t` -/

-- PhysProof.Geometry.FiberBundle.HorizontalLiftGap
#check PhysProof.HorizontalLiftGap.zeroAssignment_isWitness /- explicit non-Prop data/type binder(s) never used in body or conclusion: `P`, `p`, `t` -/

-- PhysProof.Physics.Classical.YangMillsClassical
#check PhysProof.ymLieAlgebra /- explicit non-Prop data/type binder(s) never used in body or conclusion: `G` -/
#check @PhysProof.fieldStrength_gauge_covariant /- explicit non-Prop data/type binder(s) never used in body or conclusion: `killingForm` -/

-- PhysProof.Physics.QFT.Axioms.HaagKastler
#check @PhysProof.borchers_wightman_hk_net /- explicit non-Prop data/type binder(s) never used in body or conclusion: `qft` -/

-- PhysProof.Physics.QFT.Constructive.ThermodynamicLimit
#check PhysProof.Constructive.schwinger_limit /- explicit non-Prop data/type binder(s) never used in body or conclusion: `m`, `C` -/

-- PhysProof.Physics.QFT.HKClustering.FredenhagenNet
#check PhysProof.FredenhagenNet.collar_empty /- explicit non-Prop data/type binder(s) never used in body or conclusion: `r` -/

-- PhysProof.Physics.Quantum.SchrodingerEquation
#check PhysProof.integral_norm_sq_eq_one_of_hasDerivAt_zero /- explicit non-Prop data/type binder(s) never used in body or conclusion: `m`, `V` -/

-- PhysProof.QuantumInfo.HermitianMat
#check @HermitianMat.conjLinear /- explicit non-Prop data/type binder(s) never used in body or conclusion: `𝕜` -/

-- PhysProof.Targets.MassGapFromOS
#check PhysProof.YMConfigSpace /- explicit non-Prop data/type binder(s) never used in body or conclusion: `G` -/
-/
#guard_msgs (whitespace := lax) in
#lint only unusedPhysicsDataBinder in PhysProof

assert_partial_domain_junk "div" : ∀ z : Complex, 1 / (1 + z ^ 2) = z
assert_partial_domain_junk "div" : ∀ s : Complex, 1 / (1 + 2 ^ s) = s
assert_partial_domain_junk "div" : ∀ x : Real, x ≠ 0 → 1 / x ^ ((1:Real) / 2) = x
assert_partial_domain_junk "inv" : ∀ x : Real, x⁻¹ = x
assert_partial_domain_junk "inv" : ∀ a b : Real, a * b⁻¹ = a
assert_partial_domain_junk "Real.log" : ∀ l : List Real, l.map Real.log = l
assert_partial_domain_junk "div" : ∀ (K : Type) [Field K] (u v : K), u / v = u
assert_partial_domain_junk "div" : ∀ (K : Type) [Field K] (u : K), u / 2 = u
assert_partial_domain_junk "Real.log" : ∀ x : Real, (fun t : Real => Real.log t = t) x
assert_partial_domain_junk "Real.log" : ∀ x : Real, 0 ≤ x → Real.log x = x
assert_partial_domain_junk "Real.log" : ∀ x : Real, -1 < x → Real.log x = x
assert_partial_domain_junk "Real.log" : ∀ x : Real, x ∈ Set.Icc (0:Real) 1 → Real.log x = x
assert_partial_domain_junk "Real.log" : ∀ x : Real, x ∈ Set.Iio (0:Real) → Real.log x = x
assert_partial_domain_junk "Real.sqrt" : ∀ x : Real, Real.sqrt (x ^ 3) = x
assert_partial_domain_junk "div" : ∀ x y : Real, x < y → 1 / (x + y) = x
assert_partial_domain_junk "Real.log" : ∀ x y : Real, x < y → y < x → Real.log x = x
assert_partial_domain_junk "div" : ∀ n k : Nat, k ≠ 0 → (1:Real) / ((k / n : Nat) : Real) = 1
assert_partial_domain_junk : ∀ x : Real, 0 < x → Real.log x = x
assert_partial_domain_junk : ∀ x : Real, 1 / (1 + x ^ 2) = x
assert_partial_domain_junk : ∀ x : Real, 1 / (1 + x * x) = x
assert_partial_domain_junk : ∀ x : Real, Real.sqrt |x| = x
assert_partial_domain_junk : ∀ x : Real, x ∈ Set.Ioi (0:Real) → Real.log x = x
assert_partial_domain_junk : ∀ x : Real, x ∈ Set.Ioo (0:Real) 1 → Real.log x = x
assert_partial_domain_junk : ∀ x : Real, x ∈ Set.Icc (1:Real) 2 → Real.log x = x
assert_partial_domain_junk : ∀ x : Real, (if 0 < x then Real.log x else 0) = x
assert_partial_domain_junk : ∀ x : Real, (if x ≤ 0 then 0 else Real.log x) = x
assert_partial_domain_junk : ∀ (x : Real) (n : Nat), x / ((n : Real) + 1) = x
assert_partial_domain_junk : ∀ n : Nat, Real.sqrt (n : Real) = 0
assert_partial_domain_junk : ∀ n : Nat, 0 < n → (1:Real) / n = 0
assert_partial_domain_junk : ∀ n : Nat, [NeZero n] → (n:Real)⁻¹ = 0
assert_partial_domain_junk : ∀ x : Real, x / 0.5 = x
assert_partial_domain_junk : ∀ x : Real, 1 < x → Real.log x = x
assert_partial_domain_junk : ∀ x y : Real, 0 < x → x < y → Real.log y = x
assert_partial_domain_junk : ∀ x : Real, Real.log x = x ∧ 0 < x
assert_partial_domain_junk : ∀ x y : Real, x < y → 1 / (y - x) = x
assert_partial_domain_junk : ∀ x y : Real, x ≠ y → (x - y)⁻¹ = x
assert_partial_domain_junk : ∀ x : Real, x ≠ 0 → 1 / x ^ 2 = x
assert_partial_domain_junk : ∀ x : Real, 0 < x → 1 / x ^ ((1:Real) / 2) = x
assert_partial_domain_junk : ∀ z : Complex, z / (2 * (Real.pi : Complex)) = z
assert_partial_domain_junk : ∀ (K : Type) [Field K] (u v : K), v ≠ 0 → u / v = u
assert_partial_domain_junk : ∀ (G : Type) [Group G] (u v : G), u / v = u * v⁻¹

/--
info: partialDomainJunk: total=3291 noTP=2804 Nat.sub=249 div=1817 inv=403 Real.sqrt=211 Real.log=801
-/
#guard_msgs (whitespace := lax) in
#ratchet_partial_domain_junk "pins/partial_domain_junk.txt"

/--
info: simp_and_instances: userSimpAll=3910 userSimpNoTP=1378 simpAll=6007 scopedSimp=34 mathlibInstAll=602 mathlibInstNoTP=368 scopedInst=126
-/
#guard_msgs (whitespace := lax) in
#ratchet_simp_and_mathlib_instances

assert_axiom_retired "PhysProof.spectralPVM_exists_axiom"

assert_axiom_retired "PhysProof.freeScalarField_locality_axiom"
assert_axiom_retired "PhysProof.Pregeometry.MyrheimMeyer2dHolds.placeholder"
assert_axiom_retired "PhysProof.Spin10SpinorAnomalyFreeHolds.placeholder"

assert_axiom_retired "PhysProof.clebschGordan_equivariant_iso_inhabited_axiom"
assert_axiom_retired "PhysProof.baez_huerta_commutative_axiom"
assert_axiom_retired "PhysProof.inclSU5_Spin10"
assert_axiom_retired "PhysProof.inclPS_Spin10"

assert_axiom_retired "PhysProof.Metatheory.IsDefEq"
assert_axiom_retired "PhysProof.Metatheory.IsDefEq.closedN'"
assert_axiom_retired "PhysProof.Metatheory.IsDefEq.weakN"
assert_axiom_retired "PhysProof.Metatheory.IsDefEq.isType"
assert_axiom_retired "PhysProof.Metatheory.IsDefEq.uniq"
assert_axiom_retired "PhysProof.Metatheory.Lean4LeanAdapter.closedN'_through_adapter"
assert_axiom_retired "PhysProof.Metatheory.Lean4LeanAdapter.weakN_through_adapter"
assert_axiom_retired "PhysProof.Metatheory.Lean4LeanAdapter.isType_through_adapter"
assert_axiom_retired "PhysProof.Metatheory.Lean4LeanAdapter.uniq_through_adapter"
assert_pure_kernel PhysProof.Metatheory.IsDefEq.closedN'
assert_pure_kernel PhysProof.Metatheory.IsDefEq.weakN
assert_pure_kernel PhysProof.Metatheory.IsDefEq.isType
assert_pure_kernel PhysProof.Metatheory.not_uniq_without_wellFormed_ctx
assert_pure_kernel PhysProof.Metatheory.IsDefEq.uniq_of_uniqueTypingConjecture
assert_pure_kernel PhysProof.GraphModel.sound
assert_pure_kernel PhysProof.GraphModel.Declared.sortDefEqInv
assert_pure_kernel PhysProof.GraphModel.Declared.sortForallEDefEqInv
assert_pure_kernel PhysProof.GraphModel.ordered_not_uniqueTyping
assert_pure_kernel PhysProof.GraphModel.ordered_not_forallEDefEqInv
assert_pure_kernel PhysProof.GraphModel.not_uniq_through_adapter
assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.closedN'_through_adapter
assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.weakN_through_adapter
assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.isType_through_adapter
assert_pure_kernel PhysProof.ThirdParty.DeepMind.Chaitin.chaitin_internal
assert_pure_kernel PhysProof.ThirdParty.DeepMind.Chaitin.chaitin_unprovable
assert_pure_kernel PhysProof.ThirdParty.DeepMind.Chaitin.second_incompleteness
assert_pure_kernel PhysProof.ThirdParty.DeepMind.Chaitin.not_thm_con

assert_axiom_retired "sandwichedRenyiEntropy_DPI_ax"
assert_pure_kernel sandwichedRenyiEntropy_DPI
assert_pure_kernel sandwichedRenyiEntropy_DPI_ax
assert_pure_kernel qRelativeEnt_joint_convexity
assert_pure_kernel MatrixMap.exists_kraus

assert_axiom_retired "PhysProof.CompactSimpleLieGroup.KillingFormNegativeDefinite.placeholder"
assert_axiom_retired "PhysProof.LieGroupRepIsSmooth.placeholder"
assert_axiom_retired "PhysProof.Constructive.WilsonActionClassicalLimitHolds.placeholder"
assert_pure_kernel PhysProof.anomaly_cancels_su5
assert_pure_kernel PhysProof.gravitational_anomaly_cancels
assert_pure_kernel PhysProof.CompactSimpleLieGroup.KillingFormNegativeDefinite.placeholder
assert_pure_kernel PhysProof.CompactSimpleLieGroup.killingForm_negative_definite
assert_pure_kernel PhysProof.CompactSimpleLieGroup.killingForm_negative_definite_su2_nonvacuous
assert_pure_kernel PhysProof.LieGroupRepIsSmooth.placeholder
assert_pure_kernel PhysProof.lieGroupRepIsSmooth_circle_nonvacuous
assert_pure_kernel PhysProof.Constructive.WilsonActionClassicalLimitHolds.placeholder
assert_pure_kernel PhysProof.Constructive.wilsonAction_classical_limit
assert_pure_kernel PhysProof.Constructive.wilsonAction_classical_limit_su2_nonvacuous

assert_axiom_retired "PhysProof.Pregeometry.IsPerfectHaPPY.placeholder"
assert_axiom_retired "PhysProof.QuantumDarwinism.strong_qd_implies_approx_sbs"
assert_axiom_retired "PhysProof.ConstructorTheory.ConstructorRetainsAbility.placeholder"
assert_pure_kernel PhysProof.CyclicUniverse.psi_periodic
assert_pure_kernel PhysProof.CyclicUniverse.no_period_of_irrational
assert_pure_kernel PhysProof.RiemannHypothesis.berryKeating_dilation_essentiallySelfAdjoint
assert_pure_kernel PhysProof.RiemannHypothesis.berryKeating_dilation_mellin_unitary
assert_pure_kernel PhysProof.RiemannHypothesis.benderBrodyMuller_noGo
assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.pointSpectrum_dilationClosure
assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.pointSpectrum_freeBbmRealization
assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.purePointSubspace_dilationClosure
assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.isPurelyAbsolutelyContinuousOn_dilationClosure
assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.not_isStrictHermiteBiehler_deBrangesXiCandidate
assert_pure_kernel PhysProof.Pregeometry.IsPerfectHaPPY.qubit_six_leg
assert_pure_kernel PhysProof.Pregeometry.happyFiveQubitCode
assert_pure_kernel PhysProof.Pregeometry.no_su2_invariant_perfect_qubit_code

assert_axiom_retired "PhysProof.LCQFT.HasCauchySurfaceP.placeholder"
assert_pure_kernel PhysProof.LCQFT.globallyHyperbolicMetrics_split
assert_pure_kernel PhysProof.LCQFT.SmoothGlobHypSpacetime.exists_smooth_cauchy_splitting
assert_pure_kernel PhysProof.LCQFT.SmoothGlobHypSpacetime.cauchy_surfaces_diffeomorphic
assert_pure_kernel PhysProof.ClusterExpansion.dobrushin_sokal_convergence
assert_pure_kernel PhysProof.ClusterExpansion.partition_eq_exp_mayer_series
assert_pure_kernel PhysProof.ClusterExpansion.gruber_kunz_polymer_convergence
assert_pure_kernel PhysProof.Constructive.quantum_spin_thermodynamicLimit_exponential_clustering
assert_pure_kernel PhysProof.Constructive.quantum_spin_thermodynamicLimit_kms
assert_pure_kernel PhysProof.concrete_infiniteDim_latticeNet
assert_pure_kernel PhysProof.dhr_cocycle_cstar_equivalence
assert_pure_kernel PhysProof.dhr_finiteStatistics_rigid_conjugates
assert_pure_kernel PhysProof.su2_pi_three_iso_int
assert_pure_kernel PhysProof.su2_physical_gauge_quotient
assert_pure_kernel PhysProof.smooth_principalConnection_affine_space
assert_pure_kernel PhysProof.smooth_su2_nonFlat_curvature_ne_zero
assert_pure_kernel
  PhysProof.ConstructorTheory.ProcessTheory.not_isPossibleTask_finiteReversible_bitReset
assert_pure_kernel
  PhysProof.ConstructorTheory.ProcessTheory.isPossibleTask_unboundedReversible_bitReset

/--
info: PhysProof.neural_extends_bf_gap_detection_unconditional: unused _hn, _hR
1 of 48 _unconditional theorems flagged
-/
#guard_msgs (whitespace := lax) in
#probe_unconditional

assert_live_axiom_inventory_matches_env
assert_vendored_axiom_inventory_matches_env
assert_vendored_elliptic_pde_zero_sorry
assert_vendored_openai_pi_exponent_zero_sorry
assert_vendored_reconstruction_zero_sorry
assert_native_axioms_confined
assert_nolint_and_underscore_hyps_confined

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure
verify_all_phys_tier_zero_axiom
assert_permanent_sorry_registry_valid
assert_omnibus_complete
assert_raw_omnibus_complete

section PriorRegimeRootGate

open Lean Meta Elab Command

private def evalPriorRegimeExpr (e : Expr) : MetaM (Option Name) := do
  let r := (← whnf e).consumeMData
  match r with
  | .const c _ =>
    if c == ``PhysProof.PriorRegime.DirectPriorFree ||
       c == ``PhysProof.PriorRegime.ConditionalBranch ||
       c == ``PhysProof.PriorRegime.GlobalFitQuarantined ||
       c == ``PhysProof.PriorRegime.HistoricalBenchQuarantined then
      return some c
    else
      return none
  | _ => return none

private def extractPriorRegimeFromInst (n : Name) (lvls : List Name) : MetaM (Option Name) := do
  let c := mkConst n (lvls.map Level.param)
  let v := (← whnf c).consumeMData
  if v.isAppOfArity ``PhysProof.PriorRegimeOf.mk 3 then
    evalPriorRegimeExpr v.getAppArgs[1]!
  else
    evalPriorRegimeExpr (Expr.proj ``PhysProof.PriorRegimeOf 0 c)

private def extractEqRhsNat? (env : Environment) (decl : Name) : Option Nat :=
  match env.find? decl with
  | some ci =>
    let ty := ci.type.consumeMData
    if ty.isAppOfArity ``Eq 3 then
      let rhs := ty.appArg!.consumeMData
      if let some n := rhs.rawNatLit? then some n
      else if rhs.isAppOfArity ``OfNat.ofNat 3 then rhs.getAppArgs[1]!.rawNatLit?
      else none
    else none
  | none => none

private def evalPriorRegimeAuditExpr (e : Expr) : MetaM (Option Name) := do
  let r := (← whnf e).consumeMData
  match r with
  | .const c _ =>
    if c == ``PhysProof.PriorRegimeAudit.ExplicitlyAudited ||
       c == ``PhysProof.PriorRegimeAudit.UnauditedLegacy then
      return some c
    else
      return none
  | _ => return none

private def validationUnauditedPriorCeiling : Nat := 137

private def bandUnauditedPriorCeiling : Nat := 37

private def madeUpMeasurements : List Name :=
  [ ``PhysProof.holevo_superluminal_claim, ``PhysProof.sub_landauer_mutant,
    ``PhysProof.z_mass_mutant, ``PhysProof.alpha_inverse_mutant,
    ``PhysProof.proton_mass_gev_mutant, ``PhysProof.electron_mass_negative,
    ``PhysProof.alpha_s_5sigma_high ]

private partial def collectValidatedPredictionEntries (env : Environment) (e : Expr)
    (visited : Std.HashSet Name) (acc : Array (Expr × Expr × Expr)) :
    Std.HashSet Name × Array (Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``PhysProof.ValidatedPrediction.mk 6 then
    let args := e.getAppArgs
    (visited, acc.push (args[0]!, args[3]!, args[5]!))
  else
    match e with
    | .const c _ =>
      if visited.contains c then
        (visited, acc)
      else
        let visited := visited.insert c
        if c.toString.startsWith "PhysProof.validationChunk" then
          match env.find? c with
          | some (.defnInfo d) => collectValidatedPredictionEntries env d.value visited acc
          | _ => (visited, acc)
        else
          (visited, acc)
    | .app f a =>
      let (visited, acc) := collectValidatedPredictionEntries env f visited acc
      collectValidatedPredictionEntries env a visited acc
    | .letE _ _ v b _ =>
      let (visited, acc) := collectValidatedPredictionEntries env v visited acc
      collectValidatedPredictionEntries env b visited acc
    | .lam _ _ b _ =>
      collectValidatedPredictionEntries env b visited acc
    | .proj _ _ s =>
      collectValidatedPredictionEntries env s visited acc
    | _ => (visited, acc)

private partial def collectBandClaimEntries (e : Expr) (acc : Array (Expr × Expr × Expr)) :
    Array (Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``PhysProof.BandClaim.mk 6 then
    let args := e.getAppArgs
    acc.push (args[0]!, args[3]!, args[5]!)
  else
    match e with
    | .app f a => collectBandClaimEntries a (collectBandClaimEntries f acc)
    | .letE _ _ v b _ => collectBandClaimEntries b (collectBandClaimEntries v acc)
    | .lam _ _ b _ => collectBandClaimEntries b acc
    | .proj _ _ s => collectBandClaimEntries s acc
    | _ => acc

private partial def collectTransitivePhysProofConsts (env : Environment) (e : Expr)
    (visited : Std.HashSet Name) : Std.HashSet Name :=
  e.getUsedConstants.foldl (init := visited) fun vis c =>
    if vis.contains c || !PhysProof.ProjectScope.isPhysProofModuleDecl env c then
      vis
    else
      let vis := vis.insert c
      match env.find? c with
      | some (.defnInfo d) => collectTransitivePhysProofConsts env d.value vis
      | _ => vis

private def checkValidationPriorRegimesClean : MetaM Unit := do
  let env ← getEnv
  let some (.defnInfo regInfo) := env.find? ``PhysProof.validationRegistry
    | throwError "assert_validation_prior_regimes_clean failed: `PhysProof.validationRegistry` not found"
  let some expectedValLen := extractEqRhsNat? env ``PhysProof.validationRegistry_length
    | throwError "assert_validation_prior_regimes_clean failed: could not read `validationRegistry_length`"
  let (_, entries) := collectValidatedPredictionEntries env regInfo.value {} #[]
  if entries.size != expectedValLen then
    throwError "assert_validation_prior_regimes_clean failed: extracted {entries.size} entries from `validationRegistry`, expected {expectedValLen}"
  let mut regimeByTarget : Std.HashMap Name (Name × Name) := {}
  let mut quarantinedCount : Nat := 0
  let mut errors : Array String := #[]
  for (n, ci) in env.constants do
    if let .defnInfo d := ci then
      if !(env.getProjectionFnInfo? n).isSome &&
          PhysProof.ProjectScope.isPhysProofModuleDecl env n &&
          (← Meta.isInstance n) then
        let ty := d.type.consumeMData
        if ty.isAppOfArity ``PhysProof.PriorRegimeOf 1 then
          let targetExpr := (← withTransparency .reducible (whnf ty.appArg!)).consumeMData
          match targetExpr with
          | .const targetName _ =>
            match ← extractPriorRegimeFromInst n d.levelParams with
            | none =>
              errors := errors.push s!"PriorRegimeOf instance `{n}` for `{targetName}` did not reduce to a concrete `PriorRegime` constructor"
            | some regCtor =>
              if regCtor == ``PhysProof.PriorRegime.GlobalFitQuarantined then
                quarantinedCount := quarantinedCount + 1
              match regimeByTarget[targetName]? with
              | none =>
                regimeByTarget := regimeByTarget.insert targetName (n, regCtor)
              | some (prevInst, prevReg) =>
                if prevReg != regCtor then
                  errors := errors.push s!"conflicting `PriorRegimeOf` instances for `{targetName}`: `{prevInst}` ({prevReg}) vs `{n}` ({regCtor})"
          | _ =>
            errors := errors.push s!"PriorRegimeOf instance `{n}` has non-constant target `{targetExpr}`"
  if quarantinedCount == 0 then
    errors := errors.push "no `GlobalFitQuarantined` `PriorRegimeOf` declarations found in `PhysProof.*`"
  let mut tpInstByExp : Std.HashMap Name Expr := {}
  let mut quarantinedMeasurements : Std.HashSet Name := {}
  for (n, ci) in env.constants do
    if let .defnInfo d := ci then
      if !(env.getProjectionFnInfo? n).isSome &&
          PhysProof.ProjectScope.isPhysProofModuleDecl env n &&
          (← Meta.isInstance n) then
        let ty := d.type.consumeMData
        if ty.isAppOfArity ``PhysProof.TestablePrediction 1 then
          let expCanon := (← withTransparency .reducible (whnf ty.appArg!)).consumeMData
          match expCanon with
          | .const expName _ =>
            let instConst := mkConst n (d.levelParams.map Level.param)
            tpInstByExp := tpInstByExp.insert expName instConst
            match regimeByTarget[expName]? with
            | some (_, instReg) =>
              if instReg == ``PhysProof.PriorRegime.GlobalFitQuarantined ||
                 instReg == ``PhysProof.PriorRegime.HistoricalBenchQuarantined then
                let instVal := (← whnf instConst).consumeMData
                let measExpr :=
                  if instVal.isAppOfArity ``PhysProof.TestablePrediction.mk 3 then
                    instVal.getAppArgs[2]!
                  else
                    Expr.proj ``PhysProof.TestablePrediction 1 instConst
                let measConsts := collectTransitivePhysProofConsts env measExpr {}
                for c in measConsts do
                  if let some cinfo := env.find? c then
                    let cty := (← withTransparency .reducible (whnf cinfo.type)).consumeMData
                    if cty.isConstOf ``PhysProof.Measurement then
                      quarantinedMeasurements := quarantinedMeasurements.insert c
            | none => pure ()
          | _ => pure ()
  if quarantinedMeasurements.isEmpty then
    errors := errors.push "extracted 0 `Measurement` constants from quarantined `TestablePrediction` instances"
  let mut valUnauditedCount : Nat := 0
  for (expExpr, regExpr, auditExpr) in entries do
    let expCanon := (← withTransparency .reducible (whnf expExpr)).consumeMData
    match expCanon with
    | .const expName _ =>
      let auditOpt ← evalPriorRegimeAuditExpr auditExpr
      match auditOpt with
      | none =>
        errors := errors.push s!"validationRegistry entry `{expName}` has non-concrete `priorRegimeAudit`"
      | some auditCtor =>
        if auditCtor == ``PhysProof.PriorRegimeAudit.UnauditedLegacy &&
           !regimeByTarget.contains expName then
          valUnauditedCount := valUnauditedCount + 1
      match ← evalPriorRegimeExpr regExpr with
      | none =>
        errors := errors.push s!"validationRegistry entry `{expName}` has non-concrete `priorRegime`"
      | some entryReg =>
        if entryReg == ``PhysProof.PriorRegime.GlobalFitQuarantined ||
           entryReg == ``PhysProof.PriorRegime.HistoricalBenchQuarantined then
          errors := errors.push s!"validationRegistry entry `{expName}` has forbidden priorRegime `{entryReg}`"
        match regimeByTarget[expName]? with
        | none => pure ()
        | some (instName, instReg) =>
          if instReg == ``PhysProof.PriorRegime.GlobalFitQuarantined ||
             instReg == ``PhysProof.PriorRegime.HistoricalBenchQuarantined then
            errors := errors.push s!"quarantined experiment `{expName}` (`{instName}` = `{instReg}`) must not appear in `validationRegistry`"
          else if instReg != entryReg then
            errors := errors.push s!"validationRegistry entry `{expName}` declares `{entryReg}` but `{instName}` declares `{instReg}`"
        if let some instConst := tpInstByExp[expName]? then
          let instConsts := collectTransitivePhysProofConsts env instConst {}
          for c in instConsts do
            if c == ``PhysProof.alpha_inverse_codata2022 ||
               c == ``PhysProof.alpha_inverse_codata2018 ||
               quarantinedMeasurements.contains c then
              errors := errors.push s!"validationRegistry entry `{expName}` transitively uses quarantined datum `{c}`"
            match regimeByTarget[c]? with
            | some (instName, instReg) =>
              if instReg == ``PhysProof.PriorRegime.GlobalFitQuarantined ||
                 instReg == ``PhysProof.PriorRegime.HistoricalBenchQuarantined then
                errors := errors.push s!"validationRegistry entry `{expName}` transitively uses quarantined target `{c}` (`{instName}` = `{instReg}`)"
              else if entryReg == ``PhysProof.PriorRegime.DirectPriorFree &&
                      instReg == ``PhysProof.PriorRegime.ConditionalBranch then
                errors := errors.push s!"validationRegistry entry `{expName}` declares `DirectPriorFree` but transitively uses `ConditionalBranch` target `{c}` (`{instName}`)"
            | none => pure ()
    | _ =>
      errors := errors.push s!"validationRegistry entry has non-constant experiment `{expCanon}`"
  if valUnauditedCount > validationUnauditedPriorCeiling then
    errors := errors.push s!"validationRegistry unaudited legacy priorRegime count ({valUnauditedCount}) exceeds downward-ratcheted ceiling ({validationUnauditedPriorCeiling})"
  let some (.defnInfo bandInfo) := env.find? ``PhysProof.bandRegistry
    | throwError "assert_validation_prior_regimes_clean failed: `PhysProof.bandRegistry` not found"
  let some expectedBandLen := extractEqRhsNat? env ``PhysProof.bandRegistry_length
    | throwError "assert_validation_prior_regimes_clean failed: could not read `bandRegistry_length`"
  let bandEntries := collectBandClaimEntries bandInfo.value #[]
  if bandEntries.size != expectedBandLen then
    errors := errors.push s!"extracted {bandEntries.size} entries from `bandRegistry`, expected {expectedBandLen}"
  let mut bandUnauditedCount : Nat := 0
  for (datumExpr, regExpr, auditExpr) in bandEntries do
    let datumCanon := (← withTransparency .reducible (whnf datumExpr)).consumeMData
    match datumCanon with
    | .const datumName _ =>
      let auditOpt ← evalPriorRegimeAuditExpr auditExpr
      match auditOpt with
      | none =>
        errors := errors.push s!"bandRegistry entry `{datumName}` has non-concrete `priorRegimeAudit`"
      | some auditCtor =>
        if auditCtor == ``PhysProof.PriorRegimeAudit.UnauditedLegacy &&
           !regimeByTarget.contains datumName then
          bandUnauditedCount := bandUnauditedCount + 1
      match ← evalPriorRegimeExpr regExpr with
      | none =>
        errors := errors.push s!"bandRegistry entry `{datumName}` has non-concrete `priorRegime`"
      | some entryReg =>
        if entryReg == ``PhysProof.PriorRegime.GlobalFitQuarantined ||
           entryReg == ``PhysProof.PriorRegime.HistoricalBenchQuarantined then
          errors := errors.push s!"bandRegistry entry `{datumName}` has forbidden priorRegime `{entryReg}`"
        match regimeByTarget[datumName]? with
        | none => pure ()
        | some (instName, instReg) =>
          if instReg == ``PhysProof.PriorRegime.GlobalFitQuarantined ||
             instReg == ``PhysProof.PriorRegime.HistoricalBenchQuarantined then
            errors := errors.push s!"quarantined bandRegistry datum `{datumName}` (`{instName}` = `{instReg}`) is forbidden"
          else if instReg != entryReg then
            errors := errors.push s!"bandRegistry entry `{datumName}` declares `{entryReg}` but `{instName}` declares `{instReg}`"
        let datumConsts := collectTransitivePhysProofConsts env datumExpr {}
        for c in datumConsts do
          if c == ``PhysProof.alpha_inverse_codata2022 ||
             c == ``PhysProof.alpha_inverse_codata2018 ||
             quarantinedMeasurements.contains c then
            errors := errors.push s!"bandRegistry entry `{datumName}` transitively uses quarantined datum `{c}`"
          match regimeByTarget[c]? with
          | some (instName, instReg) =>
            if instReg == ``PhysProof.PriorRegime.GlobalFitQuarantined ||
               instReg == ``PhysProof.PriorRegime.HistoricalBenchQuarantined then
              errors := errors.push s!"bandRegistry entry `{datumName}` transitively uses quarantined target `{c}` (`{instName}` = `{instReg}`)"
            else if entryReg == ``PhysProof.PriorRegime.DirectPriorFree &&
                    instReg == ``PhysProof.PriorRegime.ConditionalBranch then
              errors := errors.push s!"bandRegistry entry `{datumName}` declares `DirectPriorFree` but transitively uses `ConditionalBranch` target `{c}` (`{instName}`)"
          | none => pure ()
        if madeUpMeasurements.contains datumName then
          errors := errors.push s!"bandRegistry entry `{datumName}` is a value made up for a mutation test, not a measurement"
    | _ =>
      errors := errors.push s!"bandRegistry entry has non-constant datum `{datumCanon}`"
  if bandUnauditedCount > bandUnauditedPriorCeiling then
    errors := errors.push s!"bandRegistry unaudited legacy priorRegime count ({bandUnauditedCount}) exceeds downward-ratcheted ceiling ({bandUnauditedPriorCeiling})"
  let some (.defnInfo refInfo) := env.find? ``PhysProof.refutationRegistry
    | throwError "assert_validation_prior_regimes_clean failed: `PhysProof.refutationRegistry` not found"
  for c in refInfo.value.getUsedConstants do
    if madeUpMeasurements.contains c then
      errors := errors.push s!"refutationRegistry uses `{c}`, a value made up for a mutation test, not a measurement"
  unless errors.isEmpty do
    let sorted := errors.qsort (· < ·)
    throwError "assert_validation_prior_regimes_clean failed ({sorted.size} error(s)):\n  \
      {"\n  ".intercalate sorted.toList}"

elab "assert_validation_prior_regimes_clean" : command =>
  Elab.Command.liftTermElabM checkValidationPriorRegimesClean

end PriorRegimeRootGate

assert_validation_prior_regimes_clean

assert_pure_kernel PhysProof.QuantumDarwinism.FiniteQuantumPGMDecoding.pgm_error_le_holevoDeficit
open PhysProof.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation in
assert_pure_kernel strongQD_isometricSBS_approximation
assert_pure_kernel PhysProof.FreeScalarJointAnalyticity.analyticOnNhd_of_differentiableOn
assert_pure_kernel PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder
assert_pure_kernel PhysProof.FreeScalarJointAnalyticity.continuation_eqOn_of_real_open
assert_pure_kernel PhysProof.BusyBeaver.BBFuelSize_eventually_gt
assert_pure_kernel PhysProof.BusyBeaver.KcSettle_le_BBFuel_Kc
assert_pure_kernel PhysProof.BusyBeaver.bitvec_machine_reachability_lt_two_pow
assert_pure_kernel PhysProof.LandauerSiliconBridge.bitErasures_eq_card_erasedLanes
assert_pure_kernel PhysProof.LandauerSiliconBridge.register_landauer_zeroize_exact_bound
assert_pure_kernel PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound
assert_pure_kernel PhysProof.LandauerSiliconBridge.whole_register_zeroize_landauer_bound
assert_pure_kernel PhysProof.LandauerSiliconBridge.whole_register_idle_zero_heat
assert_pure_kernel PhysProof.LandauerSiliconBridge.swapBank_zeroize_byte_witness
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.otp_key_min_expected_length
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_implies_key_entropy_ge
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_zero_mutualInfo
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.otpByteSlice_key_min_expected_length
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.otpByteSlice_perfect_secrecy_zero_mutualInfo
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.wcMac61_key_min_expected_length
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.wcMac61_key_entropy_gt_121
assert_pure_kernel PhysProof.Analysis.compactSelfAdjoint_spectralDecomp
assert_pure_kernel PhysProof.InformationTheory.ItsCryptoBridge.wcMac61_distinct_tags_zero_mutualInfo
assert_pure_kernel PhysProof.BusyBeaverHardwareBridge.rtl_umode_orbit_refines_runStage3
assert_pure_kernel PhysProof.BusyBeaverHardwareBridge.stage3_umode_bitvec_reachability_horizon
assert_pure_kernel PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound
assert_pure_kernel PhysProof.BusyBeaverHardwareBridge.busy_beaver_dominates_rtl_cycle_horizon
assert_pure_kernel PhysProof.BusyBeaverHardwareBridge.busy_beaver_dominates_soc_watchdog
assert_pure_kernel PhysProof.BusyBeaverHardwareBridge.counterLoopSoc_tight_3bit_horizon
assert_pure_kernel PhysProof.source_coding_uniform3_kraft_redundancy_gt_duda2013_rans
assert_pure_kernel PhysProof.source_coding_uniform3_achieves_bracket_above_duda2013_rans
assert_pure_kernel PhysProof.source_coding_dyadic_robotNew_zero_redundancy_lt_duda2013_rans
assert_pure_kernel PhysProof.sbs_dephasingGap_mem_qdPhotonicPointerCoherenceA
assert_pure_kernel PhysProof.coherent_dephasingGap_bits_not_mem_qdPhotonicPointerCoherenceA
assert_pure_kernel PhysProof.coherent_dephasingGap_bits_not_mem_qdPhotonicPointerCoherenceB
assert_pure_kernel PhysProof.fermi_pauli_exclusion_norm_sq_mem_vip2_interval
assert_pure_kernel PhysProof.fermi_pauli_exclusion_norm_sq_eq_vip2_central
assert_pure_kernel PhysProof.canonicalSymplecticForm_nondegenerate
assert_pure_kernel PhysProof.hamiltonian_energy_conservation
assert_pure_kernel PhysProof.ibp_relu_sound
assert_pure_kernel PhysProof.ibp_affine_relu_sound
assert_pure_kernel PhysProof.Symplectic.symplecticEulerA_isSymplectic
assert_pure_kernel PhysProof.Symplectic.symplecticEulerB_isSymplectic
assert_pure_kernel PhysProof.Symplectic.stormerVerlet_isSymplectic
assert_pure_kernel PhysProof.Symplectic.stormerVerlet_contDiff_isSymplectic
assert_pure_kernel PhysProof.Symplectic.yoshida4_isSymplectic
assert_pure_kernel PhysProof.Symplectic.yoshida4_contDiff_isSymplectic
assert_pure_kernel PhysProof.Symplectic.implicitMidpoint_isSymplecticAt
assert_pure_kernel PhysProof.Symplectic.cayley_transform_isSymplectic
assert_pure_kernel PhysProof.Symplectic.verletHO_shadowHamiltonian_invariant
assert_pure_kernel PhysProof.Symplectic.verletHO_energy_bounded_all_time
assert_pure_kernel PhysProof.Symplectic.verletHO_onestep_local_error
assert_pure_kernel PhysProof.Symplectic.yoshida4HO_onestep_local_error
assert_pure_kernel PhysProof.Symplectic.explicitEulerHO_unit_energy_iterate
assert_pure_kernel PhysProof.Symplectic.explicitEulerHO_energy_unbounded
assert_pure_kernel PhysProof.Symplectic.explicitEulerHO_not_symplectic
assert_pure_kernel PhysProof.Symplectic.rk4HO_energy_step
assert_pure_kernel PhysProof.Symplectic.rk4HO_not_symplectic
assert_pure_kernel PhysProof.Symplectic.adaptiveStormerVerletHO_not_symplectic
assert_pure_kernel PhysProof.DiscreteMechanics.discreteAction_stationary_iff_DEL
assert_pure_kernel PhysProof.DiscreteMechanics.trapezoidal_DEL_eq_stormerVerlet
assert_pure_kernel PhysProof.DiscreteMechanics.discrete_noether_telescoping
assert_pure_kernel PhysProof.DiscreteMechanics.discrete_translation_momentum_conservation
assert_pure_kernel PhysProof.DiscreteMechanics.discrete_rotation_angular_momentum_conservation
assert_pure_kernel PhysProof.Symplectic.KernelClosures.stormerVerlet_symplectic_kernel
assert_pure_kernel PhysProof.Symplectic.KernelClosures.verletHO_shadow_iterate_kernel
assert_pure_kernel PhysProof.Symplectic.KernelClosures.yoshida3Stage_symplectic_kernel
assert_pure_kernel PhysProof.Symplectic.KernelClosures.cayley_midpoint_det_eq_kernel
assert_pure_kernel PhysProof.Symplectic.KernelClosures.discrete_noether_telescoping_kernel
assert_pure_kernel PhysProof.Symplectic.KernelClosures.explicitEulerHO_energy_iterate_kernel
assert_pure_kernel PhysProof.Symplectic.KernelClosures.rk4_non_symplectic_witness_kernel
assert_pure_kernel PhysProof.Symplectic.KernelClosures.adaptive_step_breaks_symplectic_kernel
assert_pure_kernel PhysProof.NeuralControl.duffingZOHStepReal_eq_stormerVerlet
assert_pure_kernel PhysProof.NeuralControl.evalMLPAff_sound
assert_pure_kernel PhysProof.NeuralControl.duffingZOHStepAff_sound
assert_pure_kernel PhysProof.NeuralControl.checkCertTree_sound
assert_pure_kernel PhysProof.NeuralControl.zoh_practical_stability
assert_pure_kernel PhysProof.NeuralControl.zoh_practical_stability_all_time
assert_pure_kernel PhysProof.NeuralControl.DuffingCert.duffingSpec_valid
assert_pure_kernel PhysProof.NeuralControl.DuffingCert.duffing_ball_trap_ok
assert_pure_kernel PhysProof.NeuralControl.DuffingCert.duffing_leaf_spot_check
assert_pure_kernel PhysProof.NeuralControl.DuffingCert.duffing_tightest_leaf_ok
assert_pure_kernel PhysProof.NeuralControl.DuffingCert.duffing_1lsb_tamper_rejected
assert_pure_kernel PhysProof.NeuralControl.DuffingCert.duffing_passive_u0_rejected
assert_pure_kernel PhysProof.NeuralControl.DuffingCert.duffing_cert_tree_ok
assert_pure_kernel PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.fastPow_eq_pow
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.fastPow2_eq_pow
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.fastPow2_exp16384_benchmark
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.DyadicLBInt.mulExact_one_right
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.DyadicLBInt.mulLB_le
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.DyadicLBInt.powLB_le
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.finiteTree_ville_bound
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.negControl_lhv_expectedWealth_le_one
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.negControl_inadmissible_bet_rejected
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.negControl_nonzero_tau_invalidates_tight_zero_tau_bet
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.negControl_outOfWindow_row_rejected
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.hensen2015_e4_certificate
assert_pure_kernel PhysProof.Validation.RawData.postHocSandbox_invalid_for_E4
assert_pure_kernel PhysProof.Validation.RawData.listNoDup_zero_one
assert_pure_kernel PhysProof.Validation.RawData.negControl_duplicate_outcomes_rejected
assert_pure_kernel PhysProof.Validation.RawData.NullOutcomeModel.ville_bound
assert_pure_kernel PhysProof.Validation.RawData.foldRealizedNullProb_mul_foldWealthExact_le
assert_pure_kernel PhysProof.Validation.RawData.negControl_fixed_null_high_factor_rejected
assert_pure_kernel PhysProof.Validation.RawData.negControl_certainty_gt_one_violates_supermartingale
assert_pure_kernel PhysProof.Validation.RawData.negControl_unnormalized_subprob_rejected
assert_pure_kernel PhysProof.Validation.RawData.negControl_zero_null_kernel_outcome_rejected
assert_pure_kernel PhysProof.Validation.RawData.negControl_inflated_block_factor_rejected
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.bundled_raw_data_rejected
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.already_released_locked_to_retrospective
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.unreleased_requires_prospective
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.offKernel_forces_e35
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.e4_implies_zero_offKernel
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.unverified_heralding_disclosed
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.all_wealthBlocks_linked
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.ville_hitting_mass_bound
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.ville_threshold_bound
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.ville_fold_horizon_bound
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.realized_path_null_prob_le_inv_thresh
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.synthetic_fixture_cannot_be_e4
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.ungrounded_null_cannot_be_e4
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.empty_doi_cannot_be_e4
assert_pure_kernel PhysProof.Validation.RawData.E4DischargeCore.wealthBlocks_nonempty
assert_pure_kernel PhysProof.Validation.RawData.sampleFoldWealthBlocks_linked
assert_pure_kernel PhysProof.Validation.RawData.sampleFoldWealthLB_sound
assert_pure_kernel PhysProof.Validation.RawData.sample_qpu_e35_locked_and_disclosed
assert_pure_kernel PhysProof.Validation.RawData.RawDataDischarge.causal_firewall_enforced
assert_pure_kernel PhysProof.Validation.RawData.RawDataDischarge.already_released_locked_to_retrospective
assert_pure_kernel PhysProof.Validation.RawData.RawDataDischarge.unreleased_requires_prospective
assert_pure_kernel PhysProof.Validation.RawData.RawDataDischarge.unverified_heralding_disclosed
assert_pure_kernel PhysProof.Validation.RawData.RawDataDischarge.lhvMixture_ville_bound
assert_pure_kernel PhysProof.Validation.RawData.negControl_asymmetric_bet_rejected
assert_pure_kernel PhysProof.Validation.RawData.BellBridge.lhvVertex_winCount_le_three_via_chsh_pointwise
assert_pure_kernel PhysProof.Validation.RawData.BellBridge.binomTailNum_eq_finset_sum
assert_pure_kernel PhysProof.Validation.RawData.BellBridge.hensen2015_elkouss_wehner_real_p_le
assert_pure_kernel PhysProof.Validation.RawData.BellBridge.hensen2015_ville_wealth_real_bounds
assert_pure_kernel PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge
assert_pure_kernel PhysProof.Validation.RawData.BellBridge.hensen2015E4Core_locked_and_e4
assert_pure_kernel PhysProof.PriorRegime.directPriorFree_admissible
assert_pure_kernel PhysProof.PriorRegime.conditionalBranch_admissible
assert_pure_kernel PhysProof.PriorRegime.globalFitQuarantined_not_admissible
assert_pure_kernel PhysProof.PriorRegime.historicalBenchQuarantined_not_admissible
assert_pure_kernel PhysProof.PriorRegime.ne_globalFitQuarantined_of_admissible
assert_pure_kernel PhysProof.PriorRegime.ne_historicalBenchQuarantined_of_admissible
assert_pure_kernel PhysProof.validationRegistry_priorRegimes_admissible
assert_pure_kernel PhysProof.bandRegistry_priorRegimes_admissible
assert_pure_kernel PhysProof.ConditionalCsRecoilQED.canonicalCsConditionalQEDBranch_flips_sign
assert_pure_kernel PhysProof.AlphaFourWayBridge.alpha_four_way_bridge_verdict
assert_pure_kernel PhysProof.VudNeutronSuperallowedRatio.vud_neutron_superallowed_bridge_verdict
assert_pure_kernel PhysProof.KerrRingdownShadowBridge.kerr_ringdown_shadow_bridge_verdict
assert_pure_kernel PhysProof.ExpansionGrowthBridge.expansion_growth_bridge_verdict
assert_pure_kernel PhysProof.ExpansionGrowthBridge.c4_cosmology_ldlt_prior_reversal_verdict
assert_pure_kernel PhysProof.Holography.KerrAreaSpinBridge.kerr_area_spin_bridge_verdict
assert_pure_kernel PhysProof.Holography.KerrAreaSpinBridge.c2_gw250114_campaign_bridge_verdict
assert_pure_kernel PhysProof.FiniteShotQuantumInfoBridge.finite_shot_quantum_info_bridge_verdict
assert_pure_kernel PhysProof.GrossVitellsLEE.gross_vitells_lee_bridge_verdict
assert_pure_kernel PhysProof.QuantumInfo.DiamondSDP.watrous_dual_sdp_bound
assert_pure_kernel PhysProof.QuantumInfo.DiamondSDP.diamondDistance_id_qubitDephasing
assert_pure_kernel PhysProof.QuantumInfo.DiamondSDP.ratWitness_qubitDephasing_half_sound
assert_pure_kernel PhysProof.QuantumInfo.DiamondSDP.negControl_infeasible_dual_sdp_rejected
assert_pure_kernel PhysProof.QuantumInfo.DiamondSDP.ratWitness_c5_osiris_nominal_sound
assert_pure_kernel PhysProof.QuantumInfo.DiamondSDP.c5_osiris_ibmFez_diamondDistance_certified
assert_pure_kernel PhysProof.QuantumInfo.LiebRobinson.liebRobinson_factorial
assert_pure_kernel PhysProof.QuantumInfo.LiebRobinson.liebRobinson_exp_lightcone
assert_pure_kernel PhysProof.QuantumInfo.LiebRobinson.ratLiebRobinsonEnvelope_sound
assert_pure_kernel PhysProof.QuantumInfo.LiebRobinson.negControl_overlapping_support_refutes_zero_time_lightcone
assert_pure_kernel PhysProof.Validation.RawData.MicroKernel.negControl_bell16_fairCoin_wealth_lt_one
assert_pure_kernel PhysProof.Validation.RawData.NistBell2015Cert.nist_01_11_pef_admissible
assert_pure_kernel PhysProof.Validation.RawData.NistBell2015Cert.nist_19_45_certificate
assert_pure_kernel PhysProof.Validation.RawData.NistBell2015Cert.nist_17_04_completeblind_certificate
assert_pure_kernel PhysProof.Validation.RawData.NistBell2015Cert.nist_02_54_certificate
assert_pure_kernel PhysProof.Validation.RawData.NistBell2015Cert.nist_03_43_certificate
assert_pure_kernel PhysProof.Validation.RawData.NistBell2015Cert.nist_negControl_lhv_biased_100M_certificate
assert_pure_kernel PhysProof.Validation.RawData.NistBell2015Cert.nist_combined_four_holdouts_certificate
assert_pure_kernel PhysProof.Validation.RawData.QpuShotCert.checkDephasingDualSDP_sound
assert_pure_kernel PhysProof.Validation.RawData.QpuShotCert.checkThreeBasisHoeffdingSlack_sound
assert_pure_kernel PhysProof.Validation.RawData.QpuShotCert.c5_qpu_dual_sdp_e35_certificate
assert_pure_kernel PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_bg_free_certificate
assert_pure_kernel PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_drell_yan_e35_certificate
assert_pure_kernel PhysProof.Validation.RawData.CosmologyLDLCert.int_ldlt_det_identity
assert_pure_kernel PhysProof.Validation.RawData.CosmologyLDLCert.int_mahalanobis_num_nonneg
assert_pure_kernel PhysProof.Validation.RawData.CosmologyLDLCert.priorRobust_and_reversal_disjoint
assert_pure_kernel PhysProof.Validation.RawData.CosmologyLDLCert.c4_cosmology_ldlt_e35_certificate
assert_pure_kernel PhysProof.Validation.RawData.LvkKerrAreaCert.disjoint_gate_excludes_overlap
assert_pure_kernel PhysProof.Validation.RawData.LvkKerrAreaCert.schwarzschild_proxy_passes_while_spinning_kerr_fails_exact
assert_pure_kernel PhysProof.Validation.RawData.LvkKerrAreaCert.c2_lvk_kerr_area_e35_certificate
assert_pure_kernel PhysProof.raw_validation_omnibus
assert_pure_kernel PhysProof.rawValidationRegistry_length
assert_pure_kernel PhysProof.Metatheory.TheoremIsoHash.pisoHash_commBin_comm
assert_pure_kernel PhysProof.Metatheory.TheoremIsoHash.pisoHash_eq_symm
assert_pure_kernel PhysProof.Metatheory.TheoremIsoHash.pisoNorm_and_comm_witness
assert_pure_kernel PhysProof.Metatheory.TheoremIsoHash.pisoNorm_binder_perm_witness
assert_pure_kernel PhysProof.Metatheory.TheoremIsoHash.pisoNorm_under_outer_binder_witness
assert_pure_kernel PhysProof.Metatheory.TheoremIsoHash.pisoHash_imp_noncomm_ne_control
assert_pure_kernel PhysProof.NeuralControl.KernelReplay.alpha_zero_slope_beats_symmetric_chord_lower
assert_pure_kernel PhysProof.NeuralControl.KernelReplay.alpha_wide_interval_upper_sound_regression
assert_pure_kernel PhysProof.NeuralControl.KernelReplay.alpha_outside_unit_rejected_neg
assert_pure_kernel PhysProof.NeuralControl.KernelReplay.alpha_outside_unit_rejected_gt1
assert_pure_kernel PhysProof.NeuralControl.affReLUWithAlpha_sound
assert_pure_kernel PhysProof.NeuralControl.checkAlphaReLUWitness_sound
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.sdpCrown_zeroCenter_lb
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.sdpCrown_zeroCenter_tight
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.sdpCrown_ellipsoid_box_lb
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.sdpCrown_strictly_tighter_sqrt_n
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.sdpCrown_ext_counterexample_without_crossing_box
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.checkRatBallWitness_sound
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.sdpCrown_4neuron_beats_chord_and_alpha
assert_pure_kernel PhysProof.NeuralControl.SDPCrown.sdpCrown_1lsb_dual_tamper_rejected
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.wcMac61_isStronglyTwoUniversal
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.wcMac61_forgery_prob_eq
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.wcMac61_two_message_key_reuse_unique_key
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.classical_leftover_hash_lemma
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.trDistance_ofClassical_eq_tvDist
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.trDistance_ofClassical_triangle
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.authenticated_pa_composable_security
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.auth_key_reuse_breaks_composable_secrecy
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.wcMac61_isExactTwoUniversal
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.exactTwoUniversal_isRandomizingCQ
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.wcMac61_isRandomizingCQ
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.cp_tni_traceNorm_contraction
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.renyi_schatten_interpolation
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.dupuis_renyi_privacy_amplification
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.dupuis_renyi_error_exponent
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.constHash_not_exactTwoUniversal
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.constHash_breaks_cq_pa_security
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.wcMac61TwoMsgForgeryProb_eq_one
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.auth_cq_key_reuse_breaks_composable_secrecy
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.bitDotHash42_isExactTwoUniversal
assert_pure_kernel PhysProof.Analysis.SpectralTheory.traceClass_isCompact
assert_pure_kernel PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative
assert_pure_kernel PhysProof.Analysis.SpectralTheory.hilbertSchmidt_discrete_spectrum
assert_pure_kernel PhysProof.Analysis.SpectralTheory.id_not_compact_of_infinite_dim
assert_pure_kernel PhysProof.Analysis.SpectralTheory.id_zero_not_mem_spectrum
assert_pure_kernel PhysProof.Analysis.SpectralTheory.id_ker_one_sub_not_finiteDimensional
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.maxAdmissibleGrade_monotone
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.conjectured_cannot_claim_content
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.hasWitness_iff_exists_uncontradicted_spec
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.witness_separation_concrete
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.tail_vacuous_spec_proves_contradiction
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.parametric_witness_blocks_regime_contradiction
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.parametric_witness_blocks_global_contradiction
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.hasParametricWitness_iff_no_contradictory_regime_spec
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.parametric_witness_nat_threshold_separation
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.quantifier_nesting_order_strict
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.collapsed_lhs_satisfies_every_nonneg_bound
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.nontrivial_bound_requires_positive_lhs
assert_pure_kernel PhysProof.Metatheory.StatementFidelity.additive_collapse_separation_concrete
assert_pure_kernel PhysProof.TheoryCerts.chiralColorTriplet_anomaly_rejected
assert_pure_kernel PhysProof.TheoryCerts.UvZPrimeLeptoquark.candidate_uv_matching_ok
assert_pure_kernel PhysProof.Metatheory.TheoremIsoHash.pisoNorm_nonhead_ex_premise_witness
assert_pure_kernel PhysProof.cubic_hypercharge_cancels_sm
assert_pure_kernel PhysProof.CyclicUniverse.ProjectiveCoarsegraining.SQB_nonneg_unconditional
assert_pure_kernel PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_in_bb_window
assert_pure_kernel PhysProof.katrin_2025_90cl_band_interval_eq
assert_pure_kernel Sᵥₙ_prod
assert_pure_kernel hadamardChannel_qRelativeEnt_DPI
assert_pure_kernel Sᵥₙ_le_hadamardChannel
assert_pure_kernel ghz3_SSA_and_qcmi
assert_pure_kernel slocc_marginal_rank_le
assert_pure_kernel slocc_localFilter_Sᵥₙ_not_monotone
assert_pure_kernel primeCutoffKet_qMutualInfo_pos
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.slaterTwoPoint_bounds
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.coincidence_statistics_controls
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.fermionSineKernel_pairCorrelation_tendsto
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.fermionSineKernel_pairCorrelation_quadratic_sandwich
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.fermionSineKernel_pairCorrelation_isBigO
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.unit_tent_structureFactor_duality
assert_pure_kernel PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow
assert_pure_kernel PhysProof.NumberTheory.Pi.isBorelNormal_of_pow
assert_pure_kernel PhysProof.NumberTheory.Pi.isWellDistributedModOne_intPoly_mul_pi
assert_pure_kernel PhysProof.NumberTheory.Pi.intervalDiscrepancy_le_erdosTuran
assert_pure_kernel PhysProof.NumberTheory.Pi.intervalDiscrepancy_nat_mul_pi_power_decay
assert_pure_kernel PhysProof.NumberTheory.Pi.bbp_pi_identity
assert_pure_kernel PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_iff_borelNormal_16
assert_pure_kernel PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2
assert_pure_kernel PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi
assert_pure_kernel PhysProof.NumberTheory.Pi.sahaSinha_madhavaLeibniz_limit_bridge
assert_pure_kernel PhysProof.NumberTheory.Pi.tableMakersDilemma_defeat
assert_pure_kernel PhysProof.NumberTheory.Pi.polynomial_lookahead_digit_decidability
assert_pure_kernel PhysProof.NumberTheory.Pi.exists_incompressible_string
assert_pure_kernel PhysProof.NumberTheory.Pi.piBinarySeq_K_plain_log_bound
assert_pure_kernel PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality
assert_pure_kernel PhysProof.NumberTheory.Pi.HypothesisABarrier.baileyCrandallR_den_odd
assert_pure_kernel PhysProof.NumberTheory.Pi.HypothesisABarrier.bbpTail_asymptotic_exact
assert_pure_kernel PhysProof.NumberTheory.Pi.HypothesisABarrier.baileyCrandallOrbit_not_tendsto_finite_set
assert_pure_kernel PhysProof.NumberTheory.Pi.HypothesisABarrier.baileyCrandallHypothesisA_implies_isBorelNormal_16
assert_pure_kernel PhysProof.NumberTheory.Pi.HypothesisABarrier.not_isWellDistributedModOne_baileyCrandall
assert_pure_kernel PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA
assert_pure_kernel PhysProof.NumberTheory.Pi.pi_irrationalityExponent_eq_two
assert_pure_kernel PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact
assert_pure_kernel PhysProof.NumberTheory.Pi.flint_hills_summable
assert_pure_kernel PhysProof.NumberTheory.Pi.pi_hasEffectiveIrrationalityBound
assert_pure_kernel PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay
assert_pure_kernel PhysProof.NumberTheory.Pi.pi_tableMakersDilemma_defeat_linear
assert_pure_kernel PhysProof.NumberTheory.Pi.pi_totalBaseDigit_unconditional
assert_pure_kernel PhysProof.NumberTheory.Pi.pi_rung2_unconditional_package
assert_pure_kernel PhysProof.NumberTheory.Pi.summable_stoneham
assert_pure_kernel PhysProof.NumberTheory.Pi.stoneham_pos
assert_pure_kernel PhysProof.NumberTheory.Pi.stoneham_lt_one
assert_pure_kernel PhysProof.NumberTheory.Pi.irrational_stoneham
assert_pure_kernel PhysProof.NumberTheory.Pi.isBorelNormal_stoneham
assert_pure_kernel PhysProof.NumberTheory.Pi.isBorelNormal_stoneham_two_three
assert_pure_kernel PhysProof.NumberTheory.Pi.isBorelNormal_stoneham_ten_three
assert_pure_kernel PhysProof.NumberTheory.Pi.isBorelNormal_stoneham_sixteen_three
assert_pure_kernel PhysProof.NumberTheory.Pi.exists_isBorelNormal
assert_pure_kernel PhysProof.NumberTheory.Pi.stoneham_two_three_binarySeq_computable
assert_pure_kernel PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness
assert_pure_kernel PhysProof.NumberTheory.Pi.hasBoundedCylinderDensity_iff_hasBoundedIntervalDensity
assert_pure_kernel PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity
assert_pure_kernel PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedIntervalDensity
assert_pure_kernel PhysProof.NumberTheory.Pi.bbp_log_two_identity
assert_pure_kernel PhysProof.NumberTheory.Pi.logTwoOrbit_equidistributed_iff_borelNormal_2
assert_pure_kernel PhysProof.NumberTheory.Pi.irrational_log_two
assert_pure_kernel PhysProof.NumberTheory.Pi.logTwoOrbit_not_tendsto_finite_set
assert_pure_kernel PhysProof.NumberTheory.Pi.bbp_pi_sq_identity
assert_pure_kernel PhysProof.NumberTheory.Pi.abs_piSqTail_le
assert_pure_kernel PhysProof.NumberTheory.Pi.piSqOrbit_weyl_sum_diff_le
assert_pure_kernel PhysProof.NumberTheory.Pi.piSqOrbit_equidistributed_iff_borelNormal_16
assert_pure_kernel PhysProof.NumberTheory.Pi.piSqOrbit_equidistributed_implies_borelNormal_2
assert_pure_kernel PhysProof.NumberTheory.Pi.barrierAlpha_allZero_density_tendsto_one
assert_pure_kernel PhysProof.NumberTheory.Pi.barrierAlpha_cylinderDensity_blowup
assert_pure_kernel PhysProof.NumberTheory.Pi.barrierAlpha_not_isBorelNormal_16
assert_pure_kernel PhysProof.NumberTheory.Pi.barrierAlpha_fails_hotSpot
assert_pure_kernel PhysProof.NumberTheory.Pi.decay_and_irrationality_insufficient_for_hotSpot
assert_pure_kernel PhysProof.NumberTheory.Pi.baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set
assert_pure_kernel PhysProof.NumberTheory.Pi.baileyCrandallOrbit_sub_eventually_periodic_not_tendsto_finite_set
assert_pure_kernel PhysProof.NumberTheory.Pi.baileyCrandallOrbit_sub_pow_rat_not_tendsto_finite_set
assert_pure_kernel PhysProof.pi_lab_pillar_omnibus
assert_pure_kernel PhysProof.RandomSAT.fixed_clause_limiting_threshold
assert_pure_kernel PhysProof.RandomSAT.sat_threshold_variance_scaling
assert_pure_kernel PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal
assert_pure_kernel PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete
assert_pure_kernel PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.compileReadOnly0_sound
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.compileReadOnly0_readDepthLe
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.compileReadOnly0_depth_le
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.compileReadOnly0_readOnce
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.readDepthOne_to_oneProbe0
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.oneProbe_shared_cell_of_lt
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.oneProbe_cluster_completeness_forces_word_domain
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.oneProbe_binary_memory_incomplete_of_lt
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.oneProbe_ternary_capacity_separation
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.oneProbe_trace_cellChanges_ge_epochs
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.cellProbe0_cleanState_certificate
assert_zero_axioms PhysProof.Complexity.CellProbeCleanRoom0.cellProbe0_master_certificate
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.traceWordChanges_telescoping
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.trace64WordChanges_telescoping
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.traceBank_wordChanges_landauer_floor
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.cellProbe_epoch_flips_force_landauer_floor
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.bathHeat_system_bijection
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.reversible_word_swap_separation
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_capped_exact_confinement_impossible_finite_bath
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_capped_online_landauer_floor
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_capped_online_landauer_witness
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.bennettTapeBijection_computes
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_capped_vs_bennett_contrast
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.seeded_oneProbe_fixed_seed_bounds
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.recoverWcMac61Key_correct
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.wcMac61_two_sample_constructive_key_recovery
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.wcCompress_isTwoUniversal
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.wcCompress_uniform_extraction
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.wcCompress61_isTwoUniversal
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.wcCompress61_uniform_extraction_witness
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.wcCompress_seed_zeroize_landauer_floor
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.wcCompress61_private_entropy_reservoir
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.cosmic_headroom_lt_399
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.lloyd_universe_ops_headroom_lt_399
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.rv64_headroom_le_sixteen_thirds
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.rv64_headroom_sharp_witness
assert_pure_kernel PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_bounded_cell_probe_thermo_synthesis
assert_pure_kernel PhysProof.holevo_qubit_gad_capacity_bridge
assert_pure_kernel PhysProof.hom_photon_number_unified_certificate
assert_pure_kernel PhysProof.unified_validation_with_bosonic_epni
assert_pure_kernel PhysProof.sat3_empirical_asymptotic_threshold_bridge
assert_pure_kernel PhysProof.digital_physics_continuum_fluid_bootstrap
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goe_two_by_two_gap_and_wigner_formula
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra
assert_pure_kernel PhysProof.Analysis.Sobolev.rellich_kondrachov_H01_isCompact
assert_pure_kernel PhysProof.gapDetectorDirect_eq_hasGap
assert_pure_kernel PhysProof.gapDetectorBitmap_correct
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.so42_full_15d_lie_algebra_and_polchinski_improvement
assert_pure_kernel PhysProof.bkt_bishop_reppy_e3_empirical_bridge
assert_axiom_retired "PhysProof.ElitzurTheoremHolds.placeholder"
assert_axiom_retired "PhysProof.PatiSalamSpinIsomorphismHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.SprinklingExpectedCountHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.MyrheimMeyerDimensionHolds.placeholder"
assert_axiom_retired "PhysProof.HolographicEntropy.CasiniBoundHolds.placeholder"
assert_pure_kernel PhysProof.ElitzurTheoremHolds.placeholder
assert_pure_kernel PhysProof.elitzur_z2_twoLink_witness
assert_pure_kernel PhysProof.elitzur_countercontrols_nonvacuous
assert_pure_kernel PhysProof.PatiSalamSpinIsomorphismHolds.placeholder
assert_pure_kernel PhysProof.patiSalam_spin_isomorphism_positive_controls
assert_pure_kernel PhysProof.patiSalam_spin_isomorphism_negative_controls
assert_pure_kernel PhysProof.Pregeometry.SprinklingExpectedCountHolds.placeholder
assert_pure_kernel PhysProof.Pregeometry.sprinklingExpectedCount_positive_control
assert_pure_kernel PhysProof.Pregeometry.sprinklingExpectedCount_negative_controls
assert_pure_kernel PhysProof.Pregeometry.MyrheimMeyerDimensionHolds.placeholder
assert_pure_kernel PhysProof.Pregeometry.myrheimMeyerDimension_positive_controls
assert_pure_kernel PhysProof.Pregeometry.myrheimMeyerDimension_negative_controls
assert_pure_kernel PhysProof.HolographicEntropy.CasiniBoundHolds.placeholder
assert_pure_kernel PhysProof.HolographicEntropy.casini_bekenstein_rindler_witness
assert_pure_kernel PhysProof.HolographicEntropy.casini_bound_negative_controls
assert_zero_axioms PhysProof.NeuralControl.KernelReplay.CartPole4DCert.cartpole4d_crown_certificate
assert_zero_axioms PhysProof.Validation.RawData.LandauerRawTrajectoryCert.landauer_raw_trajectory_certificate
assert_zero_axioms PhysProof.Validation.RawData.AlphaRecoilTabletopCert.alpha_recoil_tabletop_certificate
assert_zero_axioms PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert.neutrino_oscillation_poisson_certificate
assert_zero_axioms PhysProof.Validation.RawData.StorzSuperconductingBellCert.storz_superconducting_bell_certificate
assert_zero_axioms PhysProof.NeuralControl.KernelReplay.Quadrotor6DCert.quadrotor6d_crown_certificate
assert_zero_axioms PhysProof.NeuralControl.KernelReplay.Symplectic4DCert.symplectic4d_crown_certificate
assert_zero_axioms PhysProof.NeuralControl.KernelReplay.Lindblad2QCert.lindblad2q_crown_certificate
assert_zero_axioms PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert.acrobot_hybrid4d_crown_certificate
assert_zero_axioms PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert.toffoli3q6d_crown_certificate
assert_zero_axioms PhysProof.NeuralControl.KernelReplay.Wave3UnstableCtrlCert.wave3_unstable_12d_16d_20d_crown_kernel_replay_cert
assert_zero_axioms PhysProof.Analysis.Operator.IntegerGramPSDCert.integer_gram_psd_cic0_certificate
assert_zero_axioms PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.eulerForm_functional_eq
assert_zero_axioms PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.hasse_weil_local_functional_and_positivity
assert_zero_axioms PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_newton_trace_cassini_positivity
assert_zero_axioms PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobMat_cayley_hamilton
assert_zero_axioms PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_gram_conformal_unitarity_iff_hasse
assert_zero_axioms PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.bsd_benchmark_curves_11a1_37a1_hasse_verified
assert_pure_kernel PhysProof.UnitChart.basisDet_ne_zero
assert_pure_kernel PhysProof.PhysConst.alpha_chart_invariant
assert_pure_kernel PhysProof.PhysConst.meter_ne_planckLength_in_SI
assert_pure_kernel PhysProof.alpha_mutant_killed_by_point_prediction
assert_pure_kernel PhysProof.e4CertificateRegistry_length
assert_pure_kernel PhysProof.e4_certificate_omnibus
assert_pure_kernel PhysProof.Validation.RawData.OedPreCommittedWitness.epistemic_class_A_eligible
assert_pure_kernel PhysProof.Wave1AMutantControls.wave1a_epistemic_ratchet_bundle
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.twoPart_min_eq_inf_im
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.variational_eq_kl_posterior_add_bayes
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.VariationalCode.elbo_ge_bayes
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.logMarginalVariationalCode_le_finELBO
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.jensen_log_marginal_kraft_counterexample
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.variational_dirac_equiv
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.AdaptiveVariationalCode.hyperBayes_le_elbo
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.empirical_mixture_kl_eq_mul_Hb
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.rademacher_free_bit_prompt_kl
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.twoPart_minimizer_pareto
assert_pure_kernel PhysProof.InformationTheory.VariationalMDL.variational_mdl_core_synthesis
assert_zero_axioms PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.prefixEncode_length
assert_zero_axioms PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.prefixEncode_prefixFree
assert_zero_axioms PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.prefix_mdl_cic0_certificate
assert_pure_kernel PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.natPrefixLen_kraft_tsum_le_one
assert_pure_kernel PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.K_TR_antitone
assert_pure_kernel PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.C_twoPart_TR_eq_inf_K_TR
assert_pure_kernel PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.C_twoPart_TR_antitone
assert_pure_kernel PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.C_twoPart_TR_eventually_eq
assert_pure_kernel PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.universal_twoPart_le_of_prefixPrior
assert_pure_kernel PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.codelength_four_level_sandwich
assert_pure_kernel PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.codelength_three_level_inf_sandwich
assert_zero_axioms PhysProof.NeuralControl.AsymptoticEncoderMDL.tm2SymbolToTernaryPair_injective
assert_pure_kernel PhysProof.NeuralControl.AsymptoticEncoderMDL.decodeSelfDelimitingTape_invariant_suffix
assert_pure_kernel PhysProof.NeuralControl.AsymptoticEncoderMDL.loopedEncoder_simulates_evaln_on_tape
assert_pure_kernel PhysProof.NeuralControl.AsymptoticEncoderMDL.repaired_theorem1_encoder_asymptotic_twoPart
assert_pure_kernel PhysProof.NeuralControl.AsymptoticEncoderMDL.discrete_theorem2_variational_free_bit_mdl
assert_pure_kernel PhysProof.NeuralControl.AsymptoticEncoderMDL.table2_ablation_hierarchy
assert_pure_kernel PhysProof.NeuralControl.AsymptoticEncoderMDL.elias_gamma_list_bool_kraft_le_one
assert_pure_kernel PhysProof.NeuralControl.AsymptoticEncoderMDL.elias_gamma_length_header_upgrade
assert_pure_kernel PhysProof.Metatheory.AsymptoticMDLCompressionBridge.no_computable_prefix_optimal_finder
assert_pure_kernel PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy
assert_pure_kernel PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy_concrete
assert_pure_kernel PhysProof.InformationTheory.VariationalGibbsMDL.mdl_partitionFunction_eq_marginal
assert_pure_kernel PhysProof.InformationTheory.VariationalGibbsMDL.mdl_gibbsState_eq_posterior
assert_pure_kernel PhysProof.InformationTheory.VariationalGibbsMDL.witten_clpw_deficit_eq_posterior_kl_bits
assert_pure_kernel PhysProof.InformationTheory.VariationalGibbsMDL.trace_shift_savi_log_evalue_isomorphism
assert_pure_kernel PhysProof.InformationTheory.VariationalGibbsMDL.mdl_gibbsState_shift_eq
assert_pure_kernel PhysProof.InformationTheory.VariationalGibbsMDL.finiteVariationalELBO_eq_variationalELBO
assert_pure_kernel PhysProof.InformationTheory.VariationalGibbsMDL.finite_diagonal_gibbs_mdl_isomorphism
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.layerTransportWork_eq_zero_of_wMin_zero
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.id_transport_work_zero
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.layerTransportWork_nonuniform_cauchy_schwarz
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.bennett_reversible_channelA_zero
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.space_capped_channelA_positive_bridge
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.three_channel_amgm_lower_bound
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.threeChannelDissipation_ge_erasure_add_floor
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.dynamicDissipation_attained_at_optimal_duration
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.finite_thermo_mdl_pareto_optimum
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.finite_thermo_ereal_pareto_optimum
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.finite_thermo_twoPart_pareto_optimum
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalDescriptionLength.physical_description_length_synthesis
assert_zero_axioms PhysProof.Validation.RawData.SaviMdlEProcess.dyadic_dominated_block_linked
assert_zero_axioms PhysProof.Validation.RawData.SaviMdlEProcess.savi_mdl_block_domination_cic0_certificate
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.savi_mdl_ville_domination_certificate
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.bayesian_redundancy_e_expectation_le_one
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.hyperBayes_redundancy_e_expectation_le_one
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.twoPart_redundancy_dominated_by_bayes
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.elbo_redundancy_dominated_by_bayes
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.adaptiveElbo_redundancy_dominated_by_hyperBayes
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.upper_bound_elbo_redundancy_dominated_by_bayes
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.dominated_evalue_markov_typeI_control
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.jensen_eq10_breaks_savi_supermartingale
assert_pure_kernel PhysProof.Validation.RawData.SaviMdlEProcess.dimensional_prior_conditioning_wealth_boost
assert_zero_axioms PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.listBitErasures_le_toggles
assert_zero_axioms PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.listBitToggles_le_min_length
assert_zero_axioms PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.listBitErasures_idle
assert_zero_axioms PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.bankListErasures_le_toggles
assert_zero_axioms PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.bankListToggles_le_capacity
assert_zero_axioms PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.bankListErasures_idle
assert_zero_axioms PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.zeroizeByte64_cic0_witness
assert_zero_axioms PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.hardware_encoder_erasure_envelope_cic0
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.listBitErasures_bitVec64ToBits
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.listBitToggles_bitVec64ToBits
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.bankListErasures_traceToBankList
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.bankListToggles_traceToBankList
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.bankListBitCapacity_traceToBankList
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.traceTotalBitErasures_le_toggles_le_capacity
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.trace_hardware_landauer_heat_bound
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.trace_hardware_idle_zero_erasure_and_heat
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.trace_hardware_zeroize_byte_positive_witness
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.hardware_mdl_three_channel_dissipation_floor
assert_pure_kernel PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge
assert_pure_kernel PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.closedIdeal_mem_of_star_mul_le
assert_pure_kernel PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.closedIdeal_hereditary
assert_pure_kernel PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.ExtendedTrace.idempotent_eq_indicatorTrace
assert_pure_kernel PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.closedIdealOrderIsoOfTraceConeEquiv
assert_pure_kernel PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.traceConeEquiv_induces_closedIdeal_orderIso
assert_pure_kernel PhysProof.Analysis.Matrix.CompanionExponentialGauge.pascalGauge_mul
assert_pure_kernel PhysProof.Analysis.Matrix.CompanionExponentialGauge.pascalGauge_det
assert_pure_kernel PhysProof.Analysis.Matrix.CompanionExponentialGauge.jordanShift_mul_pascalGauge
assert_pure_kernel PhysProof.Analysis.Matrix.CompanionExponentialGauge.companion_exponential_gauge_conjugation
assert_pure_kernel PhysProof.Analysis.Matrix.CompanionExponentialGauge.companionPoly_taylor_shift
assert_pure_kernel PhysProof.Analysis.Matrix.CompanionExponentialGauge.companion_exact_jordan_of_power_poly
assert_pure_kernel PhysProof.Analysis.Matrix.CompanionExponentialGauge.gaugeDefect_rank_le_one
assert_pure_kernel PhysProof.Analysis.Matrix.CompanionExponentialGauge.companion_exponential_gauge_synthesis
assert_zero_axioms PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.pascal_jordan_intertwine
assert_zero_axioms PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.pascalEntry_diag
assert_zero_axioms PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.companion_gauge_intertwine_cic0
assert_zero_axioms PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.witness3_exact_jordan_zero_defect
assert_zero_axioms PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.witness3_companion_gauge_exact
assert_zero_axioms PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.companion_exponential_gauge_cic0_certificate
assert_pure_kernel PhysProof.PBR.overlap_pow_le
assert_pure_kernel PhysProof.PBR.pbr_zero_plus
assert_pure_kernel PhysProof.PBR.exists_antidistinguishing_measurement
assert_pure_kernel PhysProof.PBR.pbr_theorem
assert_pure_kernel PhysProof.PBR.pbr_premises_satisfiable
assert_pure_kernel PhysProof.PBR.overlap_sq_le_sum_min
assert_pure_kernel PhysProof.PBR.overlapping_models_without_independence
assert_pure_kernel PhysProof.PBR.independence_not_removable
assert_pure_kernel PhysProof.FreeScalarCPTDomainRefuted.not_forall_domain_preserving_cpt
assert_pure_kernel PhysProof.PCT.exists_complexBoost
assert_pure_kernel PhysProof.PCT.spinRep_neg_one
assert_pure_kernel PhysProof.wightman_forward_tube_analyticity
assert_pure_kernel PhysProof.cpt_theorem_unconditional
assert_pure_kernel PhysProof.PCTExamples.scalarVector_operator
assert_pure_kernel PhysProof.PCTExamples.chargedScalar_operator
assert_pure_kernel PhysProof.PCTExamples.exists_complexBoost_of_linearIndependent
assert_pure_kernel PhysProof.PCTExamples.scalarVector_spin_nontrivial
assert_pure_kernel PhysProof.PCTExamples.reconstructed_exists_pct
assert_pure_kernel PhysProof.exists_translation_reversing_cpt
assert_pure_kernel PhysProof.exists_antiunitary_reversing_translations
assert_pure_kernel PhysProof.HermitianCyclicFields.pctMatrix_unique
assert_pure_kernel PhysProof.IsPCTOperator.toFun_eq
assert_pure_kernel PhysProof.PCTStatementControls.freeScalar_isPCTOperator
assert_pure_kernel PhysProof.PCTStatementControls.logPhaseTheory_not_hermitianCyclic
assert_pure_kernel PhysProof.PCTStatementControls.phaseDoublet_isPCTOperator
assert_pure_kernel PhysProof.PCTStatementControls.phaseDoublet_no_starless_reflection
assert_pure_kernel PhysProof.PCTScalarVectorControl.scalarVector_isPCTOperator
assert_pure_kernel PhysProof.PCTScalarVectorControl.scalarVector_no_unsigned_reflection
assert_pure_kernel PhysProof.PCTDomainControl.waveTheory_isPCTOperator
assert_pure_kernel PhysProof.PCTDomainControl.not_forall_hermitianCyclic_domain_preserving_cpt
assert_pure_kernel PhysProof.ChargedScalarField.isPCTOperator
assert_pure_kernel PhysProof.SchwingerHierarchyControls.zeroHierarchy_osAxioms
assert_pure_kernel PhysProof.SchwingerHierarchyControls.zeroHierarchy_not_hasConnectedTwoPoint
assert_pure_kernel PhysProof.SchwingerHierarchyControls.meanField_schwingerTie
assert_pure_kernel PhysProof.SchwingerHierarchyControls.rankOneTheory_not_hermitianCyclic
assert_pure_kernel PhysProof.FreeScalarTwoPointTube.twoPoint_control
assert_pure_kernel PhysProof.OSSchwartz.FamilyReconstruction.oneField
assert_pure_kernel PhysProof.OSSchwartz.sign_eq_neg_one_of_neg
assert_pure_kernel PhysProof.OSSchwartz.not_connectedFourPointAt_of_shifted_gaussian
assert_pure_kernel PhysProof.WilsonContinuum.windowActionDensity_windowAt
assert_pure_kernel PhysProof.WilsonContinuum.isAdjointCasimir_su2
assert_pure_kernel PhysProof.WilsonContinuum.nonempty_latticeSequence_su2
assert_pure_kernel PhysProof.WilsonContinuum.not_connectedFourPointAt_of_eq_zero
assert_pure_kernel PhysProof.WilsonContinuum.not_hasAsymptoticFreedomAt_of_scaling
assert_pure_kernel PhysProof.WilsonContinuum.not_independentFields_of_copy
assert_pure_kernel PhysProof.WilsonContinuum.independentFields_singleton
assert_pure_kernel PhysProof.WilsonContinuum.not_independentFields_of_rescaled
assert_pure_kernel PhysProof.WilsonContinuum.not_isFieldFamily_of_empty_basis
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.ceilDivNat_mul_ge
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.le_ceilDivNat_of_mul_le
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.epsOdeMarginNat_mul_ge
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.picard_taylor_remainder_le_epsOdeMargin
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.picard_taylor_intersample_tube_sound
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_single_step_contraction_universal
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_multistep_target_ball_invariance
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.quadrotor6d_and_acrobot4d_simplex_controls
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.quadrotorWitnessVSeq_nonneg
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_multistep_premises_satisfiable_quadrotor6d
assert_zero_axioms PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_envelope0_headline_bundle
assert_axiom_retired "PhysProof.Pregeometry.order_plus_number_eq_geometry"
assert_axiom_retired "PhysProof.Pregeometry.bekenstein_constrains_causet_size"
assert_pure_kernel PhysProof.Pregeometry.volume_alexandrovDiamond2D
assert_pure_kernel PhysProof.Pregeometry.order_plus_number_eq_geometry
assert_pure_kernel PhysProof.Pregeometry.lorentzBoost2D_preserves_order_and_volume
assert_pure_kernel PhysProof.Pregeometry.conformalDilation2D_preserves_order_violates_volume_and_metric
assert_pure_kernel PhysProof.Pregeometry.reflection2D_preserves_diamond_volume_violates_order_and_metric
assert_pure_kernel PhysProof.Pregeometry.bipartitePartialOrder_injective
assert_pure_kernel PhysProof.Pregeometry.bekenstein_constrains_causet_size
assert_pure_kernel PhysProof.Pregeometry.bekenstein_allows_parametric_bipartite_causet
assert_pure_kernel PhysProof.Pregeometry.bekenstein_forbids_unbounded_bipartite_causet
assert_pure_kernel PhysProof.Pregeometry.BipartiteCount.bipartite_causet_family_injective
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerErasureCert.pigeonhole_nat
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerErasureCert.landauer_fiber_bath_bound
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerErasureCert.cert_landauer_1bit_reset_refutes_bath1
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerErasureCert.cert_landauer_2bit_nand_refutes_bath2
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerErasureCert.cert_landauer_3bit_majority_refutes_bath3
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerErasureCert.cert_landauer_4bit_clear_refutes_bath15
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerErasureCert.control_reversible_not_gate_admits_bath1
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerErasureCert.control_landauer_2bit_nand_admits_bath3
assert_zero_axioms PhysProof.Cognition.Architecture.isHub_iff_relaysThrough
assert_pure_kernel PhysProof.Validation.TheoPhysEvalClaude.Quivers.p7f_dual
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_exact_eleven_fifths
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_converse
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_negativity_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_pure_density_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_stab2_vertices_exact_bridge
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_cs_target_exact_bridge
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_exact_quad_bloch_bridge
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.finite_hoeffding_two_sided
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_quasiprobability_sample_complexity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_gross_wigner_sample_complexity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_depol_le
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.signed_mixture_sample_complexity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_overhead_exact_benchmarks
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_isQuasiprob
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_pure_density_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.odd_prime_hudson_recovers_qutrit
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_mul
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_commute_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.maximal_isotropic_iff_finrank_eq_one
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.isWeylStabilizerState_iff_isOddPrimeStabilizerState
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_weyl_iff
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_convex_hull_impossibility_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_magic_cic0_certificate
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.signed_affine_dual_rom_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.twoQubit_cs_exact_rom_11_5_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.quad_dual_rom_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketHExact_unit_norm_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketTExact_unit_norm_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketHExact_rom_exact_sqrt2_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketTExact_rom_exact_sqrt3_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.PeresMerminCert.peres_mermin_cic0_certificate
assert_zero_axioms PhysProof.Pregeometry.ThreeQutritCodeCert.three_qutrit_cic0_certificate
assert_zero_axioms PhysProof.ProofEconomy.GoodhartCert.goodhart_divergence_cic0_certificate

assert_axiom_retired "PhysProof.Constructive.transferMatrix_spectral_square_root_exists"
assert_axiom_retired "PhysProof.FmsMechanismHolds.placeholder"
assert_axiom_retired "PhysProof.WheelerDeWitt.PageWoottersMechanismHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.MeraEntanglementAreaLawHolds.placeholder"
assert_axiom_retired "PhysProof.BekensteinVerificationBoundHolds.placeholder"
assert_axiom_retired "PhysProof.gribov_no_global_gauge_axiom"
assert_axiom_retired "PhysProof.Pregeometry.RideoutSorkinClassificationHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.SpinfoamCompositionHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.VolumeOperatorSelfAdjointHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.KleitmanRothschildHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.SpinfoamBoundaryHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.BarrettCraneAmplitudeHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.BDActionContinuumLimitHolds.placeholder"
assert_axiom_retired "PhysProof.Jacobson.VerlindeEntropicGravityHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.SpinNetworkFromTriangulationHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.SpinNetworkHolonomyHolds.placeholder"
assert_axiom_retired "PhysProof.WheelerDeWitt.WdwVsStoneHolds.placeholder"
assert_axiom_retired "PhysProof.Constructive.mathlib_debt_limit_cluster_decomposition"
assert_axiom_retired "PhysProof.Constructive.mathlib_debt_limit_temperedness"
assert_axiom_retired "PhysProof.LCQFT.IsGloballyHyperbolicP.placeholder"
assert_axiom_retired "PhysProof.LCQFT.CausallyConvexM.placeholder"
assert_axiom_retired "PhysProof.LCQFT.PreservesOrientationM.placeholder"
assert_axiom_retired "PhysProof.LieAlgValued1FormIsSmooth.placeholder"
assert_axiom_retired "PhysProof.LieAlgValued2FormIsSmooth.placeholder"
assert_axiom_retired "PhysProof.WickTwoPointCompatible.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.BondIsBekenstein.placeholder"
assert_axiom_retired "PhysProof.HolographicEntropy.HolographicPrincipleHolds.placeholder"
assert_axiom_retired "PhysProof.HolographicEntropy.EntanglementIsGeometryHolds.placeholder"
assert_axiom_retired "PhysProof.PregeometryTarget.PregeometryThesisHolds.placeholder"
assert_axiom_retired "PhysProof.PregeometryTarget.BitsToGeometryHolds.placeholder"
assert_axiom_retired "PhysProof.PregeometryTarget.GeometryToGravityHolds.placeholder"
assert_axiom_retired "PhysProof.PregeometryTarget.GravityToMatterHolds.placeholder"
assert_axiom_retired "PhysProof.PregeometryTarget.BootstrapHolds.placeholder"
assert_axiom_retired "PhysProof.PregeometryTarget.UniverseBitCountBoundHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.SpontaneousDimensionalReductionHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.LawWithoutLawHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.BitCountDeterminesDimensionHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.ReggeParallelsWilsonHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.CdtPhaseStructureHolds.placeholder"
assert_axiom_retired "PhysProof.Pregeometry.CdtSpectralDimensionReductionHolds.placeholder"
assert_axiom_retired "PhysProof.WheelerDeWitt.HartleHawkingNoBoundaryHolds.placeholder"
assert_axiom_retired "PhysProof.Constructive.ItFromBitHandlesContinuousSymmetriesHolds.placeholder"
assert_pure_kernel PhysProof.Constructive.transferMatrix_positive_unconditional
assert_pure_kernel PhysProof.Constructive.temporalTransferMatrix_positive_unconditional
assert_pure_kernel PhysProof.WilsonDurhuusFrohlichAreaLaw.abs_wilsonW_durhuusFrohlich_geometric
assert_pure_kernel PhysProof.WilsonDurhuusFrohlichAreaLaw.strongCouplingStringTension_pos
assert_pure_kernel PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_durhuusFrohlich_area_law_beta
assert_pure_kernel PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_durhuusFrohlich_area_law_uniform
assert_pure_kernel PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_even_torus_two_sided_area_law
assert_pure_kernel PhysProof.WilsonDurhuusFrohlichAreaLaw.durhuusFrohlich_and_decayRate_four_log_two
assert_pure_kernel PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_N_one_violates_area_law
assert_pure_kernel PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_area_law_nonvacuous_witness
assert_pure_kernel PhysProof.FmsMechanismHolds
assert_pure_kernel PhysProof.FmsMechanismHolds.placeholder
assert_pure_kernel PhysProof.WheelerDeWitt.PageWoottersMechanismHolds.placeholder
assert_pure_kernel PhysProof.WheelerDeWitt.page_wootters_mechanism
assert_pure_kernel PhysProof.WheelerDeWitt.page_wootters_positive_witness
assert_pure_kernel PhysProof.WheelerDeWitt.page_wootters_parametric_witness
assert_pure_kernel PhysProof.WheelerDeWitt.page_wootters_negative_controls
assert_pure_kernel PhysProof.Pregeometry.MeraEntanglementAreaLawHolds.placeholder
assert_pure_kernel PhysProof.Pregeometry.mera_entanglement_area_law
assert_pure_kernel PhysProof.Pregeometry.tensorNetwork_contraction_area_law
assert_pure_kernel PhysProof.Pregeometry.mera_circuit_layer_area_law
assert_pure_kernel PhysProof.Pregeometry.mera_circuit_log_area_law
assert_pure_kernel PhysProof.Pregeometry.tensorNetwork_contraction_saturated_witness
assert_pure_kernel PhysProof.fms_mechanism_statement
assert_pure_kernel PhysProof.fms_countercontrols_nonvacuous
assert_pure_kernel PhysProof.BekensteinVerificationBoundHolds
assert_pure_kernel PhysProof.BekensteinVerificationBoundHolds.placeholder
assert_pure_kernel PhysProof.gribovAdmissibleTopology_c0
assert_pure_kernel PhysProof.gribovAdmissibleTopology_inhabited
assert_pure_kernel PhysProof.pointedGaugeAct_free
assert_pure_kernel PhysProof.gribov_no_global_gauge
assert_pure_kernel PhysProof.gribov_affine_interpolation_witness
assert_pure_kernel PhysProof.abelian_circle_pi_three_trivial
assert_pure_kernel PhysProof.legacy_connectionForm_subsingleton
assert_pure_kernel PhysProof.smoothSU2Connection3_nontrivial
assert_pure_kernel PhysProof.gribov_connectedness_is_necessary
assert_pure_kernel PhysProof.gribov_c0_upper_bound_is_necessary
assert_pure_kernel PhysProof.Pregeometry.tensorNetwork_contraction_min_cut_bound
assert_pure_kernel PhysProof.Pregeometry.mera_circuit_log_area_law_depth_necessary
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_qutritDepolarize_le
assert_pure_kernel PhysProof.InformationThermodynamics.FiniteTransport.two_mul_wasserstein1_sq_div_activity_le_entropyProduction
assert_pure_kernel PhysProof.Analysis.ModularTheory.FiniteGNSBridge.jConjugate_image_eq_commutant
assert_pure_kernel PhysProof.Analysis.ModularTheory.ModularCrossedProduct.not_isFactor_crossedProduct_of_fixed_implementer
assert_pure_kernel PhysProof.Foundations.BennettReversibility.runPermList_bennettSchedule
assert_pure_kernel PhysProof.QuantumDarwinism.EnvironmentRecordDecoherence.norm_reduced_le_of_record_error
assert_pure_kernel PhysProof.Pregeometry.unlabeled_bipartite_causet_card_mul_factorials_ge
assert_pure_kernel PhysProof.Pregeometry.BenincasaDowkerFourDimensional.expected_sprinkledOperator_tendsto_waveOperator_minkowski
assert_pure_kernel PhysProof.Pregeometry.CDTTwoDimensional.cylinderPartition_finite_iff_two_dimensional
assert_pure_kernel PhysProof.Chronology.isHomeomorph_of_chronology_iso_minkowski_open
assert_pure_kernel PhysProof.NullCone.chronology_iff_conformal
assert_pure_kernel PhysProof.LCQFT.dense_same_order_unique_poincare_minkowski_of_diamond_density
assert_pure_kernel PhysProof.Pregeometry.ModifiedDispersion.four_to_two_reduction_cubic_anisotropic_dispersion
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.threeLayer_entropy_linear_term
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.productOrder_fraction_tendsto_zero
assert_pure_kernel PhysProof.Physics.Gravity.CovariantEntropyBound.classical_covariant_entropy_bound_of_FMW_flux_condition
assert_pure_kernel PhysProof.LatticeFreeField.siteCorrelation_symmetry_recovery_free_field
assert_pure_kernel PhysProof.Constructive.LatticeContinuum.continuum_limit_euclidean_of_pythagorean_rotation
assert_pure_kernel PhysProof.Metatheory.VerifiedInference.checkConstant_sound
assert_pure_kernel PhysProof.DynkinRootSystems.exists_rootSystem_of_dynkinType
assert_pure_kernel PhysProof.ReflPos.TimeTranslationDomain.hamiltonian_isSelfAdjoint
assert_pure_kernel PhysProof.WightmanStrongLocalNet.free_fieldHKTheory_clustering
assert_pure_kernel PhysProof.TwoDimensionalLatticeGauge.wilson_action_area_law
assert_pure_kernel PhysProof.RiemannHypothesis.CircularEnsemble.cue_pairCorrelation_limit
assert_pure_kernel PhysProof.RiemannHypothesis.PrimeSideTrace.hasSum_primeTerm_truncatedPower
assert_pure_kernel PhysProof.Pregeometry.TwoDimensionalSpinfoam.CellularSurface.partitionFunction_eq_riemannZeta_genus
assert_pure_kernel PhysProof.Pregeometry.EuclideanEPRL.weak_simplicity_iff
assert_pure_kernel PhysProof.Pregeometry.ReggeSurface.regge_gauss_bonnet
assert_pure_kernel PhysProof.Pregeometry.ReggeHolonomy.abs_meshBivectorAction_sub_reggeAction_le
assert_pure_kernel PhysProof.Pregeometry.barrettCrane10j_eq_sign_mul_integral
assert_pure_kernel PhysProof.InformationTheory.integer_code_achieves_entropy_iff_dyadic
assert_pure_kernel PhysProof.RandomSAT.three_sat_unsat_above_first_moment_partial
assert_pure_kernel PhysProof.WheelerDeWitt.NoBoundary.noBoundary_saddle_treeLevel
assert_pure_kernel PhysProof.Pregeometry.ConformallyFlatDiamond.expected_tipDAlembertian_tendsto_conformallyFlat2d
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.potential_timeSlice
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order
assert_pure_kernel PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j
assert_pure_kernel PhysProof.SU2Wigner6j.wigner6j_orthogonality_left
assert_pure_kernel PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval
assert_pure_kernel PhysProof.Pregeometry.barrettCrane10j_perm
assert_pure_kernel PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit
assert_pure_kernel PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox
assert_pure_kernel PhysProof.Quantum.ClassicalMediator.isSeparable_of_classical_mediator_same_universe
assert_pure_kernel PhysProof.Gravity.NewtonianEntanglement.TwoPaths.state_isEntangled
assert_pure_kernel PhysProof.Gravity.NewtonianEntanglement.TwoPaths.fidelity_le_of_classical_mediator
assert_pure_kernel PhysProof.InformationTheory.PositionFromBits.meanSquareError_ge
assert_pure_kernel PhysProof.Gravity.AreaLimitPositionNoise.areaLimited_allows_small_error
assert_pure_kernel PhysProof.Quantum.SpeedLimits.mandelstam_tamm_overlap
assert_pure_kernel PhysProof.Quantum.SpeedLimits.orthogonal_time_bounds
assert_pure_kernel PhysProof.QuantumDarwinism.RecordCopiesDecoherence.norm_reduced_le_of_independent_records
assert_pure_kernel PhysProof.CoordinateCurvature.contracted_bianchi
assert_pure_kernel PhysProof.CoordinateCurvature.raychaudhuri_equation
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_and_conservation
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_of_clausius_on_light_beams
assert_pure_kernel PhysProof.EntanglementFirstLaw.first_law_of_entanglement
assert_pure_kernel PhysProof.ItFromBit.one_bit_does_not_fix_theory
assert_pure_kernel PhysProof.ItFromBit.four_questions_beat_qubit
assert_pure_kernel PhysProof.ItFromBit.qubits_isGreatest
assert_pure_kernel PhysProof.Pregeometry.PoissonSpatial.covariance_countIn_volume
assert_pure_kernel PhysProof.Pregeometry.CountingNoisePersistence.noise_persistence
assert_pure_kernel PhysProof.Pregeometry.exists_pos_le_abs_gridPattern_of_seven
assert_pure_kernel PhysProof.Pregeometry.collinearDecayOpen_of_threshold
assert_pure_kernel PhysProof.Pregeometry.adj_iff_isCorrelationNeighbour
assert_pure_kernel PhysProof.ItFromBit.LevelTheory.three_questions
assert_pure_kernel PhysProof.QuantumInfo.PurificationHaagDuality.uhlmannProperty_iff_haagDuality
assert_pure_kernel PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff.oppenheim_matrix_schur_tradeoff
assert_pure_kernel PhysProof.Physics.QuantumGravity.QuadraticQCALIV.bcc_weyl_cos_odd_and_product_cos_even
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.consistent_iff_pastFinite_order
assert_pure_kernel PhysProof.Antiparticles.ChargedTheory.oppositeCharge_of_noSignal_lowestEnergy_delivers
assert_pure_kernel PhysProof.Antiparticles.ChargedTheory.switched_devices_beat_light_of_no_oppositeCharge_lowestEnergy_delivery
assert_pure_kernel PhysProof.Antiparticles.FieldCharge.antiparticle_same_mass_of_finite_bose_fields
assert_pure_kernel PhysProof.Pregeometry.ThreeRegions.exists_endlessLine_forall_dist_lt_of_threeRegionRule
assert_pure_kernel PhysProof.ItFromBit.busch_born_rule
assert_pure_kernel PhysProof.ItFromBit.gleason_born_rule
assert_pure_kernel PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschild_solves_vacuum_einstein
assert_pure_kernel PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar.rindler_unruh_kms_temperature
assert_pure_kernel PhysProof.InformationThermodynamics.LandauerAssumptionRefutations.landauer_three_assumptions_pairwise_sharp
assert_pure_kernel PhysProof.ItFromBit.levelTheory_ball_isomorphic_to_qubit_mState
assert_pure_kernel PhysProof.ItFromBit.busch_sigma_additive_iff_traceClass_density
assert_pure_kernel PhysProof.ItFromBit.hardy_l25_uniquely_forces_N_sq
assert_pure_kernel PhysProof.ItFromBit.tensor_no_cloning_isometry
assert_pure_kernel PhysProof.Pregeometry.AlexandrovZeeman.alexandrov_zeeman_chronological
assert_pure_kernel PhysProof.Pregeometry.CurvedVolumeMetricRecovery.curved_null_cone_lorentzian_measure_isometry
assert_pure_kernel PhysProof.MyrheimMeyer4DSprinkling.ae_dimension_consistency_4D
assert_pure_kernel PhysProof.Pregeometry.QuantumCausalOrder.quantum_vs_classical_two_party_causal_order
assert_pure_kernel PhysProof.Pregeometry.SmearedCausalSetDAlembertian.smearedDAlembertian2d_tendsto_in_prob_minkowskiBox
assert_pure_kernel PhysProof.Pregeometry.TwoLayerSuppression.real_weight_dense_suppression_4d
assert_pure_kernel PhysProof.QuantumDarwinism.SpinEnvironmentDecoherence.quantum_darwinism_asymptotic_plateau_and_redundancy
assert_pure_kernel PhysProof.Physics.Gravity.BirkhoffTheorem.birkhoff_theorem_of_einstein_vacuum
assert_pure_kernel PhysProof.ChargedAndDeSitterBlackHoles.reissnerNordstrom_einstein_maxwell
assert_pure_kernel PhysProof.CurvedFieldConservation.scalarStressEnergy_conserved_on_shell
assert_pure_kernel PhysProof.CurvedNullToTensor.curved_einstein_equation_of_null_and_conservation
assert_pure_kernel PhysProof.Gravity.GravitationalEntanglementLimits.bmv_assumption_boundary_locc_vs_direct
assert_pure_kernel PhysProof.Gravity.HolographicInterferometerNoise.interferometer_refutes_blind_cell_boxcar_model
assert_pure_kernel PhysProof.Physics.Gravity.KerrGeodesics.penrose_process_energy_extraction
assert_pure_kernel PhysProof.KerrNewmanMechanics.kerrNewman_first_law
assert_pure_kernel PhysProof.Physics.Gravity.KerrVacuum.kerr_vacuum_einstein
assert_pure_kernel PhysProof.LinearizedGravitationalWaves.linearized_gw_speed_of_light
assert_pure_kernel PhysProof.Physics.Gravity.RaychaudhuriFocusing.hawking_area_nondecrease
assert_pure_kernel PhysProof.Physics.Gravity.SchwarzschildGeodesics.ppn_gamma_and_beta_eq_one_from_geodesics
assert_pure_kernel PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy.modular_casini_bekenstein_and_first_law
assert_pure_kernel PhysProof.Physics.QFT.Axioms.UnruhDeWittDetector.unruh_detector_4d_massless_equilibration
assert_pure_kernel PhysProof.Physics.QFT.FreeField.VacuumBellViolation.summers_werner_wedge_bell_supremum_eq_tsirelson
assert_pure_kernel PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.wedge_coherent_arakiRelativeEntropy
assert_pure_kernel PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy.shifted_wedge_cut_coherent_arakiRelativeEntropy
assert_pure_kernel PhysProof.CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_iff_linearized_einstein
assert_pure_kernel PhysProof.Pregeometry.CurvedDiamondMeanAction2D.expected_benincasaDowkerAction_two_tendsto_near
assert_pure_kernel PhysProof.EntropyAreaControls.wald_entropy_shift_pointwise_and_equiv
assert_pure_kernel PhysProof.QuantumGravity.Extremal5DBlackHoleCounting.microstate_matches_5D_horizonArea_div_fourG5
assert_pure_kernel PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor.normalOrderedStressAvg_eq_classicalWaveStressEnergy
assert_pure_kernel PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge.gapped_free_fermion_box_area_law_uniform_vonNeumann
assert_pure_kernel PhysProof.ItFromBit.closure_ntable_eq_relabeled_nQubitTables
assert_pure_kernel PhysProof.EntropyToGravityEndToEndChain.coherent_balance_end_to_end_chain
assert_pure_kernel PhysProof.ItFromBit.closure_table_eq_twoQubit_or_partialTranspose
assert_pure_kernel PhysProof.ItFromBit.hermitian_order_bijection_iff_lorentz_affine
assert_pure_kernel PhysProof.Pregeometry.RandomOrderGeometryRecovery.random_order_table_law_eq_iff_lorentz_dilation_minkowski
assert_pure_kernel PhysProof.Pregeometry.TwoLayerOscillatingSum.norm_twoLayerWeightSum_le_three_pow_of_norm_le_one
assert_pure_kernel PhysProof.Pregeometry.ThreeLayerOscillatingSum4D.norm_stdLayeredOscillatingSum4D_div_card_le
assert_pure_kernel PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn_stationary_iff_einstein_eq_zero
assert_pure_kernel PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness.wedge_kms_2pi_flow_iff_boost
assert_pure_kernel PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw.gapped_free_fermion_box_area_law_uniform
assert_pure_kernel PhysProof.ClausiusTraceFreeEquivalence.clausius_iff_traceFree_einstein
assert_pure_kernel PhysProof.DiffeoInvariantMatterConservation.diffeo_invariant_matter_conservation
assert_pure_kernel PhysProof.LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel
assert_pure_kernel PhysProof.PlaneRadonInjectivity.plane_radon_injective_of_memLp_two
assert_pure_kernel PhysProof.PlanesToLinearizedEinstein.linearized_einstein_iff_poincare_edge_integral_eq
assert_pure_kernel PhysProof.LinearizedEinsteinExistence.exists_nonzero_wave_admissible_einstein_solution
assert_pure_kernel PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy.wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral
assert_pure_kernel PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative.kleinGordon_poincareCover_nullRay_secondDeriv
assert_pure_kernel PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity.arakiRelativeEntropy_le_liminf
assert_pure_kernel PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity.arakiRelativeEntropy_mono_of_le
assert_pure_kernel PhysProof.Gravity.OneSurfaceFactor.entropy_has_factor
assert_pure_kernel PhysProof.Gravity.PositiveSurfaceFactor.factor_positive_iff_some_entropy
assert_pure_kernel PhysProof.Gravity.SurfaceFactorSize.rule_without_length_allows_every_size
assert_pure_kernel PhysProof.Gravity.OneNumberOnCurvedHorizons.density_everywhere_from_weighing
assert_pure_kernel PhysProof.Gravity.QuarterInThreeDimensions.weighing_gives_quarter_only_in_three_dimensions
assert_pure_kernel PhysProof.ItFromBit.closure_ntable_eq_relabeled_nQubitTables_of_connected
assert_pure_kernel PhysProof.QuantumGravity.Extremal5DEinsteinMaxwell.equalCharge_einstein_maxwell_iff
assert_pure_kernel PhysProof.Physics.QFT.FreeField.TwoCoherentWaveRelativeEntropy.two_coherent_entropy_areaAccel_iff_linearized_einstein_diff
assert_pure_kernel PhysProof.Gravity.NonBoxSurfaceFactor.entropy_has_triPrism_factor
assert_pure_kernel PhysProof.ConvergentAreaObstruction.convergentAreaSolution_araki_area_balance
assert_pure_kernel PhysProof.Gravity.RoundBodySurfaceFactor.entropy_has_roundBody_factor
assert_pure_kernel PhysProof.QuantumGravity.ThreeCharge5DSupergravity.threeCharge_stu_field_equations_iff
assert_pure_kernel PhysProof.Pregeometry.PoissonSprinklingGeometryRecovery.conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
assert_pure_kernel PhysProof.MyrheimMeyer4DPoissonConsistency.poisson_dimension_discrimination_2d_vs_4d
assert_pure_kernel PhysProof.Pregeometry.FullThreeLayerOscillatingSum4D.fullThreeLayerOscillatingAvg4D_tendsto_zero_iff
assert_pure_kernel PhysProof.Pregeometry.FullThreeLayerVsTwoDimBound.minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_pure_kernel PhysProof.ItFromBit.separable_infinite_gleason_born_rule
assert_pure_kernel PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix.freeScalar_wedge_no_density_matrix
assert_pure_kernel PhysProof.ItFromBit.levelTheory_density_matrices_all_levels
assert_pure_kernel PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy.bounded_region_coherent_arakiRelativeEntropy_tendsto_wedge
assert_pure_kernel PhysProof.QuantumGravity.Extremal5DMicrostateEntropy.microstate_family_matches_5D_horizonArea_iff_subarea_relativeEntropy
assert_pure_kernel PhysProof.OperatorAlgebraAreaOperator.harlow_theorem_1_1_equivalence
assert_pure_kernel PhysProof.Pregeometry.DeSitterFourDimensional.expected_sprinkledOperator_deSitter4_tendsto
assert_pure_kernel PhysProof.Pregeometry.CanonicalKQuasiLayerLinkSum.canonicalKQLLinkActionSum4D_div_minkowskiTwoOrderCount_tendsto_zero
assert_pure_kernel PhysProof.Pregeometry.FlatFourDimDiamondActionLimit.scaledMeanAction4D_tendsto_jointArea
assert_pure_kernel PhysProof.QuantumDarwinism.FieldCoupledClassicalityGravity.field_coupled_classicality_and_linearized_gravity
assert_pure_kernel PhysProof.ChainObservationalEquivalence.nonlinear_chain_solutions_eq_gr_solutions
assert_pure_kernel PhysProof.Pregeometry.ThreeLayerIndepPolyLowerBound4D.stdLayeredOscillatingSum4D_three_three_eventually_ge_two_pow
assert_pure_kernel PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness.metricCausalOrder_conformallyFlat_iff_precedes4
assert_pure_kernel PhysProof.Physics.Gravity.InteriorSchwarzschildStar.starPiecewiseMetric_global_solution
assert_pure_kernel PhysProof.Physics.Gravity.InteriorSchwarzschildStar.buchdahl_compactness_bound_physical
assert_pure_kernel PhysProof.Foundations.Pregeometry.CausalSetGrainTension.added_grain_identifications_lock_product
assert_pure_kernel PhysProof.Pregeometry.DeSitterFourDimensionalSingleSet.smearedSprinkledOperator4_power_tendsto_in_prob
assert_pure_kernel PhysProof.Physics.QFT.HalfSidedModularTranslation.araki_zsido_half_sided_modular_translation
assert_pure_kernel PhysProof.Physics.QFT.ChiralCurrentHalfLine.halfLine_cut_coherent_arakiRelativeEntropy
assert_pure_kernel PhysProof.Physics.QFT.ChiralIntervalRelativeEntropy.interval_cut_coherent_arakiRelativeEntropy
assert_pure_kernel PhysProof.Gravity.SmoothAndNonConvexSurfaceFactor.entropy_has_smoothAndNonConvex_factor
assert_pure_kernel PhysProof.FermionPCTAndMasslessOS.graded_pct_theorem
assert_pure_kernel PhysProof.FermionPCTAndMasslessOS.massless_family_reconstruction
assert_pure_kernel PhysProof.Pregeometry.CausalOrderGame.circleRule_consistent_and_wins_always
assert_pure_kernel PhysProof.QuantumGravity.EntropyFluctuationBound.entropy_fluctuation_sharp_oneNat_threshold
assert_pure_kernel PhysProof.Quantum.Contextuality.Cabello18.cabello18_no_noncontextual_value_assignment
assert_pure_kernel PhysProof.Quantum.Contextuality.Cabello18.cabello18_quantum_completeness_and_controls
assert_pure_kernel PhysProof.Metatheory.DeonticNonEntailment.kd_descriptive_does_not_entail_ought
assert_pure_kernel PhysProof.Metatheory.SequentialCompressorBarrier.no_computable_universal_sublinear_compressor
assert_pure_kernel PhysProof.Metatheory.AlgorithmicDenominatorUncomputable.kPlain_no_computable_factor_approx
assert_pure_kernel PhysProof.Metatheory.AlgorithmicDenominatorUncomputable.finite_probe_kPlain_table_unbounded
assert_pure_kernel PhysProof.InformationThermodynamics.JarzynskiTasakiEquality.jarzynski_tasaki_equality_second_law_and_tail
assert_pure_kernel PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.poissonSprinkling_singleSetIntervalFaithful_tendsto_one
assert_pure_kernel PhysProof.Pregeometry.SingleOrderSpacetimeIdentification.singleOrder_identifies_finite_conformallyFlat_family
assert_pure_kernel PhysProof.VariableLambdaEnergyLeak.flrw_variable_lambda_integral_and_bounds
assert_pure_kernel PhysProof.EinsteinFromClausius.exists_lightBeam
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_on_light_beams
assert_pure_kernel PhysProof.EinsteinFromClausius.vacuum_waves_cost_area_like_matter
assert_pure_kernel PhysProof.PageCurveTentBounds.haar_average_entropy_tent_bounds
assert_pure_kernel PhysProof.Metatheory.WorkspaceMonitoringChannel.bypass_info_controls_monitor_invisible_harm
assert_pure_kernel PhysProof.Metatheory.CausalInterventionSeparation.observational_compression_underdetermines_interventions
assert_pure_kernel PhysProof.CoherentAreaBalanceEquiv.coherentAreaBalance_iff_firstOrder_clausius
assert_pure_kernel PhysProof.InformationThermodynamics.QuantumStateCodebookLowerBound.pure_quantum_state_codebook_bits_lower_bound
assert_pure_kernel PhysProof.Pregeometry.RandomCausalOrderProcesses.two_party_stochastic_process_classification
assert_pure_kernel PhysProof.Pregeometry.RandomCausalOrderProcesses.three_party_stochastic_process_strict_hierarchy
assert_pure_kernel PhysProof.PointSplitStressEnergyConservation.pointSplit_stressEnergy_divergence_and_conservation
assert_pure_kernel PhysProof.PointSplitClausiusEinsteinBridge.pointSplit_clausius_iff_einstein_on_curved_patch
assert_pure_kernel PhysProof.NullCurvatureTensorRigidity.lorentzInvariant_null_curvature_scalar_eq_const_ricci
assert_pure_kernel PhysProof.ClausiusLocalCurvatureInvariance.pointwise_curvature_clausius_solutions_eq_gr_rescaled_G
assert_pure_kernel PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff.continuousCQ_ccp_iff_block_psd_and_tradeoffs
assert_pure_kernel PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff.twoMass_newtonian_jitter_decoherence_bound
assert_pure_kernel PhysProof.Physics.Quantum.GaussianOscillatorDecay.gaussian_oscillator_sqrt_invSqrt_exp_decay
assert_pure_kernel PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D.harmonic_lattice_1d_area_law
assert_pure_kernel PhysProof.InformationThermodynamics.noisy_compute_horizon_bound
assert_pure_kernel PhysProof.InformationThermodynamics.uniform_recovery_error_lower_bound
assert_pure_kernel PhysProof.Complexity.p_subset_bqp
assert_pure_kernel PhysProof.Physics.QFT.TwoHalfSidedModularPoincare2D.two_halfSided_modular_inclusions_poincare2D
assert_pure_kernel PhysProof.Pregeometry.DeSitterFourDimDiamondActionLimit.desitter4d_diamond_mean_action_limit
assert_pure_kernel PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix.no_density_operator_of_almost_central_unitaries
assert_pure_kernel PhysProof.Physics.QFT.FreeField.DoubleConeNoDensityMatrix.freeScalar_doubleCone_no_density_matrix
assert_pure_kernel PhysProof.Physics.QFT.FreeField.DoubleConeUnboundedModeEntropy.doubleCone_vacuum_finiteMode_entropy_unbounded
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_in_nine_directions
assert_pure_kernel PhysProof.EinsteinFromClausius.flat_clausius_suffices_iff_nine_directions
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_on_countable_list
assert_pure_kernel PhysProof.MetricFieldAtlas.openMetricField_nullCone_equiv_and_conformal_factor
assert_pure_kernel PhysProof.MetricFieldAtlas.openMetricField_toJacobsonData_pointwise_proportional_and_lossiness
assert_pure_kernel PhysProof.Pregeometry.SingleSetSmearingThreshold.smearedSprinkledOperator4_above_threeFifths_limit
assert_pure_kernel PhysProof.Pregeometry.SingleSetSmearingThreshold.smearedSprinkledOperator4_const_one_lower_threshold
assert_pure_kernel PhysProof.Pregeometry.SingleSetSmearingThreshold.single_point_smearing_length_threshold
assert_pure_kernel PhysProof.HigherCurvatureWeakFieldYukawa.higherCurvature_linearized_from_solutions
assert_pure_kernel PhysProof.HigherCurvatureWeakFieldYukawa.higherCurvature_static_dust_body_yukawa_strength
assert_pure_kernel PhysProof.Physics.Quantum.HarmonicLatticeAreaLawND.harmonic_lattice_nd_area_law
assert_pure_kernel PhysProof.Pregeometry.FourEventDiamondTest.fourEventStat_atomless_zero_iff_indep
assert_pure_kernel PhysProof.Physics.CondensedMatter.GaplessBundle3DAreaViolation.gapless_bundle_3d_no_uniform_area_law_vonNeumann
assert_pure_kernel PhysProof.Physics.CondensedMatter.GaplessBundle3DAreaViolation.weaklyCoupled_bundle_3d_slab_no_uniform_area_law_vonNeumann
assert_pure_kernel PhysProof.Pregeometry.FourEventOrderOnlyTest.orderOnly_fourEvent_atomless_marginals_zero_iff_indep
assert_pure_kernel PhysProof.Pregeometry.FourEventOrderOnlyTest.orderOnly_conformal_rect_zero_iff_product_and_zero_gauss_curvature
assert_pure_kernel PhysProof.Holography.EchoLineWidthBound.lorentzian_comb_tsum_eq_echo_cosine_tsum
assert_pure_kernel PhysProof.Holography.KerrAreaGrowthRatio.kerr_merger_areaGrowthRatio_upper_bound
assert_pure_kernel PhysProof.Pregeometry.FourDimDeSitterOrderingFractionGap.deSitter4DiamondLaw_exact_orderingFraction
assert_pure_kernel PhysProof.Pregeometry.FourDimDeSitterOrderingFractionGap.upright_deSitter4_unit_curvature_explicit_sample_size
assert_pure_kernel PhysProof.NeuralControl.q30_flow_step_sound
assert_pure_kernel PhysProof.NeuralControl.mlp64x64_seed101_swingup_from_start_box
assert_pure_kernel PhysProof.Gravity.SameFactorForMatter.same_factor_of_exchange
assert_pure_kernel PhysProof.Gravity.ExactEntropyNoArea.no_area_term

/--
info: 473 headlines probed: 0 refutable, 0 bumped-universe, 462/462 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises
