module

/-! Axiom Inventory Lists — Pure module registry of Mathlib-debt, frontier-research, and unlisted live axiom names. -/

@[expose] public section

namespace PhysProof.Axioms

def mathlibDebtItems : List String :=
  [
    "SymmetricPower_normedAddCommGroup_innerProductSpace",
    "ExteriorPower_normedAddCommGroup_innerProductSpace",
    "wightman_forward_tube_analyticity_axiom",
    "wightman_reconstruction_antiunitary_axiom",
    "borchers_wightman_hk_net",
    "borchers_wightman_hk_gap_transfer",
    "os_reconstruction_family_axiom",
    "transferMatrix_spectral_square_root_exists",
    "cubitt_perez_wolf_encoding",
    "cubitt_perez_wolf_encoding_computable",
    "cubitt_perez_wolf_encoding_halting",
    "constructive_yang_mills_existence_axiom",
    "mathlib_debt_limit_kernel_weak_star",
    "pathVelocity_coords",
    "pathVelocity_const_coords",
    "LieAlgValued1FormIsSmooth.placeholder",
    "LieAlgValued2FormIsSmooth.placeholder",
    "LieGroupRepIsSmooth.placeholder",
    "clebschGordan_equivariant_iso_inhabited_axiom",
    "finite_lattice_gap_decidable_axiom",
    "freeScalarField_separable_axiom",
    "freeScalarField_poincareRep_axiom",
    "freeScalarField_poincareRep_mul_axiom",
    "freeScalarField_poincareRep_one_axiom",
    "freeScalarField_poincareRep_unitary_axiom",
    "freeScalarField_vacuum_invariant_axiom",
    "freeScalarField_vacuum_unique_axiom",
    "freeScalarField_energyMomentumOp_axiom",
    "freeScalarField_momentum_selfAdjoint_axiom",
    "freeScalarField_spectralMeasureH_axiom",
    "freeScalarField_jointSpectralMeasure_axiom",
    "freeScalarField_spectralCondition_axiom",
    "freeScalarField_poincareRep_domain_axiom",
    "freeScalarField_covariance_axiom",
    "freeScalarField_translations_generated_axiom",
    "freeScalarField_locality_axiom",
    "baez_huerta_commutative_axiom",
    "spectralPVM_exists_axiom",
    "cameron_martin_withDensity_axiom",
    "son_simple_axiom",
    "psu_simple_axiom",
    "uniq_through_adapter",
    "minlos_extension_axiom",
  ]

def mathlibDebtCount : Nat := mathlibDebtItems.length

def frontierResearchItems : List String :=
  [
    "BarrettCraneAmplitudeHolds.placeholder",
    "EPRLAmplitudeHolds.placeholder",
    "SpinfoamPartitionFunctionHolds.placeholder",
    "SpinfoamReggeLimitHolds.placeholder",
    "BDActionContinuumLimitHolds.placeholder",
    "CdtPhaseStructureHolds.placeholder",
    "CdtSpectralDimensionReductionHolds.placeholder",
    "SpontaneousDimensionalReductionHolds.placeholder",
    "SprinklingExpectedCountHolds.placeholder",
    "BitCountDeterminesDimensionHolds.placeholder",
    "BondIsBekenstein.placeholder",
    "HauptvermutungHolds.placeholder",
    "CheegerMullerSchraderHolds.placeholder",
    "VolumeOperatorSelfAdjointHolds.placeholder",
    "CausallyConvexM.placeholder",
    "HasCauchySurfaceP.placeholder",
    "IsGloballyHyperbolicP.placeholder",
    "ContinuumLimitImpliesPoincareHolds.placeholder",
    "WilsonActionClassicalLimitHolds.placeholder",
    "WickTwoPointCompatible.placeholder",
    "IsPerfectHaPPY.placeholder",
    "MalamentTheoremHolds.placeholder",
    "KleitmanRothschildHolds.placeholder",
    "MyrheimMeyerDimensionHolds.placeholder",
    "MyrheimMeyer2dHolds.placeholder",
    "RideoutSorkinClassificationHolds.placeholder",
    "ReggeParallelsWilsonHolds.placeholder",
    "SpinNetworkFromTriangulationHolds.placeholder",
    "SpinNetworkHolonomyHolds.placeholder",
    "SpinfoamBoundaryHolds.placeholder",
    "SpinfoamCompositionHolds.placeholder",
    "SpinfoamCosmologicalConstantHolds.placeholder",
    "MeraEntanglementAreaLawHolds.placeholder",
    "LawWithoutLawHolds.placeholder",
    "PreservesOrientationM.placeholder",
    "ItFromBitHandlesContinuousSymmetriesHolds.placeholder",
    "ElitzurTheoremHolds.placeholder",
    "FmsMechanismHolds.placeholder",
    "PatiSalamSpinIsomorphismHolds.placeholder",
    "Spin10SpinorAnomalyFreeHolds.placeholder",
    "BekensteinVerificationBoundHolds.placeholder",
    "ConnesTraceFormulaHolds.placeholder",
    "MontgomeryPairCorrelationHolds.placeholder",
    "HolographicPrincipleHolds.placeholder",
    "BoussoBoundHolds.placeholder",
    "CasiniBoundHolds.placeholder",
    "EntanglementIsGeometryHolds.placeholder",
    "VerlindeEntropicGravityHolds.placeholder",
    "HartleHawkingNoBoundaryHolds.placeholder",
    "PageWoottersMechanismHolds.placeholder",
    "WdwVsStoneHolds.placeholder",
    "PregeometryThesisHolds.placeholder",
    "BitsToGeometryHolds.placeholder",
    "GeometryToGravityHolds.placeholder",
    "GravityToMatterHolds.placeholder",
    "BootstrapHolds.placeholder",
    "UniverseBitCountBoundHolds.placeholder",
    "ConstructorRetainsAbility.placeholder",
    "riemann_hypothesis_axiom",
  ]

def frontierResearchCount : Nat := frontierResearchItems.length

def activeMathlibDebtItems : List String :=
  [
    "wightman_forward_tube_analyticity_axiom",
    "wightman_reconstruction_antiunitary_axiom",
    "borchers_wightman_hk_net",
    "borchers_wightman_hk_gap_transfer",
    "constructive_yang_mills_existence_axiom"
  ]

def retiredMathlibDebtItems : List String :=
  [
    "SymmetricPower_normedAddCommGroup_innerProductSpace",
    "ExteriorPower_normedAddCommGroup_innerProductSpace",
    "mathlib_debt_limit_kernel_weak_star",
    "pathVelocity_coords",
    "pathVelocity_const_coords",
    "LieGroupRepIsSmooth.placeholder",
    "finite_lattice_gap_decidable_axiom",
    "freeScalarField_separable_axiom",
    "freeScalarField_poincareRep_axiom",
    "freeScalarField_poincareRep_mul_axiom",
    "freeScalarField_poincareRep_one_axiom",
    "freeScalarField_poincareRep_unitary_axiom",
    "freeScalarField_vacuum_invariant_axiom",
    "freeScalarField_vacuum_unique_axiom",
    "freeScalarField_energyMomentumOp_axiom",
    "freeScalarField_momentum_selfAdjoint_axiom",
    "freeScalarField_spectralMeasureH_axiom",
    "freeScalarField_jointSpectralMeasure_axiom",
    "freeScalarField_spectralCondition_axiom",
    "freeScalarField_poincareRep_domain_axiom",
    "freeScalarField_covariance_axiom",
    "freeScalarField_translations_generated_axiom",
    "freeScalarField_locality_axiom",
    "clebschGordan_equivariant_iso_inhabited_axiom",
    "baez_huerta_commutative_axiom",
    "spectralPVM_exists_axiom",
    "cameron_martin_withDensity_axiom",
    "son_simple_axiom",
    "psu_simple_axiom",
    "minlos_extension_axiom",
    "cubitt_perez_wolf_encoding",
    "cubitt_perez_wolf_encoding_computable",
    "cubitt_perez_wolf_encoding_halting",
    "uniq_through_adapter",
    "transferMatrix_spectral_square_root_exists",
    "LieAlgValued1FormIsSmooth.placeholder",
    "LieAlgValued2FormIsSmooth.placeholder",
    "os_reconstruction_family_axiom"
  ]

def activeMathlibDebtCount : Nat := activeMathlibDebtItems.length

def retiredMathlibDebtCount : Nat := retiredMathlibDebtItems.length

def constructiveQftUnlistedAxioms : List String :=
  [ "OSHamiltonian_axiom"
  ]

def lieGutUnlistedAxioms : List String :=
  [ "compact_simple_classification"
  ]

def gaugePrivateUnlistedAxioms : List String :=
  []

def metatheoryUnlistedAxioms : List String :=
  [ "typeCheck_sound",
    "correspondence_falsifier_specified_to_H1",
    "correspondence_falsifier_axiom_discharged_to_H2"
  ]

def foundationsUnlistedAxioms : List String :=
  []

def unlistedLiveAxiomItems : List String :=
  [
    "OSHamiltonian_axiom",
    "compact_simple_classification",
    "typeCheck_sound",
    "correspondence_falsifier_specified_to_H1",
    "correspondence_falsifier_axiom_discharged_to_H2"
  ]

def unlistedLiveAxiomCount : Nat := unlistedLiveAxiomItems.length

abbrev frontierResearchAxiomNames : List String := frontierResearchItems

def retiredFrontierResearchItems : List String :=
  [ "MyrheimMeyer2dHolds.placeholder",
    "Spin10SpinorAnomalyFreeHolds.placeholder",
    "WilsonActionClassicalLimitHolds.placeholder",
    "IsPerfectHaPPY.placeholder",
    "HasCauchySurfaceP.placeholder",
    "ElitzurTheoremHolds.placeholder",
    "PatiSalamSpinIsomorphismHolds.placeholder",
    "SprinklingExpectedCountHolds.placeholder",
    "MyrheimMeyerDimensionHolds.placeholder",
    "CasiniBoundHolds.placeholder",
    "ConstructorRetainsAbility.placeholder",
    "FmsMechanismHolds.placeholder",
    "BekensteinVerificationBoundHolds.placeholder",
    "PageWoottersMechanismHolds.placeholder",
    "MeraEntanglementAreaLawHolds.placeholder",
    "WickTwoPointCompatible.placeholder",
    "IsGloballyHyperbolicP.placeholder",
    "CausallyConvexM.placeholder",
    "PreservesOrientationM.placeholder",
    "WdwVsStoneHolds.placeholder",
    "SpinNetworkHolonomyHolds.placeholder",
    "SpinNetworkFromTriangulationHolds.placeholder",
    "VerlindeEntropicGravityHolds.placeholder",
    "VolumeOperatorSelfAdjointHolds.placeholder",
    "SpinfoamCompositionHolds.placeholder",
    "RideoutSorkinClassificationHolds.placeholder",
    "BondIsBekenstein.placeholder",
    "HolographicPrincipleHolds.placeholder",
    "EntanglementIsGeometryHolds.placeholder",
    "PregeometryThesisHolds.placeholder",
    "BitsToGeometryHolds.placeholder",
    "GeometryToGravityHolds.placeholder",
    "GravityToMatterHolds.placeholder",
    "BootstrapHolds.placeholder",
    "UniverseBitCountBoundHolds.placeholder",
    "SpontaneousDimensionalReductionHolds.placeholder",
    "LawWithoutLawHolds.placeholder",
    "BitCountDeterminesDimensionHolds.placeholder",
    "ReggeParallelsWilsonHolds.placeholder",
    "CdtPhaseStructureHolds.placeholder",
    "CdtSpectralDimensionReductionHolds.placeholder",
    "HartleHawkingNoBoundaryHolds.placeholder",
    "ItFromBitHandlesContinuousSymmetriesHolds.placeholder",
    "KleitmanRothschildHolds.placeholder",
    "SpinfoamBoundaryHolds.placeholder",
    "BarrettCraneAmplitudeHolds.placeholder",
    "BDActionContinuumLimitHolds.placeholder" ]

def activeFrontierResearchItems : List String :=
  frontierResearchItems.filter (fun name => !retiredFrontierResearchItems.contains name)

def allLiveAxiomItems : List String :=
  activeMathlibDebtItems ++ activeFrontierResearchItems ++ unlistedLiveAxiomItems

def allLiveAxiomCount : Nat := allLiveAxiomItems.length

def vendoredLiveAxiomItems : List String := []

end PhysProof.Axioms

end
