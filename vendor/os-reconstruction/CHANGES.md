# Changes from the source

Source: https://github.com/xiyin137/OSreconstruction, commit `cf0904e34a7c146a9f312f601e3707dca4a87697`, Apache-2.0.

Files: 7 adapted, 2 added, 456 modified, 217 format only. Declarations and modules that PhysProof does not use were removed by `trim.py`.

Every file is stored in Lean's plain format instead of the sealed `module` format: the lines `module` and `@[expose] public section` are gone, and `public import` became `import`. Lean maps a sealed file five times and a plain file once, and Linux allows 65,530 mappings per process. In the files counted as format only, nothing else changed.

Lean unfolds more in the plain format, so some proofs ran out of time or no longer matched. They were rewritten; the text of every statement is unchanged:

- `OSReconstruction/ComplexLieGroups/Connectedness/ComplexInvariance/Core.lean`
- `OSReconstruction/ComplexLieGroups/DifferenceCoordinates.lean`
- `OSReconstruction/ComplexLieGroups/SOConnected.lean`
- `OSReconstruction/SCV/DistributionalEOWKernel.lean`
- `OSReconstruction/SCV/FourierLaplaceCore.lean`
- `OSReconstruction/SCV/PaleyWienerSchwartz.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialDistributionOrbit.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapBoundedGerm.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapContinuity.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapRealEdge.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapTranslation.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPartialKernelFactorization.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialSelectedBlockPairing.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVICoupledSourceDecay.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIProductionRadialGevrey.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIProductionRadialGlobal.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIProductionRadialRealEdge.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIUniformWeightedL1Degree.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketRootedA0TranslatedFields.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketRootedCanonicalFields.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketRootedHolomorphicSmearing.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVMovingSliceChart.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVOneParticleTranslatedMixedDeltaProducer.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIINarrowTimeStageChart.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIOrderedProductMultiGapPacketGrowth.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIProductTensorSourceCurrent.lean`
- `OSReconstruction/Wightman/Reconstruction/WickRotation/Section43SpectralFactorization.lean`
- `OSReconstruction/Wightman/SpectralEquivalence.lean`
- `OSReconstruction/vNA/Bochner/SemigroupRoots.lean`

The lists compare declaration headings (name, arguments, statement) as text. Removed declarations are not listed.

## Added files

- `OSReconstruction/Wightman/Reconstruction/WickRotation/Section43FlattenedTensor.lean`
- `OSReconstruction/ChronologicalCore.lean`

## Adapted files

- `OSReconstruction/PhysProofBridge/PointCoincidence.lean`
- `OSReconstruction/PhysProofBridge/Generators.lean`
- `OSReconstruction/PhysProofBridge/BoostFlow.lean`
- `OSReconstruction/PhysProofBridge/ConeDuality.lean`
- `OSReconstruction/PhysProofBridge/BoostFrequency.lean`
- `OSReconstruction/PhysProofBridge/ConeTransport.lean`
- `OSReconstruction/PhysProofBridge/StageDerivative.lean`

## Files with changed or added headings

### `OSReconstruction/SCV/SchwartzComplete.lean`
- Changed: `tempered_apply_tendsto_of_tendsto_filter`

### `OSReconstruction/SCV/IdentityTheorem.lean`
- Changed: `identity_theorem_SCV`
- Added: `DifferentiableOn.analyticOnNhd_of_finiteDimensional_osr`

### `OSReconstruction/SCV/DistributionalUniqueness.lean`
- Changed: `differentiableOn_realMollify_tubeDomain`

### `OSReconstruction/GeneralResults/SchwartzFubini.lean`
- Changed: `clm_polyGrowth_of_seminorm_polyGrowth`, `integrable_schwartz_fubini_finset_sum_seminorm_weight`

### `OSReconstruction/SCV/PaleyWienerSchwartz.lean`
- Changed: `multiDimPsiExpCLM_apply`

### `OSReconstruction/Wightman/Spacetime/Metric.lean`
- Changed: `mul_self`

### `OSReconstruction/Wightman/Groups/Lorentz.lean`
- Changed: `first_column_timelike`

### `OSReconstruction/Wightman/OperatorDistribution.lean`
- Changed: `translationGroup`

### `OSReconstruction/Wightman/WightmanAxioms.lean`
- Changed: `exists_continuousMultilinear_ofSeparatelyContinuous`

### `OSReconstruction/Wightman/Reconstruction/Core.lean`
- Changed: `coincidenceLocus_one_eq_empty`, `VanishesToInfiniteOrderOnCoincidence`, `VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint`, `VanishesToInfiniteOrderOnCoincidence.zero`, `VanishesToInfiniteOrderOnCoincidence.compCLMOfContinuousLinearEquiv`, `VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion`, `contDiff_timeReflectionN`, `VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion`
- Added: `EqualTimeLocus`, `not_mem_EqualTimeLocus_of_mem_OrderedPositiveTimeRegion`, `not_mem_EqualTimeLocus_of_mem_OrderedNegativeTimeRegion`, `mem_EqualTimeLocus_precomp_equiv`

### `OSReconstruction/Specification.lean`
- Changed: `OSArityLinearGrowthCondition`, `OSLinearGrowthCondition`
- Added: `ReflectedChronologicalRegion`, `DirectionalBranch`, `ChronologicalSchwingerData`

### `OSReconstruction/Wightman/Reconstruction/SliceIntegral.lean`
- Changed: `contDiff_intervalPiece`, `fderiv_fiberwiseAntiderivRaw_eq_sum`, `decay_fiberwiseAntiderivRaw`

### `OSReconstruction/Wightman/Reconstruction/TranslationInvariantSchwartz.lean`
- Changed: `iteratedFDeriv_cutoff_compl_radius_add_one_eq_zero_on_closedBall`

### `OSReconstruction/Wightman/Reconstruction/SchwingerOS.lean`
- Changed: `SchwartzNPoint.osConjRLM`, `OSInnerProduct_hermitian`, `osInner`, `osInner_zero_right`, `osInner_add_right`, `osInner_add_left`, `osInner_smul_right`, `osInner_smul_left`, `osInner_neg_right`, `osInner_neg_left`, `osInner_sub_right`, `osInner_sub_left`, `osInner_hermitian`, `osInner_nonneg_self`, `osInner_quadratic_re`, `null_osInner_zero`, `osInner_eq_sum_right_singles`, `osInner_expand_diff`, `osBorchersSetoid`, `OSPreHilbertSpace`, `OSPreHilbertSpace.innerProduct`
- Added: `ChronologicalSchwingerData.schwingerCLM`, `ChronologicalSchwingerData.productTensorSchwingerMLM`, `ChronologicalSchwingerData.productTensorSchwingerMLM_apply`

### `OSReconstruction/Wightman/Reconstruction/DenseCLM.lean`
- Changed: `clm_eq_of_eq_on_productTensor`

### `OSReconstruction/Wightman/Reconstruction/SchwartzDensity.lean`
- Added: `_root_.SchwartzMap.dense_hasCompactSupport_osr`

### `OSReconstruction/Wightman/Reconstruction/ForwardTubeDistributions.lean`
- Changed: `continuous_minkowskiNormSq_ForwardTubeDistributions`

### `OSReconstruction/ComplexLieGroups/Complexification.lean`
- Changed: `isClosed_range_val`

### `OSReconstruction/ComplexLieGroups/BHWCore.lean`
- Changed: `isOpen_forwardTube`

### `OSReconstruction/ComplexLieGroups/DifferenceCoordinates.lean`
- Changed: `isOpen_inOpenForwardCone`

### `OSReconstruction/ComplexLieGroups/Connectedness/Action.lean`
- Changed: `instContinuousSMulComplexLorentzCfg`

### `OSReconstruction/ComplexLieGroups/Connectedness/OrbitSetBasic.lean`
- Changed: `continuous_complexLorentzAction_fst`

### `OSReconstruction/ComplexLieGroups/Connectedness/ForwardTubeDomain.lean`
- Changed: `continuous_complexLorentzAction_snd`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/Section43FourierLaplaceSpatialDensity.lean`
- Changed: `dense_section43Spatial_hasCompactSupport`

### `OSReconstruction/SCV/DistributionalEOWDbar.lean`
- Changed: `integral_mul_dbarSchwartzCLM_right_eq_neg_left`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIProductTensorSourceCurrent.lean`
- Changed: `section43SchwingerFullCutoffCLM`, `section43SchwingerFullCutoffProductMultilinear`, `section43SchwingerFullCutoffProductMultilinear_apply`, `section43SchwingerTimeSpatialCutoffPairing`, `section43SchwingerTimeSpatialCutoffSpatialCLM`, `section43SchwingerTimeSpatialCutoffSpatialCLM_apply`

### `OSReconstruction/SCV/EuclideanWeylPoisson.lean`
- Changed: `fderiv_radial_chain_product_basisFun`

### `OSReconstruction/SCV/DistributionalEOWRegularity.lean`
- Changed: `four_dbar_dzSchwartzCLM_eq_real_imag_second`

### `OSReconstruction/SCV/EuclideanWeylOpen.lean`
- Changed: `euclideanWeylOpenRepresentative_uniform_compact_bound`, `euclideanDistribution_representation_of_finite_partition_for_test`, `distribution_representation_of_finite_partition_for_test`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanE0FiniteSeminorm.lean`
- Changed: `exists_zeroDiagonalSchwinger_finsetSeminormBound`, `exists_zeroDiagonalSchwinger_boundedArity_finsetSeminormBound`, `exists_zeroDiagonalSchwinger_evenArity_finsetSeminormBound`

### `OSReconstruction/vNA/Bochner/SemigroupRoots.lean`
- Changed: `continuousOn_nnrpow_pos`

### `OSReconstruction/vNA/Spectral/SelfAdjointFunctionalViaRMK.lean`
- Changed: `selfAdjointSpectralFunctionalCc`

### `OSReconstruction/vNA/Spectral/ComplexSemigroup.lean`
- Changed: `spectralSemigroupComplex_jointlyContinuousOn`

### `OSReconstruction/ComplexLieGroups/Connectedness/ComplexInvariance/OrbitSetN1Geometry.lean`
- Changed: `continuous_onePointQuadricFn_wScalarE0`

### `OSReconstruction/ComplexLieGroups/Connectedness/BHWPermutation/LorentzSliceBoundary.lean`
- Changed: `dotCLM_apply`

### `OSReconstruction/SCV/DistributionalEOWRepresentative.lean`
- Changed: `exists_local_schwartz_representative_eq_on_open`

### `OSReconstruction/SCV/HeadFiberAntiderivInterval.lean`
- Changed: `contDiff_intervalPiece`

### `OSReconstruction/SCV/HeadFiberAntiderivDecay.lean`
- Changed: `fderiv_headFiberAntiderivRaw_eq_sum`, `decay_headFiberAntiderivRaw`

### `OSReconstruction/Wightman/Reconstruction/UniversalProjection.lean`
- Changed: `exists_orthogonal_matrix_with_first_row`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanSemigroup.lean`
- Changed: `EuclideanSemigroup`, `exists_norm_os_pairing_term_timeShift_le_polynomial`, `exists_norm_OSInnerProduct_right_timeShift_le_polynomial`, `schwinger_shift_tensor_eq`, `OSInnerProduct_timeShift_eq`, `timeShiftPositiveTimeBorchers_respects_equiv`, `osTimeShift`, `osTimeShift_semigroup`, `osTimeShiftLinear`, `osTimeShiftLinear_semigroup`, `osTimeShiftLinear_inner_eq`, `osTimeShiftLinear_positive`, `osTimeShiftLinear_norm_sq_eq_re_inner_double`, `osTimeShiftLinear_multipleReflection_ineq`, `exists_norm_osTimeShiftLinear_le_polynomial_of_repr`, `exists_norm_osTimeShiftLinear_le_polynomial`, `osTimeShiftLinear_contraction`, `euclideanSemigroup_of_OS`, `OSHilbertSpace`, `instSemiringOSHilbertEnd`, `instAlgebraRealOSHilbertEnd`, `osTimeShiftContinuous`, `osTimeShiftContinuous_apply`, `osTimeShiftHilbert`, `osTimeShiftHilbert_coe`, `osTimeShiftHilbert_contraction`, `osTimeShiftLinear_apply_inner_self_real_nonneg`, `osTimeShiftHilbert_apply_inner_self_real_nonneg`, `osTimeShiftHilbert_isPositive`, `osTimeShiftHilbert_isSelfAdjoint`, `osTimeShiftHilbert_nonneg`, `osTimeShiftHilbert_norm_le_one`, `spectrum_osTimeShiftHilbert_subset_Icc`, `osTimeShiftHilbertOfOS`, `osTimeShiftHilbert_eq_ofOS`, `osTimeShiftHilbertOfOS_coe`, `osTimeShiftHilbertOfOS_contraction`, `osTimeShiftHilbertOfOS_apply_inner_self_real_nonneg`, `osTimeShiftHilbertOfOS_isPositive`, `osTimeShiftHilbertOfOS_isSelfAdjoint`, `osTimeShiftHilbertOfOS_nonneg`, `osTimeShiftHilbertOfOS_norm_le_one`, `spectrum_osTimeShiftHilbertOfOS_subset_Icc`, `osiiOriginalOSHilbertComplex`, `differentiableOn_osiiOriginalOSHilbertComplex_inner`, `continuousOn_osiiOriginalOSHilbertComplex`, `continuousOn_osiiOriginalOSHilbertComplex_apply`, `continuousOn_osiiOriginalOSHilbertComplex_jointly`, `osiiOriginalOSHilbertComplex_norm_le`, `osTimeShiftHilbertComplex`, `OSInnerProduct_single_right_timeShift`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanSpatialMomentum.lean`
- Changed: `schwinger_translate_tensor_eq_of_spatial_local`, `positiveTime_osInner_spatial_translate_eq`, `spatialTranslatePositiveTimeBorchers_respects_equiv`, `osSpatialTranslate`, `osSpatialTranslateLinear`, `osSpatialTranslateLinear_inner_eq`, `osSpatialTranslateLinear_norm_eq`, `osSpatialTranslateContinuous`, `osSpatialTranslateContinuous_apply`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanBase.lean`
- Changed: `flatDiffBlockRealLM_apply`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIITimeSpatialCurrying.lean`
- Changed: `continuousOn_osiiMovingSpatialSlicePairing`, `existsUnique_osiiSpatialDistribution_of_compactSupport_tendsto_of_pointwiseBounded`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVMovingSliceChart.lean`
- Changed: `continuous_finsetSpatialSchwartzSeminorm`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIPositiveTimeHilbertSource.lean`
- Changed: `osPreHilbert_coe_add`, `osPreHilbert_coe_smul`, `osiiPositiveTimeSingleVectorLinear`, `osiiPositiveTimeSingleVectorLinear_norm_sq`, `continuous_osiiPositiveTimeSingleVectorLinear`, `osiiPositiveTimeSingleVectorCLM`, `osiiPositiveTimeSingleVectorCLM_apply`, `osiiPositiveTimeSingleVectorCLM_inner_eq_schwinger`, `osiiPositiveTimeSingleVectorCLM_norm_sq`, `osiiPositiveTimeSingleSemigroupPairingRightCLM`, `osiiPositiveTimeSingleSemigroupPairingRightCLM_apply`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIComplexSemigroupContraction.lean`
- Changed: `originalOSHilbertComplex_ofReal_eq_nnrpow`, `originalOSHilbertComplex_ofReal_isSelfAdjoint`, `originalOSHilbertComplex_ofReal_add`, `osiiOriginalOSHilbertComplex_adjoint`, `originalOSHilbertComplex_add_ofReal_left`, `osiiOriginalOSHilbertComplex_add`, `osiiOriginalOSHilbertComplex_norm_le_one`, `osiiOriginalOSHilbertComplex_inner_halfShift`, `osiiOriginalOSHilbertComplex_inner_halfShift_self`, `norm_osiiOriginalOSHilbertComplex_inner_shift_le`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIPositiveTimeHilbertRealEdge.lean`
- Changed: `osiiOriginalOSHilbertShift_semigroup`, `osiiOriginalOSHilbertShift_single_eq`, `continuous_osiiOriginalOSHilbertShift_single`, `osiiOriginalOSHilbertShift_rational_eq_nnrpow`, `osiiOriginalOSHilbertComplex_ofReal_eq_nnrpow`, `osiiOriginalOSHilbertShift_single_eq_nnrpow`, `osiiOriginalOSHilbertComplex_ofReal_single_eq_shift`, `osiiOriginalOSBorchersVector_eq_sum_single`, `osiiOriginalOSHilbertComplex_ofReal_eq_shift`, `osiiOriginalOSPositiveTimeRealShiftPairingRightCLM`, `osiiOriginalOSPositiveTimeRealShiftPairingRightCLM_eq_schwinger`, `osiiOriginalOSPositiveTimeSemigroupPairingRightCLM`, `osiiOriginalOSPositiveTimeSemigroupPairingRightCLM_apply`, `osiiOriginalOSPositiveTimeSemigroupPairing_ofReal_eq_schwinger`, `osiiPositiveTimeSingleSemigroupPairing_ofReal_eq_realShift`, `osiiPositiveTimeSingleSemigroupPairing_ofReal_eq_schwinger_all`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIEuclideanRotationSource.lean`
- Changed: `VanishesToInfiniteOrderOnCoincidence.translateSchwartzNPoint_iff`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIEuclideanDirectionSemigroup.lean`
- Changed: `branchOfOS`, `branch`, `branch_eq_branchOfOS`, `branchOfOS_differentiableOn`, `norm_branchOfOS_le`, `branchOfOS_eq_of_source_eq`, `branch_eq_of_source_eq`, `branch_differentiableOn`, `branchOfOS_ofReal_eq_unrotated_schwinger`, `compensatedFrozen_branchOfOS_selected_eq_common_schwinger`, `compensatedFrozen_branch_selected_eq_common_schwinger`, `compensatedFrozen_branch_congr_of_eq_off_selected`
- Added: `tsupport_conj_tensorProduct_subset_split`, `mem_reflectedChronologicalRegion_of_split_neg_pos`, `not_mem_EqualTimeLocus_of_reflectedChronological`, `vanishes_of_tsupport_subset_reflectedChronological`, `time_lt_of_all_axisPair`, `orderedPositive_of_all_axisPair`, `orderedNegative_of_all_axisPair`, `osiiAxisPairDirection`, `osiiDirectionalLeftCLM`, `osiiDirectionalRightCLM`, `OSIISourceNorm`, `osiiSourceNorm_left`, `osiiSourceNorm_right`, `_root_.DirectionalBranch.continuousOn_inner_evolution`, `commonRealSource_tsupport_reflectedChronological`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairParametricBranch.lean`
- Changed: `matchingLogBranch`, `matchingLogBranch_real_edge_eq_common`, `matchingLogBranch_congr_of_eq_off_selected`, `OSIIAxisPairSemigroupPacketFamily`, `toSemigroupPacketFamily`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairMZApproximation.lean`
- Changed: `isOpen_osiiAxisPairLogDomain`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairSourcewiseMZ.lean`
- Changed: `integralMultilinearMap`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairMultiGapSourcewiseMZ.lean`
- Changed: `isOpen_osiiAxisPairMultiGapLogDomain`, `toMultilinearMapAt`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairMultiGapSemigroupPacket.lean`
- Changed: `branch`, `branch_differentiableOn`, `OSIIAxisPairMultiGapSemigroupPacketFamily`, `ofCompensatedFrozenDependent`, `ofCompensatedFrozenDependentOfOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairChronologicalTranslation.lean`
- Changed: `osiiSchwinger_ofClassical_eq_of_reindex_finCongr`, `osiiAxisPairChronologicalUncutSplitSource_schwinger_eq_productTensor`, `osiiSchwinger_translateSchwartzNPoint_eq`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIOrderedProductMultiGapPacket.lean`
- Changed: `OSIIChronologicalCompactFactors.packet_commonRealSource_schwinger_eq`, `OSIIChronologicalCompactFactors.chronologicalTranslated_productTensor_vanishes`, `OSIIChronologicalCompactFactors.multiGapPacketFamily`
- Added: `OSIIChronologicalCompactFactors.packet_commonRealSource_tsupport`, `OSIIChronologicalCompactFactors.packet_commonRealSource_vanishes`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVITestedTimeBoundary.lean`
- Changed: `hasDerivAt_sliceJet`, `tendsto_testedBoundaryValue`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIMixedBoundary.lean`
- Changed: `continuous_mixedBoundaryBilinearMap`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVReflectedTaylor.lean`
- Changed: `positiveTimeTaylorScalarGram`, `positiveTimeTaylorGramData`, `positiveTimeTaylorGramData_homogeneousTerm`, `positiveTimeTaylorGramData_scalarGram`, `positiveTimeTaylorGramData_partialSum_eq`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVSourceTaylor.lean`
- Changed: `scalarGram`, `ReflectedSourceCauchyCompatibility`, `positiveTimeTaylorScalarGram_homogeneousSource`, `reflectedCauchy_multiIndexTerm_append_eq`, `positiveTimeTaylorScalarGram_homogeneousSource_eq_cauchyScalarGram`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVSourceDerivatives.lean`
- Changed: `normalizedSourceMultiDerivativeCLM_apply`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIA0LocalSchwinger.lean`
- Changed: `osiiA0LocalCutoff_mul_mem_zeroDiagonal`, `osiiA0LocalCutoffZeroCLM`, `osiiA0LocalCutoffZeroCLM_coe`, `osiiA0LocalCutoffSchwingerCLM`, `osiiA0LocalCutoffTimeShellCLM`, `osiiA0LocalCutoffTimeShellCLM_apply`, `osiiA0_osConjTensorProduct_tsupport_disjoint_coincidence_of_ordered`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVReducedSchwinger.lean`
- Changed: `reducedTimeCutoffWeight_tsupport_disjoint`, `reducedTimeCutoffSchwingerCLM`, `reducedTimeCutoffSchwingerCLM_translation_invariant`, `exists_reducedTimeCutoffSchwingerCLM`, `reducedTimeCutoffSchwingerCLM_apply_eq_of_one_on_tsupport`, `exists_reducedTimeCutoffSchwingerCLM_recover`, `schwinger_eq_of_diffVarReduction_eq`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVCanonicalReducedSchwinger.lean`
- Changed: `canonicalReducedTimeCutoffSchwingerCLM`, `canonicalReducedTimeCutoffSchwingerCLM_factors`, `canonicalReducedTimeCutoffSchwingerCLM_apply_diffVarReduction_eq_of_cutoff`, `exists_canonicalReducedTimeCutoffSchwingerCLM_family_displacement_germ_of_compactCarrier_subset_open`, `exists_unitBoundedCanonicalReducedTimeCutoffSchwingerCLM_family_displacement_germ_of_compactCarrier_subset_open`, `exists_canonicalReducedTimeCutoffSchwingerCLM_family_displacement_germ`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVReflectedSchwingerGerm.lean`
- Changed: `schwinger_reindex_finCongr`, `mixedReflectedChronologicalSource_schwinger_eq_raw`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVHilbertVectorField.lean`
- Changed: `partialSum`, `partialSum_eq_source`, `partialSum_eq_gramData`, `partialSum_zero_of_one_le`, `limit_zero_eq_source`, `differentiable_partialSum`, `uniformCauchySeqOn_partialSum_of_reflectedPolydisc`, `exists_holomorphicField_of_reflectedPolydisc`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVSemigroupMixedPairing.lean`
- Changed: `osiiSemigroupMixedHilbertPairing`, `differentiableOn_osiiSemigroupMixedHilbertPairing`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorCoordinates.lean`
- Changed: `generatorSemigroupCandidate`, `differentiableOn_generatorSemigroupPairing`, `differentiableOn_generatorSemigroupCandidate`, `generatorSemigroupCandidate_apply`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorSpatialModes.lean`
- Changed: `generatorSpatialHermiteModeOfOS`, `generatorSpatialHermiteMode`, `differentiableOn_generatorSpatialHermiteModeOfOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVOneSidedTaylorRealEdge.lean`
- Changed: `inner_holomorphicField_eq_localRightScalar_of_norm_lt`, `eq_of_norm_sq_eq_and_inner_eq_inner_self`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorRealEdge.lean`
- Changed: `HasPositiveTimeSourceRealEdge`, `generatorSemigroupPairing_positiveReal_eq_schwinger`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVPositiveTimeSourceRealEdge.lean`
- Changed: `eventually_holomorphicField_eq_localPositiveTimeParameterTranslate_family_of_cutoffData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVCompactTimeSource.lean`
- Changed: `osiiA0TemperateCutoff_mul_mem_zeroDiagonal`, `osiiA0TemperateCutoffZeroCLM`, `osiiA0TemperateCutoffZeroCLM_coe`, `osiiA0TemperateCutoffZeroCLM_apply_eq_of_one_on_tsupport`, `osiiA0TemperateCutoffSchwingerCLM`, `osiiA0TemperateCutoffSchwingerCLM_apply_eq_of_one_on_tsupport`, `finAppend_not_mem_coincidence_of_neg_pos`, `osiiA0TwoBlockTimeMarginCutoff_tsupport_disjoint_coincidence`, `exists_twoBlockTimeMarginCutoff_one_on_reflectedTranslation_germ`, `exists_twoBlockTimeMarginCutoff_one_on_reflectedTranslation_family_germ`, `exists_twoBlockTimeMarginCutoff_one_on_mixedReflectedTranslation_family_germ`, `osiiA0TemperateCutoffSchwingerCLM_normalized_reflectedProduct_eq`, `osiiA0TemperateCutoffSchwingerCLM_homogeneousSource_eq`, `reflectedSourceCauchyCompatibility_of_realEdge_compactTime`, `exists_holomorphicField_of_realEdge_compactTime`, `norm_sq_holomorphicField_eq_reflectedScalar_of_compatibility_of_hasSum`, `norm_sq_holomorphicField_eq_reflectedScalar_of_compatibility_of_norm_lt`, `eventually_norm_sq_holomorphicField_eq_reflectedScalar_family_of_compatibility`, `eventually_norm_sq_holomorphicField_eq_chronologicalTranslate_family`, `eventually_holomorphicField_eq_chronologicalTranslate_family_compactTime`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVCompactTimeReflectedSchwingerGerm.lean`
- Changed: `UniformCompactTimeMixedReflectedSourceFamilyData`, `eventually_mixedReflectedRawTranslation_vanishes_of_uniformCompactTimeSupport`, `exists_uniformCompactTimeMixedReflectedSourceFamilyData_of_sourceCarrier_subset_open`, `exists_uniformCompactTimeMixedReflectedSourceFamilyData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStageCompactTimeTaylorEndpoint.lean`
- Changed: `compactTimeSpatialTaylorPartialSumCLM`, `compactTimeSpatialTaylorPartialSumCLM_apply`, `CompactTimeSpatialSourceHilbertFieldFamilyData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVUniformCompactTimeHilbertField.lean`
- Changed: `UniformCompactTimeSourceHilbertFieldFamilyData`, `exists_uniformCompactTimeSourceHilbertFieldFamilyData_of_cauchyFamily_on_open`, `exists_uniformCompactTimeSourceHilbertFieldFamilyData_of_cauchyFamily`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVUniformMixedGram.lean`
- Changed: `mixedScalarGram`, `MixedReflectedSourceCauchyCompatibility`, `mixedReflectedCauchy_multiIndexTerm_append_eq`, `mixedScalarGram_homogeneousSource_eq_cauchyScalarGram`, `inner_partialSum_eq_mixedCauchy_squareSum`, `inner_limit_eq_of_mixedReflectedCauchyCompatibility`, `mixedReflectedSourceCauchyCompatibility_of_realEdge_compactTime_family`, `UniformCompactTimeMixedReflectedSourceStageData`, `UniformCompactTimeMixedOrderedSourceStageData`, `UniformCompactTimeMixedStageOrbitSourceData`, `toStageOrbitSourceData`, `exists_mixedReflectedCauchyPolydiscFamilyData_of_radius`, `inner_eq_mixedScalar_of_compatibility_of_hasSum`, `inner_eq_mixedScalar_of_realEdge_compactTime_of_norm_lt`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVCanonicalStageOrbitBridge.lean`
- Changed: `UniformCompactTimeMixedCanonicalCutoffStageData`, `toOrderedSourceStageData`, `toStageOrbitSourceData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVZeroGapStage.lean`
- Changed: `canonicalZeroGapReducedDistribution`, `canonicalZeroGapTimeContinuationStage`, `canonicalZeroGapPositiveRealEdgeData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVCanonicalStageEdgeInvariant.lean`
- Changed: `CanonicalReducedCompactStageEdgeData`, `HasCanonicalReducedCompactStageEdges`, `HasCanonicalReducedCompactStageEdges.positiveReal_mem_carrier`, `canonicalZeroGapTimeContinuationStage_hasCanonicalReducedCompactStageEdges`, `preservesCanonicalReducedCompactStageEdges`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairCompactSupport.lean`
- Changed: `OSIIAxisPairRotatedSourcePacket.norm_ofRotatedPositiveFrozen_branchOfOS_le`, `OSIIAxisPairRotatedSourcePacket.norm_compensatedFrozen_branchOfOS_le`, `OSIIAxisPairRotatedSourcePacket.norm_compensatedFrozen_branch_le`, `toSemigroupPacketFamily`, `flatTubeBranchCoordinateChartBound`, `norm_flatTubeBranch_coordinateChart_le`, `toSemigroupPacketFamily_realEdge`
- Added: `norm_osiiDirectionalRightCLM_translate_le`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIOrderedProductMultiGapPacketContinuity.lean`
- Changed: `continuous_osiiAxisPairChronologicalGapTranslation`, `continuous_osiiAxisPairChronologicalPointTranslationWithoutGap`, `continuous_osiiAxisPairFrozenTranslation_logBase`, `OSIIChronologicalCompactFactors.continuousOn_compensatedMovingPacket_branchOfOS`, `OSIIChronologicalCompactFactors.continuousOn_compensatedMovingPacket_branch`, `OSIIChronologicalCompactFactors.continuousOn_multiGapPacketFamily_branch`, `OSIIChronologicalCompactFactors.multiGapFlatCrossOfOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairMultiGapGrowthMZ.lean`
- Changed: `dampedGaussianMLM`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIOrderedProductMultiGapPacketGrowth.lean`
- Changed: `exists_uniformDegree_seminorm_clm_translateSchwartzConfiguration_le`, `exists_osiiPositiveTimeSingleVector_boundedArity_norm_sq_finsetSup_bound`, `osiiPositiveTimeSingleVectorCLM_norm_sq_le_arityLinearFinsetSup`, `exists_uniformDegree_osiiPositiveTimeSingleVectorCLM_norm_sq_translate_bound`, `OSIIChronologicalCompactFactors.norm_compensatedMovingPacket_branchOfOS_le`
- Added: `exists_osiiPositiveTimeSingleVector_boundedArity_plain`, `OSIISourceNorm.sq_le_arityLinearFinsetSup`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIOrderedProductMultiGapPacketUniformBounds.lean`
- Changed: `osiiOriginalOSBoundedStateSourceOrder`, `osiiOriginalOSBoundedStateHilbertConstant`, `osiiOriginalOSBoundedStateHilbertConstant_nonneg`, `osiiPositiveTimeSingleVector_norm_sq_le_boundedState_finsetSup_ofOS`, `osiiPositiveTimeSingleVector_norm_sq_transform_translate_le_ofOS`, `exists_uniformDegree_osiiPositiveTimeSingleVector_norm_sq_transform_translate_bound_ofOS`, `exists_uniformDegree_osiiPositiveTimeSingleVector_norm_sq_transform_translate_bound_of_isVonNBounded_ofOS`, `exists_osiiPacketLeftPositiveCLM_norm_sq_translate_bound_uniform_slope_ofOS`, `exists_osiiPacketRightPositiveCLM_norm_sq_translate_bound_uniform_slope_ofOS`, `exists_osiiPacketLeftPositiveCLM_norm_sq_translate_bound_uniform_family_slope_ofOS`, `exists_osiiPacketRightPositiveCLM_norm_sq_translate_bound_uniform_family_slope_ofOS`, `OSIIChronologicalCompactFactors.exists_packetLeftVector_norm_sq_bound_uniform_slope_ofOS`, `OSIIChronologicalCompactFactors.exists_packetRightVector_norm_sq_bound_uniform_slope_ofOS`, `osiiOriginalOSUniformPacketCoshRate`, `osiiOriginalOSUniformPacketCoshRate_nonneg`, `OSIIChronologicalCompactFactors.exists_compensatedMovingPacket_branchOfOS_cosh_bound_uniform_slope_rate`, `OSIIChronologicalCompactFactors.exists_multiGapFlatCrossOfOS_chart_cosh_bound_uniform_slope_rate`, `OSIIChronologicalCompactFactors.exists_multiGapFlatCrossOfOS_cosh_bounds_uniform_slope_rate`, `OSIIChronologicalCompactFactors.multiGapFlatCrossOfOS_coshGrowthDataAtUniformSlopeRate`, `OSIIChronologicalCompactFactors.multiGapPacketFamily_coshGrowthDataAtOriginalOSUniformSlopeRate`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIOrderedProductMultiGapSourcewise.lean`
- Changed: `OSIIChronologicalSourcewisePacketData`, `sourcewiseLocalizedRealEdge`, `sourcewiseLocalizedRealEdge_apply`, `toSourcewiseCoshGrowthDataAtSlopeOfOS`, `toSourcewiseCoshGrowthDataAtSlopeOfOS_rate`, `toSourcewiseCoshGrowthDataAtSlopeOfOS_commonRate`, `existsUnique_schwartzDistributionAtOfOS`, `toSourcewisePacketDataAtSlope`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairMultiGapDistributionHolomorphy.lean`
- Changed: `multilinear_continuous_of_separatelyContinuous_normedTarget`, `pointwiseBounded_cmm_encodedHermite_polyBounded`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorSpatialGrowth.lean`
- Changed: `compactTimeSpatialProductFieldCMM`, `compactTimeSpatialProductFieldCMM_apply`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVAngleExhaustion.lean`
- Changed: `tendsto_binomialPartialSum_div_two_pow`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIEquation621NormalizedFamily.lean`
- Changed: `vi2Equation621NormalizedStage`, `vi2NormalizedStage`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorSourceComparison.lean`
- Changed: `axisPairTwoBlockTimeSpatialSource_schwinger_eq_global`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorAbsoluteSpatialSource.lean`
- Changed: `axisPairGlobalAbsoluteSpatialSchwingerCLM`, `axisPairGlobalAbsoluteSpatialSchwingerCLM_apply`, `generatorSplitAbsoluteSpatialSchwingerCLM`, `axisPairTwoBlockTimeSpatialSource_schwinger_eq_absoluteHermite`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorCommonSpatialSource.lean`
- Changed: `schwinger_reindex_finCongr`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIAxisPairMultiGapFullSourceRealEdge.lean`
- Changed: `toSourcewiseCoshGrowthDataAtSlopeOfOS_realEdgeDistribution_eq_fullSchwinger`, `toSourcewisePacketDataAtSlope_realEdgeDistribution_eq_fullSchwinger`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialSpatialSource.lean`
- Changed: `initialReducedSpatialFullSource_vanishes_of_tsupport_strictPositive`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialStageRealEdge.lean`
- Changed: `initialLocalizedSpatialOrbit`, `initialLocalizedSpatialOrbit_apply`, `canonicalTranslatedTimeSmearedSpatialDistribution_apply_eq_schwinger`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialFixedTimePartition.lean`
- Changed: `sum_piece_eq`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialFixedTimeLevelCover.lean`
- Changed: `sum_levelPiece_eq`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialCompactStage.lean`
- Changed: `packetSpatialDistribution`, `packetSpatialDistribution_apply`, `packetSpatialDistribution_weaklyHolomorphic`, `localizedTranslatedZeroSum_coe`, `packetSpatialDistribution_realEdge`, `packetSpatialDistribution_narrow_realEdge`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialSpatialFactorStabilization.lean`
- Changed: `narrowDistributionOfOS`, `narrowDistributionOfOS_weaklyHolomorphic`, `narrowDistributionOfOS_realEdge`, `narrowDistributionOfOS_eqOn_of_source_eq`, `initialSpatialFactorPacketDistributionOfOS`, `initialSpatialFactorPacketDistributionOfOS_realEdge_tendsto`, `initialSpatialFactorPacketDistributionOfOS_compactSupport_tendsto`, `exists_initialTimeContinuationStageOfOS_of_factorwise_uniformBound`, `exists_initialTimeContinuationStageOfOS_with_realEdge_of_factorwise_uniformBound`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialFixedTimePacket.lean`
- Changed: `narrowDistributionOfOS_eqOn_sameLevel`, `pieceSourcewisePacketData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialPacketTimeShell.lean`
- Changed: `pieceTimeShellDistributionOfOS`, `pieceTimeShellDistributionOfOS_apply`, `timeShellDistributionOfOS`, `timeShellDistributionOfOS_apply`, `timeShellDistributionOfOS_apply_canonical`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketBridgeConvolution.lean`
- Changed: `section43CompactPositiveTimeSource1D_convolution_integral`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketApproximation.lean`
- Changed: `HasUniformPacketCompactBoundOfOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialPositiveProductBasepointFamily.lean`
- Changed: `CommonTranslatedPositiveHeadSpatialSourceCurrentData`, `nonempty_commonTranslatedPositiveHeadSpatialSourceCurrentData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVUniformMixedHilbertGram.lean`
- Changed: `UniformCompactTimeMixedHilbertGramFamilyData`, `exists_uniformCompactTimeMixedHilbertGramFamilyData_of_hilbertField_of_stageOrbitSource`, `exists_uniformCompactTimeSourceHilbertFieldFamilyData_of_stageOrbitSource`, `exists_uniformCompactTimeMixedHilbertGramFamilyData_of_stageOrbitSource`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVUniformMixedDeltaGram.lean`
- Changed: `cauchy_scalar_at_reflectedIncrement`, `toLocallyCompactTensorPairGramRepresentationData`, `toLocallyCompactTensorPairGramRepresentationData_of_movingSlice`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVProductBasepointMixedDeltaProducer.lean`
- Changed: `positiveProductBasepointVectorCLM`, `positiveProductBasepointVectorCLM_apply`, `positiveHeadSpatialVectorCLM`, `positiveHeadSpatialVectorCLM_apply`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVTranslatedMixedDeltaProducer.lean`
- Changed: `toLocallyCompactTensorPairGramRepresentationData_translated`, `toLocallyUniformPairwiseInnerLimitData_translated`, `exists_translatedHolomorphicHilbertField`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVSimultaneousStageLevel.lean`
- Changed: `ofPositiveArityStages`, `ofPositiveArityStages_stage_zero`, `ofPositiveArityStages_stage_succ`, `HasCanonicalReducedCompactEdges`, `ofPositiveArityStages_hasCanonicalReducedCompactEdges`, `ofPositiveArityStages_hasConvexCarriers`, `TranslatedMixedDeltaOrderedSourcePredecessorData`, `TranslatedMixedDeltaCanonicalCutoffPredecessorData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketBlockFamilies.lean`
- Changed: `leftInternalProductBasepointVectorCLM`, `leftInternalProductBasepointVectorCLM_apply`, `rightInternalProductBasepointVectorCLM`, `rightInternalProductBasepointVectorCLM_apply`, `leftInternalHeadSpatialVectorCLM`, `leftInternalHeadSpatialVectorCLM_apply`, `rightInternalHeadSpatialVectorCLM`, `rightInternalHeadSpatialVectorCLM_apply`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVHilbertCauchySeed.lean`
- Changed: `cauchy_scalar_eqOn_reflectedHilbertPairKernel`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVSourceIndexedReflectedGram.lean`
- Changed: `scalar_eq_kernel_on_successor`, `toInitialSourceIndexedReflectedGramHilbertFieldData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVSourceIndexedAnchoredCoherence.lean`
- Changed: `mem_closedSubmodule_of_eventually_mem_of_holomorphic`, `successor_scalar_eq_inner_anchor`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVUniversalCompactCarrierAnchoredAtlas.lean`
- Changed: `UniversalCompactCarrierAnchoredAtlasData`, `exists_universalCompactCarrierAnchoredAtlasData_of_germ`, `nonempty_universalCompactCarrierAnchoredAtlasData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVTranslatedAnchoredSpatialGrowth.lean`
- Changed: `exists_translatedSpatialField_norm_sq_bound_on_compact`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorBoundPreservation.lean`
- Changed: `generatorSemigroupPairing_apply`, `norm_generatorSemigroupPairing_le_norm_mul`, `norm_generatorSemigroupPairing_le_sqrt_mul_of_norm_sq_le`, `norm_generatorSemigroupCandidate_le_sqrt_mul_of_norm_sq_le`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorOpenFieldScales.lean`
- Changed: `GeneratorOpenHilbertFieldScaleBlockData`, `GeneratorOpenHilbertFieldScaleFamilyData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVGeneratorOpenFieldRealEdge.lean`
- Changed: `GeneratorOpenHilbertFieldScaleBlockRealEdgeData`, `GeneratorOpenHilbertFieldScaleFamilyRealEdgeData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketA0FieldBounds.lean`
- Changed: `LocalReflectedA0ContinuousFieldData`, `LocalReflectedA0ContinuousTranslationFieldData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketRootedA0TranslatedFields.lean`
- Changed: `RootedA0BlockContinuousTranslationData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketRootedGeneratorBridge.lean`
- Changed: `continuousOn_spatialHermiteGeneratorFiniteShellOfOS_bridge`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVOneParticleTranslatedMixedDeltaProducer.lean`
- Changed: `OneParticleTranslatedMixedDeltaPredecessorData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVTranslatedSpatialCanonicalField.lean`
- Changed: `LocalReflectedA0HolomorphicTranslationFieldData`, `TranslatedSpatialCanonicalFieldData`, `nonempty_translatedSpatialCanonicalFieldData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketRootedCanonicalFields.lean`
- Changed: `rootedLeftNontrivialTranslatedSpatialCanonicalFieldData`, `rootedRightNontrivialTranslatedSpatialCanonicalFieldData`, `rootedLeftOneParticleTranslatedMixedDeltaPredecessorData`, `rootedRightOneParticleTranslatedMixedDeltaPredecessorData`, `rootedLeftBlockHolomorphicTranslationFieldData`, `rootedRightBlockHolomorphicTranslationFieldData`, `RootedA0BlockHolomorphicTranslationData`, `rootedA0BlockHolomorphicTranslationData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketCarrierCoherence.lean`
- Changed: `commonTimeShellDistributionOfOS`, `commonPacketAt_timeShellDistributionOfOS_eq_common`, `commonTimeShellDistributionOfOS_apply_eq_commonPacketForTest`, `commonPacketAt_timeShellDistributionOfOS_eq_initialSpatialFactorPacketDistributionOfOS`, `commonTimeShellDistributionOfOS_apply_timeTest_eq_initialSpatialFactorPacketDistributionOfOS`, `hasUniformPacketCompactBoundOfOS_iff_commonTimeShellDistributionOfOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialPacketTimeTranslation.lean`
- Changed: `narrowDistributionOfOS_translate_timeTest`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketCarrierCovariance.lean`
- Changed: `commonTimeShellDistributionOfOS_fixedTest_differentiableOn`, `commonTimeShellDistributionOfOS_translate_timeTest`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketReferenceBounds.lean`
- Changed: `HasUniformPhysicalPacketVectorBounds`, `exists_uniformPhysicalPacketVectorBounds_ofOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIOrderedProductMultiGapPacketCenteredUniformBounds.lean`
- Changed: `OSIIChronologicalCompactFactors.norm_compensatedMovingPacket_branchOfOS_centered_cosh_le_of_vector_bounds`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketCenteredMZ.lean`
- Changed: `exists_compensatedMovingPacket_branchOfOS_centered_cosh_bound_uniform_indices`, `exists_multiGapFlatCrossOfOS_chart_centered_cosh_bound_uniform_indices`, `exists_multiGapFlatCrossOfOS_centered_cosh_bounds_uniform_indices`, `exists_compensatedMovingPacket_centered_cosh_bound_of_uniformPhysicalVectorBounds`, `exists_multiGapPacketFamily_chart_centered_cosh_bound_of_uniformPhysicalVectorBounds`, `exists_multiGapPacketFamily_centered_cosh_bounds_of_uniformPhysicalVectorBounds`, `anchoredPacketCenteredCoshConstant`, `anchoredPacketCenteredCoshConstant_pos`, `anchoredPacketCenteredCoshGrowthData`, `anchoredPacketCenteredCoshGrowthData_rate`, `anchoredPacketCenteredCoshGrowthData_chartConstant`, `anchoredPacketCenteredCoshConstantOfOS`, `anchoredPacketCenteredCoshConstantOfOS_pos`, `anchoredPacketCenteredCoshGrowthDataOfOS`, `anchoredPacketCenteredCoshGrowthDataOfOS_rate`, `anchoredPacketCenteredCoshGrowthDataOfOS_chartConstant`, `anchoredPacketCenteredOfOS_toMZFamily_eq`, `norm_anchoredPacketOfOS_toMZFamily_mul_centeredDamping_le`, `commonPacket_toSourcewiseMZFamilyAtSlopeOfOS_compact_bound`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketFullBounds.lean`
- Changed: `commonPacketOfOS_fullSource_compact_bound`, `commonPacketOfOS_boundedFullSources_compact_bound`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketCarrierRegularity.lean`
- Changed: `CommonCarrierRegularityData.exists_recentered_localCovarianceOfOS`, `commonPacket_pieceTimeShellDistributionOfOS_fixedTest_compact_bound`, `commonTimeShellDistributionOfOS_fixedTest_compact_bound`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketLocalKernel.lean`
- Changed: `localRecenteredDistributionOfOS`, `localRecenteredDistributionOfOS_apply`, `LocalKernelWindowData.localRecenteredDistributionOfOS_differentiableOn`, `LocalKernelWindowData.localRecenteredDistributionOfOS_uniform_schwartz_bound`, `LocalKernelWindowData.localRecenteredDistributionOfOS_partialEval_continuousOn`, `LocalKernelWindowData.exists_uniformLocalPairingKernelFamilyOfOS`, `CommonCarrierRegularityData.exists_uniformLocallyCovariantPairingKernelFamilyOfOS`, `CommonCarrierRegularityData.exists_uniformDescendedDistributionFamilyOfOS`, `CommonCarrierRegularityData.exists_uniformLocalHolomorphicRepresentativeFamilyOfOS`, `CommonCarrierRegularityData.family_hasUniformPacketCompactBoundOfOS`, `CommonCarrierRegularityData.hasUniformPacketCompactBoundOfOS`, `hasUniformPacketCompactBoundOfOS`, `initialSpatialFactorPacketDistributionOfOS_scaleUniform_compact_bound`, `exists_initialTimeContinuationStageWithRealEdgeOfOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialTimeSmearingStageFamily.lean`
- Changed: `InitialTimeSmearingStageFamilyData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialStageCoherence.lean`
- Changed: `orderedCanonicalReducedTimeCutoff_pairing_eq_of_tsupport`, `canonicalReducedCompactStageEdgeData_distribution_eq_of_mem_realRegions`, `canonicalReducedCompactStageEdgeData_distribution_eqOn_narrow`, `CanonicalReducedCompactLocalStageData`, `HasCanonicalReducedCompactLocalStages`, `exists_stage_hasCanonicalReducedCompactStageEdges_of_local_with_carrier`, `exists_initialTimeContinuationStage_with_canonicalTimeSmearingEdge_and_limit_ofOS`, `exists_initialTimeSmearingStageFamily_with_scaleUniformApproximation_ofOS`, `hasCanonicalReducedCompactLocalStages_ofOS`, `exists_initialStage_hasCanonicalReducedCompactStageEdges_with_carrier_ofOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialAnchoredPacketRootedHolomorphicSmearing.lean`
- Changed: `rootSmearedSpatialHermiteGeneratorFiniteShellOfOS_positiveReal_eq_integral`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVRootedStageSuccessor.lean`
- Changed: `StageMatchedCommonTranslatedPositiveHeadSpatialSourceCurrentData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVRootedStageAtlasSuccessor.lean`
- Changed: `CanonicalGeneratorConvexAtlasStageData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVSimultaneousAtlasSuccessor.lean`
- Changed: `CanonicalGeneratorConvexAtlasStageLevelData`, `CanonicalGeneratorStageLevelProvider`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVInitialGeneratedLogarithmicRealization.lean`
- Changed: `InitialGeneratedLogarithmicStageLevelData`, `exists_initial_ofOS`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStageWideReflectedGramRootedSources.lean`
- Changed: `toOpenFieldScaleBlockRealEdgeData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVTargetHubAnchoredAtlas.lean`
- Changed: `TargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVTargetHubReflectedGramReplacement.lean`
- Changed: `PairTargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVRootedTargetHubGeometry.lean`
- Changed: `centeredHub_target_segment_subset_radialChronologicalDomain`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVPointedStageLevel.lean`
- Changed: `CanonicalGeneratorPointedConvexAtlasStageLevelData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVAnchoredGeneratedSpatialFields.lean`
- Changed: `PositiveHeadUniversalAnchoredAtlasData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVAnchoredGeneratorPacketScaleLimits.lean`
- Changed: `fixedHeadAnchoredSpatialHilbertFieldLimit`, `fixedHeadAnchoredSpatialHilbertFieldLimit_locallyUniform`, `fixedHeadAnchoredSpatialHilbertFieldLimit_holomorphic`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVVacuumTailField.lean`
- Changed: `osiiChapterVVacuumVector`, `osiiChapterVVacuumVector_inner_eq_schwinger`, `vacuumTailPacketSpatialDistribution_weaklyHolomorphic`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVVacuumTailBoundPreservation.lean`
- Changed: `osiiChapterVVacuumVector_norm`, `norm_vacuum_inner_le_of_norm_sq_le`, `norm_vacuum_inner_le_sqrt_of_norm_sq_le`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVVacuumTailTargetHubPointedExtension.lean`
- Changed: `VacuumTailTargetHubPointedDirectExtensionData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictScalarSeedCoefficientCompactWindow.lean`
- Changed: `isClosed_osiiCoefficientClosedFlatImaginaryUnion`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictScalarSeedCoefficientMZ.lean`
- Changed: `continuousOn_osiiStrictCoefficientCompactifiedDirectionalInput_chart`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictScalarSeedCoefficientGerm.lean`
- Changed: `coefficientGerm_differentiableOn`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVLogarithmicStagePushforward.lean`
- Changed: `principalLogPushforwardStage`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictGeneratedRankedVacuumTail.lean`
- Changed: `nonempty_targetHubAdaptedUniversalCompactCarrierAnchoredAtlasData_of_strictGeneratedAtRank`, `PositiveRankTargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData`, `nonempty_positiveRankTargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData`, `selectedPositiveRankTargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData`, `selectedTargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData_of_strictGeneratedAtRank`, `RankSuccessorTargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData`, `nonempty_rankSuccessorTargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData`, `VacuumTailTargetHubPointedDirectExtensionConstructionData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictGeneratedRankedRootedSuccessor.lean`
- Changed: `nonempty_pairTargetHubAdaptedUniversalCompactCarrierAnchoredAtlasData_of_strictGeneratedAtRank`, `PairRankSuccessorTargetHubAdaptedAtlasData`, `nonempty_pairRankSuccessorTargetHubAdaptedAtlasData_of_strictGeneratedAtRank`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictGeneratedRankedScalarSeedStage.lean`
- Changed: `StrictGeneratedScalarRankSuccessorSeedStageLevelData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictGeneratedRankedScalarAmbient.lean`
- Changed: `nonempty_rankSuccessorScalarTargetAmbientChartData`, `nonempty_rankSuccessorScalarLogarithmicTargetAmbientChartData`, `rankSuccessorScalarLogarithmicTargetAmbientAtlas`, `rankSuccessorScalarLogarithmicTargetAmbientStage`, `rankSuccessorScalarLogarithmicTarget_mem_ambientStage`, `rankSuccessorScalarLogarithmicTube_subset_ambientStage`, `exists_open_seed_rankSuccessorScalarAmbientStage_eq_predecessor`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictGeneratedRankedScalarPhysicalSuccessor.lean`
- Changed: `rankSuccessorScalarLogarithmicTargetData`, `rankSuccessorScalarPhysicalPointedData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictScalarSeedCoefficientPhysicalSuccessor.lean`
- Changed: `hasCanonicalReducedCompactStageEdges_of_eqOn_extension`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictGeneratedRankedScalarPhysicalStageLevel.lean`
- Changed: `StrictGeneratedScalarRankSuccessorSeedPointedStageLevelData`, `StrictGeneratedScalarRankStageLevelSuccessorData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictGeneratedRankedPointedInduction.lean`
- Changed: `StrictGeneratedScalarRankPointedInductionData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVStrictGeneratedPointedDepthInduction.lean`
- Changed: `StrictGeneratedScalarDepthPointedData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialRegularizer.lean`
- Changed: `osiiStep4FullBlockRadialG_continuous`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMeanValue.lean`
- Changed: `osiiStep4_nestedBlockRadialG_weighted_meanValue_zero_of_differentiableOn`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPartialKernelE0Source.lean`
- Changed: `osiiStep4ReducedLiftedCenteredPartialConvolutionKernelFullSource_vanishes`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPartialKernelCovariance.lean`
- Changed: `osiiStep4RealOrthogonalMeasurableEquiv_measurePreserving`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialSelectedBlockTranslation.lean`
- Changed: `selectedBlockTranslatedRight_schwinger_eq_positiveLifted`, `selectedBlockAxisPairPacket_realEdge_eq_positiveLiftedSchwinger`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapRealEdge.lean`
- Changed: `osiiStep4FixedRadiusCenteredSchwinger`, `osiiStep4FixedRadiusCenteredSchwinger_congr_center`, `osiiStep4FixedRadiusCenteredSchwinger_reindex`, `osiiStep4FixedRadiusCenteredSchwinger_splitCoordinates`, `spectatorPackage_realEdge_eq_centeredSchwinger`, `packetFamily`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapContinuity.lean`
- Changed: `continuous_multiGapLeftSpectatorConfiguration`, `continuous_multiGapRightSpectatorConfiguration`, `compensatedFrozen_branch_eq_rotatedPositive_inner`, `continuousOn_explicitFrozenPacket_branch`, `packetFamily_packet_branch_eq_explicit`, `continuousOn_packetFamily_branch`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapGrowth.lean`
- Changed: `osiiStep4MultiGapLeftVectorGrowthDegree`, `osiiStep4MultiGapLeftVectorGrowthDegree_spec`, `osiiStep4MultiGapRightVectorGrowthDegree`, `osiiStep4MultiGapRightVectorGrowthDegree_spec`, `osiiStep4MultiGapPacketCoshRate`, `osiiStep4MultiGapPacketCoshRate_nonneg`, `exists_frozenLeftVector_norm_sq_bound`, `exists_frozenRightVector_norm_sq_bound`, `norm_explicitFrozenPacket_branch_le_vectorSquares`, `exists_explicitFrozenPacket_cosh_bound`, `flatCrossData`, `exists_packetFamily_logBranch_cosh_bound`, `exists_packetFamily_cosh_bounds`, `coshGrowthData`, `exists_holomorphic_centeredSchwinger_extension`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialSelectedBlockMZUniform.lean`
- Changed: `flatTubeBranchCoordinateChartLeftNorm`, `flatTubeBranchCoordinateChartRightNorm`, `flatTubeBranchCoordinateChartBound_eq_norms`, `flatTubeBranchCoordinateChartBound_le_normSq_add`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapBoundedMZ.lean`
- Changed: `OSIIAxisPairMultiGapFlatCrossData.centeredCompactified`, `OSIIStep4MultiGapCenteredWindowScaleBoundData`, `centeredCompactifiedFlatCross`, `centeredCompactifiedFlatCross_bounds`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialMultiGapBoundedGerm.lean`
- Changed: `differentiableOn_osiiStep4MultiGapCenteredCoefficientGerm`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialDistributionOrbit.lean`
- Changed: `sourcewisePacketData`, `pairing`, `distribution`, `distribution_apply`, `pairing_differentiableOn`, `continuous_pairing_joint_apply_on_compact`, `continuousOn_pairing_joint_on_compact`, `pairing_realEdge`, `pairing_realEdge_eq_schwinger_translate_of_support`, `pairing_realEdge_reducedTestLift_eq_schwinger_translate_of_flatSupport`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIWeightedReflectedRankFieldIdentification.lean`
- Changed: `hilbert_holomorphic_eq_at_of_eq_on_open_real`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIReflectedTwoScaleSemigroupAdapter.lean`
- Changed: `osNonnegativeTimeShiftHilbert`, `osNonnegativeTimeShiftHilbert_eq_complex_of_pos`, `osNonnegativeTimeShiftHilbert_single_eq`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIEquation621Recovery.lean`
- Changed: `vi2Equation621Denormalization_smul_normalized_unshift_of_timeAverage_ne_zero`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIUniformE0PrimeDegree.lean`
- Changed: `osiiArityLinearHilbertSeminorms`, `osiiArityLinearHilbertExponentialBase`, `osiiArityLinearHilbertArityRate`, `osiiArityLinearHilbertArityConstant`, `osiiArityLinearHilbertArityConstant_nonneg`, `osiiArityLinearHilbertNormSqFactor_le_arityMajorant`, `osiiPositiveTimeSingleVector_norm_sq_arityLinearMajorant_le`, `osiiArityLinearRotatedHilbertRotationBase`, `osiiArityLinearRotatedHilbertArityConstant`, `osiiArityLinearRotatedHilbertArityRate`, `osiiPositiveTimeSingleVector_norm_sq_arityLinearMajorant_of_completeRotation`, `osiiPositiveTimeSingleVector_rotated_norm_sq_arityLinearMajorant_le`, `osiiPositiveTimeSingleVector_reflectedRotated_norm_sq_arityLinearMajorant_le`, `selectedBlockAxisPairHilbertNormSq_arityLinearMajorant_le`, `exists_selectedBlockAxisPairHilbertNormSq_fixedArityMajorant`, `exists_selectedBlockAxisPairCoordinateChartBound_fixedArityMajorant`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIUniformMultiGapDegree.lean`
- Changed: `OSIIUniformMultiGapGrowthData`, `nonempty_arityLinearUniformMultiGapGrowthData`, `osiiArityLinearUniformMultiGapGrowthData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66QuantitativeGeometry.lean`
- Changed: `osiiStep4MultiGapTargetCoeff_mem_equation66_narrowSector`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66FixedBoundedTarget.lean`
- Changed: `exists_centeredCompactifiedMZExtension_fixedData`, `exists_centeredBoundedCoefficientGerm_fixedData`, `exists_boundedScalarTargetChart_fixedData_of_parameters`, `equation66MZPolynomialConstant`, `equation66MZPolynomialConstant_pos`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularFullSchwartzContinuation.lean`
- Changed: `OSIIStep4FullSchwartzAngularContinuationData`, `toFirstFullSchwartzAngularContinuationData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66.lean`
- Changed: `complexTargetPairing_differentiableOn`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66ComplexTargetRadius.lean`
- Changed: `equation66ComplexBall_subset_complexTargetDomain`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66SeparatedScaleBoundedTarget.lean`
- Changed: `exists_boundedScalarTargetChart_equation66_fixedData_of_carrierScale`, `exists_centeredSchwingerExtension_equation66_fixedData_bound_of_carrierScale`, `centeredCompactifiedBound_equation66_le_polynomial_of_carrierScale`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66E0Polynomial.lean`
- Changed: `equation66E0PolynomialConstant`, `equation66E0PolynomialConstant_nonneg`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66OSBuiltCenterValue.lean`
- Changed: `osiiEquation66FirstAngularData`, `osiiEquation66FirstLocalWeylData`, `osiiEquation66OSBuiltCenterValue`, `osiiEquation66OSBuiltCenterValue_norm_le_E0Polynomial`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66OSBuiltMixedSpatialDensity.lean`
- Changed: `osiiEquation66OSBuiltMixedSpatialDensity`, `osiiEquation66OSBuiltMixedSpatialDensity_norm_le`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66OSBuiltSpatialAtlas.lean`
- Changed: `osiiEquation66OSBuiltSpatialLocalWeylData`, `osiiEquation66OSBuiltSpatialLocalScale`, `osiiEquation66OSBuiltSpatialLocalCarrier`, `osiiEquation66OSBuiltSpatialLocalDensity`, `osiiEquation66OSBuiltSpatialLocalScale_pos`, `isOpen_osiiEquation66OSBuiltSpatialLocalCarrier`, `osiiEquation66OSBuiltSpatialLocalCarrier_self`, `osiiEquation66OSBuiltSpatialLocalPoint_mem_densityBall`, `continuousOn_osiiEquation66OSBuiltSpatialLocalDensity`, `osiiEquation66OSBuiltSpatialLocalDensity_self`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66OSBuiltSpatialAtlasCoherence.lean`
- Changed: `osiiEquation66OSBuiltSpatialAngularData`, `osiiEquation66OSBuiltSpatialFullCarrier`, `osiiEquation66OSBuiltSpatialFullDensity`, `osiiEquation66OSBuiltSpatialFlatZeroDistribution`, `continuousOn_osiiEquation66OSBuiltSpatialFullDensity`, `osiiEquation66OSBuiltSpatialFullDensity_represents`, `osiiEquation66OSBuiltSpatialFlatZeroDistribution_agreeOn_inter`, `osiiEquation66OSBuiltSpatialFullDensity_eqOn_inter`, `osiiEquation66OSBuiltSpatialLocalDensity_eqOn_inter`, `osiiEquation66OSBuiltSpatialLocalDensity_eq_mixed_of_mem`, `continuous_osiiEquation66OSBuiltMixedSpatialDensity`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66OSBuiltPhysicalAtlas.lean`
- Changed: `osiiEquation66OSBuiltPhysicalFullCarrier`, `osiiEquation66OSBuiltPhysicalFullDensity`, `osiiEquation66OSBuiltSpatialFullDensity_represents_canonicalTranslated`, `osiiEquation66OSBuiltPhysicalFullDensity_represents_canonical`, `osiiEquation66OSBuiltPhysicalFullDensity_mixedSpatialRealPoint`, `isOpen_osiiEquation66OSBuiltPhysicalFullCarrier`, `continuousOn_osiiEquation66OSBuiltPhysicalFullDensity`, `osiiEquation66OSBuiltPhysicalFullCarrier_center`, `osiiEquation66OSBuiltPhysicalAtlasIndex`, `osiiEquation66OSBuiltPhysicalAtlasCarrier`, `osiiEquation66OSBuiltPhysicalAtlasDensity`, `isOpen_osiiEquation66OSBuiltPhysicalAtlasCarrier`, `continuousOn_osiiEquation66OSBuiltPhysicalAtlasDensity`, `osiiEquation66OSBuiltPhysicalAtlasDensity_represents`, `osiiEquation66OSBuiltPhysicalAtlasDensity_eqOn_inter`, `osiiEquation66OSBuiltPhysicalAtlas_covers`, `osiiEquation66OSBuiltCanonicalPhysicalDensity`, `osiiEquation66OSBuiltCanonicalPhysicalDensity_represents`, `continuousOn_osiiEquation66OSBuiltCanonicalPhysicalDensity`, `osiiEquation66OSBuiltCanonicalPhysicalDensity_mixedSpatialRealPoint`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66OSBuiltPhysicalSlice.lean`
- Changed: `osiiEquation66OSBuiltCanonicalPhysicalSpatialPairing`, `continuousOn_osiiEquation66OSBuiltCanonicalPhysicalSpatialPairing`, `osiiEquation66OSBuiltCanonicalPhysicalSpatialPairing_represents`, `osiiEquation66OSBuiltCanonicalPhysicalSpatialPairing_eq_edgeOrbit`, `osiiEquation66OSBuiltCanonicalPhysicalSpatialPairing_eq_mixed`, `osiiEquation66OSBuiltMixedSpatialDensity_stageDistribution_eq`, `exists_osiiEquation66OSBuiltMixedSpatialDensity_integralCLM`, `osiiEquation66OSBuiltMixedSpatialDensity_stageDistribution_eq_all`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIBlockRadialPhysicalAngularEquation66OSBuiltRealEdgeGrowth.lean`
- Changed: `osiiEquation66OSBuiltMixedSpatialDensityTotal`, `HasCanonicalReducedCompactStageEdges.toOSBuiltRealEdgeDensityGrowthData`, `InitialGeneratedLogarithmicStageLevelData.toStrictGeneratedTimeContinuationLadder_stage_zero_hasCanonicalEdges_osBuilt`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIUniformEquation621Seed.lean`
- Changed: `OSIIEquation621UniformPositiveRealSeedData`, `OSIIChapterV.InitialGeneratedLogarithmicStageLevelData.toEquation621UniformPositiveRealSeedData`, `osiiEquation621CanonicalSeedArityRate`, `osiiEquation621CanonicalSeedArityConstant`, `osiiEquation621CanonicalSeedArityConstant_nonneg`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVINormalizedEnvelopeBoundedRankInduction.lean`
- Changed: `BoundedScalarRankPhysicalInductionData`, `BoundedRankRootedTailAtlasData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIRecursiveSectorAdaptiveShiftHandoff.lean`
- Changed: `rootedTargetHubPointedDirectExtension_distribution_eq_selectedAtRank_target`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIEquation621RankZeroNormalizedPositiveReal.lean`
- Changed: `recursiveSectorRankNormalizedPositiveRealWeightedEdgeData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIEquation621SpatialSmoothingVitali.lean`
- Changed: `norm_flatDistribution_le_weightedL1_of_smoothedStageValue_tendsto_bound`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIEquation621RootedApproximationRecovery.lean`
- Changed: `SpatialApproximationRowsFactorizationData`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIRawGeneratedNormalizedWeightedL1RankLocalShellFirstRecovery.lean`
- Changed: `norm_distribution_le_weightedL1_mul_of_lowerBounds`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIEquation621PrescribedShiftAllSplits.lean`
- Changed: `norm_distribution_le_of_rawPredecessor_prescribedShiftRows`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVICoupledSourceDecay.lean`
- Changed: `schwartz_seminorm_directionalPow_le`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVICoupledTimeBoundary.lean`
- Changed: `hasDerivAt_coupledTimeJet`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVICanonicalTimeBoundary.lean`
- Changed: `toStrictGeneratedTemperedBoundaryDataOfOSII`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVITimeCompactExponential.lean`
- Changed: `exists_compactExponentialKernel`, `tendsto_diffQuotient_compactExponentialTest`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIReducedForwardTubePaleyWiener.lean`
- Changed: `osiiProductForwardConeReal_salient`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIForwardTubeFromSpectrum.lean`
- Changed: `kernel_compactSubsetGrowth`, `kernel_boundaryValue`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVISchwartzLinearFlow.lean`
- Changed: `dense_compact_schwartz`

### `OSReconstruction/Wightman/Reconstruction/WickRotation/OSToWightmanOSIIChapterVIForwardTubeSmearing.lean`
- Changed: `spatialSmearing_integrand_continuousOn`
