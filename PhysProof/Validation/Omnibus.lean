import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Consistency
import PhysProof.Validation.AwarenessTest
import PhysProof.Validation.COVibrationTest
import PhysProof.Validation.CognitiveArchitectureTest
import PhysProof.Validation.CollectiveComputationTest
import PhysProof.Validation.CondensedMatter.BKTBishopReppyTest
import PhysProof.Validation.CondensedMatter.CasimirQHETest
import PhysProof.Validation.CondensedMatter.CondensedMatterBenchmarksTest
import PhysProof.Validation.CondensedMatter.CondensedMatterClassicsTest
import PhysProof.Validation.CondensedMatter.FQHEFractionalChargeTest
import PhysProof.Validation.CondensedMatter.GrapheneQHETest
import PhysProof.Validation.CondensedMatter.JosephsonTest
import PhysProof.Validation.CondensedMatter.SuperconductorTest
import PhysProof.Validation.CosmologyGravity.BBNDeuteriumTest
import PhysProof.Validation.CosmologyGravity.BlackHoleShadowTest
import PhysProof.Validation.CosmologyGravity.BlackHoleTest
import PhysProof.Validation.CosmologyGravity.CMBTest
import PhysProof.Validation.CosmologyGravity.ClassicalAndPTATest
import PhysProof.Validation.CosmologyGravity.CyclicUniverseTest
import PhysProof.Validation.CosmologyGravity.GW250114MassesTest
import PhysProof.Validation.CosmologyGravity.GW250114RingdownTest
import PhysProof.Validation.CosmologyGravity.GravitationalWaveTest
import PhysProof.Validation.CosmologyGravity.HawkingRadiatedEnergy
import PhysProof.Validation.CosmologyGravity.KerrRingdownShadowBridge
import PhysProof.Validation.CosmologyGravity.NeutronInterferometryTest
import PhysProof.Validation.CosmologyGravity.PrecisionGRTest
import PhysProof.Validation.DigitalTest
import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Validation.HeisenbergMetrologyTest
import PhysProof.Validation.InformationEngineTest
import PhysProof.Validation.InformationTheoryBenchmarksTest
import PhysProof.Validation.LandauerLadderTest
import PhysProof.Validation.LandauerTest
import PhysProof.Validation.LanguageOfThoughtTest
import PhysProof.Validation.MutationTest
import PhysProof.Validation.PageWoottersTimeEmergenceTest
import PhysProof.Validation.ParticlePhysics.AlphaFourWayBridge
import PhysProof.Validation.ParticlePhysics.AsymptoticFreedomTest
import PhysProof.Validation.ParticlePhysics.BellTest
import PhysProof.Validation.ParticlePhysics.CHSHLoopholeFreeTest
import PhysProof.Validation.ParticlePhysics.CKMVudFromNeutronLifetime
import PhysProof.Validation.ParticlePhysics.CPTTest
import PhysProof.Validation.ParticlePhysics.CPViolationTest
import PhysProof.Validation.ParticlePhysics.ChargeAndUnitarityTest
import PhysProof.Validation.ParticlePhysics.ElectronGMinus2Test
import PhysProof.Validation.ParticlePhysics.GUTTest
import PhysProof.Validation.ParticlePhysics.GlueballTest
import PhysProof.Validation.ParticlePhysics.HiggsTest
import PhysProof.Validation.ParticlePhysics.Hydrogen2026Test
import PhysProof.Validation.ParticlePhysics.HydrogenLikeLadderTest
import PhysProof.Validation.ParticlePhysics.HydrogenSpectrumTest
import PhysProof.Validation.ParticlePhysics.LambShiftRecoilTwoLoop
import PhysProof.Validation.ParticlePhysics.LambShiftTest
import PhysProof.Validation.ParticlePhysics.MuonGMinus2Test
import PhysProof.Validation.ParticlePhysics.MuonicHydrogenProtonRadius
import PhysProof.Validation.ParticlePhysics.NeutrinoTest
import PhysProof.Validation.ParticlePhysics.NeutronLifetimeMasterFormula
import PhysProof.Validation.ParticlePhysics.PauliExclusionTest
import PhysProof.Validation.ParticlePhysics.PositroniumOrderAlphaFour
import PhysProof.Validation.ParticlePhysics.QCDTest
import PhysProof.Validation.ParticlePhysics.QuarkMassTest
import PhysProof.Validation.ParticlePhysics.SpectralTest
import PhysProof.Validation.ParticlePhysics.TopQuarkTest
import PhysProof.Validation.ParticlePhysics.VudNeutronSuperallowedRatio
import PhysProof.Validation.ParticlePhysics.WBosonTest
import PhysProof.Validation.ParticleZooTest
import PhysProof.Validation.QuantumCloningTest
import PhysProof.Validation.QuantumGravity.BekensteinTest
import PhysProof.Validation.QuantumGravity.BenincasaDowkerTest
import PhysProof.Validation.QuantumGravity.BoussoBoundTest
import PhysProof.Validation.QuantumGravity.GravEntanglementTest
import PhysProof.Validation.QuantumGravity.GravitonDispersionTest
import PhysProof.Validation.QuantumGravity.ImmirziBarberoTest
import PhysProof.Validation.QuantumGravity.LoopQuantumCosmologyBounceTest
import PhysProof.Validation.QuantumGravity.LorentzViolationGRBTest
import PhysProof.Validation.QuantumGravity.MyrheimMeyerHighDimTest
import PhysProof.Validation.QuantumGravity.MyrheimMeyerTest
import PhysProof.Validation.QuantumGravity.SpinNetworkTest
import PhysProof.Validation.QuantumInfo.AharonovBohmTest
import PhysProof.Validation.QuantumInfo.AntibunchingSourceTest
import PhysProof.Validation.QuantumInfo.CHSHCorpusTest
import PhysProof.Validation.QuantumInfo.HBTCoherenceTest
import PhysProof.Validation.QuantumInfo.HOMDipTest
import PhysProof.Validation.QuantumInfo.MerminCorpusTest
import PhysProof.Validation.QuantumInfo.MerminGHZTest
import PhysProof.Validation.QuantumInfo.PeresMerminContextualityTest
import PhysProof.Validation.QuantumInfo.QuantumAlgorithmBenchmarksTest
import PhysProof.Validation.QuantumInfo.QuantumDarwinismTest
import PhysProof.Validation.QuantumInfo.SorkinThreeSlitTest
import PhysProof.Validation.QuantumInfo.SuperDenseCodingTest
import PhysProof.Validation.QuantumInfo.SuperdenseCapacityTest
import PhysProof.Validation.QuantumInfo.TeleportationTest
import PhysProof.Validation.QuantumSpeedLimitTest
import PhysProof.Validation.RawData.AlphaRecoilTabletopCert
import PhysProof.Validation.RawData.BellBridge
import PhysProof.Validation.RawData.CmsDimuonBMinusLCert
import PhysProof.Validation.RawData.CosmologyLDLCert
import PhysProof.Validation.RawData.LandauerRawTrajectoryCert
import PhysProof.Validation.RawData.LvkKerrAreaCert
import PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert
import PhysProof.Validation.RawData.NistBell2015Cert
import PhysProof.Validation.RawData.QpuShotCert
import PhysProof.Validation.RawData.RawDataDischarge
import PhysProof.Validation.RawData.StorzSuperconductingBellCert
import PhysProof.Validation.SATHardnessTest
import PhysProof.Validation.SATPopperCellBinomial
import PhysProof.Validation.SolarComputeTest
import PhysProof.Validation.StacksLabelFidelityTest
import PhysProof.Validation.UltimateLaptopTest
import PhysProof.Validation.VericodingTest
import PhysProof.NumberTheory.Pi.BaileyCrandall
import PhysProof.NumberTheory.Pi.BorelNormality
import PhysProof.NumberTheory.Pi.DigitDecidability
import PhysProof.NumberTheory.Pi.HotSpotPolylog
import PhysProof.NumberTheory.Pi.HypothesisABarrier
import PhysProof.NumberTheory.Pi.NormalWitness
import PhysProof.NumberTheory.Pi.PiExponentBridge
import PhysProof.NumberTheory.Pi.SahaSinhaSeries
import PhysProof.Validation.CosmologyComplexityEmpiricalLadderTest
import PhysProof.Validation.QuantumInfoEmpiricalLadderTest
import PhysProof.Validation.SiliconThermoEmpiricalLadderTest
import Lean.Elab.Command
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Validation Omnibus — Aggregates all 264 predictions, raw discharges, and the pi Lab pillar. -/

set_option linter.style.longLine false

namespace PhysProof

inductive PriorRegimeAudit where
  | ExplicitlyAudited
  | UnauditedLegacy
deriving DecidableEq, Repr

structure ValidatedPrediction where
  (Experiment : Type)
  [inst : TestablePrediction Experiment]
  consistent : @TestablePrediction.isConsistent Experiment inst
  priorRegime : PriorRegime := .DirectPriorFree
  priorRegimeValid : priorRegime.isRegistryAdmissible = true := by rfl
  priorRegimeAudit : PriorRegimeAudit := .UnauditedLegacy

theorem ValidatedPrediction.cannot_be_globalFitQuarantined (v : ValidatedPrediction) :
    v.priorRegime ≠ PriorRegime.GlobalFitQuarantined :=
  PriorRegime.ne_globalFitQuarantined_of_admissible v.priorRegimeValid

theorem ValidatedPrediction.cannot_be_historicalBenchQuarantined (v : ValidatedPrediction) :
    v.priorRegime ≠ PriorRegime.HistoricalBenchQuarantined :=
  PriorRegime.ne_historicalBenchQuarantined_of_admissible v.priorRegimeValid

structure RefutedBound where
  datum : Measurement
  rivalBand : Set ℝ
  refuted : ¬ datum.consistentWith rivalBand

noncomputable def validationChunk0 : List ValidatedPrediction :=
  [
    { Experiment := AwarenessA1Test, consistent := awarenessA1Test_consistent },
    { Experiment := AwarenessA2Test, consistent := awarenessA2Test_consistent },
    { Experiment := AwarenessA3Test, consistent := awarenessA3Test_consistent },
    { Experiment := AwarenessA4Test, consistent := awarenessA4Test_consistent },
    { Experiment := CMCPreferenceExperiment, consistent := cmc_preference_consistent },
    { Experiment := CollectiveSparseCodeTest, consistent := collectiveSparseCodeTest_consistent },
    { Experiment := CasimirEffectTest, consistent := casimirEffectTest_consistent },
    { Experiment := CasimirLamoreauxTest, consistent := casimirLamoreauxTest_consistent },
    { Experiment := QHETest, consistent := qheTest_consistent },
    { Experiment := JosephsonKJTest, consistent := josephsonKJTest_consistent },
    { Experiment := VonKlitzingRKTest, consistent := vonKlitzingRKTest_consistent },
    { Experiment := Helium4LambdaTest, consistent := helium4_lambda_consistent },
    { Experiment := VonKlitzing1980Test, consistent := von_klitzing_1980_consistent },
    { Experiment := DebyeCopperTest, consistent := debye_copper_consistent },
    { Experiment := BKTUniversalJumpTest, consistent := bkt_universal_jump_consistent },
    { Experiment := AluminumCoherenceTest, consistent := aluminum_coherence_consistent },
    { Experiment := DePicciotto1997FQHETest, consistent := dePicciotto1997FQHETest_consistent },
    { Experiment := Dolev2008FQHETest, consistent := dolev2008FQHETest_consistent },
    { Experiment := Laughlin1983FQHETest, consistent := laughlin1983FQHETest_consistent },
    { Experiment := GrapheneRxyNu2Test, consistent := graphene_rxy_nu2_consistent },
    { Experiment := GrapheneRxyNu6Test, consistent := graphene_rxy_nu6_consistent },
    { Experiment := GrapheneRxyNu10Test, consistent := graphene_rxy_nu10_consistent },
    { Experiment := GrapheneBerryPhaseTest, consistent := graphene_berry_phase_consistent },
    { Experiment := JosephsonCgpmTest, consistent := josephsonCgpmTest_consistent },
    { Experiment := JosephsonSi2019Test, consistent := josephsonSi2019Test_consistent },
    { Experiment := FluxQuantumDeaverFairbankTest, consistent := fluxQuantumDeaverFairbankTest_consistent },
    { Experiment := ShapiroStep10GHzTest, consistent := shapiroStep10GHzTest_consistent },
    { Experiment := BCSGapRatioTest, consistent := bcsGapRatioTest_consistent },
    { Experiment := NbCriticalTempTest, consistent := nbCriticalTempTest_consistent },
    { Experiment := LondonPenetrationAlTest, consistent := londonPenetrationAlTest_consistent },
    { Experiment := YBCOCriticalTempTest, consistent := ybcoCriticalTempTest_consistent },
    { Experiment := BBNDeuteriumTest, consistent := bbnDeuteriumTest_consistent },
    { Experiment := BBNDeuteriumPredictedTest, consistent := bbnDeuteriumPredictedTest_consistent },
    { Experiment := BBNHelium4Test, consistent := bbnHelium4Test_consistent },
    { Experiment := EHTM872019Test, consistent := ehtM872019Test_consistent },
    { Experiment := EHTSgrA2022Test, consistent := ehtSgrA2022Test_consistent },
    { Experiment := KerrShadowCoefficientTest, consistent := kerrShadowCoefficientTest_consistent },
    { Experiment := M87ShadowTest, consistent := m87ShadowTest_consistent },
    { Experiment := SgrAShadowTest, consistent := sgrAShadowTest_consistent }
  ]

noncomputable def validationChunk1 : List ValidatedPrediction :=
  [
    { Experiment := M87MassTest, consistent := m87MassTest_consistent_with_estimate_bracket },
    { Experiment := CMBTemperatureTest, consistent := cmbTemperatureTest_consistent },
    { Experiment := HubblePlanckTest, consistent := hubblePlanckTest_consistent },
    { Experiment := DarkEnergyTest, consistent := darkEnergyTest_consistent },
    { Experiment := HubbleShoesTest, consistent := hubbleShoesTest_consistent },
    { Experiment := MercuryPerihelionTest, consistent := mercuryPerihelionTest_consistent },
    { Experiment := NANOGravGWBTest, consistent := nanoGravGWBTest_consistent },
    { Experiment := GW170817ChirpMassTest, consistent := gw170817ChirpMassTest_consistent },
    { Experiment := DeSitterEntropyTest, consistent := deSitterEntropyTest_consistent },
    { Experiment := DeSitterTemperatureTest, consistent := deSitterTemperatureTest_consistent },
    { Experiment := UniverseEntropyTest, consistent := universeEntropyTest_consistent },
    { Experiment := GW250114PrimaryMassTest, consistent := gw250114PrimaryMassTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := GW250114SecondaryMassTest, consistent := gw250114SecondaryMassTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := GW250114DeltaF220Test, consistent := gw250114DeltaF220Test_consistent },
    { Experiment := GW250114DeltaTau220Test, consistent := gw250114DeltaTau220Test_consistent },
    { Experiment := GW250114DeltaF221Test, consistent := gw250114DeltaF221Test_consistent },
    { Experiment := GW250114IMRMassTest, consistent := gw250114IMRMassTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := GW250114IMRSpinTest, consistent := gw250114IMRSpinTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := GW250114F220Test, consistent := gw250114F220Test_consistent },
    { Experiment := GW250114Tau220Test, consistent := gw250114Tau220Test_consistent },
    { Experiment := GravitySpeedTest, consistent := gravitySpeedTest_consistent },
    { Experiment := GW150914FinalMassTest, consistent := gw150914FinalMassTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := GW150914PrimaryMassTest, consistent := gw150914PrimaryMassTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := GW150914SecondaryMassTest, consistent := gw150914SecondaryMassTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := GW150914EnergyRadiatedTest, consistent := gw150914EnergyRadiatedTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := LigoBBHCountTest, consistent := ligoBBHCountTest_consistent },
    { Experiment := Holography.HawkingRadiatedEnergyTest, consistent := Holography.hawkingRadiatedEnergyTest_consistent },
    { Experiment := CowNeutronPhaseTest, consistent := cowNeutronPhaseTest_consistent },
    { Experiment := PPNGammaTest, consistent := ppnGammaTest_consistent },
    { Experiment := PPNBetaTest, consistent := ppnBetaTest_consistent },
    { Experiment := HulseTaylorTest, consistent := hulseTaylorTest_consistent },
    { Experiment := GWSpeedTest, consistent := gwSpeedTest_consistent },
    { Experiment := PlanckLengthTest, consistent := planckLengthTest_consistent },
    { Experiment := HolographicNoiseTest, consistent := holometer_consistency },
    { Experiment := HeisenbergSQLRatioN4Test, consistent := heisenbergSQLRatioN4Test_consistent },
    { Experiment := HeisenbergSQLRatioN3Test, consistent := heisenbergSQLRatioN3Test_consistent },
    { Experiment := NagataVisibilityTest, consistent := nagataVisibilityTest_consistent },
    { Experiment := NagataSensitivityTest, consistent := nagataSensitivityTest_consistent }
  ]

noncomputable def validationChunk2 : List ValidatedPrediction :=
  [
    { Experiment := ToyabeInfoEngineTest, consistent := toyabeInfoEngineTest_consistent },
    { Experiment := KoskiSETDemonTest, consistent := koskiSETDemonTest_consistent },
    { Experiment := SzilardCeilingTest, consistent := szilardCeilingTest_consistent },
    { Experiment := ShannonHartleyV92Test, consistent := shannonHartleyV92Test_consistent },
    { Experiment := HolevoQubitTest, consistent := holevoQubitTest_consistent },
    { Experiment := MiciusQKDTest, consistent := miciusQKDTest_consistent },
    { Experiment := LandauerHong2016Test, consistent := landauerHong2016Test_consistent },
    { Experiment := LandauerJun2014AsymptoticTest, consistent := landauerJun2014AsymptoticTest_consistent },
    { Experiment := LandauerGaudenzi2018Test, consistent := landauerGaudenzi2018Test_consistent },
    { Experiment := LandauerTest, consistent := landauerTest_consistent },
    { Experiment := LandauerBerutTest, consistent := landauerBerutTest_consistent },
    { Experiment := AphasicInductionExperiment, consistent := aphasic_induction_consistent },
    { Experiment := Moreva2014ExternalVisibilityTest, consistent := moreva2014ExternalVisibilityTest_consistent },
    { Experiment := Moreva2014InternalStationarityTest, consistent := moreva2014InternalStationarityTest_consistent },
    { Experiment := PageWoottersQMCeilingTest, consistent := pageWoottersQMCeilingTest_consistent },
    { Experiment := AsymptoticFreedomTest, consistent := asymptoticFreedomTest_consistent },
    { Experiment := AlphaSTauTest, consistent := alphaSTauTest_consistent },
    { Experiment := AlphaS1TeVTest, consistent := alphaS1TeVTest_consistent },
    { Experiment := Alpha1InvMZTest, consistent := alpha1InvMZTest_consistent },
    { Experiment := Alpha2InvMZTest, consistent := alpha2InvMZTest_consistent },
    { Experiment := Alpha3InvMZTest, consistent := alpha3InvMZTest_consistent },
    { Experiment := HensenBellTest, consistent := hensenBellTest_consistent },
    { Experiment := AspectBellTest, consistent := aspectBellTest_consistent },
    { Experiment := GiustinaBellTest, consistent := giustinaBellTest_consistent },
    { Experiment := ShalmBellTest, consistent := shalmBellTest_consistent },
    { Experiment := HensenCHSHTest, consistent := hensenCHSHTest_consistent },
    { Experiment := ShalmCHSHTest, consistent := shalmCHSHTest_consistent },
    { Experiment := GiustinaCHSHTest, consistent := giustinaCHSHTest_consistent },
    { Experiment := StorzCHSHTest, consistent := storzCHSHTest_consistent },
    { Experiment := CKMVudNeutron.CKMVudNeutronTest, consistent := CKMVudNeutron.ckmVudNeutronTest_consistent },
    { Experiment := BaseQMRatioTest, consistent := baseTest_consistent },
    { Experiment := AlphaAntihydrogenTest, consistent := alphaTest_consistent },
    { Experiment := KaonCPTMassTest, consistent := kaonCPTTest_consistent },
    { Experiment := JarlskogCPTest, consistent := jarlskogCPTest_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := NeutronChargeTest, consistent := neutronChargeTest_consistent },
    { Experiment := MatterNeutralityTest, consistent := matterNeutralityTest_consistent },
    { Experiment := CKMDirectRow1Test, consistent := ckmDirectRow1Test_consistent },
    { Experiment := NeutrinoCountCorrectedTest, consistent := neutrinoCountCorrectedTest_consistent },
    { Experiment := ElectronGMinus2Test, consistent := electronGMinus2Test_consistent }
  ]

noncomputable def validationChunk3 : List ValidatedPrediction :=
  [
    { Experiment := ProtonStabilityTest, consistent := protonStabilityTest_consistent },
    { Experiment := WeakMixingAngleTest, consistent := weakMixingAngleTest_consistent },
    { Experiment := GlueballMassGapTest, consistent := glueballMassGapTest_consistent },
    { Experiment := PionMassTest, consistent := pionMassTest_consistent },
    { Experiment := StringTensionTest, consistent := stringTensionTest_consistent },
    { Experiment := HiggsMassTest, consistent := higgsMassTest_consistent },
    { Experiment := HiggsVEVTest, consistent := higgsVEVTest_consistent },
    { Experiment := HydrogenLadderRatioTest, consistent := hydrogenLadderRatioTest_consistent },
    { Experiment := Hydrogen1S3SReducedMassTest, consistent := hydrogen1S3SReducedMassTest_consistent },
    { Experiment := HydrogenLamb1STest, consistent := hydrogenLamb1STest_consistent },
    { Experiment := MuoniumReducedMassTest, consistent := muoniumReducedMassTest_consistent },
    { Experiment := PositroniumBohrTest, consistent := positroniumBohrTest_consistent },
    { Experiment := LymanAlphaReducedMassTest, consistent := lymanAlphaReducedMassTest_consistent },
    { Experiment := BalmerAlphaReducedMassTest, consistent := balmerAlphaReducedMassTest_consistent },
    { Experiment := HydrogenIonizationReducedMassTest, consistent := hydrogenIonizationReducedMassTest_consistent },
    { Experiment := LambShiftRecoilTwoLoopTest, consistent := lambShiftRecoilTwoLoopTest_consistent },
    { Experiment := LambShiftRecoilTwoLoopQedTest, consistent := lambShiftRecoilTwoLoopQedTest_consistent },
    { Experiment := LambShiftTest, consistent := lambShiftTest_consistent },
    { Experiment := LambShiftQedPredictionTest, consistent := lambShiftQedPredictionTest_consistent },
    { Experiment := MuonGMinus2Test, consistent := muonGMinus2Test_consistent },
    { Experiment := MuonicLambShiftCodata2022Test, consistent := muonicLambShiftCodata2022Test_consistent },
    { Experiment := NeutrinoGenerationTest, consistent := neutrinoGenerationTest_consistent },
    { Experiment := NeutrinoKatrinSeesawTest, consistent := neutrinoKatrinSeesawTest_consistent },
    { Experiment := NeutrinoDeltaM21SolarTest, consistent := neutrinoDeltaM21SolarTest_consistent },
    { Experiment := NeutronLifetimeMasterFormula.NeutronLifetimeMasterFormulaTest, consistent := NeutronLifetimeMasterFormula.neutronLifetimeMasterFormulaTest_consistent },
    { Experiment := PositroniumOrderAlpha4Test, consistent := positroniumOrderAlpha4Test_consistent },
    { Experiment := MassGapScaleTest, consistent := proton_mass_supports_gap },
    { Experiment := Su3DimensionTest, consistent := su3_dimension_matches_gauge_algebra },
    { Experiment := StrongCouplingMZTest, consistent := strongCouplingMZTest_consistent },
    { Experiment := UpQuarkMassTest, consistent := upQuarkMassTest_consistent },
    { Experiment := BottomQuarkMassTest, consistent := bottomQuarkMassTest_consistent },
    { Experiment := DownQuarkMassTest, consistent := downQuarkMassTest_consistent },
    { Experiment := StrangeQuarkMassTest, consistent := strangeQuarkMassTest_consistent },
    { Experiment := CharmQuarkMassTest, consistent := charmQuarkMassTest_consistent },
    { Experiment := Hydrogen1S2STest, consistent := hydrogen1S2STest_consistent },
    { Experiment := TopQuarkMassTest, consistent := topQuarkMassTest_consistent },
    { Experiment := WBosonMassTest, consistent := wBosonMassTest_consistent },
    { Experiment := ZBosonMassTest, consistent := zBosonMassTest_consistent },
    { Experiment := ZooZBosonMassTest, consistent := zooZBosonMassTest_consistent },
    { Experiment := ZBosonWidthTest, consistent := zBosonWidthTest_consistent }
  ]

noncomputable def validationChunk4 : List ValidatedPrediction :=
  [
    { Experiment := ElectronMassTest, consistent := electronMassTest_consistent },
    { Experiment := MuonMassTest, consistent := muonMassTest_consistent },
    { Experiment := TauMassTest, consistent := tauMassTest_consistent },
    { Experiment := ProtonMassTest, consistent := protonMassTest_consistent },
    { Experiment := NeutronMassTest, consistent := neutronMassTest_consistent },
    { Experiment := PionChargedMassTest, consistent := pionChargedMassTest_consistent },
    { Experiment := PionNeutralMassTest, consistent := pionNeutralMassTest_consistent },
    { Experiment := KaonMassTest, consistent := kaonMassTest_consistent },
    { Experiment := JpsiMassTest, consistent := jpsiMassTest_consistent },
    { Experiment := UpsilonMassTest, consistent := upsilonMassTest_consistent },
    { Experiment := NeutronLifetimeTest, consistent := neutronLifetimeTest_consistent },
    { Experiment := MuonLifetimeTest, consistent := muonLifetimeTest_consistent },
    { Experiment := BuzekHilleryCeilingTest, consistent := buzekHilleryCeilingTest_consistent },
    { Experiment := LamasLinaresCloningTest, consistent := lamasLinaresCloningTest_consistent },
    { Experiment := CumminsNMRCloningTest, consistent := cumminsNMRCloningTest_consistent },
    { Experiment := SciarrinoPhaseCovariantTest, consistent := sciarrinoPhaseCovariantTest_consistent },
    { Experiment := SgrABekensteinTest, consistent := sgrABekensteinTest_consistent },
    { Experiment := M87BekensteinTest, consistent := m87BekensteinTest_consistent },
    { Experiment := BD2DCoeffC0Test, consistent := bd2DCoeffC0Test_consistent },
    { Experiment := BD2DCoeffC1Test, consistent := bd2DCoeffC1Test_consistent },
    { Experiment := BD2DCoeffC2Test, consistent := bd2DCoeffC2Test_consistent },
    { Experiment := BD2DChainActionTest, consistent := bd2DChainActionTest_consistent },
    { Experiment := BMVDetectabilityTest, consistent := bmvDetectabilityTest_consistent },
    { Experiment := BMVTestMassTest, consistent := bmvTestMassTest_consistent },
    { Experiment := BMVSeparationTest, consistent := bmvSeparationTest_consistent },
    { Experiment := BMVCoherenceTimeTest, consistent := bmvCoherenceTimeTest_consistent },
    { Experiment := GravitonMassTest, consistent := gravitonMassTest_consistent },
    { Experiment := AnalogHawkingTest, consistent := analogHawkingTest_consistent },
    { Experiment := ImmirziDreyer2003Test, consistent := immirziDreyer2003Test_consistent },
    { Experiment := ImmirziMeissner2004Test, consistent := immirziMeissner2004Test_consistent },
    { Experiment := LQCCriticalDensityTest, consistent := lqcCriticalDensityTest_consistent },
    { Experiment := LQCAreaGapTest, consistent := lqcAreaGapTest_consistent },
    { Experiment := LQCBounceIdentityTest, consistent := lqcBounceIdentityTest_consistent },
    { Experiment := EQGLowerBoundTest, consistent := eqgLowerBoundTest_consistent },
    { Experiment := GRBPhotonEnergyTest, consistent := grbPhotonEnergyTest_consistent },
    { Experiment := GRBPhotonEnergyHighTest, consistent := grbPhotonEnergyHighTest_consistent },
    { Experiment := GRBTimeLagBoundTest, consistent := grbTimeLagBoundTest_consistent },
    { Experiment := MMRatioDim5Test, consistent := mmRatioDim5Test_consistent },
    { Experiment := MMRatioDim6Test, consistent := mmRatioDim6Test_consistent },
    { Experiment := MMRatioDim7Test, consistent := mmRatioDim7Test_consistent }
  ]

noncomputable def validationChunk5 : List ValidatedPrediction :=
  [
    { Experiment := MMRatioDim2Test, consistent := mmRatioDim2Test_consistent },
    { Experiment := MMRatioDim4Test, consistent := mmRatioDim4Test_consistent },
    { Experiment := MMDimInferredTest, consistent := mmDimInferredTest_consistent },
    { Experiment := LQGMinSpinTest, consistent := lqgMinSpinTest_consistent },
    { Experiment := LQGSpinHalfCasimirTest, consistent := lqgSpinHalfCasimirTest_consistent },
    { Experiment := LQGBarberoImmirziTest, consistent := lqgBarberoImmirziTest_consistent },
    { Experiment := AharonovBohmTest, consistent := aharonovBohmTest_consistent },
    { Experiment := Somaschi2016AntibunchingTest, consistent := somaschi2016AntibunchingTest_consistent },
    { Experiment := Rosenfeld2017CHSHTest, consistent := rosenfeld2017CHSHTest_consistent },
    { Experiment := Weihs1998CHSHTest, consistent := weihs1998CHSHTest_consistent },
    { Experiment := Nadlinger2022CHSHTest, consistent := nadlinger2022CHSHTest_consistent },
    { Experiment := Hensen2016CHSHTest, consistent := hensen2016CHSHTest_consistent },
    { Experiment := Zhang2022CHSHTest, consistent := zhang2022CHSHTest_consistent },
    { Experiment := BBT2018ETHCHSHTest, consistent := bbt2018ETHCHSHTest_consistent },
    { Experiment := Matsukevich2008CHSHTest, consistent := matsukevich2008CHSHTest_consistent },
    { Experiment := Ansmann2009CHSHTest, consistent := ansmann2009CHSHTest_consistent },
    { Experiment := HBTThermalTest, consistent := hbtThermalTest_consistent },
    { Experiment := HBTCoherentTest, consistent := hbtCoherentTest_consistent },
    { Experiment := Beveratos2002NVTest, consistent := beveratos2002NVTest_consistent },
    { Experiment := HOMDipTest, consistent := homDipTest_consistent },
    { Experiment := HOMDipModernTest, consistent := homDipModernTest_consistent },
    { Experiment := HOMClassicalCeilingTest, consistent := homClassicalCeilingTest_consistent },
    { Experiment := Erven2014MerminTest, consistent := erven2014MerminTest_consistent },
    { Experiment := Hamel2014MerminTest, consistent := hamel2014MerminTest_consistent },
    { Experiment := MerminGHZTest, consistent := merminGHZTest_consistent },
    { Experiment := MerminGHZQMIdealTest, consistent := merminGHZQMIdealTest_consistent },
    { Experiment := MerminGHZLHVCeilingTest, consistent := merminGHZLHVCeilingTest_consistent },
    { Experiment := GroverThreeQubitTest, consistent := groverThreeQubitTest_consistent },
    { Experiment := HeisenbergScalingTest, consistent := heisenbergScalingTest_consistent },
    { Experiment := MagicStateFidelityTest, consistent := magicStateFidelityTest_consistent },
    { Experiment := QDPhotonicObjectivityTestA, consistent := qdPhotonicObjectivityTestA_consistent },
    { Experiment := QDPhotonicObjectivityTestB, consistent := qdPhotonicObjectivityTestB_consistent },
    { Experiment := SorkinKautenTest, consistent := sorkinKautenTest_consistent },
    { Experiment := SorkinSinhaTest, consistent := sorkinSinhaTest_consistent },
    { Experiment := Barreiro2008SDCTest, consistent := barreiro2008SDCTest_consistent },
    { Experiment := SDCLinearOpticsBoundTest, consistent := sdcLinearOpticsBoundTest_consistent },
    { Experiment := SDCQuantumMaxTest, consistent := sdcQuantumMaxTest_consistent },
    { Experiment := Williams2017CapacityTest, consistent := williams2017CapacityTest_consistent },
    { Experiment := TeleportationTest, consistent := teleportationTest_consistent },
    { Experiment := SycamoreXebTest, consistent := sycamoreXebTest_consistent }
  ]

noncomputable def validationChunk6 : List ValidatedPrediction :=
  [
    { Experiment := MandelstamTammCoefficientTest, consistent := mandelstamTammCoefficientTest_consistent },
    { Experiment := MargolusLevitinCoefficientTest, consistent := margolusLevitinCoefficientTest_consistent },
    { Experiment := LloydComputationCoefficientTest, consistent := lloydComputationCoefficientTest_consistent },
    { Experiment := Sat3FirstMomentN60Test, consistent := sat3FirstMomentN60Test_consistent },
    { Experiment := SatPopperCell.Sat3PopperCellTest, consistent := SatPopperCell.sat3PopperCellTest_consistent },
    { Experiment := SatPopperCell.Sat3TailBandN60A55Test, consistent := SatPopperCell.sat3TailBandN60A55Test_consistent },
    { Experiment := Biosphere_Below_Sun_Compute_Ceiling, consistent := biosphere_consistent_below_sun_ceiling },
    { Experiment := StacksLabelOverstatementExperiment, consistent := stacksFidelity_label_overstatement_consistent },
    { Experiment := Apple_M4_Max_BelowLloydCeiling, consistent := apple_m4_max_consistent_with_lloyd_ceiling },
    { Experiment := Commodity_2003_BelowLloydCeiling, consistent := commodity_2003_consistent_with_lloyd_ceiling },
    { Experiment := Lloyd_Ceiling_PrintedBand, consistent := lloyd_printed_value_consistent_with_own_band },
    { Experiment := SpecFailureExperiment, consistent := spec_failure_consistent },
    { Experiment := BCSRatioTinTest, consistent := bcsRatioTinTest_consistent },
    { Experiment := BCSRatioAluminumTest, consistent := bcsRatioAluminumTest_consistent },
    { Experiment := UniverseEntropyEganLineweaverTest, consistent := universeEntropyEganLineweaverTest_consistent },
    { Experiment := CosmicHorizonBoussoBoundTest, consistent := cosmicHorizonBoussoBoundTest_consistent },
    { Experiment := SmbhEntropyDominanceTest, consistent := smbhEntropyDominanceTest_consistent },
    { Experiment := SchwarzschildBoussoSaturationTest, consistent := schwarzschildBoussoSaturationTest_consistent },
    { Experiment := Duda2013RansOverheadTest, consistent := duda2013RansOverheadTest_consistent },
    { Experiment := QDPhotonicPointerCoherenceATest, consistent := qdPhotonicPointerCoherenceATest_consistent },
    { Experiment := QDPhotonicPointerCoherenceBTest, consistent := qdPhotonicPointerCoherenceBTest_consistent },
    { Experiment := VIP2PauliExclusionTest, consistent := vip2PauliExclusionTest_consistent },
    { Experiment := AlphaFourWayBridge.QHECalculableCapacitorAlphaTest, consistent := AlphaFourWayBridge.qheCalculableCapacitorAlphaTest_consistent },
    { Experiment := AlphaFourWayBridge.MuoniumLambShiftTest, consistent := AlphaFourWayBridge.muoniumLambShiftTest_consistent },
    { Experiment := VudNeutronSuperallowedRatio.UCNTauBottleLifetimeTest, consistent := VudNeutronSuperallowedRatio.ucnTauBottleLifetimeTest_consistent },
    { Experiment := BKTBishopReppyUniversalJumpTest, consistent := bkt_bishop_reppy_universal_jump_consistent },
    { Experiment := Kirchmair2009PMSingletTest, consistent := kirchmair2009PMSingletTest_consistent, priorRegime := .DirectPriorFree, priorRegimeAudit := .ExplicitlyAudited },
    { Experiment := Kirchmair2009PMMin10Test, consistent := kirchmair2009PMMin10Test_consistent, priorRegime := .DirectPriorFree, priorRegimeAudit := .ExplicitlyAudited }
  ]

noncomputable def validationRegistry : List ValidatedPrediction :=
  validationChunk0 ++ validationChunk1 ++ validationChunk2 ++ validationChunk3 ++ validationChunk4 ++ validationChunk5 ++ validationChunk6

noncomputable def refutationRegistry : List RefutedBound :=
  [
    { datum := co_vibrational_spacing_ratio, rivalBand := (Set.Icc (999 / 1000 : ℝ) (1001 / 1000)), refuted := co_spacing_ratio_not_consistent_with_harmonic },
    { datum := depicciotto_1997_fqhe_quasiparticle_charge_third, rivalBand := ((Set.Icc (25/100 : ℝ) (40/100))ᶜ), refuted := fqhe_outside_laughlin_band_falsified },
    { datum := depicciotto_1997_fqhe_quasiparticle_charge_third, rivalBand := (Set.Ici (1/2 : ℝ)), refuted := fqhe_half_charge_falsified },
    { datum := josephson_cgpm_1988, rivalBand := (Set.Icc (0 : ℝ) 0), refuted := josephson_excludes_zero },
    { datum := josephson_cgpm_1988, rivalBand := (Set.Icc (0 : ℝ) 1), refuted := josephson_cgpm_disjoint_from_classical },
    { datum := ybco_critical_temp, rivalBand := (Set.Icc (0 : ℝ) 40), refuted := ybco_exceeds_bcs_limit_violates },
    { datum := bbn_lithium7_observed, rivalBand := (Set.Icc (537 / 100 : ℝ) (587 / 100)), refuted := bbn_lithium7_not_consistent_with_sbbn_band },
    { datum := eht_m87_2019_ring_diameter_uas, rivalBand := (Set.Ici (100 : ℝ)), refuted := m87_hyper_diameter_falsified },
    { datum := m87_shadow_diameter, rivalBand := (Set.Icc (0 : ℝ) 10), refuted := modified_gravity_no_shadow_violates },
    { datum := hubble_planck, rivalBand := (Set.Icc 69 71), refuted := compromise_h0_inconsistent_with_planck },
    { datum := hubble_shoes, rivalBand := (Set.Icc 69 71), refuted := compromise_h0_inconsistent_with_shoes },
    { datum := mercury_perihelion_residual, rivalBand := (Set.Icc 0 (30 : ℚ)), refuted := newtonian_mercury_falsified },
    { datum := gw250114_primary_mass, rivalBand := (Set.Ici 52), refuted := gw250114_primary_mass_refutes_area_violating_band },
    { datum := cow_neutron_phase_ratio, rivalBand := (Set.Icc 0 (95 / 100)), refuted := cow_neutron_phase_ep_deficit_falsified },
    { datum := gw_speed_ratio, rivalBand := (Set.Icc 0 (9 / 10)), refuted := slow_gravity_falsified },
    { datum := hogan_holographic_noise_prediction, rivalBand := (Set.Icc (-1 : ℝ) 1), refuted := hogan_prediction_not_consistent_with_null_band },
    { datum := nagata_phase_sensitivity_multiple, rivalBand := (Set.Ici (4 : ℝ)), refuted := supra_heisenberg_falsified },
    { datum := nagata_four_photon_visibility, rivalBand := (Set.Ici (99 / 100 : ℝ)), refuted := perfect_visibility_falsified },
    { datum := toyabe_info_engine_work_ratio, rivalBand := (Set.Ici (8/10 : ℝ)), refuted := toyabe_trans_szilard_extraction_falsified },
    { datum := holevo_qubit_bound, rivalBand := (Set.Icc (0 : ℝ) (1 / 2)), refuted := holevo_sub_capacity_falsified },
    { datum := holevo_superluminal_claim, rivalBand := (TestablePrediction.theoreticalBound (alpha := HolevoQubitTest)), refuted := holevo_superluminal_rate_falsified },
    { datum := landauer_hong2016_nanomagnet, rivalBand := (Set.Iio (1 : ℝ)), refuted := landauer_hong2016_not_sub_landauer },
    { datum := sub_landauer_mutant, rivalBand := (TestablePrediction.theoreticalBound (alpha := LandauerTest)), refuted := sub_landauer_claim_falsified },
    { datum := z_mass_mutant, rivalBand := (Set.Icc 88 95), refuted := z_mass_mutant_rejected },
    { datum := alpha_inverse_mutant, rivalBand := (Set.Icc ((137035999156 : ℝ) / 1000000000)
                 ((137035999198 : ℝ) / 1000000000)), refuted := alpha_mutant_rejected },
    { datum := proton_mass_gev_mutant, rivalBand := (Set.Icc (8/10) (12/10)), refuted := proton_unit_mutant_rejected },
    { datum := electron_mass_negative, rivalBand := (Set.Icc (1/10) 1), refuted := negative_electron_rejected },
    { datum := moreva_2014_external_visibility, rivalBand := (Set.Iic (2/10 : ℝ)), refuted := sub_coherence_visibility_falsified },
    { datum := hensen2015, rivalBand := (Set.Icc 0 2), refuted := hensen_violates_lhv },
    { datum := aspect1982, rivalBand := (Set.Icc 0 2), refuted := aspect_violates_lhv },
    { datum := giustina2015, rivalBand := (Set.Icc 0 2), refuted := giustina_violates_lhv },
    { datum := shalm2015, rivalBand := (Set.Icc 0 2), refuted := shalm_violates_lhv },
    { datum := hensen_chsh, rivalBand := (Set.Icc 0 2), refuted := hensen_falsifies_lhv },
    { datum := shalm_chsh, rivalBand := (Set.Icc 0 2), refuted := shalm_falsifies_lhv },
    { datum := giustina_chsh, rivalBand := (Set.Icc 0 2), refuted := giustina_falsifies_lhv },
    { datum := storz_chsh, rivalBand := (Set.Icc 0 2), refuted := storz_falsifies_lhv },
    { datum := jarlskog_invariant, rivalBand := (Set.Icc (0 : ℝ) (1 / 10000000)), refuted := cp_conserving_falsified },
    { datum := ckm_row1_direct_sum, rivalBand := (Set.Icc 1 1), refuted := ckm_direct_row1_not_consistent_with_unitarity },
    { datum := matter_neutrality, rivalBand := (Set.Ici (1000 : ℝ)), refuted := matter_neutrality_not_consistent_with_charge_excess },
    { datum := neutron_charge, rivalBand := (Set.Ici (1000 : ℝ)), refuted := neutron_charge_not_consistent_with_charge_excess },
    { datum := neutrino_generations_lep_corrected, rivalBand := (Set.Ioo (7 / 2 : ℝ) (9 / 2)), refuted := neutrino_count_corrected_not_consistent_with_four },
    { datum := electron_ae_measured, rivalBand := (Set.Icc (0 : ℝ) 0), refuted := electron_ae_falsifies_classical },
    { datum := proton_lifetime_limit, rivalBand := (Set.Iic (5 * 10 ^ 33 : ℝ)), refuted := superK_excludes_5e33_lifetimes },
    { datum := hydrogen_2s_6p_2026, rivalBand := hydrogenLeadingBand, refuted := hydrogen2026_refutes_leading_band },
    { datum := hydrogen_2s_6p_2026, rivalBand := hydrogenDiracBand, refuted := hydrogen2026_refutes_dirac_band },
    { datum := hydrogen_2s_6p_2026, rivalBand := hydrogenFiniteMassBand, refuted := hydrogen_refutes_finite_mass_band },
    { datum := hydrogen_ladder_ratio_1s3s_1s2s, rivalBand := (Set.Icc (37037 / 31250 : ℝ) (1000001 / 843750)), refuted := ladder_ratio_not_consistent_at_1e6 },
    { datum := hydrogen_1s_3s_grinin2020, rivalBand := (Set.Icc (3289743264991992476 / 1125 : ℝ) (3289940655509607524 / 1125)), refuted := hydrogen_1s_3s_infiniteMass_bohr_falsified },
    { datum := hydrogen_lamb_1s_berkeland1995, rivalBand := (Set.Icc (0 : ℝ) 1), refuted := lamb_1s_falsifies_dirac },
    { datum := muonium_1s_2s_meyer2000, rivalBand := (Set.Icc (1233666061279348119 / 500 : ℝ) (1233715408908751881 / 500)), refuted := muonium_infiniteMass_bohr_falsified },
    { datum := positronium_1s_2s_fee1993, rivalBand := (Set.Icc (12336537243719971785 / 10000 : ℝ) (12337277458161028215 / 10000)), refuted := positronium_naive_not_consistent_at_3e5 },
    { datum := hydrogen_lyman_alpha_nist, rivalBand := (Set.Icc (12149857 / 100000) (12150585 / 100000)), refuted := lymanAlpha_infiniteMass_bohr_falsified },
    { datum := hydrogen_balmer_alpha_nist, rivalBand := (Set.Icc (6560923 / 10000) (6561316 / 10000)), refuted := balmerAlpha_infiniteMass_bohr_falsified },
    { datum := hydrogen_ionization_nist, rivalBand := (Set.Icc (13605292 / 10 ^ 6) (13606108 / 10 ^ 6)), refuted := ionization_infiniteMass_bohr_falsified },
    { datum := lamb_shift_2s_2p, rivalBand := (Set.Icc (10590337 / 10 ^ 4 : ℝ) (10596342 / 10 ^ 4)), refuted := lamb_infinite_mass_two_term_band_refuted },
    { datum := lamb_shift_2s_2p, rivalBand := (Set.Icc (0 : ℝ) 1), refuted := lamb_shift_falsifies_dirac },
    { datum := muon_amu_exp_2025, rivalBand := (Set.Icc (0 : ℝ) (1/1000)), refuted := classical_amu_zero_violates },
    { datum := muonic_hydrogen_lamb_shift_2013, rivalBand := (MuonicHydrogen.lambShiftBandOf proton_charge_radius_codata2010), refuted := muonic_lamb_shift_refutes_codata2010_radius },
    { datum := proton_charge_radius_codata2010, rivalBand := (Set.Icc (84 / 100 : ℝ) (842 / 1000)), refuted := proton_radius_codata2010_outside_muonic_band },
    { datum := muonic_hydrogen_lamb_shift_2013, rivalBand := (MuonicHydrogen.leadingOrderBandOf proton_charge_radius), refuted := muonic_lamb_shift_refutes_leading_order_theory },
    { datum := neutrino_generations_pdg2026, rivalBand := (Set.Icc (39/10) (41/10)), refuted := not_four_generations },
    { datum := positronium_1s_2s_fee1993, rivalBand := (Set.Icc ((positroniumPrediction_1s_2s_alpha4 * (1 - 1 / 10 ^ 6) : ℚ) : ℝ)
        ((positroniumPrediction_1s_2s_alpha4 * (1 + 1 / 10 ^ 6) : ℚ) : ℝ)), refuted := positronium_alpha4_not_consistent_at_1e6 },
    { datum := up_quark_mass, rivalBand := (Set.Icc (-1/10 : ℝ) (1/10)), refuted := massless_up_quark_falsified },
    { datum := top_mass_world, rivalBand := (Set.Icc (0 : ℝ) 100), refuted := technicolor_light_top_violates },
    { datum := w_boson_mass_cms, rivalBand := (Set.Icc (8042/100) (8045/100)), refuted := cdf_anomaly_inconsistent },
    { datum := sciarrino_1to3_phase_covariant_cloning, rivalBand := (Set.Icc (7 / 9 : ℝ) (85 / 100)), refuted := sciarrino_yaml_085_bound_unprovable },
    { datum := lamas_linares_photon_cloning_fidelity, rivalBand := (Set.Ici (95 / 100 : ℝ)), refuted := perfect_cloning_falsified },
    { datum := lamas_linares_photon_cloning_fidelity, rivalBand := (Set.Ici (96 / 100 : ℝ)), refuted := supra_buzek_hillery_falsified },
    { datum := lqc_critical_density_ratio, rivalBand := (Set.Ici (1 : ℝ)), refuted := lqc_transplanckian_bounce_falsified },
    { datum := aharonov_bohm_phase_ratio, rivalBand := (Set.Icc 0 (1 / 2)), refuted := aharonov_bohm_no_effect_falsified },
    { datum := somaschi2016_g2, rivalBand := (Set.Ici 1), refuted := somaschi2016_refutes_classical_band },
    { datum := rosenfeld2017_chsh, rivalBand := (Set.Icc 0 2), refuted := rosenfeld2017_violates_lhv },
    { datum := weihs1998_chsh, rivalBand := (Set.Icc 0 2), refuted := weihs1998_violates_lhv },
    { datum := nadlinger2022_chsh, rivalBand := (Set.Icc 0 2), refuted := nadlinger2022_violates_lhv },
    { datum := hensen2016_chsh, rivalBand := (Set.Icc 0 2), refuted := hensen2016_violates_lhv },
    { datum := zhang2022_chsh, rivalBand := (Set.Icc 0 2), refuted := zhang2022_violates_lhv },
    { datum := bbt2018_eth_chsh, rivalBand := (Set.Icc 0 2), refuted := bbt2018_eth_violates_lhv },
    { datum := matsukevich2008_chsh, rivalBand := (Set.Icc 0 2), refuted := matsukevich2008_violates_lhv },
    { datum := ansmann2009_chsh, rivalBand := (Set.Icc 0 2), refuted := ansmann2009_violates_lhv },
    { datum := beveratos_2002_nv_g2_zero, rivalBand := (Set.Iic (-1/10 : ℝ)), refuted := negative_g2_zero_falsified },
    { datum := hom_dip_hom_1987, rivalBand := (Set.Icc (0 : ℝ) (1 / 2)), refuted := classical_hom_interval_falsified },
    { datum := hom_dip_on_chip_modern, rivalBand := (Set.Icc (0 : ℝ) (1 / 2)), refuted := classical_strongly_falsified },
    { datum := erven2014_mermin, rivalBand := (Set.Iic 2), refuted := erven2014_mermin_refutes_classical },
    { datum := hamel2014_mermin, rivalBand := (Set.Iic 2), refuted := hamel2014_mermin_refutes_classical },
    { datum := mermin_ghz_pan_2000, rivalBand := (Set.Icc (0 : ℝ) 2), refuted := lhv_interval_falsified },
    { datum := grover_3qubit_iterations, rivalBand := (Set.Icc (0 : ℝ) 1), refuted := grover_sub_optimal_iterations_falsified },
    { datum := barreiro_2008_sdc_capacity, rivalBand := (Set.Ici (21/10 : ℝ)), refuted := trans_quantum_sdc_rate_falsified },
    { datum := williams2017_sdc_capacity, rivalBand := (Set.Iic (Real.logb 2 3)), refuted := williams2017_refutes_three_state_band },
    { datum := mandelstam_tamm_saturation_coefficient, rivalBand := (Set.Iic (1 : ℝ)), refuted := sub_mandelstam_tamm_evolution_falsified },
    { datum := mandelstam_tamm_saturation_coefficient, rivalBand := (Set.Iio mtSaturationCoefficient), refuted := sub_mandelstam_tamm_evolution_falsified_tight },
    { datum := mandelstam_tamm_saturation_coefficient, rivalBand := (Set.Iio ((15707 : ℝ) / 10000)), refuted := sub_mandelstam_tamm_evolution_falsified_rational },
    { datum := biosphere_neuronal_rate_measurement, rivalBand := (Set.Ici ((69 : ℝ) * 10 ^ 44)), refuted := biosphere_below_sun_compute_ceiling_falsified },
    { datum := lloyd_2000_ultimate_ceiling_ops_per_second, rivalBand := (Set.Ici ((55 : ℝ) * 10 ^ 49)), refuted := above_lloyd_ceiling_falsified },
    { datum := duda_2013_rans_overhead, rivalBand := (Set.Iio (0 : ℝ)), refuted := duda_2013_sub_entropy_falsified },
    { datum := vip2_2022_pauli_exclusion_bound, rivalBand := (Set.Ici ((1 : ℝ) / 10 ^ 40)), refuted := vip2_2022_falsifies_order_1e40_pep_violation },
    { datum := AlphaFourWayBridge.muonium_lamb_shift_ohayon2022, rivalBand := (Set.Icc (10578 / 10 : ℝ) (10579 / 10)), refuted := AlphaFourWayBridge.muonium_lamb_inconsistent_with_hydrogen_band },
    { datum := gw250114_tau_220, rivalBand := (Set.Icc (0 : ℝ) (2713 / 1000000)), refuted := KerrRingdownShadowBridge.gw250114_tau_refutes_schwarzschild_band },
    { datum := kirchmair2009_pm_singlet, rivalBand := (Set.Iic 4), refuted := kirchmair2009_pm_singlet_refutes_nchv },
    { datum := kirchmair2009_pm_min10, rivalBand := (Set.Iic 4), refuted := kirchmair2009_pm_min10_refutes_nchv }
  ]

structure BandClaim where
  datum : Measurement
  band : Set ℝ
  holds : datum.consistentWith band
  priorRegime : PriorRegime := .DirectPriorFree
  priorRegimeValid : priorRegime.isRegistryAdmissible = true := by rfl
  priorRegimeAudit : PriorRegimeAudit := .UnauditedLegacy

theorem BandClaim.cannot_be_globalFitQuarantined (b : BandClaim) :
    b.priorRegime ≠ PriorRegime.GlobalFitQuarantined :=
  PriorRegime.ne_globalFitQuarantined_of_admissible b.priorRegimeValid

theorem BandClaim.cannot_be_historicalBenchQuarantined (b : BandClaim) :
    b.priorRegime ≠ PriorRegime.HistoricalBenchQuarantined :=
  PriorRegime.ne_historicalBenchQuarantined_of_admissible b.priorRegimeValid

noncomputable def bandRegistry : List BandClaim :=
  [
    { datum := awareness_A2_temperature, band := (Set.Ioc 0 500), holds := awarenessA2Test_consistent_paper_bound },
    { datum := co_vibrational_spacing_ratio, band := (Set.Icc (985 / 1000 : ℝ) (99 / 100)), holds := co_spacing_ratio_within_anharmonic_band },
    { datum := casimir_force_decca, band := (Set.Icc (99/100) (101/100)), holds := casimir_matches_qft },
    { datum := josephson_cgpm_1988, band := (Set.Icc (4835977 / 10 : ℝ) (4835981 / 10)), holds := josephson_cgpm_consistent_with_exact },
    { datum := flux_quantum_deaver_fairbank, band := (Set.Icc (204 / 100 : ℝ) (210 / 100)), holds := flux_quantum_matches_h_over_2e },
    { datum := shapiro_step_10ghz, band := (Set.Icc (202 / 10 : ℝ) (212 / 10)), holds := shapiro_step_confirms_josephson_relation },
    { datum := bcs_gap_ratio, band := (Set.Icc (350/100 : ℝ) (356/100)), holds := bcs_gap_ratio_consistent },
    { datum := london_penetration_al, band := (Set.Icc (30 : ℝ) 70), holds := london_penetration_al_consistent },
    { datum := nb_critical_temp, band := (Set.Icc (9 : ℝ) 10), holds := nb_is_conventional },
    { datum := ybco_critical_temp, band := (Set.Icc (85 : ℝ) 100), holds := ybco_critical_temp_consistent },
    { datum := m87_shadow_diameter, band := (Set.Icc (38 : ℝ) 46), holds := m87_shadow_consistent_with_gr },
    { datum := m87_bh_mass, band := (Set.Icc (4 : ℝ) 10), holds := m87_bh_mass_consistent_with_estimate_bracket },
    { datum := sgra_shadow_diameter, band := (Set.Icc (47 : ℝ) 56), holds := sgra_shadow_consistent_with_gr },
    { datum := alpha_s_mz, band := (Set.Icc (10/100) (13/100)), holds := alpha_s_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := sin2_theta_w, band := (Set.Icc (22/100) (24/100)), holds := sin2_theta_w_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := proton_electron_mass_ratio, band := (Set.Icc 1836 1837), holds := mass_ratio_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := rydberg_constant, band := (Set.Icc 10973731 10973732), holds := rydberg_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := gravitational_constant_scaled, band := (Set.Icc (667/100) (668/100)), holds := gravitational_constant_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := proton_charge_radius, band := (Set.Icc (82/100) (88/100)), holds := proton_charge_radius_consistent, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := alpha_inverse_mutant, band := (Set.Icc ((13703 : ℝ)/100) (13704/100)), holds := alpha_transposed_passes_canonical_band },
    { datum := alpha_s_5sigma_high, band := (Set.Icc (10/100) (13/100)), holds := alpha_s_5sigma_still_passes },
    { datum := hensen2015, band := (Set.Icc 0 (2 * Real.sqrt 2)), holds := hensen_consistent_with_qm },
    { datum := aspect1982, band := (Set.Icc 0 (2 * Real.sqrt 2)), holds := aspect_consistent_with_qm },
    { datum := giustina2015, band := (Set.Icc 0 (2 * Real.sqrt 2)), holds := giustina_consistent_with_qm },
    { datum := shalm2015, band := (Set.Icc 0 (2 * Real.sqrt 2)), holds := shalm_consistent_with_qm },
    { datum := electron_ae_measured, band := (Set.Icc (1159 / 1000000) (1160 / 1000000)), holds := electron_ae_consistent_with_qed_bound },
    { datum := ConditionalCsRecoilQED.electron_ae_qed, band := (Set.Icc (1159 / 1000000) (1160 / 1000000)), holds := ConditionalCsRecoilQED.electron_ae_qed_in_bound, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := hydrogen_ground_state_energy, band := (Set.Icc (-1362 / 100) (-1359 / 100)), holds := hydrogen_ground_state_consistent },
    { datum := hydrogen_lyman_alpha, band := (Set.Icc (1019 / 100) (1022 / 100)), holds := hydrogen_lyman_alpha_consistent },
    { datum := hydrogen_balmer_alpha, band := (Set.Icc (187 / 100) (190 / 100)), holds := hydrogen_balmer_alpha_consistent },
    { datum := lamb_shift_2s_2p, band := (Set.Icc 1050 1065), holds := lamb_shift_in_qed_window },
    { datum := lamb_shift_qed_prediction, band := (Set.Icc 1050 1065), holds := lamb_shift_qed_in_window, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := muon_amu_exp_2025, band := (Set.Icc (1/1000 : ℝ) (2/1000)), holds := muon_amu_consistent_with_qed_scale },
    { datum := muon_amu_sm_wp25, band := (TestablePrediction.theoreticalBound (alpha := MuonGMinus2Test)), holds := muon_amu_sm_wp25_consistent_with_bound, priorRegime := .ConditionalBranch, priorRegimeAudit := .ExplicitlyAudited },
    { datum := neutrino_generations_pdg2026, band := (Set.Icc (298/100 : ℝ) (302/100)), holds := three_generations },
    { datum := neutrino_mass_katrin, band := (Set.Icc 0 2), holds := katrin_seesaw_band_consistent },
    { datum := delta_m21_squared, band := (Set.Icc 6 9), holds := delta_m21_solar_band_consistent },
    { datum := positronium_1s_2s_fee1993, band := (Set.Icc ((positroniumPrediction_1s_2s_alpha4 * (1 - bohrTolerance) : ℚ) : ℝ)
        ((positroniumPrediction_1s_2s_alpha4 * (1 + bohrTolerance) : ℚ) : ℝ)), holds := positronium_alpha4_consistent_at_hydrogen_tolerance },
    { datum := hydrogen_1s_2s, band := (Set.Icc (2465000000000000 : ℝ) 2468000000000000), holds := hydrogen_1s_2s_consistent_with_rydberg },
    { datum := hydrogen_1s_2s, band := (Set.Icc (0 : ℝ) 2470000000000000), holds := hydrogen_1s_2s_consistent_below_2470THz },
    { datum := z_boson_mass, band := (Set.Icc 88 95), holds := z_boson_mass_consistent },
    { datum := z_boson_width, band := (Set.Icc 2 3), holds := z_boson_width_consistent },
    { datum := electron_mass_mev, band := (Set.Icc (1/10) 1), holds := electron_mass_consistent },
    { datum := muon_mass_mev, band := (Set.Icc 100 120), holds := muon_mass_consistent },
    { datum := tau_lepton_mass, band := (Set.Icc 1700 1900), holds := tau_mass_consistent },
    { datum := proton_mass_mev, band := (Set.Icc 900 980), holds := proton_mass_consistent },
    { datum := neutron_mass_mev, band := (Set.Icc 900 980), holds := neutron_mass_consistent },
    { datum := pion_charged_mass, band := (Set.Icc 130 150), holds := pion_charged_consistent },
    { datum := pion_neutral_mass, band := (Set.Icc 130 145), holds := pion_neutral_consistent },
    { datum := kaon_charged_mass, band := (Set.Icc 480 510), holds := kaon_mass_consistent },
    { datum := jpsi_mass, band := (Set.Icc 3000 3200), holds := jpsi_mass_consistent },
    { datum := upsilon_mass, band := (Set.Icc 9300 9600), holds := upsilon_mass_consistent },
    { datum := neutron_lifetime, band := (Set.Icc 870 890), holds := neutron_lifetime_consistent },
    { datum := muon_lifetime_us, band := (Set.Icc 2 (5/2)), holds := muon_lifetime_consistent },
    { datum := cosmic_horizon_bousso_bound_log10, band := Set.Icc (122 : ℝ) 123, holds := cosmicHorizonBoussoBound_interval_in_unit_band },
    { datum := hom_dip_hom_1987, band := (Set.Icc (78 / 100 : ℝ) (88 / 100)), holds := hom_1987_within_observation_window },
    { datum := hom_dip_on_chip_modern, band := (Set.Icc (98 / 100 : ℝ) (100 / 100)), holds := hom_modern_near_unity },
    { datum := mermin_ghz_pan_2000, band := (Set.Icc (0 : ℝ) 4), holds := mermin_pan_consistent_quantum },
    { datum := barreiro_2008_sdc_capacity, band := (Set.Ioc (Real.logb 2 3) (Real.logb 2 4)), holds := barreiro2008_window_matches_derived },
    { datum := stacksFidelity_frontier_overstated_either, band := (Set.Icc 2 12), holds := stacksFidelity_either_in_band }
  ]

theorem validationRegistry_length : validationRegistry.length = 264 := by
  simp only [validationRegistry, validationChunk0, validationChunk1, validationChunk2, validationChunk3, validationChunk4, validationChunk5, validationChunk6, List.length_append, List.length_cons,
    List.length_nil]

theorem refutationRegistry_length : refutationRegistry.length = 99 := by
  simp only [refutationRegistry, List.length_cons, List.length_nil]

theorem bandRegistry_length : bandRegistry.length = 60 := by
  simp only [bandRegistry, List.length_cons, List.length_nil]

private theorem validation_omnibus_step0 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) ∧
    TestablePrediction.isConsistent (alpha := CMCPreferenceExperiment) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) ∧
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) ∧
    TestablePrediction.isConsistent (alpha := CasimirLamoreauxTest) ∧
    TestablePrediction.isConsistent (alpha := QHETest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) ∧
    TestablePrediction.isConsistent (alpha := Helium4LambdaTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) ∧
    TestablePrediction.isConsistent (alpha := DebyeCopperTest) ∧
    TestablePrediction.isConsistent (alpha := BKTUniversalJumpTest) ∧
    R :=
  ⟨awarenessA1Test_consistent, awarenessA2Test_consistent, awarenessA3Test_consistent, awarenessA4Test_consistent, cmc_preference_consistent, collectiveSparseCodeTest_consistent, casimirEffectTest_consistent, casimirLamoreauxTest_consistent, qheTest_consistent, josephsonKJTest_consistent, vonKlitzingRKTest_consistent, helium4_lambda_consistent, von_klitzing_1980_consistent, debye_copper_consistent, bkt_universal_jump_consistent, hR⟩

private theorem validation_omnibus_step1 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) ∧
    R :=
  ⟨aluminum_coherence_consistent, dePicciotto1997FQHETest_consistent, dolev2008FQHETest_consistent, laughlin1983FQHETest_consistent, graphene_rxy_nu2_consistent, graphene_rxy_nu6_consistent, graphene_rxy_nu10_consistent, graphene_berry_phase_consistent, josephsonCgpmTest_consistent, josephsonSi2019Test_consistent, fluxQuantumDeaverFairbankTest_consistent, shapiroStep10GHzTest_consistent, bcsGapRatioTest_consistent, nbCriticalTempTest_consistent, londonPenetrationAlTest_consistent, ybcoCriticalTempTest_consistent, hR⟩

private theorem validation_omnibus_step2 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := HubbleShoesTest) ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    R :=
  ⟨bbnDeuteriumTest_consistent, bbnDeuteriumPredictedTest_consistent, bbnHelium4Test_consistent, ehtM872019Test_consistent, ehtSgrA2022Test_consistent, kerrShadowCoefficientTest_consistent, m87ShadowTest_consistent, sgrAShadowTest_consistent, m87MassTest_consistent_with_estimate_bracket, cmbTemperatureTest_consistent, hubblePlanckTest_consistent, darkEnergyTest_consistent, hubbleShoesTest_consistent, mercuryPerihelionTest_consistent, nanoGravGWBTest_consistent, gw170817ChirpMassTest_consistent, hR⟩

private theorem validation_omnibus_step3 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF221Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRSpinTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) ∧
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    R :=
  ⟨deSitterEntropyTest_consistent, deSitterTemperatureTest_consistent, universeEntropyTest_consistent, gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent, gw250114DeltaF220Test_consistent, gw250114DeltaTau220Test_consistent, gw250114DeltaF221Test_consistent, gw250114IMRMassTest_consistent, gw250114IMRSpinTest_consistent, gw250114F220Test_consistent, gw250114Tau220Test_consistent, gravitySpeedTest_consistent, gw150914FinalMassTest_consistent, gw150914PrimaryMassTest_consistent, gw150914SecondaryMassTest_consistent, hR⟩

private theorem validation_omnibus_step4 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) ∧
    TestablePrediction.isConsistent (alpha := LigoBBHCountTest) ∧
    TestablePrediction.isConsistent (alpha := Holography.HawkingRadiatedEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN4Test) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN3Test) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) ∧
    R :=
  ⟨gw150914EnergyRadiatedTest_consistent, ligoBBHCountTest_consistent, Holography.hawkingRadiatedEnergyTest_consistent, cowNeutronPhaseTest_consistent, ppnGammaTest_consistent, ppnBetaTest_consistent, hulseTaylorTest_consistent, gwSpeedTest_consistent, planckLengthTest_consistent, holometer_consistency, heisenbergSQLRatioN4Test_consistent, heisenbergSQLRatioN3Test_consistent, nagataVisibilityTest_consistent, nagataSensitivityTest_consistent, hR⟩

private theorem validation_omnibus_step5 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerBerutTest) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    R :=
  ⟨toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent, szilardCeilingTest_consistent, shannonHartleyV92Test_consistent, holevoQubitTest_consistent, miciusQKDTest_consistent, landauerHong2016Test_consistent, landauerJun2014AsymptoticTest_consistent, landauerGaudenzi2018Test_consistent, landauerTest_consistent, landauerBerutTest_consistent, aphasic_induction_consistent, moreva2014ExternalVisibilityTest_consistent, moreva2014InternalStationarityTest_consistent, pageWoottersQMCeilingTest_consistent, asymptoticFreedomTest_consistent, hR⟩

private theorem validation_omnibus_step6 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := HensenBellTest) ∧
    TestablePrediction.isConsistent (alpha := AspectBellTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaBellTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmBellTest) ∧
    TestablePrediction.isConsistent (alpha := HensenCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := StorzCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := CKMVudNeutron.CKMVudNeutronTest) ∧
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) ∧
    R :=
  ⟨alphaSTauTest_consistent, alphaS1TeVTest_consistent, alpha1InvMZTest_consistent, alpha2InvMZTest_consistent, alpha3InvMZTest_consistent, hensenBellTest_consistent, aspectBellTest_consistent, giustinaBellTest_consistent, shalmBellTest_consistent, hensenCHSHTest_consistent, shalmCHSHTest_consistent, giustinaCHSHTest_consistent, storzCHSHTest_consistent, CKMVudNeutron.ckmVudNeutronTest_consistent, baseTest_consistent, alphaTest_consistent, hR⟩

private theorem validation_omnibus_step7 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) ∧
    TestablePrediction.isConsistent (alpha := MatterNeutralityTest) ∧
    TestablePrediction.isConsistent (alpha := CKMDirectRow1Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLadderRatioTest) ∧
    R :=
  ⟨kaonCPTTest_consistent, jarlskogCPTest_consistent, neutronChargeTest_consistent, matterNeutralityTest_consistent, ckmDirectRow1Test_consistent, neutrinoCountCorrectedTest_consistent, electronGMinus2Test_consistent, protonStabilityTest_consistent, weakMixingAngleTest_consistent, glueballMassGapTest_consistent, pionMassTest_consistent, stringTensionTest_consistent, higgsMassTest_consistent, higgsVEVTest_consistent, hydrogenLadderRatioTest_consistent, hR⟩

private theorem validation_omnibus_step8 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := Hydrogen1S3SReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLamb1STest) ∧
    TestablePrediction.isConsistent (alpha := MuoniumReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PositroniumBohrTest) ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftRecoilTwoLoopTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftRecoilTwoLoopQedTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) ∧
    TestablePrediction.isConsistent (alpha := MuonicLambShiftCodata2022Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) ∧
    R :=
  ⟨hydrogen1S3SReducedMassTest_consistent, hydrogenLamb1STest_consistent, muoniumReducedMassTest_consistent, positroniumBohrTest_consistent, lymanAlphaReducedMassTest_consistent, balmerAlphaReducedMassTest_consistent, hydrogenIonizationReducedMassTest_consistent, lambShiftRecoilTwoLoopTest_consistent, lambShiftRecoilTwoLoopQedTest_consistent, lambShiftTest_consistent, lambShiftQedPredictionTest_consistent, muonGMinus2Test_consistent, muonicLambShiftCodata2022Test_consistent, neutrinoGenerationTest_consistent, neutrinoKatrinSeesawTest_consistent, neutrinoDeltaM21SolarTest_consistent, hR⟩

private theorem validation_omnibus_step9 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := NeutronLifetimeMasterFormula.NeutronLifetimeMasterFormulaTest) ∧
    TestablePrediction.isConsistent (alpha := PositroniumOrderAlpha4Test) ∧
    TestablePrediction.isConsistent (alpha := MassGapScaleTest) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZooZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonWidthTest) ∧
    R :=
  ⟨NeutronLifetimeMasterFormula.neutronLifetimeMasterFormulaTest_consistent, positroniumOrderAlpha4Test_consistent, proton_mass_supports_gap, su3_dimension_matches_gauge_algebra, strongCouplingMZTest_consistent, upQuarkMassTest_consistent, bottomQuarkMassTest_consistent, downQuarkMassTest_consistent, strangeQuarkMassTest_consistent, charmQuarkMassTest_consistent, hydrogen1S2STest_consistent, topQuarkMassTest_consistent, wBosonMassTest_consistent, zBosonMassTest_consistent, zooZBosonMassTest_consistent, zBosonWidthTest_consistent, hR⟩

private theorem validation_omnibus_step10 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := ElectronMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := TauMassTest) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronLifetimeTest) ∧
    TestablePrediction.isConsistent (alpha := MuonLifetimeTest) ∧
    TestablePrediction.isConsistent (alpha := BuzekHilleryCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := LamasLinaresCloningTest) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) ∧
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) ∧
    R :=
  ⟨electronMassTest_consistent, muonMassTest_consistent, tauMassTest_consistent, protonMassTest_consistent, neutronMassTest_consistent, pionChargedMassTest_consistent, pionNeutralMassTest_consistent, kaonMassTest_consistent, jpsiMassTest_consistent, upsilonMassTest_consistent, neutronLifetimeTest_consistent, muonLifetimeTest_consistent, buzekHilleryCeilingTest_consistent, lamasLinaresCloningTest_consistent, cumminsNMRCloningTest_consistent, sciarrinoPhaseCovariantTest_consistent, hR⟩

private theorem validation_omnibus_step11 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) ∧
    R :=
  ⟨sgrABekensteinTest_consistent, m87BekensteinTest_consistent, bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent, bd2DChainActionTest_consistent, bmvDetectabilityTest_consistent, bmvTestMassTest_consistent, bmvSeparationTest_consistent, bmvCoherenceTimeTest_consistent, gravitonMassTest_consistent, analogHawkingTest_consistent, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent, lqcCriticalDensityTest_consistent, lqcAreaGapTest_consistent, hR⟩

private theorem validation_omnibus_step12 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) ∧
    TestablePrediction.isConsistent (alpha := Somaschi2016AntibunchingTest) ∧
    R :=
  ⟨lqcBounceIdentityTest_consistent, eqgLowerBoundTest_consistent, grbPhotonEnergyTest_consistent, grbPhotonEnergyHighTest_consistent, grbTimeLagBoundTest_consistent, mmRatioDim5Test_consistent, mmRatioDim6Test_consistent, mmRatioDim7Test_consistent, mmRatioDim2Test_consistent, mmRatioDim4Test_consistent, mmDimInferredTest_consistent, lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent, lqgBarberoImmirziTest_consistent, aharonovBohmTest_consistent, somaschi2016AntibunchingTest_consistent, hR⟩

private theorem validation_omnibus_step13 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := Rosenfeld2017CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Weihs1998CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Nadlinger2022CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Hensen2016CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Zhang2022CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := BBT2018ETHCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Matsukevich2008CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Ansmann2009CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := HBTThermalTest) ∧
    TestablePrediction.isConsistent (alpha := HBTCoherentTest) ∧
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) ∧
    TestablePrediction.isConsistent (alpha := HOMDipTest) ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) ∧
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := Erven2014MerminTest) ∧
    TestablePrediction.isConsistent (alpha := Hamel2014MerminTest) ∧
    R :=
  ⟨rosenfeld2017CHSHTest_consistent, weihs1998CHSHTest_consistent, nadlinger2022CHSHTest_consistent, hensen2016CHSHTest_consistent, zhang2022CHSHTest_consistent, bbt2018ETHCHSHTest_consistent, matsukevich2008CHSHTest_consistent, ansmann2009CHSHTest_consistent, hbtThermalTest_consistent, hbtCoherentTest_consistent, beveratos2002NVTest_consistent, homDipTest_consistent, homDipModernTest_consistent, homClassicalCeilingTest_consistent, erven2014MerminTest_consistent, hamel2014MerminTest_consistent, hR⟩

private theorem validation_omnibus_step14 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := MerminGHZTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZQMIdealTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZLHVCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergScalingTest) ∧
    TestablePrediction.isConsistent (alpha := MagicStateFidelityTest) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) ∧
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) ∧
    TestablePrediction.isConsistent (alpha := SDCLinearOpticsBoundTest) ∧
    TestablePrediction.isConsistent (alpha := SDCQuantumMaxTest) ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) ∧
    TestablePrediction.isConsistent (alpha := TeleportationTest) ∧
    TestablePrediction.isConsistent (alpha := SycamoreXebTest) ∧
    R :=
  ⟨merminGHZTest_consistent, merminGHZQMIdealTest_consistent, merminGHZLHVCeilingTest_consistent, groverThreeQubitTest_consistent, heisenbergScalingTest_consistent, magicStateFidelityTest_consistent, qdPhotonicObjectivityTestA_consistent, qdPhotonicObjectivityTestB_consistent, sorkinKautenTest_consistent, sorkinSinhaTest_consistent, barreiro2008SDCTest_consistent, sdcLinearOpticsBoundTest_consistent, sdcQuantumMaxTest_consistent, williams2017CapacityTest_consistent, teleportationTest_consistent, sycamoreXebTest_consistent, hR⟩

private theorem validation_omnibus_step15 {R : Prop} (hR : R) :
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) ∧
    TestablePrediction.isConsistent (alpha := SatPopperCell.Sat3PopperCellTest) ∧
    TestablePrediction.isConsistent (alpha := SatPopperCell.Sat3TailBandN60A55Test) ∧
    TestablePrediction.isConsistent (alpha := Biosphere_Below_Sun_Compute_Ceiling) ∧
    TestablePrediction.isConsistent (alpha := StacksLabelOverstatementExperiment) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) ∧
    TestablePrediction.isConsistent (alpha := SpecFailureExperiment) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioTinTest) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioAluminumTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyEganLineweaverTest) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) ∧
    R :=
  ⟨mandelstamTammCoefficientTest_consistent, margolusLevitinCoefficientTest_consistent, lloydComputationCoefficientTest_consistent, sat3FirstMomentN60Test_consistent, SatPopperCell.sat3PopperCellTest_consistent, SatPopperCell.sat3TailBandN60A55Test_consistent, biosphere_consistent_below_sun_ceiling, stacksFidelity_label_overstatement_consistent, apple_m4_max_consistent_with_lloyd_ceiling, commodity_2003_consistent_with_lloyd_ceiling, lloyd_printed_value_consistent_with_own_band, spec_failure_consistent, bcsRatioTinTest_consistent, bcsRatioAluminumTest_consistent, universeEntropyEganLineweaverTest_consistent, cosmicHorizonBoussoBoundTest_consistent, hR⟩

private theorem validation_omnibus_step16 :
    TestablePrediction.isConsistent (alpha := SmbhEntropyDominanceTest) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) ∧
    TestablePrediction.isConsistent (alpha := Duda2013RansOverheadTest) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicPointerCoherenceATest) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicPointerCoherenceBTest) ∧
    TestablePrediction.isConsistent (alpha := VIP2PauliExclusionTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaFourWayBridge.QHECalculableCapacitorAlphaTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaFourWayBridge.MuoniumLambShiftTest) ∧
    TestablePrediction.isConsistent (alpha := VudNeutronSuperallowedRatio.UCNTauBottleLifetimeTest) ∧
    TestablePrediction.isConsistent (alpha := BKTBishopReppyUniversalJumpTest) ∧
    TestablePrediction.isConsistent (alpha := Kirchmair2009PMSingletTest) ∧
    TestablePrediction.isConsistent (alpha := Kirchmair2009PMMin10Test) :=
  ⟨smbhEntropyDominanceTest_consistent, schwarzschildBoussoSaturationTest_consistent,
   duda2013RansOverheadTest_consistent, qdPhotonicPointerCoherenceATest_consistent,
   qdPhotonicPointerCoherenceBTest_consistent, vip2PauliExclusionTest_consistent,
   AlphaFourWayBridge.qheCalculableCapacitorAlphaTest_consistent,
   AlphaFourWayBridge.muoniumLambShiftTest_consistent,
   VudNeutronSuperallowedRatio.ucnTauBottleLifetimeTest_consistent,
   bkt_bishop_reppy_universal_jump_consistent,
   kirchmair2009PMSingletTest_consistent,
   kirchmair2009PMMin10Test_consistent⟩

set_option maxRecDepth 4096 in
theorem validation_omnibus_conj :
    TestablePrediction.isConsistent (alpha := AwarenessA1Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA2Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA3Test) ∧
    TestablePrediction.isConsistent (alpha := AwarenessA4Test) ∧
    TestablePrediction.isConsistent (alpha := CMCPreferenceExperiment) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) ∧
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) ∧
    TestablePrediction.isConsistent (alpha := CasimirLamoreauxTest) ∧
    TestablePrediction.isConsistent (alpha := QHETest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) ∧
    TestablePrediction.isConsistent (alpha := Helium4LambdaTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) ∧
    TestablePrediction.isConsistent (alpha := DebyeCopperTest) ∧
    TestablePrediction.isConsistent (alpha := BKTUniversalJumpTest) ∧
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := HubbleShoesTest) ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := DeSitterTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF221Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRSpinTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) ∧
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) ∧
    TestablePrediction.isConsistent (alpha := LigoBBHCountTest) ∧
    TestablePrediction.isConsistent (alpha := Holography.HawkingRadiatedEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN4Test) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN3Test) ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerBerutTest) ∧
    TestablePrediction.isConsistent (alpha := AphasicInductionExperiment) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := HensenBellTest) ∧
    TestablePrediction.isConsistent (alpha := AspectBellTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaBellTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmBellTest) ∧
    TestablePrediction.isConsistent (alpha := HensenCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := StorzCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := CKMVudNeutron.CKMVudNeutronTest) ∧
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) ∧
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) ∧
    TestablePrediction.isConsistent (alpha := MatterNeutralityTest) ∧
    TestablePrediction.isConsistent (alpha := CKMDirectRow1Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) ∧
    TestablePrediction.isConsistent (alpha := ProtonStabilityTest) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLadderRatioTest) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S3SReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLamb1STest) ∧
    TestablePrediction.isConsistent (alpha := MuoniumReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PositroniumBohrTest) ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftRecoilTwoLoopTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftRecoilTwoLoopQedTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) ∧
    TestablePrediction.isConsistent (alpha := MuonicLambShiftCodata2022Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoGenerationTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoKatrinSeesawTest) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoDeltaM21SolarTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronLifetimeMasterFormula.NeutronLifetimeMasterFormulaTest) ∧
    TestablePrediction.isConsistent (alpha := PositroniumOrderAlpha4Test) ∧
    TestablePrediction.isConsistent (alpha := MassGapScaleTest) ∧
    TestablePrediction.isConsistent (alpha := Su3DimensionTest) ∧
    TestablePrediction.isConsistent (alpha := StrongCouplingMZTest) ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S2STest) ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZooZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonWidthTest) ∧
    TestablePrediction.isConsistent (alpha := ElectronMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := TauMassTest) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronLifetimeTest) ∧
    TestablePrediction.isConsistent (alpha := MuonLifetimeTest) ∧
    TestablePrediction.isConsistent (alpha := BuzekHilleryCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := LamasLinaresCloningTest) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) ∧
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BMVDetectabilityTest) ∧
    TestablePrediction.isConsistent (alpha := BMVTestMassTest) ∧
    TestablePrediction.isConsistent (alpha := BMVSeparationTest) ∧
    TestablePrediction.isConsistent (alpha := BMVCoherenceTimeTest) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) ∧
    TestablePrediction.isConsistent (alpha := LQCCriticalDensityTest) ∧
    TestablePrediction.isConsistent (alpha := LQCAreaGapTest) ∧
    TestablePrediction.isConsistent (alpha := LQCBounceIdentityTest) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) ∧
    TestablePrediction.isConsistent (alpha := Somaschi2016AntibunchingTest) ∧
    TestablePrediction.isConsistent (alpha := Rosenfeld2017CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Weihs1998CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Nadlinger2022CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Hensen2016CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Zhang2022CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := BBT2018ETHCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Matsukevich2008CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := Ansmann2009CHSHTest) ∧
    TestablePrediction.isConsistent (alpha := HBTThermalTest) ∧
    TestablePrediction.isConsistent (alpha := HBTCoherentTest) ∧
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) ∧
    TestablePrediction.isConsistent (alpha := HOMDipTest) ∧
    TestablePrediction.isConsistent (alpha := HOMDipModernTest) ∧
    TestablePrediction.isConsistent (alpha := HOMClassicalCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := Erven2014MerminTest) ∧
    TestablePrediction.isConsistent (alpha := Hamel2014MerminTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZQMIdealTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZLHVCeilingTest) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergScalingTest) ∧
    TestablePrediction.isConsistent (alpha := MagicStateFidelityTest) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) ∧
    TestablePrediction.isConsistent (alpha := Barreiro2008SDCTest) ∧
    TestablePrediction.isConsistent (alpha := SDCLinearOpticsBoundTest) ∧
    TestablePrediction.isConsistent (alpha := SDCQuantumMaxTest) ∧
    TestablePrediction.isConsistent (alpha := Williams2017CapacityTest) ∧
    TestablePrediction.isConsistent (alpha := TeleportationTest) ∧
    TestablePrediction.isConsistent (alpha := SycamoreXebTest) ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := Sat3FirstMomentN60Test) ∧
    TestablePrediction.isConsistent (alpha := SatPopperCell.Sat3PopperCellTest) ∧
    TestablePrediction.isConsistent (alpha := SatPopperCell.Sat3TailBandN60A55Test) ∧
    TestablePrediction.isConsistent (alpha := Biosphere_Below_Sun_Compute_Ceiling) ∧
    TestablePrediction.isConsistent (alpha := StacksLabelOverstatementExperiment) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) ∧
    TestablePrediction.isConsistent (alpha := SpecFailureExperiment) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioTinTest) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioAluminumTest) ∧
    TestablePrediction.isConsistent (alpha := UniverseEntropyEganLineweaverTest) ∧
    TestablePrediction.isConsistent (alpha := CosmicHorizonBoussoBoundTest) ∧
    TestablePrediction.isConsistent (alpha := SmbhEntropyDominanceTest) ∧
    TestablePrediction.isConsistent (alpha := SchwarzschildBoussoSaturationTest) ∧
    TestablePrediction.isConsistent (alpha := Duda2013RansOverheadTest) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicPointerCoherenceATest) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicPointerCoherenceBTest) ∧
    TestablePrediction.isConsistent (alpha := VIP2PauliExclusionTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaFourWayBridge.QHECalculableCapacitorAlphaTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaFourWayBridge.MuoniumLambShiftTest) ∧
    TestablePrediction.isConsistent (alpha := VudNeutronSuperallowedRatio.UCNTauBottleLifetimeTest) ∧
    TestablePrediction.isConsistent (alpha := BKTBishopReppyUniversalJumpTest) ∧
    TestablePrediction.isConsistent (alpha := Kirchmair2009PMSingletTest) ∧
    TestablePrediction.isConsistent (alpha := Kirchmair2009PMMin10Test) :=
  validation_omnibus_step0 <|
  validation_omnibus_step1 <|
  validation_omnibus_step2 <|
  validation_omnibus_step3 <|
  validation_omnibus_step4 <|
  validation_omnibus_step5 <|
  validation_omnibus_step6 <|
  validation_omnibus_step7 <|
  validation_omnibus_step8 <|
  validation_omnibus_step9 <|
  validation_omnibus_step10 <|
  validation_omnibus_step11 <|
  validation_omnibus_step12 <|
  validation_omnibus_step13 <|
  validation_omnibus_step14 <|
  validation_omnibus_step15 <|
  validation_omnibus_step16

theorem validation_omnibus :
    ∀ v ∈ validationRegistry, @TestablePrediction.isConsistent v.Experiment v.inst :=
  fun v _ => v.consistent

theorem refutation_omnibus :
    ∀ r ∈ refutationRegistry, ¬ r.datum.consistentWith r.rivalBand :=
  fun r _ => r.refuted

theorem band_omnibus :
    ∀ b ∈ bandRegistry, b.datum.consistentWith b.band :=
  fun b _ => b.holds

theorem validationRegistry_priorRegimes_admissible :
    ∀ p ∈ validationRegistry.map ValidatedPrediction.priorRegime,
      p ≠ PriorRegime.GlobalFitQuarantined ∧
      p ≠ PriorRegime.HistoricalBenchQuarantined ∧
      p.isRegistryAdmissible = true := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
  exact ⟨v.cannot_be_globalFitQuarantined,
         v.cannot_be_historicalBenchQuarantined,
         v.priorRegimeValid⟩

theorem bandRegistry_priorRegimes_admissible :
    ∀ p ∈ bandRegistry.map BandClaim.priorRegime,
      p ≠ PriorRegime.GlobalFitQuarantined ∧
      p ≠ PriorRegime.HistoricalBenchQuarantined ∧
      p.isRegistryAdmissible = true := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
  exact ⟨b.cannot_be_globalFitQuarantined,
         b.cannot_be_historicalBenchQuarantined,
         b.priorRegimeValid⟩

assert_no_sorry band_omnibus
assert_no_sorry validation_omnibus_conj
assert_no_sorry validation_omnibus
assert_no_sorry refutation_omnibus
assert_no_sorry validationRegistry_priorRegimes_admissible
assert_no_sorry bandRegistry_priorRegimes_admissible

assert_pure_kernel validation_omnibus_conj
assert_pure_kernel validation_omnibus
assert_pure_kernel refutation_omnibus
assert_pure_kernel validationRegistry_length
assert_pure_kernel refutationRegistry_length
assert_pure_kernel band_omnibus
assert_pure_kernel bandRegistry_length
assert_pure_kernel ValidatedPrediction.cannot_be_globalFitQuarantined
assert_pure_kernel ValidatedPrediction.cannot_be_historicalBenchQuarantined
assert_pure_kernel validationRegistry_priorRegimes_admissible
assert_pure_kernel BandClaim.cannot_be_globalFitQuarantined
assert_pure_kernel BandClaim.cannot_be_historicalBenchQuarantined
assert_pure_kernel bandRegistry_priorRegimes_admissible

section OmnibusCompletenessGate

open Lean Meta Elab Command

private partial def collectValidatedExperiments (env : Environment) (e : Expr)
    (visited : Std.HashSet Name) (acc : Std.HashSet Name) :
    Std.HashSet Name × Std.HashSet Name :=
  let e := e.consumeMData
  if e.isAppOfArity ``ValidatedPrediction.mk 6 then
    match (e.getAppArgs[0]!).consumeMData with
    | .const expName _ => (visited, acc.insert expName)
    | _ => (visited, acc)
  else
    match e with
    | .const c _ =>
      if visited.contains c then
        (visited, acc)
      else
        let visited := visited.insert c
        if c.toString.startsWith "PhysProof.validationChunk" then
          match env.find? c with
          | some (.defnInfo d) => collectValidatedExperiments env d.value visited acc
          | _ => (visited, acc)
        else
          (visited, acc)
    | .app f a =>
      let (visited, acc) := collectValidatedExperiments env f visited acc
      collectValidatedExperiments env a visited acc
    | .letE _ _ v b _ =>
      let (visited, acc) := collectValidatedExperiments env v visited acc
      collectValidatedExperiments env b visited acc
    | .lam _ _ b _ =>
      collectValidatedExperiments env b visited acc
    | .proj _ _ s =>
      collectValidatedExperiments env s visited acc
    | _ => (visited, acc)

private def isQuarantinedPriorRegimeExpr (e : Expr) : MetaM Bool := do
  let r := (← whnf e).consumeMData
  match r with
  | .const c _ =>
    return c == ``PriorRegime.GlobalFitQuarantined ||
           c == ``PriorRegime.HistoricalBenchQuarantined
  | _ => return false

private def collectQuarantinedPriorExperiments (env : Environment) :
    MetaM (Std.HashSet Name) := do
  let mut out : Std.HashSet Name := {}
  let mods := env.header.moduleNames
  for (n, ci) in env.constants do
    if let .defnInfo d := ci then
      if !(env.getProjectionFnInfo? n).isSome && (← Meta.isInstance n) then
        let inPhysProof : Bool :=
          match env.getModuleIdxFor? n with
          | some idx =>
            match mods[idx.toNat]? with
            | some m => (`PhysProof).isPrefixOf m
            | none => false
          | none => (`PhysProof).isPrefixOf env.header.mainModule
        if inPhysProof then
          let ty := d.type.consumeMData
          if ty.isAppOfArity ``PriorRegimeOf 1 then
            let targetExpr := (← withTransparency .reducible (whnf ty.appArg!)).consumeMData
            match targetExpr with
            | .const targetName _ =>
              let c := mkConst n (d.levelParams.map Level.param)
              let v := (← whnf c).consumeMData
              let regExpr :=
                if v.isAppOfArity ``PriorRegimeOf.mk 3 then
                  v.getAppArgs[1]!
                else
                  Expr.proj ``PriorRegimeOf 0 c
              if ← isQuarantinedPriorRegimeExpr regExpr then
                out := out.insert targetName
            | _ => pure ()
  return out

private def checkOmnibusComplete : MetaM Unit := do
  let env ← getEnv
  let some (.defnInfo regInfo) := env.find? ``validationRegistry
    | throwError "assert_omnibus_complete failed: `PhysProof.validationRegistry` not found"
  let (_, registered) := collectValidatedExperiments env regInfo.value {} {}
  if registered.size == 0 then
    throwError "assert_omnibus_complete failed: extracted 0 experiments from `validationRegistry`"
  let quarantined ← collectQuarantinedPriorExperiments env
  let mods := env.header.moduleNames
  let mut missing : Array String := #[]
  for (n, ci) in env.constants do
    if let .defnInfo d := ci then
      if !(env.getProjectionFnInfo? n).isSome then
        let inValidation : Bool :=
          match env.getModuleIdxFor? n with
          | some idx =>
            match mods[idx.toNat]? with
            | some m => (`PhysProof.Validation).isPrefixOf m
            | none => false
          | none => (`PhysProof.Validation).isPrefixOf env.header.mainModule
        if inValidation then
          let ty := d.type.consumeMData
          if ty.isAppOfArity ``TestablePrediction 1 then
            match ty.appArg!.consumeMData with
            | .const expName _ =>
              if expName != ``ToyExperiment &&
                 !registered.contains expName &&
                 !quarantined.contains expName then
                missing := missing.push s!"{expName} (instance {n})"
            | _ => pure ()
  unless missing.isEmpty do
    let sorted := missing.qsort (· < ·)
    throwError "assert_omnibus_complete failed: {sorted.size} `TestablePrediction` instance(s) \
      in `PhysProof.Validation.*` missing from `validationRegistry`:\n  \
      {"\n  ".intercalate sorted.toList}"

elab "assert_omnibus_complete" : command =>
  Elab.Command.liftTermElabM checkOmnibusComplete

assert_omnibus_complete

def rawValidationRegistry : List PhysProof.Validation.RawData.RawDataDischarge :=
  [PhysProof.Validation.RawData.BellBridge.hensen2015RawDataDischarge]

theorem rawValidationRegistry_length : rawValidationRegistry.length = 1 :=
  rfl

def e4CertificateRegistry : List PhysProof.Validation.RawData.E4CertificateDescriptor :=
  [ { certId := "hensen2015_bell_e4"
      moduleName := "PhysProof.Validation.RawData.MicroKernel"
      certTheoremName := "PhysProof.Validation.RawData.MicroKernel.hensen2015_e4_certificate"
      domain := .BellOptics
      etier := .E4RawKernel
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "nist2015_bell_four_holdouts_e4"
      moduleName := "PhysProof.Validation.RawData.NistBell2015Cert"
      certTheoremName := "PhysProof.Validation.RawData.NistBell2015Cert.nist_combined_four_holdouts_e4_certificate"
      domain := .BellOptics
      etier := .E4RawKernel
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "c3a_cms_dimuon_bg_free_e4"
      moduleName := "PhysProof.Validation.RawData.CmsDimuonBMinusLCert"
      certTheoremName := "PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_bg_free_e4_certificate"
      domain := .Collider
      etier := .E4RawKernel
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "c3a_cms_dimuon_drell_yan_e35"
      moduleName := "PhysProof.Validation.RawData.CmsDimuonBMinusLCert"
      certTheoremName := "PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_drell_yan_e35_certificate"
      domain := .Collider
      etier := .E35OffKernelReduction
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "c4_cosmology_ldlt_e35"
      moduleName := "PhysProof.Validation.RawData.CosmologyLDLCert"
      certTheoremName := "PhysProof.Validation.RawData.CosmologyLDLCert.c4_cosmology_ldlt_e35_certificate"
      domain := .Cosmology
      etier := .E35OffKernelReduction
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "c2_lvk_kerr_area_e35"
      moduleName := "PhysProof.Validation.RawData.LvkKerrAreaCert"
      certTheoremName := "PhysProof.Validation.RawData.LvkKerrAreaCert.c2_lvk_kerr_area_e35_certificate"
      domain := .GravitationalWave
      etier := .E35OffKernelReduction
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "c5_qpu_dual_sdp_e35"
      moduleName := "PhysProof.Validation.RawData.QpuShotCert"
      certTheoremName := "PhysProof.Validation.RawData.QpuShotCert.c5_qpu_dual_sdp_e35_certificate"
      domain := .QuantumProcessor
      etier := .E35OffKernelReduction
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "landauer_raw_trajectory_e4"
      moduleName := "PhysProof.Validation.RawData.LandauerRawTrajectoryCert"
      certTheoremName := "PhysProof.Validation.RawData.LandauerRawTrajectoryCert.landauer_raw_trajectory_e4_certificate"
      domain := .TabletopPrecision
      etier := .E4RawKernel
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "alpha_recoil_tabletop_e4"
      moduleName := "PhysProof.Validation.RawData.AlphaRecoilTabletopCert"
      certTheoremName := "PhysProof.Validation.RawData.AlphaRecoilTabletopCert.alpha_recoil_tabletop_e4_certificate"
      domain := .TabletopPrecision
      etier := .E4RawKernel
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "neutrino_oscillation_poisson_e4"
      moduleName := "PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert"
      certTheoremName := "PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert.neutrino_oscillation_poisson_e4_certificate"
      domain := .Neutrino
      etier := .E4RawKernel
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true },
    { certId := "storz_superconducting_bell_e4"
      moduleName := "PhysProof.Validation.RawData.StorzSuperconductingBellCert"
      certTheoremName := "PhysProof.Validation.RawData.StorzSuperconductingBellCert.storz_superconducting_bell_e4_certificate"
      domain := .BellOptics
      etier := .E4RawKernel
      causalStatus := .RetrospectiveCanonical
      causalStatusValid := rfl
      isZeroAxiomCic0 := true
      witnessPassed := true } ]

theorem e4CertificateRegistry_length : e4CertificateRegistry.length = 11 :=
  rfl

theorem e4_certificate_omnibus :
    e4CertificateRegistry.all (fun d => d.causalStatus.isValidForE4 && d.witnessPassed) = true ∧
    (e4CertificateRegistry.filter (fun d => d.isZeroAxiomCic0)).length = 11 ∧
    PhysProof.Validation.RawData.BellBridge.hensen2015RawDataDischarge.fixedHorizonPBound < 1 :=
  ⟨rfl, rfl, PhysProof.Validation.RawData.BellBridge.hensen2015RawDataDischarge.fixedHorizonPBound_lt_one⟩

theorem raw_validation_omnibus :
    ∀ r ∈ rawValidationRegistry,
      r.causalStatus.isValidForE4 = true ∧
      r.fixedHorizonPBound < 1 ∧
      r.anytimeVillePBound ≤ 1 :=
  fun r _ => ⟨r.causalStatusValid, r.fixedHorizonPBound_lt_one, r.anytimeVillePBound_le_one⟩

assert_no_sorry raw_validation_omnibus
assert_pure_kernel raw_validation_omnibus
assert_pure_kernel rawValidationRegistry_length
assert_no_sorry e4_certificate_omnibus
assert_pure_kernel e4_certificate_omnibus
assert_pure_kernel e4CertificateRegistry_length

private partial def collectRawDischarges (env : Environment) (e : Expr)
    (visited : Std.HashSet Name) (acc : Std.HashSet Name) :
    Std.HashSet Name × Std.HashSet Name :=
  let e := e.consumeMData
  match e with
  | .const c _ =>
    if visited.contains c then
      (visited, acc)
    else
      let visited := visited.insert c
      match env.find? c with
      | some (.defnInfo d) =>
        if d.type.consumeMData.isConstOf ``PhysProof.Validation.RawData.RawDataDischarge then
          (visited, acc.insert c)
        else
          (visited, acc)
      | _ => (visited, acc)
  | .app f a =>
    let (visited, acc) := collectRawDischarges env f visited acc
    collectRawDischarges env a visited acc
  | .letE _ _ v b _ =>
    let (visited, acc) := collectRawDischarges env v visited acc
    collectRawDischarges env b visited acc
  | .lam _ _ b _ =>
    collectRawDischarges env b visited acc
  | .proj _ _ s =>
    collectRawDischarges env s visited acc
  | _ => (visited, acc)

private partial def collectE4CertDescriptors (e : Expr)
    (acc : Array (String × String × Bool)) : Array (String × String × Bool) :=
  let e := e.consumeMData
  if e.isAppOfArity ``PhysProof.Validation.RawData.E4CertificateDescriptor.mk 9 then
    match e.getAppArgs[1]!.consumeMData, e.getAppArgs[2]!.consumeMData, e.getAppArgs[7]!.consumeMData with
    | .lit (.strVal modStr), .lit (.strVal thmStr), .const bName _ =>
      acc.push (modStr, thmStr, bName == ``Bool.true)
    | _, _, _ => acc
  else
    match e with
    | .app f a => collectE4CertDescriptors a (collectE4CertDescriptors f acc)
    | .letE _ _ v b _ => collectE4CertDescriptors b (collectE4CertDescriptors v acc)
    | .lam _ _ b _ => collectE4CertDescriptors b acc
    | .proj _ _ s => collectE4CertDescriptors s acc
    | _ => acc

elab "assert_raw_omnibus_complete" : command => do
  let env ← getEnv
  let some (.defnInfo regInfo) := env.find? ``rawValidationRegistry
    | throwError "assert_raw_omnibus_complete failed: `PhysProof.rawValidationRegistry` not found"
  let (_, registered) := collectRawDischarges env regInfo.value {} {}
  if registered.size == 0 then
    throwError "assert_raw_omnibus_complete failed: extracted 0 discharges from `rawValidationRegistry`"
  let some (.defnInfo e4Info) := env.find? ``e4CertificateRegistry
    | throwError "assert_raw_omnibus_complete failed: `PhysProof.e4CertificateRegistry` not found"
  let descriptors := collectE4CertDescriptors e4Info.value #[]
  let mods := env.header.moduleNames
  let mut registeredCertMods : Std.HashSet String := {}
  let mut missing : Array String := #[]
  for (modStr, thmStr, expectZeroAx) in descriptors do
    registeredCertMods := registeredCertMods.insert modStr
    let thmName := thmStr.toName
    match env.find? thmName with
    | some (.thmInfo ti) =>
      if ti.value.hasSorry then
        missing := missing.push s!"{thmStr} (contains sorry)"
      let actualMod :=
        match env.getModuleIdxFor? thmName with
        | some idx => (mods[idx.toNat]?.map Name.toString).getD ""
        | none => env.header.mainModule.toString
      if actualMod != modStr then
        missing := missing.push s!"{thmStr} (declared in `{actualMod}`, expected `{modStr}`)"
      let audit ← liftCoreM (auditZeroAxiomCone thmName)
      if expectZeroAx then
        if !audit.isClean then
          missing := missing.push s!"{thmStr} (claimed zero-axiom CIC_0 but failed auditZeroAxiomCone: axioms={audit.axioms}, quots={audit.quots}, opaques={audit.opaques})"
      else
        for ax in audit.axioms do
          if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
            missing := missing.push s!"{thmStr} (uses non-standard axiom `{ax}`)"
    | _ =>
      missing := missing.push s!"{thmStr} (missing proved theorem in kernel env)"
  if registeredCertMods.size < 10 then
    throwError "assert_raw_omnibus_complete failed: expected >= 10 raw cert modules in `e4CertificateRegistry`, got {registeredCertMods.size}"
  for m in mods do
    let ms := m.toString
    if ms.startsWith "PhysProof.Validation.RawData." && ms.endsWith "Cert" then
      if !registeredCertMods.contains ms then
        missing := missing.push s!"{ms} (missing from e4CertificateRegistry)"
  for (n, ci) in env.constants do
    if let .defnInfo d := ci then
      if !(env.getProjectionFnInfo? n).isSome then
        let inValidation : Bool :=
          match env.getModuleIdxFor? n with
          | some idx =>
            match mods[idx.toNat]? with
            | some m => (`PhysProof.Validation).isPrefixOf m
            | none => false
          | none => (`PhysProof.Validation).isPrefixOf env.header.mainModule
        if inValidation then
          if d.type.consumeMData.isConstOf ``PhysProof.Validation.RawData.RawDataDischarge then
            if !registered.contains n then
              missing := missing.push s!"{n}"
  unless missing.isEmpty do
    let sorted := missing.qsort (· < ·)
    throwError "assert_raw_omnibus_complete failed: {sorted.size} raw certificate(s) \
      in `PhysProof.Validation.*` missing from raw registries:\n  \
      {"\n  ".intercalate sorted.toList}"

assert_raw_omnibus_complete

end OmnibusCompletenessGate

theorem pi_lab_pillar_omnibus :
    (sSup {ν : ℝ | 0 < ν ∧
      Set.Infinite {r : ℚ | 2 ≤ r.den ∧ 0 < |Real.pi - (r : ℝ)| ∧
        |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2) ∧
    Summable (fun n : ℕ =>
      1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin (n + 1 : ℕ) ^ 2)) ∧
    (∀ {η : ℝ}, 0 < η → ∃ A : ℝ, 0 < A ∧
      ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → ∀ {N : ℕ}, 1 ≤ N →
        PhysProof.NumberTheory.Pi.intervalDiscrepancy
          (fun n : ℕ => (n : ℝ) * Real.pi) a b N ≤
          A * (N : ℝ) ^ (-(1 - η))) ∧
    (∀ {b : ℕ}, 2 ≤ b → ∀ α : ℝ,
      PhysProof.NumberTheory.Pi.IsBorelNormal b α ↔
        Real.IsEquidistributedModOne (fun n : ℕ => (b : ℝ) ^ n * α)) ∧
    (∀ (lam : ℝ), 0 < lam →
      4 + ∑' n : ℕ, PhysProof.NumberTheory.Pi.origTerm lam (n + 1) = Real.pi) ∧
    (Real.IsEquidistributedModOne PhysProof.NumberTheory.Pi.baileyCrandallOrbit →
      PhysProof.NumberTheory.Pi.IsBorelNormal 2 Real.pi) ∧
    (Computable PhysProof.NumberTheory.Pi.piBinarySeq ∧
      ¬ PhysProof.NumberTheory.Pi.ComputableMLRandom
        PhysProof.NumberTheory.Pi.piBinarySeq) ∧
    (∀ b c : ℕ, 2 ≤ b → 2 ≤ c → Nat.Coprime b c →
      PhysProof.NumberTheory.Pi.IsBorelNormal b
        (PhysProof.NumberTheory.Pi.stoneham b c)) ∧
    (∃ α : ℝ, Irrational α ∧ PhysProof.NumberTheory.Pi.IsBorelNormal 2 α ∧
      Computable (fun n =>
        decide (PhysProof.NumberTheory.Pi.baseDigit 2 α n = 1)) ∧
      ¬ PhysProof.NumberTheory.Pi.ComputableMLRandom (fun n =>
        decide (PhysProof.NumberTheory.Pi.baseDigit 2 α n = 1))) ∧
    (∀ b : ℕ, 2 ≤ b → ∀ α : ℝ,
      PhysProof.NumberTheory.Pi.IsBorelNormal b α ↔
        ∃ C : ℝ, 0 < C ∧
          PhysProof.NumberTheory.Pi.HasBoundedCylinderDensity b α C) ∧
    Irrational (Real.log 2) ∧
    (Real.pi ^ 2 =
      ∑' k : ℕ, (16 : ℝ) ^ (-(k : ℤ)) *
        (16 / (8 * (k : ℝ) + 1) ^ 2 - 16 / (8 * (k : ℝ) + 2) ^ 2 -
          8 / (8 * (k : ℝ) + 3) ^ 2 - 16 / (8 * (k : ℝ) + 4) ^ 2 -
          4 / (8 * (k : ℝ) + 5) ^ 2 - 4 / (8 * (k : ℝ) + 6) ^ 2 +
          2 / (8 * (k : ℝ) + 7) ^ 2)) ∧
    (∃ (α : ℝ) (ρ y : ℕ → ℝ),
      Irrational α ∧
      y 0 = 0 ∧
      (∀ n, y (n + 1) = Int.fract (16 * y n + ρ (n + 1))) ∧
      (∀ n, 1 ≤ n → 0 < ρ n ∧
        ρ n < PhysProof.NumberTheory.Pi.HypothesisABarrier.baileyCrandallR n) ∧
      (∀ n, Real.distInt (y (n + 1) - (16 : ℝ) ^ n * α) <
        1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2)) ∧
      (∀ (F : Finset ℝ) (hF : F.Nonempty),
        ¬ Filter.Tendsto
          (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (y n - c))
          Filter.atTop (nhds 0)) ∧
      ¬ Real.IsEquidistributedModOne y) :=
  ⟨PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact,
    PhysProof.NumberTheory.Pi.flint_hills_summable,
    fun hη => PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay hη,
    fun hb α => PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow hb α,
    PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi,
    PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2,
    ⟨PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality.2.2.2.1,
      PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality.2.2.1⟩,
    PhysProof.NumberTheory.Pi.isBorelNormal_stoneham,
    PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness,
    PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity,
    PhysProof.NumberTheory.Pi.irrational_log_two,
    PhysProof.NumberTheory.Pi.bbp_pi_sq_identity,
    PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA⟩

assert_no_sorry pi_lab_pillar_omnibus
assert_pure_kernel pi_lab_pillar_omnibus

end PhysProof
