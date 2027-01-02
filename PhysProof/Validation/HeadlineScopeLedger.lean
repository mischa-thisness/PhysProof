import PhysProof.Util.HeadlineScope
import PhysProof.Foundations.Awareness.PhysProof
import PhysProof.Foundations.ItFromBit.ItFromBit
import PhysProof.Foundations.ItFromBit.GapCorrectness
import PhysProof.Targets.DigitalPhysicsBootstrap
import PhysProof.Targets.YangMillsMassGap
import PhysProof.Targets.MassGapFromLattice
import PhysProof.Targets.MassGapFromOS
import PhysProof.Physics.QFT.Constructive.ContinuumLimit
import PhysProof.Physics.QFT.Axioms.Reconstruction
import PhysProof.Physics.QFT.FreeField.FreeSchwingerOSAxioms
import PhysProof.Analysis.UnboundedOperator.StonesTheorem
import PhysProof.Physics.QFT.Constructive.TransferMatrix
import PhysProof.Physics.QFT.Axioms.CPTTheorem
import PhysProof.Physics.GUT.AnomalyCancellation
import PhysProof.Targets.GrandUnification
import PhysProof.Targets.RiemannHypothesis
import PhysProof.Physics.Cosmology.CyclicUniverse.Periodicity
import PhysProof.Physics.Cosmology.CyclicUniverse.BoltzmannEntropy
import PhysProof.Physics.Cosmology.CyclicUniverse.BoltzmannBrainBound
import PhysProof.Foundations.Complexity.CellProbeCleanRoom0
import PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge
import PhysProof.Foundations.InformationThermodynamics.SpaceBoundedCellProbeThermo
import PhysProof.Foundations.InformationTheory.SourceCodingItsCryptoBridge
import PhysProof.Foundations.AlgorithmicInfo.BusyBeaverHardwareBridge
import PhysProof.Physics.Classical.Symplectic.Integrators
import PhysProof.Physics.Classical.Symplectic.ShadowHamiltonian
import PhysProof.Physics.Classical.DiscreteMechanics.DiscreteNoether
import PhysProof.Targets.NeuralControl.DuffingCert.Theorem
import PhysProof.Targets.NeuralControl.SDPCrown.EllipsoidTheory
import PhysProof.Foundations.QuantumCrypto.AuthenticatedPAComposition
import PhysProof.Foundations.QuantumCrypto.RenyiPrivacyAmplification
import PhysProof.Analysis.Sobolev.EuclideanRellichAdapter
import PhysProof.Analysis.SpectralTheory.CompactFredholmBridge
import PhysProof.Validation.CondensedMatter.BKTBishopReppyTest
import PhysProof.NumberTheory.Pi.BaileyCrandall
import PhysProof.NumberTheory.Pi.BorelNormality
import PhysProof.NumberTheory.Pi.DigitDecidability
import PhysProof.NumberTheory.Pi.HotSpotPolylog
import PhysProof.NumberTheory.Pi.HypothesisABarrier
import PhysProof.NumberTheory.Pi.NormalWitness
import PhysProof.NumberTheory.Pi.PiExponentBridge
import PhysProof.NumberTheory.Pi.SahaSinhaSeries
import PhysProof.Physics.CondensedMatter.BKTUniversalJump
import PhysProof.Physics.Gravity.KerrCauchyHorizon
import PhysProof.Physics.QFT.ScaleToConformal4D
import PhysProof.Physics.Quantum.GOERMTUniversality
import PhysProof.Validation.RawData.BellBridge
import PhysProof.Foundations.Complexity.RandomSATBridge
import PhysProof.Physics.Classical.NavierStokesTuringBridge
import PhysProof.Physics.Quantum.AmplitudeDampingBridge
import PhysProof.Physics.Quantum.PhotonNumberBridge
import PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge
import PhysProof.Targets.NeuralControl.KernelReplay.AcrobotHybrid4DCert
import PhysProof.Targets.NeuralControl.KernelReplay.Toffoli3Q6DCert
import PhysProof.Analysis.Operator.IntegerGramPSDCert
import PhysProof.Foundations.InformationTheory.VariationalMDLCode
import PhysProof.Foundations.AlgorithmicInfo.AsymptoticTwoPartMDL
import PhysProof.Targets.NeuralControl.AsymptoticEncoderMDL
import PhysProof.Foundations.Metatheory.AsymptoticMDLCompressionBridge
import PhysProof.Foundations.InformationTheory.VariationalGibbsMDL
import PhysProof.Foundations.InformationThermodynamics.PhysicalDescriptionLength
import PhysProof.Foundations.InformationThermodynamics.PhysicalMDLSiliconBridge
import PhysProof.Validation.RawData.SaviMdlEProcess
import PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport
import PhysProof.Analysis.Matrix.CompanionExponentialGauge
import PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert
import PhysProof.Physics.Quantum.PBRTheorem
import PhysProof.Physics.Quantum.Contextuality.FarkasMagicCert
import PhysProof.Physics.Quantum.Contextuality.OddPrimeStabilizerWeyl
import PhysProof.Physics.Quantum.Contextuality.PeresMerminMagicSquare
import PhysProof.Physics.Quantum.Contextuality.StabilizerPolytopeFarkas
import PhysProof.Targets.SpectralGapUndecidability
import PhysProof.Foundations.NeuralControl.SimplexEnvelope0
import PhysProof.Physics.QFT.Constructive.WilsonDurhuusFrohlichAreaLaw
import PhysProof.Physics.GUT.SymmetryBreaking
import PhysProof.Geometry.FiberBundle.GaugeTransformation

import PhysProof.Validation.SATHardnessTest
import PhysProof.Validation.RawData.NistBell2015Cert
import PhysProof.Validation.RawData.CmsDimuonBMinusLCert
import PhysProof.Validation.RawData.StorzSuperconductingBellCert
import PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert
import PhysProof.Validation.RawData.LandauerRawTrajectoryCert
import PhysProof.Validation.RawData.LvkKerrAreaCert
import PhysProof.Validation.RawData.CosmologyLDLCert
import PhysProof.Validation.RawData.QpuShotCert
import PhysProof.Validation.RawData.AlphaRecoilTabletopCert
import PhysProof.Targets.NeuralControl.KernelReplay.CartPole4DCert
import PhysProof.Targets.NeuralControl.KernelReplay.Quadrotor6DCert
import PhysProof.Targets.NeuralControl.KernelReplay.Symplectic4DCert
import PhysProof.Targets.NeuralControl.KernelReplay.Lindblad2QCert
import PhysProof.Targets.NeuralControl.KernelReplay.Wave3UnstableCtrlCert
import PhysProof.Targets.TheoryCerts.Mvw2Pilot.Cert
import PhysProof.Targets.TheoryCerts.UvZPrimeLeptoquark.Cert
import PhysProof.Foundations.InformationThermodynamics.LandauerErasureCert
import PhysProof.Algebra.LieGroup.E8GeckCompactSimple
import PhysProof.Algebra.LieGroup.G2CompactSimpleConstruction
import PhysProof.Algebra.LieGroup.EuclideanSpinSimple
import PhysProof.Algebra.LieGroup.EuclideanSpin10SpinorIrreducible
import PhysProof.Algebra.LieGroup.SpecialUnitarySimplyConnected
import PhysProof.Algebra.LieGroup.SU2PolynomialUnitaryClebschGordan
import PhysProof.Analysis.ModularTheory.Recovery
import PhysProof.Analysis.ModularTheory.ModularCovariance
import PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge
import PhysProof.QuantumInfo.DPI
import PhysProof.QuantumInfo.Relative
import PhysProof.QuantumInfo.Channel
import PhysProof.QuantumInfo.DiamondSDP
import PhysProof.QuantumInfo.LiebRobinson
import PhysProof.QuantumInfo.Ket
import PhysProof.Physics.Gravity.PhotonSphere
import PhysProof.Physics.Gravity.SchwarzschildPPN
import PhysProof.Foundations.Pregeometry.CausalSet
import PhysProof.Foundations.Pregeometry.MyrheimMeyerStrongLaw
import PhysProof.Foundations.Pregeometry.ThreeQutritErasureCode
import PhysProof.Foundations.Pregeometry.ThreeQutritOperatorReconstruction
import PhysProof.Targets.GridIsoperimetry.Core
import PhysProof.Targets.GridIsoperimetry.CircuitAndFamilies
import PhysProof.Foundations.ProofEconomy.Goodhart
import PhysProof.Foundations.ProofEconomy.FilterPrecision
import PhysProof.Foundations.ProofEconomy.RedBlueTeam
import PhysProof.Analysis.ComplexAnalysis.ZetaZeroSymmetry
import PhysProof.Analysis.ComplexAnalysis.UniformStripFourierExtension
import PhysProof.Analysis.UnboundedOperator.AnalyticVector
import PhysProof.Analysis.Measure.Minlos
import PhysProof.Geometry.FiberBundle.HolonomyIdentification
import PhysProof.Physics.QFT.Constructive.WilsonEvenTorusLinkReflection

import PhysProof.Analysis.UnboundedOperator.BorelGradeUnbounded
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.CategoryTheory.CechSetCohomology
import PhysProof.Foundations.AlgorithmicInfo.BusyBeaver
import PhysProof.Foundations.Awareness.Rich
import PhysProof.Foundations.Awareness.RichWitness
import PhysProof.Foundations.ComputableAnalysis.CybenkoLemma1
import PhysProof.Foundations.ComputableAnalysis.FiniteDimSpectral
import PhysProof.Foundations.ComputableAnalysis.NeuralApproximation
import PhysProof.Foundations.ComputableAnalysis.NeuralGapDetection
import PhysProof.Foundations.Metatheory.TheoremIsoHash
import PhysProof.Foundations.QuantumCrypto.CQTraceDistance
import PhysProof.Foundations.QuantumCrypto.ClassicalLHL
import PhysProof.Foundations.QuantumCrypto.TwoUniversalHash
import PhysProof.Foundations.QuantumDarwinism.DensityOperator
import PhysProof.Foundations.QuantumDarwinism.FiniteQuantumPGMDecoding
import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation
import PhysProof.Geometry.FiberBundle.LocalTriviality
import PhysProof.Physics.Classical.Symplectic.NegativeControls
import PhysProof.Physics.QFT.Constructive.HaarPointExpectation
import PhysProof.Physics.QFT.FreeField.FockSpace
import PhysProof.Physics.QFT.FreeField.FreeScalarJointAnalyticity
import PhysProof.Physics.QFT.FreeField.ScalarField
import PhysProof.Physics.QFT.FreeField.ScalarMassShell
import PhysProof.Targets.NeuralControl.AlphaCrownBridge
import PhysProof.Targets.NeuralControl.DuffingCert.Assembly
import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Targets.NeuralControl.RealBridge
import PhysProof.Targets.NeuralControl.SDPCrown.KernelWitness
import PhysProof.Validation.Omnibus
import PhysProof.Validation.RawData.MicroKernel
import PhysProof.Validation.StacksLabelFidelityTest
import PhysProof.ThirdParty.DeepMind.QuantumSpinKMS.ThermodynamicLimit
import PhysProof.ThirdParty.DeepMind.AQFTDHR.Parastatistics
import PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.NoQubitCodes
import PhysProof.Foundations.Pregeometry.TensorNetwork
import PhysProof.Physics.Quantum.WheelerDeWitt
import PhysProof.Physics.QFT.Constructive.ClusterExpansion
import PhysProof.ThirdParty.DeepMind.Chaitin.Chaitin
import PhysProof.ThirdParty.DeepMind.Chaitin.Sorites
import PhysProof.Analysis.ModularTheory.FiniteGNSBridge
import PhysProof.Foundations.BennettReversibility
import PhysProof.Foundations.InformationThermodynamics.WassersteinLandauerBridge
import PhysProof.Foundations.QuantumDarwinism.EnvironmentRecordDecoherence
import PhysProof.Analysis.ModularTheory.ModularCrossedProduct
import PhysProof.Algebra.LieGroup.DynkinRootSystems
import PhysProof.Algebra.LieGroup.SU2Wigner6j
import PhysProof.Analysis.FunctionalIntegral.OSTransferSemigroup
import PhysProof.Foundations.Complexity.RandomSATUpperPartial
import PhysProof.Foundations.InformationTheory.IntegerCodeGap
import PhysProof.Foundations.Metatheory.VerifiedTypeInference
import PhysProof.Foundations.Pregeometry.BarrettCrane10j
import PhysProof.Foundations.Pregeometry.BarrettCraneIntegral
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalExpectation
import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian
import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit
import PhysProof.Foundations.Pregeometry.CDTTwoDimensionalCriticalCoupling
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologyMinkowskiFour
import PhysProof.Foundations.Pregeometry.ConformallyFlatHeadline
import PhysProof.Foundations.Pregeometry.EuclideanEPRLSimplicity
import PhysProof.Foundations.Pregeometry.HauptvermutungMinkowskiVolume
import PhysProof.Foundations.Pregeometry.KleitmanRothschildAsymptotics
import PhysProof.Foundations.Pregeometry.ReggeGaussBonnet
import PhysProof.Foundations.Pregeometry.ReggeHolonomyAction
import PhysProof.Foundations.Pregeometry.SpectralDimensionModifiedDispersion
import PhysProof.Foundations.Pregeometry.SpinfoamBoundaryExamples
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersDimension
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersEntropy
import PhysProof.Foundations.Pregeometry.TwoDimensionalSpinfoamPartition
import PhysProof.NumberTheory.PrimeSideTraceTerm
import PhysProof.Physics.Gravity.CovariantEntropyBoundSurface
import PhysProof.Physics.Gravity.NullConeConformalIff
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimitSymmetry
import PhysProof.Physics.QFT.Constructive.PythagoreanRotationSymmetry
import PhysProof.Physics.QFT.HKClustering.WightmanStrongLocalFree
import PhysProof.Physics.QFT.LCQFTFreeScalar.KleinGordonFunctor
import PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT
import PhysProof.Physics.QFT.TwoDimensional.TwoDimensionalAreaLaw
import PhysProof.Physics.Quantum.NoBoundarySaddle
import PhysProof.Targets.GaudinIntegration
import PhysProof.Foundations.InformationTheory.PositionFromBits
import PhysProof.Foundations.InformationThermodynamics.EntanglementFirstLaw
import PhysProof.Foundations.ItFromBit.FourStoredBits
import PhysProof.Foundations.ItFromBit.QuantumQuestions
import PhysProof.Foundations.ItFromBit.StoredBitTable
import PhysProof.Foundations.Pregeometry.CorrelationNeighbours
import PhysProof.Foundations.Pregeometry.CountingNoise
import PhysProof.Foundations.Pregeometry.CountingNoisePersistence
import PhysProof.Foundations.Pregeometry.GridOrientation
import PhysProof.Foundations.Pregeometry.GridPhotonDecay
import PhysProof.Foundations.QuantumDarwinism.RecordCopiesDecoherence
import PhysProof.Physics.Gravity.AreaLimitPositionNoise
import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.LightBeamHorizon
import PhysProof.Physics.Gravity.NewtonianEntanglement
import PhysProof.Physics.Gravity.PlaneWaveExample
import PhysProof.Physics.Gravity.RaychaudhuriEquation
import PhysProof.Physics.Quantum.ClassicalMediator
import PhysProof.Physics.Quantum.SpeedLimits
import PhysProof.Foundations.ItFromBit.PairMotions
import PhysProof.Foundations.ItFromBit.SeparablePairs
import PhysProof.QuantumInfo.PurificationHaagDuality
import PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff
import PhysProof.Physics.QuantumGravity.QuadraticQCALIV
import PhysProof.Foundations.Pregeometry.CausalOrderFromBits
import PhysProof.Physics.QFT.Antiparticles.ChargedTheory
import PhysProof.Physics.QFT.Antiparticles.EqualMass
import PhysProof.Physics.QFT.Antiparticles.SwitchedDevices
import PhysProof.Foundations.Pregeometry.ThreeRegions
import PhysProof.Foundations.ItFromBit.BuschTheorem
import PhysProof.Foundations.ItFromBit.GleasonTheorem
import PhysProof.Physics.Gravity.SchwarzschildVacuum
import PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
import PhysProof.Foundations.InformationThermodynamics.LandauerAssumptionRefutations
import PhysProof.Foundations.ItFromBit.BlochBallQuantumEquiv
import PhysProof.Foundations.ItFromBit.InfiniteBuschTheorem
import PhysProof.Foundations.ItFromBit.LocalTomographyElimination
import PhysProof.Foundations.ItFromBit.TensorNoCloning
import PhysProof.Foundations.Pregeometry.AlexandrovZeeman
import PhysProof.Foundations.Pregeometry.CurvedVolumeMetricRecovery
import PhysProof.Foundations.Pregeometry.MyrheimMeyer4DSprinkling
import PhysProof.Foundations.Pregeometry.QuantumCausalOrder
import PhysProof.Foundations.Pregeometry.SmearedCausalSetDAlembertian
import PhysProof.Foundations.Pregeometry.TwoLayerSuppression
import PhysProof.Foundations.QuantumDarwinism.SpinEnvironmentDecoherence
import PhysProof.Physics.Gravity.BirkhoffTheorem
import PhysProof.Physics.Gravity.ChargedAndDeSitterBlackHoles
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Physics.Gravity.GravitationalEntanglementLimits
import PhysProof.Physics.Gravity.HolographicInterferometerNoise
import PhysProof.Physics.Gravity.KerrGeodesics
import PhysProof.Physics.Gravity.KerrNewmanMechanics
import PhysProof.Physics.Gravity.KerrVacuum
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.RaychaudhuriFocusing
import PhysProof.Physics.Gravity.SchwarzschildGeodesics
import PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
import PhysProof.Physics.QFT.Axioms.UnruhDeWittDetector
import PhysProof.Physics.QFT.FreeField.VacuumBellViolation
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
import PhysProof.Foundations.ItFromBit.QubitOrderCausalCone
import PhysProof.Foundations.ItFromBit.TwoInteractingBallsAreQubits
import PhysProof.Foundations.Pregeometry.EinsteinHilbertVariation
import PhysProof.Foundations.Pregeometry.RandomOrderGeometryRecovery
import PhysProof.Foundations.Pregeometry.ThreeLayerOscillatingSum4D
import PhysProof.Foundations.Pregeometry.TwoLayerOscillatingSum
import PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
import PhysProof.Physics.Gravity.ClausiusTraceFreeEquivalence
import PhysProof.Physics.Gravity.DiffeoInvariantMatterConservation
import PhysProof.Physics.Gravity.ExactEntropyNoArea
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.Gravity.OneSurfaceFactor
import PhysProof.Physics.Gravity.PlaneRadonInjectivity
import PhysProof.Physics.Gravity.PlanesToLinearizedEinstein
import PhysProof.Physics.Gravity.SameFactorForMatter
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative
import PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity
import PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
import PhysProof.Foundations.Pregeometry.CurvedDiamondMeanAction2D
import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Physics.Gravity.PositiveSurfaceFactor
import PhysProof.Foundations.ItFromBit.ManyQubitsFromBalls
import PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge
import PhysProof.Physics.Gravity.EntropyAreaControls
import PhysProof.Physics.Gravity.EntropyToGravityEndToEndChain
import PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor
import PhysProof.Physics.QuantumGravity.Extremal5DBlackHoleCounting
import PhysProof.Physics.QuantumGravity.Extremal5DMicrostateEntropy
import PhysProof.Physics.Gravity.OneNumberOnCurvedHorizons
import PhysProof.Physics.Gravity.QuarterInThreeDimensions
import PhysProof.Physics.Gravity.SurfaceFactorSize
import PhysProof.Foundations.ItFromBit.ManyQubitsConnectedGraph
import PhysProof.Physics.Gravity.NonBoxSurfaceFactor
import PhysProof.Physics.QFT.FreeField.TwoCoherentWaveRelativeEntropy
import PhysProof.Physics.QuantumGravity.Extremal5DEinsteinMaxwell
import PhysProof.Physics.Gravity.ConvergentAreaObstruction
import PhysProof.Physics.Gravity.RoundBodySurfaceFactor
import PhysProof.Physics.QuantumGravity.ThreeCharge5DSupergravity
import PhysProof.Foundations.Pregeometry.PoissonSprinklingGeometryRecovery
import PhysProof.Foundations.Pregeometry.MyrheimMeyer4DPoissonConsistency
import PhysProof.Foundations.Pregeometry.FullThreeLayerOscillatingSum4D
import PhysProof.Foundations.Pregeometry.FullThreeLayerVsTwoDimBound
import PhysProof.Foundations.ItFromBit.InfiniteGleasonTheorem
import PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
import PhysProof.Foundations.ItFromBit.ArbitraryLevelDensityMatrices
import PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy
import PhysProof.Foundations.Pregeometry.OperatorAlgebraAreaOperator
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalCurvatureLimit
import PhysProof.Foundations.Pregeometry.CanonicalKQuasiLayerLinkSum
import PhysProof.Foundations.Pregeometry.FlatFourDimDiamondActionLimit
import PhysProof.Foundations.QuantumDarwinism.FieldCoupledClassicalityGravity
import PhysProof.Physics.Gravity.ChainObservationalEquivalence
import PhysProof.Foundations.Pregeometry.CausalSetGrainTension
import PhysProof.Foundations.Pregeometry.ConformalCausalAndSprinklingFaithfulness
import PhysProof.Foundations.Pregeometry.ThreeLayerIndepPolyLowerBound4D
import PhysProof.Physics.Gravity.InteriorSchwarzschildStar
import PhysProof.Foundations.Pregeometry.SingleSetSmearingThreshold
import PhysProof.Physics.Gravity.HigherCurvatureWeakFieldYukawa
import PhysProof.Physics.Gravity.MetricFieldAtlas
import PhysProof.Physics.Gravity.NineLightDirections
import PhysProof.Physics.QFT.TwoHalfSidedModularPoincare2D
import PhysProof.Foundations.Pregeometry.DeSitterFourDimDiamondActionLimit
import PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix
import PhysProof.Physics.QFT.FreeField.DoubleConeNoDensityMatrix
import PhysProof.Physics.QFT.FreeField.DoubleConeUnboundedModeEntropy
import PhysProof.Foundations.Complexity.NPNotSubsetBQP
import PhysProof.Physics.Gravity.PointSplitStressEnergyConservation
import PhysProof.Physics.Gravity.PointSplitClausiusEinsteinBridge
import PhysProof.Physics.Gravity.NullCurvatureTensorRigidity
import PhysProof.Physics.Gravity.ClausiusLocalCurvatureInvariance
import PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff
import PhysProof.Physics.Quantum.GaussianOscillatorDecay
import PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D
import PhysProof.Foundations.InformationThermodynamics.NoisyComputeAndSelfModelBounds
import PhysProof.Foundations.Pregeometry.RandomCausalOrderProcesses
import PhysProof.Foundations.InformationThermodynamics.QuantumStateCodebookLowerBound
import PhysProof.Physics.Quantum.PageCurveTentBounds
import PhysProof.Foundations.Metatheory.WorkspaceMonitoringChannel
import PhysProof.Foundations.Metatheory.CausalInterventionSeparation
import PhysProof.Physics.Gravity.CoherentAreaBalanceEquiv
import PhysProof.Physics.Gravity.LightBeamExistence
import PhysProof.Physics.Gravity.WavesThatLookLikeHeat
import PhysProof.Foundations.Metatheory.AlgorithmicDenominatorUncomputable
import PhysProof.Foundations.InformationThermodynamics.JarzynskiTasakiEquality
import PhysProof.Foundations.Pregeometry.SingleSetIntervalVolumeFaithfulness
import PhysProof.Foundations.Pregeometry.SingleOrderSpacetimeIdentification
import PhysProof.Physics.Gravity.VariableLambdaEnergyLeak
import PhysProof.Physics.QuantumGravity.EntropyFluctuationBound
import PhysProof.Physics.Quantum.Contextuality.Cabello18KochenSpecker
import PhysProof.Foundations.Metatheory.DeonticNonEntailment
import PhysProof.Foundations.Metatheory.SequentialCompressorBarrier
import PhysProof.Foundations.Pregeometry.CausalOrderGame
import PhysProof.Physics.Gravity.SmoothAndNonConvexSurfaceFactor
import PhysProof.Physics.QFT.FermionPCTAndMasslessReconstruction
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalSingleSetConcentration
import PhysProof.Physics.QFT.HalfSidedModularTranslation
import PhysProof.Physics.QFT.ChiralCurrentHalfLine
import PhysProof.Physics.QFT.ChiralIntervalRelativeEntropy
import PhysProof.Physics.Quantum.HarmonicLatticeAreaLawND
import PhysProof.Foundations.Pregeometry.FourEventDiamondTest
import PhysProof.Physics.CondensedMatter.GaplessBundle3DAreaViolation
import PhysProof.Foundations.Pregeometry.FourEventOrderOnlyTest
import PhysProof.Foundations.Pregeometry.FourDimDeSitterOrderingFractionGap
import PhysProof.Targets.NeuralControl.PendulumCellSoundness
import PhysProof.Targets.NeuralControl.PendulumSwingResult
import PhysProof.Foundations.Holography.EchoLineWidthBound
import PhysProof.Foundations.Holography.KerrAreaGrowthRatio

/-! Headline Scope Ledger — Graded scope and kernel axiom ledger for 473 root headlines (524 total with the gates in Shards/). -/

set_option linter.style.longLine false

headline_scope PhysProof.WheelerDeWitt.page_wootters_mechanism
  (pillar := "gravity-holography")
  (source := "Page and Wootters (1983); Moreva et al. (2014): a clock and a system in a joint state \
    that the total Hamiltonian annihilates; seen from the clock, the system follows Schrodinger's equation.")
  (grade := clauses "finite-dimensional clock and system, no interaction")
  (axioms := [])
  (not_verified := "Clocks with infinitely many states, a clock that interacts with the system, and the \
    Wheeler-DeWitt equation of gravity.")

headline_scope PhysProof.Pregeometry.tensorNetwork_contraction_min_cut_bound
  (pillar := "gravity-holography")
  (source := "The min-cut bound for tensor networks: the entropy of the physical legs on A is at most the log of the least bond product over all cuts that separate the legs on A from the other legs.")
  (grade := clauses "finite networks, upper bound")
  (axioms := [])
  (not_verified := "Equality (the Ryu-Takayanagi formula), infinite networks, and any link to a curved spacetime.")

headline_scope PhysProof.Pregeometry.mera_circuit_log_area_law
  (pillar := "gravity-holography")
  (source := "Swingle (2012), Vidal (2008, quant-ph/0610099): in a binary MERA with at least log2 l layers, the entropy of an interval of l sites is at most (4 log2 l + 5) log chi.")
  (grade := clauses "finite binary MERA with at least log2 l layers")
  (axioms := [])
  (not_verified := "Circuits with fewer layers, a matching lower bound, the constant c/3 of critical systems, the continuum limit, and any link to a curved spacetime.")

headline_scope PhysProof.yang_mills_existence_and_mass_gap
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000), Quantum Yang-Mills Theory (Clay problem statement): a \
    nontrivial quantum Yang-Mills theory with a mass gap exists for every compact simple G. Open.")
  (grade := toy_model "hyps qft,hnt,hgap,hcl restated; arbitrary action, no YM tie")
  (axioms := ["PhysProof.compact_simple_classification"])

headline_scope PhysProof.yang_mills_existence_and_mass_gap_of_axiom
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000), Quantum Yang-Mills Theory (Clay problem statement): a \
    nontrivial quantum Yang-Mills theory with a mass gap exists for every compact simple G. Open.")
  (grade := toy_model "assumes the Yang-Mills fields axiom")
  (axioms := ["PhysProof.constructive_yang_mills_existence_axiom"])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

headline_scope PhysProof.exists_gapped_wightmanTheory_yangMillsFieldContent
  (pillar := "qft-gauge-geometry")
  (source := "Example: the free scalar field in four dimensions, used for each of the four \
    directions times dim G indices. Yang-Mills with a mass gap is an open problem.")
  (grade := toy_model "free scalar copied to every index; not Yang-Mills")
  (axioms := ["PhysProof.compact_simple_classification"])
  (not_verified := "Any gauge theory, and any theory in three dimensions. The witness is a free \
    scalar field in four dimensions, copied to every index.")

headline_scope PhysProof.OS_massGap_implies_Wightman_massGap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Schrader (1975), Axioms for Euclidean Green's Functions II, \
    with the standard corollary that exponential clustering gives a mass gap.")
  (grade := special_case "real scalar field with reflection symmetry; mass gap assumed")
  (axioms := [])
  (not_verified := "Fermions, massless fields, and fields without reflection symmetry. The mass gap \
    enters as exponential clustering of the Euclidean functions; it is not derived.")

headline_scope PhysProof.os_reconstruction_with_mass_gap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Schrader (1975), Axioms for Euclidean Green's Functions II, \
    with the standard corollary that exponential clustering gives a mass gap.")
  (grade := special_case "real scalar field with reflection symmetry; mass gap assumed")
  (axioms := [])
  (not_verified := "Fermions, massless fields, and fields without reflection symmetry. The mass gap \
    enters as exponential clustering of the Euclidean functions; it is not derived.")

headline_scope PhysProof.FreeSchwinger.freeField_meets_reconstruction_hypotheses
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Schrader (1975), axioms with linear growth, checked for the free \
    massive scalar field in four dimensions; free covariance as in Glimm and Jaffe (1987).")
  (grade := whole)
  (axioms := [])
  (not_verified := "Real test functions. That no rate above m works is not proved. The \
    measure form of Glimm and Jaffe (OS0-OS4) is not stated.")

headline_scope PhysProof.exists_gapped_wightmanTheory_yangMillsFieldContent'
  (pillar := "qft-gauge-geometry")
  (source := "Example: the free scalar field in four dimensions, used for each of the four \
    directions times dim G indices. Yang-Mills with a mass gap is an open problem.")
  (grade := toy_model "free scalar copied to every index; uses no lattice")
  (axioms := ["PhysProof.compact_simple_classification"])
  (not_verified := "Any use of a lattice. The statement mentions no lattice theory, action or \
    limit, only that some gapped 4D theory with these indices exists.")

headline_scope PhysProof.exists_gapped_wightmanTheory_yangMillsFieldContent_norm_pos
  (pillar := "qft-gauge-geometry")
  (source := "Example: the free scalar field in four dimensions, used for each of the four \
    directions times dim G indices. Yang-Mills with a mass gap is an open problem.")
  (grade := toy_model "free scalar copied to every index; uses no lattice")
  (axioms := ["PhysProof.compact_simple_classification"])
  (not_verified := "Any use of a lattice. No lattice theory, action or limit is mentioned. \
    The positive-norm clause adds nothing: it follows from non-triviality.")

headline_scope PhysProof.exists_nontrivial_wightmanTheory
  (pillar := "qft-gauge-geometry")
  (source := "An example of a Wightman theory: the free scalar field. The Euclidean input is not \
    used. The reconstruction theorem (Osterwalder and Schrader, 1975) is stated in \
    OSSchwartz.FamilyReconstruction.")
  (grade := toy_model "free scalar field witness; _os unused, no Schwinger link")
  (axioms := [])

headline_scope PhysProof.stones_theorem_unconditional
  (pillar := "operator-spectral")
  (source := "Stone (1932); Reed and Simon vol. I, Theorems VIII.7 and VIII.8: the strongly \
    continuous unitary groups are exactly U(t) = e^{itA} with A self-adjoint.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Non-Hilbert Banach-space semigroups, explicit self-adjointness cores for \
    singular potentials, and nonlinear evolution flows.")

headline_scope PhysProof.Constructive.temporalTransferMatrix_positive_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Seiler (1978): positivity and unique bounded L2 square root \
    T = A* A of the finite-lattice SU(N) Wilson temporal transfer matrix for arbitrary N, ds, L.")
  (grade := clauses "finite periodic lattice SU(N) transfer matrix; no continuum")
  (axioms := [])
  (not_verified := "Continuum a -> 0 Hamiltonian reconstruction, thermodynamic L -> infinity \
    limit, and weak-coupling mass gap survival.")

headline_scope PhysProof.cpt_theorem_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Jost (1957); Streater and Wightman, PCT, Spin and Statistics, and All That, Section \
    4-3: the CPT theorem for Wightman fields.")
  (grade := special_case "Bose fields only; boost matrices assumed entire")
  (axioms := [])
  (not_verified := "Fermi fields, so no half-integer spin. PCT from weak local commutativity alone, and the \
    converse. The field law beyond states made by finitely many fields.")

headline_scope PhysProof.anomaly_cancels_su5
  (pillar := "qft-gauge-geometry")
  (source := "Georgi and Glashow (1974): the cubic gauge anomaly of the SU(5) fermion content 5bar \
    + 10 vanishes, A(5bar) + A(10) = 0.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.gravitational_anomaly_cancels
  (pillar := "qft-gauge-geometry")
  (source := "Mixed gauge-gravitational anomaly in SU(5): the hypercharge generator has trace zero \
    on 5bar and on 10 (su(5) is traceless), and its cubic traces on them cancel.")
  (grade := whole)
  (axioms := [])
  (not_verified := "The match of 5bar + 10 with the Standard Model fermions. The sum over those \
    fields is a separate theorem, gravitational_anomaly_cancels'.")

headline_scope PhysProof.su5_embedding_anomaly_stabilizer_with_mass_gap_axiom
  (pillar := "qft-gauge-geometry")
  (source := "Georgi and Glashow (1974) SU(5) unification (SM/Z6 embedding, anomaly freedom, \
    adjoint-VEV stabilizer) together with the Jaffe-Witten mass gap at G = SU(5).")
  (grade := toy_model "mass gap = YM axiom; other clauses proved")
  (axioms := ["PhysProof.constructive_yang_mills_existence_axiom"])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

headline_scope PhysProof.grand_unified_proof_spin10_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Baez and Huerta (2010): the Spin(10) square; plus irreducible 16-dim chiral spinors with zero cubic \
    anomaly (particle content not proved), and the Jaffe-Witten mass gap at G = Spin(10).")
  (grade := toy_model "mass gap = YM axiom; BH square concrete")
  (axioms := ["PhysProof.constructive_yang_mills_existence_axiom"])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

headline_scope PhysProof.mass_gap_universality_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000) existence and mass gap, taken from the YM axiom for SU(3), \
    SU(5) and Spin(10) one by one. Nothing relates the three gaps.")
  (grade := toy_model "YM axiom applied to three groups")
  (axioms := ["PhysProof.constructive_yang_mills_existence_axiom"])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

headline_scope PhysProof.grand_unified_bootstrap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "PhysProof's own list of separate claims, not a literature theorem: QCD mass gap, SU(5) \
    anomaly freedom, a gap test on lists of integers, and Casini's bound in finite dimension.")
  (grade := toy_model "conj 1 = YM axiom; conj 4 = finite Casini; toy gap")
  (axioms := ["PhysProof.constructive_yang_mills_existence_axiom"])
  (not_verified := "Operator products; perturbation theory past one two-point shape; uniqueness; \
    one theory for all orders; spins; that R is a radius; any area or gravity.")

headline_scope PhysProof.it_from_bit
  (pillar := "compute-info-silicon")
  (source := "Wheeler (1990), Information, Physics, Quantum: The Search for Links: the It from Bit \
    thesis. A thesis, not a theorem.")
  (grade := toy_model "List Nat stand-in spectrum; gap = 0 in, 1 out, some e >= 2")
  (axioms := [])

headline_scope PhysProof.kernel_simulable_by_bf
  (pillar := "compute-info-silicon")
  (source := "Brainfuck simulability of Lean 4 kernel type-checking (Turing completeness applied \
    to the kernel of Carneiro, Lean4Lean, arXiv:2403.14064).")
  (grade := toy_model "free decision bit; List-of-tags kernel; constant BF witness")
  (axioms := [])

headline_scope PhysProof.gapDetectorUnary_correct
  (pillar := "compute-info-silicon")
  (source := "PhysProof-internal: the unary Brainfuck gap detector is correct; the module presents \
    it as a spectral-gap detector.")
  (grade := toy_model "BF program meets Bool spec hasGap on List Nat; no operator")
  (axioms := [])

headline_scope PhysProof.RiemannHypothesis.berryKeatingConjecture
  (pillar := "number-theory-zeta")
  (source := "Berry and Keating (1999), H = xp and the Riemann zeros: a self-adjoint quantization \
    of xp whose eigenvalues are exactly the ordinates of the zeta zeros. Open conjecture.")
  (grade := toy_model "restates hypothesis bk; no converse, no H=xp")
  (axioms := [])

headline_scope PhysProof.RiemannHypothesis.exists_operator_with_zetaZero_eigenvalues
  (pillar := "number-theory-zeta")
  (source := "Example: a diagonal self-adjoint operator with the zeta zeros' ordinates among its \
    eigenvalues. Berry and Keating (1999) ask for a quantization of xp with exactly these. Open.")
  (grade := toy_model "diagonal model; zeros in eigenvalues, no converse, no H=xp")
  (axioms := [])

headline_scope PhysProof.Awareness.physproof_isAware
  (pillar := "empirical-epistemic")
  (source := "The Participatory Proof (PhysProof awareness paper), Theorem 5.6: the PhysProof \
    repository is a Physical Aware System (A1 to A4).")
  (grade := toy_model "stub physproofSystem: Unit state, const [] maps, 0-vs-0 row")
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.psi_periodic
  (pillar := "gravity-holography")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section II: on a commensurable \
    spectrum the state is exactly periodic with fundamental period T* = 2 pi / omega*.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.no_period_of_irrational
  (pillar := "gravity-holography")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section II (a remark, not proved \
    there): with two occupied levels in irrational ratio, the state vector never returns; \
    their two phases are dense.")
  (grade := clauses "no exact return; density of two phases only")
  (axioms := [])
  (not_verified := "Density of the full state on its phase torus: false for some irrational \
    ratios, it needs the occupied energies to be rationally independent.")

headline_scope PhysProof.CyclicUniverse.SQB_periodic
  (pillar := "gravity-holography")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section III: the quantum Boltzmann \
    entropy repeats every period, with one low-entropy excursion per cycle.")
  (grade := clauses "S_QB(t+T*)=S_QB(t) only; no excursion or minimum asserted")
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
  (pillar := "gravity-holography")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section IV: the cyclic universe is \
    exactly periodic and avoids Boltzmann-brain domination when T* lies in the admissible window.")
  (grade := clauses "psi, S_QB T*-periodic; 0<T*; BB-safety not stated")
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.bb_window_nonempty
  (pillar := "gravity-holography")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section IV: the admissible period \
    window 10^10 yr <= T* <= e^(10^66), derived from the Boltzmann-brain count.")
  (grade := toy_model "bare numerals 10^10 < e^(10^66); no period, rate or units")
  (axioms := [])

headline_scope PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound
  (pillar := "compute-info-silicon")
  (source := "Classical finite-bath Reeb-Wolf (2014) bound for a 64-bit register uniform on its \
    1-to-0 lanes (LandauerTile.bitErasures), other lanes known: beta * heat >= \
    bitErasures * ln 2 - H(S').")
  (grade := special_case "uniform input on the 1-to-0 lanes only; classical bath")
  (axioms := [])
  (not_verified := "Attainability of the bound, other input distributions, quantum baths, \
    non-Gibbs or correlated initial baths, CMOS parasitics.")

headline_scope PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length
  (pillar := "compute-info-silicon")
  (source := "Shannon (1948, 1949) secrecy-coding theorem coupled to \
    PhysProofISA.ItsCrypto.otpEncrypt: perfect secrecy I(M; C) = 0 forces any \
    Kraft-admissible key code to have expected length >= Hb(M).")
  (grade := whole)
  (axioms := [])
  (not_verified := "Shannon's key bound for a general cipher; only XOR with a key independent of the message.")

headline_scope PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound
  (pillar := "compute-info-silicon")
  (source := "Pigeonhole (PP-0133) over SocCore.rtlRunUmode, standard Stage-3 instructions: \
    B watched bits that fix their own next value revisit in <= 2^B steps and reach in < 2^B.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Runs with custom-0 instructions, other PMP settings or a mid-instruction start; \
    repetition of the full chip state; any watchdog.")

headline_scope PhysProof.Symplectic.stormerVerlet_contDiff_isSymplectic
  (pillar := "classical-pde")
  (source := "Hairer, Lubich and Wanner (2006), Geometric Numerical Integration, VI.3: \
    Störmer-Verlet on any C^2 separable Hamiltonian T(p) + V(q) preserves the canonical \
    symplectic 2-form.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Symplectic.yoshida4_contDiff_isSymplectic
  (pillar := "classical-pde")
  (source := "Yoshida (1990), Phys. Lett. A 150: symmetric 3-stage 4th-order composition of \
    Störmer-Verlet on any C^2 separable Hamiltonian preserves the canonical symplectic 2-form.")
  (grade := clauses "C^2 symplecticity only; order of accuracy not in statement")
  (axioms := [])

headline_scope PhysProof.Symplectic.verletHO_energy_bounded_all_time
  (pillar := "classical-pde")
  (source := "Hairer, Lubich and Wanner (2006), IX.3: exact quadratic modified Hamiltonian \
    for harmonic Störmer-Verlet bounds |H(z_k) - H(z_0)| <= (h*w)^2/(4-(h*w)^2) * H(z_0) for all k.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.DiscreteMechanics.discrete_noether_telescoping
  (pillar := "classical-pde")
  (source := "Marsden and West (2001), Acta Numerica 10, Thm. 1.3.3 for Q a real inner product space: \
    each one-parameter symmetry of a differentiable L_d conserves its discrete momentum along DEL solutions.")
  (grade := clauses "flat Q (inner product space), one-parameter symmetries")
  (axioms := [])
  (not_verified := "Curved configuration manifolds Q (e.g. SO(3)) and the momentum map with values in the dual Lie algebra.")

headline_scope PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability
  (pillar := "classical-pde")
  (source := "Damped Stormer-Verlet map for 2D Duffing (h=1/16, gamma=127/128), held Q4.11 width-8 ReLU control: \
    invariance of V<=1/2 for all steps, finite-time hit of |x|,|v|<=1/16, then V<=1/64.")
  (grade := whole)
  (axioms := [])
  (not_verified := "The Duffing ODE itself: integrator error at and between the time steps. \
    Rounding of inputs and activations (the network is evaluated in exact reals).")

headline_scope PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge
  (pillar := "empirical-epistemic")
  (source := "Hensen et al. (2015) Fig. 4a counts: S = 2.4225 above the LHV bound 2; Elkouss-Wehner (2016) binomial tail <= 0.039175 as a number; Ville wealth >= 5.2367, so p <= 0.1910 for LHV mixtures.")
  (grade := special_case "245-trial replay: EW tail value, LHV Ville p <= 0.1910")
  (axioms := [])
  (not_verified := "That the binomial tail bounds LHV win probabilities (Elkouss-Wehner's theorem). Event selection, RNG bias 1.08e-5 and loophole closure are inputs.")

headline_scope PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb
  (pillar := "classical-pde")
  (source := "Chiu et al. (2025), arXiv:2506.06665, Thm. 4.1: SDP-CROWN l2-ball inter-neuron \
    ReLU lower bound with single dual scalar lambda > 0.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Foundations.QuantumCrypto.authenticated_pa_composable_security
  (pillar := "quantum-info")
  (source := "Authenticated privacy amplification (cf. FVQKD arXiv:2610.30645): 2-universal \
    LHL + PP-0136 wcMac61 (1/P61) in diagonal MState TrDist; not full BB84.")
  (grade := clauses "LHL + 1/P61 forgery mixture (assumed form), diagonal states")
  (axioms := [])
  (not_verified := "That a tagged protocol yields this mixture (tag not tied to the hash seed), abort, BB84 steps, quantum side information H_min(X|E), timing side-channels.")

headline_scope PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security
  (pillar := "quantum-info")
  (source := "Dupuis (2023, arXiv:2105.05342) Thm. 8 exact 2-universal CQ Renyi-alpha PA \
    + PP-0157 wcMac61 1-message forgery mixture (1/P61) in full quantum MState TrDist.")
  (grade := clauses "Dupuis Thm 8 CQ, 2-universal; auth is an assumed mixture")
  (axioms := [])
  (not_verified := "That a tagged protocol yields the forgery mixture (tag not tied to the hash seed), abort, BB84 sifting and parameter estimation.")

headline_scope PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative
  (pillar := "operator-spectral")
  (source := "Evans App. D Thm. 5 via EllipticPDE (arXiv:2609.32561): 5-part Riesz-Fredholm alternative, \
    here only for Hilbert-Schmidt T (Evans: every compact K), on complex Hilbert spaces.")
  (grade := special_case "Hilbert-Schmidt T only; source covers all compact K")
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow
  (pillar := "number-theory-zeta")
  (source := "Wall (1949): a real number is Borel normal in base b >= 2 iff the sequence \
    {b^n * alpha} is equidistributed modulo 1.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2
  (pillar := "number-theory-zeta")
  (source := "Bailey and Crandall (2001): equidistribution mod 1 of the BBP chaotic orbit \
    x_{n+1} = {16 x_n + R(n+1)} implies base-2 Borel normality of pi.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi
  (pillar := "number-theory-zeta")
  (source := "Saha and Sinha (PRL 2024): exact parametric string-amplitude series equals pi \
    for every positive parameter lambda > 0.")
  (grade := whole)
  (axioms := [])
  (not_verified := "The range -1 < Re(lambda) <= 0, where the series also converges, and complex lambda; the string-amplitude derivation.")

headline_scope PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality
  (pillar := "number-theory-zeta")
  (source := "Algorithmic randomness duality of pi: computable binary digits, O(log N) \
    Kolmogorov compressibility, and non-Martin-Lof randomness alongside random witnesses.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA
  (pillar := "number-theory-zeta")
  (source := "Hypothesis A barrier: a base-16 orbit with irrational limit constant and kicks 0 < rho(n) < R(n), \
    not of BBP form, that neither equidistributes nor settles on a finite set.")
  (grade := whole)
  (axioms := [])
  (not_verified := "No counterexample to Hypothesis A itself: the witness kick rho(n) = 16^-(n^2+2) \
    is not a rational function of n.")

headline_scope PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact
  (pillar := "number-theory-zeta")
  (source := "Exact irrationality measure mu(pi) = 2 via vendored 869-module proof \
    (OpenAI Math 2026) in pure Lean 4 kernel.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.flint_hills_summable
  (pillar := "number-theory-zeta")
  (source := "OpenAI Math (2026): unconditional convergence of the Flint Hills series \
    sum (n^3 sin^2 n)^{-1} from mu(pi) = 2. That mu(pi) < 5/2 suffices is due to Meiburg (2022).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay
  (pillar := "number-theory-zeta")
  (source := "Near-optimal upper bound O(N^{-1+eta}) on the interval discrepancy of {n * pi}, \
    uniform in the interval, for every eta > 0, from mu(pi) = 2 and Erdos-Turan.")
  (grade := whole)
  (axioms := [])
  (not_verified := "A matching lower bound (that the exponent -1 is best possible); an explicit value of the constant A(eta).")

headline_scope PhysProof.NumberTheory.Pi.isBorelNormal_stoneham
  (pillar := "number-theory-zeta")
  (source := "Stoneham (1973) and Bailey-Crandall (2002): full 2-parameter constructive \
    base-b Borel normality of alpha_{b,c} for all coprime b, c >= 2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness
  (pillar := "number-theory-zeta")
  (source := "Constructive separation of Borel normality from Martin-Lof randomness: some real is irrational, \
    base-2 normal, computable and not ML-random (witness in the proof: alpha_{2,3}).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity
  (pillar := "number-theory-zeta")
  (source := "Pyateckii-Shapiro (1951) hot-spot lemma, textbook form in Kuipers and Niederreiter \
    (1974): base-b Borel normality holds iff cylinder densities are uniformly bounded by C / b^k.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.bbp_pi_sq_identity
  (pillar := "number-theory-zeta")
  (source := "Bailey, Borwein, and Plouffe (1997): exact base-16 degree-2 polylogarithmic \
    BBP series identity for pi^2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.RandomSAT.fixed_clause_limiting_threshold
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): existence of a sharp limiting satisfiability threshold for random k-SAT at every clause width k >= 3.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.RandomSAT.sat_threshold_variance_scaling
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): two-sided threshold variance scaling for random k-SAT clause-stream observables (Theta(n) for k >= 4; Omega(n) to O(n log n) at k = 3).")
  (grade := clauses "k>=4 Theta(n); k=3 extra log n; capped lower needs B>U_k")
  (axioms := [])
  (not_verified := "No lower variance bound for hitting times capped at B n with B <= U_k = ln 2/(-ln(1-2^-k)); the k = 3 log factor is not shown to be needed.")

headline_scope PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): effective smooth compactly supported velocity and affine-viscosity forcing for 3D Navier-Stokes simulating arbitrary finite machines.")
  (grade := clauses "smooth forced 3D NS simulates finite machines; not unforced")
  (axioms := [])

headline_scope PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): single-letter Holevo additivity and exact classical capacity for all qubit generalized amplitude damping channels.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): exact beam-splitter Entropy-Photon-Number Inequality for finite-energy n-mode bosonic quantum states.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Complexity.CellProbeCleanRoom0.cellProbe0_master_certificate
  (pillar := "compute-info-silicon")
  (source := "Finitary CIC_0 cell-probe clean-state compiler, d=1 cluster bound (2^k <= V), \
    ternary separation, and unit per-flip cell-change floor (DR-20261215-97B8).")
  (grade := special_case "Finitary d=1 & clean-state; no amortized or >1 write amp")
  (axioms := [])
  (not_verified := "No super-unit (>1) write amplification, no amortized dynamic bounds \
    (incl. d=1), and no asymptotic log log log N cell-probe bounds.")

headline_scope PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_bounded_cell_probe_thermo_synthesis
  (pillar := "compute-info-silicon")
  (source := "Clean-room space-bounded cell-probe thermodynamics (DR-20261215-97B8): \
    1-probe/Landauer, Nernst+Fano+Bennett, wcMac61/LHL, Phi < 399 / RV64 <= 16/3.")
  (grade := clauses "1-probe/Landauer, Nernst+Fano, wcCompress61 LHL, headroom")
  (axioms := [])
  (not_verified := "Gate-local fairCoin lane resets; uncompressed Fin P61 tag oracle; \
    bare 10^120 constant; no Bennett pebble game, asymptotic cell-probe, QFT, or SPICE.")

headline_scope PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
  (pillar := "many-body-condensed")
  (source := "Nelson-Kosterlitz (1977), Bishop-Reppy (1978): KT RG hyperbola invariant on [a,b], \
    separatrix & superfluid witnesses, hbar/h jump identity, exp(b/sqrt t) growth.")
  (grade := clauses "KT RG invariant, separatrix & superfluid, unit conv, exp")
  (axioms := [])
  (not_verified := "Microscopic 2D XY RG derivation, RG-flow derivation of exp(b/sqrt t), and \
    K(T_c+)=0 discontinuity; Bishop-Reppy E3 coupling is in PP-0232.")

headline_scope PhysProof.Physics.Quantum.GOERMTUniversality.goe_two_by_two_gap_and_wigner_formula
  (pillar := "quantum-info")
  (source := "Wigner (1957); Mehta (2004): 2x2 real-symmetric SO(2) gap invariance, codim-2 \
    repulsion, closed-form Wigner GOE PDF/CDF/mode, and GUE/GOE s->0+ ratio.")
  (grade := clauses "2x2 SO(2) gap, codim-2, closed-form GOE PDF, GUE/GOE ratio")
  (axioms := [])
  (not_verified := "The GUE formula from complex Hermitian matrices, GSE beta=4, large-N bulk \
    spacing, Dyson BM universality; the 2D Gaussian GOE pushforward is in PP-0230.")

headline_scope PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability
  (pillar := "gravity-holography")
  (source := "Penrose (1968); Dafermos-Luk (2017): Kerr r_-<r_+, kappa_->kappa_+, Ansorg-Hennig \
    area product, outer-area bridge, exp(kappa_- v)/v^p blowup, and extremal collapse.")
  (grade := clauses "Kerr r_-<r_+, kappa_->kappa_+, area product, blue-shift")
  (axioms := [])
  (not_verified := "Kerr metric/Killing derivation of kappa_+/-, geodesic blue-shift, \
    linear wave Price tails, and nonlinear Einstein-vacuum PDE / C^0 extendibility.")

headline_scope PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra
  (pillar := "qft-gauge-geometry")
  (source := "Polchinski (1988): 4D Minkowski dilatation/special-conformal HasDerivAt & 1-jet \
    divergence identities, radiation-gas & Lambda examples, 15D so(4,2) basis, D/P/K brackets.")
  (grade := clauses "4D T_uv div identities, 2 examples, so(4,2) D/P/K brackets")
  (axioms := [])
  (not_verified := "General scale=>conformal implication, QFT/RG a-theorem, Noether charges; \
    M brackets, D/P/K/M basis, Jacobi, virial improvement: PP-0231.")

headline_scope PhysProof.Analysis.Sobolev.rellich_kondrachov_H01_isCompact
  (pillar := "operator-spectral")
  (source := "Rellich (1930); Kondrachov (1945); Soto Franco (2026) EllipticPDE: compact embedding \
    H_0^1(Omega) -> L^2(Omega) on bounded measurable domains in finite-dimensional Euclidean spaces.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Non-zero-trace H^1(Omega) on Lipschitz domains and general Kondrachov \
    W^{1,p} -> L^q (q < p*); H_0^1(Omega) is trivial if interior(Omega) = empty.")

headline_scope PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure
  (pillar := "quantum-info")
  (source := "Wigner (1957); Mehta (2004): 2x2 GOE 2D (a-c,2b) Gaussian pushforward to \
    wignerGOECDF/PDF via polar coordinates, total mass 1, and exact unit mean spacing.")
  (grade := clauses "2D GOE Gaussian pushforward CDF/PDF, mass 1, unit mean")
  (axioms := [])
  (not_verified := "Marginalizing Tr(H)=a+c from 3D GOE Gaussian, GSE beta=4, large-N Fredholm \
    bulk spacing, and Dyson BM universality.")

headline_scope PhysProof.Physics.QFT.ScaleToConformal4D.so42_full_15d_lie_algebra_and_polchinski_improvement
  (pillar := "qft-gauge-geometry")
  (source := "Polchinski (1988): complete 15D so(4,2) brackets ([M,M],[M,P],[M,K],[M,D],[K,P]), \
    basis independence/span/Jacobi; algebra of the 4D virial improvement on one-point jets.")
  (grade := clauses "15D so(4,2) basis/brackets/Jacobi; 1-point virial algebra")
  (axioms := [])
  (not_verified := "One-point jets: trace = ddL is assumed; no fields T(x), L(x), no derivative \
    link deltaT/dDeltaT. No QFT/RG a-theorem or Noether charges.")

headline_scope PhysProof.bkt_bishop_reppy_e3_empirical_bridge
  (pillar := "many-body-condensed")
  (source := "Bishop-Reppy (1978, PRL 40 1727 & J. Phys. C6-339): CODATA SI/CGS \
    Nelson-Kosterlitz 4He jump vs 3.50e-9 g/cm2/K +/-13% (DirectPriorFree) & 2x controls.")
  (grade := whole)
  (axioms := [])
  (not_verified := "That the 1978 papers print 3.50e-9 +/- 13% (paper not accessible, not checked); derivation of the jump from the 2D XY model; torsional-oscillator data.")

headline_scope PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_gram_conformal_unitarity_iff_hasse
  (pillar := "number-theory-zeta")
  (source := "Linear algebra behind Hasse (1936): for integers p, a, k steps of [[0,-p],[1,a]] scale \
    its Gram form by p^k; the form is positive definite iff a^2 < 4p.")
  (grade := clauses "companion-matrix form algebra; no curve in statement")
  (axioms := [])
  (not_verified := "Hasse's bound for any elliptic curve: p and a are free integers, not a prime \
    and a point-count trace. Global L(E,s), modularity, BSD.")

headline_scope PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert.acrobot_hybrid4d_crown_certificate
  (pillar := "classical-pde")
  (source := "Integer checks for an acrobot: scalar energy inequality on 216 tiles (gain law, speed 0.5-1.25), \
    catch box in upright level set, 981-box tiling, one decrease box, ball trap, 3 altered controllers.")
  (grade := clauses "216-tile energy grid, catch handoff, 981-leaf geometry")
  (axioms := [])
  (not_verified := "Swing-up: speed staying in 0.5-1.25, link from energy to the 4D state. \
    979 of 980 decrease leaves (replayed off-kernel). Soundness over real states.")

headline_scope PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert.toffoli3q6d_crown_certificate
  (pillar := "quantum-info")
  (source := "Integer checks for a 6-variable toy model named after a Toffoli gate: 17,847-box tiling, ball trap, one decrease box, one outside box, and three altered controllers that fail.")
  (grade := toy_model "17,847-box tiling, 1 of 15,554 decrease boxes; toy map")
  (axioms := [])
  (not_verified := "The other 15,553 decrease boxes (replayed off-kernel). Checker soundness for real states. Any link from the model to a Toffoli gate or a Lindblad equation.")

headline_scope PhysProof.Analysis.Operator.IntegerGramPSDCert.integer_gram_psd_cic0_certificate
  (pillar := "operator-spectral")
  (source := "Pure CIC_0, integer matrices of any size: 0 <= v^T G^T G v, kernel iff, congruence. \
    Examples: one 3x3 and one 4x4 SPD matrix; Bareiss test evaluated on six fixed matrices.")
  (grade := whole)
  (axioms := [])
  (not_verified := "That passing the Bareiss test implies SPD for a general matrix; \
    real or complex Gram matrices; infinite-dimensional operators.")

headline_scope PhysProof.InformationTheory.VariationalMDL.variational_eq_kl_posterior_add_bayes
  (pillar := "compute-info-silicon")
  (source := "Shaw et al. (2025), arXiv:2509.22445 Eq. (9) & (76): exact countable sub-probability \
    ELBO = KL(beta || posterior) + bayesCodeLength identity with HasSum posterior = 1.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Continuous-density Gaussian/Laplace variational posteriors and SGD convergence \
    guarantees during neural-network optimization.")

headline_scope PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.codelength_four_level_sandwich
  (pillar := "compute-info-silicon")
  (source := "Shaw et al. (2025), arXiv:2509.22445 Prop. 3, middle step: Bayes length <= ELBO \
    for a sub-probability TwoPartCode. The outer bounds are hypotheses.")
  (grade := clauses "Bayes <= ELBO; both outer bounds are assumed")
  (axioms := [])
  (not_verified := "Any link to K: PriorDominatedBy.prefixComplexity is a free real number. \
    The two-part optimum: the top level is one fixed hypothesis.")

headline_scope PhysProof.NeuralControl.AsymptoticEncoderMDL.repaired_theorem1_encoder_asymptotic_twoPart
  (pillar := "compute-info-silicon")
  (source := "Shaw et al. (2025), arXiv:2509.22445 Thm. 1, stand-in version: a fuel-bounded program interpreter reaches the best two-part code length C_twoPart_T on a finite input set.")
  (grade := toy_model "program interpreter stands in for the transformer")
  (axioms := [])
  (not_verified := "Any transformer: no attention weights, MLP weights or step-by-step simulation. Each 'layer' reruns the whole program with one more unit of fuel.")

headline_scope PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy
  (pillar := "empirical-epistemic")
  (source := "Synthesis of Shaw et al. (2025) Thm. 1 with Kolmogorov uncomputability: idealized \
    asymptotic compiler existence vs non-existence of computable additive-constant Kc finders.")
  (grade := clauses "Thm. 1 with evaln layers, not weights; Kc not findable")
  (axioms := [])
  (not_verified := "Transformer weights (each layer just calls Code.evaln), uncomputability of \
    C_twoPart_T, and the 3 sorries in CompressionIntelligence.lean.")

headline_scope PhysProof.InformationTheory.VariationalGibbsMDL.finite_diagonal_gibbs_mdl_isomorphism
  (pillar := "quantum-info")
  (source := "Exact beta = ln 2 diagonal MState isomorphism between variational ELBO codelengths \
    and Witten-CLPW generalized entropy S_gen, modular Gibbs posterior, and trace-shift invariance.")
  (grade := toy_model "finite-dim diagonal MState only; no Type II_1/III_1")
  (axioms := [])
  (not_verified := "Non-commuting Type II_1 / Type III_1 infinite-dimensional von Neumann algebra \
    observer-clock factors beyond finite-dimensional diagonal MState encodings.")

headline_scope PhysProof.InformationThermodynamics.PhysicalDescriptionLength.physical_description_length_synthesis
  (pillar := "compute-info-silicon")
  (source := "Defined model cost: erase term + L w^2/(mu t) + L R hold t. AM-GM minimum over t, \
    attained, unbounded in R_t and R_s; a (cost, size) Pareto optimum exists; system permutations give 0 bath heat.")
  (grade := toy_model "heat is a defined formula; wMin, nErase, mdlBits are free")
  (axioms := [])
  (not_verified := "Any heat bound for a process: erase term is on both sides; w is a free number, \
    no W_2 distance; mdlBits is any nonnegative function; no encoder is defined.")

headline_scope PhysProof.Validation.RawData.SaviMdlEProcess.bayesian_redundancy_e_expectation_le_one
  (pillar := "empirical-epistemic")
  (source := "Bayesian redundancy e-variable on a finite outcome set: E_P0[E_bayes] <= 1 for one block when P0 > 0 everywhere. Sibling theorems treat hyper-Bayes, two-part, ELBO and Markov bounds.")
  (grade := clauses "one-shot E_P0[E_bayes] <= 1, finite outcomes, P0 > 0")
  (axioms := [])
  (not_verified := "Any sequential or stopping-time bound for E_bayes, in discrete or continuous time; the DyadicLBInt Ville bound is a separate theorem.")

headline_scope PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge
  (pillar := "compute-info-silicon")
  (source := "Vertical L6-to-L0 bridge coupling C_twoPart_TR and three-channel encoder dissipation \
    to PhysProofSoC.LandauerTile 64-bit register erasures, toggles, and Reeb-Wolf heat.")
  (grade := clauses "Landauer on a free register grid; other heat is a formula")
  (axioms := [])
  (not_verified := "Transport and hold heat are formulas, wMin free; optimum is of the heat floor, \
    not of bath heat; registers free, no encoder tie; fairCoin resets; SPICE.")

headline_scope PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.traceConeEquiv_induces_closedIdeal_orderIso
  (pillar := "operator-spectral")
  (source := "Clean-room CC0-1.0 operator-algebraic transport: additive bijection of extended \
    trace cones on non-unital C*-algebras induces an order isomorphism of closed two-sided *-ideals.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Cuntz-semigroup or Elliott classification beyond the closed two-sided *-ideal \
    inclusion poset induced by idempotent l.s.c. extended traces.")

headline_scope PhysProof.Analysis.Matrix.CompanionExponentialGauge.companion_exponential_gauge_synthesis
  (pillar := "operator-spectral")
  (source := "Clean-room CC0-1.0 Pascal unipotent gauge synthesis over commutative rings with \
    strong rank condition: group law, det=1, companion conjugation, Taylor shift, and rank <= 1 defect.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Matrix.exp(z N) identification over Q-algebras, arbitrary CommRings without \
    StrongRankCondition for rank, and infinite-dimensional shift operators.")

headline_scope PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.companion_exponential_gauge_cic0_certificate
  (pillar := "operator-spectral")
  (source := "Tier-0 pure CIC_0 (0 axioms, 0 quots, 0 opaques) integer Pascal gauge certificate: \
    unit diagonal, universal companion intertwining with row-m defect, and exact 3x3 z=2 Jordan witness.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Two-sided conjugation P(-z)CP(z), formal matrix rank <= 1, and scalar lifts \
    beyond Int (proved separately in CompanionExponentialGauge.lean).")

headline_scope PhysProof.PBR.pbr_theorem
  (pillar := "quantum-info")
  (source := "Pusey-Barrett-Rudolph (2012, arXiv:1111.3328): preparation-independent ontological \
    models of distinct finite-dimensional pure states have mutually singular ontic measures.")
  (grade := clauses "exact zero-noise no-go; robust Eq. (7) not included")
  (axioms := [])
  (not_verified := "Noise-robust bound D >= 1 - 2 eps^(1/n), explicit copy number, mixed or \
    infinite-dimensional states, and joint ontic states beyond lists of single-system ones.")

headline_scope PhysProof.gapped_or_gapless_undecidable
  (pillar := "operator-spectral")
  (source := "Cubitt, Perez-Garcia, Wolf, arXiv:1502.04573, remark on periodic boundaries after \
    Corollary 7 (growing local dimension): gapped or gapless is undecidable for rational, \
    frustration-free interactions.")
  (grade := clauses "periodic grid, growing dimension, norm ≤ 3, gap ≥ 1/2")
  (axioms := [])
  (not_verified := "Fixed local dimension (their Theorem 3), open boundaries, gaplessness at \
    every large size, norm near 1 with gap 1. Polarity: halting gives gapless.")

headline_scope PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_envelope0_headline_bundle
  (pillar := "classical-pde")
  (source := "Tier-0 pure CIC_0 (0 axioms, 0 quots, 0 opaques) Q20 Picard-Taylor inter-sample ODE \
    remainder algebra over ZOH step h = 1/16 and two-regime ModelPlex runtime Simplex target-ball \
    switching invariants.")
  (grade := clauses "Q20 Picard-Taylor margin & abstract Simplex guard only")
  (axioms := [])
  (not_verified := "Real HasDerivAt Picard-Lindelof ODEs, [0,h] tube/linear ZOH drift, concrete \
    plant f(x,u)/V(x) for deltaVSeq, standalone quadrotor/acrobot params, and hardware.")

headline_scope PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
  (pillar := "quantum-info")
  (source := "Cabello (2008), for the square of Peres and Mermin (1990): every trace-1 two-qubit \
    operator scores 6, at least 2 above any finite mixture of fixed +1/-1 answers.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_exact_eleven_fifths
  (pillar := "quantum-info")
  (source := "Howard & Campbell (2017, arXiv:1609.07488): exact strong-duality Robustness of \
    Magic RoM(|CS>) = 11/5 over all 60 pure 2-qubit stabilizer projectors (dual + primal).")
  (grade := clauses "exact RoM(|CS>) = 11/5 over 60 pure 2q stabilizers")
  (axioms := [])
  (not_verified := "Other 2q states beyond |CS>, 2q Clifford-orbit equivalence, H-rep facets \
    (n >= 2), n >= 3 RoM, monotonicity, submultiplicativity & distillation.")

headline_scope PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff
  (pillar := "quantum-info")
  (source := "Gross (2006) & Veitch et al. (2012): single-qutrit (d=3) pure-state iff discrete \
    Hudson theorem — W(|psi><psi|) >= 0 on (Z/3Z)^2 iff stabilizer.")
  (grade := clauses "single-qutrit (d=3) pure-state iff discrete Hudson")
  (axioms := [])
  (not_verified := "Composite dimensions (other odd primes: gross_discrete_hudson_odd_prime_weyl_iff), \
    several qutrits, and mixed states.")

headline_scope PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_magic_cic0_certificate
  (pillar := "quantum-info")
  (source := "Howard and Campbell (2017): robustness of magic, checked by the kernel with integers: sqrt(2) for |H>, sqrt(3) for Bloch vector (1,1,1)/sqrt(3) (their |F>), 11/5 for |CS>; older rational cuts.")
  (grade := clauses "axiom-free, integer data, weights a + b sqrt(d)")
  (axioms := [])
  (not_verified := "Mixtures with arbitrary real weights, the tie to density matrices, |CCZ> and the \
    qutrit Strange state.")

headline_scope PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_weyl_iff
  (pillar := "quantum-info")
  (source := "Gross (2006): the discrete Hudson theorem. A pure state has a nonnegative Wigner function \
    exactly when it is a stabilizer state, a common eigenvector of a line of Weyl operators.")
  (grade := clauses "one qudit, every odd prime dimension, pure states")
  (axioms := [])
  (not_verified := "Several qudits, composite odd dimensions, and mixed states.")

headline_scope PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_quasiprobability_sample_complexity
  (pillar := "quantum-info")
  (source := "Pashayan, Wallman and Bartlett (2015): (2/eps^2) M^2 log(2/delta) samples estimate sum q f to error eps with probability 1 - delta, for |f| <= 1 and M the sum of |q|.")
  (grade := clauses "the sampling step, finite phase space")
  (axioms := [])
  (not_verified := "The simulation of a whole circuit with its gates and measurements, and any lower \
    bound on other methods.")

headline_scope PhysProof.InformationThermodynamics.FiniteTransport.two_mul_wasserstein1_sq_div_activity_le_entropyProduction
  (pillar := "compute-info-silicon")
  (source := "From Shiraishi, Funo and Saito (2018), eq. (19): 2 TV^2 / A is at most the entropy production of a flux matrix w that carries p to q with total activity A.")
  (grade := clauses "one finite flux matrix, w_xy = 0 iff w_yx = 0, no dynamics")
  (axioms := [])
  (not_verified := "The speed limit in time for a master equation, and any statement about heat or temperature.")

headline_scope PhysProof.Analysis.ModularTheory.ModularCrossedProduct.not_isFactor_crossedProduct_of_fixed_implementer
  (pillar := "operator-spectral")
  (source := "Crossed product (Takesaki 1973) of M by a unitary flow: if one s != 0 has a unitary u in M, fixed by the \
    flow, with sigma_s = Ad u on M, then the crossed product is not a factor.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.ModularTheory.FiniteGNSBridge.jConjugate_image_eq_commutant
  (pillar := "operator-spectral")
  (source := "Tomita's commutation theorem (Takesaki 1970): J M J is the commutant of M. The modular \
    operator and J are given with their polar decomposition.")
  (grade := clauses "modular operator and conjugation given as data")
  (axioms := [])
  (not_verified := "Existence of these data is not part of this theorem; CyclicSeparatingData.toStandardModularData builds them for any cyclic separating unit vector.")

headline_scope PhysProof.Foundations.BennettReversibility.runPermList_bennettSchedule
  (pillar := "compute-info-silicon")
  (source := "Bennett (1973): compute, copy, uncompute. 2 T + 1 permutations add the result of T steps of any \
    map to the output, clear the scratch registers and keep the input.")
  (grade := clauses "register model, each step one permutation")
  (axioms := [])
  (not_verified := "A reversible Turing machine, gate or bit counts, saving space with pebbles, and heat.")

headline_scope PhysProof.QuantumDarwinism.EnvironmentRecordDecoherence.norm_reduced_le_of_record_error
  (pillar := "quantum-info")
  (source := "In finite dimension: if a measurement on the environment finds pointer values i and j with error at most eps <= 1/2 each, then |rho_ij| <= sqrt(p_i p_j) * 2 sqrt(eps (1 - eps)). See Englert (1996).")
  (grade := clauses "finite system and environment")
  (axioms := [])
  (not_verified := "Infinite dimension, and any model of how the environment makes the record.")

headline_scope PhysProof.Pregeometry.unlabeled_bipartite_causet_card_mul_factorials_ge
  (pillar := "gravity-holography")
  (source := "At least 2^(a b) / (a! b!) causal sets have a two-layer order on a + b elements, counted up to order \
    isomorphism; unrelated elements are allowed.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_durhuusFrohlich_area_law_beta
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder-Seiler (1978) & Durhuus-Frohlich (1980): finite-box-uniform R x T \
    Wilson loop area law |<W(R,T)>| <= exp(-sigma(beta) R T) for 4D strong-coupling SU(N) YM.")
  (grade := special_case "strong coupling 0 < beta <= 1/160 on finite 4D SU(N) torus")
  (axioms := [])
  (not_verified := "Weak-coupling beta >> 1 phase, continuum a -> 0 limit, and Clay 4D continuum \
    YM mass gap (frontier axiom in YangMillsMassGap.lean).")

headline_scope PhysProof.fms_mechanism_statement
  (pillar := "qft-gauge-geometry")
  (source := "Frohlich-Morchio-Strocchi (1980, 1981), algebraic parts: SU(2) gauge-invariant \
    composites, radial expansion, one-sided dressed-link bound, <Phi> = 0, positive vector \
    second moment.")
  (grade := clauses "abstract covariance identity; fixed-length finite lattice")
  (axioms := [])
  (not_verified := "Any lattice measure with varying Higgs length (|Phi|^2 is constant in the one \
    used), so no Higgs correlator; also pole masses, the continuum, U(1)_Y.")

headline_scope PhysProof.gribov_no_global_gauge
  (pillar := "qft-gauge-geometry")
  (source := "Gribov (1978) & Singer (1978): no continuous global slice for smooth SU(2) \
    connections on D^3 under boundary-trivial gauge maps descending to S^3, via pi_3(SU(2)) ~= Z.")
  (grade := special_case "SU(2) connections on D^3, gauge maps = 1 on the boundary")
  (axioms := [])
  (not_verified := "Connections required to descend smoothly to S^3, or only irreducible ones; full (unbased) gauge group; S^4; Sobolev slices; Coulomb Gribov copies.")


headline_scope PhysProof.elitzur_theorem_statement
  (pillar := "qft-gauge-geometry")
  (source := "Elitzur (1975): local gauge invariance forbids spontaneous breaking of non-invariant local observables on finite lattices.")
  (grade := clauses "finite-group Gibbs bound & Z2 zero-source vanishing")
  (axioms := [])
  (not_verified := "Continuous gauge groups, compact ones such as U(1) and SU(N) included (group and state space are finite here); infinite-volume and continuum limits.")

headline_scope PhysProof.sat_hardness_first_moment_bound_matches_derived
  (pillar := "compute-info-silicon")
  (source := "First-moment bound (Franco-Paull 1983) for random 3-SAT, here with clauses drawn with replacement, at n=60, m=330, compared with this project's own run of 200 instances.")
  (grade := special_case "n=60, m=330 (alpha=5.5) exact first-moment bound")
  (axioms := [])
  (not_verified := "The run's result, 0 of 200, is typed in; clauses with three distinct variables; the asymptotic threshold near 4.267; second-moment lower bounds.")

headline_scope PhysProof.Validation.RawData.NistBell2015Cert.nist_combined_four_holdouts_certificate
  (pillar := "empirical-epistemic")
  (source := "NIST 2015 Bell-test data (Shalm et al.): one fixed bet grows to at least 427,209,645 on count tables of runs 17_04, 02_54, 19_45, 03_43, against local models with setting bias up to 1/2000.")
  (grade := special_case "4 runs, all 16 pulse slots, setting bias up to 1/2000")
  (axioms := [])
  (not_verified := "The tally from raw files; locality (16 pulse slots counted, the paper keeps at most 7); the paper's main run XOR 3 and its 3x larger setting bias.")

headline_scope PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_bg_free_certificate
  (pillar := "empirical-epistemic")
  (source := "CMS Open Data (recids 30522/30555): 56 dimuon bin counts tallied outside the kernel; exact bounds on the Poisson lower tail P(N<=n) for two windows, 0 events in the last 3 bins, 2 in the one before.")
  (grade := special_case "Poisson bounds on 2 windows (4 of 56 CMS dimuon bins)")
  (axioms := [])
  (not_verified := "Any Z' or B-L cross-section or mass limit; event selection and counting; detector unfolding and systematics; Run-3 data.")

headline_scope PhysProof.Validation.RawData.StorzSuperconductingBellCert.storz_superconducting_bell_certificate
  (pillar := "empirical-epistemic")
  (source := "Storz et al. (2023): exact check that the published S = 2.0747 +/- 0.0033 lies between 2 and 2 sqrt 2, a Hoeffding exponent computed here from S - 3 sigma, and a win table worked back from S.")
  (grade := special_case "Storz 2023 published-S E3 CHSH & Hoeffding CIC_0 replay")
  (axioms := [])
  (not_verified := "Observed outcome counts (not in the file); any tail probability, since only the exponent is checked; non-i.i.d. memory effects.")

headline_scope PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert.neutrino_oscillation_poisson_certificate
  (pillar := "empirical-epistemic")
  (source := "KamLAND / Daya Bay / T2K published totals: deficits above 5.6 and 5.1 sigma, and integer inequalities that on paper bound the Poisson chance of the T2K excess (28 events, 4.92 expected).")
  (grade := clauses "KamLAND/Daya Bay deficits in sigmas; T2K tail inequality")
  (axioms := [])
  (not_verified := "That the T2K inequality bounds a Poisson tail; 3-flavor matter-effect global fits; event-level detector likelihoods.")

headline_scope PhysProof.Validation.RawData.LandauerRawTrajectoryCert.landauer_raw_trajectory_certificate
  (pillar := "empirical-epistemic")
  (source := "Jun (2014): pure CIC_0 E3 rational ln(2) bracket verification on the one published asymptotic erasure work, 0.71 +/- 0.03 kT.")
  (grade := special_case "1 published asymptotic work (Jun 2014), CIC_0 replay")
  (axioms := [])
  (not_verified := "The raw trajectories behind the published average, and general non-equilibrium finite-time protocols.")

headline_scope PhysProof.Validation.RawData.LvkKerrAreaCert.c2_lvk_kerr_area_e35_certificate
  (pillar := "gravity-holography")
  (source := "Hawking (1971) / GW250114 ringdown fits (Zenodo 17018009): in six late windows the final area and its 90% lower bound exceed the zero-spin area for 33.6 and 32.2 Msun; in one the bound does not.")
  (grade := special_case "six late ringdown windows of GW250114, fitted values")
  (axioms := [])
  (not_verified := "The area theorem; the fits; errors on the initial masses, taken from the whole-signal fit; a causal gap (peak and start times are in different frames).")

headline_scope PhysProof.Validation.RawData.CosmologyLDLCert.c4_cosmology_ldlt_e35_certificate
  (pillar := "gravity-holography")
  (source := "Own simplified fits (outside Lean) to DESI DR2 BAO, a compressed CMB prior and four SN lists: exact 2x2 LDL^T and chi2 from the fitted (w0,wa) means and covariances; linear Delta-M_ZP shift.")
  (grade := special_case "4-compilation LDL^T chi2 & DESY5 ablation E3.5 cert")
  (axioms := [])
  (not_verified := "The fits behind the (w0,wa) means, covariances, ln B values and Delta-M_ZP slopes; Boltzmann integration; posterior shape beyond a Gaussian.")

headline_scope PhysProof.Validation.RawData.QpuShotCert.c5_qpu_dual_sdp_e35_certificate
  (pillar := "quantum-info")
  (source := "Osiris (ibm_fez) summary numbers: integer checks of a 2x2 determinant for a one-qubit dephasing dual point and of a Hoeffding shot inequality, plus metadata of six Zenodo archives.")
  (grade := special_case "noise check on 1 archive; recorded data of 5 others")
  (axioms := [])
  (not_verified := "No channel, diamond norm, SDP or probability bound is in the statement (see PP-0310); counts were reduced outside Lean; one archive was not parsed.")

headline_scope PhysProof.Validation.RawData.AlphaRecoilTabletopCert.alpha_recoil_tabletop_certificate
  (pillar := "empirical-epistemic")
  (source := "Morel (2020) / Parker (2018) / Fan (2023) / CODATA 2022: pure CIC_0 E3 exact rational 5.4-sigma Rb-87 vs Cs-133 tension certificate on published 1/alpha values.")
  (grade := special_case "Rb-87 vs Cs-133 vs Fan 2023 4-way alpha tension CIC_0")
  (axioms := [])
  (not_verified := "Unpublished experimental systematics or full QED 5-loop Feynman integral evaluation.")

headline_scope PhysProof.NeuralControl.KernelReplay.CartPole4DCert.cartpole4d_crown_certificate
  (pillar := "classical-pde")
  (source := "Integer checks for a 4D CartPole Q4.11 certificate: spec data, ball trap, one decrease box (the tightest), one outside and one inside box, tree leaf counts, three altered controllers rejected.")
  (grade := special_case "3 of 2,199 boxes, ball trap, leaf counts, controls")
  (axioms := [])
  (not_verified := "The other 2,196 boxes and the covering (not in this statement). Soundness over real states. Taylor error of sin and cos. The ODE and hardware.")

headline_scope PhysProof.NeuralControl.KernelReplay.Quadrotor6DCert.quadrotor6d_crown_certificate
  (pillar := "classical-pde")
  (source := "Integer checks for a 6D planar quadrotor certificate: spec data, ball trap, one decrease box (the tightest), one outside box, leaf counts, and three altered controllers that fail.")
  (grade := special_case "planar model: ball trap, 1 of 15,679 decrease boxes")
  (axioms := [])
  (not_verified := "The other 15,678 decrease boxes; the tiling (a separate theorem). Checker soundness for real states. 3D attitude, aerodynamic gusts, motion between samples.")

headline_scope PhysProof.NeuralControl.KernelReplay.Symplectic4DCert.symplectic4d_crown_certificate
  (pillar := "classical-pde")
  (source := "Integer checks for a 4D Verlet plant certificate: 763-box tiling, ball trap, one decrease box (the tightest), one outside box, and three altered controllers that fail.")
  (grade := special_case "763-box tiling, ball trap, 1 of 758 decrease boxes")
  (axioms := [])
  (not_verified := "The other 757 decrease boxes. Checker soundness for real states, and so any statement about trajectories, inside or outside the region.")

headline_scope PhysProof.NeuralControl.KernelReplay.Lindblad2QCert.lindblad2q_crown_certificate
  (pillar := "quantum-info")
  (source := "Integer checks for a 4-coordinate toy model named after two-qubit Bell stabilization: 1,670-box tiling, ball trap, one decrease box, and three altered controllers that fail.")
  (grade := toy_model "1,670-box tiling, 1 of 1,504 decrease boxes; toy map")
  (axioms := [])
  (not_verified := "The other 1,503 decrease boxes. Soundness of the checkers for real states. Any link to a Lindblad equation: with zero control the model's errors grow.")

headline_scope PhysProof.NeuralControl.KernelReplay.Wave3UnstableCtrlCert.wave3_unstable_12d_16d_20d_crown_kernel_replay_cert
  (pillar := "classical-pde")
  (source := "Integer CROWN checks for toy rings of coupled unstable cells in 12D/16D/20D: 249 boxes tile a 2D slice, 21 pass their box check, plain interval bounds fail, and 12 mutants are rejected.")
  (grade := toy_model "toy rings: 2D-slice tiling, 21 of 249 boxes checked")
  (axioms := [])
  (not_verified := "The other 228 boxes. States off the 2D slice. Checker soundness for real states. Any real quadrotor, maglev or orbital dynamics. Motion between samples.")

headline_scope PhysProof.TheoryCerts.Mvw2Pilot.cert_bundle_all_controls_pass
  (pillar := "empirical-epistemic")
  (source := "Aliberti et al. (2025 WP25) / Aguillard et al. (2025 FNAL): pure CIC_0 theory-cert contract passing SM g-2 while rejecting anomalous/obsolete WP20 mutants.")
  (grade := special_case "WP25 + FNAL 2025 contract pass & 3 mutant rejections")
  (axioms := [])
  (not_verified := "Any g-2 calculation: the shift 0 and the window 385 ± 637 are typed-in integers. Only one fermion generation. No lattice HVP or SMEFT running.")

headline_scope PhysProof.TheoryCerts.UvZPrimeLeptoquark.cert_bundle_all_controls_pass
  (pillar := "empirical-epistemic")
  (source := "Janot and Jadach (2020) / WP25: Z-prime certificate that accepts one anomaly-free charge table and rejects four doctored tables by anomaly, positivity, muon g-2 and Z-width neutrino count.")
  (grade := special_case "anomaly, positivity, g-2 & Z-width N_nu checks; 4 mutants")
  (axioms := [])
  (not_verified := "The headline uses typed-in integers; matching to a Z-prime mass and coupling is a separate theorem. No loop, RGE or collider calculation. No leptoquark.")

headline_scope PhysProof.InformationThermodynamics.LandauerErasureCert.landauer_fiber_bath_bound
  (pillar := "compute-info-silicon")
  (source := "State-counting step behind Landauer (1961): a reversible embedding of a finite gate table T needs at least fiberCount T y * bIn final bath states, for every output y. Pigeonhole proof without Mathlib.")
  (grade := clauses "state counting only; no heat, temperature or kT ln 2")
  (axioms := [])
  (not_verified := "Any statement on heat, energy, temperature or entropy, including Landauer's kT ln 2 per erased bit.")

headline_scope PhysProof.E8GeckCompactSimple.compactSimple
  (pillar := "qft-gauge-geometry")
  (source := "Lie algebra: Geck (2017) construction from the E8 root system (Humphreys 1972). Group: own proof that Aut_0 of its compact real form is a CompactSimpleLieGroup, with no custom axioms.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.G₂_compactSimple_constructed
  (pillar := "qft-gauge-geometry")
  (source := "Cartan (1914) / Baez (2002, The Octonions): G_2 = Aut(O). Own proof that it is a CompactSimpleLieGroup (compact, connected; closed connected normal subgroups trivial or top).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.EuclideanSpin.spin10_compactSimple
  (pillar := "qft-gauge-geometry")
  (source := "Clifford-algebra Spin(10): CompactSimpleLieGroup proof (compact, connected, T2, non-abelian, no small subgroups; closed connected normal subgroups trivial or top, so {1,-1} is allowed).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.EuclideanSpin10SpinorIrreducible.chiralRep_isIrreducible
  (pillar := "qft-gauge-geometry")
  (source := "Baez-Huerta (2010): irreducibility of both 16-dimensional complex chiral half-spinor representations of Spin(10).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.SpecialUnitarySimplyConnected.simplyConnected
  (pillar := "qft-gauge-geometry")
  (source := "Hall (2015): every special unitary group SU(n) is simply connected via sphere-fibration induction from SU(1).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.SU2PolynomialUnitaryClebschGordan.unitaryEquiv_equivariant
  (pillar := "qft-gauge-geometry")
  (source := "Hall (2015): explicit unitary SU(2)-equivariant Clebsch-Gordan isometry decomposing tensor products of irreducible polynomial SU(2) representations.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.ModularTheory.BoundedRecovery.bounded_recovery
  (pillar := "operator-spectral")
  (source := "OpenAI (2026), Bounded recovery for modular spectral averages: with scalar centralizer, narrow-band unit vectors of positive mean T-response give bounded elements of M on a subsequence.")
  (grade := whole)
  (axioms := [])
  (not_verified := "That v_j xi is close to the given vectors: its band is 4 times wider and the response bound eta is just positive. The modular data are an input.")

headline_scope PhysProof.ModularTheory.BoundedRecovery.StandardModularData.modular_covariance_iff
  (pillar := "operator-spectral")
  (source := "Takesaki (1970): for a cyclic separating unit vector with its modular operator and J given, and every real t: sigma_t(a) is in M iff a is in M.")
  (grade := clauses "modular operator and conjugation given as data")
  (axioms := [])
  (not_verified := "J M J = M' (see PP-0267) and weights. That the data exist for each cyclic separating unit vector is proved separately (toStandardModularData).")

headline_scope PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge.modular_gibbs_maximizes_generalized_entropy
  (pillar := "gravity-holography")
  (source := "Gibbs variational principle for matrices: exp(-beta H)/Z is the unique maximizer of S(rho) - beta <H>. Witten (2022) and CLPW (2023) use a crossed-product analogue.")
  (grade := special_case "matrices only; no crossed product is built")
  (axioms := [])
  (not_verified := "Infinite systems, and any crossed product, trace or horizon-area term of Witten (2022) or CLPW (2023).")

headline_scope sandwichedRenyiEntropy_DPI
  (pillar := "quantum-info")
  (source := "Frank-Lieb (2013) / Muller-Lennert et al.: clean-room Data Processing Inequality for sandwiched Renyi divergence D_alpha(T(rho)||T(sigma)) <= D_alpha(rho||sigma) for alpha >= 1/2.")
  (grade := whole)
  (axioms := [])

headline_scope qRelativeEnt_joint_convexity
  (pillar := "quantum-info")
  (source := "Lindblad (1974): joint convexity of the Umegaki relative entropy D(rho || sigma) of finite-dimensional states, derived clean-room from Lieb concavity (Lieb 1973).")
  (grade := whole)
  (axioms := [])
  (not_verified := "Infinite-dimensional Hilbert spaces and general von Neumann algebras.")

headline_scope CPTPMap.choi_PSD_of_CPTP
  (pillar := "quantum-info")
  (source := "Choi (1975) / Nielsen-Chuang (2010): clean-room proof that every finite-dimensional CPTP quantum channel has a positive-semidefinite Choi matrix.")
  (grade := clauses "CPTP channel implies Choi matrix is positive semidefinite")
  (axioms := [])
  (not_verified := "Infinite-dimensional channels and Stinespring dilation. The converse is a separate theorem, MatrixMap.isCompletelyPositive_iff_choi_posSemidef.")

headline_scope PhysProof.QuantumInfo.DiamondSDP.c5_osiris_ibmFez_diamondDistance_certified
  (pillar := "quantum-info")
  (source := "Watrous (2009) dual conditions: diamond distance of one-qubit dephasing at p = 0.0806, a number taken from an ibm_fez run, and an upper bound for all p <= 0.1052.")
  (grade := clauses "one-qubit dephasing model, p = 0.0806 and p <= 0.1052")
  (axioms := [])
  (not_verified := "That ibm_fez noise is pure dephasing, or that 0.0806 (1 - pair fidelity) is its rate; strong duality in general.")

headline_scope PhysProof.QuantumInfo.LiebRobinson.ratLiebRobinsonEnvelope_sound
  (pillar := "quantum-info")
  (source := "Lieb-Robinson (1972) / Hastings-Koma (2006): soundness of exact rational Lieb-Robinson commutator light-cone envelopes for local Hamiltonians.")
  (grade := clauses "rational factorial bound, finitely many bounded terms")
  (axioms := [])
  (not_verified := "Long-range power-law interaction decay exponents and infinite-volume thermodynamic limit.")

headline_scope Ket.MES_isEntangled
  (pillar := "quantum-info")
  (source := "Nielsen-Chuang (2010): the canonical maximally entangled bipartite state |Phi+_d> is entangled (non-product) in every nontrivial finite dimension d >= 2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.Gravity.PhotonSphere.schwarzschildNullPotential_lt_peak_of_ne
  (pillar := "gravity-holography")
  (source := "Schwarzschild null-geodesic potential V(r) = (1 - 2M/r)/r^2, taken as given: for M > 0 its strict maximum over r > 0 is at r = 3M.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Derivation of V from the metric; circular light orbits and capture of light. The critical impact parameter is a separate definition in the same file.")

headline_scope PhysProof.Physics.Gravity.SchwarzschildPPN.ppn_coefficients_unique
  (pillar := "gravity-holography")
  (source := "PPN form as in Will (2014), own proof: the isotropic Schwarzschild functions, written in u = M/rho, admit only beta = 1 and gamma = 1 as u -> 0+.")
  (grade := whole)
  (axioms := [])
  (not_verified := "That the metric solves Einstein's equations; PPN beyond one static round mass. Versions in rho are isotropic_ppn_beta_iff and isotropic_ppn_gamma_iff.")

headline_scope PhysProof.Pregeometry.order_plus_number_eq_geometry
  (pillar := "gravity-holography")
  (source := "Own 2D analogue of order + number = geometry (idea: Bombelli-Lee-Meyer-Sorkin 1987): a bijection of 2D Minkowski space that keeps causal order and Alexandrov volumes keeps the interval.")
  (grade := special_case "2D Minkowski causal + Alexandrov-volume bijection")
  (axioms := [])
  (not_verified := "Malament's theorem (1977), any dimension above 2, curved spacetimes, discrete causal sets and Poisson sprinkling.")

headline_scope PhysProof.Pregeometry.bekenstein_constrains_causet_size
  (pillar := "gravity-holography")
  (source := "Bekenstein's inequality (1981) as a hypothesis on log 2^(a b), the log-number of labeled two-layer orders: for fixed R, E, hbar, c some Nmax bounds a + b when |a - b| <= 1.")
  (grade := special_case "labeled two-layer orders, nearly equal layers")
  (axioms := [])
  (not_verified := "The Bekenstein bound, this entropy, that the 2^(a b) orders in the statement are two-layer, a value of Nmax, other causal sets, a region of radius R.")

headline_scope PhysProof.MyrheimMeyerStrongLaw.ae_prefixFraction_tendsto
  (pillar := "gravity-holography")
  (source := "Own strong law for the ordering fraction of Myrheim (1978) and Meyer (1988): for independent uniform points in a 2D Minkowski diamond it tends to 1/2 almost surely.")
  (grade := special_case "2D causal diamond a.e. ordering fraction -> 1/2")
  (axioms := [])
  (not_verified := "Dimensions above 2, the inversion to a dimension estimate, and almost-sure convergence for a Poisson number of points.")

headline_scope PhysProof.ThreeQutritErasureCode.recoverReference_erasure
  (pillar := "gravity-holography")
  (source := "Almheiri-Dong-Harlow (2015) / Pastawski et al. (2015): exact holographic erasure recovery of an entangled reference state on the [[3,1,2]]_3 qutrit code.")
  (grade := special_case "exact single-qutrit erasure recovery on 3-qutrit code")
  (axioms := [])
  (not_verified := "Infinite-layer hyperbolic pentagon tiling and continuous AdS/CFT RT formula.")

headline_scope PhysProof.ThreeQutritOperatorReconstruction.encoder_adjoint_reconstruct
  (pillar := "gravity-holography")
  (source := "Almheiri-Dong-Harlow (2015): exact operator intertwining showing any bulk qutrit operator reconstructs on any two boundary qutrits.")
  (grade := special_case "3-qutrit entanglement-wedge operator intertwining")
  (axioms := [])
  (not_verified := "Continuous bulk HKLL smearing kernels and gravitational backreaction.")

headline_scope PhysProof.GridAreaLaw.exists_flip
  (pillar := "many-body-condensed")
  (source := "Discrete intermediate-value flip theorem on finite paths underpinning 2D lattice boundary isoperimetry and area-law entropy bounds.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.GridAreaLaw.abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox
  (pillar := "many-body-condensed")
  (source := "For a pure state on an L by L grid and A, B, C in a box that misses a row and a column: |I(A:B|C)| <= shorter box side * ln q * (bdry A + bdry B + 2 bdry C). Own result.")
  (grade := whole)
  (axioms := [])
  (not_verified := "An area law. The factor grows with the box, and the bound is never sharper than counting sites: (|A| + |B| + 2|C|) ln q.")

headline_scope PhysProof.GridAreaLaw.abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox_everyLine
  (pillar := "many-body-condensed")
  (source := "Own result: after a circuit using each grid edge at most D times, |I(F : G∪H | all other sites)| <= min(2D, box sides) ln q times the total boundary; F lies in a box, H covers all outside it.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Other conditioning regions. Here the conditioner is every remaining site, so the quantity equals the plain mutual information I(F : G∪H).")

headline_scope PhysProof.ProofEconomy.goodhart_decoupling
  (pillar := "empirical-epistemic")
  (source := "Example of Goodhart's law: the score is x, the value is x up to 1 and 2 - x after that. For every B some real x has score above B and value below -B.")
  (grade := toy_model "hand-picked value: x up to 1, then 2 - x; score is x")
  (axioms := [])
  (not_verified := "That any real count proxy or research value behaves like this, or that maximizing a proxy harms the goal in general.")

headline_scope PhysProof.ProofEconomy.curation_requirement
  (pillar := "empirical-epistemic")
  (source := "Bayes' rule for a curation filter that keeps every worthwhile item (recall 1): precision is at least pi iff the false-positive rate eps is at most SNR * (1-pi)/pi.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.ProofEconomy.triageYield_le_filteredYield
  (pillar := "empirical-epistemic")
  (source := "Averaged review model: with capacity K, t true and f false claims, the random-triage yield min(K,t+f)*t/(t+f) is at most min(K,t), the yield after a perfect pre-filter.")
  (grade := toy_model "averaged triage model; perfect, cost-free filter; only <=")
  (axioms := [])
  (not_verified := "Strict gain (fails when K >= t+f), filter errors, the cost of filtering, and any link to the red-team and blue-team sets.")

headline_scope PhysProof.ZetaZeroSymmetry.riemannZeta_neg_of_mem_Ioo_neg_two_one
  (pillar := "number-theory-zeta")
  (source := "DLMF 25.3 (Fig. 25.3.1, a graph): zeta is real and negative on the real open interval (-2, 1). Our own proof, using the reflection formula 25.4.1 on (-2, 0).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.ZetaZeroSymmetry.offLine_criticalZero_four_distinct
  (pillar := "number-theory-zeta")
  (source := "DLMF 25.10(i), symmetry of zeros: for a zero s of zeta with 0 < Re s < 1 and Re s != 1/2, the points s, conj(s), 1-s and 1-conj(s) are pairwise distinct.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Only distinctness. That the other three points are zeros too is proved in conj_mem_iff, one_sub_mem_iff and one_sub_conj_mem_iff.")

headline_scope PhysProof.UniformStripFourierExtension.differentiableOn_extension
  (pillar := "operator-spectral")
  (source := "Fourier series of a continuous g on the 4-torus whose coordinate slices extend to |Im z| <= sigma with one bound C: it is holomorphic on the tube |Im z_i| < sigma/8 for all i.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Whether sigma/8 is optimal. That the series equals g on the real torus is the separate theorem extension_real.")

headline_scope PhysProof.UnboundedOperator.nelson_analytic_vector_ess_self_adjoint_axiom
  (pillar := "operator-spectral")
  (source := "Nelson (1959, Annals of Math.): a symmetric Hilbert-space operator with a dense set of analytic vectors is essentially self-adjoint. Proved in full; the _axiom suffix is historical.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.minlos_extension
  (pillar := "operator-spectral")
  (source := "Minlos (1959) / Gelfand-Vilenkin (1964): on a separable countably Hilbert nuclear space, cylindrical measures with continuous characteristic functional extend to probability measures on the weak dual.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Nuclear spaces that are not countably Hilbert (e.g. test functions D(R^n)), uniqueness, and the Bochner step from a positive-definite functional.")

headline_scope PhysProof.UnitaryBundleLift.Identification.norm_rectHolonomy_sub_area_le
  (pillar := "qft-gauge-geometry")
  (source := "Small-loop expansion after Christiansen, arXiv:1307.3376, Eq. (12); the Banach-algebra form with this error bound is proved here: rectHolonomy(a,b,S,T) = 1 - S*T*[a,b] + O(S*T*(S+T)).")
  (grade := clauses "constant-connection rectangular plaquette O(ST(S+T)) bound")
  (axioms := [])
  (not_verified := "Non-constant general curved principal-bundle Ambrose-Singer Lie-algebra generation.")

headline_scope PhysProof.WilsonEvenTorusLinkReflection.scalar_link_reflection_positive_even
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder-Seiler (1978): link reflection positivity of the SU(N) Wilson lattice gauge Gibbs measure on even periodic tori (Z/2mZ)^d for beta >= 0.")
  (grade := clauses "bounded measurable real observables of links in one half")
  (axioms := [])
  (not_verified := "Complex-valued observables, and observables that use links crossing the two cuts.")


headline_scope PhysProof.BorelPVM.spectral_theoremB_operator
  (pillar := "operator-spectral")
  (source := "Reed and Simon vol. I (Thm. VIII.6) / Schmudgen (2012): unique Borel projection-valued spectral measure E representing any unbounded self-adjoint operator T = integral id dE.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Trivial zero-dimensional Hilbert space case ([Nontrivial H] assumed).")

headline_scope PhysProof.WeylPerturbation.weyl
  (pillar := "classical-pde")
  (source := "Bhatia (1997): Weyl eigenvalue perturbation bound |lambda_k(B) - lambda_k(A)| <= ||B - A||_op for real symmetric n x n matrices.")
  (grade := clauses "real symmetric finite-dimensional matrices (Fin n x Fin n)")
  (axioms := [])
  (not_verified := "Complex Hermitian matrices and infinite-dimensional compact self-adjoint Weyl perturbation.")

headline_scope PhysProof.QuantumDarwinism.strongSubadditivity
  (pillar := "quantum-info")
  (source := "Lieb and Ruskai (1973): strong subadditivity of von Neumann entropy S(rho_ABC) + S(rho_B) <= S(rho_AB) + S(rho_BC) for arbitrary finite-dimensional tripartite density operators.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Infinite-dimensional Type I/III von Neumann algebra strong subadditivity.")

headline_scope PhysProof.ShallowRelu.approx_of_continuous
  (pillar := "classical-pde")
  (source := "ReLU case of Leshno et al. (1993), by the cosine route of Hornik, Stinchcombe and White (1989): one-hidden-layer ReLU networks approximate any continuous f : R^n -> R uniformly on any compact K.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Leshno et al. for general non-polynomial activations, and the converse; no bound on the width.")

headline_scope PhysProof.multivariate_UAT_relu_mlp_certified
  (pillar := "classical-pde")
  (source := "Hornik / Leshno et al. (1993): certified multivariate ReLU MLP uniform approximation for continuous maps f : R^n -> R^k (n >= 2) on compact sets K.")
  (grade := clauses "n >= 2, K with two or more points; existence only")
  (axioms := [])
  (not_verified := "No explicit weights or width bound. universal_approximation_certified_unconditional covers all n and compact K. Binder _hK_nontrivial is unused.")

headline_scope PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace
  (pillar := "classical-pde")
  (source := "Cybenko (1989), half-space step in the proof of Lemma 1, for ReLU: a compactly supported signed measure annihilating all ReLU ridge functions has equal Jordan mass on every closed half-space.")
  (grade := clauses "half-space step only; ReLU instead of sigmoidal")
  (axioms := [])
  (not_verified := "Cybenko's Lemma 1 itself (sigmoidal activation, conclusion mu = 0). For ReLU, mu = 0 is the separate proved theorem relu_discriminatory_axiom.")

headline_scope PhysProof.BoseFockSpace.ccr
  (pillar := "qft-gauge-geometry")
  (source := "Streater and Wightman / Reed and Simon vol. II: canonical commutation relation [a(f), a*(g)] = <f, g> I on the finite-particle core of symmetric Bosonic Fock space.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.FermiFockSpace.car
  (pillar := "qft-gauge-geometry")
  (source := "Streater and Wightman / Bratteli and Robinson vol. II: canonical anticommutation relation {c(f), c*(g)} = <f, g> I everywhere on antisymmetric Fermionic Fock space.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.FermiFockSpace.pauli_exclusion
  (pillar := "qft-gauge-geometry")
  (source := "Pauli (1925) / Bratteli and Robinson vol. II: algebraic Pauli exclusion principle c*(f)^2 = 0 on antisymmetric Fermionic Fock space.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.OneParticleSpace.separableSpace
  (pillar := "qft-gauge-geometry")
  (source := "Glimm and Jaffe (1987): separability of the massive 4D relativistic free-scalar one-particle Hilbert space L^2(R^3, d^3p / 2 omega_p) for every mass m > 0.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.freeScalarField_locality_iff_im_massShell_inner_eq_zero
  (pillar := "qft-gauge-geometry")
  (source := "Streater and Wightman (Wightman W3): equivalence between spacelike commutativity of 4D massive free Segal scalar fields and vanishing imaginary mass-shell inner product.")
  (grade := clauses "W3 spacelike locality iff Im <Ef, Eg> = 0 on mass shell")
  (axioms := [])
  (not_verified := "Only the equivalence. That Im <Ef, Eg> is 0 at spacelike separation is proved in freeScalarField_locality_constructed.")

headline_scope PhysProof.LocallyTrivialPrincipalBundle.exists_subdivision_along_path
  (pillar := "qft-gauge-geometry")
  (source := "Kobayashi and Nomizu (1963, Ch. II): every continuous path on [0, 1] into the base of a locally trivial principal bundle admits a finite subdivision inside local trivializations.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
  (pillar := "qft-gauge-geometry")
  (source := "Corollary of the shrinking lemma (Stacks 09UV): over a compact Hausdorff base, the chart cover U_i of a locally trivial principal bundle shrinks to V_i with closure(V_i) in U_i, charts restricted.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.CategoryTheory.CechSet.gluingProperty_holds
  (pillar := "qft-gauge-geometry")
  (source := "Project paper The In-Verse Elephant, Compiled (Sec. 6, Prop. 6.1): degree-0 Cech gluing property for compatible local families on finite-top poset downset covers.")
  (grade := clauses "degree-0 gluing on finite-top poset downset covers")
  (axioms := [])
  (not_verified := "General Grothendieck-site sheafification and higher-degree descent on arbitrary topological covers.")

headline_scope PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
  (pillar := "qft-gauge-geometry")
  (source := "Concrete combinatorial Cech cohomology witness: nontrivial non-abelian H^1 class on the hollow triangle nerve with coefficients in S_5 (permutations of the 5 proof kinds).")
  (grade := special_case "concrete hollow-triangle nontrivial Cech H^1 witness in S_5")
  (axioms := [])
  (not_verified := "General non-abelian Cech H^1 classification for arbitrary CW complexes or principal bundles.")

headline_scope PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron
  (pillar := "qft-gauge-geometry")
  (source := "Concrete combinatorial witness on the hollow tetrahedron nerve: a Z/2-valued 2-cocycle inside S_5 (permutations of the 5 proof kinds) that is not a coboundary.")
  (grade := special_case "hollow-tetrahedron Z/2-valued witness; ad hoc H2 predicate")
  (axioms := [])
  (not_verified := "H2Nontrivial over a non-abelian group is not a true H^2: it can hold on contractible covers too. Only the Z/2-valued witness wT is topological.")

headline_scope PhysProof.Awareness.physproof_isAwareRich
  (pillar := "empirical-epistemic")
  (source := "A Brainfuck gap detector meets the project's checks A1 (closure, non-constant) and A3 (classifier hits 5 labels); A2 and A4 hold for constants entered by hand, not derived from the program.")
  (grade := special_case "BF system; A2 and A4 use hand-entered numbers")
  (axioms := [])
  (not_verified := "The program's real heat, mass or stored bits; any prediction by it of the 9 PDG/CODATA values; consciousness.")

headline_scope PhysProof.Awareness.declared_strictly_below_rich
  (pillar := "empirical-epistemic")
  (source := "A thermostat with constant output meets the simple checklist at tolerance 0.03, but no RichAwareSystem built on it is IsAwareRich. One direction only.")
  (grade := special_case "thermostat witness separates declared vs Rich awareness")
  (axioms := [])
  (not_verified := "That Rich implies the simple checklist: a separate lemma (IsAwareRich.to_declared), and only at tolerance 1, not 0.03.")

headline_scope PhysProof.ProjectionValuedMeasure.weighted_stepFun_L2_convergence_refuted
  (pillar := "operator-spectral")
  (source := "Kernel refutation of naive dyadic step-function L^2 convergence for bounded Borel symbols against a projection-valued measure, via an explicit Dirac PVM at 1/3.")
  (grade := refutes "naive dyadic step-function L^2 PVM convergence axiom")
  (axioms := [])
  (not_verified := "Refutes only the naive dyadic step-function L^2 hypothesis; exact Borel PVM lifts are proved in PP-0101.")

headline_scope PhysProof.bisectLimit_is_eigenvalue_hypothesis_yields_false
  (pillar := "classical-pde")
  (source := "Kernel refutation showing the naive computable bisection-limit eigenvalue hypothesis for RatHermitian matrices implies False.")
  (grade := refutes "naive bisection-limit eigenvalue hypothesis on RatHermitian")
  (axioms := [])
  (not_verified := "Refutes the naive bisection-limit assumption via a Sturm counterexample; does not affect exact Weyl bounds (PP-0102).")

headline_scope PhysProof.hminors_forall_threshold_unsatisfiable
  (pillar := "classical-pde")
  (source := "Kernel refutation showing no positive-dimensional RatHermitian matrix satisfies a universal nonzero leading-minor condition across all rational thresholds.")
  (grade := refutes "universal nonzero leading-minor threshold hypothesis")
  (axioms := [])
  (not_verified := "Refutes universal nonzero principal minors across all rational shifts t; Sturm sign-count on regular shifts remains valid.")

headline_scope PhysProof.WilsonGibbs.haar_point_refutes_positivity
  (pillar := "qft-gauge-geometry")
  (source := "Project counterexample: for SU(2) with one plaquette, the Haar average of the plaquette is exactly 0, so the mean is not strictly positive at beta = 0.")
  (grade := refutes "strict positivity of the mean SU(2) plaquette at beta = 0")
  (axioms := [])
  (not_verified := "Concerns beta = 0 only. For beta > 0 the same mean is strictly positive (su2_plaqExpectation_pos).")

headline_scope PhysProof.Awareness.bf_unrestrictedSRT_false
  (pillar := "empirical-epistemic")
  (source := "Diagonal argument: some map F from Brainfuck programs to programs has no c that behaves like F(c), when every run is cut off at a step limit.")
  (grade := refutes "unrestricted Brainfuck self-referential fixed-point claim")
  (axioms := [])
  (not_verified := "F is computable. Kleene's theorem is not contradicted: a step-limited language cannot express every computable function.")

headline_scope PhysProof.validation_omnibus_conj
  (pillar := "empirical-epistemic")
  (source := "PhysProof Validation Omnibus: for each of 156 registered entries, the stored value with its error bar lies inside the interval stored for that entry.")
  (grade := special_case "finite list of interval checks on stored values")
  (axioms := [])
  (not_verified := "That the intervals follow from a theory: most are typed in, often wide (proton mass 900-980 MeV). Some entries are limits or counts. No physical law is proved.")

headline_scope PhysProof.stacksFidelity_falsifies_label_means_scope
  (pillar := "empirical-epistemic")
  (source := "Review by this project of 24 sampled labels in the unreviewed tier of AxiomMath/Stacks at 5ed82d14: refutes any claim that implies that none of them overstates its theorem.")
  (grade := refutes "that none of 24 sampled labels overstates (typed count: 5)")
  (axioms := [])
  (not_verified := "The count 5 of 24 is typed in from two AI review passes that no mathematician checked; no population-wide rate; Lean proves only that 5 is not 0.")

headline_scope PhysProof.QuantumDarwinism.FiniteQuantumPGMDecoding.pgm_error_le_holevoDeficit
  (pillar := "quantum-info")
  (source := "Project bound for the pretty good measurement of Barnum and Knill (2002): 1 - P_succ <= H(p) - chi in nats, for any finite ensemble, including a singular average state.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation.strongQD_isometricSBS_approximation
  (pillar := "quantum-info")
  (source := "PhysProof (2026), approximate version of the exact equivalence of Le and Olaya-Castro (PRL 122, 010403): any state is within an entropy-defect bound of an SBS state after local isometries.")
  (grade := clauses "3-fragment finite-dim Strong QD -> approx isometric SBS")
  (axioms := [])
  (not_verified := "Arbitrary N-fragment asymptotic scaling and infinite-dimensional Hilbert-space Spectrum Broadcast Structures.")

headline_scope PhysProof.FreeScalarJointAnalyticity.analyticOnNhd_of_differentiableOn
  (pillar := "qft-gauge-geometry")
  (source := "Hormander (1990) / Streater and Wightman: 4D complex-spacetime polydisc Cauchy-Goursat theorem showing C-differentiability on open U subset C^4 implies joint analyticity.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder
  (pillar := "qft-gauge-geometry")
  (source := "Reeh and Schlieder (1961) / Streater and Wightman (Thm. 4-2): local algebra cyclicity of the vacuum vector for every nonempty open region O in 4D massive free scalar QFT.")
  (grade := clauses "massive 4D free scalar field local vacuum cyclicity")
  (axioms := [])
  (not_verified := "General interacting Wightman QFT Reeh-Schlieder cyclicity and separating property for wedge algebras.")

headline_scope PhysProof.FreeScalarJointAnalyticity.continuation_eqOn_of_real_open
  (pillar := "qft-gauge-geometry")
  (source := "Streater and Wightman (Sec. 2-5): uniqueness of the edge-of-the-wedge continuation of truncated vacuum correlations of two bounded local observables of the massive 4D free scalar field.")
  (grade := clauses "uniqueness for bounded observables in bounded regions")
  (axioms := [])
  (not_verified := "Unbounded field two-point function, n-point functions, interacting fields. The open set must consist of spacelike-separating translations.")

headline_scope PhysProof.BusyBeaver.BBFuelSize_eventually_gt
  (pillar := "compute-info-silicon")
  (source := "Rado (1962): Busy Beaver fuel-size function BBFuelSize eventually dominates every computable function f : N -> N.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Standard n-state 2-symbol Turing machine BB(n) values beyond the Nat.Partrec.Code fuel-size Busy Beaver analog.")

headline_scope PhysProof.BusyBeaver.KcSettle_le_BBFuel_Kc
  (pillar := "compute-info-silicon")
  (source := "PhysProof's own lemma (background: Aaronson 2020): the approximation KcFuel to the least program index Kc(x) has settled by fuel BBFuel(Kc(x)).")
  (grade := whole)
  (axioms := [])
  (not_verified := "Complexity in bits (Kc is a program index, not a length), step counts, and prefix-free or Turing-machine versions.")

headline_scope PhysProof.BusyBeaver.bitvec_machine_reachability_lt_two_pow
  (pillar := "compute-info-silicon")
  (source := "Finite-state pigeonhole reachability theorem: any reachable predicate on a deterministic B-bit state machine is reached strictly before 2^B steps.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.LandauerSiliconBridge.register_landauer_zeroize_exact_bound
  (pillar := "compute-info-silicon")
  (source := "Reeb-Wolf (2014) one-bit bound summed over 64 lanes: if each 1 of the secret is a fair coin reset with error <= eps <= 1/2 and 0-lanes stay idle, heat >= popcount64(secret) * (ln 2 - h(eps)) / beta.")
  (grade := special_case "1-bits as fair coins, 0-lanes idle, separate lane baths")
  (axioms := [])
  (not_verified := "A wiper acting alike on all lanes, correlated lanes or a shared bath (see whole_register_zeroize_landauer_bound); attainability; CMOS parasitics; real chips.")

headline_scope PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_zero_mutualInfo
  (pillar := "compute-info-silicon")
  (source := "Shannon (1949): exact zero mutual information I(M; C) = 0 for the uniform-key n-bit BitVec one-time pad over PhysProofISA.ItsCrypto.otpEncrypt.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.InformationTheory.ItsCryptoBridge.wcMac61_distinct_tags_zero_mutualInfo
  (pillar := "compute-info-silicon")
  (source := "Wegman and Carter (1981): tags k1*m+k2 mod P61 = 2^61-1 of two different one-block messages under a uniform key are jointly uniform (1/P61^2 each pair) with zero mutual information.")
  (grade := special_case "one-block MAC k1*m+k2 at p = 2^61-1, uniform key")
  (axioms := [])
  (not_verified := "Messages of several blocks, three or more messages under one key, and general strongly universal hash classes.")

headline_scope PhysProof.BusyBeaverHardwareBridge.busy_beaver_dominates_soc_watchdog
  (pillar := "compute-info-silicon")
  (source := "Rado (1962), for Nat.Partrec.Code: BBFuelSize eventually exceeds both B -> 4 * 2^B and any given computable N -> N. Corollary of BBFuelSize_eventually_gt; no SoC state in the statement.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Any link to a SocState run: 'watchdog' is an arbitrary computable function. Rado's Turing-machine S(n) is not treated.")

headline_scope PhysProof.BusyBeaverHardwareBridge.counterLoopSoc_tight_3bit_horizon
  (pillar := "compute-info-silicon")
  (source := "SocCore.rtlRunUmode on the loop addi x1,x1,1; jal -4: a 3-bit observation (low 2 bits of x1, pc bit 2) takes all 8 values at steps 0..7, 4 cycles each, and repeats at cycle 32.")
  (grade := special_case "tight 3-bit RV64I U-mode RTL 8-state / 32-cycle witness")
  (axioms := [])
  (not_verified := "Recurrence of the full machine state: the 64-bit x1 is 4, not 0, at cycle 32. Tightness for B other than 3.")

headline_scope PhysProof.Symplectic.implicitMidpoint_isSymplecticAt
  (pillar := "classical-pde")
  (source := "Hairer, Lubich, and Wanner (2006, Ch. VI): any implicit-midpoint map differentiable at z is symplectic at z, if the vector field has an infinitesimally symplectic derivative at the midpoint.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Existence, uniqueness and differentiability of the implicit midpoint step for small h; the step map is a hypothesis.")

headline_scope PhysProof.Symplectic.cayley_transform_isSymplectic
  (pillar := "classical-pde")
  (source := "Hairer, Lubich, and Wanner (2006, Sec. IV.8): Cayley transform of any infinitesimal symplectic 2n x 2n real matrix is symplectic whenever (I - h/2 A) is invertible.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.DiscreteMechanics.discrete_rotation_angular_momentum_conservation
  (pillar := "classical-pde")
  (source := "Marsden and West (2001, Sec. 1.3.3): exact SO(2) discrete angular momentum along trapezoidal discrete Euler-Lagrange trajectories, for rotation-invariant V differentiable on the whole plane.")
  (grade := clauses "2D SO(2) trapezoidal discrete Lagrangian angular momentum")
  (axioms := [])
  (not_verified := "Potentials singular at the origin (Kepler -1/r); 3D SO(3) rigid-body and general non-abelian Lie-group variational integrators.")

headline_scope PhysProof.Symplectic.explicitEulerHO_energy_unbounded
  (pillar := "classical-pde")
  (source := "Hairer, Lubich, and Wanner (2006, Ch. I): negative control: for h, omega nonzero, explicit Euler energy exceeds every bound along each nonzero-energy harmonic oscillator trajectory.")
  (grade := refutes "explicit Euler energy stability (1D harmonic oscillator)")
  (axioms := [])
  (not_verified := "Nonlinear damped systems where explicit Euler can remain bounded for small step sizes.")

headline_scope PhysProof.Symplectic.rk4HO_not_symplectic
  (pillar := "classical-pde")
  (source := "Hairer, Lubich, and Wanner (2006, Ch. VI): classical 4th-order Runge-Kutta does not preserve the symplectic form on the harmonic oscillator when 0 < (h*omega)^2 < 8.")
  (grade := refutes "classical RK4 symplecticity (1D harmonic oscillator)")
  (axioms := [])
  (not_verified := "Steps with (h*omega)^2 >= 8 (at exactly 8 the RK4 step matrix has determinant 1 and is symplectic); nonlinear Hamiltonians.")

headline_scope PhysProof.Symplectic.adaptiveStormerVerletHO_not_symplectic
  (pillar := "classical-pde")
  (source := "Hairer, Lubich, and Wanner (2006, Ch. VIII): one counterexample, h(q) = 1/2 + q^2/2 on the unit oscillator, showing a state-dependent step can destroy Stormer-Verlet symplecticity.")
  (grade := refutes "naive adaptive-step Verlet symplecticity (HO counterexample)")
  (axioms := [])
  (not_verified := "Time-reparameterized Sundman symplectic variable-step schemes are not refuted by this naive adaptive-step counterexample.")

headline_scope PhysProof.NeuralControl.duffingZOHStepReal_eq_stormerVerlet
  (pillar := "classical-pde")
  (source := "Real-number form of our undamped (gamma = 1), zero-control Duffing splitting step: for an even fixed-point step h it equals one Stormer-Verlet step of size h.")
  (grade := special_case "gamma = 1, u = 0, even h: Duffing split step = Verlet")
  (axioms := [])
  (not_verified := "Damped (gamma < 1) or controlled steps, such as the certified gamma = 127/128 plant; any link to the exact sampled ODE flow.")

headline_scope PhysProof.NeuralControl.zoh_practical_stability
  (pillar := "classical-pde")
  (source := "Accepted Q4.11 certificate tree for the 2D Duffing split-step map: from domain points in the sublevel set, some iterate enters the target box; domain and sublevel bounds hold up to that step.")
  (grade := clauses "2D Duffing split-step map; finite-time box entry only")
  (axioms := [])
  (not_verified := "Anything after entry into the target box (needs checkBallTrap); error of the split-step map against the ODE, at or between sample times; other plants.")

headline_scope PhysProof.NeuralControl.DuffingCert.duffing_cert_tree_ok
  (pillar := "classical-pde")
  (source := "Concrete 592-cell Q4.11 CROWN-BaB Lyapunov certificate tree kernel replay for the 2D dissipative Duffing neural controller.")
  (grade := special_case "concrete 592-cell Q4.11 Duffing CROWN-BaB certificate tree")
  (axioms := [])
  (not_verified := "Real-number stability: PP-0034, only from starts with V <= 0.5, not the whole box (33 of 592 cells show only V > 0.5). Motion between time steps.")

headline_scope PhysProof.NeuralControl.DuffingCert.duffing_1lsb_tamper_rejected
  (pillar := "classical-pde")
  (source := "Negative control for the Duffing Q4.11 CROWN-BaB replay: lowering the output bias by 1 LSB (1/2048) makes the leaf check return false on the tightest cell.")
  (grade := special_case "output bias -1 LSB fails the tightest-leaf check")
  (axioms := [])
  (not_verified := "Other cells, weight changes, a +1 LSB shift, or instability of the altered loop. The check only bounds V from above; V may still decrease on this cell.")

headline_scope PhysProof.NeuralControl.DuffingCert.duffing_passive_u0_rejected
  (pillar := "classical-pde")
  (source := "Negative control for Duffing Q4.11 CROWN-BaB replay: zeroing the neural control law (u = 0) fails leaf verification on the tightest cell.")
  (grade := special_case "passive u=0 controller rejection on Duffing tightest leaf")
  (axioms := [])
  (not_verified := "That V fails to decrease for u = 0. The interval bound is only inconclusive on this one box; finer boxes may pass.")

headline_scope PhysProof.Validation.RawData.MicroKernel.hensen2015_e4_certificate
  (pillar := "empirical-epistemic")
  (source := "Hensen et al. (2015, Nature 526, Fig. 4a): CHSH value of the 245 published trials, the size of the Elkouss-Wehner binomial tail (0.039), and a proved betting bound p <= 0.191 against local models.")
  (grade := special_case "Hensen 2015 Fig. 4a 245-trial E4 pure-Init Bell replay")
  (axioms := [])
  (not_verified := "The Elkouss-Wehner theorem that makes the 0.039 tail a p-value for local models; raw time tags; hardware loopholes.")

headline_scope PhysProof.Validation.RawData.MicroKernel.finiteTree_ville_bound
  (pillar := "empirical-epistemic")
  (source := "Ville (1939) / Ramdas et al. (2023, arXiv:2210.01948): exact rational finite-tree supermartingale Ville stopping-time inequality in zero-Mathlib Lean.")
  (grade := special_case "finite outcomes, rational weights, fixed finite horizon")
  (axioms := [])
  (not_verified := "Ville's inequality for general nonnegative supermartingales and for an infinite horizon.")

headline_scope PhysProof.Validation.RawData.BellBridge.lhvVertex_winCount_le_three_via_chsh_pointwise
  (pillar := "empirical-epistemic")
  (source := "Clauser-Horne-Shimony-Holt (1969): pointwise CHSH win-count bound lhvWinCount(v) <= 3 for every deterministic local hidden-variable vertex, proved via PhysProof's Bell theorem.")
  (grade := special_case "16-vertex deterministic CHSH win-count bound <= 3")
  (axioms := [])
  (not_verified := "Non-signaling or Tsirelson 2*sqrt(2) quantum upper bounds beyond classical deterministic LHV vertices.")

headline_scope PhysProof.NeuralControl.SDPCrown.sdpCrown_strictly_tighter_sqrt_n
  (pillar := "classical-pde")
  (source := "SDP-CROWN (arXiv:2506.06665, Sec. 5), worked example: for c = -1, g = -1/2, center 0, radius 1 the ball offset is -sqrt(n)/2, strictly above -n/2 for all n >= 2.")
  (grade := special_case "one family: c = -1, g = -1/2, center 0, radius 1")
  (axioms := [])
  (not_verified := "Any gap for general c, g, radius or center; that -n/2 is the offset of the box (chord) relaxation (typed in, not derived).")

headline_scope PhysProof.NeuralControl.SDPCrown.sdpCrown_ext_counterexample_without_crossing_box
  (pillar := "classical-pde")
  (source := "SDP-CROWN (arXiv:2506.06665, Thm. C.1 control): explicit 1D counterexample refuting soundness of the extended SDP-CROWN formula when the crossing-box hypothesis is dropped.")
  (grade := refutes "extended SDP-CROWN Thm. C.1 without crossing-box hyp")
  (axioms := [])
  (not_verified := "Refutes only the unguarded version omitting the crossing-box hypothesis; valid l2-ball SDP-CROWN holds in PP-0036.")

headline_scope PhysProof.NeuralControl.SDPCrown.checkRatBallWitness_sound
  (pillar := "classical-pde")
  (source := "SDP-CROWN (arXiv:2506.06665): universal soundness of exact rational dual-witness replay checkRatBallWitness for certifying l2-ball ReLU lower bounds in arbitrary dimension n.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NeuralControl.affReLUWithAlpha_sound
  (pillar := "classical-pde")
  (source := "Xu et al. (2021), arXiv:2011.13824: soundness of the alpha-CROWN ReLU relaxation with a free lower slope in [0,1], in integer arithmetic with 20 fractional bits.")
  (grade := clauses "one ReLU neuron, two inputs, 20 fractional bits")
  (axioms := [])
  (not_verified := "Multi-layer joint alpha optimization convergence and arbitrary-dimension general tensor alpha-CROWN.")

headline_scope PhysProof.Foundations.QuantumCrypto.wcMac61_isStronglyTwoUniversal
  (pillar := "quantum-info")
  (source := "Wegman and Carter (1981): the one-block tag a m + b mod p, p = 2^61 - 1, is exactly strongly 2-universal: for m1 != m2, each pair of tags comes from exactly one key (a, b).")
  (grade := whole)
  (axioms := [])
  (not_verified := "Messages longer than one block, and polynomial hashes of long messages.")

headline_scope PhysProof.Foundations.QuantumCrypto.classical_leftover_hash_lemma
  (pillar := "quantum-info")
  (source := "Impagliazzo, Levin, and Luby (1989) / arXiv:2610.30645: classical Leftover Hash Lemma bounding total variation distance from uniform by (1/2) * sqrt(|Y| * P_coll(X)).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Foundations.QuantumCrypto.trDistance_ofClassical_eq_tvDist
  (pillar := "quantum-info")
  (source := "Nielsen and Chuang (2010), Sec. 9.2: the trace distance between two diagonal (classical) density states equals the total variation distance between their distributions.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.hilbertSchmidt_discrete_spectrum
  (pillar := "operator-spectral")
  (source := "Evans App. D.5 Thm. 6 / arXiv:2609.32561: discrete Riesz-Schauder spectrum, here only for Hilbert-Schmidt T (Evans: every compact K), on infinite-dimensional complex Hilbert spaces.")
  (grade := special_case "Hilbert-Schmidt T only; source covers all compact K")
  (axioms := [])

headline_scope PhysProof.Metatheory.TheoremIsoHash.pisoHash_commBin_comm
  (pillar := "empirical-epistemic")
  (source := "arXiv:2611.29603: commutative-binary invariance of the 8-rule PISO theorem-isomorphism normalizer hash pisoHash.")
  (grade := clauses "or/iff swap at the root of a term; PisoTm model")
  (axioms := [])
  (not_verified := "Swaps below the root (false past depth 64), the other rules in general, and any link from PisoTm to real Lean Expr terms.")

headline_scope PhysProof.NumberTheory.Pi.intervalDiscrepancy_le_erdosTuran
  (pillar := "number-theory-zeta")
  (source := "Weaker form of Erdos-Turan (1948): explicit interval discrepancy bound by exponential sums for any real sequence mod 1, with trapezoid width delta and cutoff K.")
  (grade := clauses "cutoff error of order 1/sqrt K, not the classical 1/K")
  (axioms := [])
  (not_verified := "The classical Erdos-Turan error term of order 1/K; here the cutoff error is at least 8/(pi sqrt K) for every choice of delta.")

headline_scope PhysProof.NumberTheory.Pi.bbp_pi_identity
  (pillar := "number-theory-zeta")
  (source := "Bailey, Borwein, and Plouffe (1997, Math. Comp. 66): exact base-16 BBP polylogarithmic series identity for pi.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.tableMakersDilemma_defeat
  (pillar := "number-theory-zeta")
  (source := "Effective irrationality bound implies linear Table-Maker's Dilemma defeat L <= (M - 1) * n + K for constant 0 or (b - 1) digit runs in every base b >= 2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.bbp_log_two_identity
  (pillar := "number-theory-zeta")
  (source := "Bailey, Borwein, and Plouffe (1997): exact base-2 BBP series identity log 2 = sum_{k>=0} 1 / ((k + 1) * 2^(k + 1)).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.irrational_log_two
  (pillar := "number-theory-zeta")
  (source := "Lambert / Lindemann / Bailey-Crandall (2001): unconditional pure-kernel proof that log 2 is irrational.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.piSqOrbit_equidistributed_iff_borelNormal_16
  (pillar := "number-theory-zeta")
  (source := "Bailey and Crandall (2001): exact equivalence between equidistribution mod 1 of the degree-2 BBP orbit for pi^2 and base-16 Borel normality of pi^2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.decay_and_irrationality_insufficient_for_hotSpot
  (pillar := "number-theory-zeta")
  (source := "Pi Lab barrier: an irrational times-16 orbit with super-exponentially small kicks (below pi's R(n), not a rational function of n) breaks every bounded cylinder-density cap.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Says nothing about true BBP-type orbits, whose kicks are rational functions of n.")

headline_scope PhysProof.NumberTheory.Pi.baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set
  (pillar := "number-theory-zeta")
  (source := "Pi Lab: for integer polynomials P, Q with P(16) != 0 and q >= 1, sum_j P_j x_(n+j) + Q(16^n)/q, with x pi's Bailey-Crandall orbit, does not converge mod 1 to any finite set.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Fails when P(16) = 0 (e.g. P = X - 16); other rational perturbations are not covered.")

headline_scope PhysProof.Foundations.QuantumCrypto.dupuis_renyi_privacy_amplification
  (pillar := "quantum-info")
  (source := "Dupuis (2023, arXiv:2105.05342, Thm. 8): full quantum and classical-quantum sandwiched Renyi-alpha (1 < alpha <= 2) privacy amplification bound in trace norm.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.hasse_weil_local_functional_and_positivity
  (pillar := "number-theory-zeta")
  (source := "Hasse (1936) / Weil (1949): pure CIC_0 local Euler-factor functional equation and equivalence a^2 <= 4p iff the Euler quadratic form is everywhere nonnegative.")
  (grade := clauses "pure-CIC_0 local Euler quadratic form functional eq & PSD")
  (axioms := [])
  (not_verified := "Global L(E,s) analytic continuation, modularity, and general Hasse-Weil theorem over arbitrary curves.")

headline_scope PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_newton_trace_cassini_positivity
  (pillar := "number-theory-zeta")
  (source := "Cassini identity T_{k+1}^2 - T_k T_{k+2} = (4p - a^2) p^k, and its sign, for the recurrence that Frobenius traces satisfy (Hasse 1936, Weil 1949).")
  (grade := clauses "pure-CIC_0 Frobenius trace Cassini identity & sign law")
  (axioms := [])
  (not_verified := "That T_k is the Frobenius trace of a curve over F_{p^k}: p > 0 and a are free integers. Hasse's bound; global L(E,s); modularity.")

headline_scope PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.bsd_benchmark_curves_11a1_37a1_hasse_verified
  (pillar := "number-theory-zeta")
  (source := "Hasse (1936), finite check: pure CIC_0 point counts, Frobenius traces and a^2 < 4p for Cremona curves 11a1 and 37a1 at 7 and 8 primes; 5 divides each listed 11a1 count but not #E_37a1(F_3) = 7.")
  (grade := special_case "Cremona 11a1 & 37a1 Hasse-Weil finite good-prime table")
  (axioms := [])
  (not_verified := "General Hasse-Weil bound for arbitrary elliptic curves and global BSD analytic rank proofs.")

headline_scope Papers.arxiv_2508_15907.cor_thermodynamic_limit
  (pillar := "many-body-condensed")
  (source := "arXiv:2508.15907v2, Cor. 2.5: gapped on-site terms plus a small relatively bounded interaction. Limit dynamics, limit Gibbs state at each beta >= 0, KMS, local indistinguishability, clustering.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Strong interactions or degenerate on-site ground states (phase transitions possible); uniqueness of the KMS state, which the paper only conjectures.")

headline_scope Papers.arxiv_2306_08449.exists_simple_det_subobject
  (pillar := "qft-gauge-geometry")
  (source := "Doplicher-Haag-Roberts / arXiv:2306.08449: every irreducible finite-statistics DHR covariant cocycle admits a simple determinant subobject with signed-projector intertwiner.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.isPerfectTensor_wheelFiveQubitState
  (pillar := "gravity-holography")
  (source := "Pastawski et al. (2015), arXiv:1503.06237: perfect tensors. Proof ported from DeepMind's Lean code for arXiv:2210.02483: the 6-qubit wheel graph state is a perfect tensor, AME(6,2).")
  (grade := special_case "explicit 6-qubit AME(6,2) wheel perfect tensor witness")
  (axioms := [])
  (not_verified := "Hyperbolic pentagon-tiling HaPPY bulk-to-boundary tensor network assembly beyond the single 6-qubit AME(6,2) tensor.")

headline_scope PhysProof.Pregeometry.no_su2_invariant_perfect_qubit_code
  (pillar := "gravity-holography")
  (source := "Mansuroglu-Sahlmann (2023, arXiv:2210.02483), Cor. 5.2: no nonzero SU(2)-invariant perfect tensor exists on n >= 3 spin-1/2 legs. Lean proof ported from google-deepmind.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.ClusterExpansion.dobrushin_sokal_convergence
  (pillar := "many-body-condensed")
  (source := "Neumann (2026), arXiv:2606.29404, after Dobrushin (1996) and Sokal (2005): the criterion gives absolute convergence of the Ursell series and uniform effective-activity bounds.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.ClusterExpansion.gruber_kunz_polymer_convergence
  (pillar := "many-body-condensed")
  (source := "Gruber and Kunz (1971), in the form of Neumann (2026), arXiv:2606.29404: for polymers that are finite sets excluding overlap, the criterion gives Z = exp(Mayer series), Z nonzero.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.su2_pi_three_iso_int
  (pillar := "qft-gauge-geometry")
  (source := "Bott / Milnor / arXiv:2502.16151: explicit group isomorphism pi_3(SU(2)) ~= Z for the third homotopy group of SU(2).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.ThirdParty.DeepMind.Chaitin.chaitin_unprovable
  (pillar := "compute-info-silicon")
  (source := "arXiv:2606.12462 (Coquand), after Chaitin (1974): no bound K(r) > L* is provable in T, a quantifier-free primitive recursive arithmetic.")
  (grade := whole)
  (axioms := [])
  (not_verified := "T is quantifier-free primitive recursive arithmetic, weaker than PA. Nothing is shown for PA or any other theory.")

headline_scope PhysProof.ThirdParty.DeepMind.Chaitin.not_thm_con
  (pillar := "compute-info-silicon")
  (source := "arXiv:2606.12462 (Coquand), after Goedel (1931) and Kritchman-Raz (2010): T, a quantifier-free primitive recursive arithmetic, does not prove Con_T.")
  (grade := whole)
  (axioms := [])
  (not_verified := "T is quantifier-free primitive recursive arithmetic, weaker than PA. Nothing is shown for PA or any other theory.")

headline_scope PhysProof.Pregeometry.BenincasaDowkerFourDimensional.expected_sprinkledOperator_tendsto_waveOperator_minkowski
  (pillar := "gravity-holography")
  (source := "Benincasa & Dowker (2010): in flat 4D spacetime the mean layered operator over \
    Poisson sprinklings tends to the wave operator, for smooth compactly supported fields.")
  (grade := special_case "flat 4D; mean over Poisson sprinklings only")
  (axioms := [])
  (not_verified := "Curved spacetimes, the action itself, and fluctuations of single causal sets \
    around the mean.")

headline_scope PhysProof.Pregeometry.CDTTwoDimensional.cylinderPartition_finite_iff_two_dimensional
  (pillar := "gravity-holography")
  (source := "Ambjorn & Loll (1998): sums over two-dimensional causal triangulations of a \
    cylinder are finite for every number of time steps exactly when the coupling is at most 1/2.")
  (grade := special_case "1+1 dimensions, sums over cylinders")
  (axioms := [])
  (not_verified := "Higher dimensions, topology change, and the continuum limit of the propagator.")

headline_scope PhysProof.Chronology.isHomeomorph_of_chronology_iso_minkowski_open
  (pillar := "gravity-holography")
  (source := "Kronheimer & Penrose (1967), Malament (1977): a bijection between open regions of \
    Minkowski space that keeps the chronological order both ways is a homeomorphism.")
  (grade := special_case "open regions of flat 4D spacetime")
  (axioms := [])
  (not_verified := "Curved distinguishing spacetimes, and the conformal part, which is a separate \
    headline.")

headline_scope PhysProof.NullCone.chronology_iff_conformal
  (pillar := "gravity-holography")
  (source := "Hawking, King & McCarthy (1976), Malament (1977): C1 diffeomorphisms of strongly \
    causal Lorentzian metrics keep chronology exactly when conformal and compatible with time \
    orientation.")
  (grade := special_case "one chart, C1 maps, strong causality assumed")
  (axioms := [])
  (not_verified := "Differentiability is assumed, not derived; manifolds with several charts; \
    distinguishing instead of strongly causal.")

headline_scope PhysProof.LCQFT.dense_same_order_unique_poincare_minkowski_of_diamond_density
  (pillar := "gravity-holography")
  (source := "Zeeman (1964) applied to dense point families: in flat 4D the same order and the \
    same density in one diamond fix the family up to a unique Poincare map.")
  (grade := special_case "flat 4D and dense families; no causal set")
  (axioms := [])
  (not_verified := "The Hauptvermutung for causal sets: locally finite sets, finite density, \
    approximate embeddings, curved spacetimes.")

headline_scope PhysProof.Pregeometry.ModifiedDispersion.four_to_two_reduction_cubic_anisotropic_dispersion
  (pillar := "gravity-holography")
  (source := "Horava (2009): for a flat-space heat kernel with an added sixth power of momentum, \
    the spectral dimension is 4 at large and 2 at small scales.")
  (grade := toy_model "dispersion relation put in by hand, flat space")
  (axioms := [])
  (not_verified := "That gravity has this dispersion relation; any derivation from causal sets, \
    triangulations or a field theory.")

headline_scope PhysProof.Pregeometry.ThreeLayer.threeLayer_entropy_linear_term
  (pillar := "gravity-holography")
  (source := "Kleitman & Rothschild (1975): log2 of the number of full three-layer orders on n \
    labelled points is n^2/4 + 3n/2 + o(n).")
  (grade := clauses "three-layer orders only")
  (axioms := [])
  (not_verified := "That almost all partial orders have three layers, so nothing on the 3n/2 term \
    for all orders.")

headline_scope PhysProof.Pregeometry.ThreeLayer.productOrder_fraction_tendsto_zero
  (pillar := "gravity-holography")
  (source := "For each fixed d, the fraction of labelled partial orders on n points that embed in \
    R^d with the product order tends to zero.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.Gravity.CovariantEntropyBound.classical_covariant_entropy_bound_of_FMW_flux_condition
  (pillar := "gravity-holography")
  (source := "Flanagan, Marolf & Wald (2000), first theorem: under their entropy flux condition \
    the entropy on a light-sheet is at most (A - A')/4G.")
  (grade := clauses "classical, flux condition assumed, functions on rays")
  (axioms := [])
  (not_verified := "The flux condition is an assumption; no spacetime manifold; no quantum matter.")

headline_scope PhysProof.LatticeFreeField.siteCorrelation_symmetry_recovery_free_field
  (pillar := "qft-gauge-geometry")
  (source := "Free lattice scalar field of mass m > 0: the change of its n-point functions under \
    any Euclidean motion of the test functions tends to zero with the lattice spacing.")
  (grade := special_case "free massive field, products of test functions")
  (axioms := [])
  (not_verified := "Interacting fields, a measure on fields, and the step to the Poincare group.")

headline_scope PhysProof.Constructive.LatticeContinuum.continuum_limit_euclidean_of_pythagorean_rotation
  (pillar := "qft-gauge-geometry")
  (source := "If a uniformly bounded, hypercubic invariant lattice family converges and recovers \
    the rotation with cosine 3/5 at a rate that tends to zero, its limit is Euclidean invariant.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Metatheory.VerifiedInference.checkConstant_sound
  (pillar := "compute-info-silicon")
  (source := "Carneiro (2024), Lean4Lean typing judgement: a constant accepted by this \
    fuel-bounded checker has a type that is itself well typed.")
  (grade := clauses "sound, not complete; no definitions or recursors")
  (axioms := [])
  (not_verified := "Completeness, unfolding of definitions, recursors, quotients and let-values; \
    the full Lean kernel.")

headline_scope PhysProof.DynkinRootSystems.exists_rootSystem_of_dynkinType
  (pillar := "qft-gauge-geometry")
  (source := "Humphreys (1972), ch. III: for every Dynkin type there is an irreducible root \
    system with its rank and dim minus rank roots.")
  (grade := clauses "existence with right rank and size")
  (axioms := [])
  (not_verified := "That the root system has the named type (B and C read alike), uniqueness, Lie \
    groups, the classification.")

headline_scope PhysProof.ReflPos.TimeTranslationDomain.hamiltonian_isSelfAdjoint
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder & Schrader (1973), Klein & Landau (1981): symmetric continuous time \
    shifts on a dense subspace of the reflection-positive space have a self-adjoint generator.")
  (grade := clauses "real two-point level, chosen dense subspace")
  (axioms := [])
  (not_verified := "The full many-point theory, independence of the subspace, and that a given \
    measure has such a subspace.")

headline_scope PhysProof.WightmanStrongLocalNet.free_fieldHKTheory_clustering
  (pillar := "qft-gauge-geometry")
  (source := "Haag (1996): the free scalar field of mass m > 0 generates a local net whose vacuum \
    correlations fall off at rate 2 pi m in the library's momentum units.")
  (grade := special_case "free scalar field of mass m > 0")
  (axioms := [])
  (not_verified := "Interacting fields: strong commutation at spacelike separation is proved for \
    the free field only.")

headline_scope PhysProof.TwoDimensionalLatticeGauge.wilson_action_area_law
  (pillar := "qft-gauge-geometry")
  (source := "Gross & Witten (1980), Wilson (1974): on a finite 2D lattice with Wilson action at \
    any beta > 0, rectangular loops decay exactly as exp(-tension * area) with positive tension.")
  (grade := special_case "two dimensions, finite lattice, free boundary")
  (axioms := [])
  (not_verified := "Four dimensions, the continuum limit, a mass gap, and the Millennium problem.")

headline_scope PhysProof.RiemannHypothesis.CircularEnsemble.cue_pairCorrelation_limit
  (pillar := "number-theory-zeta")
  (source := "Dyson (1962): the pair correlation of the circular ensemble with beta = 2 tends to \
    1 - (sin(pi u)/(pi u))^2.")
  (grade := clauses "from the Dyson density; matrices, not zeta zeros")
  (axioms := [])
  (not_verified := "Any statement on zeros of zeta (Montgomery 1973 is a conjecture), and that \
    the density comes from Haar measure on U(N).")

headline_scope PhysProof.RiemannHypothesis.PrimeSideTrace.hasSum_primeTerm_truncatedPower
  (pillar := "number-theory-zeta")
  (source := "Connes (1999), prime side only: Haar integrals over the non-units of Q_p, summed \
    over primes for a truncated power, give -zeta'/zeta(s) for Re s > 1.")
  (grade := special_case "prime places without units, Re s > 1")
  (axioms := [])
  (not_verified := "Principal values at units, the real place, the operator trace, positivity, \
    and any statement on zeros.")

headline_scope PhysProof.Pregeometry.TwoDimensionalSpinfoam.CellularSurface.partitionFunction_eq_riemannZeta_genus
  (pillar := "gravity-holography")
  (source := "Witten (1991): the SU(2) BF state sum on a closed surface of genus g >= 2 is \
    zeta(2g - 2).")
  (grade := special_case "two dimensions, SU(2) BF weights")
  (axioms := [])
  (not_verified := "Four dimensions, gravity, and genus 0 and 1, where the sum diverges.")

headline_scope PhysProof.Pregeometry.EuclideanEPRL.weak_simplicity_iff
  (pillar := "gravity-holography")
  (source := "Engle, Livine, Pereira & Rovelli (2008): between top-spin states K = gamma L holds \
    exactly when 2 j+- = (1 +- gamma) j.")
  (grade := clauses "one face, kinematics, Euclidean, abs(gamma) <= 1")
  (axioms := [])
  (not_verified := "Intertwiners, the vertex amplitude, gamma > 1, and the Lorentzian model.")

headline_scope PhysProof.Pregeometry.ReggeSurface.regge_gauss_bonnet
  (pillar := "gravity-holography")
  (source := "Regge (1961): on a closed triangulated surface the deficit angles add up to 2 pi \
    times the Euler characteristic, for all edge lengths.")
  (grade := special_case "closed triangulated surfaces")
  (axioms := [])
  (not_verified := "Dimension three and higher, and convergence of curvature on general surfaces.")

headline_scope PhysProof.Pregeometry.ReggeHolonomy.abs_meshBivectorAction_sub_reggeAction_le
  (pillar := "gravity-holography")
  (source := "Regge (1961): the action from hinge holonomies differs from Regge's by at most the \
    sum of area times deficit angle cubed over 6.")
  (grade := clauses "Euclidean, planes chosen freely, no continuum limit")
  (axioms := [])
  (not_verified := "That the rotation planes come from the mesh, the quantum theory, and a \
    continuum limit.")

headline_scope PhysProof.Pregeometry.barrettCrane10j_eq_sign_mul_integral
  (pillar := "gravity-holography")
  (source := "Barrett (1998): the 10j symbol defined by the signed 15j sum is (-1)^(sum of the \
    ten doubled spins) times Barrett's integral over five copies of SU(2).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.InformationTheory.integer_code_achieves_entropy_iff_dyadic
  (pillar := "quantum-info")
  (source := "Cover & Thomas (2006), ch. 5: whole-bit code lengths that satisfy Kraft's \
    inequality reach the entropy exactly when every probability is a power of 1/2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.RandomSAT.three_sat_unsat_above_first_moment_partial
  (pillar := "compute-info-silicon")
  (source := "Franco & Paull (1983): random 3-SAT with more than log 2 / log(8/7) = 5.19 clauses \
    per variable is unsatisfiable with probability tending to 1.")
  (grade := clauses "upper bound only, not sharp")
  (axioms := [])
  (not_verified := "The existence and value of the satisfiability threshold (near 4.27).")

headline_scope PhysProof.WheelerDeWitt.NoBoundary.noBoundary_saddle_treeLevel
  (pillar := "gravity-holography")
  (source := "Hartle & Hawking (1983): the round cap is the only smooth solution, with action -3 \
    pi/(G Lambda), and its weight squared is exp(area/4G).")
  (grade := toy_model "closed FRW with a cosmological constant, tree level")
  (axioms := [])
  (not_verified := "That the gravitational path integral exists, that its contour picks this \
    saddle, and matter fields.")

headline_scope PhysProof.Pregeometry.ConformallyFlatDiamond.expected_tipDAlembertian_tendsto_conformallyFlat2d
  (pillar := "gravity-holography")
  (source := "Benincasa & Dowker (2010): on a conformally flat 1+1D diamond the mean 2D operator \
    over Poisson sprinklings tends at the future tip to box(phi) - R phi / 2.")
  (grade := special_case "conformally flat 1+1D, mean at the future tip")
  (axioms := [])
  (not_verified := "Higher dimensions, general metrics, the action, and fluctuations of single \
    causal sets around the mean.")

headline_scope PhysProof.LCQFT.FreeScalar.Minkowski2.potential_timeSlice
  (pillar := "qft-gauge-geometry")
  (source := "Brunetti, Fredenhagen & Verch (2003): the free field with mass and curvature \
    coupling on conformally flat 1+1D regions meets the time-slice axiom (a Cauchy surface fixes \
    the algebra).")
  (grade := special_case "free field, conformally flat 1+1D regions")
  (axioms := [])
  (not_verified := "All globally hyperbolic spacetimes (cylinders, higher dimension), states, and \
    interacting fields.")
headline_scope PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order
  (pillar := "gravity-holography")
  (source := "Kleitman-Rothschild (1970, 1975): the number P_n of labeled partial orders on n elements \
    satisfies log2(P_n) / n^2 -> 1/4 as n -> infinity.")
  (grade := clauses "leading-order log2 P_n = n^2/4 + o(n^2)")
  (axioms := [])
  (not_verified := "Refined 3n/2 + O(log n) term, 3-layer poset dominance, non-T0 topologies/preorders, \
    unlabeled posets, and polynomial o(n^2) rate.")

headline_scope PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order
  (pillar := "gravity-holography")
  (source := "Erdos-Kleitman-Rothschild (1976): the number T_n of labeled triangle-free simple graphs \
    on n vertices satisfies log2(T_n) / n^2 -> 1/4 as n -> infinity.")
  (grade := clauses "leading-order log2 T_n = n^2/4 + o(n^2)")
  (axioms := [])
  (not_verified := "Bipartite dominance (almost all triangle-free graphs are bipartite), general \
    K_r-free graphs (r >= 4), and explicit subquadratic error rate.")

headline_scope PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j
  (pillar := "qft-gauge-geometry")
  (source := "Racah (1942), Edmonds (1957), Varshalovich et al. (1988): native SU(2) unitary recoupling 6j equals Racah's explicit factorial formula for all half-integer spins.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.SU2Wigner6j.wigner6j_orthogonality_left
  (pillar := "qft-gauge-geometry")
  (source := "Edmonds (1957) Eq. (6.2.9) / DLMF 34.4.3: Wigner 6j row orthogonality assuming fixed-channel triangle admissibility.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
  (pillar := "qft-gauge-geometry")
  (source := "Biedenharn (1953), Elliott (1953), Edmonds (1957) Eq. (6.2.12) / DLMF 34.5.16: unconditional Biedenharn-Elliott pentagon identity for SU(2) Wigner 6j symbols.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
  (pillar := "qft-gauge-geometry")
  (source := "Bar-Ginoux-Pfaffle (2007, Ch. 4) / Slawny (1972): CCR Weyl C*-algebra functor sends injective symplectic maps to isometric C*-homomorphisms.")
  (grade := clauses "regular-rep C* closure, functoriality, locality")
  (axioms := [])
  (not_verified := "Slawny uniqueness theorem showing all nondegenerate CCR representations yield isomorphic C*-algebras.")

headline_scope PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
  (pillar := "qft-gauge-geometry")
  (source := "Brunetti-Fredenhagen-Verch (2003, Sec. 4.1) / Bar-Ginoux-Pfaffle (2007): Green-hyperbolic quantization functor satisfies Einstein causality.")
  (grade := clauses "bundled Green operators; abstract BFV functor")
  (axioms := [])
  (not_verified := "GreenHyperbolicSystem is abstract on GlobHypSpacetime (topology+causal order, P untied to metric); SmoothLocCovCStarQFT has no instance; no curved PDE.")

headline_scope PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
  (pillar := "qft-gauge-geometry")
  (source := "Brunetti-Fredenhagen-Verch (2003, Sec. 4.1) / Fewster-Verch (2015): 1+1D free massless scalar LCQFT satisfies unrestricted time-slice surjectivity.")
  (grade := special_case "1+1D flat Minkowski open causally convex regions")
  (axioms := [])
  (not_verified := "SmoothLocCovCStarQFT has no instance (concrete theory lives on Minkowski2Region with isometric embeddings); no curved PDE, 3+1D, or Hadamard states.")

headline_scope PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform
  (pillar := "gravity-holography")
  (source := "Baez (1998), Spin Foam Models, Class. Quantum Grav. 15:1827-1858, Defs. 1-4 and Remark 3: the collared boundary of a labelled 2-complex is a spin network with a gauge-invariant evaluation.")
  (grade := clauses "finite collared 2-graphs, matrix reps, Stokes collar")
  (axioms := [])
  (not_verified := "PL embeddings in R^n; compact Lie irreps; non-unitary full dual boundary; Baez Appendix B equivalence moves, associativity, and unit laws.")

headline_scope PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval
  (pillar := "gravity-holography")
  (source := "Baez (1998), Spin Foam Models, Class. Quantum Grav. 15:1827-1858, Appendix B: gluing two labelled spin foams along a matching boundary spin network preserves the outer source-boundary evaluation.")
  (grade := clauses "source eval invariance under BoundaryMatch gluing")
  (axioms := [])
  (not_verified := "Target eval (separate glue_target_eval), cylinder lifts, state-sum composition, Baez equivalence moves, gluing associativity, and unit laws.")

headline_scope PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval
  (pillar := "gravity-holography")
  (source := "Baez (1998), Spin Foam Models, Class. Quantum Grav. 15:1827-1858, Appendix B: lifting a finite spin network to a cylinder spin foam reproduces its evaluation on the source boundary.")
  (grade := clauses "source eval of cylinder lift on finite spin networks")
  (axioms := [])
  (not_verified := "Target eval (separate cylinderSpinFoam_target_eval), PL embeddings, Baez equivalence moves, and left/right cylinder identity laws under gluing.")

headline_scope PhysProof.Pregeometry.barrettCrane10j_perm
  (pillar := "gravity-holography")
  (source := "Barrett & Crane (1998), Christensen & Egan (2002): the Riemannian 10j symbol, defined by the signed 15j sum of squares, is S5-invariant.")
  (grade := clauses "10j defined by the signed 15j sum of squares")
  (axioms := [])
  (not_verified := "Lorentzian SL(2,C) amplitudes, multi-simplex partition functions, and large-spin Regge asymptotics.")

headline_scope PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit
  (pillar := "gravity-holography")
  (source := "Benincasa-Dowker (2010) / Benincasa-Dowker-Schmitzer (2011) / Buck-Dowker-Jubb-Surya (2015): exact mean 1 - exp(-rho V) -> 1 (and 2 with Glaser factor) of 2D BD action on Poisson-sprinkled diamonds.")
  (grade := special_case "flat 2D diamond Poisson mean -> 1 (Glaser -> 2)")
  (axioms := [])
  (not_verified := "Curved 2D or d>2 spacetimes, general non-diamond regions, variance/a.s. convergence, and smeared non-local damping.")

headline_scope PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox
  (pillar := "gravity-holography")
  (source := "Benincasa-Dowker (2010): mean of the 2D discrete causal-set d'Alembertian over Poisson sprinklings on any flat 2D diamond converges to (-d_t^2 + d_x^2) phi at the future tip.")
  (grade := special_case "flat 2D diamond mean B^(2) phi -> Box phi at tip")
  (axioms := [])
  (not_verified := "Curved 2D or d>2 spacetimes, fields not vanishing on the past null edges (except constants), and variance/a.s. convergence.")

headline_scope PhysProof.Quantum.ClassicalMediator.isSeparable_of_classical_mediator_same_universe
  (pillar := "quantum-info")
  (source := "Finite systems, separable and uncorrelated with a finite mediator, stay separable under steps on one system and the mediator, if it is exactly classical before each step.")
  (grade := clauses "finite, step by step, no direct coupling")
  (axioms := [])
  (not_verified := "That gravity acts through such a mediator (disputed since 2025), continuous time, infinite dimension, nearly classical mediators.")

headline_scope PhysProof.Gravity.NewtonianEntanglement.TwoPaths.state_isEntangled
  (pillar := "gravity-holography")
  (source := "Two masses, each on two paths with equal weight, under Newton's potential alone are entangled while 0 < t and rate * t < 2 pi.")
  (grade := clauses "direct Newton potential, masses held still")
  (axioms := [])
  (not_verified := "A gravitational field, motion, decoherence, or any measurement; the proposed experiment has not been done.")

headline_scope PhysProof.Gravity.NewtonianEntanglement.TwoPaths.fidelity_le_of_classical_mediator
  (pillar := "gravity-holography")
  (source := "States made through a finite classical mediator, and their limits, have fidelity at most (1 + |cos(rate t / 2)|) / 2 with the state from Newton's potential.")
  (grade := clauses "classical mediator, step by step")
  (axioms := [])
  (not_verified := "Classical models with direct coupling (these can entangle), and any measurement. For the proposed masses the cap is 0.994.")

headline_scope PhysProof.InformationTheory.PositionFromBits.meanSquareError_ge
  (pillar := "quantum-info")
  (source := "A deterministic classical record with M states fixes a uniform position on length L no better than L^2 / (12 M^2) in mean square.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Gravity.AreaLimitPositionNoise.areaLimited_allows_small_error
  (pillar := "gravity-holography")
  (source := "A record whose number of states obeys the area limit of a cube with side L can fix a position with mean square error at most L^2 / 3 * exp(-2 S), S = 6 L^2 / (4 l^2).")
  (grade := clauses "area limit put in as a number of states")
  (axioms := [])
  (not_verified := "The area limit itself, any noise in time. Coarser errors need cells and a readout blind inside a cell, which are extra assumptions.")

headline_scope PhysProof.Quantum.SpeedLimits.mandelstam_tamm_overlap
  (pillar := "quantum-info")
  (source := "For a Hermitian matrix H and unit vector psi: cos(dE t / hbar) <= |<psi|psi_t>| while dE t / hbar <= pi/2. See Ness et al. (2021) for a measurement.")
  (grade := special_case "finite dimension, constant H, pure state")
  (axioms := [])
  (not_verified := "Unbounded H as an operator, time-dependent H, open systems.")

headline_scope PhysProof.Quantum.SpeedLimits.orthogonal_time_bounds
  (pillar := "quantum-info")
  (source := "Reaching an orthogonal state takes at least pi hbar / (2 dE) and pi hbar / (2 (E - E0)). A two-level system reaches both. See Margolus and Levitin (1998).")
  (grade := special_case "finite dimension, constant H, pure state")
  (axioms := [])
  (not_verified := "Time-dependent H, open systems, and the bound for N mutually orthogonal states.")

headline_scope PhysProof.QuantumDarwinism.RecordCopiesDecoherence.norm_reduced_le_of_independent_records
  (pillar := "quantum-info")
  (source := "N records in the environment, independent given the pointer value, each wrong with probability <= eps <= 1/2: |rho_ij| <= sqrt(p_i p_j) (2 sqrt(eps (1 - eps)))^N.")
  (grade := clauses "finite system and environment, independent records")
  (axioms := [])
  (not_verified := "That environments make independent records, how fast, and any data. Dependent copies may add nothing.")

headline_scope PhysProof.CoordinateCurvature.contracted_bianchi
  (pillar := "gravity-holography")
  (source := "Contracted Bianchi identity: in coordinates, div Ric = (1/2) grad R for a smooth nondegenerate metric, any dimension and signature.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.CoordinateCurvature.raychaudhuri_equation
  (pillar := "gravity-holography")
  (source := "Raychaudhuri (1955): along a smooth geodesic field K, K(theta) = -tr((grad K)^2) - Ric(K, K), in coordinates, any dimension and signature.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_and_conservation
  (pillar := "gravity-holography")
  (source := "Jacobson (1995): on a connected 4D patch the field equation holds with some constant Lambda iff heat = T dS on every local horizon and the source is conserved.")
  (grade := clauses "horizon is one geodesic with Raychaudhuri's equation")
  (axioms := [])
  (not_verified := "Entropy = area / 4G, temperature hbar kappa / 2 pi and heat = T dS are put in. A horizon here is no surface of light rays. No quantum theory.")

headline_scope PhysProof.EinsteinFromClausius.einstein_equation_of_clausius_on_light_beams
  (pillar := "gravity-holography")
  (source := "Jacobson (1995): heat = T dS on one beam of null geodesics per null direction gives the 4D field equation, for a smooth, symmetric, conserved source.")
  (grade := clauses "one beam per null direction, conserved source")
  (axioms := [])
  (not_verified := "Entropy = area / 4G, the temperature, heat = T dS. Area is defined by A' = theta A. That such beams exist is PP-0543.")

headline_scope PhysProof.EntanglementFirstLaw.first_law_of_entanglement
  (pillar := "quantum-info")
  (source := "Blanco, Casini, Hung and Myers (2013): along any curve of states through a thermal state, the first-order change of entropy is beta times that of the mean energy.")
  (grade := special_case "finite dimension, thermal reference state")
  (axioms := [])
  (not_verified := "Quantum field theory, where the entropy of a region is infinite; any link to area or geometry.")

headline_scope PhysProof.ItFromBit.one_bit_does_not_fix_theory
  (pillar := "quantum-info")
  (source := "A bit, a qubit and a square state space each hold exactly one bit; the best chance to read one of two stored bits is 3/4, 1/2 + 1/(2 sqrt 2) and 1.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.ItFromBit.four_questions_beat_qubit
  (pillar := "quantum-info")
  (source := "Balls of dimension 4 or more hold exactly one bit, like a qubit, but read back a chosen one of four stored bits with chance 3/4; a qubit reaches at most 0.743.")
  (grade := clauses "0.743 is a bound, exact maximum open")
  (axioms := [])
  (not_verified := "The exact maximum for a qubit (best known 0.7414). Dimension 4 fits no theory with one system per number of levels and pairs read by parts.")

headline_scope PhysProof.ItFromBit.qubits_isGreatest
  (pillar := "quantum-info")
  (source := "Holevo (1973), certain readout only: N is the largest number of bits that can be stored in N qubits and all read back with certainty in one reading, without shared entanglement.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Pregeometry.PoissonSpatial.covariance_countIn_volume
  (pillar := "gravity-holography")
  (source := "Poisson sprinkling in a finite volume: the numbers of points in two measurable regions have covariance density * vol(A and B).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Pregeometry.CountingNoisePersistence.noise_persistence
  (pillar := "gravity-holography")
  (source := "Centred Gaussian pair with variances c/V1, c/V2 and covariance c/V2: P(|L1 - L2| <= eps |L2|) = (2/pi) arctan(eps / sqrt(V2/V1 - 1)), for every strength c.")
  (grade := clauses "Gaussian pair assumed, not from the counts")
  (axioms := [])
  (not_verified := "That the noise of a discrete spacetime is Gaussian, that it leaves the growth of the volume unchanged, and any link to dark energy.")

headline_scope PhysProof.Pregeometry.exists_pos_le_abs_gridPattern_of_seven
  (pillar := "gravity-holography")
  (source := "For seven sky directions, no three in a plane, there is a delta > 0 such that in every orientation of a cubic grid some direction has |n1 n2 n3| >= delta.")
  (grade := clauses "shift pattern put in by hand")
  (axioms := [])
  (not_verified := "That a grid shifts light this way (it holds for known quantum walks), a value of delta, and any telescope data.")

headline_scope PhysProof.Pregeometry.collinearDecayOpen_of_threshold
  (pillar := "gravity-holography")
  (source := "With energies shifted in proportion to momentum squared, a photon has energy to spare for an electron pair along its line if m^2 / (2x(1-x)) < (a - e x^2 - e'(1-x)^2) k^3.")
  (grade := clauses "energy balance only, no rates")
  (axioms := [])
  (not_verified := "Decay rates, exact conservation with sideways momentum, and whether nature has such shifts.")

headline_scope PhysProof.Pregeometry.adj_iff_isCorrelationNeighbour
  (pillar := "gravity-holography")
  (source := "If links are the strongest correlations, no link is weakest alone in a triangle and each step closer raises them, two sites are linked iff no third is more correlated with both.")
  (grade := clauses "three conditions on the correlation")
  (axioms := [])
  (not_verified := "That a physical state meets the three conditions, and the dimension of the network.")

headline_scope PhysProof.ItFromBit.LevelTheory.three_questions
  (pillar := "quantum-info")
  (source := "Masanes et al. (2014): if smallest systems are k-balls, pairs are read by their parts, local reversible motions join all pure states, and one motion correlates a pair, then k = 3.")
  (grade := clauses "balls, local reading, free turning and interaction assumed")
  (axioms := [])
  (not_verified := "That nature meets the conditions; that smallest systems are balls; that the pair is then quantum theory. Not new: Masanes et al. 2014.")

headline_scope PhysProof.QuantumInfo.PurificationHaagDuality.uhlmannProperty_iff_haagDuality
  (pillar := "quantum-info")
  (source := "van Luijk, Stottmeister, Wilming, PRL 136, 040203 (2026), arXiv:2509.12911, Theorem 2, for finite matrix *-algebras: the Uhlmann property holds iff Haag duality does")
  (grade := special_case "finite matrix *-algebras; exact unitary version too")
  (axioms := [])
  (not_verified := "Infinite dimensions (type II and III algebras, field theory); Uhlmann's fidelity formula for two different states; Haag duality of any physical system")

headline_scope PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff.oppenheim_matrix_schur_tradeoff
  (pillar := "quantum-info")
  (source := "Oppenheim, Sparaciari, Šoda, Weller-Davies, Nat. Commun. 14, 7910 (2023), arXiv:2203.01982, Eq. (23), for finitely many jumps and invertible D0: D1 D0⁻¹ D1† ≤ 2 D2")
  (grade := special_case "finitely many jumps, invertible D0, D2 = half 2nd moment")
  (axioms := [])
  (not_verified := "The time evolution; singular D0 with generalized inverse; the zero-jump part (Hamiltonian, normalization); continuous jumps; fields, gravity, experiments")

headline_scope PhysProof.Physics.QuantumGravity.QuadraticQCALIV.bcc_weyl_cos_odd_and_product_cos_even
  (pillar := "qft-gauge-geometry")
  (source := "D'Ariano and Perinotti, Phys. Rev. A 90, 062106 (2014), Eq. 29, for the first formula; the second is our own comparison formula")
  (grade := toy_model "two cosine formulas put in as definitions")
  (axioms := [])
  (not_verified := "That either formula belongs to light, that the grid's scale is the Planck energy, any delay of light, or any comparison with telescope data.")

headline_scope PhysProof.Pregeometry.CausalOrderFromBits.consistent_iff_pastFinite_order
  (pillar := "gravity-holography")
  (source := "Process functions after Baumeler and Wolf (2016); loops after Tselentis and Baumeler (2023), Theorem 5; the finite past for infinitely many events is our own addition")
  (grade := clauses "no loops, if all influences can be active at once")
  (axioms := [])
  (not_verified := "Given, not derived: events and who can influence whom. Not shown: that nature obeys the rule; quantum or random signals; that the order looks like a spacetime.")

headline_scope PhysProof.Antiparticles.ChargedTheory.oppositeCharge_of_noSignal_lowestEnergy_delivers
  (pillar := "qft-gauge-geometry")
  (source := "Feynman (1987) on why there must be antiparticles; the steps follow Hegerfeldt (1998) and Buchholz and Yngvason (1994)")
  (grade := clauses "no early signal, energy floor, charge delivered")
  (axioms := [])
  (not_verified := "That nature meets the conditions. The opposite state need not be one particle or have equal mass. Gravity and charges with a far-reaching field are left out.")

headline_scope PhysProof.Antiparticles.ChargedTheory.switched_devices_beat_light_of_no_oppositeCharge_lowestEnergy_delivery
  (pillar := "qft-gauge-geometry")
  (source := "Hegerfeldt (1998) and Buchholz and Yngvason (1994) on Fermi's problem of two atoms, here for two devices with two levels each")
  (grade := clauses "no opposite charge, energy floor, delivery; bounded, weak")
  (axioms := [])
  (not_verified := "Strong pulses, other starting levels, devices that stay switched on, how strong the early signal is, and full free Bose fields, whose operators are not bounded.")

headline_scope PhysProof.Antiparticles.FieldCharge.antiparticle_same_mass_of_finite_bose_fields
  (pillar := "qft-gauge-geometry")
  (source := "Jost (1957) and Streater and Wightman, Section 4-3, for the PCT theorem; equal masses are its usual consequence")
  (grade := special_case "finitely many Bose fields that carry the charge")
  (axioms := [])
  (not_verified := "Fermi fields, so not the electron. The opposite charge of the adjoint field is part of the set-up. Equal lifetimes, and charges that no field carries.")

headline_scope PhysProof.Pregeometry.ThreeRegions.exists_endlessLine_forall_dist_lt_of_threeRegionRule
  (pillar := "gravity-holography")
  (source := "Among trees only lines with short twigs meet the rule. Our own elementary count, possibly known before; comparing region sizes follows Cooperman (2014)")
  (grade := clauses "step at most half the radius")
  (axioms := [])
  (not_verified := "That space obeys the rule. Its planned test failed: two uneven 3D networks were rejected. Line and plane pass too: why there are three dimensions stays open.")

headline_scope PhysProof.ItFromBit.busch_born_rule
  (pillar := "quantum-info")
  (source := "Busch (2003): if the chance of an outcome depends on its effect alone and chances add up, one density matrix gives them all, as tr(ρE)")
  (grade := special_case "finite dimension")
  (axioms := [])
  (not_verified := "That nature's chances add up and depend on the effect alone: both are assumed. Systems with infinitely many levels are left out.")

headline_scope PhysProof.ItFromBit.gleason_born_rule
  (pillar := "quantum-info")
  (source := "Gleason (1957): if the chance of an outcome depends on its projection alone and chances of orthogonal ones add up, one density matrix gives them all, as tr(ρP)")
  (grade := special_case "finite dimension, at least 3")
  (axioms := [])
  (not_verified := "Both conditions are assumed, not derived. Infinite dimension is left out. With two levels the statement is false; the file has an example.")

headline_scope PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschild_solves_vacuum_einstein
  (pillar := "gravity-holography")
  (source := "Schwarzschild (1916): outside the radius r_s his metric solves Einstein's equation for empty space. The curvature is computed from the metric, in the usual coordinates")
  (grade := special_case "usual coordinates without their axis, outside r_s")
  (axioms := [])
  (not_verified := "That it is the only round solution (Birkhoff), and anything at or inside r_s. Light paths, orbits and gravitational waves are not derived from it here.")

headline_scope PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar.rindler_unruh_kms_temperature
  (pillar := "qft-gauge-geometry")
  (source := "Bisognano and Wichmann (1975) and Unruh (1976): to an observer with constant acceleration κ, the vacuum of a free field is in thermal equilibrium (KMS) at temperature ħκ/2π")
  (grade := special_case "free scalar field, mass above 0, flat 4D spacetime")
  (axioms := [])
  (not_verified := "Fields without mass or with interactions, curved spacetime, black holes, and any detector. No direct observation of the effect is generally accepted.")

headline_scope PhysProof.InformationThermodynamics.LandauerAssumptionRefutations.landauer_three_assumptions_pairwise_sharp
  (pillar := "quantum-info")
  (source := "Reeb and Wolf (2014): each of the three Landauer assumptions is needed; dropping any one allows the heat bound to fail while all three together enforce it")
  (grade := special_case "two-qubit system and bath, β > 0")
  (axioms := [])
  (not_verified := "General finite- or infinite-dimensional baths, non-Markovian dynamics, and physical realizations of the counterexample channels.")

headline_scope PhysProof.ItFromBit.levelTheory_ball_isomorphic_to_qubit_mState
  (pillar := "quantum-info")
  (source := "Masanes et al. (2014): under L25 pair-motion and interaction axioms, a two-level ball system has k = 3 and is affinely isomorphic to qubit density matrices and effects")
  (grade := clauses "L25 pair axioms, two-level ball system only")
  (axioms := [])
  (not_verified := "Higher-dimensional systems N ≥ 3, composite quantum tensor structure, and why physical systems obey the L25 pair-motion axioms.")

headline_scope PhysProof.ItFromBit.busch_sigma_additive_iff_traceClass_density
  (pillar := "quantum-info")
  (source := "Busch (2003): on a separable complex Hilbert space, an effect measure is countably additive iff it is given by tr(ρE) for a positive trace-class density operator ρ")
  (grade := special_case "separable complex Hilbert space (HilbertBasis ℕ)")
  (axioms := [])
  (not_verified := "Non-separable Hilbert spaces and projection-only measures (Gleason). The file also builds a finitely additive singular measure with no density operator.")

headline_scope PhysProof.ItFromBit.hardy_l25_uniquely_forces_N_sq
  (pillar := "quantum-info")
  (source := "Hardy (2001) and Masanes et al. (2014): comparing state dimensions with composite size N_A·N_B, local tomography plus L25 force K(N) = N² for all N ≥ 1")
  (grade := clauses "dimension count assuming composite size N_A·N_B")
  (axioms := [])
  (not_verified := "Compares dimensions only and takes composite size N_A·N_B; does not derive complex density matrices or full quantum theory for N ≥ 3.")

headline_scope PhysProof.ItFromBit.tensor_no_cloning_isometry
  (pillar := "quantum-info")
  (source := "Wootters and Zurek (1982): no linear isometry on a complex Hilbert tensor product H ⊗ H can clone two non-orthogonal, non-collinear unit vectors")
  (grade := special_case "pure-state cloning via isometry on H ⊗ H")
  (axioms := [])
  (not_verified := "Mixed-state no-broadcasting in infinite dimensions; finite-dimensional MState and ancilla versions are proved separately in the same file.")

headline_scope PhysProof.Pregeometry.AlexandrovZeeman.alexandrov_zeeman_chronological
  (pillar := "gravity-holography")
  (source := "Zeeman (1964) and Alexandrov (1967): any bijection of Minkowski space (d ≥ 3) preserving chronological order is an orthochronous affine Lorentz map with positive scale")
  (grade := special_case "flat Minkowski space ℝ^d, d ≥ 3")
  (axioms := [])
  (not_verified := "General curved Lorentzian manifolds (the file covers flat Minkowski space and conformally flat metrics with global scale Ω > 0, not general curved metrics).")

headline_scope PhysProof.Pregeometry.CurvedVolumeMetricRecovery.curved_null_cone_lorentzian_measure_isometry
  (pillar := "gravity-holography")
  (source := "Hawking, King and McCarthy (1976) and Malament (1977): a C¹ map preserving null cones and Lorentzian volume on an open patch (d ≥ 3) is a local isometry")
  (grade := clauses "C¹ injective map on open coordinate patch, d ≥ 3")
  (axioms := [])
  (not_verified := "Non-smooth maps on general curved metrics (no-smoothness theorem in file is for conformally flat metrics only) and global manifold structure.")

headline_scope PhysProof.MyrheimMeyer4DSprinkling.ae_dimension_consistency_4D
  (pillar := "gravity-holography")
  (source := "Myrheim (1978) and Meyer (1988): for independent uniform points in a 4D Minkowski diamond, the share of causally related pairs tends almost surely to 1/10 (1/20 of ordered pairs), so dimension 4")
  (grade := special_case "4D Minkowski diamond, uniform placementLaw")
  (axioms := [])
  (not_verified := "Proved for independent uniform points (placementLaw, fixed n), not for Poisson sprinklings, curved spacetimes, or dimensions d ≠ 4.")

headline_scope PhysProof.Pregeometry.QuantumCausalOrder.quantum_vs_classical_two_party_causal_order
  (pillar := "quantum-info")
  (source := "Oreshkov, Costa and Brukner (2012): causally separable two-qubit process matrices satisfy p_succ ≤ 3/4, while the OCB process matrix achieves (1 + 1/√2)/2 > 3/4")
  (grade := special_case "qubit labs (Fin 2 × Fin 2), process matrices")
  (axioms := [])
  (not_verified := "Qubit labs only (LocalSpace = Fin 2 × Fin 2), not general finite-dimensional systems; inside the process-matrix formalism, no physical realization claimed.")

headline_scope PhysProof.Pregeometry.SmearedCausalSetDAlembertian.smearedDAlembertian2d_tendsto_in_prob_minkowskiBox
  (pillar := "gravity-holography")
  (source := "Sorkin (2007) and Benincasa and Dowker (2010): Sorkin's nonlocally smeared 2D causal-set d'Alembertian converges in probability to □φ at the tip of a 2D Minkowski diamond")
  (grade := special_case "flat 2D Minkowski diamond, C² field, 0 < α < 1/6")
  (axioms := [])
  (not_verified := "Flat 2D Minkowski diamond only (no curvature term, no 4D smeared variance bound, and almost-sure convergence along arbitrary density sequences is not proved).")

headline_scope PhysProof.Pregeometry.TwoLayerSuppression.real_weight_dense_suppression_4d
  (pillar := "gravity-holography")
  (source := "Own result on the Benincasa-Dowker (2010) action: under real weights exp(+βS_BD) with β > √6 log 2/(16δ), dense two-layer orders are exponentially suppressed relative to sparse ones")
  (grade := clauses "real weights exp(+βS), dense vs sparse 2-layer")
  (axioms := [])
  (not_verified := "Real weights exp(+βS) only, not Loomis-Carlip's oscillating exp(iS/ħ) path integral; 3-layer hourglass orders stay unsuppressed under real weights too.")

headline_scope PhysProof.QuantumDarwinism.SpinEnvironmentDecoherence.quantum_darwinism_asymptotic_plateau_and_redundancy
  (pillar := "quantum-info")
  (source := "Zurek (2009) and Zwolak, Riedel and Zurek (2014): in a unitary spin-star model with |cos(g₀t)| < 1, fragment mutual information approaches the H(p) plateau with linear redundancy N/m")
  (grade := special_case "central qubit, uniform non-interacting spin star")
  (axioms := [])
  (not_verified := "Pure-dephasing central qubit with non-interacting spin bath only; excludes intra-bath coupling, thermal baths, and non-commuting Hamiltonians.")

headline_scope PhysProof.Physics.Gravity.BirkhoffTheorem.birkhoff_theorem_of_einstein_vacuum
  (pillar := "gravity-holography")
  (source := "Jebsen (1921) and Birkhoff (1923): a smooth spherically symmetric vacuum metric on a coordinate box in areal-radius coordinates with 1 - 2M/r > 0 is locally Schwarzschild")
  (grade := special_case "local areal-radius box, 1 - 2M/r > 0")
  (axioms := [])
  (not_verified := "Local areal-radius coordinates with 1 - 2M/r > 0 only; excludes r = 2M, interior r < 2M, degenerate areal radius, and global maximal extensions.")

headline_scope PhysProof.ChargedAndDeSitterBlackHoles.reissnerNordstrom_einstein_maxwell
  (pillar := "gravity-holography")
  (source := "Reissner (1916) and Kottler (1918): the 4D Reissner-Nordström metric and radial electric field solve Einstein-Maxwell equations; file also verifies Schwarzschild-de Sitter")
  (grade := special_case "4D electrovacuum outside horizons, sin θ ≠ 0")
  (axioms := [])
  (not_verified := "Exterior coordinate chart away from horizons and polar axis; uniqueness, global causal structure, and dynamical perturbations are not proved here.")

headline_scope PhysProof.CurvedFieldConservation.scalarStressEnergy_conserved_on_shell
  (pillar := "gravity-holography")
  (source := "Covariant conservation: on any smooth coordinate patch with metric g, a classical scalar field solving □_g φ = V'(φ) has identically conserved stress-energy ∇^a T_ab = 0")
  (grade := special_case "smooth classical scalar field on coordinate patch")
  (axioms := [])
  (not_verified := "Classical smooth scalar fields on one coordinate patch only; excludes quantum stress-energy tensors, gauge or spinor fields, and global manifolds.")

headline_scope PhysProof.CurvedNullToTensor.curved_einstein_equation_of_null_and_conservation
  (pillar := "gravity-holography")
  (source := "Jacobson (1995): on a connected patch with Lorentzian metric g, if Ric(k,k) = c T(k,k) for all null k and ∇^a T_ab = 0, then G + Λg = cT for a constant Λ")
  (grade := clauses "connected coordinate patch, smooth Lorentzian g")
  (axioms := [])
  (not_verified := "Takes the null equation and local conservation ∇T = 0 as hypotheses on one coordinate patch; does not derive either from quantum fields or thermodynamics.")

headline_scope PhysProof.Gravity.GravitationalEntanglementLimits.bmv_assumption_boundary_locc_vs_direct
  (pillar := "gravity-holography")
  (source := "Bose et al. (2017) and Marletto and Vedral (2017): separable/LOCC channels keep the two-qubit BMV state separable with CHSH ≤ 2, while a direct bilinear unitary entangles it")
  (grade := clauses "two-qubit BMV phase model, direct coupling by hand")
  (axioms := [])
  (not_verified := "Entangling step is a direct coupling put in by hand; separates classical mediators from that coupling and does not show gravity is quantum.")

headline_scope PhysProof.Gravity.HolographicInterferometerNoise.interferometer_refutes_blind_cell_boxcar_model
  (pillar := "gravity-holography")
  (source := "Own noise model, for the kind of interferometer in Chou et al. (2017): blind-cell variance with boxcar autocorrelation gives a sinc² noise floor, so a smaller measured value contradicts the model")
  (grade := clauses "boxcar noise model and assumed measured bound")
  (axioms := [])
  (not_verified := "Holds only for the boxcar noise model and an assumed measured value; no experiment's number is in the file, and area-limited storage alone forces no noise.")

headline_scope PhysProof.Physics.Gravity.KerrGeodesics.penrose_process_energy_extraction
  (pillar := "gravity-holography")
  (source := "Penrose (1969): at any point in the equatorial Kerr ergosphere (r_+ < r < 2M), a timelike four-momentum can split into one negative-energy and one higher-energy timelike momentum")
  (grade := special_case "equatorial Kerr ergosphere, single-point split")
  (axioms := [])
  (not_verified := "Equatorial only; Penrose process is a split at one point, with no claim or proof that the outgoing fragment escapes to infinity.")

headline_scope PhysProof.KerrNewmanMechanics.kerrNewman_first_law
  (pillar := "gravity-holography")
  (source := "Bardeen, Carter and Hawking (1973) and Christodoulou and Ruffini (1971): along any differentiable family of admissible Kerr-Newman parameters, dM = (κ/8π)dA + Ω_H dJ + Φ_H dQ")
  (grade := special_case "admissible Kerr-Newman parameter family")
  (axioms := [])
  (not_verified := "Algebraic differential identity on the Kerr-Newman parameter formulas; does not derive the metric, dynamical area law, or quantum Hawking radiation.")

headline_scope PhysProof.Physics.Gravity.KerrVacuum.kerr_vacuum_einstein
  (pillar := "gravity-holography")
  (source := "Kerr (1963): the 4D rotating Kerr metric in Boyer-Lindquist coordinates satisfies Ric = 0, R = 0, and G = 0 away from the horizons, ring singularity, and polar axis")
  (grade := special_case "Boyer-Lindquist chart away from Δ=0, Σ=0, axis")
  (axioms := [])
  (not_verified := "Coordinate chart outside Δ = 0, Σ = 0, and sin θ = 0 only; no uniqueness theorem, no global analytic extension, and no stability analysis.")

headline_scope PhysProof.LinearizedGravitationalWaves.linearized_gw_speed_of_light
  (pillar := "gravity-holography")
  (source := "Einstein (1916): a plus-polarized plane wave on flat 4D space is in harmonic gauge at any speed v; where its profile bends, the linearized vacuum Einstein equation (xx part) holds only for |v| = 1")
  (grade := special_case "TT plane-wave perturbation around flat 4D space")
  (axioms := [])
  (not_verified := "First-order linearization of one plane-wave ansatz around flat space; excludes nonlinear GR waves, curved backgrounds, sources, and quadrupole energy flux.")

headline_scope PhysProof.Physics.Gravity.RaychaudhuriFocusing.hawking_area_nondecrease
  (pillar := "gravity-holography")
  (source := "Raychaudhuri (1955) and Hawking (1971): a future-complete solution of the scalar null Raychaudhuri ODE with Ric(k,k) ≥ 0 has θ ≥ 0 and nondecreasing cross-sectional area A")
  (grade := clauses "scalar Raychaudhuri ODE along one generator")
  (axioms := [])
  (not_verified := "Scalar Raychaudhuri equation along a single generator only; not a spacetime singularity theorem or Hawking's global event-horizon area theorem.")

headline_scope PhysProof.Physics.Gravity.SchwarzschildGeodesics.ppn_gamma_and_beta_eq_one_from_geodesics
  (pillar := "gravity-holography")
  (source := "Schwarzschild (1916): matching leading-order equatorial light deflection and perihelion advance of Schwarzschild geodesics uniquely fixes PPN parameters γ = 1 and β = 1")
  (grade := special_case "equatorial Schwarzschild null and bound orbits")
  (axioms := [])
  (not_verified := "Equatorial geodesics only; full deflection strictly exceeds twice Newtonian for r₀ ≥ 6M (twice only to first order). No experimental data in file.")

headline_scope PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy.modular_casini_bekenstein_and_first_law
  (pillar := "qft-gauge-geometry")
  (source := "Casini (2008) and Blanco et al. (2013): assuming S_rel = ΔK - ΔS is finite along a faithful-state family with matching reference state, ΔS ≤ ΔK and δS = δK at first order")
  (grade := clauses "assumes finite S_rel = ΔK - ΔS (hrel)")
  (axioms := [])
  (not_verified := "Conditional general first law: S_rel = ΔK - ΔS (hrel) and finiteness (hfin) are assumed, kept separate from the unconditional coherent-state formula.")

headline_scope PhysProof.Physics.QFT.Axioms.UnruhDeWittDetector.unruh_detector_4d_massless_equilibration
  (pillar := "qft-gauge-geometry")
  (source := "Unruh (1976): for the given 4D massless Rindler correlation function and two-level rate equation (hode), an accelerated detector equilibrates exponentially to temperature a/(2π)")
  (grade := clauses "given massless correlation function and rate ODE")
  (axioms := [])
  (not_verified := "Rate equation (hode) is a hypothesis and rindlerWightman is a given function, not derived from a field in the library; excludes massive/interacting fields.")

headline_scope PhysProof.Physics.QFT.FreeField.VacuumBellViolation.summers_werner_wedge_bell_supremum_eq_tsirelson
  (pillar := "qft-gauge-geometry")
  (source := "Summers and Werner (1987): for the 4D massive free scalar field, the supremum of vacuum CHSH correlations between right and left Rindler wedge algebras equals 2√2")
  (grade := special_case "4D massive free scalar field, complementary wedges")
  (axioms := [])
  (not_verified := "Massive free scalar field in flat 4D Minkowski space and complementary Rindler wedges only; excludes massless, interacting, or curved-spacetime fields.")

headline_scope PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy.wedge_coherent_arakiRelativeEntropy
  (pillar := "qft-gauge-geometry")
  (source := "Araki (1975) and Bisognano and Wichmann (1975): unconditionally, the Araki relative entropy of a Rindler-wedge coherent state vs vacuum equals its finite boost modular energy")
  (grade := special_case "4D massive free scalar, wedge coherent states")
  (axioms := [])
  (not_verified := "Unconditional coherent-state formula only (distinct from conditional general first law assuming hrel); massive free scalar field on flat 4D wedge only.")

headline_scope PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy.shifted_wedge_cut_coherent_arakiRelativeEntropy
  (pillar := "qft-gauge-geometry")
  (source := "Longo (2019), Ciolli, Longo and Ruzzi (2020): the relative entropy of a coherent wave to the vacuum is its boost energy in the half-space, also if the wave crosses the edge")
  (grade := special_case "free scalar field, mass > 0, flat 4D, coherent states")
  (axioms := [])
  (not_verified := "Interacting or massless fields, curved spacetime, states that are not coherent, and the entropy of the vacuum itself.")

headline_scope PhysProof.CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_iff_linearized_einstein
  (pillar := "gravity-holography")
  (source := "After Jacobson (1995), Dorau and Much (2026): on every wedge the second changes of relative entropy and of area/4G cancel exactly if Einstein’s linear equation holds")
  (grade := special_case "weak gravity on flat 4D, free scalar field, coherent")
  (axioms := [])
  (not_verified := "That area counts as entropy, 1/4G, and why changes should cancel. Area changes are summed locally; total area may diverge. The wave ignores the metric change.")

headline_scope PhysProof.Pregeometry.CurvedDiamondMeanAction2D.expected_benincasaDowkerAction_two_tendsto_near
  (pillar := "gravity-holography")
  (source := "Benincasa, Dowker and Schmitzer (2011), curved case: the mean action of random points in a 2D diamond tends to 1 plus a quarter of the total curvature")
  (grade := special_case "any 2D diamond, smooth factor, mean over random points")
  (axioms := [])
  (not_verified := "Single samples, which vary, and 4D. In 2D the total curvature depends on the four corners only, so it contains no gravity.")

headline_scope PhysProof.EntropyAreaControls.wald_entropy_shift_pointwise_and_equiv
  (pillar := "gravity-holography")
  (source := "After Wald (1993), Jacobson (1995): with the improved energy tensor, entropy and area balance exactly if Einstein’s linear equation holds, once area/4G gets Wald’s extra term")
  (grade := special_case "weak gravity on flat 4D, free scalar field, coherent")
  (axioms := [])
  (not_verified := "Which energy tensor is right, that area with this term counts as entropy, and 1/4G. The wave ignores the metric change.")

headline_scope PhysProof.QuantumGravity.Extremal5DBlackHoleCounting.microstate_matches_5D_horizonArea_div_fourG5
  (pillar := "gravity-holography")
  (source := "Strominger and Vafa (1996): for one kind of black hole in 5D, the logarithm of the number of string states divided by area/4G tends to 1 for large momentum N")
  (grade := special_case "one kind of extremal 5D black hole, momentum N → ∞")
  (axioms := [])
  (not_verified := "The counting formula and the radii for given charges are taken from string theory. Whether nature has such black holes, and all other black holes.")

headline_scope PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor.normalOrderedStressAvg_eq_classicalWaveStressEnergy
  (pillar := "qft-gauge-geometry")
  (source := "Textbook normal ordering: in a coherent state the mean of the quantum energy tensor is the energy tensor of the classical wave, at every point")
  (grade := special_case "free scalar field, mass > 0, flat 4D, coherent states")
  (axioms := [])
  (not_verified := "Other states: for sums of coherent states the mean energy density can be negative. Interacting fields and curved spacetime.")

headline_scope PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge.gapped_free_fermion_box_area_law_uniform_vonNeumann
  (pillar := "many-body-condensed")
  (source := "Peschel (2003), Wolf (2006): with a gap, the entropy of a part of a box lattice of free fermions is at most a constant times its boundary, for every lattice size")
  (grade := special_case "free hopping on finite box lattices, finite range, a gap")
  (axioms := [])
  (not_verified := "Interacting particles and infinite lattices. The constant depends on the model and is not 1/4. Without a gap the bound fails in one dimension.")

headline_scope PhysProof.ItFromBit.closure_ntable_eq_relabeled_nQubitTables
  (pillar := "quantum-info")
  (source := "De la Torre et al. (2012): n 3-balls read by parts, with all local turns, where every two interact, have the states of n qubits, up to closure and mirroring parts")
  (grade := clauses "n 3-balls read by parts, all turns, each pair interacts")
  (axioms := [])
  (not_verified := "Systems with more than two levels, and why nature obeys the conditions. One is: given answers on the other parts, a part is in a ball state.")

headline_scope PhysProof.EntropyToGravityEndToEndChain.coherent_balance_end_to_end_chain
  (pillar := "gravity-holography")
  (source := "After Jacobson (1995): if relative entropy and area/4G balance on every wedge, weak gravity obeys Einstein’s linear equation and the wave equation, with the wave as source")
  (grade := special_case "weak gravity, one free wave, three named assumptions")
  (axioms := [])
  (not_verified := "The balance, 1/4G, the flat background and the gauge are assumed. Newton’s law at rest starts from a balance for given matter, not from entropy.")

headline_scope PhysProof.ItFromBit.closure_table_eq_twoQubit_or_partialTranspose
  (pillar := "quantum-info")
  (source := "De la Torre et al. (2012), for pairs: two 3-balls read by parts, with all local turns and one interaction, have the states of two qubits or their mirror image, up to closure")
  (grade := clauses "two 3-balls, all pure-state turns, an interaction")
  (axioms := [])
  (not_verified := "More than two systems, and why nature obeys the conditions on the pair. The mirror image cannot be excluded with two systems alone.")

headline_scope PhysProof.ItFromBit.hermitian_order_bijection_iff_lorentz_affine
  (pillar := "quantum-info")
  (source := "Zeeman (1964), carried over: the one-to-one maps of 2×2 Hermitian matrices that keep their order both ways are Lorentz maps with a scale and a shift")
  (grade := special_case "2×2 Hermitian matrices")
  (axioms := [])
  (not_verified := "An identity of two orders. Why this cone should be the light cone of spacetime stays open; space and time are not derived.")

headline_scope PhysProof.Pregeometry.RandomOrderGeometryRecovery.random_order_table_law_eq_iff_lorentz_dilation_minkowski
  (pillar := "gravity-holography")
  (source := "A flat case of the question in Braun (2026): the chances of all finite order tables of random points fix the law of the points up to a Lorentz map, a scale and a shift")
  (grade := special_case "flat 4D, laws that reach every open set")
  (axioms := [])
  (not_verified := "Curved spacetime beyond a factor Ω, and what a single causal set fixes: the Hauptvermutung stays open. In 1+1 dimensions the statement is false.")

headline_scope PhysProof.Pregeometry.TwoLayerOscillatingSum.norm_twoLayerWeightSum_le_three_pow_of_norm_le_one
  (pillar := "gravity-holography")
  (source := "After Loomis and Carlip (2018), own bound: the oscillating sum over all labelled orders with at most two layers is at most 3^n, while their number is at least 2^⌊n²/4⌋")
  (grade := clauses "labelled orders with at most 2 layers, |1 + z| ≤ 1")
  (axioms := [])
  (not_verified := "Unlabelled orders, orders with more layers, and that orders like a spacetime win. The sum need not vanish.")

headline_scope PhysProof.Pregeometry.ThreeLayerOscillatingSum4D.norm_stdLayeredOscillatingSum4D_div_card_le
  (pillar := "gravity-holography")
  (source := "After Carlip, Carlip and Surya (2023), own bound: over orders on three fixed layers the 4D oscillating sum is small against their number, except at resonant couplings")
  (grade := clauses "three fixed layers, 4D Benincasa–Dowker action")
  (axioms := [])
  (not_verified := "Sums over all ways to form layers, and over all orders. Small against the number of orders is not the same as rare against spacetimes.")

headline_scope PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn_stationary_iff_einstein_eq_zero
  (pillar := "gravity-holography")
  (source := "Hilbert (1917): on one patch, in any dimension and signature, the integral of R√|det g| is stationary under compact changes of the metric exactly if G = 0")
  (grade := special_case "one coordinate patch, changes with compact support")
  (axioms := [])
  (not_verified := "Matter and boundary terms, whole manifolds, and any limit from the discrete action of causal sets.")

headline_scope PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness.wedge_kms_2pi_flow_iff_boost
  (pillar := "qft-gauge-geometry")
  (source := "Takesaki (1970), Bisognano and Wichmann (1975): of the unitary flows that keep the vacuum and the algebra of the wedge, only the boosts are thermal at 2π")
  (grade := special_case "free scalar field, mass > 0, flat 4D, one wedge")
  (axioms := [])
  (not_verified := "Interacting fields, curved spacetime, and flows that move the vacuum or the algebra: for the first of these the file has a counterexample.")

headline_scope PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw.gapped_free_fermion_box_area_law_uniform
  (pillar := "many-body-condensed")
  (source := "After Plenio et al. (2005) and Wolf (2006): with a gap, the trace Tr h(P_A) over a part A of a box lattice is at most a constant times its boundary, for every lattice size")
  (grade := special_case "free hopping on box lattices, finite range, a gap")
  (axioms := [])
  (not_verified := "That this trace is the entropy of the part, and interacting particles. The constant depends on the model. Without a gap the bound fails in one dimension.")

headline_scope PhysProof.ClausiusTraceFreeEquivalence.clausius_iff_traceFree_einstein
  (pillar := "gravity-holography")
  (source := "Jacobson (1995), Alonso-Serrano and Liška (2020): on one 4D patch, the heat rule on every local horizon holds exactly if the trace-free Einstein equation does")
  (grade := clauses "heat rule on every local horizon of one 4D patch")
  (axioms := [])
  (not_verified := "The heat rule itself, conserved energy, a constant Λ and the number 1/4G: the rule alone gives none of the last three.")

headline_scope PhysProof.DiffeoInvariantMatterConservation.diffeo_invariant_matter_conservation
  (pillar := "gravity-holography")
  (source := "Hilbert (1917): if a classical matter action on one patch does not depend on coordinates and its field equations hold, the energy tensor of that action is conserved")
  (grade := clauses "classical matter, action free of coordinates")
  (axioms := [])
  (not_verified := "Quantum fields on curved spacetime, whole manifolds, boundary terms. That the action is free of coordinates is assumed.")

headline_scope PhysProof.LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel
  (pillar := "gravity-holography")
  (source := "Compare Hollands and Ishibashi (2019): to first order around flat space, the curvature Ric(k,k) over a flat plane is minus the second change of its area along the light ray k")
  (grade := special_case "first order around flat 4D, decay across the plane")
  (axioms := [])
  (not_verified := "Strong gravity, planes that are bent, and any link to matter or entropy. With slower decay than assumed the identity can fail.")

headline_scope PhysProof.PlaneRadonInjectivity.plane_radon_injective_of_memLp_two
  (pillar := "gravity-holography")
  (source := "Radon (1917): a continuous function with enough decay, whose integrals over all planes that are not vertical vanish, is zero; here also for some that are not integrable")
  (grade := clauses "continuous, in L², with an integrable bound across")
  (axioms := [])
  (not_verified := "Functions that are not continuous or do not decay, and curved spaces.")

headline_scope PhysProof.PlanesToLinearizedEinstein.linearized_einstein_iff_poincare_edge_integral_eq
  (pillar := "gravity-holography")
  (source := "Own step, in the spirit of Faulkner et al. (2014): equal integrals of Ric(k,k) and c·T(k,k) over all wedge edges hold exactly if the linearized Einstein equation does")
  (grade := clauses "first order, flat 4D, conserved T, decay")
  (axioms := [])
  (not_verified := "Why the integrals should be equal: that is the input from entropy and area. Strong gravity is left out.")

headline_scope PhysProof.LinearizedEinsteinExistence.exists_nonzero_wave_admissible_einstein_solution
  (pillar := "gravity-holography")
  (source := "Own construction: for every mass and G above 0 some free wave that is not zero has a weak field that solves the linearized Einstein equation and falls off fast enough")
  (grade := special_case "first order, flat 4D, free waves with mass > 0")
  (axioms := [])
  (not_verified := "Strong gravity, waves without mass, and interacting fields. The equation is solved here, not derived.")

headline_scope PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy.wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral
  (pillar := "qft-gauge-geometry")
  (source := "Longo (2019), Ciolli, Longo and Ruzzi (2020): the boost energy of a coherent wave is 2π∫ x₁T₀₀ over all of space; the half behind the edge counts as negative")
  (grade := special_case "free scalar field, mass > 0, flat 4D")
  (axioms := [])
  (not_verified := "For a wave that crosses the edge this number is no relative entropy, but the difference of two, one for each half-space. Interacting fields are left out.")

headline_scope PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative.kleinGordon_poincareCover_nullRay_secondDeriv
  (pillar := "qft-gauge-geometry")
  (source := "Ciolli, Longo and Ruzzi (2020): moving a wedge along a light ray k, the second derivative of its boost energy is 2π∫T(k,k) over the edge, so it is not negative")
  (grade := special_case "free scalar waves, flat 4D, decay in space")
  (axioms := [])
  (not_verified := "Statements about entropy: this is the energy of a classical wave. Curved spacetime and quantum states are left out.")

headline_scope PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity.arakiRelativeEntropy_le_liminf
  (pillar := "qft-gauge-geometry")
  (source := "Araki (1975): if vector states on one algebra converge in norm, the relative entropy of the limit is at most the lower limit of the relative entropies")
  (grade := clauses "one algebra, cyclic and separating unit vectors")
  (axioms := [])
  (not_verified := "Convergence of the entropy itself, and states without a cyclic and separating vector.")

headline_scope PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity.arakiRelativeEntropy_mono_of_le
  (pillar := "qft-gauge-geometry")
  (source := "Araki (1975): two vector states are never easier to tell apart by the relative entropy of a smaller algebra, for example a wedge inside a wedge")
  (grade := clauses "vectors cyclic and separating for both algebras")
  (axioms := [])
  (not_verified := "General states and maps that are not inclusions of algebras. Interacting fields are not treated.")

headline_scope PhysProof.Gravity.OneSurfaceFactor.entropy_has_factor
  (pillar := "gravity-holography")
  (source := "Casini (2002) for the limit by the walls. The rule that shared information fades with distance, in place of his exact rules of 2004, and the step to one factor are ours.")
  (grade := clauses "limited cells, quantum rules, alike places+axes, fading")
  (axioms := [])
  (not_verified := "That nature meets the assumptions. Boxes along the axes in flat space only. The factor can be 0; no link to horizons, to gravity or to 1/4G.")

headline_scope PhysProof.Gravity.PositiveSurfaceFactor.factor_positive_iff_some_entropy
  (pillar := "gravity-holography")
  (source := "Casini (2002) for the limit by the walls. The step from a factor of zero to no entropy anywhere is ours; Hollands and Sanders (2018) pack cubes along a wall in a related way.")
  (grade := clauses "limited cells, quantum rules, alike places+axes, fading")
  (axioms := [])
  (not_verified := "That nature meets the assumptions. Boxes along the axes in flat space only. No size of the factor; no link to horizons, to gravity or to 1/4G.")

headline_scope PhysProof.Gravity.SurfaceFactorSize.rule_without_length_allows_every_size
  (pillar := "gravity-holography")
  (source := "Dimensional analysis, as physicists have long used it: a pure number can't fix a positive amount per area. The exact statement for the rules of OneSurfaceFactor is ours.")
  (grade := clauses "scale-blind extra rule, one case with factor above zero")
  (axioms := [])
  (not_verified := "Rules that contain a length, such as a fixed cell size, are not covered. Flat space, boxes along the axes, no gravity.")

headline_scope PhysProof.Gravity.OneNumberOnCurvedHorizons.density_everywhere_from_weighing
  (pillar := "gravity-holography")
  (source := "Jacobson (1995) for the heat rule and G = 1/(4ħη); Eling, Guedens and Jacobson (2006) for why a varying density clashes with the rule. The step to dust weighed at two densities is ours.")
  (grade := clauses "heat rule, smooth density above 0, energy kept, only dust")
  (axioms := [])
  (not_verified := "The heat rule itself, and that a horizon's entropy is the entropy of quantum states. Horizons that already expand or shear are left out.")

headline_scope PhysProof.Gravity.QuarterInThreeDimensions.weighing_gives_quarter_only_in_three_dimensions
  (pillar := "gravity-holography")
  (source := "Robinson (2006) has the same factor between Newton's force law and Einstein's equation in every dimension. Reading it as a number for entropy per area is ours, as far as we know.")
  (grade := clauses "Einstein equation with 2π/(ħη), only dust, G by the force")
  (axioms := [])
  (not_verified := "Einstein's equation is assumed here, not derived from heat. If G is defined by 8πG in that equation, the number is 1/4 in all dimensions.")

headline_scope PhysProof.ItFromBit.closure_ntable_eq_relabeled_nQubitTables_of_connected
  (pillar := "quantum-info")
  (source := "After de la Torre et al. (2012): n 3-balls read by parts, with local turns, have n-qubit states up to closure and mirroring, if interacting pairs link all parts, as in a row")
  (grade := clauses "n 3-balls read by parts, all turns, linked interactions")
  (axioms := [])
  (not_verified := "Systems with more than two levels, and why nature obeys the conditions. If the pairs do not link all parts, a counterexample is proved.")

headline_scope PhysProof.QuantumGravity.Extremal5DEinsteinMaxwell.equalCharge_einstein_maxwell_iff
  (pillar := "gravity-holography")
  (source := "A known solution that Strominger and Vafa (1996) use: with three equal charges and a radial electric field A₀ = q/H, the 5D extremal black hole solves Einstein’s equation exactly if 2κq² = 3")
  (grade := special_case "three equal charges, extremal, outside the horizon")
  (axioms := [])
  (not_verified := "The electric field is put in by hand, not derived from strings. Unequal charges, the horizon itself and the entropy are not covered.")

headline_scope PhysProof.Physics.QFT.FreeField.TwoCoherentWaveRelativeEntropy.two_coherent_entropy_areaAccel_iff_linearized_einstein_diff
  (pillar := "gravity-holography")
  (source := "Longo (2019), Ciolli, Longo and Ruzzi (2020): relative entropy of two coherent waves sees only their difference. It balances with area/4G exactly if weak gravity is that of the difference wave")
  (grade := special_case "weak gravity on flat 4D, free scalar field, coherent")
  (axioms := [])
  (not_verified := "The balance and 1/4G are assumed. It is not the gravity of one wave minus that of the other. Other states, interacting fields.")

headline_scope PhysProof.Gravity.NonBoxSurfaceFactor.entropy_has_triPrism_factor
  (pillar := "gravity-holography")
  (source := "Casini (2002) for the limit by the walls. That turned blocks and prisms with a slanted wall have the same entropy per area as boxes is ours, as far as we know")
  (grade := clauses "quantum rules, limited cells, fading, turning, no thin sets")
  (axioms := [])
  (not_verified := "Flat space, no round bodies. Assumed: turning a body, or changing it by a set of volume zero, keeps its entropy. No size of the factor.")

headline_scope PhysProof.ConvergentAreaObstruction.convergentAreaSolution_araki_area_balance
  (pillar := "gravity-holography")
  (source := "Entropy and area after Dorau and Much (2026). That one choice of coordinates, without the harmonic rule, makes a wave’s wedge areas finite is ours, as far as we know")
  (grade := special_case "weak gravity on flat 4D, massive free scalar coherent waves")
  (axioms := [])
  (not_verified := "It is a choice of coordinates, not a wave of finite total area. With energy, some area falls without bound. 1/4G is assumed.")

headline_scope PhysProof.Gravity.RoundBodySurfaceFactor.entropy_has_roundBody_factor
  (pillar := "gravity-holography")
  (source := "Casini (2002) for the limit by the walls. That cylinders and balls have the same entropy per area as boxes, under one more assumption, is ours, as far as we know")
  (grade := clauses "box/prism rules + convex A ⊆ B ⇒ s(A) ≤ s(B), round bodies")
  (axioms := [])
  (not_verified := "Assumed: finite cells, shares that fade with distance, no preferred direction, a convex body has no less entropy than one inside it. Size of the factor.")

headline_scope PhysProof.QuantumGravity.ThreeCharge5DSupergravity.threeCharge_stu_field_equations_iff
  (pillar := "gravity-holography")
  (source := "A known solution, see Cvetič et al. (1999): the 5D hole with three charges obeys Einstein’s and the scalar equations exactly if 2κq² = 1 for each electric field")
  (grade := special_case "extremal 5D black hole, outside horizon and angle poles")
  (axioms := [])
  (not_verified := "The three electric fields and the scalars are put in by hand, not derived from strings. The horizon itself and the entropy are not covered.")

headline_scope PhysProof.Pregeometry.PoissonSprinklingGeometryRecovery.conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
  (pillar := "gravity-holography")
  (source := "A case of the question in Braun (2026): the chances of all causal sets, without labels, from Poisson sprinkling at one density above zero fix the spacetime up to isometry")
  (grade := special_case "4D, continuous factor Ω > 0 times flat, finite volume")
  (axioms := [])
  (not_verified := "It needs the chances of all causal sets. What a single one fixes stays open (Hauptvermutung). Other curved spacetimes and infinite volume.")

headline_scope PhysProof.MyrheimMeyer4DPoissonConsistency.poisson_dimension_discrimination_2d_vs_4d
  (pillar := "gravity-holography")
  (source := "Idea of Myrheim (1978) and Meyer (1988), for Poisson sprinkling: as the density grows, a threshold between 1/10 and 1/2 for related pairs tells flat 4D from flat 2D diamonds, error chance → 0")
  (grade := special_case "flat 2D and 4D diamonds, growing density")
  (axioms := [])
  (not_verified := "Curved spacetime and other dimensions. At every finite density an error stays possible. The points are placed in a given spacetime.")

headline_scope PhysProof.Pregeometry.FullThreeLayerOscillatingSum4D.fullThreeLayerOscillatingAvg4D_tendsto_zero_iff
  (pillar := "gravity-holography")
  (source := "After Carlip, Carlip and Surya (2023), own proof: the 4D phase sum over all full three-layer orders, each counted once, divided by their number tends to 0 exactly when the coupling is not resonant")
  (grade := clauses "all full three-layer orders, 4D Benincasa–Dowker action")
  (axioms := [])
  (not_verified := "Orders with other layers, unlabelled orders and all orders. Small against their number is not the same as rare against spacetimes.")

headline_scope PhysProof.Pregeometry.FullThreeLayerVsTwoDimBound.minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
  (pillar := "gravity-holography")
  (source := "Own comparison of two sums of 4D Benincasa–Dowker phases: at resonant couplings, orders that fit into flat 2D spacetime become negligible against full three-layer orders")
  (grade := special_case "resonant couplings, orders that fit into flat 2D")
  (axioms := [])
  (not_verified := "Couplings off resonance, orders that fit into 4D spacetime, and orders with other layers. The phases use the 4D action, also for orders in flat 2D.")

headline_scope PhysProof.ItFromBit.separable_infinite_gleason_born_rule
  (pillar := "quantum-info")
  (source := "Gleason (1957): countably additive chances that depend on the projection alone are tr(ρP) for one ρ only. Soares formalized a more general form earlier, in July 2026")
  (grade := special_case "infinitely many levels, separable complex space")
  (axioms := [])
  (not_verified := "Both conditions are assumed, not derived. If chances add up over finitely many outcomes only, it is false; the file has an example. Real spaces are left out.")

headline_scope PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix.freeScalar_wedge_no_density_matrix
  (pillar := "qft-gauge-geometry")
  (source := "A textbook fact about regions, see Witten (2018). Proved here for one case: no density operator gives the vacuum on a wedge if the wedge has all bounded operators of its space")
  (grade := special_case "vacuum on one wedge, massive free scalar, flat 4D")
  (axioms := [])
  (not_verified := "Other regions, states and fields. On the space of the whole field the vacuum projector does give it. An infinite entropy is not shown; the type is not named.")

headline_scope PhysProof.ItFromBit.levelTheory_density_matrices_all_levels
  (pillar := "quantum-info")
  (source := "After Hardy (2001), Masanes and Müller (2011) and Chiribella et al. (2011): six rules about systems with N levels make the states at every N exactly the density matrices")
  (grade := special_case "every finite number of levels, six rules assumed")
  (axioms := [])
  (not_verified := "Why nature keeps the rules. Built in: finite dimension, pairs fixed by their parts, more levels need more questions, every affine question can be asked.")

headline_scope PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy.bounded_region_coherent_arakiRelativeEntropy_tendsto_wedge
  (pillar := "qft-gauge-geometry")
  (source := "After Araki (1975) on smaller algebras and Longo (2019) on the wedge. Bounded regions, each in the next, fill the wedge: a wave's relative entropy to the vacuum rises to the wedge value")
  (grade := special_case "coherent states, massive free scalar, flat 4D")
  (axioms := [])
  (not_verified := "A formula for the value inside a bounded region, a missing density matrix there, massless or interacting fields, curved spacetime.")

headline_scope PhysProof.QuantumGravity.Extremal5DMicrostateEntropy.microstate_family_matches_5D_horizonArea_iff_subarea_relativeEntropy
  (pillar := "gravity-holography")
  (source := "Strominger and Vafa (1996) count the states of one 5D black hole. A mixed state on that many states has −tr ρ log ρ close to area/4G for large N exactly if its deficit stays small against the area")
  (grade := special_case "one kind of extremal 5D black hole, momentum N → ∞")
  (axioms := [])
  (not_verified := "The count and the radii are taken from string theory. Why the black hole should be in an almost evenly mixed state, and why the factor is 1/4G.")

headline_scope PhysProof.OperatorAlgebraAreaOperator.harlow_theorem_1_1_equivalence
  (pillar := "gravity-holography")
  (source := "Harlow (2017) for finite codes with sectors: both sides can restore their part exactly if one central operator ≥ 0 gives the area term of both entropies, and exactly if relative entropies agree")
  (grade := special_case "exact codes in finite dimension, area is a number")
  (axioms := [])
  (not_verified := "That this operator is the area of a surface, the factor 1/4G, infinite dimension, and codes that restore only approximately.")

headline_scope PhysProof.Pregeometry.DeSitterFourDimensional.expected_sprinkledOperator_deSitter4_tendsto
  (pillar := "gravity-holography")
  (source := "After Benincasa and Dowker (2010), own proof: points thrown at random into 4D de Sitter spacetime. At one point, the mean of their layer operator tends to the wave operator minus half the curvature")
  (grade := special_case "4D de Sitter in flat slices, one point, mean over sets")
  (axioms := [])
  (not_verified := "That one single set of points is enough, the action with its edges, other curved spacetimes, and why spacetime should consist of points.")

headline_scope PhysProof.Pregeometry.CanonicalKQuasiLayerLinkSum.canonicalKQLLinkActionSum4D_div_minkowskiTwoOrderCount_tendsto_zero
  (pillar := "gravity-holography")
  (source := "After Loomis and Carlip (2018) for two layers, own proof for at most k: if links join only neighbouring layers and cos(βc₄) ≤ −1/2, the sum of link phases is small against the number of flat 2D orders")
  (grade := special_case "fixed number of layers, action that counts links")
  (axioms := [])
  (not_verified := "The full 4D action with its other terms, orders with links that skip a layer, a growing number of layers, and orders that fit into 4D spacetime.")

headline_scope PhysProof.Pregeometry.FlatFourDimDiamondActionLimit.scaledMeanAction4D_tendsto_jointArea
  (pillar := "gravity-holography")
  (source := "After Buck, Dowker, Jubb, Surya (2015), own proof: points thrown at random into a flat 4D double cone. Divided by √ρ, the mean of the layer action tends to the area of the sphere at the waist")
  (grade := special_case "flat 4D double cone, mean over sets, divided by √ρ")
  (axioms := [])
  (not_verified := "That one single set of points is enough, curved spacetime, other shapes, and why this area should be an entropy.")

headline_scope PhysProof.QuantumDarwinism.FieldCoupledClassicalityGravity.field_coupled_classicality_and_linearized_gravity
  (pillar := "gravity-holography")
  (source := "After Jacobson (1995), own proof for one free massive field: one wave lowers a coherence in a record model and, if entropy and area balance, sources the linearised Einstein equation")
  (grade := special_case "one free field, weak gravity, records are a model")
  (axioms := [])
  (not_verified := "That entropy and area balance (assumed), that the field itself makes the records, interactions, strong gravity, and a classical world as a consequence.")

headline_scope PhysProof.ChainObservationalEquivalence.nonlinear_chain_solutions_eq_gr_solutions
  (pillar := "gravity-holography")
  (source := "After Jacobson (1995), own proof: with heat and area on every small horizon at the rate 1/(4Għ) and conserved energy, the same metrics and matter are allowed as by Einstein’s equation with some Λ")
  (grade := special_case "smooth 4D charts, classical, heat rule assumed")
  (axioms := [])
  (not_verified := "The heat rule and its rate (assumed), quantum effects near the horizon, and any prediction of our own: the result says that there is none here.")

headline_scope PhysProof.Pregeometry.ThreeLayerIndepPolyLowerBound4D.stdLayeredOscillatingSum4D_three_three_eventually_ge_two_pow
  (pillar := "gravity-holography")
  (source := "Own proof about the 4D layer action of Benincasa and Dowker (2010): all orders with three layers of 3, b and 3 points, each as a wave of size 1. At every coupling the sum is at least 2^b for large b")
  (grade := special_case "three layers, outer ones fixed at 3 points")
  (axioms := [])
  (not_verified := "All layer sizes together, where the sums may still cancel each other, more than three layers, and orders without layers.")

headline_scope PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness.metricCausalOrder_conformallyFlat_iff_precedes4
  (pillar := "gravity-holography")
  (source := "After Hawking, King and McCarthy (1976) and Malament (1977), own proof for one direction in flat 4D: any positive rescaling of the flat metric leaves the order of cause and effect as it is")
  (grade := special_case "metrics on R^4 that are flat up to a positive factor")
  (axioms := [])
  (not_verified := "Curved spacetimes that are not flat up to a factor, other global shapes, and the way back from an order to a metric.")

headline_scope PhysProof.Physics.Gravity.InteriorSchwarzschildStar.starPiecewiseMetric_global_solution
  (pillar := "gravity-holography")
  (source := "Schwarzschild (1916), second paper: a round star at rest with the same density everywhere solves Einstein’s equation with its pressure and joins the empty space outside, if 2GM/(Rc²) < 8/9")
  (grade := special_case "static, round, even density, classical")
  (axioms := [])
  (not_verified := "Rotation, real matter, whether the star is stable, how it forms, and the second derivatives of the metric at the surface.")

headline_scope PhysProof.Physics.Gravity.InteriorSchwarzschildStar.buchdahl_compactness_bound_physical
  (pillar := "gravity-holography")
  (source := "Buchdahl (1959): a round body at rest, with equal pressure in all directions and a mean density that doesn’t grow outwards, has 2GM/(Rc²) < 8/9")
  (grade := special_case "static, round, equal pressure in all directions")
  (axioms := [])
  (not_verified := "Rotation, pressure that differs with direction, density that grows outwards, and what happens to a body that is squeezed further.")

headline_scope PhysProof.Foundations.Pregeometry.CausalSetGrainTension.added_grain_identifications_lock_product
  (pillar := "gravity-holography")
  (source := "Own arithmetic on two assumptions of ours: if horizon counts (Barton et al. 2019) and vacuum noise both fix the same grain of spacetime, then 8 times count factor times noise strength is 1")
  (grade := special_case "arithmetic on two added assumptions")
  (axioms := [])
  (not_verified := "Both assumptions, that spacetime has grains, any measured noise strength, and a verdict on causal sets: dropping one assumption removes the tie.")

headline_scope PhysProof.Pregeometry.DeSitterFourDimensionalSingleSet.smearedSprinkledOperator4_power_tendsto_in_prob
  (pillar := "gravity-holography")
  (source := "After Sorkin (2007) and Belenchia, Benincasa and Dowker (2016), own proof: in 4D de Sitter spacetime the blended layer operator of one random set tends in probability to □φ − Rφ/2 at a point")
  (grade := special_case "4D de Sitter, one point, blending tied to density")
  (axioms := [])
  (not_verified := "Other spacetimes, the total action, blending exponents up to 2/3, and sets small enough to simulate: the mean only improves like density^(1/4).")

headline_scope PhysProof.Physics.QFT.HalfSidedModularTranslation.araki_zsido_half_sided_modular_translation
  (pillar := "qft-gauge-geometry")
  (source := "Araki and Zsidó (2005): two nested algebras with a common cyclic and separating vector and a one-sided modular flow have exactly one shift with positive energy that links them")
  (grade := special_case "one common cyclic and separating vector")
  (axioms := [])
  (not_verified := "Weights in place of a vector, several wedges together, interacting fields, and that nature gives such a pair of algebras.")

headline_scope PhysProof.Physics.QFT.ChiralCurrentHalfLine.halfLine_cut_coherent_arakiRelativeEntropy
  (pillar := "qft-gauge-geometry")
  (source := "After Longo (2019) and Ciolli, Longo and Ruzzi (2020): for a free massless wave that runs one way, shifted from the vacuum, the relative entropy on a half-line is 2π∫x T(x)dx")
  (grade := special_case "free massless current, coherent states, half-line")
  (axioms := [])
  (not_verified := "States that aren’t coherent, fields with mass or interactions, waves in more dimensions, and gravity.")

headline_scope PhysProof.Physics.QFT.ChiralIntervalRelativeEntropy.interval_cut_coherent_arakiRelativeEntropy
  (pillar := "qft-gauge-geometry")
  (source := "After Longo and Morsella (2020), who treat balls: for a one-way free massless wave shifted from the vacuum, the relative entropy on (−R, R) is 2π∫(R²−x²)/(2R) T(x)dx")
  (grade := special_case "free massless current, coherent states, interval")
  (axioms := [])
  (not_verified := "States that aren’t coherent, fields with mass or interactions, balls in three dimensions, and gravity.")

headline_scope PhysProof.Gravity.SmoothAndNonConvexSurfaceFactor.entropy_has_smoothAndNonConvex_factor
  (pillar := "gravity-holography")
  (source := "Casini (2002) for the limit by the walls. Under the rules of PP-0507, every convex body, convex shells, tubes, spools and separate bodies have the same entropy per area; ours, as far as we know")
  (grade := special_case "rules of PP-0507; convex bodies, shells, tubes, spools")
  (axioms := [])
  (not_verified := "Size of the factor, curved space, other hollow shapes, fractal walls. Assumed: fading shares, no preferred direction, larger convex bodies hold no less.")

headline_scope PhysProof.FermionPCTAndMasslessOS.graded_pct_theorem
  (pillar := "qft-gauge-geometry")
  (source := "Streater and Wightman, Section 4-3, and Jost (1957): Wightman fields, bosonic or fermionic, have an antiunitary PCT operator whose square is the full turn")
  (grade := special_case "finitely many fields, boosts extend to complex angles")
  (axioms := [])
  (not_verified := "Fields with infinitely many components, gauge fields with an indefinite metric, and an example with interactions in four dimensions.")

headline_scope PhysProof.FermionPCTAndMasslessOS.massless_family_reconstruction
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Schrader (1973, 1975): Euclidean correlations that split at large distance give a quantum field theory with one vacuum, with no mass gap assumed")
  (grade := special_case "finitely many real tensor fields, bosons only")
  (axioms := [])
  (not_verified := "Fermions in the Euclidean form, fields with interactions, gauge fields with an indefinite metric, and correlations that don’t split at large distance.")

headline_scope PhysProof.Pregeometry.CausalOrderGame.circleRule_consistent_and_wins_always
  (pillar := "gravity-holography")
  (source := "Baumeler and Wolf (2016), Example 4 and Table I: the game, the rule and the bound 3/4 for players in some order; the bound 5/8 for an order fixed beforehand is our own finite count")
  (grade := clauses "deterministic players, fair bits, finite mixtures")
  (axioms := [])
  (not_verified := "Random or quantum signals, and bits that aren’t fair. Not shown: that nature has such loops. No device is known that does this.")

headline_scope PhysProof.QuantumGravity.EntropyFluctuationBound.entropy_fluctuation_sharp_oneNat_threshold
  (pillar := "gravity-holography")
  (source := "Own bound and family. Related: de Boer, Järvelä and Keski-Vakkuri (2019), Sec. 3.1, largest variance about (ln N)^2/4; Dong, Harlow and Marolf (2019), Sec. 2.2, flat spectrum")
  (grade := whole "finite dimension; one nat is sharp as d grows")
  (axioms := [])
  (not_verified := "Infinite-dimensional algebras, and which case a horizon is in. At a fixed d the threshold can fail: d = 3 has V > S with a gap below one nat.")

headline_scope PhysProof.Quantum.Contextuality.Cabello18.cabello18_no_noncontextual_value_assignment
  (pillar := "quantum-info")
  (source := "Cabello, Estebaranz and García-Alcaine (1996), Eqs. (1)–(9): 18 rays in nine orthogonal sets of four; the count of 9 against an even number")
  (grade := whole "these 18 rays, exactly one yes in each set of four")
  (axioms := [])
  (not_verified := "Models whose answer depends on the other questions asked with it, and sets of rays other than these 18.")

headline_scope PhysProof.Quantum.Contextuality.Cabello18.cabello18_quantum_completeness_and_controls
  (pillar := "quantum-info")
  (source := "Own checks for the 18 rays of Cabello, Estebaranz and García-Alcaine (1996): the probabilities add up to one in each set, and eight sets or one changed answer allow a table")
  (grade := whole "every four-level state; the two controls are tables")
  (axioms := [])
  (not_verified := "How a measurement happens, general measurements (POVMs), and any experiment.")

headline_scope PhysProof.Metatheory.DeonticNonEntailment.kd_descriptive_does_not_entail_ought
  (pillar := "empirical-epistemic")
  (source := "Own statement in standard deontic logic (KD) with its usual models; it replaces the empty gap statement is_implies_ought_gap")
  (grade := whole "propositional logic KD, truth at one world")
  (axioms := [])
  (not_verified := "Premises that contain an ought, mixed conclusions such as p or O q, and ethics outside this logic.")

headline_scope PhysProof.Metatheory.SequentialCompressorBarrier.no_computable_universal_sublinear_compressor
  (pillar := "compute-info-silicon")
  (source := "Own statement by the usual diagonal argument; compare Legg (2006), Lemma 3.3. It replaces the empty gap statement optimal_compressor_unrealizable")
  (grade := special_case "computable rational predictors, all above zero, on bits")
  (axioms := [])
  (not_verified := "Predictors with irrational or missing probability, larger alphabets, and the step from a predictor to a real compressor.")

headline_scope PhysProof.Metatheory.AlgorithmicDenominatorUncomputable.kPlain_no_computable_factor_approx
  (pillar := "compute-info-silicon")
  (source := "Own proof of a standard fact: no program estimates the plain Kolmogorov complexity (plus one) from below within a fixed factor, for every input")
  (grade := special_case "Mathlib's numbering, estimates that are fractions")
  (axioms := [])
  (not_verified := "Other programming languages, estimates that may fail on some inputs, and estimates from above, which programs can improve step by step.")

headline_scope PhysProof.Metatheory.AlgorithmicDenominatorUncomputable.finite_probe_kPlain_table_unbounded
  (pillar := "compute-info-silicon")
  (source := "Own statement. It replaces the empty gap statement extractable_denominator_unmeasurable: programs that agree on all tested inputs can have tables of any complexity")
  (grade := special_case "finite tests, one table length, Mathlib's numbering")
  (axioms := [])
  (not_verified := "What a real neural network knows, infinitely many tests, and a bound on the size or run time of the programs.")

headline_scope PhysProof.InformationThermodynamics.JarzynskiTasakiEquality.jarzynski_tasaki_equality_second_law_and_tail
  (pillar := "quantum-info")
  (source := "Jarzynski (1997), Eq. (2), in the quantum form of Tasaki (2000), Sec. 2: the mean of exp(-βW) is exp(-βΔF); so the mean work is at least ΔF, and large savings are exponentially rare")
  (grade := special_case "finite levels, closed system, two energy readings")
  (axioms := [])
  (not_verified := "Systems with infinitely many levels, contact with a bath while work is done, readings that keep coherence, and how long the process takes.")

headline_scope PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.poissonSprinkling_singleSetIntervalFaithful_tendsto_one
  (pillar := "gravity-holography")
  (source := "Own statement after the idea of Bombelli, Lee, Meyer and Sorkin (1987) that number is volume: one random point set counts finitely many regions within any tolerance, more surely as it gets denser")
  (grade := special_case "finitely many regions, 4D metric flat up to a factor")
  (axioms := [])
  (not_verified := "All regions at once, metrics that are not flat up to a factor, and whether one order fits only one spacetime (Hauptvermutung).")

headline_scope PhysProof.Pregeometry.SingleOrderSpacetimeIdentification.singleOrder_identifies_finite_conformallyFlat_family
  (pillar := "gravity-holography")
  (source := "Own statement on a question of Bombelli, Lee, Meyer and Sorkin (1987): one random order tells finitely many given spacetimes apart, with an error that goes to zero as the known density grows")
  (grade := special_case "finite list, 4D, flat up to a factor, known density")
  (axioms := [])
  (not_verified := "A spacetime that is not on the list, an unknown density, other curved spacetimes, how many points are needed, and the Hauptvermutung.")

headline_scope PhysProof.VariableLambdaEnergyLeak.flrw_variable_lambda_integral_and_bounds
  (pillar := "gravity-holography")
  (source := "After Josset, Perez and Sudarsky (2017): in a flat expanding universe where matter loses energy at the rate ξρ, the cosmological term grows by 8πG times the integral of ξρ over time")
  (grade := special_case "flat universe, uniform fluid, heat rule assumed")
  (axioms := [])
  (not_verified := "Why energy should be lost, how large the rate is, and whether dark energy comes from it. Uneven matter and quantum fields.")

headline_scope PhysProof.EinsteinFromClausius.exists_lightBeam
  (pillar := "gravity-holography")
  (source := "Jacobson (1995) starts from light rays that don't spread, shear or twist at a point. Here such a beam is built for every smooth 4D metric on an open patch.")
  (grade := clauses "one patch, near one point, no surface of rays")
  (axioms := [])
  (not_verified := "How far the beam reaches, one beam for a whole spacetime, and a horizon as a surface. Smooth flows come from openai/math, recompiled here.")

headline_scope PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_on_light_beams
  (pillar := "gravity-holography")
  (source := "Jacobson (1995) argues from heat to gravity. Here both ways: for conserved T, the 4D field equation with some Lambda iff heat = T dS to order eps^2 on one beam per point and null direction.")
  (grade := clauses "connected patch, conserved T, rate 1/(4 G hbar)")
  (axioms := [])
  (not_verified := "Entropy = area / 4G, the temperature, heat = T dS and conserved energy are put in. Area is defined by A' = theta A. Lambda stays free.")

headline_scope PhysProof.EinsteinFromClausius.vacuum_waves_cost_area_like_matter
  (pillar := "gravity-holography")
  (source := "Burnett (1989) has limits of oscillating waves and a like family of plane waves; Eling, Guedens and Jacobson (2006) count shear as entropy. Closed form and error bound written out here.")
  (grade := special_case "one family of plane waves, one beam against them")
  (axioms := [])
  (not_verified := "Waves from real sources, other beams, a stretch beyond 1. For n = 0 the bound exceeds the whole effect. No entropy of waves is derived.")

headline_scope PhysProof.PageCurveTentBounds.haar_average_entropy_tent_bounds
  (pillar := "quantum-info")
  (source := "Lubkin (1978): average purity (m+n)/(mn+1). Page (1993): average entropy of a part. The bounds within ln 2 of the smaller part's maximum are proved here from the purity")
  (grade := special_case "finite dimension, average over random pure states")
  (axioms := [])
  (not_verified := "Page's exact average, what one single state does, and black holes or any gravity. The even random choice of the state is put in.")

headline_scope PhysProof.Metatheory.WorkspaceMonitoringChannel.bypass_info_controls_monitor_invisible_harm
  (pillar := "empirical-epistemic")
  (source := "Own statement with conditional mutual information (Cover and Thomas 2006, Ch. 2). It replaces the empty gap statement workspace_monitoring_sufficiency_gap")
  (grade := special_case "finite tables of chances, a monitor that reads exactly")
  (axioms := [])
  (not_verified := "Real networks, noisy monitors and the safety of a system. Harm is any number attached to an action.")

headline_scope PhysProof.Metatheory.CausalInterventionSeparation.observational_compression_underdetermines_interventions
  (pillar := "empirical-epistemic")
  (source := "Pearl (2009), Causality: equal observations allow different effects of an intervention. Own example; it replaces the empty gap statement compression_is_not_understanding")
  (grade := special_case "three models of two yes/no quantities")
  (axioms := [])
  (not_verified := "What understanding is, questions of the kind what would have been, and larger systems.")

headline_scope PhysProof.CoherentAreaBalanceEquiv.coherentAreaBalance_iff_firstOrder_clausius
  (pillar := "gravity-holography")
  (source := "After Jacobson (1995). Own link: his heat rule to first order and the balance of wave entropy and area are, for these waves, both the weak-field equation")
  (grade := special_case "weak field on flat space, waves of a free massive field")
  (axioms := [])
  (not_verified := "The heat rule and its rate 1/4G, which are put in, and a horizon that is more than one light ray. Waves without mass, or acting back on space.")

headline_scope PhysProof.InformationThermodynamics.QuantumStateCodebookLowerBound.pure_quantum_state_codebook_bits_lower_bound
  (pillar := "compute-info-silicon")
  (source := "Own statement by comparing volumes: one entry of a list covers only a tiny share of all states. It replaces the empty gap statement quantum_exact_cost_open")
  (grade := special_case "one fixed finite list, every pure state within 1/2")
  (axioms := [])
  (not_verified := "Whether nature uses all these states, the cost of computing one of them, and quantum computers. Special families need far fewer bits.")

headline_scope PhysProof.Pregeometry.RandomCausalOrderProcesses.two_party_stochastic_process_classification
  (pillar := "gravity-holography")
  (source := "Oreshkov, Costa and Brukner (2012): with classical signals, two parties never do better than a mixture of the two fixed orders. Written out for finite random rules")
  (grade := special_case "finite classical signals, two events")
  (axioms := [])
  (not_verified := "Quantum processes, where this can fail, continuous signals, and whether nature has events without a fixed order.")

headline_scope PhysProof.Pregeometry.RandomCausalOrderProcesses.three_party_stochastic_process_strict_hierarchy
  (pillar := "gravity-holography")
  (source := "After Baumeler and Wolf (2016): with three events there are consistent rules without any order, and consistent random rules that no mixture of fixed consistent rules gives")
  (grade := special_case "finite classical signals, three events; gaps shown on bits")
  (axioms := [])
  (not_verified := "Four or more events, quantum processes, and whether nature uses any such rule.")

headline_scope PhysProof.PointSplitStressEnergyConservation.pointSplit_stressEnergy_divergence_and_conservation
  (pillar := "gravity-holography")
  (source := "Christensen (1976): energy and momentum read off a smooth function of two nearby points. Here with its divergence, and conserved if the function is symmetric and solves the wave equation")
  (grade := special_case "smooth function of two points near the diagonal")
  (axioms := [])
  (not_verified := "How a quantum state gives such a smooth function, the energy of the state it is compared with, and fields that act on each other.")

headline_scope PhysProof.PointSplitClausiusEinsteinBridge.pointSplit_clausius_iff_einstein_on_curved_patch
  (pillar := "gravity-holography")
  (source := "After Jacobson (1995): his heat rule to leading order on every light ray, with energy read off a function of two points, holds exactly if Einstein's equation holds")
  (grade := special_case "connected 4D patch; heat rule and 1/(4Għ) put in")
  (axioms := [])
  (not_verified := "The heat rule and its density 1/(4Għ), which are put in. No curved example with both sides true is shown. Quantum states acting back on space.")

headline_scope PhysProof.NullCurvatureTensorRigidity.lorentzInvariant_null_curvature_scalar_eq_const_ricci
  (pillar := "gravity-holography")
  (source := "Own statement in the spirit of Lovelock (1971): a number made from curvature and a light direction, additive, of degree two and the same for all observers, is a constant times Ricci")
  (grade := special_case "curvature at one point, four dimensions")
  (axioms := [])
  (not_verified := "Terms with derivatives or higher powers of curvature, further fields, a preferred frame, and rules with memory or noise.")

headline_scope PhysProof.ClausiusLocalCurvatureInvariance.pointwise_curvature_clausius_solutions_eq_gr_rescaled_G
  (pillar := "gravity-holography")
  (source := "After Jacobson (1995) and Eling, Guedens, Jacobson (2006): such a curvature term in the heat rule changes the strength of gravity and nothing else, if 1 + 4Għc > 0")
  (grade := special_case "conserved T, 1 + 4Għc > 0, heat rule put in")
  (axioms := [])
  (not_verified := "The heat rule itself, which is put in, and terms with derivatives or higher powers of curvature, further fields, energy that leaks, and noise.")

headline_scope PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff.continuousCQ_ccp_iff_block_psd_and_tradeoffs
  (pillar := "gravity-holography")
  (source := "After Oppenheim et al. (2023): a classical quantity coupled to a quantum one passes the positivity test on null vectors exactly if one block matrix of its noise constants is positive")
  (grade := special_case "constant coefficients, finitely many levels")
  (axioms := [])
  (not_verified := "That the whole evolution is positive, coefficients that vary, relativistic gravity, and any experiment.")

headline_scope PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff.twoMass_newtonian_jitter_decoherence_bound
  (pillar := "gravity-holography")
  (source := "After Oppenheim et al. (2023): if a classical pull acts on a mass at two places at once, noise of the force times rate of decoherence is at least (m2 Δa)^2/8. Own factor")
  (grade := special_case "two places, Newton's pull put in")
  (axioms := [])
  (not_verified := "That gravity is classical. Newton's pull in both places is put in. Relativistic gravity and a comparison with experiments.")

headline_scope PhysProof.Physics.Quantum.GaussianOscillatorDecay.gaussian_oscillator_sqrt_invSqrt_exp_decay
  (pillar := "quantum-info")
  (source := "Plenio, Eisert, Dreißig, Cramer (2005): with a gap and springs of finite reach, the ground state's correlations of position and momentum fall off exponentially")
  (grade := special_case "finitely many springs of finite reach, with a gap")
  (axioms := [])
  (not_verified := "Couplings between position and momentum, infinitely many sites, and fields in the continuum.")

headline_scope PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D.harmonic_lattice_1d_area_law
  (pillar := "quantum-info")
  (source := "Cramer, Eisert, Plenio, Dreißig (2006): with a gap and springs of finite reach, the ground state's entropy of any stretch of a chain stays below one bound for all lengths")
  (grade := special_case "finite chain of springs, entropy from the matrices")
  (axioms := [])
  (not_verified := "That the entropy computed from the matrices is that of the quantum state, two or more dimensions, and fields in the continuum. The constant is generous.")

headline_scope PhysProof.InformationThermodynamics.noisy_compute_horizon_bound
  (pillar := "compute-info-silicon")
  (source := "Dobrushin (1956): noise shrinks the distance of two states at every step, so a yes/no question stays answerable only for a limited number of steps. Replaces an empty gap statement")
  (grade := special_case "finite states, the same noisy step each time")
  (axioms := [])
  (not_verified := "Error correction, which changes the steps, and any real machine. Nothing is said about the Sun or about awareness.")

headline_scope PhysProof.InformationThermodynamics.uniform_recovery_error_lower_bound
  (pillar := "compute-info-silicon")
  (source := "Counting (pigeonhole): whoever stores one of W things in S places and reads it back errs for at least W - S of them. Replaces the empty gap statement on self-models")
  (grade := special_case "finite sets, exact recovery, elementary")
  (axioms := [])
  (not_verified := "Models that are allowed to be rough, and anything about minds or about programs that model themselves.")

headline_scope PhysProof.Complexity.p_subset_bqp
  (pillar := "compute-info-silicon")
  (source := "Bernstein and Vazirani (1997): what a classical computer decides in polynomial time, a quantum computer decides too. Here a program writes one circuit of H, T and CNOT for each input")
  (grade := special_case "yes/no questions, one circuit for each input")
  (axioms := [])
  (not_verified := "That quantum computers are faster, and that NP lies outside BQP, which stays an open statement with sorry. No physical law is used.")

headline_scope PhysProof.Physics.QFT.TwoHalfSidedModularPoincare2D.two_halfSided_modular_inclusions_poincare2D
  (pillar := "qft-gauge-geometry")
  (source := "After Wiesbrock (1993) and Kähler, Wiesbrock (2001): two nested algebras whose light-like shifts commute carry exactly one representation of the symmetries of 2D spacetime")
  (grade := special_case "two dimensions, shifts that commute")
  (axioms := [])
  (not_verified := "Why nature should have such algebras, and that their shifts commute, which is assumed. Four dimensions, and fields that act on each other.")

headline_scope PhysProof.Pregeometry.DeSitterFourDimDiamondActionLimit.desitter4d_diamond_mean_action_limit
  (pillar := "gravity-holography")
  (source := "After Dowker (2021) and Machet, Wang (2021), own proof: the mean action of random points in a 4D de Sitter diamond, over the root of their density, tends to half the curvature plus the waist area")
  (grade := special_case "4D de Sitter diamond, mean over many random sets")
  (axioms := [])
  (not_verified := "Single random sets, spacetimes of other curvature, the area for tilted diamonds, and Einstein's equation, which needs more than one family of spacetimes.")

headline_scope PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix.no_density_operator_of_almost_central_unitaries
  (pillar := "operator-spectral")
  (source := "Own statement of a known argument: if a state has isometries in the algebra that nearly commute with everything and don't tend to its multiple of one, no density matrix gives the state")
  (grade := special_case "algebras that are all of B(K), exact state")
  (axioms := [])
  (not_verified := "Which type the algebra has, and density matrices on algebras that are not all bounded operators of a Hilbert space.")

headline_scope PhysProof.Physics.QFT.FreeField.DoubleConeNoDensityMatrix.freeScalar_doubleCone_no_density_matrix
  (pillar := "qft-gauge-geometry")
  (source := "A textbook fact in a stronger form, see Witten (2018): for the free field with mass in flat 4D spacetime, the vacuum in a bounded double cone is given by no density matrix. Proved here")
  (grade := special_case "free field with mass, flat 4D double cones")
  (axioms := [])
  (not_verified := "The type of the algebra, the entropy of the region, fields without mass or that act on each other, and curved spacetime.")

headline_scope PhysProof.Physics.QFT.FreeField.DoubleConeUnboundedModeEntropy.doubleCone_vacuum_finiteMode_entropy_unbounded
  (pillar := "qft-gauge-geometry")
  (source := "Own statement: inside any double cone of flat 4D spacetime, finitely many independent vibrations of the free field with mass hold as much vacuum entropy as one likes")
  (grade := special_case "finitely many modes, free field with mass, flat 4D")
  (axioms := [])
  (not_verified := "That the entropy of the region itself is infinite: it isn't defined here. Fields without mass or that act on each other, and curved spacetime.")

headline_scope PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_in_nine_directions
  (pillar := "gravity-holography")
  (source := "Jacobson (1995) asks for the heat rule in every light direction. Martínez, Rodríguez-Ruiz, Rodríguez (2026, app. B) fix a tensor with nine. Joined here, for any nine with independent squares")
  (grade := clauses "connected patch, conserved T, nine independent squares")
  (axioms := [])
  (not_verified := "Entropy = area / 4G, the temperature, heat = T dS and conserved energy are put in. For a conserved source the rule in nine directions is as strong as in all.")

headline_scope PhysProof.EinsteinFromClausius.flat_clausius_suffices_iff_nine_directions
  (pillar := "gravity-holography")
  (source := "Nine points in general position fix a quadric, eight don't (classical). Here for the heat rule in flat space: fixed light directions suffice for every conserved T iff nine have independent squares")
  (grade := special_case "flat space, the same directions at every point")
  (axioms := [])
  (not_verified := "Curved space and directions that change from place to place, where fewer per point can do. The source that slips through is constant and may not be realistic.")

headline_scope PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius_on_countable_list
  (pillar := "gravity-holography")
  (source := "Jacobson (1995) asks for the heat rule at every point in all light directions. Here a countable list of points with one beam each, chosen from the metric alone, is enough by continuity")
  (grade := clauses "connected patch, conserved T, a chosen countable list")
  (axioms := [])
  (not_verified := "Entropy = area / 4G, the temperature, heat = T dS and conserved energy are put in. The list exists, no recipe is given. Its directions jump from point to point.")

headline_scope PhysProof.MetricFieldAtlas.openMetricField_nullCone_equiv_and_conformal_factor
  (pillar := "gravity-holography")
  (source := "Known fact on light cones, joined here for two ways the library writes a 4D metric: they translate into each other without loss, and a smooth map that keeps light-like vectors only rescales the metric")
  (grade := special_case "one smooth 4D chart, maps that keep light-like vectors")
  (axioms := [])
  (not_verified := "Spacetimes that need several charts, other dimensions, metrics that are not smooth, and a spacetime given only by its causal order.")

headline_scope PhysProof.MetricFieldAtlas.openMetricField_toJacobsonData_pointwise_proportional_and_lossiness
  (pillar := "gravity-holography")
  (source := "After Jacobson (1995): at one point of a 4D metric field the heat rule gives the field equation up to one number. Added here: two metrics with the same data there can differ in curvature elsewhere")
  (grade := special_case "one point, orthonormal frame, symmetric T, G > 0")
  (axioms := [])
  (not_verified := "Einstein's equation in a region: the number may change from point to point. The heat rule, the temperature and entropy = area / 4G are put in.")

headline_scope PhysProof.Pregeometry.SingleSetSmearingThreshold.smearedSprinkledOperator4_above_threeFifths_limit
  (pillar := "gravity-holography")
  (source := "After Sorkin (2007) and Belenchia, Benincasa, Dowker (2016), own proof: one random set of points gives the curvature at a point of 4D de Sitter space if its smearing exponent is above 3/5 and below 1")
  (grade := special_case "one point, one 4D de Sitter chart, smooth fields")
  (axioms := [])
  (not_verified := "Other curved spacetimes, the whole action, and exponents from 1 up. Certain success is proved only for densities that double at each step.")

headline_scope PhysProof.Pregeometry.SingleSetSmearingThreshold.smearedSprinkledOperator4_const_one_lower_threshold
  (pillar := "gravity-holography")
  (source := "Own proof, for the operator of Sorkin (2007) and Benincasa, Dowker (2010): up to the smearing exponent 3/5 the scatter of one random set does not vanish for a constant field, though the mean is right")
  (grade := special_case "one point, 4D de Sitter, constant field")
  (axioms := [])
  (not_verified := "Fields that vary, other curved spacetimes, the whole action, and whether single sets can still come close at the exponent 3/5 itself.")

headline_scope PhysProof.Pregeometry.SingleSetSmearingThreshold.single_point_smearing_length_threshold
  (pillar := "gravity-holography")
  (source := "Own proof: in 4D de Sitter space of radius R, one random set with grain d gives the curvature at a point to a fixed relative scatter only if smeared over a length of order d^(2/5) R^(3/5)")
  (grade := special_case "one point, 4D de Sitter, constant field")
  (axioms := [])
  (not_verified := "The constants, which depend on the region and the scatter allowed. Averages over many sets need no such length. No experiment is compared.")

headline_scope PhysProof.HigherCurvatureWeakFieldYukawa.higherCurvature_linearized_from_solutions
  (pillar := "gravity-holography")
  (source := "Known for R² gravity, see Stelle (1978), own proof from the heat rule: with a curvature term in horizon entropy, weak fields obey Einstein's linear equations plus extra terms, and R a wave equation")
  (grade := special_case "weak fields near flat 4D space, zero constant Λ")
  (axioms := [])
  (not_verified := "That nature's entropy has such a term, and its size. The heat rule and the family of solutions are assumed; one curved example is given.")

headline_scope PhysProof.HigherCurvatureWeakFieldYukawa.higherCurvature_static_dust_body_yukawa_strength
  (pillar := "gravity-holography")
  (source := "Known for R² gravity, see Stelle (1978), own proof: a static round dust ball then has an extra short-range pull of at least a third of Newton's in strength, and close to a third if the ball is small")
  (grade := special_case "static round dust, weak field, Yukawa form outside")
  (axioms := [])
  (not_verified := "No dust ball that meets all conditions is built. The form outside it is assumed, no force data are fitted, and nothing fixes the size of the term.")

headline_scope PhysProof.Physics.Quantum.HarmonicLatticeAreaLawND.harmonic_lattice_nd_area_law
  (pillar := "quantum-info")
  (source := "Cramer, Eisert, Plenio, Dreißig (2006): with a gap and springs of finite reach, the ground state's entropy of any part of a box, in any dimension, is at most a constant times the size of its edge")
  (grade := special_case "finite boxes of springs, entropy from the matrices")
  (axioms := [])
  (not_verified := "That the entropy computed from the matrices is that of the quantum state, endless lattices, warmth, and fields in the continuum. The constant is generous.")

headline_scope PhysProof.Pregeometry.FourEventDiamondTest.fourEventStat_atomless_zero_iff_indep
  (pillar := "gravity-holography")
  (source := "After Yanagimoto (1970), Bergsma and Dassios (2014), Král' and Pikhurko (2013): a number averaged over four random events in 2D is zero exactly if their two light-ray coordinates are independent")
  (grade := special_case "two dimensions, both light-ray coordinates known")
  (axioms := [])
  (not_verified := "A test from the order of the events alone, three or more dimensions, random numbers of events, and the link to a curvature tensor.")

headline_scope PhysProof.Physics.CondensedMatter.GaplessBundle3DAreaViolation.gapless_bundle_3d_no_uniform_area_law_vonNeumann
  (pillar := "many-body-condensed")
  (source := "After Wolf (2006) and Gioev, Klich (2006): for free fermions without a gap on a growing 3D lattice of chains that don't touch, the entropy of a cube outgrows every multiple of its surface")
  (grade := special_case "chains side by side, no hopping between them")
  (axioms := [])
  (not_verified := "Cubes with hopping between the chains, one endless crystal, an upper bound, forces between the particles, and anything about gravity.")

headline_scope PhysProof.Physics.CondensedMatter.GaplessBundle3DAreaViolation.weaklyCoupled_bundle_3d_slab_no_uniform_area_law_vonNeumann
  (pillar := "many-body-condensed")
  (source := "After Wolf (2006) and Gioev, Klich (2006): with weak hopping between the chains (below 1/4), the entropy of a slab in a growing 3D lattice of free fermions outgrows every multiple of its surface")
  (grade := special_case "full slabs, hopping between chains below 1/4")
  (axioms := [])
  (not_verified := "Cubes with hopping between the chains, stronger hopping, one endless crystal, an upper bound, forces between the particles, and anything about gravity.")

headline_scope PhysProof.Pregeometry.FourEventOrderOnlyTest.orderOnly_fourEvent_atomless_marginals_zero_iff_indep
  (pillar := "gravity-holography")
  (source := "After Chan, Král' and others (2020): in 2D, a number averaged over four random events, using only which pairs are in causal order, is zero exactly if the two light-ray coordinates are independent")
  (grade := special_case "two dimensions, coordinates without single heavy values")
  (axioms := [])
  (not_verified := "Three or more dimensions, random numbers of events, coordinates where one value has positive weight, and a test on real data.")

headline_scope PhysProof.Pregeometry.FourEventOrderOnlyTest.orderOnly_conformal_rect_zero_iff_product_and_zero_gauss_curvature
  (pillar := "gravity-holography")
  (source := "Own step after Chan, Král' and others (2020): for events spread evenly over a 2D rectangle of light rays, the order of four at a time gives the average zero exactly if the curvature is zero everywhere")
  (grade := special_case "rectangles of light rays, volume density twice smooth")
  (axioms := [])
  (not_verified := "That the formula used for the curvature follows from the metric, regions of other shape, three or more dimensions, and random numbers of events.")

headline_scope PhysProof.Holography.EchoLineWidthBound.lorentzian_comb_tsum_eq_echo_cosine_tsum
  (pillar := "gravity-holography")
  (source := "Textbook sum (Poisson), known for light between two mirrors: evenly spaced lines of one Lorentzian shape in frequency add up to the same curve as echoes that fade by a fixed factor.")
  (grade := clauses "spacing D > 0, width G > 0, every real frequency")
  (axioms := [])
  (not_verified := "That a horizon has such lines, lines of other shapes or uneven spacing, and any echo or limit from measured gravitational waves.")

headline_scope PhysProof.Holography.KerrAreaGrowthRatio.kerr_merger_areaGrowthRatio_upper_bound
  (pillar := "gravity-holography")
  (source := "Own algebra on the Kerr area formula: if no mass is gained, the growth of the area, divided by the predicted growth, is largest without any loss of mass and without a final spin.")
  (grade := clauses "0 < Mf <= m1 + m2, prediction above the start")
  (axioms := [])
  (not_verified := "Hawking's area theorem and Einstein's equations, the area formula itself, the fit behind a prediction, and every measured merger.")

headline_scope PhysProof.Pregeometry.FourDimDeSitterOrderingFractionGap.deSitter4DiamondLaw_exact_orderingFraction
  (pillar := "gravity-holography")
  (source := "Own exact formula for flat-slice de Sitter space in 4D: the chance that two random events in a diamond are in order. Flat value 1/10: Myrheim, Meyer; small-diamond expansion: Roy, Sinha, Surya.")
  (grade := special_case "every causal diamond in flat-slice de Sitter space (4D)")
  (axioms := [])
  (not_verified := "Other curved spacetimes, other shapes of region, other dimensions, a random number of events, and any observation.")

headline_scope PhysProof.Pregeometry.FourDimDeSitterOrderingFractionGap.upright_deSitter4_unit_curvature_explicit_sample_size
  (pillar := "gravity-holography")
  (source := "Own sample size: in a diamond of one Hubble time, 33,200 random events tell expanding from flat 4D space, each with an error of at most 1 in 20, by the share of ordered pairs alone. Tail: Hoeffding.")
  (grade := special_case "upright diamonds, H T = 1, fixed number N >= 33200")
  (axioms := [])
  (not_verified := "That fewer events don't suffice, an unknown size of the diamond, other curvature, a random number of events, and any observation.")

headline_scope PhysProof.NeuralControl.q30_flow_step_sound
  (pillar := "classical-pde")
  (source := "Own bound on whole numbers: one decision of 0.2 time units, with a disturbance, encloses every motion of the ideal pendulum equation that starts in a cell, also between the two samples.")
  (grade := clauses "one step, result marked ok, constant torque")
  (axioms := [])
  (not_verified := "That a motion exists, friction, motor delay, overflow of machine numbers, a check of any network, and any real pendulum.")

headline_scope PhysProof.NeuralControl.mlp64x64_seed101_swingup_from_start_box
  (pillar := "classical-pde")
  (source := "Own: one trained network of 5,001 whole numbers swings up every ideal pendulum within 0.05 of hanging still, in at most 96 decisions, and then holds it within 0.3 of upright, with a disturbance.")
  (grade := clauses "one network, one start box, rounded sensors, ideal pendulum")
  (axioms := [])
  (not_verified := "Starts outside the box, friction, motor delay, overflow of machine numbers, limits on the swing before it arrives, coming to rest, and any real pendulum.")

headline_scope PhysProof.Gravity.SameFactorForMatter.same_factor_of_exchange
  (pillar := "gravity-holography")
  (source := "Jacobson (1995) for the heat rule on local horizons. The step for two kinds of matter that swap energy is ours.")
  (grade := clauses "heat rule for both kinds, swap that is no gradient")
  (axioms := [])
  (not_verified := "The heat rule itself, and that known kinds of matter swap energy this way. Each kind has one constant factor from the start.")

headline_scope PhysProof.Gravity.ExactEntropyNoArea.no_area_term
  (pillar := "gravity-holography")
  (source := "The exact rules are those of Casini (2004). That one common limit per area and fading sharing leave wide plates no entropy per area is our addition.")
  (grade := clauses "exact rules at every size, one limit for all stacks")
  (axioms := [])
  (not_verified := "Entropy of other kinds, such as a constant, stays possible. Says nothing if the rules stop at a smallest length.")

/--
error: headline_scope failed: the axiom footprint of 'PhysProof.mass_gap_universality_unconditional' is
not the one written.
  kernel closure (non-standard axioms): ["PhysProof.constructive_yang_mills_existence_axiom"]
  written in the ledger line:           []
  in the closure but not written:       ["PhysProof.constructive_yang_mills_existence_axiom"]
  written but not in the closure:       []
Update the line, and re-read its grade: a changed footprint can change what the theorem is
conditional on.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.mass_gap_universality_unconditional
  (pillar := "qft-gauge-geometry") (source := "Control: a headline that rests on axioms, written as pure.")
  (grade := conditional_on "control") (axioms := [])

/--
error: headline_scope failed: the axiom footprint of 'PhysProof.stones_theorem_unconditional'
is not the one written.
  kernel closure (non-standard axioms): []
  written in the ledger line:           ["PhysProof.compact_simple_classification"]
  in the closure but not written:       []
  written but not in the closure:       ["PhysProof.compact_simple_classification"]
Update the line, and re-read its grade: a changed footprint can change what the theorem is
conditional on.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.stones_theorem_unconditional
  (pillar := "qft-gauge-geometry") (source := "Control: a pure headline, written with an axiom.")
  (grade := clauses "control") (axioms := ["PhysProof.compact_simple_classification"])

/--
error: headline_scope failed: 'PhysProof.yang_mills_existence_and_mass_gap' is graded 'clauses', which claims
content of the source result, but `grind` proves its statement without its own proof
(#probe_degenerate). Grade it 'toy_model' and name what it is about.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.yang_mills_existence_and_mass_gap
  (pillar := "qft-gauge-geometry")
  (source := "Control: a content-claiming grade on a statement a cheap tactic proves.")
  (grade := clauses "control")
  (axioms := ["PhysProof.compact_simple_classification"])

/--
error: headline_scope failed: 'PhysProof.yang_mills_existence_and_mass_gap_of_axiom' is
graded 'whole', which claims the full source result, but its proof rests on
["PhysProof.constructive_yang_mills_existence_axiom"]. Grade it 'conditional_on' and name what
it is conditional on.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.yang_mills_existence_and_mass_gap_of_axiom
  (pillar := "qft-gauge-geometry")
  (source := "Control: the whole grade on a headline that rests on axioms.")
  (grade := whole)
  (axioms := ["PhysProof.constructive_yang_mills_existence_axiom"])

assert_headline_scope_count 473

/--
info: PhysProof.yang_mills_existence_and_mass_gap (toy_model): closed by `grind`
PhysProof.exists_nontrivial_wightmanTheory (toy_model): unused _os
PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_bg_free_certificate (special_case): closed by `trivial`
PhysProof.Validation.RawData.StorzSuperconductingBellCert.storz_superconducting_bell_certificate (special_case): closed by `trivial`
PhysProof.Validation.RawData.LandauerRawTrajectoryCert.landauer_raw_trajectory_certificate (special_case): closed by `trivial`
PhysProof.Validation.RawData.LvkKerrAreaCert.c2_lvk_kerr_area_e35_certificate (special_case): closed by `trivial`
PhysProof.Validation.RawData.CosmologyLDLCert.c4_cosmology_ldlt_e35_certificate (special_case): closed by `trivial`
PhysProof.Validation.RawData.QpuShotCert.c5_qpu_dual_sdp_e35_certificate (special_case): closed by `trivial`
PhysProof.Validation.RawData.AlphaRecoilTabletopCert.alpha_recoil_tabletop_certificate (special_case): closed by `trivial`
PhysProof.TheoryCerts.Mvw2Pilot.cert_bundle_all_controls_pass (special_case): closed by `trivial`
PhysProof.TheoryCerts.UvZPrimeLeptoquark.cert_bundle_all_controls_pass (special_case): closed by `trivial`
PhysProof.multivariate_UAT_relu_mlp_certified (clauses): unused _hK_nontrivial
PhysProof.NeuralControl.DuffingCert.duffing_1lsb_tamper_rejected (special_case): closed by `trivial`
PhysProof.NeuralControl.DuffingCert.duffing_passive_u0_rejected (special_case): closed by `trivial`
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags
