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

/-! Headline Scope Ledger — Graded scope and kernel axiom ledger for 243 root headlines (282 total with Wave1/2A/2A2/2B/2B2/2C/3/DeepMind). -/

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

headline_scope PhysProof.yang_mills_existence_and_mass_gap_of_axioms
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000), Quantum Yang-Mills Theory (Clay problem statement): a \
    nontrivial quantum Yang-Mills theory with a mass gap exists for every compact simple G. Open.")
  (grade := toy_model "assumes the Yang-Mills fields axiom and the OS family axiom")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_family_axiom"
  ])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

headline_scope PhysProof.yang_mills_3d_mass_gap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Mass gap of three-dimensional Yang-Mills theory, as named. No established theorem \
    identified: the cited Magnen, Rivasseau and Seneor (1993) paper constructs YM_4 with an \
    infrared cutoff.")
  (grade := toy_model "free scalar copied to every index; 4D, not 3D Yang-Mills")
  (axioms := ["PhysProof.compact_simple_classification"])
  (not_verified := "Any gauge theory, and any theory in three dimensions. The witness is a free \
    scalar field in four dimensions, copied to every index.")

headline_scope PhysProof.OS_massGap_implies_Wightman_massGap_of_family_axiom
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Schrader (1975), Axioms for Euclidean Green's Functions II, \
    with the standard corollary that exponential clustering gives a mass gap.")
  (grade := conditional_on "one-scalar-field case of the OS family axiom")
  (axioms := ["PhysProof.os_reconstruction_family_axiom"])
  (not_verified := "Anything but one real scalar field. The 1975 theorem itself is assumed as an axiom, not proved. The only example: the free field (PP-0342).")

headline_scope PhysProof.os_reconstruction_with_mass_gap_of_family_axiom
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Schrader (1975), Axioms for Euclidean Green's Functions II, \
    with the standard corollary that exponential clustering gives a mass gap.")
  (grade := conditional_on "one-scalar-field case of the OS family axiom")
  (axioms := ["PhysProof.os_reconstruction_family_axiom"])
  (not_verified := "Anything but one real scalar field. The 1975 theorem itself is assumed as an axiom, not proved. The only example: the free field (PP-0342).")

headline_scope PhysProof.FreeSchwinger.freeField_meets_reconstruction_hypotheses
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Schrader (1975), axioms with linear growth, checked for the free \
    massive scalar field in four dimensions; free covariance as in Glimm and Jaffe (1987).")
  (grade := whole)
  (axioms := [])
  (not_verified := "Real test functions. That no rate above m works is not proved. The \
    measure form of Glimm and Jaffe (OS0-OS4) is not stated.")

headline_scope PhysProof.lattice_to_wightman_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Continuum limit of lattice Yang-Mills theory as a Wightman theory with a mass \
    gap, as the name suggests. Open; no established theorem identified.")
  (grade := toy_model "free scalar copied to every index; uses no lattice")
  (axioms := ["PhysProof.compact_simple_classification"])
  (not_verified := "Any use of a lattice. The statement mentions no lattice theory, action or \
    limit, only that some gapped 4D theory with these indices exists.")

headline_scope PhysProof.lattice_to_wightman_unconditional_strong
  (pillar := "qft-gauge-geometry")
  (source := "Continuum limit of lattice Yang-Mills theory as a Wightman theory with a mass \
    gap, as the name suggests. Open; no established theorem identified.")
  (grade := toy_model "free scalar copied to every index; uses no lattice")
  (axioms := ["PhysProof.compact_simple_classification"])
  (not_verified := "Any use of a lattice. No lattice theory, action or limit is mentioned. \
    The positive-norm clause adds nothing: it follows from non-triviality.")

headline_scope PhysProof.Constructive.yang_mills_continuum_limit_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Continuum limit of four-dimensional lattice Yang-Mills theory with a mass gap \
    surviving the limit. Open; Balaban's papers give ultraviolet stability only.")
  (grade := toy_model "equivalent to exists D, 0 < D; no YM object; _G unused")
  (axioms := [])

headline_scope PhysProof.OS_reconstruction_unconditional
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
  (grade := conditional_on "= wightman_reconstruction_antiunitary_axiom; no Fermi fields")
  (axioms := [
    "PhysProof.wightman_forward_tube_analyticity_axiom",
    "PhysProof.wightman_reconstruction_antiunitary_axiom"
  ])
  (not_verified := "The proof of the field law from Wightman functions. Stated only for \
    fields that commute at spacelike separation, so Fermi fields are not covered.")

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

headline_scope PhysProof.su5_embedding_anomaly_stabilizer_with_mass_gap_axioms
  (pillar := "qft-gauge-geometry")
  (source := "Georgi and Glashow (1974) SU(5) unification (SM/Z6 embedding, anomaly freedom, \
    adjoint-VEV stabilizer) together with the Jaffe-Witten mass gap at G = SU(5).")
  (grade := toy_model "mass gap = YM and OS axioms; other clauses proved")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_family_axiom"
  ])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

headline_scope PhysProof.grand_unified_proof_spin10_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Baez and Huerta (2010): the Spin(10) square; plus irreducible 16-dim chiral spinors with zero cubic \
    anomaly (particle content not proved), and the Jaffe-Witten mass gap at G = Spin(10).")
  (grade := toy_model "mass gap = YM and OS axioms; BH square concrete")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_family_axiom"
  ])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

headline_scope PhysProof.mass_gap_universality_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000) existence and mass gap, taken from the YM axiom for SU(3), \
    SU(5) and Spin(10) one by one. Nothing relates the three gaps.")
  (grade := toy_model "YM and OS axioms applied to three groups")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_family_axiom"
  ])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

headline_scope PhysProof.grand_unified_bootstrap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "PhysProof's own list of separate claims, not a literature theorem: QCD \
    mass gap, SU(5) anomaly freedom, a gap test on lists of integers, and mere existence of numbers with S <= A/(4G).")
  (grade := toy_model "conj 4 floor witness; conj 1 = YM and OS axioms; toy gap")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_family_axiom"
  ])
  (not_verified := "Operator product expansion; perturbation theory beyond one two-point shape; \
    uniqueness of the limit; one theory for all orders; spins of dependent fields.")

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

headline_scope PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
  (pillar := "number-theory-zeta")
  (source := "Berry and Keating (1999), H = xp and the Riemann zeros: a self-adjoint quantization \
    of xp whose eigenvalues are exactly the ordinates of the zeta zeros. Open conjecture.")
  (grade := toy_model "diagonal model; zeros in eigenvalues, no converse, no H=xp")
  (axioms := [])

headline_scope PhysProof.Awareness.physproof_isAware
  (pillar := "empirical-epistemic")
  (source := "The Participatory Proof (PhysProof awareness paper), Theorem 5.6: the PhysProof \
    repository is a Physical Aware System (A1 to A4).")
  (grade := toy_model "stub physproofSystem: Unit state, const [] maps, 0-vs-0 row")
  (axioms := [])

headline_scope PhysProof.Awareness.physproof_isAware_unconditional
  (pillar := "empirical-epistemic")
  (source := "The Participatory Proof (PhysProof awareness paper), Theorem 5.6': the same claim \
    with no axiom dependency.")
  (grade := toy_model "stub physproofSystem; same Prop as physproof_isAware")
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
  (source := "Pyateckii-Shapiro (1951) and Bailey-Crandall (2002) Hot-Spot Lemma: base-b \
    Borel normality holds iff cylinder densities are uniformly bounded by C / b^k.")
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

/--
error: headline_scope failed: the axiom footprint of 'PhysProof.cpt_theorem_unconditional' is
not the one written.
  kernel closure (non-standard axioms): ["PhysProof.wightman_forward_tube_analyticity_axiom",
    "PhysProof.wightman_reconstruction_antiunitary_axiom"]
  written in the ledger line:           []
  in the closure but not written:       ["PhysProof.wightman_forward_tube_analyticity_axiom",
    "PhysProof.wightman_reconstruction_antiunitary_axiom"]
  written but not in the closure:       []
Update the line, and re-read its grade: a changed footprint can change what the theorem is
conditional on.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.cpt_theorem_unconditional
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
error: headline_scope failed: 'PhysProof.yang_mills_existence_and_mass_gap_of_axioms' is
graded 'whole', which claims the full source result, but its proof rests on
["PhysProof.constructive_yang_mills_existence_axiom",
"PhysProof.os_reconstruction_family_axiom"]. Grade it 'conditional_on' and name what
it is conditional on.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.yang_mills_existence_and_mass_gap_of_axioms
  (pillar := "qft-gauge-geometry")
  (source := "Control: the whole grade on a headline that rests on axioms.")
  (grade := whole)
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_family_axiom"
  ])

assert_headline_scope_count 243

/--
info: PhysProof.yang_mills_existence_and_mass_gap (toy_model): closed by `grind`
PhysProof.Constructive.yang_mills_continuum_limit_unconditional (toy_model): unused _G
PhysProof.OS_reconstruction_unconditional (toy_model): unused _os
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
