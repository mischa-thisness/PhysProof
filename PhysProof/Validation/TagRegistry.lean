import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.HeadlineScope
import PhysProof.Util.ProbePremises
import PhysProof.Validation.HeadlineScopeLedger
import PhysProof.Analysis.UnboundedOperator.BorelGradeUnbounded
import PhysProof.Foundations.QuantumDarwinism.DensityOperator
import PhysProof.Foundations.QuantumDarwinism.FiniteQuantumPGMDecoding
import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation
import PhysProof.Foundations.ComputableAnalysis.NeuralGapDetection
import PhysProof.Foundations.ComputableAnalysis.NeuralApproximation
import PhysProof.Foundations.ComputableAnalysis.CybenkoLemma1
import PhysProof.Physics.QFT.FreeField.FockSpace
import PhysProof.Physics.QFT.FreeField.ScalarField
import PhysProof.Physics.QFT.FreeField.ScalarMassGapConstruction
import PhysProof.Physics.QFT.FreeField.FreeScalarJointAnalyticity
import PhysProof.Physics.QFT.FreeField.PCTStatementControls
import PhysProof.Geometry.FiberBundle.LocalTriviality
import PhysProof.Topology.StacksCoreCover
import PhysProof.Foundations.Awareness.Rich
import PhysProof.Foundations.Awareness.RichWitness
import PhysProof.Foundations.Metatheory.SheafOfSorries
import PhysProof.CategoryTheory.CechSetCohomology
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Foundations.ComputableAnalysis.FiniteDimSpectral
import PhysProof.Physics.QFT.Constructive.HaarPointExpectation
import PhysProof.Validation.Omnibus
import PhysProof.Validation.StacksLabelFidelityTest
import PhysProof.Algebra.LieGroup.SOConnectivity
import PhysProof.Foundations.AlgorithmicInfo.BusyBeaver
import PhysProof.Foundations.AlgorithmicInfo.BusyBeaverHardwareBridge
import PhysProof.Foundations.Complexity.CellProbeCleanRoom0
import PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge
import PhysProof.Foundations.InformationThermodynamics.SpaceBoundedCellProbeThermo
import PhysProof.Foundations.InformationTheory.SourceCodingItsCryptoBridge
import PhysProof.Physics.Classical.Symplectic.Integrators
import PhysProof.Physics.Classical.Symplectic.ShadowHamiltonian
import PhysProof.Physics.Classical.Symplectic.NegativeControls
import PhysProof.Physics.Classical.DiscreteMechanics.DiscreteNoether
import PhysProof.Targets.NeuralControl.DuffingCert.Theorem
import PhysProof.Targets.NeuralControl.KernelReplay.AlphaCrown
import PhysProof.Targets.NeuralControl.AlphaCrownBridge
import PhysProof.Targets.NeuralControl.SDPCrown.EllipsoidTheory
import PhysProof.Targets.NeuralControl.SDPCrown.KernelWitness
import PhysProof.Foundations.QuantumCrypto.TwoUniversalHash
import PhysProof.Foundations.QuantumCrypto.ClassicalLHL
import PhysProof.Foundations.QuantumCrypto.CQTraceDistance
import PhysProof.Foundations.QuantumCrypto.AuthenticatedPAComposition
import PhysProof.Foundations.QuantumCrypto.RenyiPrivacyAmplification
import PhysProof.Analysis.SpectralTheory.CompactFredholmBridge
import PhysProof.Foundations.Metatheory.TheoremIsoHash
import PhysProof.Validation.RawData.MicroKernel
import PhysProof.Validation.RawData.BellBridge
import PhysProof.NumberTheory.Pi.BorelNormality
import PhysProof.NumberTheory.Pi.BaileyCrandall
import PhysProof.NumberTheory.Pi.SahaSinhaSeries
import PhysProof.NumberTheory.Pi.DigitDecidability
import PhysProof.NumberTheory.Pi.HotSpotPolylog
import PhysProof.NumberTheory.Pi.HypothesisABarrier
import PhysProof.NumberTheory.Pi.NormalWitness
import PhysProof.NumberTheory.Pi.PiExponentBridge
import PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge
import PhysProof.Physics.QFT.FreeField.FreeSchwingerOSAxioms

/-! Permanent `PP-XXXX` Tag Registry — Assigns unique `PP-XXXX` tags, `@[phys_tier]` purity pins, `@[lit_ref]` citations, and `0F5X` premise witnesses. -/

set_option linter.style.longLine false

namespace PhysProof.TagRegistry

add_to_phys_tag "PP-0001" "YM target (cond)" PhysProof.yang_mills_existence_and_mass_gap
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.yang_mills_existence_and_mass_gap
add_to_lit_ref YM "Clay §1" "problem statement" PhysProof.yang_mills_existence_and_mass_gap
add_to_lit_ref WIKIDATA "Q804838" "Yang-Mills mass gap" PhysProof.yang_mills_existence_and_mass_gap

add_to_phys_tag "PP-0002" "YM target (uncond)" PhysProof.yang_mills_existence_and_mass_gap_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.yang_mills_existence_and_mass_gap_unconditional
add_to_lit_ref YM "Clay §1" "unconditional form" PhysProof.yang_mills_existence_and_mass_gap_unconditional
add_to_lit_ref WIKIDATA "Q804838" "Yang-Mills mass gap" PhysProof.yang_mills_existence_and_mass_gap_unconditional

add_to_phys_tag "PP-0003" "YM 3D stand-in" PhysProof.yang_mills_3d_mass_gap_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.yang_mills_3d_mass_gap_unconditional
add_to_lit_ref DOI "10.1007/BF02097397" "cited YM4 paper" PhysProof.yang_mills_3d_mass_gap_unconditional

add_to_phys_tag "PP-0004" "continuum stand-in" PhysProof.Constructive.yang_mills_continuum_limit_unconditional
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.Constructive.yang_mills_continuum_limit_unconditional
add_to_lit_ref YM "continuum limit" "stand-in witness" PhysProof.Constructive.yang_mills_continuum_limit_unconditional

add_to_phys_tag "PP-0005" "OS recon witness" PhysProof.OS_reconstruction_unconditional
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.OS_reconstruction_unconditional
add_to_lit_ref OS "CMP 42 (1975)" "free-field witness" PhysProof.OS_reconstruction_unconditional
add_to_lit_ref WIKIDATA "Q7107775" "OS axioms" PhysProof.OS_reconstruction_unconditional

add_to_phys_tag "PP-0006" "Stone bijection" PhysProof.stones_theorem_unconditional
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.stones_theorem_unconditional
add_to_lit_ref WIKIDATA "Q7618991" "Stone's theorem" PhysProof.stones_theorem_unconditional
add_to_lit_ref RS "I VIII.7-8" "generator bijection" PhysProof.stones_theorem_unconditional

add_to_phys_tag "PP-0007" "transfer matrix" PhysProof.Constructive.temporalTransferMatrix_positive_unconditional
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.Constructive.temporalTransferMatrix_positive_unconditional
add_to_lit_ref OS "OS 1978" "lattice transfer" PhysProof.Constructive.temporalTransferMatrix_positive_unconditional

add_to_phys_tag "PP-0008" "CPT theorem" PhysProof.cpt_theorem_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.cpt_theorem_unconditional
add_to_lit_ref SW "§4-3" "PCT theorem" PhysProof.cpt_theorem_unconditional
add_to_lit_ref WIKIDATA "Q260060" "CPT symmetry" PhysProof.cpt_theorem_unconditional

add_to_phys_tag "PP-0009" "SU(5) anomaly" PhysProof.anomaly_cancels_su5
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.anomaly_cancels_su5
add_to_lit_ref DOI "10.1103/PhysRevLett.32.438" "SU(5) 5bar+10" PhysProof.anomaly_cancels_su5

add_to_phys_tag "PP-0010" "grav anomaly" PhysProof.gravitational_anomaly_cancels
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.gravitational_anomaly_cancels
add_to_lit_ref DOI "10.1103/PhysRevLett.32.438" "Tr(Y)=0 numerals" PhysProof.gravitational_anomaly_cancels

add_to_phys_tag "PP-0011" "GUP SU(5)" PhysProof.grand_unified_proof_su5_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.grand_unified_proof_su5_unconditional
add_to_lit_ref DOI "10.1103/PhysRevLett.32.438" "Georgi-Glashow" PhysProof.grand_unified_proof_su5_unconditional

add_to_phys_tag "PP-0012" "GUP Spin(10)" PhysProof.grand_unified_proof_spin10_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.grand_unified_proof_spin10_unconditional
add_to_lit_ref ARXIV "0904.1556" "Baez-Huerta square" PhysProof.grand_unified_proof_spin10_unconditional

add_to_phys_tag "PP-0013" "mass gap univ" PhysProof.mass_gap_universality_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.mass_gap_universality_unconditional
add_to_lit_ref YM "Clay §1" "SU3/SU5/Spin10" PhysProof.mass_gap_universality_unconditional

add_to_phys_tag "PP-0014" "GUP bootstrap" PhysProof.grand_unified_bootstrap_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.grand_unified_bootstrap_unconditional
add_to_lit_ref ITFROMBIT "GUP synthesis" "4-conjunct loop" PhysProof.grand_unified_bootstrap_unconditional

add_to_phys_tag "PP-0015" "It from Bit" PhysProof.it_from_bit
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.it_from_bit
add_to_lit_ref ITFROMBIT "Wheeler 1990" "finite BF model" PhysProof.it_from_bit

add_to_phys_tag "PP-0016" "BF kernel sim" PhysProof.kernel_simulable_by_bf
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.kernel_simulable_by_bf
add_to_lit_ref ARXIV "2403.14064" "Lean4Lean target" PhysProof.kernel_simulable_by_bf

add_to_phys_tag "PP-0017" "BF gap detector" PhysProof.gapDetectorUnary_correct
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.gapDetectorUnary_correct
add_to_lit_ref ITFROMBIT "unary BF" "List Nat spec" PhysProof.gapDetectorUnary_correct

add_to_phys_tag "PP-0018" "Berry-Keating" PhysProof.RiemannHypothesis.berryKeatingConjecture
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.RiemannHypothesis.berryKeatingConjecture
add_to_lit_ref WIKIDATA "Q205966" "Riemann hypothesis" PhysProof.RiemannHypothesis.berryKeatingConjecture
add_to_lit_ref DLMF "25.10" "zeta zeros" PhysProof.RiemannHypothesis.berryKeatingConjecture
add_to_lit_ref DOI "10.1137/S0036144598347497" "H=xp conjecture" PhysProof.RiemannHypothesis.berryKeatingConjecture

add_to_phys_tag "PP-0019" "BK diagonal" PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
add_to_lit_ref DLMF "25.10" "diagonal witness" PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
add_to_lit_ref DOI "10.1137/S0036144598347497" "forward model" PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional

add_to_phys_tag "PP-0020" "AWARENESS A1-A4" PhysProof.Awareness.physproof_isAware
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Awareness.physproof_isAware
add_to_lit_ref AWARENESS "Thm 5.6" "stub witness" PhysProof.Awareness.physproof_isAware

add_to_phys_tag "PP-0021" "AWARENESS uncond" PhysProof.Awareness.physproof_isAware_unconditional
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Awareness.physproof_isAware_unconditional
add_to_lit_ref AWARENESS "Thm 5.6'" "axiom-free stub" PhysProof.Awareness.physproof_isAware_unconditional

add_to_phys_tag "PP-0022" "QCU state period" PhysProof.CyclicUniverse.psi_periodic
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.CyclicUniverse.psi_periodic
add_to_lit_ref ARXIV "2605.30405" "§II periodicity" PhysProof.CyclicUniverse.psi_periodic

add_to_phys_tag "PP-0023" "QCU irrational" PhysProof.CyclicUniverse.no_period_of_irrational
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.CyclicUniverse.no_period_of_irrational
add_to_lit_ref ARXIV "2605.30405" "§II no return" PhysProof.CyclicUniverse.no_period_of_irrational

add_to_phys_tag "PP-0024" "QCU S_QB period" PhysProof.CyclicUniverse.SQB_periodic
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.CyclicUniverse.SQB_periodic
add_to_lit_ref ARXIV "2605.30405" "§III S_QB" PhysProof.CyclicUniverse.SQB_periodic

add_to_phys_tag "PP-0025" "QCU combined" PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
add_to_lit_ref ARXIV "2605.30405" "§IV periodic" PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe

add_to_phys_tag "PP-0026" "QCU BB window" PhysProof.CyclicUniverse.bb_window_nonempty
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.CyclicUniverse.bb_window_nonempty
add_to_lit_ref ARXIV "2605.30405" "§IV numerals" PhysProof.CyclicUniverse.bb_window_nonempty

add_to_phys_tag "PP-0027" "Landauer L6-L2" PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound
add_to_lit_ref DOI "10.1088/1367-2630/16/10/103011" "Reeb-Wolf Landauer" PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound
add_to_lit_ref DOI "10.1147/rd.53.0183" "Landauer 1961 bound" PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound

add_to_phys_tag "PP-0028" "OTP secrecy coding" PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length
add_to_lit_ref DOI "10.1002/j.1538-7305.1948.tb01338.x" "Shannon 1948 coding" PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length
add_to_lit_ref DOI "10.1002/j.1538-7305.1949.tb00928.x" "Shannon 1949 secrecy" PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length

add_to_phys_tag "PP-0029" "SoC B-bit horizon" PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound
add_to_lit_ref BIB "PhysProof2026" "BitVec RTL horizon" PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound

add_to_phys_tag "PP-0030" "Störmer-Verlet symp" PhysProof.Symplectic.stormerVerlet_contDiff_isSymplectic
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.stormerVerlet_contDiff_isSymplectic
add_to_lit_ref DOI "10.1007/3-540-30666-8" "HLW 2006 VI.3" PhysProof.Symplectic.stormerVerlet_contDiff_isSymplectic

add_to_phys_tag "PP-0031" "Yoshida 4th symp" PhysProof.Symplectic.yoshida4_contDiff_isSymplectic
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.yoshida4_contDiff_isSymplectic
add_to_lit_ref DOI "10.1016/0375-9601(90)90092-3" "Yoshida 1990 Eq.2.11" PhysProof.Symplectic.yoshida4_contDiff_isSymplectic

add_to_phys_tag "PP-0032" "HO shadow H bound" PhysProof.Symplectic.verletHO_energy_bounded_all_time
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.verletHO_energy_bounded_all_time
add_to_lit_ref DOI "10.1007/3-540-30666-8" "HLW 2006 IX.3" PhysProof.Symplectic.verletHO_energy_bounded_all_time

add_to_phys_tag "PP-0033" "Discrete Noether" PhysProof.DiscreteMechanics.discrete_noether_telescoping
add_to_phys_tier kernel_pure "classical-pde" PhysProof.DiscreteMechanics.discrete_noether_telescoping
add_to_lit_ref DOI "10.1017/S096249290100006X" "Marsden-West 1.3.3" PhysProof.DiscreteMechanics.discrete_noether_telescoping

add_to_phys_tag "PP-0034" "Duffing ZOH ReLU ctrl" PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability
add_to_lit_ref BIB "PhysProof2026" "Q4.11 CROWN 592-cell" PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability

add_to_phys_tag "PP-0035" "Hensen 2015 E4 Bell" PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge
add_to_lit_ref DOI "10.1038/nature15759" "Hensen 2015 Fig. 4a" PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge
add_to_lit_ref ARXIV "1510.07233" "Elkouss-Wehner tail" PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge

add_to_phys_tag "PP-0036" "SDP-CROWN l2 bound" PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb
add_to_lit_ref ARXIV "2506.06665" "SDP-CROWN Thm. 4.1" PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb

add_to_phys_tag "PP-0037" "Auth PA composition" PhysProof.Foundations.QuantumCrypto.authenticated_pa_composable_security
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Foundations.QuantumCrypto.authenticated_pa_composable_security
add_to_lit_ref ARXIV "2610.30645" "QKD-M1 PA+MAC comp" PhysProof.Foundations.QuantumCrypto.authenticated_pa_composable_security

add_to_phys_tag "PP-0038" "HS Fredholm alt" PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative
add_to_lit_ref ARXIV "2609.32561" "Evans App D Thm 5" PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative

add_to_phys_tag "PP-0039" "Auth CQ Renyi PA" PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security
add_to_lit_ref ARXIV "2105.05342" "Dupuis Thm 8 CQ PA" PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security
add_to_lit_ref ARXIV "2610.30645" "QKD-M1 PA+MAC comp" PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security

add_to_phys_tag "PP-0101" "Borel spectral" PhysProof.BorelPVM.spectral_theoremB_operator
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.BorelPVM.spectral_theoremB_operator
add_to_lit_ref WIKIDATA "Q1425077" "spectral theorem" PhysProof.BorelPVM.spectral_theoremB_operator

add_to_phys_tag "PP-0102" "Weyl perturbation" PhysProof.WeylPerturbation.weyl
add_to_phys_tier kernel_pure "classical-pde" PhysProof.WeylPerturbation.weyl
add_to_lit_ref BHATIA "VI.2.1" "eigenvalue bound" PhysProof.WeylPerturbation.weyl

add_to_phys_tag "PP-0103" "SSA von Neumann" PhysProof.QuantumDarwinism.strongSubadditivity
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumDarwinism.strongSubadditivity
add_to_lit_ref WIKIDATA "Q7624733" "strong subadditivity" PhysProof.QuantumDarwinism.strongSubadditivity

add_to_phys_tag "PP-0104" "shallow ReLU UAT" PhysProof.ShallowRelu.approx_of_continuous
add_to_phys_tier kernel_pure "classical-pde" PhysProof.ShallowRelu.approx_of_continuous
add_to_lit_ref WIKIDATA "Q1197626" "universal approx" PhysProof.ShallowRelu.approx_of_continuous

add_to_phys_tag "PP-0105" "multivariate UAT" PhysProof.multivariate_UAT_relu_mlp_certified
add_to_phys_tier kernel_pure "classical-pde" PhysProof.multivariate_UAT_relu_mlp_certified
add_to_lit_ref WIKIDATA "Q1197626" "ReLU MLP UAT" PhysProof.multivariate_UAT_relu_mlp_certified

add_to_phys_tag "PP-0106" "Cybenko Jordan" PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace
add_to_phys_tier kernel_pure "classical-pde" PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace
add_to_lit_ref WIKIDATA "Q1197626" "Cybenko Lemma 1" PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace

add_to_phys_tag "PP-0107" "Bose Fock CCR" PhysProof.BoseFockSpace.ccr
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.BoseFockSpace.ccr
add_to_lit_ref SW "Fock CCR" "[a,a*]=<f,g>" PhysProof.BoseFockSpace.ccr

add_to_phys_tag "PP-0108" "Fermi Fock CAR" PhysProof.FermiFockSpace.car
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.FermiFockSpace.car
add_to_lit_ref SW "Fock CAR" "{c,c*}=<f,g>" PhysProof.FermiFockSpace.car

add_to_phys_tag "PP-0109" "Pauli exclusion" PhysProof.FermiFockSpace.pauli_exclusion
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.FermiFockSpace.pauli_exclusion
add_to_lit_ref WIKIDATA "Q181258" "Pauli exclusion" PhysProof.FermiFockSpace.pauli_exclusion

add_to_phys_tag "PP-0110" "1-particle sep" PhysProof.OneParticleSpace.separableSpace
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.OneParticleSpace.separableSpace
add_to_lit_ref GJ "free scalar" "separable H1" PhysProof.OneParticleSpace.separableSpace

add_to_phys_tag "PP-0111" "free locality" PhysProof.freeScalarField_locality_iff_im_massShell_inner_eq_zero
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.freeScalarField_locality_iff_im_massShell_inner_eq_zero
add_to_lit_ref SW "Wightman W3" "spacelike comm" PhysProof.freeScalarField_locality_iff_im_massShell_inner_eq_zero

add_to_phys_tag "PP-0112" "bundle path sub" PhysProof.LocallyTrivialPrincipalBundle.exists_subdivision_along_path
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.LocallyTrivialPrincipalBundle.exists_subdivision_along_path
add_to_lit_ref WIKIDATA "Q1425129" "principal bundle" PhysProof.LocallyTrivialPrincipalBundle.exists_subdivision_along_path

add_to_phys_tag "PP-0113" "bundle 09UV shrk" PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
add_to_lit_ref STACKS "09UV" "bundle shrinking" PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
add_to_lit_ref WIKIDATA "Q1425129" "principal bundle" PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement

add_to_phys_tag "PP-0114" "Cech H0 gluing" PhysProof.CategoryTheory.CechSet.gluingProperty_holds
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.CategoryTheory.CechSet.gluingProperty_holds
add_to_lit_ref WIKIDATA "Q1095535" "Cech cohomology" PhysProof.CategoryTheory.CechSet.gluingProperty_holds
add_to_lit_ref ELEPHANT "§6 Prop 6.1" "degree-0 gluing" PhysProof.CategoryTheory.CechSet.gluingProperty_holds

add_to_phys_tag "PP-0115" "Cech H1 triangle" PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
add_to_lit_ref WIKIDATA "Q1095535" "H1 hollow tri" PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
add_to_lit_ref ELEPHANT "§6 Prop 6.2" "nontrivial H1" PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle

add_to_phys_tag "PP-0116" "Cech H2 tetra" PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron
add_to_lit_ref WIKIDATA "Q1095535" "H2 hollow tet" PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron
add_to_lit_ref ELEPHANT "§6 Prop 6.3" "nontrivial H2" PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron

add_to_phys_tag "PP-0117" "Rich AWARENESS" PhysProof.Awareness.physproof_isAwareRich
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Awareness.physproof_isAwareRich
add_to_lit_ref AWARENESS "Rich A1-A4" "BF concrete sys" PhysProof.Awareness.physproof_isAwareRich

add_to_phys_tag "PP-0118" "thermostat sep" PhysProof.Awareness.declared_strictly_below_rich
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Awareness.declared_strictly_below_rich
add_to_lit_ref AWARENESS "model sep" "stub < rich" PhysProof.Awareness.declared_strictly_below_rich

add_to_phys_tag "PP-0119" "refute dyadic L2" PhysProof.ProjectionValuedMeasure.weighted_stepFun_L2_convergence_refuted
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.ProjectionValuedMeasure.weighted_stepFun_L2_convergence_refuted

add_to_phys_tag "PP-0120" "refute bisection" PhysProof.bisectLimit_is_eigenvalue_hypothesis_yields_false
add_to_phys_tier kernel_pure "classical-pde" PhysProof.bisectLimit_is_eigenvalue_hypothesis_yields_false

add_to_phys_tag "PP-0121" "refute all-minor" PhysProof.hminors_forall_threshold_unsatisfiable
add_to_phys_tier kernel_pure "classical-pde" PhysProof.hminors_forall_threshold_unsatisfiable

add_to_phys_tag "PP-0122" "refute Haar b=0" PhysProof.WilsonGibbs.haar_point_refutes_positivity
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.WilsonGibbs.haar_point_refutes_positivity

add_to_phys_tag "PP-0123" "refute unres SRT" PhysProof.Awareness.bf_unrestrictedSRT_false
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Awareness.bf_unrestrictedSRT_false

add_to_phys_tag "PP-0124" "omnibus 262" PhysProof.validation_omnibus_conj
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.validation_omnibus_conj

add_to_phys_tag "PP-0125" "Stacks fidelity" PhysProof.stacksFidelity_falsifies_label_means_scope
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.stacksFidelity_falsifies_label_means_scope
add_to_lit_ref ARXIV "2509.22908" "vericoding band" PhysProof.stacksFidelity_falsifies_label_means_scope

add_to_phys_tag "PP-0126" "PGM Holevo bound" PhysProof.QuantumDarwinism.FiniteQuantumPGMDecoding.pgm_error_le_holevoDeficit
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumDarwinism.FiniteQuantumPGMDecoding.pgm_error_le_holevoDeficit

add_to_phys_tag "PP-0127" "Strong QD -> iso SBS" PhysProof.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation.strongQD_isometricSBS_approximation
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation.strongQD_isometricSBS_approximation
add_to_lit_ref DOI "10.1103/PhysRevLett.122.010403" "quant. iso SBS" PhysProof.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation.strongQD_isometricSBS_approximation
add_to_lit_ref ARXIV "1803.08936" "quant. iso SBS ext." PhysProof.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation.strongQD_isometricSBS_approximation

add_to_phys_tag "PP-0128" "4D polydisc Goursat" PhysProof.FreeScalarJointAnalyticity.analyticOnNhd_of_differentiableOn
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.FreeScalarJointAnalyticity.analyticOnNhd_of_differentiableOn

add_to_phys_tag "PP-0129" "free Reeh-Schlieder" PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder
add_to_lit_ref DOI "10.1007/BF02787889" "free local cyclic" PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder
add_to_lit_ref SW "Thm 4-2" "free Reeh-Schlieder" PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder

add_to_phys_tag "PP-0130" "free EoW rigidity" PhysProof.FreeScalarJointAnalyticity.continuation_eqOn_of_real_open
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.FreeScalarJointAnalyticity.continuation_eqOn_of_real_open
add_to_lit_ref SW "§2-5" "free edge of wedge" PhysProof.FreeScalarJointAnalyticity.continuation_eqOn_of_real_open

add_to_phys_tag "PP-0131" "BBFuelSize dom" PhysProof.BusyBeaver.BBFuelSize_eventually_gt
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.BusyBeaver.BBFuelSize_eventually_gt
add_to_lit_ref DOI "10.1002/j.1538-7305.1962.tb00480.x" "Rado 1962 S(n) analog" PhysProof.BusyBeaver.BBFuelSize_eventually_gt
add_to_lit_ref WIKIDATA "Q1427965" "Busy beaver" PhysProof.BusyBeaver.BBFuelSize_eventually_gt

add_to_phys_tag "PP-0132" "KcSettle <= BB" PhysProof.BusyBeaver.KcSettle_le_BBFuel_Kc
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.BusyBeaver.KcSettle_le_BBFuel_Kc
add_to_lit_ref DOI "10.1145/3427361.3427369" "Aaronson 2020" PhysProof.BusyBeaver.KcSettle_le_BBFuel_Kc

add_to_phys_tag "PP-0133" "B-bit < 2^B" PhysProof.BusyBeaver.bitvec_machine_reachability_lt_two_pow
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.BusyBeaver.bitvec_machine_reachability_lt_two_pow

add_to_phys_tag "PP-0134" "64-bit zeroize heat" PhysProof.LandauerSiliconBridge.register_landauer_zeroize_exact_bound
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.LandauerSiliconBridge.register_landauer_zeroize_exact_bound
add_to_lit_ref DOI "10.1088/1367-2630/16/10/103011" "64-lane zeroize" PhysProof.LandauerSiliconBridge.register_landauer_zeroize_exact_bound

add_to_phys_tag "PP-0135" "OTP zero mutual info" PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_zero_mutualInfo
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_zero_mutualInfo
add_to_lit_ref DOI "10.1002/j.1538-7305.1949.tb00928.x" "I(M;C) = 0 exact" PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_zero_mutualInfo

add_to_phys_tag "PP-0136" "MAC61 tag indep" PhysProof.InformationTheory.ItsCryptoBridge.wcMac61_distinct_tags_zero_mutualInfo
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationTheory.ItsCryptoBridge.wcMac61_distinct_tags_zero_mutualInfo
add_to_lit_ref DOI "10.1016/0022-0000(81)90033-7" "Wegman-Carter 1981" PhysProof.InformationTheory.ItsCryptoBridge.wcMac61_distinct_tags_zero_mutualInfo

add_to_phys_tag "PP-0137" "BB beats SoC watchdog" PhysProof.BusyBeaverHardwareBridge.busy_beaver_dominates_soc_watchdog
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.BusyBeaverHardwareBridge.busy_beaver_dominates_soc_watchdog
add_to_lit_ref DOI "10.1002/j.1538-7305.1962.tb00480.x" "Rado 1962 S(n) vs RTL" PhysProof.BusyBeaverHardwareBridge.busy_beaver_dominates_soc_watchdog

add_to_phys_tag "PP-0138" "3-bit RTL tight loop" PhysProof.BusyBeaverHardwareBridge.counterLoopSoc_tight_3bit_horizon
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.BusyBeaverHardwareBridge.counterLoopSoc_tight_3bit_horizon

add_to_phys_tag "PP-0139" "Implicit midpoint" PhysProof.Symplectic.implicitMidpoint_isSymplecticAt
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.implicitMidpoint_isSymplecticAt
add_to_lit_ref DOI "10.1007/3-540-30666-8" "HLW 2006 VI.4" PhysProof.Symplectic.implicitMidpoint_isSymplecticAt

add_to_phys_tag "PP-0140" "Cayley symplectic" PhysProof.Symplectic.cayley_transform_isSymplectic
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.cayley_transform_isSymplectic
add_to_lit_ref DOI "10.1007/3-540-30666-8" "HLW 2006 IV.8" PhysProof.Symplectic.cayley_transform_isSymplectic

add_to_phys_tag "PP-0141" "SO(2) ang momentum" PhysProof.DiscreteMechanics.discrete_rotation_angular_momentum_conservation
add_to_phys_tier kernel_pure "classical-pde" PhysProof.DiscreteMechanics.discrete_rotation_angular_momentum_conservation
add_to_lit_ref DOI "10.1017/S096249290100006X" "Marsden-West 2001" PhysProof.DiscreteMechanics.discrete_rotation_angular_momentum_conservation

add_to_phys_tag "PP-0142" "Euler blowup ctrl" PhysProof.Symplectic.explicitEulerHO_energy_unbounded
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.explicitEulerHO_energy_unbounded
add_to_lit_ref DOI "10.1007/3-540-30666-8" "HLW 2006 I.2" PhysProof.Symplectic.explicitEulerHO_energy_unbounded

add_to_phys_tag "PP-0143" "RK4 non-symp ctrl" PhysProof.Symplectic.rk4HO_not_symplectic
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.rk4HO_not_symplectic
add_to_lit_ref DOI "10.1007/3-540-30666-8" "HLW 2006 VI.4" PhysProof.Symplectic.rk4HO_not_symplectic

add_to_phys_tag "PP-0144" "Adaptive-h break" PhysProof.Symplectic.adaptiveStormerVerletHO_not_symplectic
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.adaptiveStormerVerletHO_not_symplectic
add_to_lit_ref DOI "10.1007/3-540-30666-8" "HLW 2006 VIII.2" PhysProof.Symplectic.adaptiveStormerVerletHO_not_symplectic

add_to_phys_tag "PP-0145" "ZOH reduces to Verlet" PhysProof.NeuralControl.duffingZOHStepReal_eq_stormerVerlet
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.duffingZOHStepReal_eq_stormerVerlet

add_to_phys_tag "PP-0146" "ZOH practical stab" PhysProof.NeuralControl.zoh_practical_stability
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.zoh_practical_stability

add_to_phys_tag "PP-0147" "592-cell CROWN tree" PhysProof.NeuralControl.DuffingCert.duffing_cert_tree_ok
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.DuffingCert.duffing_cert_tree_ok

add_to_phys_tag "PP-0148" "1-LSB tamper rejected" PhysProof.NeuralControl.DuffingCert.duffing_1lsb_tamper_rejected
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.DuffingCert.duffing_1lsb_tamper_rejected

add_to_phys_tag "PP-0149" "Passive u=0 rejected" PhysProof.NeuralControl.DuffingCert.duffing_passive_u0_rejected
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.DuffingCert.duffing_passive_u0_rejected

add_to_phys_tag "PP-0150" "Hensen E4 micro-kernel" PhysProof.Validation.RawData.MicroKernel.hensen2015_e4_certificate
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Validation.RawData.MicroKernel.hensen2015_e4_certificate
add_to_lit_ref DOI "10.1038/nature15759" "Fig. 4a Init certificate" PhysProof.Validation.RawData.MicroKernel.hensen2015_e4_certificate

add_to_phys_tag "PP-0151" "Finite-tree Ville bound" PhysProof.Validation.RawData.MicroKernel.finiteTree_ville_bound
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Validation.RawData.MicroKernel.finiteTree_ville_bound
add_to_lit_ref ARXIV "2210.01948" "SAVI Ville stopping" PhysProof.Validation.RawData.MicroKernel.finiteTree_ville_bound

add_to_phys_tag "PP-0152" "LHV win<=3 via Bell" PhysProof.Validation.RawData.BellBridge.lhvVertex_winCount_le_three_via_chsh_pointwise
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Validation.RawData.BellBridge.lhvVertex_winCount_le_three_via_chsh_pointwise
add_to_lit_ref DOI "10.1103/PhysRevLett.23.880" "CHSH 1969 pointwise" PhysProof.Validation.RawData.BellBridge.lhvVertex_winCount_le_three_via_chsh_pointwise

add_to_phys_tag "PP-0153" "SDP-CROWN sqrt(n) gap" PhysProof.NeuralControl.SDPCrown.sdpCrown_strictly_tighter_sqrt_n
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.SDPCrown.sdpCrown_strictly_tighter_sqrt_n
add_to_lit_ref ARXIV "2506.06665" "SDP-CROWN Thm. 5.3" PhysProof.NeuralControl.SDPCrown.sdpCrown_strictly_tighter_sqrt_n

add_to_phys_tag "PP-0154" "SDP Thm C.1 ctrl" PhysProof.NeuralControl.SDPCrown.sdpCrown_ext_counterexample_without_crossing_box
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.SDPCrown.sdpCrown_ext_counterexample_without_crossing_box
add_to_lit_ref ARXIV "2506.06665" "Thm. C.1 crossing hyp" PhysProof.NeuralControl.SDPCrown.sdpCrown_ext_counterexample_without_crossing_box

add_to_phys_tag "PP-0155" "SDP witness replay" PhysProof.NeuralControl.SDPCrown.checkRatBallWitness_sound
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.SDPCrown.checkRatBallWitness_sound
add_to_lit_ref ARXIV "2506.06665" "Rational dual replay" PhysProof.NeuralControl.SDPCrown.checkRatBallWitness_sound

add_to_phys_tag "PP-0156" "Alpha-CROWN sound" PhysProof.NeuralControl.affReLUWithAlpha_sound
add_to_phys_tier kernel_pure "classical-pde" PhysProof.NeuralControl.affReLUWithAlpha_sound
add_to_lit_ref ARXIV "2612.06067" "Asymmetric alpha sound" PhysProof.NeuralControl.affReLUWithAlpha_sound

add_to_phys_tag "PP-0157" "wcMac61 2-universal" PhysProof.Foundations.QuantumCrypto.wcMac61_isStronglyTwoUniversal
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Foundations.QuantumCrypto.wcMac61_isStronglyTwoUniversal
add_to_lit_ref ARXIV "2610.30645" "Mersenne 2-univ MAC" PhysProof.Foundations.QuantumCrypto.wcMac61_isStronglyTwoUniversal

add_to_phys_tag "PP-0158" "Classical LHL" PhysProof.Foundations.QuantumCrypto.classical_leftover_hash_lemma
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Foundations.QuantumCrypto.classical_leftover_hash_lemma
add_to_lit_ref ARXIV "2610.30645" "H2 collision extractor" PhysProof.Foundations.QuantumCrypto.classical_leftover_hash_lemma

add_to_phys_tag "PP-0159" "CQ trace = TV dist" PhysProof.Foundations.QuantumCrypto.trDistance_ofClassical_eq_tvDist
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Foundations.QuantumCrypto.trDistance_ofClassical_eq_tvDist
add_to_lit_ref ARXIV "2610.30645" "Diagonal trace norm" PhysProof.Foundations.QuantumCrypto.trDistance_ofClassical_eq_tvDist

add_to_phys_tag "PP-0160" "HS discrete spectrum" PhysProof.Analysis.SpectralTheory.hilbertSchmidt_discrete_spectrum
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.SpectralTheory.hilbertSchmidt_discrete_spectrum
add_to_lit_ref ARXIV "2609.32561" "Evans App D.5 Thm 6" PhysProof.Analysis.SpectralTheory.hilbertSchmidt_discrete_spectrum

add_to_phys_tag "PP-0161" "PISO R-normalizer" PhysProof.Metatheory.TheoremIsoHash.pisoHash_commBin_comm
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Metatheory.TheoremIsoHash.pisoHash_commBin_comm
add_to_lit_ref ARXIV "2611.29603" "8-rule R iso hash" PhysProof.Metatheory.TheoremIsoHash.pisoHash_commBin_comm

add_to_phys_tag "PP-0162" "Wall Borel normality" PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow
add_to_lit_ref BIB "Wall1949" "Base-b normality iff eqd" PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow

add_to_phys_tag "PP-0163" "Erdos-Turan disc" PhysProof.NumberTheory.Pi.intervalDiscrepancy_le_erdosTuran
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.intervalDiscrepancy_le_erdosTuran
add_to_lit_ref BIB "ErdosTuran1948" "Quantitative discrepancy" PhysProof.NumberTheory.Pi.intervalDiscrepancy_le_erdosTuran

add_to_phys_tag "PP-0164" "BBP base-16 pi" PhysProof.NumberTheory.Pi.bbp_pi_identity
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.bbp_pi_identity
add_to_lit_ref DOI "10.1090/S0025-5718-97-00856-9" "BBP hex formula for pi" PhysProof.NumberTheory.Pi.bbp_pi_identity

add_to_phys_tag "PP-0165" "Bailey-Crandall red" PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2
add_to_lit_ref DOI "10.1080/10586458.2001.10504441" "BBP orbit to normality" PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2

add_to_phys_tag "PP-0166" "Saha-Sinha pi series" PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi
add_to_lit_ref DOI "10.1103/PhysRevLett.132.221601" "String amplitude pi sum" PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi

add_to_phys_tag "PP-0167" "TMD defeat O(M*n)" PhysProof.NumberTheory.Pi.tableMakersDilemma_defeat
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.tableMakersDilemma_defeat

add_to_phys_tag "PP-0168" "Pi ML-Kolmogorov dual" PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality
add_to_lit_ref DOI "10.1016/S0019-9958(66)80018-9" "Martin-Lof randomness" PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality

add_to_phys_tag "PP-0169" "Hyp A barrier" PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA
add_to_lit_ref DOI "10.1080/10586458.2001.10504441" "Hypothesis A obstruction" PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA

add_to_phys_tag "PP-0170" "Pi mu=2 exact" PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact
add_to_lit_ref BIB "OpenAIMath2026" "Exact mu(pi)=2 proof" PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact

add_to_phys_tag "PP-0171" "Optimal O(N^-1+eta)" PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay
add_to_lit_ref BIB "OpenAIMath2026" "Optimal Weyl decay" PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay

add_to_phys_tag "PP-0172" "Flint-Hills conv" PhysProof.NumberTheory.Pi.flint_hills_summable
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.flint_hills_summable
add_to_lit_ref ARXIV "1104.5100" "Flint Hills convergence" PhysProof.NumberTheory.Pi.flint_hills_summable
add_to_lit_ref BIB "OpenAIMath2026" "Unconditional mu(pi)=2" PhysProof.NumberTheory.Pi.flint_hills_summable

add_to_phys_tag "PP-0173" "Stoneham normal" PhysProof.NumberTheory.Pi.isBorelNormal_stoneham
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.isBorelNormal_stoneham
add_to_lit_ref DOI "10.4064/aa-22-3-277-286" "Stoneham normal family" PhysProof.NumberTheory.Pi.isBorelNormal_stoneham
add_to_lit_ref DOI "10.1080/10586458.2002.10504704" "Bailey-Crandall coprime" PhysProof.NumberTheory.Pi.isBorelNormal_stoneham

add_to_phys_tag "PP-0174" "Normal not ML-rand" PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness
add_to_lit_ref DOI "10.4064/aa-22-3-277-286" "Stoneham alpha_{2,3}" PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness
add_to_lit_ref DOI "10.1016/S0019-9958(66)80018-9" "Strict ML separation" PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness

add_to_phys_tag "PP-0175" "Hot-Spot lemma" PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity
add_to_lit_ref BIB "PyateckiiShapiro1951" "Hot-Spot normality iff" PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity
add_to_lit_ref DOI "10.1080/10586458.2002.10504704" "Bailey-Crandall Thm 2" PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity

add_to_phys_tag "PP-0176" "BBP base-16 pi^2" PhysProof.NumberTheory.Pi.bbp_pi_sq_identity
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.bbp_pi_sq_identity
add_to_lit_ref DOI "10.1090/S0025-5718-97-00856-9" "Degree-2 BBP pi^2" PhysProof.NumberTheory.Pi.bbp_pi_sq_identity

add_to_phys_tag "PP-0177" "BBP base-2 log 2" PhysProof.NumberTheory.Pi.bbp_log_two_identity
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.bbp_log_two_identity
add_to_lit_ref DOI "10.1090/S0025-5718-97-00856-9" "Base-2 BBP log 2" PhysProof.NumberTheory.Pi.bbp_log_two_identity

add_to_phys_tag "PP-0178" "Irrational log 2" PhysProof.NumberTheory.Pi.irrational_log_two
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.irrational_log_two
add_to_lit_ref DOI "10.1080/10586458.2001.10504441" "Unconditional log 2 irr" PhysProof.NumberTheory.Pi.irrational_log_two

add_to_phys_tag "PP-0179" "pi^2 orbit -> norm" PhysProof.NumberTheory.Pi.piSqOrbit_equidistributed_iff_borelNormal_16
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.piSqOrbit_equidistributed_iff_borelNormal_16
add_to_lit_ref DOI "10.1080/10586458.2001.10504441" "pi^2 orbit equivalence" PhysProof.NumberTheory.Pi.piSqOrbit_equidistributed_iff_borelNormal_16

add_to_phys_tag "PP-0180" "Hot-Spot barrier" PhysProof.NumberTheory.Pi.decay_and_irrationality_insufficient_for_hotSpot
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.decay_and_irrationality_insufficient_for_hotSpot
add_to_lit_ref BIB "PyateckiiShapiro1951" "Hot-Spot blowup barrier" PhysProof.NumberTheory.Pi.decay_and_irrationality_insufficient_for_hotSpot

add_to_phys_tag "PP-0181" "Poly-shift excl" PhysProof.NumberTheory.Pi.baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.NumberTheory.Pi.baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set
add_to_lit_ref DOI "10.1080/10586458.2001.10504441" "No poly-shift attractor" PhysProof.NumberTheory.Pi.baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set

add_to_phys_tag "PP-0194" "Random k-SAT threshold" PhysProof.RandomSAT.fixed_clause_limiting_threshold
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.RandomSAT.fixed_clause_limiting_threshold
add_to_lit_ref BIB "OpenAIMath2026" "Limiting threshold k>=3" PhysProof.RandomSAT.fixed_clause_limiting_threshold

add_to_phys_tag "PP-0195" "k-SAT variance scaling" PhysProof.RandomSAT.sat_threshold_variance_scaling
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.RandomSAT.sat_threshold_variance_scaling
add_to_lit_ref BIB "OpenAIMath2026" "Two-sided variance" PhysProof.RandomSAT.sat_threshold_variance_scaling

add_to_phys_tag "PP-0200" "Forced NS Turing univ" PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal
add_to_lit_ref BIB "OpenAIMath2026" "Smooth compact forcing" PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal

add_to_phys_tag "PP-0206" "Qubit GAD capacity" PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete
add_to_lit_ref BIB "OpenAIMath2026" "Single-letter Holevo" PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete

add_to_phys_tag "PP-0209" "Bosonic EPNI exact" PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality
add_to_lit_ref BIB "OpenAIMath2026" "Beam-splitter EPNI" PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality

add_to_phys_tag "PP-0210" "Cell-probe CIC_0" PhysProof.Complexity.CellProbeCleanRoom0.cellProbe0_master_certificate
add_to_phys_tier zero_axiom "compute-info-silicon" PhysProof.Complexity.CellProbeCleanRoom0.cellProbe0_master_certificate
add_to_lit_ref ARXIV "2612.15100" "clean-room finitary" PhysProof.Complexity.CellProbeCleanRoom0.cellProbe0_master_certificate

add_to_phys_tag "PP-0211" "Cell-probe thermo" PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_bounded_cell_probe_thermo_synthesis
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_bounded_cell_probe_thermo_synthesis
add_to_lit_ref ARXIV "2612.15100" "headroom & thermo" PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_bounded_cell_probe_thermo_synthesis
add_to_lit_ref DOI "10.1147/rd.176.0525" "Bennett 1973 history" PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_bounded_cell_probe_thermo_synthesis

add_to_phys_tag "PP-0225" "BKT jump & singularity" PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
add_to_lit_ref DOI "10.1103/PhysRevLett.40.1727" "Bishop-Reppy 1978 BKT" PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
add_to_lit_ref DOI "10.1051/jphyscol:19786151" "Bishop-Reppy 1978 LT15" PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
add_to_lit_ref DOI "10.1103/PhysRevLett.39.1201" "Nelson-Kosterlitz 1977" PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity

add_to_phys_tag "PP-0226" "GOE RMT Wigner surmise" PhysProof.Physics.Quantum.GOERMTUniversality.goe_rmt_universality_and_wigner_surmise
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Physics.Quantum.GOERMTUniversality.goe_rmt_universality_and_wigner_surmise
add_to_lit_ref DOI "10.2307/1970008" "Wigner 1958 RMT" PhysProof.Physics.Quantum.GOERMTUniversality.goe_rmt_universality_and_wigner_surmise

add_to_phys_tag "PP-0227" "Kerr Cauchy blue-shift" PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability
add_to_lit_ref ARXIV "1710.01722" "Dafermos-Luk 2017 SCC" PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability

add_to_phys_tag "PP-0228" "4D scale->conformal so42" PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra
add_to_lit_ref DOI "10.1016/0550-3213(88)90179-4" "Polchinski 1988 CFT" PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra

add_to_phys_tag "PP-0229" "Euclidean Rellich H01" PhysProof.Analysis.Sobolev.rellich_kondrachov_H01_isCompact
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.Sobolev.rellich_kondrachov_H01_isCompact
add_to_lit_ref BIB "SotoFranco2026EllipticPDE" "EllipticPdes Rellich" PhysProof.Analysis.Sobolev.rellich_kondrachov_H01_isCompact

add_to_phys_tag "PP-0230" "GOE 2D Gaussian pushfwd" PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure
add_to_lit_ref DOI "10.2307/1970008" "Wigner 1958 RMT" PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure

add_to_phys_tag "PP-0231" "Full 15D so42 & virial" PhysProof.Physics.QFT.ScaleToConformal4D.so42_full_15d_lie_algebra_and_polchinski_improvement
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.Physics.QFT.ScaleToConformal4D.so42_full_15d_lie_algebra_and_polchinski_improvement
add_to_lit_ref DOI "10.1016/0550-3213(88)90179-4" "Polchinski 1988 CFT" PhysProof.Physics.QFT.ScaleToConformal4D.so42_full_15d_lie_algebra_and_polchinski_improvement

add_to_phys_tag "PP-0232" "BKT Bishop-Reppy E3" PhysProof.bkt_bishop_reppy_e3_empirical_bridge
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.bkt_bishop_reppy_e3_empirical_bridge
add_to_lit_ref DOI "10.1051/jphyscol:19786151" "Bishop-Reppy 1978 LT15" PhysProof.bkt_bishop_reppy_e3_empirical_bridge
add_to_lit_ref DOI "10.1103/PhysRevLett.40.1727" "Bishop-Reppy 1978 PRL" PhysProof.bkt_bishop_reppy_e3_empirical_bridge
add_to_lit_ref DOI "10.1103/PhysRevLett.39.1201" "Nelson-Kosterlitz 1977" PhysProof.bkt_bishop_reppy_e3_empirical_bridge

add_to_phys_tag "PP-0233" "Dupuis Renyi-a PA" PhysProof.Foundations.QuantumCrypto.dupuis_renyi_privacy_amplification
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Foundations.QuantumCrypto.dupuis_renyi_privacy_amplification
add_to_lit_ref ARXIV "2105.05342" "Dupuis Thm 8 PA" PhysProof.Foundations.QuantumCrypto.dupuis_renyi_privacy_amplification

add_to_phys_tag "PP-0234" "Hasse-Weil local func eq" PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.hasse_weil_local_functional_and_positivity
add_to_phys_tier zero_axiom "number-theory-zeta" PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.hasse_weil_local_functional_and_positivity

add_to_phys_tag "PP-0235" "Frobenius Cassini pos" PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_newton_trace_cassini_positivity
add_to_phys_tier zero_axiom "number-theory-zeta" PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_newton_trace_cassini_positivity

add_to_phys_tag "PP-0236" "Frobenius Gram unitarity" PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_gram_conformal_unitarity_iff_hasse
add_to_phys_tier zero_axiom "number-theory-zeta" PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_gram_conformal_unitarity_iff_hasse

add_to_phys_tag "PP-0237" "Cremona 11a1/37a1 Hasse" PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.bsd_benchmark_curves_11a1_37a1_hasse_verified
add_to_phys_tier zero_axiom "number-theory-zeta" PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.bsd_benchmark_curves_11a1_37a1_hasse_verified

add_to_phys_tag "PP-0238" "Acrobot 4D hybrid CROWN" PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert.acrobot_hybrid4d_crown_e4_certificate
add_to_phys_tier zero_axiom "classical-pde" PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert.acrobot_hybrid4d_crown_e4_certificate

add_to_phys_tag "PP-0239" "Toffoli 3Q 6D CROWN cert" PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert.toffoli3q6d_crown_e4_certificate
add_to_phys_tier zero_axiom "quantum-info" PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert.toffoli3q6d_crown_e4_certificate

add_to_phys_tag "PP-0240" "Integer Gram PSD CIC_0" PhysProof.Analysis.Operator.IntegerGramPSDCert.integer_gram_psd_cic0_certificate
add_to_phys_tier zero_axiom "operator-spectral" PhysProof.Analysis.Operator.IntegerGramPSDCert.integer_gram_psd_cic0_certificate

add_to_phys_tag "PP-0241" "Variational ELBO & Kraft" PhysProof.InformationTheory.VariationalMDL.variational_eq_kl_posterior_add_bayes
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationTheory.VariationalMDL.variational_eq_kl_posterior_add_bayes
add_to_lit_ref ARXIV "2509.22445" "Shaw et al. Eq. 9 & 76" PhysProof.InformationTheory.VariationalMDL.variational_eq_kl_posterior_add_bayes

add_to_phys_tag "PP-0242" "Asymptotic Prefix MDL" PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.codelength_four_level_sandwich
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.codelength_four_level_sandwich
add_to_phys_tier zero_axiom "compute-info-silicon" PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.prefix_mdl_cic0_certificate
add_to_lit_ref ARXIV "2509.22445" "Shaw et al. Prop. 1-3" PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.codelength_four_level_sandwich

add_to_phys_tag "PP-0243" "Looped Encoder MDL Thm 1" PhysProof.NeuralControl.AsymptoticEncoderMDL.repaired_theorem1_encoder_asymptotic_twoPart
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.NeuralControl.AsymptoticEncoderMDL.repaired_theorem1_encoder_asymptotic_twoPart
add_to_phys_tier zero_axiom "compute-info-silicon" PhysProof.NeuralControl.AsymptoticEncoderMDL.tm2SymbolToTernaryPair_injective
add_to_lit_ref ARXIV "2509.22445" "Shaw et al. Thm. 1-2" PhysProof.NeuralControl.AsymptoticEncoderMDL.repaired_theorem1_encoder_asymptotic_twoPart

add_to_phys_tag "PP-0244" "MDL vs Uncomputable K" PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy
add_to_lit_ref ARXIV "2509.22445" "GUT-PCI vs uncomp. K" PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy

add_to_phys_tag "PP-0245" "Witten-CLPW Gibbs MDL" PhysProof.InformationTheory.VariationalGibbsMDL.finite_diagonal_gibbs_mdl_isomorphism
add_to_phys_tier kernel_pure "quantum-info" PhysProof.InformationTheory.VariationalGibbsMDL.finite_diagonal_gibbs_mdl_isomorphism
add_to_lit_ref ARXIV "2509.22445" "ELBO vs CLPW S_gen" PhysProof.InformationTheory.VariationalGibbsMDL.finite_diagonal_gibbs_mdl_isomorphism

add_to_phys_tag "PP-0246" "Physical Description Len" PhysProof.InformationThermodynamics.PhysicalDescriptionLength.physical_description_length_synthesis
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationThermodynamics.PhysicalDescriptionLength.physical_description_length_synthesis
add_to_lit_ref ARXIV "2509.22445" "3-channel AM-GM & Pareto" PhysProof.InformationThermodynamics.PhysicalDescriptionLength.physical_description_length_synthesis

add_to_phys_tag "PP-0247" "SAVI MDL E-Process Boost" PhysProof.Validation.RawData.SaviMdlEProcess.bayesian_redundancy_e_expectation_le_one
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Validation.RawData.SaviMdlEProcess.bayesian_redundancy_e_expectation_le_one
add_to_phys_tier zero_axiom "empirical-epistemic" PhysProof.Validation.RawData.SaviMdlEProcess.savi_mdl_block_domination_cic0_certificate
add_to_lit_ref ARXIV "2509.22445" "SAVI MDL & U_Z^-1 boost" PhysProof.Validation.RawData.SaviMdlEProcess.bayesian_redundancy_e_expectation_le_one

add_to_phys_tag "PP-0248" "MDL-to-Silicon Vertical" PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge
add_to_phys_tier zero_axiom "compute-info-silicon" PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.hardware_encoder_erasure_envelope_cic0
add_to_lit_ref ARXIV "2509.22445" "Shaw et al. encoder MDL" PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge
add_to_lit_ref DOI "10.1088/1367-2630/16/10/103011" "Reeb-Wolf Landauer heat" PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge
add_to_lit_ref DOI "10.1147/rd.53.0183" "Landauer erasure bound" PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge

add_to_phys_tag "PP-0249" "C* Trace Cone Ideal Iso" PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.traceConeEquiv_induces_closedIdeal_orderIso
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.traceConeEquiv_induces_closedIdeal_orderIso

add_to_phys_tag "PP-0250" "Companion Exp Gauge Law" PhysProof.Analysis.Matrix.CompanionExponentialGauge.companion_exponential_gauge_synthesis
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.Matrix.CompanionExponentialGauge.companion_exponential_gauge_synthesis

add_to_phys_tag "PP-0251" "Companion Gauge CIC_0" PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.companion_exponential_gauge_cic0_certificate
add_to_phys_tier zero_axiom "operator-spectral" PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.companion_exponential_gauge_cic0_certificate
add_to_phys_tier zero_axiom "operator-spectral" PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.companion_gauge_intertwine_cic0
add_to_phys_tier zero_axiom "operator-spectral" PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.witness3_companion_gauge_exact

add_to_phys_tag "PP-0252" "PBR Psi-Ontology" PhysProof.PBR.pbr_theorem
add_to_phys_tier kernel_pure "quantum-info" PhysProof.PBR.pbr_theorem
add_to_lit_ref ARXIV "1111.3328" "PBR reality of the state" PhysProof.PBR.pbr_theorem

add_to_phys_tag "PP-0253" "Spectral Gap Undecidable" PhysProof.gapped_or_gapless_undecidable
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.gapped_or_gapless_undecidable
add_to_lit_ref ARXIV "1502.04573" "Cor. 7 remark (periodic)" PhysProof.gapped_or_gapless_undecidable

add_to_phys_tag "PP-0254" "Durhuus-Frohlich Area" PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_durhuusFrohlich_area_law_beta
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_durhuusFrohlich_area_law_beta
add_to_lit_ref DOI "10.1016/0003-4916(78)90039-8" "OS 1978 strong coupling" PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_durhuusFrohlich_area_law_beta
add_to_lit_ref DOI "10.1007/BF01222514" "Durhuus-Frohlich 1980" PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_durhuusFrohlich_area_law_beta

add_to_phys_tag "PP-0255" "FMS Composite Higgs" PhysProof.fms_mechanism_statement
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.fms_mechanism_statement
add_to_lit_ref DOI "10.1016/0550-3213(81)90448-X" "FMS 1981 Nucl. Phys. B" PhysProof.fms_mechanism_statement

add_to_phys_tag "PP-0256" "3D Singer-Gribov Slice" PhysProof.gribov_no_global_gauge
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.gribov_no_global_gauge
add_to_lit_ref DOI "10.1007/BF01609471" "Singer 1978 CMP" PhysProof.gribov_no_global_gauge
add_to_lit_ref DOI "10.1016/0550-3213(78)90175-X" "Gribov 1978 NPB" PhysProof.gribov_no_global_gauge

add_to_phys_tag "PP-0260" "Simplex ODE Envelope" PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_envelope0_headline_bundle
add_to_phys_tier zero_axiom "classical-pde" PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_envelope0_headline_bundle
add_to_phys_tier zero_axiom "classical-pde" PhysProof.Foundations.NeuralControl.SimplexEnvelope0.epsOdeMarginNat_mul_ge
add_to_phys_tier zero_axiom "classical-pde" PhysProof.Foundations.NeuralControl.SimplexEnvelope0.picard_taylor_remainder_le_epsOdeMargin
add_to_phys_tier zero_axiom "classical-pde" PhysProof.Foundations.NeuralControl.SimplexEnvelope0.picard_taylor_intersample_tube_sound
add_to_phys_tier zero_axiom "classical-pde" PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_single_step_contraction_universal
add_to_phys_tier zero_axiom "classical-pde" PhysProof.Foundations.NeuralControl.SimplexEnvelope0.simplex_multistep_target_ball_invariance

add_to_phys_tag "PP-0261" "Peres-Mermin Square" PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
add_to_lit_ref DOI "10.1016/0375-9601(90)90172-K" "Peres 1990 square" PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
add_to_lit_ref DOI "10.1103/PhysRevLett.65.3373" "Mermin 1990 form" PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
add_to_lit_ref DOI "10.1038/nature08172" "Kirchmair 2009 ions" PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv

add_to_phys_tag "PP-0262" "Exact RoM(|CS>)=11/5" PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_exact_eleven_fifths
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_exact_eleven_fifths
add_to_lit_ref ARXIV "1609.07488" "Howard-Campbell RoM" PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_exact_eleven_fifths

add_to_phys_tag "PP-0263" "Qutrit Gross Hudson iff" PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff
add_to_lit_ref ARXIV "quant-ph/0602001" "Gross 2006 d=3 Hudson" PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff
add_to_lit_ref ARXIV "1201.1256" "Veitch Wigner negativity" PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff

add_to_phys_tag "PP-0264" "Farkas Magic CIC_0" PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_magic_cic0_certificate
add_to_phys_tier zero_axiom "quantum-info" PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_magic_cic0_certificate
add_to_phys_tier zero_axiom "quantum-info" PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_convex_hull_impossibility_cic0
add_to_phys_tier zero_axiom "quantum-info" PhysProof.Quantum.Contextuality.FarkasMagicCert.twoQubit_cs_outside_any_bound3_polytope_cic0
add_to_phys_tier zero_axiom "quantum-info" PhysProof.Quantum.Contextuality.FarkasMagicCert.peres_mermin_no_nchv_cic0

def zUnitsBundle : PhysProof.LocallyTrivialPrincipalBundle ℤˣ ℤˣ Unit Unit :=
  (PhysProof.probeUnitTrivialization (G := ℤˣ)).toLocallyTrivial

theorem zUnitsBundle_nontrivial_fiber : (-1 : ℤˣ) ≠ 1 := by decide

def twoLevelSpectrum : Fin 2 → ℝ := ![1, 2]

theorem twoLevelSpectrum_commensurable :
    PhysProof.CyclicUniverse.Commensurable twoLevelSpectrum 1 := by
  refine ⟨by norm_num, fun k => ?_⟩
  fin_cases k
  · exact ⟨1, by simp [twoLevelSpectrum]⟩
  · exact ⟨2, by simp [twoLevelSpectrum]⟩

theorem twoLevelSpectrum_distinct : twoLevelSpectrum 0 ≠ twoLevelSpectrum 1 := by
  simp [twoLevelSpectrum]

theorem compactSimpleG2_nontrivial :
    ¬ ∀ (g h : PhysProof.G₂), g * h = h * g :=
  PhysProof.instCompactSimpleLieGroupG₂.non_abelian

register_nontrivial_witness
  PhysProof.LocallyTrivialPrincipalBundle
  PhysProof.TagRegistry.zUnitsBundle
  PhysProof.TagRegistry.zUnitsBundle_nontrivial_fiber
  "discrete Zx principal bundle over Unit with distinct fiber elements -1 != 1"

register_nontrivial_witness
  PhysProof.Foundations.NeuralControl.SimplexEnvelope0.OdeTubeParams0
  PhysProof.Foundations.NeuralControl.SimplexEnvelope0.quadrotor6dParams
  PhysProof.Foundations.NeuralControl.SimplexEnvelope0.quadrotor6d_and_acrobot4d_simplex_controls
  "concrete 6D quadrotor Q20 Picard-Taylor tube parameters (epsOde = 8192, rho = 32768)"

register_nontrivial_witness
  PhysProof.Awareness.RichAwareSystem
  PhysProof.Awareness.physproofRichSystem
  PhysProof.Awareness.physproof_isAwareRich
  "concrete 102-instruction Brainfuck-witnessed RichAwareSystem satisfying A1-A4"

register_nontrivial_witness
  PhysProof.Awareness.PhysicalAwareSystem
  PhysProof.Awareness.physproofRichBase
  PhysProof.Awareness.physproof_isAwareRich_to_declared
  "concrete PhysicalAwareSystem backing physproofRichSystem"

register_nontrivial_witness
  PhysProof.Metatheory.SheafOfSorries.ModuleDAG
  PhysProof.Metatheory.SheafOfSorries.triangleDAG
  PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
  "6-vertex hollow-triangle ModuleDAG carrying a proved nontrivial H1 1-cocycle"

register_nontrivial_witness
  PhysProof.CyclicUniverse.Commensurable
  PhysProof.TagRegistry.twoLevelSpectrum_commensurable
  PhysProof.TagRegistry.twoLevelSpectrum_distinct
  "concrete 2-level commensurable spectrum E=[1,2], omega=1 with distinct levels"

register_nontrivial_witness
  PhysProof.CompactSimpleLieGroup
  PhysProof.instCompactSimpleLieGroupG₂
  PhysProof.TagRegistry.compactSimpleG2_nontrivial
  "pure-kernel octonion-automorphism G2 instance with nontrivial carrier"

register_nontrivial_witness
  PhysProof.WightmanTheory
  PhysProof.freeScalarField
  PhysProof.freeScalarField_isWightman
  "pure-kernel massive free scalar field on Fock space"

register_nontrivial_witness
  PhysProof.WightmanTheory.isNontrivial
  PhysProof.freeScalarField_isWightman
  PhysProof.freeScalarField_isWightman
  "pure-kernel nontriviality of massive free scalar field on Fock space"

register_nontrivial_witness
  PhysProof.WightmanTheory.hasMassGap
  PhysProof.freeScalarField_massGap_unconditional
  PhysProof.freeScalarField_isWightman
  "pure-kernel unconditional mass gap m > 0 for massive free scalar field"

register_nontrivial_witness
  PhysProof.HermitianCyclicFields
  PhysProof.PCTStatementControls.freeScalarFields
  PhysProof.PCTStatementControls.freeScalar_isPCTOperator
  "massive free scalar field: Hermitian, cyclic vacuum, with an explicit PCT operator"

register_nontrivial_witness
  PhysProof.OSTheory
  PhysProof.trivialOSTheory
  PhysProof.OS_reconstruction_unconditional
  "trivialOSTheory inhabits OSTheory (non-trivial interacting OS witness remains open)"

register_nontrivial_witness
  PhysProof.OSSchwartz.Hierarchy
  PhysProof.FreeSchwinger.hierarchy
  PhysProof.FreeSchwinger.hierarchy_hasConnectedTwoPoint
  "free massive scalar field in four dimensions, with a connected two-point function"

register_nontrivial_witness
  PhysProof.OSSchwartz.OSAxioms
  PhysProof.FreeSchwinger.hierarchy_osAxioms
  PhysProof.FreeSchwinger.hierarchy_hasConnectedTwoPoint
  "free massive scalar field in four dimensions"

register_nontrivial_witness
  PhysProof.OSSchwartz.HasExponentialClustering
  PhysProof.FreeSchwinger.hierarchy_hasExponentialClustering
  PhysProof.FreeSchwinger.hierarchy_hasConnectedTwoPoint
  "free massive scalar field clusters at rate m"

register_nontrivial_witness
  PhysProof.OSSchwartz.HasConnectedTwoPoint
  PhysProof.FreeSchwinger.hierarchy_hasConnectedTwoPoint
  PhysProof.FreeSchwinger.hierarchy_hasConnectedTwoPoint
  "free massive scalar field at a bump function around time one"

example (m : ℝ) (hm : 0 < m) :=
  PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom
    (PhysProof.FreeSchwinger.hierarchy m hm) m hm
    (PhysProof.FreeSchwinger.hierarchy_osAxioms hm)
    (PhysProof.FreeSchwinger.hierarchy_hasExponentialClustering hm)
    (PhysProof.FreeSchwinger.hierarchy_hasConnectedTwoPoint hm)

example (m : ℝ) (hm : 0 < m) :=
  have h := PhysProof.FreeSchwinger.freeField_family_meets_reconstruction_hypotheses m hm
  PhysProof.os_reconstruction_family_axiom Unit PhysProof.OSSchwartz.scalarType
    (PhysProof.FreeSchwinger.hierarchy m hm).toFamily m hm h.1 h.2.1 h.2.2

def gappedTwoLevelFiniteSpectrum : PhysProof.FiniteSpectrum := [0, 3]

theorem gappedTwoLevelFiniteSpectrum_hasGap :
    PhysProof.FiniteSpectrumHasGap gappedTwoLevelFiniteSpectrum 3 := by
  refine ⟨by simp [gappedTwoLevelFiniteSpectrum], by omega, ?_, ?_⟩
  · intro e he
    simp only [gappedTwoLevelFiniteSpectrum, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega
  · exact ⟨3, by simp [gappedTwoLevelFiniteSpectrum], le_rfl⟩

theorem fineCoarsegraining_two_distinct :
    (PhysProof.CyclicUniverse.fineCoarsegraining 2).M 0 ≠
      (PhysProof.CyclicUniverse.fineCoarsegraining 2).M 1 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [PhysProof.CyclicUniverse.fineCoarsegraining, Matrix.single] at h00

register_nontrivial_witness
  PhysProof.FiniteSpectrum
  PhysProof.TagRegistry.gappedTwoLevelFiniteSpectrum
  PhysProof.TagRegistry.gappedTwoLevelFiniteSpectrum_hasGap
  "concrete gapped spectrum [0, 3] satisfying FiniteSpectrumHasGap with Δ = 3"

register_nontrivial_witness
  PhysProof.RiemannHypothesis.BerryKeatingOperator
  PhysProof.RiemannHypothesis.diagonalBerryKeatingOperator
  PhysProof.RiemannHypothesis.berryKeatingOperator_exists_diagonal
  "concrete diagonal self-adjoint Berry-Keating operator on DiagH (forward model)"

register_nontrivial_witness
  PhysProof.CyclicUniverse.Coarsegraining
  PhysProof.CyclicUniverse.fineCoarsegraining
  PhysProof.TagRegistry.fineCoarsegraining_two_distinct
  "fineCoarsegraining D gives D distinct rank-1 energy projectors (M 0 != M 1 at D=2)"

theorem kernelDecision_nontrivial :
    PhysProof.KernelDecision.accept ≠ PhysProof.KernelDecision.reject := by decide

def sampleKernelComputation : PhysProof.KernelComputation := [.beta, .delta]

theorem sampleKernelComputation_steps_pos : 0 < sampleKernelComputation.steps := by decide

register_nontrivial_witness
  PhysProof.KernelDecision
  PhysProof.KernelDecision.accept
  PhysProof.TagRegistry.kernelDecision_nontrivial
  "distinct accept/reject Lean kernel decision values"

register_nontrivial_witness
  PhysProof.KernelComputation
  PhysProof.TagRegistry.sampleKernelComputation
  PhysProof.TagRegistry.sampleKernelComputation_steps_pos
  "concrete 2-step kernel reduction trace [.beta, .delta] with steps > 0"

section QuadMassWitness

open MeasureTheory

noncomputable def quadMassAction (φ : PhysProof.MinkowskiSpace → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 4),
    (φ (WithLp.equiv 2 (Fin 4 → ℝ) x)) ^ 2

def quadMassELOp :
    (PhysProof.MinkowskiSpace → ℝ) → (PhysProof.MinkowskiSpace → ℝ) := id

private lemma schwartz_mul_integrable (f g : PhysProof.SchwartzSpace4) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) => f x * g x) := by
  let fg : PhysProof.SchwartzSpace4 :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g
  have hfun : (⇑fg : EuclideanSpace ℝ (Fin 4) → ℝ) = fun x => f x * g x := by
    funext x
    simp [fg, SchwartzMap.pairing_apply_apply]
  simpa only [hfun] using fg.integrable (μ := volume)

theorem quadMassAction_isEulerLagrangeOp :
    PhysProof.IsEulerLagrangeOpOf quadMassAction quadMassELOp := by
  refine ⟨fun φ h => ?_, fun f => ⟨f, fun x => by simp [quadMassELOp]⟩⟩
  have hφ2 := schwartz_mul_integrable φ φ
  have hφh := schwartz_mul_integrable φ h
  have hh2 := schwartz_mul_integrable h h
  set a : ℝ := (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 4), φ x * φ x
  set b : ℝ := ∫ x : EuclideanSpace ℝ (Fin 4), φ x * h x
  set c : ℝ := (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 4), h x * h x
  have hfun :
      (fun t : ℝ => quadMassAction
        (fun x : PhysProof.MinkowskiSpace =>
          φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x) +
            t * h ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x))) =
      fun t : ℝ => a + t * b + t ^ 2 * c := by
    funext t
    simp only [quadMassAction, Equiv.symm_apply_apply]
    have hexpand :
        (fun x : EuclideanSpace ℝ (Fin 4) => (φ x + t * h x) ^ 2) =
        fun x => (φ x * φ x + (2 * t) * (φ x * h x)) + t ^ 2 * (h x * h x) := by
      funext x
      ring
    have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) =>
        φ x * φ x + (2 * t) * (φ x * h x)) :=
      hφ2.add (hφh.const_mul (2 * t))
    rw [hexpand, integral_add h12 (hh2.const_mul (t ^ 2)),
      integral_add hφ2 (hφh.const_mul (2 * t)),
      integral_const_mul, integral_const_mul]
    dsimp only [a, b, c]
    ring
  rw [hfun]
  simp only [quadMassELOp, id_eq, Equiv.symm_apply_apply]
  have h1 : HasDerivAt (fun _ : ℝ => a) 0 0 := hasDerivAt_const 0 a
  have h2 : HasDerivAt (fun t : ℝ => t * b) (1 * b) 0 := (hasDerivAt_id 0).mul_const b
  have h3 : HasDerivAt (fun t : ℝ => t ^ 2 * c)
      (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * c) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  convert (h1.add h2).add h3 using 1
  ring

theorem quadMassAction_not_zero_el :
    ¬ PhysProof.IsEulerLagrangeOpOf quadMassAction (fun _ _ => 0) := by
  obtain ⟨g, _, hg_compact, hg_smooth, _, hg_one⟩ :=
    exists_contDiff_tsupport_subset (s := Set.univ)
      (x := (0 : EuclideanSpace ℝ (Fin 4))) (n := ⊤) Filter.univ_mem
  let φ : PhysProof.SchwartzSpace4 := hg_compact.toSchwartzMap hg_smooth
  have hφ0 : φ 0 = 1 := hg_one
  have hderiv := quadMassAction_isEulerLagrangeOp.1 φ φ
  simp only [quadMassELOp, id_eq, Equiv.symm_apply_apply] at hderiv
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 4) => φ x * φ x) :=
    φ.continuous.mul φ.continuous
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 4) => φ x * φ x) :=
    schwartz_mul_integrable φ φ
  have hnn : ∀ x : EuclideanSpace ℝ (Fin 4), 0 ≤ φ x * φ x :=
    fun x => mul_self_nonneg (φ x)
  have h0 : φ 0 * φ 0 ≠ 0 := by
    rw [hφ0]
    norm_num
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 4), φ x * φ x :=
    integral_pos_of_integrable_nonneg_ne_zero hc hi hnn h0
  exact PhysProof.not_isEulerLagrangeOpOf_zero_of_hasDerivAt_ne
    quadMassAction φ φ _ hpos.ne' hderiv

end QuadMassWitness

section FreeScalarClassicalLimitWitness

open MeasureTheory

noncomputable def kleinGordonOp (m : ℝ)
    (φ : PhysProof.MinkowskiSpace → ℝ) (x : PhysProof.MinkowskiSpace) : ℝ :=
  let φE : EuclideanSpace ℝ (Fin 4) → ℝ := fun y => φ (WithLp.equiv 2 (Fin 4 → ℝ) y)
  let xE : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm x
  let d2 (μ : Fin 4) : ℝ :=
    fderiv ℝ (fun y => fderiv ℝ φE y (EuclideanSpace.single μ (1 : ℝ))) xE
      (EuclideanSpace.single μ (1 : ℝ))
  d2 0 - (∑ i : Fin 3, d2 i.succ) + (2 * Real.pi * m) ^ 2 * φE xE

noncomputable def kleinGordonSqAction (m : ℝ)
    (φ : PhysProof.MinkowskiSpace → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 4),
    (kleinGordonOp m φ (WithLp.equiv 2 (Fin 4 → ℝ) x)) ^ 2

noncomputable def kleinGordonSqOp (m : ℝ)
    (φ : PhysProof.MinkowskiSpace → ℝ) : PhysProof.MinkowskiSpace → ℝ :=
  kleinGordonOp m (kleinGordonOp m φ)

private lemma kleinGordon_apply_eq_op (m : ℝ) (f : PhysProof.SchwartzSpace4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    PhysProof.PauliJordan.kleinGordon m f x =
      kleinGordonOp m
        (fun p => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
        (WithLp.equiv 2 (Fin 4 → ℝ) x) := by
  have hd2 (μ : Fin 4) :
      PhysProof.PauliJordan.coordinateDeriv μ (PhysProof.PauliJordan.coordinateDeriv μ f) x =
        fderiv ℝ (fun y => fderiv ℝ (⇑f) y (EuclideanSpace.single μ (1 : ℝ))) x
          (EuclideanSpace.single μ (1 : ℝ)) := by
    rw [PhysProof.PauliJordan.coordinateDeriv_apply]
    rfl
  simp [PhysProof.PauliJordan.kleinGordon, kleinGordonOp, Fin.sum_univ_three, hd2]

private lemma kleinGordon_sq_apply_eq_op (m : ℝ) (f : PhysProof.SchwartzSpace4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    PhysProof.PauliJordan.kleinGordon m (PhysProof.PauliJordan.kleinGordon m f) x =
      kleinGordonSqOp m
        (fun p => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
        (WithLp.equiv 2 (Fin 4 → ℝ) x) := by
  have hinner : kleinGordonOp m (fun p => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p)) =
      fun p => PhysProof.PauliJordan.kleinGordon m f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p) := by
    funext p
    have h := kleinGordon_apply_eq_op m f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p)
    simpa only [Equiv.apply_symm_apply] using h.symm
  unfold kleinGordonSqOp
  rw [hinner]
  exact kleinGordon_apply_eq_op m (PhysProof.PauliJordan.kleinGordon m f) x

private lemma kleinGordonOp_zero (m : ℝ) (x : PhysProof.MinkowskiSpace) :
    kleinGordonOp m (fun _ => 0) x = 0 := by
  simp [kleinGordonOp, fderiv_const_apply]

private lemma kleinGordonSqAction_nonneg (m : ℝ) (φ : PhysProof.MinkowskiSpace → ℝ) :
    0 ≤ kleinGordonSqAction m φ :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

private lemma kleinGordonSqAction_zero (m : ℝ) :
    kleinGordonSqAction m (fun _ => 0) = 0 := by
  unfold kleinGordonSqAction
  simp only [kleinGordonOp_zero, sq, mul_zero, integral_zero]

private lemma fourierInv_toComplex_zero (f : PhysProof.SchwartzSpace4) :
    FourierTransform.fourierInv (PhysProof.toComplexSchwartz f) 0 =
      ((∫ x : EuclideanSpace ℝ (Fin 4), f x : ℝ) : ℂ) := by
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', inner_zero_right, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  change ∫ x : EuclideanSpace ℝ (Fin 4), Complex.ofRealCLM (f x) = Complex.ofRealCLM (∫ x, f x)
  exact Complex.ofRealCLM.integral_comp_comm (f.integrable (μ := volume))

private lemma integral_coordinateDeriv_eq_zero (μ : Fin 4) (f : PhysProof.SchwartzSpace4) :
    ∫ x : EuclideanSpace ℝ (Fin 4), PhysProof.PauliJordan.coordinateDeriv μ f x = 0 := by
  have hg : (fun x : EuclideanSpace ℝ (Fin 4) =>
      inner ℝ x (EuclideanSpace.single μ (1 : ℝ))).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single μ (1 : ℝ))).hasTemperateGrowth
  have h0 : FourierTransform.fourierInv
      (PhysProof.toComplexSchwartz (PhysProof.PauliJordan.coordinateDeriv μ f)) 0 = 0 := by
    change FourierTransform.fourierInv
      (PhysProof.toComplexSchwartz (LineDeriv.lineDerivOp
        (EuclideanSpace.single μ (1 : ℝ)) f)) 0 = 0
    have hg' : (fun x : EuclideanSpace ℝ (Fin 4) => x.ofLp μ).HasTemperateGrowth := by
      simpa using hg
    rw [PhysProof.PauliJordan.toComplex_lineDeriv, SchwartzMap.fourierInv_lineDerivOp_eq]
    simp [SchwartzMap.smulLeftCLM_apply_apply hg']
  rw [fourierInv_toComplex_zero] at h0
  exact Complex.ofReal_eq_zero.mp h0

private lemma integral_coordinateDeriv_mul (μ : Fin 4) (u v : PhysProof.SchwartzSpace4) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
      PhysProof.PauliJordan.coordinateDeriv μ u x * v x =
    - ∫ x : EuclideanSpace ℝ (Fin 4),
      u x * PhysProof.PauliJordan.coordinateDeriv μ v x := by
  let uv : PhysProof.SchwartzSpace4 :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) u v
  have huv : (⇑uv : EuclideanSpace ℝ (Fin 4) → ℝ) = fun y => u y * v y := by
    funext y
    simp [uv, SchwartzMap.pairing_apply_apply]
  have hprod : (fun x : EuclideanSpace ℝ (Fin 4) =>
      PhysProof.PauliJordan.coordinateDeriv μ uv x) =
      fun x => PhysProof.PauliJordan.coordinateDeriv μ u x * v x +
        u x * PhysProof.PauliJordan.coordinateDeriv μ v x := by
    funext x
    rw [PhysProof.PauliJordan.coordinateDeriv_apply,
      PhysProof.PauliJordan.coordinateDeriv_apply,
      PhysProof.PauliJordan.coordinateDeriv_apply, huv]
    have hd := (u.hasFDerivAt x).mul (v.hasFDerivAt x)
    change (fderiv ℝ (⇑u * ⇑v) x) (EuclideanSpace.single μ (1 : ℝ)) = _
    rw [hd.fderiv]
    simp [smul_eq_mul]
    ring
  have hzero := integral_coordinateDeriv_eq_zero μ uv
  rw [hprod, integral_add
    (schwartz_mul_integrable (PhysProof.PauliJordan.coordinateDeriv μ u) v)
    (schwartz_mul_integrable u (PhysProof.PauliJordan.coordinateDeriv μ v))] at hzero
  linarith

private lemma integral_coordinateDeriv_twice_symm (μ : Fin 4)
    (u v : PhysProof.SchwartzSpace4) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
      PhysProof.PauliJordan.coordinateDeriv μ
        (PhysProof.PauliJordan.coordinateDeriv μ u) x * v x =
    ∫ x : EuclideanSpace ℝ (Fin 4),
      u x * PhysProof.PauliJordan.coordinateDeriv μ
        (PhysProof.PauliJordan.coordinateDeriv μ v) x := by
  rw [integral_coordinateDeriv_mul, integral_coordinateDeriv_mul, neg_neg]

private lemma integral_kleinGordon_symm (m : ℝ)
    (u v : PhysProof.SchwartzSpace4) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
      PhysProof.PauliJordan.kleinGordon m u x * v x =
    ∫ x : EuclideanSpace ℝ (Fin 4),
      u x * PhysProof.PauliJordan.kleinGordon m v x := by
  let d2 (μ : Fin 4) (w : PhysProof.SchwartzSpace4) : PhysProof.SchwartzSpace4 :=
    PhysProof.PauliJordan.coordinateDeriv μ (PhysProof.PauliJordan.coordinateDeriv μ w)
  have hkg (w : PhysProof.SchwartzSpace4) (x : EuclideanSpace ℝ (Fin 4)) :
      PhysProof.PauliJordan.kleinGordon m w x =
        (d2 0 w x - ((d2 1 w x + d2 2 w x) + d2 3 w x)) + (2 * Real.pi * m) ^ 2 * w x := by
    simp [PhysProof.PauliJordan.kleinGordon, d2, Fin.sum_univ_three]
  have hL : (fun x : EuclideanSpace ℝ (Fin 4) => PhysProof.PauliJordan.kleinGordon m u x * v x) =
      fun x => ((d2 0 u x * v x - ((d2 1 u x * v x + d2 2 u x * v x) + d2 3 u x * v x)) +
        (2 * Real.pi * m) ^ 2 * (u x * v x)) := by
    funext x
    rw [hkg u x]
    ring
  have hR : (fun x : EuclideanSpace ℝ (Fin 4) => u x * PhysProof.PauliJordan.kleinGordon m v x) =
      fun x => ((u x * d2 0 v x - ((u x * d2 1 v x + u x * d2 2 v x) + u x * d2 3 v x)) +
        (2 * Real.pi * m) ^ 2 * (u x * v x)) := by
    funext x
    rw [hkg v x]
    ring
  rw [hL, hR]
  have iL0 := schwartz_mul_integrable (d2 0 u) v
  have iL1 := schwartz_mul_integrable (d2 1 u) v
  have iL2 := schwartz_mul_integrable (d2 2 u) v
  have iL3 := schwartz_mul_integrable (d2 3 u) v
  have iR0 := schwartz_mul_integrable u (d2 0 v)
  have iR1 := schwartz_mul_integrable u (d2 1 v)
  have iR2 := schwartz_mul_integrable u (d2 2 v)
  have iR3 := schwartz_mul_integrable u (d2 3 v)
  have iuv := schwartz_mul_integrable u v
  have iL12 : Integrable (fun x => d2 1 u x * v x + d2 2 u x * v x) volume := iL1.add iL2
  have iL123 : Integrable (fun x => (d2 1 u x * v x + d2 2 u x * v x) + d2 3 u x * v x) volume := iL12.add iL3
  have iL0123 : Integrable (fun x => d2 0 u x * v x - ((d2 1 u x * v x + d2 2 u x * v x) + d2 3 u x * v x)) volume := iL0.sub iL123
  have iR12 : Integrable (fun x => u x * d2 1 v x + u x * d2 2 v x) volume := iR1.add iR2
  have iR123 : Integrable (fun x => (u x * d2 1 v x + u x * d2 2 v x) + u x * d2 3 v x) volume := iR12.add iR3
  have iR0123 : Integrable (fun x => u x * d2 0 v x - ((u x * d2 1 v x + u x * d2 2 v x) + u x * d2 3 v x)) volume := iR0.sub iR123
  have imuv : Integrable (fun x => (2 * Real.pi * m) ^ 2 * (u x * v x)) volume := iuv.const_mul _
  rw [integral_add iL0123 imuv, integral_sub iL0 iL123, integral_add iL12 iL3, integral_add iL1 iL2,
    integral_add iR0123 imuv, integral_sub iR0 iR123, integral_add iR12 iR3, integral_add iR1 iR2,
    integral_coordinateDeriv_twice_symm 0 u v,
    integral_coordinateDeriv_twice_symm 1 u v,
    integral_coordinateDeriv_twice_symm 2 u v,
    integral_coordinateDeriv_twice_symm 3 u v]

theorem kleinGordonSqAction_isEulerLagrangeOp (m : ℝ) :
    PhysProof.IsEulerLagrangeOpOf (kleinGordonSqAction m) (kleinGordonSqOp m) := by
  refine ⟨fun φ h => ?_,
    fun f => ⟨PhysProof.PauliJordan.kleinGordon m (PhysProof.PauliJordan.kleinGordon m f),
      fun x => kleinGordon_sq_apply_eq_op m f x⟩⟩
  set Dφ : PhysProof.SchwartzSpace4 := PhysProof.PauliJordan.kleinGordon m φ
  set Dh : PhysProof.SchwartzSpace4 := PhysProof.PauliJordan.kleinGordon m h
  have hDφ2 := schwartz_mul_integrable Dφ Dφ
  have hDφDh := schwartz_mul_integrable Dφ Dh
  have hDh2 := schwartz_mul_integrable Dh Dh
  set a : ℝ := (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 4), Dφ x * Dφ x
  set b : ℝ := ∫ x : EuclideanSpace ℝ (Fin 4), Dφ x * Dh x
  set c : ℝ := (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 4), Dh x * Dh x
  have hfun :
      (fun t : ℝ => kleinGordonSqAction m
        (fun x : PhysProof.MinkowskiSpace =>
          φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x) +
            t * h ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x))) =
      fun t : ℝ => a + t * b + t ^ 2 * c := by
    funext t
    have hpt (x : EuclideanSpace ℝ (Fin 4)) :
        kleinGordonOp m
          (fun p : PhysProof.MinkowskiSpace =>
            φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p) +
              t * h ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) = Dφ x + t * Dh x := by
      have hlin := (kleinGordon_apply_eq_op m (φ + t • h) x).symm
      simpa only [Dφ, Dh, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] using hlin
    unfold kleinGordonSqAction
    have hexpand :
        (fun x : EuclideanSpace ℝ (Fin 4) =>
          (kleinGordonOp m
            (fun p : PhysProof.MinkowskiSpace =>
              φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p) +
                t * h ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
            (WithLp.equiv 2 (Fin 4 → ℝ) x)) ^ 2) =
        fun x => (Dφ x * Dφ x + (2 * t) * (Dφ x * Dh x)) + t ^ 2 * (Dh x * Dh x) := by
      funext x
      rw [hpt x]
      ring
    have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) =>
        Dφ x * Dφ x + (2 * t) * (Dφ x * Dh x)) :=
      hDφ2.add (hDφDh.const_mul (2 * t))
    rw [hexpand, integral_add h12 (hDh2.const_mul (t ^ 2)),
      integral_add hDφ2 (hDφDh.const_mul (2 * t)),
      integral_const_mul, integral_const_mul]
    dsimp only [a, b, c]
    ring
  rw [hfun]
  have hsymm : b = ∫ x : EuclideanSpace ℝ (Fin 4),
      kleinGordonSqOp m (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
        (WithLp.equiv 2 (Fin 4 → ℝ) x) * h x := by
    have h1 := integral_kleinGordon_symm m Dφ h
    have h2 : (fun x : EuclideanSpace ℝ (Fin 4) =>
        PhysProof.PauliJordan.kleinGordon m Dφ x * h x) =
        fun x => kleinGordonSqOp m (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) * h x := by
      funext x
      rw [kleinGordon_sq_apply_eq_op m φ x]
    rw [← h2]
    exact h1.symm
  rw [← hsymm]
  have h1 : HasDerivAt (fun _ : ℝ => a) 0 0 := hasDerivAt_const 0 a
  have h2 : HasDerivAt (fun t : ℝ => t * b) (1 * b) 0 := (hasDerivAt_id 0).mul_const b
  have h3 : HasDerivAt (fun t : ℝ => t ^ 2 * c)
      (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * c) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  convert (h1.add h2).add h3 using 1
  ring

private lemma exists_bump_kleinGordon_sq_pos :
    ∃ φ : PhysProof.SchwartzSpace4,
      0 < ∫ x : EuclideanSpace ℝ (Fin 4),
        PhysProof.PauliJordan.kleinGordon 1 φ x * PhysProof.PauliJordan.kleinGordon 1 φ x := by
  obtain ⟨g, _, hg_compact, hg_smooth, _, hg_one⟩ :=
    exists_contDiff_tsupport_subset (s := Set.univ)
      (x := (0 : EuclideanSpace ℝ (Fin 4))) (n := ⊤) Filter.univ_mem
  let φ₀ : PhysProof.SchwartzSpace4 := hg_compact.toSchwartzMap hg_smooth
  let φ : PhysProof.SchwartzSpace4 :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) φ₀ φ₀
  have hφ_apply (x : EuclideanSpace ℝ (Fin 4)) : φ x = φ₀ x * φ₀ x := by
    simp [φ, SchwartzMap.pairing_apply_apply]
  have hφ_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 4), φ x := by
    have hc : Continuous (⇑φ : EuclideanSpace ℝ (Fin 4) → ℝ) := φ.continuous
    have hi : Integrable (⇑φ : EuclideanSpace ℝ (Fin 4) → ℝ) := φ.integrable (μ := volume)
    have hnn : ∀ x, 0 ≤ φ x := fun x => by rw [hφ_apply]; exact mul_self_nonneg _
    have h0 : φ 0 ≠ 0 := by rw [hφ_apply]; change g 0 * g 0 ≠ 0; rw [hg_one]; norm_num
    exact integral_pos_of_integrable_nonneg_ne_zero hc hi hnn h0
  set Dφ : PhysProof.SchwartzSpace4 := PhysProof.PauliJordan.kleinGordon 1 φ
  have hDφ_int : ∫ x : EuclideanSpace ℝ (Fin 4), Dφ x =
      (2 * Real.pi * 1) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 4), φ x := by
    let d2 (μ : Fin 4) : PhysProof.SchwartzSpace4 :=
      PhysProof.PauliJordan.coordinateDeriv μ (PhysProof.PauliJordan.coordinateDeriv μ φ)
    have hd2_zero (μ : Fin 4) : ∫ x : EuclideanSpace ℝ (Fin 4), d2 μ x = 0 :=
      integral_coordinateDeriv_eq_zero μ (PhysProof.PauliJordan.coordinateDeriv μ φ)
    have hfun : (⇑Dφ : EuclideanSpace ℝ (Fin 4) → ℝ) =
        fun x => (d2 0 x - ((d2 1 x + d2 2 x) + d2 3 x)) + (2 * Real.pi * 1) ^ 2 * φ x := by
      funext x
      simp [Dφ, PhysProof.PauliJordan.kleinGordon, d2, Fin.sum_univ_three]
    have i0 := (d2 0).integrable (μ := volume)
    have i1 := (d2 1).integrable (μ := volume)
    have i2 := (d2 2).integrable (μ := volume)
    have i3 := (d2 3).integrable (μ := volume)
    have iφ := φ.integrable (μ := volume)
    have i12 : Integrable (fun x => d2 1 x + d2 2 x) volume := i1.add i2
    have i123 : Integrable (fun x => (d2 1 x + d2 2 x) + d2 3 x) volume := i12.add i3
    have i0123 : Integrable (fun x => d2 0 x - ((d2 1 x + d2 2 x) + d2 3 x)) volume := i0.sub i123
    have imφ : Integrable (fun x => (2 * Real.pi * 1) ^ 2 * φ x) volume := iφ.const_mul _
    rw [hfun]
    dsimp only
    rw [integral_add i0123 imφ, integral_sub i0 i123, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, hd2_zero 0, hd2_zero 1, hd2_zero 2, hd2_zero 3]
    ring
  have hDφ_ne_zero : ∃ x₀ : EuclideanSpace ℝ (Fin 4), Dφ x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ x : EuclideanSpace ℝ (Fin 4), Dφ x = 0 := by
      simp only [hall, integral_zero]
    rw [hDφ_int] at hzero
    have hpos : 0 < (2 * Real.pi * 1) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 4), φ x :=
      mul_pos (sq_pos_of_pos (by positivity)) hφ_pos
    linarith
  obtain ⟨x₀, hx₀⟩ := hDφ_ne_zero
  refine ⟨φ, ?_⟩
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 4) => Dφ x * Dφ x) :=
    Dφ.continuous.mul Dφ.continuous
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 4) => Dφ x * Dφ x) :=
    schwartz_mul_integrable Dφ Dφ
  have hnn : ∀ x : EuclideanSpace ℝ (Fin 4), 0 ≤ Dφ x * Dφ x := fun x => mul_self_nonneg (Dφ x)
  have hne : Dφ x₀ * Dφ x₀ ≠ 0 := mul_ne_zero hx₀ hx₀
  exact integral_pos_of_integrable_nonneg_ne_zero hc hi hnn hne

theorem kleinGordonSqAction_not_zero_el :
    ¬ PhysProof.IsEulerLagrangeOpOf (kleinGordonSqAction 1) (fun _ _ => 0) := by
  obtain ⟨φ, hpos⟩ := exists_bump_kleinGordon_sq_pos
  have hderiv := (kleinGordonSqAction_isEulerLagrangeOp 1).1 φ φ
  have hsymm :
      (∫ x : EuclideanSpace ℝ (Fin 4),
        kleinGordonSqOp 1 (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) * φ x) =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        PhysProof.PauliJordan.kleinGordon 1 φ x * PhysProof.PauliJordan.kleinGordon 1 φ x := by
    have h1 := integral_kleinGordon_symm 1 (PhysProof.PauliJordan.kleinGordon 1 φ) φ
    have h2 : (fun x : EuclideanSpace ℝ (Fin 4) =>
        kleinGordonSqOp 1 (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) * φ x) =
        fun x => PhysProof.PauliJordan.kleinGordon 1
          (PhysProof.PauliJordan.kleinGordon 1 φ) x * φ x := by
      funext x
      rw [kleinGordon_sq_apply_eq_op 1 φ x]
    rw [h2]
    exact h1
  rw [hsymm] at hderiv
  exact PhysProof.not_isEulerLagrangeOpOf_zero_of_hasDerivAt_ne
    (kleinGordonSqAction 1) φ φ _ hpos.ne' hderiv

theorem freeScalarField_hasClassicalLimit :
    (PhysProof.freeScalarField 1 zero_lt_one).hasClassicalLimit
      (kleinGordonSqAction 1) (kleinGordonSqOp 1) := by
  refine ⟨⟨0, kleinGordonSqAction_nonneg 1⟩,
    ⟨fun _ => 0, fun φ => by rw [kleinGordonSqAction_zero]; exact kleinGordonSqAction_nonneg 1 φ⟩,
    ?_, ?_⟩
  · obtain ⟨φ, hpos⟩ := exists_bump_kleinGordon_sq_pos
    refine ⟨fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p), ?_⟩
    have heq : kleinGordonSqAction 1 (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p)) =
        (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 4),
          PhysProof.PauliJordan.kleinGordon 1 φ x * PhysProof.PauliJordan.kleinGordon 1 φ x := by
      unfold kleinGordonSqAction
      congr 1
      refine congrArg (fun F : EuclideanSpace ℝ (Fin 4) → ℝ => ∫ x, F x) (funext fun x => ?_)
      rw [← kleinGordon_apply_eq_op 1 φ x, sq]
    rw [heq]
    exact ne_of_gt (mul_pos (by norm_num) hpos)
  · intro i f g
    refine ⟨PhysProof.PauliJordan.kleinGordon 1 (PhysProof.PauliJordan.kleinGordon 1 f),
      fun x => kleinGordon_sq_apply_eq_op 1 f x, ?_⟩
    cases i
    have h2 := PhysProof.freeScalarField_twoPoint 1 zero_lt_one
      (PhysProof.PauliJordan.kleinGordon 1 (PhysProof.PauliJordan.kleinGordon 1 f)) g
    change PhysProof.smearedWightmanFunction (PhysProof.freeScalarField 1 zero_lt_one)
      [((), PhysProof.PauliJordan.kleinGordon 1 (PhysProof.PauliJordan.kleinGordon 1 f)),
       ((), g)] = 0
    rw [h2, PhysProof.FreeScalarLocalRealKleinGordon.restriction_kleinGordon, inner_zero_left]

theorem kleinGordonSqAction_coupled_nontrivial_el :
    PhysProof.IsEulerLagrangeOpOf (kleinGordonSqAction 1) (kleinGordonSqOp 1) ∧
    ¬ PhysProof.IsEulerLagrangeOpOf (kleinGordonSqAction 1) (fun _ _ => 0) ∧
    ∃ (f : PhysProof.SchwartzSpace4) (x : EuclideanSpace ℝ (Fin 4)),
      kleinGordonSqOp 1
        (fun p => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
        (WithLp.equiv 2 (Fin 4 → ℝ) x) ≠ 0 := by
  refine ⟨kleinGordonSqAction_isEulerLagrangeOp 1, kleinGordonSqAction_not_zero_el, ?_⟩
  obtain ⟨φ, hpos⟩ := exists_bump_kleinGordon_sq_pos
  have hsymm :
      (∫ x : EuclideanSpace ℝ (Fin 4),
        kleinGordonSqOp 1 (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) * φ x) =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        PhysProof.PauliJordan.kleinGordon 1 φ x * PhysProof.PauliJordan.kleinGordon 1 φ x := by
    have h1 := integral_kleinGordon_symm 1 (PhysProof.PauliJordan.kleinGordon 1 φ) φ
    have h2 : (fun x : EuclideanSpace ℝ (Fin 4) =>
        kleinGordonSqOp 1 (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) * φ x) =
        fun x => PhysProof.PauliJordan.kleinGordon 1
          (PhysProof.PauliJordan.kleinGordon 1 φ) x * φ x := by
      funext x
      rw [kleinGordon_sq_apply_eq_op 1 φ x]
    rw [h2]
    exact h1
  by_contra hAll
  push Not at hAll
  have hzero :
      (∫ x : EuclideanSpace ℝ (Fin 4),
        kleinGordonSqOp 1 (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) * φ x) = 0 := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin 4) =>
        kleinGordonSqOp 1 (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) * φ x) = fun _ => 0 := by
      funext x
      rw [hAll φ x, zero_mul]
    rw [hfn, MeasureTheory.integral_zero]
  rw [hsymm] at hzero
  exact hpos.ne' hzero

end FreeScalarClassicalLimitWitness

register_nontrivial_witness
  PhysProof.WightmanTheory.hasClassicalLimit
  PhysProof.TagRegistry.freeScalarField_hasClassicalLimit
  PhysProof.TagRegistry.kleinGordonSqAction_coupled_nontrivial_el
  "4th-order squared-residual KG action on free scalar field with coupled nonzero EL op"

assert_pure_kernel kleinGordonOp
assert_pure_kernel kleinGordonSqAction
assert_pure_kernel kleinGordonSqOp
assert_pure_kernel kleinGordonSqAction_isEulerLagrangeOp
assert_pure_kernel kleinGordonSqAction_not_zero_el
assert_pure_kernel kleinGordonSqAction_coupled_nontrivial_el
assert_pure_kernel freeScalarField_hasClassicalLimit

register_nontrivial_witness
  PhysProof.IsEulerLagrangeOpOf
  PhysProof.TagRegistry.quadMassAction_isEulerLagrangeOp
  PhysProof.TagRegistry.quadMassAction_not_zero_el
  "quadratic mass action S(phi) = 1/2 int phi^2 with Euler-Lagrange operator id != 0"

noncomputable def uniformByteDist : PhysProof.InformationTheory.FinDist (BitVec 8) :=
  PhysProof.InformationTheory.uniformDist (BitVec 8)

theorem uniformByteDist_entropy_ne_zero :
    PhysProof.InformationTheory.Hb uniformByteDist ≠ 0 := by
  have h := PhysProof.InformationTheory.ItsCryptoBridge.Hb_uniform_bitVec 8
  change PhysProof.InformationTheory.Hb (PhysProof.InformationTheory.uniformDist (BitVec 8)) ≠ 0
  rw [h]
  norm_num

theorem fixedByteCode_kraft :
    PhysProof.InformationTheory.kraftAdmissible (fun _ : BitVec 8 => 8) :=
  (PhysProof.InformationTheory.ItsCryptoBridge.otp_key_fixed_length_optimal 8).1

theorem fixedByteCode_expected_len_ne_zero :
    PhysProof.InformationTheory.L uniformByteDist (fun _ : BitVec 8 => 8) ≠ 0 := by
  have h := (PhysProof.InformationTheory.ItsCryptoBridge.otp_key_fixed_length_optimal 8).2
  change PhysProof.InformationTheory.L (PhysProof.InformationTheory.uniformDist (BitVec 8))
    (fun _ : BitVec 8 => 8) ≠ 0
  rw [h]
  norm_num

register_nontrivial_witness
  PhysProof.InformationTheory.FinDist
  PhysProof.TagRegistry.uniformByteDist
  PhysProof.TagRegistry.uniformByteDist_entropy_ne_zero
  "uniform 8-bit distribution over BitVec 8 with Shannon entropy Hb = 8 != 0"

register_nontrivial_witness
  PhysProof.InformationTheory.kraftAdmissible
  PhysProof.TagRegistry.fixedByteCode_kraft
  PhysProof.TagRegistry.fixedByteCode_expected_len_ne_zero
  "Kraft-admissible fixed 8-bit prefix code on BitVec 8 with expected length 8 != 0"

register_nontrivial_witness
  PhysProof.BusyBeaverHardwareBridge.OrbitStdStage3
  PhysProof.BusyBeaverHardwareBridge.counterLoopInit_orbitStd
  PhysProof.BusyBeaverHardwareBridge.counterLoopInit_pc_advances
  "2-instruction RV64I U-mode counter loop at DOMA_CODE_BASE whose PC advances under Stage-3 PMP"

register_nontrivial_witness
  PhysProof.BusyBeaverHardwareBridge.Stage3UmodeFactorsThrough
  PhysProof.BusyBeaverHardwareBridge.counterLoopInit_factors
  PhysProof.BusyBeaverHardwareBridge.counterLoopObs_step1_ne_step0
  "3-bit hardware slice (x1[1:0], pc[2]) of RV64I U-mode counter loop cycling tightly over all 8 states"

noncomputable def freeParticleLd : PhysProof.DiscreteMechanics.DiscreteLagrangian ℝ :=
  PhysProof.DiscreteMechanics.trapezoidalDiscreteLagrangian 1 (fun _ : ℝ => 0)

theorem freeParticleLd_ne_zero : freeParticleLd 0 1 ≠ 0 := by
  simp only [freeParticleLd, PhysProof.DiscreteMechanics.trapezoidalDiscreteLagrangian,
    RCLike.inner_apply, conj_trivial]
  norm_num

noncomputable def freeParticleDiscreteSym :
    PhysProof.DiscreteMechanics.DiscreteSymmetry
      (PhysProof.DiscreteMechanics.trapezoidalDiscreteLagrangian 1 (fun _ : ℝ => 0)) :=
  PhysProof.DiscreteMechanics.translationSymmetry 1 (fun _ : ℝ => 0) 1 (fun _ _ => rfl)

theorem freeParticleDiscreteSym_generator_ne_zero :
    freeParticleDiscreteSym.generator 0 ≠ 0 := by
  rw [freeParticleDiscreteSym, PhysProof.DiscreteMechanics.translationSymmetry_generator]
  norm_num

theorem freeParticleUniformPath_isDEL :
    PhysProof.DiscreteMechanics.IsDiscreteEulerLagrange
      (PhysProof.DiscreteMechanics.trapezoidalDiscreteLagrangian 1 (fun _ : ℝ => 0))
      1 (fun k => (k : ℝ)) := by
  intro k _
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, zero_apply]
  rw [PhysProof.DiscreteMechanics.trapezoidal_D2 1 one_ne_zero _ _ (differentiableAt_const 0) v,
    PhysProof.DiscreteMechanics.trapezoidal_D1 1 one_ne_zero _ _ (differentiableAt_const 0) v,
    (hasFDerivAt_const (0 : ℝ) _).fderiv]
  simp only [zero_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

theorem freeParticleUniformPath_momentum_ne_zero :
    PhysProof.DiscreteMechanics.discreteNoetherMomentum
      (PhysProof.DiscreteMechanics.trapezoidalDiscreteLagrangian 1 (fun _ : ℝ => 0))
      freeParticleDiscreteSym.generator 0 1 ≠ 0 := by
  unfold PhysProof.DiscreteMechanics.discreteNoetherMomentum
  rw [freeParticleDiscreteSym, PhysProof.DiscreteMechanics.translationSymmetry_generator,
    PhysProof.DiscreteMechanics.trapezoidal_D2 1 one_ne_zero 0 1 (differentiableAt_const 0) 1,
    (hasFDerivAt_const (0 : ℝ) _).fderiv]
  simp only [zero_apply, RCLike.inner_apply, conj_trivial]
  norm_num

register_nontrivial_witness
  PhysProof.DiscreteMechanics.DiscreteLagrangian
  PhysProof.TagRegistry.freeParticleLd
  PhysProof.TagRegistry.freeParticleLd_ne_zero
  "1D free-particle trapezoidal discrete Lagrangian with L_d(0, 1) = 1/2 != 0"

register_nontrivial_witness
  PhysProof.DiscreteMechanics.DiscreteSymmetry
  PhysProof.TagRegistry.freeParticleDiscreteSym
  PhysProof.TagRegistry.freeParticleDiscreteSym_generator_ne_zero
  "1D free-particle trapezoidal discrete Lagrangian with unit translation symmetry generator 1 != 0"

register_nontrivial_witness
  PhysProof.DiscreteMechanics.IsDiscreteEulerLagrange
  PhysProof.TagRegistry.freeParticleUniformPath_isDEL
  PhysProof.TagRegistry.freeParticleUniformPath_momentum_ne_zero
  "uniform-velocity trajectory q(k)=k solving free-particle DEL with conserved momentum 1 != 0"

theorem duffingDomainOrigin_mem :
    PhysProof.NeuralControl.MemBox2
      PhysProof.NeuralControl.DuffingCert.duffingSpec.domain 0 0 := by
  unfold PhysProof.NeuralControl.MemBox2 PhysProof.NeuralControl.MemBox1
    PhysProof.NeuralControl.toReal PhysProof.NeuralControl.KernelReplay.qScale
    PhysProof.NeuralControl.DuffingCert.duffingSpec
  norm_num

theorem duffingDomain_hi_ne_zero :
    PhysProof.NeuralControl.toReal
      PhysProof.NeuralControl.DuffingCert.duffingSpec.domain.x.hi ≠ 0 := by
  unfold PhysProof.NeuralControl.toReal PhysProof.NeuralControl.KernelReplay.qScale
    PhysProof.NeuralControl.DuffingCert.duffingSpec
  norm_num

register_nontrivial_witness
  PhysProof.NeuralControl.MemBox2
  PhysProof.TagRegistry.duffingDomainOrigin_mem
  PhysProof.TagRegistry.duffingDomain_hi_ne_zero
  "origin (0,0) in verified Q4.11 Duffing basin [-0.75, 0.75] x [-1, 1] with x.hi = 0.75 != 0"

noncomputable def allPlusLhvModel : LocalHiddenVariableModel :=
  PhysProof.Validation.RawData.BellBridge.lhvVertexToModel ⟨true, true, true, true⟩

theorem allPlusLhvModel_corr_ne_zero :
    allPlusLhvModel.correlation 0 0 ≠ 0 := by
  unfold allPlusLhvModel PhysProof.Validation.RawData.BellBridge.lhvVertexToModel
    LocalHiddenVariableModel.correlation PhysProof.Validation.RawData.BellBridge.lhvSign
  dsimp only
  simp only [↓reduceIte, mul_one, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul]
  norm_num

register_nontrivial_witness
  LocalHiddenVariableModel
  PhysProof.TagRegistry.allPlusLhvModel
  PhysProof.TagRegistry.allPlusLhvModel_corr_ne_zero
  "Dirac all-plus LHV vertex model with E(0,0) = 1 != 0"

theorem wcMac61_forgery_distinct_inputs :
    (0 : Fin PhysProofISA.ItsCrypto.P61) ≠ (1 : Fin PhysProofISA.ItsCrypto.P61) := by
  decide

register_nontrivial_witness
  PhysProof.Foundations.QuantumCrypto.IsTwoUniversal
  PhysProof.Foundations.QuantumCrypto.wcMac61_isTwoUniversal
  PhysProof.TagRegistry.wcMac61_forgery_distinct_inputs
  "strongly 2-universal Mersenne prime P61 Wegman-Carter hash family over distinct inputs 0 != 1"

register_nontrivial_witness
  PhysProof.Foundations.QuantumCrypto.IsExactTwoUniversal
  PhysProof.Foundations.QuantumCrypto.bitDotHash42_isExactTwoUniversal
  PhysProof.Foundations.QuantumCrypto.bitDotHash42_distinct_outputs
  "compressing F2^2 -> F2 exact 2-universal dot-product hash with h(1,0) != h(1,1)"

register_nontrivial_witness
  MState
  PhysProof.Foundations.QuantumCrypto.cqTwoQubitWitness
  PhysProof.Foundations.QuantumCrypto.cqTwoQubitWitness_offdiag_ne_zero
  "non-diagonal correlated 2-qubit CQ MState (|0><0|x|+><+| + |1><1|x|0><0|)/2 with m(0,0)(0,1) = 1/4 != 0"

register_nontrivial_witness
  PhysProof.Foundations.QuantumCrypto.IsCQMat
  PhysProof.Foundations.QuantumCrypto.cqTwoQubitWitness_isCQ
  PhysProof.Foundations.QuantumCrypto.cqTwoQubitWitness_offdiag_ne_zero
  "non-diagonal correlated 2-qubit CQ matrix with genuine quantum coherence m(0,0)(0,1) != 0 on E"

register_nontrivial_witness
  PhysProof.Foundations.QuantumCrypto.SupportedOnMat
  PhysProof.Foundations.QuantumCrypto.cqTwoQubitWitness_supportedOn_uniform
  PhysProof.Foundations.QuantumCrypto.cqTwoQubitWitness_offdiag_ne_zero
  "non-diagonal correlated CQ state supported on I_A tensor uniform_E with off-diagonal coherence != 0"

theorem idComplex_isHilbertSchmidt :
    PhysProof.Analysis.IsHilbertSchmidt (ContinuousLinearMap.id ℂ ℂ) :=
  ⟨Unit, (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis, (hasSum_fintype _).summable⟩

theorem idComplex_apply_one_ne_zero : ContinuousLinearMap.id ℂ ℂ 1 ≠ 0 :=
  one_ne_zero

register_nontrivial_witness
  PhysProof.Analysis.IsHilbertSchmidt
  PhysProof.TagRegistry.idComplex_isHilbertSchmidt
  PhysProof.TagRegistry.idComplex_apply_one_ne_zero
  "1D identity operator on C is Hilbert-Schmidt with id(1) = 1 != 0"

theorem natMulPi_step_ne_zero :
    (fun n : ℕ => (n : ℝ) * Real.pi) 1 ≠ 0 := by
  simp [Real.pi_ne_zero]

register_nontrivial_witness
  Real.IsEquidistributedModOne
  PhysProof.NumberTheory.Pi.isEquidistributedModOne_nat_mul_pi
  PhysProof.TagRegistry.natMulPi_step_ne_zero
  "Weyl sequence n*pi is equidistributed mod 1 with 1*pi = pi != 0"

assert_pure_kernel natMulPi_step_ne_zero
assert_pure_kernel wcMac61_forgery_distinct_inputs
assert_pure_kernel idComplex_isHilbertSchmidt
assert_pure_kernel idComplex_apply_one_ne_zero
assert_pure_kernel allPlusLhvModel_corr_ne_zero
assert_pure_kernel duffingDomainOrigin_mem
assert_pure_kernel duffingDomain_hi_ne_zero

assert_pure_kernel freeParticleLd_ne_zero
assert_pure_kernel freeParticleDiscreteSym_generator_ne_zero
assert_pure_kernel freeParticleUniformPath_isDEL
assert_pure_kernel freeParticleUniformPath_momentum_ne_zero

assert_pure_kernel kernelDecision_nontrivial
assert_pure_kernel sampleKernelComputation
assert_pure_kernel sampleKernelComputation_steps_pos
assert_pure_kernel quadMassAction
assert_pure_kernel quadMassELOp
assert_pure_kernel quadMassAction_isEulerLagrangeOp
assert_pure_kernel quadMassAction_not_zero_el
assert_pure_kernel uniformByteDist
assert_pure_kernel uniformByteDist_entropy_ne_zero
assert_pure_kernel fixedByteCode_kraft
assert_pure_kernel fixedByteCode_expected_len_ne_zero

add_to_phys_tag "PP-0279" "Elitzur gauge theorem" PhysProof.elitzur_theorem_statement
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.elitzur_theorem_statement
add_to_lit_ref BIB "OsterwalderSeiler1978" "Elitzur local symmetry" PhysProof.elitzur_theorem_statement

add_to_phys_tag "PP-0280" "3-SAT 1st moment bound" PhysProof.sat_hardness_first_moment_bound_matches_derived
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.sat_hardness_first_moment_bound_matches_derived
add_to_lit_ref BIB "FrancoPaull1983" "random 3-SAT bound" PhysProof.sat_hardness_first_moment_bound_matches_derived

add_to_phys_tag "PP-0281" "NIST 2015 E4 Bell cert" PhysProof.Validation.RawData.NistBell2015Cert.nist_combined_four_holdouts_e4_certificate
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.Validation.RawData.NistBell2015Cert.nist_combined_four_holdouts_e4_certificate
add_to_lit_ref BIB "Shalm2015" "NIST 2015 E4 holdouts" PhysProof.Validation.RawData.NistBell2015Cert.nist_combined_four_holdouts_e4_certificate

add_to_phys_tag "PP-0282" "CMS Dimuon B-L E4 cert" PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_bg_free_e4_certificate
add_to_phys_tier zero_axiom "empirical-epistemic" PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_bg_free_e4_certificate
add_to_lit_ref BIB "PDG2024" "CMS Open Data E4 cert" PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_bg_free_e4_certificate

add_to_phys_tag "PP-0283" "Storz 2023 Bell E4" PhysProof.Validation.RawData.StorzSuperconductingBellCert.storz_superconducting_bell_e4_certificate
add_to_phys_tier zero_axiom "empirical-epistemic" PhysProof.Validation.RawData.StorzSuperconductingBellCert.storz_superconducting_bell_e4_certificate
add_to_lit_ref BIB "Storz2023" "Supercond Bell E4" PhysProof.Validation.RawData.StorzSuperconductingBellCert.storz_superconducting_bell_e4_certificate

add_to_phys_tag "PP-0284" "Neutrino Osc E4 cert" PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert.neutrino_oscillation_poisson_e4_certificate
add_to_phys_tier zero_axiom "empirical-epistemic" PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert.neutrino_oscillation_poisson_e4_certificate
add_to_lit_ref BIB "PDG2024" "KamLAND/DayaBay/T2K E4" PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert.neutrino_oscillation_poisson_e4_certificate

add_to_phys_tag "PP-0285" "Landauer Raw E4 cert" PhysProof.Validation.RawData.LandauerRawTrajectoryCert.landauer_raw_trajectory_e4_certificate
add_to_phys_tier zero_axiom "empirical-epistemic" PhysProof.Validation.RawData.LandauerRawTrajectoryCert.landauer_raw_trajectory_e4_certificate
add_to_lit_ref BIB "Dago2021LandauerPRL" "4-exp Landauer E4 cert" PhysProof.Validation.RawData.LandauerRawTrajectoryCert.landauer_raw_trajectory_e4_certificate

add_to_phys_tag "PP-0286" "LVK Kerr Area E3.5" PhysProof.Validation.RawData.LvkKerrAreaCert.c2_lvk_kerr_area_e35_certificate
add_to_phys_tier zero_axiom "gravity-holography" PhysProof.Validation.RawData.LvkKerrAreaCert.c2_lvk_kerr_area_e35_certificate
add_to_lit_ref BIB "Hawking1971" "LVK Kerr area E3.5" PhysProof.Validation.RawData.LvkKerrAreaCert.c2_lvk_kerr_area_e35_certificate

add_to_phys_tag "PP-0287" "Cosmology LDLt E3.5" PhysProof.Validation.RawData.CosmologyLDLCert.c4_cosmology_ldlt_e35_certificate
add_to_phys_tier zero_axiom "gravity-holography" PhysProof.Validation.RawData.CosmologyLDLCert.c4_cosmology_ldlt_e35_certificate
add_to_lit_ref BIB "Planck2018VI" "DESI/SN LDL^T E3.5" PhysProof.Validation.RawData.CosmologyLDLCert.c4_cosmology_ldlt_e35_certificate

add_to_phys_tag "PP-0288" "QPU Dual-SDP E3.5" PhysProof.Validation.RawData.QpuShotCert.c5_qpu_dual_sdp_e35_certificate
add_to_phys_tier zero_axiom "quantum-info" PhysProof.Validation.RawData.QpuShotCert.c5_qpu_dual_sdp_e35_certificate
add_to_lit_ref BIB "PhysProof2026" "6-archive QPU SDP E3.5" PhysProof.Validation.RawData.QpuShotCert.c5_qpu_dual_sdp_e35_certificate

add_to_phys_tag "PP-0289" "Alpha-Recoil E4 cert" PhysProof.Validation.RawData.AlphaRecoilTabletopCert.alpha_recoil_tabletop_e4_certificate
add_to_phys_tier zero_axiom "empirical-epistemic" PhysProof.Validation.RawData.AlphaRecoilTabletopCert.alpha_recoil_tabletop_e4_certificate
add_to_lit_ref BIB "Morel2020RubidiumAlpha" "Rb-87 vs Cs-133 E4" PhysProof.Validation.RawData.AlphaRecoilTabletopCert.alpha_recoil_tabletop_e4_certificate

add_to_phys_tag "PP-0290" "CartPole 4D CROWN CIC0" PhysProof.NeuralControl.KernelReplay.CartPole4DCert.cartpole4d_crown_e4_certificate
add_to_phys_tier zero_axiom "classical-pde" PhysProof.NeuralControl.KernelReplay.CartPole4DCert.cartpole4d_crown_e4_certificate
add_to_lit_ref BIB "Huang2026DistributedABCrown" "4D CartPole CROWN CIC0" PhysProof.NeuralControl.KernelReplay.CartPole4DCert.cartpole4d_crown_e4_certificate

add_to_phys_tag "PP-0291" "Quadrotor 6D CROWN" PhysProof.NeuralControl.KernelReplay.Quadrotor6DCert.quadrotor6d_crown_e4_certificate
add_to_phys_tier zero_axiom "classical-pde" PhysProof.NeuralControl.KernelReplay.Quadrotor6DCert.quadrotor6d_crown_e4_certificate
add_to_lit_ref BIB "Huang2026DistributedABCrown" "6D Quadrotor CROWN" PhysProof.NeuralControl.KernelReplay.Quadrotor6DCert.quadrotor6d_crown_e4_certificate

add_to_phys_tag "PP-0292" "Symplectic 4D CROWN" PhysProof.NeuralControl.KernelReplay.Symplectic4DCert.symplectic4d_crown_e4_certificate
add_to_phys_tier zero_axiom "classical-pde" PhysProof.NeuralControl.KernelReplay.Symplectic4DCert.symplectic4d_crown_e4_certificate
add_to_lit_ref BIB "HairerLubichWanner2006" "4D Verlet CROWN CIC0" PhysProof.NeuralControl.KernelReplay.Symplectic4DCert.symplectic4d_crown_e4_certificate

add_to_phys_tag "PP-0293" "Lindblad 2Q CROWN" PhysProof.NeuralControl.KernelReplay.Lindblad2QCert.lindblad2q_crown_e4_certificate
add_to_phys_tier zero_axiom "quantum-info" PhysProof.NeuralControl.KernelReplay.Lindblad2QCert.lindblad2q_crown_e4_certificate
add_to_lit_ref BIB "Huang2026DistributedABCrown" "2Q Lindblad CROWN CIC0" PhysProof.NeuralControl.KernelReplay.Lindblad2QCert.lindblad2q_crown_e4_certificate

add_to_phys_tag "PP-0294" "Wave3 12-20D CROWN" PhysProof.NeuralControl.KernelReplay.Wave3UnstableCtrlCert.wave3_unstable_12d_16d_20d_crown_kernel_replay_cert
add_to_phys_tier zero_axiom "classical-pde" PhysProof.NeuralControl.KernelReplay.Wave3UnstableCtrlCert.wave3_unstable_12d_16d_20d_crown_kernel_replay_cert
add_to_lit_ref BIB "Huang2026DistributedABCrown" "12D/16D/20D CROWN CIC0" PhysProof.NeuralControl.KernelReplay.Wave3UnstableCtrlCert.wave3_unstable_12d_16d_20d_crown_kernel_replay_cert

add_to_phys_tag "PP-0295" "MVW2 Muon g-2 Cert" PhysProof.TheoryCerts.Mvw2Pilot.cert_bundle_all_controls_pass
add_to_phys_tier zero_axiom "empirical-epistemic" PhysProof.TheoryCerts.Mvw2Pilot.cert_bundle_all_controls_pass
add_to_lit_ref BIB "Aliberti2025WP25" "WP25/FNAL g-2 cert" PhysProof.TheoryCerts.Mvw2Pilot.cert_bundle_all_controls_pass

add_to_phys_tag "PP-0296" "UV Z-prime LQ Cert" PhysProof.TheoryCerts.UvZPrimeLeptoquark.cert_bundle_all_controls_pass
add_to_phys_tier zero_axiom "empirical-epistemic" PhysProof.TheoryCerts.UvZPrimeLeptoquark.cert_bundle_all_controls_pass
add_to_lit_ref BIB "PDG2026BBN" "UV Z-prime/LQ BBN cert" PhysProof.TheoryCerts.UvZPrimeLeptoquark.cert_bundle_all_controls_pass

add_to_phys_tag "PP-0297" "Peano Landauer fiber" PhysProof.InformationThermodynamics.LandauerErasureCert.landauer_fiber_bath_bound
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationThermodynamics.LandauerErasureCert.landauer_fiber_bath_bound
add_to_lit_ref BIB "Landauer1961" "Zero-Mathlib fiber bd" PhysProof.InformationThermodynamics.LandauerErasureCert.landauer_fiber_bath_bound

add_to_phys_tag "PP-0298" "Compact simple E8" PhysProof.E8GeckCompactSimple.compactSimple
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.E8GeckCompactSimple.compactSimple
add_to_lit_ref BIB "Humphreys1972" "Compact simple E8" PhysProof.E8GeckCompactSimple.compactSimple

add_to_phys_tag "PP-0299" "Compact simple G2" PhysProof.G₂_compactSimple_constructed
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.G₂_compactSimple_constructed
add_to_lit_ref BIB "BaezHuerta2010" "G2 = Aut(O) compact" PhysProof.G₂_compactSimple_constructed

add_to_phys_tag "PP-0300" "Compact simple Spin10" PhysProof.EuclideanSpin.spin10_compactSimple
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.EuclideanSpin.spin10_compactSimple
add_to_lit_ref BIB "BaezHuerta2010" "Spin(10) compact simple" PhysProof.EuclideanSpin.spin10_compactSimple

add_to_phys_tag "PP-0301" "Spin(10) chiral irrep" PhysProof.EuclideanSpin10SpinorIrreducible.chiralRep_isIrreducible
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.EuclideanSpin10SpinorIrreducible.chiralRep_isIrreducible
add_to_lit_ref BIB "BaezHuerta2010" "16-dim chiral spinor" PhysProof.EuclideanSpin10SpinorIrreducible.chiralRep_isIrreducible

add_to_phys_tag "PP-0302" "SU(n) simply connected" PhysProof.SpecialUnitarySimplyConnected.simplyConnected
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.SpecialUnitarySimplyConnected.simplyConnected
add_to_lit_ref BIB "Hall2015" "pi_1(SU(n)) = 1" PhysProof.SpecialUnitarySimplyConnected.simplyConnected

add_to_phys_tag "PP-0303" "SU(2) Clebsch-Gordan" PhysProof.SU2PolynomialUnitaryClebschGordan.unitaryEquiv_equivariant
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.SU2PolynomialUnitaryClebschGordan.unitaryEquiv_equivariant
add_to_lit_ref BIB "Hall2015" "Unitary CG intertwiner" PhysProof.SU2PolynomialUnitaryClebschGordan.unitaryEquiv_equivariant

add_to_phys_tag "PP-0304" "Tomita bounded recov" PhysProof.ModularTheory.BoundedRecovery.bounded_recovery
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.ModularTheory.BoundedRecovery.bounded_recovery
add_to_lit_ref BIB "RieffelVanDaele1977" "Tomita bounded recovery" PhysProof.ModularTheory.BoundedRecovery.bounded_recovery

add_to_phys_tag "PP-0305" "Tomita modular covar" PhysProof.ModularTheory.BoundedRecovery.StandardModularData.modular_covariance_iff
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.ModularTheory.BoundedRecovery.StandardModularData.modular_covariance_iff
add_to_lit_ref BIB "Takesaki1970" "sigma_t(M) = M iff" PhysProof.ModularTheory.BoundedRecovery.StandardModularData.modular_covariance_iff

add_to_phys_tag "PP-0306" "Witten-CLPW S_gen max" PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge.modular_gibbs_maximizes_generalized_entropy
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge.modular_gibbs_maximizes_generalized_entropy
add_to_lit_ref BIB "Witten2022CrossedProduct" "S_gen max at Gibbs" PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge.modular_gibbs_maximizes_generalized_entropy

add_to_phys_tag "PP-0307" "Sandwiched Renyi DPI" sandwichedRenyiEntropy_DPI
add_to_phys_tier kernel_pure "quantum-info" sandwichedRenyiEntropy_DPI
add_to_lit_ref BIB "LiebRuskai1973" "Frank-Lieb Renyi DPI" sandwichedRenyiEntropy_DPI

add_to_phys_tag "PP-0308" "Umegaki joint convex" qRelativeEnt_joint_convexity
add_to_phys_tier kernel_pure "quantum-info" qRelativeEnt_joint_convexity
add_to_lit_ref BIB "LiebRuskai1973" "Umegaki joint convexity" qRelativeEnt_joint_convexity

add_to_phys_tag "PP-0309" "Choi-Jamiolkowski PSD" CPTPMap.choi_PSD_of_CPTP
add_to_phys_tier kernel_pure "quantum-info" CPTPMap.choi_PSD_of_CPTP
add_to_lit_ref BIB "NielsenChuang2010" "Choi matrix PSD" CPTPMap.choi_PSD_of_CPTP

add_to_phys_tag "PP-0310" "Watrous Diamond SDP" PhysProof.QuantumInfo.DiamondSDP.c5_osiris_ibmFez_diamondDistance_certified
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumInfo.DiamondSDP.c5_osiris_ibmFez_diamondDistance_certified
add_to_lit_ref BIB "NielsenChuang2010" "Watrous dual-SDP norm" PhysProof.QuantumInfo.DiamondSDP.c5_osiris_ibmFez_diamondDistance_certified

add_to_phys_tag "PP-0311" "Lieb-Robinson cone" PhysProof.QuantumInfo.LiebRobinson.ratLiebRobinsonEnvelope_sound
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumInfo.LiebRobinson.ratLiebRobinsonEnvelope_sound
add_to_lit_ref BIB "Tran2021PowerLawLR" "Lieb-Robinson bound" PhysProof.QuantumInfo.LiebRobinson.ratLiebRobinsonEnvelope_sound

add_to_phys_tag "PP-0312" "Maximally entangled" Ket.MES_isEntangled
add_to_phys_tier kernel_pure "quantum-info" Ket.MES_isEntangled
add_to_lit_ref BIB "NielsenChuang2010" "d-dim MES entangled" Ket.MES_isEntangled

add_to_phys_tag "PP-0313" "Photon sphere peak 3M" PhysProof.Physics.Gravity.PhotonSphere.schwarzschildNullPotential_lt_peak_of_ne
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Physics.Gravity.PhotonSphere.schwarzschildNullPotential_lt_peak_of_ne
add_to_lit_ref BIB "EHT2019" "r=3M unique null peak" PhysProof.Physics.Gravity.PhotonSphere.schwarzschildNullPotential_lt_peak_of_ne

add_to_phys_tag "PP-0314" "Schwarzschild PPN=1" PhysProof.Physics.Gravity.SchwarzschildPPN.ppn_coefficients_unique
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Physics.Gravity.SchwarzschildPPN.ppn_coefficients_unique
add_to_lit_ref BIB "Will2014" "PPN beta=gamma=1 unique" PhysProof.Physics.Gravity.SchwarzschildPPN.ppn_coefficients_unique

add_to_phys_tag "PP-0315" "Order+Number=Geometry" PhysProof.Pregeometry.order_plus_number_eq_geometry
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.order_plus_number_eq_geometry
add_to_lit_ref BIB "Surya2019" "2D Malament-Sorkin" PhysProof.Pregeometry.order_plus_number_eq_geometry

add_to_phys_tag "PP-0316" "Bekenstein causet cap" PhysProof.Pregeometry.bekenstein_constrains_causet_size
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.bekenstein_constrains_causet_size
add_to_lit_ref BIB "Bekenstein1981" "Bekenstein finiteness" PhysProof.Pregeometry.bekenstein_constrains_causet_size

add_to_phys_tag "PP-0317" "Myrheim-Meyer SLLN" PhysProof.MyrheimMeyerStrongLaw.ae_prefixFraction_tendsto
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.MyrheimMeyerStrongLaw.ae_prefixFraction_tendsto
add_to_lit_ref BIB "Surya2019" "2D Myrheim-Meyer a.e." PhysProof.MyrheimMeyerStrongLaw.ae_prefixFraction_tendsto

add_to_phys_tag "PP-0318" "HaPPY 3-qutrit QEC" PhysProof.ThreeQutritErasureCode.recoverReference_erasure
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.ThreeQutritErasureCode.recoverReference_erasure
add_to_lit_ref BIB "Pastawski2015" "3-qutrit erasure QEC" PhysProof.ThreeQutritErasureCode.recoverReference_erasure

add_to_phys_tag "PP-0319" "Bulk operator recon" PhysProof.ThreeQutritOperatorReconstruction.encoder_adjoint_reconstruct
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.ThreeQutritOperatorReconstruction.encoder_adjoint_reconstruct
add_to_lit_ref BIB "Almheiri2015QEC" "2-qutrit wedge recon" PhysProof.ThreeQutritOperatorReconstruction.encoder_adjoint_reconstruct

add_to_phys_tag "PP-0320" "Grid discrete IVT" PhysProof.GridAreaLaw.exists_flip
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.GridAreaLaw.exists_flip
add_to_lit_ref BIB "PhysProof2026" "Grid discrete IVT" PhysProof.GridAreaLaw.exists_flip

add_to_phys_tag "PP-0321" "Grid proper-box CMI" PhysProof.GridAreaLaw.abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.GridAreaLaw.abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox
add_to_lit_ref BIB "Hastings2007" "2D proper-box CMI bound" PhysProof.GridAreaLaw.abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox

add_to_phys_tag "PP-0322" "Grid circuit CMI" PhysProof.GridAreaLaw.abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox_everyLine
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.GridAreaLaw.abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox_everyLine
add_to_lit_ref BIB "Hastings2007" "Edge-circuit CMI bound" PhysProof.GridAreaLaw.abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox_everyLine

add_to_phys_tag "PP-0323" "Goodhart decoupling" PhysProof.ProofEconomy.goodhart_decoupling
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.ProofEconomy.goodhart_decoupling
add_to_lit_ref BIB "Tao2026ICM" "Goodhart decoupling" PhysProof.ProofEconomy.goodhart_decoupling

add_to_phys_tag "PP-0324" "Curation precision" PhysProof.ProofEconomy.curation_requirement
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.ProofEconomy.curation_requirement
add_to_lit_ref BIB "Tao2026ICM" "SNR curation threshold" PhysProof.ProofEconomy.curation_requirement

add_to_phys_tag "PP-0325" "Triage <= filtered" PhysProof.ProofEconomy.triageYield_le_filteredYield
add_to_phys_tier kernel_pure "empirical-epistemic" PhysProof.ProofEconomy.triageYield_le_filteredYield
add_to_lit_ref BIB "Tao2026ICM" "Pre-filter yield dom" PhysProof.ProofEconomy.triageYield_le_filteredYield

add_to_phys_tag "PP-0326" "Zeta negative (-2,1)" PhysProof.ZetaZeroSymmetry.riemannZeta_neg_of_mem_Ioo_neg_two_one
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.ZetaZeroSymmetry.riemannZeta_neg_of_mem_Ioo_neg_two_one
add_to_lit_ref BIB "DLMF" "zeta(s)<0 on (-2,1)" PhysProof.ZetaZeroSymmetry.riemannZeta_neg_of_mem_Ioo_neg_two_one

add_to_phys_tag "PP-0327" "Zeta 4-fold symmetry" PhysProof.ZetaZeroSymmetry.offLine_criticalZero_four_distinct
add_to_phys_tier kernel_pure "number-theory-zeta" PhysProof.ZetaZeroSymmetry.offLine_criticalZero_four_distinct
add_to_lit_ref BIB "DLMF" "off-line 4-zero orbit" PhysProof.ZetaZeroSymmetry.offLine_criticalZero_four_distinct

add_to_phys_tag "PP-0328" "4D strip Fourier ext" PhysProof.UniformStripFourierExtension.differentiableOn_extension
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.UniformStripFourierExtension.differentiableOn_extension
add_to_lit_ref BIB "StreaterWightman1964" "4D strip analytic ext" PhysProof.UniformStripFourierExtension.differentiableOn_extension

add_to_phys_tag "PP-0329" "Nelson analytic vector" PhysProof.UnboundedOperator.nelson_analytic_vector_ess_self_adjoint_axiom
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.UnboundedOperator.nelson_analytic_vector_ess_self_adjoint_axiom
add_to_lit_ref BIB "Nelson1959AnalyticVectors" "Nelson 1959 Thm" PhysProof.UnboundedOperator.nelson_analytic_vector_ess_self_adjoint_axiom

add_to_phys_tag "PP-0330" "Bochner-Minlos ext" PhysProof.minlos_extension
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.minlos_extension
add_to_lit_ref BIB "DouglasBochner2026" "Minlos Radon measure" PhysProof.minlos_extension

add_to_phys_tag "PP-0331" "Plaquette holonomy F" PhysProof.UnitaryBundleLift.Identification.norm_rectHolonomy_sub_area_le
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.UnitaryBundleLift.Identification.norm_rectHolonomy_sub_area_le
add_to_lit_ref BIB "KobayashiNomizu1963" "-S*T*[a,b] holonomy" PhysProof.UnitaryBundleLift.Identification.norm_rectHolonomy_sub_area_le

add_to_phys_tag "PP-0332" "Even-torus Wilson RP" PhysProof.WilsonEvenTorusLinkReflection.internalTangentLinkTraceEven_pair_nonneg
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.WilsonEvenTorusLinkReflection.internalTangentLinkTraceEven_pair_nonneg
add_to_lit_ref BIB "OsterwalderSeiler1978" "Even-torus link RP" PhysProof.WilsonEvenTorusLinkReflection.internalTangentLinkTraceEven_pair_nonneg

add_to_phys_tag "PP-0342" "Free field meets OS" PhysProof.FreeSchwinger.freeField_meets_reconstruction_hypotheses
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.FreeSchwinger.freeField_meets_reconstruction_hypotheses
add_to_lit_ref OS "CMP 42 (1975)" "free-field example" PhysProof.FreeSchwinger.freeField_meets_reconstruction_hypotheses
add_to_lit_ref BIB "GlimmJaffe1987" "free field OS axioms" PhysProof.FreeSchwinger.freeField_meets_reconstruction_hypotheses

add_to_phys_tag "PP-0346" "OS gap to Wightman" PhysProof.OS_massGap_implies_Wightman_massGap_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.OS_massGap_implies_Wightman_massGap_unconditional
add_to_lit_ref OS "CMP 42 (1975)" "axiom-based form" PhysProof.OS_massGap_implies_Wightman_massGap_unconditional

add_to_phys_tag "PP-0347" "OS recon with gap" PhysProof.os_reconstruction_with_mass_gap_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.os_reconstruction_with_mass_gap_unconditional
add_to_lit_ref OS "CMP 42 (1975)" "axiom-based form" PhysProof.os_reconstruction_with_mass_gap_unconditional

add_to_phys_tag "PP-0348" "lattice stand-in" PhysProof.lattice_to_wightman_unconditional
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.lattice_to_wightman_unconditional
add_to_lit_ref YM "Clay §1" "named target only" PhysProof.lattice_to_wightman_unconditional

add_to_phys_tag "PP-0349" "lattice stand-in +" PhysProof.lattice_to_wightman_unconditional_strong
add_to_phys_tier frontier "qft-gauge-geometry" PhysProof.lattice_to_wightman_unconditional_strong
add_to_lit_ref YM "Clay §1" "named target only" PhysProof.lattice_to_wightman_unconditional_strong

assert_phys_tags_unique
verify_phys_tier_kernel_pure

assert_premises_not_refutable PhysProof.yang_mills_existence_and_mass_gap
assert_premises_not_refutable PhysProof.yang_mills_existence_and_mass_gap_unconditional
assert_premises_not_refutable PhysProof.yang_mills_3d_mass_gap_unconditional
assert_premises_not_refutable PhysProof.Constructive.yang_mills_continuum_limit_unconditional
assert_premises_not_refutable PhysProof.OS_reconstruction_unconditional
assert_premises_not_refutable PhysProof.stones_theorem_unconditional
assert_premises_not_refutable PhysProof.Constructive.temporalTransferMatrix_positive_unconditional
assert_premises_not_refutable PhysProof.cpt_theorem_unconditional
assert_premises_not_refutable PhysProof.anomaly_cancels_su5
assert_premises_not_refutable PhysProof.gravitational_anomaly_cancels
assert_premises_not_refutable PhysProof.grand_unified_proof_su5_unconditional
assert_premises_not_refutable PhysProof.grand_unified_proof_spin10_unconditional
assert_premises_not_refutable PhysProof.mass_gap_universality_unconditional
assert_premises_not_refutable PhysProof.grand_unified_bootstrap_unconditional
assert_premises_not_refutable PhysProof.it_from_bit
assert_premises_not_refutable PhysProof.kernel_simulable_by_bf
assert_premises_not_refutable PhysProof.gapDetectorUnary_correct
assert_premises_not_refutable PhysProof.RiemannHypothesis.berryKeatingConjecture
assert_premises_not_refutable PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
assert_premises_not_refutable PhysProof.Awareness.physproof_isAware
assert_premises_not_refutable PhysProof.Awareness.physproof_isAware_unconditional
assert_premises_not_refutable PhysProof.CyclicUniverse.psi_periodic
assert_premises_not_refutable PhysProof.CyclicUniverse.no_period_of_irrational
assert_premises_not_refutable PhysProof.CyclicUniverse.SQB_periodic
assert_premises_not_refutable PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
assert_premises_not_refutable PhysProof.CyclicUniverse.bb_window_nonempty
assert_premises_not_refutable PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound
assert_premises_not_refutable PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length
assert_premises_not_refutable PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound
assert_premises_not_refutable PhysProof.Symplectic.stormerVerlet_contDiff_isSymplectic
assert_premises_not_refutable PhysProof.Symplectic.yoshida4_contDiff_isSymplectic
assert_premises_not_refutable PhysProof.Symplectic.verletHO_energy_bounded_all_time
assert_premises_not_refutable PhysProof.DiscreteMechanics.discrete_noether_telescoping
assert_premises_not_refutable PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability
assert_premises_not_refutable PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge
assert_premises_not_refutable PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb
assert_premises_not_refutable PhysProof.Foundations.QuantumCrypto.authenticated_pa_composable_security
assert_premises_not_refutable PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security
assert_premises_not_refutable PhysProof.Foundations.QuantumCrypto.dupuis_renyi_privacy_amplification
assert_premises_not_refutable PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative
assert_premises_not_refutable PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow
assert_premises_not_refutable PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2
assert_premises_not_refutable PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi
assert_premises_not_refutable PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality
assert_premises_not_refutable PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA
assert_premises_not_refutable PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact
assert_premises_not_refutable PhysProof.NumberTheory.Pi.flint_hills_summable
assert_premises_not_refutable PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay
assert_premises_not_refutable PhysProof.NumberTheory.Pi.isBorelNormal_stoneham
assert_premises_not_refutable PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness
assert_premises_not_refutable PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity
assert_premises_not_refutable PhysProof.NumberTheory.Pi.bbp_pi_sq_identity
assert_premises_not_refutable PhysProof.RandomSAT.fixed_clause_limiting_threshold
assert_premises_not_refutable PhysProof.RandomSAT.sat_threshold_variance_scaling
assert_premises_not_refutable PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal
assert_premises_not_refutable PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete
assert_premises_not_refutable PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality
assert_premises_not_refutable PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_bounded_cell_probe_thermo_synthesis
register_nontrivial_witness
  PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D
  PhysProof.Physics.QFT.ScaleToConformal4D.emRadiationTensor
  PhysProof.Physics.QFT.ScaleToConformal4D.emRadiationTensor_nontrivial_ne_zero
  "traceless 4D EM radiation stress-energy tensor diag(3,1,1,1) with T_00 = 3 != 0"

assert_premises_not_refutable PhysProof.Physics.CondensedMatter.BKTUniversalJump.kt_rg_hyperbola_invariant
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.BKTUniversalJump.kt_superfluid_phase_bound
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
assert_premises_not_refutable PhysProof.Physics.Quantum.GOERMTUniversality.so2_conj_preserves_goeGap
assert_premises_not_refutable PhysProof.Physics.Quantum.GOERMTUniversality.goe_rmt_universality_and_wigner_surmise
assert_premises_not_refutable PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_horizon_ordering
assert_premises_not_refutable PhysProof.Physics.Gravity.KerrCauchyHorizon.kappa_cauchy_dominates_event
assert_premises_not_refutable PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability
assert_premises_not_refutable PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D.dilatationDiv_eq_trace
assert_premises_not_refutable PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D.specialConformalDiv_eq
assert_premises_not_refutable PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra
register_nontrivial_witness
  PhysProof.Physics.QFT.ScaleToConformal4D.PolchinskiVirialJet
  PhysProof.Physics.QFT.ScaleToConformal4D.freeScalarHarmonicVirialWitness
  PhysProof.Physics.QFT.ScaleToConformal4D.freeScalarHarmonicVirialWitness_nontrivial
  "non-zero harmonic free massless scalar 3-jet Polchinski virial improvement witness (trace=4 -> Theta_00=4/3, trace=0)"

assert_premises_not_refutable PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure
assert_premises_not_refutable PhysProof.Physics.QFT.ScaleToConformal4D.so42_full_15d_lie_algebra_and_polchinski_improvement
assert_premises_not_refutable PhysProof.bkt_bishop_reppy_e3_empirical_bridge
assert_premises_not_refutable PhysProof.Analysis.Sobolev.rellich_kondrachov_H01_isCompact
assert_premises_not_refutable PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.hasse_weil_local_functional_and_positivity
assert_premises_not_refutable PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_newton_trace_cassini_positivity
assert_premises_not_refutable PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_gram_conformal_unitarity_iff_hasse
assert_premises_not_refutable PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.bsd_benchmark_curves_11a1_37a1_hasse_verified
assert_premises_not_refutable PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert.acrobot_hybrid4d_crown_e4_certificate
assert_premises_not_refutable PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert.toffoli3q6d_crown_e4_certificate
assert_premises_not_refutable PhysProof.Analysis.Operator.IntegerGramPSDCert.integer_gram_psd_cic0_certificate

noncomputable def finTwoTwoPartCodeWitness :
    PhysProof.InformationTheory.VariationalMDL.TwoPartCode (Fin 2) (Fin 2) where
  map := fun h => some h
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  prior_summable := (hasSum_fintype _).summable
  prior_sum_le_one := by
    rw [tsum_fintype, Fin.sum_univ_two]
    norm_num

theorem finTwoTwoPartCodeWitness_nontrivial :
    finTwoTwoPartCodeWitness.prior 0 ≠ 0 := by
  unfold finTwoTwoPartCodeWitness
  norm_num

register_nontrivial_witness
  PhysProof.InformationTheory.VariationalMDL.TwoPartCode
  PhysProof.TagRegistry.finTwoTwoPartCodeWitness
  PhysProof.TagRegistry.finTwoTwoPartCodeWitness_nontrivial
  "uniform 2-hypothesis TwoPartCode on Fin 2 with prior(0) = 1/2 != 0"

noncomputable def finTwoPriorDomWitness :
    PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.PriorDominatedBy
      finTwoTwoPartCodeWitness (fun _ => (1 / 2 : ℝ)) :=
  PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.PriorDominatedBy.selfBayes
    finTwoTwoPartCodeWitness (fun _ => (1 / 2 : ℝ))

theorem finTwoPriorDomWitness_nontrivial :
    finTwoPriorDomWitness.prefixComplexity ≠ 0 := by
  unfold finTwoPriorDomWitness
    PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.PriorDominatedBy.selfBayes
    PhysProof.InformationTheory.VariationalMDL.bayesCodeLength
    PhysProof.InformationTheory.VariationalMDL.bayesMarginalProb
    PhysProof.InformationTheory.VariationalMDL.bayesTerm
    finTwoTwoPartCodeWitness
  dsimp only
  rw [tsum_fintype, Fin.sum_univ_two]
  have hsum : (1 / 2 : ℝ) * (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [hsum, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  norm_num

assert_pure_kernel finTwoTwoPartCodeWitness
assert_pure_kernel finTwoTwoPartCodeWitness_nontrivial
assert_pure_kernel finTwoPriorDomWitness
assert_pure_kernel finTwoPriorDomWitness_nontrivial

register_nontrivial_witness
  PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.PriorDominatedBy
  PhysProof.TagRegistry.finTwoPriorDomWitness
  PhysProof.TagRegistry.finTwoPriorDomWitness_nontrivial
  "selfBayes PriorDominatedBy witness on Fin 2 with prefixComplexity = 1 != 0"

noncomputable def unitPhysicalEncoderThermoWitness :
    PhysProof.InformationThermodynamics.PhysicalDescriptionLength.PhysicalEncoderThermoSpec where
  vocabSize := 16
  kB := 1
  temp := 1
  mobility := 1
  wMin := 1
  holdPower := 1
  hkB := zero_lt_one
  htemp := zero_lt_one
  hmobility := zero_lt_one
  hwMin := zero_le_one
  hholdPower := zero_lt_one

theorem unitPhysicalEncoderThermoWitness_nontrivial :
    unitPhysicalEncoderThermoWitness.wMin ≠ 0 :=
  one_ne_zero

assert_pure_kernel unitPhysicalEncoderThermoWitness
assert_pure_kernel unitPhysicalEncoderThermoWitness_nontrivial

register_nontrivial_witness
  PhysProof.InformationThermodynamics.PhysicalDescriptionLength.PhysicalEncoderThermoSpec
  PhysProof.TagRegistry.unitPhysicalEncoderThermoWitness
  PhysProof.TagRegistry.unitPhysicalEncoderThermoWitness_nontrivial
  "unit-parameter 16-vocab PhysicalEncoderThermoSpec with wMin = 1 != 0"

def zeroizeByteTraceWitness :
    PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.EncoderHardwareTrace 16 2 4 :=
  PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.zeroizeByteTrace 16 2 4

theorem zeroizeByteTraceWitness_nontrivial :
    PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.traceTotalBitErasures
      zeroizeByteTraceWitness ≠ 0 := by
  have h := (PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.trace_hardware_zeroize_byte_positive_witness 16 2 4).1
  unfold zeroizeByteTraceWitness
  rw [h]
  decide

assert_pure_kernel zeroizeByteTraceWitness
assert_pure_kernel zeroizeByteTraceWitness_nontrivial

register_nontrivial_witness
  PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.EncoderHardwareTrace
  PhysProof.TagRegistry.zeroizeByteTraceWitness
  PhysProof.TagRegistry.zeroizeByteTraceWitness_nontrivial
  "16-vocab 4x23 EncoderHardwareTrace (R_t=2, R_s=4) zeroizing 0xFF with 8 bit erasures != 0"

open scoped ComplexOrder PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport in
noncomputable def complexExtendedTraceWitness :
    PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.ExtendedTrace ℂ :=
  (PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.ClosedTwoSidedIdeal.bot
    (A := ℂ)).indicatorTrace

open scoped ComplexOrder PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport in
theorem complexExtendedTraceWitness_nontrivial :
    complexExtendedTraceWitness ⟨1, zero_le_one⟩ ≠ 0 := by
  change (PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.ClosedTwoSidedIdeal.bot
    (A := ℂ)).indicatorTrace ⟨1, zero_le_one⟩ ≠ 0
  have h1 : (1 : ℂ) ∉
      PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.ClosedTwoSidedIdeal.bot (A := ℂ) := by
    intro hmem
    have hzero : (1 : ℂ) = 0 := hmem
    exact one_ne_zero hzero
  simp [PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.ClosedTwoSidedIdeal.indicatorTrace, h1]

assert_pure_kernel complexExtendedTraceWitness
assert_pure_kernel complexExtendedTraceWitness_nontrivial

register_nontrivial_witness
  PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.ExtendedTrace
  PhysProof.TagRegistry.complexExtendedTraceWitness
  PhysProof.TagRegistry.complexExtendedTraceWitness_nontrivial
  "indicator ExtendedTrace of the zero ideal on ℂ mapping 1 to ⊤ != 0"

open MeasureTheory in
noncomputable def qubitPBRModelWitness :
    PhysProof.PBR.OntologicalModel ![PhysProof.PBR.ketZero, PhysProof.PBR.ketPlus]
      (fun t : Fin 2 => Measure.dirac t) 2 :=
  PhysProof.PBR.diracModel _ 2

theorem qubitPBRModelWitness_nontrivial :
    MState.pure PhysProof.PBR.ketZero ≠ MState.pure PhysProof.PBR.ketPlus ∧
      qubitPBRModelWitness.PreparationIndependent :=
  ⟨PhysProof.PBR.pbr_premises_satisfiable.1, PhysProof.PBR.pbr_premises_satisfiable.2 2⟩

theorem qubitPBRModelWitness_preparationIndependent :
    qubitPBRModelWitness.PreparationIndependent :=
  qubitPBRModelWitness_nontrivial.2

theorem ketPlus_amplitudes_ne_zero :
    PhysProof.PBR.ketPlus.vec 0 ≠ 0 ∧ PhysProof.PBR.ketPlus.vec 1 ≠ 0 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two))
  exact ⟨h, h⟩

assert_pure_kernel qubitPBRModelWitness
assert_pure_kernel qubitPBRModelWitness_nontrivial
assert_pure_kernel qubitPBRModelWitness_preparationIndependent
assert_pure_kernel ketPlus_amplitudes_ne_zero

register_nontrivial_witness
  PhysProof.PBR.OntologicalModel
  PhysProof.TagRegistry.qubitPBRModelWitness
  PhysProof.TagRegistry.qubitPBRModelWitness_nontrivial
  "preparation-independent two-copy model of the distinct qubit states |0> and |+>"

register_nontrivial_witness
  PhysProof.PBR.OntologicalModel.PreparationIndependent
  PhysProof.TagRegistry.qubitPBRModelWitness_preparationIndependent
  PhysProof.TagRegistry.qubitPBRModelWitness_nontrivial
  "independent two-copy preparations of the distinct qubit states |0> and |+>"

register_nontrivial_witness
  Ket
  PhysProof.PBR.ketPlus
  PhysProof.TagRegistry.ketPlus_amplitudes_ne_zero
  "qubit superposition |+> with both amplitudes 1/sqrt 2 != 0"

theorem pmDichotomicWitness :
    PhysProof.Quantum.Contextuality.PeresMermin.IsDichotomic (fun _ _ => 1) :=
  fun _ _ => Or.inl rfl

assert_pure_kernel pmDichotomicWitness

register_nontrivial_witness
  PhysProof.Quantum.Contextuality.PeresMermin.IsDichotomic
  PhysProof.TagRegistry.pmDichotomicWitness
  PhysProof.Quantum.Contextuality.PeresMermin.classical_five_contexts_satisfiable
  "concrete +-1 NCHV assignment scoring 4 across five Peres-Mermin contexts"

register_nontrivial_witness
  PhysProof.Quantum.Contextuality.PeresMermin.Op2
  PhysProof.Quantum.Contextuality.PeresMermin.maximallyMixed2
  PhysProof.Quantum.Contextuality.PeresMermin.maximallyMixed2_witness_eq_six
  "two-qubit maximally mixed density operator I/4 with witness expectation 6"

assert_premises_not_refutable PhysProof.InformationTheory.VariationalMDL.variational_eq_kl_posterior_add_bayes
assert_premises_not_refutable PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.codelength_four_level_sandwich
assert_premises_not_refutable PhysProof.NeuralControl.AsymptoticEncoderMDL.repaired_theorem1_encoder_asymptotic_twoPart
assert_premises_not_refutable PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy
assert_premises_not_refutable PhysProof.InformationTheory.VariationalGibbsMDL.finite_diagonal_gibbs_mdl_isomorphism
assert_premises_not_refutable PhysProof.InformationThermodynamics.PhysicalDescriptionLength.physical_description_length_synthesis
assert_premises_not_refutable PhysProof.Validation.RawData.SaviMdlEProcess.bayesian_redundancy_e_expectation_le_one
assert_premises_not_refutable PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge
assert_premises_not_refutable PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport.traceConeEquiv_induces_closedIdeal_orderIso
assert_premises_not_refutable PhysProof.Analysis.Matrix.CompanionExponentialGauge.companion_exponential_gauge_synthesis
assert_premises_not_refutable PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert.companion_exponential_gauge_cic0_certificate
def latticeSite4Witness : PhysProof.LatticeRectangle.Site 4 2 := fun _ => 0

theorem latticeSite4Witness_nontrivial :
    latticeSite4Witness ≠ (fun _ => (1 : ZMod 2)) := by
  intro h
  have h0 := congrFun h 0
  exact (by decide : (0 : ZMod 2) ≠ 1) h0

assert_pure_kernel latticeSite4Witness
assert_pure_kernel latticeSite4Witness_nontrivial

register_nontrivial_witness
  PhysProof.LatticeRectangle.Site
  PhysProof.TagRegistry.latticeSite4Witness
  PhysProof.TagRegistry.latticeSite4Witness_nontrivial
  "origin site on the 4D periodic torus (ZMod 2)^4 distinct from the unit-shifted site"

theorem gribovAdmissibleTopology_c0_nontrivial :
    ∃ g₁ : PhysProof.PointedSU2GaugeGroup3, PhysProof.su2Winding g₁ ≠ 1 :=
  let ⟨g₁, _, hne, _⟩ := PhysProof.gribov_affine_interpolation_witness
  ⟨g₁, hne⟩

assert_pure_kernel gribovAdmissibleTopology_c0_nontrivial

register_nontrivial_witness
  PhysProof.GribovAdmissibleTopology
  PhysProof.gribovAdmissibleTopology_c0
  PhysProof.TagRegistry.gribovAdmissibleTopology_c0_nontrivial
  "c0ConnectionTopology is connected, <= itself, and hosts nontrivial winding-1 SU(2) gauge maps"

assert_premises_not_refutable PhysProof.PBR.pbr_theorem
assert_premises_not_refutable PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
assert_premises_not_refutable PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_exact_eleven_fifths
assert_premises_not_refutable PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff
assert_premises_not_refutable PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_magic_cic0_certificate
assert_premises_not_refutable PhysProof.WilsonDurhuusFrohlichAreaLaw.wilsonW_durhuusFrohlich_area_law_beta
assert_premises_not_refutable PhysProof.fms_mechanism_statement
assert_premises_not_refutable PhysProof.gribov_no_global_gauge

assert_premises_not_refutable PhysProof.elitzur_theorem_statement
assert_premises_not_refutable PhysProof.sat_hardness_first_moment_bound_matches_derived
assert_premises_not_refutable PhysProof.Validation.RawData.NistBell2015Cert.nist_combined_four_holdouts_e4_certificate
assert_premises_not_refutable PhysProof.Validation.RawData.CmsDimuonBMinusLCert.c3a_cms_dimuon_bg_free_e4_certificate
assert_premises_not_refutable PhysProof.Validation.RawData.StorzSuperconductingBellCert.storz_superconducting_bell_e4_certificate
assert_premises_not_refutable PhysProof.Validation.RawData.NeutrinoOscillationPoissonCert.neutrino_oscillation_poisson_e4_certificate
assert_premises_not_refutable PhysProof.Validation.RawData.LandauerRawTrajectoryCert.landauer_raw_trajectory_e4_certificate
assert_premises_not_refutable PhysProof.Validation.RawData.LvkKerrAreaCert.c2_lvk_kerr_area_e35_certificate
assert_premises_not_refutable PhysProof.Validation.RawData.CosmologyLDLCert.c4_cosmology_ldlt_e35_certificate
assert_premises_not_refutable PhysProof.Validation.RawData.QpuShotCert.c5_qpu_dual_sdp_e35_certificate
assert_premises_not_refutable PhysProof.Validation.RawData.AlphaRecoilTabletopCert.alpha_recoil_tabletop_e4_certificate
assert_premises_not_refutable PhysProof.NeuralControl.KernelReplay.CartPole4DCert.cartpole4d_crown_e4_certificate
assert_premises_not_refutable PhysProof.NeuralControl.KernelReplay.Quadrotor6DCert.quadrotor6d_crown_e4_certificate
assert_premises_not_refutable PhysProof.NeuralControl.KernelReplay.Symplectic4DCert.symplectic4d_crown_e4_certificate
assert_premises_not_refutable PhysProof.NeuralControl.KernelReplay.Lindblad2QCert.lindblad2q_crown_e4_certificate
assert_premises_not_refutable PhysProof.NeuralControl.KernelReplay.Wave3UnstableCtrlCert.wave3_unstable_12d_16d_20d_crown_kernel_replay_cert
assert_premises_not_refutable PhysProof.TheoryCerts.Mvw2Pilot.cert_bundle_all_controls_pass
assert_premises_not_refutable PhysProof.TheoryCerts.UvZPrimeLeptoquark.cert_bundle_all_controls_pass
assert_premises_not_refutable PhysProof.InformationThermodynamics.LandauerErasureCert.landauer_fiber_bath_bound
assert_premises_not_refutable PhysProof.E8GeckCompactSimple.compactSimple
assert_premises_not_refutable PhysProof.G₂_compactSimple_constructed
assert_premises_not_refutable PhysProof.EuclideanSpin.spin10_compactSimple
assert_premises_not_refutable PhysProof.EuclideanSpin10SpinorIrreducible.chiralRep_isIrreducible
assert_premises_not_refutable PhysProof.SpecialUnitarySimplyConnected.simplyConnected
assert_premises_not_refutable PhysProof.SU2PolynomialUnitaryClebschGordan.unitaryEquiv_equivariant
assert_premises_not_refutable PhysProof.ModularTheory.BoundedRecovery.bounded_recovery
assert_premises_not_refutable PhysProof.ModularTheory.BoundedRecovery.StandardModularData.modular_covariance_iff
assert_premises_not_refutable PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge.modular_gibbs_maximizes_generalized_entropy
assert_premises_not_refutable sandwichedRenyiEntropy_DPI
assert_premises_not_refutable qRelativeEnt_joint_convexity
assert_premises_not_refutable CPTPMap.choi_PSD_of_CPTP
assert_premises_not_refutable PhysProof.QuantumInfo.DiamondSDP.c5_osiris_ibmFez_diamondDistance_certified
assert_premises_not_refutable PhysProof.QuantumInfo.LiebRobinson.ratLiebRobinsonEnvelope_sound
assert_premises_not_refutable Ket.MES_isEntangled
assert_premises_not_refutable PhysProof.Physics.Gravity.PhotonSphere.schwarzschildNullPotential_lt_peak_of_ne
assert_premises_not_refutable PhysProof.Physics.Gravity.SchwarzschildPPN.ppn_coefficients_unique
assert_premises_not_refutable PhysProof.Pregeometry.order_plus_number_eq_geometry
assert_premises_not_refutable PhysProof.Pregeometry.bekenstein_constrains_causet_size
assert_premises_not_refutable PhysProof.MyrheimMeyerStrongLaw.ae_prefixFraction_tendsto
assert_premises_not_refutable PhysProof.ThreeQutritErasureCode.recoverReference_erasure
assert_premises_not_refutable PhysProof.ThreeQutritOperatorReconstruction.encoder_adjoint_reconstruct
assert_premises_not_refutable PhysProof.GridAreaLaw.exists_flip
assert_premises_not_refutable PhysProof.GridAreaLaw.abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox
assert_premises_not_refutable PhysProof.GridAreaLaw.abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox_everyLine
assert_premises_not_refutable PhysProof.ProofEconomy.goodhart_decoupling
assert_premises_not_refutable PhysProof.ProofEconomy.curation_requirement
assert_premises_not_refutable PhysProof.ProofEconomy.triageYield_le_filteredYield
assert_premises_not_refutable PhysProof.ZetaZeroSymmetry.riemannZeta_neg_of_mem_Ioo_neg_two_one
assert_premises_not_refutable PhysProof.ZetaZeroSymmetry.offLine_criticalZero_four_distinct
assert_premises_not_refutable PhysProof.UniformStripFourierExtension.differentiableOn_extension
assert_premises_not_refutable PhysProof.UnboundedOperator.nelson_analytic_vector_ess_self_adjoint_axiom
assert_premises_not_refutable PhysProof.minlos_extension
assert_premises_not_refutable PhysProof.UnitaryBundleLift.Identification.norm_rectHolonomy_sub_area_le
assert_premises_not_refutable PhysProof.WilsonEvenTorusLinkReflection.internalTangentLinkTraceEven_pair_nonneg
assert_premises_not_refutable PhysProof.FreeSchwinger.freeField_meets_reconstruction_hypotheses
assert_premises_not_refutable PhysProof.OS_massGap_implies_Wightman_massGap_unconditional
assert_premises_not_refutable PhysProof.os_reconstruction_with_mass_gap_unconditional
assert_premises_not_refutable PhysProof.lattice_to_wightman_unconditional
assert_premises_not_refutable PhysProof.lattice_to_wightman_unconditional_strong

end PhysProof.TagRegistry
