import PhysProof.Util.HeadlineScope
import PhysProof.Foundations.Awareness.PhysProof
import PhysProof.Foundations.ItFromBit.ItFromBit
import PhysProof.Foundations.ItFromBit.GapCorrectness
import PhysProof.Targets.DigitalPhysicsBootstrap
import PhysProof.Targets.YangMillsMassGap
import PhysProof.Physics.QFT.Constructive.ContinuumLimit
import PhysProof.Physics.QFT.Axioms.Reconstruction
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
import PhysProof.Physics.Quantum.Contextuality.PeresMerminMagicSquare
import PhysProof.Physics.Quantum.Contextuality.StabilizerPolytopeFarkas
import PhysProof.Targets.SpectralGapUndecidability
import PhysProof.Foundations.NeuralControl.SimplexEnvelope0
import PhysProof.Physics.QFT.Constructive.WilsonDurhuusFrohlichAreaLaw
import PhysProof.Physics.GUT.SymmetryBreaking
import PhysProof.Geometry.FiberBundle.GaugeTransformation

/-! Headline Scope Ledger — Graded scope and kernel axiom ledger for 91 root headlines (127 total with Wave1/2A/2A2/2B/2B2/2C/3). -/

headline_scope PhysProof.yang_mills_existence_and_mass_gap
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000), Quantum Yang-Mills Theory (Clay problem statement): a \
    nontrivial quantum Yang-Mills theory with a mass gap exists for every compact simple G. Open.")
  (grade := toy_model "hyps qft,hnt,hgap,hcl restated; arbitrary action, no YM tie")
  (axioms := ["PhysProof.compact_simple_classification"])

headline_scope PhysProof.yang_mills_existence_and_mass_gap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000), Quantum Yang-Mills Theory (Clay problem statement): a \
    nontrivial quantum Yang-Mills theory with a mass gap exists for every compact simple G. Open.")
  (grade := toy_model "assumes an action-density Yang-Mills axiom plus OS axiom")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"
  ])
  (not_verified := "Other gauge-invariant fields and states only they create, short-distance \
    asymptotic freedom, stress tensor, operator product expansion, a non-Gaussian limit.")

headline_scope PhysProof.yang_mills_3d_mass_gap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Mass gap of three-dimensional Yang-Mills theory, as named. No established theorem \
    identified: the cited Magnen, Rivasseau and Seneor (1993) paper constructs YM_4 with an \
    infrared cutoff.")
  (grade := toy_model "free scalar copied to every index; 4D, not 3D Yang-Mills")
  (axioms := ["PhysProof.compact_simple_classification"])

headline_scope PhysProof.Constructive.yang_mills_continuum_limit_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Continuum limit of four-dimensional lattice Yang-Mills theory with a mass gap \
    surviving the limit. Open; Balaban's papers give ultraviolet stability only.")
  (grade := toy_model "equivalent to exists D, 0 < D; no YM object; _G unused")
  (axioms := [])

headline_scope PhysProof.OS_reconstruction_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Osterwalder and Schrader, Commun. Math. Phys. 42 (1975): Schwinger functions \
    satisfying the OS axioms are those of a Wightman theory reconstructed from them.")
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
  (source := "Mixed gauge-gravitational anomaly cancellation for one Standard Model generation: \
    the hypercharge trace Tr(Y) over the chiral fermions vanishes.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.grand_unified_proof_su5_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Georgi and Glashow (1974) SU(5) unification (SM/Z6 embedding, anomaly freedom, \
    adjoint-VEV stabilizer) together with the Jaffe-Witten mass gap at G = SU(5).")
  (grade := toy_model "mass gap = YM and OS axioms; clause 4 = hypothesis f")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"
  ])
  (not_verified := "Other gauge-invariant fields and states only they create, short-distance \
    asymptotic freedom, stress tensor, operator product expansion, a non-Gaussian limit.")

headline_scope PhysProof.grand_unified_proof_spin10_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Baez and Huerta (2010) Spin(10) unification square and one generation as the \
    anomaly-free 16, together with the Jaffe-Witten mass gap at G = Spin(10).")
  (grade := toy_model "mass gap = YM and OS axioms; BH square concrete")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"
  ])
  (not_verified := "Other gauge-invariant fields and states only they create, short-distance \
    asymptotic freedom, stress tensor, operator product expansion, a non-Gaussian limit.")

headline_scope PhysProof.mass_gap_universality_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000) existence and mass gap, read as holding at once for SU(3), \
    SU(5) and Spin(10).")
  (grade := toy_model "YM and OS axioms applied to three groups")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"
  ])
  (not_verified := "Other gauge-invariant fields and states only they create, short-distance \
    asymptotic freedom, stress tensor, operator product expansion, a non-Gaussian limit.")

headline_scope PhysProof.grand_unified_bootstrap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "PhysProof's own Grand Unified Bootstrap synthesis, not a literature theorem: QCD \
    mass gap, GUT anomaly freedom, a gap-detecting program and a Bekenstein bound, closing a loop.")
  (grade := toy_model "conj 4 floor witness; conj 1 = YM and OS axioms; toy gap")
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"
  ])
  (not_verified := "Other gauge-invariant fields and states only they create, short-distance \
    asymptotic freedom, stress tensor, operator product expansion, a non-Gaussian limit.")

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
  (grade := toy_model "restates hypothesis bk; forward-inclusion-only structure")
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
    there): with irrational energy ratios the state never exactly returns and is dense on the \
    phase torus.")
  (grade := whole)
  (axioms := [])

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
  (source := "Classical finite-bath Reeb-Wolf (2014) Landauer bound coupled to \
    PhysProofSoC.LandauerTile.bitErasures: on the erased-lane subspace, beta * heat >= \
    bitErasures * ln 2 - H(S').")
  (grade := whole)
  (axioms := [])
  (not_verified := "Gate-level SPICE/CMOS parasitics, non-Markovian bath dynamics, and global \
    reversible permutations without per-lane resets.")

headline_scope PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length
  (pillar := "compute-info-silicon")
  (source := "Shannon (1948, 1949) secrecy-coding theorem coupled to \
    PhysProofISA.ItsCrypto.otpEncrypt: perfect secrecy I(M; C) = 0 forces any \
    Kraft-admissible key code to have expected length >= Hb(M).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound
  (pillar := "compute-info-silicon")
  (source := "Finite-state pigeonhole recurrence & reachability (PP-0133) over \
    Stage3Isa/SocCore.rtlRunUmode: every factoring B-bit U-mode slice revisits in \
    <= 2^B steps and reaches in < 2^B.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Analog clock jitter, flip-flop metastability, and sub-exponential halting \
    lower bounds below the 2^B state horizon.")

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
  (grade := clauses "general C^2 symplecticity only; O(h^5) accuracy on HO")
  (axioms := [])

headline_scope PhysProof.Symplectic.verletHO_energy_bounded_all_time
  (pillar := "classical-pde")
  (source := "Hairer, Lubich and Wanner (2006), IX.3: exact quadratic modified Hamiltonian \
    for harmonic Störmer-Verlet bounds |H(z_k) - H(z_0)| <= (h*w)^2/(4-(h*w)^2) * H(z_0) for all k.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.DiscreteMechanics.discrete_noether_telescoping
  (pillar := "classical-pde")
  (source := "Marsden and West (2001), Acta Numerica 10, Thm. 1.3.3: Discrete Noether theorem — \
    any continuous symmetry of a multi-DOF discrete Lagrangian L_d conserves discrete momentum.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability
  (pillar := "classical-pde")
  (source := "Dissipative ZOH 2D Duffing (h=1/16, gamma=127/128) Q4.11 width-8 ReLU MLP: \
    all-time Omega_0.5 invariance, finite-time hit of B_0.0625(0), ultimate V <= 1/64.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Continuous inter-sample ZOH overshoot outside discrete step snapshots and \
    floating-point hardware rounding.")

headline_scope PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge
  (pillar := "empirical-epistemic")
  (source := "Hensen et al. (2015) Fig. 4a counts & Elkouss-Wehner (2016) biased binomial \
    p <= 0.039175 + setting-conditional DyadicLBInt Ville W >= 5.2367 (p <= 0.1910) bridged to CHSH.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb
  (pillar := "classical-pde")
  (source := "Chiu et al. (2025), arXiv:2506.06665, Thm. 4.1: SDP-CROWN l2-ball inter-neuron \
    ReLU lower bound with single dual scalar lambda > 0.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Foundations.QuantumCrypto.authenticated_pa_composable_security
  (pillar := "quantum-info")
  (source := "Authenticated privacy amplification (cf. FVQKD arXiv:2610.30645): 2-universal \
    LHL + PP-0028 wcMac61 (1/P61) in diagonal MState TrDist; not full BB84.")
  (grade := clauses "PA + wcMac61 auth in diagonal MState; no BB84 or Q-H_min")
  (axioms := [])
  (not_verified := "Full BB84 sifting/parameter-estimation, quantum side-information \
    H_min(X|E), and hardware timing side-channels.")

headline_scope PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security
  (pillar := "quantum-info")
  (source := "Dupuis (2023, arXiv:2105.05342) Thm. 8 exact 2-universal CQ Renyi-alpha PA \
    + PP-0157 wcMac61 1-message forgery mixture (1/P61) in full quantum MState TrDist.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative
  (pillar := "operator-spectral")
  (source := "Evans Appendix D Thm. 5 via alejandro-soto-franco/EllipticPDE (arXiv:2609.32561): \
    full 5-part Riesz-Fredholm alternative for Hilbert-Schmidt operators on complex Hilbert spaces.")
  (grade := whole)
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

headline_scope PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality
  (pillar := "number-theory-zeta")
  (source := "Algorithmic randomness duality of pi: computable binary digits, O(log N) \
    Kolmogorov compressibility, and non-Martin-Lof randomness alongside random witnesses.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA
  (pillar := "number-theory-zeta")
  (source := "Hypothesis A barrier: irrational BBP-type orbit with super-exponential kick \
    decay < R(n) failing both equidistribution and finite-set convergence.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact
  (pillar := "number-theory-zeta")
  (source := "Exact irrationality measure mu(pi) = 2 via vendored 869-module proof \
    (OpenAI Math 2026) in pure Lean 4 kernel.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.flint_hills_summable
  (pillar := "number-theory-zeta")
  (source := "Alekseyev (2011) and OpenAI Math (2026): unconditional convergence of the \
    Flint Hills series sum (n^3 sin^2 n)^{-1} from mu(pi) = 2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay
  (pillar := "number-theory-zeta")
  (source := "Optimal O(N^{-1+eta}) interval discrepancy decay for {n * pi} for every \
    eta > 0 from mu(pi) = 2 and Erdos-Turan.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.isBorelNormal_stoneham
  (pillar := "number-theory-zeta")
  (source := "Stoneham (1973) and Bailey-Crandall (2002): full 2-parameter constructive \
    base-b Borel normality of alpha_{b,c} for all coprime b, c >= 2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness
  (pillar := "number-theory-zeta")
  (source := "Constructive separation of Borel normality from Martin-Lof randomness: \
    alpha_{2,3} is irrational, base-2 normal, computable, and not ML-random.")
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
  (grade := clauses "k>=4 exact Theta(n); k=3 upper has extra log n factor")
  (axioms := [])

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
    (incl. d=1), and no asymptotic log* N cell-probe bounds.")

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
    separatrix & superfluid witnesses, hbar/h jump identity, T_BKT window, exp(b/sqrt t) growth.")
  (grade := clauses "KT RG invariant, separatrix & superfluid, unit conv, exp")
  (axioms := [])
  (not_verified := "Microscopic 2D XY RG derivation, RG-flow derivation of exp(b/sqrt t), and \
    K(T_c+)=0 discontinuity; Bishop-Reppy E3 coupling is in PP-0232.")

headline_scope PhysProof.Physics.Quantum.GOERMTUniversality.goe_rmt_universality_and_wigner_surmise
  (pillar := "quantum-info")
  (source := "Wigner (1958); Mehta (2004): 2x2 real-symmetric SO(2) gap invariance, codim-2 \
    repulsion, closed-form Wigner GOE PDF/CDF/mode, and GUE/GOE s->0+ ratio.")
  (grade := clauses "2x2 SO(2) gap, codim-2, closed-form GOE PDF, GUE/GOE ratio")
  (axioms := [])
  (not_verified := "GSE beta=4, large-N Fredholm bulk spacing, and Dyson BM universality; 2D \
    Gaussian GOE pushforward & unit mean spacing are in PP-0230.")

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
    divergence identities, EM & Lambda witnesses, 15D so(4,2) basis & [D,P/K],[P,P],[K,K],[K,P].")
  (grade := clauses "4D T_uv HasDerivAt/div, EM & Lambda, 15D so(4,2) brackets")
  (axioms := [])
  (not_verified := "Field-level QFT/RG a-theorem & Noether quantization; Lorentz M brackets, \
    15D basis independence, Jacobi, and virial improvement are in PP-0231.")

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
    basis independence/span/Jacobi, and 4D Polchinski virial improvement with scalar 3-jet.")
  (grade := clauses "Full 15D so(4,2) basis/brackets/Jacobi, 4D virial improv.")
  (axioms := [])
  (not_verified := "Field-level QFT/RG a-theorem and Noether-charge operator quantization \
    bridge to so(4,2).")

headline_scope PhysProof.bkt_bishop_reppy_e3_empirical_bridge
  (pillar := "many-body-condensed")
  (source := "Bishop-Reppy (1978, PRL 40 1727 & J. Phys. C6-339): CODATA SI/CGS \
    Nelson-Kosterlitz 4He jump vs 3.50e-9 g/cm2/K +/-13% (DirectPriorFree) & 2x controls.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Microscopic 2D XY RG derivation and multi-film frequency-dependent \
    dynamical torsional oscillator fits.")

headline_scope PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_gram_conformal_unitarity_iff_hasse
  (pillar := "number-theory-zeta")
  (source := "Hasse (1936), Weil (1949): pure CIC_0 local Euler functional eq, \
    Cassini trace positivity, conformal Gram unitarity iff a^2 < 4p, and 11a1/37a1 Hasse bounds.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Global L(E,s) analytic continuation, global BSD rank formula, modularity, \
    and general Hasse-Weil theorem over arbitrary curves.")

headline_scope PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert.acrobot_hybrid4d_crown_e4_certificate
  (pillar := "classical-pde")
  (source := "Pure CIC_0 hybrid Acrobot Q4.11 cert: 216-tile Q20 energy pumping, \
    catch-box handoff (41944<44814), 981-leaf Aff4 geometry, ballZ trap, and 1-LSB/u=0 controls.")
  (grade := clauses "216-tile energy grid, catch handoff, 981-leaf geometry")
  (axioms := [])
  (not_verified := "Formal 4D-to-2D energy projection linking Stage A to 4D upright ODEs and \
    in-kernel replay of all 981 individual Aff4 decrease leaves (replayed off-kernel).")

headline_scope PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert.toffoli3q6d_crown_e4_certificate
  (pillar := "quantum-info")
  (source := "Pure CIC_0 3-qubit Toffoli/phase-flip stabilizer Q4.11 Aff6 cert: full \
    17,847-leaf partition geometry, ballZ trap, sampled-leaf contraction, and 1-LSB/u=0 controls.")
  (grade := clauses "17,847-leaf Aff6 geometry, ballZ trap & sampled leaves")
  (axioms := [])
  (not_verified := "In-kernel replay of all 15,554 individual Aff6 decrease leaves (replayed \
    off-kernel in physproof-forge) and continuous-time Lindblad semigroup truncation error.")

headline_scope PhysProof.Analysis.Operator.IntegerGramPSDCert.integer_gram_psd_cic0_certificate
  (pillar := "operator-spectral")
  (source := "Clean-room pure CIC_0 integer Gram matrix PSD (forall m n G v, 0 <= v^T G^T G v), \
    kernel nullspace iff, left-inverse SPD, Bareiss-Sylvester 3x3/4x4 SPD & indefinite negative controls.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Real/complex Hermitian Gram PSD and infinite-dimensional Hilbert-space \
    operator positivity (covered in Mathlib/TauCeti Analysis modules).")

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
  (source := "Shaw et al. (2025), arXiv:2509.22445 Prop. 3 (repaired): four-level MDL sandwich \
    under PriorDominatedBy and Dirac-bounded ELBO over countable sub-probability TwoPartCode.")
  (grade := clauses "ELBO-Bayes-Dirac sandwich; assumes PriorDominatedBy")
  (axioms := [])
  (not_verified := "Levin Prefix Coding Theorem (PriorDominatedBy is assumed), runtime work-tape \
    space beyond prefix length, and computable attainment of K_T.")

headline_scope PhysProof.NeuralControl.AsymptoticEncoderMDL.repaired_theorem1_encoder_asymptotic_twoPart
  (pillar := "compute-info-silicon")
  (source := "Shaw et al. (2025), arXiv:2509.22445 Thm. 1 (repaired): self-delimiting (R_t+2)-layer \
    fuel-bounded encoder matching asymptotic finite-domain C_twoPart_T on rational logits.")
  (grade := clauses "self-delimiting (R_t+2)-layer Code.evaln simulation")
  (axioms := [])
  (not_verified := "Compiled Q/K/V attention weight matrices, piecewise-linear TM MLP weights \
    (sharedLoopLayer abstracts step transitions via Code.evaln), and SGD training.")

headline_scope PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy
  (pillar := "empirical-epistemic")
  (source := "Synthesis of Shaw et al. (2025) Thm. 1 with Kolmogorov uncomputability: idealized \
    asymptotic compiler existence vs non-existence of computable additive-constant Kc finders.")
  (grade := clauses "fuel-bounded Thm. 1 paired with Kc uncomputability")
  (axioms := [])
  (not_verified := "Direct uncomputability reduction for dataset C_twoPart_T optimization and \
    discharge of the 3 protected frontier sorries in CompressionIntelligence.lean.")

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
  (source := "Three-channel encoder dissipation floor (overwrite Landauer + Bennett 0-heat contrast, \
    W_2 clock transport, register retention AM-GM floor) and finite thermo-MDL Pareto optimum.")
  (grade := whole)
  (axioms := [])
  (not_verified := "Transistor-level CMOS SPICE parasitics, thermal noise below k_B T, and \
    sub-clock ballistic transport outside the overdamped Wasserstein-2 regime.")

headline_scope PhysProof.Validation.RawData.SaviMdlEProcess.bayesian_redundancy_e_expectation_le_one
  (pillar := "empirical-epistemic")
  (source := "Guarded Bayesian redundancy e-variable (E_P0[E_bayes] <= 1), paired with hyper-Bayes \
    expectation, two-part/ELBO domination, Markov control, and dimensional U_Z^-1 boost.")
  (grade := clauses "single-shot E_P0[E_bayes] <= 1; Ville on DyadicLBInt")
  (axioms := [])
  (not_verified := "Prequential filtration factorization lifting real-valued E_bayes directly \
    into continuous-time stopping processes beyond DyadicLBInt NullOutcomeModel.")

headline_scope PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge.physical_mdl_silicon_vertical_bridge
  (pillar := "compute-info-silicon")
  (source := "Vertical L6-to-L0 bridge coupling C_twoPart_TR and three-channel encoder dissipation \
    to PhysProofSoC.LandauerTile 64-bit register erasures, toggles, and Reeb-Wolf heat.")
  (grade := clauses "register-grid Landauer+AM-GM coupled with C_twoPart_TR")
  (axioms := [])
  (not_verified := "Unconstrained EncoderHardwareTrace family (no encoder-to-RTL execution tie), \
    gate-local fairCoin per-lane resets, and CMOS/SPICE parasitics.")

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
  (source := "Peres (1990) & Mermin (1990): explicit 3x3 two-qubit Pauli array gives \
    state-independent witness 6*I across every trace-1 state while probabilistic NCHV <= 4.")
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
  (not_verified := "Odd prime/composite dimensions d > 3, multi-qutrit n >= 2 tensor-product \
    stabilizer states, and mixed-state Wigner-positive polytope boundaries.")

headline_scope PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_magic_cic0_certificate
  (pillar := "quantum-info")
  (source := "Tier-0 pure CIC_0 (0 axioms, 0 quots, 0 opaques) 1-qubit integer-scaled Farkas \
    separation for truncated |T> (577/1000), |H> (707/1000), and |0> control.")
  (grade := clauses "pure CIC_0 1q rational Farkas on truncated |T>,|H> & |0>")
  (axioms := [])
  (not_verified := "Exact irrational |T>/|H> (interior norms), real hull, complex matrix tie, \
    concrete 60v 2q |CS> (only abstract-hV sibling in CIC_0) & PM parity.")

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
  (source := "Frohlich-Morchio-Strocchi (1980, 1981): SU(2) gauge-Higgs composite Higgs radial \
    covariance expansion, dressed vector Proca match, and Elitzur <Phi>=0 with positive vector channel.")
  (grade := clauses "finite-lattice SU(2) FMS radial covariance & London Gibbs")
  (axioms := [])
  (not_verified := "Continuum 4D renormalized pole-mass matching, full lattice phase diagram \
    analyticity, and custodial U(1)_Y hypercharge mixing beyond SU(2).")

headline_scope PhysProof.gribov_no_global_gauge
  (pillar := "qft-gauge-geometry")
  (source := "Gribov (1978) & Singer (1978): no continuous global slice for smooth SU(2) \
    connections on D^3 under boundary-trivial gauge maps descending to S^3, via pi_3(SU(2)) ~= Z.")
  (grade := special_case "3D compactified S^3 = D^3 / dD^3 pointed SU(2) connections")
  (axioms := [])
  (not_verified := "Four-dimensional S^4 instanton obstruction via pi_4(S^3) = Z/2, Sobolev H^s \
    Hilbert-space slice completion, and PDE elliptic existence of Coulomb Gribov copies.")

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
error: headline_scope failed: 'PhysProof.yang_mills_existence_and_mass_gap_unconditional' is
graded 'whole', which claims the full source result, but its proof rests on
["PhysProof.constructive_yang_mills_existence_axiom",
"PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"]. Grade it 'conditional_on' and name what
it is conditional on.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.yang_mills_existence_and_mass_gap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Control: the whole grade on a headline that rests on axioms.")
  (grade := whole)
  (axioms := [
    "PhysProof.constructive_yang_mills_existence_axiom",
    "PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"
  ])

assert_headline_scope_count 91

/--
info: PhysProof.yang_mills_existence_and_mass_gap (toy_model): closed by `grind`
PhysProof.Constructive.yang_mills_continuum_limit_unconditional (toy_model): unused _G
PhysProof.OS_reconstruction_unconditional (toy_model): unused _os
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags
