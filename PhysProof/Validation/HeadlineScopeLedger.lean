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
import PhysProof.Validation.UnificationWavesCertificate

/-! Headline Scope Ledger — Compile-time graded scope and exact kernel axiom-closure ledger for all 89 pillar headline theorems (`whole=49, clauses=20, special_case=1, conditional_on=1, toy_model=18`). -/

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
  (grade := toy_model "= constructive_yang_mills_existence_axiom; arbitrary action")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.yang_mills_3d_mass_gap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Mass gap of three-dimensional Yang-Mills theory, as named. No established theorem \
    identified: the cited Magnen, Rivasseau and Seneor (1993) paper constructs YM_4 with an \
    infrared cutoff.")
  (grade := toy_model "4D WightmanTheory from trivialOSTheory via axiom; not 3D YM")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"
  ])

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

headline_scope PhysProof.Constructive.transferMatrix_positive_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Positivity of the lattice gauge theory transfer matrix on L2 of the spatial link \
    variables (Osterwalder and Seiler 1978; the module cites Kogut and Susskind 1975).")
  (grade := toy_model "bare-function A with T=A∘A; no L2, adjoint or positivity")
  (axioms := ["PhysProof.Constructive.transferMatrix_spectral_square_root_exists"])

headline_scope PhysProof.cpt_theorem_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Jost (1957); Streater and Wightman, PCT, Spin and Statistics, and All That, Theorem \
    4-3: the CPT theorem for Wightman fields.")
  (grade := conditional_on "wightman_reconstruction_antiunitary_axiom; no field law")
  (axioms := [
    "PhysProof.wightman_forward_tube_analyticity_axiom",
    "PhysProof.wightman_reconstruction_antiunitary_axiom"
  ])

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
  (grade := toy_model "mass gap stand-in via YM axiom; clause 4 = hypothesis f")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.grand_unified_proof_spin10_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Baez and Huerta (2010) Spin(10) unification square and one generation as the \
    anomaly-free 16, together with the Jaffe-Witten mass gap at G = Spin(10).")
  (grade := toy_model "mass gap via YM axiom; BH square on concrete embeddings")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.mass_gap_universality_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Jaffe and Witten (2000) existence and mass gap, read as holding at once for SU(3), \
    SU(5) and Spin(10).")
  (grade := toy_model "any gapped Wightman QFT, G-independent index; YM axiom")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.grand_unified_bootstrap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "PhysProof's own Grand Unified Bootstrap synthesis, not a literature theorem: QCD \
    mass gap, GUT anomaly freedom, a gap-detecting program and a Bekenstein bound, closing a loop.")
  (grade := toy_model "conj 4 floor witness; conj 1 YM-axiom stand-in; toy gap")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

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

headline_scope PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): 1/3 Wasserstein-2 Holder stability for quadratic Brenier optimal transport maps from uniform convex-body sources on R^d (d >= 2) to compact targets.")
  (grade := clauses "uniform convex source, compact target; sharp in sibling")
  (axioms := [])

headline_scope PhysProof.Analysis.Measure.FKCRT.finite_fk_maps_converge_to_brownian_crt
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): Gromov-Hausdorff-Prokhorov convergence of supercritical (q > 4) finite Fortuin-Kasteleyn weighted planar maps to the Brownian excursion CRT.")
  (grade := clauses "q > 4 supercritical FK-CRT regime only; excludes q <= 4")
  (axioms := [])

headline_scope PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): Rokhlin multiple mixing theorem — strong mixing implies mixing of all finite orders k >= 3 for probability-preserving measurable automorphisms.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): exact lower Hausdorff dimension min(1, h / chi) for self-similar probability measures on R via entropy rate and Lyapunov exponent.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): existence and uniqueness of determinantal point processes for all positive-contraction kernels on countable index sets.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): sharp Crouzeix constant-2 numerical-range functional calculus inequality for bounded operators on arbitrary complex Hilbert spaces.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): every finite diffuse Type II1 von Neumann factor with separable Banach predual is singly generated as a von Neumann algebra.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): universal isomorphism of all valid Dykema-Radulescu interpolated free group factors L(F_r) for r in (1, infinity].")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.SharpLiebThirring.sharp_lieb_thirring
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): sharp 1D full-spectrum Lieb-Thirring constant and explicit Poschl-Teller extremizer for gamma in (1/2, 3/2).")
  (grade := clauses "1D full-spectrum LT for gamma in (1/2, 3/2); not d>=2")
  (axioms := [])

headline_scope PhysProof.Foundations.Complexity.Logspace.exact_logarithmic_space_derandomization
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): unconditional collapse L = RL = BPL for exact logarithmic-space deterministic and randomized computation.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Foundations.Complexity.MemoryPrecision.memory_precision_cube_sample_lower_bound
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): exponentially small high-precision (eps <= 1/10) streaming noiseless Gaussian linear learning success under memory M <= d^2.")
  (grade := clauses "noiseless Gaussian linear stream, M<=d^2, eps<=1/10 only")
  (axioms := [])

headline_scope PhysProof.Foundations.Complexity.QACParity.qac_parity_lower_bound
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): unconditional separation of parity from polynomial-ancilla constant-depth QAC quantum circuits.")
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

headline_scope PhysProof.Foundations.Computability.SingleFold.single_fold_diophantine_universality
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): every recursively enumerable relation admits an exponential-free single-fold Diophantine representation.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.InformationTheory.CourtadeKumar.courtade_kumar_bound
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): unconditional Courtade-Kumar mutual information ceiling I(f(X); Y) <= 1 - h(eps) for all Boolean functions over BSC(eps) (eps in [0, 1/2]).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Foundations.QuantumCrypto.ZeroKey.explicit_zero_distillable_secret_key
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): explicit entangled bipartite density matrix with zero distillable secret key and uniform protocol gap.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.Classical.CoulombTransport.coulomb_counterexample_and_equal_infima
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): explicit 3D density counterexample to Monge-type optimality in multi-marginal Coulomb optimal transport with equal Monge and Kantorovich infima.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): effective smooth compactly supported velocity and affine-viscosity forcing for 3D Navier-Stokes simulating arbitrary finite machines.")
  (grade := clauses "smooth forced 3D NS simulates finite machines; not unforced")
  (axioms := [])

headline_scope PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): exact Gromov width c_G(K x K*) = 4 and symplectic ball embeddings for all centrally symmetric convex bodies in R^n (n >= 2).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): high-probability n^(2/3) continuous and n^(5/3) discrete Glauber mixing time lower bounds for the critical Sherrington-Kirkpatrick model.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.HeisenbergKMS.spontaneous_magnetization
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): convergent d >= 3 quantum Heisenberg ferromagnet dynamics and low-temperature translation-invariant ordered KMS states with spontaneous magnetization >= l/8.")
  (grade := clauses "ordered KMS magnetization >= l/8 for d>=3; no crit exp")
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.RadialTransition.radial_pair_potential_phase_transition
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): continuous bounded algebraically decaying stable radial pair potential exhibiting a strict canonical free-energy temperature corner.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net
  (pillar := "qft-gauge-geometry")
  (source := "OpenAI Math (2026): unconditional CKLW strong locality, polynomial energy bounds, and irreducible chiral conformal net for strongly rational simple unitary CFT-type VOAs.")
  (grade := clauses "strongly rational simple unitary CFT-type VOAs only")
  (axioms := [])

headline_scope PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): single-letter Holevo additivity and exact classical capacity for all qubit generalized amplitude damping channels.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.EntangledGames.threshold_parallel_repetition
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): unconditional exponential threshold parallel-repetition bound bridged directly onto native PhysProof.EntangledGames.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.GridQuantumState.uniform_subvolume_square
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): unconditional 2D gapped square-box entanglement subvolume law S(Omega_box) <= C * n^(1+e) bridged directly onto PhysProof.GridQuantumState.")
  (grade := clauses "2D gapped subvolume S<=C*n^(1+e) only; not O(n) area law")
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
["PhysProof.compact_simple_classification",
"PhysProof.constructive_yang_mills_existence_axiom"]. Grade it 'conditional_on' and name what
it is conditional on.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.yang_mills_existence_and_mass_gap_unconditional
  (pillar := "qft-gauge-geometry")
  (source := "Control: the whole grade on a headline that rests on axioms.")
  (grade := whole)
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

assert_headline_scope_count 89

/--
info: PhysProof.yang_mills_existence_and_mass_gap (toy_model): closed by `grind`
PhysProof.Constructive.yang_mills_continuum_limit_unconditional (toy_model): unused _G
PhysProof.OS_reconstruction_unconditional (toy_model): unused _os
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags
