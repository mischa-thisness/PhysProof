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
import PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge
import PhysProof.Foundations.InformationTheory.SourceCodingItsCryptoBridge
import PhysProof.Foundations.AlgorithmicInfo.BusyBeaverHardwareBridge
import PhysProof.Physics.Classical.Symplectic.Integrators
import PhysProof.Physics.Classical.Symplectic.ShadowHamiltonian
import PhysProof.Physics.Classical.DiscreteMechanics.DiscreteNoether
import PhysProof.Targets.NeuralControl.DuffingCert.Theorem
import PhysProof.Targets.NeuralControl.SDPCrown.EllipsoidTheory
import PhysProof.Foundations.QuantumCrypto.AuthenticatedPAComposition
import PhysProof.Analysis.SpectralTheory.CompactFredholmBridge
import PhysProof.NumberTheory.Pi.BaileyCrandall
import PhysProof.NumberTheory.Pi.BorelNormality
import PhysProof.NumberTheory.Pi.DigitDecidability
import PhysProof.NumberTheory.Pi.HotSpotPolylog
import PhysProof.NumberTheory.Pi.HypothesisABarrier
import PhysProof.NumberTheory.Pi.NormalWitness
import PhysProof.NumberTheory.Pi.PiExponentBridge
import PhysProof.NumberTheory.Pi.SahaSinhaSeries
import PhysProof.Validation.RawData.BellBridge

/-! Headline Scope Ledger — Compile-time graded scope and exact kernel axiom-closure ledger for all 50 pillar headline theorems (`whole=27, clauses=4, conditional_on=1, toy_model=18`). -/

headline_scope PhysProof.yang_mills_existence_and_mass_gap
  (pillar := "yang-mills")
  (source := "Jaffe and Witten (2000), Quantum Yang-Mills Theory (Clay problem statement): a \
    nontrivial quantum Yang-Mills theory with a mass gap exists for every compact simple G. Open.")
  (grade := toy_model "hyps qft,hnt,hgap,hcl restated; arbitrary action, no YM tie")
  (axioms := ["PhysProof.compact_simple_classification"])

headline_scope PhysProof.yang_mills_existence_and_mass_gap_unconditional
  (pillar := "yang-mills")
  (source := "Jaffe and Witten (2000), Quantum Yang-Mills Theory (Clay problem statement): a \
    nontrivial quantum Yang-Mills theory with a mass gap exists for every compact simple G. Open.")
  (grade := toy_model "= constructive_yang_mills_existence_axiom; arbitrary action")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.yang_mills_3d_mass_gap_unconditional
  (pillar := "yang-mills")
  (source := "Mass gap of three-dimensional Yang-Mills theory, as named. No established theorem \
    identified: the cited Magnen, Rivasseau and Seneor (1993) paper constructs YM_4 with an \
    infrared cutoff.")
  (grade := toy_model "4D WightmanTheory from trivialOSTheory via axiom; not 3D YM")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.os_reconstruction_with_mass_gap_and_nontriviality_axiom"
  ])

headline_scope PhysProof.Constructive.yang_mills_continuum_limit_unconditional
  (pillar := "yang-mills")
  (source := "Continuum limit of four-dimensional lattice Yang-Mills theory with a mass gap \
    surviving the limit. Open; Balaban's papers give ultraviolet stability only.")
  (grade := toy_model "equivalent to exists D, 0 < D; no YM object; _G unused")
  (axioms := [])

headline_scope PhysProof.OS_reconstruction_unconditional
  (pillar := "yang-mills")
  (source := "Osterwalder and Schrader, Commun. Math. Phys. 42 (1975): Schwinger functions \
    satisfying the OS axioms are those of a Wightman theory reconstructed from them.")
  (grade := toy_model "free scalar field witness; _os unused, no Schwinger link")
  (axioms := [])

headline_scope PhysProof.stones_theorem_unconditional
  (pillar := "yang-mills")
  (source := "Stone (1932); Reed and Simon vol. I, Theorems VIII.7 and VIII.8: the strongly \
    continuous unitary groups are exactly U(t) = e^{itA} with A self-adjoint.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Constructive.transferMatrix_positive_unconditional
  (pillar := "yang-mills")
  (source := "Positivity of the lattice gauge theory transfer matrix on L2 of the spatial link \
    variables (Osterwalder and Seiler 1978; the module cites Kogut and Susskind 1975).")
  (grade := toy_model "bare-function A with T=A∘A; no L2, adjoint or positivity")
  (axioms := ["PhysProof.Constructive.transferMatrix_spectral_square_root_exists"])

headline_scope PhysProof.cpt_theorem_unconditional
  (pillar := "yang-mills")
  (source := "Jost (1957); Streater and Wightman, PCT, Spin and Statistics, and All That, Theorem \
    4-3: the CPT theorem for Wightman fields.")
  (grade := conditional_on "wightman_reconstruction_antiunitary_axiom; no field law")
  (axioms := [
    "PhysProof.wightman_forward_tube_analyticity_axiom",
    "PhysProof.wightman_reconstruction_antiunitary_axiom"
  ])

headline_scope PhysProof.anomaly_cancels_su5
  (pillar := "gup")
  (source := "Georgi and Glashow (1974): the cubic gauge anomaly of the SU(5) fermion content 5bar \
    + 10 vanishes, A(5bar) + A(10) = 0.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.gravitational_anomaly_cancels
  (pillar := "gup")
  (source := "Mixed gauge-gravitational anomaly cancellation for one Standard Model generation: \
    the hypercharge trace Tr(Y) over the chiral fermions vanishes.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.grand_unified_proof_su5_unconditional
  (pillar := "gup")
  (source := "Georgi and Glashow (1974) SU(5) unification (SM/Z6 embedding, anomaly freedom, \
    adjoint-VEV stabilizer) together with the Jaffe-Witten mass gap at G = SU(5).")
  (grade := toy_model "mass gap stand-in via YM axiom; clause 4 = hypothesis f")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.grand_unified_proof_spin10_unconditional
  (pillar := "gup")
  (source := "Baez and Huerta (2010) Spin(10) unification square and one generation as the \
    anomaly-free 16, together with the Jaffe-Witten mass gap at G = Spin(10).")
  (grade := toy_model "mass gap via YM axiom; BH square on concrete embeddings")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.mass_gap_universality_unconditional
  (pillar := "gup")
  (source := "Jaffe and Witten (2000) existence and mass gap, read as holding at once for SU(3), \
    SU(5) and Spin(10).")
  (grade := toy_model "any gapped Wightman QFT, G-independent index; YM axiom")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.grand_unified_bootstrap_unconditional
  (pillar := "gup")
  (source := "PhysProof's own Grand Unified Bootstrap synthesis, not a literature theorem: QCD \
    mass gap, GUT anomaly freedom, a gap-detecting program and a Bekenstein bound, closing a loop.")
  (grade := toy_model "conj 4 floor witness; conj 1 YM-axiom stand-in; toy gap")
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

headline_scope PhysProof.it_from_bit
  (pillar := "bootstrap")
  (source := "Wheeler (1990), Information, Physics, Quantum: The Search for Links: the It from Bit \
    thesis. A thesis, not a theorem.")
  (grade := toy_model "List Nat stand-in spectrum; gap = 0 in, 1 out, some e >= 2")
  (axioms := [])

headline_scope PhysProof.kernel_simulable_by_bf
  (pillar := "bootstrap")
  (source := "Brainfuck simulability of Lean 4 kernel type-checking (Turing completeness applied \
    to the kernel of Carneiro, Lean4Lean, arXiv:2403.14064).")
  (grade := toy_model "free decision bit; List-of-tags kernel; constant BF witness")
  (axioms := [])

headline_scope PhysProof.gapDetectorUnary_correct
  (pillar := "bootstrap")
  (source := "PhysProof-internal: the unary Brainfuck gap detector is correct; the module presents \
    it as a spectral-gap detector.")
  (grade := toy_model "BF program meets Bool spec hasGap on List Nat; no operator")
  (axioms := [])

headline_scope PhysProof.RiemannHypothesis.berryKeatingConjecture
  (pillar := "riemann")
  (source := "Berry and Keating (1999), H = xp and the Riemann zeros: a self-adjoint quantization \
    of xp whose eigenvalues are exactly the ordinates of the zeta zeros. Open conjecture.")
  (grade := toy_model "restates hypothesis bk; forward-inclusion-only structure")
  (axioms := [])

headline_scope PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
  (pillar := "riemann")
  (source := "Berry and Keating (1999), H = xp and the Riemann zeros: a self-adjoint quantization \
    of xp whose eigenvalues are exactly the ordinates of the zeta zeros. Open conjecture.")
  (grade := toy_model "diagonal model; zeros in eigenvalues, no converse, no H=xp")
  (axioms := [])

headline_scope PhysProof.Awareness.physproof_isAware
  (pillar := "awareness")
  (source := "The Participatory Proof (PhysProof awareness paper), Theorem 5.6: the PhysProof \
    repository is a Physical Aware System (A1 to A4).")
  (grade := toy_model "stub physproofSystem: Unit state, const [] maps, 0-vs-0 row")
  (axioms := [])

headline_scope PhysProof.Awareness.physproof_isAware_unconditional
  (pillar := "awareness")
  (source := "The Participatory Proof (PhysProof awareness paper), Theorem 5.6': the same claim \
    with no axiom dependency.")
  (grade := toy_model "stub physproofSystem; same Prop as physproof_isAware")
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.psi_periodic
  (pillar := "quantum-cyclic-universe")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section II: on a commensurable \
    spectrum the state is exactly periodic with fundamental period T* = 2 pi / omega*.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.no_period_of_irrational
  (pillar := "quantum-cyclic-universe")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section II (a remark, not proved \
    there): with irrational energy ratios the state never exactly returns and is dense on the \
    phase torus.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.SQB_periodic
  (pillar := "quantum-cyclic-universe")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section III: the quantum Boltzmann \
    entropy repeats every period, with one low-entropy excursion per cycle.")
  (grade := clauses "S_QB(t+T*)=S_QB(t) only; no excursion or minimum asserted")
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
  (pillar := "quantum-cyclic-universe")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section IV: the cyclic universe is \
    exactly periodic and avoids Boltzmann-brain domination when T* lies in the admissible window.")
  (grade := clauses "psi, S_QB T*-periodic; 0<T*; BB-safety not stated")
  (axioms := [])

headline_scope PhysProof.CyclicUniverse.bb_window_nonempty
  (pillar := "quantum-cyclic-universe")
  (source := "Carroll, Diachenko and Dulani, arXiv:2605.30405, section IV: the admissible period \
    window 10^10 yr <= T* <= e^(10^66), derived from the Boltzmann-brain count.")
  (grade := toy_model "bare numerals 10^10 < e^(10^66); no period, rate or units")
  (axioms := [])

headline_scope PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound
  (pillar := "bootstrap")
  (source := "Classical finite-bath Reeb-Wolf (2014) Landauer bound coupled to \
    PhysProofSoC.LandauerTile.bitErasures: on the erased-lane subspace, beta * heat >= \
    bitErasures * ln 2 - H(S').")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length
  (pillar := "bootstrap")
  (source := "Shannon (1948, 1949) secrecy-coding theorem coupled to \
    PhysProofISA.ItsCrypto.otpEncrypt: perfect secrecy I(M; C) = 0 forces any \
    Kraft-admissible key code to have expected length >= Hb(M).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound
  (pillar := "bootstrap")
  (source := "Finite-state pigeonhole recurrence & reachability (PP-0133) over \
    Stage3Isa/SocCore.rtlRunUmode: every factoring B-bit U-mode slice revisits in \
    <= 2^B steps and reaches in < 2^B.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Symplectic.stormerVerlet_contDiff_isSymplectic
  (pillar := "symplectic")
  (source := "Hairer, Lubich and Wanner (2006), Geometric Numerical Integration, VI.3: \
    Störmer-Verlet on any C^2 separable Hamiltonian T(p) + V(q) preserves the canonical \
    symplectic 2-form.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Symplectic.yoshida4_contDiff_isSymplectic
  (pillar := "symplectic")
  (source := "Yoshida (1990), Phys. Lett. A 150: symmetric 3-stage 4th-order composition of \
    Störmer-Verlet on any C^2 separable Hamiltonian preserves the canonical symplectic 2-form.")
  (grade := clauses "general C^2 symplecticity only; O(h^5) accuracy on HO")
  (axioms := [])

headline_scope PhysProof.Symplectic.verletHO_energy_bounded_all_time
  (pillar := "symplectic")
  (source := "Hairer, Lubich and Wanner (2006), IX.3: exact quadratic modified Hamiltonian \
    for harmonic Störmer-Verlet bounds |H(z_k) - H(z_0)| <= (h*w)^2/(4-(h*w)^2) * H(z_0) for all k.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.DiscreteMechanics.discrete_noether_telescoping
  (pillar := "symplectic")
  (source := "Marsden and West (2001), Acta Numerica 10, Thm. 1.3.3: Discrete Noether theorem — \
    any continuous symmetry of a multi-DOF discrete Lagrangian L_d conserves discrete momentum.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability
  (pillar := "symplectic")
  (source := "Dissipative ZOH 2D Duffing (h=1/16, gamma=127/128) Q4.11 width-8 ReLU MLP: \
    all-time Omega_0.5 invariance, finite-time hit of B_0.0625(0), ultimate V <= 1/64.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge
  (pillar := "quantum-info")
  (source := "Hensen et al. (2015) Fig. 4a counts & Elkouss-Wehner (2016) biased binomial \
    p <= 0.039175 + setting-conditional DyadicLBInt Ville W >= 5.2367 (p <= 0.1910) bridged to CHSH.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb
  (pillar := "symplectic")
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

headline_scope PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative
  (pillar := "analysis")
  (source := "Evans Appendix D Thm. 5 via alejandro-soto-franco/EllipticPDE (arXiv:2609.32561): \
    full 5-part Riesz-Fredholm alternative for Hilbert-Schmidt operators on complex Hilbert spaces.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow
  (pillar := "number-theory")
  (source := "Wall (1949): a real number is Borel normal in base b >= 2 iff the sequence \
    {b^n * alpha} is equidistributed modulo 1.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2
  (pillar := "number-theory")
  (source := "Bailey and Crandall (2001): equidistribution mod 1 of the BBP chaotic orbit \
    x_{n+1} = {16 x_n + R(n+1)} implies base-2 Borel normality of pi.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi
  (pillar := "number-theory")
  (source := "Saha and Sinha (PRL 2024): exact parametric string-amplitude series equals pi \
    for every positive parameter lambda > 0.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality
  (pillar := "number-theory")
  (source := "Algorithmic randomness duality of pi: computable binary digits, O(log N) \
    Kolmogorov compressibility, and non-Martin-Lof randomness alongside random witnesses.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA
  (pillar := "number-theory")
  (source := "Hypothesis A barrier: irrational BBP-type orbit with super-exponential kick \
    decay < R(n) failing both equidistribution and finite-set convergence.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact
  (pillar := "number-theory")
  (source := "Exact irrationality measure mu(pi) = 2 via vendored 869-module proof \
    (OpenAI Math 2026) in pure Lean 4 kernel.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.flint_hills_summable
  (pillar := "number-theory")
  (source := "Alekseyev (2011) and OpenAI Math (2026): unconditional convergence of the \
    Flint Hills series sum (n^3 sin^2 n)^{-1} from mu(pi) = 2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay
  (pillar := "number-theory")
  (source := "Optimal O(N^{-1+eta}) interval discrepancy decay for {n * pi} for every \
    eta > 0 from mu(pi) = 2 and Erdos-Turan.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.isBorelNormal_stoneham
  (pillar := "number-theory")
  (source := "Stoneham (1973) and Bailey-Crandall (2002): full 2-parameter constructive \
    base-b Borel normality of alpha_{b,c} for all coprime b, c >= 2.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness
  (pillar := "number-theory")
  (source := "Constructive separation of Borel normality from Martin-Lof randomness: \
    alpha_{2,3} is irrational, base-2 normal, computable, and not ML-random.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity
  (pillar := "number-theory")
  (source := "Pyateckii-Shapiro (1951) and Bailey-Crandall (2002) Hot-Spot Lemma: base-b \
    Borel normality holds iff cylinder densities are uniformly bounded by C / b^k.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.NumberTheory.Pi.bbp_pi_sq_identity
  (pillar := "number-theory")
  (source := "Bailey, Borwein, and Plouffe (1997): exact base-16 degree-2 polylogarithmic \
    BBP series identity for pi^2.")
  (grade := whole)
  (axioms := [])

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
  (pillar := "yang-mills") (source := "Control: a headline that rests on axioms, written as pure.")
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
  (pillar := "yang-mills") (source := "Control: a pure headline, written with an axiom.")
  (grade := clauses "control") (axioms := ["PhysProof.compact_simple_classification"])

/--
error: headline_scope failed: 'PhysProof.yang_mills_existence_and_mass_gap' is graded 'clauses', which claims
content of the source result, but `grind` proves its statement without its own proof
(#probe_degenerate). Grade it 'toy_model' and name what it is about.
-/
#guard_msgs (whitespace := lax) in
headline_scope PhysProof.yang_mills_existence_and_mass_gap
  (pillar := "yang-mills")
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
  (pillar := "yang-mills")
  (source := "Control: the whole grade on a headline that rests on axioms.")
  (grade := whole)
  (axioms := [
    "PhysProof.compact_simple_classification",
    "PhysProof.constructive_yang_mills_existence_axiom"
  ])

assert_headline_scope_count 50

/--
info: PhysProof.yang_mills_existence_and_mass_gap (toy_model): closed by `grind`
PhysProof.Constructive.yang_mills_continuum_limit_unconditional (toy_model): unused _G
PhysProof.OS_reconstruction_unconditional (toy_model): unused _os
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags
