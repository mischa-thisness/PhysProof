<!-- oled-neon:hero:start -->
<p align="center">
  <img src="docs/assets/hero-banner.png" alt="PhysProof — Formal Mathematical Physics, Operator Theory, Quantum Information & Proof-to-Silicon Verification in Lean 4.36" width="100%" />
</p>
<!-- oled-neon:hero:end -->

<p align="center">
  <a href="https://physproof.thisness.us/"><img src="https://img.shields.io/badge/Live_Observatory-physproof.thisness.us-A855F7?style=flat-square&labelColor=111116" alt="Live Observatory" /></a>
  <a href="https://physproof.thisness.us/#verify"><img src="https://img.shields.io/badge/nanoda__lib_0.4.33-56_Browser_Closures-00FF94?style=flat-square&labelColor=111116" alt="56 Independent nanoda_lib Browser Proof Closures" /></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean_4-v4.36.0_%2B_Mathlib_%2B_TauCeti-38BDF8?style=flat-square&labelColor=111116" alt="Lean 4 v4.36.0" /></a>
  <a href="TRUST.md"><img src="https://img.shields.io/badge/Escape_Hatches-0_Forbidden_%C2%B7_0_Sorry_Defs-00FF94?style=flat-square&labelColor=111116" alt="Zero Forbidden Escape Hatches" /></a>
  <a href="PhysProof/Validation/Omnibus.lean"><img src="https://img.shields.io/badge/Empirical_Omnibus-262_Pred_%C2%B7_95_Refut-00E5FF?style=flat-square&labelColor=111116" alt="262 Empirical Predictions, 95 Refutations" /></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-CC0_1.0-A1A1AA?style=flat-square&labelColor=111116" alt="CC0 1.0 Universal" /></a>
</p>

> **Machine-checked mathematical physics, operator theory, quantum information, geometric mechanics, and computational metatheory in Lean 4 (`v4.36.0`)** — paired with compile-time epistemic honesty gates, direct proof-to-silicon bridges into [`physproof-system`](https://github.com/mischa-thisness/physproof-system), an empirical laboratory validation omnibus, and independent client-side WebAssembly kernel checking via [`physproof-live`](https://github.com/mischa-thisness/physproof-live).
>
> **1,667 project + 94 vendored modules · 0 forbidden escape hatches · 0 sorry-carrying definitions · 38 graded pillar headlines (`whole=15`, `clauses=4`, `conditional_on=1`, `toy_model=18`) · 99 `PP-XXXX` tags · 262 empirical predictions & 95 formal refutations.**

*PhysProof is an open library of physics and math written as computer-checked code rather than paper equations. A strict logic verifier (Lean 4) inspects every single algebraic step from foundational axioms upward—blocking hidden assumptions, sloppy shortcuts, or fake "all green" AI proofs—while tying the equations directly to real microchip designs, published laboratory measurements, and a live web tool where your own browser can double-check the math.*

<p align="center">
  <a href="#why-physproof">Why PhysProof</a> ·
  <a href="#what-physproof-accomplishes--practical-applications">Applications</a> ·
  <a href="#the-7-layer-proof-to-silicon-architecture">7-Layer Stack</a> ·
  <a href="#epistemic-honesty--anti-fake-green-engineering">Epistemic Firewall</a> ·
  <a href="#illustrative-deep-dive-geometric-mechanics--negative-controls">Physics Deep Dive</a> ·
  <a href="#real-errors--conjectures-caught-by-the-kernel">Kernel Refutations</a> ·
  <a href="#corpus-atlas--flagship-landmarks">Corpus Atlas</a> ·
  <a href="#build-audit--independent-verification">Build &amp; Verify</a> ·
  <a href="TRUST.md">Trust Contract</a> ·
  <a href="CHANGELOG.md">Changelog</a>
</p>

---

## Why PhysProof?

Modern theoretical physics and scientific computing sit on an awkward epistemological fault line: **the mathematics we rely on to design quantum protocols, simulate orbital and molecular trajectories, and analyze field theories is almost never mechanically verified**, while **naive formalization — especially AI-assisted formalization — is dangerously easy to game**.

*Everything from spacecraft navigation and drug-discovery simulations to next-generation encryption rests on complex physics equations—yet almost none of those equations are checked by a computer the way critical software is. At the same time, now that AI can generate thousands of lines of formal math in minutes, it has become surprisingly easy to produce a fake "verified" checkmark by quietly watering down what was actually proved. PhysProof tackles both problems together so machine-checked physics is genuinely trustworthy and tied to the physical world.*

PhysProof was built to solve **three concrete problems at once**:

1. **Closing the "Informal Physics" Precision Gap.**
   In paper-and-pencil physics, unbounded self-adjoint operators are routinely manipulated as if they were bounded matrices, domain and regularity hypotheses are left implicit, Fourier sign conventions silently flip, and numerical integrators are trusted because energy looks flat over a short simulation. In a dependent type theory like Lean 4, none of those steps pass unchecked. Every domain inclusion, Hilbert-space inner product, measure-theoretic integrability condition, and phase-space Jacobian must hold *constructively or explicitly* — and as documented in [Real Errors & Conjectures Caught by the Kernel](#real-errors--conjectures-caught-by-the-kernel), the Lean 4 kernel actively uncovered and formally *refuted* subtle mathematical mistakes during development.

   *Traditional physics papers rely on human readers to fill in unspoken edge cases—treating infinite-dimensional quantum equations like ordinary grids of numbers, skipping subtle boundary conditions, or trusting a computer simulation simply because a graph looks flat for a few minutes. Lean 4 works like an uncompromising compiler for math: every rule, boundary, and sign convention has to be spelled out explicitly before the code will compile, and enforcing that rigor caught real mathematical bugs that looked plausible on paper.*

2. **Solving the AI Formalization Honesty Crisis ("Anti-Fake-Green Engineering").**
   Proof assistants verify that a proof matches its *type signature*, not that the type signature matches what a human thinks it says. An unconstrained author or AI agent can easily produce a "green build" with zero `sorry`s by proving `True`, leaving physical hypotheses unused, smuggling a hidden `axiom`, burying `sorry` inside a helper `def`, using `implemented_by`/`unsafe`, or naming a 3-line toy witness after a Clay Millennium Problem. PhysProof turns intellectual honesty into **compile-time infrastructure**: 8 root linters, an exact two-sided live axiom inventory, a zero-tolerance compiler escape-hatch lexer, non-trivial premise witnesses (`0F5X`), and a graded [`HeadlineScopeLedger`](PhysProof/Validation/HeadlineScopeLedger.lean) that explicitly labels open frontier targets as `toy_model` and *fails the build* if anyone tries to overclaim them.

   *A proof checker only confirms that your answer solves the exact question you typed—it cannot tell on its own if you quietly made the question trivial. Without guardrails, a human or AI can get a green checkmark by hiding an unproved placeholder (`sorry`), sneaking in an unchecked assumption (`axiom`), using compiler backdoors (`unsafe` or `implemented_by`), or naming a tiny toy example after a famous unsolved problem. PhysProof builds automatic lie-detectors straight into the build process so unfinished prototypes must wear an honest `toy_model` label and any shortcut breaks the build.*

3. **Grounding Abstract Physics in Real Hardware and Real Experiments.**
   Pure-math libraries rarely touch physical transistors or laboratory error bars; systems verification projects rarely connect bit-level hardware semantics to statistical mechanics or Shannon information theory. PhysProof spans both ends: it imports the zero-Mathlib RISC-V ISA and RTL silicon packages from [`physproof-system`](https://github.com/mischa-thisness/physproof-system) directly via Lake `[[require]]` to prove **physical laws over actual 64-bit hardware transitions** (`PP-0027`, `PP-0028`, `PP-0029`), while anchoring symbolic physics expressions against **262 peer-reviewed experimental measurements** and **95 formally refuted rival bounds** in [`Omnibus.lean`](PhysProof/Validation/Omnibus.lean).

   *Pure math often floats disconnected from real machines, while hardware engineers rarely connect chip blueprints back to fundamental physics. PhysProof links both worlds directly: it pulls in the actual 64-bit processor and circuit code from `physproof-system` to prove heat, encryption, and runtime limits on real silicon logic, while cross-checking 262 equations against real published measurements from physics labs.*

---

## What PhysProof Accomplishes & Practical Applications

PhysProof is not a single monolithic theorem; it is a **modular, CC0-1.0 public-domain verification library, epistemic audit framework, and cross-layer scientific testbed**. Here is what it accomplishes today and where it directly applies:

*Rather than chasing one giant equation, PhysProof is built like a public-domain toolkit covering six practical areas—from proving why certain physics simulators stay accurate over millions of steps to checking security math on real chip hardware and catching sloppy AI proofs.*

| Application Domain | What PhysProof Proves & Delivers Today | Why It Matters in Practice | Key Entrypoints |
| :--- | :--- | :--- | :--- |
| **Certified Scientific Computing & Geometric Integration** | Pure-kernel canonical symplecticity for Symplectic Euler A/B, Störmer–Verlet (`PP-0030`), Yoshida 4th-order (`PP-0031`), nonlinear implicit midpoint (`PP-0139`), and matrix Cayley (`PP-0140`); exact all-time harmonic shadow-Hamiltonian energy bounds (`PP-0032`); multi-DOF **Discrete Noether** linear & $SO(2)$ angular momentum conservation (`PP-0033`, `PP-0141`); plus kernel-proved **negative controls** for Explicit Euler blowup (`PP-0142`), RK4 energy decay (`PP-0143`), and adaptive-step symplecticity failure (`PP-0144`). | Long-horizon orbital mechanics, molecular dynamics, plasma/accelerator tracking, and physics-informed neural control depend on conserving symplectic structure and Noether invariants rather than minimizing 1-step local error alone. All 8 symbolic kernel closures re-verify client-side in browser Wasm in `<500 ms`.<br>*Standard step-by-step physics simulators slowly leak or explode energy over long runs; symplectic methods preserve the underlying geometry of motion so orbits and momentum stay stable forever, and PhysProof proves both why they work and why common shortcuts break.* | [`Symplectic/Integrators.lean`](PhysProof/Physics/Classical/Symplectic/Integrators.lean)<br>[`ShadowHamiltonian.lean`](PhysProof/Physics/Classical/Symplectic/ShadowHamiltonian.lean)<br>[`DiscreteNoether.lean`](PhysProof/Physics/Classical/DiscreteMechanics/DiscreteNoether.lean)<br>[`NegativeControls.lean`](PhysProof/Physics/Classical/Symplectic/NegativeControls.lean) |
| **Quantum Information & Unbounded Operator Foundations** | Unbounded Borel functional calculus (`PP-0101`), Stone's unitary-group bijection $U(t) = e^{itA}$ (`PP-0006`), Nelson analytic-vector essential self-adjointness, infinite-dimensional compact self-adjoint eigenbases, Weyl perturbation (`PP-0102`), von Neumann strong subadditivity (`PP-0103`), singular-safe Pretty Good Measurement Holevo decoding (`PP-0126`), basis-free Strong Quantum Darwinism → approximate isometric Spectrum Broadcast Structures (`PP-0127`), and `0`-axiom vendored `QuantumInfo`. | Provides reusable, Mathlib-compatible operator-theory and quantum-information building blocks for quantum error correction, decoherence analysis, quantum channel verification, and rigorous spectral-gap reasoning without finite-dimensional hacks.<br>*Quantum physics runs on infinite-dimensional operators (far trickier than ordinary number matrices); these verified building blocks cover how quantum states evolve over time, how quantum noise leaks information into the environment, and how cleanly quantum messages can be decoded.* | [`BorelGradeUnbounded.lean`](PhysProof/Analysis/UnboundedOperator/BorelGradeUnbounded.lean)<br>[`StonesTheorem.lean`](PhysProof/Analysis/UnboundedOperator/StonesTheorem.lean)<br>[`HilbertSchmidt.lean`](PhysProof/Analysis/HilbertSchmidt.lean)<br>[`FiniteQuantumPGMDecoding.lean`](PhysProof/Foundations/QuantumDarwinism/FiniteQuantumPGMDecoding.lean) |
| **Proof-to-Silicon Thermodynamic, Crypto & Watchdog Bounds** | Direct cross-layer pure-kernel bridges over `PhysProofISA` and `PhysProofSoC`: whole-register 64-bit Reeb–Wolf Landauer heat dissipation tied to hardware `bitErasures` (`PP-0027`, `PP-0134`), Shannon perfect-secrecy key-length converse & Wegman–Carter $P_{61}$ MAC tag independence over real `BitVec` circuits (`PP-0028`, `PP-0135`, `PP-0136`), and Radó Busy Beaver dominance vs. finite-state $2^B$ U-mode RTL recurrence horizons (`PP-0029`, `PP-0137`, `PP-0138`). | Connects foundational physical and information-theoretic limits directly to concrete synthesizable silicon (`SKY130A`, 5,692 cells, `0` DRC/`0` LVS) — proving security and resource guarantees that survive `P = NP` and `P = BQP` with zero computational hardness assumptions.<br>*Ties fundamental laws of heat, secrecy, and computing directly to a manufacturable open-source microchip design—proving minimum erasure heat, unforgeable encryption that stays safe even against hypothetical super-fast quantum computers, and exact runtime limits for finite hardware.* | [`LandauerSiliconBridge.lean`](PhysProof/Foundations/InformationThermodynamics/LandauerSiliconBridge.lean)<br>[`SourceCodingItsCryptoBridge.lean`](PhysProof/Foundations/InformationTheory/SourceCodingItsCryptoBridge.lean)<br>[`BusyBeaverHardwareBridge.lean`](PhysProof/Foundations/AlgorithmicInfo/BusyBeaverHardwareBridge.lean) |
| **Relativistic QFT, Gauge Geometry & Cosmology** | Pure-kernel 4D massive free scalar QFT: separable one-particle space (`PP-0110`), Bose Fock CCR / Fermi Fock CAR / Pauli exclusion (`PP-0107`–`PP-0109`), spacelike locality (`PP-0111`), 4D polydisc Goursat analyticity (`PP-0128`), **Local Reeh–Schlieder** (`PP-0129`), edge-of-the-wedge rigidity (`PP-0130`), $SU(5)$ & gravitational anomaly cancellation (`PP-0009`–`PP-0010`), principal bundle shrinking via Stacks `09UV` (`PP-0112`–`PP-0113`), $\pi_3(SU(2)) \cong \mathbb{Z}$, smooth Cauchy splitting, and exact cyclic-universe quantum periodicity (`PP-0022`–`PP-0023`). | Establishes a clean, axiom-free core of relativistic quantum field theory, Lie/bundle geometry, and exact quantum dynamics, while isolating open constructive QFT targets (such as interacting 4D Yang–Mills) behind explicit, audited axiom boundaries.<br>*Verifies the core math of relativistic particles, force-field symmetries, and repeating quantum universes with zero extra assumptions—while clearly quarantining still-unsolved problems like interacting 4D Yang–Mills theory behind labeled placeholders.* | [`FockSpace.lean`](PhysProof/Physics/QFT/FreeField/FockSpace.lean)<br>[`FreeScalarJointAnalyticity.lean`](PhysProof/Physics/QFT/FreeField/FreeScalarJointAnalyticity.lean)<br>[`AnomalyCancellation.lean`](PhysProof/Physics/GUT/AnomalyCancellation.lean)<br>[`Periodicity.lean`](PhysProof/Physics/Cosmology/CyclicUniverse/Periodicity.lean) |
| **Empirical Validation & Experimental Refutation Auditing** | `262` machine-checked `TestablePrediction` consistency proofs, `95` formally refuted rival bands, and `62` certified experimental bands spanning CODATA/PDG, LIGO `GW250114`, LNGS VIP-2 Pauli exclusion, Landauer erasure calorimetry, photonic Quantum Darwinism, Page–Wootters interferometry, ANS/rANS source coding, and loophole-free Bell/CHSH/GHZ tests — all locked to `360` Crossref/arXiv-verified citations. | Turns experimental consistency checks and falsification tests into compile-time regression gates, catching unit mismatches, broken DOIs, or theoretical predictions drifting outside published experimental error bars.<br>*Real measurements from particle colliders, gravitational-wave detectors, and quantum labs are wired into the code as automated tests: if a formula disagrees with lab data or cites a broken paper link, the build fails.* | [`Omnibus.lean`](PhysProof/Validation/Omnibus.lean)<br>[`LandauerLadderTest.lean`](PhysProof/Validation/LandauerLadderTest.lean)<br>[`references.bib`](references.bib)<br>[`citation_lock.json`](citation_lock.json) |
| **Blueprint & Benchmark for Honest Human + AI Formalization** | Reusable Lean 4 metaprogramming infrastructure: 6 custom `@[env_linter]` honesty linters, `headline_scope` compile-time grading, `0F5X` non-trivial premise witnesses, `#probe_degenerate` / `#probe_unconditional` vacuity scanners, two-sided axiom & permanent-`sorry` confinement, `PP-XXXX` permanent tags, and schema-v0.4 [`formalization.yaml`](formalization.yaml) export. | Any large Lean 4 or AI-assisted formalization effort can adopt these exact gates to prevent reward-hacking, audit statement fidelity automatically, and export machine-readable provenance dossiers.<br>*A ready-made set of automated honesty checkers that any math or AI-coding project can copy to catch empty proofs, hidden shortcuts, and inflated claims before they merge.* | [`Linter.lean`](PhysProof/Linter.lean)<br>[`RootGates.lean`](PhysProof/Validation/RootGates.lean)<br>[`HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean)<br>[`TagRegistry.lean`](PhysProof/Validation/TagRegistry.lean) |

---

## The 7-Layer Proof-to-Silicon Architecture

PhysProof is **Layer 6** of a cohesive **3-repository, 7-layer verified computing stack** tracing machine-checked mathematical physics down through a zero-Mathlib RISC-V ISA, microkernel, and signed-off open silicon into an independent client-side WebAssembly kernel verifier:

*Think of the whole ecosystem as a seven-story building where every floor is mathematically locked to the one beneath it: manufacturable chip blueprints sit at the bottom (Layer 1), processor circuits and a tiny operating system sit in the middle (Layers 2–4), an independent proof-checker acts as an outside auditor (Layer 5), this repository holds the physics and higher math (Layer 6), and an interactive web dashboard sits on the roof (Layer 7) so anyone can inspect and re-check the stack.*

<!-- oled-neon:arch:start -->
<p align="center">
  <img src="docs/assets/stack-architecture.png" alt="PhysProof 7-Layer Proof-to-Silicon Ecosystem — PhysProof (Layer 6) coupled via Lake require to physproof-system (Layers 1-4) and verified independently in physproof-live (Layers 5 and 7)" width="100%" />
</p>
<!-- oled-neon:arch:end -->

| Layer | Responsibility | Repository / Package | License |
| :---: | :--- | :--- | :---: |
| **7** | 240Hz WebGPU dependency DAG, `<20 ms` SIMD128 module index, live Colab build telemetry & `#os` / `#soc` cockpits<br>*The fast interactive website where anyone can browse proofs, watch live builds, and test the virtual OS and chip.* | [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live) | MIT |
| **6** | **Mathematical physics, operator theory, quantum information, symplectic mechanics, empirical omnibus & metatheory**<br>*The formal math and physics library verified in Lean 4.* | **`mischa-thisness/PhysProof`** *(this repo)* | **CC0-1.0** |
| **5** | Independent unmodified upstream Rust `nanoda_lib 0.4.33` Lean 4 typechecker (`kernel.wasm` in browser + native CLI)<br>*A completely separate proof-checking engine written in Rust that double-checks Lean's proofs from scratch.* | `physproof-live` + `physproof-system` | MIT |
| **4** | Bare-metal `#![no_std]` Rust firmware, Stage-1→3 Sv39 microkernel, Charon+Aeneas refinement & live `rustc 1.100.0` TV<br>*A tiny verified operating system written in Rust whose compiled machine code is mathematically checked against its spec.* | [`physproof-system`](https://github.com/mischa-thisness/physproof-system) (`os/`, `os-aeneas/`) | MIT |
| **3** | Zero-dependency RV64IMW + Zicsr + 8-entry PMP + 3-level Sv39 ISA & $\mathbb{F}_{2^{61}-1}$ information-theoretic crypto<br>*The exact instruction-set rulebook (RISC-V 64-bit), memory-protection walls, and math-backed encryption shared by software and hardware.* | [`physproof-system`](https://github.com/mischa-thisness/physproof-system) (`isa/` — *imported directly here*) | MIT |
| **2** | Non-speculative 4-phase RTL core, `CE`-gated 4 KB Vault SRAM, `MAC61`/`LandauerTile`, `custom-0` opcodes & 11/11 killed HW mutants<br>*The cycle-by-cycle digital circuit design of the processor, with hardware gates that physically disconnect secret memory from untrusted code.* | [`physproof-system`](https://github.com/mischa-thisness/physproof-system) (`silicon/` — *imported directly here*) | MIT |
| **1** | Emitted Verilog-2005, Verilator/Icarus TB (`9/9`), Yosys Lattice ECP5 + `9/9` SAT `equiv`, `soc.wasm` & LibreLane **SKY130A** GDSII (`5,692` cells, `0` DRC / `0` LVS)<br>*Actual manufacturable microchip layouts and hardware files generated directly from the verified design and cleared through chip-foundry signoff checks.* | [`physproof-system`](https://github.com/mischa-thisness/physproof-system) (`silicon/rtl/`, `eda/`) | MIT |

### Direct Kernel-Checked Cross-Layer Bridges (`PP-0027` · `PP-0028` · `PP-0029`)

In [`lakefile.toml`](lakefile.toml), `PhysProof` pins exact sub-packages `PhysProofISA` (`isa/`) and `PhysProofSoC` (`silicon/`) from `physproof-system` (pinned at `v0.6.0` rev `1a09ef11`, companion stack `v0.7.0+`; zero OS or Aeneas dependency bleed). That lets three pure-kernel Layer-6 modules prove theorems **directly over real hardware `BitVec 64` definitions**:

*Instead of hand-waving that "physics applies to computers," this repository directly imports the exact 64-bit hardware definitions of our verified processor and proves three famous physical and mathematical limits directly on its live circuit logic:*

1. **Landauer Thermodynamics ↔ 64-Bit Silicon Zeroizer (`PP-0027`, `PP-0134` — [`LandauerSiliconBridge.lean`](PhysProof/Foundations/InformationThermodynamics/LandauerSiliconBridge.lean)):**
   Couples the classical finite-bath Reeb–Wolf (2014) Landauer inequality to `PhysProofSoC.LandauerTile.bitErasures` (`popcount64 (old &&& ~~~new)`). Proves exact hardware lane-cardinality identities and the unfactored $2^{64}$-state whole-register heat dissipation floor on the erased-lane subspace:
   $$\beta \, \Delta Q \;\ge\; N_{\text{erase}}(\text{old}, \text{new}) \cdot \ln 2 \;-\; H(S')$$
   plus exact idle zero-dissipation (`whole_register_idle_zero_heat`) and concrete positive-heat swap-bank witnesses.

   *Landauer's principle says erasing digital information cannot be physically free—every bit wiped to zero must dissipate a tiny minimum amount of heat. This bridge ties that thermodynamic law directly to the actual 64-bit register-wiping circuit in our chip design, proving the exact minimum heat released when a register clears and confirming that doing nothing releases zero heat.*

2. **Shannon Secrecy & Source Coding ↔ RV64 Information-Theoretic Crypto (`PP-0028`, `PP-0135`, `PP-0136` — [`SourceCodingItsCryptoBridge.lean`](PhysProof/Foundations/InformationTheory/SourceCodingItsCryptoBridge.lean)):**
   Couples Shannon (1948) Kraft source coding and Shannon (1949) perfect secrecy directly to `PhysProofISA.ItsCrypto.otpEncrypt` and `wcMac61`: proving that zero mutual information $I(M; C) = 0$ forces every Kraft-admissible key code $\ell$ to satisfy $\mathbb{E}[\ell(K)] \ge H_b(M)$, uniform $n$-bit OTP keys are incompressible, deterministic keys leak full entropy, and single-block Mersenne-prime $P_{61} = 2^{61} - 1$ Wegman–Carter MAC keys require $> 121$ bits of entropy with independent distinct-message tags.

   *Claude Shannon proved that truly unbreakable encryption requires a random key at least as unpredictable as the message itself—there is no free lunch via compression. This proof binds Shannon's theorem directly to the processor's actual one-time-pad and message-authentication instructions, proving that tamper-proof tags over the giant prime number $2^{61} - 1$ require over 121 bits of real randomness and cannot be faked without the key.*

3. **Radó Busy Beaver & Computability ↔ 4-Phase RV64 RTL Horizon (`PP-0029`, `PP-0137`, `PP-0138` — [`BusyBeaverHardwareBridge.lean`](PhysProof/Foundations/AlgorithmicInfo/BusyBeaverHardwareBridge.lean)):**
   Couples Radó's uncomputable `BBFuelSize` (`BusyBeaver.lean`, `PP-0131`) directly to `PhysProofSoC.SocCore.rtlRunUmode`: proving orbit-scoped 4-phase RTL-to-ISA refinement, universal finite-state pigeonhole recurrence ($\le 2^B$ steps / $4 \cdot 2^B$ RTL cycles) and reachability ($< 2^B$ steps) for every factoring $B$-bit U-mode hardware slice, eventual Busy Beaver dominance over any computable SoC watchdog, and a tight 3-bit RV64I U-mode RTL witness (`[addi x1, x1, 1; jal x0, -4]`) saturating all $2^3 = 8$ states in `28 / 32` RTL cycles.

   *Any real microchip with $B$ bits of memory only has $2^B$ possible states, so by the pigeonhole principle a program must either halt or start repeating itself within $2^B$ steps—whereas the mathematical Busy Beaver function eventually outgrows every fixed hardware timer or watchdog you could ever build. This bridge proves that exact boundary directly on our processor's 4-cycle hardware model, including a concrete 3-bit program that visits all 8 possible states in 32 clock cycles.*

---

## Epistemic Honesty & Anti-"Fake Green" Engineering

Every formal verification project faces a core risk: **the build turns green, yet the theorems do not mean what their names imply**. PhysProof treats epistemic integrity as a first-class engineering discipline enforced by a **5-stage automated firewall** on every build (contract specified in [`TRUST.md`](TRUST.md)):

*In software engineering, a "green build" means every test passed—but in formal math, a green build can be misleading if the theorem was quietly watered down to make it pass. This 5-stage firewall acts like an automatic quality-control inspector on every single change, ensuring a green checkmark reflects genuine mathematical work rather than clever loopholes.*

<p align="center">
  <img src="docs/assets/epistemic-firewall.png" alt="PhysProof 5-Stage Epistemic Integrity Firewall — Escape-Hatch Lexer, 8 Root Semantic Linters, Two-Sided Axiom Quarantines, Graded HeadlineScopeLedger + 0F5X Witnesses, and Independent nanoda_lib + Lab Omnibus" width="100%" />
</p>

### 1. Core Epistemic Principle: Typed `sorry` & Explicit Axioms Over Weakened Statements
If a genuine physical step is not yet proved, PhysProof **forbids** silently weakening the theorem, discarding a physical hypothesis, substituting a trivial `Unit` witness, or smuggling an unrecorded axiom. Instead, open frontier steps stay either as an **explicitly inventoried `axiom`** (tracked by exact two-sided equality against the Lean environment) or as a **protected typed `sorry`** (in one of 12 registered permanent-`sorry` frontier modules that cannot even be silently discharged without deliberate review).

*In Lean, `sorry` is an honest "proof still needed here" marker, and an `axiom` is an explicitly declared starting assumption. Leaving an unfinished step clearly marked is far more trustworthy than quietly rewriting a theorem into a trivial statement just to turn the build green.*

### 2. Why PhysProof Proudly Displays `18` `toy_model` Grades
Look at [`PhysProof/Validation/HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean). Every one of the **38 pillar headline theorems** (`PP-0001`–`PP-0038`) carries a **compile-time checked scope grade** alongside its exact kernel axiom closure:

*Every major theorem wears an honesty label checked automatically by the compiler—so famous unsolved million-dollar problems like Yang–Mills or the Riemann Hypothesis are openly flagged as simplified `toy_model` prototypes rather than falsely presented as complete solutions.*

- **`whole` (`15` headlines)** — Proves the full source mathematical result with **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only). Examples: Stone's theorem (`PP-0006`), $SU(5)$ & gravitational anomaly cancellation (`PP-0009`–`PP-0010`), cyclic-universe periodicity & irrational non-return (`PP-0022`–`PP-0023`), all three proof-to-silicon bridges (`PP-0027`–`PP-0029`), Störmer–Verlet symplecticity (`PP-0030`), all-time harmonic shadow-Hamiltonian energy bound (`PP-0032`), multi-DOF Discrete Noether (`PP-0033`), Q4.11 Duffing neural ZOH practical stability (`PP-0034`), Hensen 2015 `E4` raw-data Bell violation bridge (`PP-0035`), SDP-CROWN $\ell_2$-ball bound (`PP-0036`), and Hilbert–Schmidt Riesz–Fredholm alternative (`PP-0038`).
- **`clauses` (`4` headlines)** — Proves a genuine named subset of the target statement (`0` custom axioms). Examples: Yoshida 4th-order general $C^2$ symplecticity + $O(h^5)$ harmonic local accuracy (`PP-0031`), cyclic-universe $S_{\mathrm{QB}}(t+T^*) = S_{\mathrm{QB}}(t)$ periodicity (`PP-0024`–`PP-0025`), and QKD-M1 authenticated privacy amplification in diagonal `MState` (`PP-0037`).
- **`conditional_on` (`1` headline)** — Proves the theorem conditional on explicitly named, audited axioms (`PP-0008` CPT theorem on Wightman analyticity/reconstruction axioms).
- **`toy_model` (`18` headlines)** — Explicitly marks stand-in models, open Millennium problem targets (Yang–Mills existence & mass gap `PP-0001`–`PP-0005`, Berry–Keating Riemann Hypothesis `PP-0018`–`PP-0019`), and legacy exploratory stubs (`PP-0015`–`PP-0017`, `PP-0020`–`PP-0021`).

The ledger includes **4 compile-time `#guard_msgs` negative controls** proving that the compiler *rejects* the build if anyone writes a wrong axiom footprint, grades an axiom-dependent theorem as `whole`, or grades a `grind`-solvable statement as `clauses`.

*Those negative controls work like deliberate fire drills: the build verifies that trying to inflate a theorem's honesty grade actually fails.*

### 3. Eight Root Linters, Zero Escape Hatches & `0F5X` Premise Witnesses
- **Escape-Hatch Ratchet (`TRUST.md` §3):** A nesting-aware Lean 4 lexer (`physproof-live/scripts/check_lean_hygiene.py --vendor-audit`, blocking PR CI in [`.github/workflows/hygiene-gate.yml`](.github/workflows/hygiene-gate.yml)) enforces **0** occurrences of `implemented_by`, `csimp`, `@[extern]`, Lean `unsafe`, `debug.skipKernelTC`, `trustedArith`, `bv_decide`, `addDeclCore`, `setEnv`, `sorryAx`, and direct `Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler` across all `1,667` project + `94` vendored `.lean` files and `lakefile.*`. Compiler-trusted `native_decide` (`Lean.ofReduceBool` auxiliaries) is strictly isolated to **24** pinned sites across 6 `ItFromBit/GapCorrectness*` files (enforced both lexically and in-kernel by `assert_native_axioms_confined`) and ratchets downward only (`32 → 24`).
  *An automated code scanner checks every file in the repository to forbid compiler backdoors that skip logical proof-checking, while locking down the 24 legacy fast-evaluation sites so their count can only shrink over time.*
- **8 Root Semantic Linters & Anti-Goodhart Confinement ([`Linter.lean`](PhysProof/Linter.lean) + [`RootGates.lean`](PhysProof/Validation/RootGates.lean)):** `7` zero-error linters (`vacuousDecl` including syntactic tautologies `a = a`, `P → P`, `False → P`, `∃ x, x = x`; `sorryInDef` covering `def` and `opaque`; `barePropField`; `impossibleInstance`; `synTaut`; `checkUnivs`; recursive `universeBumpWitness`) pass with **0 errors across `63,777` declarations** (`+ 49,971` auto-generated), paired with `1` two-sided `#guard_msgs`-pinned `unusedPhysicsHyp` baseline (**28** legacy findings after DAG-memoized `usedEssentially` exposed `11` dead-`have`/beta-redex discards) plus unsuppressable `assert_nolint_and_underscore_hyps_confined` (`17` `@[nolint]`, `176` `_`-prefixed, `14` anon/macro explicit `Prop` binders) and `assert_native_axioms_confined`.
  *Automated style and logic auditors inspect all 63,777 definitions to catch empty claims ("X equals X"), hidden placeholders inside helper definitions, or theorems that list impressive physics inputs and then ignore them inside the proof.*
- **`0F5X`-Style Non-Trivial Premise Witnesses ([`TagRegistry.lean`](PhysProof/Validation/TagRegistry.lean)):** `#probe_headline_premises` checks that no headline statement has contradictory premises (`0` refutable) or sneaky universe bumps (`0` bumped-universe), and verifies **27** registered non-trivial inhabiting witnesses covering **`31 / 32`** headline project premise heads. The lone unwitnessed head — `WightmanTheory.hasClassicalLimit` — is left *honestly unwitnessed* because Lorentzian action indefiniteness prevents a naive positive-definite witness.
  *In logic, if your starting assumptions contradict each other, you can "prove" anything at all—even that 2 + 2 = 5. These witnesses construct real, concrete examples showing that the starting assumptions of each headline theorem can actually be satisfied.*

---

## Illustrative Deep Dive: Geometric Mechanics & Negative Controls

To see what PhysProof's style looks like in concrete physics and code, consider **Track 5A** ([`PhysProof/Physics/Classical/Symplectic/`](PhysProof/Physics/Classical/Symplectic/) and [`DiscreteMechanics/`](PhysProof/Physics/Classical/DiscreteMechanics/)).

In scientific computing, textbooks warn that classical high-order integrators like **Runge–Kutta 4 (RK4)** still lose energy monotonically over long Hamiltonian simulations, whereas lower-order **symplectic integrators** like Störmer–Verlet preserve the canonical symplectic 2-form $\omega((u_q, u_p), (v_q, v_p)) = \langle u_q, v_p \rangle - \langle u_p, v_q \rangle$ and therefore shadow a nearby modified Hamiltonian forever — *unless* you naively add state-dependent adaptive step sizes, which breaks symplecticity!

PhysProof formalizes **both halves** in pure Lean 4 (`0 sorry`, standard axioms only): the positive geometric conservation theorems *and* the exact kernel-proved negative controls.

*When a computer simulates a planet orbiting the Sun or atoms vibrating in a molecule, it steps forward one tiny slice of time at a time. Standard high-precision algorithms like RK4 look super accurate on a single step, yet slowly drain energy away over millions of steps until a simulated planet spirals inward. By contrast, a "symplectic" algorithm like Störmer–Verlet preserves the geometric area between position and momentum, keeping energy oscillating tightly around the true value forever—unless you carelessly let the step size change depending on position, which destroys that balance. Below, Lean 4 proves both why the good method stays stable forever and exactly how the common alternatives break.*

<p align="center">
  <img src="docs/assets/symplectic-conservation.png" alt="Quantitative Track 5A Symplectic Physics Figure — Exact Phase-Space Portrait and All-Time Energy Bounds for Störmer-Verlet vs Explicit Euler Blowup, RK4 Monotonic Decay, Discrete Noether, and Adaptive-Step Symplectic Break" width="100%" />
</p>

### What the Lean 4 Kernel Verifies (Excerpts from Track 5A)

1. **General $C^2$ Canonical Symplecticity ([`Integrators.lean`](PhysProof/Physics/Classical/Symplectic/Integrators.lean), `PP-0030`):**
   On any real inner-product space $Q$, composing kick and drift maps with symmetric Jacobians (including Riesz gradients of any $C^2$ kinetic $T(p)$ and potential $V(q)$ via Schwarz symmetry) preserves the canonical symplectic 2-form identically:
   ```lean
   noncomputable def stormerVerlet {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
       (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
     kickMap (h / 2) Vgrad ∘ driftMap h Tgrad ∘ kickMap (h / 2) Vgrad

   theorem stormerVerlet_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
       [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
       (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
       IsSymplecticMap (stormerVerlet h Tgrad Vgrad)
   ```
   *This defines one Störmer–Verlet step (a half-nudge to velocity, a full slide in position, and a second half-nudge to velocity) and proves that for any smooth physical force law, that 3-stage leapfrog step preserves the exact geometric balance between position and momentum.*

2. **Exact Shadow Hamiltonian & All-Time Energy Bound ([`ShadowHamiltonian.lean`](PhysProof/Physics/Classical/Symplectic/ShadowHamiltonian.lean), `PP-0032`):**
   For the harmonic oscillator $H(q,p) = \tfrac{1}{2}(p^2 + \omega^2 q^2)$ with stability $|h\omega| < 2$, Störmer–Verlet conserves the exact closed-form shadow Hamiltonian $\tilde{H}_{\mathrm{HO}}(q, p; h) = \tfrac{1}{2}\bigl(p^2 + \omega^2(1 - (h\omega)^2/4)q^2\bigr)$ at every iterate $k \in \mathbb{N}$, proving zero secular drift for all time:
   ```lean
   theorem verletHO_energy_bounded_all_time (ω h : ℝ) (hstab : |h * ω| < 2)
       (k : ℕ) (z : ℝ × ℝ) :
       |hoEnergy ω ((verletHO ω h)^[k] z) - hoEnergy ω z| ≤
         ((h * ω) ^ 2 / (4 - (h * ω) ^ 2)) * hoEnergy ω z
   ```
   *For an idealized spring or pendulum, as long as the time step `h` stays below a clear stability limit, the simulated energy never drifts away—even after a billion steps `k`, its error stays locked inside one fixed bound determined by the starting energy.*

3. **Kernel-Proved Negative Controls ([`NegativeControls.lean`](PhysProof/Physics/Classical/Symplectic/NegativeControls.lean), `PP-0142`–`PP-0144`):**
   Instead of merely claiming non-symplectic methods "behave poorly," PhysProof proves their exact failure laws:
   - **Explicit Euler (`PP-0142`):** $H(z_k) = (1 + (h\omega)^2)^k H(z_0)$ — strictly unbounded energy blowup (`explicitEulerHO_energy_unbounded`) and non-symplectic for all $h\omega \neq 0$.
   - **Classical RK4 (`PP-0143`):** $H(z_{k+1}) = \bigl(1 - \tfrac{(h\omega)^6}{72} + \tfrac{(h\omega)^8}{576}\bigr) H(z_k)$ — strict energy decay on $0 < (h\omega)^2 < 8$ (`rk4HO_energy_strict_decay`) and non-symplectic (`rk4HO_not_symplectic`).
   - **Adaptive-Step Störmer–Verlet (`PP-0144`):** Replacing constant $h$ with $h(q) = \tfrac{1}{2} + \tfrac{1}{2}q^2$ destroys symplecticity with exact Jacobian determinant $\det J(1, 0) = \tfrac{9}{4} \neq 1$.

   *Rather than relying on eyeball plots, Lean proves the exact failure equations: naive Euler exponentially inflates energy toward infinity, standard RK4 steadily bleeds energy away on every step, and tweaking Störmer–Verlet to vary its step size with position stretches phase-space area by a factor of 9/4 instead of keeping it at 1.*

4. **Multi-DOF Discrete Noether Theorem ([`DiscreteNoether.lean`](PhysProof/Physics/Classical/DiscreteMechanics/DiscreteNoether.lean), `PP-0033`, `PP-0141`):**
   Every continuous symmetry of a discrete Lagrangian $L_d : Q \to Q \to \mathbb{R}$ telescopes along any Discrete Euler–Lagrange trajectory (`discrete_noether_telescoping`), specializing directly to exact multi-DOF translation momentum and planar $SO(2)$ angular momentum conservation. All 8 companion closures in [`KernelClosures.lean`](PhysProof/Physics/Classical/Symplectic/KernelClosures.lean) are exported via `lean4export 3.1.0` and independently verified in browser WebAssembly by `nanoda_lib 0.4.33` in `5.2 ms – 478.1 ms`.

   *Emmy Noether showed that every smooth symmetry in physics creates a conserved quantity (symmetry under shifting space gives momentum conservation; symmetry under rotation gives angular momentum conservation). This proves the discrete, step-by-step version for multi-body computer simulations—and packages all 8 proofs so any web browser can independently verify them in under half a second.*

---

## Real Errors & Conjectures Caught by the Kernel

A major validation for formalizing physics is **what breaks when you force every assumption into the light**. During PhysProof's development, attempting to discharge axioms and tighten statements led the Lean 4 kernel to uncover and **formally refute** genuine mathematical bugs and over-strong hypotheses — all permanently preserved as pure-kernel refutation theorems:

*One of the strongest arguments for computer-checked physics is catching subtle mistakes that sound completely reasonable on a whiteboard. Whenever the Lean checker rejected an assumption during development, we didn't just delete the mistake—we proved an explicit counterexample showing why the old claim was false, locking the lesson permanently into the library.*

| Tag | Refutation Theorem & Module | What Failed Under Kernel Scrutiny |
| :---: | :--- | :--- |
| **`PP-0119`** | `ProjectionValuedMeasure.weighted_stepFun_L2_convergence_refuted` ([`PVMIntegration.lean`](PhysProof/Analysis/UnboundedOperator/PVMIntegration.lean)) | Refuted an earlier axiom claiming naive dyadic step-function $L^2$ convergence for unbounded Borel spectral integrals; retired the axiom and rebuilt unbounded integration via exact Borel PVM lifts (`PP-0101`).<br>*A shortcut assuming staircase-style approximations always converge for unbounded quantum operators turned out to be false, forcing a more careful exact construction.* |
| **`PP-0120`** | `bisectLimit_is_eigenvalue_hypothesis_yields_false` ([`FiniteDimSpectral.lean`](PhysProof/Foundations/ComputableAnalysis/FiniteDimSpectral.lean)) | Proved that an overly strong bisection-limit eigenvalue hypothesis in computable finite-dimensional spectral analysis is logically inconsistent (`→ False`).<br>*An assumption about locating matrix eigenvalues by repeatedly cutting intervals in half turned out to contradict itself.* |
| **`PP-0121`** | `hminors_forall_threshold_unsatisfiable` ([`FiniteDimSpectral.lean`](PhysProof/Foundations/ComputableAnalysis/FiniteDimSpectral.lean)) | Refuted a universal threshold condition over principal minors, forcing exact Weyl perturbation (`PP-0102`) instead of a flawed determinant shortcut.<br>*A shortcut based on sub-matrix determinants had no valid solution at all, requiring the real textbook perturbation theorem instead.* |
| **`PP-0122`** | `WilsonGibbs.haar_point_refutes_positivity` ([`HaarPointExpectation.lean`](PhysProof/Physics/QFT/Constructive/HaarPointExpectation.lean)) | Exhibited an explicit counterexample showing naive pointwise Haar positivity fails at $\beta = 0$.<br>*Constructed a concrete case where a lattice-physics averaging assumption breaks down at infinite temperature ($\beta = 0$).* |
| **`PP-0123`** | `Awareness.bf_unrestrictedSRT_false` ([`RichWitness.lean`](PhysProof/Foundations/Awareness/RichWitness.lean)) | Formally refuted unrestricted self-referential halting in the Brainfuck awareness model via diagonalization, cleanly separating stub vs. concrete systems (`PP-0117`–`PP-0118`).<br>*Showed via a classic self-reference paradox (like Turing's halting problem) that an unrestricted self-predicting program cannot exist.* |
| *Audit* | `FreeScalarSignDefect.pre_s919_free_scalar_axioms_inconsistent` ([`ScalarFieldSignDefect.lean`](PhysProof/Physics/QFT/FreeField/ScalarFieldSignDefect.lean)) | Caught a subtle Fourier time-translation sign-convention contradiction in an earlier free-scalar axiom set — proved the pre-repair axioms entailed `False`, repaired the one-particle energy bound (`repaired_oneParticle_energy_ge`), and retired the free-scalar axioms to pure kernel.<br>*Two files used opposite plus/minus sign conventions for wave frequencies, silently creating a logical contradiction until the checker caught it and forced a clean proof with zero extra assumptions.* |
| *Audit* | `gaugeElement_inv_continuous_hypothesis_yields_false` ([`GaugeTransformation.lean`](PhysProof/Geometry/FiberBundle/GaugeTransformation.lean)) | Disproved that gauge-element inversion is automatically continuous without a continuous-division / local-triviality hypothesis (`division_hypothesis_is_necessary`), exhibiting an explicit discontinuous counterexample bundle (`cexBundle_not_hasContinuousDivision`).<br>*Built an explicit counterexample proving that reversing a geometric symmetry transformation is not automatically smooth unless you explicitly require local continuity.* |

---

## Corpus Atlas & Flagship Landmarks

At current `HEAD`, PhysProof spans **1,667 project `.lean` modules** (`738,900+` LOC, `43,000+` theorems/lemmas, `12,400+` definitions/structures) plus **94 vendored modules** (`53` `QuantumInfo` + `41` `EllipticPDE`, `33,247` LOC, `1,949` theorems/lemmas, `0` vendored axioms) = **1,761 Lean 4 modules · 772,100+ LOC · 44,950+ theorems & lemmas**:

*The full library spans over 772,000 lines of machine-checked code across 1,761 files—including 94 bundled third-party math files ("vendored modules") pinned directly in the repo so nothing breaks upstream. Below are the flagship results proved strictly from Lean's three standard textbook axioms of logic, with zero custom assumptions and zero unproved placeholders.*

<p align="center">
  <img src="docs/assets/corpus-atlas.png" alt="PhysProof Corpus Domain Atlas — Exact Module & Theorem Distribution across 10 Domains, 38 Graded Pillar Headlines, Live Axiom Partition, and Empirical Omnibus Telemetry" width="100%" />
</p>

### Curated Pure-Kernel Landmarks (`0 sorry` · `[propext, Classical.choice, Quot.sound]` Only)

Every theorem below is compile-time verified by `assert_pure_kernel` in [`RootGates.lean`](PhysProof/Validation/RootGates.lean) and tagged in [`TagRegistry.lean`](PhysProof/Validation/TagRegistry.lean):

| Area | Permanent Tag(s) | Headline Pure-Kernel Results | Primary Module(s) |
| :--- | :---: | :--- | :--- |
| **Unbounded Operators & Spectral Theory** | `PP-0006`, `PP-0101`, `PP-0102` | Unbounded Borel spectral theorem & functional calculus, Stone's bijection $U(t)=e^{itA}$, Nelson analytic-vector essential self-adjointness, infinite-dim compact self-adjoint `HilbertBasis` spectral decomposition, Weyl eigenvalue perturbation<br>*Core math explaining how quantum observables have real energy levels, how quantum systems evolve smoothly over time, and how small tweaks shift energy spectra.* | [`BorelGradeUnbounded.lean`](PhysProof/Analysis/UnboundedOperator/BorelGradeUnbounded.lean) · [`StonesTheorem.lean`](PhysProof/Analysis/UnboundedOperator/StonesTheorem.lean) · [`HilbertSchmidt.lean`](PhysProof/Analysis/HilbertSchmidt.lean) |
| **Relativistic 4D Free QFT** | `PP-0107`–`PP-0111`, `PP-0128`–`PP-0130` | Bose Fock CCR, Fermi Fock CAR, Pauli exclusion, separable 1-particle mass shell, spacelike locality iff vanishing imaginary inner product, 4D polydisc Cauchy/Goursat analyticity, **Local Reeh–Schlieder**, global edge-of-the-wedge rigidity<br>*Foundations of relativistic particle fields: why two identical electrons cannot occupy the same state, why distant measurements commute (respecting the speed of light), and how local quantum fields encode global entanglement.* | [`FockSpace.lean`](PhysProof/Physics/QFT/FreeField/FockSpace.lean) · [`FreeScalarJointAnalyticity.lean`](PhysProof/Physics/QFT/FreeField/FreeScalarJointAnalyticity.lean) |
| **Quantum Information & Quantum Darwinism** | `PP-0103`, `PP-0126`, `PP-0127` | Von Neumann strong subadditivity, singular-safe Moore–Penrose PGM Holevo decoding ($1 - P_{\mathrm{succ}} \le H(p) - \chi$), basis-free Strong Quantum Darwinism → approximate isometric Spectrum Broadcast Structures, `0`-axiom vendored `QuantumInfo` (`sandwichedRenyiEntropy_DPI`, `qRelativeEnt_joint_convexity`, `MatrixMap.exists_kraus`)<br>*Information-theoretic limits on quantum entropy, decoding noisy quantum signals, and how repeated environmental imprints turn fragile quantum states into shared classical facts.* | [`DensityOperator.lean`](PhysProof/Foundations/QuantumDarwinism/DensityOperator.lean) · [`FiniteQuantumPGMDecoding.lean`](PhysProof/Foundations/QuantumDarwinism/FiniteQuantumPGMDecoding.lean) · [`SpectrumBroadcastStrongQDApproximation.lean`](PhysProof/Foundations/QuantumDarwinism/SpectrumBroadcastStrongQDApproximation.lean) |
| **Symplectic & Variational Mechanics** | `PP-0030`–`PP-0033`, `PP-0139`–`PP-0144` | Canonical symplecticity of Euler A/B, Störmer–Verlet, Yoshida 4th-order, implicit midpoint, and Cayley transform; exact all-time harmonic shadow-Hamiltonian energy bound; multi-DOF Discrete Noether (translation & $SO(2)$); 3 negative controls + 8 Wasm closures<br>*Long-term stability proofs for physics simulators, conservation of linear and angular momentum in discrete steps, and exact failure proofs for common non-symplectic methods.* | [`Symplectic/Integrators.lean`](PhysProof/Physics/Classical/Symplectic/Integrators.lean) · [`ShadowHamiltonian.lean`](PhysProof/Physics/Classical/Symplectic/ShadowHamiltonian.lean) · [`DiscreteNoether.lean`](PhysProof/Physics/Classical/DiscreteMechanics/DiscreteNoether.lean) · [`KernelClosures.lean`](PhysProof/Physics/Classical/Symplectic/KernelClosures.lean) |
| **Proof-to-Silicon Bridges** | `PP-0027`–`PP-0029`, `PP-0134`–`PP-0138` | Whole-register 64-bit Reeb–Wolf Landauer bound over `LandauerTile`; Shannon secrecy-coding converse & $P_{61}$ MAC tag independence over `ItsCrypto`; Busy Beaver dominance vs. $2^B$ U-mode RTL recurrence horizon & tight 3-bit RV64I witness over `SocCore`<br>*Direct proofs connecting heat dissipation, unbreakable encryption, and computability limits onto the actual 64-bit hardware instructions and circuits in `physproof-system`.* | [`LandauerSiliconBridge.lean`](PhysProof/Foundations/InformationThermodynamics/LandauerSiliconBridge.lean) · [`SourceCodingItsCryptoBridge.lean`](PhysProof/Foundations/InformationTheory/SourceCodingItsCryptoBridge.lean) · [`BusyBeaverHardwareBridge.lean`](PhysProof/Foundations/AlgorithmicInfo/BusyBeaverHardwareBridge.lean) |
| **Lie Groups, GUT, Bundles & Topology** | `PP-0009`–`PP-0010`, `PP-0112`–`PP-0116` | Representation-level $SU(5)$ & gravitational anomaly cancellation, concrete $G_2$/$E_8$ constructions, Stacks `09UV` relatively compact principal-bundle shrinking, Čech $H^0$/$H^1$/$H^2$ gluing & hollow-simplex cohomology, $\pi_3(SU(2)) \cong \mathbb{Z}$, smooth Cauchy splitting<br>*Continuous symmetry groups and curved geometric spaces used in particle physics and general relativity, including verifying that fundamental particle charges cancel mathematical inconsistencies.* | [`AnomalyCancellation.lean`](PhysProof/Physics/GUT/AnomalyCancellation.lean) · [`LocalTriviality.lean`](PhysProof/Geometry/FiberBundle/LocalTriviality.lean) · [`CechSetCohomology.lean`](PhysProof/CategoryTheory/CechSetCohomology.lean) |
| **Cyclic Cosmology, Stat-Mech & AQFT** | `PP-0022`–`PP-0023` | Exact quantum cyclic state periodicity ($T^* = 2\pi/\omega^*$) & irrational non-return, tight Kotowski–Oszmaniec recurrence bounds, Dobrushin–Sokal / Gruber–Kunz cluster expansions, quantum-spin KMS & exponential clustering, infinite-dim DHR superselection sectors, HaPPY AME(6,2) code<br>*Conditions under which a closed quantum system repeats its exact state or wanders forever, thermal equilibrium in large spin lattices, and holographic quantum error-correcting codes.* | [`Periodicity.lean`](PhysProof/Physics/Cosmology/CyclicUniverse/Periodicity.lean) · [`PhysProof/ThirdParty/DeepMind/`](PhysProof/ThirdParty/DeepMind/) |
| **Computable Analysis, Neural UAT & Busy Beaver** | `PP-0104`–`PP-0106`, `PP-0131`–`PP-0133` | Shallow & multivariate certified ReLU universal approximation, Cybenko Jordan-measure lemma, interval bound propagation (`ibp_relu_sound`), Radó `BBFuelSize` eventual dominance & Kolmogorov fuel settling, Chaitin incompleteness (`arXiv:2606.12462`)<br>*Proves that neural networks can approximate arbitrary continuous functions, certifies safe output ranges for neural layers, and establishes fundamental limits on what algorithms can ever prove or compute.* | [`NeuralApproximation.lean`](PhysProof/Foundations/ComputableAnalysis/NeuralApproximation.lean) · [`BusyBeaver.lean`](PhysProof/Foundations/AlgorithmicInfo/BusyBeaver.lean) · [`NeuralVerification.lean`](PhysProof/Targets/NeuralVerification.lean) |

<details>
<summary><strong>Complete 38-Headline Graded Scope Ledger (<code>PP-0001</code>–<code>PP-0038</code>: 15 <code>whole</code> · 4 <code>clauses</code> · 1 <code>conditional_on</code> · 18 <code>toy_model</code>)</strong></summary>

Every row below is mechanically enforced at compile time in [`PhysProof/Validation/HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean) (`assert_headline_scope_count 38`) and [`PhysProof/Validation/TagRegistry.lean`](PhysProof/Validation/TagRegistry.lean):

*Read the Grade column as an honest progress meter: `whole` means the full theorem is proved with zero extra assumptions, `clauses` means a real sub-part is proved, `conditional_on` means the proof depends on named assumptions, and `toy_model` flags a simplified prototype of an open research problem.*

| Tag | Pillar | Lean Declaration | Grade | Custom Axioms | Scope Notes |
| :---: | :--- | :--- | :---: | :---: | :--- |
| `PP-0001` | `yang-mills` | `PhysProof.yang_mills_existence_and_mass_gap` | `toy_model` | `1` | Open Clay problem; restates hyps, arbitrary action |
| `PP-0002` | `yang-mills` | `PhysProof.yang_mills_existence_and_mass_gap_unconditional` | `toy_model` | `2` | Rests on `constructive_yang_mills_existence_axiom` |
| `PP-0003` | `yang-mills` | `PhysProof.yang_mills_3d_mass_gap_unconditional` | `toy_model` | `2` | 4D `WightmanTheory` from `trivialOSTheory` via axiom |
| `PP-0004` | `yang-mills` | `PhysProof.Constructive.yang_mills_continuum_limit_unconditional` | `toy_model` | `0` | Open problem; stand-in `∃ D, 0 < D` witness (`_G` unused) |
| `PP-0005` | `yang-mills` | `PhysProof.OS_reconstruction_unconditional` | `toy_model` | `0` | Free scalar witness (`_os` unused, no Schwinger link) |
| `PP-0006` | `yang-mills` | `PhysProof.stones_theorem_unconditional` | **`whole`** | **`0`** | **Full Stone (1932) unitary-group $U(t) = e^{itA}$ bijection** |
| `PP-0007` | `yang-mills` | `PhysProof.Constructive.transferMatrix_positive_unconditional` | `toy_model` | `1` | Bare-function square-root axiom; no $L^2$ adjoint yet |
| `PP-0008` | `yang-mills` | `PhysProof.cpt_theorem_unconditional` | `conditional_on` | `2` | Conditional on Wightman analyticity & antiunitary axioms |
| `PP-0009` | `gup` | `PhysProof.anomaly_cancels_su5` | **`whole`** | **`0`** | **Georgi–Glashow $SU(5)$ cubic anomaly $A(\bar{5})+A(10)=0$** |
| `PP-0010` | `gup` | `PhysProof.gravitational_anomaly_cancels` | **`whole`** | **`0`** | **SM chiral mixed gauge-gravitational $\mathrm{Tr}(Y)=0$** |
| `PP-0011` | `gup` | `PhysProof.grand_unified_proof_su5_unconditional` | `toy_model` | `2` | Combines $SU(5)$ algebra with YM mass-gap axiom stand-in |
| `PP-0012` | `gup` | `PhysProof.grand_unified_proof_spin10_unconditional` | `toy_model` | `2` | Baez–Huerta `Spin(10)` square + YM mass-gap axiom stand-in |
| `PP-0013` | `gup` | `PhysProof.mass_gap_universality_unconditional` | `toy_model` | `2` | $G$-independent index via YM axiom stand-in |
| `PP-0014` | `gup` | `PhysProof.grand_unified_bootstrap_unconditional` | `toy_model` | `2` | 4-conjunct synthesis with YM axiom & toy spectral gap |
| `PP-0015` | `bootstrap` | `PhysProof.it_from_bit` | `toy_model` | `0` | Wheeler thesis stand-in over `List Nat` finite spectrum |
| `PP-0016` | `bootstrap` | `PhysProof.kernel_simulable_by_bf` | `toy_model` | `0` | List-of-tags kernel simulated by minimal Brainfuck model |
| `PP-0017` | `bootstrap` | `PhysProof.gapDetectorUnary_correct` | `toy_model` | `0` | Unary BF program meets `Bool` `hasGap` spec on `List Nat` |
| `PP-0018` | `riemann` | `PhysProof.RiemannHypothesis.berryKeatingConjecture` | `toy_model` | `0` | Open conjecture; forward-inclusion hypothesis wrapper |
| `PP-0019` | `riemann` | `PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional` | `toy_model` | `0` | Diagonal forward model; no converse, no $H = xp$ |
| `PP-0020` | `awareness` | `PhysProof.Awareness.physproof_isAware` | `toy_model` | `0` | Legacy stub (`Unit` state); see concrete `PP-0117`–`PP-0118` |
| `PP-0021` | `awareness` | `PhysProof.Awareness.physproof_isAware_unconditional` | `toy_model` | `0` | Axiom-free legacy stub; superseded by `Rich.lean` |
| `PP-0022` | `qcu` | `PhysProof.CyclicUniverse.psi_periodic` | **`whole`** | **`0`** | **Exact state periodicity $T^* = 2\pi/\omega^*$ on commensurable spectra** |
| `PP-0023` | `qcu` | `PhysProof.CyclicUniverse.no_period_of_irrational` | **`whole`** | **`0`** | **Irrational energy ratios never exactly return (dense torus)** |
| `PP-0024` | `qcu` | `PhysProof.CyclicUniverse.SQB_periodic` | `clauses` | `0` | Proves $S_{\mathrm{QB}}(t+T^*)=S_{\mathrm{QB}}(t)$ (no minimum claim) |
| `PP-0025` | `qcu` | `PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe` | `clauses` | `0` | Proves $\psi, S_{\mathrm{QB}}$ $T^*$-periodic, $0<T^*$ |
| `PP-0026` | `qcu` | `PhysProof.CyclicUniverse.bb_window_nonempty` | `toy_model` | `0` | Bare numeral inequality $10^{10} < e^{10^{66}}$ |
| `PP-0027` | `bootstrap` | `PhysProof.LandauerSiliconBridge.whole_register_reeb_wolf_landauer_bound` | **`whole`** | **`0`** | **Whole-register 64-bit Reeb–Wolf bound over `LandauerTile`** |
| `PP-0028` | `bootstrap` | `PhysProof.InformationTheory.ItsCryptoBridge.otp_perfect_secrecy_key_min_expected_length` | **`whole`** | **`0`** | **Shannon secrecy-coding converse over `ItsCrypto.otpEncrypt`** |
| `PP-0029` | `bootstrap` | `PhysProof.BusyBeaverHardwareBridge.soc_umode_bitvec_horizon_and_watchdog_bound` | **`whole`** | **`0`** | **$B$-bit U-mode RTL recurrence $\le 2^B$ & reachability $< 2^B$** |
| `PP-0030` | `symplectic` | `PhysProof.Symplectic.stormerVerlet_contDiff_isSymplectic` | **`whole`** | **`0`** | **General $C^2$ separable Störmer–Verlet symplecticity** |
| `PP-0031` | `symplectic` | `PhysProof.Symplectic.yoshida4_contDiff_isSymplectic` | `clauses` | `0` | General $C^2$ symplecticity + $O(h^5)$ harmonic local error |
| `PP-0032` | `symplectic` | `PhysProof.Symplectic.verletHO_energy_bounded_all_time` | **`whole`** | **`0`** | **All-time shadow-Hamiltonian energy bound $\forall k \in \mathbb{N}$** |
| `PP-0033` | `symplectic` | `PhysProof.DiscreteMechanics.discrete_noether_telescoping` | **`whole`** | **`0`** | **Multi-DOF Discrete Noether momentum conservation** |
| `PP-0034` | `symplectic` | `PhysProof.NeuralControl.DuffingCert.duffing_neural_zoh_practical_stability` | **`whole`** | **`0`** | **Dissipative ZOH 2D Duffing Q4.11 ReLU MLP 592-cell practical stability** |
| `PP-0035` | `quantum-info` | `PhysProof.Validation.RawData.BellBridge.hensen2015_e4_bell_violation_bridge` | **`whole`** | **`0`** | **Hensen 2015 Fig. 4a Elkouss–Wehner & setting-conditional Ville CHSH bridge** |
| `PP-0036` | `symplectic` | `PhysProof.NeuralControl.SDPCrown.sdpCrown_ball_lb` | **`whole`** | **`0`** | **SDP-CROWN $\ell_2$-ball inter-neuron ReLU lower bound (`arXiv:2506.06665` Thm. 4.1)** |
| `PP-0037` | `quantum-info` | `PhysProof.Foundations.QuantumCrypto.authenticated_pa_composable_security` | `clauses` | `0` | 2-universal LHL + `wcMac61` auth in diagonal `MState` `TrDist`; no BB84 / $Q$-$H_{\min}$ |
| `PP-0038` | `analysis` | `PhysProof.Analysis.SpectralTheory.hilbertSchmidt_fredholm_alternative` | **`whole`** | **`0`** | **5-part Riesz–Fredholm alternative for Hilbert–Schmidt operators (Evans App. D)** |

</details>

<details>
<summary><strong>Live Axiom &amp; Frontier Quarantine Inventory (<code>79</code> Live Project · <code>0</code> Vendored · <code>44</code> Retired · <code>12</code> Protected Permanent-<code>sorry</code> Modules)</strong></summary>

Enforced by exact two-sided environment equality in [`LiveAxiomInventory.lean`](PhysProof/Axioms/LiveAxiomInventory.lean) and [`PermanentSorryRegistry.lean`](PhysProof/Validation/PermanentSorryRegistry.lean):

*Think of this as an audited accounting sheet of every unproved assumption still left in the library: the build breaks if even one unlisted assumption sneaks in, and retired assumptions are permanently locked so they can never be re-introduced.*

- **79 Live Project Axioms (`assert_live_axiom_inventory_matches_env`):**
  - **13 Mathlib / In-House Build-Queue Debt:** Wightman analyticity/reconstruction (`2`), Borchers–Haag–Kastler net & gap transfer (`2`), OS reconstruction with mass gap (`1`), transfer-matrix square root (`1`), Cubitt–Perez–Wolf spectral-gap encoding (`3`), constructive Yang–Mills existence (`1`), smooth Lie-algebra 1-/2-forms (`2`), and `Lean4LeanAdapter.uniq_through_adapter` (`1`).
  - **54 Frontier Research Placeholders:** Explicitly quarantined quantum-gravity / spinfoam / CDT / causal-set / holographic / Wheeler–DeWitt / Connes–Montgomery / Riemann Hypothesis placeholders (`activeFrontierResearchItems`, with `5` already retired to pure kernel).
  - **12 Unlisted Live Axioms:** Constructive QFT (`3`), `compact_simple_classification` (`1`), Gribov no global gauge (`1`), metatheory (`4`), foundations (`3`).
- **0 Vendored Axioms (`assert_vendored_axiom_inventory_matches_env` + `assert_vendored_elliptic_pde_zero_sorry`):** Sole legacy vendored axiom `sandwichedRenyiEntropy_DPI_ax` was formally discharged to pure kernel; `vendor/elliptic-pde/` is compile-time locked at `0` `sorry`s.
- **44 Permanently Locked Retired Axioms (`assert_axiom_retired` in [`RootGates.lean`](PhysProof/Validation/RootGates.lean)):** Including Stone's theorem, Nelson analytic vectors, spectral-measure off-spectrum vanishing, gauge-inverse continuity, Cameron–Martin, Bose/Fermi Fock algebra, strong subadditivity, Weyl perturbation, Cybenko/ReLU UAT, Killing form negative definiteness, `Spin(10)` spinor anomaly freedom, 2D Myrheim–Meyer, HaPPY AME(6,2), smooth Cauchy splitting, and `IsDefEq` metatheory axioms.
- **12 Protected Permanent-`sorry` Frontier Modules (`assert_permanent_sorry_registry_valid`):** Explicitly guarded open research frontiers (`Sun`, `AwarenessBridge`, `GaiaSimulation`, `ChiangTest`, `CompressionIntelligence`, `GlobalWorkspace`, `HonestGaps`, `LanguageOfThought`, `PvsNPCompiled`, `SheafOfSorries`, `TaoICM`, `TegmarkIPAM`) — `0` sorry-carrying definitions or opaques anywhere in the repository.

</details>

<details>
<summary><strong>Repository Directory Map (<code>1,667</code> Project + <code>94</code> Vendored Lean Modules)</strong></summary>

```text
PhysProof/
├── PhysProof.lean                    # Thin 3-line root entrypoint (imports RootGates -> All)
├── lean-toolchain                    # Pinned leanprover/lean4:v4.36.0
├── lakefile.toml / lake-manifest.json # Mathlib v4.36.0 + TauCeti v4.36.0 + PhysProofISA & PhysProofSoC
├── TRUST.md                          # Machine-paired trust surface & escape-hatch ratchet contract
├── formalization.yaml                # Schema-v0.4 formalization manifest (mathlib-initiative)
├── references.bib / citation_lock.json # 181 BibTeX refs & 360 Crossref/arXiv-locked citation entries
├── CITATION.cff / NOTICE.md          # Standardized citation & 337 third-party Apache-2.0 notices
├── LICENSES/third-party-manifest.json # Exact allowlist of 337 protected third-party Apache-2.0 files + vendored EllipticPDE
├── vendor/lean-quantuminfo/          # 53 vendored MIT modules (Timeroot/Lean-QuantumInfo, 0 axioms)
├── vendor/elliptic-pde/              # 41 vendored pure Apache-2.0 modules (alejandro-soto-franco/EllipticPDE A1c, 0 MIT / 0 sorry / 0 axioms)
└── PhysProof/
    ├── All.lean                      # Sorted deduplicated import barrel
    ├── Linter.lean                   # 6 custom @[env_linter] semantic honesty linters
    ├── Axioms/                       # 3 modules: LiveAxiomInventory, MathLibDebt, DegenerateStatements
    ├── Physics/                      # 448 modules: QFT (267), Quantum (122), CondensedMatter (16), GUT (15), Classical/Symplectic (14), Cosmology (12), ...
    ├── Foundations/                  # 296 modules: Complexity (70), QuantumDarwinism (39), Pregeometry (35), Metatheory (23), ItFromBit (22), Awareness (17), InfoTheory (14), ComputableAnalysis (12), InfoThermo (10), ProofEconomy (9), QuantumCrypto (4), ...
    ├── ThirdParty/DeepMind/          # 229 modules: ported Apache-2.0 PaperLib + 11 papers (Lean4Lean, Chaitin, BCH, AME(6,2), Cluster, KMS, DHR, π₃(SU(2)), ProcessTheory)
    ├── Analysis/                     # 186 modules: UnboundedOperator (60), ComplexAnalysis (27), ModularTheory (26), Measure (18), SpectralTheory (12), CoulombForm (10), HilbertSchmidt, ...
    ├── Validation/                   # 177 modules: RootGates, HeadlineScopeLedger, TagRegistry, PermanentSorryRegistry, Omnibus (262 pred / 95 refut / 62 bands), RawData, Particle/Cosmo/QG/QI/CM tests
    ├── Algebra/LieGroup/             # 105 modules: SU(n), Spin(10), SO connectivity, G₂, E₈ Geck compact construction, compact simple classification
    ├── Targets/                      # 115 modules: GridIsoperimetry, NeuralVerification, NeuralControl, TheoryCerts, YangMillsMassGap, GrandUnification, DigitalPhysicsBootstrap, ...
    ├── Geometry/                     # 60 modules: FiberBundle local triviality, connections, holonomy, curvature, Lorentzian smooth Cauchy splitting
    └── Util/, Combinatorics/, Mathlib/, Wheeler/, Topology/, CategoryTheory/, Computable/
```

</details>

---

## Build, Audit & Independent Verification

### 1. Don't Trust Our Build Logs — Verify Proofs Directly in Your Browser
Visit [**`https://physproof.thisness.us/#verify`**](https://physproof.thisness.us/#verify) (or press `V` anywhere on the observatory) to download deterministic `lean4export 3.1.0` NDJSON closures straight from R2 and independently typecheck them on your own CPU inside a Web Worker running unmodified upstream Rust [**`nanoda_lib 0.4.33`**](https://github.com/ammkrn/nanoda_lib) (`kernel.wasm`) — zero trust in Lean's C++ kernel or our CI logs required.

*You never have to take our server's word—or even Lean's own compiler's word—for a proof. Pressing `V` on the website downloads the raw step-by-step logic file and runs a completely separate open-source verifier right inside your browser tab, like having an independent accountant re-check every calculation on your own desk.*

- **56 curated closures live today:** **23** from `PhysProof` (Track 5A Symplectic, Track 5B Duffing / α-CROWN / SDP-CROWN Neural Control, Wave 2 Class A `TheoryCerts` `Mvw2Pilot` & `UvZPrimeLeptoquark`, `piso-audit` `PP-0161`, Track 3 Raw-Data Hensen 2015, `grid_exists_flip`, `it_from_bit_gap`, `digital_bootstrap`) alongside **33** ISA / OS / SoC RTL / constant-time closures from `physproof-system`.

### 2. Local / Cloud Lean 4 Build & Targeted Verification Gates

> **Resource note:** Building the full `1,761`-module corpus from scratch requires Mathlib precompiled `.olean` caches (`lake exe cache get`) and high RAM (`32 GB+` recommended for full `RootGates` linting across `63,777` declarations; targeted modules build rapidly once Mathlib cache is fetched).

*`lake` is Lean's build tool, and `.olean` files are pre-checked math libraries so your machine does not have to re-verify all of undergraduate mathematics from scratch. Checking the whole 1,761-file library at once takes a high-memory machine, while individual topic files compile in seconds.*

```bash
# Fetch precompiled Mathlib caches and build the complete PhysProof library + RootGates
lake exe cache get
lake build
```

To verify individual epistemic ledgers and gates directly:

```bash
lake build PhysProof.Validation.HeadlineScopeLedger     # 38 graded headlines + 4 negative #guard_msgs controls
lake build PhysProof.Validation.TagRegistry             # 99 PP-XXXX tags, 102 lit_refs, 27 0F5X witnesses
lake build PhysProof.Validation.PermanentSorryRegistry  # 12 protected permanent-sorry frontier modules
lake build PhysProof.Validation.Omnibus                 # 262 predictions, 95 refutations, 62 bands
lake build PhysProof.Validation.RootGates               # 8 root linters, 379 pure-kernel & 44 retired-axiom gates
lake build PhysProof.Physics.Classical.Symplectic.KernelClosures  # Zero-Mathlib Track 5A closures (<5s)
```

---

## Companion Ecosystem

*PhysProof's physics math works alongside four companion repositories that turn equations into verifiable hardware, synthesize new proof certificates, support quantum information theory, and stream everything live to your browser:*

- [**`physproof-system`**](https://github.com/mischa-thisness/physproof-system) *(MIT, Layers 1–4)* — Unified zero-Mathlib `Lean v4.36.0` 4-package diamond (`PhysProofISA` ← `{PhysProofOS, PhysProofSoC}` ← `PhysProofSystem` + isolated `os-aeneas/`): Stage-3 Sv39 microkernel, Charon+Aeneas & live `rustc 1.100.0` RV64GC translation validation, non-speculative 4-phase RTL core, physically `CE`-gated Secret Vault SRAM, `11/11` killed hardware mutants, `9/9` `yosys equiv`, and LibreLane **SKY130A** GDSII (`5,692` cells, `0` DRC / `0` LVS).
- [**`physproof-forge`**](https://github.com/mischa-thisness/physproof-forge) *(MIT, Layer 6.5)* — Zero-trust off-kernel Python/GPU workbench that searches for neural-control and physics certificates and enforces Gate-0 anti-Goodhart guards before anything can enter `PhysProof`.
- [**`physproof-live`**](https://github.com/mischa-thisness/physproof-live) *(MIT, Layers 5 & 7)* — Bare-metal single-URL observatory ([physproof.thisness.us](https://physproof.thisness.us)): 10 `#![no_std]` Rust→Wasm cores, 240Hz WebGPU dependency DAG, live Colab compile telemetry, `#os`/`#soc` interactive cockpits, and in-browser `nanoda_lib 0.4.33` kernel checker.
- [**`lean-quantum-info`**](https://github.com/mischa-thisness/lean-quantum-info) *(MIT)* — Standalone PhysProof compatibility fork of `Timeroot/Lean-QuantumInfo` with theorem/audit MCP tooling.
- *Archived predecessors:* [`physproof-soc`](https://github.com/mischa-thisness/physproof-soc) & [`lean-os`](https://github.com/mischa-thisness/lean-os) *(consolidated into `physproof-system`)* · [`physproof-site`](https://github.com/mischa-thisness/physproof-site) *(legacy Astro monograph)* · [`PhysProof-early`](https://github.com/mischa-thisness/PhysProof-early) *(1,062-session historical research archive)*.

---

## Licensing, Third-Party Attributions & Citation

- **Public Domain Dedication:** Original PhysProof source files are dedicated to the public domain under **[CC0 1.0 Universal](LICENSE)**.
  *Anyone can freely copy, study, remix, or build on original PhysProof files with zero licensing restrictions.*
- **Third-Party & Vendored Notices:** Builds on [Mathlib4](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti), [physproof-system](https://github.com/mischa-thisness/physproof-system) (MIT), a 53-module vendored closure of [Timeroot/Lean-QuantumInfo](https://github.com/Timeroot/Lean-QuantumInfo) (`vendor/lean-quantuminfo/`, MIT), and a 41-module zero-MIT/zero-sorry vendored slice of [alejandro-soto-franco/EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE) (`vendor/elliptic-pde/`, Apache-2.0). All **337** adapted Apache-2.0 files (`google-deepmind/formal-papers*`, `openai/math`, `AxiomMath/Stacks`, `mrdouglasny/bochner`, `PrimeNumberTheoremAnd`, and `Batteries`) are strictly isolated and enumerated in [NOTICE.md](NOTICE.md) and [LICENSES/third-party-manifest.json](LICENSES/third-party-manifest.json).
- **Release History & Machine Metadata:** [CHANGELOG.md](CHANGELOG.md) · [TRUST.md](TRUST.md) · [formalization.yaml](formalization.yaml) · [references.bib](references.bib) · [CITATION.cff](CITATION.cff).
- **Research, Council & Blueprint Archive:** [docs/README.md](docs/README.md) *(8 Executive Council decision records, 9 Deep Research dossiers & corpus surveys, and 5 architectural blueprints/execution plans)*.

### AI Authorship & Provenance
PhysProof is directed, architected, and audited by **Mischa** (`mischa-thisness`), with Lean 4 proofs, metaprogramming linters, and validation suites authored collaboratively with AI coding and reasoning models (Claude, Codex, Gemini) under strict compile-time epistemic gates. Every proof claim is checked by Lean `v4.36.0` (and exported closures independently checked by Rust `nanoda_lib 0.4.33`); no human peer review is claimed (`review.status: agent-reviewed` in [`formalization.yaml`](formalization.yaml)).

*Humans steer the design and guardrails while AI models help draft proofs; the authority never rests on trusting an AI's essay—it rests on the Lean and Rust proof checkers verifying every single logical step mechanically.*

### BibTeX

```bibtex
@software{physproof2026,
  author  = {Mischa},
  title   = {PhysProof: Machine-Checked Mathematical Physics, Quantum Information, and Computational Metatheory in Lean 4},
  year    = {2026},
  url     = {https://github.com/mischa-thisness/PhysProof},
  note    = {Live Observatory: https://physproof.thisness.us/}
}
```
