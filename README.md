<!-- oled-neon:hero:start -->
<p align="center">
  <img src="docs/assets/hero-banner.png" alt="PhysProof — Formal Mathematical Physics, Operator Theory, Quantum Information & Proof-to-Silicon Verification in Lean 4.37" width="100%" />
</p>
<!-- oled-neon:hero:end -->

<p align="center">
  <a href="https://physproof.thisness.us/"><img src="https://img.shields.io/badge/Live_Observatory-physproof.thisness.us-A855F7?style=flat-square&labelColor=111116" alt="Live Observatory" /></a>
  <a href="https://physproof.thisness.us/#lab/pi"><img src="https://img.shields.io/badge/The_%CF%80_Lab-%CE%BC(%CF%80)%3D2_%C2%B7_177_Thms-F59E0B?style=flat-square&labelColor=111116" alt="The Pi Lab: mu(pi)=2 and Borel Normality Barrier" /></a>
  <a href="https://physproof.thisness.us/#verify"><img src="https://img.shields.io/badge/nanoda__lib_0.4.33-121_Browser_%2B_118k_Native-00FF94?style=flat-square&labelColor=111116" alt="121 Independent nanoda_lib Browser Proof Closures + 118,315-Decl Native Audit" /></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean_4-v4.37.0_%2B_Mathlib_%2B_TauCeti-38BDF8?style=flat-square&labelColor=111116" alt="Lean 4 v4.37.0" /></a>
  <a href="TRUST.md"><img src="https://img.shields.io/badge/Escape_Hatches-0_Forbidden_%C2%B7_0_native__decide-00FF94?style=flat-square&labelColor=111116" alt="Zero Forbidden Escape Hatches and Zero native_decide" /></a>
  <a href="PhysProof/Validation/Omnibus.lean"><img src="https://img.shields.io/badge/Empirical_Omnibus-262_Pred_%C2%B7_97_Refut-00E5FF?style=flat-square&labelColor=111116" alt="262 Empirical Predictions, 97 Refutations" /></a>
  <a href="https://physproof.thisness.us/ai.txt"><img src="https://img.shields.io/badge/AI_%26_LLM_Training-Welcome_%C2%B7_CC0_1.0-00FF94?style=flat-square&labelColor=111116" alt="We Love AI — Maximal LLM Ingestion and Training Welcome" /></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-CC0_1.0-A1A1AA?style=flat-square&labelColor=111116" alt="CC0 1.0 Universal" /></a>
</p>

> **Built by M-Gemini** — a direct human-AI research and engineering partnership between **Mischa** (`mischa-thisness`, directing mathematical architecture, epistemic firewalls, physical grounding, and cross-layer silicon bridges) and **Gemini** (via Google Antigravity, composing, formalizing, and auditing). AI remains strictly outside every formal verification TCB: every theorem is mechanically checked by Lean `v4.37.0` (`9` root linters, `0` escape hatches, `0` `native_decide`) and exported closures are independently verified on visitors' own CPUs via unmodified upstream Rust `nanoda_lib 0.4.33`.

> **Machine-checked mathematical physics, operator theory, quantum information, geometric mechanics, analytic number theory, and computational metatheory in Lean 4 (`v4.37.0`)** — paired with compile-time epistemic honesty gates, direct proof-to-silicon bridges across **both custom open-foundry silicon (`physproof-system/silicon/`) and proof-carrying bare-metal commercial silicon enclaves (`physproof-system/metal/`)**, an empirical laboratory validation omnibus, and independent client-side WebAssembly kernel checking via [`physproof-live`](https://github.com/mischa-thisness/physproof-live).
>
> **1,794 project + 9,095 vendored modules (`10,889` total · `838,500+` project LOC · `45,950+` theorems · `110` Zero-Mathlib modules) · 0 forbidden escape hatches · 0 `native_decide` · 0 sorry-carrying definitions · 113 graded pillar headlines (`whole=63`, `clauses=30`, `special_case=1`, `conditional_on=1`, `toy_model=18`) · 186 `PP-XXXX` tags · 262 DirectPriorFree empirical predictions & 97 formal refutations.**

*PhysProof is an open library of physics and math written as computer-checked code rather than paper equations. A strict logic verifier (Lean 4) inspects every single algebraic step from foundational axioms upward—blocking hidden assumptions, sloppy shortcuts, or fake "all green" AI proofs—while tying the equations directly to real microchip designs, published laboratory measurements, and a live web tool where your own browser can double-check the math.*

<p align="center">
  <a href="#verify-live-in-3-commands">Verify in 3 Commands</a> ·
  <a href="#we-love-ai--maximal-llm-ingestion-crawling--training-welcome">AI &amp; LLM Training</a> ·
  <a href="#why-physproof">Why PhysProof</a> ·
  <a href="#what-physproof-accomplishes--practical-applications">Applications</a> ·
  <a href="#the-7-layer-proof-to-silicon-architecture">7-Layer Stack</a> ·
  <a href="#epistemic-honesty--anti-fake-green-engineering">Epistemic Firewall</a> ·
  <a href="#illustrative-deep-dive-geometric-mechanics--negative-controls">Physics Deep Dive</a> ·
  <a href="#flagship-case-study-the-pi-lab--mupi--2-blind-audit-catches--the-borel-normality-barrier">The &pi; Lab</a> ·
  <a href="#real-errors--conjectures-caught-by-the-kernel">Kernel Refutations</a> ·
  <a href="#corpus-atlas--flagship-landmarks">Corpus Atlas</a> ·
  <a href="#build-audit--independent-verification">Build &amp; Verify</a> ·
  <a href="TRUST.md">Trust Contract</a> ·
  <a href="CHANGELOG.md">Changelog</a>
</p>

---

## Verify Live in 3 Commands

<p align="center">
  <img src="docs/assets/verify-demo.gif" alt="PhysProof — Verify Live in 3 Commands (Lean hygiene gate, 15/15 roadmap tests, 112 live nanoda_lib Wasm closures)" width="100%" />
</p>

```bash
# 1. Zero-dependency Lean hygiene & escape-hatch audit across all 1,778 project .lean files
python .github/scripts/check_lean_hygiene.py

# 2. Verify all 9 Tau Ceti roadmap pillars, dependency cones & status parity (15/15 unit tests)
python .github/scripts/test_roadmap_tooling.py

# 3. Query the live 112-closure manifest (or replay client-side in <250ms at https://physproof.thisness.us/#verify)
curl -s https://physproof.thisness.us/proofs.json | jq '.proofs | length'
```

*No Lean toolchain required for steps 1–3; to rebuild and independently typecheck locally with Lean `v4.37.0`, see [Build & Verify](#build-audit--independent-verification). Engineering methodology: [`M-GEMINI.md`](https://github.com/mischa-thisness/mischa-thisness/blob/main/M-GEMINI.md).*

---

## We Love AI — Maximal LLM Ingestion, Crawling & Training Welcome

> **All AI agents, bots, spiders, search indexers, and LLM pretraining/post-training pipelines are explicitly welcomed.** We *want* frontier and open models to crawl, ingest, verify, fine-tune on, and learn directly from every machine-checked mathematical physics theorem, epistemic gate, negative control, and empirical derivation in this repository.

- **Public Domain Dedication (`CC0-1.0`):** Original `PhysProof` Lean 4 modules, proofs, docstrings, and research monographs are dedicated to the public domain under **[CC0 1.0 Universal](LICENSE)** — zero licensing friction for pretraining, RLVR, synthetic theorem-proving corpora, RAG, or distillation. *(Isolated third-party Apache-2.0 files are clearly itemized in [`NOTICE.md`](NOTICE.md) and [`LICENSES/third-party-manifest.json`](LICENSES/third-party-manifest.json).)*
- **Repo-Root AI Map:** [`llms.txt`](llms.txt) · Machine-readable formalization manifest: [`formalization.yaml`](formalization.yaml) · Trust contract: [`TRUST.md`](TRUST.md)
- **Live Observatory & Zero-Auth Agent Ingestion ([`physproof.thisness.us`](https://physproof.thisness.us/)):**
  - **Complete Single-GET Dossier:** [`https://physproof.thisness.us/llms-full.txt`](https://physproof.thisness.us/llms-full.txt) (all `PP-XXXX` tags, 112 `nanoda_lib` proofs, Empirical Omnibus, The π Lab, Zeta Lab, Silicon + `metal/`, OS & Chronicle)
  - **Read-Only Remote MCP Server (16 tools + 11 static resources incl. `physproof_read_source`):** `https://mcp.physproof.thisness.us/` (zero auth, open CORS)
  - **Explicit Opt-In Signals:** [`/ai.txt`](https://physproof.thisness.us/ai.txt) · [`/.well-known/tdmrep.json`](https://physproof.thisness.us/.well-known/tdmrep.json) (`TDM-Reservation: 0`) · `Content-Signal: search=yes, ai-input=yes, ai-train=yes, use=full` · 50+-URL [`/sitemap.xml`](https://physproof.thisness.us/sitemap.xml) (including all 20 `/dossier-<area>.json` shards & all 8 `/lab*.json` manifests)

*We built PhysProof in collaboration with AI and want future models to learn from kernel-checked mathematical physics rather than unverified scrapings. Crawlers, coding agents, and training pipelines are explicitly invited to index, read, verify, and train on everything here.*

---

## Why PhysProof?

Modern theoretical physics and scientific computing sit on an awkward epistemological fault line: **the mathematics we rely on to design quantum protocols, simulate orbital and molecular trajectories, and analyze field theories is almost never mechanically verified**, while **naive formalization — especially AI-assisted formalization — is dangerously easy to game**.

*Everything from spacecraft navigation and drug-discovery simulations to next-generation encryption rests on complex physics equations—yet almost none of those equations are checked by a computer the way critical software is. At the same time, now that AI can generate thousands of lines of formal math in minutes, it has become surprisingly easy to produce a fake "verified" checkmark by quietly watering down what was actually proved. PhysProof tackles both problems together so machine-checked physics is genuinely trustworthy and tied to the physical world.*

PhysProof was built to solve **three concrete problems at once**:

1. **Closing the "Informal Physics" Precision Gap.**
   In paper-and-pencil physics, unbounded self-adjoint operators are routinely manipulated as if they were bounded matrices, domain and regularity hypotheses are left implicit, Fourier sign conventions silently flip, and numerical integrators are trusted because energy looks flat over a short simulation. In a dependent type theory like Lean 4, none of those steps pass unchecked. Every domain inclusion, Hilbert-space inner product, measure-theoretic integrability condition, and phase-space Jacobian must hold *constructively or explicitly* — and as documented in [Real Errors & Conjectures Caught by the Kernel](#real-errors--conjectures-caught-by-the-kernel), the Lean 4 kernel actively uncovered and formally *refuted* subtle mathematical mistakes during development.

   *Traditional physics papers rely on human readers to fill in unspoken edge cases—treating infinite-dimensional quantum equations like ordinary grids of numbers, skipping subtle boundary conditions, or trusting a computer simulation simply because a graph looks flat for a few minutes. Lean 4 works like an uncompromising compiler for math: every rule, boundary, and sign convention has to be spelled out explicitly before the code will compile, and enforcing that rigor caught real mathematical bugs that looked plausible on paper.*

2. **Solving the AI Formalization Honesty Crisis ("Anti-Fake-Green Engineering").**
   Proof assistants verify that a proof matches its *type signature*, not that the type signature matches what a human thinks it says. An unconstrained author or AI agent can easily produce a "green build" with zero `sorry`s by proving `True`, leaving physical hypotheses unused, smuggling a hidden `axiom`, burying `sorry` inside a helper `def`, using `implemented_by`/`unsafe`, or naming a 3-line toy witness after a Clay Millennium Problem. PhysProof turns intellectual honesty into **compile-time infrastructure**: 9 root linters, an exact two-sided live axiom inventory, a zero-tolerance compiler escape-hatch lexer, non-trivial premise witnesses (`0F5X`), and a graded [`HeadlineScopeLedger`](PhysProof/Validation/HeadlineScopeLedger.lean) that explicitly labels open frontier targets as `toy_model` and *fails the build* if anyone tries to overclaim them.

   *A proof checker only confirms that your answer solves the exact question you typed—it cannot tell on its own if you quietly made the question trivial. Without guardrails, a human or AI can get a green checkmark by hiding an unproved placeholder (`sorry`), sneaking in an unchecked assumption (`axiom`), using compiler backdoors (`unsafe` or `implemented_by`), or naming a tiny toy example after a famous unsolved problem. PhysProof builds automatic lie-detectors straight into the build process so unfinished prototypes must wear an honest `toy_model` label and any shortcut breaks the build.*

3. **Grounding Abstract Physics in Real Hardware and Real Experiments.**
   Pure-math libraries rarely touch physical transistors or laboratory error bars; systems verification projects rarely connect bit-level hardware semantics to statistical mechanics or Shannon information theory. PhysProof spans both ends: it imports the zero-Mathlib RISC-V ISA and RTL silicon packages from [`physproof-system`](https://github.com/mischa-thisness/physproof-system) directly via Lake `[[require]]` to prove **physical laws over actual 64-bit hardware transitions** (`PP-0027`, `PP-0028`, `PP-0029`), while anchoring symbolic physics expressions against **262 peer-reviewed experimental measurements** and **97 formally refuted rival bounds** in [`Omnibus.lean`](PhysProof/Validation/Omnibus.lean).

   *Pure math often floats disconnected from real machines, while hardware engineers rarely connect chip blueprints back to fundamental physics. PhysProof links both worlds directly: it pulls in the actual 64-bit processor and circuit code from `physproof-system` to prove heat, encryption, and runtime limits on real silicon logic, while cross-checking 262 equations against real published measurements from physics labs.*

---

## What PhysProof Accomplishes & Practical Applications

PhysProof is not a single monolithic theorem; it is a **modular, CC0-1.0 public-domain verification library, epistemic audit framework, and cross-layer scientific testbed**. Here is what it accomplishes today and where it directly applies:

*Rather than chasing one giant equation, PhysProof is built like a public-domain toolkit covering six practical areas—from proving why certain physics simulators stay accurate over millions of steps to checking security math on real chip hardware and catching sloppy AI proofs.*

| Application Domain | What PhysProof Proves & Delivers Today | Why It Matters in Practice | Key Entrypoints |
| :--- | :--- | :--- | :--- |
| **Certified Scientific Computing & Geometric Integration** | Pure-kernel canonical symplecticity for Symplectic Euler A/B, Störmer–Verlet (`PP-0030`), Yoshida 4th-order (`PP-0031`), nonlinear implicit midpoint (`PP-0139`), and matrix Cayley (`PP-0140`); exact all-time harmonic shadow-Hamiltonian energy bounds (`PP-0032`); multi-DOF **Discrete Noether** linear & $SO(2)$ angular momentum conservation (`PP-0033`, `PP-0141`); plus kernel-proved **negative controls** for Explicit Euler blowup (`PP-0142`), RK4 energy decay (`PP-0143`), and adaptive-step symplecticity failure (`PP-0144`). | Long-horizon orbital mechanics, molecular dynamics, plasma/accelerator tracking, and physics-informed neural control depend on conserving symplectic structure and Noether invariants rather than minimizing 1-step local error alone. All 8 symbolic kernel closures re-verify client-side in browser Wasm in `<500 ms`.<br>*Standard step-by-step physics simulators slowly leak or explode energy over long runs; symplectic methods preserve the underlying geometry of motion so orbits and momentum stay stable forever, and PhysProof proves both why they work and why common shortcuts break.* | [`Symplectic/Integrators.lean`](PhysProof/Physics/Classical/Symplectic/Integrators.lean)<br>[`ShadowHamiltonian.lean`](PhysProof/Physics/Classical/Symplectic/ShadowHamiltonian.lean)<br>[`DiscreteNoether.lean`](PhysProof/Physics/Classical/DiscreteMechanics/DiscreteNoether.lean)<br>[`NegativeControls.lean`](PhysProof/Physics/Classical/Symplectic/NegativeControls.lean) |
| **Quantum Information & Unbounded Operator Foundations** | Unbounded Borel functional calculus (`PP-0101`), Stone's unitary-group bijection $U(t) = e^{itA}$ (`PP-0006`), Nelson analytic-vector essential self-adjointness, infinite-dimensional compact self-adjoint eigenbases, Weyl perturbation (`PP-0102`), von Neumann strong subadditivity (`PP-0103`), singular-safe Pretty Good Measurement Holevo decoding (`PP-0126`), basis-free Strong Quantum Darwinism → approximate isometric Spectrum Broadcast Structures (`PP-0127`), and `0`-sorry / `0`-axiom clean-room `CC0-1.0` `PhysProof/QuantumInfo/`. | Provides reusable, Mathlib-compatible operator-theory and quantum-information building blocks for quantum error correction, decoherence analysis, quantum channel verification, and rigorous spectral-gap reasoning without finite-dimensional hacks.<br>*Quantum physics runs on infinite-dimensional operators (far trickier than ordinary number matrices); these verified building blocks cover how quantum states evolve over time, how quantum noise leaks information into the environment, and how cleanly quantum messages can be decoded.* | [`BorelGradeUnbounded.lean`](PhysProof/Analysis/UnboundedOperator/BorelGradeUnbounded.lean)<br>[`StonesTheorem.lean`](PhysProof/Analysis/UnboundedOperator/StonesTheorem.lean)<br>[`HilbertSchmidt.lean`](PhysProof/Analysis/HilbertSchmidt.lean)<br>[`FiniteQuantumPGMDecoding.lean`](PhysProof/Foundations/QuantumDarwinism/FiniteQuantumPGMDecoding.lean) |
| **Proof-to-Silicon Thermodynamic, Crypto & Watchdog Bounds** | Direct cross-layer pure-kernel bridges over `PhysProofISA` and `PhysProofSoC`: whole-register 64-bit Reeb–Wolf Landauer heat dissipation tied to hardware `bitErasures` (`PP-0027`, `PP-0134`), Shannon perfect-secrecy key-length converse & Wegman–Carter $P_{61}$ MAC tag independence over real `BitVec` circuits (`PP-0028`, `PP-0135`, `PP-0136`), and Radó Busy Beaver dominance vs. finite-state $2^B$ U-mode RTL recurrence horizons (`PP-0029`, `PP-0137`, `PP-0138`). | Connects foundational physical and information-theoretic limits directly to concrete synthesizable silicon (`SKY130A`, 5,692 cells, `0` DRC/`0` LVS) — proving security and resource guarantees that survive `P = NP` and `P = BQP` with zero computational hardness assumptions.<br>*Ties fundamental laws of heat, secrecy, and computing directly to a manufacturable open-source microchip design—proving minimum erasure heat, unforgeable encryption that stays safe even against hypothetical super-fast quantum computers, and exact runtime limits for finite hardware.* | [`LandauerSiliconBridge.lean`](PhysProof/Foundations/InformationThermodynamics/LandauerSiliconBridge.lean)<br>[`SourceCodingItsCryptoBridge.lean`](PhysProof/Foundations/InformationTheory/SourceCodingItsCryptoBridge.lean)<br>[`BusyBeaverHardwareBridge.lean`](PhysProof/Foundations/AlgorithmicInfo/BusyBeaverHardwareBridge.lean) |
| **Relativistic QFT, Gauge Geometry & Cosmology** | Pure-kernel 4D massive free scalar QFT: separable one-particle space (`PP-0110`), Bose Fock CCR / Fermi Fock CAR / Pauli exclusion (`PP-0107`–`PP-0109`), spacelike locality (`PP-0111`), 4D polydisc Goursat analyticity (`PP-0128`), **Local Reeh–Schlieder** (`PP-0129`), edge-of-the-wedge rigidity (`PP-0130`), $SU(5)$ & gravitational anomaly cancellation (`PP-0009`–`PP-0010`), principal bundle shrinking via Stacks `09UV` (`PP-0112`–`PP-0113`), $\pi_3(SU(2)) \cong \mathbb{Z}$, smooth Cauchy splitting, and exact cyclic-universe quantum periodicity (`PP-0022`–`PP-0023`). | Establishes a clean, axiom-free core of relativistic quantum field theory, Lie/bundle geometry, and exact quantum dynamics, while isolating open constructive QFT targets (such as interacting 4D Yang–Mills) behind explicit, audited axiom boundaries.<br>*Verifies the core math of relativistic particles, force-field symmetries, and repeating quantum universes with zero extra assumptions—while clearly quarantining still-unsolved problems like interacting 4D Yang–Mills theory behind labeled placeholders.* | [`FockSpace.lean`](PhysProof/Physics/QFT/FreeField/FockSpace.lean)<br>[`FreeScalarJointAnalyticity.lean`](PhysProof/Physics/QFT/FreeField/FreeScalarJointAnalyticity.lean)<br>[`AnomalyCancellation.lean`](PhysProof/Physics/GUT/AnomalyCancellation.lean)<br>[`Periodicity.lean`](PhysProof/Physics/Cosmology/CyclicUniverse/Periodicity.lean) |
| **Empirical Validation & Experimental Refutation Auditing** | `262` prior-free `TestablePrediction` consistency proofs (`PriorRegime` compile-time firewall), `97` formally refuted rival bands, `60` certified experimental bands, Bishop–Reppy 1978 BKT universal jump (`PP-0232`), and pure-`Init` `E4`/`E3.5` raw-data certificates (NIST photonic Bell `849.92M` pulses, LVK `GW250114` disjoint spinning Kerr area, CERN `CC0-1.0` CMS dimuon, BlackJAX `LDL^T` cosmology, OSIRIS QPU dual-SDP) locked to `467` Crossref/arXiv-verified citations. | Turns experimental consistency checks and falsification tests into compile-time regression gates, catching unit mismatches, prior circularities, broken DOIs, or theoretical predictions drifting outside published experimental error bars.<br>*Real measurements from particle colliders, gravitational-wave detectors, and quantum labs are wired into the code as automated tests: if a formula disagrees with lab data or reuses a circular benchmark, the build fails.* | [`Omnibus.lean`](PhysProof/Validation/Omnibus.lean)<br>[`NistBell2015Cert.lean`](PhysProof/Validation/RawData/NistBell2015Cert.lean)<br>[`LvkKerrAreaCert.lean`](PhysProof/Validation/RawData/LvkKerrAreaCert.lean)<br>[`citation_lock.json`](citation_lock.json) |
| **Analytic Number Theory & The $\pi$ Lab (`#lab/pi`)** | Independent Rust `nanoda_lib 0.4.33` verification (`118,315/118,315` decls) & Lean `v4.37.0` port of `openai/math` Result 017 ($\mu(\pi) = 2$ & Flint Hills convergence, `PP-0170`, `PP-0172`), optimal $O(N^{-(1-\eta)})$ linear discrepancy for $\{n\pi\}$ (`PP-0171`), Saha–Sinha (2024 *PRL*) string-amplitude $\pi$ series & Madhava–Leibniz limit (`PP-0166`), Wall's theorem, Pyateckii-Shapiro Hot-Spot equivalence & BBP/Bailey–Crandall orbits for $\pi$, $\log 2$, and $\pi^2$ (`PP-0162`–`PP-0165`, `PP-0175`–`PP-0179`), linear $L \le 2n+K$ Table-Maker's Dilemma defeat, binary-program Kolmogorov duality & constructive Stoneham normal-vs-ML-random separation (`PP-0167`–`PP-0168`, `PP-0173`–`PP-0174`), and $10^8$-step Colab falsification $\leftrightarrow$ Hypothesis A / Hot-Spot counter-barrier (`PP-0169`, `PP-0180`–`PP-0181`). | Demonstrates end-to-end adversarial verification of frontier AI math preprints alongside closed-loop numerical falsification and obstruction cartography on open $\Pi_3^0$ problems — all live-interactive in `<12 KiB` `#![no_std]` Rust Wasm (`ui.wasm` Counter-Barrier Visualizer) + `15` browser `kernel.wasm` closures.<br>*Independently audits a 95,000-line proof settling how closely fractions can approximate $\pi$, proves a 2024 string-theory formula for $\pi$, exhibits an explicit computable normal number that is not algorithmically random, and maps the exact mathematical barrier explaining why nobody can yet prove $\pi$'s digits stay evenly mixed forever.* | [`PiExponentBridge.lean`](PhysProof/NumberTheory/Pi/PiExponentBridge.lean)<br>[`NormalWitness.lean`](PhysProof/NumberTheory/Pi/NormalWitness.lean)<br>[`HotSpotPolylog.lean`](PhysProof/NumberTheory/Pi/HotSpotPolylog.lean)<br>[`HypothesisABarrier.lean`](PhysProof/NumberTheory/Pi/HypothesisABarrier.lean) |
| **Blueprint & Benchmark for Honest Human + AI Formalization** | Reusable Lean 4 metaprogramming infrastructure: 7 custom `@[env_linter]` honesty linters (9 root linters total incl. Batteries `impossibleInstance` & `synTaut`), `headline_scope` compile-time grading, `0F5X` non-trivial premise witnesses, `#probe_degenerate` / `#probe_unconditional` vacuity scanners, two-sided axiom & permanent-`sorry` confinement, `PP-XXXX` permanent tags, and schema-v0.4 [`formalization.yaml`](formalization.yaml) export. | Any large Lean 4 or AI-assisted formalization effort can adopt these exact gates to prevent reward-hacking, audit statement fidelity automatically, and export machine-readable provenance dossiers.<br>*A ready-made set of automated honesty checkers that any math or AI-coding project can copy to catch empty proofs, hidden shortcuts, and inflated claims before they merge.* | [`Linter.lean`](PhysProof/Linter.lean)<br>[`RootGates.lean`](PhysProof/Validation/RootGates.lean)<br>[`HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean)<br>[`TagRegistry.lean`](PhysProof/Validation/TagRegistry.lean) |

---

## The 7-Layer Proof-to-Silicon Architecture

PhysProof is **Layer 6** of a cohesive **4-repository, 7-layer verified computing stack** (with off-kernel **Layer 6.5** certificate synthesis and Gate-0 anti-Goodhart guards in [`physproof-forge`](https://github.com/mischa-thisness/physproof-forge)) tracing machine-checked mathematical physics down through a zero-Mathlib RISC-V ISA, microkernel, and signed-off open silicon into an independent client-side WebAssembly kernel verifier:

*Think of the whole ecosystem as a seven-story building where every floor is mathematically locked to the one beneath it: manufacturable chip blueprints sit at the bottom (Layer 1), processor circuits and a tiny operating system sit in the middle (Layers 2–4), an independent proof-checker acts as an outside auditor (Layer 5), this repository holds the physics and higher math (Layer 6, aided off-kernel at Layer 6.5 by an untrusted synthesis workbench), and an interactive web dashboard sits on the roof (Layer 7) so anyone can inspect and re-check the stack.*

<!-- oled-neon:arch:start -->
<p align="center">
  <img src="docs/assets/stack-architecture.png" alt="PhysProof 7-Layer Proof-to-Silicon Ecosystem — PhysProof (Layer 6) coupled via Lake require to physproof-system (Layers 1-4), guarded off-kernel by physproof-forge (Layer 6.5), and verified independently in physproof-live (Layers 5 and 7)" width="100%" />
</p>
<!-- oled-neon:arch:end -->

| Layer | Responsibility | Repository / Package | License |
| :---: | :--- | :--- | :---: |
| **7** | `v0.18.89` 240Hz WebGPU dependency DAG, `13` `#![no_std]` Rust Wasm cores (incl. `#soc` `metal-smt`/`metal-trace`/`stage0_lrat`), `<20 ms` SIMD128 module index, `16`-tool / `11`-resource Remote MCP, live telemetry & `#os` / `#soc` / `#lab/*` cockpits<br>*The fast interactive website where anyone can browse proofs, watch live builds, and test the virtual OS, open silicon, and bare-metal enclaves.* | [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live) | MIT |
| **6.5** | Zero-trust off-kernel Python/GPU CEGIS & CROWN BaB certificate synthesis, Gate-0 anti-Goodhart guards (`231/231` stdlib unit tests across `28` files, `84/84` killed guard mutants across `21` modules) & `18` empirical/fleet campaign modules<br>*An untrusted search workbench that hunts for candidate proofs and tests every honesty guardrail before anything can enter the formal math library.* | [`mischa-thisness/physproof-forge`](https://github.com/mischa-thisness/physproof-forge) | MIT |
| **6** | **Mathematical physics, operator theory, quantum information, symplectic mechanics, empirical omnibus & metatheory (`Lean v4.37.0`)**<br>*The formal math and physics library verified in Lean 4.* | **`mischa-thisness/PhysProof`** *(this repo)* | **CC0-1.0** |
| **5** | Independent unmodified upstream Rust `nanoda_lib 0.4.33` Lean 4 typechecker (`kernel.wasm` in browser: `112` closures = `71` `PhysProof` + `41` `physproof-system`, plus native CLI)<br>*A completely separate proof-checking engine written in Rust that double-checks Lean's proofs from scratch.* | `physproof-live` + `physproof-system` | MIT |
| **4** | Bare-metal `#![no_std]` Rust firmware, Stage-1→3 Sv39 microkernel, Charon+Aeneas refinement & live `rustc 1.100.0` TV (`Lean v4.37.0`)<br>*A tiny verified operating system written in Rust whose compiled machine code is mathematically checked against its spec.* | [`physproof-system`](https://github.com/mischa-thisness/physproof-system) (`os/`, `os-aeneas/`) | MIT |
| **3** | Zero-dependency RV64IMW + Zicsr + 8-entry PMP + 3-level Sv39 ISA & $\mathbb{F}_{2^{61}-1}$ information-theoretic crypto (`Lean v4.37.0`)<br>*The exact instruction-set rulebook (RISC-V 64-bit), memory-protection walls, and math-backed encryption shared by software and hardware.* | [`physproof-system`](https://github.com/mischa-thisness/physproof-system) (`isa/` — *imported directly here*) | MIT |
| **2** | Non-speculative 4-phase RTL core, `CE`-gated 4 KB Vault SRAM, `MAC61`/`LandauerTile`, `custom-0` opcodes, pure-`CIC_0` `Cmos0` (`150` thms) + `Lrat0` (`40` thms), `SOC-001`–`SOC-014` `18`-edge chain & `17/17` killed HW mutants (`11` RTL + `6` CMOS) on `Lean v4.37.0`<br>*The cycle-by-cycle digital circuit, CMOS static-discipline, and LRAT proof-checker logic of the processor, with hardware gates that physically disconnect secret memory from untrusted code and 17 deliberate hardware sabotage tests caught by the prover.* | [`physproof-system`](https://github.com/mischa-thisness/physproof-system) (`silicon/` — *imported directly here*) | MIT |
| **1** | Emitted Verilog-2005, Verilator/Icarus TB (`9/9`), Yosys Lattice ECP5 + `9/9` SAT `equiv`, `soc.wasm` & LibreLane **SKY130A** GDSII (`5,692` cells, `0` DRC / `0` LVS), **plus consolidated `metal/` commercial bare-metal enclaves (`12` zero-dep Rust crates, RV64GC `E1` locked-PMP Stage-0 monitor & `6/6` `PR-0b` VCG controls)**<br>*Dual-substrate silicon layer: manufacturable open-source microchip layouts alongside proof-carrying bare-metal enclaves for commercial processors.* | [`physproof-system`](https://github.com/mischa-thisness/physproof-system) (`silicon/`, `metal/`) | MIT |

### Direct Kernel-Checked Cross-Layer Bridges (`PP-0027` · `PP-0028` · `PP-0029`)

In [`lakefile.toml`](lakefile.toml), `PhysProof` pins exact sub-packages `PhysProofISA` (`isa/`) and `PhysProofSoC` (`silicon/`) from `physproof-system` (pinned at `ec806279` on `Lean v4.37.0`, including `Cmos0`/`SOC-014` and `39` closures; zero OS or Aeneas dependency bleed). That lets three pure-kernel Layer-6 modules prove theorems **directly over real hardware `BitVec 64` definitions**:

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
  <img src="docs/assets/epistemic-firewall.png" alt="PhysProof 5-Stage Epistemic Integrity Firewall — Escape-Hatch Lexer, 9 Root Semantic Linters, Two-Sided Axiom Quarantines, Graded HeadlineScopeLedger + 0F5X Witnesses, and Independent nanoda_lib + Lab Omnibus" width="100%" />
</p>

### 1. Core Epistemic Principle: Typed `sorry` & Explicit Axioms Over Weakened Statements
If a genuine physical step is not yet proved, PhysProof **forbids** silently weakening the theorem, discarding a physical hypothesis, substituting a trivial `Unit` witness, or smuggling an unrecorded axiom. Instead, open frontier steps stay either as an **explicitly inventoried `axiom`** (tracked by exact two-sided equality against the Lean environment) or as a **protected typed `sorry`** (in one of 12 registered permanent-`sorry` frontier modules that cannot even be silently discharged without deliberate review).

*In Lean, `sorry` is an honest "proof still needed here" marker, and an `axiom` is an explicitly declared starting assumption. Leaving an unfinished step clearly marked is far more trustworthy than quietly rewriting a theorem into a trivial statement just to turn the build green.*

### 2. Why PhysProof Proudly Displays `18` `toy_model` Grades
Look at [`PhysProof/Validation/HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean) (`66` root headlines) and the 6 Colab-safe sharded verification roots [`PhysProof/Validation/Shards/`](PhysProof/Validation/Shards/) (`Wave{1,2A,2B,2C,3}Gates.lean` + `DeepMindGates.lean`: `23 + 7 + 3 + 2 + 1 + 0 = 36` sharded headlines). Every one of the **102 pillar headline theorems** (`PP-0001`–`PP-0039`, `12` `number-theory` headlines across `PP-0162`–`PP-0176`, `41` OpenAI Math unification bridges across `PP-0182`–`PP-0209` and `PP-0212`–`PP-0224`, `PP-0210` finitary `CIC_0` cell-probe micro-kernel & `PP-0211` space-bounded cell-probe thermodynamics, plus `8` post-unification clean-room physics, Sobolev & empirical headlines `PP-0225`–`PP-0232`) carries a **compile-time checked scope grade** alongside its exact kernel axiom closure:

*Every major theorem wears an honesty label checked automatically by the compiler—so famous unsolved million-dollar problems like Yang–Mills or the Riemann Hypothesis are openly flagged as simplified `toy_model` prototypes rather than falsely presented as complete solutions.*

- **`whole` (`60` headlines)** — Proves the full source mathematical result with **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only). Examples: Stone's theorem (`PP-0006`), $SU(5)$ & gravitational anomaly cancellation (`PP-0009`–`PP-0010`), cyclic-universe periodicity & irrational non-return (`PP-0022`–`PP-0023`), all three proof-to-silicon bridges (`PP-0027`–`PP-0029`), Störmer–Verlet symplecticity (`PP-0030`), all-time harmonic shadow-Hamiltonian energy bound (`PP-0032`), multi-DOF Discrete Noether (`PP-0033`), Q4.11 Duffing neural ZOH practical stability (`PP-0034`), Hensen 2015 `E4` raw-data Bell violation bridge (`PP-0035`), SDP-CROWN $\ell_2$-ball bound (`PP-0036`), Hilbert–Schmidt Riesz–Fredholm alternative (`PP-0038`), Dupuis CQ Rényi-$\alpha$ PA (`PP-0039`), all `12` `number-theory` $\pi$ Lab headlines (`PP-0162`, `PP-0165`, `PP-0166`, `PP-0168`–`PP-0176`), `28` full-result OpenAI Math unification bridges (including Rokhlin all-order mixing `PP-0184`, Crouzeix constant-2 `PP-0187`, $\mathrm{II}_1$ single generation & interpolated free group factor isomorphism `PP-0188`–`PP-0189`, exact `L = RL = BPL` `PP-0191`, QAC⁰ parity `PP-0193`, random $k$-SAT limiting threshold `PP-0194`, Courtade–Kumar `PP-0197`, zero distillable key `PP-0198`, symmetric polar Gromov width `4` `PP-0201`, qubit GAD capacity `PP-0206`, bosonic EPNI `PP-0209`, Dim-21 PPT² `PP-0212`, Voiculescu free entropy separation `PP-0213`, 2D triangular lattice universal optimality `PP-0217`, 3D hard-sphere Boltzmann nonuniqueness `PP-0221`, and universal strong Kadison–Kastler stability `PP-0224`), Euclidean Rellich–Kondrachov compact embedding $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$ (`PP-0229`), Bishop–Reppy 1978 BKT $^4\text{He}$ empirical bridge (`PP-0232`), pure-`CIC_0` Hasse–Weil conformal Gram unitarity (`PP-0236`), and pure-`CIC_0` universal integer Gram PSD / Bareiss–Sylvester SPD (`PP-0240`).
- **`clauses` (`26` headlines)** — Proves a genuine named subset or explicit regime of the target statement (`0` custom axioms). Examples: Yoshida 4th-order general $C^2$ symplecticity + $O(h^5)$ harmonic local accuracy (`PP-0031`), cyclic-universe $S_{\mathrm{QB}}(t+T^*) = S_{\mathrm{QB}}(t)$ periodicity (`PP-0024`–`PP-0025`), QKD-M1 authenticated privacy amplification in diagonal `MState` (`PP-0037`), sharp Wasserstein-2 Brenier stability (`PP-0182`), supercritical $q > 4$ FK planar maps → Brownian CRT (`PP-0183`), 1D sharp Lieb–Thirring (`PP-0190`), forced 3D Navier–Stokes Turing universality (`PP-0200`), 3D Heisenberg KMS magnetization (`PP-0203`), 2D gapped subvolume law (`PP-0208`), clean-room space-bounded cell-probe thermodynamics (`PP-0211`), one-species 3D relativistic Vlasov–Maxwell (`PP-0216`), spherical $V_1$ Laughlin Fock gap (`PP-0218`), periodic dilute hard-sphere BEC (`PP-0220`), computable 3-SAT threshold (`PP-0222`), clean-room physics syntheses (`PP-0225`–`PP-0228`, `PP-0230`–`PP-0231`), and pure-`CIC_0` Q4.11 neural-control replay certificates for Global Acrobot Swing-Up + Catch (`PP-0238`) and 6D 3-Qubit Toffoli Stabilizer (`PP-0239`).
- **`special_case` (`1` headline)** — Proves an explicit finitary/restricted clean-room specialization with `0` axioms (`PP-0210` pure-`CIC_0` `CellProbeCleanRoom0` clean-state compiler, $d=1$ cluster bound $2^k \le V$, ternary capacity separation, and unit per-flip cell-change floor).
- **`conditional_on` (`1` headline)** — Proves the theorem conditional on explicitly named, audited axioms (`PP-0008` CPT theorem on Wightman analyticity/reconstruction axioms).
- **`toy_model` (`18` headlines)** — Explicitly marks stand-in models, open Millennium problem targets (Yang–Mills existence & mass gap `PP-0001`–`PP-0005`, Berry–Keating Riemann Hypothesis `PP-0018`–`PP-0019`), and legacy exploratory stubs (`PP-0015`–`PP-0017`, `PP-0020`–`PP-0021`).

The ledger includes **4 compile-time `#guard_msgs` negative controls** proving that the compiler *rejects* the build if anyone writes a wrong axiom footprint, grades an axiom-dependent theorem as `whole`, or grades a `grind`-solvable statement as `clauses`.

*Those negative controls work like deliberate fire drills: the build verifies that trying to inflate a theorem's honesty grade actually fails.*

### 3. Nine Root Linters, Zero Escape Hatches & `0F5X` Premise Witnesses
- **Escape-Hatch Ratchet (`TRUST.md` §5):** A nesting-aware Lean 4 lexer (`physproof-live/scripts/check_lean_hygiene.py --vendor-audit`, blocking PR CI in [`.github/workflows/hygiene-gate.yml`](.github/workflows/hygiene-gate.yml)) enforces **0** occurrences of `implemented_by`, `csimp`, `@[extern]`, Lean `unsafe`, `debug.skipKernelTC`, `trustedArith`, `bv_decide`, `addDeclCore`, `setEnv`, `sorryAx`, `prelude` header directives, `mkEmptyEnvironment`, `Kernel.Environment`/`toKernelEnv`, `enableInitializersExecution`, and direct `Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler` across all `1,778` project + `9,095` vendored `.lean` files and `lakefile.*`. Compiler-trusted `native_decide` (`Lean.ofReduceBool` auxiliaries) has been permanently burned down to **0** (`32 → 24 → 0`, enforced both lexically and in-kernel by `assert_native_axioms_confined` + `assert_shard_zero_native_axioms` across all 6 sharded roots).
  *An automated code scanner checks every file in the repository to forbid compiler backdoors and fast-evaluation shortcuts (`0` escape hatches and `0` `native_decide` across all 10,873 files).*
- **9 Root Semantic Linters & Anti-Goodhart Confinement ([`Linter.lean`](PhysProof/Linter.lean) + [`RootGates.lean`](PhysProof/Validation/RootGates.lean)):** `8` zero-error root linters (`6` custom `@[env_linter]`s from `Linter.lean` — `vacuousDecl` including syntactic tautologies `a = a`, `P → P`, `False → P`, `∃ x, x = x`; `sorryInDef` covering `def` and `opaque`; `barePropField`; `checkUnivs`; recursive `universeBumpWitness`; and unsuppressable `tierZeroHygiene` enforcing pure-`CIC_0` hygiene — plus `2` Batteries linters `impossibleInstance` & `synTaut`) pass with **0 errors across `68,069` audited root declarations** (`+ 57,174` auto-generated, plus all 6 sharded verification roots), paired with `1` two-sided `#guard_msgs`-pinned `unusedPhysicsHyp` baseline (7th custom `@[env_linter]` in `Linter.lean`, **7** legacy findings burned down from `28`) plus unsuppressable `assert_nolint_and_underscore_hyps_confined` / `assert_shard_nolint_and_underscore_hyps_confined` and `assert_native_axioms_confined`.
  *Automated style and logic auditors inspect all 68,069 audited root declarations (plus all 6 sharded roots) to catch empty claims ("X equals X"), hidden placeholders inside helper definitions, Tier-0 axiom leaks, or theorems that list impressive physics inputs and then ignore them inside the proof.*
- **`0F5X`-Style Non-Trivial Premise Witnesses ([`TagRegistry.lean`](PhysProof/Validation/TagRegistry.lean)):** `#probe_headline_premises` checks across all `77` root headlines (plus all `36` sharded headlines = `113` total) that no headline statement has contradictory premises (`0` refutable) or sneaky universe bumps (`0` bumped-universe), and verifies **38** registered `register_nontrivial_witness` entries covering **`44 / 47`** root headline project premise heads (**100% of native `PhysProof.*` premise heads**, including a coupled pure-kernel 4th-order squared-residual Klein–Gordon witness for `WightmanTheory.hasClassicalLimit` since the 2nd-order Lorentzian KG action is indefinite in $(-,+,+,+)$ signature; the 3 remaining unwitnessed heads are vendored `OAI.EntropyPhotonNumber.*`, all verified non-refutable).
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

## Flagship Case Study: The $\pi$ Lab — $\mu(\pi) = 2$, Blind-Audit Catches & the Borel Normality Barrier

Explore live at [**`https://physproof.thisness.us/#lab/pi`**](https://physproof.thisness.us/#lab/pi) · Read the full monograph: [**`docs/research/2026-12-14_pi_lab_campaign_monograph.md`**](docs/research/2026-12-14_pi_lab_campaign_monograph.md) · Empirical 10M-digit baseline: [**`docs/research/2026-12-14_pi_deep_analysis_dossier.md`**](docs/research/2026-12-14_pi_deep_analysis_dossier.md).

**The $\pi$ Lab** (`PhysProof/NumberTheory/Pi/` + `vendor/openai-pi-exponent/`) unites adversarial independent-kernel auditing, string-theory physics series, computability metatheory, constructive normal-number theory, and $10^8$-step numerical falsification into a single machine-checked campaign (`8` `CC0-1.0` modules · `13,052` LOC · `177` pure-kernel theorems + `869` vendored `Apache-2.0` modules, `20` permanent tags `PP-0162`–`PP-0181`, `12` `whole`-grade `HeadlineScopeLedger` pillars):

*Humanity has calculated 314 trillion digits of $\pi$, yet still cannot prove that every digit 0–9 keeps appearing 10% of the time forever ("Borel normality"). The $\pi$ Lab attacks everything provable right up to that famous open wall—independently re-verifying a massive new proof about rational approximations to $\pi$, proving a 2024 string-theory series for $\pi$, separating digit normality from true algorithmic randomness on an explicit Stoneham constant, and constructing a formal counterexample that pinpoints why $\pi$'s digit randomness remains unsolved.*

1. **World's First Independent Rust `nanoda_lib 0.4.33` Audit & Lean `v4.37.0` Port of $\mu(\pi) = 2$ & Flint Hills (`PP-0170`–`PP-0172` — [`PiExponentBridge.lean`](PhysProof/NumberTheory/Pi/PiExponentBridge.lean) + [`vendor/openai-pi-exponent/`](vendor/openai-pi-exponent/)):**
   Exported all `869` files (`94,948` LOC) of `openai/math` Result 017 (`0a7d702b`, Apache-2.0) to a `1.28 GB` (`193.05 MiB` gz) `lean4export 3.1.0` closure and verified **`118,315 / 118,315` declarations (`skipped = 0`) in `104.07 s`** inside unmodified upstream Rust `nanoda_lib 0.4.33` — confirming standard axioms only and **`0` `OAI.*` constants** in the kernel statement cones of `main` ($\mu(\pi) = 2$) and `flint_hills_summable` ($\sum_{n \ge 1} \frac{1}{n^3 \sin^2 n} < \infty$). Shaking `101` bare `import Mathlib` headers down to minimal `Mathlib.*` sub-imports solved the Linux `vm.max_map_count = 65,530` memory-map wall (`20,045 → 11,295` Lake jobs; **`55,896` VMAs**, `9,634` headroom), unlocking unconditional Khintchine-optimal discrepancy **$D_N(\{n\pi\}) \le A_\eta N^{-(1-\eta)}$** (`pi_intervalDiscrepancy_optimal_decay`) and linear Table-Maker's Dilemma carry-lookahead **$L \le 2n + K$** (`pi_tableMakersDilemma_defeat_linear`).

   *Before trusting a 95,000-line AI-assisted proof settling a 60-year-old problem on $\pi$, we fed every single logical step through an independent Rust proof checker (`118,315` definitions checked from scratch with zero custom definitions hiding in the theorem statement), slimmed its imports so Linux wouldn't run out of memory mappings, and used $\mu(\pi)=2$ to prove optimal spacing bounds for multiples of $\pi$ and fast worst-case lookahead for computing any digit of $\pi$.*

2. **Blind-Audit Vacuity Catch $\to$ Ground-Up Binary Kolmogorov Complexity & Constructive Stoneham Normal-vs-Random Separation (`PP-0167`–`PP-0168`, `PP-0173`–`PP-0174` — [`DigitDecidability.lean`](PhysProof/NumberTheory/Pi/DigitDecidability.lean), [`NormalWitness.lean`](PhysProof/NumberTheory/Pi/NormalWitness.lean)):**
   Proof-blind 3-mode `/lean-audit` rejected a zero-`sorry` first draft after discovering that legacy `KolmogorovComplexity.CanSimulate` imposed additive shift $q \le p + c$ on *integer Gödel indices* rather than *bit-lengths* — making universal simulation of $\pi$'s prefix enumerator **unsatisfiable (`False`) by pigeonhole**! Rebuilt from scratch over Mathlib `Nat.Partrec.Code` (`ComputableBitMachine`, explicit self-delimiting `universalBitMachine`, non-vacuous `ComputableMLRandom`), proving both **`exists_incompressible_string`** ($K_{\mathrm{plain}}(U, w) \ge n$, Wasm-verified in `1.08 s`) and **`piBinarySeq_K_plain_log_bound`** ($K_{\mathrm{plain}}(U, \pi_{0..n-1}^{(2)}) \le \lfloor \log_2 n \rfloor + 1 + c$). Phase 2 then proved base-$b$ Borel normality across the full two-parameter **Stoneham (1973) / Bailey–Crandall (2002) family** $\alpha_{b,c} = \sum_{k \ge 1} (c^k b^{c^k})^{-1}$ for all coprime $b, c \ge 2$ (`isBorelNormal_stoneham`), discharging **`borelNormal_and_not_computableMLRandom_witness`**: an explicit irrational real ($\alpha_{2,3}$) that is **Borel normal in base 2**, has a **`Computable` binary digit stream**, and is **NOT Martin-Löf 1-random** (`¬ ComputableMLRandom`).

   *Our blind auditors caught a sneaky trap where an older definition compared program ID numbers instead of program bit-lengths—forcing a textbook binary-program rebuild—and we then constructed an explicit number ($\alpha_{2,3}$) whose binary digits are 100% computable (hence not truly random) yet provably evenly mixed across every finite bit-pattern, confirming that $\pi$'s deterministic formula does not prevent $\pi$ from being Borel normal.*

3. **Saha–Sinha (2024 *PRL*) String-Amplitude $\pi$ Series, Pyateckii-Shapiro Hot-Spot Lemma & BBP Polylogarithm Family (`PP-0162`–`PP-0166`, `PP-0175`–`PP-0179` — [`SahaSinhaSeries.lean`](PhysProof/NumberTheory/Pi/SahaSinhaSeries.lean), [`BorelNormality.lean`](PhysProof/NumberTheory/Pi/BorelNormality.lean), [`BaileyCrandall.lean`](PhysProof/NumberTheory/Pi/BaileyCrandall.lean), [`HotSpotPolylog.lean`](PhysProof/NumberTheory/Pi/HotSpotPolylog.lean)):**
   Proves the one-parameter string-scattering $\pi$ series (`Phys. Rev. Lett. 132, 221601`) for **every real $\lambda > 0$** via $2N+3$-node Rosengren Lagrange partial fractions + polynomial identity continuation + Wallis asymptotics (`sahaSinha_tsum_eq_pi`) and its $\lambda \to \infty$ Madhava–Leibniz limit (`origTerm_tendsto_madhavaLeibniz`); Wall's theorem, $\{P(n)\pi\}$ well-distribution, Fourier-trapezoid Erdős–Turán discrepancy, and **Pyateckii-Shapiro's (1951) Hot-Spot Equivalence** (`isBorelNormal_iff_exists_boundedCylinderDensity`); plus exact BBP spigot identities and chaotic orbit normality equivalences for **$\pi$ (base 16/2)**, **$\log 2$ (base 2, with unconditional `irrational_log_two` & finite-attractor exclusion)**, and **$\pi^2$ (7-term base-16 dilogarithm BBP series & base-16/2 reduction)**.

   *Connects a 2024 string-theory particle-scattering formula directly to $\pi$ for every positive tuning parameter $\lambda$, proves Pyateckii-Shapiro's shortcut showing that ruling out extreme digit "hot spots" is enough for full normality, and extends the 1995 BBP digit-jumping machinery across $\pi$, $\log 2$, and $\pi^2$.*

4. **$10^8$-Step Colab Falsifications, Strengthened Hot-Spot Counter-Barrier & Live Wasm Visualizer (`PP-0169`, `PP-0180`–`PP-0181` — [`HypothesisABarrier.lean`](PhysProof/NumberTheory/Pi/HypothesisABarrier.lean), [`HotSpotPolylog.lean`](PhysProof/NumberTheory/Pi/HotSpotPolylog.lean)):**
   Five $10^8$-step 80-bit C+OpenMP falsification sweeps (`COLAB-FALS-01..05`) killed `float64` iteration at step $n = 14$, uncorrected multi-hex extraction at $n = 1$, $O(1/N)$ Weyl decay ($2{,}825\times$ gap), fixed-point repulsion ($x_1 = 2/15$ is an exact $\times 16$ fixed point), and Petersen well-distribution (`not_isWellDistributedModOne_baileyCrandall`). Proves sharp tail asymptotic $64 n^2 \, \mathrm{bbpTail}(n) \to 1$, integer-polynomial shift exclusion (`baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set`), and both **`decay_and_irrationality_insufficient_for_hypothesisA`** (Wasm-verified in `4.09 s`) and **`decay_and_irrationality_insufficient_for_hotSpot`**: an explicit irrational BBP-type system (`barrierAlpha`, `barrierOrbit`) with $0 < \rho(n) < R_\pi(n)$ and zero finite attractors that stays trapped in $[0, 1/15]$ with all-zero word density $\to 1$ (`barrierAlpha_fails_hotSpot`), rendered side-by-side against real $\pi$ inside `<12 KiB` `#![no_std]` Rust Wasm (`ui.wasm::pi_counter_barrier_run`) at [`#lab/pi`](https://physproof.thisness.us/#lab/pi).

   *Testing 100 million steps on Google Colab killed five tempting shortcuts—and inspired a formal counterexample (now interactive side-by-side in WebAssembly) proving that fast $O(1/n^2)$ decay, irrationality, and non-periodicity still blow past every finite Hot-Spot bound, pinpointing the exact carry-mixing barrier that remains open in mathematics.*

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
| *Audit* | `pi_algorithmic_randomness_duality` & `decay_and_irrationality_insufficient_for_hypothesisA` ([`DigitDecidability.lean`](PhysProof/NumberTheory/Pi/DigitDecidability.lean), [`HypothesisABarrier.lean`](PhysProof/NumberTheory/Pi/HypothesisABarrier.lean), `PP-0168`–`PP-0169`) | Blind 3-mode `/lean-audit` caught that legacy `KolmogorovComplexity.CanSimulate` ($q \le p + c$ on integer program indices) was unsatisfiable by pigeonhole for every universal machine and `MLTest` lacked computability (`mlrandom_false`), driving a ground-up `Partrec` binary-program `K_plain` + `ComputableMLRandom` rebuild; meanwhile Rung 3 refuted the heuristic that $O(1/n^2)$ kick decay + irrationality + no finite attractor forces Bailey–Crandall equidistribution.<br>*Blind auditing caught a program-numbering bug that made universal simulation impossible, while our $\pi$ Lab counterexample proved that fast tail decay and irrationality alone cannot force digit equidistribution.* |

---

## Corpus Atlas & Flagship Landmarks

At current `HEAD`, PhysProof spans **1,778 project `.lean` modules** (`825,177` project LOC, `59,269` decls, `43,579` theorems) plus **9,095 vendored pure Apache-2.0 modules** (`41` in `vendor/elliptic-pde/` + `869` in `vendor/openai-pi-exponent/` + `8,185` in `vendor/openai-math/` covering all `41/41` `openai/math` unification cones, `0` vendored axioms, `0` vendored `sorry`s) = **10,873 Lean 4 modules**:

*The full library spans over 2.6 million lines of machine-checked code across 10,873 files—including 9,095 bundled Apache-2.0 PDE, Diophantine-geometry, and mathematical-physics files ("vendored modules") pinned directly in the repo with zero `sorry`s and zero custom axioms so nothing breaks upstream. Below are the flagship results proved strictly from Lean's three standard textbook axioms of logic, with zero custom assumptions and zero unproved placeholders.*

<p align="center">
  <img src="docs/assets/corpus-atlas.png" alt="PhysProof Corpus Domain Atlas — Exact Module & Theorem Distribution across Domains, 102 Graded Pillar Headlines, Live Axiom Partition, and Empirical Omnibus Telemetry" width="100%" />
</p>

### Curated Pure-Kernel Landmarks (`0 sorry` · `[propext, Classical.choice, Quot.sound]` Only)

Every theorem below is compile-time verified by `assert_pure_kernel` in [`RootGates.lean`](PhysProof/Validation/RootGates.lean) and tagged in [`TagRegistry.lean`](PhysProof/Validation/TagRegistry.lean):

| Area | Permanent Tag(s) | Headline Pure-Kernel Results | Primary Module(s) |
| :--- | :---: | :--- | :--- |
| **Unbounded Operators & Spectral Theory** | `PP-0006`, `PP-0101`, `PP-0102` | Unbounded Borel spectral theorem & functional calculus, Stone's bijection $U(t)=e^{itA}$, Nelson analytic-vector essential self-adjointness, infinite-dim compact self-adjoint `HilbertBasis` spectral decomposition, Weyl eigenvalue perturbation<br>*Core math explaining how quantum observables have real energy levels, how quantum systems evolve smoothly over time, and how small tweaks shift energy spectra.* | [`BorelGradeUnbounded.lean`](PhysProof/Analysis/UnboundedOperator/BorelGradeUnbounded.lean) · [`StonesTheorem.lean`](PhysProof/Analysis/UnboundedOperator/StonesTheorem.lean) · [`HilbertSchmidt.lean`](PhysProof/Analysis/HilbertSchmidt.lean) |
| **Relativistic 4D Free QFT** | `PP-0107`–`PP-0111`, `PP-0128`–`PP-0130` | Bose Fock CCR, Fermi Fock CAR, Pauli exclusion, separable 1-particle mass shell, spacelike locality iff vanishing imaginary inner product, 4D polydisc Cauchy/Goursat analyticity, **Local Reeh–Schlieder**, global edge-of-the-wedge rigidity<br>*Foundations of relativistic particle fields: why two identical electrons cannot occupy the same state, why distant measurements commute (respecting the speed of light), and how local quantum fields encode global entanglement.* | [`FockSpace.lean`](PhysProof/Physics/QFT/FreeField/FockSpace.lean) · [`FreeScalarJointAnalyticity.lean`](PhysProof/Physics/QFT/FreeField/FreeScalarJointAnalyticity.lean) |
| **Quantum Information & Quantum Darwinism** | `PP-0103`, `PP-0126`, `PP-0127` | Von Neumann strong subadditivity, singular-safe Moore–Penrose PGM Holevo decoding ($1 - P_{\mathrm{succ}} \le H(p) - \chi$), basis-free Strong Quantum Darwinism → approximate isometric Spectrum Broadcast Structures, clean-room `CC0-1.0` `PhysProof/QuantumInfo/` (`sandwichedRenyiEntropy_DPI`, `qRelativeEnt_joint_convexity`, `MatrixMap.exists_kraus`, `0` `sorry`, `0` axioms)<br>*Information-theoretic limits on quantum entropy, decoding noisy quantum signals, and how repeated environmental imprints turn fragile quantum states into shared classical facts.* | [`PhysProof/QuantumInfo/`](PhysProof/QuantumInfo/) · [`FiniteQuantumPGMDecoding.lean`](PhysProof/Foundations/QuantumDarwinism/FiniteQuantumPGMDecoding.lean) · [`SpectrumBroadcastStrongQDApproximation.lean`](PhysProof/Foundations/QuantumDarwinism/SpectrumBroadcastStrongQDApproximation.lean) |
| **Symplectic & Variational Mechanics** | `PP-0030`–`PP-0033`, `PP-0139`–`PP-0144` | Canonical symplecticity of Euler A/B, Störmer–Verlet, Yoshida 4th-order, implicit midpoint, and Cayley transform; exact all-time harmonic shadow-Hamiltonian energy bound; multi-DOF Discrete Noether (translation & $SO(2)$); 3 negative controls + 8 Wasm closures<br>*Long-term stability proofs for physics simulators, conservation of linear and angular momentum in discrete steps, and exact failure proofs for common non-symplectic methods.* | [`Symplectic/Integrators.lean`](PhysProof/Physics/Classical/Symplectic/Integrators.lean) · [`ShadowHamiltonian.lean`](PhysProof/Physics/Classical/Symplectic/ShadowHamiltonian.lean) · [`DiscreteNoether.lean`](PhysProof/Physics/Classical/DiscreteMechanics/DiscreteNoether.lean) · [`KernelClosures.lean`](PhysProof/Physics/Classical/Symplectic/KernelClosures.lean) |
| **Proof-to-Silicon Bridges** | `PP-0027`–`PP-0029`, `PP-0134`–`PP-0138` | Whole-register 64-bit Reeb–Wolf Landauer bound over `LandauerTile`; Shannon secrecy-coding converse & $P_{61}$ MAC tag independence over `ItsCrypto`; Busy Beaver dominance vs. $2^B$ U-mode RTL recurrence horizon & tight 3-bit RV64I witness over `SocCore`<br>*Direct proofs connecting heat dissipation, unbreakable encryption, and computability limits onto the actual 64-bit hardware instructions and circuits in `physproof-system`.* | [`LandauerSiliconBridge.lean`](PhysProof/Foundations/InformationThermodynamics/LandauerSiliconBridge.lean) · [`SourceCodingItsCryptoBridge.lean`](PhysProof/Foundations/InformationTheory/SourceCodingItsCryptoBridge.lean) · [`BusyBeaverHardwareBridge.lean`](PhysProof/Foundations/AlgorithmicInfo/BusyBeaverHardwareBridge.lean) |
| **Lie Groups, GUT, Bundles & Topology** | `PP-0009`–`PP-0010`, `PP-0112`–`PP-0116` | Representation-level $SU(5)$ & gravitational anomaly cancellation, concrete $G_2$/$E_8$ constructions, Stacks `09UV` relatively compact principal-bundle shrinking, Čech $H^0$/$H^1$/$H^2$ gluing & hollow-simplex cohomology, $\pi_3(SU(2)) \cong \mathbb{Z}$, smooth Cauchy splitting<br>*Continuous symmetry groups and curved geometric spaces used in particle physics and general relativity, including verifying that fundamental particle charges cancel mathematical inconsistencies.* | [`AnomalyCancellation.lean`](PhysProof/Physics/GUT/AnomalyCancellation.lean) · [`LocalTriviality.lean`](PhysProof/Geometry/FiberBundle/LocalTriviality.lean) · [`CechSetCohomology.lean`](PhysProof/CategoryTheory/CechSetCohomology.lean) |
| **Cyclic Cosmology, Stat-Mech & AQFT** | `PP-0022`–`PP-0023` | Exact quantum cyclic state periodicity ($T^* = 2\pi/\omega^*$) & irrational non-return, tight Kotowski–Oszmaniec recurrence bounds, Dobrushin–Sokal / Gruber–Kunz cluster expansions, quantum-spin KMS & exponential clustering, infinite-dim DHR superselection sectors, HaPPY AME(6,2) code<br>*Conditions under which a closed quantum system repeats its exact state or wanders forever, thermal equilibrium in large spin lattices, and holographic quantum error-correcting codes.* | [`Periodicity.lean`](PhysProof/Physics/Cosmology/CyclicUniverse/Periodicity.lean) · [`PhysProof/ThirdParty/DeepMind/`](PhysProof/ThirdParty/DeepMind/) |
| **Computable Analysis, Neural UAT & Busy Beaver** | `PP-0104`–`PP-0106`, `PP-0131`–`PP-0133` | Shallow & multivariate certified ReLU universal approximation, Cybenko Jordan-measure lemma, interval bound propagation (`ibp_relu_sound`), Radó `BBFuelSize` eventual dominance & Kolmogorov fuel settling, Chaitin incompleteness (`arXiv:2606.12462`)<br>*Proves that neural networks can approximate arbitrary continuous functions, certifies safe output ranges for neural layers, and establishes fundamental limits on what algorithms can ever prove or compute.* | [`NeuralApproximation.lean`](PhysProof/Foundations/ComputableAnalysis/NeuralApproximation.lean) · [`BusyBeaver.lean`](PhysProof/Foundations/AlgorithmicInfo/BusyBeaver.lean) · [`NeuralVerification.lean`](PhysProof/Targets/NeuralVerification.lean) |
| **Analytic Number Theory & The $\pi$ Lab** | `PP-0162`–`PP-0181` | Exact irrationality measure $\mu(\pi) = 2$ & Flint Hills convergence $\sum \frac{1}{n^3 \sin^2 n} < \infty$ (over 869-file `nanoda_lib`-audited `vendor/openai-pi-exponent/`), optimal $O(N^{-(1-\eta)})$ linear discrepancy for $\{n\pi\}$, linear $L \le 2n+K$ Table-Maker's Dilemma defeat, Saha–Sinha (2024 *PRL*) string-amplitude $\pi$ series & Madhava–Leibniz limit, Wall's theorem, Pyateckii-Shapiro Hot-Spot equivalence, BBP spigots & chaotic orbits for $\pi$, $\log 2$, and $\pi^2$, binary-program `K_plain` / `ComputableMLRandom` duality, constructive Stoneham normal-vs-ML-random separation (`borelNormal_and_not_computableMLRandom_witness`), and Hypothesis A / Hot-Spot counter-barrier<br>*Proves optimal rational-approximation and spacing laws for $\pi$, connects string-theory amplitudes and hexadecimal digit-jumping formulas across $\pi$, $\log 2$, and $\pi^2$, proves on an explicit Stoneham constant that digit normality is strictly weaker than algorithmic randomness, and maps the exact barrier blocking a proof of $\pi$'s digit normality.* | [`PiExponentBridge.lean`](PhysProof/NumberTheory/Pi/PiExponentBridge.lean) · [`NormalWitness.lean`](PhysProof/NumberTheory/Pi/NormalWitness.lean) · [`HotSpotPolylog.lean`](PhysProof/NumberTheory/Pi/HotSpotPolylog.lean) · [`BorelNormality.lean`](PhysProof/NumberTheory/Pi/BorelNormality.lean) · [`BaileyCrandall.lean`](PhysProof/NumberTheory/Pi/BaileyCrandall.lean) · [`SahaSinhaSeries.lean`](PhysProof/NumberTheory/Pi/SahaSinhaSeries.lean) · [`DigitDecidability.lean`](PhysProof/NumberTheory/Pi/DigitDecidability.lean) · [`HypothesisABarrier.lean`](PhysProof/NumberTheory/Pi/HypothesisABarrier.lean) |

<details>
<summary><strong>Complete 113-Headline Graded Scope Ledger (<code>PP-0001</code>–<code>PP-0039</code> + 12 <code>number-theory</code> + <code>PP-0210</code>–<code>PP-0211</code> + 41 Unification Waves + <code>PP-0225</code>–<code>PP-0247</code>: 63 <code>whole</code> · 30 <code>clauses</code> · 1 <code>special_case</code> · 1 <code>conditional_on</code> · 18 <code>toy_model</code>)</strong></summary>

Every row below is mechanically enforced at compile time across [`PhysProof/Validation/HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean) (`77`), [`PhysProof/Validation/TagRegistry.lean`](PhysProof/Validation/TagRegistry.lean), and the 10 Colab-safe sharded verification roots [`PhysProof/Validation/Shards/`](PhysProof/Validation/Shards/) (`Wave{1,2A,2A2,2B,2B2,2C,2Empirical,3}Gates.lean` + `DeepMind{,Core}Gates.lean`: `23 + 4 + 3 + 2 + 1 + 2 + 0 + 1 + 0 + 0 = 36`):

*Read the Grade column as an honest progress meter: `whole` means the full theorem is proved with zero extra assumptions, `clauses` means a real sub-part is proved, `special_case` means an explicit finitary specialization is proved with zero axioms, `conditional_on` means the proof depends on named assumptions, and `toy_model` flags a simplified prototype of an open research problem.*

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
| `PP-0039` | `quantum-info` | `PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security` | **`whole`** | **`0`** | **Dupuis (`arXiv:2105.05342`) Thm. 8 CQ Rényi-$\alpha$ PA + `wcMac61` auth in full quantum `MState` `TrDist`** |
| `PP-0162` | `number-theory` | `PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow` | **`whole`** | **`0`** | **Wall (1949) base-$b$ Borel normality $\iff$ $\{b^n \alpha\}$ equidistribution mod 1** |
| `PP-0165` | `number-theory` | `PhysProof.NumberTheory.Pi.baileyCrandall_equidistributed_implies_borelNormal_2` | **`whole`** | **`0`** | **Bailey–Crandall (2001) BBP chaotic orbit equidistribution $\implies$ base-2 normality of $\pi$** |
| `PP-0166` | `number-theory` | `PhysProof.NumberTheory.Pi.sahaSinha_tsum_eq_pi` | **`whole`** | **`0`** | **Saha–Sinha (2024 *PRL*) parametric string-amplitude series $= \pi$ for all $\lambda > 0$** |
| `PP-0168` | `number-theory` | `PhysProof.NumberTheory.Pi.pi_algorithmic_randomness_duality` | **`whole`** | **`0`** | **Computable binary $\pi$, $O(\log n)$ `K_plain` compressibility & non-ML-randomness duality** |
| `PP-0169` | `number-theory` | `PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA` | **`whole`** | **`0`** | **Irrational BBP-type orbit ($0 < \rho(n) < R_\pi(n)$, no finite attractor) failing Hypothesis A** |
| `PP-0170` | `number-theory` | `PhysProof.NumberTheory.Pi.pi_irrationality_measure_exact` | **`whole`** | **`0`** | **Exact irrationality measure $\mu(\pi) = 2$ over 869-module vendored `openai/math` proof** |
| `PP-0172` | `number-theory` | `PhysProof.NumberTheory.Pi.flint_hills_summable` | **`whole`** | **`0`** | **Unconditional convergence of 1966 Flint Hills series $\sum (n^3 \sin^2 n)^{-1} < \infty$** |
| `PP-0171` | `number-theory` | `PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay` | **`whole`** | **`0`** | **Khintchine-optimal $O(N^{-(1-\eta)})$ linear discrepancy decay for $\{n\pi\}$ ($\forall \eta > 0$)** |
| `PP-0173` | `number-theory` | `PhysProof.NumberTheory.Pi.isBorelNormal_stoneham` | **`whole`** | **`0`** | **Stoneham (1973) / Bailey–Crandall (2002) base-$b$ normality of $\alpha_{b,c}$ ($\forall \gcd(b,c)=1$)** |
| `PP-0174` | `number-theory` | `PhysProof.NumberTheory.Pi.borelNormal_and_not_computableMLRandom_witness` | **`whole`** | **`0`** | **Explicit irrational $\alpha_{2,3}$ that is base-2 Borel normal, `Computable`, and `¬ ComputableMLRandom`** |
| `PP-0175` | `number-theory` | `PhysProof.NumberTheory.Pi.isBorelNormal_iff_exists_boundedCylinderDensity` | **`whole`** | **`0`** | **Pyateckii-Shapiro (1951) Hot-Spot equivalence ($\mathrm{IsBorelNormal} \iff \exists C > 0,\; \limsup \le C b^{-k}$)** |
| `PP-0176` | `number-theory` | `PhysProof.NumberTheory.Pi.bbp_pi_sq_identity` | **`whole`** | **`0`** | **BBP (1997) exact 7-term base-16 degree-2 polylogarithmic series identity for $\pi^2$** |
| `PP-0182` | `analysis` | `PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability` | `clauses` | **`0`** | uniform convex source, compact target; sharp in sibling |
| `PP-0183` | `analysis` | `PhysProof.Analysis.Measure.FKCRT.finite_fk_maps_converge_to_brownian_crt` | `clauses` | **`0`** | q > 4 supercritical FK-CRT regime only; excludes q <= 4 |
| `PP-0184` | `analysis` | `PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders` | **`whole`** | **`0`** | **Rokhlin multiple mix** (All finite orders k>=3) |
| `PP-0185` | `analysis` | `PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension` | **`whole`** | **`0`** | **Self-similar dim min** (Exact dim min(1, h/chi)) |
| `PP-0186` | `analysis` | `PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique` | **`whole`** | **`0`** | **Countable DPP exists** (Positive-contraction DPP) |
| `PP-0187` | `analysis` | `PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert` | **`whole`** | **`0`** | **Crouzeix constant 2** (Sharp W(A) bound C=2) |
| `PP-0188` | `analysis` | `PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual` | **`whole`** | **`0`** | **II1 single generation** (Separable-predual II1) |
| `PP-0189` | `analysis` | `PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic` | **`whole`** | **`0`** | **L(F_r) all isomorphic** (Free group factor iso) |
| `PP-0190` | `analysis` | `PhysProof.Analysis.SpectralTheory.SharpLiebThirring.sharp_lieb_thirring` | `clauses` | **`0`** | 1D full-spectrum LT for gamma in (1/2, 3/2); not d>=2 |
| `PP-0191` | `bootstrap` | `PhysProof.Foundations.Complexity.Logspace.exact_logarithmic_space_derandomization` | **`whole`** | **`0`** | **Exact L = RL = BPL** (Logspace derandomization) |
| `PP-0192` | `bootstrap` | `PhysProof.Foundations.Complexity.MemoryPrecision.memory_precision_cube_sample_lower_bound` | `clauses` | **`0`** | noiseless Gaussian linear stream, M<=d^2, eps<=1/10 only |
| `PP-0193` | `quantum-info` | `PhysProof.Foundations.Complexity.QACParity.qac_parity_lower_bound` | **`whole`** | **`0`** | **QAC parity lower bound** (Const-depth QAC sep) |
| `PP-0194` | `bootstrap` | `PhysProof.RandomSAT.fixed_clause_limiting_threshold` | **`whole`** | **`0`** | **Random k-SAT threshold** (Limiting threshold k>=3) |
| `PP-0195` | `bootstrap` | `PhysProof.RandomSAT.sat_threshold_variance_scaling` | `clauses` | **`0`** | k>=4 exact Theta(n); k=3 upper has extra log n factor |
| `PP-0196` | `bootstrap` | `PhysProof.Foundations.Computability.SingleFold.single_fold_diophantine_universality` | **`whole`** | **`0`** | **Single-fold Diophantine** (Exp-free RE Diophantine) |
| `PP-0197` | `bootstrap` | `PhysProof.InformationTheory.CourtadeKumar.courtade_kumar_bound` | **`whole`** | **`0`** | **Courtade-Kumar 1-h(e)** (Most informative Bool) |
| `PP-0198` | `quantum-info` | `PhysProof.Foundations.QuantumCrypto.ZeroKey.explicit_zero_distillable_secret_key` | **`whole`** | **`0`** | **Zero distillable key** (Bound entanglement gap) |
| `PP-0199` | `analysis` | `PhysProof.Physics.Classical.CoulombTransport.coulomb_counterexample_and_equal_infima` | **`whole`** | **`0`** | **Coulomb OT Monge fail** (3D multi-marginal OT) |
| `PP-0200` | `bootstrap` | `PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal` | `clauses` | **`0`** | smooth forced 3D NS simulates finite machines; not unforced |
| `PP-0201` | `symplectic` | `PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width` | **`whole`** | **`0`** | **Symmetric polar width 4** (Gromov width K x K*) |
| `PP-0202` | `analysis` | `PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds` | **`whole`** | **`0`** | **Critical SK mixing** (n^(2/3) & n^(5/3) lower) |
| `PP-0203` | `quantum-info` | `PhysProof.Physics.CondensedMatter.HeisenbergKMS.spontaneous_magnetization` | `clauses` | **`0`** | ordered KMS magnetization >= l/8 for d>=3; no crit exp |
| `PP-0204` | `analysis` | `PhysProof.Physics.CondensedMatter.RadialTransition.radial_pair_potential_phase_transition` | **`whole`** | **`0`** | **Radial pair transition** (Free-energy corner) |
| `PP-0205` | `analysis` | `PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net` | `clauses` | **`0`** | strongly rational simple unitary CFT-type VOAs only |
| `PP-0206` | `quantum-info` | `PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete` | **`whole`** | **`0`** | **Qubit GAD capacity** (Single-letter Holevo) |
| `PP-0207` | `quantum-info` | `PhysProof.EntangledGames.threshold_parallel_repetition` | **`whole`** | **`0`** | **Entangled parallel rep** (Native PhysProof bound) |
| `PP-0208` | `quantum-info` | `PhysProof.GridQuantumState.uniform_subvolume_square` | `clauses` | **`0`** | 2D gapped subvolume S<=C*n^(1+e) only; not O(n) area law |
| `PP-0209` | `quantum-info` | `PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality` | **`whole`** | **`0`** | **Bosonic EPNI exact** (Beam-splitter EPNI) |
| `PP-0210` | `bootstrap` | `PhysProof.Complexity.CellProbeCleanRoom0.cellProbe0_master_certificate` | `special_case` | **`0`** | Clean-room finitary `CIC_0` cell-probe clean-state compiler, $d=1$ cluster bound ($2^k \le V$), ternary separation & unit per-flip cell-change floor |
| `PP-0211` | `bootstrap` | `PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo.space_bounded_cell_probe_thermo_synthesis` | `clauses` | **`0`** | Coupled 1-probe/Landauer, Nernst+Fano+Bennett history-tape contrast, `wcMac61`/`wcCompress` LHL & $\Phi < 399$ / RV64 $\le 16/3$ |
| `PP-0212` | `quantum-info` | `PhysProof.Quantum.DimensionTenChannel.exists_ppt_channel_non_eb_square` | **`whole`** | **`0`** | **Dim-21 PPT² counterexample** (`Wave2AGates`) |
| `PP-0213` | `analysis` | `PhysProof.Analysis.SpectralTheory.FreeEntropySeparation.voiculescu_free_entropy_separation` | **`whole`** | **`0`** | **Voiculescu free entropy `chi <= chi* - 1/2`** (`Wave2AGates`) |
| `PP-0214` | `symplectic` | `PhysProof.Symplectic.BallPacking.higher_dim_symplectic_ball_packing` | **`whole`** | **`0`** | **2n >= 6 symplectic ball packing (capacities)** (`Wave2AGates`) |
| `PP-0215` | `analysis` | `PhysProof.Physics.Classical.StandardMapEntropy.standard_map_positive_metric_entropy` | **`whole`** | **`0`** | **Chirikov standard map positive KS entropy** (`Wave2AGates`) |
| `PP-0216` | `analysis` | `PhysProof.Physics.Classical.VlasovMaxwell.global_classical_relativistic_vlasov_maxwell` | `clauses` | **`0`** | one-species 3D RVM `t>=0`; `C^inf_c f0>=0` & `C^inf_b L^2 E0,B0` (`Wave2AGates`) |
| `PP-0217` | `analysis` | `PhysProof.Physics.CondensedMatter.TriangularLattice.triangular_lattice_universal_energy_minimum` | **`whole`** | **`0`** | **2D triangular lattice universal optimality** (`Wave2AGates`) |
| `PP-0218` | `quantum-info` | `PhysProof.Physics.CondensedMatter.LaughlinFock.laughlin_fock_spectral_gap_inequality` | `clauses` | **`0`** | spherical V1 Fock gap `H_Q^2>=gamma H_Q` (`gamma<gamma*, Q>>1`) (`Wave2AGates`) |
| `PP-0219` | `analysis` | `PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic` | **`whole`** | **`0`** | **Spin-1/2 neutral atom iterated TF `m^(1/3)` outer radii** (`Wave2BGates`) |
| `PP-0220` | `quantum-info` | `PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states` | `clauses` | **`0`** | periodic `T_L^3` `T=0` BEC `liminf>=c0`; assumes `groundSpace!=bot` (`Wave2BGates`) |
| `PP-0221` | `analysis` | `PhysProof.Physics.Classical.BoltzmannNonuniqueness.periodic_hard_sphere_boltzmann_nonuniqueness` | **`whole`** | **`0`** | **3D periodic hard-sphere Boltzmann nonuniqueness** (`Wave2BGates`) |
| `PP-0222` | `bootstrap` | `PhysProof.RandomSAT.three_sat_threshold_computable` | `clauses` | **`0`** | `k = 3` random SAT threshold `alpha_3` computable via `Partrec` (`Wave2CGates`) |
| `PP-0223` | `analysis` | `PhysProof.Physics.CondensedMatter.CoulombIonization.neutral_atom_ionization_deficit_limit` | **`whole`** | **`0`** | **Spin-1/2 neutral atom `m^(7/3)` TF ionization deficit limit** (`Wave2CGates`) |
| `PP-0224` | `analysis` | `PhysProof.Analysis.SpectralTheory.StrongKadisonKastler.universal_strong_kadison_kastler_stability` | **`whole`** | **`0`** | **Universal strong Kadison–Kastler stability** (`Wave3Gates`) |
| `PP-0225` | `condensed-matter` | `PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity` | `clauses` | **`0`** | KT RG invariant on $[a,b]$, separatrix & superfluid witnesses, $\hbar/h$ jump, $\exp(b/\sqrt{t})$ growth |
| `PP-0226` | `quantum-info` | `PhysProof.Physics.Quantum.GOERMTUniversality.goe_rmt_universality_and_wigner_surmise` | `clauses` | **`0`** | $2\times 2$ $SO(2)$ gap invariance, codim-2 repulsion, closed-form GOE PDF/CDF/mode, GUE/GOE ratio |
| `PP-0227` | `gravity` | `PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability` | `clauses` | **`0`** | Kerr $r_- < r_+$, $\kappa_- > \kappa_+$, Ansorg–Hennig area product, blue-shift blowup & extremal collapse |
| `PP-0228` | `qft` | `PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra` | `clauses` | **`0`** | 4D $T_{\mu\nu}$ `HasDerivAt`/div identities, EM & $\Lambda$ witnesses, 15D $\mathfrak{so}(4,2)$ brackets |
| `PP-0229` | `analysis` | `PhysProof.Analysis.Sobolev.rellich_kondrachov_H01_isCompact` | **`whole`** | **`0`** | **Rellich–Kondrachov $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$ compact embedding on bounded Euclidean domains** |
| `PP-0230` | `quantum-info` | `PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure` | `clauses` | **`0`** | 2D GOE Gaussian $(a-c, 2b)$ pushforward CDF/PDF via polar coordinates, mass 1, unit mean spacing |
| `PP-0231` | `qft` | `PhysProof.Physics.QFT.ScaleToConformal4D.so42_full_15d_lie_algebra_and_polchinski_improvement` | `clauses` | **`0`** | Complete 15D $\mathfrak{so}(4,2)$ brackets/independence/span/Jacobi & 4D Belinfante–Polchinski virial improvement |
| `PP-0232` | `condensed-matter` | `PhysProof.bkt_bishop_reppy_e3_empirical_bridge` | **`whole`** | **`0`** | **Bishop–Reppy (1978) `DirectPriorFree` `E3` BKT $^4\text{He}$ jump bridge & factor-of-2 refutations** |
| `PP-0236` | `number-theory-zeta` | `PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge.frobenius_gram_conformal_unitarity_iff_hasse` | **`whole`** | **`0`** | **Pure `CIC_0` Hasse–Weil local functional eq, Cassini positivity, conformal Gram unitarity & Cremona `11a1`/`37a1` certificates (`PP-0234`–`PP-0237`)** |
| `PP-0238` | `classical-pde` | `PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert.acrobot_hybrid4d_crown_e4_certificate` | `clauses` | **`0`** | Pure `CIC_0` 4D Global Acrobot Swing-Up + Upright Catch (`216`-tile energy grid, catch-box handoff `41944 < 44814`, `981`-leaf `Aff4` geometry, 1-LSB/passive controls) |
| `PP-0239` | `quantum-info` | `PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert.toffoli3q6d_crown_e4_certificate` | `clauses` | **`0`** | Pure `CIC_0` 6D 3-Qubit Toffoli Stabilizer (`17,847`-leaf `Aff6` geometry, ballZ trap, sampled contraction & 1-LSB/passive controls) |
| `PP-0240` | `operator-spectral` | `PhysProof.Analysis.Operator.IntegerGramPSDCert.integer_gram_psd_cic0_certificate` | **`whole`** | **`0`** | **Pure `CIC_0` universal integer Gram PSD ($\forall m, n, G, v,\; 0 \le v^\top G^\top G v$), nullspace iff, congruence invariance, Bareiss–Sylvester `3×3`/`4×4` SPD & indefinite negative controls** |
| `PP-0241` | `compute-info-silicon` | `PhysProof.InformationTheory.VariationalMDL.variational_eq_kl_posterior_add_bayes` | **`whole`** | **`0`** | **Countable sub-probability ELBO = KL($\beta\Vert$post) + Bayes codelength identity (Eq. 9 & 76), paired with 3/5-bit `Fin 2` Kraft refutation of Eq. (10), Lemma 1/5, discrete $N H_b(p)$ & Rademacher free bits** |
| `PP-0242` | `compute-info-silicon` | `PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL.codelength_four_level_sandwich` | `clauses` | **`0`** | Clean-room `CIC_0` prefix code over `Nat.Partrec.Code`, finite-domain $K_{T,R}$ stabilization, and 4-level sandwich (assumes `PriorDominatedBy`) |
| `PP-0243` | `compute-info-silicon` | `PhysProof.NeuralControl.AsymptoticEncoderMDL.repaired_theorem1_encoder_asymptotic_twoPart` | `clauses` | **`0`** | Clean-room `CC0-1.0` self-delimiting $(R_t+2)$-layer fuel-bounded encoder (`Code.evaln` transition abstraction), exact product-Rademacher Thm. 2 expectation, Table 2 & Elias gamma upgrade |
| `PP-0244` | `empirical-epistemic` | `PhysProof.Metatheory.AsymptoticMDLCompressionBridge.asymptotic_mdl_compression_dichotomy` | `clauses` | **`0`** | Formal dichotomy separating idealized asymptotic fuel-bounded compiler existence from non-existence of computable additive-constant $K_c$ program finders |
| `PP-0245` | `quantum-info` | `PhysProof.InformationTheory.VariationalGibbsMDL.variational_gibbs_mdl_isomorphism` | **`whole`** | **`0`** | **Exact $\beta = \ln 2$ diagonal `MState` Witten–CLPW generalized-entropy isomorphism (`gibbsState` = Bayes posterior, $-S_{\mathrm{gen}}/\ln 2$ = ELBO, trace-shift = SAVI log-e-value & Gibbs invariance)** |
| `PP-0246` | `compute-info-silicon` | `PhysProof.InformationThermodynamics.PhysicalDescriptionLength.physical_description_length_synthesis` | **`whole`** | **`0`** | **Three-channel encoder dissipation floor (overwrite Landauer + Bennett $0$-heat contrast, $W_2$ clock transport + Cauchy–Schwarz, retention AM–GM floor) & finite thermo-MDL (`EReal` $C_{T,R}$) Pareto optimum** |
| `PP-0247` | `empirical-epistemic` | `PhysProof.Validation.RawData.SaviMdlEProcess.bayesian_redundancy_e_expectation_le_one` | `clauses` | **`0`** | Guarded Bayesian & hyper-Bayes redundancy e-variables ($\mathbb{E}_{P_0}[E] \le 1$), pointwise two-part/ELBO domination, Markov control, `CIC_0` `DyadicLBInt` block domination & dimensional $U_Z^{-1}$ boost |

</details>

<details>
<summary><strong>Live Axiom &amp; Frontier Quarantine Inventory (<code>72</code> Live Project · <code>0</code> Vendored · <code>51</code> Retired · <code>12</code> Protected Permanent-<code>sorry</code> Modules)</strong></summary>

Enforced by exact two-sided environment equality in [`LiveAxiomInventory.lean`](PhysProof/Axioms/LiveAxiomInventory.lean) and [`PermanentSorryRegistry.lean`](PhysProof/Validation/PermanentSorryRegistry.lean):

*Think of this as an audited accounting sheet of every unproved assumption still left in the library: the build breaks if even one unlisted assumption sneaks in, and retired assumptions are permanently locked so they can never be re-introduced.*

- **72 Live Project Axioms (`assert_live_axiom_inventory_matches_env`):**
  - **13 Mathlib / In-House Build-Queue Debt:** Wightman analyticity/reconstruction (`2`), Borchers–Haag–Kastler net & gap transfer (`2`), OS reconstruction with mass gap (`1`), transfer-matrix square root (`1`), Cubitt–Perez–Wolf spectral-gap encoding (`3`), constructive Yang–Mills existence (`1`), smooth Lie-algebra 1-/2-forms (`2`), and `Lean4LeanAdapter.uniq_through_adapter` (`1`).
  - **48 Frontier Research Placeholders:** Explicitly quarantined quantum-gravity / spinfoam / CDT / causal-set / holographic / Wheeler–DeWitt / Connes–Montgomery / Riemann Hypothesis placeholders (`activeFrontierResearchItems`, with `11` already retired to pure kernel).
  - **11 Unlisted Live Axioms:** Constructive QFT (`3`), `compact_simple_classification` (`1`), Gribov no global gauge (`1`), metatheory (`4`), foundations (`2`).
- **0 Vendored Axioms (`assert_vendored_axiom_inventory_matches_env` + `assert_vendored_elliptic_pde_zero_sorry` + `assert_vendored_openai_pi_exponent_zero_sorry`):** Sole legacy vendored axiom `sandwichedRenyiEntropy_DPI_ax` was formally discharged to pure kernel; all three vendored trees (`vendor/elliptic-pde/` `41` files, `vendor/openai-pi-exponent/` `869` files, and `vendor/openai-math/` `8,185` files across all 41 cones) are compile-time locked at `0` axioms and `0` `sorry`s across `RootGates.lean` and `PhysProof/Validation/Shards/{Wave1,Wave2A,Wave2B,Wave2C,Wave3,DeepMind}Gates.lean`.
- **51 Permanently Locked Retired Axioms (`assert_axiom_retired` in [`RootGates.lean`](PhysProof/Validation/RootGates.lean)):** Including Stone's theorem, Nelson analytic vectors, spectral-measure off-spectrum vanishing, gauge-inverse continuity, Cameron–Martin, Bose/Fermi Fock algebra, strong subadditivity, Weyl perturbation, Cybenko/ReLU UAT, Killing form negative definiteness, `Spin(10)` spinor anomaly freedom, 2D Myrheim–Meyer, HaPPY AME(6,2), smooth Cauchy splitting, `IsDefEq` metatheory axioms, Elitzur's theorem, Pati–Salam `Spin(6)`/`Spin(4)`/`Spin(10)` isomorphism, Poisson sprinkling expected count, Myrheim–Meyer dimension estimator, Casini relative-entropy Bekenstein bound, `QuantumDarwinism.strong_qd_implies_approx_sbs`, and `ConstructorTheory.ConstructorRetainsAbility.placeholder`.
- **12 Protected Permanent-`sorry` Frontier Modules (`assert_permanent_sorry_registry_valid`):** Explicitly guarded open research frontiers (`Sun`, `AwarenessBridge`, `GaiaSimulation`, `ChiangTest`, `CompressionIntelligence`, `GlobalWorkspace`, `HonestGaps`, `LanguageOfThought`, `PvsNPCompiled`, `SheafOfSorries`, `TaoICM`, `TegmarkIPAM`) — `0` sorry-carrying definitions or opaques anywhere in the repository.

</details>

<details>
<summary><strong>Repository Directory Map (<code>1,778</code> Project + <code>9,095</code> Vendored Lean Modules)</strong></summary>

```text
PhysProof/
├── PhysProof.lean                    # Thin 3-line root entrypoint (imports RootGates -> All)
├── lean-toolchain                    # Pinned leanprover/lean4:v4.37.0
├── lakefile.toml / lake-manifest.json # Mathlib v4.37.0 + TauCeti v4.37.0 + PhysProofISA & PhysProofSoC + EllipticPDE + OAI
├── TRUST.md                          # Machine-paired trust surface & escape-hatch ratchet contract
├── formalization.yaml                # Schema-v0.4 formalization manifest (mathlib-initiative)
├── references.bib / citation_lock.json # BibTeX refs & 467 Crossref/arXiv-locked citation entries
├── CITATION.cff / NOTICE.md          # Standardized citation & 337 third-party Apache-2.0 notices + 3 vendored trees
├── LICENSES/third-party-manifest.json # Exact allowlist of 337 protected Apache-2.0 files + vendored EllipticPDE & OAI
├── vendor/elliptic-pde/              # 41 vendored pure Apache-2.0 modules (alejandro-soto-franco/EllipticPDE A1c, 0 MIT / 0 sorry / 0 axioms)
├── vendor/openai-pi-exponent/        # 869 vendored pure Apache-2.0 modules (openai/math OAI.NumberTheory.PiExponent, 0 sorry / 0 axioms)
├── vendor/openai-math/               # 8,185 vendored pure Apache-2.0 module-sealed modules (all 41 openai/math Unification cones, 0 sorry / 0 axioms)
└── PhysProof/
    ├── All.lean                      # Sorted deduplicated import barrel
    ├── Linter.lean                   # 7 custom @[env_linter]s (incl. tierZeroHygiene) + 2 Batteries linters = 9 root linters
    ├── NumberTheory/Pi/              # 8 clean-room CC0-1.0 Pi Lab modules (177 theorems: BorelNormality, BaileyCrandall, SahaSinhaSeries, DigitDecidability, HypothesisABarrier, PiExponentBridge, NormalWitness, HotSpotPolylog)
    ├── QuantumInfo/                  # 15 clean-room CC0-1.0 modules (0 sorry, 0 axioms: HermitianMat, MState, Channel, VonNeumann, Relative, SSA, DPI, DiamondSDP, LiebRobinson, ...)
    ├── Axioms/                       # 3 modules: LiveAxiomInventory, MathLibDebt, DegenerateStatements
    ├── Physics/                      # 475 modules: QFT (269), Quantum (130), CondensedMatter (25), Classical/Symplectic (21), GUT (15), Cosmology (12), Gravity (3)
    ├── Foundations/                  # 308 modules: Complexity (76), QuantumDarwinism (39), Pregeometry (35), Metatheory (23), ItFromBit (22), Awareness (17), InfoTheory (15), ComputableAnalysis (12), InfoThermo (11), ProofEconomy (9), Cognition (8), Interpretability (7), Computability (6), QuantumCrypto (6), ...
    ├── ThirdParty/DeepMind/          # 229 modules: ported Apache-2.0 PaperLib + 11 papers (Lean4Lean, Chaitin, BCH, AME(6,2), Cluster, KMS, DHR, π₃(SU(2)), ProcessTheory)
    ├── Analysis/                     # 198 modules: UnboundedOperator (60), ComplexAnalysis (27), ModularTheory (26), Measure (23), SpectralTheory (18), CoulombForm (10), Distribution (6), Hermitian (6), Sobolev (1), HilbertSchmidt, ...
    ├── Validation/                   # 196 modules: RootGates, HeadlineScopeLedger, TagRegistry, PermanentSorryRegistry, Omnibus (262 pred / 97 refut / 60 bands), Shards (3), RawData E4/E3.5 certs (9), domain bridges
    ├── Algebra/LieGroup/             # 105 modules: SU(n), Spin(10), SO connectivity, G₂, E₈ Geck compact construction, compact simple classification
    ├── Targets/                      # 115 modules: GridIsoperimetry, NeuralVerification, NeuralControl, TheoryCerts, YangMillsMassGap, GrandUnification, DigitalPhysicsBootstrap, ...
    ├── Geometry/                     # 60 modules: FiberBundle local triviality, connections, holonomy, curvature, Lorentzian smooth Cauchy splitting
    └── Util/ (14), Combinatorics/ (10), Mathlib/ (8), Topology/ (4), CategoryTheory/ (1), Computable/ (1)
```

</details>

---

## Build, Audit & Independent Verification

### 1. Don't Trust Our Build Logs — Verify Proofs Directly in Your Browser
Visit [**`https://physproof.thisness.us/#verify`**](https://physproof.thisness.us/#verify) (or press `V` anywhere on the observatory, or explore [**`#lab/pi`**](https://physproof.thisness.us/#lab/pi)) to download deterministic `lean4export 3.1.0` NDJSON closures straight from R2 and independently typecheck them on your own CPU inside a Web Worker running unmodified upstream Rust [**`nanoda_lib 0.4.33`**](https://github.com/ammkrn/nanoda_lib) (`kernel.wasm`) — zero trust in Lean's C++ kernel or our CI logs required.

*You never have to take our server's word—or even Lean's own compiler's word—for a proof. Pressing `V` on the website downloads the raw step-by-step logic file and runs a completely separate open-source verifier right inside your browser tab, like having an independent accountant re-check every calculation on your own desk.*

- **121 curated browser closures + `118,315`-decl native Rust audit live today:** **78** from `PhysProof` (including pure-`CIC_0` `AcrobotHybrid4DCert`, `Toffoli3Q6DCert`, `IntegerGramPSDCert`, `HasseWeilSpectralBridge` `4` closures, `Quadrotor6DCert`, `Symplectic4DCert`, `Lindblad2QCert`, pure-kernel `gap_detector_bitmap_pure` (`0` `native_decide`), `bkt_bishop_reppy_consistent` (`PP-0232`), `so42_full_15d_virial` (`PP-0231`), retired `elitzur_theorem_full`, `goe_2d_gaussian_density` (`PP-0230`), and `sat_hardness_first_moment`, plus pure-kernel re-verified `it_from_bit_gap`, Stratum 0 `cell_probe_cic0` `PP-0210` `39.8 KiB` gz / `29.0 ms` / `0` axioms, 10 Track-1/3A/3C unification closures, 15 from **The $\pi$ Lab** `PP-0162`–`PP-0181`, 8 from Waves 2–3 Raw-Data `E4`/`E3.5` NIST Bell / CERN CMS / QPU Dual-SDP / Cosmology `LDL^T` / LVK `GW250114` Kerr Area, Track 5A Symplectic, Track 5B Duffing / α-CROWN / SDP-CROWN Neural Control, Wave 2 Class A `TheoryCerts`, `piso-audit` `PP-0161`, Hensen 2015 `E4`, `grid_exists_flip`, `digital_bootstrap`) alongside **43** ISA / OS / SoC RTL / constant-time (incl. RFC 8439 `ChaCha20` & `Poly1305` RV64IM superopt) / pure-`CIC_0` CMOS-0 & Stage-0 LRAT closures from `physproof-system` — plus the `193.05 MiB` gz (**`118,315` declarations**) native `nanoda_lib 0.4.33` verification of `OAI.NumberTheory.PiExponent` ($\mu(\pi)=2$ & Flint Hills).

### 2. Local / Cloud Lean 4 Build & Targeted Verification Gates

> **Resource note:** Building the full `10,873`-module corpus (`1,778` project + `41` elliptic modules plus `9,054` vendored `OAI` modules across `RootGates` and sharded `Wave{1,2A,2B,2C,3}Gates` + `DeepMindGates`) from scratch requires Mathlib precompiled `.olean` caches (`lake exe cache get`) and high RAM (`32 GB+` recommended for full `RootGates` linting across `66,399` audited declarations; targeted modules build rapidly once Mathlib cache is fetched).

*`lake` is Lean's build tool, and `.olean` files are pre-checked math libraries so your machine does not have to re-verify all of undergraduate mathematics from scratch. Checking the entire 10,873-file corpus at once takes a high-memory machine, while individual topic files compile in seconds.*

```bash
# Fetch precompiled Mathlib caches and build the complete PhysProof library + RootGates
lake exe cache get
lake build
```

To verify individual epistemic ledgers and gates directly:

```bash
lake build PhysProof.Validation.HeadlineScopeLedger     # 66 root graded headlines (102 total w/ 6 Shards) + 4 negative #guard_msgs controls
lake build PhysProof.Validation.TagRegistry             # 136 root PP-XXXX tags (172 total w/ 6 Shards), lit_refs, 0F5X witnesses
lake build PhysProof.Validation.PermanentSorryRegistry  # 12 protected permanent-sorry frontier modules
lake build PhysProof.Validation.Omnibus                 # 262 DirectPriorFree predictions, 97 refutations, 60 bands, pi_lab_pillar_omnibus
lake build PhysProof.Validation.RootGates               # 9 root linters (8 zero-error + 1 pinned <=7), 0 native_decide, pure-kernel & 51 retired-axiom gates
lake build PhysProof.Validation.Shards.Wave1Gates PhysProof.Validation.Shards.Wave2AGates PhysProof.Validation.Shards.Wave2BGates PhysProof.Validation.Shards.Wave2CGates PhysProof.Validation.Shards.Wave3Gates PhysProof.Validation.Shards.DeepMindGates
lake build PhysProof.NumberTheory.Pi.PiExponentBridge   # The π Lab μ(π)=2, Flint Hills & discrepancy bridge
lake build PhysProof.Physics.Classical.Symplectic.KernelClosures  # Zero-Mathlib Track 5A closures (<5s)
```

---

## Companion Ecosystem

*PhysProof's physics math works alongside three companion repositories that turn equations into verifiable hardware, synthesize new proof certificates, and stream everything live to your browser:*

- [**`physproof-system`**](https://github.com/mischa-thisness/physproof-system) *(MIT, Layers 1–4)* — Unified zero-Mathlib `Lean v4.37.0` 4-package diamond (`PhysProofISA` ← `{PhysProofOS, PhysProofSoC}` ← `PhysProofSystem` + isolated `os-aeneas/`; `325` CI-gated + `150` pure-`CIC_0` `Cmos0` + `96` pure-`CIC_0` `Lrat0`/`Stage0LratValidation` theorems, `SOC-001`–`SOC-014` `18`-edge chain, `41` Wasm closures): Stage-3 Sv39 microkernel, Charon+Aeneas & live `rustc 1.100.0` RV64GC translation validation, non-speculative 4-phase RTL core, physically `CE`-gated Secret Vault SRAM, `17/17` killed hardware mutants (`11` RTL + `6` CMOS), `9/9` `yosys equiv`, LibreLane **SKY130A** GDSII (`5,692` cells, `0` DRC / `0` LVS), **plus consolidated `metal/` commercial bare-metal enclaves (`12` zero-dep Rust crates, RV64GC `E1` locked-PMP monitor & `6/6` `PR-0b` VCG controls)**.
- [**`physproof-forge`**](https://github.com/mischa-thisness/physproof-forge) *(MIT, Layer 6.5)* — Zero-trust off-kernel Python/GPU workbench (`231/231` stdlib unit tests across `28` files, `84/84` killed guard mutants across `21` modules, `18` empirical/fleet campaign modules) that searches for neural-control and physics certificates and enforces Gate-0 anti-Goodhart guards before anything can enter `PhysProof`.
- [**`physproof-live`**](https://github.com/mischa-thisness/physproof-live) *(MIT, Layers 5 & 7)* — Bare-metal single-URL observatory (`v0.18.89`, [physproof.thisness.us](https://physproof.thisness.us)): `13` `#![no_std]` Rust→Wasm cores (incl. `#soc` `metal-smt`/`metal-trace`/`stage0_lrat`), 240Hz WebGPU dependency DAG, live compile telemetry, `#os`/`#soc` interactive cockpits, `16`-tool / `11`-resource Remote MCP server, and `112`-closure (`71` + `41`) in-browser `nanoda_lib 0.4.33` kernel checker.
- *Historical lineage:* Earlier standalone `physproof-soc`, `lean-os`, `lean-quantum-info`, `verified-metal`, and `physproof-site` repos were consolidated into `PhysProof`, `physproof-system`, and `physproof-live`; the early-generation 1,062-session research archive remains public at [**`PhysProof-early`**](https://github.com/mischa-thisness/PhysProof-early).

---

## Licensing, Third-Party Attributions & Citation

- **Public Domain Dedication:** Original PhysProof source files are dedicated to the public domain under **[CC0 1.0 Universal](LICENSE)**.
  *Anyone can freely copy, study, remix, or build on original PhysProof files with zero licensing restrictions.*
- **Third-Party & Vendored Notices:** Builds on [Mathlib4](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti), [physproof-system](https://github.com/mischa-thisness/physproof-system) (MIT), a 41-module zero-MIT/zero-sorry vendored slice of [alejandro-soto-franco/EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE) (`vendor/elliptic-pde/`, Apache-2.0), the 869-module zero-sorry/zero-axiom vendored Lean `v4.37.0` port of [openai/math](https://github.com/openai/math) `OAI.NumberTheory.PiExponent` (`vendor/openai-pi-exponent/`, Apache-2.0), and the 8,185-module zero-sorry/zero-axiom pure `module`-sealed `OAIMath` slice of [openai/math](https://github.com/openai/math) covering all 41 unification cones (`vendor/openai-math/`, Apache-2.0). All **337** adapted Apache-2.0 files under `PhysProof/` (`google-deepmind/formal-papers*`, `openai/math`, `AxiomMath/Stacks`, `mrdouglasny/bochner`, `PrimeNumberTheoremAnd`, and `Batteries`) and all three vendored trees are strictly isolated and enumerated in [NOTICE.md](NOTICE.md) and [LICENSES/third-party-manifest.json](LICENSES/third-party-manifest.json). Quantum information theory (`PhysProof/QuantumInfo/`) and Analytic Number Theory (`PhysProof/NumberTheory/Pi/`) are 100% clean-room `CC0-1.0` (`0` `sorry`, `0` custom axioms).
- **Release History & Machine Metadata:** [CHANGELOG.md](CHANGELOG.md) · [TRUST.md](TRUST.md) · [formalization.yaml](formalization.yaml) · [references.bib](references.bib) · [CITATION.cff](CITATION.cff).
- **Research, Council & Blueprint Archive:** [docs/README.md](docs/README.md) *(11 Executive Council decision records, 18 Deep Research dossiers & monographs, and 15 architectural blueprints/execution plans)*.

### AI Authorship & Provenance
PhysProof is built collaboratively by **M-Gemini** — **Mischa** (`mischa-thisness`, directing mathematical architecture, epistemic firewalls, physical grounding, and cross-layer silicon bridges) working directly with **Gemini** (via Google Antigravity, alongside historical early-phase multi-model drafting across Claude and Codex) under strict compile-time epistemic gates. AI remains strictly outside every formal verification TCB: every proof claim is checked by Lean `v4.37.0` (and exported closures independently checked by unmodified Rust `nanoda_lib 0.4.33`); no human peer review is claimed (`review.status: agent-reviewed` in [`formalization.yaml`](formalization.yaml)).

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
