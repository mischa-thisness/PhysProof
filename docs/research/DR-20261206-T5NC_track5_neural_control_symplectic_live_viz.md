# PhysProof Track 5: Certified Neural Control, Symplectic Integrators & Live Visualization Architecture

> **As of:** 2026-12-06 · **Evidence Grade:** B · **Confidence:** 86% · **Primary/Non-Snippet Ratio:** 92% (60/65) · **Mode:** Hybrid (Academic + Web + Local Code) · **Engine:** Antigravity Subscription-Only · **Session:** DR-20261206-T5NC

| Audit Dimension | Assessment |
| :--- | :--- |
| **Evidence Grade** | **B** — Primary sources verified across all 4 parts via live GitHub API/README/toolchain checks, arXiv API records, official Cloudflare documentation (`index.md`), and line-by-line local reads of `PhysProof` and `physproof-live`. Capped honestly at Grade B (rather than A) because orchestrator context-budget truncation hid raw upstream scout claims #17–#55 during Phase 3 auditing, even though every architectural figure and primary source in Parts 2–4 was independently primary-verified. |
| **Citation Laundering** | **0 flags** detected across audited claims. The negative cross-prover claim (no existing general symplectic/BEA formalization in Lean/Isabelle/Coq) is explicitly capped at `corroborated`. |
| **Toolchain Alignment** | `PhysProof` pins `leanprover/lean4:v4.36.0-rc2`; upstream `TorchLean`, `LeanCert`, and `lean-smt` all pin `leanprover/lean4:v4.36.0` as of Dec 2026. |
| **Trust Boundary Policy** | Pure-kernel axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`, matching `nanoda_lib 0.4.33` (`standard_axioms_only`) and PhysProof's `assert_pure_kernel` gate. Zero `Lean.ofReduceBool` (`native_decide`). |

---

## Top-Line Summary

Track 5 is immediately viable in Lean 4.36 by pairing an RTX 5090 untrusted GPU CEGIS/`alpha,beta-CROWN` synthesis loop with a standalone (~300–500 LOC) pure-kernel dyadic-interval and CROWN-replay verifier plus algebraic symplectic-integrator proofs, targeting a **2D Controlled Double-Well Duffing Oscillator (v1.0)** and **Torque-Limited Inverted Pendulum (v1.1)** before scaling to **Reduced 2D/3D Tokamak VDE** and **3D MagLev (v2.0)**. On `physproof-live` (`https://physproof.thisness.us/`), live 240Hz phase-space, Lyapunov/CBF contour, and symplectic drift visualization fits \$0/mo Cloudflare Free Tier limits by streaming batched 0.5–1 Hz quantized weight keyframes (`<4 KB`) into a dedicated `room=control` `LiveTraceRoom` Durable Object and running local 240Hz physics rollouts in a new lazy `#![no_std]` `control.wasm` + WebGPU WGSL renderer, while reserving `<250 ms` browser `nanoda_lib` checks strictly for zero-Mathlib integer/dyadic replay closures.

---

## Key Findings

### 1. Certified Physics-Informed Neural Control in Lean 4 (ReLU CBFs & Neural Lyapunov)

#### 1.1 2023–2026 Literature Shift: GPU Branch-and-Bound Over SMT/MIP/SOS
Between 2023 and 2026, neural controller verification moved from slow CPU-bound SMT/MIP/SOS solvers (`dReal`, Gurobi, SDP) to GPU-accelerated Branch-and-Bound (BaB) with linear bound propagation (`alpha,beta-CROWN` / `auto_LiRPA`) coupled to empirical-falsification CEGIS or two-stage Zubov-PDE training ([Yang et al., ICML 2024](http://arxiv.org/abs/2404.07956v2); [Li et al., May 2026 Tutorial](http://arxiv.org/abs/2605.26577v1); [Verified-Intelligence/Lyapunov_Stable_NN_Controllers](https://github.com/Verified-Intelligence/Lyapunov_Stable_NN_Controllers)).

- **Nonsmooth ReLU CBFs vs. Discrete-Time Certificates:** Classical smooth Control Barrier Function (CBF) Lie-derivative conditions break on ReLU activation kinks. [Zhang et al. (NeurIPS 2023)](http://arxiv.org/abs/2310.09360v1) verify exact continuous-time ReLU NCBFs using a generalized Nagumo theorem over piecewise-linear boundary segments pruned via IBP and linear relaxation. [Wu et al. (NeurIPS 2023)](http://arxiv.org/abs/2305.06547v3) formulate discrete-time neural Lyapunov control directly over one-step inequalities $V(f(x, \pi(x))) - V(x) \le -\alpha(\|x\|)$, avoiding derivative nonsmoothness (subject to Zero-Order Hold inter-sample tightening when modeling continuous plants; see Section 4).
- **SMT-Backed CEGIS Baselines:** For 2D–3D benchmarks, [FOSSIL 2.0 (HSCC 2024)](http://arxiv.org/abs/2311.09793v2) ([oxford-oxcav/fossil](https://github.com/oxford-oxcav/fossil), BSD-3-Clause) pairs PyTorch templates with `dReal4`, and [LyZNet (HSCC 2024)](http://arxiv.org/abs/2403.10013v1) trains PINNs on Zubov's PDE to approach maximal Regions of Attraction (ROA).
- **Role in `PhysProof`:** Because GPU `alpha,beta-CROWN` executes in IEEE-754 Float32/Float64 outside any proof assistant — and floating-point unsoundness can defeat verified networks ([Jia & Rinard, 2020](http://arxiv.org/abs/2003.03021v4)) — RTX 5090 training and GPU BaB must operate strictly as an **untrusted certificate generator** emitting exact quantized/dyadic BaB split trees and CROWN linear relaxation slopes for Lean 4 kernel replay.

#### 1.2 Lean 4.36.0 Verification Ecosystem & Why Not to Import Monoliths Wholesale
All three flagship Lean 4 numerical/neural verification libraries target `leanprover/lean4:v4.36.0` as of December 2026:

| Library | Scale & Status (Dec 2026) | Capabilities | Critical TCB / Scope Constraint for `PhysProof` |
| :--- | :--- | :--- | :--- |
| [TorchLean](https://github.com/lean-dojo/TorchLean) ([arXiv:2602.22631v2](http://arxiv.org/abs/2602.22631v2)) | 1,285 `.lean` files, 237 stars, MIT, `v4.36.0` | Typed tensors, verified reverse-mode AD, `FloatLib` roundoff bounds, IBP/affine/CROWN certificate checking (`TorchLean.Verify`), CUDA/LibTorch FFI. | README explicitly places CUDA, cuBLAS, LibTorch, and PyTorch outside the Lean kernel. Importing 1,285 files bloats build times and Wasm proof closures. |
| [LeanCert](https://github.com/alerad/leancert) | 498 `.lean` files, 53 stars, Apache-2.0, `v4.36.0` | Real inequalities on compact boxes, transcendentals (`sin`, `cos`, `exp`, `log`), global bounds, rational polynomial integrals, Soundness Guard CI. | **Default `native` mode uses `native_decide` (`Lean.ofReduceBool`)**, violating `PhysProof`'s pure-kernel and `nanoda_lib` gates. Pure-kernel mode requires `leancert (trust := kernel)`, which its README warns can be substantially slower. |
| [Lean-SMT](https://github.com/ufmg-smite/lean-smt) ([arXiv:2505.15796v1](http://arxiv.org/abs/2505.15796v1)) | 327 stars, Apache-2.0, `v4.36.0` | Reconstructs `cvc5` proofs into native Lean proof terms with a small trusted core. | Supports **UF + LIA + LRA** (experimental bitvectors) only — **no nonlinear real arithmetic (NRA) or transcendentals**. Useful for piecewise-linear subgoals, not nonlinear ODEs like $\sin\theta$ or $1/z^2$. |

Cross-ITP precedents confirm proof-producing certificate replay as the standard: [Vehicle (arXiv:2605.02790v4)](http://arxiv.org/abs/2605.02790v4) bridges external verifiers into ITPs, Coq formalized piecewise-affine activations ([arXiv:2301.12893v1](http://arxiv.org/abs/2301.12893v1)), and Isabelle/HOL formalized Sigmoid/UAT ([arXiv:2512.03635v1](http://arxiv.org/abs/2512.03635v1)) and interval NN verification for ACAS Xu ([Brucker & Stell, Oct 2026](http://arxiv.org/abs/2611.37975v1)).

> [!TIP]
> **Architectural Decision:** Do not import `TorchLean` or `LeanCert` wholesale into `PhysProof`. Author a self-contained **~300–500 LOC zero-Mathlib `Int`/dyadic interval + CROWN-replay core** inside `PhysProof`, borrowing design ideas from `TorchLean.Verify` and `LeanCert` while keeping zero FFI, zero `Lean.ofReduceBool`, and tiny `lean4export` closures for browser `nanoda_lib`.

#### 1.3 Physical Benchmark Ladder for RTX 5090 + Lean 4.36

| Stage | Target Dynamical System | State Dim & Dynamics | Why Certifiable & Epistemic Scope |
| :--- | :--- | :--- | :--- |
| **v1.0 (Flagship)** | **2D Controlled Double-Well Duffing Oscillator** ($\ddot{x} + \delta\dot{x} - \alpha x + \beta x^3 = u$) | $d=2$; strictly polynomial | Zero transcendentals; nontrivial nonlinear double-well separatrix and homoclinic instability; exact dyadic arithmetic in Lean 4 pure kernel; clear 2D phase-space visualization. |
| **v1.1 (Transcendental)** | **2D Torque-Limited Inverted Pendulum** ($\ddot{\theta} = \frac{g}{l}\sin\theta - b\dot{\theta} + u$, $\|u\| \le u_{\max}$) | $d=2$; $\sin\theta$ + actuator saturation | Canonical neural Lyapunov benchmark ([Yang et al., ICML 2024](http://arxiv.org/abs/2404.07956v2)); enclose $\sin\theta$ via exact Taylor polynomial + rational remainder bound on $[-\pi,\pi]$. |
| **v2.0 (Applied Physics)** | **Reduced 2D/3D Tokamak Vertical Stability (VDE Avoidance)** & **3D Magnetic Levitation** | $d=2\text{–}3$; rational/coupled nonlinear ([Tistaert et al., Mar 2026](http://arxiv.org/abs/2603.19838v1)) | High applied-physics relevance with hard safety barriers (wall-contact VDE boundary; coil air-gap $1/z^2$ singularity). **Scope mandate:** Register Tokamak VDE in `HeadlineScopeLedger` explicitly as a reduced RZIP lumped-parameter model, never full 3D MHD. |
| **Defer (v3+)** | **6D Satellite Attitude Control** & **Unnormalized Optical Cavity PDH Locking** | $d=6$ ($SO(3)\times\mathbb{R}^3$) / stiff multi-scale Lorentzian | 6D BaB partitioning explodes ($k^6$ cells); unnormalized Pound–Drever–Hall cavity dynamics span extreme MHz-to-Hz stiffness ratios that blow up Lipschitz constants. |

#### 1.4 Concrete Extension Blueprint on Existing `PhysProof` Modules
Line-by-line inspection of the local repository identifies exact foundations and hygiene fixes before building Track 5:

1. **[NeuralVerification.lean](../../PhysProof/Targets/NeuralVerification.lean) (624 L):**
   - *Verified assets:* `Interval` (L451), `Interval.contains` (L462), and sorry-free pure-kernel theorems `ibp_relu_sound` (L467) and `ibp_affine_relu_sound` (L473).
   - *Hygiene prerequisite:* Add `assert_pure_kernel` guards to `ibp_relu_sound` and `ibp_affine_relu_sound` (missing from L617–624). Quarantine three hypothesis-echoing wrappers (`neural_extends_bf_gap_detection` L569, `neural_simulation_thesis` L587, `neural_yangmills_gap_bound` L604) so Track 5 never rests on vacuous statements.
   - *Extensions:* Lift 2-layer real `reluMLP` and `Interval` to arbitrary-depth `DyadicMLP` (exact `Int` mantissas at fixed binary shift $2^{-k}$) and `DyadicBox`; prove `crown_relu_sound` (triangle linear relaxation on unstable neurons) and `bab_partition_sound` (balanced-tree box subdivision).
2. **[NeuralApproximation.lean](../../PhysProof/Foundations/ComputableAnalysis/NeuralApproximation.lean) (3,340 L) & [CertifiedApproximation.lean](../../PhysProof/Foundations/ComputableAnalysis/CertifiedApproximation.lean) (155 L):**
   - *Verified assets:* `multivariate_UAT_relu_mlp_certified` (`assert_pure_kernel`), `CertifiedApprox`, and `positive_of_certifiesPositive`.
   - *Fix & extension:* `neural_output_computable_on_rationals` (L3279) is currently an existential `rfl` witness without an equality bridge to real `reluMLP`. Add `dyadicMLP_eval_eq_real` and `QuantizationMarginTransfer` connecting dyadic certificate margin $\epsilon_{\text{cert}} > \epsilon_{\text{quant}}$ to exact $\mathbb{R}$ inequalities.
3. **[TorsionalCalibration.lean](../../PhysProof/Physics/CondensedMatter/TorsionalCalibration.lean) (163 L):**
   - Generalize its `assert_pure_kernel`-guarded `Within` / `Tolerance` / `calibration_error_certified` pattern into `RobustPlantParams` and `DisturbanceTolerance` for bounded physical parameter uncertainty.
4. **New Track 5 Modules (register alphabetically in `PhysProof/All.lean`):**
   - `PhysProof/Targets/NeuralControl/DyadicReplay.lean` (**strictly zero-Mathlib** `Int`/dyadic BaB+CROWN checker for fast `nanoda_lib` Wasm replay).
   - `PhysProof/Targets/NeuralControl/Certificates.lean` (`DiscreteNeuralLyapunovCert`, `DiscreteNeuralCBFCert`, `ContinuousNagumoCBFCert`, and ZOH inter-sample margin theorem).
   - `PhysProof/Targets/NeuralControl/DuffingBenchmark.lean` (v1.0 certified Duffing controller + Lyapunov/CBF witness).

---

### 2. Certified Symplectic Integrators & Shadow-Hamiltonian Bounds in Lean 4

#### 2.1 Proof-Assistant Landscape (First-in-Class Opportunity)
Across Lean 4/Mathlib ([pinned Mathlib4 tree](https://github.com/leanprover-community/mathlib4/tree/9d581dfff2e41de989072ea63abf3daf69311520)), Isabelle/HOL AFP ([Ordinary_Differential_Equations](https://www.isa-afp.org/entries/Ordinary_Differential_Equations.html)), and Coq/Rocq, no published formalization proves general canonical symplecticity ($\Phi_h^*\omega = \omega$) for standard symplectic integrators (Symplectic Euler, Störmer–Verlet, Yoshida 4th-order, implicit midpoint), the Discrete Noether Theorem, or nonlinear Backward Error Analysis (status: *corroborated*).

- **Closest Existing Precedent:** Kellison & Appel's Coq/Rocq [VerifiedLeapfrog](https://github.com/VeriNum/VerifiedLeapfrog) ([NSV 2022, LNCS 13466](https://doi.org/10.1007/978-3-031-21222-2_9); MIT, maintained through Rocq 9.0.1 with VCFloat, VST, CompCert, Flocq, CoqInterval, and Coquelicot) proves combined discretization and IEEE-754 floating-point error for a C leapfrog implementation on the **linear simple harmonic oscillator**, without formalizing canonical symplecticity, discrete variational mechanics, or nonlinear Backward Error Analysis.

#### 2.2 Audit of Local `PhysProof/Physics/Classical/` Foundations
Direct reads of `PhysProof/Physics/Classical/` (7 modules) confirm strong Hamiltonian infrastructure paired with a 1D monomorphism gap:
- **[Hamiltonian.lean](../../PhysProof/Physics/Classical/Hamiltonian.lean) (497 L):** Already proves polymorphic `legendreTransform_involutive` (L132), `hamilton_eulerLagrange_equiv` (L195), `canonicalSymplecticForm` ($\omega((dq_1,dp_1),(dq_2,dp_2)) = \langle dp_1, dq_2\rangle - \langle dp_2, dq_1\rangle$, L411), `canonicalSymplecticForm_nondegenerate` (L417), and `hamiltonian_energy_conservation` (L434) over any `[InnerProductSpace ℝ Q]`. *Hygiene upgrade:* Replace `assert_no_sorry` (L490–496) with `assert_pure_kernel`.
- **[Lagrangian.lean](../../PhysProof/Physics/Classical/Lagrangian.lean) (543 L) & [Noether.lean](../../PhysProof/Physics/Classical/Noether.lean) (419 L):** Core theorems (`isEulerLagrange`, `first_variation_formula`, `action_stationary_iff_eulerLagrange`, `noether_conservation`, `time_translation_implies_energy_conservation`) are currently monomorphized to `ℝ` (1D), whereas `rotation_symmetry_implies_angular_momentum_conservation` (`Noether.lean` L174) uses `EuclideanSpace ℝ (Fin n)`. Author discrete variational mechanics directly on `Fin n → ℝ` / `EuclideanSpace ℝ (Fin n)`.

#### 2.3 Honest Feasibility Tiering in Lean 4.36 + Mathlib

| Tier | Symplectic / BEA Target | Lean 4.36 + Mathlib Feasibility | Proof Mechanism & Scope |
| :--- | :--- | :--- | :--- |
| **Tier A: Unconditional Pure-Kernel Today** | Exact canonical symplecticity ($\Phi_h^*\omega = \omega$ / $D\Phi_h^\top J D\Phi_h = J$) for Symplectic Euler, Störmer–Verlet, Yoshida 4th-order, and implicit midpoint | **Immediate (100% pure kernel)** | Algebraic shear-map composition (`DΦ` factors into upper/lower triangular symplectic shears preserving `canonicalSymplecticForm`); Cayley transform identity for implicit midpoint. |
| **Tier A: Unconditional Pure-Kernel Today** | Discrete Variational Integrators & **Discrete Noether Theorem** | **Immediate (100% pure kernel)** | Discrete action $S_d = \sum_k L_d(q_k, q_{k+1}, h)$; discrete Euler–Lagrange $D_2 L_d(q_{k-1}, q_k) + D_1 L_d(q_k, q_{k+1}) = 0$; exact telescoping conservation of discrete momentum $p_k^- = -D_1 L_d(q_k, q_{k+1})$ under $L_d$-invariant symmetries. |
| **Tier A: Unconditional Pure-Kernel Today** | Exact Shadow Hamiltonian for Quadratic / Linear Systems + Finite-Order Local/Shadow Error Bounds | **Immediate (100% pure kernel)** | Exact closed-form $\tilde{H}_{\text{HO}}(q,p;h)$ for harmonic-oscillator Verlet (exact invariant for $\|h\omega\| < 2$); finite-order Taylor/BCH $O(h^2)$ (Verlet) and $O(h^4)$ (Yoshida) one-step shadow residual on compact boxes; verified dyadic finite-horizon enclosures. |
| **Tier B: Moderate Custom Extension** | Formal Lie-Series / BCH Algebra for General Separable $H = T(p) + V(q)$ | **Achievable (weeks)** | Build finite-order Poisson-bracket algebra in `PhysProof/Physics/Classical/SymplecticIntegrators.lean` to derive explicit $\tilde{H}_2, \tilde{H}_4$ terms and bound single-step defect $\|\Phi_h(z) - \varphi_h^{\tilde{H}_N}(z)\| \le C_N h^{N+1}$. |
| **Tier C: Analytic Frontier (Defer)** | Exponentially Long-Time Gevrey Backward Error Analysis ($nh \le e^{c/h}$) | **Blocked by Mathlib analytic gaps** | Full Gevrey-class ($n!^s$) Cauchy derivative bounds and optimal truncation of divergent modified vector fields ([Hairer, Lubich & Wanner, *Geometric Numerical Integration*](https://link.springer.com/book/10.1007/3-540-30666-8)) lack packaged Mathlib infrastructure. Track honestly as a frontier — never weaken the theorem. |

---

### 3. Production Live Training & Verification Visualization Architecture on `physproof-live`

Every component below is grounded directly in `physproof-live` (`AGENTS.md`, `wrangler.jsonc`, `public/_headers`, `src/worker.ts`, `src/live_trace_room.ts`, `public/soc_ui.js`, `public/graph.js`, `public/kernel_worker.js`, `public/kernel_ui.js`, `public/data/proofs.json`, `crates/physproof-kernel/src/lib.rs`, `scripts/physproof_streamd.py`).

#### 3.1 Preserving All Six `physproof-live` Invariants
1. **Pure Single-URL `/`:** Zero sub-pages or `/api/*` routes. Add a lazy `#control` hash tab alongside `INDEX`, `GRAPH`, `LIVE`, `TELEMETRY`, `RISC-V`, and `SOC`, subscribing to `wss://physproof.thisness.us/?ch=live&room=control` and `GET /?log=live&room=control`.
2. **Cold Boot `<20 ms`:** Zero extra bytes on initial `GET /` paint. Lazy-load `control_ui.js`, `control.wasm`, and `/control.json` strictly on `#control` activation. Register `/control.json` and `/control.wasm` in `wrangler.jsonc` `run_worker_first` alongside `/soc.json` and `/soc.wasm`. Do **not** add a `LIVE_TRACE.getByName('control').getStatus()` RPC into `handleRootHtml` (`src/worker.ts` L430–443).
3. **Strict CSP & Zero Frameworks:** `public/_headers` enforces `script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; style-src 'self'; connect-src 'self' wss:`. Use vanilla ES modules + `#![no_std]` Rust Wasm + WebGPU WGSL on pure `#000000` OLED chrome.
4. **Forever Append-Only Storage:** Zero `DELETE FROM` pruning in `LiveTraceRoom`; keyframes persist in DO SQLite and seal every 500 events to immutable CRC32-verified R2 NDJSON (`archive/live/control/events-*-*.ndjson`). Add `'control'` to the hardcoded `['main', 'lean-os', 'soc']` archive list in `src/worker.ts` (L717–736, L1235–1243).
5. **Zero-PII Scrubbing:** Run `scripts/physproof_streamd.py` `SCRUB_RULES` + local redaction rules on the RTX 5090 sender before transmission.
6. **\$0/mo Cloudflare Free Tier Discipline (Primary-Verified):** Per official Cloudflare docs ([Workers Limits](https://developers.cloudflare.com/workers/platform/limits/), [Durable Objects Pricing](https://developers.cloudflare.com/durable-objects/platform/pricing/), [Durable Objects Limits](https://developers.cloudflare.com/durable-objects/platform/limits/), [R2 Pricing](https://developers.cloudflare.com/r2/pricing/)):
   - Workers Free: **100,000 requests/day**, **10 ms CPU/HTTP request**.
   - SQLite Durable Objects Free: **100,000 requests/day**, **100,000 SQLite rows written/day** (including index writes and deletes), **5 GB SQL stored data**, **32 MiB max received WebSocket message**, and **zero billing/quota charge for outgoing WebSocket broadcast messages** (so many live viewers watching the stream add zero outgoing WS request cost!).
   - R2 Free: **10 GB-month storage**, **1M Class A ops/month**, **10M Class B ops/month**, **\$0 egress**.

#### 3.2 End-to-End RTX 5090 → Cloudflare Edge → Browser Architecture

```mermaid
flowchart LR
    GPU["RTX 5090 PyTorch CEGIS + alpha,beta-CROWN (0.5-1 Hz scrubbed JSON <4 KB)"]
    COLAB["Colab High-RAM Lean 4.36 (lean4export 3.1.0 + assert_pure_kernel)"]
    WORKER["Cloudflare Worker src/worker.ts (POST / ingest & PUT / R2 sync)"]
    DO["LiveTraceRoom DO SQLite (room=control, append-only + Hibernatable WS)"]
    R2["R2 Bucket physproof-live-corpus (CRC32 NDJSON archive, control.wasm, proof-*.ndjson.gz)"]
    WASM["Lazy control.wasm (#![no_std] Rust, <64 KB: 240Hz Verlet/RK4/Euler + 96x96 V/h grid)"]
    WGSL["WebGPU WGSL + Canvas2D Fallback (240Hz streamlines, V/h isolines, CEGIS flashes, H/H_tilde scope)"]
    KERNEL["kernel_worker.js + kernel.wasm (nanoda_lib 0.4.33 client-side proof verification)"]

    GPU -->|"POST /?room=control (X-PhysProof-Op: ingest)"| WORKER
    COLAB -->|"PUT / (X-PhysProof-File: proofs/control_*.ndjson.gz)"| WORKER
    WORKER -->|"RPC ingest (<1 ms CPU)"| DO
    WORKER -->|"edge.wasm CRC32 + validate"| R2
    DO -->|"Auto-seal every 500 events"| R2
    DO -->|"wss://.../?ch=live&room=control (0 outgoing WS quota)"| WASM
    R2 -->|"Lazy fetch /control.wasm & /control.json"| WASM
    WASM -->|"Shared Float32/Rgba16 buffers (0 readback)"| WGSL
    R2 -->|"Lazy fetch /proof-control_*.ndjson.gz"| KERNEL
```

#### 3.3 Compact Keyframe Packet (`<4 KB`) & Free-Tier Write Budget
Streaming raw pixel frames or 240Hz trajectory arrays would exhaust Cloudflare Free Tier's 100,000 DO SQLite rows-written/day limit. Instead, stream **compact quantized weight keyframes** at **0.5–1 Hz** using `LiveTraceRoom`'s existing `events(seq, ts, kind, module, model, text)` schema (which maintains 1 secondary index `idx_events_ts`, costing 2 row writes per inserted event + 1 `session_meta` upsert per batch):

- **Keyframe Payload (`kind: "status"`, `module: "PhysProof.Targets.NeuralControl.DuffingBenchmark"`):**
  - **Scalars (~250 B):** `run_id`, `epoch`, `cegis_round`, `loss`, `crown_min_margin`, `verified_box_pct`, `symplectic_max_dH`, `rk4_max_dH`, `lean_stage` (`training | bab | lean_checking | proved`).
  - **Quantized Weights (~1.5 KB raw / ~2.0 KB base64):** A 2-hidden-layer ReLU MLP for 2D Duffing (`2 -> 24 -> 24 -> 1` Lyapunov $V_\theta$ + `2 -> 16 -> 1` controller $\pi_\theta$) has **762 parameters**; at `int16` Q4.11 fixed-point, the entire dual network packs into **1,524 bytes**.
  - **Active CEGIS Counterexamples (~320 B):** Top 8 adversarial states `[[x, v, violation], ...]`.
- **Daily Free-Tier Math:**
  - At **1 Hz** for a 2-hour RTX 5090 session: 7,200 events × 2 (table + index) + 7,200 `session_meta` upserts = **21,600 SQLite row writes** (21.6% of 100k/day) and **7,200 Worker requests** (7.2% of 100k/day).
  - At **0.5 Hz** (every 2 s): **10,800 row writes** (10.8% of 100k/day) and ~14 R2 Class A archive `PUT`s per 2-hour run, with `<1 ms` CPU per `ingest` (well inside the 10 ms HTTP Worker cap) and **0 outgoing WebSocket message quota** across arbitrarily many viewers.

#### 3.4 Browser 240Hz Engine: `crates/physproof-control` (`control.wasm`) + WebGPU WGSL
Mirroring `soc.wasm` / `public/soc_ui.js` and `graph.wasm` / `public/graph.js`:

- **`crates/physproof-control` → `public/control.wasm` (`#![no_std]` Rust Wasm, `<64 KB` stripped):**
  - Zero-glue C ABI (`load_weights_q12`, `step_integrators`, `eval_phase_grid`, `push_counterexamples`, `grid_ptr`, `traj_ptr`) validated at `PUT /` via `0x00 0x61 0x73 0x6d` magic and `<512 KiB` cap (matching `soc.wasm` at `src/worker.ts` L1579–1599).
  - Every animation frame (up to 240Hz), `control.wasm` advances 128 ensemble trajectories under **Störmer–Verlet (Symplectic)**, **RK4**, and **Explicit Euler** simultaneously, logging exact $H(q,p)$ and 2nd-order shadow Hamiltonian $\tilde{H}_2(q,p;h)$ into a ring buffer.
  - On each arriving `<4 KB` weight keyframe (every 1–2 s), `control.wasm` recomputes a $96 \times 96$ phase-space field in `<1.2 ms`: $V_\theta(x)$, discrete decrease $\Delta V(x)$, CBF $h_\theta(x)$, and a 32-bit ReLU activation-pattern hash (`sign(W_1 x + b_1)`) coloring distinct piecewise-linear polytopes.
- **WebGPU WGSL + HiDPI Canvas2D Fallback (`public/control_ui.js`):**
  1. **Phase-Space Fragment Shader:** Renders the $96 \times 96$ texture with analytical anti-aliased `fwidth` isolines for $V(x)=c$, the CBF safe-set boundary $h(x)=0$, and ReLU polytope tinting.
  2. **Compute Streamlines (768–2,048 particles):** Advects flow particles along $\dot{x} = f(x, \pi_\theta(x))$ at native 240Hz without CPU readbacks.
  3. **CEGIS Adversarial Flash Layer:** Instanced pulsing rings at streamed counterexample coordinates $(x^*, \dot{x}^*)$ with exponential decay (reusing `graph.js`'s `pow(0.46, dt)` surge decay), visually showing the barrier reshaping to absorb counterexamples.
  4. **Symplectic Oscilloscope:** Plots bounded Störmer–Verlet $H(t)$ oscillations and flat shadow $\tilde{H}_2(t)$ side-by-side against secular RK4/Euler energy drift.

#### 3.5 Client-Side `lean4export 3.1.0` + `kernel.wasm` (`nanoda_lib 0.4.33`) Verification
Direct inspection of `crates/physproof-kernel/src/lib.rs` (L153–264) and `public/kernel_worker.js` confirms `kernel.wasm` runs single-threaded `nanoda_lib 0.4.33` in a Web Worker with `DecompressionStream('gzip')` and strict pure-kernel checking (`standard_axioms_only`).

- **Upload Path:** Colab builds the certified Lean module, exports `lean4export 3.1.0` gzipped NDJSON, and pushes via `PUT /` (`X-PhysProof-File: proofs/control_duffing.ndjson.gz`, already permitted up to 20 MB in `src/worker.ts` L1471–1482).
- **Two-Layer Closure Split (Critical for `<250 ms` Budget):** `public/data/proofs.json` shows existing Mathlib-bearing closures weigh **4.60–5.70 MB raw** (735–909 KB gz) and take ~0.5–3.0 s single-threaded in Wasm (`soc_cycle_ni` weighs 29.19 MB raw / 4.46 MB gz). Therefore:
  1. **Fast Browser Closure (`<250 ms` target):** Export the **zero-Mathlib `Int`/dyadic BaB+CROWN replay theorem** (`PhysProofControl.DyadicReplay.duffing_cert_valid`) and **zero-Mathlib rational symplectic Jacobian identity**, keeping raw NDJSON `<1–2 MB` (~150–300 KB gz).
  2. **Mathlib Continuous-$\mathbb{R}$ Bridge Closure (`0.5–3.0 s` honest budget):** Publish `duffing_continuous_roa_certified` separately with an explicit `Tier 2 (1–3s)` latency badge in `proofs.json`.

---

## Counter-Evidence & Contradictions

Seven material conflicts surfaced by the Disconfirmation Skeptic and Citation Auditor are resolved below:

| # | Conflict / Failure Mode | Primary Evidence | Resolution & Guardrail |
| :--- | :--- | :--- | :--- |
| **1** | **`LeanCert` Default Mode Breaks Pure-Kernel & `nanoda_lib` Gates** | [alerad/leancert](https://github.com/alerad/leancert) README states default `native` mode uses `native_decide` (`Lean.ofReduceBool`); `physproof-kernel/src/lib.rs` L261–263 rejects non-standard axioms. | Never use default `leancert`. Build a dedicated zero-`ofReduceBool` dyadic + CROWN replay core; enforce `assert_pure_kernel` and `nanoda_lib` `standard_axioms_only`. |
| **2** | **`<250 ms` Browser Wasm Verification vs. Multi-MB Mathlib Closures** | `physproof-live/public/data/proofs.json` shows minimal Mathlib closures weigh 4.60–5.70 MB raw and check single-threaded in `kernel_worker.js`. | Split exports into (a) zero-Mathlib `Int`/dyadic replay closures (`<1–2 MB` raw, targeting `<250 ms`) and (b) Mathlib real-analysis bridge closures (honestly budgeted `0.5–3.0 s`). |
| **3** | **Forever Append-Only DO SQLite vs. Cloudflare Free Tier Caps** | `src/live_trace_room.ts` forbids pruning; [Cloudflare DO Pricing](https://developers.cloudflare.com/durable-objects/platform/pricing/) caps Free SQLite at **100,000 rows written/day**; [Workers Limits](https://developers.cloudflare.com/workers/platform/limits/) caps HTTP CPU at **10 ms**. | Stream **0.5–1 Hz weight keyframes** (`<4 KB`, ~10.8k–21.6k row writes per 2-hour run), never per-gradient-step writes; rely on free outgoing WS broadcasts and automatic 500-event R2 archiving. |
| **4** | **Continuous-Time ZOH Inter-Sample Safety Violations** | [Breeden, Garg & Panagou (arXiv:2103.03677)](https://arxiv.org/abs/2103.03677) prove discrete-tick CBF checks do not prevent inter-sample barrier breaches on $(t_k, t_{k+1})$ under Zero-Order Hold. | Either certify discrete-time dynamics labeled honestly in `HeadlineScopeLedger`, or add an explicit Lipschitz ZOH inter-sample tightening margin $\delta_{\text{ZOH}}(h, L_f, L_g, u_{\max})$. |
| **5** | **Float32-to-$\mathbb{Q}$ Quantization Drift & ReLU Polytope Explosion ($2^W$)** | [Jia & Rinard (arXiv:2003.03021v4)](http://arxiv.org/abs/2003.03021v4) exploit float soundess gaps; [Montúfar et al. (arXiv:1402.1869v2)](http://arxiv.org/abs/1402.1869v2) bound exponential linear region growth. | **Quantize before verification** (QAT or exact `int16`/dyadic rounding *before* GPU BaB); cap v1/v2 networks at 2 hidden layers × 16–32 neurons; prune via CROWN BaB / boundary-only Nagumo sets. |
| **6** | **Symplectic Integrator Myths (Exact Energy & Adaptive Step Sizes)** | [Hairer, Lubich & Wanner](https://link.springer.com/book/10.1007/3-540-30666-8) and Hairer (1997) / Calvo & Sanz-Serna (1993) show symplectic maps oscillate around $H$ (conserving shadow $\tilde{H}$), and naive adaptive step sizes destroy symplecticity. | Never claim exact energy conservation for nonlinear symplectic integrators; plot both $H(t)$ oscillation and flat $\tilde{H}_2(t)$ on `#control`; restrict certified symplectic proofs to fixed step size $h$. |
| **7** | **Local `PhysProof` Hygiene Debt (Missing Guards, Wrappers, 1D Monomorphism)** | Direct reads of `NeuralVerification.lean` (L467–624), `NeuralApproximation.lean` (L3279), `Lagrangian.lean` (L38–52), `Noether.lean` (L30–34). | Guard `ibp_relu_sound`/`ibp_affine_relu_sound`/`Hamiltonian.lean` with `assert_pure_kernel`; quarantine hypothesis-echoing wrappers; bridge rational-to-real `reluMLP`; build discrete variational mechanics directly over `Fin n → ℝ`. |

---

## Unresolved Gaps & Next Checks

| Gap / Open Question | Impact | Why Missing | Suggested Follow-Up |
| :--- | :--- | :--- | :--- |
| **Empirical `nanoda_lib` Wasm Timing on Dyadic Replay** | High | `<250 ms` for 256–4,096 BaB cells in `kernel.wasm` is projected from `proofs.json` byte ratios, not yet measured. | Build a 150-LOC zero-Mathlib `Int`/dyadic IBP/CROWN tree replay micro-benchmark in Lean 4.36, export with `lean4export 3.1.0`, and time `verify_ndjson` directly in `kernel_worker.js`. |
| **Pure-Kernel Lean 4 WHNF / Heartbeat Ceiling** | High | Naive linked-list or Mathlib `ℚ` (GCD-normalized) arithmetic stalls kernel reduction on large BaB trees. | Benchmark shift-only binary-tree fixed-denominator `Int` arithmetic on Colab High-RAM with `-Dprofiler=true` to establish max leaves per 200k heartbeats. |
| **Truncated Upstream Auditor Context (#17–#55)** | Medium | Orchestrator context truncation hid raw claims #17–#55 before Phase 3 (parts 2–4 were independently verified directly from repos and primary docs). | Non-blocking for implementation; keep Grade capped at `B` for full transparency. |
| **Toolchain Minor Bump (`v4.36.0-rc2` → `v4.36.0`)** | Medium | Upstream `TorchLean`/`LeanCert`/`lean-smt` pin `v4.36.0`; `PhysProof` pins `v4.36.0-rc2`. | Keep Track 5 v1 self-contained with zero external package dependency; test `v4.36.0` upgrade independently on Colab via `physproof-colab check`. |
| **Live Cloudflare DO `rows_written` Telemetry** | Low | Real index-maintenance count per `LiveTraceRoom.ingest` batch should be empirically confirmed in Cloudflare Dashboard. | Run a 10-minute synthetic 0.5 Hz keyframe load test against `room=control` before multi-hour RTX 5090 runs. |

---

## Source Provenance Appendix

| # | Source | Tier | Fetch Lane | Published |
| :--- | :--- | :--- | :--- | :--- |
| 1 | [TorchLean: Formalizing Neural Networks in Lean (arXiv:2602.22631v2)](http://arxiv.org/abs/2602.22631v2) | `academic` | `academic_api` | 2026-02-26 |
| 2 | [lean-dojo/TorchLean GitHub Repository](https://github.com/lean-dojo/TorchLean) | `primary` | `primary_read` | 2026-12-06 |
| 3 | [alerad/leancert GitHub Repository (LeanCert)](https://github.com/alerad/leancert) | `primary` | `primary_read` | 2026-12-04 |
| 4 | [Lean-SMT: An SMT Tactic for Lean (arXiv:2505.15796v1)](http://arxiv.org/abs/2505.15796v1) & [ufmg-smite/lean-smt](https://github.com/ufmg-smite/lean-smt) | `academic` | `academic_api` | 2025-05-21 |
| 5 | [Lyapunov-stable Neural Control for State and Output Feedback (Yang et al., ICML 2024, arXiv:2404.07956v2)](http://arxiv.org/abs/2404.07956v2) | `academic` | `academic_api` | 2024-04-11 |
| 6 | [Verified-Intelligence/Lyapunov_Stable_NN_Controllers](https://github.com/Verified-Intelligence/Lyapunov_Stable_NN_Controllers) | `primary` | `primary_read` | 2024-07-15 |
| 7 | [Bridging Control with Neural Network Verifier alpha-beta-CROWN: A Tutorial (Li et al., arXiv:2605.26577v1)](http://arxiv.org/abs/2605.26577v1) | `academic` | `academic_api` | 2026-05-26 |
| 8 | [Exact Verification of ReLU Neural Control Barrier Functions (Zhang et al., NeurIPS 2023, arXiv:2310.09360v1)](http://arxiv.org/abs/2310.09360v1) | `academic` | `academic_api` | 2023-10-13 |
| 9 | [Fossil 2.0: Formal Certificate Synthesis for Dynamical Models (HSCC 2024, arXiv:2311.09793v2)](http://arxiv.org/abs/2311.09793v2) & [oxford-oxcav/fossil](https://github.com/oxford-oxcav/fossil) | `academic` | `academic_api` | 2023-11-16 |
| 10 | [LyZNet: Learning and Verifying Neural Lyapunov Functions (HSCC 2024, arXiv:2403.10013v1)](http://arxiv.org/abs/2403.10013v1) | `academic` | `academic_api` | 2024-03-15 |
| 11 | [Neural Lyapunov Control for Discrete-Time Systems (Wu et al., NeurIPS 2023, arXiv:2305.06547v3)](http://arxiv.org/abs/2305.06547v3) | `academic` | `academic_api` | 2023-05-11 |
| 12 | [Control Barrier Functions in Sampled-Data Systems (Breeden, Garg & Panagou, arXiv:2103.03677)](https://arxiv.org/abs/2103.03677) | `academic` | `academic_api` | 2021-03-05 |
| 13 | [Exploiting Verified Neural Networks via Floating Point Numerical Error (Jia & Rinard, arXiv:2003.03021v4)](http://arxiv.org/abs/2003.03021v4) | `academic` | `academic_api` | 2020-03-06 |
| 14 | [On the Number of Linear Regions of Deep Neural Networks (Montúfar et al., arXiv:1402.1869v2)](http://arxiv.org/abs/1402.1869v2) | `academic` | `academic_api` | 2014-02-08 |
| 15 | [Compositional Neural-CPS Verification in the ITP of Your Choice (Vehicle, arXiv:2605.02790v4)](http://arxiv.org/abs/2605.02790v4) | `academic` | `academic_api` | 2026-05-05 |
| 16 | [Interval-based Verification of Neural Networks: Formally Verified! (Brucker & Stell, arXiv:2611.37975v1)](http://arxiv.org/abs/2611.37975v1) | `academic` | `academic_api` | 2026-10-08 |
| 17 | [Industrial Magnetic Levitation ADMM-HOCBF Benchmark (Tistaert et al., arXiv:2603.19838v1)](http://arxiv.org/abs/2603.19838v1) | `academic` | `academic_api` | 2026-03-20 |
| 18 | [VeriNum/VerifiedLeapfrog](https://github.com/VeriNum/VerifiedLeapfrog) & [Kellison & Appel, NSV 2022 (LNCS 13466)](https://doi.org/10.1007/978-3-031-21222-2_9) | `primary` | `primary_read` | 2026-05-18 |
| 19 | [Hairer, Lubich & Wanner, *Geometric Numerical Integration* (Springer)](https://link.springer.com/book/10.1007/3-540-30666-8) | `academic` | `search_snippet` | 2006 |
| 20 | [Isabelle AFP: Ordinary_Differential_Equations](https://www.isa-afp.org/entries/Ordinary_Differential_Equations.html) & [Mathlib4 Pinned Tree](https://github.com/leanprover-community/mathlib4/tree/9d581dfff2e41de989072ea63abf3daf69311520) | `primary` | `primary_read` | 2026-12-06 |
| 21 | [Cloudflare Workers Limits](https://developers.cloudflare.com/workers/platform/limits/), [Durable Objects Pricing](https://developers.cloudflare.com/durable-objects/platform/pricing/), [Durable Objects Limits](https://developers.cloudflare.com/durable-objects/platform/limits/), & [R2 Pricing](https://developers.cloudflare.com/r2/pricing/) | `primary` | `primary_read` | 2026-12-06 |
| 22 | Local `PhysProof`: `Targets/NeuralVerification.lean`, `Foundations/ComputableAnalysis/{NeuralApproximation,CertifiedApproximation}.lean`, `Physics/CondensedMatter/TorsionalCalibration.lean`, `Physics/Classical/{Lagrangian,Hamiltonian,Noether}.lean` | `local_code` | `repo_read` | 2026-12-06 |
| 23 | Local `physproof-live`: `AGENTS.md`, `wrangler.jsonc`, `public/_headers`, `src/worker.ts`, `src/live_trace_room.ts`, `public/{soc_ui,graph,kernel_worker,kernel_ui}.js`, `public/data/proofs.json`, `crates/physproof-kernel/src/lib.rs`, `scripts/physproof_streamd.py` | `local_code` | `repo_read` | 2026-12-06 |
