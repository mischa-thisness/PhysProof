# The Zeta, Quantum Chaos & Multipartite Entanglement Lab (`#lab/zeta`) — Four-Wave Clean-Room Execution Master Plan

**Workspace:** `PhysProof` (`CC0-1.0`) ↔ `physproof-live` (`MIT`, `https://physproof.thisness.us/#lab/zeta`) ↔ `physproof-forge` (`MIT` Gate-0 Pins)  
**Date:** `2026-12-14` · **Status:** Ratified Four-Wave Execution Blueprint (`W0 → W1 → W2 → W3`) — Grounded in Deep Research [`DR-20261214-6434`](../research/DR-20261214-6434_rh_quantum_chaos_atg_physproof.md) (Grade A, `95%`), Governed by Executive Council [`CNL-20261214-1A9F`](../council/CNL-20261214-1A9F_rh_quantum_chaos_pivot.md) (`PIVOT`, `94%`, `7/7` Substantive), and Operationalized in [`2026-12-14_zeta_quantum_chaos_lab_launch_prompts.md`](2026-12-14_zeta_quantum_chaos_lab_launch_prompts.md)

> [!IMPORTANT]
> **Core Architectural Mandate:** Steven Strogatz's December 13, 2026 synthesis raises a profound mathematical question—how Weil/Grothendieck cohomology, Montgomery–Dyson random-matrix repulsion, Berry–Keating quantum chaos, Deninger foliated flows, Connes noncommutative trace formulas, Scholze $\mathbb{F}_1$ geometry, and December 2026 Arithmetic Tensor Geometry (ATG) relate—while conflating two distinct AI formalization lineages that both fail `PhysProof`'s [`TRUST.md`](../../TRUST.md) adoption gates (`G2` human analytic-number-theory peer audit and `G5` Lean `v4.36.0` cache parity). Per [`CNL-20261214-1A9F`](../council/CNL-20261214-1A9F_rh_quantum_chaos_pivot.md), `PhysProof` freezes [`RiemannHypothesis.lean`](../../PhysProof/Targets/RiemannHypothesis.lean) (`359` LOC), locks unconfined `.placeholder` axiom carriers and existing [`BerryKeatingDilation`](../../PhysProof/ThirdParty/DeepMind/BerryKeatingDilation/Dilation.lean) spectral no-gos in [`RootGates.lean`](../../PhysProof/Validation/RootGates.lean) (**Wave 0**), formalizes two domain-honest, `100%` clean-room `CC0-1.0` quantum-information and determinantal point-process leaves in `PhysProof/Physics/Quantum/` (**Wave 1**), atomically verifies them through Google Colab High-RAM and blind 3-mode `/lean-audit` (**Wave 2**), and chronicles every real hypothesis, Lean 4 blocker, falsified conjecture, mathematical pivot, and kernel proof live on **`https://physproof.thisness.us/#lab/zeta`** (**Waves 0–3**).

---

## 1. Scientific Ground Truth, 7-Perspective Obstruction Map & `TRUST.md` Firewalls

### 1.1 Strogatz's 7 Perspectives vs. Kernel-Audited Reality (`DR-20261214-6434`)

| # | Perspective in Strogatz's Synthesis | Exact Mathematical Mechanism | Proved Obstruction / Bridge Status (`2026-12-14`) | `PhysProof` & `#lab/zeta` Disposition |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **Weil & Grothendieck** *(Geometry & Cohomology)* | Frobenius action on $\ell$-adic étale cohomology $H^1(\overline{C}, \mathbb{Q}_\ell)$ over $\mathbb{F}_q$. | Over $\operatorname{Spec}\mathbb{Z}$, archimedean valuation breaks finiteness of cohomology dimensions; Stepanov's elementary method bypasses cohomology ("proof of the second kind"). | Documented in `#lab/zeta` 7-Perspective Obstruction Atlas; zero faux-cohomology stubs. |
| **2** | **Montgomery & Dyson** *(Random-Matrix Pair Correlation)* | Unfolded sine kernel $K_{\sin}(r) = \operatorname{sinc}(\pi r)$, 2-point repulsion $1 - \operatorname{sinc}^2(\pi r) = \frac{\pi^2}{3}r^2 + O(r^4)$, and tent Fourier form factor $\Lambda(\alpha)$. | Arithmetic Montgomery pair correlation remains conditional (`MontgomeryPairCorrelationHolds.placeholder`); free-fermion Slater 2-point projection DPP and Plancherel tent $\leftrightarrow \operatorname{sinc}^2$ duality are unconditionally provable clean-room. | **Wave 0:** Lock `.placeholder` carrier in [`RootGates.lean`](../../PhysProof/Validation/RootGates.lean).<br>**Wave 1 Leaf 2:** `PhysProof/Physics/Quantum/FermionSineDPP.lean` (`0` `cue_*` / `montgomery_*` inflation) + `ui.wasm` Explorer 1. |
| **3** | **Berry & Keating** *($xp$ Quantum Chaos)* | Weyl-symmetrized dilation generator $H_{\mathrm{BK}} = \frac{1}{2}(xp + px) = -i(x\partial_x + \frac{1}{2})$ on $L^2(\mathbb{R}_+)$. | Self-adjoint dilation closure is unitarily a shift on $L^2(\mathbb{R})$ with **purely absolutely continuous spectrum** (`pointSpectrum = ∅`), and semiclassical smooth phase-space counting disagrees in sign with oscillating prime terms. | **Wave 0:** Pin existing public theorems in [`Dilation.lean`](../../PhysProof/ThirdParty/DeepMind/BerryKeatingDilation/Dilation.lean) & [`MissingEigenstates.lean`](../../PhysProof/ThirdParty/DeepMind/BerryKeatingDilation/MissingEigenstates.lean) via `assert_pure_kernel` (`A-3` duplicate rejected). |
| **4** | **Deninger** *(Foliated Dynamical Flows)* | Leafwise cohomology $H^\bullet_{\mathcal{F}}(X)$ with Ruelle/Guillemin trace formula matching Weil's explicit formula. | No archimedean-complete foliated dynamical space $(X, \mathcal{F}, \phi_t)$ over $\operatorname{Spec}\mathbb{Z}$ with Hodge-star positivity has been constructed (`arXiv:2301.11643`). | Documented in `#lab/zeta` 7-Perspective Obstruction Atlas; zero speculative foliation axioms. |
| **5** | **Connes** *(Adelic Noncommutative Geometry)* | Adelic scaling action on $\mathbb{A}_K / K^\times$, Weil quadratic form positivity, and prolate spheroidal UV-IR cutoff operators. | `ConnesTraceFormulaHolds.placeholder` remains frontier; Clause `1e` ($L^2[-1,1]$ Slepian–Connes compact operator equivalence) hits a `200–400+` LOC Paley–Wiener blowup (`F5`). | **Wave 0:** Lock `ConnesTraceFormulaHolds.placeholder` carrier in [`RootGates.lean`](../../PhysProof/Validation/RootGates.lean); Clause `1e` hard-cut. |
| **6** | **Scholze & Fargues** *(Absolute Shtukas / $\mathbb{F}_1$)* | Moduli of $p$-adic shtukas on the Fargues–Fontaine curve vs. hypothetical global absolute shtukas over $\operatorname{Spec}\mathbb{Z}$. | Alpöge's Dec 7 `"absolute shtuki"` tarball (`All Rights Reserved`) has `41` `sorry`s and `0` proof terms; OpenAI's Dec 12 ERH closure uses **zero** shtukas. | Hard provenance & `sorry` block; documented transparently in `#lab/zeta` Dispatch `#1`. |
| **7** | **Arithmetic Tensor Geometry & Quantum Information** | Planar `0/1` placed tensors (`ColdPrice`, mean-width temperature $W(S)$) vs. clean-room multipartite quantum Gram channels, GHZ SSA, and SLOCC filtering. | Upstream `openai/math` (`v4.34.1`, `Apache-2.0`, `199,784` LOC, `0` `.olean` cache) and `hexagon:2612.01637v1` (`CC BY-NC-ND 4.0`, AI-generated) fail `G2` & `G5`. Meanwhile, single-copy SLOCC marginal `Sᵥₙ` monotonicity is **mathematically false** (Bennett's 1996 Procrustean filter increases `Sᵥₙ` to $\ln 2$). | **Wave 1 Leaf 1:** Clean-room `CC0-1.0` `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean` (`Sᵥₙ_prod`, `hadamardChannel` DPI, ternary GHZ SSA, SLOCC rank monotonicity + Procrustean 2-qubit `Sᵥₙ` counterexample, 2-prime box vs. cutoff) + `ui.wasm` Explorer 2. |

### 1.2 Non-Negotiable Epistemic, Clean-Room & Hygiene Guardrails (`CNL-20261214-1A9F`)

1. **Frozen Surfaces & Exact Baseline Locks:**
   - [`PhysProof/Targets/RiemannHypothesis.lean`](../../PhysProof/Targets/RiemannHypothesis.lean) (`359` LOC) and `lakefile.toml` stay **100% untouched** (`Gate G6` HARD NO-GO).
   - [`PhysProof/Validation/HeadlineScopeLedger.lean`](../../PhysProof/Validation/HeadlineScopeLedger.lean) stays untouched at **`38` headlines** (`0` new `PP-XXXX` headlines, `0` new `nanoda_lib` Wasm NDJSON closures in `proofs.json`).
   - `0` new axioms (project axioms locked at **`79`**, vendored axioms **`0`**), `0` `sorry`s (`12` permanent-`sorry` modules in [`PermanentSorryRegistry.lean`](../../PhysProof/Validation/PermanentSorryRegistry.lean) untouched), `0` forbidden escape hatches (`implemented_by`, `csimp`, `@[extern]`, `unsafe`, `debug.skipKernelTC`, `trustedArith`, `bv_decide`, `Lean.ofReduceBool`; `native_decide` stays `<= 24`), and `unusedPhysicsHyp` stays locked at **`28` errors** (`17` `@[nolint]`, `14` anonymous Prop-hyps, `176` `_`-prefixed Prop-hyps).
   - **Typed `sorry` / Abort Over Weakened Statements:** Never weaken a theorem statement, add vacuous premises, or silence hypotheses with `_` to compile.
2. **Zero-Tolerance `CC0-1.0` Clean-Room Firewall:**
   - **Strictly Blacklisted Sources (Zero Code/Identifier/Skeleton Adaptation):**
     1. Tokuhiro Eto, `hexagon:2612.01637v1` (`CC BY-NC-ND 4.0`).
     2. Levent Alpöge, `alpo.ge/statements_only.tar.gz` (`All Rights Reserved`) and `lsernau/grh-lean` / `leanprover-community/riemann-hypothesis`.
     3. OpenAI `github.com/openai/math` (`Apache-2.0`, `Price/Defs.lean`, Families `379–384`).
     4. Internal `Apache-2.0` third-party or derived modules (`PhysProof/ThirdParty/DeepMind/BerryKeatingDilation/*` `private` helpers, `PhysProof/Physics/Quantum/GridState.lean`, `PhysProof/Mathlib/SchurHadamard.lean`, `PhysProof/ThirdParty/DeepMind/PaperLib/*`).
   - **Whitelisted Clean-Room Classical References:** Schur (1911), Gaudin (1961) / Mehta (1960), Dyson (1962), Strassen (1988), Beslin–Ligh (1989), Bennett–Bernstein–Popescu–Schumacher (*Phys. Rev. A* 53, 2046, 1996), and Christandl–Vrana–Zuiddam (*J. Amer. Math. Soc.* 36, 2023), built solely on `CC0-1.0` `PhysProof/QuantumInfo/*`, `PhysProof/Mathlib/IteratedTensor.lean`, Mathlib `v4.36.0`, and `TauCeti`.
3. **Warrant-Fidelity Identifier Ban & Pure-Lean Minimalism:**
   - **Banned Identifiers:** `cue_*`, `bostConnes_*`, `montgomery_*`, `connes_*`, `atg_*`, `coldPrice_*`, `erh_*`, `gapSpacing_*` are mechanically prohibited across all new filenames and declaration names.
   - **Pure-Lean Hygiene:** Every new `.lean` file carries **one** 1-line `/-! <Title> — <Summary>. -/` immediately after `import`, **`0` `--` line comments**, **`0` non-`#guard_msgs` `/--` docstrings**, **`0` stray `#check`/`#print axioms`**, and **`0` scratch/helper files inside the git worktree**.

---

## 2. Four-Wave Execution Architecture (`W0 → W1 → W2 → W3`) & Swarm File Ownership

```mermaid
flowchart LR
    W0["Wave 0: Live #lab/zeta + Stage 0 (A-0)\nphysproof-live: #lab/zeta + Wasm + Dispatches #1-#4\nPhysProof: RootGates.lean <=14 LOC (0 new decls)"]
    W1A["Wave 1A: Leaf 1 (Clean-Room CC0-1.0)\nMultipartiteGramEntropy.lean (<=260 LOC, <=90s)\n+ Live #lab/zeta Blocker/Pivot Dispatches"]
    W1B["Wave 1B: Leaf 2 (Clean-Room CC0-1.0)\nFermionSineDPP.lean (<=260 LOC, <=90s, 1e cut)\n+ Live #lab/zeta Blocker/Pivot Dispatches"]
    W2["Wave 2: Atomic Barrel Merge & Blind Audit\nAll.lean + Single RootGates.lean:243 Pin Update\nColab Full Build + Blind 3-Mode /lean-audit (3/3)"]
    W3["Wave 3: Victory Chronicle, DOCS & Closeout\n#lab/zeta Final Status Pills + docs_catalog.js\nCHANGELOG + Zero-PII Audit + Cortex 2.0 + Signed Git"]

    W0 --> W1A
    W0 --> W1B
    W1A --> W2
    W1B --> W2
    W2 --> W3
```

### Non-Colliding Swarm Ownership Matrix

| Swarm Role | Workspace Mode | Exclusive File Ownership | Primary Responsibilities Across Waves 0–3 |
| :--- | :---: | :--- | :--- |
| **`coordinator`** | `inherit` (`PhysProof`) | `PhysProof/Validation/RootGates.lean`, `PhysProof/All.lean`, git integration | Loads `swarm_pane`, runs pre-flight git & Colab checks, lands **Wave 0** `A-0` in `RootGates.lean`, merges verified Wave 1 leaves atomically into `All.lean` + `RootGates.lean` in **Wave 2**, runs Cortex 2.0 closure and SSH-signed commits in **Wave 3**. |
| **`live-observatory`** | `inherit` (`physproof-live`) | `physproof-live` (`public/lab_zeta.{js,css}`, `public/data/lab-zeta.json`, `src/lab_zeta_guard.ts`, `crates/physproof-ui`, `public/{app,lab,palette,docs_catalog}.js`, `src/worker.ts`) | Ships **`https://physproof.thisness.us/#lab/zeta`** live in **Wave 0** (`+0 B` on `/`, composing additively with `#lab/pi` and `#lab/quest`), acts as the **Live Scientific Journalist** pushing real-time append-only dispatches (`PUT` `lab/zeta-manifest.json` + `room=lab`) throughout **Waves 1–3**, and syncs `DOCS ▾` in **Wave 3**. |
| **`leaf1-gram-entropy`** | `share` (`PhysProof`) | `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean` *(standalone in Wave 1; `0` `All.lean` edits)* | Authors clean-room `CC0-1.0` Leaf 1 via `/theorem-solve` (`rsi_guard.py pin`, `patience = 3`), streams real Lean blockers & solutions to `@live-observatory`, verifies standalone Colab `-Dprofiler=true` (`<= 90 s`, `<= 16 GiB` RSS, `<= 260` LOC). |
| **`leaf2-fermion-dpp`** | `share` (`PhysProof`) | `PhysProof/Physics/Quantum/FermionSineDPP.lean` *(standalone in Wave 1; `0` `All.lean` edits)* | Authors clean-room `CC0-1.0` Leaf 2 (Clauses `1a–1d`, `1e` hard-cut) via `/theorem-solve` (`rsi_guard.py pin`, `patience = 3`), streams real Lean/`TauCeti` blockers & solutions to `@live-observatory`, verifies standalone Colab `-Dprofiler=true` (`<= 90 s`, `<= 16 GiB` RSS, `<= 260` LOC). |
| **`docs-publisher`** | `share` (`PhysProof`) | `PhysProof/docs/**`, `PhysProof/CHANGELOG.md` | Maintains zero-PII documentation parity (`DR-20261214-6434`, `CNL-20261214-1A9F`, execution blueprints, `docs/README.md`, `CHANGELOG.md`) verified by `publish_session_docs.py audit`. |
| **`blind-auditor`** | `inherit` (read-only) | Read-only audit across `PhysProof` & `physproof-live` | Runs `lean_epistemic_scan.py --fail-on-bypass`, `check_lean_hygiene.py --vendor-audit`, banned-identifier scan, `CC0-1.0` provenance audit, `privacy_scan.py`, and independent blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`), emitting audit dispatches to `#lab/zeta`. |
| **`monitor`** | `inherit` | Swarm board liveness | Dedicated `swarm_monitor` worker preventing multi-agent stalls. |

---

## 3. Wave 0 Unabridged Specification — `#lab/zeta` Production Subpage & Stage 0 (`A-0`) Confinement

### 3.1 `physproof-live`: `#lab/zeta` Subpage, Wasm Explorers & Append-Only R2 Plumbing

1. **Zero-Cold-Boot Single-URL `/` Invariants:**
   - `/` initial payload stays at **`+0 B`** (`< 20 ms` cold paint; `#index` 6-cell HUD completely untouched).
   - Strict CSP (`script-src 'self' 'wasm-unsafe-eval'`), OLED `#000000` × neon instrument aesthetic, zero JS frameworks, zero inline `style=` attributes, and zero `innerHTML` (`domEl` and `svgEl` constructors only, matching `public/lab_pi.js`).
   - **Additive Coexistence:** Inspect `git status` and existing `#lab/pi` (`9d39fc4`) and `#lab/quest` (`27b0e1d`, which already added `'lab'` to `ALLOWED_ROOMS`) in `physproof-live` first—preserve all sibling routes, Wasm exports, and CSS tokens without clobbering.
2. **Routing & Lazy-Loading (`public/app.js`, `public/lab.js`, `public/palette.js`):**
   - Extend `parseLabHash` in `public/app.js` to accept `'zeta'` (`#lab/zeta`).
   - Add the `ZETA & CHAOS` sub-tab to `#lab`'s top navigation bar in `public/lab.js` alongside `BELL`, `LANDAUER`, `CRYPTO`, `SPECTRAL`, `π LAB`, and `QUEST`.
   - Register `#lab/zeta` (`The Zeta, Quantum Chaos & Multipartite Entanglement Lab`) in `public/palette.js` (`Ctrl+K` / `Cmd+K`).
   - Lazy-load `public/lab_zeta.js`, `public/lab_zeta.css`, and `/lab-zeta.json` only when `#lab/zeta` is visited.
3. **Fail-Closed Append-Only R2 Manifest Guard (`src/lab_zeta_guard.ts` + `src/worker.ts`):**
   - Implement `processLabZetaManifestPut` in `src/lab_zeta_guard.ts` (modeled 1:1 on `src/lab_pi_guard.ts`):
     - Enforce `schema: "ppl-lab-zeta-v1"`, `append_only: true`, strictly increasing integer `seq` (`next.seq > prev.seq`), and immutable prior `dispatches[]` (`next.dispatches.length >= prev.dispatches.length` with byte-identical IDs/timestamps/payloads on all existing prefix entries; return HTTP `409 Conflict` on any truncation, deletion, or retroactive rewrite).
   - Wire `GET /lab-zeta.json` (reading R2 `lab/zeta-manifest.json` with graceful fallback to static `public/data/lab-zeta.json`) and Bearer-authenticated `PUT /` (`X-PhysProof-File: lab/zeta-manifest.json` or `lab-zeta.json`) into `src/worker.ts`, invoking `purgeEdgeCache(url.origin, ['/lab-zeta.json'])` on every accepted `PUT` so live dispatches appear on `https://physproof.thisness.us/#lab/zeta` in `< 1 s` without redeploying the Cloudflare Worker.
   - Add unit tests in `physproof-live` verifying initial bootstrap, valid append-only dispatch increments, and HTTP `409` rejection of dispatch deletion, ID mutation, or `seq` rollback.
4. **6-Part Creative Scientific Dispatch Architecture & Live `15 s` Polling:**
   - Include a live `15 s` auto-refresh toggle polling `/lab-zeta.json` and `/?log=live&room=lab` (filtered for `MultipartiteGramEntropy|FermionSineDPP|BerryKeating|\[ZETA-LAB\]`), lighting up an unseen-dispatch pulse pill whenever a new card arrives.
   - Every dispatch card renders **6 vivid, candid sections** combining scientific wit, accessible physical intuition, and exact kernel metrics:
     1. **`1 · HYPOTHESIS / TARGET ON THE BENCH`** — Exact mathematical conjecture, theorem signature, or physical mechanism under attack.
     2. **`2 · WHY IT'S COOL (THE BIG PICTURE)`** — Plain-English story connecting Strogatz's 7 RH perspectives, Dyson fermion antibunching, or multipartite quantum entanglement.
     3. **`3 · THE BLOCKER / WHAT ACTUALLY BROKE`** — Unvarnished engineering and mathematical truth: exact Lean 4 type/coercion mismatch, missing `[DecidableEq]` binder, `TauCeti` `AEEqFun` friction, elaboration hotspot, or falsified theorem statement.
     4. **`4 · THE AHA & SOLUTION PIVOT`** — Exact counterexample construction, algebraic factorization, or sideways internal-lemma pivot that broke through the wall.
     5. **`5 · HARD KERNEL & COLAB EVIDENCE`** — Lean 4 module & declaration names, `#print axioms` purity, LOC, Google Colab `-Dprofiler=true` wall seconds & peak GiB RSS, and 1-click `#source` viewer deep link.
     6. **`6 · WHAT THE SWARM IS ATTACKING NEXT`** — Immediate next proof or audit target on the board.
   - **Seed Dispatches `#1–#4` Immediately in Wave 0:**
     - **Dispatch `#1` (`LINEAGE & BYPASS DISCOVERY`):** Disentangling Alpöge's Anthropic CM theta-lift RH/GRH vs. OpenAI's Dec 12 `199,784`-LOC `v4.34.1` Family 384 planar `0/1` Arithmetic Tensor Geometry ERH; Alexander Gamburd's *"Proof of the Second Kind"* diagnosis (why Stepanov/Dwork soft tensor rank constrains zero locations while bypassing cohomology, Hilbert–Pólya operators, and absolute shtukas); and why Gates `G2` (`0` human analytic-NT peer audits) & `G5` (`v4.34.1` vs `v4.36.0` vs `v4.37.0-rc1`) keep `riemann_hypothesis_axiom` frozen.
     - **Dispatch `#2` (`FALSIFIED CONJECTURE → PROCRUSTEAN PIVOT`):** Catching a mathematically false theorem before writing a line of Lean—why single-copy marginal von Neumann entropy $S_{\mathrm{vN}}(\rho_A)$ is **not** monotone under trace-decreasing SLOCC local filtering, demonstrated by Bennett's 1996 Procrustean filter $\operatorname{diag}(4/5, 3/5) \otimes I$ concentrating $\frac{3}{5}|00\rangle + \frac{4}{5}|11\rangle$ into a maximally entangled Bell state ($S_{\mathrm{vN}} \uparrow \ln 2$) while discrete Schmidt rank stays bounded by `2`.
     - **Dispatch `#3` (`HIDDEN ASSET CATCH & PALEY-WIENER AMPUTATION`):** Discovering [`BerryKeatingDilation/Dilation.lean`](../../PhysProof/ThirdParty/DeepMind/BerryKeatingDilation/Dilation.lean#L615) already publicly proves `pointSpectrum_dilationClosure = ∅` (converting `BerryKeatingSignObstruction.lean` into `0`-declaration `RootGates.lean` pins) and severing the `400`-LOC Slepian–Connes Paley–Wiener trap (Clause `1e`) from the `~80`-LOC `TauCeti` $L^1 \cap L^2$ boxcar-tent Plancherel identity (Clause `1d`).
     - **Dispatch `#4` (`STAGE 0 CARRIER CONFINEMENT`):** Live verification telemetry from locking `MontgomeryPairCorrelationHolds.placeholder` and `ConnesTraceFormulaHolds.placeholder` plus `5` `BerryKeatingDilation` pure-kernel pins in [`RootGates.lean`](../../PhysProof/Validation/RootGates.lean) with `0` `#guard_msgs` declaration drift.
5. **Two Bare-Metal `#![no_std]` Rust Wasm (`crates/physproof-ui` → `ui.wasm`) Interactive Explorers:**
   - **Explorer 1 — 1D Ring Fermion Slater DPP & Dyson Sine-Kernel Wasm Bench:** Interactive fermion count $N \in [2, 128]$ evaluated in `ui.wasm` (`< 2 ms`), plotting finite-$N$ Slater 2-point correlation $R_2^{(N)}(0, r/N) = 1 - \left(\frac{\sin(\pi r)}{N \sin(\pi r / N)}\right)^2$ carving out the Pauli exclusion hole $R_2(0) = 0$ and quadratic $\frac{\pi^2}{3}r^2$ repulsion (contrasted against flat Poisson coincidence $R_{2,\mathrm{Pois}} \equiv 1$) as $N \to \infty$ converges to $1 - \operatorname{sinc}^2(\pi r)$, paired with the Plancherel tent form-factor $\Lambda(\alpha) \leftrightarrow \operatorname{sinc}^2(\pi r)$ SVG curve.
   - **Explorer 2 — Procrustean 2-Qubit SLOCC Filter & Prime-Cutoff Entanglement Bench:** Interactive state angle $\theta \in (0, \pi/4)$ ($\cos\theta\,|00\rangle + \sin\theta\,|11\rangle$) and local filter parameter slider running in `ui.wasm`, plotting post-selected marginal entropy $S_{\mathrm{vN}}(\rho'_A)$ **climbing to $\ln 2$ (`1.000 bit`) while discrete marginal rank stays `2`** (contrasted against trace-preserving Schur–Hadamard `hadamardChannel` dephasing), alongside the `Fin 3 × Fin 2` ($2^a 3^b \le C$) multiplicative prime-box ($I(A:B) = 0$) vs. additive-cutoff ($C = 6 \implies I(A:B) > 0$) entanglement inspector.

### 3.2 `PhysProof` Stage 0 (`A-0`): Zero-Declaration Carrier Locks & `BerryKeatingDilation` Pins

Edit [`PhysProof/Validation/RootGates.lean`](../../PhysProof/Validation/RootGates.lean) (`<= 14` LOC total, **`0` new declarations**, **`0` drift** on line 243's `Found 28 errors in 64415 declarations (plus 50422 automatically generated ones)` `#guard_msgs` pin):

1. **Clause `0a` (Immediately after line 30 of `RootGates.lean`):**
   ```lean
   assert_axiom_carriers_confined
     PhysProof.RiemannHypothesis.MontgomeryPairCorrelationHolds.placeholder to
     PhysProof.RiemannHypothesis.MontgomeryPairCorrelationHolds.placeholder
     PhysProof.RiemannHypothesis.montgomeryPairCorrelation
   assert_axiom_carriers_confined
     PhysProof.RiemannHypothesis.ConnesTraceFormulaHolds.placeholder to
     PhysProof.RiemannHypothesis.ConnesTraceFormulaHolds.placeholder
     PhysProof.RiemannHypothesis.connesTraceFormula
   ```
2. **Clause `0b` (Immediately after line 382 of `RootGates.lean`):**
   ```lean
   assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.pointSpectrum_dilationClosure
   assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.pointSpectrum_freeBbmRealization
   assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.purePointSubspace_dilationClosure
   assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.isPurelyAbsolutelyContinuousOn_dilationClosure
   assert_pure_kernel PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.not_isStrictHermiteBiehler_deBrangesXiCandidate
   ```
3. **Wave 0 Gate (`GW0`):** Verify `RootGates.lean` on Google Colab High-RAM via `physproof-colab check PhysProof/Validation/RootGates.lean` (`EXIT 0`, `0` `#guard_msgs` drift), verify `npm run verify` + `scripts/privacy_scan.py` (`0` hits) in `physproof-live`, confirm `https://physproof.thisness.us/#lab/zeta` returns HTTP `200`, and publish Dispatch `#4` live.

---

## 4. Wave 1 Unabridged Specification — Parallel Clean-Room `CC0-1.0` Quantum Leaves & Real-Time `#lab/zeta` Dispatches

> [!IMPORTANT]
> **Standalone Elaboration & Live Dispatch Discipline in Wave 1:**
> 1. Both leaves (`MultipartiteGramEntropy.lean` and `FermionSineDPP.lean`) are authored and `-Dprofiler=true`-verified **completely standalone** on `physproof-colab` in Wave 1 — **do NOT touch `PhysProof/All.lean` or `PhysProof/Validation/RootGates.lean` during Wave 1**.
> 2. Pin the target cone upfront (`physproof-forge/guards/rsi_guard.py pin`), run `/theorem-solve` discipline with `patience = 3` on irreducible obstructions (honest abort/cut over statement weakening), and enforce per-leaf budgets: **`<= 260` LOC**, **`<= 90 s` Colab `-Dprofiler=true` wall time**, and **`<= 16 GiB` peak RSS**.
> 3. **Real-Time `#lab/zeta` Dispatches Are Mandatory During Wave 1:** Whenever `leaf1-gram-entropy` or `leaf2-fermion-dpp` hits a real Lean 4 type/elaboration blocker, discovers a sideways lemma pivot, or lands a section/clause on Colab, it messages `@live-observatory` immediately so Dispatches `#5, #6, #7, ...` stream live to `https://physproof.thisness.us/#lab/zeta` while Wave 1 is running.

### 4.1 Wave 1A — Leaf 1: `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean` (`<= 260` LOC)

- **1-Line Header:** `/-! Multipartite Gram Entropy — Tensor entropy additivity, Schur-Hadamard CPTP channels, tripartite GHZ strong subadditivity, SLOCC rank monotonicity vs Procrustean entropy concentration, and prime-box vs cutoff entanglement. -/`
- **Whitelisted Imports Only:**
  - `Mathlib.Analysis.Matrix.Order` (consumes `Matrix.PosSemidef.hadamard` directly from Mathlib `v4.36.0`)
  - [`PhysProof.QuantumInfo.VonNeumann`](../../PhysProof/QuantumInfo/VonNeumann.lean), [`PhysProof.QuantumInfo.Channel`](../../PhysProof/QuantumInfo/Channel.lean), [`PhysProof.QuantumInfo.DPI`](../../PhysProof/QuantumInfo/DPI.lean), [`PhysProof.QuantumInfo.SSA`](../../PhysProof/QuantumInfo/SSA.lean), [`PhysProof.QuantumInfo.Entanglement`](../../PhysProof/QuantumInfo/Entanglement.lean)
  - `PhysProof.Util.AssertPureKernel`, `Mathlib.Util.AssertNoSorry`
- **Section 1 — Hoist-Ready General Quantum-Information Primitives (`0` Arithmetic Types):**
  1. **Shannon & von Neumann Tensor Additivity:**
     - Prove `Hₛ_prod` on product probability distributions and `Sᵥₙ_prod (ρ : MState d₁) (σ : MState d₂) : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ` consuming `MState.spectrum_prod` ([`MState.lean`](../../PhysProof/QuantumInfo/MState.lean#L424)) and trace-one probability normalization $\sum_i p_i = 1, \sum_j q_j = 1 \implies -\sum_{i,j} (p_i q_j)\ln(p_i q_j) = -\sum_i p_i \ln p_i - \sum_j q_j \ln q_j$ (handling $p_i = 0$ / $q_j = 0$ cleanly via `0 * log 0 = 0`).
     - Deduce `qMutualInfo_prod_eq_zero (ρ : MState d₁) (σ : MState d₂) : qMutualInfo (ρ ⊗ᴹ σ) = 0` via `MState.traceLeft_prod_eq` and `MState.traceRight_prod_eq`.
  2. **Schur–Hadamard Correlation Channel (`hadamardChannel`):**
     - For `[Fintype d] [DecidableEq d]` and `C : Matrix d d ℂ` with `hPSD : C.PosSemidef` and `hDiag : ∀ i, C i i = 1`, construct `hadamardChannel (C : Matrix d d ℂ) (hPSD : C.PosSemidef) (hDiag : ∀ i, C i i = 1) : CPTPMap d d` implementing $\Phi_C(X) = C \odot X$ (`Matrix.hadamard C X`).
     - *Proof Route:* Verify trace preservation directly from $\sum_i (C \odot X)_{ii} = \sum_i C_{ii} X_{ii} = \operatorname{Tr}(X)$, and verify complete positivity via [`CPTPMap.CPTP_of_choi_PSD_Tr`](../../PhysProof/QuantumInfo/Channel.lean) (observing the Choi matrix of $X \mapsto C \odot X$ is PSD by `Matrix.PosSemidef.hadamard` or diagonal-embedding blocks of $C$).
     - Connect `hadamardChannel` to [`qRelativeEnt_DPI`](../../PhysProof/QuantumInfo/DPI.lean) and [`sandwichedRenyiEntropy_DPI`](../../PhysProof/QuantumInfo/DPI.lean) (supplying `[DecidableEq d]` explicitly).
     - Prove unitality $\Phi_C(I) = I$ (not unitality on normalized `(1/D)I` suffices to apply `qRelativeEnt_DPI` against `MState.uniform`, instantly yielding `Sᵥₙ_le_hadamardChannel : Sᵥₙ ρ ≤ Sᵥₙ (hadamardChannel C hPSD hDiag ρ)`!).
     - *Boundary Controls:* Prove `hadamardChannel_ones_eq_id` ($C_{ij} = 1 \implies \Phi_C = \mathrm{id}$) and `hadamardChannel_one_eq_dephase` ($C = I_d \implies \Phi_{I_d}$ zeros all off-diagonal coherences).
- **Section 2 — Tripartite GHZ Strong Subadditivity & Single-Copy SLOCC Rank vs. Procrustean `Sᵥₙ` Counterexample:**
  1. **Ternary $r$-Level GHZ State (`ghz3Ket`):**
     - Define `ghz3Ket (r : ℕ) [NeZero r] : Ket (Fin r × Fin r × Fin r)` with amplitudes $r^{-1/2}$ on the tripartite diagonal `i = j ∧ j = k` (and `0` elsewhere), verifying `∑ x, ‖ghz3Ket r x‖^2 = 1`.
     - Prove single-party reduced state `(MState.pure (ghz3Ket r)).traceRight` (or `.traceLeft`) is maximally mixed `MState.uniform` on `Fin r` with `Sᵥₙ = Real.log r` (contrasted against `0` for `Ket.prod`), and instantiate [`Sᵥₙ_strong_subadditivity`](../../PhysProof/QuantumInfo/SSA.lean) on the tripartite state (`Fin r × Fin r × Fin r`, zero `Pi`-indexed `MState` infrastructure needed).
  2. **Bipartite Single-Copy SLOCC Discrete Marginal-Rank Monotonicity:**
     - For any bipartite state `ρ : MState (dA × dB)` and local operator $A : \text{Matrix } dA\, dA\, \mathbb{C}$ acting as $L = A \otimes_K I_{dB}$ with post-selection trace $p = \operatorname{Tr}(L \rho L^\dagger) > 0$, define the normalized post-selected state $\rho'$ and prove $\rho'_A = p^{-1} A \rho_A A^\dagger$ and `slocc_localFilter_marginalRank_le : (ρ'.traceRight).m.rank ≤ (ρ.traceRight).m.rank` via `Matrix.rank_mul_le`.
  3. **Mandatory Negative Control — Bennett's 2-Qubit Procrustean Local-Filtering Counterexample (`slocc_localFilter_Sᵥₙ_not_monotone`):**
     - Construct the concrete non-maximally entangled 2-qubit pure state $|\psi_{3,4}\rangle = \frac{3}{5}|00\rangle + \frac{4}{5}|11\rangle \in \text{Ket }(\text{Fin } 2 \times \text{Fin } 2)$ (marginal spectrum $\{9/25, 16/25\}$, strictly satisfying `Sᵥₙ ((MState.pure ψ₃₄).traceRight) < Real.log 2`) and the invertible local filter $A = \operatorname{diag}(4/5, 3/5)$ ($L = A \otimes_K I_2$, $\det A = 12/25 \neq 0$, success probability $p = 2 \cdot (12/25)^2 = 288/625 > 0$).
     - Prove that the normalized post-selected state equals the maximally entangled Bell state (`Ket.MES (Fin 2)`), whose reduced state on `Fin 2` is `MState.uniform` with `Sᵥₙ = Real.log 2`, thereby kernel-proving `∃ ψ A, Invertible A ∧ Sᵥₙ (ρ_A) < Sᵥₙ (ρ'_A)` — refuting single-copy SLOCC von Neumann entropy monotonicity.
- **Section 3 — Finite 2-Prime Multiplicative Box vs. Additive Cutoff Entanglement (`<= 60` LOC Sub-Cap):**
  1. **Multiplicative Prime-Box State (`Fin 3 × Fin 2`, representing $2^a 3^b$ with $a \in \{0,1,2\}, b \in \{0,1\}$):**
     - Prove the uniform (or Dirichlet-weighted $2^{-a s} 3^{-b s}$) multiplicative box pure state factors as `Ket.prod`, hence satisfies `MState.IsSeparable` and `qMutualInfo = 0`.
  2. **Additive Cutoff State ($2^a 3^b \le 6$ on `Fin 3 × Fin 2`):**
     - Imposing the additive cutoff $2^a 3^b \le 6$ retains the 5 pairs $\{(0,0)\mapsto 1,\; (1,0)\mapsto 2,\; (0,1)\mapsto 3,\; (2,0)\mapsto 4,\; (1,1)\mapsto 6\}$ and **excludes solely `(2,1)`** ($4 \times 3 = 12 > 6$).
     - Prove the normalized pure state $|\psi_{\le 6}\rangle$ (`amplitudes 1/√5` on the 5 valid pairs, `0` on `(2,1)`) is **not** a product state (`ψ(2,0) * ψ(0,1) = 1/5 ≠ 0 = ψ(2,1) * ψ(0,0)`), hence satisfies `¬ (MState.pure ψ_le6).IsSeparable` (via [`MState.pure_separable_iff_IsProd`](../../PhysProof/QuantumInfo/Entanglement.lean#L123)) and `0 < qMutualInfo (MState.pure ψ_le6)`.
- **Kernel Purity Pins:** End `MultipartiteGramEntropy.lean` with `assert_no_sorry` and `assert_pure_kernel` on every primary theorem (`Sᵥₙ_prod`, `qMutualInfo_prod_eq_zero`, `Sᵥₙ_le_hadamardChannel`, `slocc_localFilter_marginalRank_le`, `slocc_localFilter_Sᵥₙ_not_monotone`, `primeBox_isSeparable`, `primeCutoff6_not_isSeparable`).

### 4.2 Wave 1B — Leaf 2: `PhysProof/Physics/Quantum/FermionSineDPP.lean` (`<= 260` LOC, Clause `1e` HARD-CUT)

- **1-Line Header:** `/-! Fermion Sine-Kernel Determinantal Point Process — Free-fermion ring Slater 2-point correlation, Pauli antibunching vs Poisson control, unfolded sine-kernel quadratic repulsion, and boxcar-tent Plancherel duality. -/`
- **Whitelisted Imports Only:**
  - [`PhysProof.Mathlib.IteratedTensor`](../../PhysProof/Mathlib/IteratedTensor.lean) (`inner_antiTensor_antiTensor_eq_factorial_det`)
  - `Mathlib.Analysis.Fourier.LpSpace` (`Lp.fourierTransformₗᵢ`), `Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`
  - `TauCeti.Analysis.Fourier.LpSpace`, `TauCeti.Analysis.Fourier.Convolution`, `TauCeti.Analysis.Fourier.Inversion` (`Real.fourier_convolution_eq`)
  - `PhysProof.Util.AssertPureKernel`, `Mathlib.Util.AssertNoSorry`
- **Clause `1a` — Finite-$N$ 1D Ring Free-Fermion Slater 2-Point Projection DPP & Pauli Antibunching:**
  1. Define the $N$-mode 1D ring plane-wave kernel $K_N(x, y) = \sum_{k : \text{Fin } N} \phi_k(x)\,\overline{\phi_k(y)}$ ($\phi_k(x) = e^{2\pi i k x}$ on unit circle measure, or normalized discrete/continuous ring modes) and 2-fermion antisymmetric wedge state via [`IteratedTensor.antiTensor`](../../PhysProof/Mathlib/IteratedTensor.lean).
  2. Consume `inner_antiTensor_antiTensor_eq_factorial_det` at $n = 2$ to prove the exact 2-point Slater determinantal intensity $R_2^{(N)}(x, y) = K_N(x,x)K_N(y,y) - |K_N(x,y)|^2 = N^2 - |K_N(x,y)|^2$.
  3. Prove **DPP Positivity & Upper Envelope** via Cauchy–Schwarz: $0 \le R_2^{(N)}(x, y) \le K_N(x,x)K_N(y,y)$, and **Pauli Exclusion Node**: $R_2^{(N)}(x, x) = 0$.
  4. **Mandatory Negative Control (`fermionSlater_vs_poisson_coincidence`):** Define the normalized Poisson / distinguishable-particle 2-point coincidence rate $R_{2,\mathrm{Pois}}(x, y) = 1$ and prove $R_{2,\mathrm{Pois}}(x, x) = 1 > 0 = R_2^{(N)}(x, x)$ — establishing the fermionic antibunching twin to [`HongOuMandel.lean`](../../PhysProof/Physics/Quantum/HongOuMandel.lean).
- **Clauses `1b` & `1c` — Unfolded Sine-Kernel Limit & Quadratic Pair-Correlation Repulsion:**
  1. **Clause `1b` (Unfolded Scaling Limit):** For unfolded separation $r \in \mathbb{R}$ ($y - x = r / N$), prove the normalized correlation kernel limit $\frac{1}{N}|K_N(0, r/N)| \to |\operatorname{sinc}(\pi r)|$ and normalized 2-point correlation convergence $\frac{1}{N^2} R_2^{(N)}(0, r/N) \to 1 - (\operatorname{sinc}(\pi r))^2$ as $N \to \infty$ (via geometric-series closed form $\left|\frac{\sin(\pi r)}{N \sin(\pi r / N)}\right|$ and `Real.tendsto_sin_div_self` / `sinc`).
  2. **Clause `1c` (Quadratic 2-Point Level Repulsion):** Define `fermionSinePairCorrelation (r : ℝ) : ℝ := 1 - (Real.sinc (Real.pi * r)) ^ 2` and prove:
     - Exact node `fermionSinePairCorrelation 0 = 0` and universal bounds `0 ≤ fermionSinePairCorrelation r ∧ fermionSinePairCorrelation r ≤ 1`.
     - Explicit short-range **quadratic 2-point pair-correlation enclosure** (`fermionSineKernel_pairCorrelation_quadratic`): for $|r|$ in the short-range window (e.g., $|\pi r| \le 1$, or for all $r \in \mathbb{R}$ on the upper bound!), prove
       $$\frac{\pi^2}{3} r^2 - \frac{2\pi^4}{45} r^4 \le 1 - \operatorname{sinc}^2(\pi r) \le \frac{\pi^2}{3} r^2$$
       *(Proof tip: elementary alternating Taylor polynomial bounds $\theta - \frac{\theta^3}{6} \le \sin\theta \le \theta - \frac{\theta^3}{6} + \frac{\theta^5}{120}$ for $0 \le \theta \le 1$ give a fast, `< 35`-LOC, `0`-profiler-spike proof without heavy asymptotic filter machinery!)*
     - **Warrant Discipline:** Name every theorem strictly `fermionSine*` / `*pairCorrelation*` — zero `gapSpacing_*`, zero `cue_*`, zero `montgomery_*`.
- **Clause `1d` — $L^1 \cap L^2$ Boxcar/Tent $\leftrightarrow \operatorname{sinc}^2$ Plancherel Structure-Factor Duality (`<= 110` LOC / `<= +45 s` Sub-Cap):**
  1. For bandwidth $\lambda > 0$, define the compactly supported boxcar indicator $b_\lambda = \mathbf{1}_{[-\lambda, \lambda]} \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and tent self-convolution $\Lambda_{2\lambda}(t) = (b_\lambda \star b_\lambda)(t) = \max(2\lambda - |t|, 0)$.
  2. Prove via `Real.fourier_convolution_eq` (`TauCeti`) and `Lp.fourierTransformₗᵢ` (Mathlib `L^2` Plancherel linear isometry) that $\widehat{b_\lambda}(\xi) = 2\lambda\,\operatorname{sinc}(2\pi \lambda \xi)$, $\widehat{\Lambda_{2\lambda}}(\xi) = (\widehat{b_\lambda}(\xi))^2 = 4\lambda^2\,\operatorname{sinc}^2(2\pi \lambda \xi)$, and $\|b_\lambda\|_{L^2}^2 = \|\widehat{b_\lambda}\|_{L^2}^2 = 2\lambda$.
  3. **Armed Kill-Switch Fallback (`CNL-20261214-1A9F` Gate):** If `TauCeti` `AEEqFun` / `MemLp` boilerplate pushes Clause `1d` past **`110` LOC** or **`+45 s` Colab `-Dprofiler=true` elaboration**, immediately pivot Clause `1d` to the exact finite `intervalIntegral` Fourier-cosine identity $\int_{-2\lambda}^{2\lambda} (2\lambda - |t|) \cos(2\pi \xi t)\,dt = 4\lambda^2 \operatorname{sinc}^2(2\pi \lambda \xi)$, keep total file size `<= 260` LOC and `<= 90 s`, and log the exact `TauCeti -> intervalIntegral` engineering postmortem live to `#lab/zeta`!
- **Clause `1e` Status:** **HARD-CUT** (zero `ContinuousKernelCompact` / Paley–Wiener imports).

---

## 5. Wave 2 Unabridged Specification — Atomic Barrel Registration, Full Colab Build & Blind 3-Mode `/lean-audit`

Once **both** `MultipartiteGramEntropy.lean` and `FermionSineDPP.lean` pass standalone `physproof-colab` `-Dprofiler=true` checks (`<= 90 s`, `<= 16 GiB` RSS, `<= 260` LOC, `0` `sorry`, `0` new axioms) in Wave 1:

1. **Atomic Coordinator Integration (`PhysProof/All.lean` & `PhysProof/Validation/RootGates.lean`):**
   - Re-check `git fetch origin` in `PhysProof` and rebase cleanly if `origin/main` advanced.
   - Insert alphabetically into [`PhysProof/All.lean`](../../PhysProof/All.lean) (`0` other modules in `PhysProof` may import either leaf):
     ```lean
     import PhysProof.Physics.Quantum.FermionSineDPP
     import PhysProof.Physics.Quantum.MultipartiteGramEntropy
     ```
   - Append root `assert_pure_kernel` pins in [`PhysProof/Validation/RootGates.lean`](../../PhysProof/Validation/RootGates.lean) covering all exported primary theorems and negative controls of `MultipartiteGramEntropy.lean` and `FermionSineDPP.lean`.
   - Update [`PhysProof/Validation/RootGates.lean`](../../PhysProof/Validation/RootGates.lean#L243)'s `#guard_msgs` declaration-count string **exactly once** to reflect the new audited declaration total, verifying that:
     - `unusedPhysicsHyp` remains **strictly `28` errors** (`Found 28 errors in <NEW_TOTAL> declarations...`);
     - All `7` zero-error root linters (`vacuousDecl`, `sorryInDef`, `universeBumpWitness`, `tautologicalBound`, `deadPremiseChain`, `unwitnessedHeadline`, `tierZeroHygiene` if active) report **`0` errors**;
     - `LiveAxiomInventory` stays at **`79` project / `0` vendored axioms**;
     - `PermanentSorryRegistry` stays at **`12`**;
     - `HeadlineScopeLedger` stays at **`38`**.
2. **Full Cloud Corpus Build & Mechanical Hygiene Sweeps:**
   - Run full cloud build via `physproof-colab build PhysProof.Validation.RootGates PhysProof.All` (`EXIT 0`, `< 45 GiB` peak RAM).
   - Run `check_lean_hygiene.py --physproof-dir <PhysProof> --vendor-audit` (`0` violations across every `.lean` file).
   - Run `lean_epistemic_scan.py --fail-on-bypass` (`0` findings, `0` bypasses, `0` `sorry`s).
   - Run mechanical banned-identifier scan across both new files verifying **`0` matches** for `cue_|bostConnes_|montgomery_|connes_|atg_|coldPrice_|erh_|gapSpacing_`.
3. **Independent Blind 3-Mode `/lean-audit` (`blind-auditor` Routed Around Authors):**
   - Dispatch `blind-auditor` (`lean-epistemic-auditor`) on the complete Wave 0–2 diff across all three orthogonal single-failure-mode passes:
     1. **`vacuity_hunter`:** Probes every new theorem premise for hidden contradictions, uninhabited types, collapsed `0 ≤ 0` bounds, or trivial `r = 0` / `N = 0` specialization traps.
     2. **`warrant_fidelity_auditor`:** Audits every theorem name and module header against its exact mathematical body—verifying zero RH/CUE/Bost–Connes/ATG overclaiming, honest 2-point pair-correlation naming (not nearest-neighbor gap spacing), and honest single-copy SLOCC rank vs. entropy separation.
     3. **`axiom_and_def_surface_auditor`:** Verifies `#print axioms` (`{propext, Classical.choice, Quot.sound}` subset only), definition fidelity (`MState.IsSeparable`, `qMutualInfo`, `hadamardChannel` CPTP proof, `IteratedTensor.antiTensor` normalization, `Real.sinc` scaling $\operatorname{sinc}(\pi r) = \frac{\sin(\pi r)}{\pi r}$ vs. unnormalized $\frac{\sin r}{r}$ — note Mathlib's `Real.sinc x = sin x / x`, so $\operatorname{sinc}(\pi r)$ MUST pass `Real.pi * r`!), and `CC0-1.0` clean-room independence.
   - **Live `#lab/zeta` Audit Dispatch:** Emit an append-only `#lab/zeta` dispatch documenting what `blind-auditor` probed, any subtle normalization or edge-case caught (e.g., `Real.sinc (Real.pi * r)` vs `Real.sinc r`), and the `3/3 bucket=genuine` sign-off.

---

## 6. Wave 3 Unabridged Specification — `#lab/zeta` Victory Chronicle, `DOCS ▾` Sync, Cortex 2.0 Closure & Signed Commits

1. **Final `#lab/zeta` Observatory Reconciliation (`physproof-live`):**
   - Update `public/data/lab-zeta.json` and push the final R2 `lab/zeta-manifest.json` (`PUT` + edge cache purge):
     - Transition every verified theorem pill to **`PROVED & KERNEL-VERIFIED`** with exact commit SHAs, audited declaration counts, `#print axioms` badges, and Google Colab `-Dprofiler=true` seconds & peak RSS.
     - Verify every `#source` deep link resolves to the exact new module path (`PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean` and `PhysProof/Physics/Quantum/FermionSineDPP.lean`).
     - Append the final **Wave 3 Victory Chronicle Dispatch** summarizing the end-to-end mathematical arc from Strogatz's 7 perspectives to kernel-verified quantum leaves and live Wasm explorers.
   - Sync `public/docs_catalog.js` (`DOCS ▾` menu in `physproof-live`) so `CNL-20261214-1A9F`, `DR-20261214-6434`, and both `2026-12-14_zeta_quantum_chaos_lab_*` blueprints appear in the live observatory's `DOCS ▾` dropdown.
   - Run `npm run verify` + `scripts/privacy_scan.py` (`0` hits) + `+0 B` `/` cold-boot check and deploy `physproof-live` to production (`https://physproof.thisness.us/#lab/zeta` HTTP `200`).
2. **`PhysProof` Documentation, Changelog & Zero-PII Verification:**
   - Update `CHANGELOG.md` (`## [Unreleased]`, Keep a Changelog 1.1.0) with exact theorem lists, declaration counts, Colab profiler timings, and `3/3` blind `/lean-audit` metrics.
   - Run `publish_session_docs.py audit --repo <PhysProof>` and `check_lean_hygiene.py --physproof-dir <PhysProof> --vendor-audit` (`0` privacy findings, `0` broken relative links, `0` Lean hygiene violations).
3. **Cortex 2.0 Memory & Ledger Closeout:**
   - Store the execution completion record in Cortex (`memory_store`, `memory_tier="project"`), upsert updated repo artifacts (`artifact_upsert`), wire Knowledge Graph edges (`kg_upsert_relation`), verify `DR-20261214-6434` and `CNL-20261214-1A9F` are marked `cortex_logged=true`, and verify the `2027-01-15` revisit Standing Intent (`intent_manage`).
4. **Signed Git Release & Colab Compute Hygiene:**
   - Tear down finished `share` swarm workers cleanly (`swarm{action:"kill"}` after landing their commits).
   - Commit with ED25519 SSH signatures using the repository's configured GitHub noreply identity (zero personal identifiers or local workstation paths).
   - Check active Google Colab sessions via Colab runtime telemetry / `physproof-colab`: stop any idle VM owned solely by this run (never stop a shared VM running a sibling build/campaign) and confirm `0.00 CU/hr` own burn.
