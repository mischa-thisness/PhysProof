# Executive Council Evaluation: `tavisrudd/ergodis`

> **Target:** [tavisrudd/ergodis](https://github.com/tavisrudd/ergodis) · [Live Showcase](https://tavisrudd.github.io/ergodis/) (`v0.1.0`, `AGPL-3.0-only`, 23 Rust crates + `wasm/` + `lean/` + `python/`)  
> **Evaluated Against:** `PhysProof` (`CC0-1.0`, Lean `v4.36.0-rc2` → `v4.36.0`), `physproof-soc` (`MIT`), `lean-os` (`MIT`), `physproof-live` (`MIT`, `https://physproof.thisness.us/`), and the 2026-12-05 full-stack consolidation plan  
> **Date:** 2026-12-06  
> **Panel:** First-Principles Architect · Pragmatic Operator · Red-Team Contrarian · Lead Arbiter

---

## Executive Verdict

> [!CAUTION]
> **HARD REJECT direct integration, forked adaptation, and any standing sidecar for `tavisrudd/ergodis`.**  
> Adopt **only 2–3 high-leverage architectural patterns clean-room** under `MIT` / `CC0-1.0` strictly **after** the full-stack consolidation lands, and park unmodified `ergodis` exclusively as a **conditional, ephemeral, offline Google Colab Linux x86-64 black-box calculator** gated on launching a dedicated binary CSS/qLDPC exact-distance campaign.

### Usefulness Scorecard Across Your Ecosystem

| Ecosystem Surface | As Software (Code/Tool) | As Conceptual Pattern | Primary Reason |
| :--- | :---: | :---: | :--- |
| **PhysProof L6 Math/Physics** (`physics/`, `CC0-1.0`) | **1.5 / 5** | **3.0 / 5** | >95% of 1,376 modules are continuous QFT, spectral theory, Lie groups, and small 3–4 qutrit tensor codes ([ThreeQutritErasureCode.lean](../../PhysProof/Foundations/Pregeometry/ThreeQutritErasureCode.lean)); `lean/core/` is pinned 4 releases behind (`v4.32.0-rc1`) and only handles 32-bit min-plus product rules. |
| **PhysProof-SoC & Lean-OS** (`silicon/`, `isa/`, `os/`, `MIT`) | **1.0 / 5** | **2.5 / 5** | `ergodis-ufidl` is 2 days old (Dec 4–6, 2026), lacks `QF_BV`/`QF_ABV` bitvectors/arrays for RV64/Sv39 RTL, has zero Lean proof export, and loses to Lean 4.36 `omega`/`grind`/`bv_decide`, `yosys equiv` (8/8), and `Charon`/`Aeneas`. Typed CEGAR refusal contracts add clean-room value to `os/` superoptimization. |
| **PhysProof-Live** (`live/`, `physproof.thisness.us`, `MIT`) | **0.0 / 5 (Vetoed)** | **3.5 / 5** | Any Wasm/backend inclusion triggers **AGPL-3.0 §13** network copyleft and blows up the ~144 KB Brotli triple-Wasm / `1 ms` Cloudflare Worker / strict no-`unsafe-inline` CSP via 520 KB gzipped Datalog Wasm + `coi-serviceworker.js`. Clean-room ~150–200 LOC `#![no_std]` closed-cone `PPLG` non-reachability checks fit cleanly. |
| **Standalone Colab QEC / Comp-Math** (Linux x86-64, off-repo) | **4.0 / 5** *(binary CSS/qLDPC only)* · **1.5 / 5** *(SMT/SAT/Datalog/sched)* | **4.0 / 5** | Colab matches Ergodis's sole tested OS (`Linux x86-64`) and unlocks `css-distance`'s >780× speedup over Gurobi (`BB288 [[288,12,18]]` in `0.154 s` vs. `>120 s` timeout). For every non-QEC domain, `OR-Tools`, `HiGHS`, `Z3`, `cvc5`, and `CaDiCaL` win cleanly. |

---

## Decision Matrix: Integration vs. Fork vs. Sidecar vs. Clean-Room

| Option | Verdict | License & Trust Impact | Engineering Effort | Net Ecosystem Value |
| :--- | :---: | :--- | :--- | :--- |
| **1. Direct Integration** (Rust crates, `lean/core/`, or `wasm/` in monorepo) | **HARD REJECT** | **FATAL** — `AGPL-3.0-only` breaks `CC0-1.0` ([formalization.yaml](../../formalization.yaml)) & `MIT`; triggers **AGPL §13** on `physproof.thisness.us`. | **High** — Rust `1.95.0`/Nix, Lean `v4.32→v4.36`, untested macOS, broken Windows (`cfg(unix)`), CSP clash. | **Negative** — solves zero active bottlenecks, breaks pure-Lean hermetic builds, weakens TCB vs. Lean kernel + `nanoda_lib`. |
| **2. Forked Adaptation** (forking repo or extracting crates/`lean/`) | **HARD REJECT** | **FATAL** — Fork remains permanently `AGPL-3.0-only`; cannot merge into `MIT`+`CC0-1.0` without solo-vendor commercial relicensing. | **Very High & Perpetual** — daily churn across 23 `v0.1.0` crates, Win/Mac porting, authoring missing Lean emitters. | **Strongly Negative** — worst of all worlds: maximum maintenance drag, lock-in, and clean-room copyright contamination risk. |
| **3. Standing External CLI Oracle Sidecar** (wired into `physproof-colab` / `MetaM`) | **REJECT NOW** | Manageable only if strictly offline/data-only; **FATAL** if exposed behind `physproof.thisness.us` or bundled. | **Medium** — wrapper churn against git-only `v0.1.0` CLI schemas; breaks hermetic builds if invoked via `IO.Process.spawn`. | **Low / Premature** — no active binary CSS/qLDPC workload; permissive incumbents dominate all active obligations. |
| **4. Ephemeral Offline Colab Black-Box CLI** *(CSS/qLDPC Campaign Only)* | **CONDITIONAL (PROBLEM-PULLED)** | **CLEAN** — unmodified external Linux process, offline only, raw mathematical witness data in/out, zero repo vendoring, zero §13 exposure. | **Low** (`<=2 h` Colab spike + bespoke CC0 Lean lower-bound checker if exact `d >= k` proof is desired). | **High in one niche** — unmatched on 100–320 qubit binary CSS/qLDPC exact distance; zero value until that campaign exists. |
| **5. Selective Clean-Room Pattern Adoption** *(Post-Consolidation, Zero AGPL Code)* | **ADOPT SELECTIVELY** | **100% CLEAN (`CC0-1.0` / `MIT`)** — requires strict **Clean-Room Information Wall** (authored from textbook math/specs, never reading/translating Ergodis source). | **Low–Medium** (~150–200 LOC `#![no_std]` Rust DAG verifier + targeted CEGAR refusal/orbit upgrades on demand). | **Medium–High** — upgrades `physproof-live` `#graph` axiom-confinement auditing, `lean-os` superopt refusals, and future finite Lean certificates. |
| **6. Commercial License Negotiation** | **HARD REJECT** | **INCOMPATIBLE** with public-domain `CC0-1.0` / open `MIT` redistribution unless author grants irrevocable open relicensing. | **High legal overhead** | **Negligible** — solo-maintainer lock-in on a 3-month-old `v0.1.0` repo cannot unlock open public-domain release. |

---

## Trust & License Boundary Architecture

```mermaid
flowchart LR
    subgraph Prohibited["Prohibited: AGPL-3.0-only Contagion Zone"]
        ECode["tavisrudd/ergodis Crates / wasm / lean-core (AGPL-3.0-only)"]
        EFork["Forked Adaptation (Still AGPL-3.0-only)"]
        EServe["Network / Wasm Exposure (Triggers AGPL Sec. 13)"]
        ECode --> EFork
        ECode --> EServe
    end

    subgraph Monorepo["Locked PhysProof Monorepo (MIT + CC0-1.0, Lean v4.36.0)"]
        Phys["physics/ (CC0-1.0, Pure Kernel + RootGates)"]
        Sys["silicon/ + isa/ + os/ (MIT, yosys equiv + Aeneas)"]
        Live["live/ physproof.thisness.us (MIT, 144 KB Wasm + nanoda_lib)"]
        Phys --> Live
        Sys --> Live
    end

    subgraph Allowed["Permitted Pathways (Post-Consolidation)"]
        Wall["Clean-Room Information Wall (Math Literature + Abstract Specs Only)"]
        Colab["Conditional Ephemeral Colab Linux x86-64 CLI (Unmodified Binary, Offline)"]
        RawData["Uncopyrightable Mathematical Witness Data Only (Bitvectors / Orbits)"]
        Colab --> RawData
    end

    Prohibited -. "HARD BLOCK: Zero Linking, Vendoring, or MetaM Spawn" .-> Monorepo
    Wall -->|"MIT #![no_std] Closed-Cone PPLG Verifier & CEGAR Refusals"| Monorepo
    RawData -->|"Checked Independently by CC0 Pure-Kernel Lean v4.36"| Phys
```

---

## Council Consensus Points (3/3 Unanimous)

1. **Hard Reject Direct Code, Crate, Lean, and Wasm Integration (3/3):** 100% of `tavisrudd/ergodis` (all 23 crates including `ergodis-verify`, `ergodis-contract`, `ergodis-ufidl`, `ergodis-rules`, plus `wasm/` and `lean/`) is `AGPL-3.0-only`. Merging or linking any component violates `PhysProof`'s zero-copyleft provenance discipline ([LICENSES/third-party-manifest.json](../../LICENSES/third-party-manifest.json), [NOTICE.md](../../NOTICE.md)) and `MIT` licensing across `physproof-soc`, `lean-os`, and `physproof-live`.
2. **Hard Reject Forked Adaptation (3/3):** Forking preserves `AGPL-3.0-only` permanently while saddling you with daily rebase churn across 23 `v0.1.0` crates (9 stars, 3 months old, single author), porting Nix-first Linux x86-64 / `Rust 1.95.0` / `cfg(unix)` code to untested macOS and explicitly unsupported Windows, and upgrading `lean/` across four Lean releases (`v4.32.0-rc1` → `v4.36.0`).
3. **Veto on `physproof-live` Browser/Worker Exposure (3/3):** Bundling `ergodis-datalog-module` (`520 KB` gzipped — `3.6×` larger than `physproof-live`'s entire `~144 KB` Brotli triple-Wasm footprint) or `runSmtLib` behind `https://physproof.thisness.us/` triggers **AGPL-3.0 §13** remote-network source disclosure and clashes with the `1 ms` Cloudflare Worker Free Tier and strict no-`unsafe-inline` CSP via `coi-serviceworker.js` COOP/COEP headers.
4. **Exposure of the Lean Integration Mirage & TCB Regression (3/3):** `lean/core/` ONLY certifies bounded `u32` min-plus binary product rules (`Fin (2^32)`, `Program n`) via `exact checkSupport_sound ... (by decide)` (which hits Lean kernel reduction cliffs on larger `n`) and `IO.Process.spawn` inside `MetaM` (breaking hermetic pure-Lean builds per [AGENTS.md](../../AGENTS.md)). It emits **zero** Lean 4 proofs for CSS/qLDPC distance, `ergodis-ufidl`, SAT, or scheduling. Meanwhile, Ergodis's own `docs/verification.md` candidly states `ergodis-verify` has no machine-checked soundness proof—strictly weaker than `PhysProof`'s existing Lean-kernel (`assert_pure_kernel` in [RootGates.lean](../../PhysProof/Validation/RootGates.lean)) + in-browser `nanoda_lib` Wasm TCB.
5. **Single Real Algorithmic Moat vs. Active Domain Mismatch (3/3):** `css-distance` / `binary-linear-distance` (closing IBM's bivariate-bicycle gross code `BB288 [[288,12,18]]` exact distance in `0.154 s` median on 16 cores vs. 8-thread Gurobi unresolved after `120 s`) is genuinely impressive, but `PhysProof`'s current QEC modules ([ThreeQutritErasureCode.lean](../../PhysProof/Foundations/Pregeometry/ThreeQutritErasureCode.lean), [FourQutritPerfectTensor.lean](../../PhysProof/Foundations/Pregeometry/FourQutritPerfectTensor.lean)) are tiny 3–4 qutrit algebraic holographic tensors, not 100–320 qubit binary CSS codes.
6. **Permissive Incumbents Dominate Every Non-QEC Domain Today (3/3):** `ergodis-ufidl` (added Dec 4–6, 2026, no `QF_BV`/`QF_ABV`, no Lean export), `ergodis-sat` (not yet a general CDCL solver), and Ergodis's scheduling/Datalog engines (`BENCHMARKS.md` records a `4.6×` warm loss to CP-SAT on a contended 36-task schedule, a `524,288`-state cap leaving 91-task `[4,3]` open, and losses to Soufflé) are outclassed by Lean `v4.36.0`'s `omega`/`grind`/`bv_decide` (CaDiCaL LRAT), `lean-smt`/`cvc5`, `Z3`, `yosys equiv` (8/8 in `physproof-soc`), `OR-Tools` CP-SAT, and `HiGHS`.
7. **Strategic Freeze During Consolidation (3/3):** Spend zero cycles on Ergodis until the locked full-stack monorepo consolidation (`silicon/`, `isa/`, `os/`, `physics/`, `live/` on Lean `v4.36.0`) lands green.
8. **Clean Offline Data-Only Legal Boundary (3/3):** Running an unmodified upstream `ergodis` binary strictly offline inside an isolated Google Colab Linux x86-64 process emitting ONLY uncopyrightable raw mathematical witnesses checked from scratch by a pure-kernel `CC0-1.0` Lean 4 verifier avoids AGPL-3.0 contagion—unlike linking, vendoring, or forking.

---

## Key Fault Lines & Arbiter Resolutions

| Fault Line | Divergent Positions | Arbiter Resolution |
| :--- | :--- | :--- |
| **Proactive Clean-Room Harvest vs. Strict Reject** | **Architect** proposed 4 clean-room items (extended orbit-quotient Lean library, CEGAR loop, `#![no_std]` `PPLG` DAG verifier, and zero-Mathlib Lean Farkas/congruence checkers for `silicon/`). **Operator & Contrarian** voted `reject_do_not_adopt`, noting `PhysProof` already runs monotone-rank pure-kernel tables ([E8RootOrbitCertificate.lean](../../PhysProof/Algebra/LieGroup/E8RootOrbitCertificate.lean)) and warned against speculative sprints and copyright contamination. | **Selective, pull-driven harvest post-consolidation behind a Clean-Room Information Wall.** Drop custom `silicon/` Farkas checkers (redundant with `omega`/`grind`/`bv_decide` + `yosys equiv`). Keep **two** compact post-consolidation upgrades: (1) ~150–200 LOC `#![no_std]` MIT closed-cone `PPLG` non-reachability verifier in `physproof.wasm` (mirrored in `RootGates.lean`), and (2) typed fail-closed CEGAR refusal envelopes in `os/` superoptimization / [CertifiedSuperoptimization.lean](../../PhysProof/Foundations/ItFromBit/CertifiedSuperoptimization.lean). Defer orbit-quotient / sharded ledgers until a discrete theorem needs them. |
| **Colab Black-Box CLI Trigger & Lower-Bound Catch** | **Architect** treated Colab CLI as a clean conditional QEC carve-out. **Operator** highlighted that checking an upper-bound witness (`d <= 18`) in Lean is trivial, whereas proving an exact lower bound (`d >= 18`) without trusting `ergodis-verify` still requires authoring a bespoke CC0 Lean exhaustion checker. **Contrarian** demanded permissive baselines fail first on the exact instance. | **Strict Problem-Pull Gate.** Zero standing sidecar. Unlock an ephemeral `<=2 h` pinned-commit Colab Linux spike ONLY if: (a) a prioritized 100–320 qubit binary CSS/qLDPC or rank `<=63` GF(2) campaign opens, (b) permissive solvers fail on the exact target, and (c) the plan budgets the bespoke pure-kernel CC0 Lean lower-bound checker (with heartbeat & `nanoda_lib` latency checks). |
| **Commercial Relicensing / Upstream Collaboration** | **Architect & Operator** (counterarguments) noted Tavis Rudd is a responsive solo author offering commercial licensing. **Contrarian** rejected commercial licensing as vendor lock-in incompatible with `CC0-1.0` / `MIT`. | **Hard reject commercial licensing.** Proprietary rights cannot unlock public-domain `CC0-1.0` or open `MIT` publication. Only zero-commitment public schema feedback is acceptable if a QEC campaign ever starts. |
| **`ergodis-ufidl` Proof-Producing SMT Horizon** | **Architect** rated its solver-free Farkas design medium conceptually; **Operator & Contrarian** dismissed the 2-day-old crate for 2026 while noting compact certificates could beat `cvc5`/Alethe if it matures. | **Ignore for 2026–H1 2027.** Rely on `omega`/`grind`/`bv_decide`, `yosys equiv`, `Z3`, and `lean-smt`/`cvc5`; perform one 15-minute watchlist review no earlier than **H2 2027**. |

---

## Red-Team Mitigations (Non-Negotiable Guardrails)

1. **Zero-Copyleft Provenance Gate:** Keep `LICENSES/third-party-manifest.json` and `check_lean_hygiene.py` enforcing strictly `MIT` + `CC0-1.0` (+ existing whitelisted Apache-2.0 ports); zero Ergodis crates, Wasm bundles, `lean/core/` files, or `ergodis-certificate-codec` schemas in any repo.
2. **AGPL-3.0 §13 Network Air-Gap:** Strictly prohibit Ergodis Wasm modules, `coi-serviceworker.js` COOP/COEP shims, or backend Ergodis endpoints behind `https://physproof.thisness.us/`.
3. **Clean-Room Information Wall:** When implementing borrowed architectural concepts (closed-cone DAG non-reachability, typed CEGAR refusals, orbit-quotient compression) in `CC0`/`MIT` repos, neither you nor coding agents may clone, inspect, or paraphrase `tavisrudd/ergodis` Rust/Lean source files—author exclusively from textbook math and abstract specifications.
4. **Hermetic Pure-Lean Build & RCE Guard:** Never permit `IO.Process.spawn` or external solver binaries inside Lean `MetaM` elaboration (`lake build` stays 100% pure Lean `v4.36.0` passing `assert_pure_kernel`, zero `ofReduceBool`, zero custom axioms).
5. **No TCB Regression & Kernel-Scaling Gate:** Never treat `ergodis-verify` output as proof. Any future offline Colab witness must replay inside Lean's pure kernel with compile-time heartbeat profiling (guarding against `by decide +kernel` cliffs) and `nanoda_lib` browser verification checks (`~200 ms` target).
6. **Upper-Bound vs. Lower-Bound Proof Honesty:** Separate trivial codeword upper-bound verification (`d <= k`) from lower-bound exhaustion (`d >= k`)—never claim exact distance proved in Lean without a kernel-checked symmetry-compressed lower-bound checker with zero `sorryAx`.
7. **Strategic Focus Guardrail (Consolidation Freeze):** Hold all Ergodis-adjacent clean-room work until the unified full-stack monorepo merges green on Lean `v4.36.0`.

---

## Recommended Phased Execution Plan

| Phase | Action | Exit / Gate Criteria |
| :--- | :--- | :--- |
| **Phase 0: Immediate Hold (Now)** | Zero Ergodis code, fork, checkout, or sidecar work while finishing the 2026-12-05 full-stack consolidation plan (`silicon/`, `isa/`, `os/`, `physics/`, `live/` on Lean `v4.36.0`). | Unified monorepo merged & green: 8/8 `RootGates.lean` linters, `yosys equiv` (8/8), and `physproof.thisness.us` live deployment. |
| **Phase 1: Clean-Room Harvest (Post-Consolidation)** | Behind a strict Clean-Room Information Wall: (a) add a ~150–200 LOC `#![no_std]` MIT rank-witnessed closed-cone non-reachability verifier in `physproof.wasm` (mirrored in `RootGates.lean`) certifying in `O(\|V\|+\|E\|)` that a theorem's `PPLG` cone excludes quarantined axioms and `sorryAx`; (b) formalize typed fail-closed refusal + counterexample envelopes (`verified` / `refuted_with_counterexample` / `out_of_scope_fragment`) in `os/` superoptimization & agent proof-search loops. | `physproof.wasm` stays `< 5 KB` Brotli (~150 KB total Wasm budget, `1 ms` Worker startup, strict CSP), `RootGates.lean` 100% pure kernel, zero silent stalls in `os/` superopt loops. |
| **Phase 2: Conditional Colab QEC Spike (Problem-Pulled Only)** | Trigger **only** if a prioritized 100–320 qubit binary CSS/qLDPC (or rank `<=63` GF(2)) theorem opens AND permissive baselines fail: run a `<=2 h`, pinned-commit, unmodified `ergodis css-distance` binary offline on Google Colab Linux x86-64, emitting raw witness bitvectors/orbits into a clean-room `CC0-1.0` Lean `v4.36.0` checker. | Pure-kernel Lean `v4.36.0` pass (`assert_pure_kernel`, zero `ofReduceBool`, zero custom axioms), acceptable Colab heartbeats & `nanoda_lib` timing, zero AGPL artifacts in git. |
| **Phase 3: Passive Watchlist (H2 2027)** | One 15-minute review checking tagged releases (past `v0.1.0`), `ergodis-ufidl` SMT-COMP benchmarks vs. `cvc5`/Alethe, Lean `v4.36+` support, macOS/Windows CI, and any permissive MIT/Apache-2.0 dual-licensing. | Either clear stability + permissive licensing justifying a new Council review, or permanent archive. |

---

## Individual Panel Summary

- **First-Principles Architect** (`clean_room_pattern_adoption`): Praises Ergodis's structure-compilation + dual completeness/closedness + CEGAR proposer-verifier architecture as the exact dual of PhysProof's [E8RootOrbitCertificate.lean](../../PhysProof/Algebra/LieGroup/E8RootOrbitCertificate.lean), but hard-rejects code reuse/forking on `AGPL-3.0-only`, TCB regression, and `MetaM` subprocess impurity.
- **Pragmatic Operator** (`reject_do_not_adopt`): Scores ROI sharply negative today—single-author `v0.1.0` daily churn, Nix/Rust `1.95.0` Linux-only (macOS untested, Windows broken on `cfg(unix)`), Lean `v4.32.0-rc1` staleness, and zero active binary CSS/qLDPC workload—recommending a passive watchlist and permissive incumbents (`omega`/`grind`/`bv_decide`, `lean-smt`/`cvc5`, `yosys equiv`, `OR-Tools`, `HiGHS`).
- **Red-Team Contrarian** (`reject_do_not_adopt`): Flags `AGPL-3.0-only` §13 network contagion on `physproof.thisness.us`, solo-vendor commercial relicensing lock-in, clean-room copyright contamination if source is inspected, `by decide` kernel reduction cliffs, `IO.Process.spawn` elaboration RCE risk, `coi-serviceworker.js` CSP collision, and distraction from the full-stack consolidation.
