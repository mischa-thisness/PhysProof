# Unified 5-Wave Master Action Plan & Launch Prompt: Noetheron, Autophysis & Prover-Independent Epistemology

> **Status:** `SAVED & READY FOR FRESH-SESSION LAUNCH` · **As of:** `2026-12-19` · **Primary Revisit Checkpoint:** `2027-01-17`
>
> **Synthesized Authority Spine (`docs/`):**
> - **`DR-20261217-39F1`:** [DR-20261217-39F1_robust_lean_alternative_microkernel.md](../research/DR-20261217-39F1_robust_lean_alternative_microkernel.md) — Ring-0 `.bdag` `(H_sig, H_cert)` micro-kernel, `13`-op `ConvCert`, `~600`-LOC RegVM & LRAT.
> - **`DR-20261219-E82E`:** [DR-20261219-E82E_noetheron_autophysis_unified_physics_language.md](../research/DR-20261219-E82E_noetheron_autophysis_unified_physics_language.md) — **Noetheron** `.edag`, quotient `UnitChart`, `Stoch_QBS` Markov copy-naturality, dual-$P_{61}$ MAC & **Autophysis** OED.
> - **`DR-20261220-4B50`:** [DR-20261220-4B50_prover_independent_cic0_epistemology.md](../research/DR-20261220-4B50_prover_independent_cic0_epistemology.md) — Live `#96` parser-differential catch, `PhysProof/Validation/*` audit, Canonical Payload Dual-Checking (`CC0-1.0` `mm0-c` / CakeML), metrology/HEP feeds & `in-toto v1.2` / `SLSA v1.2` manifest governance.
> - **`CNL-20261220-3702`:** [CNL-20261220-3702_noetheron_autophysis_execution_strategy.md](../council/CNL-20261220-3702_noetheron_autophysis_execution_strategy.md) — `APPROVE_WITH_GATES` (`92%`, `6/7`, `hybrid` door): Sharpened Two-Step Path C, Zero-Dead-TCB `<= 3,400`-LOC sidecar, pre-Verus `G1-ALPHA` spike & Stage-2 `.noeth` freeze through `>= 2027-06-30`.
> - **Saved Repo Blueprints:** [2026-12-19_noetheron_autophysis_epistemology_master_plan.md](2026-12-19_noetheron_autophysis_epistemology_master_plan.md) & [2026-12-19_noetheron_autophysis_epistemology_launch_prompt.md](2026-12-19_noetheron_autophysis_epistemology_launch_prompt.md).

---

## 1. Unified 4-Plane Narrow-Waist Architecture

> [!IMPORTANT]
> **Core Strategic Invariant:** Keep **Lean 4 (`v4.36.0` / `v4.37.0`) + `physproof-forge`** as the permanent human and frontier-LLM authoring surface (`0` new top-level repositories; `<= 15%` weekly swarm hours and `<= 150` Colab CUs/wk, preserving `>= 85%` capacity for active physics discovery and composing cleanly with `CNL-20261220-BEA0` / `CNL-20261220-BC75`). Achieve **implementation independence** on the `92.84%` Mathlib corpus via multi-checker Arena + signature-sharded `Core-BDAG`, and achieve **true non-Lean foundational independence** on Stratum-0 physical/empirical/hardware certificates by **dual-checking canonical `.edag` data/witness payloads** natively in `Ext-EDAG`, **`CC0-1.0` Metamath Zero (`mm0-c`)**, and **CakeML**—with **zero** unverified Lean-to-X proof-term translators in the TCB.

```mermaid
flowchart TD
  subgraph Authoring["Plane 1 · Authoring & Off-Kernel Synthesis (Preserves 100% Lean 4 LLM Priors)"]
    L4["PhysProof & physproof-system (2,975 Decls)"]
    FG["physproof-forge L6.5 (Stdlib-Only: G2-Chart HNF + Autophysis ArbBall OED + PDG/HEPData/HS3/CODATA/D-SI)"]
  end

  subgraph Waist["Narrow-Waist Compiled IR & Canonical Payloads"]
    NDJ["lean4export 3.1.0 NDJSON (Single-Key Enforced) + Arena (con-leche / con-ron / hyperlean)"]
    BDAG[".bdag Sharded Proof Packs ((H_sig, H_cert) Cuts at Init.bdag + Mathlib4 Lemma Boundaries)"]
    EDAG[".edag Canonical Rational/Dyadic/Finite Payloads (LDL^T + chi^2 + SAVI E-Process + CalAncestors + Dual-P61)"]
  end

  subgraph Checkers["Plane 2 & 3 · Orthogonal Multi-Foundation Verification Sinks (0 Floats, 0 LGPL in TCB)"]
    CBDAG["Core-BDAG (#![no_std] <=2,950 LOC: 13-op ConvCert + LEAN_COMPAT Bit + RegVM + stage0-lrat-check)"]
    EEDAG["Ext-EDAG (#![no_std] <=450 LOC: Z^7 Tag Balance + Stoch_QBS Copy-Naturality + ArbBall/SAVI)"]
    NONLEAN["Non-Lean Foundational Co-Anchors: mm0-c (819 LOC C, CC0-1.0) + CakeML + Carcara 1.2 / Ethos 0.3 (SMT Leaves)"]
  end

  subgraph LiveObs["Plane 4 · Live Autophysis Epistemology Telemetry & Provenance Governance"]
    MAN["epistemic_manifest.json + Justification Logic (t : F / isCounter) + in-toto v1.2 / SLSA v1.2"]
    LIVE["physproof.thisness.us (#live Multi-Room Dispatches + #engine Class C->A DAG + #lab/quest + #journal + Sanctuary)"]
  end

  L4 --> NDJ
  L4 --> BDAG
  FG -. "1-Line Coord(UnitChart.Natural) Headers" .-> L4
  FG --> EDAG
  NDJ --> CBDAG
  BDAG --> CBDAG
  EDAG --> EEDAG
  EDAG --> NONLEAN
  CBDAG --> MAN
  EEDAG --> MAN
  NONLEAN --> MAN
  MAN --> LIVE
```

---

## 2. Live Feed & Observatory Protocol for Autophysis Epistemology (`#live` · `#engine` · `#lab` · `#journal`)

Every wave of this Master Action Plan is observable **in real time** on `https://physproof.thisness.us/#live` so viewers watch **Autophysis Epistemology** operate as a living, falsifiable scientific instrument rather than a batch commit log:

1. **Continuous Zero-PII Thought & Compiler Stream ([physproof_streamd.py](https://github.com/mischa-thisness/physproof-live/blob/main/scripts/physproof_streamd.py)):**
   - Attach `physproof-colab stream-trace` on session start (`PLANNER_RESPONSE`-only allowlist; deterministic scrubbing of local paths, hostnames, emails, IPs, and tokens) alongside `physproof-colab build` module/DAG highlights (`#graph`) and CU telemetry.
2. **Multi-Room Structured `[DISPATCH|<trigger>]` Emissions ([emit_session_dispatch.py](https://github.com/mischa-thisness/physproof-live/blob/main/scripts/emit_session_dispatch.py)):**
   - Emit structured `[DISPATCH|build_wave]`, `[DISPATCH|checkpoint]`, `[DISPATCH|breakthrough]`, and `[DISPATCH|milestone]` cards across canonical rooms (`main`, `lab`, `engine`, `soc`, `lean-os`) using `LIVE_INGEST_TOKEN` resolved headlessly via configured secret storage (never echoed in shell):
     - **`--room main`:** Wave kickoffs, `#96` security exploit kills, `in-toto v1.2` quorum checks, `UnitChart`/`Omnibus` ratchet burndowns, `.bdag` shard benchmarks, and signed `#journal/<wave-id>` wave milestones.
     - **`--room lab` (`#lab` & `#lab/quest`):** Real-time **Autophysis Epistemology** telemetry—`Measurement.lean` dimension locks, sharp `PointPrediction` ($z^2$, `LDL^T` $\chi^2 / \mathrm{dof}$, compositional SAVI e-process wealth $\prod_i E_i$), `G2-Chart` dimensional mutant-kill counters (`38+/40`), `> 3.0σ` `BranchedConstant` splits, and Justification Logic (`t : F` / `isCounter`) AGM defeater contractions.
     - **`--room engine` (`#engine` Split `PPLE v1` via [build_pple_v1_live.py](https://github.com/mischa-thisness/physproof-live/blob/main/scripts/build_pple_v1_live.py)):** Live epistemic trust-tier transitions—off-kernel `Autophysis` OED sweeps and metrology ingestions appear first as amber **`CLASS C EMPIRICAL · UNVERIFIED BY KERNEL`** (`FLAG_CLASS_C = 0x0005`), run the `0 / 100` synthetic-null + `0.60σ` `WP25` muon $g-2$ negative-control gauntlet live, and promote visibly to green **`CLASS A`** (`FLAG_CLASS_A = 0x0007`) only after clean-room `ArbBall` $g_{\text{LB}}(x^*) > 0$ passes **both** Lean `E4DischargeCore` and non-Lean `mm0-c`/CakeML dual-checking!
     - **`--room soc` & `--room lean-os` (`#soc` & `#os`):** `244`-bit TRNG-gated dual-$P_{61}$ MAC (`Mac61Tile` + `P61Rv64Mac`), `8/8` `bv_decide` LRAT/Alethe/CPC retirements, and bare-metal `riscv64gc` `#![no_std]` `Core-BDAG` + `Ext-EDAG` boot receipts.
3. **Stdlib-Only Autophysis Live Streamer (`physproof-forge/forge/autophysis_stream.py`):**
   - Build a tiny (`<= 180` LOC, zero third-party deps, `pyproject.toml` `dependencies = []` compliant) emitter in `physproof-forge` wrapping `emit_session_dispatch.py`'s `/ingest` payload format (with `--dry-run` + zero-PII `assert_zero_pii` pre-check from `guards/pple_receipt.py`) so `G2-Chart`, `Autophysis` OED runs, and `mm0-c`/CakeML dual-checker runs emit live `[DISPATCH|checkpoint]` and `[DISPATCH|breakthrough]` cards automatically as each physics target completes.
4. **Reading Sanctuary (`?src=...`) & Signed `#journal` Chronicle Integration:**
   - **Wave 0 Day 1:** Index the scrubbed Master Plan, Launch Prompt, `CNL-20261220-3702`, and `DR-20261217-39F1` / `DR-20261219-E82E` / `DR-20261220-4B50` in [docs_data.js](https://github.com/mischa-thisness/physproof-live/blob/main/public/docs_data.js) so every `#live` dispatch card carries a live clickable `--doc physproof:docs/blueprints/2026-12-19_noetheron_autophysis_epistemology_master_plan.md` Reading Sanctuary link.
   - **Every Wave Close (`W0` → `W1A` → `W1B-α` → `W1C` → `W1B-β`):** Append a signed milestone in [milestones.json](https://github.com/mischa-thisness/physproof-live/blob/main/chronicle/milestones.json), rebuild via `chronicle_build.py`, and emit `[DISPATCH|milestone]` linking `--journal <wave-id>`.

---

## 3. PR-by-PR 5-Wave Execution Blueprint

### Wave 0 (`G0-P0`) — Sanctuary Publication, Live Kickoff Dispatch, `#96` Security Hotfix & Canonical `in-toto` Manifest
**Window:** Days 1–2 (`Due 2026-12-22`) · **Repos:** `physproof-forge`, `physproof-live`, `PhysProof` · **Budget:** `<= 4` agent-hours, `0` Colab CUs

> [!CAUTION]
> **Live P0 Vulnerability Addressed:** `#94` (`«Quot.sound»` spoofing) is already mitigated in [lib.rs](https://github.com/mischa-thisness/physproof-live/blob/main/crates/physproof-kernel/src/lib.rs#L170-L191) (`L1951`), whereas **`nanoda_lib #96` is live today with opposite parser precedence**: [ndjson_pin.py](https://github.com/mischa-thisness/physproof-forge/blob/main/guards/ndjson_pin.py#L224-L233) checks `"thm"` before `"def"` without enforcing single-key declaration lines, while `nanoda_lib 7aa17cf6` inside [lib.rs](https://github.com/mischa-thisness/physproof-live/blob/main/crates/physproof-kernel/src/lib.rs#L899) checks `"def"` first and silently skips typechecking `"thm"`.

- **`PR-0.0` (`PhysProof` + `physproof-live`): Reading Sanctuary Indexing & Live Feed Kickoff Emission**
  - Commit the 6 zero-PII scrubbed governance/blueprint docs in `PhysProof/docs/{blueprints,council,research}/`, update `PhysProof/docs/README.md` and `physproof-live/public/docs_data.js` (`PANEL_DOCS`), verify `python scripts/privacy_scan.py` (`0` findings), and emit the opening `[DISPATCH|build_wave]` card to `--room main` and `--room lab` announcing **Wave 0 of the Noetheron & Autophysis Epistemology Master Plan** with `--doc physproof:docs/blueprints/2026-12-19_noetheron_autophysis_epistemology_master_plan.md`.
- **`PR-0.1` (`physproof-forge` + `physproof-live`): Close `#96` Parser Differential, Guard `#95`/`#100`–`#102` & Arena CI**
  - Enforce `matched_kinds == 1` across `{"meta","in","il","ie","thm","def","axiom","opaque","quot","inductive"}` on every NDJSON line in [ndjson_pin.py](https://github.com/mischa-thisness/physproof-forge/blob/main/guards/ndjson_pin.py#L206-L260) and add a pre-flight validator before `parse_export_file` in [lib.rs](https://github.com/mischa-thisness/physproof-live/blob/main/crates/physproof-kernel/src/lib.rs#L832-L905) rejecting multi-key lines (`#96`), cross-kind duplicate names, inductive-inductive / self-nested loops (`#100`, `#101`), `imax 0 u` constructor mismatches (`#95`), and out-of-bounds / indexed 1-ctor `Expr::Proj` (`#102`, returning `ok: false` JSON instead of Wasm `unwrap()` trap).
  - Add Rust + Wasm (`tests/kernel_axiom_soundness.test.mjs`) + Python tests for all `7` exploit fixtures (`#17202`, `#94`–`#102`), wrap `lake` CI under `bwrap --unshare-net` (`InitAttr.lean:241`), and wire Lean Kernel Arena (`con-leche --verified` + `con-ron` via `lake comparator`) over all live `.ndjson.gz` closures.
  - **Live Feed Emission:** Emit `[DISPATCH|breakthrough]` (`--room main --verify zero_axiom_kit`) reporting `7/7` exploit fixtures fail-closed and `100%` Arena closure parity.
- **`PR-0.2` (`physproof-live` + `PhysProof` + `physproof-forge`): Canonical `epistemic_manifest.json` (`in-toto v1.2` / `SLSA v1.2`) & `autophysis_stream.py`**
  - Extend `extract_physproof.py --stamp-trust` to emit content-addressed `epistemic_manifest.json` wrapped in `in-toto v1.2` / `SLSA v1.2` provenance envelopes (mechanically syncing `TRUST.md` closure counts, `#94`/`#96`/`#102` advisories, `formalization.yaml`, and `proofs.json`, plus optional `--export-rocrate`).
  - Land stdlib-only `physproof-forge/forge/autophysis_stream.py` (`dependencies = []`, `assert_zero_pii`-gated) and record **Milestone `autophysis-w0-quorum-manifest`** in `chronicle/milestones.json` + `[DISPATCH|milestone]` to `#live`.

---

### Wave 1A (`G1A`) — Pure-Lean Physics Charts, Autophysis Validation Overhaul & `244`-Bit Dual-$P_{61}$ MAC
**Window:** Days 3–12 (`Due 2027-01-03`) · **Repos:** `PhysProof`, `physproof-system` · **Budget:** `<= 15%` weekly swarm/CU cap

- **`PR-1A.1` (`PhysProof`): Quotient `UnitChart` Split & Natural-Unit Collision Fix**
  - Refactor [PhysicalConstants.lean](../../PhysProof/Foundations/PhysicalConstants.lean#L1-L40) (`40` LOC) from rank-5 unconditional `.val = 1` ($\det = +2$, $10^{35}$ meter/$\ell_P$ collision) into chart-free `PhysQty (d : Dimension)` vs. explicit `UnitChart` quotients (`SI`, `Natural` [rank 3], `Planck` [rank 4], $\det(M_U) \neq 0$, preserving $\alpha \approx 1/137.036$); update [SchrodingerEquation.lean](../../PhysProof/Physics/Quantum/SchrodingerEquation.lean#L124-L128) (`1` active consumer) and remove `3` unused imports.
  - **Live Feed Emission:** `[DISPATCH|checkpoint]` (`--room lab --doc physproof:docs/blueprints/2026-12-19_noetheron_autophysis_epistemology_master_plan.md`) streaming the rank-$\le 4$ `UnitChart` theorem and `#check_failure` $1\text{ m} + \ell_P$ collision kill.
- **`PR-1A.2` (`PhysProof`): Fix All 4 Verified `PhysProof/Validation/*` Epistemic Defects**
  1. [Measurement.lean](../../PhysProof/Validation/Measurement.lean#L41-L110): Require `(hdim : m1.dimension = m2.dimension)` on `addValues` and `subValues`.
  2. [TestablePrediction.lean](../../PhysProof/Validation/TestablePrediction.lean#L9-L24) & [Consistency.lean](../../PhysProof/Validation/Consistency.lean#L54-L75): Split `InequalityPrediction` (`slackFactor : ℚ` + `refutable`) from sharp rational `PointPrediction` (dimension-checked pull $z^2 \in \mathbb{Q}$, correlated rational `LDL^T` $\chi^2 / \mathrm{dof}$, and compositional SAVI e-process wealth products $\prod_i E_i$—eliminating the `> 1,590σ` padding that passed `25.71σ` transposed $\alpha^{-1}$ in [MutationTest.lean](../../PhysProof/Validation/MutationTest.lean)).
  3. [Omnibus.lean](../../PhysProof/Validation/Omnibus.lean#L120-L145): Remove fail-open `priorRegime := .DirectPriorFree` default (`253/262` validation & `148/157` band entries); enforce downward-ratcheted `priorRegime_unaudited_ceiling` + transitive constant taint check (`collectTransitivePhysProofConsts`).
  4. [Omnibus.lean](../../PhysProof/Validation/Omnibus.lean#L1480-L1493): Unify `100%` of on-disk pure-`CIC_0` raw-data certs (`Hensen`, `NIST Bell`, `CMS`, `Cosmology LDL^T`, `LVK Kerr`, `OSIRIS QPU`, `Landauer`, `AlphaRecoil`) under `E4CertificateDescriptor` in `rawValidationRegistry`.
- **`PR-1A.3` (`PhysProof`): `E4DischargeCore.lean` `Stoch_QBS` Copy-Naturality, `> 3.0σ` Branching & Clean-Room `ArbBall`**
  - Add `calAncestors` DAG disjointness, `BranchedConstant` (`> 3.0σ`), `ProspectivePreCommitted` OED lock, mandatory non-zero pre-ADC `ApparatusModel` systematic intervals, and clean-room `CC0-1.0` `ArbBall` (`0` floats, `0 B` `LGPL-3.0`) to [E4DischargeCore.lean](../../PhysProof/Validation/RawData/E4DischargeCore.lean#L31-L170).
- **`PR-1A.4` (`physproof-system`): `244`-Bit TRNG-Gated Dual-$P_{61}$ Post-ADC MAC (`< 10^-30`)**
  - Prove dual-$P_{61}$ Wegman–Carter MAC ($\le 1.88 \times 10^{-37} d^2$) across [ItsCrypto.lean](https://github.com/mischa-thisness/physproof-system/blob/main/isa/PhysProofISA/ItsCrypto.lean), `P61Rv64Mac.lean`, and `Mac61Tile.lean`.
  - **Live Feed Emissions:** `[DISPATCH|breakthrough]` to `--room lab` (`25.71σ` transposed-$\alpha^{-1}$ mutant killed, `0` fail-open `PriorRegime`), `[DISPATCH|checkpoint]` to `--room soc` & `--room lean-os` (`244`-bit dual-$P_{61}$ MAC), and signed `#journal` **Milestone `autophysis-w1a-epistemic-ratchet`** (`[DISPATCH|milestone]` to `--room main`).

---

### Wave 1B-Alpha (`G1-ALPHA`) — Pre-Verus `#![no_std]` `Core-BDAG` Spike, `Init.bdag` Sharding & Non-Lean Foundational Co-Anchoring
**Window:** Days 13–28 (`Hard Revisit 2027-01-17`) · **Repos:** `verified-metal`, `physproof-system`, `physproof-live`, `physproof-forge` · **Rule:** **`0` Verus LOC Allowed**

- **`PR-1B.1` (`verified-metal` + `physproof-live`): Unverified `#![no_std]` `Core-BDAG` + Dual-Boundary `(H_sig, H_cert)` Pruner**
  - Extend `verified-metal` (`stage0-lrat-check` + `vm-pcbm-format`) with unverified `#![no_std]` `noetheron-core-bdag` (`<= 2,950` LOC, `0` floats, `0` dead `Dim`/`R_thermo`/2LTT opcodes, transitive `LEAN_COMPAT` bit in `H_sig`, `13`-op `ConvCert` + `~600`-LOC RegVM + LRAT) + Lean-`v4.37.0` exporter (`<= 1,500` LOC search) + `(H_sig, H_cert)` cone pruner cutting **both** `Init.bdag` (`1,094` `Init`/`Std` auxiliaries in Plane-1 closures) and Mathlib4 lemma boundaries (`<= 500 KiB` / `< 250 ms` Wasm32 leaf shards).
- **`PR-1B.2` (`physproof-forge` + `physproof-system`): True Non-Lean Foundational Co-Anchoring (`mm0-c`, CakeML & `Carcara`/`Ethos`)**
  - Dual-check canonical `.edag` v0.1 payloads (`CosmologyLDLCert`, `NistBell2015Cert`, `Cmos0`) directly in **`CC0-1.0` Metamath Zero (`mm0-c`, `819`-LOC `verifier.c`)** and **CakeML (`cake_lpr` pattern)** (`0` Lean proof-term translation!), and discharge `physproof-system`'s `8` `bv_decide` sites via `stage0-lrat-check` + `Carcara 1.2.0` (Alethe) / `Ethos 0.3.0` (Eunoia/CPC).
  - **Live Feed Emissions:** Stream per-closure `.bdag.zst` compression & Wasm32 latency cards (`[DISPATCH|checkpoint]`, `--room engine --metal crates/noetheron-core-bdag/src/lib.rs`), emit `[DISPATCH|breakthrough]` (`--room main --room engine`) when `mm0-c` (`CC0-1.0`) and CakeML independently co-anchor `3/3` `.edag` certificates + `8/8` `bv_decide` retirements, and record `#journal` **Milestone `noetheron-w1b-alpha-coanchor-gate`** (or trigger pre-armed **Path C-Zero Pivot** if `.bdag.zst > 2.5x` `.ndjson.gz` or `> 1.50x` `con-leche`).

---

### Wave 1C (`G2-CHART` & `Autophysis`) — Quotient-Chart HNF, Live `Class C -> Class A` OED & Metrology/Defeater Stream
**Window:** Days 13–42 (Parallel Off-Kernel in `physproof-forge`, `Due 2027-01-31`) · **Repos:** `physproof-forge`, `physproof-live` (`dependencies = []`)

- **`PR-1C.1` (`physproof-forge` + `PhysProof` Sample): Two-Regime `G2-Chart` Integer-HNF Solver & `40`-Mutant Gauntlet**
  - Pure-stdlib Kennedy integer-HNF $\mathbb{Z}^7$ solver (`forge/units_hnf.py`): polymorphic $\ker_{\mathbb{Z}}(A)$ on math + 1-line `Coord(UnitChart.Natural, [d])` module headers on `50` `Physics/*` modules (`0` forced AST $c, \hbar$ insertions), killing `>= 95%` (`38/40`) planted unit mutants (`0` vacuous $\mathbf{d}=\mathbf{0}$ passes).
  - **Live Feed Emission:** `autophysis_stream.py` emits live mutant-kill & chart-typing progress to `--room lab`.
- **`PR-1C.2` (`physproof-forge` + `physproof-live`): `Autophysis` `ArbBall` / Bernstein OED & Live `#engine` `Class C -> Class A` Promotion**
  - Upgrade [ipm_boed_fp64.py](https://github.com/mischa-thisness/physproof-forge/blob/main/wave2/ipm_boed_fp64.py) with clean-room stdlib `CC0-1.0` `ArbBall` + Empirical Bernstein `DyadicLBInt` lower bounds (`0` neural surrogates in `E4`, `0 B` `LGPL-3.0`).
  - **Live Feed & `#engine` Emission:** Stream candidate OED episodes into `#engine` (`engine.bin` via `build_pple_v1_live.py`) and `--room engine` / `--room lab` first as amber **`CLASS C EMPIRICAL`** (`0x0005`), broadcast the live `0 / 100` synthetic-null + `0.60σ` `WP25` muon $g-2$ negative-control sweep, and emit `[DISPATCH|breakthrough]` + green **`CLASS A`** (`0x0007`) promotion as `>= 2` `ProspectivePreCommitted` `.edag` OED witnesses ($g_{\text{LB}}(x^*) > 0$ on `5.49σ` Rb–Cs $\alpha$, `4.4–5.1σ` $\tau_n$, LO-HVP) pass both Lean `E4DischargeCore` and `mm0-c`/CakeML!
- **`PR-1C.3` (`physproof-forge` + `physproof-live`): Metrology/HEP Feeds & Justification Logic (`t : F` / `isCounter`) Live Defeaters**
  - Stdlib adapters ingesting **`PDG 2026.0`**, **`HEPData 1.0.1`**, **`HS3`** (optional out-of-process `pyhf 0.8.0`), **`NIST CODATA 2022` covariances**, and **`BIPM GUM` / `2025 Digital SI (D-SI)`** into `.edag` + Justification Logic `t : F` / `isCounter` AGM defeater nodes in `epistemic_manifest.json`, streaming live `BranchedConstant` (`> 3.0σ`) & defeater cards to `--room lab` (`#lab/quest`) and recording `#journal` **Milestone `autophysis-w1c-live-epistemology`**.

---

### Wave 1B-Beta (`G1-BETA`) — Formal Verification, `Ext-EDAG` & Production Wasm32 + RV64GC Cutover
**Window:** Days 29–56 (`Due 2027-02-14`, **Gated on `G1-ALPHA` Pass**) · **Repos:** `verified-metal`, `physproof-system`, `physproof-live`

- **`PR-1B.3`:** Add `#![no_std]` `Ext-EDAG` (`<= 450` LOC) + `Core-BDAG` (`<= 2,950` LOC = **`<= 3,400` total LOC**), discharge Verus panic-freedom/determinism proofs (`0` `assume`/`admit`, `0` floats, `0 B` `LGPL`), kill `40/40` soundness/hardware mutants (`Cmos0` `17/17`), cut over `kernel.wasm <= 450 KiB` gz across `100%` of `physproof-live` closures, boot bare-metal `riscv64gc` self-verification in `physproof-system`, and publish the closing `#journal` **Milestone `noetheron-autophysis-v1-cutover`** + `[DISPATCH|milestone]` across `--room main`, `--room engine`, `--room lab`, `--room soc`, and `--room lean-os`. *(Stage 2 `.noeth` stays at **`0` LOC** through `>= 2027-06-30`.)*

---

## 4. Master Gate & Armed Kill-Criteria Matrix

| Wave / Gate | Target Repos | Deadline | Hard Pass Metric & Required `#live` Dispatch | Armed Kill / Fallback Trigger |
| :--- | :--- | :---: | :--- | :--- |
| **Wave 0 · `G0-P0`** | `physproof-forge`, `physproof-live`, `PhysProof` | **`2026-12-22`** | Sanctuary docs live; `#96` `len(obj)==1` + `#95`/`#100`–`#102` pass `7/7` exploit tests; `100%` closures pass `con-leche --verified`; `in-toto v1.2` manifest sync; `[DISPATCH|build_wave]` + `[DISPATCH|milestone]` live. | Block `standard_axioms_only` badges in `physproof-live` until `7/7` exploit fixtures fail-closed. |
| **Continuous · `G0-CAP`** | All Repos | Weekly | `<= 15%` weekly swarm hours, `<= 150` Colab CUs/wk, `0` new top-level repos, `<= 7` days active physics campaign slip. | Pause Wave 1B immediately; ship Wave 0 + Wave 1A only until physics velocity returns to `100%`. |
| **Wave 1A · `G1A`** | `PhysProof`, `physproof-system` | **`2027-01-03`** | `UnitChart` ($\det \neq 0$) green; `Measurement.lean` dim lock; `Inequality` vs `Point` ($z^2, \chi^2$, SAVI); `Omnibus.lean` `253/262` fail-open closed + raw certs unified; `E4` `CalAncestors`/`ArbBall`; `244`-bit dual-$P_{61}$ MAC; `#live` + `#journal` milestone emitted. | Roll back any PR regressing `TRUST.md` ratchets; block Wave 1B cutover until blind 3-mode `/lean-audit` passes. |
| **Wave 1B-α · `G1-ALPHA`** | `verified-metal`, `physproof-system`, `physproof-live`, `physproof-forge` | **`2027-01-17`** | `0` Verus LOC; `.bdag.zst <= 2.0x` `.ndjson.gz` (kill `> 2.5x`); `<= 1.25x` `con-leche` (kill `> 1.50x`); `<= 1,500` LOC search; `Init.bdag` + Mathlib4 shards `<= 500 KiB` / `< 250 ms` Wasm32; `mm0-c`/CakeML co-anchors `3/3` `.edag` certs; `8/8` `bv_decide` retired; `#engine` + `#live` dispatches verified. | **Fire Path C-Zero Pivot:** Kill Mathlib4 `ConvCert` & Verus; keep `#96`-patched `physproof-kernel` + Arena for Mathlib4; scope `#![no_std]` (`<= 2,200` LOC) + `mm0-c`/CakeML strictly to Plane-1 `CIC_0` RV64, LRAT & `Ext-EDAG`. |
| **Wave 1C · `G2-CHART`** | `physproof-forge`, `physproof-live` | **`2027-01-31`** | `>= 95%` (`38/40`) unit-mutant kill (`0` $\mathbf{d}=\mathbf{0}$); `>= 75%` of `50` `Physics/*` typed via 1-line `UnitChart` headers; `0/100` `Autophysis` null false positives; `>= 2` `Class C -> Class A` OED promotions streamed live to `#engine` & `#lab`; `dependencies = []`. | Cancel legacy raw-`ℝ` unit retrofits (`0` AST rewrites); block `Autophysis` `E4` OED badge promotion on any null false positive. |
| **Wave 1B-β · `G1-BETA`** | `verified-metal`, `physproof-system`, `physproof-live` | **`2027-02-14`** | `<= 3,400` `#![no_std]` LOC (`0` Verus admits, `0` floats, `0 B` `LGPL`); `40/40` mutants killed; `kernel.wasm <= 450 KiB` gz; RV64 self-host boot; final `#journal` + `#live` milestone live. | Retain `#96`-patched `physproof-kernel` + Arena in production until `100%` mutant kill and `0` admits hold. |
| **Quarantine · `G3-FREEZE`** | All Repos | **`>= 2027-06-30`** | **`0` LOC** on `.noeth` parser/LSP, `wasm64` CoW host, Pancake/MLIR compiler, and `+350`-LOC `Dim`/`R_thermo`/2LTT kernel type-formers. | Keep Lean 4 permanently as sole authoring surface unless all 4 conjunctive unlock criteria pass post-`2027-06-30`. |

---

## 5. Fresh-Session Copy-Paste Launch Prompt

> [!TIP]
> **How to Run in a Fresh Session:** Open a new session in `PhysProof` (also saved on disk at `docs/blueprints/2026-12-19_noetheron_autophysis_epistemology_launch_prompt.md`), paste the prompt block below (use `/goal` for single-coordinator + parallel subagents, or prepend `/swarm` before `/goal` for full multi-worker Swarm War Room execution), and hit Send.

````markdown
/goal Execute the ratified **Unified 5-Wave Master Action Plan: Noetheron, Autophysis & Prover-Independent Epistemology** (`CNL-20261220-3702`, synthesizing `DR-20261217-39F1`, `DR-20261219-E82E`, and `DR-20261220-4B50`) across `PhysProof` (`CC0-1.0`), `physproof-system` (`MIT`), `physproof-forge` (`MIT`, stdlib-only `dependencies = []`), `physproof-live` (`MIT`, `https://physproof.thisness.us/`), and `verified-metal` — **streaming every wave, epistemic ratchet, `Class C -> Class A` OED promotion, and non-Lean co-anchor receipt live to `https://physproof.thisness.us/#live`, `#engine`, `#lab`, and `#journal`!**

### 0. Authoritative Grounding & Sibling-Safe Preflight (Run First!)
1. **Read Saved Charter & Blueprints:**
   - Query `CNL-20261220-3702`, `DR-20261217-39F1`, `DR-20261219-E82E`, and `DR-20261220-4B50` in the session decision/research ledger if available, and read:
     - `docs/blueprints/2026-12-19_noetheron_autophysis_epistemology_master_plan.md`
     - `docs/council/CNL-20261220-3702_noetheron_autophysis_execution_strategy.md`
     - `docs/research/DR-20261220-4B50_prover_independent_cic0_epistemology.md`
     - `docs/research/DR-20261219-E82E_noetheron_autophysis_unified_physics_language.md`
     - `docs/research/DR-20261217-39F1_robust_lean_alternative_microkernel.md`
   - Read `AGENTS.md` and `TRUST.md` across `PhysProof`, `physproof-system`, `physproof-forge`, and `physproof-live`.
2. **Sibling Coexistence & Cloud Hygiene Check (CRITICAL):**
   - Run `git status --short --branch` and `git log -n 5 --oneline` across all 5 local repos (`PhysProof`, `physproof-system`, `physproof-forge`, `physproof-live`, `verified-metal`) and check active Colab runtime sessions and compute-unit balances first.
   - Compose cleanly with all recently landed or in-flight sibling work (including `CNL-20261220-BEA0` WeakBSD / `#lab/zeta` `module + import all` shards and `116` Wasm closures, plus `CNL-20261220-BC75` `verified-metal` consolidation)—**zero clobbers, zero shared Colab VM kills (`physproof-colab`), `0` new top-level repositories, and `<= 15%` weekly swarm / `<= 150` Colab CU cap**.
3. **Attach Live Observatory Streaming Immediately (`https://physproof.thisness.us/#live`):**
   - Verify/attach zero-PII thought-trace & compiler streaming (`physproof-colab stream-trace` / `physproof-live/scripts/physproof_streamd.py`, strict `PLANNER_RESPONSE`-only scrubber; never read or echo credential files in shell—`emit_session_dispatch.py` resolves `LIVE_INGEST_TOKEN` headlessly via configured secret storage).
   - **Mandatory Live Feed Rule:** Emit structured, high-signal, zero-PII `[DISPATCH|build_wave]`, `[DISPATCH|checkpoint]`, `[DISPATCH|breakthrough]`, and `[DISPATCH|milestone]` cards via `python <physproof-live>/scripts/emit_session_dispatch.py` across `--room main`, `--room lab`, `--room engine`, `--room soc`, and `--room lean-os` at **every** wave start, major breakthrough/mutant-kill, `Class C -> Class A` OED promotion, and signed `#journal/<wave-id>` wave completion!

---

### 1. Execute the Fail-Closed 5-Wave DAG End-to-End

#### Wave 0 (`G0-P0`) — Sanctuary Publication, Live Kickoff Dispatch, `#96` Differential Fix & `in-toto v1.2` Manifest
1. **`PR-0.0` (Sanctuary + Live Kickoff):** Index the 6 scrubbed `CNL-20261220-3702` / `DR-*` / Master Plan docs in `PhysProof/docs/README.md` and `physproof-live/public/docs_data.js` (`PANEL_DOCS`), pass `python <physproof-live>/scripts/privacy_scan.py` (`0` hits), deploy/sync Sanctuary docs, and emit the opening `[DISPATCH|build_wave]` card to `--room main` and `--room lab` linking `--doc physproof:docs/blueprints/2026-12-19_noetheron_autophysis_epistemology_master_plan.md`.
2. **`PR-0.1` (`nanoda_lib #96` Opposite-Precedence Fix + `#95`/`#100`–`#102` + Arena CI):**
   - Enforce single-kind NDJSON lines (`matched_kinds == 1` across `{"meta","in","il","ie","thm","def","axiom","opaque","quot","inductive"}`) in `physproof-forge/guards/ndjson_pin.py` and pre-flight validation before `parse_export_file` in `physproof-live/crates/physproof-kernel/src/lib.rs`, plus fail-closed pre-flight guards for `#95` (`imax 0 u`), `#100`/`#101` (mutual/self-nested inductives), and `#102` (indexed 1-ctor `Expr::Proj` returning `ok: false` JSON rather than Wasm `unwrap()` abort).
   - Add Rust + Wasm (`tests/kernel_axiom_soundness.test.mjs`) + Python exploit tests (`7/7` fixtures: `#17202`, `#94`–`#102` fail-closed), wrap `lake` CI in `bwrap --unshare-net`, and run Lean Kernel Arena (`con-leche --verified` + `con-ron`) across all live closures in `public/data/proofs.json`. Emit `[DISPATCH|breakthrough]` to `--room main`!
3. **`PR-0.2` (`epistemic_manifest.json` + `autophysis_stream.py`):**
   - Extend `extract_physproof.py --stamp-trust` to generate content-addressed `epistemic_manifest.json` with `in-toto v1.2` / `SLSA v1.2` provenance statements, mechanically syncing `TRUST.md`, `formalization.yaml`, and `proofs.json` (eliminating closure-count and advisory drift).
   - Implement stdlib-only `physproof-forge/forge/autophysis_stream.py` (`dependencies = []` enforced by `guards/spdx_audit.py`, `assert_zero_pii`-gated) for live Autophysis `#live`/`#lab`/`#engine` telemetry. Record signed `#journal` milestone `autophysis-w0-quorum-manifest` in `chronicle/milestones.json` + `[DISPATCH|milestone]`.

#### Wave 1A (`G1A`) — Quotient `UnitChart`, 4 `PhysProof/Validation/*` Fixes, `E4` `ArbBall` & `244`-Bit Dual-`P61` MAC
1. **`PR-1A.1` (`PhysicalConstants.lean`):** Replace unconditional rank-5 `.val = 1` (`det = +2`, $10^{35}$ meter/$\ell_P$ collision) with chart-free `PhysQty d` vs. quotient `Coord U d` (`SI`, `Natural` [rank 3], `Planck` [rank 4], `det(M_U) != 0`, preserving $\alpha \approx 1/137.036$); update `SchrodingerEquation.lean:124-128` (`1` consumer) and prune `3` unused imports. Emit `[DISPATCH|checkpoint]` to `--room lab`.
2. **`PR-1A.2` (4 Validation Epistemic Fixes):**
   - Add `(hdim : m1.dimension = m2.dimension)` to `Measurement.addValues` & `subValues` (`Measurement.lean:41-103`).
   - Split `InequalityPrediction` (`slackFactor : ℚ` + `refutable`) vs. exact rational `PointPrediction` (dimension-checked pull $z^2 \in \mathbb{Q}$, correlated `LDL^T` $\chi^2/\mathrm{dof}$, compositional SAVI e-process wealth $\prod_i E_i$—killing the `25.71σ` transposed-$\alpha^{-1}$ mutant pass!).
   - Close `Omnibus.lean`'s fail-open `priorRegime := .DirectPriorFree` default (`253/262` validation & `148/157` band entries) via a downward-ratcheted `priorRegime_unaudited_ceiling` + transitive constant taint scan (`collectTransitivePhysProofConsts`).
   - Unify `100%` of on-disk pure-`CIC_0` raw-data certs (`Hensen`, `NIST Bell`, `CMS`, `Cosmology LDL^T`, `LVK Kerr`, `OSIRIS QPU`, `Landauer`, `AlphaRecoil`) under `E4CertificateDescriptor` in `rawValidationRegistry` (`Omnibus.lean:1482`).
3. **`PR-1A.3` (`E4DischargeCore.lean`) & `PR-1A.4` (`physproof-system` Dual-`P61`):**
   - Add `calAncestors` DAG disjointness (`Stoch_QBS` copy-naturality), `> 3.0σ` `BranchedConstant` quarantine, `ProspectivePreCommitted` OED lock, explicit non-zero pre-ADC `ApparatusModel` systematic intervals, and clean-room `CC0-1.0` `ArbBall` (`0` floats, `0 B` `LGPL-3.0`) to `E4DischargeCore.lean`.
   - Prove `244`-bit TRNG-gated dual-`P61` MAC ($\le 1.88 \times 10^{-37} d^2$, `0` `sorry`) across `ItsCrypto.lean`, `P61Rv64Mac.lean`, and `Mac61Tile.lean`.
   - Verify via `physproof-colab build` (`9/9` `RootGates.lean` linters, `check_lean_hygiene.py` `0` errors, `>= 12` `#check_failure` mutants, blind 3-mode `/lean-audit`), emit `--room lab` / `--room soc` / `--room lean-os` dispatches, and record `#journal` milestone `autophysis-w1a-epistemic-ratchet` + `[DISPATCH|milestone]`.

#### Wave 1B-Alpha (`G1-ALPHA`) — Pre-Verus `#![no_std]` `Core-BDAG` Spike, `Init.bdag` Pruning & Non-Lean Co-Anchors (`0` Verus LOC!)
1. **`PR-1B.1` (`verified-metal` + `physproof-live`):** Prototype unverified `#![no_std]` `noetheron-core-bdag` (`<= 2,950` LOC, reusing `stage0-lrat-check` `906` LOC + `vm-pcbm-format` `713` LOC, `0` floats, `0` dead `Dim`/`R_thermo`/2LTT opcodes, transitive `LEAN_COMPAT` bit in `H_sig`, `13`-op `ConvCert` + `~600`-LOC RegVM + LRAT) + Lean-`v4.37.0` exporter (`<= 1,500` LOC search) + `(H_sig, H_cert)` cone pruner cutting **both** `Init.bdag` (`1,094` `Init`/`Std` decls) and Mathlib4 lemma boundaries (`<= 500 KiB` / `< 250 ms` Wasm32 shards).
2. **`PR-1B.2` (True Non-Lean Foundational Co-Anchoring):** Dual-check canonical `.edag` v0.1 payloads (`CosmologyLDLCert`, `NistBell2015Cert`, `Cmos0`) directly in **`CC0-1.0` Metamath Zero (`mm0-c`, `819`-LOC `verifier.c`)** and **CakeML (`cake_lpr` pattern)** (`0` proof-term translation!), and discharge `physproof-system`'s `8` `bv_decide` sites via `stage0-lrat-check` + `Carcara 1.2.0` (Alethe) / `Ethos 0.3.0` (Eunoia/CPC).
3. **Evaluate Binding `G1-ALPHA` Gate (Stream live to `--room engine` & `--room main`):**
   - Require `.bdag.zst <= 2.0x` `.ndjson.gz` (hard kill `> 2.5x`), `<= 1.25x` `con-leche` (hard kill `> 1.50x`), `<= 1,500` LOC search, `<= 500 KiB` / `< 250 ms` Wasm32 on Plane-1 + `5` heaviest Plane-2 leaf shards, `8/8` `bv_decide` retired, and `3/3` `.edag` certs co-anchored by `mm0-c`/CakeML.
   - **If breached:** Automatically execute **Path C-Zero Pivot** (abort Verus & Mathlib4 `ConvCert`, keep `#96`-patched `physproof-kernel` + Arena for Mathlib4, and scope `<= 2,200`-LOC `#![no_std]` kernel + `mm0-c`/CakeML strictly to Plane-1 `CIC_0` RV64, LRAT, and `Ext-EDAG`), documenting the pivot transparently in `#journal` and `#live`!

#### Wave 1C (`G2-CHART` & `Autophysis`) — Quotient-Chart HNF, Live `Class C -> Class A` OED & Metrology/Defeater Stream
1. **`PR-1C.1` (`forge/units_hnf.py`):** Stdlib Kennedy integer-HNF $\mathbb{Z}^7$ solver (`ker_Z(A)` on math + 1-line `Coord(UnitChart.Natural, [d])` headers on `50` `Physics/*` files, `0` AST $c,\hbar$ rewrites), killing `>= 95%` (`38/40`) planted unit mutants (`0` vacuous `d = 0` passes). Stream mutant kills via `autophysis_stream.py` to `--room lab`.
2. **`PR-1C.2` (`Autophysis` `ArbBall` OED & Live `#engine` Promotion):** Upgrade `wave2/ipm_boed_fp64.py` with clean-room `CC0-1.0` `ArbBall` / Empirical Bernstein `DyadicLBInt` lower bounds (`0` neural surrogates in `E4`, `0 B` `LGPL-3.0`). Stream candidates to `#engine` (`build_pple_v1_live.py`) and `#live` as amber `CLASS C` (`0x0005`), pass `0 / 100` synthetic nulls + `0.60σ` `WP25` muon $g-2$ null control, and stream green `CLASS A` (`0x0007`) `[DISPATCH|breakthrough]` promotions on `>= 2` `ProspectivePreCommitted` OED witnesses ($g_{\text{LB}}(x^*) > 0$ on `5.49σ` Rb–Cs $\alpha$, `4.4–5.1σ` $\tau_n$, LO-HVP) dual-checked by `E4DischargeCore` + `mm0-c`/CakeML!
3. **`PR-1C.3` (Metrology & Defeaters):** Stdlib adapters for `PDG 2026.0`, `HEPData 1.0.1`, `HS3` (optional out-of-process `pyhf 0.8.0`), `NIST CODATA 2022` covariances, and `BIPM GUM` / `2025 Digital SI (D-SI)` emitting `.edag` payloads + Justification Logic `t : F` / `isCounter` AGM defeaters in `epistemic_manifest.json`, streaming `BranchedConstant` (`> 3.0σ`) & defeater events to `--room lab` (`#lab/quest`) and recording `#journal` milestone `autophysis-w1c-live-epistemology`.

#### Wave 1B-Beta (`G1-BETA`, Gated on `G1-ALPHA` Pass) — Verified Sidecar & Production Wasm32 + RV64GC Cutover
- Add `#![no_std]` `Ext-EDAG` (`<= 450` LOC) + `Core-BDAG` (`<= 2,950` LOC = `<= 3,400` total LOC, or `<= 2,200`-LOC Path C-Zero kernel if pivoted), discharge Verus panic-freedom/determinism proofs (`0` `assume`/`admit`, `0` floats, `0 B` `LGPL`), kill `40/40` mutants (`Cmos0` `17/17`), deploy `kernel.wasm <= 450 KiB` gz (`+0 B` on `/` cold boot), boot bare-metal `riscv64gc` self-verification in `physproof-system`, and publish final `#journal` milestone `noetheron-autophysis-v1-cutover` + `[DISPATCH|milestone]`. Keep Stage 2 (`.noeth` parser/LSP, `wasm64` CoW host, Pancake/MLIR compiler) strictly at **`0` LOC** (`G3-FREEZE`).

---

### 2. Definition of Done
- Every wave (`W0`, `W1A`, `W1B-α`, `W1C`, `W1B-β`) verified end-to-end with `0` escape hatches, `9/9` `RootGates.lean` linters, blind 3-mode `/lean-audit` PASS, `guards/spdx_audit.py` (`dependencies = []`) PASS, `privacy_scan.py` `0` PII/path/secret hits, `+0 B` `/` cold-boot drift, and `0.00 CU/hr` idle Colab burn after teardown.
- `https://physproof.thisness.us/#live`, `#engine`, `#lab`, `#journal`, and Reading Sanctuary (`?src=...`) display the complete, verifiable live chronicle of Autophysis Epistemology from `#96` parser-differential closure through non-Lean `mm0-c`/CakeML dual-anchored `Class A` physical discovery certificates.
````
