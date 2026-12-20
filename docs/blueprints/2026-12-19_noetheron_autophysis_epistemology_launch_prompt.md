# Autonomous `/goal` (or `/swarm /goal`) Launch Prompt: Noetheron, Autophysis & Prover-Independent Epistemology (`CNL-20261220-3702`)

> [!TIP]
> **How to Launch in a Fresh Session**
> 1. Open a **fresh agent session** in `PhysProof` (`robust_lean_alternative_proposal` or `main`).
> 2. Select your preferred high-tier frontier model, **copy the entire fenced block below** (keep `/goal` for single-coordinator + subagents, or prepend `/swarm` before `/goal` for multi-worker Swarm War Room mode), and hit **Send**.
> 3. **Watch Live on the Observatory:** Open `https://physproof.thisness.us/#live` (plus `#engine`, `#lab`, `#journal`, and Reading Sanctuary) to watch real-time `[DISPATCH|...]` cards, `Class C -> Class A` OED promotions, mutant kills, and `mm0-c`/CakeML dual-checker receipts stream live as each wave executes.
> 4. **Companion Governance Archive:** Paired with Master Action Plan [`2026-12-19_noetheron_autophysis_epistemology_master_plan.md`](2026-12-19_noetheron_autophysis_epistemology_master_plan.md), Executive Council Charter [`CNL-20261220-3702`](../council/CNL-20261220-3702_noetheron_autophysis_execution_strategy.md), and Deep Research Dossiers [`DR-20261217-39F1`](../research/DR-20261217-39F1_robust_lean_alternative_microkernel.md), [`DR-20261219-E82E`](../research/DR-20261219-E82E_noetheron_autophysis_unified_physics_language.md), and [`DR-20261220-4B50`](../research/DR-20261220-4B50_prover_independent_cic0_epistemology.md).

---

## Copy-Paste Launch Prompt

```markdown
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
```
