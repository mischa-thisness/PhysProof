# PhysProof Track 3 — v1 `E4` New-Session Implementation Prompt Plan

> [!NOTE]
> **Archived Execution Plan:** Council-locked (`CNL-20261207-D2AB`) implementation specification used to execute Track 3 v1 E4 raw-data verification.

> **Governed By:** Executive Council `CNL-20261207-D2AB` (`7/7` Unanimous `APPROVE_WITH_GATES`, `92%` conf) · Deep Research `DR-20261206-T3E4` · Cross-Council Day-0 Parity Check `CNL-20261207-F8B5`  
> **Target Repos:** `PhysProof` (`origin/main` @ Lean `v4.36.0`) & `physproof-live`  
> **Hard Ship Scope:** Two-Cone `Init`-only Zero-`omega` Hensen 2015 `E4` Micro-Kernel + CI-Only Mathlib `BellBridge` + Additive `Omnibus` Registry + Zero-Byte Two-Phase `PPLG v3` Rollout + Zero-DO, Zero-4TU, Lazy JS `#lab` v1 Cockpit

---

## Pre-Flight Notes Before You Paste Into a New Session

1. **Start From Fresh `origin/main` (`v4.36.0`), NOT the Old `applied_physics_verification` Worktree:** Council `CNL-20261207-F8B5`'s live git check caught that `origin/main` (`2149dccc`) is already 14 commits ahead and running `leanprover/lean4:v4.36.0` with a warm `785.1 MiB` olean cache (`1,663` modules). Branch cleanly off `origin/main` (e.g., `git checkout -b feat/track3-e4-v1 origin/main`).
2. **Respect the Strict Stage Gates (`G0 → G1 → G3 → G2/K2`):** Do **not** touch `#lab` frontend code until **Stage 0 (`G0`)** passes live `lean4export 3.1.0` → `public/kernel.wasm` (`nanoda_lib 0.4.33`) timing (`<= 500 KB` gz, `<= 250 ms` warm desktop / `<= 750 ms` mobile, `axioms ⊆ {propext}`).
3. **Optional Day-0 Sidecar Alert:** Track 5 Council also discovered an unrelated P0 `SELECT COUNT(*)` bug in `physproof-live` (`live_trace_room.ts:331, 942, 1026` and `telemetry_hub.ts:795, 864, 993` burning `1.85B rowsRead/day`). Track 3 v1 `#lab` writes **0 DO rows** so it is completely unaffected, and you can either patch that `COUNT(*)` hotfix in a separate 15-minute PR first or keep it strictly decoupled from this v1 `E4` build.

---

## Ready-to-Paste Prompt for a Brand-New Antigravity Session

Copy everything inside the fenced block below and paste it directly as your first prompt in a new session opened in `PhysProof` (or multi-root with `physproof-live`):

````markdown
Implement **PhysProof Track 3 v1 (`E3 → E4` Raw-Data Experimental Verification + Two-Phase `PPLG v3` + Zero-DO Lazy `#lab` v1 Cockpit)** strictly following the unanimous `7/7` Executive Council Decision Record `CNL-20261207-D2AB` (backed by `DR-20261206-T3E4`).

### 0. Pre-Flight & Non-Negotiable Hard Rules
1. **Fresh Branch Off `origin/main` (`v4.36.0`):** Run `git fetch origin` in `PhysProof` and create a clean branch from `origin/main` (Lean `v4.36.0`, warm `olean-cache-v4.36.0`) — do NOT build on any stale `v4.36.0-rc2` worktree.
2. **Cloud-Only Lean Builds:** Offload ALL Lean builds and `lean4export` runs to Google Colab High-RAM via `physproof-colab` (`build`, `check`, etc.) — never run local `lake build` or `lake exe cache get`.
3. **Pure-Kernel Purity (HARD):** Zero `sorry`, zero `native_decide` (`Lean.ofReduceBool`), zero custom axioms (`#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}`; exported `MicroKernel.lean` strictly `⊆ {propext}` and `standard_axioms_only = true` in `nanoda_lib 0.4.33`).
4. **STRICT ZERO-4TU BAN (CC0-1.0 & Append-Only R2 Legal Hard Stop):** NEVER commit `bell_open_data.txt`, the 4,746 candidate rows, the 245-trial sequence, the 16-cell split, or `/lab-hensen2015.bin` into either `PhysProof` (Git) or `physproof-live` (R2). Verbatim 4TU General Terms of Use (Aug 2016) Art. 4(a)-(b) (Non-Commercial + viral attribution) and Art. 9 (termination/indemnification) are incompatible with CC0-1.0 and forever append-only R2. Concrete Hensen 2015 Lean witnesses MUST use **strictly the 8 published `arXiv:1508.05949` Fig. 4a counts**: `(46, 7), (63, 16), (46, 16), (10, 41)` (`n = 245`, `k = 196`, `S = 2.4225`).
5. **Repo & Privacy Hygiene:** Keep `PhysProof` 100% pure Lean (exact 1-line `/-! <Title> — <Summary>. -/` after `import`s, zero `--` narration comments, zero stray `#check`/`#print axioms`, verified with `python <physproof-live>/scripts/check_lean_hygiene.py`). Zero PII, personal emails, hostnames, private IPs, or tokens anywhere.

---

### Stage 0 — Pre-UI `Init`-Only Micro-Kernel & Wasm Benchmark (HARD GATE G0)
**Do NOT touch `physproof-live` `#lab` UI until Gate G0 is empirically green.**

1. Create `PhysProof/Validation/RawData/MicroKernel.lean`:
   - **CRITICAL EXPORT-CONE DISCIPLINE:** Import **strictly `Init` ONLY** (zero `Mathlib`, zero `by omega`, zero `norm_num`, zero `WellFounded.fix` / `termination_by`). Live benchmarks proved a single `by omega` blows closure size from `171 KB` gz (`66–103 ms`) to `4.07 MB` raw (`341–429 ms`), failing `<250 ms`. Use pure `Nat`/`Int` structural recursion with explicit fuel (`nat_extension: true` in `nanoda_lib` checks 4,560-bit `Nat` arithmetic at ~0 ms overhead).
   - Implement:
     a. **Downward-rounded `DyadicLBInt`** (`mant : Nat`, `exp : Int`) with structural-fuel `mulLB` / `powLB` and exact kernel-proved downward-rounding soundness (`val (mulLB a b) ≤ val a * val b`).
     b. **Setting-conditional finite-tree Ville's inequality** over `(a, b)` LHV vertices with explicit settings bias `τ` — enforcing per-setting admissibility so setting-marginal imbalance `(53, 79, 62, 51)` can NEVER be gamed (mathematically blocking the invalid `W = 1017.91` p-hack).
     c. **Exact 4,560-bit biased Elkouss–Wehner binomial tail** (`xi_ub = 300013 / 400000`, `τ = 1.08e-5`, `n = 245`, `k = 196`) certifying `p ≤ 0.039175` (`< 0.04`).
     d. **Dual Hensen 2015 concrete theorem** instantiated **strictly on the 8 published `arXiv:1508.05949` Fig. 4a counts** `(46,7), (63,16), (46,16), (10,41)`:
        - Headline fixed-horizon biased Elkouss–Wehner `p ≤ 0.039175`.
        - Honest anytime-valid setting-conditional `DyadicLBInt` Ville bound (`1092/1024` vs `819/1024` → `W_245 = 5.2367`, `p_Ville = 0.1910`).
     e. **Parametric `heraldingFilter` specification** (do NOT embed 4,746 rows!) + **4 kernel-proved negative controls**:
        1. Any LHV null strategy satisfies `E[W] ≤ 1` (bounded).
        2. An inadmissible bet fails `¬ IsAdmissible`.
        3. Nonzero settings bias `τ > 0` invalidates a tight `τ = 0` bet.
        4. An out-of-window timestamp row is rejected by `heraldingFilter`.
2. Build on Colab via `physproof-colab`, export the concrete Hensen theorem closure via `lean4export 3.1.0` → gzipped NDJSON (`proof-hensen2015_e4.ndjson.gz`), and benchmark it inside `<physproof-live>/public/kernel.wasm` (`nanoda_lib 0.4.33`).
3. **HARD GATE G0 / KILL K1:** Confirm ALL of:
   - `<= 1,000` exported declarations
   - `<= 500 KB` `.ndjson.gz` (`<= 3 MB` raw)
   - `<= 250 ms` warm desktop `verifyMs` (and `<= 750 ms` CPU-throttled mobile)
   - `standard_axioms_only = true` (`axioms ⊆ {propext}`), zero `native_decide` / `sorryAx`.
   - If breached, STOP and audit `lean4export` decl-diff before proceeding.

---

### Stage 1 — CI-Only Mathlib Bridge, Additive `Omnibus` Registration & Audit (HARD GATE G1)
*(Strictly outside the `MicroKernel.lean` export cone.)*

1. Create `PhysProof/Validation/RawData/RawDataDischarge.lean`:
   - `RawDatasetProvenance` (`doi`, `sha256`, `licenseSpdx`, `publishedCountSummary`, `rawArchiveUrl`).
   - `PhysicalAssumptions` (explicit TCB record: `spacelikeSeparated : Bool`, `rngBiasBound : ℚ`, `heraldingFilterKernelChecked : Bool := false`, `fairSamplingScope : String`, `parserSpecHash : String`).
   - Typed 3-state `CausalStatus` inductive: `RetrospectiveCanonical | PostHocSandboxInvalid | ProspectivePreCommitted`.
   - `RawDataDischarge` structure bundling provenance, assumptions, causal status, admissibility proof, and finite-sample rejection bound.
2. Create `PhysProof/Validation/RawData/BellBridge.lean`:
   - Bridge `MicroKernel.lean`'s pure `Init` predicates directly to `PhysProof/Physics/Quantum/BellTheorem.lean` (`chsh_pointwise`) and lift bounds to `ℚ`/`ℝ` so `HeadlineScopeLedger.lean` never demotes the result to `toy_model`.
   - Guard all theorems with `assert_pure_kernel`.
3. Update `PhysProof/Validation/Omnibus.lean` (additively — zero breaking changes to existing 258 `TestablePrediction`s):
   - Add `rawValidationRegistry` + compile-time completeness check `assert_raw_omnibus_complete`.
4. Wire alphabetically into `PhysProof/All.lean`, add root pins to `PhysProof/Validation/RootGates.lean`, codify the permanent **Zero-4TU / Zero-InC-NC** policy in `NOTICE.md`, update `formalization.yaml`, `references.bib`, and `CHANGELOG.md` (`## [Unreleased]`).
5. **HARD GATE G1:** Run `physproof-colab check` on `PhysProof.All` + `PhysProof.Validation.RootGates` (`0` errors across 7 zero-error linters + exact `unusedPhysicsHyp` baseline), `0` violations from `check_lean_hygiene.py`, and run `/lean-audit` (`lean-epistemic-auditor`) on all new Lean files.

---

### Stage 2 — Zero-Byte Two-Phase `PPLG v3` Rollout in `physproof-live` (HARD GATE G3)
**NEVER flip bit 3 under `PPLG v2` (legacy `v2` `B3` nodes have bit 3 = `1` under 24h SWR cache, causing silent `B3 → E4` corruption). Execute strictly in TWO sequential phases:**

1. **Phase A (Readers First — Deploy & Verify Against Existing Live `v2` `graph.bin`):**
   - `crates/physproof-edge/src/lib.rs` (around L117–143): accept `version ∈ {1, 2, 3}`; reject `version == 0 || version >= 4` with error `7`.
   - `crates/physproof-graph/src/lib.rs` (around L251–298): accept `v1..v3`, preserve true `G.pplg_version = ver` (do NOT clamp to `2`), keep `edge_kind >= 5` CSR filter untouched (`E4` reuses `edge_kind = 3`).
   - `public/graph.js` (around L725, L932, L1038–1067):
     * Accept `pplgVersion >= 2` (instead of `=== 2`).
     * Unpack `emp_hi = pplgVersion >= 3 ? ((bp >>> 3) & 1) << 2 : 0` and combine with `(se >>> 4) & 3` into 3-bit `etier` (`0..7`).
     * Widen `extMetaF32[i*4+3]` & `NODE_WGSL` masks from `& 3` → `& 7` (bit 2 = `4` is free below `8 = nodeCitDefect`); add distinct electric-cyan `E4` styling in `LENS_EMPIRICAL` (and audit Canvas2D fallback + any `=== 3` checks).
   - Rebuild `edge.wasm` and `graph.wasm` (`node scripts/build_wasm.mjs`).
   - Add golden tests in `tests/wasm_and_worker.test.mjs`: (a) `v4` returns err `7`, (b) archived `v2` `B3` node with `bridge_prov_flags` bit 3 = `1` decodes strictly as `nodeEmpTier < 4`, (c) `v3` `E4` node decodes `etier == 4` on `edge_kind = 3`.
   - Run `npm run verify` + `privacy_scan.py`, deploy Phase A to Cloudflare Edge, and verify existing live `v2` `graph.bin` renders identically with zero `B3 → E4` regressions.
2. **Phase B (Writer Second):**
   - Update `scripts/metadata_v2.py`: add `"E4": 4` (and reserve `"E3.5": 5` for v2 GWOSC), emit `PPLG version = 3` writing `emp_hi = ((emp_num >> 2) & 1) << 3` into `bridge_prov_flags` bit 3, and detect `rawValidationRegistry` / `RawDataDischarge` modules as `E4`.
   - Run corpus extraction + `npm run verify`, publish `v3` `graph.bin` + dossiers, and verify `E4` nodes glow cleanly on `https://physproof.thisness.us/#graph`.

---

### Stage 3 — Zero-DO, Zero-`/lab.wasm`, Lazy JS `#lab` v1 Cockpit (HARD GATES G2, G3 & K2)
**Zero cold-boot bytes on `/`, zero Durable Object writes (`0` DO RPCs), zero `/lab.wasm`, zero 4TU bytes on R2, strict CSP unchanged.**

1. Publish strictly static R2 artifacts:
   - `/lab.json` (`lab/manifest.json`): 8 published `arXiv:1508.05949` Fig. 4a counts, `CausalStatus: "RetrospectiveCanonical"`, explicit `PhysicalAssumptions` (`heraldingFilterKernelChecked: false`), expected `data.zip` SHA-256 (`c28eb0f075759aef620a0b2e00a70fd675ce712bc8214d11c103f5a3d29492c0`), and proof closure pointer.
   - `/proof-hensen2015_e4.ndjson.gz` (registered in `/proofs.json` for `VERIFY KERNEL` + `#lab`).
   - Register `/lab.json` in `wrangler.jsonc` `run_worker_first` and `src/worker.ts` `GET`/`PUT /` (never call any DO in `handleRootHtml`).
2. Add lazy `#lab` view (`switchView('lab')` in `public/app.js` dynamically importing `/lab.js?v=...`, keeping desktop `1280px` and mobile `390px` header non-wrapping):
   - **Panel 1 — Dual Inference & 1-Click `nanoda_lib` Wasm Verify Card:** Headlines exact biased Elkouss–Wehner (`p = 0.039175`) side-by-side with honest setting-conditional `DyadicLB` Ville (`W_245 = 5.2367, p = 0.1910`) + live 1-click verify button invoking existing `/kernel_worker.js` (`public/kernel.wasm`) displaying exact `verifyMs`, decl count, and `standard_axioms_only`.
   - **Panel 2 — 8-Bar Fig. 4a / CHSH Matrix & Watermarked Post-Hoc Sandbox:** Displays the 8 published bars & CHSH `S = 2.4225` vs LHV `2.0` / Tsirelson `2√2`. Any interactive bet/slider tweak MUST immediately lock an un-dismissible **`POST-HOC SANDBOX — INVALID FOR E4 INFERENCE`** watermark driven directly by the typed 3-state `CausalStatus` enum (NEVER allow green `E4` chrome or `W = 1017.91` marginal-skew wealth to appear valid — **Kill Switch K2**).
   - **Panel 3 — 100% In-RAM Client-Side `data.zip` / `bell_open_data.txt` File-Drop Verifier:** Visitor drags their own downloaded 4TU `data.zip` (or unpacked `bell_open_data.txt`) onto the drop zone; browser computes `WebCrypto SHA-256` in RAM (comparing against `c28eb0f0...`), inflates via native `DecompressionStream('deflate-raw')` (zero external deps, strict CSP compliant!), runs the exact `4,746 → 245` integer timestamp heralding filter locally, and confirms bit-exact agreement with the 8 Fig. 4a counts + exact 16-cell contingency table — zero bytes uploaded or stored on Cloudflare!
   - **Panel 4 — Honest TCB & 5-Stage Provenance Drawer:** Transparently surfaces `PhysicalAssumptions`, `heraldingFilterKernelChecked := false`, out-of-band SHA-256 attribution, and the 3-state Causal Firewall badge.
3. **Final Verification (Gates G2 + G3 + K2):**
   - Run full `npm run verify`, `scripts/privacy_scan.py`, and live browser check (cold boot `< 20 ms`, `0 B` cold-boot delta on `/`, `0` console/CSP errors, header non-wrapping at `1280px` and `390px`, `1`-click `nanoda_lib` Wasm verification green `< 250 ms`, watermark locks on slider move).
   - Keep v1.5 (PDG 2026/CODATA offline radar), v2.0 (U.S. Public Domain NIST Shalm 2015 Regime 2), v2.1 (sequential IBM/IQM QPU), and v2.2 (GWOSC `E3.5`) strictly OUT of this PR.
   - Update `CHANGELOG.md` in both repos before committing and pushing.
````

---

## Quick Verification Checklist for the New Session

| Gate | Pass Condition |
| :--- | :--- |
| **Branch** | Clean branch off `origin/main` (`v4.36.0`, warm olean cache) |
| **G0** | `MicroKernel.lean` pure `Init` (0 Mathlib / 0 `omega` / 0 `WellFounded.fix`): `<= 500 KB` gz, `<= 250 ms` warm desktop / `<= 750 ms` mobile, `<= 1,000` decls, `axioms ⊆ {propext}` |
| **G1** | `BellBridge.lean` → `BellTheorem.chsh_pointwise`, `rawValidationRegistry`, 4 negative controls, 8/8 `RootGates`, `0` hygiene violations, `/lean-audit` PASS |
| **G2** | `0` 4TU bytes in Git or R2, `0` DO writes, `0` PII, strict CSP untouched |
| **G3** | Phase A `PPLG v3` readers deployed & golden-tested against live `v2` (`B3` bit 3 stays `< 4`, `v4` → err `7`) BEFORE Phase B writer; `< 20 ms` / `0 B` cold boot on `/` |
| **K2** | Typed 3-state `CausalStatus` badge (`RETROSPECTIVE REPLAY` on Hensen; un-dismissible `POST-HOC SANDBOX` watermark on slider edit; explicit `heraldingFilterKernelChecked := false`) |
