# Executive Council Decision Record — PhysProof Track 3 (`E3 → E4` & Lazy `#lab`)

**Session:** `CNL-20261207-D2AB` · **Source Research:** `DR-20261206-T3E4`  
**Decision Headline:** PhysProof Track 3 E4: Two-Cone Micro-Kernel, Zero-4TU Purity, PPLG v3, and Static `#lab`  
**Verdict:** `APPROVE_WITH_GATES` · **Consensus:** `7/7` Unanimous (`architect`, `operator`, `contrarian`, `auditor`, `advocate`, `scientific`, `statutory`) · **Arbiter Confidence:** `92%`  
**Door Classification:** `hybrid` (Type 1 irreversible legal/archive/credibility boundaries paired with Type 2 reversible Lean module and UI layering)  
**Decision Date:** `2026-12-07` · **Scheduled Revisit:** `2027-01-06`

---

## 1. Bottom-Line Ruling & Door Classification

**Bottom-Line Ruling:** Approve PhysProof Track 3 v1 E4 strictly as a **two-cone pure-kernel vertical slice** — (1) an exported `Init`-only, zero-Mathlib, zero-`omega`, structural-fuel `MicroKernel.lean` (`~171 KB` gz, `66–111 ms` warm desktop in `nanoda_lib 0.4.33`) paired with a non-exported Mathlib `BellBridge.lean` + `Omnibus.lean` registration; (2) **zero 4TU raw/derived data in both CC0-1.0 `PhysProof` and forever append-only `physproof-live` R2**, instantiating concrete Hensen 2015 proofs strictly on the **8 published `arXiv:1508.05949` Fig. 4a counts** `(46,7), (63,16), (46,16), (10,41)` (exact biased Elkouss–Wehner `p = 0.039175` + honest setting-conditional `DyadicLB` Ville `W = 5.2367, p = 0.1910`) with **client-side drag-and-drop `data.zip` verification** in RAM; (3) a zero-byte **two-phase `PPLG v3` bump** (readers deployed before writer, reusing `edge_kind = 3`, explicitly rejecting atomic `v2` bit-3 mutation); and (4) a **zero-DO, zero-`/lab.wasm`, JS-only lazy `#lab` v1 cockpit** reusing existing `public/kernel.wasm` under a non-negotiable 3-state Causal Firewall badge, deferring PDG 2026 radar (`v1.5`), U.S. Public Domain NIST Shalm Regime 2 (`v2.0`), sequential IBM/IQM QPU (`v2.1`), and `E3.5` GWOSC posteriors (`v2.2`).

### Door Classification: `hybrid`

| Component | Door Type | Why |
|---|---|---|
| **Third-Party Dataset Licensing in CC0 Git & Append-Only R2** | **Type 1 (Irreversible)** | Committing 4TU `bell_open_data.txt` extracts (`4,746` rows, `245` trials, or `16` cells) into CC0-1.0 `PhysProof` or mirroring `/lab-hensen2015.bin` onto forever append-only R2 injects verbatim Non-Commercial (Art. 4b), viral attribution (Art. 4a), and termination-on-demand + user indemnification (Art. 9) terms — forcing history-breaking rewrites or breaking R2 immutability. |
| **`graph.bin` Binary Archive Encoding (`PPLG v2` vs `v3`)** | **Type 1 (Irreversible)** | Append-only R2 snapshots and `stale-while-revalidate=86400` caches preserve `v2` `B3` nodes with `bridge_prov_flags` bit 3 = `1`. An unversioned `v2` bit flip silently corrupts archived `B3` silicon/OS proofs into fake `E4` badges. |
| **Epistemic Credibility & Append-Only Visitor PII** | **Type 1 (Irreversible)** | Publishing p-hacked setting-marginal wealth (`W = 1017.91`), labeling 2015 replay "Prospective," conflating `E3.5` / non-spacelike QPUs with loophole-free `E4`, or logging visitor IPs into append-only DO/R2 (GDPR Art. 17 / CCPA § 1798.105) cannot be cleanly undone. |
| **Two-Cone Lean Factoring & Lazy `#lab` JS Architecture** | **Type 2 (Reversible)** | Internal `Init` lemma structure, `BellBridge.lean` organization, lazy JS panels, and later promotion to `/lab.wasm` in v2 Shalm can be iterated cleanly without breaking archive invariants. |

---

## 2. Seat Scorecard & R1 → R2 Belief-Update Table

All 7 seats (`5` core + `2` specialist) began at `APPROVE_WITH_GATES` with unresolved Round 1 disagreements over Mathlib/`norm_num` coupling, 16-cell vs. 245-trial embedding, `/lab.wasm`, and 4,746-row spikes. The Mid-Debate Empirical Tie-Breaker (`2026-12-07`) settled every contested empirical premise, driving unanimous `7/7` convergence (`mean confidence 87.3% → 93.4%`).

| Seat | Kind | R1 Stance (Conf) | R2 Stance (Conf) | Delta | Key R1 → R2 Belief Update Driven by Evidence & Cross-Exam |
|---|---|---|---|---:|---|
| **First-Principles Architect** (`architect`) | Core | `APPROVE_WITH_GATES` (`88%`) | `APPROVE_WITH_GATES` (`94%`) | `+6%` | Split Layer A into strict `Init`-only `Kernel.lean` + CI-only `BellBridge.lean` after 1-`omega` `341–429 ms` cliff; retracted 16-cell / R2 `/lab-hensen2015.bin` for 8 `arXiv:1508.05949` counts + client File Drop; dropped `/lab.wasm`. |
| **Pragmatic Operator** (`operator`) | Core | `APPROVE_WITH_GATES` (`84%`) | `APPROVE_WITH_GATES` (`93%`) | `+9%` | Adopted Two-Module `Init`/Mathlib split; cancelled 1-day 4,746-row Colab spike (dead on wasm32 crash, `778–821 ms` latency, and 4TU Art. 4); dropped 16-cell embedding; adopted setting-conditional Ville + biased Elkouss–Wehner dual framing. |
| **Red-Team Contrarian** (`contrarian`) | Core | `APPROVE_WITH_GATES` (`91%`) | `APPROVE_WITH_GATES` (`95%`) | `+4%` | Conceded `norm_num` inversion (`nat_extension: true` checks 4,560-bit `400000^245` at 0 ms delta while `omega`/Mathlib fails `<250 ms`); closed conditional 4TU gate permanently (zero 4TU in Git & R2); enforced setting-conditional LHV admissibility; adopted static JS / zero-DO `#lab`. |
| **Epistemic & Evidence Auditor** (`auditor`) | Core | `APPROVE_WITH_GATES` (`88%`) | `APPROVE_WITH_GATES` (`94%`) | `+6%` | Retracted `third-party-manifest.json` 4TU fallback & R2 mirroring; shifted from Mathlib `ℚ`/`Finset` to `Init`-only `KernelCore.lean` + `BellBridge.lean`; adopted zero-DO static JS `#lab` and 3-state Causal Firewall badge. |
| **Principal & Human Advocate** (`advocate`) | Core | `APPROVE_WITH_GATES` (`84%`) | `APPROVE_WITH_GATES` (`91%`) | `+7%` | Retracted R1 assumption that Hensen fixed-bet Ville crosses `W = 20` (caps at `5.55` / dyadic `5.24`); headlined biased Elkouss–Wehner (`p = 0.039175`); adopted 3-state badge, client `data.zip` drop, JS-only `#lab`, and `Init`-only micro-kernel. |
| **Formal & Scientific Auditor** (`scientific`) | Specialist | `APPROVE_WITH_GATES` (`88%`) | `APPROVE_WITH_GATES` (`93%`) | `+5%` | Decoupled `BellTheorem.chsh_pointwise` into non-exported Layer A1 `BellBridge.lean` to protect Layer A0 `MicroKernel.lean` `<105 ms` Wasm latency; retracted 16-cell CC0 embedding for 8 Fig. 4a counts; cut `/lab.wasm` & DO writes. |
| **Statutory & Privacy Counsel** (`statutory`) | Specialist | `APPROVE_WITH_GATES` (`88%`) | `APPROVE_WITH_GATES` (`94%`) | `+6%` | Permanently closed R1 conditional 4TU gate via verbatim Art. 3/4a/4b/9/12/13; retracted 16-cell "Nature-published" premise; barred `/lab-hensen2015.bin` from append-only R2; locked client File Drop, zero-DO v1 (zero GDPR/CCPA erasure surface), and 17 U.S.C. § 105 NIST Shalm v2 anchor. |

---

## 3. Evidence Base & Unresolved Unknowns

### Verified Primary Evidence (Phase 0 `DR-20261206-T3E4` + Live Tie-Breaker `2026-12-07`)
1. **4TU General Terms of Use (Aug 2016) & `arXiv:1508.05949` Publication Boundary (VERIFIED):**
   - Verbatim `General_terms_of_use.pdf` (`191,259 B`, SHA-256 `e4dc9caf...4a26f04`, DOI `10.4121/resource:terms_of_use`) governs Hensen `#12703235` with no CC0/CC-BY override in `bell_open_data_readme.rtf`: **Art. 4(b)** restricts remix/transform/build-upon to **non-commercial purposes only**; **Art. 4(a)** mandates viral downstream Creator attribution; **Art. 3** requires bibliographic reporting to 4TU; **Art. 9(a)-(b)** imposes immediate termination on demand plus user indemnification; **Art. 12** selects Dutch law with zero *Databankenwet* waiver; **Art. 13** allows unilateral modification. *(DataCite's `cc0-1.0` tag applies solely to the Terms PDF itself, never datasets under it.)*
   - Direct file endpoint `data.4tu.nl/file/...` returns `200 OK` with **no `Access-Control-Allow-Origin` header** (blocking cross-origin browser `fetch()`).
   - `arXiv:1508.05949` `main_v1.tex` publishes strictly `n = 245`, `k = 196`, `S = 2.42 ± 0.20`, `p ≤ 0.039`, and **8** Fig. 4a correlated/anti-correlated bar counts: `(46,7), (63,16), (46,16), (10,41)`. The 16-cell table, 245-trial order, and 4,746 rows exist solely in `bell_open_data.txt` (`431,094 B`, inside `data.zip` SHA-256 `c28eb0f0...29492c0`).
2. **Live `Lean 4.36.0-rc2` → `lean4export 3.1.0` → `nanoda_lib 0.4.33` `kernel.wasm` Benchmarks (VERIFIED):**
   - `int_exp_biased` (Pure `Init`, 0 `omega`): `510.8 KB` raw / `79.4 KB` gz / `336` decls / `axioms=[]` / **`30.7–31.3 ms` warm (`59.2 ms` cold)** — **PASS**.
   - `core16_biased` (Pure `Init`, 0 `omega`, `powLB` + soundness + Ville + 16 LHV + 4,560-bit `400000^245` biased binomial): `1.08 MB` raw / `170.6 KB` gz / `538` decls / `axioms=[propext]` / **`65.9–75.0 ms` warm (`103.0 ms` cold)** — **PASS**.
   - `trials245_biased` (Pure `Init`, 245-trial `Fin 16` `mulLB` replay + 4,560-bit binomial): `1.09 MB` raw / `172.0 KB` gz / `536` decls / `axioms=[propext]` / **`109.3–110.9 ms` warm (`178.4 ms` cold)** — **PASS**.
   - `core16_with_omega` (Identical + **1 single `by omega`**, zero Mathlib): `4.07 MB` raw / `651.6 KB` gz / `1,511` decls / **`341.0–350.3 ms` warm (`429.2 ms` cold)** — **FAIL `<250 ms`**.
   - `filter4746_*`: flat struct fails `maxRecDepth 40k`; flat packed `List Nat` **crashes `kernel.wasm`** (`RangeError: Maximum call stack size exceeded`); monolithic chunked times out (`2M` hb); optimal 48-lemma compositional proof (`4.54 s` compile, `497.4 KB` gz, `621` decls) takes **`778.4–799.9 ms` warm (`821.0 ms` cold)** — **FAIL `<250 ms` (3.2× over)**.
   - Kernel mechanics verified from `crates/physproof-kernel/src/lib.rs:159,233-240`: `nat_extension: true` makes 4,560-bit `Nat` arithmetic zero-overhead; `target_whnf_steps` is only a `0..2` boolean indicator; `WellFounded.fix` (`termination_by`) stalls pure-kernel `by decide` (structural fuel required).
3. **Exact Hensen 2015 Statistical Ceiling (VERIFIED):**
   - Exact biased Elkouss–Wehner (`xi_ub = 300013/400000`, `τ = 1.08e-5`) gives **`p = 0.03917494`** (`< 0.05`).
   - Optimal symmetry-locked CHSH-win supermartingale caps at **`W_245 = 5.5478`** (`p_Ville = 0.1803`; dyadic `1092/1024` vs `819/1024` yields **`W_245 = 5.2367, p = 0.1910`**).
   - Unrestricted 16-cell post-hoc Kelly reaches `W_245 = 1017.91` **only by exploiting empirical setting-marginal imbalance `(53, 79, 62, 51)`** — proving setting-conditional LHV admissibility is mandatory.
4. **PPLG v2 / v3 Exact Code Audit (VERIFIED):**
   - `scripts/metadata_v2.py:920,928` masks `((emp_num & 0x03) << 4)` (wrapping `E4 → E0`) and actively writes `((1 if br_num == 4 else 0) << 3)` on `B3` nodes; `src/worker.ts:807` serves `/graph.bin` with `stale-while-revalidate=86400`.
   - `crates/physproof-edge/src/lib.rs:118` rejects `version != 1 && version != 2` (err 7); `crates/physproof-graph/src/lib.rs:275-298,385-423` clamps `G.pplg_version` to `2` and drops `edge_kind >= 5`; `public/graph.js:932` strictly checks `pplgVersion === 2`, while `extMetaF32[i*4+3]` (`graph.js:1064-1067`) leaves bit 2 (`4`) free below `8` (`nodeCitDefect`).
5. **v1.5 / v2 Dataset Landscape (VERIFIED):**
   - NIST Shalm 2015 (`10.5060/D2JW8BTT`, U.S. Gov Public Domain `17 U.S.C. § 105`, `2.03 GB` HDF5); CODATA 2022 (`40,801 B`, Public Domain); PDG 2026 `S017T = 878.3474 +0.4357/-0.4128 s` (already tighter than `ParticleZooTest.lean`'s 2024 `878.4 ± 0.5 s`); GW250114 / GW150914 Zenodo PE (`MIT` / `CC-BY-4.0`, strictly `E3.5`); IBM Quantum Open Plan (`10 min / 28 d`, forbids Sessions, unordered Batches → sequential Job mode only, non-spacelike); Kulikov/Storz 2026 (`InC-NC/1.0`, barred); Giustina 2015 & Storz 2023 (author-request only).

### Bounded Unresolved Unknowns
- **Integrated Repo Closure & Mobile Scaling:** Production `MicroKernel.lean` (including setting-conditional Ville + all 4 negative controls) has not yet run end-to-end inside `PhysProof`'s Colab build + real mid-range mobile Chrome/Safari browsers (expected `~2–3×` desktop wall-clock: `~150–330 ms` for `core16_biased`-class closures). Governed by **Gate G0** and **Kill K1**.
- **`BellBridge.lean` ↔ `HeadlineScopeLedger.lean` Grading:** Confirming that decoupling `BellBridge.lean` from `MicroKernel.lean` passes `HeadlineScopeLedger` without `toy_model` demotion requires live Colab `RootGates.lean` execution. Governed by **Gate G1**.

---

## 4. Fault Lines & Explicit Rulings (Plus Runner-Up Steelman)

### Fault Line 1 (CRITICAL) — 4TU Legal & Provenance Boundary: Bundling vs. Zero-4TU Parametric Lean + Client File Drop
- **Side A (`architect`, `operator`, `auditor`, `advocate`, `scientific`, `statutory` in R1):** Embed Hensen's 16-cell table (assumed *Nature*-published) and/or 245-trial `Fin 16` witness (via 4TU audit or `third-party-manifest.json`), and host `/lab-hensen2015.bin` on R2.
- **Side B (Tie-Breaker §1 + Unanimous 7/7 in R2):** Verbatim 4TU Art. 4(b) NC, Art. 4(a) viral attribution, Art. 3 notice, Art. 9 termination/indemnification, missing CORS, and `arXiv:1508.05949`'s 8-bar boundary bar 4TU extracts from both CC0 `PhysProof` and forever append-only R2.
- **Arbiter Ruling:** **RESOLVED — STRICT ZERO-4TU IN BOTH `PhysProof` AND R2.** Ban `bell_open_data.txt`, the 245-trial sequence, the 16-cell split, and `/lab-hensen2015.bin` from Git and R2 (explicitly rejecting `LICENSES/third-party-manifest.json` for NC data). Concrete v1 Lean witnesses use **strictly the 8 published `arXiv:1508.05949` Fig. 4a counts** `(46,7), (63,16), (46,16), (10,41)` alongside universal parametric theorems. In `#lab`, verify user-downloaded `data.zip` / `bell_open_data.txt` **100% client-side in RAM** via Drag-and-Drop (`WebCrypto SHA-256 == c28eb0f0...` + JS `4,746 → 245 → 8 counts`). Anchor v2 raw-event witnesses exclusively on `17 U.S.C. § 105` Public Domain NIST Shalm 2015 & CODATA 2022.

### Fault Line 2 (CRITICAL) — Exported Wasm Kernel: Mathlib/`norm_num`/`BellTheorem` Coupling vs. Two-Cone `Init` Split
- **Side A (`scientific`, `contrarian`, `architect`, `auditor`, `operator` in R1):** Formalize Layer A in Mathlib (`ℚ`, `Finset.sum`), use `norm_num` over `decide`, and bridge directly to `BellTheorem.chsh_pointwise` in the exported E4 module.
- **Side B (Tie-Breaker §2 + Unanimous 7/7 in R2):** `nat_extension: true` handles 4,560-bit `Nat` arithmetic at zero overhead (`66–103 ms` / `171 KB` gz), whereas **one single `by omega` call** blows latency to `341–429 ms` (`4.07 MB` raw) and `WellFounded.fix` stalls `by decide`.
- **Arbiter Ruling:** **RESOLVED — MANDATE STRICT TWO-CONE LEAN SPLIT.**
  1. **Exported Cone (`PhysProof/Validation/RawData/MicroKernel.lean`):** Pure `Init` `Nat`/`Int` ONLY (zero Mathlib, zero `omega`, zero `norm_num`, zero `WellFounded.fix`; structural-fuel `DyadicLB.powLB`). This is the sole `lean4export 3.1.0` closure served to `kernel.wasm`.
  2. **CI-Only Mathlib Bridge Cone (`BellBridge.lean` + `RawDataDischarge.lean` + `Omnibus.lean`):** Proves equivalence to `BellTheorem.chsh_pointwise`, lifts bounds to `ℚ`/`ℝ`, attaches provenance/TCB metadata, and registers `rawValidationRegistry` in `Omnibus.lean` without entering the browser export cone.

### Fault Line 3 (HIGH) — Pure-Kernel `4,746 → 245` Heralding Filter
- **Side A (`operator`, `advocate`, `auditor` in R1):** Gate the 4,746-row filter behind a 1-day Colab spike for v1.1/v1.5.
- **Side B (Tie-Breaker §2.3 + R2 Convergence):** Flat 4,746-row lists crash `kernel.wasm` (`RangeError`), optimal 48-lemma chunking takes `778–821 ms` desktop (`~1.6–2.4 s` mobile, 3.2× over `<250 ms`), and 4TU Art. 4 bars committing the rows in CC0 `PhysProof`.
- **Arbiter Ruling:** **RESOLVED — PERMANENTLY CANCEL IN-KERNEL 4,746-ROW HENSEN SPIKE.** Formalize `heraldingFilter` purely as a parametric Lean spec (with synthetic negative controls), declare `heraldingFilterKernelChecked := false` in `PhysicalAssumptions`, and run the live 4,746-row check in-browser on user-dropped `data.zip`. Reserve the 48-lemma chunking pattern solely for future Public Domain datasets if ever needed as a Tier-2 (`<1 s`) closure.

### Fault Line 4 (CRITICAL) — Statistical Significance & Causal Firewall Integrity
- **Side A (`operator`, `advocate` in R1):** Headline stationary `Fin 16` Ville wealth (`W_245`) on Hensen 2015 with a binary `Verified` vs. `Sandbox` Causal Firewall toggle.
- **Side B (`architect`, `contrarian`, `scientific`, Tie-Breaker §2.4):** Symmetry-locked CHSH Ville caps at `W_245 = 5.5478` (`p = 0.1803`; dyadic `5.2367 / p = 0.1910`); unrestricted 16-cell betting hits `W = 1017.91` purely by p-hacking setting-marginal imbalance `(53,79,62,51)`. Hashing a bet in 2026 on 2015 data is not prospective.
- **Arbiter Ruling:** **RESOLVED — DUAL INFERENCE + SETTING-CONDITIONAL KERNEL + 3-STATE BADGE.** Enforce **setting-conditional** LHV vertex admissibility per `(a,b)` with explicit bias `τ` inside `MicroKernel.lean` (blocking marginal-imbalance exploitation mathematically). Headline exact biased Elkouss–Wehner (`p = 0.039175 < 0.04`) alongside the honest anytime-valid `DyadicLB` bound (`W = 5.2367, p = 0.1910`). Mandate a 3-state badge: (1) `RETROSPECTIVE REPLAY (Canonical Fixed Protocol)` for Hensen 2015, (2) `POST-HOC SANDBOX — INVALID FOR E4 INFERENCE` (un-dismissible watermark) for interactive sliders, and (3) `PROSPECTIVE PRE-COMMITTED` strictly for v2 runs with pre-acquisition hash commits (plus `spacelike_separated = false / Locality Loophole OPEN` on single-chip QPUs).

### Fault Line 5 (HIGH) — `graph.bin` Schema Migration: Atomic `PPLG v2` Bit-3 vs. Two-Phase `PPLG v3`
- **Side A (Phase 0 candidate):** Atomically repurpose `bridge_prov_flags` bit 3 under `version = 2` at zero extra bytes.
- **Side B (Unanimous 7/7 in R1 & R2 + Tie-Breaker §2.5):** Legacy `v2` archives write bit 3 = `1` on every `B3` node (`metadata_v2.py:928`) under 24h `stale-while-revalidate` caching (`src/worker.ts:807`), causing silent `B3 → E4` epistemic corruption during deploy/cache skew.
- **Arbiter Ruling:** **RESOLVED — REJECT ATOMIC `v2`; MANDATE ZERO-BYTE TWO-PHASE `PPLG v3`.** Deploy Phase A readers first (`physproof-edge`, `physproof-graph`, `graph.js` accepting `v1..v3`, gating `emp_hi` on `version >= 3`, widening `& 3 → & 7` using free bit 2, keeping `edge_kind = 3`), verify live against existing `v2` `graph.bin`, then flip `metadata_v2.py` to emit `version = 3` in Phase B.

### Fault Line 6 (MEDIUM) — Lazy `#lab` v1 Implementation Weight & v1 → v2 Scope Cut
- **Side A (`architect`, `auditor`, `advocate`, `scientific`, `statutory` in R1):** Build a 9th Rust crate `/lab.wasm` + `/lab-hensen2015.bin` (and optionally `room=lab` DO ingest) with 4–5 panels in v1.
- **Side B (`operator` R1 → Unanimous 7/7 in R2):** For static Hensen v1, `/lab.wasm` is premature build bloat, and `room=lab` DO ingest needlessly introduces Free Tier 100k/day quota and GDPR/CCPA append-only PII risks.
- **Arbiter Ruling:** **RESOLVED — ZERO-DO, ZERO-`/lab.wasm`, STATIC LAZY JS `#lab` v1.** Ship `public/lab.js` + static `/lab.json` + `/proof-hensen2015_e4.ndjson.gz` reusing existing `public/kernel.wasm` (`0 B` `/` cold-boot delta, `0` DO writes, strict CSP unchanged, \$0/mo Free Tier) across 4 clean panels. Defer PDG 2026 radar (`v1.5`), NIST Shalm Regime 2 block counts + optional `/lab.wasm` (`v2.0`), owner-gated sequential QPU + `room=lab` DO (`v2.1`), and `E3.5` GWOSC posteriors (`v2.2`).

### Runner-Up Steelman & Deciding Reason It Lost
- **Strongest Rejected Alternative:** *"Bundled Full-Stack Hensen E4 + Unified Mathlib Layer A + Atomic `PPLG v2` Bit-3 + Multi-Dataset `/lab.wasm` v1"* — formalizing Layer A directly in Mathlib (`ℚ`, `Finset.sum`, direct `BellTheorem` import), verifying all 4,746 Hensen rows + 245 trials in Lean via `third-party-manifest.json` + R2 `/lab-hensen2015.bin`, flipping `PPLG v2` bit 3 in one deploy, and scaffolding `/lab.wasm` + `room=lab` DO upfront for v2 Shalm/QPU/GWOSC.
- **Honest Steelman Case:** This option eliminates the engineering overhead of maintaining a dual-cone `Init`/Mathlib translation layer, removes the Layer-0 heralding TCB gap completely by proving the 4,746-row filter inside Lean, avoids staging two sequential deploys across `physproof-edge`/`physproof-graph`/`metadata_v2.py`, and builds the full `#lab` telemetry/Wasm foundation once rather than evolving from static JS in v1 to Wasm+DO in v2.
- **Exact Deciding Reason It Lost:** Every load-bearing pillar failed live empirical verification: (1) **verbatim 4TU Art. 4(a)-(b)/9/13** (Non-Commercial + viral attribution + termination/indemnification) is legally incompatible with CC0-1.0 `PhysProof` and forever append-only R2; (2) **live `nanoda_lib 0.4.33` benchmarks** proved flat 4,746-row lists crash wasm32, chunked 4,746-row filtering fails `<250 ms` by 3.2× (`778–821 ms`), and even **one `by omega` call** (zero Mathlib) blows `core16_biased` from `66–103 ms` to `341–429 ms`, making Mathlib inside the exported cone mathematically incapable of meeting `<250 ms`; (3) **24h SWR caching + `B3` bit 3 = `1`** turns an unversioned `v2` flip into silent `B3 → E4` corruption; and (4) early `room=lab` DO writes add GDPR/CCPA erasure and Free Tier quota hazards for zero v1 utility.

---

## 5. Pre-Mortem, Kill Criteria & Hard Go/No-Go Gates

| ID | Kind | Owner | Condition / Threshold | Mitigation / Fallback Action | Status |
|---|---|---|---|---|---|
| **G0** | `go_gate` | `architect` | **Pre-UI `MicroKernel.lean` Wasm Benchmark:** Complete `Init`-only Hensen E4 closure (zero Mathlib/`omega`/`WellFounded.fix`, setting-conditional Ville + 4,560-bit biased Elkouss–Wehner on 8 Fig. 4a counts + 4 negative controls) must hit `<= 500 KB` `.ndjson.gz` (`<= 3 MB` raw), `<= 250 ms` warm desktop & `<= 750 ms` mid-range mobile `verifyMs` in `public/kernel.wasm`, `standard_axioms_only = true` (`⊂ {propext}`). | Run before writing `#lab` UI; inspect `lean4export` decl-diff to strip any accidental transitive imports; if unresolvable, pivot browser verify to minimal `Nat` certificate checker or offline CI certification. | `armed` |
| **G1** | `go_gate` | `scientific` | **CI Bridge, Negative Controls & RootGates:** `BellBridge.lean` bridges `MicroKernel` to `BellTheorem.chsh_pointwise` without `HeadlineScopeLedger` `toy_model` demotion; `assert_pure_kernel` (`⊂ {propext, Classical.choice, Quot.sound}`), 4 negative controls, 8/8 `RootGates.lean` linters, and `0` `check_lean_hygiene.py` violations pass. | Keep all Mathlib/`Quot.sound` lemmas isolated in non-exported `BellBridge.lean`; run `/lean-audit` before merging to `main`. | `armed` |
| **G2** | `go_gate` | `statutory` | **Zero-4TU, Zero-PII & Strict CSP Gate:** `PhysProof` and `physproof-live` R2 contain zero 4TU `bell_open_data.txt` rows/16-cell splits, zero `/lab-hensen2015.bin`, zero `InC-NC/1.0` data, `0` DO writes in v1, zero PII/email/hostname/IP/token leaks, and unchanged `connect-src 'self'` / no-`'unsafe-inline'` CSP. | Enforce automated CI checks blocking 4TU file hashes / PII across both repos; verify user-dropped `data.zip` strictly in browser RAM. | `armed` |
| **G3** | `go_gate` | `contrarian` | **Two-Phase `PPLG v3` Parity & Cold-Boot Budget:** Golden tests prove archived `v2` `B3` nodes decode strictly as `nodeEmpTier < 4`, `v3` `E4` nodes decode `etier == 4` on `edge_kind = 3`, `v4` returns err `7`, `/` cold boot stays `< 20 ms` with `0 B` delta & `0` DO RPCs, and header does not wrap at `1280px` / `390px`. | Deploy Phase A readers and live-verify against `v2` `graph.bin` BEFORE deploying Phase B writer (`version = 3`). | `armed` |
| **K1** | `kill_criterion` | `operator` | **Export Cone Bloat Kill Switch:** Triggered if integrated `MicroKernel.lean` exceeds `1,000` decls, `1.5 MB` `.ndjson.gz`, or `250 ms` warm desktop / `750 ms` mobile `verifyMs` (the measured `core16_with_omega` failure cliff). | Halt `#lab` UI immediately; add CI import-graph assertion restricting `MicroKernel.lean` strictly to `Init.*`; if unfixable, decouple browser Wasm verify from v1 Hensen and prioritize Public Domain NIST Shalm. | `armed` |
| **K2** | `kill_criterion` | `advocate` | **Causal Firewall / Epistemic Integrity Kill Switch:** Triggered if `#lab` renders `PROSPECTIVE` or unqualified `E4` on Hensen 2015, lets sliders move without an un-dismissible `POST-HOC SANDBOX — INVALID FOR E4 INFERENCE` watermark, surfaces `W = 1017.91` marginal-skew wealth as valid, or hides `PhysicalAssumptions`. | Block public deploy; bind UI rendering directly to the typed 3-state `CausalStatus` enum in `/lab.json` so sandbox states cannot render green E4 chrome. | `armed` |
| **P1** | `premortem` | `statutory` | **4TU / Append-Only R2 License & GDPR Erasure Failure:** A later contributor commits 4TU rows to Git / mirrors `/lab-hensen2015.bin` to R2, or v2 logs visitor IPs in append-only `room=lab` DO — causing an Art. 9 takedown/indemnification demand or GDPR Art. 17 / CCPA erasure conflict. | Codify zero-4TU / zero-NC policy in `NOTICE.md` & `formalization.yaml`; keep v1 zero-DO; gate v2 `room=lab` behind owner Bearer auth, numeric-only zero-PII schema, and `< 500` rows/run cap. | `armed` |
| **P2** | `premortem` | `contrarian` | **External Physicist TCB-Laundering Audit Failure:** Reviewers expose out-of-band SHA-256 marketed as kernel-checked, single-chip v2 IBM QPU badged as loophole-free Bell, or v2 GWOSC posteriors badged as `E4`. | Hard-code distinct tiers (`E4` vs `E3.5`), explicit `heraldingFilterKernelChecked := false`, `spacelike_separated = false / Locality Loophole OPEN` for QPU, and out-of-band SHA-256 labeling in Lean types and `#lab` UI. | `armed` |
| **D1** | `dissent_trigger` | `auditor` | **Revisit / Pivot Trigger:** Reconvene if (a) TU Delft issues written CC0/CC-BY-4.0 waiver for `#12703235`, (b) real mobile devices exceed `750 ms` on `MicroKernel.lean`, (c) Cloudflare alters Free Tier R2/DO caps, or (d) NIST Shalm Regime 2 clears `<250 ms` ahead of schedule. | Formal scheduled review on `2027-01-06` post-v1 ship and pre-v2 Shalm/QPU/GWOSC kickoff. | `armed` |

---

## 6. Concrete Execution Sequence & Revisit Trigger

### Stage 0 — Pre-Flight `Init`-Only Micro-Kernel Benchmark Spike (Gate G0 · Before Any UI)
1. Author `PhysProof/Validation/RawData/MicroKernel.lean` strictly in **`Init` `Nat`/`Int`** (zero Mathlib, zero `omega`, zero `norm_num`, zero `WellFounded.fix`):
   - Structural-fuel `DyadicLBInt` (`mant : Nat`, `exp : Int`) + verified `mulLB` / `powLB` downward-rounding soundness.
   - Setting-conditional finite-tree Ville inequality over `(a,b)` LHV vertices with explicit settings bias `τ` (preventing setting-marginal imbalance gaming).
   - Exact 4,560-bit biased Elkouss–Wehner `ℕ` binomial tail (`xi_ub = 300013/400000`, `n = 245`, `k = 196`, `p ≤ 0.039175`).
   - Parametric `heraldingFilter` specification + 4 kernel-proved negative controls (LHV null bounded, inadmissible bet `¬ IsAdmissible`, `τ > 0` invalidates `τ = 0` bet, invalid timestamp dropped).
   - Concrete Hensen 2015 instantiation strictly on the **8 published `arXiv:1508.05949` Fig. 4a counts** `(46,7), (63,16), (46,16), (10,41)` (zero 4TU rows/cells).
2. Compile via `physproof-colab`, export via `lean4export 3.1.0`, and benchmark in `physproof-live/public/kernel.wasm` (`nanoda_lib 0.4.33`) on desktop + throttled mobile.
3. **Hard Gate G0:** Pass `<= 500 KB` gz, `<= 250 ms` warm desktop (`<= 750 ms` mobile), `standard_axioms_only = true` (`⊂ {propext}`), zero `native_decide`/`sorryAx`. **Do not start UI until green.**

### Stage 1 — CI-Only Mathlib Bridge, Omnibus Registration & Epistemic Audit (Gate G1)
4. Author non-exported `PhysProof/Validation/RawData/RawDataDischarge.lean` (`RawDatasetProvenance` with `doi`, `sha256`, `licenseSpdx`; `PhysicalAssumptions` with `heraldingFilterKernelChecked := false`, `spacelikeSeparated := true`; 3-state `CausalStatus`) and `BellBridge.lean` connecting `MicroKernel` to `BellTheorem.lean`'s `chsh_pointwise`.
5. Register additive `rawValidationRegistry` + `assert_raw_omnibus_complete` in `PhysProof/Validation/Omnibus.lean`, root pins in `PhysProof/Validation/RootGates.lean`, alphabetical imports in `PhysProof/All.lean`, zero-4TU/no-NC policy in `NOTICE.md` / `formalization.yaml` / `references.bib`, and `CHANGELOG.md`.
6. **Hard Gate G1:** Verify `physproof-colab check`, `assert_pure_kernel` (`⊂ {propext, Classical.choice, Quot.sound}`), 8/8 `RootGates.lean` linters, `0` violations on `check_lean_hygiene.py`, and `/lean-audit` (`lean-epistemic-auditor`).

### Stage 2 — Zero-Byte Two-Phase `PPLG v3` Rollout in `physproof-live` (Gate G3)
7. **Phase A (Readers First — Deploy & Verify Against Live `v2`):**
   - `crates/physproof-edge/src/lib.rs:117-143`: accept `version ∈ {1, 2, 3}` (`>= 4` → err `7`).
   - `crates/physproof-graph/src/lib.rs:251-298`: accept `v1..v3`, preserve true `G.pplg_version = ver` (stop clamping to `2`), keep `edge_kind >= 5` CSR filter (reuse `edge_kind = 3`).
   - `public/graph.js:725,932,1038-1067`: change `pplgVersion === 2` → `>= 2`; unpack `emp_hi = pplgVersion >= 3 ? ((bp >>> 3) & 1) << 2 : 0`; widen `extMetaF32[i*4+3]` & `NODE_WGSL` `& 3 → & 7` (safe free bit 2 below `8 = nodeCitDefect`); audit Canvas2D / `=== 3` branches.
   - Rebuild `edge.wasm`/`graph.wasm`, update `tests/wasm_and_worker.test.mjs` (`v4 → err 7` + golden legacy `v2` `B3` test proving `nodeEmpTier < 4`), and deploy to Cloudflare Edge.
8. **Phase B (Writer Second):** Update `scripts/metadata_v2.py` (`"E4": 4`, reserve `"E3.5": 5`, emit `version = 3` with bit 3 = `(emp_num >> 2) & 1`), run `sync-corpus`, and verify live `E4` + `edge_kind = 3` highlighting on `https://physproof.thisness.us/#graph`.

### Stage 3 — Zero-DO, Zero-4TU Lazy `#lab` v1 Cockpit (Gates G2, G3 & K2)
9. Publish static R2 assets `/lab.json` (8 `arXiv:1508.05949` counts, explicit TCB record, `CausalStatus = RetrospectiveCanonical`) and `/proof-hensen2015_e4.ndjson.gz` (zero `/lab-hensen2015.bin`, zero 4TU bytes, zero `/lab.wasm`, `0` DO writes).
10. Implement lazy ES module `public/lab.js` reusing existing `public/kernel.wasm` with 4 clean panels:
    - **(1) Dual Inference & 1-Click Kernel Verify Card:** exact biased Elkouss–Wehner (`p = 0.039175`) contrasted honestly against setting-conditional `DyadicLB` Ville (`W_245 = 5.2367, p = 0.1910`) + live `nanoda_lib` Wasm verify timing.
    - **(2) 8-Bar Fig. 4a / CHSH Matrix & Watermarked Post-Hoc Sandbox:** any bet/slider edit locks an un-dismissible `POST-HOC SANDBOX — INVALID FOR E4 INFERENCE` watermark.
    - **(3) Client-Side Local `data.zip` / `bell_open_data.txt` File-Drop Verifier:** 100% in-RAM WebCrypto `SHA-256 == c28eb0f0...` + minimal pure-JS inflate/filter verifying `4,746 → 245 → 8 counts` (zero network egress, bypassing missing 4TU CORS, zero Art. 9 liability).
    - **(4) 1-Click Honest TCB & 5-Stage Provenance Drawer:** `PhysicalAssumptions`, `heraldingFilterKernelChecked := false`, and 3-state Causal Badge.
11. **Final Release Gates (G2 + G3 + K2):** Verify `< 20 ms` `/` cold boot, `0 B` cold-boot delta, `0` DO writes, non-wrapping header at `1280px` & `390px`, strict CSP clean, cross-repo zero-PII/zero-4TU CI audit green, then push verified commits to `main`.

### Stage 4 — Post-Revisit v1.5 → v2 Expansion (`Revisit Date: 2027-01-06`)
12. **v1.5:** Offline CI PDG 2026 (`S017T`) & CODATA 2022 E3 freshness radar + separate E3 maintenance PR updating `ParticleZooTest.lean`.
13. **v2.0:** U.S. Public Domain (`17 U.S.C. § 105`) **NIST Shalm 2015** (`10.5060/D2JW8BTT`) Regime 2 piecewise-stationary block-batched supermartingale flagship (pre-aggregated block counts only — never mirror `2.03 GB` HDF5 into `10 GB` R2; add `/lab.wasm` only if block-count rendering profiles justify it).
14. **v2.1:** Owner-authenticated sequential Job-mode IBM QPU / IQM Resonance runs (`room=lab` DO capped `<= 2 Hz`, `< 500` rows/run, numeric-only zero-PII schema, pre-acquisition `SHA-256(R^(b))` commit, mandatory `spacelike_separated = false / Locality Loophole OPEN` badge).
15. **v2.2:** GWOSC GW250114 / GW150914 explicitly badged **`E3.5 Posterior-Sample`** (`5` in 3-bit PPLG v3, `CC-BY-4.0`/`MIT` attribution in `NOTICE.md` + `third-party-manifest.json`, never conflated with `E4`). Permanently bar `InC-NC/1.0` (Kulikov/Storz 2026) and author-request sets (Giustina 2015, Storz 2023) from bundling or R2 mirroring.
