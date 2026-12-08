# Executive Council Decision Record — `CNL-20261207-D1C5`

> **Decision Headline:** Pivot Track 5 to Two-Plane `1D` Core; Lock `physproof-system` to `2A`  
> **Verdict:** **`PIVOT`** · **Confidence:** `92%` (`Q1: ~91%`, `Q2: ~99%`) · **Consensus:** `7/7` Substantive Architectural Unanimity (`5/7` Formal `PIVOT`, `2/7` `APPROVE_WITH_GATES` endorsing the identical plan)  
> **Door Classification:** **`hybrid`** (Reversible `Type 2` execution defaults protecting irreversible `Type 1` TCB, license, escape-hatch, and Wasm32 boundaries)  
> **Date:** `2026-12-07` · **Evidence Grounding:** `DR-20261207-LPDE` (Grade A, 91% confidence) + Live Empirical Tie-Breaker (`run-5ecd2f`, `public/kernel.wasm`) + `CNL-20261207-F8B5` (`run-e39118`) · **Scheduled Revisit:** `2027-01-06`

---

## 1. Bottom-Line Ruling & Door Classification

### Ruling on Question 1 — Track 5 Packaging (`FloatLib` / `SymLean`): **Two-Plane Option `1D` Now → Dormant Escape-Hatch-Free `1B` Sibling Sub-Package (Hard-Reject `1A` and `1C`)**

1. **Zero `FloatLib` / `SymLean` Dependency on Day 1:** Ship **Track 5A** (algebraic symplectic integrators, discrete Noether laws, negative controls) and **Track 5B v1.0** (2D Double-Well Duffing neural control) strictly on **Option `1D`** inside CC0-1.0 `PhysProof`. Hard-reject **`1A`** (root `PhysProof/lakefile.toml` dependency) and **`1C`** (selective vendoring into `PhysProof/`).
2. **Mandatory Single-Codebase Two-Plane Verification:** Empirical Wasm32 measurements prove that **Mathlib `ℝ` proof-term export bloat alone breaches `<250 ms` `nanoda_lib 0.4.33` Wasm32 by `11×–80×` even on completely unpacked proofs**. Track 5 must therefore run on a single shared codebase split across two strictly labeled verification planes:
   - **Plane W (`<250 ms` Browser Wasm32, `≤8 MiB` stack):** A `≤500 LOC` strictly **zero-Mathlib `Init`-only** micro-kernel (`axioms ⊆ {propext}`, `0` escape hatches, `0` `native_decide`) exporting live `#control` step/single-cell closures (`25.9 ms` 10-step symplectic Verlet; `170.7–241.9 ms` 1-cell IBP).
   - **Plane C (Colab CI + Native `nanoda-verify`):** The exact same `Init` micro-kernel sharded across full state-space covers (up to `4,096` cells in `~4–5 min` on 8-vCPU Colab) paired with pure-Mathlib `ℝ` semantic soundness bridges (`Init` dyadic/Q4.11 → continuous `ℝ` dynamics and Lyapunov invariance) inside CC0-1.0 `PhysProof`.
3. **Dormant, Narrowly Gated `1B` Escalation (`os-aeneas`-Style Sibling Sub-Package — Never a 4th Repo):** Keep **Option `1B`** closed unless `CNL-20261207-F8B5` Gate G3's 72h RTX 5090 CEGIS pilot trips `Kill K2` (`>4,096` cells / `>5 min` Colab) **and** algebraic SOS / `LDLᵀ` Lyapunov matrices breach the hard `≤500 LOC` cumulative Track 5 numeric-kernel cap (e.g., `n ≥ 32` matrices). If unlocked, house `1B` as an isolated `os-aeneas`-style downstream sibling Lake sub-package (`track5-cas/ → PhysProof`, never reversed, excluded from root `PhysProof/lakefile.toml` and `sync-corpus`), restricted strictly to escape-hatch-free slices (starting with `SymLean`'s clean 4-file `PosDefCertificate + MatrixPositivity` slice: `784` LOC, `0` `FloatLib`, `0` escape hatches, `69.85 s` / `0.0050 CU` cold). **Permanently ban** `CAS/Numerics/PackedLDL.lean` (`@[implemented_by]` + `unsafe`), `FloatLib/Numerics/Kernel/Z.lean` (`10× @[csimp]`), and `-Koracle=on` (CC-BY-4.0 `DSLean`) from any pure-kernel badge.

### Ruling on Question 2 — `physproof-system` Numeric Tiles: **Unconditional Permanent `2A` (Hard-Reject `2B` and `2C`)**

1. **Permanent Zero-Mathlib Integer/`BitVec` Core:** Lock `physproof-system` Layers 1–4 (`isa/`, `os/`, `silicon/`, `integration/`) strictly to zero-Mathlib MIT integer/`BitVec` (`RV64IMW + Zicsr + S-mode/Sv39 + 8-PMP + custom-0`) forever.
2. **Definitive Knockout of `2B` and `2C`:** Direct source audit proved **all 3** pure-core `P3109`/`Posit` `KernelPath` files in `FloatLib` contain **zero (`0`) formal theorems**, `FloatLib/Numerics/Kernel/Z.lean` carries **`10× @[csimp]`** (immediately tripping `physproof-system/scripts/check_trust_surface.py`), and **zero (`0/2,312`)** IEEE-754 `BinaryInterchange` files are zero-Mathlib. Quantized fixed-point neural controllers already map onto integer `RV64IMW` (or a future zero-Mathlib integer fixed-point `custom-0` MAC tile); any future hardware FP `BitVec ↔ ℝ` bridge stays strictly quarantined in an `os-aeneas`-style side package or Layer-6 `PhysProof` bridge (`LandauerSiliconBridge` pattern).

### Architecture Topology (`Two-Plane 1D` + `Dormant 1B` + `Locked 2A`)

```mermaid
flowchart LR
  subgraph L14["physproof-system (Layers 1-4 · MIT · Option 2A Locked)"]
    SYS["isa / os / silicon / integration\n(Zero-Mathlib Int/BitVec · 23/23 <250ms Wasm)"]
    AEN["os-aeneas/ (Side Package Quarantine)"]
  end

  subgraph L6["PhysProof (Layer 6 · CC0-1.0 · Two-Plane Option 1D)"]
    PW["Plane W: Zero-Mathlib Init Micro-Kernel\n(<=500 LOC · 0 Escape Hatches · 26-242 ms Wasm)"]
    PC["Plane C: Track 5A Symplectic + Sharded Cover\n+ Mathlib R Soundness Bridges (Colab CI)"]
    PW -->|"Same Q4.11 / Dyad defs"| PC
  end

  subgraph D1B["Dormant Option 1B (Only If Gate G-K2 / >500 LOC Fires)"]
    CAS["track5-cas/ Sibling Sub-Package\n(4-file SymLean PSD · 0 FloatLib · 0 Escape Hatches)"]
  end

  subgraph L57["physproof-live (Layers 5 & 7 · physproof.thisness.us)"]
    WASM["public/kernel.wasm (nanoda_lib 0.4.33)\n<250 ms Live #control Badges"]
    COLAB["Colab CI + Native nanoda Badges\n(Explicitly Labeled Plane C)"]
  end

  SYS --> PC
  PW -->|"lean4export (248-299 decls)"| WASM
  PC -->|"Full Basin + R Bridge"| COLAB
  PC -.->|"One-way downstream dep ONLY"| CAS
  CAS -.->|"Colab CI ONLY (Never Wasm)"| COLAB
```

### Door Classification: **`hybrid`**

- **Type 2 (Reversible) Choices Executed Now:** Building Track 5A and 5B v1.0 on Two-Plane `1D`, keeping `1B` dormant, and deferring hardware numeric tiles under `2A` preserve 100% forward optionality. If empirical scale later justifies an isolated `1B` sibling package or an integer `custom-0` MAC tile, both attach cleanly with zero rework to shipped core interfaces.
- **Type 1 (Irreversible / High Switching-Cost) Boundaries Protected Now:** Rejecting `1A`, `1C`, `2B`, and `2C` prevents irreversible TCB dilution, CC0-1.0 / MIT / Apache-2.0 / CC-BY-4.0 license bleed, escape-hatch (`@[csimp]`/`@[implemented_by]`/`unsafe`) ratchet erosion, bus-factor-1 Lean `v4.36.0` upgrade lock-in, and destruction of `physproof-system`'s `23/23` `<250 ms` `nanoda_lib` Wasm32 invariant.

---

## 2. Seat Scorecard & R1 → R2 Belief-Update Table

> **Convergence Summary:** In Round 1, two seats (`architect` 89%, `strategist` 87%) favored standing up Option `1B` immediately while five seats favored `1D`-first (`operator`, `contrarian`, `auditor`, `advocate`, `scientific`). Following the live Empirical Tie-Breaker, **both immediate-`1B` seats explicitly flipped**, `auditor` resolved `DEFER_FOR_TEST` → `PIVOT`, and all **7/7 seats achieved complete substantive unanimity** on Two-Plane `1D`-First + Dormant Escape-Hatch-Free `1B` + Unconditional `2A`. (`operator` and `scientific` retained their R1 `APPROVE_WITH_GATES` tag because they had already endorsed `1D`-first + gated `1B` + `2A` in R1.)

| Seat | Role | R1 Stance (Conf) | R2 Stance (Conf) | Delta | Core Belief Shift Driven by Tie-Breaker & Cross-Exam |
|---|---|---|---|---:|---|
| **`architect`** | Core · First-Principles | `APPROVE_WITH_GATES` (`89%`) | **`PIVOT`** (`93%`) | **`+4`** | **Flipped from immediate `1B` → Two-Plane `1D`-First.** Conceded Mathlib `ℝ` export bloat breaks Wasm32 `11×–80×` unpacked; `NDSolve` is 1D scalar only; `PackedLDL`/`Z.lean` breach zero-escape-hatch invariant. |
| **`operator`** | Core · Pragmatic | `APPROVE_WITH_GATES` (`88%`) | **`APPROVE_WITH_GATES`** (`93%`) | **`+5`** | Held `1D`-first + `2A`. Struck `NDSolve` & `PackedLDL` from `1B` triggers; tightened Plane W to zero-Mathlib `Init`; scoped post-K2 `1B` sibling package strictly to 4-file `SymLean` PSD (`0` `FloatLib`, no `.olean` cache needed). |
| **`contrarian`** | Core · Red-Team | `PIVOT` (`84%`) | **`PIVOT`** (`91%`) | **`+7`** | Held `1D`-first + `2A`. Conceded R1 error that pure-Mathlib `ℝ` clears `<250 ms` Wasm32 and R1 optimism on `d ≤ 6, width = 64` (`~29 min`); adopted Two-Plane `1D` + `≤500 LOC` anti-NIH ceiling. |
| **`auditor`** | Core · Epistemic | `DEFER_FOR_TEST` (`86%`) | **`PIVOT`** (`92%`) | **`+6`** | **Resolved test → `PIVOT` to Two-Plane `1D` + `2A`.** Conceded bare 7-file `SymLean` kernel slice builds cold in `69.85 s` / `1.46 GB` / `0.005 CU` (only 153–651-file tactics hit `12–75+ min` cliff); locked `≤500 LOC` ceiling. |
| **`advocate`** | Core · Human / UX | `PIVOT` (`87%`) | **`PIVOT`** (`91%`) | **`+4`** | Held `1D`-first → sibling `1B` (never 4th repo) + `2A`. Conceded Two-Plane Verification is an inherent `nanoda_lib` Wasm32 invariant (not a `1B` UX flaw); upgraded UX spec to single-codebase Two-Plane honesty. |
| **`scientific`** | Specialist · Formal | `APPROVE_WITH_GATES` (`88%`) | **`APPROVE_WITH_GATES`** (`93%`) | **`+5`** | Held Two-Tier `1D` + dormant `1B` + `2A`. Retracted "pure-Mathlib" from R1 Tier-W `<250 ms` bucket; restricted dormant `1B` strictly to zero-escape-hatch slices (`PosDefCertificate + MatrixPositivity`). |
| **`strategist`** | Specialist · 2nd-Order | `APPROVE_WITH_GATES` (`87%`) | **`PIVOT`** (`90%`) | **`+3`** | **Flipped from immediate `1B` → Two-Plane `1D`-First + deferred sibling `1B`.** Conceded Wasm conflation and `NDSolve`/escape-hatch limits; flagged clean-room CC0 `LDLᵀ` option (`784` LOC benchmark) before opening `1B`. |

---

## 3. Evidence Base & Unresolved Unknowns

### Verified Primary Evidence (`DR-20261207-LPDE` + Live Tie-Breaker + `CNL-20261207-F8B5`)

1. **40×–108× Kernel-vs-Tactic Cliff & `NDSolve` Domain Scope (`SymLean @ 27d1ee4cf3ec`, `FloatLib @ cae852a3ad45`):**
   - `CAS/Calculus/NDSolve.lean` (`3` files, `1,304` LOC) + `CAS/Analysis/Matrix/PosDefCertificate.lean` (`3` files, `502` LOC) + `CAS/Numerics/MatrixPositivity.lean` (`+1` file, `282` LOC) = **`7` SymLean files (`2,088` LOC), `0` `FloatLib` files, `0` escape hatches**. Without `NDSolve`, **`PosDefCertificate + MatrixPositivity` is just `4` files (`784` LOC, `0` `FloatLib`, `0` escape hatches)**.
   - **Domain mismatch:** `CAS/Calculus/NDSolve.lean` handles **1D scalar polynomial ODEs (`y' = f(t, y)`) ONLY** — it cannot model 2D Duffing `(x, v)` or `sin(θ)` Inverted Pendulum.
   - **Hidden escape hatches:** `CAS/Numerics/PackedLDL.lean` (`10` files, `2,544` LOC) pulls `CAS/Numerics/CompactLiteralRuntime.lean` (**`@[implemented_by]` + `unsafe`**); `FloatLib/Numerics/Kernel/Z.lean` (L244–289) carries **`10× @[csimp]`** — both violating `PhysProof`'s and `physproof-system`'s strictly-`0` escape-hatch ratchets (`check_lean_hygiene.py`, `check_trust_surface.py`).
   - **Tactic explosion:** `FloatLib/Tactic/Interval.lean` (`104` files / `23k` LOC), `CAS/Tactic/CEGA.lean` (`153` files / `33.5k` LOC), `CAS/Command/Matrix.lean` (`252` files), `CAS/Cert/Shard.lean` (`268` files), `CAS/CEGA.lean` (`587` files), `CAS/Command/NDSolve.lean` (`651` files / `171k` LOC), full `FloatLib + SymLean` (`2,600` files / `601k` LOC).
2. **Live Colab Cold-Build Cost (`run-5ecd2f`, 2-vCPU Xeon, Mathlib `fc4f59e577` cached in `218.78 s`, `-Kcertificates=kernel`, `-Koracle=off`, `-j1`):**
   - 7-file `SymLean` kernel slice: **`69.85 s` wall (`54.92 s` user), `1.46 GB` peak RSS, `0.00504 CU`** (`DSLean` CC-BY-4.0 confirmed NOT fetched; `33×` below `48 GB` `con-ron` cliff).
   - Incremental `PackedLDL` (`+8` CAS files → `10` total): `+35.44 s`, `1.13 GB` RSS, `0.00256 CU`.
   - `FloatLib` 14-file pure-core `exact-layer`: `9.23 s`, `0.83 GB` RSS, `0.00067 CU`.
   - 120.01 s rate probe on `CAS.Tactic.CEGA` (`153` files): `34` modules built (`~3.53 s/mod` on 2 vCPUs) → implies **`~12–18 min` cold** on 8-vCPU High-RAM for `587–651` files and **`~45–75+ min` cold** for full `2,600` files without a custom `.olean` cache.
3. **Live `lean4export 3.1.0` + Production `physproof-live/public/kernel.wasm` (`nanoda_lib 0.4.33`, 8 MiB Stack):**
   - **Zero-Mathlib passes easily:** `FLSymplectic10` (`248` decls, `371 KB` raw / `62.1 KB` gz, `axioms=[]`) → **`21.5 ms` warm** (`9.5 MiB`, `11.6×` PASS); `InitSymplectic10` (`299` decls, `434 KB` raw / `72 KB` gz, `axioms=[propext]`) → **`25.9 ms` warm** desktop / `103.8 ms` Colab (`10.1 MiB`, `9.6×` PASS). Exporting the entire 14-file `FloatLib` `exact-layer` (`2,533` decls, `6.47 MB`) takes `487.8 ms` warm (`1.95×` FAIL).
   - **Unpacked Mathlib `ℝ` fails by `11×–80×`:** `SymLean` `n=8` `MatrixPositivity` (`12,705` decls, `49.46 MB` raw / `8.16 MB` gz) → `8.15 s` native, **`~2,700 ms` desktop-calibrated Wasm32** (`10,828 ms` Colab, `126.8 MiB`, `ok=true`); `PosDefCertificate` (`19,819` decls, `90.75 MB` raw / `14.82 MB` gz) → `13.42 s` native, **`~4,970 ms` desktop-calibrated Wasm32** (`19,925 ms` Colab, `272.3 MiB`, `ok=true`).
4. **Track 5 `Init`-Only Q4.11 Micro-Kernel Benchmarks (`CNL-20261207-F8B5`, `run-e39118`, 8-vCPU AMD EPYC 7B12):**
   - Full 762-param Dual Duffing CROWN (`~100–400` LOC `Init`, `axioms=[]`, `decide +kernel`): `16` cells in `8.21 s`; `256` cells (`16` shards) in `122.16 s`; scales across `32` files on 8 vCPUs to **`~4–5 min` at `4,096` cells** (`<700 KB` gz, `≤262k` hb/shard).
   - Multi-cell Wasm32 limits: 1-cell `Nat`/`Int` IBP passes (`170.7`/`241.9 ms`); 1-cell full CROWN fails (`1,037.8 ms`); 256-cell sharded fails (`62.65 s`); 256-cell mono crashes (`8 MiB` stack trap). Scaling to `d ≤ 6, width = 64` multiplies matmul ops `~7.1×` (`~29 min` at `4,096` cells).
5. **Question 2 Knockout & Governance Audit:**
   - All 3 pure-core `P3109`/`Posit` `KernelPath` files (`76`, `34`, `9` defs) contain **`0` formal theorems**; `0/2,312` `FloatLib` files provide zero-Mathlib IEEE-754 `BinaryInterchange`.
   - Bus factor is confirmed **1** on both upstreams (`FloatLib`: `42/43` commits `97.7%` 1 author; `SymLean`: `2/2` commits `100%` 1 author, `0` CI workflows). Verbatim vendoring into `PhysProof/` collides with `check_lean_hygiene.py` (which bans non-`#guard_msgs`/non-`@[env_linter]` `/--` docstrings outside `vendor/lean-quantuminfo/` and bans `@[csimp]`/`@[implemented_by]`/`unsafe`).

### Explicitly Unresolved Unknowns

1. **Actual RTX 5090 Q4.11 CEGIS BaB Cell Counts (v1.0 Duffing & v1.1 Pendulum):** Whether quantize-before-verify training closes a nontrivial double-well Duffing basin or Taylor-enclosed Inverted Pendulum within `≤4,096` cells remains unmeasured until Gate G2 (`CNL-20261207-F8B5` Gate G3 72h pilot).
2. **Exact 8-vCPU High-RAM Cold Wall-Clock for `153–2,600` Uncached Files:** Extrapolated (`~12–18 min` for `587–651` files; `~45–75+ min` full) from the 2-vCPU `34`-module/`120 s` probe because all 3 High-RAM CPU slots were occupied by active sibling `PhysProof` builds.
3. **Minimal `Rat.cast`-Only Mathlib `ℝ` Bridge Export Size:** One-shot Colab compiles of `CertSymLeanNDSolve10` and `CertPureMathlibBridge10` errored (`rc=1`), leaving the exact decl count for the smallest possible Mathlib `ℝ` bridge unmeasured (though `SymLean`'s `12,705`-decl `MatrixPositivity` and `TRUST.md`'s `~45,000`-decl `cega` confirm any Mathlib `ℝ` closure sits `>10×` above `<250 ms` Wasm32).

---

## 4. Fault Lines & Explicit Rulings (Plus Runner-Up Steelman)

### Fault Line 1 (Critical · Resolved): Immediate `1B` Satellite vs. `1D`-First Packaging
- **Side A (`architect` R1, `strategist` R1):** Launch an isolated `1B` `FloatLib`/`SymLean` satellite immediately to capture `NDSolve`, `n=200 LDLᵀ`, and `44–88×` reflection tactics while `v4.36.0` toolchains align.
- **Side B (`operator`, `contrarian`, `auditor`, `advocate`, `scientific`; unanimous R2):** Hard-reject `1A`/`1C`, defer `1B`, and build Track 5A + 5B v1.0 strictly on `1D` (`0` `FloatLib`/`SymLean` deps).
- **Arbiter Ruling:** **Side B wins decisively.** `NDSolve.lean` is 1D scalar polynomial only, `PackedLDL.lean` pulls `@[implemented_by]`+`unsafe`, `Z.lean` carries `10× @[csimp]`, tactics explode to `104–651` uncached files (`~12–18+ min` cold), and `CNL-20261207-F8B5` already proved `1D` closes `4,096` Duffing cells in `~4–5 min` on 8-vCPU Colab. Zero Day-1 ROI does not justify bus-factor-1 DevOps and `v4.37` split-brain risk.

### Fault Line 2 (Critical · Resolved): Single-Plane Pure-Mathlib `<250 ms` Wasm vs. Mandatory Two-Plane Verification
- **Side A (`advocate` R1, `contrarian` R1; partial R1 premises of `architect`/`scientific`/`strategist`):** Assumed either pure-Mathlib `1D` natively yields `<250 ms` single-truth Wasm32 badges or that merely avoiding giant-`Nat` packing keeps Mathlib closures under `250 ms`.
- **Side B (Unanimous R2 after Tie-Breaker #3/#4):** Unpacked Mathlib `ℝ` proofs alone drag `12,705–19,819` decls (`49–91 MB`) and fail `public/kernel.wasm` by `11×–80×` (`~2.7–5.0 s` desktop), while multi-cell `Init` CROWN takes `62.65 s` sharded or traps the `8 MiB` Wasm stack.
- **Arbiter Ruling:** **Side B wins unconditionally.** Enforce **Single-Codebase Two-Plane Verification**: one shared zero-Mathlib `Init` micro-kernel (`≤500 LOC`) powers `<250 ms` Plane-W browser closures (`25.9–241.9 ms`) and also runs sharded alongside Mathlib `ℝ` semantic soundness bridges on Plane C (Colab CI + native `nanoda`), with explicit, non-conflated `#control` UI badges.

### Fault Line 3 (High · Resolved): Post-K2 SOS Escalation — Clean-Room CC0 `LDLᵀ` in `1D` vs. 4-File `SymLean` Slice in `1B`
- **Side A (`operator` R2, `scientific` R2, `advocate` R2, `architect` R2):** If `Kill K2` fires into SOS Lyapunov matrices, immediately unlock `1B` strictly for `SymLean`'s clean 4-file `PosDefCertificate + MatrixPositivity` kernel slice (`784` LOC, `0` `FloatLib`, `0` escape hatches, `69.85 s` cold).
- **Side B (`strategist` R2, `contrarian` R2, `auditor` R2):** At only `784` LOC with zero `FloatLib`, small SOS matrices (`n < 32`) are cleaner as a CC0-1.0 clean-room dyadic `LDLᵀ` checker inside `1D`—while enforcing an absolute `≤500 LOC` ceiling to prevent DIY-CAS creep.
- **Arbiter Ruling:** **Crisp Two-Step Ladder.** For `n < 32` SOS matrices fitting inside the cumulative `≤500 LOC` Track 5 numeric-kernel budget, keep a clean-room CC0-1.0 dyadic `LDLᵀ` checker inside `1D` (`0` external deps). The moment any v1.1+/v2.0 target requires `n ≥ 32` matrices, pushes custom numeric plumbing past **`500 LOC`**, or breaches **`5 min`** Colab check time, **halt DIY tactics** and unlock `1B` strictly on escape-hatch-free slices (`PosDefCertificate + MatrixPositivity`; banning `PackedLDL` and `Z.lean`).

### Fault Line 4 (Medium · Resolved): Future `1B` Packaging Topology — `os-aeneas`-Style Sibling Sub-Package vs. 4th GitHub Repo
- **Side A (`architect` R1, `strategist` R1):** Standalone 4th repo (`physproof-control`) downstream of `PhysProof`.
- **Side B (`advocate` R1/R2, `operator` R2, `scientific` R2, `strategist` R2):** Preserve the consolidated 3-repo constellation (`PhysProof`, `physproof-system`, `physproof-live`) via an isolated `os-aeneas`-style sibling sub-package.
- **Arbiter Ruling:** **Side B wins decisively.** Never create a 4th public repository. Any future activated `1B` lives as an isolated sibling Lake sub-package (`track5-cas/` with its own `lakefile.toml` and `lake-manifest.json`, strictly downstream `track5-cas → PhysProof`, excluded from root `PhysProof/lakefile.toml`, `PhysProof/All.lean`, `check_lean_hygiene.py` core root, and `sync-corpus` CI).

### Fault Line 5 (High · Resolved): `physproof-system` Numeric Tiles (`2A` Permanent Zero-Mathlib Core vs. `2B`/`2C`)
- **Side A (`2B`/`2C` candidates):** Cherry-pick from `FloatLib`'s 27 pure-core files for a Posit/P3109 SoC tile now (`2B`) or pull Mathlib+`FloatLib` into core for RV64F/D (`2C`).
- **Side B (Unanimous 7/7 Council):** Lock `2A` permanently (zero-Mathlib integer/`BitVec` Layers 1–4; quarantine future FP bridges in `os-aeneas`-style side packages or Layer-6 bridges).
- **Arbiter Ruling:** **Side B (`2A`) wins unanimously (`99%` Q2 confidence).** All 3 `P3109`/`Posit` `KernelPath` files have `0` formal theorems, `Z.lean` injects `10× @[csimp]`, `0/2,312` IEEE-754 files are zero-Mathlib, and `RV64IMW` has `0` FP opcodes. Hard-reject `2B` and `2C` permanently; add a 1-table Mathlib-boundary reference to `physproof-system/TRUST.md`.

### Fault Line 6 (Medium · Resolved): `1D` Dimensional Scaling Scope (`d ≤ 6, width = 64` vs. `d ≤ 3` v1.0–v1.1)
- **Side A (`contrarian` R1):** Proposed `1D` pure-Mathlib/dyadic intervals covering up to `d ≤ 6` systems and compact ReLU nets.
- **Side B (`architect` R2, `strategist` R2, Tie-Breaker #4):** `d ≤ 6, width = 64` raises matmul ops `~7.1×` (`~29 min` at `4,096` cells on 8-vCPU Colab, exceeding the `5 min` budget).
- **Arbiter Ruling:** **Side B wins.** Scope `1D` Q4.11 grid-BaB honestly to low-dimensional Track 5 v1.0–v1.1 (`d ≤ 3`: 2D Duffing, 2D Inverted Pendulum, `≤4,096` cells, `≤5 min` Colab); higher-dimensional plants must pivot to algebraic SOS or clear Gate `G-1B` post-Lean `v4.37+`.

### Runner-Up Steelman: Immediate Option `1B` Satellite (+ `2A`)

- **Strongest Honest Case:** Launching an isolated `1B` satellite right now locks in the exact `leanprover/lean4:v4.36.0` + Mathlib `fc4f59e577` toolchain match while LeanPDE is fresh, builds the `.olean` caching and one-way firewall plumbing up front, and puts `SymLean`'s clean 4-file `PosDefCertificate + MatrixPositivity` kernel slice (`784` LOC, `69.85 s` / `0.0050 CU` cold, `0` escape hatches) on deck immediately so Track 5B never tempts engineers into writing a slow DIY-CAS if Gate G3 triggers an SOS pivot.
- **Exact Deciding Reason It Lost:** Empirical verification proved **zero Day-1 ROI paired with immediate TCB, hygiene, and upgrade tax**: (1) `SymLean`'s `NDSolve.lean` only solves 1D scalar polynomial ODEs (unusable for 2D Duffing or `sin(θ)` Pendulum), (2) the fast `n=200` `PackedLDL.lean` and `FloatLib` `Z.lean` paths violate `PhysProof`'s strictly-`0` escape-hatch ratchet (`@[implemented_by]`, `unsafe`, `10× @[csimp]`) while usable tactics explode to `104–651` uncached files (`~12–18+ min` cold), (3) unpacked Mathlib `ℝ` certificates still fail `<250 ms` Wasm32 by `11×–80×` (meaning Option `1D`'s zero-Mathlib `Init` Plane-W micro-kernel must be built regardless), and (4) `CNL-20261207-F8B5` already proved `1D` closes `4,096` Duffing cells in `~4–5 min` on 8-vCPU Colab. Deferring `1B` costs nothing today—and if `Kill K2` ever needs the 4-file PSD slice, it compiles cold in `69.85 s` (`0.005 CU`) on demand.

---

## 5. Pre-Mortem, Kill Criteria & Hard Go/No-Go Gates

| Kind | ID | Owner | Trigger / Pass Condition | Mandatory Action / Mitigation | Status |
|---|---|---|---|---|---|
| `premortem` | **PM-1** | `advocate` | **Slow-Boil DIY-CAS Trap:** Custom numeric plumbing in `1D` inside root `PhysProof` creeps past `500 LOC` or adds `>5 min` to root Colab CI as Track 5 tackles transcendental ODEs / SOS matrices. | Hard CI `≤500 LOC` cap on Track 5 numeric kernels + `5 min` Colab wall-clock gate; breaching either freezes DIY numeric PRs and forces formal `K-SOS` / `G-1B` evaluation. | `armed` |
| `premortem` | **PM-2** | `architect` | **Split-Brain & Escape-Hatch Laundering:** Lean `v4.37.0+` lands (`con-ron` `233 MB` fix) stranding bus-factor-1 upstreams on `v4.36.0`, or a transitive `SymLean`/`FloatLib` import smuggles `@[implemented_by]`/`unsafe`/`@[csimp]`/`ofReduceBool`/`DSLean` into a pure-kernel claim. | Enforce strict one-way downstream `track5-cas → PhysProof` isolation, SHA pins, `-Kcertificates=kernel`, `-Koracle` omitted, and AST + `#print axioms` CI ratchets banning all escape hatches. | `armed` |
| `go_gate` | **G1** | `operator` | **Track 5A & Plane-W Proof-of-Life:** Track 5A symplectic/Noether/negative-control proofs pass in CC0-1.0 Mathlib (`0` lint regressions) AND shared `≤500 LOC` zero-Mathlib `Init` micro-kernel verifies `<250 ms` warm (`≤8 MiB` stack, `ok=true`) in production `public/kernel.wasm`. | If any Plane-W closure breaches `250 ms` or `8 MiB`, inspect `lean4export` cone for accidental `Mathlib`/`Std` imports and strip back to pure `Init` before merge. | `armed` |
| `go_gate` | **G2** | `scientific` | **72h RTX 5090 CEGIS Pilot (`CNL-20261207-F8B5` G3):** Measure exact Q4.11 BaB cell count on 2D Duffing (& v1.1 Pendulum) + failing-certificate negative controls (1-LSB flip, broken Lyapunov margin). Pass: `≤4,096` cells and `≤5 min` 8-vCPU Colab build. | Pass → ship Track 5B v1.0 strictly on Two-Plane `1D`. Fail (`>4,096` cells or `>5 min`) → immediately execute Kill Criterion `K-SOS`. | `armed` |
| `kill_criterion` | **K-SOS** | `auditor` | **1D Cell/LOC Explosion → SOS Escalation:** Gate G2 exceeds `4,096` cells (`>5 min` Colab) OR a v1.1+/v2.0 theorem exceeds `500 LOC` of custom numeric plumbing in `PhysProof`. | Pivot Track 5B to algebraic polynomial SOS / `LDLᵀ` Lyapunov certs. Keep `n < 32` clean-room CC0 `LDLᵀ` inside `1D` if `≤500 LOC` total; for `n ≥ 32` or `>500 LOC`, unlock `1B` sibling `track5-cas/` restricted to the clean 4-file `SymLean` PSD slice (`0` `FloatLib`, `0` escape hatches). | `armed` |
| `go_gate` | **G-1B** | `contrarian` | **Hard Gate for Any `>7`-File `SymLean`/`FloatLib` Adoption:** Requires ALL 5 simultaneously: (1) `≥5×` Colab speedup on a flagship Track 5 theorem; (2) `0` escape hatches (`unsafe`/`@[implemented_by]`/`@[csimp]`/`ofReduceBool`) & `-Koracle` off; (3) R2/Colab `.olean` cache restoring in `≤3 min` (`≤0.05 CU`); (4) Lean `v4.37+` non-blocking posture; (5) in-kernel unpacking proof (or `TRUST.md` quarantine) + zero Plane-W impact. | Failing any single check keeps `FloatLib` and `153–651`-file `SymLean` tactics permanently blocked. | `armed` |
| `kill_criterion` | **K-TCB** | `scientific` | **Zero-Tolerance Core & `2A` Firewall Breach:** Any commit adds `Mathlib`/`FloatLib`/`SymLean`/`@[csimp]`/`@[implemented_by]`/`unsafe`/`ofReduceBool`/`native_decide` to `physproof-system` core, adds `FloatLib`/`SymLean` to root `PhysProof/lakefile.toml`, breaks `<250 ms` Plane-W Wasm32, or mislabels a Plane-C proof as Wasm-verified. | Immediate automated CI block via `check_trust_surface.py`, `check_lean_hygiene.py`, `RootGates.lean`, and Wasm32 benchmark harness; mandatory revert with zero waiver. | `armed` |
| `dissent_trigger` | **DT-1** | `strategist` | **Upstream / Hardware Revisit Trigger:** (a) Lean `v4.37.0+` + `nanoda_lib` resolve `lean4#5771` AND `FloatLib`/`SymLean` gain public `.olean` caches, multi-maintainer CI, multi-D/transcendental `NDSolve`, and escape-hatch-free kernel paths (or Mathlib upstreaming); OR (b) a concrete Track 5 hardware milestone requires on-chip control silicon. | Re-convene Council. Keep `physproof-system` Layers 1–4 zero-Mathlib regardless; route silicon control first to an integer fixed-point `custom-0` MAC (zero Mathlib) or quarantined `os-aeneas`-style / Layer-6 FP bridges. | `armed` |

---

## 6. Concrete Execution Sequence & Revisit Trigger

1. **Step 1 (Days 1–2) — Lock `2A` & `1D` Core Firewalls Across the 3-Repo Constellation**
   - Add a 1-table Mathlib-boundary and escape-hatch reference to `physproof-system/TRUST.md` (linked from `README.md`) permanently locking `isa/`, `os/`, `silicon/`, and `integration/` to zero-Mathlib MIT integer/`BitVec` (`Option 2A`), documenting the `FloatLib` audit (`0` theorems in `P3109`/`Posit` `KernelPath`, `10× @[csimp]` in `Z.lean`, `0` zero-Mathlib IEEE-754 files).
   - Confirm CI ratchets (`check_trust_surface.py`, `check_lean_hygiene.py`, `RootGates.lean`) enforce zero `FloatLib`/`SymLean` deps in root `PhysProof/lakefile.toml` and zero `@[csimp]`/`@[implemented_by]`/`unsafe`/`ofReduceBool` across pure-kernel modules.
   - *Verification Gate:* All 3 repos green in CI; `23/23` `physproof-system` closures verify `<250 ms` in `public/kernel.wasm`.
2. **Step 2 (Days 2–5) — Run `CNL-20261207-F8B5` Gate G3 (72h RTX 5090 CEGIS Pilot) & Ship Track 5A Core**
   - Execute the 72-hour RTX 5090 quantize-before-verify Q4.11 CEGIS pilot on 2D Double-Well Duffing (plus prepare Taylor-enclosed v1.1 Pendulum) to measure exact certified BaB cell count against the `≤4,096` cell / `≤5 min` 8-vCPU Colab gate (`G2`).
   - In parallel, build Track 5A purely in CC0-1.0 Mathlib (`PhysProof`): symplectic integrators (Störmer–Verlet / leapfrog), discrete Noether conservation, and mandatory negative controls (explicit Euler blowup, RK4 non-symplecticity), built via `physproof-colab` and audited with `/lean-audit` + `#print axioms`.
   - *Verification Gate (`G1` + `G2`):* Track 5A passes `RootGates.lean` (`axioms ⊆ {propext, Classical.choice, Quot.sound}`, `0` `vacuousDecl`/`unusedPhysicsHyp` regressions); Gate G2 produces empirical BaB cell count (`≤4,096` → proceed on `1D` Q4.11; `>4,096` → trigger `K-SOS`).
3. **Step 3 (Days 5–10) — Build Shared Two-Plane `1D` Micro-Kernel (`≤500 LOC`) & Negative Controls**
   - Implement the shared zero-Mathlib `Init`-only micro-kernel (`≤500 LOC`, `axioms ⊆ {propext}`, `0` escape hatches) powering Plane W (10-step symplectic Verlet + single-cell IBP / 1-of-N spot-check) and reuse the exact same definitions for Plane C (multi-file sharded cover on 8-vCPU Colab + pure-Mathlib `ℝ` semantic soundness bridge in `PhysProof`).
   - Add mandatory failing-certificate negative controls (1-LSB quantized weight flip, broken Lyapunov margin) confirmed to fail elaboration.
   - *Verification Gate:* Every Plane-W closure verifies `ok=true` in production `physproof-live/public/kernel.wasm` in `<250 ms` warm (`≤8 MiB` stack); cumulative Track 5 numeric micro-kernel `≤500 LOC`; Plane-C Colab build `≤5 min` with native `nanoda-verify` green.
4. **Step 4 (Days 10–14) — Ship `#control` Live Viz with Single-Codebase Two-Plane Badges**
   - Integrate Track 5A and 5B v1.0 closures into `physproof-live` (`#control`) with explicit, non-conflated UI badges separating **Plane W (`Browser nanoda_lib 0.4.33 Wasm32 <250 ms`)** from **Plane C (`Colab Lean Kernel + Native nanoda: Full Basin + ℝ Soundness Bridge`)**.
   - *Verification Gate:* Zero duplicate toy proof trees; live `#control` Wasm check `<250 ms`; `RootGates.lean` + `check_lean_hygiene.py` zero violations.
5. **Step 5 (Conditional — Only If `K-SOS` Fires on Gate G2 or v1.1+/v2.0)**
   - For `n < 32` SOS Lyapunov matrices fitting within the cumulative `≤500 LOC` `1D` cap, author a clean-room CC0-1.0 dyadic `LDLᵀ` checker inside `PhysProof`.
   - For `n ≥ 32` or if custom numeric plumbing would breach `500 LOC` / `5 min` Colab, open an isolated `os-aeneas`-style sibling sub-package (`track5-cas/`, never a 4th repo, excluded from root `PhysProof/lakefile.toml` and `sync-corpus`), SHA-pinned to `SymLean`'s clean 4-file `PosDefCertificate + MatrixPositivity` slice (`784` LOC, `0` `FloatLib`, `0` escape hatches, `-Kcertificates=kernel`, `-Koracle` omitted). Enforce all 5 checks of Gate `G-1B` before importing `>7` `SymLean` files or any `FloatLib` file.
6. **Step 6 (Scheduled Revisit — `2027-01-06`)**
   - Review Track 5 v1.0–v1.1 Colab CU burn, Plane-W Wasm32 latencies, `1D` LOC headroom (`<500 LOC`), Lean `v4.37.0+` (`lean4#5771` / `con-ron` `233 MB` fix) migration readiness, and upstream `FloatLib`/`SymLean` CI, escape-hatch, and Mathlib-upstreaming status.
