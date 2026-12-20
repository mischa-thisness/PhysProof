# Executive Council Decision Record (`CNL-20261220-3702`): Noetheron & Autophysis Execution Architecture

> **Session:** `CNL-20261220-3702` · **Date:** `2026-12-19` (`2026-12-20 UTC`) · **Verdict:** `APPROVE_WITH_GATES` (`92%` · Consensus `6/7` · `7/7` Reject Path A & Pure Path B) · **Door:** `hybrid` · **Revisit:** `2027-01-17`
> **Dossier Inputs:** [`DR-20261217-39F1`](../research/DR-20261217-39F1_robust_lean_alternative_microkernel.md) (Grade A, 94%) · [`DR-20261219-E82E`](../research/DR-20261219-E82E_noetheron_autophysis_unified_physics_language.md) (Grade A, 95%) · Mid-Debate Empirical Tie-Breaker (`6` Live Workspace Audits)

---

## 1. Bottom-Line Ruling & Door Classification

> [!IMPORTANT]
> **RULING: `APPROVE_WITH_GATES` — Sharpened Two-Step Path C ("Narrow-Waist `.bdag`/`.edag` IR Strangler-Fig") · Confidence: `92%` · Consensus: `6/7` · Door: `hybrid`**
>
> **Hard-REJECT Path A (`0/7`)** and **REJECT Pure Path B (`0/7`)**. Keep **Lean 4 (`v4.37.0`) + `physproof-forge`** as the permanent human and frontier-LLM authoring surface (`0` new top-level repositories; `<= 15%` weekly swarm/Colab CU cap protecting `>= 85%` capacity for `CNL-20261214-15F6` Wave 0–3 physics campaigns). Execute a **48-hour P0 security hotfix** closing live `nanoda_lib #94` (`«Quot.sound»` `debug_print` spoofing) in `physproof-live`, land **Stage 1A** unit-chart/Markov/dual-$P_{61}$ backports and off-kernel **Autophysis** + two-regime **`G2-Chart`** pilots immediately, and split **Stage 1B** into a **14-day unverified `#![no_std]` Rust `ConvCert` + Plane-2 signature-cut falsification spike (`G1-ALPHA`)** *before* authorizing **Verus mechanization (`G1-BETA`)** of a zero-dead-TCB `<= 3,400`-LOC `Core-BDAG` (`<= 2,950` LOC) + `Ext-EDAG` (`<= 450` LOC) verifier sidecar. Keep **Stage 2** (`.noeth` parser/LSP, `wasm64` `memory_init_cow` tactic host, `QTT-Rep` CakeML Pancake/Alive2 MLIR compiler, and `+350` LOC `Dim`/`R_thermo`/2LTT kernel type-formers) **strictly FROZEN at `0` LOC through at least `2027-06-30`**.

```mermaid
flowchart LR
  subgraph Authoring["Untrusted Synthesis & Authoring Ring (Preserves LLM Priors)"]
    L4["Lean 4 v4.37.0 + Mathlib4 (PhysProof & physproof-system)"]
    FG["physproof-forge L6.5 (Two-Regime G2-Chart + Autophysis ArbBall OED)"]
  end

  subgraph NarrowWaist["Compiled Narrow-Waist IR & Plane-2 Pruning"]
    EXP["Lean-to-.bdag Exporter (<=1,500 LOC) + (H_sig, H_cert) Cone Pruner"]
    EDAG[".edag Empirical Certificates (Stoch_QBS CalAncestors + DyadicLBInt)"]
  end

  subgraph Ring0["Verified #![no_std] Trust Sink (<=3,400 LOC, 0 Floats, 0 Dead TCB)"]
    CBDAG["Core-BDAG (<=2,950 LOC: 13-op ConvCert + LEAN_COMPAT Bit + RegVM + LRAT)"]
    EEDAG["Ext-EDAG (<=450 LOC: Markov Copy-Naturality + Z^7 Tag + SAVI Check)"]
  end

  subgraph Targets["Production Execution Targets"]
    WASM["physproof-live kernel.wasm (<=450 KiB gz, <200-250 ms Shards)"]
    RV64["physproof-system Bare-Metal RV64GC (2,975 Decls + Dual-P61 MAC)"]
  end

  L4 --> EXP
  FG --> EDAG
  FG -. "1-Line UnitChart Headers" .-> L4
  EXP --> CBDAG
  EDAG --> EEDAG
  CBDAG --> WASM
  CBDAG --> RV64
  EEDAG --> WASM
  EEDAG --> RV64
```

### Honest Door Classification: `hybrid`
- **Type 2 (Reversible — Authorized Immediately):**
  1. Day-1 `<= 150`-LOC `physproof-kernel` hotfix for `nanoda_lib` `#94`–`#102`.
  2. Stage 1A Pure-Lean/System/Forge upgrades ([PhysicalConstants.lean](../../PhysProof/Foundations/PhysicalConstants.lean) `UnitChart` split touching `1` downstream consumer, additive [E4DischargeCore.lean](../../PhysProof/Validation/RawData/E4DischargeCore.lean) `CalAncestors`/`BranchedConstant` guards, dual-$P_{61}$ MAC composition in `physproof-system`, and off-kernel `physproof-forge` `G2-Chart` + `Autophysis` `ArbBall` pilots).
  3. Isolated 14-day `#![no_std]` Rust `G1-ALPHA` `.bdag` sidecar spike (`<= 15%` burn, reusing `verified-metal`'s `1,619` LOC of `#![no_std]` LRAT/packfile crates alongside live `physproof-kernel`). Every step delivers standalone value and rolls back cleanly without orphan debt.
- **Type 1 (Irreversible — Hard-Gated / Frozen):**
  1. Abandoning Lean 4 authoring syntax (severing trillion-token `FormL4` / Numina Fuse `arXiv:2610.33860` LLM priors and `9,429`-file `Mathlib4` composability) — **FROZEN at `0` LOC**.
  2. Freezing public immutable `.bdag`/`.edag` binary wire ABIs across R2 and RV64 boot ROM — **locked behind `G1-ALPHA` empirical clearance**.
  3. License or epistemic contamination — **hard-banned**: `0 B` of `FLINT 3.7` (`LGPL-3.0-or-later`) in `CC0-1.0`/`MIT` repos, and strict separation of `< 10^-30` post-ADC digital MAC integrity from pre-ADC analog `ApparatusModel` systematic intervals.

---

## 2. Counselor Scorecard & R1 → R2 Belief-Update Table

| Seat | Role | R1 Vote (Conf.) | R2 Vote (Conf.) | $\Delta$ | Key R1 → R2 Belief Update Driven by Tie-Breaker & Cross-Exam | Exact Binding Flip Condition |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- |
| **`architect`** | First-Principles Architect (`core`) | `APPROVE_WITH_GATES` (`88%`) | `APPROVE_WITH_GATES` (`91%`) | `+3%` | Conceded zero-touch `>=85%` SI `G2` is mathematically refuted ($A\mathbf{d}=\mathbf{0}\implies\mathbf{d}=\mathbf{0}$) and binary `.bdag` encoding alone misses `500 KiB` without Plane-2 `(H_sig, H_cert)` sharding + `LEAN_COMPAT` taint; adopted 48h `#94` hotfix and 14-day pre-Verus `G1-ALPHA` spike. | `G1-ALPHA` `.bdag.zst > 3.0x` matched `.ndjson.gz` or `> 1.50x` `con-leche` replay across 10-closure benchmark → flip to `PIVOT` (`CIC_0`/RV64/`.edag` only). |
| **`operator`** | Pragmatic Operator (`core`) | `APPROVE_WITH_GATES` (`91%`) | `APPROVE_WITH_GATES` (`92%`) | `+1%` | Conceded `68/112` live closures already exceed `500 KiB` gz (`1.52–17.17 MiB`, `1.1–5.6 s`), requiring Plane-2 cone pruning + Day-1 `#94` patch; dropped `>=85%` zero-touch `G2` for `>=95%` mutant kill; stripped `-170` LOC dead `R_thermo`/2LTT TCB. | Day-21 `G1-ALPHA` fails to bring `>= 95%` (`107/112`) pruned closures `<= 500 KiB` / `< 250 ms` Wasm32 or misses `2,975/2,975` `physproof-system` decls at `<= 20%` cap → flip to `PIVOT`. |
| **`contrarian`** | Red-Team Contrarian (`core`) | `PIVOT` (`88%`) | `PIVOT` (`92%`) | `+4%` | Exposed live `physproof-kernel` `#94` exposure and peer inconsistency of keeping `+180` LOC `Dim` HNF in Ring-0; conceded `#94` patch is a 48h hotfix (not 12m endgame) due to `8` `bv_decide` sites & `29` `nanoda_lib` issues, endorsing `<= 2,900`-LOC `#![no_std]` `ConvCert`+`RegVM`+`LRAT` inside `verified-metal`/`physproof-system`. | `G1-ALPHA` + Plane-2 pruning compresses 10 heaviest Mathlib4 closures (`10.8–17.2 MiB` gz) to `<= 500 KiB` / `< 250 ms` (`<= 1.25x` `con-leche`) and `G2-Chart` types `>= 80%` of `446` `Physics/` files at `< 15%` burn → flip to `APPROVE_WITH_GATES`. |
| **`auditor`** | Epistemic & Evidence Auditor (`core`) | `APPROVE_WITH_GATES` (`91%`) | `APPROVE_WITH_GATES` (`92%`) | `+1%` | Replaced ill-posed `>=80%` zero-edit HNF gate with Two-Regime `G2-Chart` (`>=75%` header lift + `>=95%` mutant kill); stratified `G1` into `<= 1.50x` matched-cone ratio + Plane-1/Plane-2 `<= 500 KiB` shard SLA; added Day-1 `#94` hotfix & `8/8` `bv_decide` retirement. | `G1-ALPHA` exceeds `2.0x` matched `.ndjson.gz` or `> 1.50x` `con-leche` time (`> 58.0 s` Win / `> 162.0 s` Linux) or breaches `500 KiB`/`250 ms` on `44` Plane-1 closures → flip to `PIVOT`. |
| **`advocate`** | Principal & Human Advocate (`core`) | `APPROVE_WITH_GATES` (`91%`) | `APPROVE_WITH_GATES` (`94%`) | `+3%` | Blocked SI-forced AST constant-insertion rewrites across `278` natural-unit `Physics/*` files (`1`-line `Coord(UnitChart.Natural, [d])` headers instead); tightened burn cap to `<= 15%` (`0` new repos), stripped `-170` LOC dead TCB, and capped exporter search at `<= 1,500` LOC. | `G1-ALPHA` exceeds `2.5x` `.ndjson.gz`, `> 1.5x` `con-leche`, or requires `> 1,500` LOC of heuristic `is_def_eq` search → flip to `PIVOT` (Path C-Zero). |
| **`scientific`** | Formal & Scientific Auditor (`specialist`) | `APPROVE_WITH_GATES` (`89%`) | `APPROVE_WITH_GATES` (`92%`) | `+3%` | Added P0 48h `#94` hotfix blocking `standard_axioms_only` badges until green, adopted 14-day pre-Verus `G1-ALPHA` spike reusing `verified-metal`, stratified Plane-1/Plane-2 Wasm budgets, and shifted `G2` to `>=95%` mutant recall + `>=75%` `Coord(Natural)` lift. | `G1-ALPHA` on `2,975` `physproof-system` decls + `3` heaviest Mathlib4 cones yields `.bdag.zst > 2.50x` `.ndjson.gz`, `> 1.50x` `con-leche`, or `< 100%` replay without heuristic WHNF → flip to `PIVOT`. |
| **`strategist`** | Second-Order Strategist (`specialist`) | `APPROVE_WITH_GATES` (`91%`) | `APPROVE_WITH_GATES` (`93%`) | `+2%` | Conceded zero-touch `G2` → `G2-Chart` (`>=95%` mutant kill, `0` legacy mass-codemods) and uniform `500 KiB` `G1` → Two-Plane `G1`; stripped `-170` LOC dead TCB (`LEAN_COMPAT` bit), adopted Day-1 `#94` hotfix, pre-Verus `G1-ALPHA`, and embedded-Lean-DSL gate before Stage 2. | `G1-ALPHA` exceeds `2.5x` `.bdag.zst` blowup or `1.5x` `con-leche` time across 10-closure benchmark → flip to `PIVOT` (Plane-1 `CIC_0`/RV64/`.edag`/LRAT only). |

---

## 3. Verified Evidence Base & Unresolved Unknowns

### Verified Primary Ground Truth (Dossiers + Mid-Debate Empirical Tie-Breaker)
1. **Live `physproof-kernel` `#94` Axiom-Spoofing Exposure (`[VERIFIED]` — P0 Catch):** Primary source inspection of [lib.rs](https://github.com/mischa-thisness/physproof-live/blob/main/crates/physproof-kernel/src/lib.rs#L338-L514) confirms `physproof-live` wraps `nanoda_lib 0.4.33` (`rev 7aa17cf6`) with `unsafe_permit_all_axioms: true` and validates `standard_axioms_only` by matching flattened `format!("{:?}", ctx.debug_print(name))` strings against `"Quot.sound" | "Classical.choice" | "propext"`—directly inheriting `ammkrn/nanoda_lib#94` (`«Quot.sound»` single-component escaping spoof). While `#94`–`#96` and `#100`–`#102` are localized defects patchable in `~100–150` Rust LOC, `nanoda_lib` carries **`29` open issues/PRs** (including `#61`/`#62` WHNF stack overflows and `#85` `>100 GiB` RAM growth) across `8,816` `std`-dependent LOC that cannot self-host `#![no_std]` on RV64.
2. **`physproof-live` `112`-Closure Size & Wasm32 Latency Distribution (`[VERIFIED]` — Refutes Unpruned `500 KiB` Premise):** Live [proofs.json](https://github.com/mischa-thisness/physproof-live/blob/main/public/data/proofs.json) catalogs **`112` `lean4export 3.1.0` (`Lean v4.37.0`) closures** checked by `472.2 KiB` [kernel.wasm](https://github.com/mischa-thisness/physproof-live/blob/main/public/kernel.wasm). Even with **zero `ConvCert` traces today**, **`68 / 112` (`60.7%`) closures already exceed `500 KiB` `.ndjson.gz`**: `min = 21.9 KiB`, `median = 1,560.4 KiB` (`1.52 MiB` gz / `9.69 MiB` raw), `p90 = 11,058.8 KiB` (`10.80 MiB` gz), and `max = 17,583.3 KiB` (`17.17 MiB` gz on `rellich_lp_extend_norm`). Only the **`44 / 112` (`39.3%`)** pruned/zero-Mathlib `CIC_0`, `PhysProofSoC`, `PhysProofOS`, and `E4`/`E3.5` closures check in `< 10 ms` to `< 200 ms`; Mathlib4-heavy closures take **`1.1 s – 5.6 s`** (`scale_conformal_4d ~5.6 s`, `bkt_rg_hyperbola ~5.3 s`, `kerr_cauchy_scc ~5.1 s`). Achieving `<= 500 KiB` / `< 250 ms` on Mathlib4 theorems structurally requires **Plane-2 `(H_sig, H_cert)` signature-cut cone pruning**.
3. **`PhysicalConstants.lean` Importer Graph & Natural-Unit Collapse (`[VERIFIED]` — Zero-Breakage Stage 1A + Refutes `>=85%` Monomorphic SI `G2`):** Across `1,759` module `.lean` files, [PhysicalConstants.lean](../../PhysProof/Foundations/PhysicalConstants.lean) (`40` LOC, rank-5 `hbar=c=G=e_charge=kB=1`, $\det=+2$) has only **`5` direct importers** and **`160` transitive importers** (`118` physics/target modules: `102` `Physics.QFT.*` + `16` adjacent physics modules). **`0 / 160` (`0.0%`)** consume typed `Quantity` values (`Quantity` appears in only `2 / 1,759` files: [Units.lean](../../PhysProof/Foundations/Units.lean) and `PhysicalConstants.lean`), and only **`1` downstream file** ([SchrodingerEquation.lean](../../PhysProof/Physics/Quantum/SchrodingerEquation.lean#L124-L128)) reads `PhysConst.hbar.val : ℝ` (`3` direct QFT/target imports are completely unused). Conversely, `1,757 / 1,759` (`99.89%`) unanchored files yield homogeneous $A\mathbf{d} = \mathbf{0}$ (whose unique minimal-norm solution is vacuous $\mathbf{d} = \mathbf{0}$), and **`278 / 446` (`62.3%`)** of `PhysProof/Physics/*` `ℝ` files (`71.5%` QFT, `84.6%` GUT) bake $c = \hbar = k_B = 1$ into sums/types (`‖p‖^2 + m^2`, `Fin 4 → ℝ` spacetime), capping monomorphic SI auto-recovery below **`~38%`**.
4. **Lean `v4.37.0` Ring-0 Limits (`[VERIFIED]`):** `src/kernel` (`8,100` C++ LOC) + `556.9 KB` runtime + `~6,227`-LOC `Init.Prelude` (locked inside TCB after `#17202` `Bool.true` universe bypass closed `wontfix` on `2026-12-15`); non-transitive implemented conversion and `β-rec-K` non-normalization under `propext` (`arXiv:2609.24604v1`); `InitAttr.lean:241` hover RCE; `NumLeanNativeFalse` float unsoundness; `FLINT 3.7` `src/arb_types.h` under `LGPL-3.0-or-later`.
5. **On-Disk Stage 1A / 1B Readiness (`[VERIFIED]`):** [E4DischargeCore.lean](../../PhysProof/Validation/RawData/E4DischargeCore.lean) (`924` LOC) cleanly accepts additive `CalAncestors` and `BranchedConstant` fields; `physproof-system` (`50` files, `2,975` declarations, `475` headline theorems, `8` `bv_decide` sites) already proves single-tag $P_{61} = 2^{61}-1$ MAC across [ItsCrypto.lean](https://github.com/mischa-thisness/physproof-system/blob/main/isa/PhysProofISA/ItsCrypto.lean), [P61Rv64Mac.lean](https://github.com/mischa-thisness/physproof-system/blob/main/os/PhysProofOS/P61Rv64Mac.lean), and [Mac61Tile.lean](https://github.com/mischa-thisness/physproof-system/blob/main/silicon/PhysProofSoC/Mac61Tile.lean); [ipm_boed_fp64.py](https://github.com/mischa-thisness/physproof-forge/blob/main/wave2/ipm_boed_fp64.py) (`1,196` LOC) already emits zero-Mathlib BOED Lean certificates; and [stage0-lrat-check](https://github.com/mischa-thisness/physproof-system/blob/main/metal/tcb/stage0-lrat-check/src/lib.rs) (`906` LOC) + `vm-pcbm-format` (`713` LOC) in `physproof-system/metal` provide `1,619` LOC of battle-tested `#![no_std]` LRAT and binary packfile verifiers.

### Explicitly Bounded Unresolved Unknowns
- **`[UNVERIFIED / OPEN]` `G1` (`.bdag` `13`-Opcode `ConvCert` Size Ratio & Replay Latency on Mathlib4 Typeclass Diamonds):** `0` lines of `.bdag` / `ConvCert` exporter code exist today. Whether explicit `OP_PI`/`OP_KLR_IOTA` conversion witnesses stay `<= 2.0x` matched `.ndjson.gz` and `<= 1.25x` `con-leche` (`38.69 s` Win / `107.98 s` Linux on `22,304` `NullG` decls)—or hit `Lean4Less`-style witness blowup—must be decided empirically in `G1-ALPHA` before any Verus work.
- **`[UNVERIFIED / OPEN]` `G2-Chart` (Header-Anchored Quotient-Chart `Coord(UnitChart.Natural, [d])` + Polymorphic $\ker_{\mathbb{Z}}(A)$ Pass Rate):** Exact contradiction-free pass rate and mutant-kill precision on elaborated `PhysProof/Physics/*` `Expr` DAGs remain unmeasured until the `physproof-forge` shadow solver runs.
- **`[UNVERIFIED / OPEN]` `G3-Wasm64` (`wasm64` `memory_init_cow` `< 50 ms` Hover Latency & `.noeth` LLM Pass@8 Parity):** Completely unprototyped; quarantined behind Stage 2's `2027-06-30` hard freeze.

---

## 4. Key Fault Lines & Explicit Rulings

### Fault Line 1: Immediate `physproof-kernel` `#94` Exposure vs. Strategic Endgame (`critical`)
- **Side A (`contrarian`):** Waiting 4–8 weeks for `.bdag` leaves `physproof-kernel/src/lib.rs:338-514` vulnerable to `#94` `«Quot.sound»` spoofing; patched `nanoda_lib` + `con-leche` suffices for Mathlib4.
- **Side B (`architect`, `operator`, `auditor`, `scientific`, `strategist`):** `std`-bound `nanoda_lib` (`8,816` LOC, `29` open issues, `#85` `>100 GiB` WHNF) cannot boot `#![no_std]` on RV64, retire `8` `bv_decide` sites, or shard `17.17 MiB` closures.
- **Arbiter Ruling:** **Execute Both in Sequence.** Ship a `<= 150`-LOC hotfix in `physproof-kernel` (`#94` hierarchical `Name` check + `#95`–`#102`) within **48 hours (`G0-P0`)**, blocking `standard_axioms_only` badges until `112/112` closures pass `con-leche --verified`. Preserve patched `nanoda_lib` strictly as the pre-armed fallback for Mathlib4 cones if `G1-ALPHA` breaches its blowup ceiling.

### Fault Line 2: Zero Dead-TCB Rule (`+180` LOC `Dim` HNF in Ring-0 vs. `-350` LOC Full Strip) & Zero-Repo-Sprawl (`high`)
- **Side A (`architect`, `operator`, `auditor`, `scientific`, `strategist`):** Strip `+120` LOC $\mathcal{R}_{\text{thermo}}$ and `+50` LOC 2LTT (`-170` LOC), keeping `+180` LOC `Dim` integer-HNF inside Stage 1B Ring-0.
- **Side B (`contrarian`, `advocate`):** Lean `v4.37.0` exports emit **`0` primitive `Dim` nodes** (`UnitChart` elaborates to standard `CIC_0` terms), making `+180` LOC `Dim` HNF in `Core-BDAG` unexercised dead TCB; keep `0` new top-level repos.
- **Arbiter Ruling:** **`Contrarian` Prevails on `Core-BDAG`; Isolate Concrete $\mathbb{Z}^7$ Checks in `Ext-EDAG`.** Strip **all `+350` LOC** (`Dim` HNF type-formers, $\mathcal{R}_{\text{thermo}}$, 2LTT) from `Core-BDAG` (`<= 2,950` `#![no_std]` LOC: `PROT_READ` BLAKE3 `(H_sig, H_cert)` loader with **transitive `LEAN_COMPAT` taint bit** in `H_sig`, `13`-op `ConvCert`, `~600`-LOC RegVM, and `stage0-lrat-check` LRAT retiring `8/8` `bv_decide` sites). Place concrete $\mathbb{Z}^7$ observable-tag balance, `CalAncestors` DAG disjointness, `BranchedConstant` (`>3σ`), and `ArbBall`/`DyadicLBInt` SAVI checks in **`Ext-EDAG` (`<= 450` `#![no_std]` LOC)** (`<= 3,400` total LOC, `0` new top-level repos).

### Fault Line 3: Verus Mechanization Timing & Meta-TCB (`G1-ALPHA` Pre-Verus Spike vs. Upfront Verus) (`high`)
- **Side A (`architect`, `scientific`, `auditor`):** Mechanize memory safety and determinism in Verus (`0` `assume`/`admit`), **strictly gated** behind an unverified Rust `G1-ALPHA` spike.
- **Side B (`contrarian`):** Skip Verus/Z3 meta-TCB in favor of pure-`CIC_0` RV64 binary checks.
- **Arbiter Ruling:** **Strict Two-Step Gate (`0` Verus LOC Before `G1-ALPHA` Passes).** Run a 14-day unverified `#![no_std]` Rust `G1-ALPHA` benchmark (`Due 2027-01-17`). Only upon passing `G1-ALPHA`, discharge Verus memory/bounds/determinism proofs (`0` `assume`/`admit`) in `G1-BETA` (`Due 2027-02-14`) *paired* with `riscv64gc-unknown-none-elf` self-hosted execution on `physproof-system`.

### Fault Line 4: Browser Wasm Budget (`<= 500 KiB` / `< 250 ms`) & Plane-2 Signature-Cut Sharding (`critical`)
- **Side A (Naive R1 Drafts):** Expect `.bdag` binary encoding alone to compress all closures `<= 500 KiB` / `< 250 ms`.
- **Side B (Tie-Breaker #2 + All R2 Seats):** `68/112` live closures already span `1.52–17.17 MiB` `.ndjson.gz` (`1.1–5.6 s`); Mathlib4 theorems require Plane-2 `(H_sig, H_cert)` signature-cut sharding.
- **Arbiter Ruling:** **Stratify `G1` into Matched-Cone Ratio + Two-Plane Browser SLA.** (a) Unpruned `.bdag.zst` must hit **`<= 2.0x` matched `.ndjson.gz`** (`hard kill > 2.5x`) and **`<= 1.25x` `con-leche` time** (`hard kill > 1.50x`), with exporter search `<= 1,500` LOC; (b) **Plane-1** (`44` zero-Mathlib closures + `2,975` `physproof-system` decls) must verify in **`<= 500 KiB` / `< 200 ms` warm Wasm32**; (c) **Plane-2** (`68` Mathlib4 closures) must use `(H_sig, H_cert)` opaque lemma-boundary signature cuts + dead-field pruning so leaf shards verify in **`<= 500 KiB` / `< 250 ms` Wasm32** with transitive `LEAN_COMPAT` bit propagation.

### Fault Line 5: `G2` Raw-`ℝ` Dimensional Recovery vs. UX & Natural-Unit Collapse (`high`)
- **Side A (Zero-Touch SI `G2`):** Demand `>=75–85%` automatic SI recovery across raw-`ℝ` modules.
- **Side B (Tie-Breaker #5 + `advocate`):** Unanchored equations collapse to vacuous $\mathbf{d}=\mathbf{0}$, `278/446` `Physics/*` files bake $c=\hbar=k_B=1$ (`<38%` SI ceiling), and forcing AST constant-insertion rewrites recreates `1,108`-cast friction.
- **Arbiter Ruling:** **Cancel Corpus-Wide SI Codemods; Mandate Two-Regime Off-Kernel `G2-Chart` + `>= 95%` Mutant Kill.** Validate **1-line `Coord(UnitChart.Natural, [d])` module headers** (`0` forced AST constant-insertion rewrites) on `50` sampled `Physics/*` files (`>= 75%` contradiction-free typing) paired with **`>= 95%` (`>= 38/40`) planted dimensional-mutant recall** (`0` vacuous $\mathbf{d}=\mathbf{0}$ passes). Enforce `UnitChart` strictly on new physics and `E4` bridge modules.

### Fault Line 6: `Autophysis` OED Surrogate Bias, Holdout Locks & Analog/Digital Honesty (`medium`)
- **Side A (Variational BED Discovery):** Use neural variational BED (`arXiv:2302.14545`) to rank candidate experiments.
- **Side B (`auditor`, `scientific`, `contrarian`):** Neural EIG critics can over-estimate $g^*(x)$ on retrospective splits, and post-ADC MAC bounds must never be mislabeled as covering pre-ADC analog sensors.
- **Arbiter Ruling:** **Analytic/Quadrature `ArbBall` Only in `E4`, `0/100` Null Controls, Prospective Lock & Explicit Pre-ADC Intervals.** Upgrade `ipm_boed_fp64.py` with clean-room `CC0-1.0` `ArbBall` / Empirical Bernstein `DyadicLBInt` lower bounds (`0` neural surrogates in `E4RawKernel`, `0 B` `LGPL-3.0`), require **`0 / 100` false positives** across `100` synthetic nulls + quarantined `0.60σ` `WP25` muon $g-2$, lock OED badges to `ProspectivePreCommitted` splits, and require non-zero pre-ADC `ApparatusModel` analog systematic intervals alongside `244`-bit TRNG-gated dual-$P_{61}$ post-ADC MAC (`< 10^-30`).

### Fault Line 7: Stage 2 `.noeth` Surface Compiler & `wasm64` Host Freeze Horizon (`high`)
- **Side A (Early Review):** Re-evaluate `.noeth` surface compiler unlock immediately after Stage 1B (`Week 9`).
- **Side B (`contrarian`, `advocate`, `strategist`):** Enforce an H1 2027 freeze and require proving an embedded Lean 4 `.bdag` DSL insufficient before building a custom compiler/LSP.
- **Arbiter Ruling:** **Hard-Freeze Stage 2 at `0` LOC Through `2027-06-30` + Conjunctive Embedded-DSL Insufficiency & LLM-Parity Gate.** Even after `2027-06-30`, `.noeth` stays permanently dead unless (1) `CNL-20261214-15F6` Wave 3 completes, (2) `>= 3` concrete workloads prove an embedded Lean 4 macro/attribute `.bdag` DSL cannot express $\mathcal{R}_{\text{thermo}}$ / `QTT-Rep`, and (3) prototypes demonstrate `< 50 ms` p95 `wasm64` CoW hover at `10,000` modules + `>= 90%` `/theorem-solve` pass@8 parity vs. Lean 4 (`<= 1.25x` tokens) across `n >= 30` blind theorems.

### Runner-Up Steelman: Enhanced Path B / "Path C-Zero Quorum"
*(Clean-Slate **Path A** finished dead last at `0/7` because launching a `22–28`-week `.noeth` compiler and `13,133+`-file migration before measuring `G1`/`G2` forfeits trillion-token Lean 4/`Mathlib4` LLM priors and starves `CNL-20261214-15F6`.)*

The **strongest honest runner-up** is **Enhanced Path B / Path C-Zero without Mathlib4 `.bdag`**: land Stage 1A Pure-Lean/System/Forge backports, patch `nanoda_lib` `#94`–`#102` in `~150` Rust LOC, enforce `bwrap`-sandboxed `con-leche --verified` (`38.69 s` Win / `107.98 s` Linux on `22,304` decls) in CI, and skip building any Lean-to-`ConvCert` `.bdag` exporter or Verus-verified micro-kernel.

**Exact Deciding Reasons It Lost as Primary Path:**
1. **Fails Hardware Self-Hosting & `bv_decide` Closure:** `std`-dependent `nanoda_lib` (`8,816` LOC) and `con-leche` cannot compile `#![no_std]` onto `physproof-system` RV64GC silicon (`2,975` declarations), breaking the Stratified Wheeler–Landauer–Deutsch self-hosting fixed point and leaving `physproof-system`'s `8` compiler-trusted `bv_decide` sites unretired.
2. **Leaves `60.7%` of Live Browser Closures Bloated (`1.52–17.17 MiB` gz / `1.1–5.6 s`):** Patching `150` LOC in `nanoda_lib` still requires monolithic NDJSON cone replay and cannot deliver `.bdag` Plane-2 `(H_sig, H_cert)` signature-cut DAG sharding.
3. **Asymmetric Bounded Option Value:** Capping `G1-ALPHA` to a **14-day, `<= 15%`-burn unverified Rust spike** buys the full `#![no_std]` `.bdag`/`.edag` verification root while pre-arming this exact runner-up as the zero-regret fallback for Mathlib4 cones if `ConvCert` blows up.

---

## 5. Pre-Mortem, Kill Criteria & Hard Go/No-Go Gates

> [!WARNING]
> **Primary 6-Month Pre-Mortem ("The Shadow-Kernel Exporter & Verus Tar Pit"):** If Stage 1B attempts Verus proofs before benchmarking real Mathlib4 `ConvCert` exports—or lets the Lean-to-`.bdag` exporter grow unbounded heuristic conversion search to bridge Lean's non-transitive C++ `is_def_eq`—swarm bandwidth bleeds past `15%`, `.bdag` traces blow past Wasm budgets, and `CNL-20261214-15F6` physics campaigns stall. **Hard Defense:** `0` Verus LOC before `G1-ALPHA`, `<= 1,500`-LOC exporter search ceiling, and an automatic `2027-01-17` pivot trigger.

| Gate ID | Kind | Owner Seat | Deadline | Falsifiable Numeric Pass / Trigger Threshold | Mandatory Mitigation / Kill Action |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`G0-P0`** | `go_gate` | `auditor` (`physproof-live`) | `2026-12-22` (48h) | Patch `physproof-kernel/src/lib.rs:338-514` (`<= 150` LOC) closing `#94` hierarchical `Name` spoofing + `#95`–`#102`; `112/112` closures pass `con-leche --verified` and `7/7` exploit tests (`#17202`, `#94`–`#102`) fail-closed. | Block `standard_axioms_only` badges in `physproof-live` until green. |
| **`G0-CAP`** | `kill_criterion` | `operator` (Principal) | Weekly (`2026-12-20`+) | Noetheron/Autophysis exceeds **`15%`** weekly swarm hours, **`150` Colab CUs/wk**, creates **`> 0`** new top-level repos, or slips any `CNL-20261214-15F6` Wave 0–3 milestone **`> 7` days**. | Freeze Stage 1B immediately; ship Stage 1A backports only until physics velocity hits `100%`. |
| **`G1A`** | `go_gate` | `scientific` (`PhysProof` / `System`) | `2027-01-03` (Day 14) | `PhysicalConstants.lean` `UnitChart` split ($\det(M_U)\neq 0$, rank $\le 4$) compiles across `160` importers (`9/9` `RootGates.lean`); `E4DischargeCore.lean` enforces `CalAncestors` + `>3.0σ` `BranchedConstant` + `CC0-1.0` `ArbBall` (`0 B` `LGPL`); `244`-bit dual-$P_{61}$ MAC proved ($\le 1.88\times 10^{-37} d^2$, `0` `sorry`). | Roll back any PR regressing `TRUST.md` ratchets; block Stage 1B cutover until Stage 1A passes. |
| **`G1-ALPHA`** | `dissent_trigger` | `contrarian` (Kernel / Live) | **`2027-01-17`** (Day 28) | Unverified `#![no_std]` `Core-BDAG` (`<= 2,950` LOC, `0` physics/2LTT opcodes) + exporter breaches **`.bdag.zst > 2.5x`** matched `.ndjson.gz` (target `<= 2.0x`), **`> 1.50x` `con-leche`** (`> 58.0 s` Win / `> 162.0 s` Linux on `22,304` decls), **`> 1,500` LOC** exporter search, or misses `<= 500 KiB` / `< 200-250 ms` Wasm32 on `44` Plane-1 + `5` Plane-2 `(H_sig, H_cert)` Mathlib4 shards. | **Execute Path C-Zero Pivot:** Abort Verus & Mathlib4 `ConvCert`; keep patched `physproof-kernel` + `con-leche` CI for Mathlib4; restrict `#![no_std]` kernel (`<= 2,200` LOC) to Plane-1 `CIC_0` RV64 (`2,975` decls), LRAT (`8/8` `bv_decide`), and `Ext-EDAG`. |
| **`G2-CHART`** | `kill_criterion` | `scientific` (`physproof-forge`) | `2027-01-31` (Day 42) | Two-regime `G2-Chart` kills **`< 95%` (`< 38/40`)** planted dimensional mutants, admits **`> 0`** vacuous $\mathbf{d}=\mathbf{0}$ passes, lifts **`< 75%`** of `50` `Physics/*` files via 1-line `Coord(Natural)` headers, OR `Autophysis` yields **`> 0 / 100`** null false positives (`0.60σ` `WP25` control). | Permanently kill legacy raw-`ℝ` unit retrofits (new/E4 modules only; `0` forced AST rewrites); block `Autophysis` `E4` OED badge promotion on any null false positive. |
| **`G1-BETA`** | `go_gate` | `architect` (Kernel / System) | `2027-02-14` (Day 56) | `Core-BDAG` (`<= 2,950` LOC) + `Ext-EDAG` (`<= 450` LOC = **`<= 3,400` LOC**) passes Verus (`0` `assume`/`admit`, `0` floats, `0 B` `LGPL`), kills **`100%` of `>= 40` mutants** (`Cmos0` `17/17`), retires **`8/8` `bv_decide` sites**, ships `kernel.wasm <= 450 KiB` gz (`112/112` closures), and boots RV64 self-host. | Retain `#94`–`#102`-patched `physproof-kernel` in `physproof-live` and block `nanoda_lib` retirement until `100%` green. |
| **`G3-FREEZE`** | `premortem` | `advocate` / `strategist` | **`>= 2027-06-30`** | Any `.noeth` parser/LSP, `wasm64` CoW host, Pancake/MLIR compiler, or `+350`-LOC `Dim`/`R_thermo`/2LTT kernel work proposed before `2027-06-30`, or without `>= 3` embedded-Lean-DSL insufficiency proofs + `< 50 ms` hover (`10k` mods) + `>= 90%` `/theorem-solve` pass@8 parity (`<= 1.25x` tokens). | Keep Stage 2 permanently at **`0` LOC**; retain Lean 4 as permanent authoring frontend. |

---

## 6. Recommended Pilot & Execution Sequence

All work executes as atomic single-session `/goal` PRs across existing repositories (`0` new top-level repos; Lean builds offloaded strictly via `physproof-colab` under `bwrap --unshare-net` CI containment):

1. **Step 1 (Days 1–2, by `2026-12-22`) — `G0-P0` `physproof-live` Security Hotfix & CI Containment:**
   - Patch [lib.rs](https://github.com/mischa-thisness/physproof-live/blob/main/crates/physproof-kernel/src/lib.rs#L338-L514) and `nanoda_lib` dependency (`<= 150` LOC) to validate hierarchical `Name` components (`#94`) and close `#95`, `#96`, `#100`–`#102`; enforce `bwrap --unshare-net` around `lake` / Lean LSP CI (`InitAttr.lean:241` mitigation).
   - *Verify:* `cargo test` rejects `7/7` exploit fixtures; `112/112` closures in `proofs.json` pass `con-leche --verified`.
2. **Step 2 (Days 3–14, by `2027-01-03`) — `G1A` Pure-Lean Physics, `.edag` & Dual-$P_{61}$ Hardening:**
   - Refactor [PhysicalConstants.lean](../../PhysProof/Foundations/PhysicalConstants.lean) into `PhysQty d` vs. `Coord U d` ($\det(M_U)\neq 0$, rank $\le 4$ preserving $\alpha \approx 1/137.036$), updating [SchrodingerEquation.lean](../../PhysProof/Physics/Quantum/SchrodingerEquation.lean#L124-L128) and removing `3` dead imports.
   - Extend [E4DischargeCore.lean](../../PhysProof/Validation/RawData/E4DischargeCore.lean) with `CalAncestors` DAG disjointness (closing `4` `PriorRegime` circularities), `BranchedConstant` (`> 3.0σ`), `ProspectivePreCommitted` OED locks, explicit pre-ADC `ApparatusModel` intervals, and clean-room `CC0-1.0` `ArbBall`.
   - Compose `244`-bit TRNG-independent dual-$P_{61}$ MAC across [ItsCrypto.lean](https://github.com/mischa-thisness/physproof-system/blob/main/isa/PhysProofISA/ItsCrypto.lean), [P61Rv64Mac.lean](https://github.com/mischa-thisness/physproof-system/blob/main/os/PhysProofOS/P61Rv64Mac.lean), and [Mac61Tile.lean](https://github.com/mischa-thisness/physproof-system/blob/main/silicon/PhysProofSoC/Mac61Tile.lean).
3. **Step 3 (Days 15–28, by `2027-01-17`) — `G1-ALPHA` Unverified `#![no_std]` `Core-BDAG` & Plane-2 Pruning Spike (`0` Verus LOC):**
   - Extend `verified-metal` (`stage0-lrat-check` + `vm-pcbm-format`) into an unverified `#![no_std]` `Core-BDAG` crate (`<= 2,950` LOC, `0` physics/2LTT opcodes, transitive `LEAN_COMPAT` bit in `H_sig`) + Lean-`v4.37.0` exporter (`<= 1,500` LOC search) + `(H_sig, H_cert)` cone pruner behind `physproof-kernel`'s 3-function C ABI.
   - *Binding Revisit Checkpoint (`2027-01-17`):* Benchmark `2,975` `physproof-system` decls (`8/8` `bv_decide` retired), `44` Plane-1 closures (`<= 500 KiB` / `< 200 ms` Wasm32), `22,304` `NullG` decls (`<= 1.25x` `con-leche`), and `5` heaviest Mathlib4 closures (`<= 2.0x` matched `.ndjson.gz`; Plane-2 leaf shards `<= 500 KiB` / `< 250 ms`).
4. **Step 4 (Days 15–42, Parallel Off-Kernel in `physproof-forge`, by `2027-01-31`) — `G2-CHART` & `Autophysis` OED Pilot:**
   - Run two-regime `G2-Chart` shadow solver across `50` stratified `PhysProof/Physics/*` modules (1-line `Coord(UnitChart.Natural, [d])` headers, `0` AST constant-insertion rewrites) + `40` planted dimensional mutants (`>= 95%` kill, `0` $\mathbf{d}=\mathbf{0}$ passes).
   - Upgrade [ipm_boed_fp64.py](https://github.com/mischa-thisness/physproof-forge/blob/main/wave2/ipm_boed_fp64.py) with clean-room `CC0-1.0` `ArbBall` / Empirical Bernstein `DyadicLBInt` lower bounds; pass `0 / 100` null runs (`0.60σ` `WP25` control) and emit `>= 2` `.edag` OED certificates ($g_{\text{LB}}(x^*) > 0$).
5. **Step 5 (Days 29–56, by `2027-02-14`, Gated on `G1-ALPHA` Pass) — `G1-BETA` Verus Proofs, `Ext-EDAG` & Production Cutover:**
   - Add `Ext-EDAG` (`<= 450` LOC), discharge Verus proofs (`0` `assume`/`admit`) across `<= 3,400` total `#![no_std]` LOC, pass `>= 40` soundness/hardware mutants (`100%` kill), cut over `physproof-live` `kernel.wasm` (`<= 450 KiB` gz, retiring `nanoda_lib`), and boot bare-metal `riscv64gc` self-verification in `physproof-system`.
6. **Step 6 (Through `2027-06-30`+) — Enforce `G3-FREEZE` (`0` LOC on Stage 2) & Mandatory Revisit Trigger:**
   - **Primary Revisit Date:** **`2027-01-17`** (Day 28 `G1-ALPHA` Falsification Gate — unlock `G1-BETA` Verus proofs or execute pre-armed Path C-Zero fallback), followed by **`2027-02-14`** (Day 56 Stage 1 closure audit).
