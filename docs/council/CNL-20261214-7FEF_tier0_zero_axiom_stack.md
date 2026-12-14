# Executive Council Decision Record: Stratified Pure-CIC (`CIC_0`) Zero-Axiom Micro-Kernel Architecture ("Bit from Electron -> It from Bit")

> **Session:** `CNL-20261214-7FEF` · **Date:** `2026-12-13` · **Verdict:** `APPROVE_WITH_GATES` (`94%` · Consensus `7/7`) · **Door:** `hybrid` · **Revisit:** `2027-01-10` (Interim Gate G1 Check: `2026-12-18`)

---

## 1. Bottom-Line Ruling & Door Classification

### Decisive Ruling (`APPROVE_WITH_GATES`)
The Executive Council **approves with hard verification gates** a **Stratified Pure-CIC (`CIC_0`) Zero-Axiom Micro-Kernel Architecture** across `PhysProof`, `physproof-system`, `physproof-forge`, and `physproof-live`, establishing a monotone 3-tier epistemic lattice (`zero_axiom` `<` `kernel_pure` `<` `frontier`):

1. **Q1 — Blast-Radius Isolation (Zero Retrofit of `BitVec`/`String` Closures):** Carve out DAG-isolated, `import Init`-only **Plane-Z (`zero_axiom` / `CIC_0`) Micro-Kernels** over `Bool`, `Nat`, `Int`, and `Fin n`, bridged one-way upward into **Tier-1 `kernel_pure`** (`{propext, Classical.choice, Quot.sound}`). **Hard-reject** any in-place retrofit of `physproof-system`'s 33 `BitVec`/`String`/`omega` `.ndjson.gz` closures (`322` theorems) — proven mathematically impossible in Lean v4.36.0 without breaking pinned theorem statement signatures because `BitVec.instAndOp`, `BitVec.getLsbD`, and `String.instLinearOrderPackage` embed standard axioms and `String.Internal.append` directly inside the statement `type_cone`.
2. **Gate-0 Verifier Hardening (Intensional `CIC_0`, Not Naive `axioms.is_empty()`):** Define `zero_axiom` identically across Lean (`assert_zero_axioms`, `@[phys_tier zero_axiom]`), Python (`ndjson_pin.py`, `ndjson_signature_gate.py`), and Rust Wasm (`physproof-live/crates/physproof-kernel/src/lib.rs`) as **`ok && target_found && target_is_proof && axioms.is_empty() && quots == 0 && opaques == 0`** over the target theorem's transitive DAG cone (`0` `sorryAx`, `0` `Lean.ofReduceBool`), fixing the `lib.rs:185-186` parse-error loophole and adding `@[env_linter]` `tierZeroHygiene` to ban Lean v4.36.0's hidden `Fin`/`Int` `BEq` (`==`) and multi-column overlapping `match` traps.
3. **Q2 — Expanded Phase-1 `CIC_0` Sweep (`9 -> 18` Live Closures) + Two-Profile Browser Wasm UX:** Immediately strip residual axioms/quots/opaques from **`DuffingCert.duffing_cert_tree_ok`** (`CertTree.lean:146,153`), **`MicroKernel.hensen2015_e4_certificate`** (`18`-lemma `Init` cut-set, shrinking `928 -> ~710` decls), **all `6` symbolic `Symplectic.KernelClosures` theorems** (replacing `grind`/`omega` with `Int` ring helpers, shrinking `1,474–2,717 -> <250` decls), and **`TheoryCerts.Mvw2Pilot`** (`Contract.lean:52` `Int` `==` fix). Split Observatory Wasm verification into `mobile_instant` (`<= 250 ms`, `<= 64 MiB` RAM; default 1-click verify) vs. `desktop_heavy_audit` (gating 592-cell `duffing_cert_tree_ok`, which consumes `~1.13 GiB / ~18 s` WHNF even at `0` axioms).
4. **Q3 — Explosion-Proof, Anti-Laundering Experimental Validation (`EmpiricalKernel0` + `EmpiricalBridge`):** Forbid global measurement `axiom`s (`False`-explosion hazard under 5-sigma inter-experiment discordance). Build `PhysProof.Validation.ZeroAxiom.EmpiricalKernel0` (`CIC_0`) using **inhabited** `EmpiricalRecord` + `CalibrationContract` value witnesses over cross-multiplied integer intervals (`ConsistentQ` + constructive tension proofs `DisjointQ a b = true -> ¬ ExistsCommonValueQ a b`). Leave `Measurement.lean` and the ~90 `Omnibus` Mathlib files untouched; admit a test into `EmpiricalKernel0` **if and only if** paired with a proved Tier-1 `EmpiricalBridge.lean` theorem certifying `DataParity` (`rfl` against `Omnibus`) and **`TheoryEnclosure` (`pred.theoreticalBound ⊆ thBox.toSetR`)** — preventing offline calculator laundering of transcendental bounds ($\pi, \ln 2, 2\sqrt{2}$).
5. **Q4 — Layer-0/1 CMOS Formalization (Option C Stratified Hybrid `PhysProofSoC.Cmos0` + `6` Mutants + `SOC-014`):** Formalize `L0` terminal-relative `Nat`-millivolt static discipline (`0 <= V_OL < V_IL < V_IH < V_OH <= V_DD`, `NM_L, NM_H > 0`, weak-rail threshold drop `V_DD - V_tn < V_OH`, finite fanout dividers, zero DC shoot-through) -> `L0.5` 4-valued contention/metastability switch lattice (`{Low0, High1, MetaX, ShortConflict}`, proved sound w.r.t. `L0`) -> `L1` restoring gates (`INV`, `NAND2`, `NOR2`, `MUX2`) + dual-phase master-slave `DFF` (explicit integer `t_setup`/`t_hold` phase contract) + discrete nodal switching energy -> `L2` `Fin n`-indexed `RtlCore0` lowering of **`SOC-001` (`pp_vault_gate`)**, **`SOC-002` (`pp_pmp_lock_byte`)**, **`SOC-009` (`pp_custom0_dec`)**, and **`SOC-004` (`LandauerTile` bit-slice)**, bridged to `PhysProofSoC.RtlIr` and `LandauerTile`, tested against **6 mandatory killed hardware mutants**, and graded honestly as **`SOC-014`** while keeping Yosys synthesis (`SOC-007`) and continuous SPICE PDEs / RC delay / lithography / EM-DPA (`SOC-008` `physicalTcb`) explicitly separated.

```mermaid
flowchart TD
  subgraph PlaneC["Tier-2 / Plane-C: Continuum & Frontier (PhysProof Mathlib)"]
    OMNI["Omnibus (262 Continuum Tests, Set R)"]
    CONT["Quantum / Operator / GR / QED Continuum Theorems"]
  end

  subgraph Plane1["Tier-1 / Plane-1: kernel_pure ({propext, Classical.choice, Quot.sound})"]
    EBRIDGE["EmpiricalBridge.lean (DataParity + TheoryEnclosure in Set R)"]
    RTL["PhysProofSoC.RtlIr & SocCore (33 BitVec/String Closures, Frozen)"]
    LAND["PhysProofSoC.LandauerTile (bitErasures <= bitToggles)"]
    CBRIDGE["CmosBridge.lean (Fin n Bool <-> BitVec 128 + Thermal Scale)"]
  end

  subgraph PlaneZ["Tier-0 / Plane-Z: zero_axiom Pure CIC_0 (axioms=[], quots=0, opaques=0)"]
    EMP0["EmpiricalKernel0 (Inhabited CalibrationContract + DisjointQ Tension)"]
    CERT0["18 Live CIC_0 Flagship Certs (Hensen E4, Duffing, Symplectic, TheoryCerts)"]
    L2["Cmos0 L2: Fin-Indexed RtlCore0 (SOC-001, SOC-002, SOC-009, SOC-004 Slice)"]
    L1["Cmos0 L1: Restoring INV/NAND2/NOR2/MUX2 + Dual-Phase Master-Slave DFF"]
    L05["Cmos0 L0.5: 4-Valued Switch Lattice (Low0, High1, MetaX, ShortConflict)"]
    L0["Cmos0 L0: Terminal-Relative mV Static Discipline (V_DD - V_tn < V_OH)"]
  end

  subgraph TCB["Explicit Non-Kernel Boundaries (SiliconScopeLedger)"]
    SOC007["SOC-007: Yosys SAT Netlist Equivalence"]
    SOC008["SOC-008: Physical Silicon TCB (SPICE PDEs, RC Delay, Litho, EM/DPA)"]
  end

  L0 -->|"Soundness Abstraction"| L05
  L05 -->|"Topology & Kleene Fixpoint"| L1
  L1 -->|"Structural Lowering + 6 Killed Mutants"| L2
  L2 -->|"One-Way Refinement"| CBRIDGE
  CBRIDGE --> RTL
  CBRIDGE --> LAND
  EMP0 -->|"One-Way Enclosure Lift"| EBRIDGE
  EBRIDGE --> OMNI
  OMNI --> CONT
  L0 -.->|"Graded as SOC-014; Excludes"| SOC007
  L0 -.->|"Graded as SOC-014; Excludes"| SOC008
```

### Door Classification: `hybrid`
- **Type-2 Reversible Surface:** Plane-Z internal helpers (`ZeroAxiomKit.lean`), local proof replacements in `MicroKernel.lean`, `CertTree.lean`, `KernelClosures.lean`, and `Contract.lean`, and additive `Cmos0` / `EmpiricalKernel0` modules are strictly isolated from existing Tier-1 proofs and can be halted or refactored at Gates G1/G2 with zero blast radius on the 23,000+ `PhysProof` theorems or 33 `physproof-system` closures.
- **Type-1 High-Switching-Cost Surface:** Public cryptographic trust-tier semantics (`@[phys_tier zero_axiom]`, `VerifyReport.zero_axioms` ABI in `kernel.wasm`, `ndjson_pin.py` schemas, `SiliconScopeLedger` `SOC-014`, and public `TRUST.md` claims on `https://physproof.thisness.us/`) form an external epistemic contract. Publishing a leaky `zero_axioms` badge that later admits `Declar::Quot`, `Declar::Opaque`, or calculator-laundered rational bounds would inflict irreversible reputational damage — mandating Gate G0 before any UI badge ships.

---

## 2. Seat Scorecard & R1 -> R2 Belief-Update Table

| Seat | Role | R1 Stance (Conf.) | R2 Stance (Conf.) | Δ | Key R1 -> R2 Belief Update Driven by Tie-Breaker & Cross-Exam |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **First-Principles Architect** (`architect`) | Core | `APPROVE_WITH_GATES` (88%) | `APPROVE_WITH_GATES` (93%) | `+5%` | Upgraded `collectAxioms` gate to full 6-conjunct `CIC_0`; adopted `TheoryEnclosure` anti-laundering bridge; integrated `18`-lemma `MicroKernel` cut-set (`-22%` decl shrinkage) and Lean 4.36 `Fin`/`Int` `==` + multi-column `match` bans. |
| **Pragmatic Operator** (`operator`) | Core | `APPROVE_WITH_GATES` (91%) | `APPROVE_WITH_GATES` (95%) | `+4%` | **Major R2 Concession on Q4 & Gate-0:** Abandoned flat Option-A CMOS and naive `axioms.is_empty()` after Tie-Breaker §1.D proved Option-C lowers 64-bit `SOC-001` in `295` decls (`~8–25 ms` Wasm); held firm against rewriting 90 `Omnibus` Mathlib files. |
| **Red-Team Contrarian** (`contrarian`) | Core | `APPROVE_WITH_GATES` (88%) | `APPROVE_WITH_GATES` (94%) | `+6%` | Adopted `lib.rs:185` parse-error fix and `ZeroAxiomKit` linters after Tie-Breaker §1.D uncovered `Fin`/`Int` `BEq` (`LinearOrderPackage`) and wildcard `match` traps; added 6 symbolic `KernelClosures` + `Mvw2Pilot` to Phase-1 `CIC_0` sweep. |
| **Epistemic & Evidence Auditor** (`auditor`) | Core | `APPROVE_WITH_GATES` (88%) | `APPROVE_WITH_GATES` (93%) | `+5%` | Vindicated on `KernelClosures` `grind`/`omega` taint (`quots=4`, `opaques>0`); retired 4-bit width fear after 64-bit `SOC-001` verified at `295` decls; added `TheoryEnclosure` bridge and desktop opt-in gate for `1.13 GiB` `duffing_cert_tree_ok`. |
| **Principal & Human Advocate** (`advocate`) | Core | `APPROVE_WITH_GATES` (88%) | `APPROVE_WITH_GATES` (94%) | `+6%` | Adopted `CIC_0` + `TheoryEnclosure` anti-laundering gates; demanded line-level `@[env_linter]` diagnostics for `Fin`/`Int` `==` and multi-column `match` traps plus `mobile_instant` vs `desktop_heavy_audit` UX split to prevent mobile tab OOMs. |
| **Formal & Scientific Auditor** (`scientific`) | Specialist | `APPROVE_WITH_GATES` (91%) | `APPROVE_WITH_GATES` (95%) | `+4%` | Adopted `contrarian`'s Tier-1 `ℝ`-enclosure firewall for transcendental predictions; locked 4-valued `{Low0, High1, MetaX, ShortConflict}` contention lattice + 6 hardware mutants + `18`-closure Phase-1 `CIC_0` target list. |
| **Second-Order Strategist** (`strategist`) | Specialist | `APPROVE_WITH_GATES` (88%) | `APPROVE_WITH_GATES` (94%) | `+6%` | Integrated `type_cone` impossibility proof for `BitVec`/`String`, `ZeroAxiomKit` lint rules, `TheoryEnclosure` anti-laundering bridge, and `<64 MiB` mobile Wasm budget guard. |

---

## 3. Evidence Base & Unresolved Unknowns

### Verified Ground Truth (Read-Only Source, NDJSON DAG, `nanoda_lib 0.4.33` Wasm & `Lean v4.36.0` Probes)
1. **`BitVec` & `String` Type-Cone Impossibility (Q1 Settled Mathematically):** In Lean v4.36.0 `Init`, `BitVec.instAndOp` (`&&&`) and `BitVec.instComplement` (`~~~`) depend on `[propext, Quot.sound]`; `BitVec.getLsbD` depends on `[propext]`; and `BitVec.instLinearOrderPackage` / `String.instLinearOrderPackage` (`==` in `RtlIr.evalWires`) depend on `[propext, Classical.choice, Quot.sound]` + `Declar::Opaque` `String.Internal.append`. All 33 `physproof-system` `.ndjson.gz` closures carry all 3 axioms + `quots = 4` (+ `String.Internal.append` in `32/33`) **inside their pinned statement `type_cone`**.
2. **All `9` Existing `0`-Axiom Live Closures Already Pass Full `CIC_0`:** Live `nanoda_lib 0.4.33` (`physproof-live/public/kernel.wasm`) confirms `axioms = []`, `quots = 0`, `opaques = 0` across all 9 live zero-axiom closures (`146` to `409` decls, `21.9–90.2 KiB` gz, `8.3–62.5 ms` warm 1T Wasm).
3. **Exact Phase-1 `CIC_0` Cut-Sets (`+9` Closures):**
   - `MicroKernel.hensen2015_e4_certificate` (`928` decls, `410.28 KiB` gz, `quots = 0`, `opaques = 0`): `0` project `def`s and `0` `WellFounded`/`brecOn` helpers touch `propext`. Exactly **`18` `Init` Nat/Int lemmas** form the boundary cut-set (`11` `Nat`: `add_mul`, `add_sub_cancel'`, `div_add_mod`, `div_mul_le_self`, `lt_of_sub_pos`, `mul_assoc`, `mul_pow`, `pow_add`, `pow_mul`, `pow_two`, `sub_add_cancel`; `7` `Int`: `add_assoc`, `add_comm`, `mul_add`, `mul_one`, `ofNat_le`, `ofNat_lt`, `zero_add`). Severing those 18 edges prunes `242` `Init` + `propext` nodes (`928 -> ~706–716` decls, **~22% shrinkage**) with byte-identical `kernel_statement_and_type_cone_sha256`.
   - `DuffingCert.duffing_cert_tree_ok` (`522` decls, `129.91 KiB` gz, `quots = 0`, `opaques = 0`): All 16 shards (`shard00_ok..shard15_ok`) are already `CIC_0`; `propext` enters 100% via `simp [checkCertTree, Bool.and_eq_true, and_assoc]` at `CertTree.lean:146,153` (`17` tainted nodes). Note: 592-cell `decide` WHNF still requires `~1.13 GiB` RAM / `~18 s` on desktop Wasm32.
   - `Symplectic.KernelClosures` (`6` symbolic theorems): Carry 3 axioms + `quots = 4` + `2` opaques (`grind`, `2,696–2,717` decls) or 2 axioms + `quots = 4` + `1` opaque (`omega`, `1,474` decls), but their statement cones are pure `CIC_0` `Int` polynomials — shrinking **15x–30x** (`<250` decls) with ~10 `Int` ring helpers.
   - `TheoryCerts.Mvw2Pilot` (`1,910` decls): Tainted by `su3Rep == 3` (`Int` `BEq.beq`) at `Contract.lean:52`; drops directly to `CIC_0` when replaced by structural `Int` equality.
4. **Verifier & Compiler Traps Verified in Primary Code:**
   - `physproof-live/crates/physproof-kernel/src/lib.rs:185-186` returns `axioms: vec![], standard_axioms_only: true` on `parse_export_file` failure (`ok: false`), scans file-wide `declars` (`lib.rs:217-257`), and allows `Declar::Definition` targets (`target_is_proof == false` at `lib.rs:243-250`).
   - `PhysProof/Util/AssertPureKernel.lean:11` calls `Lean.collectAxioms`, which ignores `ConstantInfo.quotInfo` (`Quot.lift`) and `ConstantInfo.opaqueInfo` (`String.Internal.append`).
   - In Lean v4.36.0 `Init`, `a == b` (`BEq.beq`) on `Fin n` or `Int` resolves through `instLinearOrderPackage`, injecting **all 3 standard axioms**; overlapping multi-column `match` wildcards emit equation-compiler overlap proofs using **`[propext]`** (whereas nested single-scrutinee constructor `match` compiles to pure `casesOn` with `0` axioms).
5. **In-Memory Lean v4.36.0 Option-C CMOS Prototype (`SOC-001` `pp_vault_gate`):** `RtlCore0 n -> Val3/Val4 MOSFET Switch -> SKY130 Nat-mV StaticDiscipline` universal refinement + 70-wire / 64-bit `SOC-001` vault gate + hardware failure mutants elaborates in Lean v4.36.0 at **`axioms = []`, `quots = 0`, `opaques = 0`** in **`175` decls** (general lowering) and **`295` decls** (64-bit `SOC-001`), calibrating to **`~33–65 KiB` `.ndjson.gz` and `~8–25 ms` 1T `kernel.wasm`** (`~20x–50x` smaller and faster than `3,066`-decl / `1,576.6 KiB` / `463.1 ms` `BitVec` `soc_vault_gate.ndjson.gz`).

### Unresolved Unknowns (Gated by Pilots)
1. **Sequential Master-Slave `DFF` + `SOC-002` (`pp_pmp_lock_byte`) Wasm Scaling:** The `295`-decl prototype verified combinational 64-bit `SOC-001`; exact declaration count and 1T `kernel.wasm` WHNF latency once cyclic dual-phase master-slave `DFF` setup/hold (`MetaX` propagation) and fanout dividers are composed across `SOC-002` remain bounded estimates until Stage-2 Gate G2 (`Kill Criterion K1` armed at `1,000` decls / `250 KiB` gz / `300 ms` Wasm).
2. **Per-Test `TheoryEnclosure` Proof Cost on Transcendental `Omnibus` Bounds:** How many of the 262 `Omnibus` continuum predictions beyond the initial 20 exact/rational flagship benchmarks admit `<= 5`-line `norm_num` / interval enclosure proofs in `EmpiricalBridge.lean` (`Dissent Trigger D1`).
3. **Lean v4.37+ Upstream `Init` Equation-Compiler Stability:** Whether future Lean toolchain releases alter `Nat`/`Int`/`Fin` recursor generation (mitigated by keeping `ZeroAxiomKit.lean <= 200` LOC and running `tierZeroHygiene` + `assert_zero_axioms` in CI).

---

## 4. Fault Lines & Explicit Rulings (Plus Runner-Up Steelman)

> [!IMPORTANT]
> Zero positions were averaged. Every architectural disagreement was resolved explicitly by mathematical impossibility, primary source inspection, or calibrated kernel benchmarks.

### Fault Line 1 (`CRITICAL` · Resolved): Q1 — In-Place 33-Closure `BitVec`/`String` Retrofit vs. Stratified `CIC_0` Micro-Kernels
- **Side A (`7/7` All Seats):** Isolate `import Init` Plane-Z (`CIC_0`) Micro-Kernels over `Bool`/`Nat`/`Int`/`Fin n` and bridge them one-way into Tier-1 `kernel_pure`; freeze all 33 `physproof-system` `BitVec`/`String` closures at `kernel_pure`.
- **Side B (`0/7` Purist Retrofit Alternative):** Retrofit `physproof-system`'s 33 `.ndjson.gz` closures (`322` theorems) in-place to `axioms = []`.
- **Arbiter Ruling:** **Mandate Side A.** Tie-Breaker §2 proved Side B is mathematically impossible in Lean v4.36.0 without altering pinned theorem statement types (`headline_signature_pins.json`) and maintaining a brittle fork of `Init.Data.BitVec`.

### Fault Line 2 (`CRITICAL` · Resolved): Gate-0 Verifier Contract — Naive `axioms.is_empty()` vs. Target-Cone Pure-CIC (`CIC_0`) + Footgun Lints
- **Side A (`contrarian`, `scientific`, `strategist`, `auditor`, `architect`, `advocate`; `operator` conceded in R2):** Enforce `ok && target_found && target_is_proof && axioms.is_empty() && quots == 0 && opaques == 0` over the target's transitive DAG cone across Lean, Python, and Rust Wasm, plus compile-time linters banning `Fin`/`Int` `==` and overlapping multi-column `match`.
- **Side B (`operator` R1):** Check `axioms.is_empty()` (`collectAxioms`) and rely on plain `import Init` recursion over `Fin n`/`Int`.
- **Arbiter Ruling:** **Mandate Side A (`CIC_0` + `tierZeroHygiene` `@[env_linter]`).** Naive `axioms.is_empty()` fails open on `lib.rs:185-186` parse errors, `Declar::Definition` non-proofs, `Quot.lift` reductions, and `String.Internal.append` opaques, while unlinted `Fin`/`Int` `==` silently injects all 3 standard axioms.

### Fault Line 3 (`HIGH` · Resolved): Q4 — Flat Option-A Voltage Intervals vs. Option-C Stratified Hybrid CMOS (`Cmos0`)
- **Side A (`architect`, `contrarian`, `auditor`, `advocate`, `scientific`, `strategist`; `operator` conceded in R2):** Option-C Stratified Hybrid: `L0` terminal-relative `mV` static discipline (`V_DD - V_tn < V_OH`) -> `L0.5` 4-valued contention/metastability switch lattice `{Low0, High1, MetaX, ShortConflict}` -> `L1` restoring cells + dual-phase master-slave `DFF` + nodal switching energy -> `L2` `Fin n`-indexed `RtlCore0` slice (`SOC-001`, `SOC-002`, `SOC-009`, `SOC-004` bit-slice) + `6` killed hardware mutants + `SOC-014` ledger scope.
- **Side B (`operator` R1; standalone Option-B `{0,1,X}` rejected `7/7`):** Flat Option-A millivolt bands directly to `RtlCore0` without `L0.5` switch abstraction.
- **Arbiter Ruling:** **Mandate Side A (Option C with `SwitchLattice4` and 6 killed mutants, strictly excluding 64x64 multiplier arrays).** `L0.5` both prevents exponential voltage-divider path blowup (`295` decls / `~8–25 ms` Wasm on 64-bit `SOC-001`) and provides the monotone lattice fixpoint required to evaluate cyclic cross-coupled feedback in a master-slave CMOS `DFF` (`SOC-002`).

### Fault Line 4 (`HIGH` · Contested `4` vs `3` in R2 -> Ruled by Chair): Q3 — Immediate 262-Test `Omnibus` Refactor vs. Untouched `Omnibus` + Anti-Laundering `TheoryEnclosure` Admission Gate
- **Side A (`architect`, `auditor`, `advocate`, `strategist`):** Refactor or mirror all 262 `Omnibus` measurement records into a single-source `Init` integer table immediately so the entire empirical corpus enters Tier-0 with zero dual-table drift.
- **Side B (`operator`, `scientific`, reinforced by `contrarian`'s anti-laundering constraint):** Leave `Measurement.lean` and all ~90 `Omnibus` Mathlib files untouched; admit a test into Tier-0 `EmpiricalKernel0` **only** when accompanied by an inhabited `CalibrationContract` witness AND a proved Tier-1 `EmpiricalBridge.lean` theorem certifying `DataParity` (`rfl` against `Omnibus`) + `TheoryEnclosure` (`pred.theoreticalBound ⊆ thBox.toSetR`), starting with Hensen E4 + `>= 20` exact/rational/bounded flagship benchmarks + `>= 2` 5-sigma tension witnesses (`Planck` vs `SH0ES` $H_0$, proton radius).
- **Arbiter Ruling:** **Rule for Side B's Untouched-`Omnibus` + Mandatory `TheoryEnclosure` Gate, resolving Side A's drift concern via compile-time `DataParity` (`rfl`) theorems in `EmpiricalBridge.lean`.** While experimental `Measurement` values in `Omnibus` are rational, theoretical predictions (`TestablePrediction.theoreticalBound : Set ℝ`) across ~90 domain files frequently contain continuum transcendentals ($\pi, \ln 2, \sqrt{2}$, QED integrals). Forcing all 262 tests into Tier-0 upfront either launders unverified external script approximations into hardcoded Tier-0 boxes (violating `TRUST.md`) or stalls Stage 3 on ~100 manual transcendental Taylor proofs on Colab. Compile-time `DataParity` guarantees zero numerical drift without touching a single existing `Omnibus` file, while `Dissent Trigger D1` governs batch expansion once per-test bridge cost is measured.

### Fault Line 5 (`MEDIUM` · Resolved): Q2 & Browser UX — Expanded 18-Closure Phase-1 Sweep & `duffing_cert_tree_ok` `1.13 GiB` WHNF Gating
- **Side A (`7/7` in R2):** Expand Phase 1 to all `9` zero-axiom-eligible live `PhysProof` closures (`duffing_cert_tree_ok`, `hensen2015_e4_certificate`, `6` symbolic `KernelClosures`, and `TheoryCerts.Mvw2Pilot` -> `18` live `CIC_0` closures total) and split Observatory Wasm UX into `mobile_instant` (`<= 250 ms`, `<= 64 MiB` RAM) vs `desktop_heavy_audit` (opt-in confirmation for `1.13 GiB / 18 s` `duffing_cert_tree_ok`).
- **Side B (R1 baseline):** Strip only `duffing_cert_tree_ok` + `hensen2015_e4_certificate` under a flat `<200 ms` browser auto-run assumption.
- **Arbiter Ruling:** **Mandate Side A.**

### Runner-Up Steelman & Exact Deciding Reason It Lost
- **Strongest Rejected Alternative (`operator` R1 Minimalist Flat-Option-A + Unbridged Sidecar Shortcut):** Skip intermediate `L0.5` switch lattices (`Cmos0` evaluates flat `Nat`-millivolt intervals with `Band.forbidden` directly), gate Tier-0 via `axioms.is_empty()`, and ship a standalone 20-constant integer measurement sidecar without Tier-1 `Set ℝ` enclosure bridges. *Honest Steelman:* Every extra abstraction layer (`L0 -> L0.5 -> L1 -> L2`) and cross-plane bridge theorem normally multiplies maintenance drag for a single Principal; keeping Tier-0 to flat evaluators and `axioms.is_empty()` promised 80% of the Observatory demonstration value in under 4 weeks with minimal new surface area.
- **Exact Deciding Reasons It Lost:** Falsified on three independent empirical fronts during verification and R2 cross-examination: (1) **Inversion of the bloat hypothesis + sequential `DFF` failure** — Tie-Breaker §1.D proved Option-C's `L0.5` switch abstraction *shrinks* 64-bit `SOC-001` to `295` decls (`~8–25 ms` Wasm) by factoring millivolt inequalities once per primitive cell, whereas flat Option-A intervals hit path blowup across fanout and cannot evaluate cyclic feedback inside a master-slave CMOS `DFF` (`SOC-002`); (2) **Verifier unsoundness** — `lib.rs:185-186,226-264` proved `axioms.is_empty()` falsely green-lights parse errors, non-proof `Definition` targets, `Declar::Quot` reductions, and `String.Internal.append` opaques; and (3) **Calculator laundering** — without Tier-1 `TheoryEnclosure` (`pred.theoreticalBound ⊆ thBox.toSetR`), rational boxes in a standalone sidecar smuggle unproved external script approximations of continuum bounds ($\pi, \ln 2, 2\sqrt{2}$) into Tier-0.

---

## 5. Pre-Mortem, Kill Criteria & Hard Go/No-Go Gates

| ID | Kind | Owner Seat | Falsifiable Trigger / Gate Condition | Mandatory Action / Mitigation |
| :--- | :---: | :---: | :--- | :--- |
| **G0** | `go_gate` | `scientific` / `contrarian` | **Target-Cone `CIC_0` Verifier & Linter Integrity:** `lib.rs`, `assert_zero_axioms`, `@[phys_tier zero_axiom]`, and `ndjson_pin.py` enforce `ok && target_found && target_is_proof && axioms == [] && quots == 0 && opaques == 0` (`0 sorryAx`, `0 ofReduceBool`) and fail closed on 5 negative unit tests (parse error, `Definition` target, `Quot.lift`-only closure, `String.Internal.append` opaque, and `Fin`/`Int` `==` or overlapping multi-column `match`). | Hard blocker before merging any Phase-1 certificate change or exposing the Observatory `TIER-0 · ZERO AXIOMS` badge. |
| **G1** | `go_gate` | `operator` / `advocate` | **Phase-1 18-Closure `CIC_0` Pilot (5-Day Timebox):** `duffing_cert_tree_ok`, `hensen2015_e4_certificate` (`18`-lemma cut-set), `6` symbolic `KernelClosures`, and `Mvw2Pilot` reach `CIC_0` (`18/18` live closures) with `0` `kernel_statement_and_type_cone_sha256` drift, `ZeroAxiomKit.lean <= 200` LOC, and `17/17` `mobile_instant` closures `<= 250 ms` & `<= 64 MiB` in 1T `nanoda_lib 0.4.33` Wasm. | Do not start Stage-2 CMOS (`Cmos0`) or Stage-3 `EmpiricalKernel0` until Gate G1 passes clean on Colab + live `kernel.wasm`. |
| **G2** | `go_gate` | `architect` / `auditor` | **Phase-2 CMOS `SOC-001` + `SOC-002` + `DFF` & 6-Mutant Audit:** Option-C `Cmos0` (`L0` terminal-relative `mV` with `V_DD - V_tn < V_OH` -> `L0.5` `SwitchLattice4` -> `L1` cells + dual-phase master-slave `DFF` -> `L2` `RtlCore0` `SOC-001` & `SOC-002`) verifies at `CIC_0`, `<= 250 KiB` gz, `<= 300 ms` / `<= 64 MiB` 1T Wasm, kills `6/6` hardware mutants, and passes blind 3-mode `/lean-audit`. | Required before Stage-4 `SOC-004`/`SOC-009` lowering or publishing `SOC-014` to `SiliconScopeLedger.lean` and `physproof.thisness.us`. |
| **P1** | `premortem` | `contrarian` / `scientific` | **Epistemic Overclaim or Calculator Laundering:** Lumped static-discipline CMOS (`SOC-014`) is misinterpreted as continuous SPICE/analog physics, or unproved floating-point script bounds for transcendental predictions ($\pi, \ln 2, 2\sqrt{2}$) enter `EmpiricalKernel0`. | Require compile-time `EmpiricalBridge.lean` `TheoryEnclosure` (`pred.theoreticalBound ⊆ thBox.toSetR`) + `DataParity` on every Tier-0 empirical test; keep `SOC-007` (Yosys) and `SOC-008` (SPICE PDEs, RC delay, litho, EM/DPA = `physicalTcb`) explicit in `SiliconScopeLedger` and UI badges. |
| **P2** | `premortem` | `advocate` / `strategist` | **Authoring Drudgery or Mobile Browser OOM:** Silent Lean 4.36 `Init` axiom leaks stall daily proof velocity, or mobile visitors trigger `1.13 GiB` WHNF reduction on `duffing_cert_tree_ok` and crash mobile tabs. | Ship line-exact `@[env_linter]` `tierZeroHygiene` diagnostics in Stage 0, and enforce `wasm_profile: "desktop_heavy_audit"` confirmation modal on `>64 MiB` WHNF closures while defaulting 1-click verify to `<70 ms` leaf witnesses. |
| **K1** | `kill_criterion` | `architect` / `auditor` | **Sequential CMOS WHNF / Closure Blowup:** Adding cyclic master-slave `DFF` setup/hold (`MetaX` propagation) and fanout bounds to `SOC-002` (`pp_pmp_lock_byte`) pushes any `Cmos0` `CIC_0` closure past `1,000` decls, `250 KiB` `.ndjson.gz`, or `300 ms` / `64 MiB` 1T `kernel.wasm` without `Lean.ofReduceBool`. | **Immediate PIVOT:** Freeze `Cmos0` at standalone `L0/L1` standard cells + combinational `SOC-001` (`295` decls), keeping sequential multi-bit `SOC-002`/`SOC-004` RTL proofs in Tier-1 `kernel_pure`. |
| **K2** | `kill_criterion` | `operator` / `advocate` | **Excessive `Init`-Replacement Boilerplate:** Maintaining `CIC_0` requires `>300` LOC of manual `Init` arithmetic/recursor replacements per micro-kernel OR `>2` unlinted equation-compiler axiom leaks per `100` LOC persist after `ZeroAxiomKit` + `tierZeroHygiene`. | **Immediate FREEZE:** Confine Tier-0 strictly to the 18 Stage-1 flagship math/control/raw-data certificates and cancel multi-repo CMOS/Omnibus Tier-0 expansion. |
| **D1** | `dissent_trigger` | `architect` / `operator` | **`Omnibus` Scaling Benchmark After First 10 Bridges:** Measure average LOC of `TheoryEnclosure` proofs in `EmpiricalBridge.lean` across the first 10 Stage-3 `Omnibus` tests. | If `<= 5` LOC/test (via reusable Tier-1 `norm_num`/interval helpers, `0` edits to domain files), unlock batch enrollment of all remaining algebraic/rational-bounded `Omnibus` tests (`~180+`); if `>25` LOC/test, cap Stage 3 strictly at `20` flagship benchmarks + Hensen E4 + `2` tension witnesses. |

---

## 6. Concrete Execution Sequence & Revisit Trigger

1. **Stage 0 — 4-Repo `CIC_0` Verifier, Pinning & Linter Hardening (Days 1–2 · Gate G0):**
   - **`physproof-live`:** Patch `crates/physproof-kernel/src/lib.rs` so `parse_export_file` error returns set `standard_axioms_only: false, zero_axioms: false`; add target-cone `VerifyReport.zero_axioms` (`ok && target_found && target_is_proof && axioms.is_empty() && quots == 0 && opaques == 0`); add 5 negative Rust tests; rebuild `kernel.wasm`; add `wasm_profile` (`mobile_instant` vs `desktop_heavy_audit`) and **`TIER-0 · ZERO AXIOMS (PURE CIC)`** Observatory badge.
   - **`physproof-forge` & `physproof-system`:** Add `--tier zero_axiom` (`allowed_axioms = frozenset()`, `max_quots = 0`, `max_opaques = 0`, `require_target_is_proof = True`) to `guards/ndjson_pin.py`, `scripts/ndjson_signature_gate.py`, and `scripts/export_proofs.py`.
   - **`PhysProof`:** Extend `PhysProof.Tag.Tier` (`PhysProof/Util/PhysTagAttribute.lean:40`) to `.zeroAxiom | .kernelPure | .frontier`; add transitive DAG-cone `assert_zero_axioms` (`PhysProof/Util/AssertPureKernel.lean`) checking `axiomInfo`, `quotInfo`, and `opaqueInfo`; create `PhysProof/Util/ZeroAxiomKit.lean` (`<= 200` LOC); and register `@[env_linter]` `tierZeroHygiene` in `PhysProof/Linter.lean` / `RootGates.lean` banning `Fin`/`Int` `BEq.beq` and overlapping multi-column `match` in `@[phys_tier zero_axiom]` declarations.
2. **Stage 1 — 18-Closure Flagship `CIC_0` Sweep (Days 3–5 · Gate G1 Pilot):**
   - Replace `simp` at `PhysProof/Targets/NeuralControl/KernelReplay/CertTree.lean:146,153` (`duffing_cert_tree_ok`, tagged `desktop_heavy_audit`).
   - Replace the `18`-lemma `Init` Nat/Int cut-set in `PhysProof/Validation/RawData/MicroKernel.lean` (`hensen2015_e4_certificate` -> `~710` decls, byte-identical statement-cone SHA-256).
   - Replace `grind`/`omega` in `PhysProof/Physics/Classical/Symplectic/KernelClosures.lean:35-173` (`6` symbolic closures -> `<250` decls each) and `Int` `==` in `PhysProof/Targets/TheoryCerts/Contract.lean:52` (`Mvw2Pilot`).
   - Build via `physproof-colab`, verify `18/18` live closures pass `CIC_0` in `nanoda_lib 0.4.33` (`17/17` mobile witnesses `<= 250 ms` & `<= 64 MiB`), and pass `/lean-audit`. **Evaluate Gate G1 on `2026-12-18`.**
3. **Stage 2 — Option-C `PhysProofSoC.Cmos0` Pilot & 6 Hardware Mutants (Week 2 · Gate G2):**
   - Author `physproof-system/silicon/PhysProofSoC/Cmos0.lean` and `CmosMutants0.lean` (`import Init`, `CIC_0`): SKY130 `ProcessCornerSpec` (`0 <= V_OL < V_IL < V_IH < V_OH <= V_DD`, `NM_L, NM_H > 0`), terminal-relative MOSFET L0 (`V_DD - V_tn < V_OH`), `SwitchLattice4` (`{Low0, High1, MetaX, ShortConflict}`) L0.5 + L0 soundness proof, restoring `INV`/`NAND2`/`NOR2`/`MUX2` + dual-phase master-slave `DFF` (`t_setup`/`t_hold`) L1, and `Fin n`-indexed `RtlCore0` L2 lowering of 64-bit `SOC-001` (`pp_vault_gate`) and `SOC-002` (`pp_pmp_lock_byte`).
   - Verify `6/6` killed mutants (swapped PMOS/NMOS rail-drop, missing pull-up high-Z, crowbar short, collapsed noise margin, metastable `(V_IL, V_IH)` forgery, `DFF` setup/hold/clock-overlap race), export `.ndjson.gz` closures (`<= 250 KiB`, `<= 300 ms` / `<= 64 MiB` 1T Wasm), prove Tier-1 `CmosBridge.lean` equivalence to `PhysProofSoC.RtlIr.evalExpr`, and pass blind 3-mode `/lean-audit`. **Evaluate Gate G2 & Kill Criterion K1.**
4. **Stage 3 — `EmpiricalKernel0`, Tension Certificates & `TheoryEnclosure` Bridge (Week 3):**
   - Author `PhysProof/Validation/ZeroAxiom/EmpiricalKernel0.lean` (`CIC_0`) with inhabited `EmpiricalRecord` + `CalibrationContract` witnesses (Hensen 2015 E4 + `>= 20` flagship `Omnibus` benchmarks) and `>= 2` constructive 5-sigma discordance theorems (`HubblePlanckTest` vs `HubbleShoesTest` $H_0$, muonic-hydrogen proton radius) proving `DisjointQ a b = true -> ¬ ExistsCommonValueQ a b` with zero `False` explosion.
   - Author `PhysProof/Validation/ZeroAxiom/EmpiricalBridge.lean` (`kernel_pure`, zero edits to existing `Omnibus` files) proving `DataParity` + `TheoryEnclosure` (`pred.theoreticalBound ⊆ thBox.toSetR`) + `SoundnessLift` to `Measurement.consistentWith`. **Evaluate Dissent Trigger D1 after 10 bridges.**
5. **Stage 4 — Thermodynamic Coupling, `SOC-014` Ledger Closure & Live Spine Publication (Week 4):**
   - Extend `Cmos0` + `CmosBridge` to `SOC-009` (`pp_custom0_dec` zeroize gate) and `SOC-004` (`LandauerTile` bit-slice proving `bitErasures * E_Landauer <= E_cmos_switching` under `2 * E_Landauer <= C_unit * V_DD^2`).
   - Add `SOC-014` to `PhysProofSoC/SiliconScopeLedger.lean` (`v01Ledger.length = 14`, explicitly preserving `SOC-007` Yosys and `SOC-008` `physicalTcb`), pass `check_lean_hygiene.py` (`0` violations), update `TRUST.md` and `CHANGELOG.md` across all 4 repos, and ship the unified **"Electron -> Gate -> RTL -> Kernel -> Lab" (`CIC_0`)** verification chain on `https://physproof.thisness.us/#verify`.

### Scheduled Revisit Trigger
- **Formal Council Revisit Date:** **`2027-01-10`** (28 days post-ruling), or immediately upon triggering **Kill Criterion K1**, **Kill Criterion K2**, or **Dissent Trigger D1** at Stage-1 (`2026-12-18`) / Stage-2 pilot sign-off.
