# PhysProof Out-of-Band Metadata v2 — Locked Architectural Upgrade Blueprint (Hybrid 1C + Hybrid 2C)

> [!IMPORTANT]
> **Locked Decisions Integrated (Read-Only Design Complete):** Zero repository files were modified. This revision locks **Decision 1 (Hardened Hybrid 1C — Committed Content-Addressed `PhysProof/citation_lock.json`)** and **Decision 2 (Hardened Hybrid 2C — Zero `.lean` Validation Edits Pre-Gate + 7+1 Read-Only `BellTheorem.lean` E3 Pilot Control + 4-Conjunct Kernel E3 Predicate + 4-Pair Calibration Suite + Phase 1.5 Landauer Calibration)**, with every symbol, line number, and DOI verified directly against the live repositories.

---

## 1. Executive Verdict: Closing the Empirical Gap Without Violating Any Invariant

Auditing `PhysProof/PhysProof/Validation/` (`172` files) revealed a massive machine-checked empirical corpus that the initial draft prompt never surfaced:

| Existing Lean Artifact in `PhysProof/Validation/` | Live Verified Count | Current Export in `FormalizationManifest.lean` |
|---|---:|---|
| Typed `Measurement` structs (`experimentName`, `source`, `doi`, `year`, `value : ℚ`, `uncertainty : ℚ`, `dimension`) | **418** (**178** unique non-empty DOIs; **1** synthetic `10.0000/` demo DOI) | **0** exported |
| `TestablePrediction` instances (`Omnibus.validationRegistry`) | **258** | Count only (`258`), zero records |
| `RefutedBound` rival-theory falsifications (`Omnibus.refutationRegistry`) | **93** | Count only (`93`), zero records |
| Verified experimental bands (`Omnibus.bandRegistry`) | **62** | Count only (`62`), zero records |
| `EmpiricalDischarge` anti-degeneracy certificates (`lo`, `hi`, `refutable`, `notTheWindow`, `slackFactor`) | **23** | **0** exported |
| Direct `import PhysProof.<Theory>` links from `Validation/` | **147** across **85 / 172** files | **0** exported (**87** Validation files — incl. `LandauerTest`, `LandauerLadderTest`, `GlueballTest` — don't import their theory module; some imports like `LandauerLadderTest → MargolusLevitin` are unused!) |
| `Measurement` records with `doi := ""` / marked `CITATION DEFECT` | **83** empty DOI (**2** marked `CITATION DEFECT`, e.g., [InformationTheoryBenchmarksTest.lean](../../PhysProof/Validation/InformationTheoryBenchmarksTest.lean#L22)) | **0** audited |

---

## 2. Locked Governance Decisions (1C + 2C)

### Decision 1 — Citation Gate: Hardened Hybrid 1C (`PhysProof/citation_lock.json`, 100% Offline CI)
- **Single Committed Content-Addressed Lockfile:** `PhysProof/citation_lock.json` (plain `.json`, **never** `.lock`, co-located beside `references.bib` at the future monorepo root).
- **Unified Canonical Key Space across ALL 3 Citation Stores:**
  1. `PhysProof/references.bib`
  2. `PhysProof/PhysProof/Validation/TagRegistry.lean` (`add_to_lit_ref`)
  3. All **178** unique non-empty `Measurement.doi` literals in `PhysProof/PhysProof/Validation/**/*.lean`
  - Key normalization: `doi:<lowercase>`, `arxiv:<id>` (base ID + checked version), `manual:<bib_key>` (typed `manual_primary_source` exemptions for pre-DOI classics and hardware/ISA specs).
- **100% Offline CI (`npm run verify` & `sync-corpus`):** `<100 ms`, **zero network calls**. Verifies `source_sha256` freshness, semantic match status, `retracted == false`, and bans synthetic demo DOIs (`^10\.0000/`).
  - *Pilot policy:* Hard-fail on all dossier-referenced citations & touched `references.bib` entries; emit a structured warn/audit report on pre-existing untouched `Validation/` DOIs (escalating to regression hard-fail in Phase 2).
- **Authoring-Time Refresh (`scripts/verify_dossiers.py --refresh-citations`):** Stdlib-only `urllib` querying Crossref `/works/<doi>` + batched arXiv Atom API (`>= 3.2s` serial delay, zero `doi.org` HTML redirects), strictly incremental (`O(delta)`), with typed `manual_primary_source` exemptions.
- **Deferred to Phase 2 (Post-Monorepo Cutover):** OpenAlex / INSPIRE-HEP fallbacks and the weekly non-blocking GitHub Actions retraction/anti-forgery drift audit.

### Decision 2 — Pilot Empirical Scope: Hardened Hybrid 2C (Zero Validation `.lean` Edits Pre-Gate + 7+1 Read-Only `E3` Control + Phase 1.5 Landauer Calibration)
- **Stage 1 (Pre-Go/No-Go Pilot — 0 edits to `PhysProof/Validation/*.lean` or `Omnibus.lean`, `0.00` extra Colab CUs for validation edits):**
  - Document missing empirical upgrades on the pilot dossiers strictly as structured, auto-clearing `missing_omnibus_upgrade` objects.
  - **7+1 (8-File) Pilot Expansion:** Add [BellTheorem.lean](../../PhysProof/Physics/Quantum/BellTheorem.lean) as a read-only, already-connected **`E3` positive control** (linked via [BellTest.lean](../../PhysProof/Validation/ParticlePhysics/BellTest.lean#L152-L166) `hensen2015_chsh_long_chain` + [PauliCHSH.lean](../../PhysProof/Physics/Quantum/PauliCHSH.lean) `chsh_pauli_norm` + [CHSHLoopholeFreeTest.lean](../../PhysProof/Validation/ParticlePhysics/CHSHLoopholeFreeTest.lean), DOI `10.1038/nature15759` and Storz 2023 `10.1038/s41586-023-05885-0`), exercising **all 4 tiers (`E0..E3`)**, `PPLG` v2 `edge_kind=3`, `edge.wasm`, and emerald `E3` UI cards before Go/No-Go.
- **Kernel Engine 2A 4-Conjunct `E3` Predicate (NEVER File-Level `import`!):**
  A theory module `M` earns `E3` if and only if Engine 2A finds a witness triple `(valDecl, theoryDecl, measDecl)` satisfying all 4 conjuncts:
  1. **C1 — Non-Trivial Term-Level Coupling:** `valDecl` is a reportable `theorem` in `PhysProof.Validation.*` with at least one **atomic (non-`And`-splittable)** conclusion or proof term (excluding pure disjoint `And.intro pfTheory pfMeas` gluing) that transitively references BOTH a reportable declaration `theoryDecl` from `M` AND a `Measurement` constant `measDecl` registered in `Omnibus` (`validationRegistry` / `refutationRegistry` / `EmpiricalDischarge`).
  2. **C2 — Citation & Metrology Integrity:** `measDecl` has `doi ≠ ""`, does NOT match `^10\.0000/`, has `0 < uncertainty`, is not a hypothetical mutant or `CITATION DEFECT`, and resolves in `PhysProof/citation_lock.json` with `status == "verified"` and `retracted == false`.
  3. **C3 — Kernel Purity & Anti-Degeneracy:** Both `valDecl` and `theoryDecl` have `0 sorryAx`, `0 Lean.ofReduceBool` (`native_decide`), pass `AssertNotVacuous` / `ProbeDegenerate`, and carry no ungrounded placeholder axioms.
  4. **C4 — Epistemic Scope Ceiling:** Module `M` has ZERO `toy_model` or `statement_only` grades in `HeadlineScopeLedger.lean` and is NOT in `PermanentSorryRegistry.lean`.
- **Live-Verified 4-Pair E3 Calibration Suite (Hard Gate in `verify_dossiers.py`):**

| Pair | Theory Module ↔ Validation Witness | Expected `E3`? | Live-Verified Reason (Which Conjunct Decides) |
|---|---|---|---|
| **1 (True Positive)** | [BellTheorem.lean](../../PhysProof/Physics/Quantum/BellTheorem.lean) ↔ `BellTest.hensen2015_chsh_long_chain` (`hensen2015`, DOI `10.1038/nature15759`) | **PASS (`E3`)** | Single atomic inequality couples `LocalHiddenVariableModel.correlation` + `chsh_inequality` directly to `hensen2015.value - hensen2015.uncertainty`; verified DOI; pure kernel; non-`toy_model`. Passes **C1 ∧ C2 ∧ C3 ∧ C4**. |
| **2 (Unused-Import Trap)** | `MargolusLevitin.lean` ↔ [LandauerLadderTest.lean](../../PhysProof/Validation/LandauerLadderTest.lean#L4) | **REJECT (`!= E3` via this edge)** | Line 4 executes `import PhysProof.Foundations.InformationThermodynamics.MargolusLevitin`, yet **0 constants** from `MargolusLevitin` appear anywhere in the file! Fails **C1** (proves file-level `import` is unsound). |
| **3 (Synthetic-DOI Trap)** | [EmpiricalDischarge.lean](../../PhysProof/Validation/EmpiricalDischarge.lean#L72-L96) (`demoCertificate` + `demoMeasurement`) | **REJECT (`!= E3`)** | Valid `EmpiricalDischarge` struct, but `doi := "10.0000/physproof.empirical-discharge.demo"` triggers the `^10\.0000/` synthetic DOI ban. Fails **C2**. |
| **4 (Epistemic Scope Ceiling Trap)** | `Foundations/Awareness/PhysProof.lean` ↔ [AwarenessTest.lean](../../PhysProof/Validation/AwarenessTest.lean) **AND** [YangMillsMassGap.lean](../../PhysProof/Targets/YangMillsMassGap.lean) ↔ [GlueballTest.lean](../../PhysProof/Validation/ParticlePhysics/GlueballTest.lean) | **REJECT (`!= E3` FOREVER)** | `AwarenessTest` imports `Awareness.PhysProof` and carries real DOI `10.1147/rd.53.0183`, YET `Awareness.PhysProof` is graded `toy_model` in `HeadlineScopeLedger.lean` (fails **C4**). `YangMillsMassGap` is permanently capped below `E3` (**fails C1 & C4**): `toy_model` grade + neither quenched lattice Monte Carlo (Athenodorou & Teper 2020) nor the contested asymmetric candidate BESIII 2024 `X(2370)` (`+26/-94` MeV) discharges continuum 4D Yang–Mills. |

- **Stage 2 (Phase 1.5 — Mandatory Post-Go/No-Go & Post-Worktree/Monorepo Stabilization, Pre-Scale-Out to Dossiers 9–180):**
  - Execute ONE surgical `E2 → E3` Colab PR on `LandauerErasure.lean ↔ LandauerLadderTest.lean + Omnibus.lean`, live-verifying that `decl_sig_sha256` & `axiom_closure_sha256` stay **`FRESH`** while ONLY `empirical_links_sha256` trips **`STALE (EMPIRICAL)`**, and measuring actual Colab CU/module cost.
  - Batch remaining upgrades into 10–15-module Colab waves tracked via `validation_upgrade_queue.json`.

---

## 3. Eight Pre-Flight Technical Traps Caught & Resolved

| # | Bug / Blind Spot | Codebase Evidence | Resolved Design |
|---|---|---|---|
| **1** | `elab_ms` & `heartbeats` aren't stored in `.olean`s | [FormalizationManifest.lean](../../PhysProof/Util/FormalizationManifest.lean) vs. [colab_profiled_build.py](https://github.com/mischa-thisness/physproof-live/blob/main/scripts/colab_profiled_build.py#L311-L320) | Split Layer-2 into **Engine 2A** (`.olean` introspection) and **Engine 2B** (Colab profiler telemetry merged in `extract_physproof.py`). |
| **2** | Unmemoized `Expr` walk OOMs; no fast Lean stdlib SHA-256 | Shared proof DAGs across 45,953 decls | Memoized DAG traversal (`expr_dag_nodes`) + alpha-normalized (De Bruijn) canonical signatures hashed in Python into 3 orthogonal SHA-256 fingerprints (`decl_sig_sha256`, `axiom_closure_sha256`, `empirical_links_sha256`). |
| **3** | Naive `computable_decls / total_decls` misclassifies `Prop` theorems | Lean 4 `isNoncomputable` ignores `Prop` theorems | Two-axis constructivity (`data_computable_ratio` over non-`Prop` defs vs. `proof_constructive_ratio` over `Prop` theorems) + `finite_domain_ratio`. |
| **4** | `edge.wasm` `validate_pplg` doesn't bounds-check appended v2 tables | [crates/physproof-edge/src/lib.rs](https://github.com/mischa-thisness/physproof-live/blob/main/crates/physproof-edge/src/lib.rs#L106-L149) | Store 16B-aligned `ext_off` in header offset `28` (`version = 2`, 32 B header unchanged) and validate `ext_off + V*16 + E*4 <= len` in `edge.wasm`. |
| **5** | Missing BibTeX keys across pilot empirical & prior-work refs | Live scan of [references.bib](../../references.bib) | Harvest verified BibTeX keys + lock all 3 stores (`references.bib`, `TagRegistry.lean`, 178 `Validation/` DOIs) in `PhysProof/citation_lock.json`. |
| **6** | Type-interface deps conflated with proof-body deps | `ci.type ++ ci.value` in `Expr.getUsedConstants` | Split `type_uses` vs. `proof_uses`; pack `u8 type_uses_clamped` into the `u8 pad` slot of `PPLG` v2's `4 B` edge record (`+0 B` extra). |
| **7** | Built-in sharpness/counterexample guards & pure-kernel gems hidden | `LandauerErasure` (9 guards), `TuringComplete.hWfPC_unsatisfiable`, `YangMillsMassGap.constructive_yang_mills_existence_unbounded_action_yields_false` | Auto-extract `adversarial_guards` in Engine 2A + surface in `KERNEL TRUTH` zone and `epistemic_audit`. |
| **8** | `HonestGaps.vagueness_ontological_gap` has syntactically witnessable type | [HonestGaps.lean](../../PhysProof/Foundations/Metatheory/HonestGaps.lean#L28-L32) (`⟨e.measured, rfl⟩`) | Flag via `ProbeDegenerate` as a statement-tightening note while `PermanentSorryRegistry` guarantees the `sorry` is never discharged. |

---

## 4. Zero-Extra-Byte `PPLG` v2 Layout & 11-Lens `#graph` v2

Keeping **`+0 B` on `/physproof.bin` (`PPL3`)**, `<20 ms` cold boot, and exact `16 B/node` + `4 B/edge` `PPLG` v2 extensions:

```text
PPLG v2 Header (32 B, unchanged size):
  [0..4]  "PPLG"   [4..8]  version = 2
  [8..12] V        [12..16] E
  [16..20] A       [20..24] nodes_off (32)
  [24..28] edges_off
  [28..32] ext_off (16B-aligned offset to v2 tables; 0 in v1; bounds-checked in edge.wasm)

Per-Node v2 Extension (16 B):
  +0   u8   constructive_pct      (0..100 data-computable %; 255 = Prop-only module)
  +1   u8   axiom_mask            (b0:propext b1:choice b2:quot b3:ofReduceBool b4:sorryAx b5:custom b6:vendored b7:classical_prop)
  +2   u8   scope_empirical_pack  (b0..3 = scope_grade 0..8; b4..5 = empirical_tier E0..E3; b6 = has_refutation; b7 = citation_defect)
  +3   u8   bridge_prov_flags     (b0..2 = B0..B3; b3 = B3_verified; b4 = articulation; b5 = third_party_spdx; b6 = has_adversarial_guards; b7 = has_deep_dossier)
  +4   u32  elab_ms               (Engine 2B profiler)
  +8   u32  expr_dag_nodes        (Engine 2A memoized DAG count)
  +12  u16  nanoda_kb             (transitive closure KiB est.)
  +14  u16  pagerank_q16          (Q0.16 PageRank)

Per-Edge v2 Extension (4 B):
  +0   u16  const_uses            (total cross-module constant invocations)
  +2   u8   edge_kind             (0=IMPORT_THIN, 1=IMPORT_HEAVY, 2=TYPE_INTERFACE, 3=EMPIRICAL_VALIDATES, 4=BRIDGE_VERIFIED, 5=BRIDGE_CANDIDATE, 6=EMPIRICAL_CANDIDATE)
  +3   u8   type_uses_clamped     (0..255 constant invocations inside ci.type)
```

---

## 5. Deep-Researched Ground-Truth Previews for All 7+1 (8) Stratified Pilot Modules

| # | Pilot Module | Bridge (`B`) | Empirical (`E`) | Key Verified Literature, Parity, Guards & Empirical Benchmarks |
|---|---|---|---|---|
| **1** | [LandauerErasure.lean](../../PhysProof/Foundations/InformationThermodynamics/LandauerErasure.lean) | **`B3` (`verified`)** → `pp_landauer_counter` (`CSR 0xBC0`) | **`E2`** *(Phase 1.5 calibration target → `E3`)* | Landauer (1961) → Reeb & Wolf *NJP* 16, 103011 (2014, `10.1088/1367-2630/16/10/103011`); `first_in_lean4`; **9** pure-kernel sharpness guards; Omnibus: Bérut 2012, Jun 2014 (`junLandauerDischarge`), Hong 2016, Gaudenzi 2018; `missing_omnibus_upgrade`: Dago *PRL* 2021 (`10.1103/PhysRevLett.126.170601`, 1% precision at 100 ms) + Yan *PRL* 2018 (`10.1103/PhysRevLett.120.210601`) + formal import link. |
| **2** | [BusyBeaver.lean](../../PhysProof/Foundations/AlgorithmicInfo/BusyBeaver.lean) | **`B2b` (`candidate`)** → `LeanOS.Stage3Isa` / `SocCore` $2^B$ horizon | **`E1`** (`exhaustive_computation`) | Radó (1962) → Aaronson (2020) → `bbchallenge` Coq-BB5 (`arXiv:2509.12337`: $S(5)=47,176,870$, $\Sigma(5)=4,098$, 181.3M TMs); Cubitt–Pérez-García–Wolf (*Nature* 2015); `Nat.Partrec.Code` vs TM delta; `two_bit_counter_tight` guard; `UltimateLaptopTest` ceiling. |
| **3** | [TuringComplete.lean](../../PhysProof/Foundations/ItFromBit/TuringComplete.lean) | **`B2a` (`candidate`)** → `LeanOS.Rv64Isa` / `FirmwareRefinement` | **`E0`** (`formal_compiler_simulation`) | Minsky (1961), Shepherdson–Sturgis (1963), Müller (1993), Carneiro (`arXiv:2403.14064`); Coq `coq-library-undecidability` (Forster & Larchey-Wendling; Forster–Kunze–Wuttke 2020) & Isabelle AFP `Universal_Turing_Machine`; **bounded** (`≤ 256` instrs & `UInt8` trace cap); `hWfPC_unsatisfiable` guard. |
| **4** | [SourceCoding.lean](../../PhysProof/Foundations/InformationTheory/SourceCoding.lean) | **`B1` (`candidate`)**, NOT `B2a` (`noncomputable Real.logb`) | **`E2`** (`InformationTheoryBenchmarksTest`) | Shannon (1948, `10.1002/j.1538-7305.1948.tb01338.x`), Kraft (1949), McMillan (1956), Cover & Thomas §5.3–5.6; Coq `infotheo` (Affeldt) & Isabelle AFP `Huffman` parity; rANS (Duda 2014) & Polyanskiy–Poor–Verdú (2010) finite-blocklength dispersion; flags real `CITATION DEFECT` at `InformationTheoryBenchmarksTest.lean:22`. |
| **5** | [YangMillsMassGap.lean](../../PhysProof/Targets/YangMillsMassGap.lean) | **`B0` (`none`)** *(Neg. Control #1)* | **`E2` (PERMANENT CEILING — NEVER `E3`)** | `HeadlineScopeLedger` **`toy_model`** grade; pure-kernel guard `constructive_yang_mills_existence_unbounded_action_yields_false`; Omnibus (`GlueballTest`): Chen *PRD* 2006 (`10.1103/PhysRevD.73.014516`), Bali *PRD* 2000; Literature: Athenodorou & Teper *JHEP* 2020 (`10.1007/JHEP11(2020)172`, $m_{0^{++}}/\sqrt{\sigma}=3.405\pm 0.021$), contested asymmetric candidate BESIII *PRL* 2024 `X(2370)` (`10.1103/PhysRevLett.132.181901`, `+26/-94` MeV). Explicitly refuses `E3` forever. |
| **6** | [TomitaFundamental.lean](../../PhysProof/Analysis/ModularTheory/TomitaFundamental.lean) | **`B0` (`none`)** *(Neg. Control #2)* | **`E1`** (`indirect_downstream: true`) | `Apache-2.0` port of `openai/math@adc7f124` (`LICENSES/third-party-manifest.json`); Tomita (1967) → Takesaki (1970) → Van Daele *JFA* 1978 (exact variational `modularEnergy` + `polarCutoff` engine) → Bisognano–Wichmann (1975/1976) → Witten *RMP* 2018; absent from Mathlib4/Coq/Isabelle AFP; indirect analog test: Joshi et al. *Nature* 2023 (`10.1038/s41586-023-06768-0`, 51-ion modular Hamiltonian tomography). |
| **7** | [HonestGaps.lean](../../PhysProof/Foundations/Metatheory/HonestGaps.lean) | **`B0` (`none`)** *(Perm-Sorry Control)* | **`E0`** (`none`) | Locked in [PermanentSorryRegistry.lean](../../PhysProof/Validation/PermanentSorryRegistry.lean#L16); Hume (1739), Kripke (1982), Williamson (1994); `ProbeDegenerate` notes `vagueness_ontological_gap` has syntactically witnessable type (`⟨e.measured, rfl⟩`) — recommends statement-tightening, never discharging `sorry`. |
| **8** | [BellTheorem.lean](../../PhysProof/Physics/Quantum/BellTheorem.lean) | **`B0` (`none`)** | **`E3` (`kernel_discharged`, READ-ONLY POSITIVE CONTROL)** | Bell (1964) → CHSH (1969) → Tsirelson (1980); Isabelle AFP `TsirelsonBound` (Echenim–Mhalla–Mori) parity; **already kernel-coupled** via `BellTest.hensen2015_chsh_long_chain` (DOI `10.1038/nature15759`, $S=2.42\pm 0.20$), `AspectBellTest` (`10.1103/PhysRevLett.49.1804`), `GiustinaBellTest` (`10.1103/PhysRevLett.115.250401`), `ShalmBellTest` (`10.1103/PhysRevLett.115.250402`), and `CHSHLoopholeFreeTest` Storz *Nature* 2023 (`10.1038/s41586-023-05885-0`, $S=2.0747\pm 0.0033$, superconducting) + `PauliCHSH.chsh_pauli_norm`. Exercises `E3`, `edge_kind=3`, and emerald `E3` UI at zero `.lean` edits! |

