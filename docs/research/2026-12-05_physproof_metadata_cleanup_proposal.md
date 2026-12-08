# PhysProof Metadata Cleanup, `formalization.yaml` Overhaul & Ecosystem Alignment — Counter-Proposal

**Top-line summary:** Across all 1,376 project `.lean` files (`799,375` lines), comments and legacy v1 CMS front matter consume **248,935 lines (31.1%)** alongside **15,722 lines of stray `#check`, `#print axioms`, and redundant `set_option` noise**, while `physproof-live` reads only a narrow legacy slice and ignores `formalization.yaml`, `HeadlineScopeLedger.lean`, and `Omnibus.lean` completely. This counter-proposal replaces ~250,000+ lines of in-file prose and CMS bloat with **ultra-minimal pure-Lean files (1-line `/-!` summary only)** backed by a **compiler-driven 2-tier metadata stack** (`formalization.yaml` v0.4 + `env-manifest.json` + `references.bib` + Lean registries) aligned across `PhysProof`, `physproof-live`, `lean-os`, and `physproof-soc`.

> [!IMPORTANT]
> **Read-only audit verified clean:** Zero files have been modified in any repository (`cleanup_lean_metadata` worktree verified `git status` clean at `0aea464d`). Every count below was reconciled against primary files on disk by an independent red-team verifier (`@verifier`).

---

## Locked Design Decisions (`/grill-me` Interview)

| # | Decision Branch | Locked Choice |
|---|---|---|
| 1 | **CMS & Exhibition Boundary** | Strip **100%** of v1 CMS blocks (`@dashboard`, `PLAIN` + 448 `<svg>`s, `NARRATIVE`, `REFERENCES`, `@experiment`, `TRUST`, `MOVED`); retire `PLAIN` explainers and `phase`/`difficulty` completely from both `PhysProof` and `physproof-live`. |
| 2 | **Canonical `.lean` Header** | Ultra-minimal **1-line `/-!` title + summary** per file (backfilling 135/136 files missing `/-!` for 100% site coverage; zero `## Main results`/`## References` sections). Preserve Apache-2.0 strictly on the **109** legally required third-party/SPDX files; strip contradictory Apache-2.0 boilerplate from all **250** purely in-house files so root `CC0-1.0` `LICENSE` governs. |
| 3 | **In-Body Cleanup Depth** | Strip all non-proof body bloat: stray `#check` (11,277) & `#print axioms` (3,563) outside gate/test files, redundant `set_option` (882), ASCII banners (1,029), mid-file `/-!` essays (477 >10 L), dead commented proofs, retired-axiom autopsies, `-- SORRY STATUS:` banners, and 374 dead `PhysProof-early` links. |
| 4 | **`/--` Docstrings & `--` Comments** | Strip **100%** of `/--` declaration docstrings (119,363 L) and non-essential `--` proof narration (21,323 L), preserving strictly compiler-semantic `/--` docstrings attached to `#guard_msgs` and metaprogramming self-tests. |
| 5 | **`formalization.yaml` Architecture** | Compiler-driven **2-tier manifest**: crisp strictly `v0.4`-valid `formalization.yaml` (~250–300 L, auto-synced + CI-validated, mirrored in `lean-os` & `physproof-soc`) + full compiler-generated `env-manifest.json` in `physproof-live`/R2. |
| 6 | **Citations & Cross-Repo Links** | Central root `references.bib` (`doc-gen4`-native) + pseudonymous `CITATION.cff` + fixed `TagRegistry.lean` `LitWork` + unified theory↔OS↔silicon cross-links driven by `SiliconScopeLedger.lean` + `formalization.yaml` (eliminating 3 hardcoded maps in `physproof-live`). |
| 7 | **Non-Proof Repo Tidying** | **All 5 tracks approved:** (A) P0 `NOTICE.md` legal compliance & stray non-Lean file cleanup; (B) 3 SEC-7 + vendored-axiom + stale-doc bug fixes; (C) `PhysProof.lean` & `lakefile.toml` refactor; (D) anti-bloat hygiene & R2 deploy gates; (E) module restructuring (`QuantumInfoBridge` ×3, 2 zero-decl shims, 67 `Targets/Grid*` files). |
| 8 | **Execution Mode** | Deliver this counter-proposal and pause for explicit sign-off before editing any of the 4 repositories. |

---

## 1. Full-Corpus Diagnosis (All 1,376 Project `.lean` Files)

### 1.1 Reconciled Line Budget (`PhysProof` vs. `vendor/lean-quantuminfo/`)

Every line of the 1,376 project files (`PhysProof.lean` + 1,375 `PhysProof/**/*.lean`) and the 53 vendored MIT files (`vendor/lean-quantuminfo/`) was classified with a nesting-aware Lean 4 lexer:

| Category | `PhysProof` (1,376 files) | % of Repo | `vendor/` (53 files, control) | Action Under Locked Plan |
|---|---:|---:|---:|---|
| **Total lines** | **799,375** | **100.00%** | 23,256 | Target ~540K L (**~255K L removed, ~32% reduction**) |
| Executable Lean code | 488,082 | 61.06% | 17,156 (73.8%) | Keep proof code; strip ~15.7K L stray `#check`/`#print axioms`/`set_option` |
| **All comments & docstrings** | **248,935** | **31.14%** | 3,499 (15.1%) | Strip ~247K L; keep ~1,376 1-line `/-!` + ~109 legal headers + `#guard_msgs` |
| ↳ `/--` declaration docstrings | 119,363 | 14.93% | — | Strip 100% except `#guard_msgs` expected-output docstrings |
| ↳ `/- ... -/` plain blocks | 66,046 | 8.26% | — | Strip 57,758 L v1 CMS + 3,584 L pre-import essays + 1,036 L dead body blocks; keep 109 legal notices |
| ↳ `/-! ... -/` module docstrings | 42,203 | 5.28% | — | Replace with exactly one 1-line `/-! ... -/` per file (1,376 lines total) |
| ↳ `--` comment-only lines | 21,323 | 2.67% | — | Strip proof narration, ASCII banners, session logs, `-- SORRY STATUS:` |
| Blank lines (outside comments) | 62,358 | 7.80% | 2,601 (11.2%) | Normalize excess blank lines after stripping |

**Front-matter bloat distribution (bimodal):** Pre-first-declaration comments consume **90,968 lines (11.38%)** — median **33 L**, p75 **110 L**, p90 **161 L**, p99 **269 L**, max **739 L** ([VericodingTest.lean](../../PhysProof/Validation/VericodingTest.lean), 708 lines before its first `import`). `Foundations/` (23,689 FM L) and `Validation/` (22,578 FM L, median **144.5 FM L/file**) hold **50.9%** of all front-matter bloat. **237 files (17.2%)** are >50% comments (worst non-barrel: [LatticeLimit.lean](../../PhysProof/Physics/QFT/Constructive/LatticeLimit.lean) at **88.6%** comments).

### 1.2 Exact Inventory of Legacy v1 CMS Bloat (57,758 Lines)

| Legacy Block | Total Blocks | Unique Files | Nested Inside `@dashboard` | Exclusive Lines | Read by `physproof-live` Today? |
|---|---:|---:|---:|---:|---|
| `/- @dashboard ... -/` | **691** | **681** | — | **23,385** *(26,157 incl. nested)* | Only 4 keys (`desc`, `label`, `phase`, `difficulty`); ~20 keys & 12,699 L `---` prose ignored |
| `/- NARRATIVE ... -/` | **426** | **426** | 0 | **10,959** | **No** (0 consumers anywhere) |
| `/- PLAIN ... -/` | **602** | **602** | **40** *(758 L)* | **10,221** *(incl. 448 `<svg>` = 5,779 L)* | Prose/`confidence`/`breaks` only (**all 448 `<svg>` blocks discarded!**) |
| `/- REFERENCES ... -/` | **337** | **337** | 0 | **7,745** *(1,529 inline entries)* | **No** (0 consumers anywhere) |
| `/- @experiment ... -/` | **92** | **92** | **39** *(2,014 L)* | **5,239** *(376 entries)* | **No** (0 consumers anywhere) |
| `/- TRUST ... -/` | **9** | **9** | 0 | **195** | **No** |
| `/- MOVED ... -/` | **2** | **1** | 0 | **14** | **No** ([PVMIntegration.lean](../../PhysProof/Analysis/UnboundedOperator/PVMIntegration.lean#L5072)) |

### 1.3 Verified Factual Contradictions & Hidden Traps in Existing Comments

Cleaning out static commentary is not just aesthetic — stale hand-authored front matter actively contradicts the live Lean kernel:

1. **False `integrity: 100` badges (25 files):** Files stamped `integrity: 100, findings: 0, contagion: 0` contain real proof `sorry`s (13 files), custom `axiom`s (8 files), or `native_decide` (4 files in `Foundations/ItFromBit/GapCorrectness*.lean`).
2. **Stale punishing `integrity: 0–90` badges on clean files (20 blocks / 19 files):** Now-clean, sorry-free, axiom-free modules (`HilbertSchmidt.lean`, `PerronFrobenius.lean`, `EpsteinGlaser.lean`, `YangMills2D.lean`) are still stamped `integrity: 0` from March 2026.
3. **Severely stale `PhysProof/Linter.lean` headers:** All 4 header blocks ([Linter.lean](../../PhysProof/Linter.lean#L13-L109)) claim *"Three compile-time linters"* with `sorryInDef` and `barePropField` *"disabled"* / *"currently never fires"*, while the file defines **6 `@[env_linter]` linters** and `PhysProof.lean` enforces **8 root linters** (`7` zero-error + `1` `#guard_msgs`-pinned `unusedPhysicsHyp`).
4. **79 accidentally nested block comments (40 files):** A historical injection pass inserted `39` `/- @experiment` and `40` `/- PLAIN` blocks *inside* `/- @dashboard ... -/` after `---` (compiling only because Lean 4 supports nested block comments). Naive regex stripping would corrupt all 40 files.
5. **6 EOF-appended header blocks & 4 multi-`@dashboard` files:** `BorelGradeCalculus.lean`, `BorelGradeUnbounded.lean`, `CauchyInterlacing.lean`, `SturmCount.lean`, `BorelSpectralSupport.lean`, and `CalculusIdentification.lean` have `@dashboard`/`PLAIN` appended at EOF; `WightmanAxioms.lean` has **7** `@dashboard` blocks.
6. **767+ dead `PhysProof-early` references:** Comments across 169+ files cite deleted directories/files (`META/` ×247, `.sorry-db` ×195, `docs/` ×175, `Papers/` ×109, `scripts/` ×97, `make <target>` ×32, `.refuted-axioms.json` ×17).
7. **Privacy & PII sweep (100% CLEAN):** Zero personal identifiers, personal emails, local home paths, private IPs, machine hostnames, secrets, CRLF endings, or UTF-8 BOMs across all 1,454 files. Stripping headers also cleanly removes inconsistent `Authors: Claude Code (claude-opus-5-5[1m])` / `GPT-6-Astra` / `-- RC2 approved by the maintainer` internal workflow chatter.

---

## 2. Ecosystem Audit & Counter-Proposal (`physproof-live`, `lean-os`, `physproof-soc`)

### 2.1 Empirical Consumer Map

| Surface | Live Coupling to `PhysProof`? | Current `.lean` Parser / Header Convention | Verified Finding |
|---|---|---|---|
| **`physproof-live`** (`https://physproof.thisness.us/`) | **YES — Sole live consumer** | [extract_physproof.py](https://github.com/mischa-thisness/physproof-live/blob/main/scripts/extract_physproof.py) parses `@dashboard` (4 keys), `PLAIN` (prose/`confidence`/`breaks`, discards `<svg>`), `/-!` fallback, raw `PERM_GAP_RE`, and [TagRegistry.lean](../../PhysProof/Validation/TagRegistry.lean). Reads **0** `/--` docstrings and **0** `formalization.yaml`. | **CRITICAL CI GAP:** [ci.yml](https://github.com/mischa-thisness/physproof-live/blob/main/.github/workflows/ci.yml#L62-L98) (`sync-corpus`) uploads `_fresh/*` straight to production R2 on every `PhysProof/main` push **without running `npm run verify`**. Hard test gates in [wasm_and_worker.test.mjs](https://github.com/mischa-thisness/physproof-live/blob/main/tests/wasm_and_worker.test.mjs) assert `plain_count >= 500` (`L592`), `phase: 10 > 0` (`L94-95`), `tags.length >= 50` (`L565`), `pp-0001 == 1` (`L75`). |
| **`physproof-site`** (Swiss Monograph) | **NO — Frozen archive** | Frozen on `PhysProof-early` (`2026-11-19`, `d720cf6f`). | Zero CI/build impact; only static outbound GitHub `#L` anchors in `ExplorerApp.tsx:644`. |
| **`lean-os`** (`#riscv`, `v0.4.0`) | **Peer repo** (0 Lake dep on `PhysProof`) | 13 `.lean` files: clean Mathlib style (`import`s → crisp `/-!` → pure code), 0 CMS bloat, 0 `formalization.yaml`. Emits `lean-os.json` via CI. | Best-in-class file readability; lacks `formalization.yaml` and explicit back-links to `PhysProof` theory modules. |
| **`physproof-soc`** ("the silicon", `#soc`, `v0.1.2`) | **Soft string refs** (6 `PhysProof.*` modules) | 14 `.lean` files: clean Mathlib style, 0 CMS bloat, 0 `formalization.yaml`. **Gold-standard pattern:** `SiliconScopeLedger.lean` → `lake exe emit_soc` → `soc.json` (zero drift!). | Cross-links to `PhysProof` are fragmented across 3 mismatched hardcoded maps: `app.js` (**13**), `soc_ui.js` (**9**), and `soc_loop.py` (**6**). |

### 2.2 Target Zero-Drift Metadata Architecture

```mermaid
flowchart LR
  subgraph PP["PhysProof (Pure Lean Repo)"]
    LEAN["1,376 .lean files\n(1-line /-! + pure Lean;\nApache-2.0 on 109 3P files only)"]
    REG["Compile-Time Lean Registries\nTagRegistry / HeadlineScopeLedger /\nOmnibus / PermanentSorryRegistry /\nFormalizationManifest"]
    YAML["formalization.yaml (v0.4)\n~250-300 L, CI check-jsonschema"]
    BIB["references.bib + CITATION.cff\n+ complete NOTICE.md"]
  end

  subgraph SIB["Sibling Lean Repos"]
    LOS["lean-os\nformalization.yaml +\nlean-os.json"]
    SOC["physproof-soc\nformalization.yaml +\nSiliconScopeLedger -> soc.json"]
  end

  subgraph CI["Colab High-RAM + physproof-live CI"]
    COLAB["physproof-colab build\n#formalization_env_json ->\nenv-manifest.json"]
    EXT["extract_physproof.py\nreads 1-line /-!, formalization.yaml,\nenv-manifest.json, references.bib"]
    GATE["Hard CI Gates\nnpm run verify + check-jsonschema\n+ anti-bloat hygiene check"]
  end

  subgraph SITE["https://physproof.thisness.us/ (Cloudflare R2)"]
    R2["physproof.bin / graph.bin /\ntags.json / env-manifest.json /\nmeta.json / lean-os.json / soc.json"]
  end

  LEAN --> COLAB
  REG --> COLAB
  COLAB --> EXT
  LEAN --> EXT
  YAML --> EXT
  BIB --> EXT
  LOS --> R2
  SOC --> R2
  EXT --> GATE
  GATE --> R2
```

### 2.3 Canonical `.lean` Source Standard (Before vs. After)

**Before** (typical legacy module — 150 to 739 lines of front matter + verbose body docs + stray checks):
```lean
/-
Copyright (c) 2026 PhysProof Contributors. Released under Apache 2.0 license...
-/
/- @dashboard
id: ...
phase: 10
difficulty: very-hard
integrity: 67
findings: 1
...
---
## Research by Gemini ...
-/
/- NARRATIVE ... -/
/- PLAIN ... <svg viewBox="0 0 80 80">...</svg> -/
/- REFERENCES ... (duplicated DOIs + broken Clay Math URL) -/
import ...
set_option autoImplicit false
/-!
# Long multi-section essay with frozen counts and dead docs/*.md links...
-/
/-- 40-line declaration essay -/
theorem foo ... := by
  -- 25 lines of session 812 narration ...
  ...
#check @foo
#print axioms foo
```

**After — In-House Module (1,267 files, governed by root `CC0-1.0` `LICENSE`):**
```lean
import PhysProof.Physics.QFT.FreeField.FreeScalarVacuumCyclicity
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Free Scalar Joint Analyticity — 4D polydisc Cauchy/Goursat analyticity, edge-of-the-wedge rigidity, and local Reeh–Schlieder cyclicity. -/

namespace PhysProof
...
```

**After — Third-Party / SPDX Ported Module (109 legally protected files only):**
```lean
/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math (commit adc7f124); see NOTICE.md and LICENSES/Apache-2.0.txt.
-/

import ...

/-! Kolmogorov Extension — projective-limit probability measure on arbitrary product spaces. -/

namespace PhysProof
...
```

> [!CAUTION]
> **Five Non-Negotiable Compiler & Legal Safety Rules for the Stripper:**
> 1. **Use a stateful nesting-aware Lean 4 lexer** (handling nested `/- ... /- ... -/ ... -/`, string/char literals, and `«...»` escaped identifiers) so all 40 files with depth-2 nested `@experiment`/`PLAIN` blocks parse cleanly with zero corruption.
> 2. **Preserve `#guard_msgs` expected-output docstrings:** In Lean 4, `/-- info: ... -/` immediately preceding `#guard_msgs` is an *executable test expectation*, not commentary! Stripping it breaks `lake build`. Keep every `/-- ... -/` attached to `#guard_msgs` (plus any metaprogramming docstring test fixtures in `Linter.lean` / `Util/`).
> 3. **Preserve compile-time validation commands:** Strip only *bare* stray `#check` and `#print axioms`; preserve all `assert_pure_kernel`, `assert_no_sorry`, `assert_live_axiom_inventory_matches_env`, `assert_sorry_def_carriers_confined`, `#lint`, `#guard_msgs`, `#probe_*`, `#formalization_env_json`, and intentional REPL/audit files (`Interactive/Explore.lean` or convert/audit explicitly).
> 4. **Replace `PERM_GAP_RE` comment scanning before stripping comments:** Today `physproof-live` detects the 40 permanent-gap files via raw comment regex (`FORMALIZATION GAP|PERMANENT_SORRY|permanent sorry|open problem`). Emit the exact compiler-verified permanent-sorry file list from Lean (`PermanentSorryRegistry` / `FormalizationManifest.lean` → `env-manifest.json`) BEFORE stripping body comments so `#graph` triangles (`FLAG_PERM_GAP`) stay 100% accurate with zero comment dependency!
> 5. **Respect the exact 109-file legal attribution boundary (Table 5.1):** Normalize ONLY the **250** purely in-house Apache-2.0 files (plus top header of `Linter.lean`, preserving Batteries L481–566). Never strip Apache-2.0 attribution from the **104** third-party ported files or **5** SPDX integration files.

---

## 3. `formalization.yaml` Deep Dive & v0.4 Overhaul Blueprint

### 3.1 What `formalization.yaml` Is & Where the Upstream Standard Stands

- **Standard:** [mathlib-initiative/formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) (`v0.4` is the latest published schema; no `v0.5` exists yet).
- **Schema rules ([v0.4.schema.json](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json)):** Explicitly permissive (`"$comment": "Permissive: extra keys allowed everywhere"` — zero `additionalProperties: false`). **`alignment:` IS an official freeform top-level key**, so PhysProof is already schema-valid.
- **Benchmark:** [AxiomMath/Stacks/formalization.yaml](https://github.com/AxiomMath/Stacks/blob/main/formalization.yaml) is only **68 lines** for 64,000 modules — keeping `formalization.yaml` crisp and readable while exporting per-tag dossiers to its site backend.
- **Upcoming upstream alignment:** PR [#28](https://github.com/mathlib-initiative/formalization.yaml/pull/28) proposes top-level `errata:` + `sources[].relationship: "repair"`, which maps directly onto PhysProof's kernel refutations (`PP-0119`–`PP-0125`); Issue [#30](https://github.com/mathlib-initiative/formalization.yaml/issues/30) (`fwcheck`) proves that manually edited manifests rot unless CI runs both `check-jsonschema` and live env-drift verification.

### 3.2 Six Defects Found in PhysProof's Current `formalization.yaml` (899 Lines)

| # | Defect | Exact Location | Concrete Fix |
|---|---|---|---|
| 1 | **Zero downstream consumers & no committed generator/CI check** | [formalization.yaml](../../formalization.yaml#L1-L4) | Wire `physproof-live/scripts/sync_formalization_yaml.py` (or `physproof-colab sync-manifest`) to merge `#formalization_env_json`, run `check-jsonschema` in CI, and ingest `formalization.yaml` + `env-manifest.json` in `extract_physproof.py`. |
| 2 | **Missing vendored axiom (`sandwichedRenyiEntropy_DPI_ax`)** | [FormalizationManifest.lean](../../PhysProof/Util/FormalizationManifest.lean#L158) & [formalization.yaml](../../formalization.yaml#L99-L226) | Call `collectEnvVendoredAxioms env` alongside `collectEnvPhysProofAxioms env` (128 axioms total, reconciling `status.axioms` with `fidelity.divergences:473`), and disclose the 20 code-level vendored `sorry`s across 10 `vendor/lean-quantuminfo/` files. |
| 3 | **30 pure-kernel flagship landmarks omitted from `status.main_results` + 200 L duplication** | [formalization.yaml](../../formalization.yaml#L227-L896) | Promote all **30 pure-kernel landmarks** (`PP-0101`–`PP-0130`: Borel spectral, Weyl, SSA, UAT, Bose/Fermi Fock, Local Reeh–Schlieder, Edge-of-the-Wedge, PGM/Strong-QD→SBS, Čech H0–H2, 09UV) into `status.main_results`; move all graded pillar targets (`PP-0001`–`PP-0026`) into deduplicated standard `alignment.statements: [{source, lean, module, status, note}]` — shrinking `formalization.yaml` from **899 L → ~250–300 L** with *higher* information density! |
| 4 | **Missing `$schema` modeline & `classification.msc2020`** | [formalization.yaml](../../formalization.yaml#L1-L78) | Prepend `# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json` and add `msc2020: ["81T05", "81T13", "81P45", "47B25", "53C05", "55R10", "03B35", "68V20"]`. |
| 5 | **Incomplete `sources` & `related_formalizations`** | [formalization.yaml](../../formalization.yaml#L16-L70) | Split bundled `sources[2]` (Streater–Wightman vs. Glimm–Jaffe); add primary formalized works (`arXiv:2605.30405`, Osterwalder–Schrader, Georgi–Glashow, Baez–Huerta, Reeh–Schlieder, Horodecki–Korbicz–Horodecki, Carneiro Lean4Lean); add `lean-os`, `physproof-soc`, `openai/math`, `mrdouglasny/bochner`, `PrimeNumberTheoremAnd`, and `batteries` to `related_formalizations`. Clean `project.license` to `"CC0-1.0"`. |
| 6 | **Volatile per-commit counts baked into prose** | [formalization.yaml](../../formalization.yaml#L95), [L468](../../formalization.yaml#L468) | Keep semantic divergences in `fidelity.divergences`; move volatile module/decl/band counts (`1,375 + 1`, `44,162`, `258 + 93 + 62`) into `env-manifest.json` (and note `bandRegistry` `62` cleanly). |

### 3.3 2-Tier Metadata Split Across All 3 Lean Repositories

| Artifact | Repos | Target Size | Source of Truth | Consumers |
|---|---|---|---|---|
| **`formalization.yaml`** (Tier 1) | `PhysProof` (~280 L), **`lean-os` (~90 L)**, **`physproof-soc` (~100 L)** | Human-legible, CI `check-jsonschema` validated | Static curation (`project`, `sources`, `related_formalizations`, `classification`, `automation`, `review`) + auto-merged live `status` & `alignment.statements` | `mathlib-initiative` / Palomar registries, `physproof-live`, human readers, AI agents |
| **`env-manifest.json`** (Tier 2) | Published in `physproof-live` / R2 (NOT committed to `PhysProof`) | Full compiler dump | `#formalization_env_json` (with `vendoredAxioms`, `vendoredSorryCount`, `permanentSorryFiles`, `headlineScopes`, `tagDossiers`, `directDeps`, `usedBy`, `litRefs`, `0F5X` witnesses, `omnibusCounts`) | `physproof-live` (`#index`, `#graph`, Module Dossiers, honest scope badges, citation popovers) |

---

## 4. Citation Centralization & Cross-Repo Silicon/OS Unification

### 4.1 Killing 4,181 Scattered URLs & 3,559 Duplicated DOIs

Our reconciled scan found **4,181 URLs**, **3,559 DOI tokens** (Reed–Simon Vol. I repeated **172×** across 63 files), **1,340 arXiv refs**, **52× broken Clay Math typo** (`yang-mills-the-maths-gap/` across 28 files), and **147 legacy Astro routes** (`physproof.thisness.us/awareness`, etc.) scattered in `.lean` comments, plus **2 live misattributions** in [TagRegistry.lean](../../PhysProof/Validation/TagRegistry.lean#L100) and [L200](../../PhysProof/Validation/TagRegistry.lean#L200) (filing Reed–Simon `RS-I VIII.7-8` and Bhatia `VI.2.1` under `LitWork.gj`, which renders as `"Glimm–Jaffe §..."`!).

**Counter-proposal:**
1. Create a single normalized root **`references.bib`** (alphanumeric/`_`/`-`/`:` keys compatible with `doc-gen4` `BibtexQuery`, normalized via `bibtool`), consolidating all canonical physics/math textbooks, arXiv preprints, and DOIs with verified URLs.
2. Add a root **`CITATION.cff`** (pseudonymous author metadata (`mischa-thisness`), CC0-1.0, GitHub + `https://physproof.thisness.us/`).
3. Fix [PhysTagAttribute.lean](../../PhysProof/Util/PhysTagAttribute.lean#L48-L49) (document all 16 `LitWork` codes + add `RS`, `BHATIA`, and/or `BIB` keyed to `references.bib`) and fix [TagRegistry.lean](../../PhysProof/Validation/TagRegistry.lean#L100) & [L200](../../PhysProof/Validation/TagRegistry.lean#L200).
4. Teach `extract_physproof.py` to parse `references.bib` so `physproof-live` renders live bibliographic popovers and "Cited By" views directly from `TagRegistry` `lit_ref` + `references.bib` — zero inline URLs needed in `.lean` files.

### 4.2 Unifying `PhysProof` ↔ `lean-os` ↔ `physproof-soc` ("The Silicon")

Today theory↔OS↔silicon traceability is duplicated across **3 disagreeing hardcoded maps**:
- `physproof-live/public/app.js:32-46` (`SILICON_THEORY_MAP`): **13** `PhysProof.*` modules
- `physproof-live/public/soc_ui.js:71-180` (`BLOCK_DEFS`): **9** `physproofMod` entries
- `physproof-soc/scripts/soc_loop.py:556-605` (`theorem_to_silicon_chain`): **6** edges

**Counter-proposal:**
1. Promote the full **13-edge** theory↔OS↔silicon mapping (with optional `PP-XXXX` tag IDs and `proof_key`s) directly into `PhysProofSoC/SiliconScopeLedger.lean` so `lake exe emit_soc` emits it cleanly into `soc.json` with zero drift.
2. Have `physproof-live` (`app.js` & `soc_ui.js`) consume `soc.json.theorem_to_silicon_chain` dynamically, deleting both hardcoded JS maps.
3. Cross-link `PhysProof` ↔ `lean-os` ↔ `physproof-soc` bidirectionally via `related_formalizations:` in all three repos' `formalization.yaml` manifests.

---

## 5. Non-Proof Repo Tidying & Optimization Plan (All 5 Approved Tracks)

### Track A — P0 Legal & `NOTICE.md` Compliance (Exact Reconciled Partition)

Reconciled pre-import license partition across all **1,376** project files: **359** Apache-2.0 (`70` already in `NOTICE.md` + `34` P0 omitted ports + `5` SPDX integration files + `250` purely in-house boilerplate) + **16** CC0-only + **9** generic Copyright + **992** unlicensed = **1,376**. Separately: **53** MIT files in `vendor/lean-quantuminfo/` (`4` missing trailing newline).

| Action | Exact Scope |
|---|---|
| **Add 34 P0 omitted third-party Apache-2.0 files to [NOTICE.md](../../NOTICE.md)** | **30** `openai/math` (`adc7f124`): `Analysis/CoulombForm/**` (10), `Combinatorics/PlaneColoring/{Assembly,Basic,Covering,Lattice,MeasurableAssembly,MeasurableProper,Metric,Seven}.lean` (8), `Foundations/Complexity/{FiniteComposition,FiniteMachineTrace,QMA,QMAUnitary,QuantumEncoding}.lean` (5), `Physics/Quantum/{EntangledGames,GridState,IdentityChannelCapacity}.lean` (3), `Topology/{PresentationVanKampen,SphereCover}.lean` (2), `Analysis/Measure/Kolmogorov.lean` (1), `Analysis/SpectralGap/MeasureLogSobolev.lean` (1); **3** `mrdouglasny/bochner` (`58405ecd`, Copyright © 2026 Michael R. Douglas): `Analysis/Measure/Minlos{Concentration,Projection,Support}.lean`; **1** `leanprover-community/batteries` (`checkUnivs`, Copyright © 2020 Floris van Doorn): [PhysProof/Linter.lean](../../PhysProof/Linter.lean#L481-L566). |
| **Add 5 SPDX Apache-2.0 integration files (+ Qiskit review)** | `Foundations/Complexity/QMA{Classical,GateAction,Reversible,Toffoli}.lean` (4; `QMAToffoli.lean:118-119` cites Qiskit Apache-2.0 33-gate CCX word) + `Topology/TwoChartSimplyConnected.lean` (1). |
| **Strip contradictory Apache-2.0 from 250 purely in-house files** | Removes broken `"Released under Apache 2.0 ... see LICENSE"` (when `LICENSE` is CC0-1.0), including 15 `Copyright (c) 2026 <author>. Apache 2.0.` headers and the top header of `Linter.lean` (preserving Batteries' inline notice at L481–566). |
| **Fix 7 dead license/doc links & consolidate 11 non-Lean files inside `PhysProof/`** | Redirect 4 deleted `META/.../LICENSE*` paths (`Minlos*.lean`, `Linter.lean:485`) → `LICENSES/Apache-2.0.txt`; fix 3 dead links in `CookLevin/NOTICE.md` (`L61, L73, L87`); consolidate the 6 inconsistent `*-source-manifest.json` schemas into one root `LICENSES/third-party-manifest.json` while keeping clean legal `NOTICE.md` records. |

### Track B — Validation, Manifest & Root-Doc Bug Fixes

1. **Fix all 3 SEC-7 `getRoot == `PhysProof` bugs:** Migrate [FormalizationManifest.lean](../../PhysProof/Util/FormalizationManifest.lean#L43-L46), [ProbeDegenerate.lean](../../PhysProof/Util/ProbeDegenerate.lean#L205-L209), and [ProbePremises.lean](../../PhysProof/Util/ProbePremises.lean#L153-L157) (newly caught by `@verifier`) to delegate to `PhysProof.ProjectScope.isPhysProofModuleDecl`.
2. **Fix vendored axiom omission:** Add `collectEnvVendoredAxioms` + `vendoredSorryCount` + `permanentSorryFiles` to [FormalizationManifest.lean](../../PhysProof/Util/FormalizationManifest.lean#L158).
3. **Consolidate duplicated `Util/` helpers into `ProjectScope.lean`:** Deduplicate `generatedLeafNames` (3×), `standardAxioms` (4×), `sourceRoots` (7×), declaring-module checks (5×), and `axiomNameMatches` (2×). Fix `ProbePremises.lean:181` (`100` → `120` chars).
4. **Close `Omnibus.lean` completeness gap:** Add a ~40-line pure-Lean `assert_omnibus_complete` gate verifying all 258/258 `TestablePrediction` instances remain registered, and document the `62` `bandRegistry` entries.
5. **Sync stale root/registry docs:** [README.md](../../README.md#L6) (`1,372` → exact module count after Track E), [AGENTS.md](../../AGENTS.md#L7) (`7 active root linters` → `8 root linters: 7 zero-error + 1 pinned-baseline unusedPhysicsHyp`, fix relative `../physproof-live` worktree path note), [Linter.lean](../../PhysProof/Linter.lean) (1-line summary reflecting 6 custom `@[env_linter]`s), [DegenerateStatements.lean](../../PhysProof/Axioms/DegenerateStatements.lean#L17) (`Eleven` → `9`), and [CHANGELOG.md](../../CHANGELOG.md) (`71` `lit_ref`s + release entry).

### Track C — `PhysProof.lean` & `lakefile.toml` Refactor

- Remove **8 duplicate `import` lines** in [PhysProof.lean](../../PhysProof.lean#L811-L818) (repeated at `L1018-1023, L1025-1026`).
- Remove **49 redundant `assert_no_sorry`** lines paired with `assert_pure_kernel` (`assert_pure_kernel` strictly implies `assert_no_sorry`).
- Extract the **843 lines** of root assertions, `#lint`, `#guard_msgs`, and `#probe_*` gates (`L1312-2154`) into `PhysProof/Validation/RootGates.lean`, turning `PhysProof.lean` into a clean, alphabetically sorted barrel file.
- Add `globs = ["PhysProof.+"]` to `[[lean_lib]] name = "PhysProof"` in [lakefile.toml](../../lakefile.toml#L34-L35) so no unimported file under `PhysProof/` can silently stop compiling.

### Track D — Anti-Bloat Guardrails & Production R2 Deploy Safety

1. **Gate `physproof-live` `sync-corpus` R2 uploads behind `npm run verify` + `check-jsonschema`:** Fix [ci.yml](https://github.com/mischa-thisness/physproof-live/blob/main/.github/workflows/ci.yml#L62-L98) so `_fresh/*` is tested against the full test suite *before* any `PUT` to Cloudflare R2.
2. **Add a fast anti-bloat hygiene check (run in `physproof-live` `sync-corpus` + `physproof-colab check`):** Zero-tolerance gate failing on:
   - Any v1 CMS block (`/- @dashboard`, `/- PLAIN`, `/- NARRATIVE`, `/- REFERENCES`, `/- @experiment`, `/- TRUST`, `/- MOVED`) or inline `<svg>`
   - Any non-`#guard_msgs` `/--` docstring or multi-line `/-!` (enforcing the 1-line `/-!` contract with 100% file coverage)
   - Stray `#check` / `#print axioms` outside explicit allowlisted test/REPL files, or redundant `set_option autoImplicit`/`relaxedAutoImplicit false`
   - Dead `META/` / `docs/` / `Papers/` / `scripts/` / `.sorry-db` paths or contradictory in-house `Apache-2.0` headers outside the `NOTICE.md` manifest
   - Schema validation failure on `formalization.yaml` (`check-jsonschema`)

### Track E — Module-Path Restructuring (Import-Changing Cleanup)

| Target | Current State | Proposed Clean Layout | Impact Check |
|---|---|---|---|
| **3× `QuantumInfoBridge.lean`** | Leaf modules imported only by `PhysProof.lean`; `PhysProof/Bridge/QuantumInfoBridge.lean` is the sole file in `Bridge/` and doesn't import `QuantumInfo` | Fold/rename unambiguously into their owning domains (`PhysProof/Analysis/UnboundedOperator/SpectralQuantumBridge.lean`, `PhysProof/Foundations/QuantumDarwinism/QuantumInfoAdapter.lean`, `PhysProof/Physics/Quantum/DensityOperatorBridge.lean`), deleting orphan `PhysProof/Bridge/` | Zero external consumers outside `PhysProof.lean` (verified!) |
| **2 zero-decl forwarding shims** | `Computable/HydrogenDiracEnclosure.lean` (4 L) & `Analysis/ComplexAnalysis/Hadamard/HadamardSupport.lean` (8 L) | Inline their single upstream import at any callers (`PhysProof.lean` / `Hadamard/*`) and remove the 2 empty shims | Zero declarations moved; update imports only |
| **67 `Targets/Grid*.lean` files** | `67/84` (**79.8%**) of `PhysProof/Targets/` are `Grid*` files crowding the capstone targets directory | Move under `PhysProof/Targets/Grid/` (keeping `PhysProof/Targets/` strictly for flagship pillar capstones + `Grid/` subdir) | **Check cross-references:** `physproof-live/public/data/proofs.json` references `PhysProof.Targets.GridIsoperimetry.Core` — keep `GridIsoperimetry/` path OR update `proofs.json` in lockstep! |

---

## 6. Safe Sequenced Multi-Repo Execution Plan

Because `physproof-live` auto-deploys `_fresh/*` to production R2 on every push to `PhysProof/main`, execution **MUST** follow this exact order:

| Phase | Target Repo(s) | Exact Work & Verification Gate |
|---|---|---|
| **Phase 0** *(Do First!)* | `physproof-live` | (1) Gate `sync-corpus` R2 uploads behind `npm run verify` + `check-jsonschema`; (2) Update `extract_physproof.py`, Rust/JS UI, and `wasm_and_worker.test.mjs` to retire `PLAIN` explainers & `phase`/`difficulty` filters, consume 1-line `/-!` summaries + `formalization.yaml` + `env-manifest.json` (honest scope grades + compiler-verified `permanentSorryFiles`) + `references.bib`, and derive `SILICON_THEORY_MAP` dynamically from `soc.json`; (3) Verify `npm run verify` passes against both current and clean corpus. |
| **Phase 1** | `PhysProof` | Foundation PR (zero `.lean` mass-strip yet): P0 `NOTICE.md` + dead license links + `LICENSES/third-party-manifest.json`; 3 SEC-7 fixes + `collectEnvVendoredAxioms` + `permanentSorryFiles` in `FormalizationManifest.lean`; `ProjectScope.lean` consolidation; `assert_omnibus_complete`; `TagRegistry` `LitWork` fix; root `references.bib` & `CITATION.cff`; `PhysProof.lean` / `RootGates.lean` / `lakefile.toml` `globs`; synced `README.md`/`AGENTS.md`/`DegenerateStatements.lean`. Verify via `physproof-colab build`. |
| **Phase 2** | `PhysProof` | Run nesting-aware Lean 4 stripper across all 1,376 project `.lean` files (stripping all v1 CMS, `/--` except `#guard_msgs`, `--` narration, mid-file `/-!`, stray `#check`/`#print axioms`, redundant `set_option`, contradictory in-house Apache-2.0; backfilling crisp 1-line `/-!` on all 1,376 files); execute Track E module moves; regenerate strictly `v0.4`-valid `formalization.yaml` (~280 L) + `env-manifest.json`; verify via Colab High-RAM `lake build PhysProof` + all 8 root linters + `lean-epistemic-auditor` + anti-bloat hygiene gate. |
| **Phase 3** | `lean-os`, `physproof-soc`, `physproof-live` | Add matching `v0.4` `formalization.yaml` to `lean-os` & `physproof-soc`; move full 13-edge `theorem_to_silicon_chain` into `PhysProofSoC/SiliconScopeLedger.lean` → `soc.json`; refresh `physproof-live/public/data/` snapshot and verify live `https://physproof.thisness.us/` (`#index`, `#graph`, `#riscv`, `#soc`, `#telemetry`). |

---

## Unresolved / Minor Sign-Off Checks Before Execution

1. **`PhysProof/Interactive/Explore.lean` (405 L):** This is an intentional interactive `#eval`/`#check` REPL tour (the only file in `PhysProof/Interactive/`). Should we keep it exempt from the stray-`#check` ban, or remove/archive it too? *(Recommended: keep `Explore.lean` or drop its dead `.sorry-db`/`docs/` text while exempting only intentional `#eval` files from the `#check` gate.)*
2. **`PhysProof/Targets/GridIsoperimetry/` Wasm proof anchor:** `physproof-live/public/data/proofs.json` pins `grid_exists_flip` to `PhysProof.Targets.GridIsoperimetry.Core`. During Track E, we will update `proofs.json` in lockstep (or leave `GridIsoperimetry/` at its existing path while moving the 60+ flat `GridThreeBoxCluster*.lean` files into `PhysProof/Targets/Grid/`). *(Recommended: keep `GridIsoperimetry` path stable and group the flat `Grid*.lean` files into `Targets/Grid/` so existing Wasm proof URLs never shift.)*
3. **4 vendored trailing newlines:** `vendor/lean-quantuminfo/{LICENSE,QuantumInfo/ForMathlib/HermitianMat/Proj.lean,Schatten.lean,Isometry.lean}` lack a trailing newline — trivial cosmetic fix, or leave `vendor/` byte-identical to upstream rev `9eed7dc0`. *(Recommended: leave `vendor/` byte-identical to upstream.)*

