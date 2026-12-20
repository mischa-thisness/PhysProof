# Executive Council Audit: PhysProof Full-Stack Monorepo Consolidation Plan

**Audited Documents:**
- [physproof_monorepo_migration_plan.md](../blueprints/2026-12-05_physproof_monorepo_migration_plan.md)
- [physproof_full_stack_and_restructuring_report.md](../research/2026-12-05_physproof_full_stack_and_restructuring_report.md)

**Audit Date:** 2026-12-06 · **Verification Basis:** Live read-only inspection across `PhysProof` (plus 5 worktrees), `lean-os`, `physproof-soc`, `physproof-live`, `physproof-colab.py`, build-streaming helpers, GitHub REST API (`hooks`, `secrets`, `repos`), and active Google Colab sessions.

> [!CAUTION]
> **Council Verdict — 3–0 Unanimous Hold on Immediate Execution · 2–1 Majority Against the 4-in-1 Monorepo**
> 1. **Do NOT run Phase A today.** Live checks confirm an active Colab VM (`physproof-v436-merge` at `[13891/14182]` / 97.9% for `deepmind_theorems_physproof` with 1,400 staged entries) plus 43+ uncommitted Metadata v2 / 12-Gate Dossier files across `PhysProof` and `physproof-live`.
> 2. **Pivot Recommended (2–1 Majority):** Replace the 4-in-1 kitchen-sink monorepo (`physics/` + `isa/` + `os/` + `silicon/` + `live/` inside `mischa-thisness/PhysProof`) with a **Cohesion-Aligned 3-Repo Architecture (Sharpened Option B)**: keep `PhysProof` pure-Lean CC0-1.0 at repo root, keep `physproof-live` isolated as the MIT Cloudflare/Wasm observatory, and consolidate **only** the tightly coupled MIT zero-Mathlib hardware/OS stack (`lean-os` + `physproof-soc`) into `mischa-thisness/physproof-system`.
> 3. **Override Safety Net Included:** If you intentionally choose to override the Council and keep the 2026-12-05 locked 4-in-1 monorepo architecture, Section 6 provides the **Hardened 2-Wave 4-in-1 Override Playbook** patching every P0/P1 failure mode uncovered in this audit.

---

## 1. Council Panel Scoreboard

| Panelist | Verdict | Findings | Core Thesis |
|---|---|---|---|
| **First-Principles Architect** | `REJECT_MONOREPO_USE_POLYREPO` | 6 (1 P0, 4 P1, 1 P2) | Moving `PhysProof` into `physics/` breaks Lean Reservoir, external `[[require]]`, `formalization.yaml` root discovery, GitHub `CC0-1.0` SPDX detection, and `CITATION.cff`, while Phase B still leaves `silicon/` dependent on `os/`. Adopt a **3-Repo Cohesion-Aligned Architecture** with a strict 4-package diamond (`isa/` ← `{silicon/, os/}` ← `integration/` + `os-aeneas/`) inside `physproof-system`. |
| **Pragmatic Operator** | `DEFER_AND_STAGE` | 8 (3 P0, 4 P1, 1 P2) | Drain `v4.36.0` and Metadata v2 + ship topology-independent Phase C UI fixes first. Then execute a **2-Wave 4-in-1 Monorepo** (Wave 1 structural move keeping `LeanOS.*` intact so 0/26 Wasm proofs break; Wave 2 `isa/` refactor) **only after** dual-layout patching of `physproof-colab.py`, 7 Metadata v2 scripts, `app.js`, webhook `<webhook-id>`, and CI caches. |
| **Red-Team Contrarian** | `REJECT_MONOREPO_USE_POLYREPO` | 9 (4 P0, 3 P1, 2 P2) | Moving `PhysProof/` to `physics/` breaks 1,483+ live GitHub URLs, triggers webhook `<webhook-id>` into a `sync-corpus` crash, silently corrupts 4,585 commits of `extract_physproof.py` history, invalidates up to 23 of 26 Wasm proofs on rename, breaches `PhysProof`'s zero-secret boundary, and is irreversible once pushed publicly. Keep a tightened **4-Repo Polyrepo** (or merge only `lean-os` + `physproof-soc`). |
| **Lead Arbiter (Synthesis)** | **Adopt 3-Repo Cohesion-Aligned Architecture (Staged in 4 Phases)** | Adjudicated 4 fault lines & live-verified conflicting disk claims | The 3-Repo design captures **100% of the real monorepo win** (eliminating `physproof-soc` ↔ `lean-os` SHA drift and enabling a clean `isa/` diamond) while preserving **zero-secret, root-layout, CC0-1.0 `PhysProof`** and **secret-isolated `physproof-live`**, and closing L6 ↔ L2/L3 formally via versioned Lake `[[require]]` (`subDir = "isa"`). |

---

## 2. Live Disk & GitHub Reality vs. Plan Assumptions

Multiple metrics and state assumptions in [physproof_monorepo_migration_plan.md](../blueprints/2026-12-05_physproof_monorepo_migration_plan.md) and [physproof_full_stack_and_restructuring_report.md](../research/2026-12-05_physproof_full_stack_and_restructuring_report.md) have already drifted from live disk state:

| Dimension | Plan / Report Claim | Verified Live Reality (2026-12-06) | Primary Evidence |
|---|---|---|---|
| **Pre-Execution Gate (`v4.36.0`)** | Wait for `cleanup_lean_metadata` + `deepmind_theorems_physproof` | `cleanup_lean_metadata` merged (`2ee27dbf`), **BUT** `deepmind_theorems_physproof` (`abcd9ecd`, `v4.36.0`, 1,400 staged entries) is still mid-merge with Colab VM `physproof-v436-merge` actively building (`[13891/14182]`, 97.9%). Plus 3 other `PhysProof` worktrees exist. | `git worktree list`, Colab runtime status |
| **Uncommitted Metadata v2 / Dossiers** | Not mentioned anywhere in plan (`ci-physics-sync.yml` omits dossiers) | **3 dirty files** in `PhysProof` (`FormalizationManifest.lean`, `references.bib`, `citation_lock.json`) + **40–43 dirty/untracked files** in `physproof-live` (`scripts/metadata_v2.py` [1,203 LOC], `scripts/verify_dossiers.py` [1,314 LOC], `dossiers/`, `dossier-*.json`, `citation-lock.json`, `build-profile.json`, `ci.yml`, `worker.ts`). | [ci.yml](https://github.com/mischa-thisness/physproof-live/blob/main/.github/workflows/ci.yml#L112-L142), `git status` |
| **Browser `nanoda_lib` Wasm Proofs** | **21** proofs (`3` PhysProof + `12` LeanOS + `6` PhysProofSoC) | Already **26** proofs (`3` PhysProof + `12` LeanOS + **`11`** PhysProof-SoC). `public/llms.txt` still lags at 21. | [proofs.json](https://github.com/mischa-thisness/physproof-live/blob/main/public/data/proofs.json), [wasm_and_worker.test.mjs](https://github.com/mischa-thisness/physproof-live/blob/main/tests/wasm_and_worker.test.mjs#L447) |
| **`physproof-live/public/data/soc.json`** | Stale **`0.1.1`** (19 thms / 6 mutants / 7 ROMs) | Arbiter live-verified it is **already `"version": "0.2.0"`** (`head_sha: 9fc89da8`, 31 theorems). Only `physproof-soc/lakefile.toml` (`0.1.0`) and `public/llms.txt` (`SoC v0.1`) remain stale. | [soc.json](https://github.com/mischa-thisness/physproof-live/blob/main/public/data/soc.json#L1-L16), [silicon/lakefile.toml](https://github.com/mischa-thisness/physproof-system/blob/main/silicon/lakefile.toml#L1-L3) |
| **Rust Wasm Crates in `live/crates/`** | 6 crates | **7** independent crates (`physproof-{edge,graph,kernel,log,riscv,tips,wasm}`), each with its own `Cargo.lock` and zero CI Rust caching. | `physproof-live/crates/` |
| **Combined `.git` Repository Size** | `~38 MB` combined | Already **`57.08 MB`** (`PhysProof` 41.91 + `physproof-live` 8.88 + `physproof-soc` 3.33 + `lean-os` 2.95 MB) before committing 43 Metadata v2 files. | Local `.git` measurement |
| **`lean-os` CI Axiom Count & Speed** | `148` theorems, `"15s"` CI | `lean-os/ci.yml` *(consolidated into [physproof-system/.github/workflows/ci-os.yml](https://github.com/mischa-thisness/physproof-system/blob/main/.github/workflows/ci-os.yml))* asserted **`135`** core blocks (line 27 step title erroneously read `145`) + **`13`** Aeneas theorems = `148` total; full CI installs `elan`, `rustup 1.100.0`, `qemu-system-riscv`, and clones `AeneasVerif/aeneas` (multi-minute, not 15s). | [physproof-system/ci-os.yml](https://github.com/mischa-thisness/physproof-system/blob/main/.github/workflows/ci-os.yml) |
| **Secret Surface & Active Webhooks** | Not audited | `mischa-thisness/PhysProof` has **`0` Actions secrets, `0` vars, `0` workflows**, and an **active GitHub push webhook (`id=<webhook-id>`)** → `https://physproof.thisness.us/` → `worker.ts:1385` → `physproof-live` `sync-corpus`. Production R2/DO tokens live exclusively in `lean-os`, `physproof-soc`, and `physproof-live`. | `gh api repos/mischa-thisness/PhysProof/hooks`, [worker.ts](https://github.com/mischa-thisness/physproof-live/blob/main/src/worker.ts#L1385) |

---

## 3. Unanimous Consensus & Key Fault Lines

### 3.1 Six Points of Unanimous Council Consensus (3–0)
1. **Hard Stop on Immediate Migration:** Executing Phase A before `physproof-v436-merge` lands and Metadata v2 commits/deploys violates the plan's own Pre-Execution Gate and guarantees 1,400-file rename conflicts.
2. **Ship UI & Metadata Fixes First (Topology-Independent):** Relabeling `RISC-V` → `OS` (`#os` + `#riscv` alias + `app.js` WebSocket guard fixes), adding the Full-Stack Map, syncing `1,430+` modules / `26` proofs / `llms.txt`, bumping `physproof-soc/lakefile.toml` to `0.2.0`, and adding `room=soc` to `physproof-colab.py` + `auto_stream_trace.py` require zero repo moves and can ship immediately with Metadata v2.
3. **Phase B's `isa/` Split Fails Its Own Goal as Written:** [RefinementProof.lean](https://github.com/mischa-thisness/physproof-system/blob/main/silicon/PhysProofSoC/RefinementProof.lean#L1-L6) imports `LeanOS.Stage3Sv39Ipc` (`SATP_DOMB`, `stage3DomBPtValid`, `stage3_sv39_cross_domain_page_fault`, `stage3_pmp_blocks_adversarial_vault_pte`), `Mutant08_Sv39BypassVaultPmpCheck.lean` uses 7 Domain-B constants, and `BootVerification.lean` / `EmitMain.lean` require `LeanOS`. Meanwhile [SecurityProof.lean](https://github.com/mischa-thisness/physproof-system/blob/main/os/PhysProofOS/SecurityProof.lean) proves Stage-1 OS isolation over hardcoded memory ranges (`0x8000_1000..0x8000_3FFF`) — it is **OS policy, not ISA** — yet `Sv39Mmu.lean:2,485-507` imports it.
4. **Blindly Renaming `LeanOS.*` → `PhysProofISA.*` Breaks Live Proofs & Gates:** Five target declarations in [proofs.json](https://github.com/mischa-thisness/physproof-live/blob/main/public/data/proofs.json) live directly in moved modules (`LeanOS.Sv39Mmu`, `LeanOS.ItsCrypto` ×3, `LeanOS.SecurityProof`), up to 23 of 26 `.ndjson.gz` closures reference `LeanOS.*`, `sync-lean-os-proofs` downloads from `mischa-thisness/lean-os/releases/download/`, and 135 CI axiom checks + `lean_os_superopt.py` + `SiliconScopeLedger.lean` + `verify_dossiers.py` Gate 9 all hardcode `LeanOS.*`.
5. **Relocating `PhysProof/` to `physics/` Has Massive Uncataloged Blast Radius:** Breaks 1,483+ live GitHub `SOURCE` links (`app.js:444-450`), crashes webhook `<webhook-id>` → `sync-corpus`, silently zeroes `extract_physproof.py:918-943` 4,585-commit module history, breaks `physproof-colab.py` (2,144 LOC, both workstations + GCS `.lake` caches + `cmd_sync` OOM risk on `node_modules`/`target`/`runs`), breaks `colab_profiled_build.py` (872 LOC), breaks `auto_stream_trace.py` room routing, and breaks 7 Metadata v2 scripts.
6. **Non-Negotiable Operational Rules (Regardless of Topology):**
   - **Never use Git symlinks for `lean-toolchain` on Windows** — commit identical 1-line plain-text copies enforced by a CI parity check.
   - **Isolate Aeneas** in `os-aeneas/` (or dedicated `manifestFile` + `buildDir`) so CI stops running `rm -f lake-manifest.json && lake -f lakefile-aeneas.toml update`.
   - **Scope `.gitignore` per package** (unanchored root `build/` collides with 11 tracked files in `lean-os/build/`) and add binary `.gitattributes` rules to neutralize Windows global `core.autocrlf=true`.
   - **Protect local editor RAM:** Never let a multi-root `.code-workspace` spawn a local Mathlib Lean LSP server on `PhysProof` / `physics/`.

### 3.2 Key Fault Lines & Lead Arbiter Resolutions

| Fault Line | Competing Positions | Lead Arbiter Resolution |
|---|---|---|
| **1. Target Repo Topology** | **Operator:** 2-Wave 4-in-1 monorepo (retires webhook, co-locates `verify_dossiers.py`). **Architect:** 3-Repo Cohesion-Aligned (`PhysProof` + `physproof-system` + `physproof-live`). **Contrarian:** Tightened 4-Repo Polyrepo (accepts 3-Repo `lean-os`+`physproof-soc` merge). | **Adopt 3-Repo Cohesion-Aligned Architecture.** `live/` is a pure R2/HTTP consumer (bundling it cannot remove async R2 drift, yet breaches `PhysProof`'s zero-secret perimeter and CC0-1.0 SPDX detection). Moving `PhysProof` out of repo root inflicts permanent Lean Reservoir / `formalization.yaml` / URL / Colab breakage. Unifying **only** `lean-os` + `physproof-soc` solves the **sole real SHA-pin drift** (`a395053b` vs `d1c3485`). |
| **2. `isa/` Extraction & `LeanOS.*` Renaming** | **Architect:** Strict 4-package diamond (`isa/` ← `{silicon/, os/}` ← `integration/` + `os-aeneas/`). **Operator:** Decouple Wave 1 consolidation (keep `LeanOS.*`, 0/26 proofs broken) from Wave 2 `isa/` PR. **Contrarian:** Refactor `RefinementProof.lean` first; forbid rename without CI `lean4export` + `nanoda_lib`. | **Synthesize all three inside `physproof-system`:** Wave 1 merges `os/` + `silicon/` keeping `LeanOS.*` unchanged (0/26 Wasm proofs broken). Wave 2 generalizes `RefinementProof.lean` & `Mutant08`, moves Stage-1 OS proofs out of `Sv39Mmu.lean` (keeping `SecurityProof` in `os/`), automates CI `lean4export 3.1.0` + `nanoda_lib`, and splits into the 4-package diamond. |
| **3. Webhook `<webhook-id>` vs. Secret Isolation** | **Operator:** Retire webhook `<webhook-id>` and put `ci-physics-sync.yml` + R2 tokens in `PhysProof`. **Architect & Contrarian:** Keep `PhysProof` 100% secret-free and zero-workflow. | **Keep `PhysProof` secret-free.** Retain the working `webhook <webhook-id>` → `worker.ts` → `physproof-live/ci.yml` relay; harden `physproof-live/ci.yml` by vendoring `formalization.schema.json` and adding a 10s read-only checkout of `physproof-system` for full 12-Gate `verify_dossiers.py` coverage. |
| **4. Dual License (`CC0-1.0` vs. `MIT`)** | **Plan:** Custom prose dual-license root `LICENSE`. **Architect & Contrarian:** Breaks GitHub Licensee (`NOASSERTION`) & `CITATION.cff`. | **3-Repo separation solves this natively:** `PhysProof` stays pure `CC0-1.0`; `physproof-system` and `physproof-live` stay pure `MIT`. *(If overriding to 4-in-1 monorepo, adopt REUSE 3.3 `REUSE.toml` + `LICENSES/*.txt`, never prose `LICENSE`.)* |

---

## 4. Critical Gaps & Mitigations Matrix

| Sev | Gap Found in Plan | Verified Evidence | Required Mitigation |
|---|---|---|---|
| **P0** | Moving `PhysProof/` into `physics/` breaks ecosystem discovery, live URLs, webhook, license badge & git telemetry | [app.js](https://github.com/mischa-thisness/physproof-live/blob/main/public/app.js#L444-L450), webhook `id=<webhook-id>`, [worker.ts](https://github.com/mischa-thisness/physproof-live/blob/main/src/worker.ts#L1385), [extract_physproof.py](https://github.com/mischa-thisness/physproof-live/blob/main/scripts/extract_physproof.py#L918-L943), root `formalization.yaml` & `CITATION.cff` | **Keep `PhysProof` at repo root** as a standalone CC0-1.0 pure-Lean repo (or apply full Section 6 pre-cutover patches atomically). |
| **P0** | Active `v4.36.0` Colab merge + 43 uncommitted Metadata v2 / Dossier files + plan omits dossier R2 pipeline | `physproof-v436-merge` `[13891/14182]`, `deepmind_theorems_physproof` (1,400 staged), `physproof-live` 43 dirty files, [ci.yml](https://github.com/mischa-thisness/physproof-live/blob/main/.github/workflows/ci.yml#L116-L141) | Drain & merge `v4.36.0`, commit/verify/deploy Metadata v2 first, and preserve `verify_dossiers.py` + `dossier-*.json` R2 uploads. |
| **P0** | Plan assumes 21 proofs while `LeanOS.*` → `PhysProofISA.*` invalidates 5 direct / up to 23 transitive of **26** Wasm proofs + release CI | [proofs.json](https://github.com/mischa-thisness/physproof-live/blob/main/public/data/proofs.json), [wasm_and_worker.test.mjs](https://github.com/mischa-thisness/physproof-live/blob/main/tests/wasm_and_worker.test.mjs#L447), [ci.yml](https://github.com/mischa-thisness/physproof-live/blob/main/.github/workflows/ci.yml#L190), `verify_dossiers.py:1076` | Keep `LeanOS.*` unchanged in Wave 1 (0/26 broken). Gate Wave 2 `isa/` split on CI `lean4export 3.1.0` + `nanoda_lib` regeneration (or thin `LeanOS.*` re-export aliases). |
| **P1** | `isa/` split misclassifies Stage-1 OS `SecurityProof` and fails to decouple `silicon/` from `os/` | [RefinementProof.lean](https://github.com/mischa-thisness/physproof-system/blob/main/silicon/PhysProofSoC/RefinementProof.lean#L6), `Mutant08`, `BootVerification.lean`, `Sv39Mmu.lean:485-507` | Generalize `RefinementProof` & `Mutant08` off `Stage3Sv39Ipc`, keep `SecurityProof` in `os/`, and split `physproof-system` into a 4-package diamond (`isa/` ← `{silicon/, os/}` ← `integration/`). |
| **P1** | CI security & hygiene flaws: unpinned `physproof-soc` actions, 30-min Docker LibreLane over-triggering, unpinned `formalization.schema.json`, `privacy_scan.py` `/home/runner/` hits, docstring hygiene conflict | `physproof-soc/ci.yml` (`@v4`/`@stable`, no `permissions`, `PDK_ROOT: /home/runner/.ciel`), `physproof-live/ci.yml:106`, `lean-os` (457 `/--`) & `physproof-soc` (129 `/--`) | Keep `PhysProof` secret-free; SHA-pin & harden `physproof-soc` / `physproof-system` CI; gate `sky130-librelane` strictly on RTL/EDA paths; vendor `formalization.schema.json`; keep `check_lean_hygiene.py` scoped exclusively to `PhysProof`. |
| **P1** | Uncataloged tooling & OS hazards: `physproof-colab.py` (GCS cache + `cmd_sync` OOM), `colab_profiled_build.py`, `auto_stream_trace.py`, Aeneas `lake-manifest.json` clobber, `.gitignore build/`, Windows symlinks & `core.autocrlf=true` | `physproof-colab.py`, `auto_stream_trace.py`, `lean-os/ci.yml:278-280`, `os/build/` (11 tracked files) | Keeping `PhysProof` at root avoids Colab/GCS churn; patch `physproof-colab.py` (both machines) & `auto_stream_trace.py` for `soc`/`physproof-system`; isolate `os-aeneas/`; commit plain-text `lean-toolchain` copies + CI parity check; package-scoped `.gitignore` + binary `.gitattributes`. |
| **P2** | Incomplete `#riscv` → `#os` frontend mapping silently disconnects live OS WebSockets | `app.js:3916,5708,6121,6551` (`currentMode === 'riscv'`), `tooltips.js:233`, `public/llms.txt:3-22`, `worker.ts:1514-1565`, `PHYSPROOF_SYNC_URL` trailing-slash mismatch | Update WebSocket guards (`'os' || 'riscv'`), `tooltips.js`, `llms.txt`, `worker.ts`, and `wasm_and_worker.test.mjs` together in Phase 0; standardize `PHYSPROOF_SYNC_URL` without a trailing slash. |

---

## 5. Recommended Target Architecture & Staged Execution Plan

### Cohesion-Aligned 3-Repo Architecture (Sharpened Option B)

```mermaid
flowchart LR
    subgraph P_REPO["mischa-thisness/PhysProof (Pure Lean · CC0-1.0 · Zero Secrets · Root Layout)"]
        P["Layer 6: Formal Physics & Mathlib (v4.36.0 · Colab High-RAM)"]
    end

    subgraph SYS_REPO["mischa-thisness/physproof-system (Zero-Mathlib · Uniform MIT · v4.36.0)"]
        ISA["isa/ (PhysProofISA: Rv64Isa, pure Sv39Mmu, Stage3Isa, ItsCrypto)"]
        OS["os/ (LeanOS: BootProof, SecurityProof, Microkernel, Stage3Sv39Ipc, Rust)"]
        SOC["silicon/ (PhysProofSoC: RtlIr, Mac61, Landauer, SocCore, generalized Refinement)"]
        INT["integration/ (PhysProofSystem: BootVerification 8 ROMs + EmitMain)"]
        AEN["os-aeneas/ (Isolated Aeneas FirmwareRefinement)"]
        OS -->|"path = ../isa"| ISA
        SOC -->|"path = ../isa"| ISA
        INT -->|"path = ../silicon + ../os"| SOC
        INT -->|"boots 8 OS ROMs"| OS
        AEN -->|"path = ../os + aeneas"| OS
    end

    subgraph LIVE_REPO["mischa-thisness/physproof-live (MIT · CF Workers + 7 Rust/Wasm Crates)"]
        LIVE["Layers 5 & 7: nanoda_lib 0.4.33 (26+ proofs), R2/DO, Metadata v2 Dossiers"]
    end

    P -.->|"Phase 3: Pinned Lake require (subDir = isa)"| ISA
    P -->|"Webhook <webhook-id> -> sync-corpus -> R2"| LIVE
    SYS_REPO -->|"Path-filtered CI -> R2 + Wasm proofs"| LIVE
```

### Phase 0 — Stabilize In-Flight Work, Ship UI/Metadata v2 & Harden Tooling *(Zero Topology Risk)*
- **Steps:**
  1. Let Colab VM `physproof-v436-merge` finish its remaining ~2%, verify all 8 root linters in `PhysProof/Validation/RootGates.lean`, merge `deepmind_theorems_physproof` (`leanprover/lean4:v4.36.0` + `mathlib4 v4.36.0`) into `PhysProof/main`, and stop the Colab VM.
  2. Commit & push the 3 completed Metadata v2 files in `PhysProof` (`FormalizationManifest.lean`, `references.bib`, `citation_lock.json`), keeping `PhysProof` 100% pure-Lean at repo root.
  3. Commit the 40–43 completed Metadata v2 / 12-Gate Dossier files in `physproof-live` **bundled with the zero-risk Phase C UI fixes**: relabel `RISC-V` → `OS` (`#os` + `#riscv` alias), patch `app.js:3916,5708,6121,6551` WebSocket guards (`'os' || 'riscv'`), update `tooltips.js`, `index.html`, and `public/llms.txt` (`26` proofs, `1,430+` modules, SoC `0.2.0`), add the 8-layer Full-Stack Map, vendor `formalization.schema.json` locally, run `npm run verify`, and deploy via `npx wrangler deploy`.
  4. Bump `physproof-soc/lakefile.toml` `0.1.0` → `0.2.0`, fix `lean-os/ci.yml:27` (`145` → `135` step title), prune stale `PhysProof` worktrees (`cleanup_lean_metadata`, `physproof_system_on_chip`, `fix_type_inference_bug`) and untracked `lean-os` lockfiles, and sync macOS host.
  5. Patch `physproof-colab.py` (both workstations) and `auto_stream_trace.py` to support `room=soc` / `physproof-soc` / `physproof-system` and `PhysProofSoC`/`PhysProofISA` regexes.
- **Verification Gate:** `PhysProof/main` green on `v4.36.0`; `physproof-live` `npm run verify` passes 26/26 Wasm proofs + 12 dossier gates; live `#os`/`#riscv`/`#soc` + WebSockets + GitHub `SOURCE` links green; `git status --porcelain` clean across all 4 repos on both machines.
- **Rollback:** Standard single-repo `git revert` + `npx wrangler rollback`.

### Phase 1 — Wave 1 Systems Consolidation (`mischa-thisness/physproof-system`, Zero Namespace Breakage)
- **Steps:**
  1. Harden `physproof-soc` CI (`permissions: contents: read`, `persist-credentials: false`, SHA-pinned actions, normalized `PHYSPROOF_SYNC_URL`, RTL/EDA path filters on 30-min Dockerized `sky130-librelane`, allowlist `/home/runner/` if `privacy_scan.py` scans CI YAML).
  2. Create `mischa-thisness/physproof-system` (uniform MIT, lowercase kebab-case) with root `LICENSE` (MIT), `CHANGELOG.md`, unified `.gitattributes` (LF + binary rules for `*.wasm`, `*.bin`, `*.gz`, `*.woff2`, `*.gds`, `*.elf`), and package-scoped `.gitignore` (preserving the 11 tracked files in `os/build/`).
  3. Import `lean-os` → `os/` and `physproof-soc` → `silicon/` via `git subtree add` (preserving full git history). Commit identical plain-text `lean-toolchain` (`leanprover/lean4:v4.36.0`) files in root, `os/`, and `silicon/` with a CI equality check (no symlinks).
  4. Wire `silicon/lakefile.toml` to `LeanOS` via `path = "../os"` while keeping **all `LeanOS.*` module names intact** (0/26 Wasm proofs broken). Add `ci-os.yml` and `ci-silicon.yml` (`Swatinem/rust-cache`, fixed `download-artifact` `path: silicon`, RTL-gated LibreLane), provision secrets via `gh secret set`, and update `physproof-live` CI (`verify_dossiers.py` + `sync-lean-os-proofs` + repo links) to point to `physproof-system`.
- **Verification Gate:** `os/` passes 135 core + 13 Aeneas axioms + 8 QEMU ROM boots + `cargo test`; `silicon/` passes 31 axioms + 9/9 mutants + Yosys LEC + `soc-wasm`; `physproof-live` passes 26/26 Wasm proofs + 12 dossier gates; `PhysProof` and webhook `<webhook-id>` untouched.
- **Rollback:** Legacy `lean-os` and `physproof-soc` stay untouched/unarchived; rollback is pausing `physproof-system` sync triggers and reverting the single pointer PR in `physproof-live`.

### Phase 2 — Wave 2 4-Package Diamond Refactor Inside `physproof-system`
- **Steps:**
  1. Refactor `silicon/PhysProofSoC/RefinementProof.lean` and `Mutant08_Sv39BypassVaultPmpCheck.lean` to prove Sv39+PMP separation over abstract/local page-table fixtures rather than importing `LeanOS.Stage3Sv39Ipc`, relocating OS Domain-B instantiations to `BootVerification.lean`.
  2. Move Stage-1 OS PMP theorems out of `os/LeanOS/Sv39Mmu.lean` into `os/LeanOS/SecurityProof.lean` (keeping `SecurityProof` strictly in `os/`, not `isa/`). Isolate Aeneas in `os-aeneas/` (or dedicated `manifestFile` + `buildDir`) to remove `rm -f lake-manifest.json && lake update`.
  3. Add CI automation running `lean4export 3.1.0` + `nanoda_lib 0.4.33` verification on every hardware/OS proof closure and publishing verified `.ndjson.gz` bundles directly to R2 / GitHub Releases.
  4. Execute the atomic 4-package diamond split: `isa/` (`PhysProofISA`: zero deps) ← `{os/ (../isa only), silicon/ (../isa only)}` ← `integration/` (`BootVerification` + `EmitMain`: `../silicon` + `../os`), applying your chosen namespace strategy (thin `LeanOS.*` re-export shims OR canonical `PhysProofISA.*` rename + synchronized R2 proof re-export + `proofs.json` / `ci.yml` / `lean_os_superopt.py` / `verify_dossiers.py` updates).
- **Verification Gate:** `silicon/lakefile.toml` has **zero** dependency on `os/`; `integration/` boots 8/8 ROMs; `os-aeneas/` builds cleanly without clobbering `os/lake-manifest.json`; 135+13 OS + 31 SoC axioms, 9/9 mutants, Yosys LEC, and 26/26 browser `nanoda_lib` proofs pass.
- **Rollback:** Standard feature-PR revert inside `physproof-system` restoring Wave 1 green state.

### Phase 3 — Formal L6 ↔ L2/L3 Bridge & Legacy Archival
- **Steps:**
  1. Add a pinned Lake `[[require]]` in `PhysProof/lakefile.toml` referencing `https://github.com/mischa-thisness/physproof-system` at a version tag (`v0.5.0+`) with `subDir = "isa"` (and optionally `subDir = "silicon"`).
  2. Prove and kernel-check Landauer / ITS bridge theorems in `PhysProof` via `physproof-colab build`, verifying `#print axioms`, all 8 root linters, and `/lean-audit`.
  3. After 1–2 weeks of green production runs, add `"Moved to mischa-thisness/physproof-system"` README pointers and archive `mischa-thisness/lean-os` and `mischa-thisness/physproof-soc` on GitHub (leaving `lean-os v0.4.0` releases read-only), clean up legacy clones on development hosts, and update project records + `CHANGELOG.md`.
- **Rollback:** `git revert` on `PhysProof/lakefile.toml`; GitHub repo unarchive is one click if ever needed.

---

## 6. Override Playbook: If You Still Mandate the 4-in-1 Monorepo

If you prefer to **override the Council's 2–1 recommendation** and execute the 2026-12-05 locked 4-in-1 consolidation inside `mischa-thisness/PhysProof` (2026-12-05 plan), do **not** run the original Phase A–E script unmodified. Follow these mandatory hardened guardrails derived from the Pragmatic Operator + Red-Team Contrarian audits:

1. **Complete Phase 0 first** (drain `physproof-v436-merge` + Metadata v2 + stale worktrees + Phase C UI fixes).
2. **Pre-Cutover Dual-Layout Tooling Prep (before `git mv`):**
   - Patch `physproof-colab.py` (both machines) and `colab_profiled_build.py` to auto-detect `physics/PhysProof.lean` vs root `PhysProof.lean`, restrict `cmd_sync` strictly to `physics/` + `lean-toolchain` (blocking `node_modules`, `target/`, `runs/`), and update GCS `.lake/build` archive paths.
   - Patch `extract_physproof.py:918-943` to strip `physics/` prefixes from `git log --name-only` so 4,585 commits of module age/churn are preserved.
   - Patch `verify_dossiers.py`, `metadata_v2.py`, `check_lean_hygiene.py`, `sync_formalization_yaml.py`, `physproof_streamd.py`, and `auto_stream_trace.py` (subpath room routing: `os/` → `lean-os`, `silicon/` → `soc`, else `main`).
3. **Wave 1 Cutover Without Namespace Renaming:**
   - Keep `LeanOS.*` unchanged (`silicon/lakefile.toml` → `path = "../os"`) so 0/26 Wasm proofs break; defer `isa/` extraction to Wave 2.
   - Use **REUSE 3.3 (`REUSE.toml` + `LICENSES/*.txt`)** instead of a prose dual-license `LICENSE` (accepting that GitHub Licensee will still report `Other` / `NOASSERTION` and external root `lake require` / Reservoir indexing will break unless `PhysProof` stays at root).
   - Commit identical plain-text `lean-toolchain` copies (never Git symlinks), package-scoped `.gitignore`, and binary `.gitattributes`.
   - Add `cache-dependency-path: live/package-lock.json`, `Swatinem/rust-cache`, RTL-gated `sky130-librelane`, and full `verify_dossiers.py` + `dossier-*.json` R2 publishing in `ci-physics-sync.yml` (with SHA-pinned actions & `permissions: contents: read`).
   - **Atomic Cutover:** Delete GitHub webhook `id=<webhook-id>`, update `live/public/app.js` `githubUrlFor()` to prepend `physics/`, disable `worker.ts:1385` dispatch relay, push `PhysProof/main`, and immediately run `cd live && npx wrangler deploy`.
   - Guard `PhysProof.code-workspace` so local Lean LSP never boots on `physics/`.

---

## 7. Decisions Needed From You Before Execution

1. **Target Topology (Revising the 2026-12-05 monorepo plan):**
   - **(A — Council Recommended):** **3-Repo Cohesion-Aligned Architecture** (`PhysProof` [pure-Lean CC0-1.0 root] + `physproof-system` [MIT zero-Mathlib `os/` + `silicon/` → Wave 2 diamond] + `physproof-live` [MIT Observatory]).
   - **(B — Zero-Migration):** **Tightened 4-Repo Polyrepo** (preserves standalone `lean-os` brand; applies Phase 0 fixes + `RefinementProof` refactor + pinned Lake `[[require]]`).
   - **(C — Override):** **Hardened 2-Wave 4-in-1 Monorepo** (Section 6 guardrails, accepting root Reservoir/CC0-1.0/URL breakage and adding R2/DO secrets to `PhysProof`).
2. **Systems Repo Slug (if Option A):** Confirm `mischa-thisness/physproof-system` (lowercase kebab-case) and whether to archive `lean-os` and `physproof-soc` after 1–2 weeks of green production stability.
3. **Wave 2 `isa/` Namespace Compatibility:** Prefer **(a) thin `LeanOS.*` re-export shims** (permanent zero breakage for existing proof FQNs) or **(b) clean `PhysProofISA.*` rename** paired with automated CI `lean4export 3.1.0` + `nanoda_lib` R2 re-export?
4. **Phase 3 Formal Bridge Scope:** Once `PhysProof` lands `v4.36.0`, should `PhysProof/lakefile.toml` require only `subDir = "isa"` (lightest) or also `subDir = "silicon"` (direct RTL / `LandauerTile` formalization bridge)?
