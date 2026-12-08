# PhysProof Full-Stack Monorepo Consolidation Plan (`mischa-thisness/PhysProof`)

> [!NOTE]
> **Archived Historical Plan (Superseded 2026-12-06):** Preserved for provenance. The 4-in-1 monorepo plan below was reviewed and superseded in favor of the cohesion-aligned 3-repo stack (`PhysProof` + `physproof-system` + `physproof-live`) in [2026-12-06_physproof_monorepo_council_audit.md](../council/2026-12-06_physproof_monorepo_council_audit.md).

**Status:** Locked & Paused cleanly until in-flight `PhysProof` worktrees (`cleanup_lean_metadata` and `deepmind_theorems_physproof` [`v4.36.0`]) finish and merge into `PhysProof/main`.

---

## 1. Locked Architectural Decisions

- **Canonical GitHub Repository & Local Slug:** Promote [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof), preserving all 4,576+ commits plus full git histories of `lean-os`, `physproof-soc`, and `physproof-live`.
- **Unified Lean Toolchain:** Single root `lean-toolchain` pinned to **`leanprover/lean4:v4.36.0`** across all Lean packages (`silicon/`, `isa/`, `os/`, `physics/`), matching upstream `mathlib4` `v4.36.0` and `AeneasVerif/aeneas` `v4.36.0`.
- **Top-Level Stack Layout:**

```text
PhysProof/
├── lean-toolchain               # Single pinned leanprover/lean4:v4.36.0
├── PhysProof.code-workspace     # Multi-root VS Code / Antigravity workspace (physics, isa, os, silicon, live)
├── README.md                    # Unified 8-layer stack + closed-loop architecture + build commands
├── CHANGELOG.md                 # Monorepo changelog (Keep a Changelog 1.1.0)
├── AGENTS.md                    # Unified epistemic & operational charter (zero-PII, Colab, CI gates)
├── LICENSE                      # Dual-license index (physics/ CC0-1.0; silicon/, isa/, os/, live/ MIT)
├── .github/workflows/           # Path-filtered CI (isa, os, silicon, physics-sync, live-verify)
│
├── silicon/                     # L1–L2: PhysProofSoC RTL, Verilog-2005, Yosys LEC, SKY130A, soc-wasm (MIT, zero-Mathlib)
│   ├── lakefile.toml            #   requires PhysProofISA (path = "../isa") + LeanOS (path = "../os", boot verification)
│   ├── PhysProofSoC/            #   RtlIr, Mac61Tile, LandauerTile, SocCore, RefinementProof, BootVerification, Mutants/
│   ├── rtl/, eda/, crates/soc-wasm/, scripts/, LICENSE (MIT)
│
├── isa/                         # L3: Shared RV64GC + Stage-3 Sv39 + 8-PMP + F_{2^61-1} Contract (MIT, zero-Mathlib)
│   ├── lakefile.toml            #   zero dependencies; lean_lib PhysProofISA
│   ├── PhysProofISA/            #   Rv64Isa, SecurityProof, ItsCrypto, Sv39Mmu, Stage3Isa
│   └── LICENSE (MIT)
│
├── os/                          # L4: Boot ROMs, Rust Firmware + Aeneas, Stage-3 Microkernel, rustc Validation (MIT, zero-Mathlib)
│   ├── lakefile.toml            #   requires PhysProofISA (path = "../isa"); lean_lib LeanOS
│   ├── lakefile-aeneas.toml     #   adds AeneasVerif/aeneas rev 7d2dc399 for Firmware & FirmwareRefinement
│   ├── LeanOS/                  #   BootProof, Microkernel, P61Rv64Mac, Stage3Sv39Ipc, RustcValidation, Firmware*
│   ├── firmware/, scripts/, LICENSE (MIT)
│
├── physics/                     # L6: PhysProof Lean 4 + Mathlib Corpus (CC0-1.0, Colab High-RAM builds)
│   ├── lakefile.toml            #   requires mathlib v4.36.0 (+ optional future path = "../silicon" / "../isa" bridge!)
│   ├── PhysProof.lean, PhysProof/, vendor/lean-quantuminfo/, formalization.yaml
│   └── LICENSE (CC0-1.0), LICENSES/, NOTICE.md
│
└── live/                        # L5/L7: Independent nanoda_lib Wasm Kernel + https://physproof.thisness.us (MIT)
    ├── wrangler.jsonc, package.json, src/, public/, crates/, scripts/, tests/
    └── LICENSE (MIT)
```

- **Aeneas Strategy:** Keep upstream `AeneasVerif/aeneas` (`v4.36.0`) isolated in `os/lakefile-aeneas.toml` (zero drag on default builds; do not rebuild Charon/Aeneas from scratch).
- **Per-Package Licenses:** `physics/` remains `CC0-1.0`; `silicon/`, `isa/`, `os/`, and `live/` remain `MIT`; root `LICENSE` documents the exact boundary.
- **Legacy Repo Disposition:** Archive `mischa-thisness/lean-os`, `mischa-thisness/physproof-soc`, and `mischa-thisness/physproof-live` on GitHub with `"Moved to mischa-thisness/PhysProof"` README pointers **only after** monorepo CI, Colab, and `https://physproof.thisness.us` are verified 100% green. Leave `PhysProof-early` (archived), `physproof-site` (archived), `lean-quantum-info` (upstream fork), and `pequalnp-proofs` (external project) untouched.

---

## 2. Pre-Execution Gate (Must Be Green Before Starting)

1. Confirm both in-flight `PhysProof` worktrees have merged cleanly into `PhysProof/main` and their Colab builds are stopped/idle:
   - `cleanup_lean_metadata` (metadata cleanup across 1,400 files)
   - `deepmind_theorems_physproof` (`leanprover/lean4:v4.36.0` + `mathlib4 v4.36.0` upgrade)
2. Verify `git status` is clean, `lean-toolchain` reads `leanprover/lean4:v4.36.0`, and `PhysProof` builds cleanly on Colab `v4.36.0`.
3. Confirm clean `main` checkouts for `lean-os`, `physproof-soc`, and `physproof-live` (and remove untracked build artifacts before import).

---

## 3. Step-by-Step Execution Sequence

### Phase A — History-Preserving Monorepo Assembly
1. Inside the `PhysProof` repository root, move existing `PhysProof` root corpus files (`PhysProof.lean`, `PhysProof/`, `vendor/`, `lakefile.toml`, `lake-manifest.json`, `formalization.yaml`, `LICENSE`, `LICENSES/`, `NOTICE.md`) into `physics/` via `git mv` (preserving 100% file rename history), keeping root `lean-toolchain` (`leanprover/lean4:v4.36.0`) and symlinking/copying `physics/lean-toolchain` so `lake` works from both root and `physics/`.
2. Import full commit histories with `git subtree add` (zero lost commits, zero PII):
   - `lean-os` `main` → `os/`
   - `physproof-soc` `main` → `silicon/`
   - `physproof-live` `main` → `live/`

### Phase B — Extract Shared `isa/` Layer & Verify Zero-Mathlib Core
1. Create `isa/` (`lakefile.toml` declaring zero-dependency `PhysProofISA`) and `git mv` the 5 shared contract modules out of `os/LeanOS/` into `isa/PhysProofISA/`:
   - `Rv64Isa.lean`, `SecurityProof.lean`, `ItsCrypto.lean`, `Sv39Mmu.lean`, `Stage3Isa.lean`
   - Update module namespaces cleanly (`PhysProofISA.*`), and check whether `RefinementProof.lean` / `Mutant08` only need Stage-3 constants moved into `PhysProofISA.Stage3Isa` so `silicon/`'s hardware core depends **exclusively on `path = "../isa"`** (while `BootVerification` / `EmitMain` import `path = "../os"` to boot the 8 OS ROMs).
2. Wire local Lake path dependencies:
   - `os/lakefile.toml` & `os/lakefile-aeneas.toml` → `[[require]] name = "PhysProofISA" path = "../isa"`
   - `silicon/lakefile.toml` → `[[require]] name = "PhysProofISA" path = "../isa"` (+ `LeanOS` `path = "../os"` for `BootVerification` & `emit_soc`)
   - Bump `silicon/lakefile.toml` version `0.1.0` → `0.2.0` to match `CHANGELOG.md` and `build/soc.json`.
3. Update relative script paths (`os/scripts/`, `silicon/scripts/`) and run full local verification:
   - `isa/`: `lake build` + `#print axioms` gate (`0 sorryAx`, `0 ofReduceBool`, `0` custom axioms)
   - `os/`: `lake build` + full 148-theorem axiom gate + `cargo test` + `extract_rustc_rv64.py` live `rustc` parity + 8/8 ROM QEMU `virt` boot
   - `silicon/`: `lake build` + 31-theorem axiom gate + **9/9 failing HW mutants** + `crates/soc-wasm` `cargo test` + `emit_soc` Verilog-2005 emission
   - Re-export any renamed `nanoda_lib` Wasm proof bundles if theorem names moved from `LeanOS.*` to `PhysProofISA.*`, keeping all **21 in-browser Wasm proofs** passing in `nanoda_lib 0.4.33`.

### Phase C — Observatory UI Rebrand & Zero-Drift Local Wiring (`live/`)
1. Rebrand [`live/public/index.html`](https://github.com/mischa-thisness/physproof-live/blob/main/public/index.html) and `live/public/app.js`:
   - Relabel **`RISC-V`** tab → **`OS`** (`#os`, keeping `#riscv` as a permanent backward-compatible alias).
   - Order nav clearly by stack + observatory: **`PHYSICS`** (`INDEX` · `GRAPH`) · **`OS`** (`#os` / `#riscv`) · **`SILICON`** (`#soc`) · **`LIVE`** (all 3 rooms: Physics + OS + Silicon) · **`TELEMETRY`** · **`VERIFY KERNEL (21)`**.
   - Fix stale header copy (`1,422-Module`, `LIVE` tooltip omitting Silicon, `VERIFY KERNEL` tooltip claiming PhysProof-only) and add a compact **Full-Stack Map** showing the 8-layer closed loop.
2. Refresh `live/public/data/soc.json` from `silicon/build/soc.json` (`0.2.0`) and `live/public/data/lean-os.json` from `os/build/lean-os.json`, and point `live/scripts/extract_physproof.py` / `check_lean_hygiene.py` directly at `../physics`.
3. Run `cd live && npm run verify` (all 6 Rust/Wasm crates + TypeScript check + unit tests + zero-PII privacy scan).

### Phase D — Unified Root Docs, Path-Filtered CI, Secrets & Colab Tooling
1. Author root `README.md` (with full-stack diagram, per-layer commands, and AI Authorship & Provenance disclosure), root `CHANGELOG.md`, root `AGENTS.md`, root `LICENSE`, and `PhysProof.code-workspace`.
2. Add **path-filtered GitHub Actions workflows** in `.github/workflows/`:
   - `ci-isa-os.yml` (`paths: ['isa/**', 'os/**', 'lean-toolchain']`): 15s zero-Mathlib Lean + axiom gate + `rustc` parity + Aeneas + QEMU `virt` + publish `riscv/lean-os.json`
   - `ci-silicon.yml` (`paths: ['isa/**', 'os/**', 'silicon/**', 'lean-toolchain']`): zero-Mathlib Lean + 31 axioms + 9/9 mutants + Yosys LEC + `soc.wasm` + SKY130A LibreLane + publish `soc/*`
   - `ci-physics-sync.yml` (`paths: ['physics/**']`): validate `formalization.yaml` + anti-bloat hygiene + extract `physproof.bin`/`graph.bin`/`tags.json`/`meta.json` directly from `physics/` (no cross-repo `repository_dispatch` needed!) + publish to R2
   - `ci-live.yml` (`paths: ['live/**']`): Rust Wasm SIMD128 build + `npm run verify`
3. Copy GitHub Actions secrets/vars (`PHYSPROOF_SYNC_TOKEN`, `PHYSPROOF_LIVE_TOKEN`, `PHYSPROOF_SYNC_URL`) into `mischa-thisness/PhysProof` via `gh secret set` (zero printed secrets).
4. Update `physproof-colab.py` across development hosts to support monorepo `physics/` subdir (`lake -d physics`, excluding `live/node_modules` and `target/`, adding `'soc'` to `--stream-room` choices).

### Phase E — Push, Deploy Live, Verify End-to-End, Then Archive Legacy Repos
1. Push SSH-signed commits to `mischa-thisness/PhysProof` `main`.
2. Deploy `live/` via `wrangler deploy` to `https://physproof.thisness.us` and verify live in browser: all views (`INDEX`, `GRAPH`, `OS` / `#os` + `#riscv` redirect, `SILICON` / `#soc`, `LIVE`, `TELEMETRY`) + all 21 `nanoda_lib` Wasm proofs + zero console errors.
3. Verify ALL path-filtered GitHub Actions runs green on `mischa-thisness/PhysProof` and run a smoke build via `physproof-colab`.
4. **Only after 100% green verification:**
   - Commit concise `"Moved to mischa-thisness/PhysProof"` README notices and archive `mischa-thisness/lean-os`, `mischa-thisness/physproof-soc`, and `mischa-thisness/physproof-live` on GitHub.
   - Sync all development checkouts and update the local `physproof-colab` helper.
   - Update project architecture documentation to reflect the canonical repository layout.
