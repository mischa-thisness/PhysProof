# Trust Surface & Verification Contract (`PhysProof`)

> **Schema:** `TRUST-SCHEMA-v1` · **Repo:** `mischa-thisness/PhysProof` · **Layer:** Layer 6 (Mathematical Physics, Quantum Information, Operator Theory & Metatheory) · **Status:** `ACTIVE` · **License:** `CC0-1.0`

Every claim in **PhysProof** separates pure constructive kernel deductions from classical standard-logic proofs, explicit frontier axioms, pinned compiler-evaluation boundaries, and external publication infrastructure. Human-ratified **Tier A** monotonic safety ratchets never relax under automation; **Tier B** inventory pins are stamped mechanically by `physproof-live/scripts/extract_physproof.py --stamp-trust` and cross-checked offline by `Gate 15`.

---

## 1. Tier A — Constitutional Monotonic Safety Ratchets (Human-Ratified)

Automation (`--stamp-trust`) **never** edits or relaxes this block. Any breach fails `check_lean_hygiene.py`, `RootGates.lean`, and `Gate 15` closed.

<!-- BEGIN TRUST-RATCHETS -->
| Ratchet Key | Op | Bound | Enforcing Gate |
| :--- | :---: | :---: | :--- |
| `forbidden_escape_hatches` | `==` | `0` | `check_lean_hygiene.py --vendor-audit` + `assert_native_axioms_confined` |
| `bv_decide_total` | `==` | `0` | `check_lean_hygiene.py` (`escape_hatch`) + `assert_native_axioms_confined` |
| `native_decide_ceiling` | `<=` | `24` | `check_lean_hygiene.py` (`unpinned_native_decide`) + `assert_native_axiom_count` |
| `root_linters` | `>=` | `9` | `PhysProof/Validation/RootGates.lean` (`#lint only` + `unusedPhysicsHyp`) |
| `unused_physics_hyp` | `<=` | `28` | `PhysProof/Validation/RootGates.lean` (`#guard_msgs` pinned baseline) |
| `sorry_in_defs` | `==` | `0` | `sorryInDef` linter + `assert_sorry_def_carriers_confined` |
| `vendored_axioms` | `==` | `0` | `assert_vendored_axiom_inventory_matches_env` (`vendor/elliptic-pde`, `vendor/openai-pi-exponent`, `vendor/openai-math`) |
| `vendored_sorrys` | `==` | `0` | `assert_vendored_elliptic_pde_zero_sorry` + `assert_vendored_openai_pi_exponent_zero_sorry` |
| `permanent_sorry_registry_valid` | `==` | `true` | `assert_permanent_sorry_registry_valid` (`PhysProof/Validation/PermanentSorryRegistry.lean`) |
<!-- END TRUST-RATCHETS -->

---

## 2. Tier B — Machine-Stamped Inventory Pins

<!-- BEGIN TRUST-PINS -->
| Pin Key | Value | Primary Source |
| :--- | :--- | :--- |
| `pinned_sha` | `0cfbae360d1b2c2b2ea6a746f4b0d0e2bb79b9f0` | `PhysProof` `HEAD` |
| `toolchain` | `leanprover/lean4:v4.36.0` | `lean-toolchain` |
| `mathlib_rev` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | `lake-manifest.json` |
| `lean_files` | `1759` | `check_lean_hygiene.py` lexer scan |
| `audited_decls` | `66881` | `PhysProof/Validation/RootGates.lean` |
| `unused_physics_hyp` | `28` | `PhysProof/Validation/RootGates.lean` |
| `forbidden_escape_hatches` | `0` | `check_lean_hygiene.py --vendor-audit` |
| `native_decide_hits` | `24` | `PhysProof/Foundations/ItFromBit/GapCorrectness*.lean` |
| `native_decide_files` | `6` | `check_lean_hygiene.py` (`NATIVE_DECIDE_PINNED_COUNTS`) |
| `bv_decide_hits` | `0` | `check_lean_hygiene.py` |
| `root_linters` | `9` | `PhysProof/Validation/RootGates.lean` (`8` zero-error + `1` pinned baseline) |
| `live_project_axioms` | `79` | `PhysProof/Axioms/LiveAxiomInventory.lean` |
| `retired_axioms` | `44` | `PhysProof/Validation/RootGates.lean` (`assert_axiom_retired`) |
| `permanent_sorry_modules` | `12` | `PhysProof/Validation/PermanentSorryRegistry.lean` |
| `quantum_info_cleanroom_files` | `15` | `PhysProof/QuantumInfo/**/*.lean` (`CC0-1.0`, zero `sorry`) |
| `physproof_closures` | `57` | `physproof-live/public/data/proofs.json` |
<!-- END TRUST-PINS -->

- **Headline Scope Grades**: **98** pillar headlines (`whole=56`, `clauses=22`, `special_case=1`, `conditional_on=1`, `toy_model=18`) verified at compile time across `PhysProof/Validation/HeadlineScopeLedger.lean` (`85`) and Colab-safe sharded verification roots `PhysProof/Validation/Shards/Wave{2A,2B,3}Gates.lean` (`7 + 5 + 1 = 13`).

---

## 3. Four-Stratum Epistemic & TCB Matrix

| Stratum | Axiom / Trust Basis | Scope in `PhysProof` | Independent Verification Gate |
| :--- | :--- | :--- | :--- |
| **Stratum 0 — Pure `CIC_0` (`{}`)** | Strictly `0` axioms, `0` `Quot`, `0` `opaque`, `0` `sorry` (structural reduction only; ratified in `CNL-20261214-7FEF`) | Tier-0 purified physics & neural-control closures (`ZeroAxiomKit`, `verify_all_phys_tier_zero_axiom`) | `PhysProof/Validation/RootGates.lean` (`verify_all_phys_tier_zero_axiom`) + unsuppressable `@[env_linter] tierZeroHygiene` + `nanoda_lib 0.4.33` Wasm |
| **Stratum 1 — Standard Lean CIC** | `{propext, Classical.choice, Quot.sound}` only (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`) | All `kernel_pure` theorems (`assert_pure_kernel`, `verify_all_phys_tier_kernel_pure`) and clean-room `PhysProof/QuantumInfo/` | `PhysProof/Validation/RootGates.lean` + `#print axioms` CI checks |
| **Stratum 2 — Kernel-Checked Certificates & Dual Kernels** | Lean `v4.36.0` kernel + independent Rust `ammkrn/nanoda_lib 0.4.33` over `lean4export 3.1.0` NDJSON | Exported Layer-6 proof closures re-checked in native Rust and browser Wasm32 (`https://physproof.thisness.us/#verify`); dual-kernel cross-check isolates orthogonal upstream advisories (`leanprover/lean4#17202` vs `nanoda_lib` `#94`–`#96`, `#100`–`#101`) | `physproof-live` `kernel.wasm` + `physproof-forge/guards/ndjson_pin.py` |
| **Stratum 3 — Explicit Frontier Axioms, Pinned Compiler TCB & Out-of-Kernel Transport** | Explicit quarantined project axioms (`LiveAxiomInventory.lean`), protected frontier `sorry`s (`PermanentSorryRegistry.lean`), downward-ratcheted `native_decide` allowlist confined to `GapCorrectness*`, and off-kernel Colab/CI/Cloudflare publication transport | Never silently conflated with Strata 0–2; every headline claim carries a compile-time `HeadlineScopeLedger` grade (`whole`, `clauses`, `special_case`, `conditional_on`, `toy_model`) | `assert_live_axiom_inventory_matches_env`, `assert_permanent_sorry_registry_valid`, `HeadlineScopeLedger.lean`, `check_lean_hygiene.py --vendor-audit` |

---

## 4. Nine Root Linters & Compile-Time Gate Table

| Gate / Linter | Classification | What It Enforces | Source Location |
| :--- | :--- | :--- | :--- |
| **`vacuousDecl`** | Zero-error root linter (`#lint only`) | Rejects syntactic tautologies (`a = a` on theorems and `Prop` defs), explicit `P → P`, `False → P`, and `∃ x, x = x` (strict field-only `isNolintedFieldProjection`) | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`sorryInDef`** | Zero-error root linter (`#lint only`) | Forbids `sorry` inside any `def` or `opaque`, including `_`-prefixed declarations | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`barePropField`** | Zero-error root linter (`#lint only`) | Rejects ungrounded bare `Prop` structure fields hiding unproven assumptions | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`impossibleInstance`** | Zero-error root linter (`#lint only`) | Rejects uninhabited or contradictory typeclass instances | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`synTaut`** | Zero-error root linter (`#lint only`) | Rejects syntactic tautologies across declarations | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`checkUnivs`** | Zero-error root linter (`#lint only`) | Rejects unintended universe-polymorphism escapes | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`universeBumpWitness`** | Zero-error root linter (`#lint only`) | Recursively catches bumped-universe trivialization witnesses | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`tierZeroHygiene`** | **Unsuppressable** zero-error `@[env_linter]` (`#lint only`) | Enforces pure-`CIC_0` hygiene (`0` axioms, `0` `Quot`, `0` `opaque`) on Tier-0 targets; explicitly forbids `@[nolint]` suppression (`Linter.lean:1301-1305`) | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`unusedPhysicsHyp`** | Two-sided pinned-baseline root linter (`#guard_msgs`) | Reads `val.type` binder names with point-free eta-expansion and DAG-memoized `usedEssentially` closing single- and multi-arg dead `have _ := h` / `.letE` / `let`-before-`intro` discards; ratchets downward only | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`verify_all_phys_tier_zero_axiom`** | Tier-0 `CIC_0` compile-time gate | Verifies zero `propext`, `Classical.choice`, `Quot.sound`, `Quot.lift`, `opaque`, or `sorry` across all Tier-0 declarations identically across Lean, Python, and Rust Wasm | `PhysProof/Validation/RootGates.lean` |
| **`PriorRegimeRootGate`** | Prior-regime validity gate | Runs `assert_validation_prior_regimes_clean` confirming validation regime boundaries remain consistent and non-degenerate | `PhysProof/Validation/RootGates.lean` |
| **Anti-Goodhart Confinement & Premise Probes** | Unsuppressable environment assertions | `assert_nolint_and_underscore_hyps_confined`, `assert_native_axioms_confined`, `#probe_headline_premises` (`0F5X` non-trivial witnesses in `TagRegistry.lean`), and `#probe_unconditional` | `PhysProof/Validation/RootGates.lean` · `PhysProof/Validation/TagRegistry.lean` |

---

## 5. Compiler & Kernel Escape-Hatch Ratchet

All project `.lean` files (`PhysProof.lean`, `PhysProof/**/*.lean`, `vendor/**/*.lean`, and `lakefile.*`) are audited by the nesting-aware Lean 4 lexer in `physproof-live/scripts/check_lean_hygiene.py --vendor-audit` (blocking PR gate in `.github/workflows/hygiene-gate.yml`, ignoring comments, strings, backtick `Name` literals, and narrowly scoped `@[aesop ... unsafe ...]` tactic-priority clauses):

| Escape Hatch | Ratchet Ceiling | Enforcement Gate |
| :--- | :---: | :--- |
| `@[implemented_by]` / `implemented_by` | `== 0` | `check_lean_hygiene.py` (`escape_hatch`) |
| `@[csimp]` / `csimp` | `== 0` | `check_lean_hygiene.py` (`escape_hatch`) |
| `@[extern]` / `attribute [...] extern` | `== 0` | `check_lean_hygiene.py` (`escape_hatch`) |
| Lean `unsafe` declarations / modifiers | `== 0` | `check_lean_hygiene.py` (`escape_hatch`) |
| `debug.skipKernelTC` / `skipKernelTC` / `trustedArith` | `== 0` | `check_lean_hygiene.py` (`escape_hatch`) |
| `bv_decide` / direct `Lean.ofReduceBool` / `Lean.ofReduceNat` / `Lean.trustCompiler` | `== 0` | `check_lean_hygiene.py` + `assert_native_axioms_confined` |
| `addDeclCore` / `doCheck := false` / `setEnv` / `sorryAx` / non-TCB `modifyEnv` / non-TCB `run_elab`/`initialize`/`IO.` | `== 0` | `check_lean_hygiene.py` (`escape_hatch`, `non_tcb_meta_io`) |
| `prelude` header (bare / `module prelude` / BOM) / `mkEmptyEnvironment` / `Kernel.Environment` / `toKernelEnv` / `enableInitializersExecution` (`lean4#17202`) | `== 0` | `check_lean_hygiene.py --self-test` + `rsi_guard.py verify-pin` |
| `native_decide` (`Lean.ofReduceBool` generated auxiliaries) | `<= 24` (pinned strictly to 6 `GapCorrectness*` files under `PhysProof/Foundations/ItFromBit/`, ratchets down only) | `check_lean_hygiene.py` (`unpinned_native_decide`) + `assert_native_axioms_confined` + `assert_native_axiom_count` |

Pinned per-file `native_decide` allowlist (`PhysProof/Foundations/ItFromBit/`):
- `GapCorrectnessComputation.lean`: `<= 2`
- `GapCorrectnessFrames.lean`: `<= 5`
- `GapCorrectnessStructureNative.lean`: `<= 7`
- `GapCorrectnessStructurePhase6.lean`: `<= 1`
- `GapCorrectnessStructurePhases14.lean`: `<= 1`
- `GapCorrectnessStructureScanBody.lean`: `<= 8`

---

## 6. Licensing, Vendored Isolation & Out-of-Kernel Transport

- **Clean-Room Core & Third-Party Isolation:** Repository license is `CC0-1.0`; third-party Apache-2.0 files are tracked in `LICENSES/third-party-manifest.json`; vendored `vendor/elliptic-pde/` (`41` files), `vendor/openai-pi-exponent/` (`869` files), and `vendor/openai-math/` (`8,185` `module`-sealed files across all `41` cones, verified across `RootGates.lean` + `PhysProof/Validation/Shards/Wave{2A,2B,3}Gates.lean` so every verification root stays under Linux `vm.max_map_count = 65530`) are audited for zero escape hatches, zero PII, zero `sorry`s, and zero custom axioms (`check_lean_hygiene.py --vendor-audit` + `physproof-live/scripts/verify_dossiers.py`). The retired `v4.32.2` fork `mischa-thisness/lean-quantum-info` is frozen as an archival baseline (`ARCHIVAL_BASELINE`) and is never imported by `PhysProof`.
- **Out-of-Kernel Publication Infrastructure:** Google Colab High-RAM build runners, GitHub Actions `sync-corpus`, and Cloudflare Workers/R2 observatory hosting (`physproof-live`) are publication and telemetry transport only; none can alter Lean's kernel verdict or independent `nanoda_lib` Wasm checks.
