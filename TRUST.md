# Trust Surface & Verification Contract (`PhysProof`)

Every claim in **PhysProof** (`mischa-thisness/PhysProof`, Layer 6) separates what is kernel-checked by Lean 4 from explicit frontier axioms, pinned compiler-evaluation boundaries, and external publication infrastructure. Every item below maps to a concrete, automated verification gate.

## 1. Foundational Kernel & Standard Axioms

| Component | Scope | Automated Verification Gate |
| :--- | :--- | :--- |
| **Lean 4 Kernel & GMP** | `leanprover/lean4:v4.36.0` (`lean-toolchain`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `TauCeti` `v4.36.0`, `PhysProofISA` & `PhysProofSoC` (`physproof-system` `v0.7.0+` companion; pinned `isa/`+`silicon/` `v0.6.0` rev `1a09ef11`) | `lake build PhysProof` (offloaded to Google Colab High-RAM via `physproof-colab`) |
| **Standard Logic Axioms** | `{propext, Classical.choice, Quot.sound}` only for all `kernel_pure` theorems (`543` root `assert_pure_kernel` guards; `23,000+` repo-wide) | `PhysProof/Validation/RootGates.lean` (`assert_pure_kernel`, `verify_all_phys_tier_kernel_pure`) |
| **Independent Rust Kernel (`nanoda_lib 0.4.33`)** | Exported featured Layer-6 proof closures via Lean `v4.36.0` built-in `bin/leanexport` (emitting `format.version = "3.1.0"` NDJSON) checked independently in native Rust and in-browser Wasm32 (`https://physproof.thisness.us/#verify`); dual-kernel cross-check isolates orthogonal upstream advisories (`nanoda_lib 0.4.33` constructs `Bool.true` with an empty universe-level slice and rejects `leanprover/lean4#17202`, while Lean `v4.36.0` rejects upstream `nanoda_lib` issues `#94`–`#96`, `#100`–`#101`) | `physproof-live` `kernel.wasm` & CI closure check |

## 2. Explicit Project Axioms & Protected Frontier `sorry`s

PhysProof enforces **typed `sorry` / explicit axiom quarantine over weakened theorem statements**:

| Stratum | Pinned Baseline | Automated Verification Gate |
| :--- | :--- | :--- |
| **Live Project Axioms** | **79** (`13` Mathlib debt, `54` frontier research, `12` unlisted) — exact two-sided equality with the Lean environment | `assert_live_axiom_inventory_matches_env` in `PhysProof/Validation/RootGates.lean` + `PhysProof/Axioms/LiveAxiomInventory.lean` |
| **Vendored Axioms (`vendor/elliptic-pde/`, `vendor/openai-pi-exponent/`)** | **0** (`vendor/elliptic-pde/` and `vendor/openai-pi-exponent/` also `0` `sorry`s) | `assert_vendored_axiom_inventory_matches_env` + `assert_vendored_elliptic_pde_zero_sorry` + `assert_vendored_openai_pi_exponent_zero_sorry` in `PhysProof/Validation/RootGates.lean` |
| **Retired Axioms** | **44** permanently locked unique retired axiom names (forbids silent re-introduction) | `assert_axiom_retired` guards in `PhysProof/Validation/RootGates.lean` |
| **Protected Permanent-`sorry` Modules** | **12** research-frontier modules (forbids silent weakening or unapproved discharge) | `assert_permanent_sorry_registry_valid` in `PhysProof/Validation/PermanentSorryRegistry.lean` |
| **Sorry-Carrying Definitions & Opaques** | **0** | `assert_sorry_def_carriers_confined to` + `sorryInDef` linter in `PhysProof/Validation/RootGates.lean` |
| **Headline Scope Grades** | **50** pillar headlines (`whole=27`, `clauses=4`, `conditional_on=1`, `toy_model=18`), compile-time checked against exact kernel axiom closures | `PhysProof/Validation/HeadlineScopeLedger.lean` + `#probe_headline_premises` (`0` refutable, `0` bumped-universe) + `check_lean_hygiene.py` parity check |

## 3. Compiler & Kernel Escape-Hatch Ratchet

All project `.lean` files (`PhysProof.lean`, `PhysProof/**/*.lean`, `vendor/**/*.lean`, and `lakefile.*`) are audited by the nesting-aware Lean 4 lexer in `physproof-live/scripts/check_lean_hygiene.py --vendor-audit` (enforced as a blocking PR CI gate in `.github/workflows/hygiene-gate.yml`, ignoring block/line comments, string literals, backtick `Name` literals, and narrowly scoped `@[aesop ... unsafe ...]` tactic-priority clauses):

| Escape Hatch | Pinned Ceiling | Enforcement Gate |
| :--- | :---: | :--- |
| `@[implemented_by]` / `implemented_by` | **0** | `check_lean_hygiene.py` (`escape_hatch`) |
| `@[csimp]` / `csimp` | **0** | `check_lean_hygiene.py` (`escape_hatch`) |
| `@[extern]` / `attribute [...] extern` | **0** | `check_lean_hygiene.py` (`escape_hatch`) |
| Lean `unsafe` declarations / modifiers | **0** | `check_lean_hygiene.py` (`escape_hatch`) |
| `debug.skipKernelTC` / `skipKernelTC` | **0** | `check_lean_hygiene.py` (`escape_hatch`) |
| `trustedArith` | **0** | `check_lean_hygiene.py` (`escape_hatch`) |
| `bv_decide` / direct `Lean.ofReduceBool` / `Lean.ofReduceNat` / `Lean.trustCompiler` | **0** | `check_lean_hygiene.py` (`escape_hatch`) + `assert_native_axioms_confined` (`PhysProof/Axioms/LiveAxiomInventory.lean`) |
| `addDeclCore` / `doCheck := false` / `setEnv` / `sorryAx` / non-TCB `modifyEnv` / non-TCB `run_elab`/`initialize`/`IO.` | **0** | `check_lean_hygiene.py` (`escape_hatch`, `non_tcb_meta_io`) |
| `prelude` header (bare / `module prelude` / BOM) / `mkEmptyEnvironment` / `Kernel.Environment` / `toKernelEnv` / `enableInitializersExecution` (`lean4#17202` hardening) | **0** | `check_lean_hygiene.py` (`escape_hatch`, `lakefile_escape_hatch`, `--self-test`) + `rsi_guard.py` (`verify-pin` fail-closed) + `physproof-live` negative-control tests |
| `native_decide` (`Lean.ofReduceBool` generated auxiliaries) | **24** (strictly pinned per file across 6 `GapCorrectness*` files; ratchets down only) | `check_lean_hygiene.py` (`unpinned_native_decide`) + `assert_native_axioms_confined` + `assert_native_axiom_count` (`PhysProof/Util/AssertNativeCount.lean`) |

Pinned `native_decide` allowlist (all isolated to `PhysProof/Foundations/ItFromBit/`):
- `GapCorrectnessComputation.lean`: `<= 2`
- `GapCorrectnessFrames.lean`: `<= 5`
- `GapCorrectnessStructureNative.lean`: `<= 7`
- `GapCorrectnessStructurePhase6.lean`: `<= 1`
- `GapCorrectnessStructurePhases14.lean`: `<= 1`
- `GapCorrectnessStructureScanBody.lean`: `<= 8`

## 4. Semantic Honesty Linters & Provenance Gates

- **8 Root Linters & Anti-Goodhart Confinement (`PhysProof/Linter.lean` + `PhysProof/Validation/RootGates.lean`):** `7` zero-error linters (`vacuousDecl` including syntactic tautologies `a = a` on theorems and `Prop` defs, explicit `P → P`, `False → P`, and `∃ x, x = x`, with strict field-only `isNolintedFieldProjection`; `sorryInDef` covering `def` and `opaque` including `_`-prefixed declarations; `barePropField`; `impossibleInstance`; `synTaut`; `checkUnivs`; recursive `universeBumpWitness`), `1` two-sided pinned-baseline linter (`unusedPhysicsHyp` reading `val.type` binder names with point-free eta-expansion and DAG-memoized `usedEssentially` closing single- and multi-arg dead `have _ := h` / `.letE` / `let`-before-`intro` discards, ratcheting down as statements are strengthened), plus unsuppressable `assert_nolint_and_underscore_hyps_confined` (pinning exact `17` `@[nolint]`, `176` `_`-prefixed explicit `Prop` theorem binders, and `14` unused anonymous/macro explicit `Prop` binders) and `assert_native_axioms_confined` (pinning `24` generated native axioms strictly to `6` `GapCorrectness*` files and `0` `bv_decide`/direct compiler-trust refs).
- **Premise & Unconditional Probes:** `#probe_headline_premises` (`0F5X` non-trivial witnesses in `TagRegistry.lean`, rejecting circular/refutable/`sorryAx` witnesses) and `#probe_unconditional` (`#guard_msgs` pinned).
- **Licensing & Third-Party Isolation:** Repository is `CC0-1.0`; all third-party Apache-2.0 files live under `PhysProof/ThirdParty/` (or annotated files) and are locked in `LICENSES/third-party-manifest.json`; vendored `vendor/elliptic-pde/` (Apache-2.0, `41` files, `0` `sorry`s, `0` axioms) and `vendor/openai-pi-exponent/` (Apache-2.0, `869` files, `0` `sorry`s, `0` axioms) are audited for zero escape hatches, zero PII, zero `sorry`s, and strict sub-license parity via `check_lean_hygiene.py --vendor-audit` + `physproof-live/scripts/verify_dossiers.py` (14-Gate offline provenance verifier).
- **Explicit Out-of-Kernel Infrastructure:** Google Colab High-RAM build runners, GitHub Actions `sync-corpus` CI, and Cloudflare Workers/R2 observatory hosting (`physproof-live`) are publication/telemetry transport only; none can alter Lean's kernel verdict or independent `nanoda_lib` Wasm checks.
