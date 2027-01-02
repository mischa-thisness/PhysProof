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
| `native_decide_ceiling` | `<=` | `0` | `check_lean_hygiene.py` (`unpinned_native_decide`) + `assert_native_axioms_confined` |
| `root_linters` | `>=` | `9` | `PhysProof/Validation/RootGates.lean` (`#lint only` + `unusedPhysicsHyp`) |
| `unused_physics_hyp` | `<=` | `7` | `PhysProof/Validation/RootGates.lean` (`#guard_msgs` pinned baseline) |
| `sorry_in_defs` | `==` | `0` | `sorryInDef` linter + `assert_sorry_def_carriers_confined` |
| `vendored_axioms` | `==` | `0` | `assert_vendored_axiom_inventory_matches_env` (`vendor/elliptic-pde`, `vendor/openai-pi-exponent`, `vendor/openai-math`, `vendor/openai-cosmic-censorship`, `vendor/os-reconstruction`, `vendor/gaussian-field`) |
| `vendored_sorrys` | `==` | `0` | `assert_vendored_elliptic_pde_zero_sorry` + `assert_vendored_openai_pi_exponent_zero_sorry` + `assert_vendored_reconstruction_zero_sorry` |
| `permanent_sorry_registry_valid` | `==` | `true` | `assert_permanent_sorry_registry_valid` (`PhysProof/Validation/PermanentSorryRegistry.lean`) |
<!-- END TRUST-RATCHETS -->

---

## 2. Tier B — Machine-Stamped Inventory Pins

<!-- BEGIN TRUST-PINS -->
| Pin Key | Value | Primary Source |
| :--- | :--- | :--- |
| `pinned_sha` | `a3418d307259403f0cf826dbaf59ae32a127101e` | `PhysProof` verified Lean baseline (`HEAD` metadata sync) |
| `toolchain` | `leanprover/lean4:v4.37.0` | `lean-toolchain` |
| `mathlib_rev` | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | `lake-manifest.json` |
| `lean_files` | `1849` | `check_lean_hygiene.py` lexer scan |
| `audited_decls` | `94330` | `PhysProof/Validation/RootGates.lean` |
| `unused_physics_hyp` | `4` | `PhysProof/Validation/RootGates.lean` |
| `forbidden_escape_hatches` | `0` | `check_lean_hygiene.py --vendor-audit` |
| `native_decide_hits` | `0` | `check_lean_hygiene.py` (`NATIVE_DECIDE_PINNED_COUNTS`) |
| `native_decide_files` | `0` | `check_lean_hygiene.py` (`NATIVE_DECIDE_PINNED_COUNTS`) |
| `bv_decide_hits` | `0` | `check_lean_hygiene.py` |
| `root_linters` | `11` | `PhysProof/Validation/RootGates.lean` (`9` zero-error + `2` pinned baseline + `2` `#ratchet_*`) |
| `live_project_axioms` | `17` | `PhysProof/Axioms/LiveAxiomInventory.lean` |
| `retired_axioms` | `106` | `PhysProof/Validation/RootGates.lean` (`assert_axiom_retired`) |
| `permanent_sorry_modules` | `10` | `PhysProof/Validation/PermanentSorryRegistry.lean` |
| `quantum_info_cleanroom_files` | `19` | `PhysProof/QuantumInfo/**/*.lean` (`CC0-1.0`, zero `sorry`) |
| `physproof_closures` | `97` | `physproof-live/public/data/proofs.json` |
<!-- END TRUST-PINS -->

- **Headline Scope Grades**: **512** pillar headlines (`whole=143`, `clauses=150`, `special_case=181`, `conditional_on=0`, `toy_model=28`, `refutes=10`) verified at compile time across `PhysProof/Validation/HeadlineScopeLedger.lean` (`461`) and the 14 sharded verification roots `PhysProof/Validation/Shards/Wave{1,2A,2A2,2B,2B2,2C,2Empirical,3,4Newtonian,4CurvatureKraft,4Survival}Gates.lean` (`23 + 4 + 3 + 2 + 1 + 2 + 0 + 1 + 6 + 3 + 1 = 46`) + `DeepMindGates.lean` (`3`) + `DeepMindCoreGates.lean` (`0`) + `CosmicCensorshipGates.lean` (`2`).

---

## 3. Four-Stratum Epistemic & TCB Matrix

| Stratum | Axiom / Trust Basis | Scope in `PhysProof` | Independent Verification Gate |
| :--- | :--- | :--- | :--- |
| **Stratum 0 — Pure `CIC_0` (`{}`)** | Strictly `0` axioms, `0` `Quot`, `0` `opaque`, `0` `sorry` (structural reduction only; ratified in `CNL-20261214-7FEF`) | Tier-0 purified physics & neural-control closures (`ZeroAxiomKit`, `verify_all_phys_tier_zero_axiom`) | `PhysProof/Validation/RootGates.lean` (`verify_all_phys_tier_zero_axiom`) + unsuppressable `@[env_linter] tierZeroHygiene` + `nanoda_lib 0.4.33` Wasm |
| **Stratum 1 — Standard Lean CIC** | `{propext, Classical.choice, Quot.sound}` only (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`) | All `kernel_pure` theorems (`assert_pure_kernel`, `verify_all_phys_tier_kernel_pure`) and clean-room `PhysProof/QuantumInfo/` | `PhysProof/Validation/RootGates.lean` + `#print axioms` CI checks |
| **Stratum 2 — Kernel-Checked Certificates & Dual Kernels** | Lean `v4.37.0` kernel + independent Rust `ammkrn/nanoda_lib 0.4.33` (pre-flight hardened) + Aeneas-verified `con-ron --verified` over `lean4export 3.1.0` NDJSON | Exported Layer-6 proof closures re-checked in native Rust, Lean Kernel Arena (`con-ron`/`con-leche`), and browser Wasm32 (`https://physproof.thisness.us/#verify`); pre-flight guards mitigate `leanprover/lean4#17202` plus `v4.37.0` fixes `#17054`/`#17051` and `nanoda_lib` `#94`–`#96`, `#100`–`#102` (fail-closed JSON without Wasm abort) | `physproof-live` `kernel.wasm` + `physproof-forge/guards/ndjson_pin.py` + `public/data/epistemic_manifest.json` (`in-toto v1.2` / `SLSA v1.2`) |
| **Stratum 3 — Explicit Frontier Axioms & Out-of-Kernel Transport** | Explicit quarantined project axioms (`LiveAxiomInventory.lean`), protected frontier `sorry`s (`PermanentSorryRegistry.lean`), `0` `native_decide` across all `2,319` project + `15,541` vendored files (`17,860` total), and off-kernel Colab/CI/Cloudflare publication transport | Never silently conflated with Strata 0–2; every headline claim carries a compile-time `HeadlineScopeLedger` grade (`whole`, `clauses`, `special_case`, `conditional_on`, `toy_model`, `refutes`) | `assert_live_axiom_inventory_matches_env`, `assert_permanent_sorry_registry_valid`, `HeadlineScopeLedger.lean`, `check_lean_hygiene.py --vendor-audit` |

---

## 4. Eleven Root Linters & Compile-Time Gate Table

`PhysProof/Linter.lean` defines **10** custom `@[env_linter]` checks (`vacuousDecl`, `sorryInDef`, `barePropField`, `checkUnivs`, `universeBumpWitness`, `unusedPhysicsHyp`, `tierZeroHygiene`, `unusedPhysicsDataBinder`, `partialDomainJunk`, `opaquePropField`). `PhysProof/Validation/RootGates.lean` runs **11** `#lint only` root linters (**9** zero-error — `7` from `Linter.lean` + `2` Batteries `impossibleInstance`/`synTaut` — plus **2** `#guard_msgs`-pinned downward ratchets `unusedPhysicsHyp` and `unusedPhysicsDataBinder`) alongside **2** `#ratchet_*` gates (`#ratchet_partial_domain_junk` and `#ratchet_simp_and_mathlib_instances`) across `94,330` audited + `83,254` auto-generated declarations.

| Gate / Linter | Classification | What It Enforces | Source Location |
| :--- | :--- | :--- | :--- |
| **`vacuousDecl`** | Zero-error root linter (`#lint only`) | Rejects syntactic tautologies (`a = a` on theorems and `Prop` defs), explicit `P → P`, `False → P`, and `∃ x, x = x` (strict field-only `isNolintedFieldProjection`) | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`sorryInDef`** | Zero-error root linter (`#lint only`) | Forbids `sorry` inside any `def` or `opaque`, including `_`-prefixed declarations | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`barePropField`** | Zero-error root linter (`#lint only`) | Rejects ungrounded bare `Prop` structure fields hiding unproven assumptions | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`impossibleInstance`** | Zero-error root linter (`#lint only`) | Rejects uninhabited or contradictory typeclass instances | `Batteries` · `PhysProof/Validation/RootGates.lean` |
| **`synTaut`** | Zero-error root linter (`#lint only`) | Rejects syntactic tautologies across declarations | `Batteries` · `PhysProof/Validation/RootGates.lean` |
| **`checkUnivs`** | Zero-error root linter (`#lint only`) | Rejects unintended universe-polymorphism escapes | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`universeBumpWitness`** | Zero-error root linter (`#lint only`) | Recursively catches bumped-universe trivialization witnesses | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`tierZeroHygiene`** | **Unsuppressable** zero-error `@[env_linter]` (`#lint only`) | Enforces pure-`CIC_0` hygiene (`0` axioms, `0` `Quot`, `0` `opaque`) on Tier-0 targets; explicitly forbids `@[nolint]` suppression | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`opaquePropField`** | **Unsuppressable** zero-error `@[env_linter]` (`#lint only`) | Reports structures and classes whose type or fields mention a project `opaque` proposition, also through project definitions and inductive wrappers. It does not see a placeholder declared as a plain `axiom`, a theorem that takes the placeholder as a hypothesis, or an inductive type that is not a class | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`unusedPhysicsHyp`** | Two-sided pinned-baseline root linter (`#lint only`, `#guard_msgs`) | Reads `val.type` binder names with point-free eta-expansion and DAG-memoized `usedEssentially` closing single- and multi-arg dead `have _ := h` / `.letE` / `let`-before-`intro` discards; pinned at `4` findings and ratchets downward only | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`unusedPhysicsDataBinder`** | Two-sided pinned-baseline root linter (`#lint only`, `#guard_msgs`) | Flags unused non-`Prop` data binders across theorem signatures; pinned at `25` findings across `94,330` audited declarations and ratchets downward only | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`partialDomainJunk` / `#ratchet_partial_domain_junk`** | Custom `@[env_linter]` + file-pinned ratchet | Flags unguarded total-by-convention partial operations (`/`, `⁻¹`, `Real.log`, `Real.sqrt`, `Nat` subtraction) in statements against `3,291` named pins in `PhysProof/Validation/pins/partial_domain_junk.txt` | `PhysProof/Linter.lean` · `PhysProof/Validation/RootGates.lean` |
| **`#ratchet_simp_and_mathlib_instances`** | Simp & Mathlib-instance ceiling ratchet | Locks global `@[simp]` and Mathlib-typeclass instance counts (`simpAll = 6,007`, `userSimpAll = 3,912`, `mathlibInstAll = 602`) against silent tactic-surface drift | `PhysProof/Validation/RootGates.lean` |
| **`verify_all_phys_tier_zero_axiom`** | Tier-0 `CIC_0` compile-time gate | Verifies zero `propext`, `Classical.choice`, `Quot.sound`, `Quot.lift`, `opaque`, or `sorry` across all Tier-0 declarations identically across Lean, Python, and Rust Wasm | `PhysProof/Validation/RootGates.lean` |
| **`PriorRegimeRootGate`** | Prior-regime validity gate | Runs `assert_validation_prior_regimes_clean` confirming validation regime boundaries remain consistent and non-degenerate | `PhysProof/Validation/RootGates.lean` |
| **Anti-Goodhart Confinement & Premise Probes** | Unsuppressable environment assertions | `assert_nolint_and_underscore_hyps_confined`, `assert_native_axioms_confined`, `#probe_headline_premises` (`461` root headlines probed: `0` refutable, `0` bumped, `450/450` root premise heads witnessed; `273` root + `34` sharded = `307` `0F5X` witnesses), and `#probe_unconditional` | `PhysProof/Validation/RootGates.lean` · `PhysProof/Validation/TagRegistry.lean` |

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
| `addDeclCore` / `doCheck := false` / `setEnv` / `sorryAx` / non-TCB `modifyEnv` / non-TCB `run_elab`/`initialize`/`IO.` | `== 0` | `check_lean_hygiene.py` (`escape_hatch`, `non_tcb_meta_io`); one exception, for the last three only: 63 vendored files of OpenAI with proof commands of their own, named in `physproof-live/scripts/vendor_exceptions/` with their checksums, as long as the whole folder is the one that Lean’s kernel checked |
| `prelude` header (bare / `module prelude` / BOM) / `mkEmptyEnvironment` / `Kernel.Environment` / `toKernelEnv` / `enableInitializersExecution` (`lean4#17202`) | `== 0` | `check_lean_hygiene.py --self-test` + `rsi_guard.py verify-pin` |
| `native_decide` (`Lean.ofReduceBool` generated auxiliaries) | `== 0` (burned down permanently from `24 -> 0` across all 6 `GapCorrectness*` files) | `check_lean_hygiene.py` (`unpinned_native_decide`) + `assert_native_axioms_confined` |

All `24` legacy `native_decide` invocations across `PhysProof/Foundations/ItFromBit/GapCorrectness*.lean` have been eliminated and replaced by pure-kernel symbolic BF execution (`NATIVE_DECIDE_PINNED_COUNTS = {}`, `pinnedNativeAxiomCounts = #[]`).

---

## 6. Licensing, Vendored Isolation & Out-of-Kernel Transport

- **Clean-Room Core & Third-Party Isolation:** Repository license is `CC0-1.0`; third-party Apache-2.0 files (`338`) are tracked in `LICENSES/third-party-manifest.json`; vendored `vendor/elliptic-pde/` (`41` files), `vendor/openai-pi-exponent/` (`869` files), and `vendor/openai-math/` (`9,616` `module`-sealed files: all `41` cones, Newton’s gravity and two smaller works) and `vendor/openai-cosmic-censorship/` (`4,298` files), alongside `265` `module`-mode project files and verified across `RootGates.lean` + all `14/14` sharded verification roots under `PhysProof/Validation/Shards/` so every verification root stays under Linux `vm.max_map_count = 65530` despite Lean `v4.37.0`'s 5-file `.ir`/`.ir.sig` split, are audited for zero escape hatches (with the named exception in §5), zero PII, zero `sorry`s, and zero custom axioms (`check_lean_hygiene.py --vendor-audit` + `physproof-live/scripts/verify_dossiers.py`). **`7/14` `module`-Mode Shards & `module`-TCB Trust Boundary:** The `7` non-`module` shards (`Wave1Gates`, `Wave2EmpiricalGates`, `DeepMindGates`, `DeepMindCoreGates`, `CosmicCensorshipGates`, `Wave4CurvatureKraftGates`, `Wave4SurvivalGates`) and `RootGates` retain full `.olean.private` `kenv` visibility; the `7/14` `module`-mode shards (`Wave2AGates`, `Wave2A2Gates`, `Wave2BGates`, `Wave2B2Gates`, `Wave2CGates`, `Wave3Gates`, `Wave4NewtonianGates`) import their bridge modules via non-transitive `import all` (including `Wave3Gates` → `import all StrongKadisonKastlerBridge`), keeping peak Linux VMAs safely below `65,530` (`Wave3Gates` peak VMAs recorded in `CHANGELOG.md`). Both `PermanentSorryRegistry.lean` (`@[expose] public section`) and `SorryCarriers.lean` (`public meta section`, using `Lean.collectAxioms` for `.axiomInfo` / hidden-value stubs in `isModule` mode) run as Lean `v4.37.0` `module`s, all `14/14` shards enforce `assert_sorry_thm_carriers_confined` and fail-closed `assert_headline_premises_witnessed` (`20/20` `OAI.*` `0F5X` witnesses across `Wave1Gates`, `Wave2A2Gates`, and `Wave2BGates`, plus `53` root witnesses in `TagRegistry.lean` = `73` total), and `check_lean_hygiene.py --vendor-audit` provides the 100% source-level backstop for unreferenced `private` declarations and upstream `leanprover/lean4#15226`. All quantum information modules live in the clean-room `CC0-1.0` `PhysProof/QuantumInfo/` spine (`15` files, `0` `sorry`, `0` custom axioms), with zero external quantum-information repository dependencies.
- **Downloaded Compiled Files in the Final Check:** The build that decides whether a change lands may take the compiled files of the vendored libraries `OAI` and `EllipticPdes` from a download only if `python3 -I .github/scripts/vendored_build.py check` passes before the build and again after it. It compares every file that Lean, its editor support or the C compiler reads with the checksum in `PhysProof/Validation/pins/vendored_build.json`, which comes from one build that started from nothing. It fails, and the files are compiled again, if anything they were built from changed since: any file in the source folders of these libraries (also a new one), `lean-toolchain`, `lake-manifest.json` with the exact commits of Mathlib and the other dependencies, or anything in `lakefile.toml` that holds for the whole package or names these libraries, their folders or something they import. Other libraries, such as a newly vendored one, are not covered and make no difference. It also refuses links, files of an unexpected kind and anything committed under `.lake/`. The project's own compiled files never come from a download, and `RootGates.lean` and all `14` sharded verification roots always run. As before, Mathlib and TauCeti come compiled from their public caches, without such a check of ours.
- **Out-of-Kernel Publication Infrastructure:** Google Colab High-RAM build runners, GitHub Actions `sync-corpus`, and Cloudflare Workers/R2 observatory hosting (`physproof-live`) are publication and telemetry transport only; none can alter Lean's kernel verdict or independent `nanoda_lib` Wasm checks.
