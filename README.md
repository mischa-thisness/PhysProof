# PhysProof

A Lean 4 library of formalized mathematics and physics, built on Mathlib:
about 1,370 modules under `PhysProof/`, plus a vendored 53-file subset of
Lean-QuantumInfo under `vendor/`.

## What is proved, and what is not

The project names 26 declarations as its **headline theorems**: Yang-Mills
existence and mass gap, Osterwalder-Schrader reconstruction, Stone's theorem,
the CPT theorem, grand unification, It from Bit, the Berry-Keating
conjecture, AWARENESS and the quantum cyclic universe. A Lean proof checks
the Lean statement, not the name it carries. The headline scope ledger,
[`PhysProof/Validation/HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean),
grades how much of each named result the Lean statement actually states, and
the build checks that each line's axiom list equals the kernel's own axiom
closure for that proof.

**None of the 26 headlines is graded as stating the whole of the result it is
named for.**

| Grade (ledger vocabulary) | Meaning | Headlines |
| --- | --- | --- |
| `whole`, `more_general` | states the named result, or more | 0 |
| `clauses` | states named clauses of it | 5 |
| `conditional_on` | states it under an axiom that carries its content | 1 |
| `toy_model` | a statement about a stand-in object | 20 |
| `special_case`, `statement_only`, `refutes` | | 0 |

17 of the 26 proofs rest only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`); 12 of those 17 are graded `toy_model`.
The other 9 rest on project axioms. The grades come from two independent
agent review passes (2026-11-12, lower grade kept on disagreement); no human
has reviewed them. The ledger file explains each grade.

| Pillar | Headline | Grade | Project axioms used |
| --- | --- | --- | --- |
| Yang-Mills | `yang_mills_existence_and_mass_gap` | `toy_model` | `compact_simple_classification` |
| Yang-Mills | `yang_mills_existence_and_mass_gap_unconditional` | `toy_model` | `compact_simple_classification`, `constructive_yang_mills_existence_axiom` |
| Yang-Mills | `yang_mills_3d_mass_gap_unconditional` | `toy_model` | `compact_simple_classification`, `os_reconstruction_with_mass_gap_and_nontriviality_axiom` |
| Yang-Mills | `Constructive.yang_mills_continuum_limit_unconditional` | `toy_model` | none |
| Yang-Mills | `OS_reconstruction_unconditional` | `toy_model` | none |
| Yang-Mills | `stones_theorem_unconditional` | `clauses` | none |
| Yang-Mills | `Constructive.transferMatrix_positive_unconditional` | `toy_model` | `Constructive.transferMatrix_spectral_square_root_exists` |
| Yang-Mills | `cpt_theorem_unconditional` | `conditional_on` | `wightman_forward_tube_analyticity_axiom`, `wightman_reconstruction_antiunitary_axiom` |
| Grand unification | `anomaly_cancels_su5` | `toy_model` | none |
| Grand unification | `gravitational_anomaly_cancels` | `toy_model` | none |
| Grand unification | `grand_unified_proof_su5_unconditional` | `toy_model` | `compact_simple_classification`, `constructive_yang_mills_existence_axiom` |
| Grand unification | `grand_unified_proof_spin10_unconditional` | `toy_model` | `compact_simple_classification`, `constructive_yang_mills_existence_axiom` |
| Grand unification | `mass_gap_universality_unconditional` | `toy_model` | `compact_simple_classification`, `constructive_yang_mills_existence_axiom` |
| Grand unification | `grand_unified_bootstrap_unconditional` | `toy_model` | `compact_simple_classification`, `constructive_yang_mills_existence_axiom` |
| Bootstrap | `it_from_bit` | `toy_model` | none |
| Bootstrap | `kernel_simulable_by_bf` | `toy_model` | none |
| Bootstrap | `gapDetectorUnary_correct` | `toy_model` | none |
| Riemann | `RiemannHypothesis.berryKeatingConjecture` | `toy_model` | none |
| Riemann | `RiemannHypothesis.berryKeatingConjecture_unconditional` | `toy_model` | none |
| AWARENESS | `Awareness.physproof_isAware` | `toy_model` | none |
| AWARENESS | `Awareness.physproof_isAware_unconditional` | `toy_model` | none |
| Cyclic universe | `CyclicUniverse.psi_periodic` | `clauses` | none |
| Cyclic universe | `CyclicUniverse.no_period_of_irrational` | `clauses` | none |
| Cyclic universe | `CyclicUniverse.SQB_periodic` | `clauses` | none |
| Cyclic universe | `CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe` | `clauses` | none |
| Cyclic universe | `CyclicUniverse.bb_window_nonempty` | `toy_model` | none |

All names are in the `PhysProof` namespace. The table copies the ledger at
the time of writing; the ledger is authoritative, and `#headline_scopes`
prints its current contents (see the command list below).

**Axioms.** The library declares **91 live project axioms**, listed in
[`PhysProof/Axioms/LiveAxiomInventory.lean`](PhysProof/Axioms/LiveAxiomInventory.lean)
(14 Mathlib-debt + 57 frontier-research + 20 others). The root build fails if
that list and the axioms actually declared differ. Among them, two assume
open problems outright:

* `riemann_hypothesis_axiom` (`PhysProof/Targets/RiemannHypothesis.lean`)
  is Mathlib's `RiemannHypothesis`, assumed.
* `constructive_yang_mills_existence_axiom`
  (`PhysProof/Targets/YangMillsMassGap.lean`) assumes the existence of a
  quantum Yang-Mills theory with a mass gap, which is what the Clay problem
  asks for.

[`PhysProof/Axioms/DegenerateStatements.lean`](PhysProof/Axioms/DegenerateStatements.lean)
lists the axioms whose statements, as typed, are provable without them, and
so say less than their names suggest.

**`sorry`.** When this README was written, `lake build` reported 40
declarations under `PhysProof/` that use `sorry` (and 19 in the vendored
Lean-QuantumInfo subset). Most are deliberate, documented admissions marked
`DO NOT DISCHARGE`. For the current list, see the build warnings:

```sh
lake build 2>&1 | grep "declaration uses .sorry."
```

## Quickstart

1. Install [elan](https://github.com/leanprover/elan). It reads
   `lean-toolchain` (currently a release candidate, `v4.36.0-rc2`) and
   installs that Lean version on first use.
2. Fetch Mathlib and its prebuilt oleans. Do this before the first build and
   again after any change to `lean-toolchain`, `lakefile.toml` or
   `lake-manifest.json`; without it Lake compiles Mathlib from source, which
   takes hours:

   ```sh
   lake exe cache get
   ```

3. Build one module first. These finish much sooner than the whole library
   and show that the toolchain and cache are working:

   ```sh
   lake build PhysProof.Validation.HeadlineScopeLedger   # the scope ledger above
   lake build PhysProof.Interactive.Explore              # the guided tour
   ```

4. Build everything, including the root soundness gates:

   ```sh
   lake build
   ```

   The full build has about 21,000 Lake jobs. A cold build of the PhysProof
   modules takes hours (some `native_decide` modules in
   `PhysProof/Foundations/ItFromBit/` alone take tens of minutes), and the
   largest modules need several GB of memory each. The CI job summary records
   the wall time of every run. If a module fails with an out-of-memory
   error, run `lake build` again; finished modules are kept.

**Dev container.** `.devcontainer/` sets up the same environment in VS Code
(Dev Containers) or GitHub Codespaces: it installs elan and the Lean 4
extension and runs `lake exe cache get` on creation, so you can go straight
to step 3. It asks for 4 CPUs, 16 GB of memory and 32 GB of disk. In a local
checkout, `.vscode/extensions.json` recommends the Lean 4 extension.

## Start here

1. [`PhysProof/Interactive/Explore.lean`](PhysProof/Interactive/Explore.lean):
   a guided tour. Open it in VS Code with the Lean 4 extension and read the
   `#check` and `#eval` results in the infoview.
2. [`PhysProof/Validation/HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean):
   what each headline states, and the axioms under it.
3. [`PhysProof/Axioms/LiveAxiomInventory.lean`](PhysProof/Axioms/LiveAxiomInventory.lean):
   every live project axiom.
4. [`PhysProof/Axioms/DegenerateStatements.lean`](PhysProof/Axioms/DegenerateStatements.lean):
   axioms whose statements are weaker than their names.
5. [`PhysProof.lean`](PhysProof.lean): the root, which imports every module
   and runs the whole-library gates.

## Directory map

| Path | Contents |
| --- | --- |
| `PhysProof/Targets/` | Headline problems: Yang-Mills, Riemann, grand unification, bootstrap and others |
| `PhysProof/Physics/` | QFT (Wightman and OS axioms, constructive QFT, free fields), GUT, cosmology, condensed matter, classical mechanics |
| `PhysProof/Analysis/` | Unbounded operators, spectral theory, functional integrals, complex analysis, distributions |
| `PhysProof/Foundations/` | It from Bit, computability and complexity, algorithmic information, AWARENESS, metatheory |
| `PhysProof/Algebra/`, `Geometry/`, `Topology/`, `CategoryTheory/`, `Combinatorics/` | Supporting mathematics (Lie groups, fiber bundles and others) |
| `PhysProof/Validation/` | Experimental data checked against stated bounds, and the headline scope ledger |
| `PhysProof/Axioms/` | Axiom registers: Mathlib debt, live inventory, degenerate statements |
| `PhysProof/Util/`, `PhysProof/Linter.lean` | The gate commands and project linters listed below |
| `PhysProof/Mathlib/` | Local additions and backports of Mathlib material |
| `PhysProof/Interactive/` | The guided tour |
| `vendor/lean-quantuminfo/` | Vendored subset of Timeroot/Lean-QuantumInfo (MIT) |
| `scripts/` | Orphan check, kernel replay, mirror check, decision-register check |
| `docs/decisions/` | Register of the `prop-*` owner-decision ids cited in Lean comments |

## Trust model

What the build checks:

* The Lean kernel checks every proof.
* In-file gates fail the build of their module: `assert_no_sorry` and
  `assert_pure_kernel` pin individual declarations, `assert_not_axiom` and
  similar commands rule out named axioms, and each `headline_scope` line
  compares its axiom list with the kernel's closure. `headline_scope` also
  computes statement-shape signals (unused explicit binders, syntactic
  vacuity, and whether a cheap tactic portfolio proves the statement on its
  own) and refuses `whole`, `more_general` and `clauses` for a statement the
  portfolio proves.
* The root `PhysProof.lean` runs the whole-library gates, which only mean
  something when every module is in scope: `assert_axiom_retired` (a retired
  axiom has not come back), the axiom-carrier confinement checks, the
  live-axiom inventory check (`assert_live_axiom_inventory_matches_env`) and
  `#lint` with the project linters (`vacuousDecl`, `sorryInDef`,
  `barePropField` and others). They run only when the root is built, that
  is, by a plain `lake build`.
* `scripts/check-orphans.py` fails when a module is not imported from the
  root, so no module escapes the root gates.
* Optionally, `scripts/kernel-replay.sh` replays the compiled modules through
  the toolchain's `leanchecker`.

What it does not check:

* That a statement says what its name or docstring says. The headline scope
  ledger and the degenerate-statement register record agent reviews of this.
  The computed signals above catch some degenerate statements; an unflagged
  statement is not thereby shown to have content.
* That an axiom is true. Several axioms have been found inconsistent and
  retired in the past; the axiom registers record why each remaining one is
  there.
* `native_decide` proofs trust the compiler as well as the kernel. Modules
  that use it pin the count with `assert_native_axiom_count`.

## Commands

Commands defined in `PhysProof/Util/` that are useful when reading or
changing the library. Write them in a Lean file (or in the editor) after the
imports you need; the whole-environment ones are only meaningful in a file
that imports the whole library.

| Command | What it does |
| --- | --- |
| `assert_pure_kernel foo` | fails unless `foo` rests only on `propext`, `Classical.choice`, `Quot.sound` |
| `assert_no_sorry foo` | fails if `foo` depends on `sorry` (from Mathlib) |
| `assert_not_axiom foo uses ax` | fails if the proof of `foo` uses axiom `ax` |
| `headline_scope foo (pillar := ...) (source := ...) (grade := ...) (axioms := [...])` | records a headline's scope and checks its axiom list |
| `#headline_scopes` | lists every `headline_scope` line in scope, with its computed signals |
| `#headline_scopes_json` | the same lines as one JSON array, for reports |
| `#headline_scope_flags` | lists only the lines with a computed statement-shape signal |
| `#probe_degenerate foo` | reports whether a cheap tactic proves `foo`'s statement on its own, and its unused explicit binders |
| `assert_not_degenerate foo` | fails if a cheap tactic proves `foo`'s statement on its own |
| `assert_headline_scope_count n` | fails unless exactly `n` lines are in scope |
| `#axiom_carriers ax` | lists the declarations whose proofs use axiom `ax` |
| `#axiom_carrier_census` | counts carriers for every project axiom |
| `assert_native_axiom_count foo = k` | fails unless `foo` rests on exactly `k` `native_decide` axioms |
| `assert_axiom_retired "Name"` | fails if an axiom with that name is declared (root only) |
| `assert_live_axiom_inventory_matches_env` | compares the axiom inventory with the environment (root only) |
| `#phys_tiers?` | lists the `@[phys_tier kernel_pure]` / `@[phys_tier frontier]` tags in the current file |

Repository commands. The `Makefile` is the single entry point; each target
wraps one command, so it also works without `make` (on Windows use `python`
for `python3`):

| `make` target | Command |
| --- | --- |
| `make cache` | `lake exe cache get` |
| `make build` | `lake build` |
| `make orphan-check` | `python3 scripts/check-orphans.py` |
| `make decisions-check` | `python3 scripts/check-decisions.py` |
| `make tools-test` | `--self-test` of `check-orphans.py` and `check-decisions.py` |
| `make check` | orphan and decision checks, script self-tests, then `lake build` |
| `make kernel-replay` | `bash scripts/kernel-replay.sh` |
| `make mirror-check UPSTREAM=<clone>` | `bash scripts/check-mirror.sh <clone>` (see `MIRROR.md`) |

`lake build` compiles every module under `PhysProof/` (the library globs
them), but only modules imported from `PhysProof.lean` are seen by the root
gates. The orphan check fails when a module is not imported from the root;
add the import, or list a deliberate standalone module with a reason in
`scripts/orphan-allowlist.txt`.

Optional kernel replay of the compiled modules with the toolchain's
`leanchecker` (slow; run after `lake build`):

```sh
bash scripts/kernel-replay.sh                  # every PhysProof and vendored module
bash scripts/kernel-replay.sh PhysProof.Util   # one subtree
```

## Continuous integration

`.github/workflows/build.yml` runs the orphan and decision checks,
the script self-tests, `lake exe cache get` and the full `lake build` on every
pull request, on pushes to `main`, weekly and on manual dispatch, caching
`.lake/build` between runs. The build log is kept as the `lake-build-log`
artifact. On pushes to `main`, weekly and on dispatch it also runs the
kernel replay above, split over four runners.

## Contributing

See [`CONTRIBUTING.md`](CONTRIBUTING.md) for how to add a module, a theorem,
a measurement or an axiom, and how to retire an axiom or regrade a headline.
Coding agents follow [`AGENTS.md`](AGENTS.md).

## Licence

PhysProof's own content is dedicated to the public domain under
[CC0 1.0 Universal](LICENSE). Some files are third-party material under
their own licences (Apache-2.0 for material adapted from Mathlib, AxiomMath
Stacks, openai/math and PrimeNumberTheoremAnd; MIT for the vendored
Lean-QuantumInfo subset); [`NOTICE.md`](NOTICE.md) lists each one. Some
in-house files carry a Mathlib-style Apache-2.0 header; per `NOTICE.md` the
repository-level CC0 dedication and the listed exceptions govern.

## Provenance

This repository is the Lean tree of the PhysProof-early repository. Paths
such as `scripts/...`, `META/...`, `docs/...` or `make` targets cited in Lean
comments and not present here refer to that repository. `MIRROR.md` records
the exact source commit, how to check the mirror, and which tools were ported.
