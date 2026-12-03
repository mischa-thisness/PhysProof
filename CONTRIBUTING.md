# Contributing to PhysProof

This file covers what you need to change the library without breaking the
checks that keep it honest. Read [`README.md`](README.md) first for the
build steps and the trust model. Coding agents follow [`AGENTS.md`](AGENTS.md),
which states the same rules as hard requirements.

## The one rule: never fake a proof

A proof checks the Lean statement, not its name. So:

* Never weaken a statement to make it provable: no conclusion that is `True`,
  `∃ x, True` or anything trivially inhabited.
* Never restate a hypothesis as the conclusion. A theorem that takes
  `(hgap : HasMassGap Δ)` and concludes `∃ Δ, HasMassGap Δ` is a
  specification, not a proof.
* Never close a theorem with an axiom that is its own conclusion, or with
  `exfalso` from hypotheses that cannot hold together.
* Never make a check pass by adding an axiom, a `sorry`, a `nolint`, or by
  loosening the check.

If you cannot prove something, leave a typed `sorry` with a `-- NOTE:` comment
that says what is missing. A `sorry` marked `DO NOT DISCHARGE` or
`permanent-by-design` records a deliberate admission (usually tied to a
paper); do not "fix" it.

Before spending time on a hard `sorry`, check the statement: can the
hypotheses be satisfied at all, does the plan assume the conclusion, does it
just repackage a hypothesis, and does a small counterexample (`decide`,
`norm_num`, a concrete `example`) refute it?

## Checks to run

```sh
make orphan-check                     # every module is imported from PhysProof.lean
make decisions-check                  # every prop-* id cited in Lean is registered
make tools-test                       # self-tests of the scripts in scripts/
lake build PhysProof.Some.Module      # while iterating: the module you changed
lake build                            # before a pull request: everything, with the root gates
```

`make check` runs all of these in order. CI runs the same commands (see
`README.md`). Run `lake exe cache get` first on a fresh checkout and after any
change to `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`.

The root gates (`assert_axiom_retired`, the axiom-carrier confinement, the
live-axiom inventory and `#lint`) run only in a full `lake build`, because
only the root file has every module in scope. A targeted build does not run
them.

## Recipes

### Add a module

1. Create `PhysProof/<Area>/<Name>.lean`. Copy the header and docstring
   layout of a neighbouring file: a `/-! # Title ... -/` module docstring
   that says what the module states and what it does not.
2. Import it from `PhysProof.lean`. `make orphan-check` fails otherwise. A
   module that deliberately stays out of the root goes in
   `scripts/orphan-allowlist.txt` with a reason.
3. Put whole-environment checks (`assert_axiom_retired`,
   `assert_axiom_carriers_confined*`, `assert_live_axiom_inventory_*`) only in
   `PhysProof.lean`. In any other file they see only that file's imports and
   pass without checking anything.

### Add a theorem

1. Test it inline with `#check` and a concrete `example` in the same file.
2. Pin it in the file's footer. Use `assert_pure_kernel foo` when it rests
   only on `propext`, `Classical.choice` and `Quot.sound`; otherwise
   `assert_no_sorry foo`, and `assert_native_axiom_count foo = k` when it
   goes through `native_decide`. Existing files keep these under a
   "Sorry regression guards" banner; that banner came from an upstream
   generator and is now maintained by hand.
3. Do not add `#print axioms` lines; the assertions above are the check.

### Add a measurement

1. Follow the templates in Part 5 of
   [`PhysProof/Interactive/Explore.lean`](PhysProof/Interactive/Explore.lean):
   a `Measurement` with its source and DOI, and a theorem that it is
   consistent with (or disjoint from) a theoretical band.
2. Put it in the matching file under `PhysProof/Validation/`.
3. If the theorem is a `TestablePrediction.isConsistent` instance, register
   it in `PhysProof/Validation/Omnibus.lean` by hand and update the length
   facts there (the upstream generator is not in this repository).

### Add an axiom

Prefer a hypothesis, a structure field or a typed `sorry`. If an axiom is
really needed:

1. Give it a docstring that says what it assumes, why, and what would retire
   it.
2. Add its name to exactly one list in
   [`PhysProof/Axioms/LiveAxiomInventory.lean`](PhysProof/Axioms/LiveAxiomInventory.lean):
   `activeMathlibDebtItems` (in `MathLibDebt.lean`; Mathlib or in-house
   infrastructure would prove it), `frontierResearchItems` (also in
   `MathLibDebt.lean`; open research), or one of the category lists that
   make up `unlistedLiveAxiomItems`. Update the counts the module proves
   (`allLiveAxiomCount_eq` and the stratum counts) and the count in its
   docstrings.
3. If its statement is provable as typed (it says less than its name), also
   list it in `PhysProof/Axioms/DegenerateStatements.lean`.
4. Run the full `lake build`. `assert_live_axiom_inventory_matches_env` fails
   if the lists and the declared axioms differ.
5. If a headline's proof now uses it, update that line in the headline scope
   ledger (the build forces this) and the table in `README.md`.

### Retire an axiom

1. Either prove a theorem with the same name and statement, or delete the
   axiom and migrate its users.
2. Remove the name from the inventory list and update the counts (step 2
   above).
3. Add `assert_axiom_retired "Full.Name"` to `PhysProof.lean`, next to the
   others, with a comment saying how it was retired. This keeps the axiom
   from coming back under the same name.
4. Update every `headline_scope` line whose axiom list contained it, in the
   same commit. The ledger's axiom lists are compared with the kernel's
   closure, so the build fails until you do.

### Add or regrade a headline

1. Write or change the `headline_scope` line in
   [`PhysProof/Validation/HeadlineScopeLedger.lean`](PhysProof/Validation/HeadlineScopeLedger.lean).
   Grades come from the closed vocabulary in
   `PhysProof/Util/HeadlineScope.lean`.
2. Grade in two passes: one reviewer reads the statement, unfolds its
   definitions and proposes a grade; a second, independent reviewer tries to
   refute it in either direction. Where they disagree, keep the grade that
   claims less. Record who graded and when in the ledger. Run
   `#probe_degenerate` on the declaration first: the build refuses `whole`,
   `more_general` and `clauses` for a statement a cheap tactic proves, and
   the pinned `#headline_scope_flags` list in the ledger must be updated when
   a line gains or loses a signal.
3. Update `assert_headline_scope_count`, the "Main results" table in the
   ledger docstring and the scope table in `README.md`.

### Cite or carry out an owner decision

Lean comments cite owner decisions as `prop-YYYY-MM-DD-NNN`. Each id has a
row in [`docs/decisions/README.md`](docs/decisions/README.md) with its
status. Add a row when you cite a new id, change the status in the same
commit as the code that carries a decision out, and remove the row when the
last citation goes. `make decisions-check` enforces the first and last of
these. Do not act on an `open`, `expired` or `unrecorded` decision without
the owner.

## Conventions

* Naming follows Mathlib: `CamelCase` types, `camelCase` definitions and
  lemmas, `h`-prefixed hypotheses.
* Docstrings say what a declaration states and, where the name promises
  more, what it does not. Do not restate the code.
* A `sorry` in a `def` body poisons everything downstream; the `sorryInDef`
  linter rejects it. Use a hypothesis or an `opaque` instead.
* Many Lean comments cite upstream paths (`docs/...`, `META/...`,
  `scripts/...`), session numbers or a `CLAUDE.md`. Those refer to the
  upstream repository; see `MIRROR.md`.

## Commits and pull requests

* One logical change per commit, with a message that says what changed and
  why.
* Pull requests run the CI build. A pull request that changes an axiom, a
  headline or a root gate should say so in its description.
* Never commit secrets or local configuration.

## Licence

By contributing you dedicate your contribution to the public domain under
[CC0 1.0 Universal](LICENSE), the repository's licence, except for the
third-party material listed in [`NOTICE.md`](NOTICE.md). Do not submit
material you do not have the right to dedicate; third-party code needs an
entry in `NOTICE.md` with its licence.
