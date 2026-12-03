# Agent instructions for PhysProof

These rules apply to every coding agent working in this repository. They
restate [`CONTRIBUTING.md`](CONTRIBUTING.md) as hard requirements; that file
has the step-by-step recipes. [`README.md`](README.md) has the build steps.

Lean comments in this tree often cite `CLAUDE.md`, `docs/...`, `META/...`,
`scripts/...`, `make` targets, `.sorry-db` or session numbers. Those refer to
the upstream PhysProof-early repository (see `MIRROR.md`), not to files here.
Do not create them to satisfy a reference, and do not follow upstream
session, coordination or dashboard procedures; they do not apply here.

## Build

* Run `lake exe cache get` before the first build and after any change to
  `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`. Never start a
  `lake build` without it: Mathlib would compile from source for hours.
* While iterating, build only what you changed:
  `lake build PhysProof.Some.Module`. Edits under `PhysProof/Util/` or to
  `PhysProof/Linter.lean` rebuild most of the library; batch them.
* Before you report work as done, run `make orphan-check`, `make tools-test`
  and the targeted builds of every changed module, and show the output. A
  change to `PhysProof.lean`, an axiom, a headline or a gate needs a full
  `lake build`, because the root gates run only there.
* Never edit `lake-manifest.json` by hand; only `lake update` changes it.

## Honesty rules (never break these)

1. Never weaken a statement to make it provable (`True`, `∃ x, True`,
   trivially inhabited conclusions, hypotheses restated as the conclusion).
2. Never make a check pass by adding an `axiom`, a `sorry`, a `nolint`,
   `set_option` that disables a linter, or by loosening or deleting a gate.
3. If a proof does not close, leave a typed `sorry` with a `-- NOTE:`
   comment and report it. Say so plainly; do not describe it as proved.
4. Never discharge, delete or rewrite a `sorry` marked `DO NOT DISCHARGE` or
   `permanent-by-design`.
5. Never close a theorem with an axiom that is its conclusion, or with
   `exfalso` from hypotheses that cannot hold together.
6. Do not change a statement's meaning while keeping its name. If a
   statement must change, say so in the commit message and update every
   register that describes it.

## Invariants the build relies on

1. Every module under `PhysProof/` is imported from `PhysProof.lean`
   (`make orphan-check`), or listed with a reason in
   `scripts/orphan-allowlist.txt`.
2. Whole-environment commands (`assert_axiom_retired`,
   `assert_axiom_carriers_confined*`, `assert_live_axiom_inventory_*`) go
   only in `PhysProof.lean`. Anywhere else they pass without checking.
3. Every declared axiom is listed exactly once in the live axiom inventory
   (`PhysProof/Axioms/LiveAxiomInventory.lean`, with the lists in
   `PhysProof/Axioms/MathLibDebt.lean`), and the counts proved there match.
4. Retiring an axiom adds `assert_axiom_retired "Full.Name"` to
   `PhysProof.lean` and updates the inventory and every affected
   `headline_scope` line in the same commit.
5. A new or changed headline gets a `headline_scope` line graded by two
   independent passes (keep the lower grade), and
   `assert_headline_scope_count` plus the README scope table are updated in
   the same commit.
6. New theorems are pinned in their file's footer with
   `assert_pure_kernel` or `assert_no_sorry` (and
   `assert_native_axiom_count` when they use `native_decide`).
7. `PhysProof/Validation/Omnibus.lean` is maintained by hand; keep its
   registry and length facts in step with the consistency theorems in
   `PhysProof/Validation/`.

## Owner decisions

Some changes need the project owner's decision: changing a published
statement or grade vocabulary, removing a `DO NOT DISCHARGE` admission,
adding or retiring an axiom, or anything a Lean comment marks as proposed
rather than taken (often with a `prop-YYYY-MM-DD-NNN` id). Do not make
these unilaterally. Describe the proposed change and leave the code as it
is. `docs/decisions/README.md` gives each cited id its status; only
`approved` (and `done`) decisions may be acted on, and a newly cited id
needs a row there (`make decisions-check`).

## Repository hygiene

* Keep diffs minimal and in the style of the surrounding code. No
  unrelated reformatting, no line-ending changes (the index stores LF).
* Do not bump dependencies or the toolchain unless that is the task.
* Never commit secrets, credentials, personal data or local configuration.
* This repository is public. Do not copy private material from elsewhere
  into it.
