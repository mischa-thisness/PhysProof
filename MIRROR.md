# Mirror provenance

This repository is the Lean-only part of the **PhysProof-early** repository
(<https://github.com/mischa-thisness/PhysProof-early>), referred to below as
*upstream*. Upstream also holds the project's scripts, Makefile, `META/`,
`docs/`, `Papers/`, `data/`, `.sorry-db` and agent instructions. Those were
not carried over.

## Source commit

| | |
|---|---|
| Upstream source commit | `3d9ccaa1b3f30fc81fe61a9668a90c382d47463e` (2026-11-29) |
| Import commit here | `c4747443035b8af2ba796261f4584f645279c4fb` ("Strip PhysProof down to its standalone Lean 4 kernel tree") |
| Mirrored paths | `PhysProof/`, `PhysProof.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `vendor/lean-quantuminfo/` |

At the import commit every mirrored path is byte identical to the upstream
source commit, except that `vendor/lean-quantuminfo/README.md` exists only
upstream. Upstream commits `d875eacbe2f3` to `d264f5f9a54e` (2026-11-30) carry
the same Lean tree. The history of this repository was rewritten with
`git filter-repo` to keep only the Lean tree, so commit hashes cited in Lean
comments are upstream hashes and do not resolve here.

`.gitignore` and `NOTICE.md` were written for this repository; everything
else outside the mirrored paths (README, CI workflow, `scripts/`, this file)
was added after the import.

## Checking the mirror

With a local clone of upstream (read only; nothing is written to it):

```sh
# confirm the import claim above: exits 0 when every mirrored path is identical
bash scripts/check-mirror.sh ../PhysProof-early 3d9ccaa1b3f30fc81fe61a9668a90c382d47463e c4747443
# list what has diverged since the import (expected after local fixes)
bash scripts/check-mirror.sh ../PhysProof-early
```

Changes are not synchronized automatically in either direction. A fix made
in one copy must be ported to the other by hand; `check-mirror.sh` lists the
files that differ. When the Lean tree is re-exported from upstream, update the
source commit here and in `scripts/check-mirror.sh` in the same commit.

## Where the tooling lives

Lean comments in this tree cite upstream tools and documents. The decision
for each:

| Upstream tool or file | Status here |
|---|---|
| `make orphan-check` (`scripts/check-orphans.sh`) | Ported as `scripts/check-orphans.py`, run by `make orphan-check` and in CI. `lakefile.toml` also globs every `PhysProof.*` module, so an unimported module is still compiled. |
| `make envcheck` (`scripts/envcheck.sh`, lean4checker) | Replaced by `scripts/kernel-replay.sh` (the toolchain's bundled `leanchecker`) and the `kernel-replay` CI job. |
| `scripts/generate-validation-omnibus.py` (`make omnibus`, `make omnibus-check`) | Not ported: it also needs upstream's `data/experiment-benchmark.json` and writes a dashboard sidecar. `PhysProof/Validation/Omnibus.lean` is maintained by hand here; a completeness check written in Lean is planned to replace the generator's `--check`. |
| `.sorry-db` and its guard generator | Not ported. The 131 blocks headed "Sorry regression guards (auto-generated from .sorry-db)" are ordinary `assert_no_sorry` commands that run on every build; they are now maintained by hand. A proof-kind register in Lean is planned to replace the database. |
| `scripts/headline-scope-check.py` | Not ported: it needs upstream's `docs/pillar-criteria.json` and `.sorry-db`. The checks that run inside `HeadlineScopeLedger.lean` are unaffected. |
| `scripts/axiom-closure-census.py` | Not ported. The root build's live-axiom inventory and axiom-carrier confinement gates check axiom use in-build. |
| README | Written for this repository (`README.md`). |
| CONTRIBUTING, AGENTS | Written for this repository (`CONTRIBUTING.md`, `AGENTS.md`) rather than copied: upstream's versions describe that repository's session and agent workflow. `CLAUDE.md` here only points at `AGENTS.md`. |
| Every other `scripts/` file, `make` target, `META/`, `docs/`, `Papers/`, `data/`, `JOURNAL/`, upstream's `CLAUDE.md`, `.sorry-db` | Upstream only. |

**Reading references.** A path or `make` target cited in a Lean comment that
does not exist in this repository refers to upstream at the source commit,
for example
`https://github.com/mischa-thisness/PhysProof-early/blob/3d9ccaa1b3f30fc81fe61a9668a90c382d47463e/docs/AXIOM-LEDGER.md`.
Most of these references are historical notes ("session N found ...") and
are not instructions for this repository. The commands that do work here are
listed in `README.md` and in the `Makefile`.
