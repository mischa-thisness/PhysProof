# PhysProof

A Lean 4 library of formalized mathematics and physics, built on Mathlib.

## Build

1. Install [elan](https://github.com/leanprover/elan). It reads
   `lean-toolchain` and installs the pinned Lean version on first use.
2. Fetch Mathlib and its prebuilt oleans. Do this before the first build and
   again after any change to `lean-toolchain`, `lakefile.toml` or
   `lake-manifest.json`; without it Lake compiles Mathlib from source, which
   takes hours:

   ```sh
   lake exe cache get
   ```

3. Build:

   ```sh
   lake build                       # whole library, including the root gates
   lake build PhysProof.Some.Module # one module and its imports
   ```

The whole-library soundness gates (`assert_axiom_retired`, the root
`assert_pure_kernel` pins, the live-axiom inventory, the axiom-carrier
confinement and `#lint`) live in the root file `PhysProof.lean`.
They run only when the root is built, that is, by a plain `lake build`.

Optional kernel replay of the compiled modules with the toolchain's
`leanchecker` (slow; run after `lake build`):

```sh
bash scripts/kernel-replay.sh                  # every PhysProof module
bash scripts/kernel-replay.sh PhysProof.Util   # one subtree
```

## Checks

`lake build` compiles every module under `PhysProof/` (the library globs
them), but only modules imported from `PhysProof.lean` are seen by the root
gates. The orphan check fails when a module is not imported from the root;
add the import, or list a deliberate standalone module with a reason in
`scripts/orphan-allowlist.txt`.

The `Makefile` is the single entry point; each target wraps one command, so
it also works without `make` (on Windows use `python` for `python3`):

| `make` target | Command |
| --- | --- |
| `make cache` | `lake exe cache get` |
| `make build` | `lake build` |
| `make orphan-check` | `python3 scripts/check-orphans.py` |
| `make tools-test` | `python3 scripts/check-orphans.py --self-test` |
| `make check` | orphan check, script self-tests, then `lake build` |
| `make kernel-replay` | `bash scripts/kernel-replay.sh` |
| `make mirror-check UPSTREAM=<clone>` | `bash scripts/check-mirror.sh <clone>` (see `MIRROR.md`) |

## Continuous integration

`.github/workflows/build.yml` runs the orphan check, the script self-tests,
`lake exe cache get` and the full `lake build` on every pull request, on
pushes to `main`, weekly and on manual dispatch, caching `.lake/build`
between runs. The build log is kept as the `lake-build-log` artifact. On pushes to `main`, weekly and on dispatch it also
runs the kernel replay above, split over four runners.

## Provenance

This repository is the Lean tree of the PhysProof-early repository. Paths
such as `scripts/...`, `META/...`, `docs/...` or `make` targets cited in Lean
comments and not present here refer to that repository. `MIRROR.md` records
the exact source commit, how to check the mirror, and which tools were ported.
