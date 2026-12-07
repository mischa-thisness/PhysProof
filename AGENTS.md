# PhysProof — Agent Context & Live-Streaming Charter

Standalone Lean 4 (`leanprover/lean4:v4.36.0`) + Mathlib + TauCeti formalization of mathematical physics, quantum information, operator theory, and computational metatheory (Layer 6 of the 3-repo stack: `PhysProof` L6 ↔ [`physproof-system`](https://github.com/mischa-thisness/physproof-system) L1–L4 zero-Mathlib core ↔ [`physproof-live`](https://github.com/mischa-thisness/physproof-live) L5/L7).

- **Public Repo (CC0-1.0):** `https://github.com/mischa-thisness/PhysProof` · **Trust Contract:** [`TRUST.md`](TRUST.md) · **Live Observatory:** `https://physproof.thisness.us/`
- **Validation Entrypoints:** `formalization.yaml` (v0.4), `references.bib`, `PhysProof/Linter.lean` (`6` `@[env_linter]`s), `PhysProof/Validation/RootGates.lean` (`7` zero-error root linters + `1` pinned-baseline `unusedPhysicsHyp` + axiom/sorry/tag/omnibus gates), `HeadlineScopeLedger.lean`, `TagRegistry.lean` (`PP-XXXX` + `0F5X`), `PermanentSorryRegistry.lean`, `Omnibus.lean`.

## 1. Epistemic Integrity & Trust Surface (Non-Negotiable)
- **Typed `sorry` Over Weakened Statements:** Never weaken a theorem statement, add vacuous/contradictory premises, silence genuine physical hypotheses with `_`, or smuggle axioms just to compile. Leave an honest typed `sorry` if a step is not yet proved.
- **Zero Forbidden Escape Hatches (`TRUST.md`):** Strictly `0` `implemented_by`, `csimp`, `@[extern]`, Lean `unsafe`, `debug.skipKernelTC`, `trustedArith`, and `Lean.ofReduceBool`; `native_decide` is ratcheted downward only from its pinned per-file ceiling in `physproof-live/scripts/check_lean_hygiene.py`.
- **Guard Permanent Paper `sorry`s:** Never discharge permanent-by-design research frontier `sorry`s registered in `PhysProof/Validation/PermanentSorryRegistry.lean` (`assert_permanent_sorry_registry_valid`) without explicit approval.
- **Audit Every Proof Change:** Run `#print axioms` on modified/new theorems, verify all 8 root linters in `RootGates.lean`, and run `lean-epistemic-auditor` (`/lean-audit`) on non-trivial formalization diffs before claiming a theorem proved.

## 2. Cloud-Only Builds & Live Streaming (`https://physproof.thisness.us/`)
- **Always Offload Lean Builds to Google Colab High-RAM CPU:** Never run heavy `lake exe cache get` or `lake build` locally. Invoke `physproof-colab` (`build`, `check`, `sync`, `start`) — streams scrubbed compiler output, `#graph` module highlights, hardware sparklines, and CU burn automatically (`--no-stream` / `PHYSPROOF_NO_STREAM=1` only if asked to silence).
- **Thought Trace & Profiling:** `physproof-auto-stream` auto-attaches `PLANNER_RESPONSE`-only scrubbed thought traces on session start (manual attach: `physproof-colab stream-trace`; never read credential files in shell). For per-module `-Dprofiler=true` hotspots, run `<physproof-live>/scripts/colab_profiled_build.py --targets <Module...>`.
- **Shared Colab VM Safety:** `physproof-colab` isolates runs under `/tmp/physproof-<run_id>.*`; never run `physproof-colab stop` without verifying no sibling build or export job is active on that VM.

## 3. Live-Site Sync & Repository Hygiene
- **Auto-Sync on Push:** Pushing verified commits to `main` triggers `physproof-live` `sync-corpus` → fresh `physproof.bin`, `graph.bin`, `tags.json`, `meta.json` (incl. live `trust_surface`), and 19 dossier shards in R2. Exported `nanoda_lib` Wasm closures (`proof-*.ndjson.gz`) are published separately via `lean4export`.
- **Pure-Lean Minimalism:** Do not commit helper scripts, `.lake/` caches, or scratch files. Every project `.lean` file carries exactly one 1-line `/-! <Title> — <Summary>. -/` right after `import` (no v1 CMS blocks, no `<svg>`, no non-`#guard_msgs`/non-`@[env_linter]` `/--` docstrings, no `--` narration comments, no stray `#check`/`#print axioms`, no redundant `autoImplicit` options; Apache-2.0 headers strictly per `LICENSES/third-party-manifest.json`). Register new modules alphabetically in `PhysProof/All.lean`, root pins in `RootGates.lean` (`PhysProof.lean` stays 3 lines), and verify `0` violations via `python <physproof-live>/scripts/check_lean_hygiene.py --physproof-dir <repo>`.
- **Changelog & Zero PII:** Update `CHANGELOG.md` (`## [Unreleased]`, Keep a Changelog 1.1.0). Never commit surnames, personal emails, local paths, hostnames, private IPs, or tokens.
