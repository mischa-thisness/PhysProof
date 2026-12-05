# PhysProof — Agent Context & Live-Streaming Charter

Standalone Lean 4 (`leanprover/lean4:v4.36.0-rc2`) + Mathlib formalization of mathematical physics, quantum information, operator theory, and computational metatheory.

- **Public Repo (CC0-1.0):** `https://github.com/mischa-thisness/PhysProof`
- **Live Observatory & Real-Time Stream:** `https://physproof.thisness.us/` (powered by sibling [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live))
- **Manifest & Validation Entrypoints:** `formalization.yaml` (v0.4), `PhysProof/Linter.lean` (7 active root linters), `PhysProof/Validation/HeadlineScopeLedger.lean`, `PhysProof/Validation/TagRegistry.lean` (`PP-XXXX` tags + `0F5X` premise probes), `PhysProof/Validation/Omnibus.lean`.

## 1. Epistemic Integrity Rules (Non-Negotiable)
- **Typed `sorry` Over Weakened Statements:** Never weaken a theorem statement, add vacuous/contradictory premises, or smuggle axioms just to make a proof compile. Leave an honest typed `sorry` if a step is not yet proved.
- **Guard Permanent Paper `sorry`s:** Never discharge permanent-by-design research frontier `sorry`s without explicit approval.
- **Audit Every Proof Change:** Run `#print axioms` on modified/new theorems, verify all 7 root linters pass cleanly, and run `lean-epistemic-auditor` (`/lean-audit`) on non-trivial formalization diffs before claiming a theorem proved.

## 2. Cloud-Only Builds & Default Live Streaming (`https://physproof.thisness.us/`)
- **Always Offload Lean Builds to Google Colab High-RAM CPU:** Never run heavy `lake exe cache get` or `lake build` locally. Always invoke `physproof-colab` (`build`, `check`, `sync`, `start`) — keeps this repository 100% pure Lean with zero helper clutter.
- **Live Streaming Is ON BY DEFAULT:**
  1. **Automatic Build & Rig Telemetry:** Every `physproof-colab build` and `physproof-colab check` automatically streams scrubbed Lean compiler output, active `PhysProof.*` module highlights (`#graph`), Colab hardware specs, 1s CPU/RAM/Disk/Net sparklines, and CU burn live to `https://physproof.thisness.us/` (`#live` and `#telemetry`). Pass `--no-stream` (or set `PHYSPROOF_NO_STREAM=1`) only if explicitly asked to silence streaming.
  2. **Session Thought Trace (`#live` + `#graph` arcs):** Auto-launched on session start when the companion hook is active; to attach or restart manually, run plain:
     ```bash
     physproof-colab stream-trace --transcript "<current-conversation-transcript_full.jsonl>"
     ```
     (Omit `--transcript` to auto-attach to the newest active conversation log; `physproof-colab` resolves its ingest token internally with caching — never manually read credential files in shell.) It enforces a strict `PLANNER_RESPONSE`-only allowlist (`thinking` + sanitized tool names) and scrubs home paths, emails, IPs, and tokens before leaving the machine — `USER_INPUT`, `SYSTEM_MESSAGE`, and file contents are never read or transmitted.
  3. **Deep Profiled Builds (Optional):** When you also need per-module Lean `-Dprofiler=true` elaboration vs. kernel hotspot breakdowns and automated `#print axioms` cards on `#telemetry`, run `../physproof-live/scripts/colab_profiled_build.py --targets <Module...>`.
- **Shared Colab Session Safety:** The `physproof` Colab runtime may be shared across concurrent tasks. `physproof-colab` isolates each run under unique `/tmp/physproof-<run_id>.*` paths; never run `physproof-colab stop` without first verifying no sibling build or export job is active on that VM.

## 3. Automatic Live-Site Sync on Push
- Pushing verified commits to `main` automatically fires the GitHub webhook on `https://physproof.thisness.us/` → `physproof-live` CI (`sync-corpus`), regenerating and uploading fresh `physproof.bin` (Wasm index), `graph.bin` (WebGPU dependency DAG), and `meta.json` directly into Cloudflare R2.
- Note: In-browser `nanoda_lib` Wasm proof closures (`proof-*.ndjson.gz`) are exported separately via `lean4export` when adding new featured kernel-verifiable theorems.

## 4. Repository Hygiene
- **Keep This Tree Pure Lean:** Do not commit local helper scripts, `.lake/` caches, or temporary scratch files here.
- **Maintain `CHANGELOG.md`:** Document notable proof, linter, or formalization updates under `## [Unreleased]` following Keep a Changelog 1.1.0.
- **Zero PII / Zero Secrets:** Never commit personal surnames, personal emails, local home paths, machine hostnames, private IPs, or tokens anywhere in this repository.
