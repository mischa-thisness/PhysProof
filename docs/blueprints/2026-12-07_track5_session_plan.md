# PhysProof Track 5 — New-Session Implementation Prompt Plan (Concurrent-Safe With Track 3 `E4`)

> [!NOTE]
> **Archived Execution Plan:** Council-locked (`CNL-20261207-F8B5`) implementation specification used to execute Track 5A symplectic integrators and Track 5B neural control.

> **Governed By:** Executive Council `CNL-20261207-F8B5` (`APPROVE_WITH_GATES`, `89%` conf, `7/7` unanimous on P0 & 5A-first) · Deep Research `DR-20261206-T5NC`  
> **P0 Status:** `physproof-live` `SELECT COUNT(*)` `O(1)` fix ALREADY shipped live (`27b5f1c`) — only dashboard SKU / post-fix GraphQL confirmation remains to close `G0`.  
> **Target Repos:** `PhysProof` (`origin/main` @ Lean `v4.36.0`) & `physproof-live` (`origin/main` @ `27b5f1c`) · *(Post-G3 trainer only: new MIT repo `mischa-thisness/physproof-forge`, NEVER `PhysProof` or `physproof-system`)*

---

## Running Track 3 (`E4`) & Track 5 (`5A → 5B`) Concurrently — Exact Coordination Rules

**Yes — you can run Track 3 and Track 5 concurrently in two separate Antigravity sessions**, as long as both follow these four zero-collision boundaries:

| Resource | Safe Parallel Rule | Why |
| :--- | :--- | :--- |
| **Git Workspaces** | Give each session its **own `git worktree`** branched off fresh `origin/main` (`feat/track3-e4-v1` vs. `feat/track5-symplectic-v1`) — NEVER edit in the same working copy. | Lean module trees are 100% disjoint (`Validation/RawData/` vs. `Physics/Classical/Symplectic/` + `DiscreteMechanics/` + `Targets/NeuralControl/`). Only additive index files (`All.lean`, `RootGates.lean`, `HeadlineScopeLedger.lean`, `CHANGELOG.md`) merge sequentially at PR time. |
| **Shared Colab VM (`physproof`)** | **Never run `physproof-colab stop`** while the sibling session is active. During iteration, pass targeted module names (`physproof-colab build PhysProof.Physics.Classical.Symplectic...`) rather than two simultaneous full-repo builds; serialize only the final full `PhysProof.All` + `RootGates` gate. | `physproof-colab` isolates temp paths per run, but both sessions share the same 8-vCPU VM CPU/RAM pool. |
| **Colab GPU (Isolated `--config`)** | **Zero contention with CPU builds or local GPU:** Keep Track 5A & Track 3 v1 strictly on `CPU High-RAM` (`0.26 CU/hr`). Run Track 5B on a **dedicated isolated Colab `G4` RTX PRO 6000 (96 GB, `10.05 CU/hr`)** runtime (or `--gpu L4` at `2.33 CU/hr` for quick 2D prototyping/fallback) using its own `--config <isolated-colab-gpu-config>.json`. Check active Colab runtimes before spawning (watch concurrent session cap) and **stop ONLY the dedicated Track 5B GPU runtime immediately when the sweep finishes** without disturbing any sibling CPU build runtimes. | Keeps local workstation silent/free, gives **4× the RTX 5090's VRAM** (`96 GB` vs `24 GB`) for VRAM-bound `alpha,beta-CROWN` GPU BaB sweeps, and runs PyTorch/CROWN + sharded Lean `v4.36.0` + native `nanoda-verify` in a single-VM closed loop. |
| **`physproof-live` Deploys (`#lab` vs. `#control`)** | Develop `crates/physproof-control/` (`control.wasm`) & `public/control_ui.js` in parallel in a separate `physproof-live` worktree, but **serialize Cloudflare Worker deploys & `main` merges** (`#lab` + `PPLG v3` and `#control` v0 touch `index.html`, `app.js`, `worker.ts`, `wrangler.jsonc`, `proofs.json`). | Prevents overwriting the sibling's Worker deploy or breaking the `1280px`/`390px` single-row header nav budget. |

---

## Ready-to-Paste Prompt for a Brand-New Track 5 Antigravity Session

Copy everything inside the fenced block below and paste it directly as your first prompt in a new session opened in a fresh `PhysProof` worktree branched from `origin/main`:

````markdown
Implement **PhysProof Track 5 (Stage 1: Track 5A Symplectic Integrators + Discrete Noether + Offline Canvas2D `#control` v0; Stage 2: Gated Two-Plane Track 5B Dissipative ZOH 2D Duffing Neural Control)** strictly following Executive Council Decision Record `CNL-20261207-F8B5` (`CNL-20261207-F8B5` / `DR-20261206-T5NC`).

### 0. Pre-Flight, Concurrency & Non-Negotiable Hard Rules
1. **Fresh Worktree Off `origin/main` (`v4.36.0`):** Create/use an isolated worktree branched cleanly from `origin/main` (`git fetch origin && git worktree add ... -b feat/track5-symplectic-v1 origin/main`, Lean `v4.36.0`, warm `785.1 MiB` olean cache). Do NOT touch any Track 3 `Validation/RawData/` files.
2. **Concurrent Sibling Session & Colab Compute Discipline:** Sibling CPU build sessions may be active concurrently on Colab.
   - Offload ALL Track 5A pure-Lean builds to Colab **`CPU High-RAM` (`0.26 CU/hr`)** via `physproof-colab` (never run local `lake build` or `lake exe cache get`, and NEVER waste `G4` `10.05 CU/hr` on CPU-only Lean builds).
   - **NEVER run `physproof-colab stop`** or terminate sibling sessions without verifying no sibling build/export is active.
   - Use targeted module builds (`physproof-colab build PhysProof.Physics.Classical.Symplectic...`) during iteration and only run full `PhysProof.All` + `RootGates` at merge gates.
   - For Track 5B GPU compute, default to Colab GPU compute units (staying within free/prepaid cloud budget) on an **isolated GPU config** (`<isolated-colab-gpu-config>.json`) and tear down ONLY that GPU runtime immediately after GPU sweeps finish.
   - Serialize `physproof-live` Worker deploys with any concurrent `#lab` / `PPLG v3` deploy (always rebase onto latest `physproof-live` `origin/main` first).
3. **Pure-Kernel Purity & TCB Hard Bans (Kill Switch K1):**
   - Pure-kernel axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide` (`Lean.ofReduceBool`), zero custom axioms.
   - **HARD-REJECT `TorchLean` and `LeanCert`** (zero external Lean packages added to `lakefile.toml`).
   - **HARD-REJECT coupled Option (C) ("symplectic neural control"):** Respect Liouville's theorem ($\det D\Phi_h = 1$) — conservative symplectic maps belong strictly in Track 5A; dissipative stabilizing feedback belongs strictly in Track 5B as a forced discrete Lagrange–d'Alembert ZOH map.
   - **HARD BAN on Python/PyTorch/CUDA in `PhysProof` or `physproof-system`** (`physproof-system` is a direct Lake dependency of `PhysProof`). Run the Track 5B Colab `G4`/`L4` pilot strictly in ephemeral `/tmp/track5b-scratch/` on the isolated GPU VM (or external local scratch outside both repos); mint `mischa-thisness/physproof-forge` (MIT) ONLY after Gate `G3` passes.
4. **Repo & Privacy Hygiene:** Keep `PhysProof` 100% pure Lean (strict 1-line `/-! <Title> — <Summary>. -/` after `import`s, zero `--` narration comments, zero stray `#check`/`#print axioms`, verified with `python <physproof-live>/scripts/check_lean_hygiene.py`). Zero PII, personal emails, hostnames, private IPs, or tokens anywhere.

---

### Step 0 — Day-0 Pre-Flight Hygiene & `G0` Verification (Gates G0 & G1)
1. **Verify `G0` (Code Already Deployed at `physproof-live` `27b5f1c`):** The P0 `SELECT COUNT(*)` `O(1)` counter fix and `HELLO_MAX_TEXT_CHARS = 256 KiB` bound are already live on `https://physproof.thisness.us/`. Before ever enabling `room=control` live streaming in Track 5B, confirm via Cloudflare GraphQL/dashboard that daily DO `rowsRead < 1M/day` and note the account billing SKU. *(Track 5A & offline `#control` v0 write `0` DO rows and are NOT blocked by dashboard check.)*
2. **Execute Targeted `PhysProof` Hygiene Cleanup (`Gate G1`):**
   - Upgrade `PhysProof/Physics/Classical/Hamiltonian.lean` (`L490–496`) and `PhysProof/Targets/NeuralVerification.lean` (`ibp_relu_sound`, `ibp_affine_relu_sound`) from `assert_no_sorry` to `assert_pure_kernel`.
   - Delete or quarantine/re-scope the 3 hypothesis-echoing wrappers in `PhysProof/Targets/NeuralVerification.lean` (`L569–613`: `neural_extends_bf_gap_detection`, `neural_simulation_thesis`, `neural_yangmills_gap_bound`) and sync `RootGates.lean` / `HeadlineScopeLedger.lean` if touched.
   - Leave 1D `Lagrangian.lean` / `Noether.lean` and 3,340-line `NeuralApproximation.lean` **untouched**.
   - Verify targeted Colab build + `check_lean_hygiene.py` (`0` violations).

---

### Step 1 — Track 5A: Pure-Lean Symplectic Integrators & Multi-DOF Discrete Noether (Independent `v1.0` Flagship · HARD GATE G2)
**Ship and merge Track 5A standalone to `main` before starting `#control` v0 or Track 5B.**

1. Author isolated pure-Lean modules directly over `Fin n → ℝ` / `EuclideanSpace ℝ (Fin n)` (reusing polymorphic `canonicalSymplecticForm` in `PhysProof/Physics/Classical/Hamiltonian.lean`):
   - `PhysProof/Physics/Classical/Symplectic/` — Exact canonical symplecticity ($\Phi_h^*\omega = \omega$ / $D\Phi_h^\top J D\Phi_h = J$) for:
     1. Symplectic Euler
     2. Störmer–Verlet (Leapfrog)
     3. Yoshida 4th-order composition
     4. Implicit Midpoint (Cayley transform identity)
   - `PhysProof/Physics/Classical/DiscreteMechanics/` — Multi-DOF Discrete Variational Integrators & **Discrete Noether Theorem** ($S_d = \sum_k L_d(q_k, q_{k+1}, h)$, discrete Euler–Lagrange, exact telescoping conservation of discrete momentum under $L_d$-invariant continuous symmetries).
   - **Shadow Hamiltonian & Local Error Bounds:** Exact closed-form modified (shadow) Hamiltonian $\tilde{H}_{\text{HO}}(q, p; h)$ for harmonic-oscillator Störmer–Verlet (exact invariant for $|h\omega| < 2$) + finite-order $O(h^2)$ (Verlet) and $O(h^4)$ (Yoshida) one-step residuals. *(Explicitly do NOT claim Gevrey exponentially long-time BEA or exact nonlinear $H$ conservation.)*
   - **Mandatory Kernel-Proved Negative Controls:**
     1. Explicit Euler secular energy blowup $H_k = (1 + h^2)^k H_0$ on the harmonic oscillator.
     2. Non-symplecticity witness for classical RK4.
     3. State-dependent adaptive step-size counterexample breaking $\Phi_{h(z)}^*\omega = \omega$.
2. Register modules alphabetically in `PhysProof/All.lean`, pin pure-kernel checks in `PhysProof/Validation/RootGates.lean`, register honest `grade := whole` entries in `PhysProof/Validation/HeadlineScopeLedger.lean`, and update `CHANGELOG.md`.
3. **HARD GATE G2:** Pass `physproof-colab check` (`PhysProof.All` + `RootGates`, `0` errors), `assert_pure_kernel` (`⊆ {propext, Classical.choice, Quot.sound}`), `0` violations from `check_lean_hygiene.py`, `/lean-audit` (`lean-epistemic-auditor`), AND export symbolic `lean4export 3.1.0` closures for key 5A positive + negative theorems verifying `< 500 ms` in `physproof-live/public/kernel.wasm` (`nanoda_lib 0.4.33`). Merge Track 5A to `main`.

---

### Step 2 — Offline-First Canvas2D `#control` v0 in `physproof-live` (Post-G2 · Zero DO Writes · Zero WebGPU WGSL)
**Wait to deploy until cleanly rebased onto latest `physproof-live` `origin/main` (serialized with any concurrent Track 3 `#lab` deploy).**

1. Create new `#![no_std]` Rust Wasm crate `crates/physproof-control/` → `public/control.wasm` (`< 64 KB` stripped, zero glue, validated via Wasm magic + `< 512 KiB` cap):
   - Runs local 240 Hz **Störmer–Verlet (Symplectic)** vs. **RK4** vs. **Explicit Euler** rollouts on the conservative 2D double-well Duffing oscillator + harmonic oscillator, outputting $(q, p)$, exact $H(t)$, and shadow $\tilde{H}_2(t)$ into shared linear-memory buffers.
2. Add strictly lazy `#control` view (`public/control_ui.js` dynamically imported on `#control` hash activation — **`0 B` cold-boot delta on `/`**):
   - **Canvas2D ONLY (`>= 60 FPS`) — NO WebGPU WGSL in v1** (defer WebGPU WGSL to v2.0 3D MagLev).
   - **Offline-first (`0` DO writes, never a blank "waiting for Colab GPU" screen):** Renders live phase-space trajectories + dual-trace $H(t)$ vs. $\tilde{H}_2(t)$ oscilloscope comparing Verlet bounded oscillation against RK4/Euler drift, paired with 1-click `~300 ms` `public/kernel.wasm` verification of Track 5A's positive & negative-control proof closures.
3. Pass `npm run verify` + `privacy_scan.py`, confirm header stays non-wrapping at `1280px` & `390px` and `/` cold boot `< 20 ms`, update `CHANGELOG.md`, and deploy.

---

### Step 3 — Parallel Gated Track 5B Empirical Spikes (72h Colab `G4` RTX PRO 6000 CEGIS + 48h Reflection · Gates G3 & G4 / Kill K2)
**Execute strictly as bounded empirical spikes before committing Track 5B to `main` or minting `physproof-forge`.**

1. **Standalone Pure-Kernel Core (`PhysProof/Targets/NeuralControl/`):**
   - `KernelReplay/` (~300–500 LOC, **strictly zero-Mathlib `Init`-only `Int`/`Nat`**): Q4.11 fixed-point `DyadicMLP` + IBP/CROWN triangle relaxation + balanced-tree box partition checker (**NEVER ship monolithic `> 64`-element lists to `kernel.wasm`**, which trap its 8 MiB stack).
   - `RealBridge.lean` (`O(1)` Mathlib bridge, NOT exported to fast Wasm): `Dyadic.toReal` homomorphism + explicit **forced discrete Lagrange–d'Alembert / Strang-split dissipative ZOH Duffing map** (reducing to Verlet strictly at $\delta = 0, u \equiv 0$) + honest **discrete-time ZOH practical stability** (declaring excluded origin ball $B_\epsilon(0)$ in `HeadlineScopeLedger.lean`).
2. **72h Colab `G4` RTX PRO 6000 (96 GB) Single-VM Q4.11 CEGIS Spike (`Gate G3` / `Kill K2`) — Run strictly in `/tmp/track5b-scratch/` on an isolated Colab GPU VM:**
   - **Pre-Flight Check:** Verify available compute-unit runway and concurrent Colab session capacity before spinning up a GPU runtime (never disturb sibling CPU build sessions or provision paid GCP instances).
   - **Provision Isolated GPU Runtime:** Start a dedicated runtime via `colab --config <isolated-colab-gpu-config>.json new --gpu G4` (`10.05 CU/hr`, `96 GB` VRAM). For quick 1–2h 2D Duffing prototyping or if `G4` is temporarily unavailable, use `--gpu L4` (`2.33 CU/hr`, `24 GB` VRAM, 4.3× cheaper) before scaling parallel multi-seed / multi-width (`width 8–32`) `alpha,beta-CROWN` sweeps onto `G4`. *(A local 24 GB discrete GPU is fallback-only if Colab's concurrent session cap is full.)*
   - **Single-VM Closed Loop:** Train compact quantize-before-verify `int16` Q4.11 controllers (`width 8–32`, testing pure-`Nat` / hybrid quadratic+ReLU) on the dissipative 2D Duffing target-well basin; verify via GPU `alpha,beta-CROWN` *after* rounding weights to exact Q4.11; emit sharded `.lean` files (`16–32` shards, `<= 64` cells/list) and run Lean `v4.36.0` + `lean4export 3.1.0` + native `nanoda-verify` right on the same VM to eliminate transfer latency.
   - **Telemetry, Chunking & Mandatory Teardown:** Log run start, sweep milestones, and finish; chunk any `colab upload`/`colab download` artifact transfer `<= 12 MB` (`~25 MB` `/api/contents/` proxy limit); and **immediately stop the isolated Track 5B GPU runtime as soon as the GPU sweep finishes** so an idle `G4` never burns `10.05 CU/hr`.
   - **HARD GATE G3:** Must certify a nontrivial Duffing basin within `<= 4,096` BaB cells, verify clean compilation in `<= 5 min` on standard 8-vCPU Colab CPU High-RAM (`<= 500k` hb/shard, `axioms = []`), pass native `nanoda-verify`, AND pass an adversarial **1-LSB weight perturbation rejection test**.
   - **KILL SWITCH K2:** If `> 4,096` cells, `> 5 min` Colab CPU compile, or `> 500k` hb/shard after 72h, **KILL ReLU BaB Duffing for v1.1** and pivot Track 5B cleanly to **algebraic polynomial/SOS Lyapunov certificates** (`~300 ms` whole-domain symbolic Wasm).
3. **48h Non-WHNF Proof-Term Reflection Upside Spike (`Gate G4`):**
   - Test explicit proof-term DAG reflection on `>= 256` Q4.11 cells in `public/kernel.wasm`: target `< 500 ms` Wasm wall time and `<= 5 MiB` `.ndjson.gz` with zero stack traps.
   - If `G4` PASSES: upgrade Plane 2 to whole-domain browser Wasm. If `G4` FAILS: keep **Two-Plane Verification** (`Plane 1`: Colab CI + native `nanoda-verify` global cover; `Plane 2`: honest `< 250 ms` on-click `1/N Cell Verified (Global Native CI Checked)` browser spot-check bound by SHA-256 Q4.11 weight digest).
4. **Post-G3 Ship (ONLY on G3 PASS):**
   - Mint consolidated MIT GPU-oracle repo `mischa-thisness/physproof-forge` (`physproof-forge`, `control/` subdir + `CHANGELOG.md`).
   - Extend `#control` with immutable R2 replay + SHA-256-bound Two-Plane Verification + opt-in `<= 0.2 Hz` diff-skipped live streaming (`room=control`, circuit-broken at `<= 15k rowsWritten/day` & total DO `rowsRead < 1M/day`, badged `UNVERIFIED / CANDIDATE` until `KERNEL VERIFIED`).
````
