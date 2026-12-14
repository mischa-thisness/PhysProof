# Autonomous `/swarm /goal` Launch Prompts: The Zeta, Quantum Chaos & Multipartite Entanglement Lab (`#lab/zeta`) — Master All-Waves Prompt & Standalone Wave 0–3 Instructions

> [!TIP]
> **How to Use This Execution Playbook**
> - **Option 1 — Run All 4 Waves End-to-End in One Fresh Session (Recommended):** Copy **Prompt A (Master All-Waves `/swarm /goal` Prompt)** below into a fresh autonomous session in `PhysProof`. Unlike abbreviated single-wave prompts, Prompt A embeds the **full, unabridged instructions for Wave 0, Wave 1, Wave 2, and Wave 3** so the swarm executes continuously from `#lab/zeta` launch through final blind `/lean-audit` and signed release.
> - **Option 2 — Run or Resume Any Individual Wave Standalone (`Wave 0`, `Wave 1`, `Wave 2`, or `Wave 3`):** If a session stops or compacts after completing an earlier wave, jump straight to **Prompt B (`Wave 0`)**, **Prompt C (`Wave 1`)**, **Prompt D (`Wave 2`)**, or **Prompt E (`Wave 3`)** below — each is 100% self-contained and verifies the prior wave's gate before executing.
> - **Companion Governance Archive:** Paired with Executive Council Charter [`CNL-20261214-1A9F`](../council/CNL-20261214-1A9F_rh_quantum_chaos_pivot.md), Deep Research Dossier [`DR-20261214-6434`](../research/DR-20261214-6434_rh_quantum_chaos_atg_physproof.md), and the [Four-Wave Master Plan](2026-12-14_zeta_quantum_chaos_lab_master_plan.md).

---

## Prompt A — Master End-to-End `/swarm /goal` Launch Prompt (`Waves 0 → 1 → 2 → 3` Unabridged)

```markdown
/swarm /goal Launch an autonomous, multi-agent, Colab-powered formalization and live-observatory campaign executing Executive Council Ruling `CNL-20261214-1A9F` (grounded on Grade-A Deep Research Dossier `DR-20261214-6434`) end-to-end across **all four waves (`Wave 0 → Wave 1 → Wave 2 → Wave 3`)** in `PhysProof` (`CC0-1.0`) and `physproof-live` (`MIT`, shipping and live-streaming to **`https://physproof.thisness.us/#lab/zeta`**). Do not stop after Wave 0: keep executing autonomously through Wave 1, Wave 2, and Wave 3 until `#lab/zeta` is live in production with its complete append-only chronicle, Stage 0 (`A-0`) and both clean-room `CC0-1.0` quantum leaves compile `EXIT 0` on Google Colab High-RAM, all hygiene & blind 3-mode `/lean-audit` checks pass `3/3 genuine`, zero-PII docs + `DOCS ▾` catalog are synced, Cortex 2.0 ledgers are updated, and SSH-signed commits are landed cleanly.

---

### 0. Principal Schedule Override, Authoritative Docs & Sibling Safety
1. **Immediate 4-Wave Execution Override:** The Principal explicitly waives the Dec 14–18 calendar pause written in `CNL-20261214-1A9F` and authorizes executing **`Wave 0` → `Wave 1` → `Wave 2` → `Wave 3` continuously right now**, subject to strict technical collision-avoidance:
   - Run `git status` / `git log -n 5` across `PhysProof`, `physproof-live`, and `physproof-forge`, and check active Colab runtime sessions and compute-unit balances upfront.
   - **Zero Sibling Clobbers:** `physproof-live` hosts active sibling sub-labs (`#lab/pi`, `#lab/quest`) and `CIC_0` Wasm work — compose strictly additively with any uncommitted or recently landed sibling edits in `physproof-live` (never revert or overwrite `#lab/pi`, `#lab/quest`, or `room=lab`), rebase `PhysProof` onto `origin/main` if `origin/main` advanced, and NEVER run `physproof-colab stop` if a sibling job is active on a shared Colab VM.
   - **Standalone Wave 1 Rule:** Elaborate and `-Dprofiler=true`-verify both new `PhysProof` leaf modules **completely standalone** on `physproof-colab` in Wave 1 BEFORE touching `PhysProof/All.lean` and `PhysProof/Validation/RootGates.lean:243` once atomically in Wave 2.
2. **Authoritative On-Disk Grounding (Read Before Briefing Workers):**
   - Load `swarm_pane` before spawning workers, load `/theorem-solve` and `/lean-audit`, and omit `model` on every `swarm{action:"add"}` call so every worker runs on the user-selected model.
   - Read in `PhysProof`:
     - `docs/council/CNL-20261214-1A9F_rh_quantum_chaos_pivot.md`
     - `docs/research/DR-20261214-6434_rh_quantum_chaos_atg_physproof.md`
     - `docs/blueprints/2026-12-14_zeta_quantum_chaos_lab_master_plan.md`
     - `AGENTS.md` and `TRUST.md`
   - Read in `physproof-live`: `AGENTS.md`, `public/lab_pi.js`, `src/lab_pi_guard.ts`, `public/lab.js`, and `src/worker.ts`.

---

### 1. Non-Negotiable `TRUST.md`, Clean-Room `CC0-1.0` & Hygiene Guardrails
1. **Frozen Surfaces & Exact Baseline Locks:**
   - `PhysProof/Targets/RiemannHypothesis.lean` (`359` LOC) and `lakefile.toml` stay **100% untouched** (`Gate G6` NO-GO).
   - `PhysProof/Validation/HeadlineScopeLedger.lean` stays locked at **`38` headlines** (`0` new `PP-XXXX` headlines, `0` new `nanoda_lib` Wasm NDJSON closures in `proofs.json`).
   - `0` new axioms (`79` project / `0` vendored), `0` `sorry`s (`12` permanent-`sorry` modules untouched), `0` escape hatches (`implemented_by`, `csimp`, `@[extern]`, `unsafe`, `skipKernelTC`, `trustedArith`, `bv_decide`; `native_decide <= 24`), and `unusedPhysicsHyp` locked at **`28` errors**.
   - Never weaken a theorem statement or add vacuous premises to compile (`patience = 3` on irreducible obstructions).
2. **Zero-Tolerance `CC0-1.0` Clean-Room Firewall:**
   - **Forbidden Sources (Zero Reading/Adapting by Lean Authors):** Eto's `hexagon:2612.01637v1` (`CC BY-NC-ND 4.0`), Alpöge's `alpo.ge` (`All Rights Reserved`) / `lsernau/grh-lean` / `leanprover-community/riemann-hypothesis`, `github.com/openai/math` (`Apache-2.0`, `Price/Defs.lean`, Families `379–384`), and internal `Apache-2.0` files (`BerryKeatingDilation/*` `private` helpers, `GridState.lean`, `SchurHadamard.lean`, `PaperLib/*`).
   - **Clean-Room Basis:** Schur (1911), Gaudin–Mehta (1960), Dyson (1962), Strassen (1988), Beslin–Ligh (1989), Bennett et al. (*Phys. Rev. A* 53, 2046, 1996), and Christandl–Vrana–Zuiddam (*JAMS* 2023), built solely on `CC0-1.0` `PhysProof/QuantumInfo/*`, `PhysProof/Mathlib/IteratedTensor.lean`, Mathlib `v4.36.0`, and `TauCeti`.
3. **Banned Identifiers & Pure-Lean Minimalism:**
   - **Banned Identifiers:** `cue_*`, `bostConnes_*`, `montgomery_*`, `connes_*`, `atg_*`, `coldPrice_*`, `erh_*`, `gapSpacing_*`.
   - **Pure-Lean Hygiene:** Exactly one 1-line `/-! <Title> — <Summary>. -/` after `import`, `0` `--` line comments, `0` non-`#guard_msgs` `/--` docstrings, `0` stray `#check`/`#print axioms`, `0` scratch files in the git worktree, and 100% Google Colab High-RAM builds via `physproof-colab` / `colab_profiled_build.py` (`0` local `lake build`).

---

### 2. Parallel Non-Colliding Swarm Roster
1. **`coordinator` (`workspace="inherit"` in `PhysProof`):** Owns `swarm_pane`, Wave 0 `RootGates.lean` (`A-0`), Wave 2 atomic `All.lean` + `RootGates.lean` integration & full `physproof-colab build`, Wave 3 Cortex 2.0 closeout, and SSH-signed git commits.
2. **`live-observatory` (`workspace="inherit"`, owns `physproof-live`):** Ships **`https://physproof.thisness.us/#lab/zeta`** in **Wave 0** (`+0 B` on `/`), streams vivid 6-part append-only dispatches (`PUT` `lab/zeta-manifest.json` + `room=lab`) in real time as `leaf1-gram-entropy`, `leaf2-fermion-dpp`, and `blind-auditor` post blockers/pivots/proofs throughout **Waves 1–2**, and lands the final Victory Chronicle + `DOCS ▾` (`public/docs_catalog.js`) sync in **Wave 3**.
3. **`leaf1-gram-entropy` (`workspace="share"` in `PhysProof`):** Authors standalone `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean` (`<= 260` LOC, `<= 90 s`, `<= 16 GiB` RSS) in **Wave 1**, posting every real Lean blocker & pivot immediately to `@live-observatory`.
4. **`leaf2-fermion-dpp` (`workspace="share"` in `PhysProof`):** Authors standalone `PhysProof/Physics/Quantum/FermionSineDPP.lean` (`<= 260` LOC, `<= 90 s`, `<= 16 GiB` RSS, Clauses `1a–1d`, Clause `1e` hard-cut) in **Wave 1**, posting every real Lean/`TauCeti` blocker & pivot immediately to `@live-observatory`.
5. **`docs-publisher` (`workspace="share"` in `PhysProof`):** Updates `CHANGELOG.md` (`## [Unreleased]`) and `docs/README.md` in **Wave 3**, verifying `0` PII / `0` personal identifiers / `0` local paths / `0` broken links via `publish_session_docs.py audit`.
6. **`blind-auditor` (`workspace="inherit"`, read-only gatekeeper routed around authors):** Runs `lean_epistemic_scan.py --fail-on-bypass`, `check_lean_hygiene.py --vendor-audit`, banned-identifier grep, `CC0-1.0` clean-room check, `privacy_scan.py`, and blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`) in **Wave 2**, posting audit dispatches to `@live-observatory`.
7. **`monitor` (`workspace="inherit"`):** Dedicated `swarm_monitor` worker preventing stalls across all 4 waves.

---

### 3. Unabridged Four-Wave Execution Plan (Execute Waves 0 → 1 → 2 → 3 Completely!)

#### WAVE 0 — `#lab/zeta` Production Subpage (`physproof-live`) & Stage 0 `A-0` Confinement (`PhysProof`)
1. **`physproof-live` (`#lab/zeta` Live Deploy, `+0 B` on `/`):**
   - Route `'zeta'` (`#lab/zeta`) in `parseLabHash` (`public/app.js`), add the `ZETA & CHAOS` sub-tab in `public/lab.js`, and register `#lab/zeta` in `public/palette.js`, strictly lazy-loading `public/lab_zeta.js`, `public/lab_zeta.css`, and `/lab-zeta.json` (`public/data/lab-zeta.json` fallback + R2 `lab/zeta-manifest.json`), using OLED `#000000` styling, `domEl`/`svgEl` only (`0` `innerHTML`, `0` inline styles).
   - Add fail-closed `src/lab_zeta_guard.ts` (`processLabZetaManifestPut`, schema `'ppl-lab-zeta-v1'`, `append_only: true`, strictly monotonic `seq`, HTTP `409` on any prior `dispatches[]` deletion/mutation, modeled 1:1 on `src/lab_pi_guard.ts`) + unit tests, wired into `src/worker.ts` (`GET /lab-zeta.json` + Bearer `PUT /` for `lab/zeta-manifest.json` with `purgeEdgeCache(url.origin, ['/lab-zeta.json'])`).
   - Implement `#![no_std]` Rust `crates/physproof-ui` → `ui.wasm` exports for:
     - **Explorer 1 (1D Ring Fermion Slater DPP & Sine-Kernel Bench):** Interactive $N \in [2, 128]$ evaluating $R_2^{(N)}(0, r/N) = 1 - \left(\frac{\sin(\pi r)}{N \sin(\pi r / N)}\right)^2$ (`< 2 ms`), showing the Pauli hole $R_2(0)=0$ and $\frac{\pi^2}{3}r^2$ quadratic repulsion vs. flat Poisson coincidence $R_{2,\mathrm{Pois}} \equiv 1$, converging to $1 - \operatorname{sinc}^2(\pi r)$, plus the Plancherel tent form-factor $\Lambda(\alpha)$ SVG plot.
     - **Explorer 2 (Procrustean 2-Qubit SLOCC Filter & Prime-Cutoff Entanglement Bench):** Interactive state angle $\theta \in (0, \pi/4)$ + local SLOCC filter slider showing marginal $S_{\mathrm{vN}}(\rho'_A)$ climbing to $\ln 2$ (`1.000 bit`) while discrete rank stays `2` (vs. `hadamardChannel` dephasing), plus `Fin 3 × Fin 2` ($2^a 3^b \le C$) multiplicative prime-box ($I(A:B)=0$) vs. additive-cutoff ($C=6 \implies I(A:B)>0$) inspector.
   - Include the **7-Perspective Obstruction Atlas**, **`G1–G6` RH Gate Scorecard**, **`15 s` live auto-refresh toggle + unseen-dispatch pulse badge**, and **6-part narrative dispatch cards** (`1 · HYPOTHESIS`, `2 · WHY IT'S COOL`, `3 · THE BLOCKER`, `4 · THE AHA & SOLUTION PIVOT`, `5 · HARD KERNEL & COLAB EVIDENCE`, `6 · WHAT'S NEXT`), seeded with **Dispatches `#1–#4`** (Lineage/Gamburd "Second Kind" bypass; Falsified SLOCC `Sᵥₙ` conjecture → Bennett Procrustean `(3/5, 4/5)` pivot; `BerryKeatingDilation` `F1` catch & Clause `1e` Paley–Wiener amputation; Stage 0 `RootGates.lean` confinement).
   - Run `npm run verify` + `scripts/privacy_scan.py` (`0` hits) + `+0 B` `/` cold-boot check, and deploy so `https://physproof.thisness.us/#lab/zeta` returns HTTP `200`.
2. **`PhysProof` Stage 0 (`PhysProof/Validation/RootGates.lean`, `<= 14` LOC, `0` Added Declarations):**
   - After line 30 of `RootGates.lean`, add `assert_axiom_carriers_confined` locks for `PhysProof.RiemannHypothesis.MontgomeryPairCorrelationHolds.placeholder` (to `.placeholder` and `montgomeryPairCorrelation`) and `PhysProof.RiemannHypothesis.ConnesTraceFormulaHolds.placeholder` (to `.placeholder` and `connesTraceFormula`).
   - After line 382 of `RootGates.lean`, add `assert_pure_kernel` pins for `PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.{pointSpectrum_dilationClosure, pointSpectrum_freeBbmRealization, purePointSubspace_dilationClosure, isPurelyAbsolutelyContinuousOn_dilationClosure, not_isStrictHermiteBiehler_deBrangesXiCandidate}`.
   - Verify via `physproof-colab check PhysProof/Validation/RootGates.lean` (`EXIT 0`, **`0` drift** on `RootGates.lean:243`'s `64415` `#guard_msgs` pin) and push live Stage-0 verification telemetry to `#lab/zeta` Dispatch `#4`!

---

#### WAVE 1 — Parallel Clean-Room `CC0-1.0` Quantum Leaves & Real-Time `#lab/zeta` Blocker/Pivot Dispatches
*(Both workers run `/theorem-solve` with `rsi_guard.py pin` and `patience = 3`, do NOT touch `All.lean` or `RootGates.lean` in Wave 1, verify standalone Colab `-Dprofiler=true` under `<= 90 s` / `<= 16 GiB` RSS / `<= 260` LOC, and stream live dispatches `#5, #6, #7, ...` to `#lab/zeta` via `@live-observatory` whenever a real Lean blocker, counterexample, or proof milestone happens!)*

1. **Wave 1A (`leaf1-gram-entropy`) — `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean` (`<= 260` LOC):**
   - **Allowed Imports:** `Mathlib.Analysis.Matrix.Order` (`Matrix.PosSemidef.hadamard`), `PhysProof.QuantumInfo.{VonNeumann,Channel,DPI,SSA,Entanglement}`, `PhysProof.Util.AssertPureKernel`, `Mathlib.Util.AssertNoSorry`.
   - **Section 1 (Hoist-Ready QI Primitives — Zero Arithmetic Types):**
     - Prove `Hₛ_prod`, `Sᵥₙ_prod (ρ : MState d₁) (σ : MState d₂) : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ` (via `MState.spectrum_prod` at `MState.lean:424` and $\sum p_i = \sum q_j = 1$), and `qMutualInfo_prod_eq_zero : qMutualInfo (ρ ⊗ᴹ σ) = 0`.
     - Construct unit-diagonal `hadamardChannel (C : Matrix d d ℂ) (hPSD : C.PosSemidef) (hDiag : ∀ i, C i i = 1) : CPTPMap d d` (`[Fintype d] [DecidableEq d]`) acting by $X \mapsto C \odot X$ (`CPTPMap.CPTP_of_choi_PSD_Tr` + `Matrix.PosSemidef.hadamard`).
     - Prove `qRelativeEnt_DPI` & `sandwichedRenyiEntropy_DPI` instantiations, unital entropy non-decrease `Sᵥₙ_le_hadamardChannel : Sᵥₙ ρ ≤ Sᵥₙ (hadamardChannel C hPSD hDiag ρ)` (by applying `qRelativeEnt_DPI` against fixed point `MState.uniform`), and boundary controls `hadamardChannel_ones_eq_id` ($C_{ij}=1$) vs. `hadamardChannel_one_eq_dephase` ($C = I_d$).
   - **Section 2 (Ternary GHZ SSA & Single-Copy SLOCC Rank vs. Procrustean `Sᵥₙ` Counterexample):**
     - Define `ghz3Ket (r : ℕ) [NeZero r] : Ket (Fin r × Fin r × Fin r)` ($r^{-1/2}$ on `i = j ∧ j = k`), prove reduced single-party entropy equals `Real.log r` (vs. `0` on `Ket.prod`), and instantiate `Sᵥₙ_strong_subadditivity`.
     - Prove bipartite single-copy SLOCC discrete **marginal-rank** monotonicity `slocc_localFilter_marginalRank_le : (ρ'.traceRight).m.rank ≤ (ρ.traceRight).m.rank` under $L = A \otimes_K I_{dB}$ ($\operatorname{Tr}(L \rho L^\dagger) > 0$) via `Matrix.rank_mul_le`.
     - **Mandatory Negative Control (`slocc_localFilter_Sᵥₙ_not_monotone`):** On `Fin 2 × Fin 2`, prove that invertible local filter $A = \operatorname{diag}(4/5, 3/5)$ ($L = A \otimes_K I_2$, $\det A = 12/25 \neq 0$) maps $|\psi_{3,4}\rangle = \frac{3}{5}|00\rangle + \frac{4}{5}|11\rangle$ (`Sᵥₙ` strictly `< Real.log 2`) after normalization to the Bell state `Ket.MES (Fin 2)` (`Sᵥₙ = Real.log 2`), refuting single-copy SLOCC `Sᵥₙ` monotonicity.
   - **Section 3 (Finite 2-Prime Box vs. Additive Cutoff Entanglement, `<= 60` LOC):**
     - On `Fin 3 × Fin 2` ($2^a 3^b$), prove multiplicative prime-box pure state satisfies `MState.IsSeparable` and `qMutualInfo = 0`, whereas normalized additive-cutoff pure state on `{(a,b) | 2^a * 3^b ≤ 6}` (`5` supported pairs $\{1,2,3,4,6\}$, `(2,1) -> 12` excluded) fails `Ket.IsProd` (`1/5 ≠ 0`), hence satisfies `¬ IsSeparable` (`MState.pure_separable_iff_IsProd` at `Entanglement.lean:123`) and `0 < qMutualInfo`.
   - Pin `assert_no_sorry` and `assert_pure_kernel` on all primary theorems and verify standalone Colab `-Dprofiler=true` (`<= 90 s`, `<= 16 GiB` RSS, `<= 260` LOC).

2. **Wave 1B (`leaf2-fermion-dpp`) — `PhysProof/Physics/Quantum/FermionSineDPP.lean` (`<= 260` LOC, Clause `1e` HARD-CUT):**
   - **Allowed Imports:** `PhysProof.Mathlib.IteratedTensor` (`inner_antiTensor_antiTensor_eq_factorial_det`), `Mathlib.Analysis.Fourier.LpSpace` (`Lp.fourierTransformₗᵢ`), `TauCeti.Analysis.Fourier.{LpSpace,Convolution,Inversion}` (`Real.fourier_convolution_eq`), `Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`, `PhysProof.Util.AssertPureKernel`, `Mathlib.Util.AssertNoSorry`.
   - **Clause `1a` (Finite-$N$ 1D Ring Free-Fermion Slater 2-Point DPP & Pauli Exclusion):**
     - From $N$ orthonormal 1D ring plane-wave modes ($k : \text{Fin } N$), consume `inner_antiTensor_antiTensor_eq_factorial_det` ($n = 2$) to prove $R_2^{(N)}(x,y) = K_N(x,x)K_N(y,y) - |K_N(x,y)|^2$, DPP bounds $0 \le R_2^{(N)}(x,y) \le K_N(x,x)K_N(y,y)$, and Pauli exclusion node $R_2^{(N)}(x,x) = 0$.
     - Prove Poisson / distinguishable coincidence negative control $R_{2,\mathrm{Pois}}(x,x) = 1 > 0 = R_2^{(N)}(x,x)$ (`HongOuMandel.lean` fermionic twin).
   - **Clauses `1b` & `1c` (Unfolded Sine-Kernel Limit & Quadratic Pair-Correlation Repulsion):**
     - Watch Mathlib's normalization `Real.sinc u = sin u / u`: always pass `Real.pi * r` for $\operatorname{sinc}(\pi r) = \frac{\sin(\pi r)}{\pi r}$!
     - Prove unfolded scaling convergence $\frac{1}{N^2} R_2^{(N)}(0, r/N) \to 1 - (\operatorname{sinc}(\pi r))^2$ as $N \to \infty$, and define `fermionSinePairCorrelation (r : ℝ) := 1 - (Real.sinc (Real.pi * r)) ^ 2`.
     - Prove `fermionSinePairCorrelation 0 = 0`, `0 ≤ fermionSinePairCorrelation r ≤ 1`, and short-range quadratic **2-point pair-correlation** enclosure (`fermionSineKernel_pairCorrelation_quadratic`): $\frac{\pi^2}{3} r^2 - \frac{2\pi^4}{45} r^4 \le 1 - \operatorname{sinc}^2(\pi r) \le \frac{\pi^2}{3} r^2$ for $|\pi r| \le 1$ (zero `gapSpacing_*` / `cue_*` / `montgomery_*` naming).
   - **Clause `1d` ($L^1 \cap L^2$ Boxcar/Tent $\leftrightarrow \operatorname{sinc}^2$ Plancherel Duality — `<= 110` LOC / `<= +45 s` Sub-Cap):**
     - For $\lambda > 0$, define boxcar $b_\lambda = \mathbf{1}_{[-\lambda,\lambda]} \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and tent $\Lambda_{2\lambda} = b_\lambda \star b_\lambda$, proving $\widehat{\Lambda_{2\lambda}}(\xi) = (\widehat{b_\lambda}(\xi))^2 = 4\lambda^2 \operatorname{sinc}^2(2\pi\lambda\xi)$ and Plancherel norm identity $\|b_\lambda\|_{L^2}^2 = \|\widehat{b_\lambda}\|_{L^2}^2 = 2\lambda$ via `Real.fourier_convolution_eq` + `Lp.fourierTransformₗᵢ`.
     - **Armed Kill-Switch Fallback:** If `TauCeti` `AEEqFun`/`MemLp` glue pushes Clause `1d` past `110` LOC or `+45 s` Colab elaboration, automatically pivot `1d` to the exact finite `intervalIntegral` cosine duality $\int_{-2\lambda}^{2\lambda} (2\lambda - |t|)\cos(2\pi\xi t)\,dt = 4\lambda^2 \operatorname{sinc}^2(2\pi\lambda\xi)$ and emit the live pivot postmortem dispatch to `#lab/zeta`!
   - Pin `assert_no_sorry` and `assert_pure_kernel` on all primary theorems and verify standalone Colab `-Dprofiler=true` (`<= 90 s`, `<= 16 GiB` RSS, `<= 260` LOC).

---

#### WAVE 2 — Atomic Barrel Registration, Full Colab Build, Hygiene Gates & Blind 3-Mode `/lean-audit`
1. **Atomic `All.lean` & `RootGates.lean` Merge (`coordinator`):**
   - Integrate verified `MultipartiteGramEntropy.lean` and `FermionSineDPP.lean` into `PhysProof` (`0` other project modules import either leaf).
   - Insert `import PhysProof.Physics.Quantum.FermionSineDPP` and `import PhysProof.Physics.Quantum.MultipartiteGramEntropy` alphabetically in `PhysProof/All.lean`.
   - Append root `assert_pure_kernel` pins in `PhysProof/Validation/RootGates.lean` for all primary theorems and negative controls of both leaves.
   - Update `PhysProof/Validation/RootGates.lean:243`'s `#guard_msgs` declaration count **exactly once** (`unusedPhysicsHyp` locked at **`28` errors**, `7/7` zero-error linters at `0`, `HeadlineScopeLedger` at `38`, `79` project / `0` vendored axioms, `12` permanent `sorry`s).
2. **Full Cloud Corpus Build & Mechanical Hygiene:**
   - Run `physproof-colab build PhysProof.Validation.RootGates PhysProof.All` (`EXIT 0`, `< 45 GiB` peak RAM).
   - Run `check_lean_hygiene.py --physproof-dir <PhysProof> --vendor-audit` (`0` violations), `lean_epistemic_scan.py --fail-on-bypass` (`0` findings), and banned-identifier grep (`0` hits for `cue_|bostConnes_|montgomery_|connes_|atg_|coldPrice_|erh_|gapSpacing_`).
3. **Independent Blind 3-Mode `/lean-audit` (`blind-auditor` Routed Around Authors):**
   - Run `lean-epistemic-auditor` across all 3 blind single-failure-mode passes (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`).
   - Emit a live `#lab/zeta` Audit Dispatch detailing every check and any fixed edge case; block Wave 3 until **`3/3 bucket=genuine`**.

---

#### WAVE 3 — `#lab/zeta` Victory Chronicle, `DOCS ▾` Sync, Zero-PII Audit, Cortex 2.0 Closure & Signed Release
1. **`physproof-live` Victory Chronicle & `DOCS ▾` Catalog Sync (`live-observatory`):**
   - Update `public/data/lab-zeta.json` and `PUT` final `lab/zeta-manifest.json` to R2 (with edge cache purge): flip all verified theorem pills to **`PROVED & KERNEL-VERIFIED`** with exact commit SHAs, `#print axioms` footprints, audited declaration counts, Colab `-Dprofiler=true` wall times & GiB RSS, verified `#source` deep links, and the final **Victory Chronicle Dispatch**.
   - Sync `public/docs_catalog.js` (`DOCS ▾` menu) to include `CNL-20261214-1A9F`, `DR-20261214-6434`, and both `2026-12-14_zeta_quantum_chaos_lab_*` blueprints.
   - Run `npm run verify` + `scripts/privacy_scan.py` (`0` hits) + `+0 B` `/` cold-boot check and deploy live (`https://physproof.thisness.us/#lab/zeta` HTTP `200`).
2. **`PhysProof` Changelog & Zero-PII Audit (`docs-publisher` + `coordinator`):**
   - Update `CHANGELOG.md` (`## [Unreleased]`, Keep a Changelog 1.1.0) and `docs/README.md`, and run `publish_session_docs.py audit --repo <PhysProof>` (`0` privacy findings, `0` broken links).
3. **Cortex 2.0 Memory & Signed Git Closeout (`coordinator`):**
   - Record execution outcomes in Cortex 2.0 (`memory_store`, `artifact_upsert`, `kg_upsert_relation`, `research_dossier_update`, `council_decision_update`, `intent_manage` for `2027-01-15`).
   - Kill finished `share` swarm workers cleanly (`swarm{action:"kill"}`), create ED25519 SSH-signed commits using the repository's configured GitHub noreply identity (zero personal identifiers), push cleanly, stop any idle Colab VM owned solely by this session (preserving sibling jobs), and confirm `0.00 CU/hr` own burn.
```

---

## Standalone Per-Wave Continuation Prompts (`Wave 0`, `Wave 1`, `Wave 2`, `Wave 3`)

Use any of the four standalone prompts below when executing or resuming a single wave in an isolated session.

### Prompt B — Standalone Wave 0 Instructions (`#lab/zeta` Production Launch + Stage 0 `A-0` Confinement)

```markdown
/swarm /goal Execute **Wave 0** of Executive Council Ruling `CNL-20261214-1A9F`: ship **`https://physproof.thisness.us/#lab/zeta`** live in `physproof-live` (`+0 B` cold boot on `/`) with both `ui.wasm` explorers, fail-closed append-only R2 `lab/zeta-manifest.json` plumbing, and Foundational Dispatches `#1–#4`, AND land zero-declaration **Stage 0 (`A-0`)** carrier confinement + `BerryKeatingDilation` pure-kernel pins in `PhysProof/Validation/RootGates.lean`.

1. **Read First:** Read `docs/council/CNL-20261214-1A9F_rh_quantum_chaos_pivot.md`, `docs/research/DR-20261214-6434_rh_quantum_chaos_atg_physproof.md`, `docs/blueprints/2026-12-14_zeta_quantum_chaos_lab_master_plan.md` (§3), `AGENTS.md`, and `TRUST.md` in `PhysProof`, plus `AGENTS.md`, `public/lab_pi.js`, `src/lab_pi_guard.ts`, `public/lab.js`, and `src/worker.ts` in `physproof-live`. Load `swarm_pane` and omit `model` on all `swarm{action:"add"}` calls. Check `git status` across both repos and active Colab runtime sessions upfront — compose additively with `#lab/pi` and `#lab/quest` in `physproof-live` with zero clobbers!
2. **`physproof-live` (`#lab/zeta` Production Launch):**
   - Add `'zeta'` (`#lab/zeta`) to `parseLabHash` (`public/app.js`), add the `ZETA & CHAOS` sub-tab (`public/lab.js`), and register `#lab/zeta` (`public/palette.js`), lazy-loading `public/lab_zeta.{js,css}` and `/lab-zeta.json` (`public/data/lab-zeta.json` + R2 `lab/zeta-manifest.json`), using OLED `#000000` × neon styling and `domEl`/`svgEl` only (`0` `innerHTML`, `0` inline styles, `+0 B` on `/`).
   - Implement `src/lab_zeta_guard.ts` (`processLabZetaManifestPut`, schema `'ppl-lab-zeta-v1'`, `append_only: true`, strictly increasing `seq`, HTTP `409` on any prior `dispatches[]` mutation/truncation) + unit tests, wired into `src/worker.ts` (`GET /lab-zeta.json` + Bearer `PUT /` with `purgeEdgeCache(url.origin, ['/lab-zeta.json'])`).
   - Add `#![no_std]` Rust `crates/physproof-ui` → `ui.wasm` functions for Explorer 1 (1D Ring Fermion Slater DPP $R_2^{(N)}(0, r/N)$ for $N \in [2,128]$ vs. Poisson coincidence + Dyson $1 - \operatorname{sinc}^2(\pi r)$ + Plancherel tent $\Lambda(\alpha)$) and Explorer 2 (Procrustean 2-qubit SLOCC filter $\theta \in (0,\pi/4)$ showing $S_{\mathrm{vN}} \uparrow \ln 2$ while rank stays `2` vs. `hadamardChannel` dephasing + `Fin 3 × Fin 2` prime-box vs. $2^a 3^b \le 6$ cutoff).
   - Seed 6-part Dispatches `#1–#4`, `15 s` live polling toggle + unseen badge, 7-Perspective Obstruction Atlas, and `G1–G6` RH Gate Scorecard. Verify `npm run verify` + `scripts/privacy_scan.py` (`0` hits) and deploy live (`https://physproof.thisness.us/#lab/zeta` HTTP `200`).
3. **`PhysProof` Stage 0 (`PhysProof/Validation/RootGates.lean`, `<= 14` LOC, `0` Added Declarations):**
   - Keep `RiemannHypothesis.lean`, `HeadlineScopeLedger.lean`, `All.lean`, and `lakefile.toml` untouched.
   - Add `assert_axiom_carriers_confined` locks after line 30 for `PhysProof.RiemannHypothesis.MontgomeryPairCorrelationHolds.placeholder` and `PhysProof.RiemannHypothesis.ConnesTraceFormulaHolds.placeholder`, and `assert_pure_kernel` pins after line 382 for `PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.{pointSpectrum_dilationClosure, pointSpectrum_freeBbmRealization, purePointSubspace_dilationClosure, isPurelyAbsolutelyContinuousOn_dilationClosure, not_isStrictHermiteBiehler_deBrangesXiCandidate}`.
   - Verify via `physproof-colab check PhysProof/Validation/RootGates.lean` (`EXIT 0`, `0` drift on line 243's `#guard_msgs` count), update `#lab/zeta` Dispatch `#4` with live telemetry, and commit cleanly with ED25519 SSH signature using the repository's configured GitHub noreply identity.
```

---

### Prompt C — Standalone Wave 1 Instructions (Parallel Clean-Room `CC0-1.0` Quantum Leaves + Live `#lab/zeta` Dispatches)

```markdown
/swarm /goal Execute **Wave 1** of Executive Council Ruling `CNL-20261214-1A9F`: author and standalone-verify on Google Colab High-RAM (`-Dprofiler=true`) both `100%` clean-room `CC0-1.0` quantum modules — `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean` and `PhysProof/Physics/Quantum/FermionSineDPP.lean` — while streaming candid, real-time 6-part problem-solving dispatches (`#5, #6, #7, ...`: hypotheses, Lean 4 blockers, pivots, and kernel proofs) live to **`https://physproof.thisness.us/#lab/zeta`**.

1. **Read First & Pre-Flight:** Read `docs/council/CNL-20261214-1A9F_rh_quantum_chaos_pivot.md`, `docs/blueprints/2026-12-14_zeta_quantum_chaos_lab_master_plan.md` (§1.2 & §4), `AGENTS.md`, and `TRUST.md` in `PhysProof`. Load `swarm_pane` and `/theorem-solve`, omit `model` on all `swarm{action:"add"}` calls, check active Colab runtime sessions upfront, and verify Wave 0 (`#lab/zeta` + `RootGates.lean` `A-0`) is in place.
2. **Non-Negotiable Wave 1 Isolation & Clean-Room Rules:**
   - **Do NOT edit `PhysProof/All.lean`, `PhysProof/Validation/RootGates.lean`, `RiemannHypothesis.lean`, `HeadlineScopeLedger.lean`, or `lakefile.toml` in Wave 1.** Both leaves are verified standalone on `physproof-colab` (`colab_profiled_build.py --targets ...`).
   - **Zero-Tolerance `CC0-1.0` Clean-Room:** Strictly zero reading/adaptation from `hexagon:2612.01637v1` (`CC BY-NC-ND 4.0`), `alpo.ge` / `lsernau/grh-lean`, `github.com/openai/math` (`Apache-2.0`), or internal `Apache-2.0` files (`BerryKeatingDilation/*` `private` helpers, `GridState.lean`, `SchurHadamard.lean`, `PaperLib/*`).
   - **Banned Identifiers:** `cue_*`, `bostConnes_*`, `montgomery_*`, `connes_*`, `atg_*`, `coldPrice_*`, `erh_*`, `gapSpacing_*`.
   - **Pure-Lean Hygiene & Per-Leaf Budgets:** Exactly one 1-line `/-! <Title> — <Summary>. -/` after `import`, `0` `--` comments, `0` non-`#guard_msgs` `/--` docstrings, `0` stray `#check`/`#print axioms`, `rsi_guard.py pin` + `patience = 3` (never weaken statements!), **`<= 260` LOC**, **`<= 90 s` Colab `-Dprofiler=true`**, **`<= 16 GiB` peak RSS**, and `assert_no_sorry` + `assert_pure_kernel` on every primary theorem.
3. **Worker `leaf1-gram-entropy` (`workspace="share"`) — `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean`:**
   - *Imports:* `Mathlib.Analysis.Matrix.Order` (`Matrix.PosSemidef.hadamard`), `PhysProof.QuantumInfo.{VonNeumann,Channel,DPI,SSA,Entanglement}`, `PhysProof.Util.AssertPureKernel`, `Mathlib.Util.AssertNoSorry`.
   - *Section 1 (Hoist-Ready QI, `0` arithmetic types):* `Hₛ_prod`, `Sᵥₙ_prod : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ` (`MState.spectrum_prod` at `MState.lean:424`), `qMutualInfo_prod_eq_zero`, and unit-diagonal `hadamardChannel : CPTPMap d d` (`[DecidableEq d]`) proving `qRelativeEnt_DPI`, `sandwichedRenyiEntropy_DPI`, `Sᵥₙ_le_hadamardChannel` (via `qRelativeEnt_DPI` against `MState.uniform`), `hadamardChannel_ones_eq_id`, and `hadamardChannel_one_eq_dephase`.
   - *Section 2 (Ternary GHZ & SLOCC Rank vs. Procrustean `Sᵥₙ` Counterexample):* `ghz3Ket (r : ℕ) [NeZero r] : Ket (Fin r × Fin r × Fin r)` cut entropy `= Real.log r` (vs. `0` on `Ket.prod`) + `Sᵥₙ_strong_subadditivity`; bipartite single-copy SLOCC discrete marginal-rank monotonicity `(ρ'.traceRight).m.rank ≤ (ρ.traceRight).m.rank`; AND mandatory negative control `slocc_localFilter_Sᵥₙ_not_monotone` proving invertible local filter `diag(4/5, 3/5) ⊗ I` maps `(3/5)|00⟩ + (4/5)|11⟩` (`Sᵥₙ < Real.log 2`) to `Ket.MES (Fin 2)` (`Sᵥₙ = Real.log 2`).
   - *Section 3 (`<= 60` LOC):* On `Fin 3 × Fin 2` ($2^a 3^b$), multiplicative prime-box pure state (`IsSeparable`, `qMutualInfo = 0`) vs. normalized additive-cutoff pure state on `2^a * 3^b ≤ 6` (`5` pairs `{1,2,3,4,6}`, `(2,1)->12` excluded -> `¬ IsSeparable` via `Entanglement.lean:123`, `0 < qMutualInfo`).
4. **Worker `leaf2-fermion-dpp` (`workspace="share"`) — `PhysProof/Physics/Quantum/FermionSineDPP.lean` (Clause `1e` HARD-CUT):**
   - *Imports:* `PhysProof.Mathlib.IteratedTensor` (`inner_antiTensor_antiTensor_eq_factorial_det`), `Mathlib.Analysis.Fourier.LpSpace` (`Lp.fourierTransformₗᵢ`), `TauCeti.Analysis.Fourier.{LpSpace,Convolution,Inversion}` (`Real.fourier_convolution_eq`), `Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`, `PhysProof.Util.AssertPureKernel`, `Mathlib.Util.AssertNoSorry`.
   - *Clause `1a`:* Finite-$N$ 1D ring free-fermion Slater 2-point DPP identity $R_2^{(N)}(x,y) = K_N(x,x)K_N(y,y) - |K_N(x,y)|^2$ via `inner_antiTensor_antiTensor_eq_factorial_det` ($n=2$), bounds $0 \le R_2^{(N)}(x,y) \le K_N(x,x)K_N(y,y)$, Pauli node $R_2^{(N)}(x,x) = 0$, and Poisson coincidence negative control $R_{2,\mathrm{Pois}}(x,x) = 1 > 0$.
   - *Clauses `1b` & `1c`:* Unfolded scaling limit $\frac{1}{N^2} R_2^{(N)}(0, r/N) \to 1 - (\operatorname{sinc}(\pi r))^2$ (`Real.sinc (Real.pi * r)`!) and short-range quadratic 2-point pair-correlation enclosure `fermionSineKernel_pairCorrelation_quadratic` ($\frac{\pi^2}{3}r^2 - \frac{2\pi^4}{45}r^4 \le 1 - \operatorname{sinc}^2(\pi r) \le \frac{\pi^2}{3}r^2$ for $|\pi r| \le 1$).
   - *Clause `1d` (`<= 110` LOC / `<= +45 s` sub-cap):* Boxcar $b_\lambda = \mathbf{1}_{[-\lambda,\lambda]} \in L^1 \cap L^2$ & tent $\Lambda_{2\lambda} = b_\lambda \star b_\lambda \leftrightarrow 4\lambda^2 \operatorname{sinc}^2(2\pi\lambda\xi)$ Plancherel identity via `Real.fourier_convolution_eq` + `Lp.fourierTransformₗᵢ` *(auto-fallback to exact finite `intervalIntegral` cosine duality if `> 110` LOC or `> +45 s`)*.
5. **Worker `live-observatory` (Real-Time `#lab/zeta` Dispatches):** Every real Lean blocker, coercion snag, fallback decision, and verified Colab profiler metric from `leaf1-gram-entropy` and `leaf2-fermion-dpp` MUST be published live as an append-only 6-part dispatch (`PUT` `lab/zeta-manifest.json` + `room=lab`) on `https://physproof.thisness.us/#lab/zeta` as Wave 1 unfolds. Merge both standalone-verified `.lean` files cleanly to the `PhysProof` branch (`check_lean_hygiene.py` `0` violations) ready for Wave 2 atomic barrel integration.
```

---

### Prompt D — Standalone Wave 2 Instructions (Atomic `All.lean` Barrel Merge, Full Colab Build & Blind 3-Mode `/lean-audit`)

```markdown
/swarm /goal Execute **Wave 2** of Executive Council Ruling `CNL-20261214-1A9F`: atomically register `FermionSineDPP` and `MultipartiteGramEntropy` in `PhysProof/All.lean`, update `PhysProof/Validation/RootGates.lean:243` once with root `assert_pure_kernel` pins, verify the full `PhysProof` corpus on Google Colab High-RAM, pass all mechanical hygiene/epistemic scanners, and complete an independent blind 3-mode `/lean-audit` (`3/3 bucket=genuine`) while streaming live audit dispatches to **`https://physproof.thisness.us/#lab/zeta`**.

1. **Read First & Verify Wave 1 Prerequisites:** Read `docs/council/CNL-20261214-1A9F_rh_quantum_chaos_pivot.md`, `docs/blueprints/2026-12-14_zeta_quantum_chaos_lab_master_plan.md` (§5), `AGENTS.md`, and `TRUST.md` in `PhysProof`. Load `swarm_pane` and `/lean-audit`, omit `model` on all `swarm{action:"add"}` calls, check `git fetch origin` + active Colab runtime sessions, and confirm both `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean` and `PhysProof/Physics/Quantum/FermionSineDPP.lean` exist (`<= 260` LOC each, `0` `sorry`).
2. **Atomic Coordinator Integration (`PhysProof/All.lean` & `PhysProof/Validation/RootGates.lean`):**
   - Confirm `0` other modules in `PhysProof` import either leaf, and confirm `RiemannHypothesis.lean` (`359` LOC), `HeadlineScopeLedger.lean` (`38`), and `lakefile.toml` are untouched.
   - Insert `import PhysProof.Physics.Quantum.FermionSineDPP` and `import PhysProof.Physics.Quantum.MultipartiteGramEntropy` in strict alphabetical order in `PhysProof/All.lean`.
   - Append `assert_pure_kernel` pins in `PhysProof/Validation/RootGates.lean` for all primary theorems and negative controls exported by `MultipartiteGramEntropy.lean` and `FermionSineDPP.lean`.
   - Run `physproof-colab build PhysProof.Validation.RootGates` to obtain the exact new audited declaration total, update `RootGates.lean:243`'s `#guard_msgs` declaration count **once** (`unusedPhysicsHyp` strictly locked at **`28` errors**, `7/7` zero-error root linters at `0`, `79` project / `0` vendored axioms, `12` permanent `sorry`s), and run full `physproof-colab build PhysProof.Validation.RootGates PhysProof.All` (`EXIT 0`, `< 45 GiB` peak RAM).
3. **Mechanical Hygiene & Epistemic Scanners:**
   - Run `check_lean_hygiene.py --physproof-dir <PhysProof> --vendor-audit` (`0` violations).
   - Run `lean_epistemic_scan.py --fail-on-bypass` (`0` findings, `0` bypasses, `0` `sorry`s).
   - Verify `0` banned-identifier matches (`cue_|bostConnes_|montgomery_|connes_|atg_|coldPrice_|erh_|gapSpacing_`) across all modified/added `.lean` files.
4. **Independent Blind 3-Mode `/lean-audit` (`blind-auditor` Routed Around Authors) & Live `#lab/zeta` Audit Dispatch:**
   - Dispatch `lean-epistemic-auditor` across all 3 blind single-failure-mode audits (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`) on the complete Wave 0–2 diff (explicitly checking `Real.sinc (Real.pi * r)` scaling, `CPTPMap` proof soundness, SLOCC post-selection normalization positivity, prime-cutoff `¬ IsSeparable` non-vacuity, and `CC0-1.0` clean-room independence).
   - Remediate any subtle finding without weakening any theorem statement (re-running Colab `RootGates` + hygiene if touched) until **`3/3 bucket=genuine`**, and push a candid 6-part Audit Dispatch live to `https://physproof.thisness.us/#lab/zeta` (`PUT` `lab/zeta-manifest.json` + `room=lab`).
```

---

### Prompt E — Standalone Wave 3 Instructions (`#lab/zeta` Victory Chronicle, `DOCS ▾` Catalog Sync, Cortex 2.0 Closure & Signed Release)

```markdown
/goal Execute **Wave 3 (Final Release & Closeout)** of Executive Council Ruling `CNL-20261214-1A9F` across `PhysProof` and `physproof-live` (`https://physproof.thisness.us/#lab/zeta`).

1. **Read First & Pre-Flight:** Read `docs/council/CNL-20261214-1A9F_rh_quantum_chaos_pivot.md`, `docs/blueprints/2026-12-14_zeta_quantum_chaos_lab_master_plan.md` (§6), `AGENTS.md`, and `TRUST.md` in `PhysProof`, plus `AGENTS.md` and `public/docs_catalog.js` in `physproof-live`. Verify Wave 2 (`PhysProof.Validation.RootGates`, `check_lean_hygiene.py`, and `3/3 genuine` blind `/lean-audit`) passed cleanly, and check `git status` in `physproof-live` so any sibling `#lab/pi` or `#lab/quest` work is preserved additively.
2. **`PhysProof` Changelog, Docs Index & Zero-PII Audit:**
   - Update `CHANGELOG.md` (`## [Unreleased]`, Keep a Changelog 1.1.0) recording Stage 0 (`A-0` carrier locks + `BerryKeatingDilation` pins), `PhysProof/Physics/Quantum/MultipartiteGramEntropy.lean`, `PhysProof/Physics/Quantum/FermionSineDPP.lean`, final `RootGates.lean` audited declaration counts, Colab `-Dprofiler=true` timings/RSS, and `3/3 genuine` blind `/lean-audit` sign-off.
   - Ensure `docs/README.md` indexes `CNL-20261214-1A9F`, `DR-20261214-6434`, and both `2026-12-14_zeta_quantum_chaos_lab_*` blueprints, and verify `publish_session_docs.py audit --repo <PhysProof>` and `check_lean_hygiene.py --physproof-dir <PhysProof> --vendor-audit` pass with **`0` privacy findings, `0` broken links, and `0` hygiene violations**.
   - Create clean ED25519 SSH-signed commit(s) using the repository's configured GitHub noreply identity (zero personal identifiers) and push cleanly.
3. **`physproof-live` Final `#lab/zeta` Victory Chronicle & `DOCS ▾` Sync:**
   - Update `public/data/lab-zeta.json` and `PUT` `lab/zeta-manifest.json` to R2 (with edge cache purge): set all verified theorem pills to **`PROVED & KERNEL-VERIFIED`** with final `PhysProof` commit SHAs, `#print axioms` badges, Colab profiler timings/RSS, verified `#source` deep links, and append the final **Victory Chronicle Dispatch** (`ppl-lab-zeta-v1` append-only invariant preserved).
   - Add `CNL-20261214-1A9F`, `DR-20261214-6434`, and both `2026-12-14_zeta_quantum_chaos_lab_*` blueprints to `public/docs_catalog.js` (`DOCS ▾` dropdown).
   - Run `npm run verify` + `scripts/privacy_scan.py` (`0` hits) + `+0 B` `/` cold-boot check, commit with ED25519 SSH signature using the repository's configured GitHub noreply identity, deploy to production, and verify `https://physproof.thisness.us/#lab/zeta` and `/lab-zeta.json` return HTTP `200`.
4. **Cortex 2.0 Memory Closeout & Colab Compute Hygiene:**
   - Store the final execution outcome in Cortex 2.0 (`memory_store` with `memory_tier="project"`, `artifact_upsert`, `kg_upsert_relation`), verify `DR-20261214-6434` and `CNL-20261214-1A9F` carry `cortex_logged=true`, and verify the `2027-01-15` revisit Standing Intent (`intent_manage`).
   - Check active Colab runtime sessions: stop any idle Google Colab VM owned solely by this run (never stop a shared VM with active sibling builds) and report final `0.00 CU/hr` own burn + live `#lab/zeta` URL.
```
