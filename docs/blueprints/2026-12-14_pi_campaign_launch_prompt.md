# Autonomous Launch Prompt: The $\pi$ Normality, Irrationality & Chaos Lab (`PhysProof` + Colab + `#lab/pi`)

> [!TIP]
> **How to Launch in a Fresh Session**
> 1. Open a fresh autonomous agent session in `PhysProof` (it will automatically coordinate sibling repos `physproof-live` and `physproof-forge`).
> 2. Type **`/goal`** (recommended for relentless, multi-hour/overnight autonomous execution that keeps crunching across Rungs 1 $\to$ 2 $\to$ 3) — or **`/teamwork`** if you want the live Swarm board pane — followed by a space, and **paste the entire prompt block below**.
> 3. **Companion Research Monograph:** Paired with [Going Deep on $\pi$: 255,000 Live In-Context Digits, a 10-Million-Digit Spectral & Dynamical Scan, and the 4-Tier Theory of Decidability](../research/2026-12-14_pi_deep_analysis_dossier.md).

---

## Copy-Paste Prompt

```markdown
Launch an autonomous, multi-agent, Colab-powered formalization, frontier research, and live-observatory campaign: **"The π Lab: Equidistribution, Irrationality & the Borel Normality Barrier"** across `PhysProof`, `physproof-forge`, and `physproof-live` (`https://physproof.thisness.us/#lab/pi`).

Read `AGENTS.md` and `TRUST.md` in `PhysProof` and `AGENTS.md` in `physproof-live` before making any edits. Use `model="inherit"` across all subagents/workflows (`run_workflow` / `invoke_subagent`), check active Colab runtime sessions and compute-unit balances upfront, offload ALL Lean builds and heavy numerical sweeps to Google Colab via `physproof-colab` (never run heavy `lake build` locally; never stop shared Colab VMs with sibling jobs), and keep crunching autonomously across Rungs 1 -> 2 -> 3 while streaming legible live progress updates to `#lab/pi`.

### Mission Architecture (4 Parallel / Staged Lanes)

#### Lane 1 — `#lab/pi` Dedicated Sub-Cockpit & Live Discovery Chronicle (`physproof-live`)
Build and ship **early** (right after initial scaffolding, then update continuously as theorems and experiments land) a dedicated sub-view **`#lab/pi`** inside the Lab on `https://physproof.thisness.us/`:
1. **Strict `physproof-live` Invariants (Non-Negotiable):**
   - Preserve the **Pure Single-URL `/` Architecture** (`+0 B` cold-boot impact on `/`, `<20 ms` initial paint, OLED `#000000`, strict CSP `script-src 'self' 'wasm-unsafe-eval'`, zero frameworks).
   - Update hash routing in `public/app.js` so `#lab` supports sub-tabs (`#lab` / `#lab/hensen2015_e4` and `#lab/pi`), lazy-loading `public/lab.js` + `public/data/lab-pi.json`.
   - **Forever Append-Only History:** Never truncate, ring-buffer, or delete events from `LiveTraceRoom`, `TelemetryHub`, R2 NDJSON, or the `#lab/pi` progress journal.
2. **Bare-Metal `#![no_std]` Rust Wasm (`crates/physproof-ui` -> `ui.wasm`) + `nanoda_lib` (`kernel.wasm`):**
   - Add zero-dependency Rust Wasm interactive engines in `#lab/pi`:
     - **Live BBP Hex Spigot:** Compute isolated hexadecimal/binary digits of π at arbitrary offsets $d$ in-browser in `<5 ms`.
     - **Bailey–Crandall Chaotic Attractor Explorer:** Step $x_n = \{16 x_{n-1} + R(n)\} \bmod 1$ live in Wasm, plotting orbit density histograms, Weyl exponential-sum spirals $\frac{1}{N}\sum e^{2\pi i h x_n}$, and $\{n\pi\}$ vs $\{16^n \pi\}$ discrepancy decay curves.
     - **1-Click `VERIFY IN WASM KERNEL`:** Export `.ndjson.gz` closures for every proved π theorem so visitors can verify them from scratch in `nanoda_lib` (`kernel.wasm`) inside the browser drawer.
3. **Human-Legible, Creatively Intelligent Progress & Discovery Feed:**
   - Give `#lab/pi` a flagship **"Live Lab Notebook & Discovery Feed"** designed to be genuinely exciting and readable at a glance every time we check in:
     - **Plain-English Dispatch Cards:** Each milestone/attempt logs: *(1) What we just tested or proved, (2) Why it matters in plain English, (3) Evidence (Colab empirical metric or Lean 4 declaration + `#print axioms` + Wasm kernel status), (4) What broke / exact mathematical obstruction hit, and (5) What the swarm is attacking next.*
     - **3-Rung Campaign Scoreboard:** Live status pills (`PROVED & KERNEL-VERIFIED`, `COLAB FALSIFIED`, `UNDER AUDIT`, `PINNED FRONTIER OBSTRUCTION`) across Rungs 1, 2, and 3, with full historical timeline persisted in `public/data/lab-pi.json` + `chronicle/milestones.json` + live `LiveTraceRoom` stream events.

---

#### Lane 2 — Rung 1: Rock-Solid Original Lean 4 Formalizations (`PhysProof/NumberTheory/Pi/*`)
Build sorry-free, pure-kernel Lean 4 modules on top of `PhysProof.ThirdParty.DeepMind.PaperLib.NumberTheory.Equidistribution.{Basic, WeylCriterion, Polynomial}`, `PhysProof.Validation.TheoPhysEvalClaude.PiSeries`, `PhysProof.Foundations.ComputableAnalysis.ComputableReal`, and `PhysProof.Foundations.Probability.MartinLofRandomness`:
1. **`BorelNormality.lean`:**
   - Define base-$b$ digit extraction and `IsBorelNormal (b : ℕ) (α : ℝ)` (asymptotic frequency $b^{-k}$ for every length-$k$ word $w \in (\text{Fin } b)^k$).
   - Prove `isBorelNormal_iff_isEquidistributedModOne_pow`: $\alpha$ is Borel normal in base $b \ge 2 \iff s_n = b^n \alpha$ satisfies `Real.IsEquidistributedModOne` (bridging to `WeylCriterion.lean`).
   - Prove polynomial equidistribution of $\pi$ (`{P(n) * Real.pi} mod 1` for non-constant integer polynomials $P$) and derive an explicit quantitative Weyl-sum & discrepancy bound for `{n * Real.pi} mod 1` parameterized by any irrationality-measure upper bound $\mu(\pi) \le M$.
2. **`BaileyCrandall.lean`:**
   - Prove the **Bailey–Borwein–Plouffe (BBP, 1995)** base-16 series $\pi = \sum_{k=0}^\infty 16^{-k}\left(\frac{4}{8k+1} - \frac{2}{8k+4} - \frac{1}{8k+5} - \frac{1}{8k+6}\right)$.
   - Formalize the **Bailey–Crandall (2001)** rational-kick dynamical system $x_0 = 0, \; x_n = \left\{16 x_{n-1} + \frac{120n^2 - 89n + 16}{512n^4 - 1024n^3 + 712n^2 - 206n + 21}\right\}$ and **prove unconditionally in Lean 4** that `Real.IsEquidistributedModOne x → IsBorelNormal 16 Real.pi` (and `IsBorelNormal 2 Real.pi`).
3. **`SahaSinhaSeries.lean`:**
   - Upgrade `PiSeries.lean` from finite $K=10$ rational enclosures to a full analytic proof of the **Saha–Sinha (2024 *Phys. Rev. Lett.*)** string-scattering identity: $\forall \lambda > 0, \; 4 + \sum_{n=1}^\infty \text{origTerm}(\lambda, n) = \text{Real.pi}$, including its $\lambda \to \infty$ Madhava–Leibniz limit.
4. **`DigitDecidability.lean`:**
   - Formalize the **Table-Maker's Dilemma Defeat Theorem**: for any irrational computable real $\alpha$ with effective irrationality bound $|\alpha - p/q| \ge C q^{-M}$, runs of consecutive `(b - 1)` or `0` digits after index $n$ have length $O(M n)$, giving total polynomial-lookahead digit decidability.
   - Prove the **Algorithmic Randomness Duality of $\pi$**: because $\pi$'s prefix bits have $O(\log n)$ program complexity, $\pi$'s binary expansion is **provably NOT Martin-Löf random** (`MartinLofRandomness.lean`), rigorously separating Borel normality (finite-state/Weyl randomness) from algorithmic randomness.

---

#### Lane 3 — Rung 2: Frontier Irrationality Exponent ($\mu(\pi)$) & Flint Hills Forensic Audit + Port
1. Pull the Sept 2026 Apache-2.0 Lean 4 formalization from `github.com/openai/math` (`lean/OAI/NumberTheory/PiExponent/*` claiming `pi_irrationalityExponent_eq_two` [$\mu(\pi) = 2$] and `flint_hills_summable` [$\sum_{n=1}^\infty \frac{1}{n^3 \sin^2 n} < \infty$]) into an isolated scratch staging directory (never commit unverified files to `PhysProof`).
2. Run a **full `PhysProof`-grade adversarial audit**:
   - Compile on Colab, check `#print axioms`, export NDJSON via `lean4export`, and verify through **`nanoda_lib 0.4.33`** (since `openai/math` ran with `enable_nanoda: false`!).
   - Route every definition and theorem statement through blind 3-mode **`/lean-audit`** (`lean-epistemic-auditor`: `vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`) checking that `irrationalityExponent`, `Real.pi`, and `Summable` match standard Mathlib meanings with zero hidden weakening.
3. **Branch on the Forensic Verdict (Both Outcomes Are High-Value!):**
   - **If 100% Sound & Warrant-Faithful:** Adapt it cleanly into `PhysProof` with full SPDX Apache-2.0 attribution in `LICENSES/third-party-manifest.json` (matching `CounterUniversality/TuringSimulation.lean`), plug $\mu(\pi) = 2$ into `BorelNormality.lean` & `DigitDecidability.lean` to unlock **optimal $O(N^{-1+\epsilon})$ linear discrepancy for $\{n\pi\}$** and **$O(n)$ decimal carry lookahead**, and publish the world's first independent `nanoda_lib` Wasm certificate of $\mu(\pi) = 2$ on `#lab/pi`!
   - **If Any Subtle Flaw or Definition Drift Is Found:** Publish the exact forensic counterexample/obstruction card on `#lab/pi`, and instead formalize a rock-solid classical irrationality measure theorem ($\mu(\pi) \le M$ via Mahler/Beukers/Hata Padé integrals) from scratch via `/theorem-solve`.

---

#### Lane 4 — Rung 3: Autonomous Attack & Obstruction Cartography on Bailey–Crandall Hypothesis A
Run an honest, relentless **Colab Numerical Falsifier <-> `/theorem-solve` Formal Prover** loop targeting partial and structural breakthroughs toward **Bailey–Crandall Hypothesis A** and base-$b$ digit diversity of $\pi$:
1. **Strict Epistemic Integrity (`TRUST.md` & `/theorem-solve`):**
   - Pin every target cone via `physproof-forge/guards/rsi_guard.py pin`.
   - **NEVER** weaken theorem statements, smuggle axioms, add vacuous premises, or touch the 12 protected modules in `PermanentSorryRegistry.lean`. Any unproved frontier conjecture must sit either as an explicit hypothesis (`HypothesisA → ...`) or in a clearly labeled conditional/obstruction theorem.
2. **Closed-Loop Colab + Lean Cycle:**
   - Use Colab Python/Numba/GPU workers to run high-precision $10^8+$ step numerical stress tests on candidate sub-lemmas (tail-truncation error bounds on BBP remainders, $p$-adic carry-tree branching, Furstenberg-style closed invariant subset exclusions, finite-window discrepancy bounds, minimum distinct digits in $b$-ary expansions of periods).
   - Whenever Colab falsifies a candidate inequality, log the exact counterexample to `#lab/pi` immediately.
   - Whenever a genuine quantitative reduction, tail bound, non-periodicity theorem, or lower bound on orbit complexity survives Colab falsification, fan out parallel distant `/theorem-solve` proof seeds (`patience = 3` per seed; pivot sideways onto fresh sub-targets upon hitting an irreducible analytic barrier), verify via blind 3-mode `/lean-audit`, export to `nanoda_lib` Wasm, and publish to `#lab/pi`!

---

### Mandatory Quality, Hygiene & Deployment Gates (Every Milestone Commit)
1. **`PhysProof` Gates:**
   - Pure-Lean minimalism: exactly one 1-line `/-! <Title> — <Summary>. -/` after `import`, `0` `--` narration comments, `0` stray `#check`/`#print`, `0` forbidden escape hatches (`TRUST.md`).
   - Register new modules alphabetically in `PhysProof/All.lean`, root pins in `PhysProof/Validation/RootGates.lean` (`PhysProof.lean` stays 3 lines), metadata in `formalization.yaml` + `TagRegistry.lean` + `Omnibus.lean`, and update `CHANGELOG.md`.
   - Pass `physproof-colab build`, all 8 root linters in `RootGates.lean`, `assert_permanent_sorry_registry_valid`, blind 3-mode `/lean-audit`, and `python physproof-live/scripts/check_lean_hygiene.py --physproof-dir PhysProof` (`0` violations).
2. **`physproof-live` Gates:**
   - Run corpus sync / dossier extraction + `npm run verify` (`build:wasm`, `tsc --noEmit`, unit tests, 14-Gate dossiers, and `scripts/privacy_scan.py` with **0 PII / 0 local paths / 0 hostnames / 0 tokens**), update `CHANGELOG.md`, and deploy/push so `https://physproof.thisness.us/#lab/pi` updates live after each completed milestone wave.
```
