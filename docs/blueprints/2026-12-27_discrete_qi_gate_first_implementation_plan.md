# Gate-First `CC0-1.0` Discrete–Continuum Regime Separation, Mechanical Coupling Controls & `0-CU` QCA LIV Calibration Plan

## Goal Description

Execute the unanimous nine-seat Bicameral Executive Council ruling ([`CNL-20261227-2F80`](../council/CNL-20261227-2F80_discrete_qi_continuum_strategy.md)) grounded in Deep Research dossier [`DR-20261227-62D9`](../research/DR-20261227-62D9_discrete_quantum_networks_continuum_limits.md).

Rather than mutating legacy target files in place (which invalidates the live triple-checked `digital_bootstrap` browser Wasm closure and pulls `Apache-2.0` `OAI.BalancedTransport` into `CC0-1.0` cones) or burning `10 CU` on Colab for a symmetry question decidable locally in milliseconds, this plan delivers a **4-stage, gate-first, zero-legacy-edit architecture** across `physproof-forge`, `PhysProof` (`Lean v4.37.0`), and `physproof-live`:

1. **Stage 1 (`0.00 CU`, `physproof-forge`):** Pure-stdlib 3D BCC Brillouin-zone temporal-vs-spatial 1-loop anisotropy convergence guard (`16^3 -> 24^3 -> 32^3`, `~11.15%` mismatch) + LHAASO GRB 221009A quadratic LIV baseline calibration (`6.9e11 GeV`, replacing stale `1.3e11 GeV` Fermi-LAT baseline), backed by positive/negative unit tests and a new `GuardMutant` (`285 -> 286` killed mutants).
2. **Stage 2 (`<= 0.5 CU`, `PhysProof` Gate-First Anti-Goodhart Control):** Mechanical declared-domain-symbol coupling + **transitive/forwarded unused-`Prop`-hypothesis** command (`StatementCoupling.lean` + `StatementCouplingControls.lean`), placed outside `PhysProof/Util/` so `rsi_guard.py` `IMMUTABLE_PREFIXES` passes with zero overrides, `#guard_msgs`-pinning rejections of 4 known-bad repo controls (`wilsonAction_continuum_limit`, `yang_mills_continuum_limit_unconditional`, `born_rule_from_envariance`, `quantum_darwinism_implies_born_rule`) and acceptances of 2 positive controls (`targets_near_continuum_iff`, `wilsonAction_classical_limit`) **before** any new physics leaf enters `PhysProof/All.lean`.
3. **Stage 3 (`<= 2.0 CU`, `PhysProof` Concrete-Carrier Clean-Room `CC0-1.0` Leaves):** Leave `DigitalPhysicsBootstrap.lean`, `ContinuumLimit.lean`, `MassGapFromLattice.lean`, and `LorentzViolationGRBTest.lean` **100% byte-identical**. Add three concrete Mathlib-carrier `CC0-1.0` leaves (`0` `ThirdParty`/`OAI`/`TauCeti`/`CyclicUniverse.QuantumRecurrence` imports, `0` custom axioms, `0` `sorry`, `0` new `partialDomainJunk` pins above `3,089`), while deferring abstract `Prop`/typeclass 4D SMG (`D4`) and `SO(3,1)` null-cone (`D2`) wrappers.
4. **Stage 4 (Single Atomic `Validation/` Disclosure Batch, Sanctuary Docs & `physproof-coord` Lockstep Landing):** Batch `HeadlineScopeLedger.lean` disclosures (`toy_model` on 3 target stubs; `clauses` on both `Envariance.lean` Born-rule theorems so `Envariance.lean` keeps `eta = 1.00`), `Omnibus.lean` `.ConditionalBranch` override on contested `251 TeV` Carpet-2 (`GRBPhotonEnergyHighTest`), `RootGates.lean` declaration-count re-pin, scrubbed Sanctuary publication of `DR-20261227-62D9` and `CNL-20261227-2F80`, and Gate-21 `physproof-live` → `PhysProof` sync respecting live `physproof-coord` build/site locks.

```mermaid
flowchart LR
    S1["Stage 1 (0.00 CU)\nphysproof-forge Stdlib BCC\n& LHAASO 6.9e11 Guard + Mutant"] --> S2["Stage 2 (<= 0.5 CU)\nStatementCoupling.lean +\nStatementCouplingControls.lean\n(4 Rejects / 2 Accepts)"]
    S2 -->|"Gate 1 Armed\n(Blocks All.lean if failed)"| S3["Stage 3 (<= 2.0 CU)\n3 Clean-Room CC0-1.0 Leaves\n(Type I_d + Dirichlet D5,\nDarboux kappa_n LIV, Stub Audit)"]
    S3 -->|"Blind 3-Mode /lean-audit\n+ 0-Byte Legacy Diff"| S4["Stage 4 (Coord-Gated)\nHeadlineScope + Omnibus +\nRootGates + Gate-21 Sync\n(physproof-live -> PhysProof)"]
```

---

## User Review Required

> [!IMPORTANT]
> **Constitutional Model Policy Execution Routing (`PhysProof/AGENTS.md` §1):** This planning session ran on **`Gemini Carbon (High)`**, which is constitutionally authorized for `/deep-research`, `/council`, and `/plan` (`run_scope="research"`), **not** for Lean 4 theorem proving, coding, or `/lean-audit` (`run_scope="standard"`). Upon plan approval, all Lean 4 / Python edits, `physproof-colab --slot u1 check` runs, and blind 3-mode `/lean-audit` checks must execute either on **`Gemini Neon (XHigh)`** or by delegating isolated-worktree implementation to **`Claude`** (co-equal under `PhysProof/AGENTS.md` §1).

Live repository & coordination constraints verified during planning (`2026-12-27 00:41 PT`):

- **Immutable-Path Avoidance in Stages 2–3 (`hygiene-gate.yml`, `rsi_guard.py`):** Because `PhysProof/Util/` and `PhysProof/Validation/` are inside `IMMUTABLE_PREFIXES` (blocked on PRs without the owner `tcb-override` label), Stage 2 places the coupling meta-command in `PhysProof/Foundations/Metatheory/StatementCoupling.lean` (not `PhysProof/Util/`), and Stage 3 places quadratic QCA LIV bounds in `PhysProof/Physics/QuantumGravity/QuadraticQCALIV.lean` (not `PhysProof/Validation/`). Only Stage 4 touches `PhysProof/Validation/*` in one explicit operator-approved commit.
- **Live `physproof-coord` Build & Site Locks:** As of `00:41 PT`, Claude holds the `PhysProof` root-build slot (`Colab U2` & `U3` reserved; **`Colab U1` is free** for single-file `physproof-colab --slot u1 check`) and the `physproof-live` site release slot (`v0.19.91`/`v0.19.92`), with `PP-0402+` free via `physproof-coord claim-pp`. Stages 1–3 build and verify cleanly in isolated git worktrees using `Colab U1` only (`0` interference with `U2`/`U3` or `main`), and Stage 4 either hands over via `physproof-coord msg` or lands hands-off once `physproof-coord status` shows both slots free.

> [!WARNING]
> **Single Irreversible Boundary (`hybrid` Door):** Pushing Stage 4 to public `physproof-live` and `PhysProof` `main` mints permanent `CC0-1.0` `PP-XXXX` identifiers and appends immutable chronicle/live-feed events to Cloudflare Durable Object SQLite and R2 NDJSON. All work remains reversible in isolated local NVMe worktrees until all 4 armed Council `verify_cmd` gates pass.

---

## Open Questions

1. **Execution Model Path:** Once you approve this plan, would you like to switch this chat's model selector to **`Gemini Neon (XHigh)`** (or spawn a `/handoff` on `Gemini Neon (XHigh)`), or have me orchestrate the isolated-worktree edits via **`Claude`** (`claude-peer`) while coordinating verification and ledger sync here?
2. **Cortex + Sanctuary Live Publication:** Should Stage 4 also commit `DR-20261227-62D9` and `CNL-20261227-2F80` to Cortex Memory/KG and publish scrubbed zero-PII copies under `PhysProof/docs/research/` and `PhysProof/docs/council/` (indexed in `physproof-live/public/docs_data.js`)?

---

## Proposed Changes

### Component 1: `physproof-forge` — `0.00-CU` Stdlib QCA 1-Loop Anisotropy & LHAASO `6.9e11 GeV` Guard

Pure Python `>= 3.10` standard library only (`[project].dependencies = []` unchanged in `pyproject.toml`), `0.00` Colab CU, placed inside `guards/` and `tests/` so `guard_mutation.py` mirrors and mutates it automatically.

#### [NEW] `qca_liv_calibration.py`
- Defines locked primary constants from LHAASO Collaboration (*PRL* 133, 071501, 2024; `arXiv:2402.06009`), CODATA-2022, and Planck-2018 flat $\Lambda\text{CDM}$:
  - `LHAASO_EQG1_SUBLUMINAL_GEV = 1.0e20` (`8.1907 E_Pl`)
  - `LHAASO_EQG2_SUBLUMINAL_GEV = 6.9e11` (explicitly rejecting the stale `1.3e11 GeV` Fermi-LAT 2009 baseline caught in `DR-20261227-62D9` Conflict 2; true quadratic survival ratio `E_Pl / E_QG,2 = 1.7694e7`)
- Implements `audit_qca_liv_calibration_receipt(payload: dict) -> list[str]` (fail-closed guard rejecting any receipt that substitutes `E_QG,2 < 6.9e11 GeV` for LHAASO 2024 or omits the symmetry-only non-overclaim scope flag `scope == "oh_parity_symmetry_non_cancellation_only"`).
- Implements `bcc_one_loop_anisotropy_quadrature(n_grid: int, mu_ir: float = 0.25) -> dict`: deterministic midpoint 3D Brillouin-zone quadrature on $[-\pi, \pi]^3$ for the $O_h \times P$ parity-symmetric 3+1D BCC unitary step dispersion $\omega(\mathbf{q}) = \arccos(\cos q_x \cos q_y \cos q_z)$, returning `(I_spatial, I_temporal, I_offdiag_xy, relative_mismatch)` and verifying grid convergence across `16^3 -> 24^3 -> 32^3` (`|I_offdiag_xy| < 1e-14`, `relative_mismatch ≈ +0.1115`, `|mismatch(32) - mismatch(24)| < 2e-3`).

#### [NEW] `test_qca_liv_calibration.py`
- Positive & negative `unittest.TestCase` methods testing:
  1. `test_valid_lhaaso_2024_and_bcc_grid_convergence`: asserts `1.76e7 < E_Pl / LHAASO_EQG2_SUBLUMINAL_GEV < 1.78e7`, `|I_offdiag_xy| < 1e-14`, `0.10 < relative_mismatch < 0.12` across `N in (16, 24, 32)`, and `audit_qca_liv_calibration_receipt` passes (`[]`).
  2. `test_rejects_stale_fermi_quadratic_baseline_and_existential_overclaim`: asserts `audit_qca_liv_calibration_receipt` fails closed on `eqg2_gev = 1.3e11` (Fermi-LAT 2009 substitution) and on missing/overclaimed `scope`.

#### [MODIFY] `guard_mutation.py` & `CHANGELOG.md`
- Append `GuardMutant(mutant_id="qca_liv_eqg2_stale_baseline_check_disabled", rel_path="guards/qca_liv_calibration.py", ...)` raising mutation coverage from `285/285` to `286/286` killed (`0` survived).
- Document under `## [Unreleased]` in `CHANGELOG.md`.

---

### Component 2: `PhysProof` Stage 2 — Gate-First Mechanical Statement-Coupling & Forwarded-Hypothesis Control

Placed outside `PhysProof/Util/*` (`0` `IMMUTABLE_PREFIXES` touches) and obeying `PhysProof` pure-Lean minimalism (`check_lean_hygiene.py`: single 1-line `/-! <Title> — <Summary>. -/` `<= 240` chars right after `import`, `0` `--` comments, `0` non-`#guard_msgs` `/--` docstrings, `0` escape hatches).

#### [NEW] `StatementCoupling.lean`
Implements the compile-time meta-verification command `assert_statement_coupled decl [sym₁, sym₂, ...]` checking **both** failure modes identified by Protected Minority Dissent:

```lean
import Lean
import PhysProof.Linter

/-! Statement Coupling & Forwarded Hypothesis Gate — Fails compilation if a theorem omits declared domain constants from its statement cone or drops an explicit Prop hypothesis directly or via forwarding. -/

namespace PhysProof.Metatheory.StatementCoupling
-- (No `--` comments in actual committed Lean source; shown here to illustrate structure)
```

1. **Statement Constant-Cone Check (Depth $\le 2$ Type Unfolding):** Collects all global `Expr.const` names in `info.type` plus 1-step delta unfoldings of `Prop`-valued helper definitions occurring in `info.type` (so `wilsonAction_classical_limit : WilsonActionClassicalLimitHolds` unfolds `WilsonActionClassicalLimitHolds` to see `Matrix.trace` and `NormedSpace.exp`, while `wilsonAction_continuum_limit` lacks `PhysProof.wilsonAction` and `yang_mills_continuum_limit_unconditional` lacks `PhysProof.Constructive.RGFlow` / `PhysProof.wilsonAction`). Throws an error listing every missing required constant from `[sym₁, ...]`.
2. **Transitive / Forwarded Explicit-`Prop`-Hypothesis Check:**
   - Uses `forallTelescope` / `lambdaTelescope` on `thmInfo` to identify every explicit non-`_`-prefixed `Prop` binder $h_i$ of `decl`.
   - Checks direct essential usage (`usedEssentially` logic mirroring `Linter.lean`).
   - **Forwarding closure:** Even if `h_i` occurs syntactically inside `decl.value`, checks whether every occurrence of `h_i` in `decl.value` is purely forwarded into argument position $k$ of some global theorem `callee` whose own $k$-th explicit `Prop` parameter is unused in `callee.value` (recursing up to depth 4 across theorem wrappers). If `h_i` is unused directly OR only forwarded into dead callee parameter slots, `assert_statement_coupled` throws a compile-time error naming `h_i` and the dead forwarding chain (`quantum_darwinism_implies_born_rule -> born_rule_from_envariance [henv_axiom]`)!

#### [NEW] `StatementCouplingControls.lean`
Imports `StatementCoupling.lean`, `MassGapFromLattice.lean`, `ContinuumLimit.lean`, `Envariance.lean`, `LatticeGapStatementAuditTargets.lean`, and `SymmetryRecovery.lean`, and `#guard_msgs`-pins all **6 mandatory Council Gate-1 controls**:
- **4 Negative Controls (Must Reject via `#guard_msgs`):**
  1. `assert_statement_coupled PhysProof.wilsonAction_continuum_limit [PhysProof.wilsonAction]` → errors on missing `PhysProof.wilsonAction`.
  2. `assert_statement_coupled PhysProof.Constructive.yang_mills_continuum_limit_unconditional [PhysProof.Constructive.RGFlow]` → errors on missing `PhysProof.Constructive.RGFlow`.
  3. `assert_statement_coupled PhysProof.QuantumDarwinism.born_rule_from_envariance [PhysProof.QuantumDarwinism.EnvarianceAxiom]` → errors on directly unused explicit `Prop` hypotheses `hd`, `hprob_nonneg`, `henv_axiom`.
  4. `assert_statement_coupled PhysProof.QuantumDarwinism.quantum_darwinism_implies_born_rule [PhysProof.QuantumDarwinism.EnvarianceAxiom]` → errors on transitively unused forwarded explicit `Prop` hypotheses `hd`, `hprob_nonneg`, `henv_axiom` (via `born_rule_from_envariance`).
- **2 Positive Controls (Must Pass Cleanly):**
  5. `assert_statement_coupled PhysProof.Constructive.LatticeLimitStatementAudit.targets_near_continuum_iff [PhysProof.latticeMassGap, PhysProof.transferMatrix_secondEigenvalue]`
  6. `assert_statement_coupled PhysProof.Constructive.wilsonAction_classical_limit [Matrix.trace, NormedSpace.exp]`

---

### Component 3: `PhysProof` Stage 3 — Concrete-Carrier Clean-Room `CC0-1.0` Leaves (`0` Legacy Edits)

All three leaves touch **zero bytes** of legacy target files, import **zero** `ThirdParty.*` / `OAI.*` / `TauCeti.*` / `CyclicUniverse.QuantumRecurrence` modules (`100%` clean-room `CC0-1.0`), introduce **zero** custom axioms or `sorry`s, add **zero** `partialDomainJunk` pins above `3,089`, and pass `assert_statement_coupled` + `assert_pure_kernel` + `assert_no_sorry`.

#### [NEW] `DiscreteContinuumRegimeSeparation.lean`
1. **Finite-Network `Type I_d` Trivial Center & Superselection No-Go (`Matrix (Fin d) (Fin d) ℂ`):**
   - `matrix_mem_center_iff_scalar` (`[NeZero d]`): proves $(\forall X : \text{Matrix (Fin } d) (\text{Fin } d)\ \mathbb{C},\ M * X = X * M) \leftrightarrow \exists c : \mathbb{C},\ M = \text{Matrix.scalar (Fin } d)\ c$ by testing off-diagonal and diagonal elementary matrices `Matrix.single i j 1`.
   - `no_disjoint_nontrivial_central_projections` (`[NeZero d]`): proves that if $P, Q \in \text{Matrix (Fin } d) (\text{Fin } d)\ \mathbb{C}$ commute with all observables, are idempotent ($P * P = P$, $Q * Q = Q$), and orthogonal ($P * Q = 0$), then $P = 0 \lor Q = 0$ (forbidding disjoint macroscopic superselection sectors on any finite-dimensional network `D1`).
2. **Unitary Purity Conservation & Clean-Room Dirichlet Phase-Torus Recurrence vs. Stationary Record Separation:**
   - `unitary_purity_invariant`: proves $\text{Matrix.trace } ((U * \rho * U^{\mathrm{H}}) * (U * \rho * U^{\mathrm{H}})) = \text{Matrix.trace } (\rho * \rho)$ for $U \in \text{unitaryGroup (Fin } d)\ \mathbb{C}$.
   - `dirichlet_phase_recurrence_exists`: clean-room `<= 50 LOC` pigeonhole proof on Mathlib `Fintype.exists_ne_map_eq_of_card_lt` over `Fin (K ^ m + 1) → (Fin m → Fin K)` proving that for any $m$ real frequencies $\omega : \text{Fin } m \to \mathbb{R}$ and integer resolution $K \ge 1$, there exists step $n$ with $1 \le n \le K^m$ such that every fractional phase $\text{Int.fract }(n \cdot \omega_j)$ lies within $< 1/K$ ($\bmod 1$), preventing any finite unitary eigen-evolution $c_j e^{2\pi i n \omega_j}$ from remaining permanently at $\ell^2$-distance $\ge \varepsilon > 0$ from its initial state for all $n \ge N_0$.
   - **Dropped-Finiteness Counterexample (`infinite_shift_never_recurs`):** Concrete witness on finitely supported sequences `ℤ →₀ ℂ` (`Finsupp.single 0 (1 : ℂ)`) under the isometric right shift `shiftZ k := Finsupp.mapDomain (· + k)` proving `shiftZ n e₀ ≠ e₀` and inner product `0` (`‖shiftZ n e₀ - e₀‖^2 = 2`) for all $n \ge 1$, demonstrating that `Fintype` dimension (`D1`) is essential!
   - Coupled via `assert_statement_coupled` + concrete `Fin 2` witnesses.

#### [NEW] `QuadraticQCALIV.lean`
1. **Multiplication-Cleared Rational Darboux Bounds on Elliptic $\kappa_1(0.151)$ & $\kappa_2(0.151)$ (`0` `/`, `⁻¹`, or `Real.sqrt` in Theorem Signatures!):**
   - Defines Planck-2018 rational parameters in polynomial form ($1000 \cdot E^2(z) = 315 (1+z)^3 + 685$) over a 15-slice rational partition $z_k = k \cdot (151 / 15000)$ ($k = 0 \dots 15$) of $[0, 0.151]$.
   - Certifies step-by-step rational lower and upper inverse-square-root brackets $l_k, u_k \in \mathbb{Q}$ via multiplication-cleared polynomial inequalities $(1000 \cdot l_k^2) \cdot (315 (1 + z_{k+1})^3 + 685) \le 1000^2 \le (1000 \cdot u_k^2) \cdot (315 (1 + z_k)^3 + 685)$ and `MeasureTheory.integral_mono_on` over `Set.Icc`, proving tight rational enclosures for $\int_0^{0.151} \frac{(1+z)^n\,dz}{\sqrt{0.315(1+z)^3 + 0.685}}$ ($n \in \{1, 2\}$) while confining any `Real.rpow` / algebraic helper strictly inside private proof bodies so **zero** partial-domain operations appear in theorem statements (`#ratchet_partial_domain_junk` unchanged at `3,089`).
2. **Parity-Odd BCC Linear Exclusion vs. Parity-Even Quadratic Survival Against LHAASO (2024):**
   - `bcc_parity_odd_linear_excluded_by_lhaaso`: proves $3 \cdot (122089 : \mathbb{Z})^2 < (1000000 : \mathbb{Z})^2$ (i.e., $(\sqrt{3}\,E_{\text{Pl}})^2 < E_{\text{QG},1,\text{LHAASO}}^2$ with $E_{\text{Pl}} = 12.2089 \times 10^{18}\text{ GeV}$ and $E_{\text{QG},1} = 100 \times 10^{18}\text{ GeV}$).
   - `bcc_parity_even_quadratic_survives_lhaaso`: proves $(17690000 : \mathbb{Z}) \cdot 69 \cdot 10^{10} < 122089 \cdot 10^{15}$ ($E_{\text{Pl}} > 1.769 \times 10^7 \cdot E_{\text{QG},2,\text{LHAASO}}$ at $E_{\text{QG},2} = 6.9 \times 10^{11}\text{ GeV}$).

#### [NEW] `TargetBridgeDecouplingAudit.lean`
- Non-mutating companion audit theorems (following `LatticeGapStatementAuditTargets.lean`):
  - `continuumMassGap_independent_of_rgFlow`: proves that for any two distinct `RGFlow` values `rg₁ rg₂` (even with `rg₂.betaFunction = fun _ => 0`), `Constructive.ContinuumMassGap 1` holds identically via `continuumMassGap_iff_pos`.
  - `operatorLogTransferMatrix_identically_zero`: exposes `operatorLogTransferMatrix G N β a = 0` for all `G, N, β, a`.
  - `fineGrainingAxiom_projects_squared_amplitude_up_to_scale`: proves `QuantumDarwinism.FineGrainingAxiom d prob sd → ∃ c : ℝ, ∀ i, prob i = c * sd.coefficients i ^ 2` with zero reference to `EnvarianceAxiom`.

---

### Component 4: Stage 4 — Atomic `Validation/` Disclosures, Sanctuary Docs & `physproof-coord` Sync

Executed as a single batched commit **only** after Stages 1–3 pass individual `physproof-colab --slot u1 check` + blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`).

#### [MODIFY] `HeadlineScopeLedger.lean`, `Omnibus.lean`, `TagRegistry.lean`, `RootGates.lean` & `All.lean`
- **`HeadlineScopeLedger.lean`** (strictly respecting `detail <= 60` chars, `source <= 200` chars, `not_verified <= 160` chars):
  - `PhysProof.wilsonAction_continuum_limit` → `grade := toy_model "witnesses correction = 0; wilsonAction not in statement"`
  - `PhysProof.verified_digital_physics_bootstrap` → `grade := toy_model "forwards assumed existential; h_sound unused"`
  - `PhysProof.universe_is_typechecker` → `grade := toy_model "5-constructor label non-emptiness + finite 1D BF gap witness"`
  - `PhysProof.QuantumDarwinism.born_rule_from_envariance` → `grade := clauses "FineGrainingAxiom assumes prob = c*coeff^2; solves c = 1"` (`not_verified := "Non-circular Born-rule derivation from envariance alone; hd, hprob_nonneg, and henv_axiom are unused."` — preserves `Envariance.lean` `eta = 1.00`!)
  - `PhysProof.QuantumDarwinism.quantum_darwinism_implies_born_rule` → `grade := clauses "substitutes amplitude norm into FineGrainingAxiom c = 1"` (`not_verified := "Non-circular Born-rule derivation; forwards unused hd, hprob_nonneg, and henv_axiom."`)
  - Plus `whole` / `refutes` entries for the new Stage-3 headlines (`PP-XXXX` claimed via `physproof-coord claim-pp`), updating `assert_headline_scope_count` (`L1988`) and `#headline_scope_flags` (`L1991`).
- **`Omnibus.lean` (`L290`):**
  ```lean
  { Experiment := GRBPhotonEnergyHighTest,
    consistent := grbPhotonEnergyHighTest_consistent,
    priorRegime := .ConditionalBranch,
    priorRegimeAudit := .ExplicitlyAudited }
  ```
- **`All.lean` & `RootGates.lean` (`L258, L279`):** Register the 5 new `.lean` modules alphabetically in `PhysProof/All.lean` and update the single audited/auto declaration count line in `RootGates.lean` (`unusedPhysicsHyp` remains `4`, `unusedPhysicsDataBinder` remains `21`, `#ratchet_partial_domain_junk` remains `3,089`).

#### [NEW / MODIFY] Sanctuary Docs & `physproof-live` Lockstep Sync
- Publish scrubbed zero-PII copies of `DR-20261227-62D9` and `CNL-20261227-2F80` into:
  - `[NEW] PhysProof/docs/research/DR-20261227-62D9_discrete_quantum_networks_continuum_limits.md`
  - `[NEW] PhysProof/docs/council/CNL-20261227-2F80_discrete_qi_continuum_strategy.md`
- Update `CHANGELOG.md` (`## [Unreleased]`) in `physproof-forge`, `PhysProof`, and `physproof-live`, run `docs_gate.py write --repo .`, index both docs in `docs_data.js`, add one plain-English milestone entry (with `feed`) to `milestones.json`, regenerate `exhibits.json` & dossiers from a fresh Colab `U1` Lean `env_v2.json` export, and land in strict lockstep (`physproof-live` `main` + `zima` first, then `PhysProof` `main` + `zima`, then `npm run deploy` & `npm run deploy:verify` once `physproof-coord` slots are clear, or hand over the branch via `physproof-coord msg` if Claude still holds the combined landing slot).

---

## Verification Plan

### Automated Tests (All 4 Armed Council `verify_cmd` Gates)

1. **Gate 2 — Zero-Dependency `0.00-CU` `physproof-forge` Suite (`286/286` Mutants Killed):**
   ```bash
   cd physproof-forge && \
     python3 -m unittest discover -s tests -v && \
     python3 -m guards.guard_mutation --repo . --workers 4 && \
     python3 -m guards.spdx_audit --repo . --check-pyproject --check-source
   ```
2. **Gate 1 — Mechanical Coupling & Forwarded-Hypothesis Control Gate (`Colab U1`, `< 2 min`):**
   ```bash
   cd PhysProof && \
     python3 ../physproof-live/scripts/check_lean_hygiene.py --physproof-dir . \
       --files PhysProof/Foundations/Metatheory/StatementCoupling.lean PhysProof/Targets/StatementCouplingControls.lean && \
     physproof-colab --slot u1 -s cnl-2f80 --stream-model "Gemini Neon (XHigh)" \
       check PhysProof/Targets/StatementCouplingControls.lean
   ```
   *(Verify build log ends with `Build completed successfully` and all 4 negative `#guard_msgs` rejections + 2 positive acceptances match verbatim.)*
3. **Gate 3 — Zero-Byte Legacy Freeze, Clean-Room `CC0-1.0` Cone Firewall, Per-File `Colab U1` Checks & Blind 3-Mode `/lean-audit`:**
   ```bash
   cd PhysProof && \
     git diff --exit-code -- \
       PhysProof/Targets/DigitalPhysicsBootstrap.lean \
       PhysProof/Physics/QFT/Constructive/ContinuumLimit.lean \
       PhysProof/Targets/MassGapFromLattice.lean \
       PhysProof/Validation/QuantumGravity/LorentzViolationGRBTest.lean && \
     ! grep -En "ThirdParty|OAI\.|TauCeti|CyclicUniverse\.QuantumRecurrence" \
       PhysProof/Foundations/QuantumDarwinism/DiscreteContinuumRegimeSeparation.lean \
       PhysProof/Physics/QuantumGravity/QuadraticQCALIV.lean \
       PhysProof/Targets/TargetBridgeDecouplingAudit.lean && \
     python3 ../physproof-live/scripts/check_lean_hygiene.py --physproof-dir . --vendor-audit && \
     physproof-colab --slot u1 -s cnl-2f80 --stream-model "Gemini Neon (XHigh)" \
       check PhysProof/Foundations/QuantumDarwinism/DiscreteContinuumRegimeSeparation.lean && \
     physproof-colab --slot u1 -s cnl-2f80 --stream-model "Gemini Neon (XHigh)" \
       check PhysProof/Physics/QuantumGravity/QuadraticQCALIV.lean && \
     physproof-colab --slot u1 -s cnl-2f80 --stream-model "Gemini Neon (XHigh)" \
       check PhysProof/Targets/TargetBridgeDecouplingAudit.lean
   ```
   Followed by independent blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`) and confirm `bitflux-colab status` leaves zero orphan paid runtimes.
4. **Gate 4 — Atomic `RootGates` & Lockstep `physproof-live` Gate-21 Parity:**
   ```bash
   cd physproof-live && \
     python3 scripts/docs_gate.py check --repo ../PhysProof && \
     npm run verify && \
     npm run check:sync -- --live-ref HEAD
   ```

### Manual Verification

1. Review this implementation blueprint and confirm the two Open Questions (model-policy execution route via `Gemini Neon (XHigh)` vs. `Claude`, and Cortex + Sanctuary doc publication).
2. After Stage 4 deployment, verify on `https://physproof.thisness.us/` (and via `npm run deploy:verify`) that the new `#journal` card, Sanctuary research/council docs, `Envariance` `clauses` scope badges, and existing `#verify/digital_bootstrap` browser Wasm check all render with zero console errors.
