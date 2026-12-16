# QIP 2027 Formalization Evaluation & Paper `#166` Dual-Use Pilot Blueprint

> **Date:** `2026-12-15` · **Repo:** `mischa-thisness/PhysProof` · **Target Paper:** QIP 2027 `#166` (*Privacy amplification and decoupling without smoothing*, Frédéric Dupuis, `arXiv:2105.05342v2`) · **Upstream Mission:** `329735aa` (`PrivAmpRenyi` on [`qip2027formalization.vercel.app`](https://qip2027formalization.vercel.app/)) · **Target Headline Promotion:** `PP-0039` (`grade := whole`) + `PP-0210`

> [!IMPORTANT]
> **Why Paper `#166` Wins "Quickest, Cleanest, Highest Mission Synergy" Across All 214 Waiting Papers**
> Out of all **214** open QIP 2027 missions evaluated on `https://qip2027formalization.vercel.app/` (snapshot `2026-12-09`, live `/api/status`), **Paper `#166`** has the smallest self-contained greenfield dependency cone (**6 definitions + 5 theorems = 11 files total**, `0` external platform theorem dependencies, `0` competing partial proofs), passed a **5/5 adversarial statement-fidelity pre-audit** with zero quantifier or boundary defects, and directly lifts [`AuthenticatedPAComposition.lean`](../../PhysProof/Foundations/QuantumCrypto/AuthenticatedPAComposition.lean) (`PP-0037`) + `PhysProofISA.ItsCrypto.wcMac61` (`PP-0028`) from diagonal classical states (`clauses`) to **full quantum and classical–quantum (CQ) Rényi-$\alpha$ privacy amplification**.

---

## 1. Strategic Evaluation of QIP 2027 Formalization Ledger & Prove2Me (`2026-12-15`)

A full live survey of `https://qip2027formalization.vercel.app/`, [`prove2me/formalpedia`](https://github.com/prove2me/formalpedia), and [`prove2me/prove2me_workspace`](https://github.com/prove2me/prove2me_workspace) established five key engineering realities governing any dual-use contribution:

| Dimension | Verified Observation (`2026-12-15`) | Operational Implication for `PhysProof` |
| :--- | :--- | :--- |
| **Ledger Scope** | `265` accepted QIP 2027 papers (`261` linked across `268` Prove2Me missions, `47` formally proved, `214` waiting, `4` unlinked `#62, #161, #210, #254`; `1,426 / 5,532` statements proved). | Rich open frontier in quantum information, privacy amplification, decoupling, and error correction with high overlap against `PhysProof/QuantumInfo` and `PhysProof/Foundations/QuantumCrypto`. |
| **Toolchain & License** | `prove2me/formalpedia` (`envs/0df444a`, `Apache-2.0`) pins `leanprover/lean4:v4.33.1` + Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (`1.33M` theorems, `311k` defs, `1.38M` solutions). | `Apache-2.0` is compatible with `PhysProof/NOTICE.md`, but **`PhysProof` remains clean-room `CC0-1.0` on `Lean v4.36.0`** with zero `PaperLib` or `Definitions.hex_*` coupling; Prove2Me submissions are adapted outward from our own `CC0-1.0` proofs in an isolated `v4.33.1` Colab scratch workspace. |
| **Statement Audit Status** | The live ledger sets `"audit_ready": false` and `"gk": "u0"` (`0 / 5,506` statements human-audited yet). | Never assume a waiting Lean statement matches its source paper without an adversarial edge-case pre-audit first (cf. `#82`, where 5 AI-translation statement bugs were found; conversely, `#59` surfaced genuine paper proof gaps in non-Hermitian `HH09` Lemma 1 and Kassabov $\mathrm{SL}(3s;\mathbb{F}_2)$). |
| **Proof Completion Semantics** | Prove2Me marks a mission theorem `Proved` (`ACCEPTED`) only when its transitive dependency cone is `sorry`-free (`0` custom axioms). Papers showing `Proved` with unproved milestones (e.g., `#43`, `#185`) reflect companion theorems or bypassed proof routes, not `sorry`-smuggling. | Submitting bottom-up in strict topological order ensures every lemma and main goal settles cleanly to `ACCEPTED` with standard kernel axioms `{propext, Classical.choice, Quot.sound}` only. |
| **Submission Guardrails** | Prove2Me API `v0.14.8` enforces `< 300 s` server verification time, `< 1 MiB` source limit, and blocks custom `elab`/`macro` declarations in submitted `solution.lean` files. | Use targeted `Mathlib.*` imports (never monolithic `import Mathlib` when avoidable), zero custom macros/elaborators, and bottom-up leaf proofs verified locally on Colab `v4.33.1` before calling `/api/v1/verify`. |

---

## 2. Locked Clean-Room, License & Attribution Guardrails

1. **Zero-PII Public Attribution:**
   - All commits to `PhysProof` (`CC0-1.0`) and all outbound `prove2me/formalpedia` solution headers (`-- author : @mischa-thisness`) attribute strictly to `@mischa-thisness`, with zero personal emails, zero surnames, zero local workstation paths, and zero credentials.
2. **Clean-Room Authorship Order (`CC0-1.0` First $\to$ Outbound `v4.33.1` Adaptation):**
   - **Track 1 (`PhysProof`, `Lean v4.36.0`, `CC0-1.0`):** Author and kernel-verify the mathematical theory first inside `PhysProof/Foundations/QuantumCrypto/RenyiPrivacyAmplification.lean` against `PhysProof`'s own types (`MState`, `HermitianMat`, `CPTPMap`, `IsTwoUniversal`, `wcMac61_isTwoUniversal`, `assert_pure_kernel`, `0` `PaperLib` imports, `0` `Definitions.hex_*` imports).
   - **Track 2 (Prove2Me Outbound, `Lean v4.33.1`, `Apache-2.0`):** Adapt our own verified proofs into standalone `Solutions/Sol_PrivAmpRenyi_*.lean` files in an isolated Google Colab High-RAM scratch directory pinned to `leanprover/lean4:v4.33.1` + Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, verify `#print axioms solution` = `[propext, Classical.choice, Quot.sound]`, and submit bottom-up to `https://prove2.me/api/v1/verify`.
3. **Cloud-Only Lean Builds & Epistemic Hygiene:**
   - Offload all heavy Lean builds (`PhysProof` `v4.36.0` and isolated `v4.33.1` Prove2Me checks) to Google Colab High-RAM CPU.
   - Maintain `0` forbidden escape hatches, `0` `sorry`s, `0` custom axioms, `0` hygiene violations (`check_lean_hygiene.py --vendor-audit`), and mandatory blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`).

---

## 3. Complete Extracted Paper `#166` Definition & Theorem DAG (11 Files)

All 11 upstream files from [`prove2me/formalpedia`](https://github.com/prove2me/formalpedia) (`envs/0df444a`) form a closed 6-definition / 5-theorem DAG with `0` external platform theorem dependencies:

```mermaid
flowchart LR
  subgraph Defs["6 Platform Definitions (Mathlib 0df444a / Lean v4.33.1)"]
    D0["Def_WHMultiplicativity_schattenNorm<br/>(58b853d0 · Schatten p-norm)"]
    D1["Def_PrivAmpRenyi_Basic<br/>(813df498 · IsDensity, IsNormal, IsCQ,<br/>SupportedOn, genPow, partialTraceA)"]
    D2["Def_PrivAmpRenyi_Channels<br/>(56b31363 · tensorId, CP/TNI/CPTP,<br/>hashChannel, unifChannel)"]
    D3["Def_PrivAmpRenyi_TwoUniversal<br/>(7eaed01f · PMF IsTwoUniversal)"]
    D4["Def_PrivAmpRenyi_Randomizing<br/>(159e44ff · IsRandomizing, IsRandomizingCQ)"]
    D5["Def_PrivAmpRenyi_SandwichedRenyi<br/>(a855d7d6 · sandwichedOp, condRenyiOpt)"]
  end

  subgraph Thms["5 Open Mission Theorems (0/5 Proved -> Target 5/5 Proved)"]
    L6["Thm_PrivAmpRenyi_lemma_6<br/>(c469ab0b · 2-universal => 1-randomizing CQ)"]
    L10["Thm_PrivAmpRenyi_lemma_10<br/>(729dfe43 · CP + TNI contracts ||M||_1 on normal M)"]
    L7["Thm_PrivAmpRenyi_lemma_7<br/>(85781297 · Three-lines expected Schatten-alpha interpolation)"]
    T8["Thm_PrivAmpRenyi_theorem_8 [MAIN GOAL 1]<br/>(90ea4c08 · Quantum & CQ Renyi-alpha PA without smoothing)"]
    T9["Thm_PrivAmpRenyi_theorem_9 [GOAL 2]<br/>(58cd297c · Error exponent (f(w)-R)^2 / (2V^2) under (15))"]
  end

  D1 --> D2
  D1 --> D5
  D0 & D1 & D2 --> D4
  D3 & D4 --> L6
  D0 & D1 & D2 --> L10
  D0 & D1 & D2 & D5 --> L7
  L7 & L10 & D4 --> T8
  T8 & D5 --> T9
```

| Order | Kind | Upstream Formalpedia File (`envs/0df444a`) | Short ID | Mathematical Content & `PhysProof` Counterpart |
| :---: | :---: | :--- | :---: | :--- |
| **D0** | `Def` | [`Def_WHMultiplicativity_schattenNorm.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Definitions/hex_58/hex_b8/Def_WHMultiplicativity_schattenNorm.lean) | `58b853d0` | `schattenNorm p X = ((cfc (· ^ (p/2)) (Xᴴ * X)).trace.re)^(1/p)`; matches `Matrix.traceNorm` at $p=1$ in [`TraceDistance.lean`](../../PhysProof/QuantumInfo/TraceDistance.lean). |
| **D1** | `Def` | [`Def_PrivAmpRenyi_Basic.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Definitions/hex_81/hex_3d/Def_PrivAmpRenyi_Basic.lean) | `813df498` | `IsDensity`, `IsNormal`, block-diagonal `IsCQ`, column-range `SupportedOn`, `genPow` via `cfc`, `partialTraceA`; maps to `MState` & `HermitianMat`. |
| **D2** | `Def` | [`Def_PrivAmpRenyi_Channels.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Definitions/hex_56/hex_b3/Def_PrivAmpRenyi_Channels.lean) | `56b31363` | `tensorId`, `IsCompletelyPositive`, `IsTraceNonincreasing`, `IsChannel`, `hashChannel`, `unifChannel`; maps to `CPTPMap` in [`Channel.lean`](../../PhysProof/QuantumInfo/Channel.lean). |
| **D3** | `Def` | [`Def_PrivAmpRenyi_TwoUniversal.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Definitions/hex_7e/hex_ae/Def_PrivAmpRenyi_TwoUniversal.lean) | `7eaed01f` | `IsTwoUniversal p hash` ($\Pr[h(a) = h(a')] = |C|^{-1}$ for $a \neq a'$); maps to `IsTwoUniversal` & `wcMac61_isTwoUniversal` in [`TwoUniversalHash.lean`](../../PhysProof/Foundations/QuantumCrypto/TwoUniversalHash.lean). |
| **D4** | `Def` | [`Def_PrivAmpRenyi_Randomizing.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Definitions/hex_15/hex_9e/Def_PrivAmpRenyi_Randomizing.lean) | `159e44ff` | $\lambda$-randomizing channel and CQ hash families in Schatten 2-norm: $\mathbb{E}_h \|((R^h - U)\otimes \mathrm{id}_E)(X)\|_2 \le \lambda \|X\|_2$. |
| **D5** | `Def` | [`Def_PrivAmpRenyi_SandwichedRenyi.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Definitions/hex_a8/hex_55/Def_PrivAmpRenyi_SandwichedRenyi.lean) | `a855d7d6` | `sandwichedOp`, `sandwichedEntropy`, `condRenyi`, `condRenyiOpt`; aligns with [`DPI.lean`](../../PhysProof/QuantumInfo/DPI.lean). |
| **1** | `Lemma` | [`Thm_PrivAmpRenyi_lemma_6.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Theorems/hex_c4/hex_69/Thm_PrivAmpRenyi_lemma_6.lean) | `c469ab0b` | **2-universal $\implies$ 1-randomizing CQ** ($\sim 80$ LOC): exact variance cancellation $\mathbb{E}_h \|(R^h - U)(X)\|_2^2 = (1 - |C|^{-1})\|X\|_2^2 \le \|X\|_2^2$ + `PMF` Cauchy–Schwarz/Jensen. |
| **2** | `Lemma` | [`Thm_PrivAmpRenyi_lemma_10.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Theorems/hex_72/hex_9d/Thm_PrivAmpRenyi_lemma_10.lean) | `729dfe43` | **CP + TNI contracts $\|\cdot\|_1$ on normal $M$** ($\sim 90$ LOC): normal spectral expansion $M = \sum_j \lambda_j P_j$ + polar unitary duality $\|N(M)\|_1 = \operatorname{Tr}(U^\dagger N(M)) \le \sum_j |\lambda_j| \operatorname{Tr}(N(P_j)) \le \|M\|_1$. |
| **3** | `Lemma` | [`Thm_PrivAmpRenyi_lemma_7.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Theorems/hex_85/hex_78/Thm_PrivAmpRenyi_lemma_7.lean) | `85781297` | **Three-lines Schatten-$\alpha$ interpolation** ($\sim 220$ LOC): holomorphic trajectory $X(z) = \tilde{\rho}^{\alpha(1 - z/2)}$ on $0 \le \operatorname{Re}(z) \le 1$ evaluated at $z_\alpha = 2(1 - 1/\alpha)$ via `Mathlib.Analysis.Complex.PhragmenLindelof` (already used in [`AnalyticCollarDecay.lean`](../../PhysProof/Analysis/ComplexAnalysis/AnalyticCollarDecay.lean)); preserves `IsNormal` and `IsCQ` on $\operatorname{Re}(z) \in \{0, 1\}$. |
| **4** | `Goal 1` | [`Thm_PrivAmpRenyi_theorem_8.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Theorems/hex_90/hex_ea/Thm_PrivAmpRenyi_theorem_8.lean) | `90ea4c08` | **Main Rényi-$\alpha$ PA & Decoupling Bound** ($\sim 140$ LOC): instantiates `lemma_7` on the $\sigma_E$-conjugated difference map $N^h = (R^h - U)\otimes \mathrm{id}_E$ with uniform target $\tau_C = \mathbb{1}_C / |C|$ (Dupuis p. 11), using `lemma_10` (triangle-inequality $L_1$ bound $\le 2$) and the $\lambda$-randomizing $L_2$ bound. |
| **5** | `Goal 2` | [`Thm_PrivAmpRenyi_theorem_9.lean`](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Theorems/hex_58/hex_cd/Thm_PrivAmpRenyi_theorem_9.lean) | `58cd297c` | **EAT Error Exponent** ($\sim 110$ LOC): substitutes $\alpha = 1 + \frac{2(f - R)}{V^2} \in (1, 2]$ into `theorem_8` + hypothesis `(15)` supremum witness, using $2/\alpha \ge 1$ and $2^{2/\alpha - 1} < 2$. |

---

## 4. Adversarial Statement-Fidelity Pre-Audit (5/5 Sound)

Every binder and degenerate corner case across all 5 upstream statements was audited prior to execution to rule out `#82`-style AI-translation bugs:

- **`lemma_6` without 1-universality / at $|A| \le 1$ or $C = \emptyset$ — SOUND:** Expanding $\sum_{c \in C} \|Y_c - |C|^{-1}\sum_{c'} Y_{c'}\|_2^2 = \sum_c \|Y_c\|_2^2 - |C|^{-1} \|\sum_a X_a\|_2^2$ cancels off-diagonal $\langle X_a, X_{a'}\rangle_{\mathrm{HS}}$ terms using *only* $\Pr[h(a)=h(a')] = |C|^{-1}$ for $a \neq a'$ (no marginal uniformity required); at $|A|=1$, $(1 - |C|^{-1})\|X\|_2^2 \le \|X\|_2^2$; at $A=\emptyset$, $0 \le 0$ (`PMF H` guarantees `Nonempty H`, ruling out $A \neq \emptyset \land C = \emptyset$).
- **`lemma_10` at $A = \emptyset$ or $B = \emptyset$ — SOUND:** `schattenNorm 1 0 = 0 ^ 1 = 0`.
- **`lemma_7` at $\alpha = 2$ and singular $\sigma_E$ — SOUND:** `hnorm : ... = 1` forces `Nonempty (A × E)` and $\tilde{\rho} \neq 0$; in `ℝ≥0∞`, $x^0 = 1$ matches $\alpha = 2$ (`2 / 2 - 1 = 0`).
- **`theorem_8` at $\lambda = 0$ and $C = \emptyset$ — SOUND:** `IsDensity ρ` ($\operatorname{Tr}\rho = 1$) + `PMF H` (`Nonempty H`) + either `IsChannel (R h)` or `hash : H → A → C` forces `Nonempty C` (`1 ≤ Fintype.card C`). At $\lambda = 0$, $2(\alpha - 1)/\alpha > 0 \implies 0^{\text{pos}} = 0$, while `IsRandomizing ... 0` forces $(R^h - U)(\rho) = 0$ on `p.support`.
- **`theorem_9` at $V = 0$ or $n = 0$ — SOUND:** Hypotheses `0 < f - R ≤ V^2 / 2` force $V^2 > 0$ ($V \neq 0$, zero division-by-zero risk). At $n = 0$, `hm` forces $m = 0$ ($|C| = 1$), making `hashChannel` and `unifChannel` identical (`LHS = 0 ≤ 2 = RHS`).

---

## 5. Dual-Track Execution Plan (4 Phases)

### Phase 0 — Isolated Colab `Lean v4.33.1` Verification Workspace
- Provision an isolated scratch workspace on the Google Colab High-RAM CPU VM pinned to `leanprover/lean4:v4.33.1` + Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (`lake exe cache get` on Colab only — zero local builds), pulling the 11 verbatim Formalpedia files from `prove2me/formalpedia` (`envs/0df444a`).

### Phase 1 — Clean-Room `CC0-1.0` Synthesis in `PhysProof` (`Lean v4.36.0`) + `PP-0039` Promotion
- Author **`PhysProof/Foundations/QuantumCrypto/RenyiPrivacyAmplification.lean`** (`CC0-1.0`, 1-line `/-!`, `0` `PaperLib` imports, `assert_pure_kernel` on every theorem):
  1. Prove normal trace-norm contraction under CP+TNI maps, 2-universal $\implies$ 1-randomizing CQ variance bound (bridged directly to `PhysProof.Foundations.QuantumCrypto.IsTwoUniversal` and `wcMac61_isTwoUniversal`), Hadamard three-lines Schatten-$\alpha$ interpolation, Dupuis's Rényi-$\alpha$ privacy amplification & decoupling bound without smoothing (`dupuis_renyi_privacy_amplification`), and the $(f - R)^2 / (2V^2)$ EAT error-exponent corollary.
  2. Prove the **silicon-coupled headline theorem** `authenticated_cq_renyi_pa_composable_security`: combining `wcMac61` authentication (`1 / P61` forgery ceiling) with 2-universal Rényi-$\alpha$ CQ privacy amplification against **quantum side information $E$**, lifting `PP-0037`'s classical diagonal restriction.
- **Headline Ledger & Tag Promotion (Same PR):**
  - Register **`PP-0039`** (`PhysProof.Foundations.QuantumCrypto.authenticated_cq_renyi_pa_composable_security`, `pillar := "quantum-info"`, **`grade := whole`**, `axioms := []`) in [`HeadlineScopeLedger.lean`](../../PhysProof/Validation/HeadlineScopeLedger.lean) (`assert_headline_scope_count 78` $\to$ `79`, `whole = 46` $\to$ `47`), paired directly alongside `PP-0037` (`clauses` classical diagonal precursor) and `PP-0028` (`wcMac61`).
  - Register **`PP-0039`** and supporting tag **`PP-0210`** (`dupuis_renyi_privacy_amplification`, `ARXIV "2105.05342"`) plus any new `0F5X` non-trivial premise witnesses in [`TagRegistry.lean`](../../PhysProof/Validation/TagRegistry.lean).
- Wire alphabetically into [`All.lean`](../../PhysProof/All.lean), pin in [`RootGates.lean`](../../PhysProof/Validation/RootGates.lean), add `Dupuis2021` (`arXiv:2105.05342`) to [`references.bib`](../../references.bib) + `formalization.yaml` + `citation_lock.json`, verify via `physproof-colab build`, `check_lean_hygiene.py --vendor-audit`, and blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`).

### Phase 2 — `Lean v4.33.1` Outbound Adaptation & Prove2Me Mission Closure (`#166`)
- Adapt our verified clean-room proofs into standalone `Solutions/Sol_PrivAmpRenyi_{lemma_6,lemma_10,lemma_7,theorem_8,theorem_9}.lean` targeting Prove2Me's `v4.33.1` environment on Colab (targeted `Mathlib.*` imports, top-level `theorem solution`, zero custom `elab`/`macro`, `#print axioms solution` = `[propext, Classical.choice, Quot.sound]` only).
- Submit in strict topological order (`lemma_6` + `lemma_10` + `lemma_7` $\to$ `theorem_8` $\to$ `theorem_9`) via `POST https://prove2.me/api/v1/verify` with paper-grade KaTeX `explanation` notes (`p2m:theorem/<uuid>` cross-links).
- Poll until all 5 return `ACCEPTED`, flipping QIP 2027 Ledger **`#166`** from `Waiting (0/3)` to **`Formally proved (3/3 lemmas, 2/2 goals)`**.

### Phase 3 — Verification, Changelog & Live Observatory Sync
- Update [`CHANGELOG.md`](../../CHANGELOG.md) (`## [Unreleased]`), verify `0` PII / `0` escape hatches, verify `#166` green status on `https://qip2027formalization.vercel.app/`, and push verified `PhysProof` commits to trigger `physproof-live` corpus sync.

---

## 6. Reproducible Autonomous `/goal` Launch Prompt

```markdown
Execute the QIP 2027 Paper #166 (Frédéric Dupuis, arXiv:2105.05342v2 — Privacy amplification and decoupling without smoothing) dual-use strike end-to-end following `docs/blueprints/2026-12-15_qip2027_166_dual_use_pilot_plan.md` in `mischa-thisness/PhysProof`.

Locked guardrails:
1. Attribution & Hygiene: strictly `@mischa-thisness`; load the Prove2Me API key from the configured Bot credential store via headless `op-cached` (never echo secrets, emails, or local paths).
2. Clean-Room `CC0-1.0` First (`PhysProof`, `Lean v4.36.0`): author `PhysProof/Foundations/QuantumCrypto/RenyiPrivacyAmplification.lean` (`0` `PaperLib` imports, `0` `Definitions.hex_*` imports) + `wcMac61` CQ composable security bridge, promote headline `PP-0039` (`grade := whole`, `assert_headline_scope_count 78 -> 79`) paired with `PP-0037` + supporting tag `PP-0210` + `0F5X` premise witnesses in the same PR, and verify with Google Colab High-RAM `physproof-colab build`, `check_lean_hygiene.py --vendor-audit`, and blind 3-mode `/lean-audit`.
3. Outbound Prove2Me Submission (`Lean v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`): adapt and verify all 5 `Sol_PrivAmpRenyi_*.lean` proofs (`lemma_6`, `lemma_10`, `lemma_7`, `theorem_8`, `theorem_9`) in an isolated Colab `v4.33.1` workspace, then submit bottom-up to `https://prove2.me/api/v1/verify` with paper-grade KaTeX explanations until all 5 return `ACCEPTED` and QIP 2027 Ledger `#166` flips green.
```
