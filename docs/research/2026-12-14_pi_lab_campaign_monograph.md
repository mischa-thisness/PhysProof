# The $\pi$ Lab: Independent Rust Kernel Verification of $\mu(\pi) = 2$, String-Amplitude Series, Epistemic Anti-Vacuity Auditing, and Obstruction Cartography of the Borel Normality Barrier

*As of 2026-12-14 · Layer-6 Formalization: `PhysProof/NumberTheory/Pi/` (`CC0-1.0`) + `vendor/openai-pi-exponent/` (`Apache-2.0`) · Independent Kernel Verifiers: Lean `v4.36.0` + Rust `nanoda_lib 0.4.33` · Live Observatory: [`https://physproof.thisness.us/#lab/pi`](https://physproof.thisness.us/#lab/pi)*

> [!IMPORTANT]
> **Executive Summary — Six Verified Mathematical Pillars & One Pinned $\Pi_3^0$ Frontier**
> 1. **World's First Independent Rust `nanoda_lib 0.4.33` Forensic Audit & Lean `v4.36.0` Port of $\mu(\pi) = 2$ and Flint Hills Convergence (`PP-0170`–`PP-0172`):** All **`869` Lean 4 modules (`94,948` LOC)** of `openai/math` Result 017 (`OAI.NumberTheory.PiExponent`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0) were exported to a `1,276,427,577`-byte (`193.05 MiB` gz) `lean4export 3.1.0` closure and independently typechecked from scratch in unmodified upstream Rust **`nanoda_lib 0.4.33`** (**`118,315 / 118,315` declarations checked in `104.07 s`**, `skipped = 0`, standard axioms `{propext, Classical.choice, Quot.sound}` only, **`0` `OAI.*` constants** in the kernel statement cones of `main` and `flint_hills_summable`, `3/3` blind `/lean-audit` PASS). Porting the tree to Lean `v4.36.0` inside `PhysProof.All` hit Linux `vm.max_map_count = 65,530`; shaking `101` bare `import Mathlib` files down to minimal `Mathlib.*` sub-imports cut standalone Lake jobs from `20,045` to `11,295` and reduced total `PhysProof.All` memory mappings to **`55,896` VMAs** (`9,634` headroom). The `CC0-1.0` bridge [PiExponentBridge.lean](../../PhysProof/NumberTheory/Pi/PiExponentBridge.lean) couples $\mu(\pi) = 2$ directly to Rung 1 to discharge **unconditional Khintchine-optimal linear discrepancy decay $D_N(\{n\pi\}) \le A_\eta N^{-(1-\eta)}$** (`PP-0171`) and **unconditional linear Table-Maker's Dilemma carry-lookahead $L \le 2n + K$** for $\pi$.
> 2. **Epistemic Integrity in Action, Ground-Up Binary Kolmogorov Complexity & Unconditional Normal-vs-Random Separation (`PP-0167`–`PP-0168`, `PP-0173`–`PP-0174`):** Before merge, independent 3-mode blind `/lean-audit` rejected two zero-`sorry` first-pass modules — uncovering an additive Gödel-index pigeonhole collapse in legacy `KolmogorovComplexity.CanSimulate` (`q ≤ p + c` unsatisfiable for every universal simulator of $\pi$'s prefixes) and an uncomputable `MLTest` degeneracy (`mlrandom_false`). Rebuilding from scratch over Mathlib `Nat.Partrec.Code` in [DigitDecidability.lean](../../PhysProof/NumberTheory/Pi/DigitDecidability.lean) yielded genuine binary-program plain Kolmogorov complexity (`K_plain`, explicit `universalBitMachine`, `exists_incompressible_string`, $K_{\mathrm{plain}}(U, \pi_{0..n-1}^{(2)}) \le \lfloor \log_2 n \rfloor + 1 + c$) and non-vacuous `ComputableMLRandom`. Phase 2 ([NormalWitness.lean](../../PhysProof/NumberTheory/Pi/NormalWitness.lean)) then formalized the full two-parameter **Stoneham (1973) / Bailey–Crandall (2002) normal-number family** $\alpha_{b,c} = \sum_{k \ge 1} (c^k b^{c^k})^{-1}$ (`isBorelNormal_stoneham` for all coprime $b, c \ge 2$, `PP-0173`), discharging **`borelNormal_and_not_computableMLRandom_witness`** (`PP-0174`) — an explicit irrational real that is **Borel normal in base 2**, has a **`Computable` binary expansion**, and is **NOT Martin-Löf 1-random** (`¬ ComputableMLRandom`).
> 3. **Analytic Physics-to-Number-Theory Foundation, Pyateckii-Shapiro Hot-Spot Lemma & BBP Polylogarithm Family (`PP-0162`–`PP-0166`, `PP-0175`–`PP-0179`):** Pure-kernel proofs in Lean `v4.36.0` of the **Saha & Sinha (2024, *Phys. Rev. Lett.* 132, 221601)** string-scattering series for $\pi$ across **every real $\lambda > 0$** plus its $\lambda \to \infty$ **Madhava–Leibniz limit** ([SahaSinhaSeries.lean](../../PhysProof/NumberTheory/Pi/SahaSinhaSeries.lean), `PP-0166`); **Wall's (1949) theorem** (`PP-0162`), $\{P(n)\pi\}$ well-distribution, and Fourier-trapezoid **Erdős–Turán discrepancy** ([BorelNormality.lean](../../PhysProof/NumberTheory/Pi/BorelNormality.lean), `PP-0163`); **Pyateckii-Shapiro's (1951) Hot-Spot Equivalence** (`PP-0175`); and exact **BBP spigot identities & chaotic normality equivalences** across **$\pi$ (base 16/2, `PP-0164`–`PP-0165`)**, **$\log 2$ (base 2, `PP-0177`, with unconditional `irrational_log_two` `PP-0178` & finite-attractor exclusion)**, and **$\pi^2$ (7-term base-16 dilogarithm BBP series `PP-0176` & base-16/2 reduction `PP-0179`)** ([BaileyCrandall.lean](../../PhysProof/NumberTheory/Pi/BaileyCrandall.lean), [HotSpotPolylog.lean](../../PhysProof/NumberTheory/Pi/HotSpotPolylog.lean)).
> 4. **$10^8$-Step Colab Falsification Loop, Strengthened Hot-Spot Counter-Barrier & Bare-Metal Wasm Observatory (`PP-0169`, `PP-0180`–`PP-0181`):** Five $10^8$-step 80-bit C+OpenMP sweeps (`COLAB-FALS-01..05`) killed five plausible heuristics, while Lean 4 proved both **`decay_and_irrationality_insufficient_for_hypothesisA`** (`PP-0169`) and **`decay_and_irrationality_insufficient_for_hotSpot`** (`PP-0180`, `barrierAlpha` stays trapped in $[0, 1/15]$ with all-zero cylinder density $\to 1$, blowing past every finite Hot-Spot bound $C > 0$), alongside unconditional integer-polynomial shift exclusion (`baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set`, `PP-0181`) and a live `#![no_std]` Rust Wasm **Counter-Barrier Visualizer (`ui.wasm`, `11,660 B < 12 KiB`)** + 1-click `nanoda_lib` `kernel.wasm` browser verification at [`#lab/pi`](https://physproof.thisness.us/#lab/pi).

---

## Part I — Campaign Architecture & Verified Corpus Inventory

### 1.1 Why $\pi$ Demands Split Empirical-vs-Kernel Discipline

Few objects in mathematics sit across a sharper divide between **empirical certainty** and **deductive intractability** than the positional digit expansions of $\pi$. As documented in our companion empirical baseline ([2026-12-14_pi_deep_analysis_dossier.md](2026-12-14_pi_deep_analysis_dossier.md)), humanity has computed `314,000,000,000,000` decimal digits of $\pi$, and our quadruple-verified `10,000,000`-digit spectral scan (`SHA-256` `c3d3dd4bd5d1051fd5995db983eb898ac0308189a20c46e80e5f67d5f415edf1`) exhibits Pearson $\chi^2(9) = 2.7838$ ($p = 0.9722$), Good's overlapping 5-gram $\Delta\psi^2 = 89{,}861.646$ ($z = -0.33$), zero spectral peaks across `4,194,303` Fourier bins ($p = 0.7308$), Hurst exponent $H = 0.49765$, and `LZMA -9` output within `+72 bytes` (`0.0085%`) of cryptographic random noise across `2,000,000` digits.

Yet finite prefixes prove **zero** asymptotic $\Pi_3^0$ theorems. Even after the late-2026 wave of formalized Diophantine and transcendence preprints, **Borel normality of $\pi$ in any integer base $b \ge 2$ remains wide open in ZFC** — we still cannot prove that at least three distinct decimal digits appear infinitely often in $\pi$.

**The $\pi$ Lab** ([`https://physproof.thisness.us/#lab/pi`](https://physproof.thisness.us/#lab/pi)) was engineered to attack everything *around* and *up to* that $\Pi_3^0$ wall without ever blurring empirical telemetry into formal proof or smuggling unverified assumptions:

```mermaid
flowchart TD
    EMP["10M Quadruple-Verified Digit Baseline + 10^8-Step Colab C/OpenMP Falsifier"] --> FALS["5 Falsified Heuristics (COLAB-FALS-01..05)"]
    EMP --> SURV["Surviving Structural Laws & Sharp Constants (1/64 Tail, πh/16N Transfer)"]
    FALS --> BARR["Rung 3: HypothesisABarrier.lean (29 Theorems, PP-0169)"]
    SURV --> BARR
    BARR --> HSP["Phase 2B: HotSpotPolylog.lean (33 Theorems, PP-0175..0181)"]
    R1A["Rung 1A: BorelNormality.lean & BaileyCrandall.lean (40 Theorems, PP-0162..0165)"] --> BRG["Rung 2 Bridge: PiExponentBridge.lean (15 Theorems, PP-0170..0172)"]
    R1A --> HSP
    R1B["Rung 1B: SahaSinhaSeries.lean & DigitDecidability.lean (49 Theorems, PP-0166..0168)"] --> BRG
    R1B --> NW["Phase 2A: NormalWitness.lean (11 Theorems, PP-0173..0174)"]
    R1A --> NW
    OAI["openai/math Result 017 (869 Files, 94,948 LOC) -> Native nanoda_lib (118,315 Decls) + v4.36 Port"] --> BRG
    R1A --> GATE["8 Root Linters + Blind 3-Mode /lean-audit + RootGates.lean + HeadlineScopeLedger"]
    R1B --> GATE
    BARR --> GATE
    BRG --> GATE
    NW --> GATE
    HSP --> GATE
    GATE --> WASM["#lab/pi Observatory: <12 KiB #![no_std] ui.wasm + Counter-Barrier + 15 1-Click kernel.wasm Closures"]
```

### 1.2 Complete Module, Theorem & Permanent-Tag Inventory

Across Waves 1–4, The $\pi$ Lab contributes **8 clean-room `CC0-1.0` modules (`13,052` LOC, `177` public theorems, `245` private lemmas = `422` proved declarations, `61` public definitions/structures)** plus the **869-file vendored `Apache-2.0` `vendor/openai-pi-exponent/` library (`94,948` upstream LOC)**:

| Module / Tree | License | LOC | Public Thms | Private Lemmas | Permanent Tags & Headline Declarations ([TagRegistry.lean](../../PhysProof/Validation/TagRegistry.lean)) | Independent Verification |
| :--- | :---: | ---: | ---: | ---: | :--- | :--- |
| [BorelNormality.lean](../../PhysProof/NumberTheory/Pi/BorelNormality.lean) | `CC0-1.0` | `1,591` | `23` | `29` | `PP-0162` (`isBorelNormal_iff_isEquidistributedModOne_pow`)<br>`PP-0163` (`intervalDiscrepancy_le_erdosTuran`) | Lean `v4.36.0` `RootGates` + `3/3` blind audit + `pi_wall_normality` Wasm (`15,336` decls, `3.33 s`) |
| [BaileyCrandall.lean](../../PhysProof/NumberTheory/Pi/BaileyCrandall.lean) | `CC0-1.0` | `631` | `17` | `8` | `PP-0164` (`bbp_pi_identity`)<br>`PP-0165` (`baileyCrandall_equidistributed_implies_borelNormal_2`) | Lean `v4.36.0` `RootGates` + `3/3` blind audit + 2 Wasm closures (`12,099` & `8,368` decls) |
| [SahaSinhaSeries.lean](../../PhysProof/NumberTheory/Pi/SahaSinhaSeries.lean) | `CC0-1.0` | `1,677` | `16` | `26` | `PP-0166` (`sahaSinha_tsum_eq_pi`) | Lean `v4.36.0` `RootGates` + `3/3` blind audit + `pi_saha_ml_term_limit` Wasm (`10,817` decls, `2.32 s`) |
| [DigitDecidability.lean](../../PhysProof/NumberTheory/Pi/DigitDecidability.lean) | `CC0-1.0` | `1,701` | `33` | `32` | `PP-0167` (`tableMakersDilemma_defeat`)<br>`PP-0168` (`pi_algorithmic_randomness_duality`) | Lean `v4.36.0` `RootGates` + `3/3` blind audit (v2) + 2 Wasm closures (`17,775` & `5,881` decls) |
| [HypothesisABarrier.lean](../../PhysProof/NumberTheory/Pi/HypothesisABarrier.lean) | `CC0-1.0` | `1,852` | `29` | `41` | `PP-0169` (`decay_and_irrationality_insufficient_for_hypothesisA`) | Lean `v4.36.0` `RootGates` + `3/3` blind audit (v2) + 3 Wasm closures (`8,711`–`17,287` decls) |
| [PiExponentBridge.lean](../../PhysProof/NumberTheory/Pi/PiExponentBridge.lean) | `CC0-1.0` | `630` | `15` | `8` | `PP-0170` (`pi_irrationality_measure_exact`)<br>`PP-0171` (`pi_intervalDiscrepancy_optimal_decay`)<br>`PP-0172` (`flint_hills_summable`) | Lean `v4.36.0` `RootGates` + `8/8` root `assert_pure_kernel` pins |
| [NormalWitness.lean](../../PhysProof/NumberTheory/Pi/NormalWitness.lean) | `CC0-1.0` | `2,014` | `11` | `45` | `PP-0173` (`isBorelNormal_stoneham`)<br>`PP-0174` (`borelNormal_and_not_computableMLRandom_witness`) | Lean `v4.36.0` `RootGates` (`11/11` `assert_pure_kernel`) + `3/3` blind audit + 2 Wasm closures (`15,701` & `16,416` decls) |
| [HotSpotPolylog.lean](../../PhysProof/NumberTheory/Pi/HotSpotPolylog.lean) | `CC0-1.0` | `2,956` | `33` | `56` | `PP-0175` (`isBorelNormal_iff_exists_boundedCylinderDensity`)<br>`PP-0176` (`bbp_pi_sq_identity`) · `PP-0177` (`bbp_log_two_identity`)<br>`PP-0178` (`irrational_log_two`) · `PP-0179` (`piSqOrbit_equidistributed_iff_borelNormal_16`)<br>`PP-0180` (`decay_and_irrationality_insufficient_for_hotSpot`)<br>`PP-0181` (`baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set`) | Lean `v4.36.0` `RootGates` (`20` root `assert_pure_kernel`) + `3/3` blind audit + 4 Wasm closures (`13,064`–`17,302` decls) |
| [`vendor/openai-pi-exponent/`](../../vendor/openai-pi-exponent/) | `Apache-2.0` | `94,948` | *869 files* | *0 sorry / 0 ax* | Guarded by `assert_vendored_openai_pi_exponent_zero_sorry` & `assert_vendored_axiom_inventory_matches_env` | Native Rust `nanoda_lib 0.4.33` (`118,315/118,315` decls) + Lean `v4.36.0` `leanchecker` (`6.5 s`) |

Every one of the **`177` public theorems across all eight `CC0-1.0` modules** depends strictly on Lean's three standard logical axioms `{propext, Classical.choice, Quot.sound}` (`0` custom axioms, `0` `sorry`, `0` `native_decide`, `0` escape hatches), enforced at compile time by **`61` root `assert_pure_kernel` pins** in [RootGates.lean](../../PhysProof/Validation/RootGates.lean#L967-L1027), **`20` permanent `PP-0162`–`PP-0181` tags** (`0F5X`-witnessed via `Real.IsEquidistributedModOne`) in [TagRegistry.lean](../../PhysProof/Validation/TagRegistry.lean#L463-L545), **`12` `whole`-grade `number-theory` pillar headlines** in [HeadlineScopeLedger.lean](../../PhysProof/Validation/HeadlineScopeLedger.lean#L333-L416) (`50` total headlines probed: `0` refutable, `0` bumped-universe), and the 13-conjunct master certificate **`PhysProof.pi_lab_pillar_omnibus`** in [Omnibus.lean](../../PhysProof/Validation/Omnibus.lean).

---

## Part II — Forensic Audit & Lean `v4.36.0` Port of `openai/math` Result 017 ($\mu(\pi) = 2$ & Flint Hills Series)

### 2.1 Sixty Years of Irrationality Measures & the 1966 Flint Hills Problem

For any irrational number $\alpha \in \mathbb{R} \setminus \mathbb{Q}$, its **irrationality exponent (measure)** $\mu(\alpha)$ is the infimum (equivalently supremum of infinitely-often approximated exponents) of $\nu > 0$ such that $|\alpha - p/q| < q^{-\nu}$ admits infinitely many rational solutions $p/q$:
$$\mu(\alpha) \;=\; \sup\left\{\nu > 0 \;\middle|\; \#\left\{r \in \mathbb{Q} \;\middle|\; r.\mathrm{den} \ge 2 \;\wedge\; 0 < |\alpha - r| < (r.\mathrm{den})^{-\nu}\right\} = \infty\right\}.$$

By Dirichlet's approximation theorem, $\mu(\alpha) \ge 2$ for every irrational $\alpha$; by Khintchine (1924), $\mu(\alpha) = 2$ for Lebesgue-almost-every real; and by Roth's Fields-Medal theorem (1955), $\mu(\alpha) = 2$ for every algebraic irrational. For $\pi$, however, seven decades of Padé-approximant and hypergeometric contour-integral refinements slowly chipped away at upper bounds without reaching $2$:

- **Mahler (1953):** $\mu(\pi) \le 42$
- **Mignotte (1974):** $\mu(\pi) \le 20.6$
- **Chudnovsky (1982):** $\mu(\pi) \le 14.65$
- **Hata (1993):** $\mu(\pi) \le 8.0161$
- **Salikhov (2008):** $\mu(\pi) \le 7.6063$
- **Zeilberger & Zudilin (2020):** $\mu(\pi) \le 7.103205334137\dots$
- **Yufei Bai (Sept 2026, `arXiv:2609.11276`):** $\mu(\pi) < 7.101862832357$

Closing that gap to $\mu(\pi) = 2$ also governs a notorious open question in classical analysis: **Pickover's / Ogilvy's Flint Hills series** (named after the Kansas Flint Hills; C. S. Ogilvy 1966, C. A. Pickover 2002):
$$\sum_{n=1}^{\infty} \frac{1}{n^3 \sin^2 n} \stackrel{?}{<} \infty \qquad (n \text{ in radians}).$$
Whenever $n$ lands extraordinarily close to an integer multiple $m\pi$, $|\sin n| = |\sin(n - m\pi)| \asymp |n - m\pi| = m|\pi - n/m|$. If $|\pi - n/m| \asymp m^{-\mu}$, the resonant spike contributes $\frac{1}{n^3 \sin^2 n} \asymp n^{2\mu - 5}$. Alekseyev (2011, `arXiv:1104.5100`) proved that convergence of the Flint Hills series implies $\mu(\pi) \le 5/2 = 2.5$, while Meiburg (2022, `arXiv:2208.13356`) proved that any bound $\mu(\pi) < 2.5$, and so in particular $\mu(\pi) = 2$, implies convergence.

On September 24, 2026 (updated in public repository commit `0a7d702ba75db81ba09de7600adeefcd637588c1` on December 12, 2026), [`openai/math`](https://github.com/openai/math) released Family 017 (`lean/OAI/NumberTheory/PiExponent/`, Apache-2.0) claiming machine-checked proofs in Lean `v4.34.1` of both `pi_irrationalityExponent_eq_two` ($\mu(\pi) = 2$) and `flint_hills_summable`. Notably, upstream's verification config ran `lean4checker` / `comparator` with **`enable_nanoda: false`** — meaning the `94,948`-line proof had **never been re-verified by an independent non-Lean kernel**, nor ported to Lean `v4.36.0`, nor audited by an external proof-blind semantic team.

### 2.2 Five-Layer Hostile Forensic Protocol & Independent Rust `nanoda_lib 0.4.33` Verdict

Rather than trusting upstream repository metadata, Rung 2 subjected `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` (`LICENSE` SHA-256 `1eb85fc97224598dad1852b5d6483bbcf0aa8608790dcc657a5a2a761ae9c8c6`) to a five-layer hostile audit:

1. **Layer 1 — Lexical & Metaprogramming Surface Scan (`869` files, `94,948` LOC):**
   All `869` `.lean` files reachable from `OAI/NumberTheory/PiExponent/Main.lean` were scanned with `lean_epistemic_scan.py --fail-on-bypass` and `check_lean_hygiene.py`. Result: **`0` findings** — `0` `sorry`s, `0` `axiom` declarations, `0` `opaque` declarations, `0` `partial` or `unsafe` definitions, `0` `native_decide` or `bv_decide`, `0` custom `macro` / `elab` / `notation` rules, `0` `set_option` overrides, and `0` Mathlib patches (`mathlib4@d13f23b723b8a846827a245b89c10fc7d3f11612`, sole non-`Mathlib.*` import: `Lean.Elab.Tactic.Omega`).
2. **Layer 2 — Clean-Room Upstream Toolchain Replay (`Lean v4.34.1` + `leanchecker`):**
   Rebuilt from scratch on an isolated Google Colab High-RAM runner: **`9,792 / 9,792` Lake jobs passed (`exit_code = 0`, `1,309.9 s`)**, `#print axioms` on all five exported theorems in `Main.lean` returned strictly `[propext, Classical.choice, Quot.sound]`, and standalone `leanchecker OAI.NumberTheory.PiExponent.Main` passed in **`7.1 s`** (`exit_code = 0`).
3. **Layer 3 — World's First Independent Rust Kernel Verification (`nanoda_lib 0.4.33`):**
   Exported the entire transitive environment of `OAI.NumberTheory.PiExponent.Main` via `lean4export 3.1.0` (`132.5 s`), producing a **`1,276,427,577`-byte (`1.19 GiB` raw / `202,423,054` B = `193.05 MiB` gzip)** NDJSON proof closure, and piped it through unmodified upstream Rust [**`nanoda_lib 0.4.33`**](https://github.com/ammkrn/nanoda_lib) (crate revision `7aa17cf6d5aca6a298db935f5a317076db2d1e25`):
   - **Declarations parsed & independently typechecked:** **`118,315 / 118,315`** (`skipped = []`, `exit_code = 0`)
   - **Timing:** `22.63 s` NDJSON parse + `81.26 s` pure-Rust kernel typechecking = **`104.07 s` total**
   - **Kernel axiom & opaque footprint:** strictly `["Classical.choice", "Quot.sound", "propext"]`; `59` total opaques in closure, **`0` `OAI.*` opaques** (every single opaque is a standard Mathlib `irreducible_def` wrapper or `Lean.opaqueId` / `String.Internal.append`).
4. **Layer 4 — Statement-Origin Cone Isolation (`guards.ndjson_pin`):**
   Even a sound kernel proof can deceive if its theorem statement references a subtly altered project-local definition. Running `physproof-forge` `guards.ndjson_pin` with `--forbid-statement-prefix OAI.` directly on the `1.28 GB` kernel NDJSON confirmed that **`OAI.PiExponent.main` and `OAI.PiExponent.flint_hills_summable` contain ZERO `OAI.*` constants anywhere in their transitive type cones** — their statements are 100% pure upstream `Init` + `Mathlib`:

| Exported Kernel Declaration | Type Cone Decls | Proof Closure Decls | `OAI.*` Constants in Type Cone | `unsafe` / `partial` | Kernel Statement SHA-256 | Statement + Full Type-Cone SHA-256 |
| :--- | ---: | ---: | :---: | :---: | :--- | :--- |
| `OAI.PiExponent.main` | `1,588` | `118,090` | **`0`** | `0 / 0` | `6be03ca152383096...4cad8a7` | `c612ab4477e6967c...c5e50` |
| `OAI.PiExponent.flint_hills_summable` | `1,785` | `118,269` | **`0`** | `0 / 0` | `c9870dbab6e505b0...1d2be` | `d5d03d4ccfc11a14...25af9` |
| `OAI.PiExponent.pi_irrationalityExponent_eq_two` | `1,591` | `118,081` | `3` *(transparent `Statement.lean` wrappers = `main.2`)* | `0 / 0` | `ee5e23492f03a572...afee7` | `b5d38747fd042d89...ea50f` |

   *(Full 64-hex digests: `main` statement `6be03ca152383096f6b31ceeb9d78c3a211b5da23f490f95d97fe48aa4cad8a7`, cone `c612ab4477e6967c889ab0274c049ede5253d16fac1898c331155cfa2fcc5e50`; `flint_hills_summable` statement `c9870dbab6e505b08fc1fac2be8d50a5bf00365b986aca8fa97857ce89a1d2be`, cone `d5d03d4ccfc11a14076ec2bc10794094a77364d379519379ca56f34d87225af9`; `pi_irrationalityExponent_eq_two` statement `ee5e23492f03a5727bec9d23fa1a2cbd8a7575da03efa98d741dba75b69afee7`, cone `b5d38747fd042d8934a82f093f64cafa4cc4e814ebfa1930012a5eb0f15ea50f`.)*

5. **Layer 5 — Adversarial Blind 3-Mode `/lean-audit` (`3/3 PASS`):**
   - **`vacuity_hunter` (`PASS`):** Verified dual-polar discrimination against rationals ($\sup = 1 \neq 2$), Liouville numbers, and $\mu > 2$ irrationals. Crucially verified **immunity to Mathlib's `Real.sSup` default-zero trap**: although `sSup ∅ = 0` and `¬ BddAbove S → sSup S = 0` on `ℝ`, proving `sSup S = 2` (with $2 \neq 0$) forces `S.Nonempty ∧ BddAbove S ∧ IsLUB S 2` automatically! Also confirmed that internal `FixedData ν` in `DeterminantContradiction.lean` is uninhabited solely inside a valid proof by contradiction (`¬ PiEventualLowerBound → Nonempty (FixedData ν) → False`).
   - **Proof-blind `warrant_fidelity_auditor` (`PASS`):** Inspecting *only* `Statement.lean` and the verbatim `nanoda_lib 0.4.33` pretty-printed kernel AST — without reading a single proof line — confirmed exact operator precedence `1 / (((n + 1 : ℕ) : ℝ) ^ 3 * (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2)` (squaring $\sin(n+1)$, not $\sin((n+1)^2)$; index $n+1 \ge 1$ avoiding $0$-division since $\sin(n+1) \neq 0$ by `irrational_pi`; `Real.sin` in radians; `SummationFilter.unconditional Nat`), and proved equivalence between reduced $r \in \mathbb{Q}$ with $r.\mathrm{den} \ge 2$ and unrestricted $(p, q) \in \mathbb{Z} \times \mathbb{Z}_{>0}$.
   - **`axiom_and_def_surface_auditor` (`PASS`):** Confirmed zero soundness bypasses, clean Apache-2.0 provenance, and zero interaction with `PermanentSorryRegistry`.

### 2.3 Breaking the Linux `vm.max_map_count = 65,530` Wall via 101-File Import Shaking

Under **Option A2** (matching `PhysProof`'s vendored `vendor/elliptic-pde/` isolation contract in [TRUST.md](../../TRUST.md) and [NOTICE.md](../../NOTICE.md)), all `869` Apache-2.0 `.lean` files were staged under [`vendor/openai-pi-exponent/`](../../vendor/openai-pi-exponent/) as an isolated Lake library `[[lean_lib]] name = "OAI"` on Lean `v4.36.0` (`Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

Fixing Mathlib `v4.34.1 → v4.36.0` syntax and API shifts required only **`29` surgical file patches** (`Ideal.span` singleton parenthesization, `Polynomial.coeff_smul`, `Finsupp.single_eq_of_ne`, `Nat.strong_induction_on` branch `| ind n ih =>`, `MvPolynomial.eval₂Hom`, and a single `set_option maxSynthPendingDepth 1` in `ReesSheafCechRecovery.lean`), with **zero theorem-statement changes**.

However, the moment `PhysProof/All.lean` imported `PiExponentBridge.lean` (and transitively `OAI.NumberTheory.PiExponent.Main`), the full `PhysProof` build hit a hard operating-system ceiling on Linux / Google Colab containers:
- **Root Cause:** Linux kernels enforce `vm.max_map_count = 65,530` virtual memory areas (VMAs) per process. Each imported `.olean` module consumes multiple `mmap` regions (`~4.3` VMAs per loaded module). Across the `869` upstream `OAI` files, **`101` files began with bare `import Mathlib`**, pulling the *entire* `Mathlib.lean` barrel (`+3,165` unused Mathlib `.olean` modules) into `PhysProof.All` and blowing past `65,530` VMAs!
- **Mechanical 101-File Import Shaking:** Every one of those `101` bare `import Mathlib` headers (`94` import-only files + `7` overlapping the `29` `v4.36.0` compatibility files = **`123 / 869` modified files total**, leaving **`746 / 869` files byte-identical** to upstream `0a7d702b`, with `0` bare `import Mathlib` remaining and `0` statement/proof changes) was replaced by its exact minimal `Mathlib.*` sub-imports:

| Metric (`Lean v4.36.0` on Colab High-RAM) | Before Import Shaking (`101` `import Mathlib`) | After 101-File Import Shaking (`0` `import Mathlib`) | Net Improvement |
| :--- | :---: | :---: | :---: |
| Standalone `lake build OAI.NumberTheory.PiExponent.Main` Jobs | `20,045` jobs | **`11,295` jobs** (`1,331.2 s`, `RC = 0`) | **`-8,750` Lake jobs (`-43.7%`)** |
| Mathlib Modules Loaded by `PhysProof.All + OAI` | `9,099` modules | **`5,934` modules** (`+383` over base `5,551`) | **`-3,165` unused Mathlib `.olean`s** |
| Total `.olean` Modules in `PhysProof.All` (`1,693` proj + `869` `OAI` + deps) | `16,197` modules | **`13,032` modules** | **`-3,165` modules** |
| Actual `/proc/self/maps` VMA Count (`limit = 65,530`) | `> 65,530` (`mmap` failure) | **`55,896` VMAs** | **`9,634` VMAs safe headroom** |

Standalone `lake env leanchecker OAI.NumberTheory.PiExponent.Main` re-verified all `869` shaken `v4.36.0` modules in **`6.5 s`** (`RC = 0`), and `RootGates.lean` locks the vendored package permanently at `0` axioms (`assert_vendored_axiom_inventory_matches_env`) and `0` `sorry`s (`assert_vendored_openai_pi_exponent_zero_sorry`).

### 2.4 Unconditional Discrepancy & Carry-Lookahead Corollaries ([PiExponentBridge.lean](../../PhysProof/NumberTheory/Pi/PiExponentBridge.lean))

With `OAI.NumberTheory.PiExponent.Main` verified inside Lean `v4.36.0`, [PiExponentBridge.lean](../../PhysProof/NumberTheory/Pi/PiExponentBridge.lean) (`630` LOC, `15` public theorems) extracts four major unconditional corollaries in `CC0-1.0` `PhysProof.NumberTheory.Pi`:

1. **Exact Irrationality Measure & Flint Hills Convergence (`PP-0170`):**
   Re-exports `pi_irrationality_measure_exact` (`PP-0170`), `pi_irrationalityExponent_eq_two`, `pi_eventual_irrationality_lower_bound`, and `flint_hills_summable`, and converts the eventual lower bound ($q \ge Q_\nu$) into a uniform effective bound across *all* positive denominators $q \ge 1$ (`pi_hasEffectiveIrrationalityBound`, lines 36–56):
   $$\forall \varepsilon > 0,\; \exists C > 0,\; \forall (p \in \mathbb{Z})\; (q \in \mathbb{N}),\; q > 0 \implies \left|\pi - \frac{p}{q}\right| \ge \frac{C}{q^{2 + \varepsilon}}.$$
2. **Khintchine-Optimal $O(N^{-(1-\eta)})$ Linear Discrepancy for $\{n\pi\}$ (`PP-0171`):**
   Plugging $M = 2 + \varepsilon$ naively into single-harmonic Weyl bounds gives discrepancy $O(N^{-1/(3+2\varepsilon)})$ (`pi_intervalDiscrepancy_unconditional_power_decay`). To reach the **optimal exponent $-1 + \eta$**, `pi_intervalDiscrepancy_optimal_decay` (lines 336–510, `PP-0171`) partitions harmonics $h \in [1, K]$ with $K = N^2$ and trapezoid width $\delta = \frac{1}{4N}$ into dyadic blocks $[2^j, 2^{j+1})$. Within each dyadic block, distinct multiples $q\pi, r\pi$ have centered residues separated by at least $d_j = c (2 \cdot 2^j)^{-(1+\varepsilon)}$ (`OAI.PiExponent.centeredResidue_separation`), so summing reciprocals across sorted positive and negative residues yields a harmonic sum bounded by $\frac{2(j+1)}{d_j}$ (`dyadic_inv_mul_integerDistance_block_sum`)! Summing over $j \le \lfloor \log_2(N^2) \rfloor$ collapses the Erdős–Turán sum to:
   $$\forall \eta > 0,\; \exists A > 0,\; \forall 0 \le a < b \le 1,\; \forall N \ge 1,\quad D_N(\{n\pi\}; [a,b]) \;\le\; A \, N^{-(1 - \eta)}.$$
3. **Unconditional Linear Defeat of the Table-Maker's Dilemma (`pi_tableMakersDilemma_defeat_linear`):**
   Instantiating Rung 1's carry-run theorem at $M = 2 + \varepsilon$ (`pi_tableMakersDilemma_defeat`) and at integer exponent $M_{\mathrm{nat}} = 3$ (`pi_tableMakersDilemma_defeat_linear`, lines 542–550) proves unconditionally for **every base $b \ge 2$** that there exists $K \in \mathbb{N}$ such that any run of consecutive `0`s or `(b - 1)`s starting at digit $n$ of $\pi$ has length:
   $$L \;\le\; (1 + \varepsilon) n + K \qquad \text{and concretely} \qquad L \;\le\; 2n + K,$$
   guaranteeing that total polynomial-lookahead rational floor extraction matches `baseDigit b Real.pi n` for all $n \in \mathbb{N}$ (`pi_totalBaseDigit_unconditional`).

---

## Part III — Epistemic Integrity in Action: Two Pre-Merge Blind-Audit Catches & Ground-Up Kolmogorov Complexity

> [!WARNING]
> **Why Green `lake build` + `#print axioms` Is Necessary Yet Insufficient**
> A proof assistant checks that a proof term inhabits a type expression; it *cannot* check whether a subtle indexing bug made a universal premise unsatisfiable (`False → anything`), or whether a theorem's conclusion forgot to equate a factored integer back to the real function named in its identifier. In PhysProof, every non-trivial formalization must survive **independent 3-mode blind `/lean-audit`** (`vacuity_hunter`, proof-blind `warrant_fidelity_auditor`, and `axiom_and_def_surface_auditor`), where the warrant auditor sees **only declaration signatures** with all proof bodies stripped.

During Wave 2 of The $\pi$ Lab, two first-pass modules compiled cleanly on Colab (`0 sorry`, `{propext, Classical.choice, Quot.sound}` only, `0` root-linter errors) — and **both were caught and rejected pre-merge by the blind auditors**, resulting in dramatically stronger v2 theorems.

### 3.1 Pre-Merge Catch #1: Unlinked Denominator Warrant & Dichotomy Bypass (`HypothesisABarrier.lean` v1 $\to$ v2)

In `HypothesisABarrier.lean` v1:
- `baileyCrandallR_den_odd` proved `Odd ((8 * n - 7) * (2 * n - 1) * (8 * n - 3) * (4 * n - 1))` on `ℕ`, while leaving the polynomial factorization `baileyCrandallR_den_factor` `private` — so from the public signature alone, nothing connected that odd natural number to `baileyCrandallR n : ℝ` or its reduced rational denominator!
- `BaileyCrandallHypothesisA` was defined directly as `Real.IsEquidistributedModOne baileyCrandallOrbit`, skipping the finite-attractor branch of Bailey & Crandall's (2001) Hypothesis A dichotomy.

Because `warrant_fidelity_auditor` was **strictly proof-blind**, it immediately issued `REJECT_WARRANT_EMPTY`. In v2 ([HypothesisABarrier.lean](../../PhysProof/NumberTheory/Pi/HypothesisABarrier.lean#L32-L133)):
1. `baileyCrandallR_den_factor` was made public, and `baileyCrandallR_den_odd` was strengthened to prove reduced rational parity directly on `ℚ`:
   ```lean
   theorem baileyCrandallR_den_odd {n : ℕ} (hn : 1 ≤ n) :
       ∃ q : ℚ, Odd q.den ∧ baileyCrandallR n = (q : ℝ)
   ```
2. `BaileyCrandallHypothesisA` was upgraded to the true finite-attractor-or-equidistributed dichotomy, and `baileyCrandallHypothesisA_iff_equidistributed` (line 1062) now genuinely consumes `baileyCrandallOrbit_not_tendsto_finite_set` to eliminate the finite-attractor branch. Re-audit passed `3/3` unanimously.

### 3.2 Pre-Merge Catch #2: The Pigeonhole Vacuity Trap in `KolmogorovComplexity.CanSimulate` (`DigitDecidability.lean` v1 $\to$ v2)

In `DigitDecidability.lean` v1, the author imported the repository's early Wheeler *It-from-Bit* module [KolmogorovComplexity.lean](../../PhysProof/Foundations/AlgorithmicInfo/KolmogorovComplexity.lean#L11-L72) and [MartinLofRandomness.lean](../../PhysProof/Foundations/Probability/MartinLofRandomness.lean#L53-L88) to state logarithmic Kolmogorov complexity and Martin-Löf non-randomness of $\pi$'s binary digits. All three blind auditors independently issued **`REJECT_VACUOUS`**, uncovering two deep foundational traps in those legacy definitions:

1. **The Additive Gödel-Index Pigeonhole Collapse:**
   Legacy `KolmogorovComplexity.lean` (lines 69–71) defined simulation between `UniversalInterpreter`s (`eval : ℕ → Option (List UInt8)`) via an additive shift on *natural-number program indices* rather than *binary program lengths*:
   ```lean
   def CanSimulate (U V : UniversalInterpreter) (c : ℕ) : Prop :=
     ∀ (p : ℕ) (x : List UInt8), V.eval p = some x →
       ∃ (q : ℕ), U.eval q = some x ∧ q ≤ p + c
   ```
   Watch what happens when $V$ is `piPrefixInterpreter`, which maps each integer $n \in \mathbb{N}$ to the length-$n$ prefix of $\pi$! For any cutoff $R \in \mathbb{N}$, $V$ produces $R$ **pairwise-distinct** strings (lengths $0, 1, \dots, R-1$) on inputs $\{0, 1, \dots, R-1\}$. Any interpreter $U$ satisfying `CanSimulate U V c` must assign those $R$ distinct strings to distinct program indices inside $\{0, 1, \dots, R + c - 1\}$. By the pigeonhole principle, across the entire infinite domain $\mathbb{N}$, **$U$ can output at most $c$ strings that are NOT prefixes of $\pi$!** Consequently, **`U.IsUniversal ∧ CanSimulate U piPrefixInterpreter c` is logically equivalent to `False`** — any theorem quantifying over `(hU : U.IsUniversal) (hsim : CanSimulate U piPrefixInterpreter c)` was vacuously true!
2. **Uncomputable `MLTest` Collapse:**
   Legacy `MLTest` ([MartinLofRandomness.lean](../../PhysProof/Foundations/Probability/MartinLofRandomness.lean#L53-L87)) required nestedness and cardinality cover bounds $\le 2^{n-m}$ without requiring the test levels to be recursively enumerable / computable — which is why line 83 already proved `theorem mlrandom_false (s : InfSequence) : ¬ MLRandom s` via `singletonTest s`! Proving `¬ MLRandom piBinarySeq` alone therefore failed dual-polar discrimination.

### 3.3 The Ground-Up v2 Reconstruction ([DigitDecidability.lean](../../PhysProof/NumberTheory/Pi/DigitDecidability.lean), `PP-0167`–`PP-0168`)

Rather than patching around legacy `UniversalInterpreter`, [DigitDecidability.lean](../../PhysProof/NumberTheory/Pi/DigitDecidability.lean) (`1,701` LOC, `33` public theorems) built a completely self-contained, computable algorithmic randomness and binary-program Kolmogorov complexity stack directly on Mathlib's `Mathlib.Computability.PartrecCode`:

1. **Genuine Mathlib `Computable` Binary Expansion of $\pi$ (`piBinarySeq_computable`, line 835):**
   Constructs primitive-recursive paired rational Leibniz brackets `piPairedRat k` satisfying $\frac{p_k}{q_k} < \pi < \frac{p_k(4k+1) + 4q_k}{q_k(4k+1)}$ (`piPairedRat_bounds`), proves via `irrational_pi` that $2^{n+1}\pi \notin \mathbb{Z}$ so the lower and upper integer floors $\lfloor 2^{n+1} \pi_{\mathrm{lo}} \rfloor$ and $\lfloor 2^{n+1} \pi_{\mathrm{hi}} \rfloor$ are guaranteed to collide at a finite $k$ (`exists_piLoFloor_eq_piHiFloor`), and applies unbounded $\mu$-search `Partrec.rfindOpt` to prove `Computable piBinarySeq` and `Computable (fun m => seqPrefix piBinarySeq m)`.
2. **Non-Vacuous `ComputableMLRandom` (`exists_computableMLRandom` vs. `piBinarySeq_not_computableMLRandom`, lines 882–1265):**
   Defines `ComputableMLTest` requiring `enum : ℕ → ℕ → Option (List Bool)` with **`Computable₂ enum`** and finite cylinder-measure bound $\sum_{k < K} 2^{-|w_{m,k}|} \le 2^{-m}$.
   - **Positive Dual Pole (`exists_computableMLRandom`, line 1040):** Proves `{f // Computable₂ f}` is countable via Gödel encoding into `{h : ℕ → ℕ // Computable h}` (`countable_computable₂_enum`), forms a universal diagonal cover $c(p) = \varphi(\mathrm{unpair}_1(p))(\mathrm{unpair}_1(p) + 2, \mathrm{unpair}_2(p))$ of total measure $\le \sum_{e \ge 0} 2^{-(e+2)} = \frac{1}{2}$, and walks down the binary tree choosing `nextBit` at every depth to keep conditional covering weight `strictCov c u < 2^{-|u|}` (`exists_avoiding_seq`) — exhibiting a genuine sequence `s : InfSequence` satisfying `ComputableMLRandom s`!
   - **Negative Dual Pole (`computable_not_computableMLRandom` & `piBinarySeq_not_computableMLRandom`, lines 1199–1265):** Proves every `Computable` sequence fails its own computable prefix test, hence `¬ ComputableMLRandom piBinarySeq`.
3. **Textbook Binary-Program Plain Kolmogorov Complexity (`K_plain`, `universalBitMachine`, `exists_incompressible_string`, lines 1266–1640):**
   Defines `ComputableBitMachine` (`eval : List Bool →. List Bool` with `Partrec eval`), length-additive simulation `BitSimulates U M c` (`q.length ≤ p.length + c`), and an explicit **`universalBitMachine`** that parses a self-delimiting unary code prefix $1^e 0 p$ (`splitUnary`) and runs `Nat.Partrec.Code.eval (Denumerable.ofNat Code e) (encode p)` (`universalBitMachine_isUniversal`, line 1379). This unlocks both halves of `pi_algorithmic_randomness_duality` (`PP-0168`):
   - **Counting Incompressibility (`exists_incompressible_string`, line 1422, Wasm-verified in `1.08 s`):** Because $\sum_{k=0}^{n-1} 2^k = 2^n - 1 < 2^n$, for every universal bit-machine $U$ and every length $n \in \mathbb{N}$, there exists a producible $w \in \{0,1\}^n$ with **$K_{\mathrm{plain}}(U, w) \ge n$**.
   - **Logarithmic Compressibility of $\pi$ (`piBinarySeq_K_plain_log_bound`, line 1619):** Feeds binary representation `natToBits n` (of length $\le \lfloor \log_2 n \rfloor + 1$) into `piPrefixMachine` (`eval p = some (seqPrefix piBinarySeq (bitsToNat p))`), proving that on **every** universal bit-machine $U$, $\exists c \in \mathbb{N}$ such that for all $n \in \mathbb{N}$:
     $$K_{\mathrm{plain}}\bigl(U,\, \pi_{0..n-1}^{(2)}\bigr) \;\le\; \lfloor \log_2 n \rfloor + 1 + c.$$

All three blind auditors unanimously passed `DigitDecidability.lean` v2 (`3/3 PASS`).

### 3.4 Constructive Normal Numbers & Unconditional Separation of Borel Normality from Martin-Löf Randomness ([NormalWitness.lean](../../PhysProof/NumberTheory/Pi/NormalWitness.lean), `PP-0173`–`PP-0174`)

Proving that $\pi$'s binary digits are `Computable`, have logarithmic Kolmogorov complexity $K_{\mathrm{plain}}(U, \pi_{0..n-1}^{(2)}) \le \lfloor \log_2 n \rfloor + 1 + c$, and satisfy `¬ ComputableMLRandom piBinarySeq` (`PP-0168`) immediately invites a foundational question: **Does failing Martin-Löf 1-randomness obstruct Borel normality?**

In Phase 2, [NormalWitness.lean](../../PhysProof/NumberTheory/Pi/NormalWitness.lean) (`2,014` LOC, `1` public definition, `11` public theorems, `45` private lemmas, `3/3` blind `/lean-audit` PASS) answers **UNCONDITIONALLY NO** by formalizing the full two-parameter **Stoneham (1973) / Bailey–Crandall (2002) constructive normal-number family** (`stoneham`, line 16):
$$\alpha_{b,c} \;=\; \mathrm{stoneham}(b, c) \;=\; \sum_{k=0}^{\infty} \frac{1}{c^{k+1} \, b^{c^{k+1}}} \;=\; \sum_{m=1}^{\infty} \frac{1}{c^m \, b^{c^m}}.$$

1. **Analytic Convergence & Irrationality (`summable_stoneham`, `stoneham_pos`, `stoneham_lt_one`, `irrational_stoneham`, lines 19–147):**
   For every $b \ge 2$ and $c \ge 2$ (even without coprimality), the series converges absolutely to an irrational real $\alpha_{b,c} \in (0, 1)$.
2. **Unconditional Base-$b$ Borel Normality Across the Full Two-Parameter Coprime Family (`isBorelNormal_stoneham`, line 1489):**
   ```lean
   theorem isBorelNormal_stoneham (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hcop : Nat.Coprime b c) :
       IsBorelNormal b (stoneham b c)
   ```
   Rather than restricting $c$ to odd primes, `isBorelNormal_stoneham` covers **every coprime pair $b, c \ge 2$, including $c = 2$ and composite $c$** (such as $(b, c) = (3, 2)$ or $(5, 6)$):
   - **Binomial Lifting-the-Exponent with Dyadic $p = 2$ Guard:** Sets $c_0 = 2c$ whenever $2 \mid c$ so that $4 \mid b^D - 1$, ensuring the multiplicative order of $b \bmod c^{k+1}$ grows strictly as $D \cdot c^{k - k_0}$ across every prime factor dividing $c$.
   - **Korobov–Stoneham Square-Root Weyl Decay:** On each exponential epoch $n \in [c^k, c^{k+1})$, shifting $b^n \alpha_{b,c}$ isolates a periodic rational fraction with denominator $c^{k+1}$ whose linear-phase exponential sums decay at rate $O(K / c^{K/2})$ across *both* complete periods and partial trailing windows, discharging Weyl's criterion and Wall's theorem (`isBorelNormal_iff_isEquidistributedModOne_pow`)!
   - **Concrete Base-2, Base-10, Base-16 & Universal Base-$b$ Witnesses (lines 1688–1698):** Instantiates `isBorelNormal_stoneham_two_three` ($\alpha_{2,3}$ normal in base 2), `isBorelNormal_stoneham_ten_three` ($\alpha_{10,3}$ normal in base 10), `isBorelNormal_stoneham_sixteen_three` ($\alpha_{16,3}$ normal in base 16), and `exists_isBorelNormal` ($\forall b \ge 2,\; \exists \alpha \in \mathbb{R},\; \mathrm{IsBorelNormal}(b, \alpha)$, witnessed at $c = b + 1$).
3. **Crown-Jewel Separation Theorem (`borelNormal_and_not_computableMLRandom_witness`, lines 1958–1988):**
   Constructs exact primitive-recursive rational brackets `stNum k / stDen k` around $\alpha_{2,3} = \mathrm{stoneham}(2, 3)$, proves via `irrational_stoneham 2 3` that lower and upper dyadic integer floors collide at finite depth (`exists_stLoFloor_eq_stHiFloor`), and applies `Partrec.rfindOpt` to prove `stoneham_two_three_binarySeq_computable`. Combining `irrational_stoneham`, `isBorelNormal_stoneham_two_three`, `stoneham_two_three_binarySeq_computable`, and `computable_not_computableMLRandom` yields for a single explicit real number $\alpha = \alpha_{2,3}$:
   ```lean
   theorem borelNormal_and_not_computableMLRandom_witness :
       ∃ α : ℝ, Irrational α ∧ IsBorelNormal 2 α ∧
         Computable (fun n => decide (baseDigit 2 α n = 1)) ∧
         ¬ ComputableMLRandom (fun n => decide (baseDigit 2 α n = 1))
   ```
   This closes the epistemic loop between Parts III and IV: **Borel normality requires only equidistribution relative to finite-block cylinder tests, whereas Martin-Löf 1-randomness requires survival against all uniformly c.e. prefix covers** — proving inside the kernel that $\pi$'s deterministic computability is 100% compatible with conjectured Borel normality.

---

## Part IV — Analytic Physics-to-Number-Theory Foundations: Saha–Sinha String Series, Wall's Theorem & BBP Reduction

### 4.1 Full Analytic Proof of the Saha–Sinha (2024 *PRL*) String-Amplitude $\pi$ Series ([SahaSinhaSeries.lean](../../PhysProof/NumberTheory/Pi/SahaSinhaSeries.lean), `PP-0166`)

In May 2024, Arnab Priya Saha and Aninda Sinha (*Phys. Rev. Lett.* **132**, 221601, *"Field Theory Expansions of String Theory Amplitudes"*) derived a remarkable one-parameter family of rapidly converging series for $\pi$ from crossing-symmetric dispersion relations of four-point open/closed string scattering amplitudes (Euler Beta / Veneziano-type amplitudes) with free crossing parameter $\lambda > 0$:
$$\pi \;=\; 4 + \sum_{n=1}^{\infty} \frac{1}{n!} \left(\frac{1}{n + \lambda} - \frac{4}{2n + 1}\right) \left(\frac{(2n + 1)^2}{4(n + \lambda)} - n\right)_{n-1},$$
where $(x)_m = x(x+1)\cdots(x+m-1)$ denotes the rising Pochhammer factorial (`risingR x m = (ascPochhammer ℝ m).eval x`). While an earlier evaluation stub in `PhysProof/Validation/TheoPhysEvalClaude/PiSeries.lean` checked finite rational prefix arithmetic, proving the **exact infinite analytic limit $= \pi$ for every real $\lambda > 0$** in pure-kernel Lean 4 requires overcoming subtle conditional/absolute convergence and contour-residue hurdles.

[SahaSinhaSeries.lean](../../PhysProof/NumberTheory/Pi/SahaSinhaSeries.lean) (`1,677` LOC, `16` public theorems, `PP-0166`) formalizes a complete, self-contained algebraic-analytic proof inspired by Hjalmar Rosengren's (`arXiv:2406.12575`) finite rational partial-fraction identity:

1. **$2N+3$-Node Lagrange Partial-Fraction Identity for $\lambda > 1/2$ (`finite_rosengren_identity_gt_half`, line 625):**
   Set $a = \lambda - \tfrac{1}{2} > 0$ and define `rosengrenPoly lam N` of degree $2N + 1$:
   $$P_N(u) \;=\; N!\, (u + a) \prod_{k=1}^{N} \bigl(-u^2 + (k + 2\lambda)u - a^2\bigr).$$
   Evaluating Lagrange's vanishing-leading-coefficient identity $\sum_{i \in S} \frac{P_N(v_i)}{\prod_{j \neq i}(v_i - v_j)} = 0$ (`sum_eval_div_prod_sub_eq_zero`) across the $2N + 3$ provably distinct real nodes $v_0 = a$, $p_k = k + \lambda$, and $q_k = \frac{a^2}{k + \lambda}$ ($0 \le k \le N$), and pairing $q_k$-residues identically with $p_k$-residues via the inversion symmetry $P_N(a^2/p_n) = (a/p_n)^{2N+1} P_N(p_n)$ (`q_term_eq_p_term`), yields for every finite $N \in \mathbb{N}$:
   $$\mathrm{wallisRatio}(N) \;=\; 4 + \sum_{n=1}^{N} \mathrm{origTerm}(\lambda, n) \cdot \mathrm{cutoffFactor}(\lambda, N, n),$$
   where $\mathrm{wallisRatio}(N) = \frac{4(N+1)}{2N+1} W_N \to 2 \cdot \frac{\pi}{2} = \pi$ by Mathlib's Wallis product theorem (`tendsto_wallisRatio_pi`) and $\mathrm{cutoffFactor}(\lambda, N, n) = \prod_{j=N-n+1}^{N} \frac{j}{j - z_2(\lambda, n)}$ with $z_2(\lambda, n) = \frac{1 - 4\lambda(n+1)}{4(n+\lambda)}$.
2. **Algebraic Identity Continuation from $\lambda > 1/2$ to All $\lambda > 0$ (`finite_rosengren_identity`, line 1081):**
   At $\lambda \in (0, 1/2]$, node injectivity can degenerate ($a \le 0$), yet clearing the strictly positive denominators `(termCutoffDenPoly N n).eval lam > 0` turns the finite-$N$ identity into a polynomial equation $E_N(\lambda) = 0$ over $\mathbb{R}[X]$. Because $E_N(x) = 0$ on the infinite interval $(1/2, \infty)$ and any nonzero polynomial has only finitely many roots (`Polynomial.finite_setOfPred_isRoot`), $E_N = 0$ identically — extending the exact finite identity to **every $\lambda > 0$** without complex analytic continuation!
3. **Uniform $O(1/n^2)$ Tail Domination & $N \to \infty$ Limit (`sahaSinha_tsum_eq_pi`, line 1468):**
   Once $n > \frac{1}{4\lambda}$ and $n \ge K + 2$ ($K > \lambda$), $z_2(\lambda, n) \in [-\lambda, 0]$, so splitting the Pochhammer product at index $K$ proves $|\mathrm{origTerm}(\lambda, n)| \le \frac{C_\lambda}{n^2}$ (`abs_origTerm_le_const_div_sq`), establishing **absolute summability** (`sahaSinha_summable_abs`) and uniform cutoff domination $0 \le \mathrm{cutoffFactor}(\lambda, N, n) \le 1$. Passing $N \to \infty$ proves `4 + ∑' n, origTerm lam (n + 1) = Real.pi` (`sahaSinha_tsum_eq_pi`).
4. **Low-Energy Decoupling $\lambda \to \infty$ to Madhava–Leibniz (`sahaSinha_madhavaLeibniz_limit_bridge`, line 1633):**
   Sending the string-scale regulator $\lambda \to +\infty$, $(2n+1)^2 / (4(n+\lambda)) - n \to -n$, and `risingR (-n) (n - 1) = (-1)^(n - 1) * n!` (`risingR_neg_nat`) cancels the $\frac{1}{n!}$ prefactor identically, proving $\lim_{\lambda \to \infty} \mathrm{origTerm}(\lambda, n) = \frac{4(-1)^n}{2n+1}$ (`origTerm_tendsto_madhavaLeibniz`, live-verifiable in browser `kernel.wasm` in `2.32 s`) and recovering the classical 14th/17th-century Madhava–Leibniz series $4 \sum_{n=0}^N \frac{(-1)^n}{2n+1} \to \pi$.

### 4.2 Wall's Theorem, Polynomial Well-Distribution & Erdős–Turán Discrepancy ([BorelNormality.lean](../../PhysProof/NumberTheory/Pi/BorelNormality.lean), `PP-0162`–`PP-0163`)

Building on the ported Apache-2.0 Weyl equidistribution and Van der Corput differencing library (`PhysProof/ThirdParty/DeepMind/PaperLib/NumberTheory/Equidistribution/`), [BorelNormality.lean](../../PhysProof/NumberTheory/Pi/BorelNormality.lean) (`1,591` LOC, `23` public theorems) establishes the general analytic machinery of base-$b$ normality:

- **Exact Base-$b$ Cylinder Equivalence (`wordMatches_iff_fract_mem_Ico`, line 97):** A length-$k$ word $w \in \{0, \dots, b-1\}^k$ matches the base-$b$ digits of $\alpha$ starting at index $n$ (`baseDigit b α n = ⌊b · {b^n α}⌋₊`) if and only if $\{b^n \alpha\} \in \bigl[\frac{\mathrm{wordVal}(w)}{b^k}, \frac{\mathrm{wordVal}(w) + 1}{b^k}\bigr)$.
- **D. D. Wall's (1949) Equivalence Theorem (`isBorelNormal_iff_isEquidistributedModOne_pow`, line 367, `PP-0162`):** Using inner and outer $b$-adic interval sandwiching (`Sin` and `Sout` of mesh $M = b^k > 4/\varepsilon$) and half-open-vs-closed frequency squeezing (`isEquidistributedModOne_iff_Ico`), proves unconditionally for every $b \ge 2$ and $\alpha \in \mathbb{R}$:
  $$\mathrm{IsBorelNormal}(b, \alpha) \;\Longleftrightarrow\; \mathrm{IsEquidistributedModOne}\bigl(n \mapsto b^n \alpha\bigr),$$
  plus base-power descent **`isBorelNormal_of_pow`** ($\mathrm{IsBorelNormal}(b^m, \alpha) \implies \mathrm{IsBorelNormal}(b, \alpha)$ for all $b \ge 2, m \ge 1$).
- **Polynomial Well-Distribution of $\{P(n)\pi\}$ (`isWellDistributedModOne_intPoly_mul_pi`, line 587):** Combines `irrational_pi` with Weyl–Van der Corput polynomial differencing to prove that for **every** integer polynomial $P \in \mathbb{Z}[X]$ of degree $\ge 1$ ($n\pi, n^2\pi, (n^3 - 5n)\pi, \dots$), the sequence $\{P(n)\pi\}$ is not merely equidistributed, but **uniformly well-distributed** across shifted windows!
- **Fourier-Trapezoid Erdős–Turán Discrepancy (`intervalDiscrepancy_le_erdosTuran`, line 1403, `PP-0163`):** Formalizes continuous periodic trapezoid majorants/minorants `liftTrap c r δ : C(UnitAddCircle, ℂ)` with exact closed-form Fourier coefficients $\hat{f}(k) = e^{-2\pi i k c} \frac{\cos(2\pi k r) - \cos(2\pi k(r+\delta))}{2\pi^2 k^2 \delta}$, proving for all $0 \le a < b \le 1$, $0 < \delta \le 1/4$, and $K, N \ge 1$:
  $$D_N(s; [a,b]) \;\le\; 4\delta + \frac{4}{\pi^2 \delta K} + \frac{4}{\pi} \sum_{h=1}^{K} \frac{1}{h} \left| \frac{1}{N} \sum_{n=0}^{N-1} e^{2\pi i h s_n} \right|.$$

### 4.3 Base-16 BBP Identity & Bailey–Crandall Hypothesis A Reduction ([BaileyCrandall.lean](../../PhysProof/NumberTheory/Pi/BaileyCrandall.lean), `PP-0164`–`PP-0165`)

[BaileyCrandall.lean](../../PhysProof/NumberTheory/Pi/BaileyCrandall.lean) (`631` LOC, `17` public theorems) bridges the 1995 **Bailey–Borwein–Plouffe (BBP)** formula directly to base-16 and base-2 Borel normality of $\pi$:

1. **Exact Base-16 BBP Identity (`bbp_pi_identity`, line 206, `PP-0164`):** Differentiates `bbpAntideriv(t) = 2 log(2 - t^2) - 2 log(t^2 - 2t + 2) + 4 arctan(t - 1)` on $[0, 1]$ (`hasDerivAt_bbpAntideriv`) to evaluate $\int_0^1 \frac{16(4 - 2t^3 - t^4 - t^5)}{16 - t^8}\,dt = \pi$, and exchanges summation and integration via geometric $8(1/16)^k$ Lebesgue dominated convergence (`hasSum_bbp_pi`):
   $$\pi \;=\; \sum_{k=0}^{\infty} 16^{-k} \left(\frac{4}{8k+1} - \frac{2}{8k+4} - \frac{1}{8k+5} - \frac{1}{8k+6}\right).$$
2. **Bailey–Crandall (2001) Chaotic Recurrence & Base-16/Base-2 Normality Descent (`PP-0165`):** Defines the deterministic 1D rational-perturbation orbit (`baileyCrandallOrbit`):
   $$x_0 = 0, \qquad x_n = \left\{16 x_{n-1} + R(n)\right\}, \qquad R(n) = \frac{120 n^2 - 89 n + 16}{512 n^4 - 1024 n^3 + 712 n^2 - 206 n + 21}.$$
   Proving $R(k+1) = \mathrm{bbpTerm}(k)$ (`baileyCrandallR_succ_eq_bbpTerm`, Wasm-verified in `2.51 s`), $x_n = \bigl\{\sum_{k=0}^{n-1} 16^{n-1-k} R(k+1)\bigr\}$ (`baileyCrandallOrbit_eq_fract_partialSum`, Wasm-verified in `1.86 s`), $16^n \pi = \sum_{k=0}^n 16^{n-k} R(k+1) + \mathrm{tail}(n+1)$ (`pow_sixteen_mul_pi_eq`), and $O(h/N)$ Weyl-sum transfer (`baileyCrandall_weyl_sum_diff_le`) yields the unconditional equivalence `baileyCrandall_equidistributed_iff_borelNormal_16` and base-2 descent (`baileyCrandall_equidistributed_implies_borelNormal_2`, line 623, `PP-0165`):
   $$\mathrm{IsEquidistributedModOne}(\mathrm{baileyCrandallOrbit}) \;\Longleftrightarrow\; \mathrm{IsBorelNormal}(16, \pi) \;\Longrightarrow\; \mathrm{IsBorelNormal}(2, \pi).$$

### 4.4 Pyateckii-Shapiro Hot-Spot Equivalence & Generalized BBP Polylogarithm Family (`log 2` & `π²`, [HotSpotPolylog.lean](../../PhysProof/NumberTheory/Pi/HotSpotPolylog.lean), `PP-0175`–`PP-0179`)

Phase 2 expanded the analytic BBP foundation in [HotSpotPolylog.lean](../../PhysProof/NumberTheory/Pi/HotSpotPolylog.lean) (`2,956` LOC, `8` public definitions, `33` public theorems, `56` private lemmas, `3/3` blind `/lean-audit` PASS) along two classical directions of Bailey & Crandall (2001, 2002):

1. **Pyateckii-Shapiro's (1951) Hot-Spot Lemma (`isBorelNormal_iff_exists_boundedCylinderDensity`, lines 21–845):**
   To prove $\alpha \in \mathbb{R}$ is Borel normal in base $b \ge 2$, must one establish exact asymptotic frequency $b^{-k}$ (`C = 1`) directly? Pyateckii-Shapiro discovered that **merely excluding infinitely sharp concentration ("hot spots") suffices** — if *some* arbitrarily large constant $C > 0$ (say $C = 10^9$) uniformly bounds the `limsup` density of every $b$-adic cylinder (or interval), ergodicity of $\times b \bmod 1$ automatically upgrades $C$ all the way down to $1$!
   ```lean
   def HasBoundedCylinderDensity (b : ℕ) (α : ℝ) (C : ℝ) : Prop :=
     ∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → Fin b),
       Filter.limsup (fun N : ℕ => (wordCount b α w N : ℝ) / (N : ℝ)) Filter.atTop ≤
         C / (b : ℝ) ^ k

   theorem isBorelNormal_iff_exists_boundedCylinderDensity (b : ℕ) (hb : 2 ≤ b) (α : ℝ) :
       IsBorelNormal b α ↔ ∃ C : ℝ, 0 < C ∧ HasBoundedCylinderDensity b α C
   ```
   - **Immunity to `Filter.limsup` Degeneracy:** Every empirical ratio $\mathrm{wordCount} / N$ and interval count lies in $[0, 1]$, discharging both `IsBoundedUnder (· ≤ ·)` and `IsCoboundedUnder (· ≤ ·)` along `Filter.atTop` so `csInf`/`csSup` never hit junk-value defaults.
   - **Finitary $L^2$-Orthogonality Proof:** Proves exact cylinder-vs-interval equivalence `hasBoundedCylinderDensity_iff_hasBoundedIntervalDensity` (preserving the *same* $C \ge 0$), and bounds the ergodic exponential sum $Q_R(x) = \sum_{r=0}^{R-1} e^{2\pi i h b^r x}$ in $L^2([0, 1))$ via Lebesgue measure domination: $\limsup_{N \to \infty} |W_N(h)|^2 \le \frac{1}{R^2} \cdot C \int_0^1 |Q_R(x)|^2\,dx = \frac{C}{R} \to 0$ as $R \to \infty$!
2. **Generalized BBP Polylogarithm Orbits for $\log 2$ (Base 2) and $\pi^2$ (Base 16 & Base 2):**
   - **Base-2 $\log 2$ BBP System (lines 849–1275):** Proves `bbp_log_two_identity` ($\log 2 = \sum_{k=0}^\infty \frac{1}{(k+1) 2^{k+1}}$), defines `logTwoOrbit` ($x_0 = 0,\; x_{n+1} = \{2 x_n + \frac{1}{n+1}\}$) with strict harmonic tail `0 < logTwoTail n < 1 / (n + 1)` and $O((\log N)/N)$ Weyl transfer (`logTwoOrbit_weyl_sum_diff_le`), proves `logTwoOrbit_equidistributed_iff_borelNormal_2`, establishes **unconditional irrationality `irrational_log_two`** via Mathlib's `LindemannWeierstrass.exp_polynomial_approx` ($e^{\log 2} = 2 \in \overline{\mathbb{Q}}$), and deduces unconditional finite-attractor exclusion **`logTwoOrbit_not_tendsto_finite_set`**.
   - **Base-16 Dilogarithm $\pi^2$ BBP System (lines 1277–2402):** Evaluates the complex dilogarithm combination $32 \operatorname{Re}\bigl(\operatorname{Li}_2(\tfrac{1+i}{2})\bigr) - 8 \operatorname{Li}_2(\tfrac{1}{2}) = \pi^2$ to prove the 7-term base-16 BBP identity **`bbp_pi_sq_identity`** (numerically checked to `2.80e-58`):
     $$\pi^2 \;=\; \sum_{k=0}^{\infty} 16^{-k} \left(\frac{16}{(8k+1)^2} - \frac{16}{(8k+2)^2} - \frac{8}{(8k+3)^2} - \frac{16}{(8k+4)^2} - \frac{4}{(8k+5)^2} - \frac{4}{(8k+6)^2} + \frac{2}{(8k+7)^2}\right).$$
     Defines `piSqOrbit` ($x_{n+1} = \{16 x_n + \mathrm{piSqBbpTerm}(n)\}$), proves `|piSqTail n| ≤ 11 / (40 * (n + 1)^2)` (`abs_piSqTail_le`) and Weyl transfer `≤ 11 * π * h / (20 * N)` (`piSqOrbit_weyl_sum_diff_le`), and establishes **`piSqOrbit_equidistributed_iff_borelNormal_16`** and **`piSqOrbit_equidistributed_implies_borelNormal_2`**.

---

## Part V — Rung 3: $10^8$-Step Colab Falsifications & Lean 4 Obstruction Cartography

To probe why Bailey–Crandall Hypothesis A resists proof, Rung 3 deployed a **closed-loop numerical falsifier** on Google Colab High-RAM (80-bit extended-precision C+OpenMP backed by a $10^8$-hex-digit Chudnovsky+BBP-verified oracle). Every falsified heuristic immediately redirected our Lean 4 formalization in [HypothesisABarrier.lean](../../PhysProof/NumberTheory/Pi/HypothesisABarrier.lean) (`1,852` LOC, `29` public theorems, `PP-0169`):

### 5.1 Five $10^8$-Step Colab Falsifications (`COLAB-FALS-01` – `COLAB-FALS-05`) Paired With Surviving Lean 4 Theorems

| Falsification ID | Candidate Heuristic Tested to $N = 10^8$ | Exact Empirical Failure / Counterexample | Surviving Pure-Kernel Lean 4 Theorem(s) in [HypothesisABarrier.lean](../../PhysProof/NumberTheory/Pi/HypothesisABarrier.lean) |
| :---: | :--- | :--- | :--- |
| **`COLAB-FALS-01`** | Direct IEEE-754 `float64` iteration of $x_n = \{16 x_{n-1} + R(n)\}$ tracks the true Bailey–Crandall orbit of $\pi$. | **Collapses at step $n = 14$** (`abs_err = 0.13495`; already `8.43e-3` at $n = 13$). Each $\times 16$ step amplifies rounding error by $4$ bits ($\lambda = \ln 16$), exhausting all $53$ mantissa bits in $\lfloor 53/4 \rfloor = 13$ steps. | `baileyCrandallOrbit_add_bbpTail_sub_pow_pi_int` & `distInt_baileyCrandallOrbit_sub_pow_pi_eq` (exact identity $x_{n+1} = \{\{16^n \pi\} - \mathrm{bbpTail}(n+1)\}$; drives BBP re-anchoring in `#lab/pi` `ui.wasm`). |
| **`COLAB-FALS-02`** | Uncorrected block extraction $\lfloor 16^k x_n \rfloor = \lfloor 16^k \{16^{n-1}\pi\} \rfloor$ holds for multi-hex blocks $k \ge 2$. | **Fails immediately at $n = 1$ for $k = 2$** (`0x22` vs `0x24`). Across $10^8$ steps: $k=1$: `0` carry collisions (`min u/tail = 17.143`); $k=2$: `1`; $k=3$: `19`; $k=4$: `64`; `0` mod-1 wraparounds. Meanwhile $64 n^2 \cdot \mathrm{tail}(n)$ rises monotonically from `0.528596` ($n=1$) to `0.99999999125` ($n = 10^8 - 1$) with `0` violations! | `bbpTail_pos`, **`bbpTail_lt_sharp`** ($\mathrm{bbpTail}(n) < \frac{1}{64 n^2}$ for $n \ge 1$), **`bbpTail_asymptotic_exact`** ($\lim_{n \to \infty} 64 n^2 \, \mathrm{bbpTail}(n) = 1$), and `abs_baileyCrandallOrbit_sub_fract_dichotomy`. |
| **`COLAB-FALS-03`** | Weyl averages $|S_h(x, N)|$ decay at quasi-periodic Diophantine rate $O((\log N)/N)$ or super-CLT $O(N^{-3/4})$. | **Falsified by a $2{,}825\times$ gap at $N = 10^8$:** $|S_1(x)| = 5.932 \times 10^{-5}$ vs $|S_1(n\pi)| = 2.100 \times 10^{-8}$. Across $h = 1..64$, mean $\sqrt{N}|S_h(x)| = 0.8562$ (Rayleigh $\sqrt{\pi}/2 = 0.8862$), max `2.168` ($h = 45$). Transfer diff holds at ratio `0.37626` to $\frac{\pi h}{16 N}$ (`3.658e-8` at $10^8$). | **`norm_weylAvg_baileyCrandall_sub_pow_pi_le`**: proves the sharp Weyl-sum transfer bound $\bigl|W_N(h, x) - W_N(h, 16^{n-1}\pi)\bigr| \le \frac{\pi h}{16 N}$ (`sum_inv_sq_Icc_le_two`). |
| **`COLAB-FALS-04`** | Uniform repulsion $\mathrm{distInt}(x_n) \ge \frac{1}{16n}$ and $\mathrm{distInt}(15 x_n) \ge \frac{1}{n}$ separates $x_n$ from $0$ and $\times 16$ fixed points $\{j/15\}$. | **$x_1 = R(1) \bmod 1 = 2/15$ is an EXACT $\times 16$ fixed point** ($\mathrm{distInt}(15 x_1) = 0$, plus `27` further violations); at $n = 20{,}175$, $x_n = 0.99999781$ gives $\mathrm{distInt}(x_n) = 2.189 \times 10^{-6}$ ($n \cdot \mathrm{dist} = 0.04417$). | **`baileyCrandallOrbit_not_tendsto_finite_set`** (Wasm-verified companion `baileyCrandallR_den_odd` + `irrational_pi` + $\times 16$ cluster expansion), `baileyCrandallOrbit_not_eventually_periodic`, `baileyCrandallOrbit_infinite_range`, and `baileyCrandallHypothesisA_iff_equidistributed`. |
| **`COLAB-FALS-05`** | $x_n$ is Petersen well-distributed ($\sup_m D_{L,m} \to 0$) and lag-$k$ Van der Corput differencing drops exponential degree. | **Maximal window discrepancy `0.5000` persists at $L = 24$** (pos `6,127,304`; `0.2422` at $L = 128$ vs `0.0156` for $\{n\pi\}$; hex runs `555555` at `139,317`, `000000` at `15,303,814`); all 16 lag correlations stay $O(N^{-1/2})$ ($\sqrt{N}|C_{10}| = 1.554$). | **`not_isWellDistributedModOne_pow_mul`** ($\forall b \in \mathbb{N}, \forall \alpha \in \mathbb{R}$, Wasm-verified in `3.32 s`) and **`not_isWellDistributedModOne_baileyCrandall`**: exponential $\times b$ orbits are **never** well-distributed! |

### 5.2 Multi-Decade Colab Convergence Telemetry ($N = 10^2 \to 10^8$)

The empirical divergence between linear Diophantine rotation $\{n\pi\}$ (governed by $\mu(\pi) = 2$, $O(1/N)$ Weyl decay) and chaotic base-16 multiplication $\{16^{n-1}\pi\}$ / `baileyCrandallOrbit` (governed by Lyapunov exponent $\ln 16$, $O(1/\sqrt{N})$ diffusive Rayleigh scaling) spans three full orders of magnitude by $N = 10^8$:

| Prefix Horizon $N$ | Bailey–Crandall Weyl $|S_1(x, N)|$ | Linear Rotation Weyl $|S_1(n\pi, N)|$ | Empirical 4,096-Bin CDF Discrepancy $D_N(x)$ | Max $h \le 64$ Weyl Transfer Diff | Hot-Spot 1-Hex Max Ratio ($16 \cdot \max_d f_d$) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `100` | `9.6222e-2` | `1.1149e-2` | `1.0913e-1` | `3.6556e-2` | `1.7600` |
| `1,000` | `4.2667e-2` | `2.2262e-3` | `3.6121e-2` | `3.6584e-3` | `1.2960` |
| `10,000` | `9.0079e-3` | `5.3161e-5` | `6.9027e-3` | `3.6585e-4` | `1.0784` |
| `100,000` | `2.9477e-3` | `1.7206e-5` | `3.2046e-3` | `3.6585e-5` | `1.0168` |
| `1,000,000` | `2.8509e-4` | `2.0586e-6` | `6.6011e-4` | `3.6585e-6` | `1.0053` |
| `10,000,000` | `2.5173e-4` | `2.3092e-7` | `2.9680e-4` | `3.6585e-7` | `1.0016` |
| **`100,000,000`** | **`5.9320e-5`** | **`2.0996e-8`** | **`8.1616e-5`** | **`3.6585e-8`** | **`1.0009`** |

### 5.3 The Formal Counter-Barrier Theorem: Why $O(1/n^2)$ Tail Decay + Irrationality + Finite-Attractor Exclusion Cannot Prove Hypothesis A (`PP-0169`)

After proving that $\pi$'s Bailey–Crandall orbit:
1. is driven by an irrational constant (`irrational_pi`),
2. has strictly positive kicks $0 < R(n) = O(1/n^2)$ with torus tail $\mathrm{distInt}(x_{n+1} - 16^n \pi) < \frac{1}{64(n+1)^2}$, and
3. never converges to any finite attractor $F \subset \mathbb{R}/\mathbb{Z}$ (`baileyCrandallOrbit_not_tendsto_finite_set`),

a natural question arises: **Could those three properties alone force equidistribution of $y_{n+1} = \{16 y_n + \rho(n+1)\}$?**

In [HypothesisABarrier.lean](../../PhysProof/NumberTheory/Pi/HypothesisABarrier.lean#L56-L68) and lines 1489–1850 (`PP-0169`, browser Wasm closure `pi_bc_decay_barrier` verified in `4.09 s`), we prove **UNCONDITIONALLY NO** by constructing an explicit counter-barrier system $(\alpha_{\mathrm{barrier}}, \rho_{\mathrm{barrier}}, y_{\mathrm{barrier}})$:
$$\rho_{\mathrm{barrier}}(n) = \frac{1}{16^{n^2 + 2}} \quad (n \ge 1), \qquad \alpha_{\mathrm{barrier}} = \sum_{k=0}^{\infty} \frac{\rho_{\mathrm{barrier}}(k+1)}{16^k} = \sum_{k=0}^{\infty} \frac{1}{16^{k^2 + 3k + 3}}, \qquad y_{n+1} = \bigl\{16 y_n + \rho_{\mathrm{barrier}}(n+1)\bigr\}.$$

`decay_and_irrationality_insufficient_for_hypothesisA` (lines 1831–1850) proves all seven clauses simultaneously:
```lean
theorem decay_and_irrationality_insufficient_for_hypothesisA :
    ∃ (α : ℝ) (ρ y : ℕ → ℝ),
      Irrational α ∧
      y 0 = 0 ∧
      (∀ n, y (n + 1) = Int.fract (16 * y n + ρ (n + 1))) ∧
      (∀ n, 1 ≤ n → 0 < ρ n ∧ ρ n < baileyCrandallR n) ∧
      (∀ n, Real.distInt (y (n + 1) - (16 : ℝ) ^ n * α) <
        1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2)) ∧
      (∀ (F : Finset ℝ) (hF : F.Nonempty),
        ¬ Filter.Tendsto (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (y n - c))
            Filter.atTop (nhds 0)) ∧
      ¬ Real.IsEquidistributedModOne y
```

- **Why $\alpha_{\mathrm{barrier}}$ is irrational (`irrational_barrierAlpha`):** Multiplying $\alpha_{\mathrm{barrier}} = p/q$ by $M = q \cdot 16^{q^2 + 3q + 3}$ splits $M \alpha_{\mathrm{barrier}}$ into an exact integer plus a positive tail $0 < T \le \frac{16 q / 15}{16^{2q + 4}} < 1$, impossible for an integer $T \in \mathbb{Z}$.
- **Why $y_n$ never approaches any finite set (`barrierOrbit_not_tendsto_finite_set`):** Because $\mathrm{distInt}(y_{n+1} - 16^n \alpha_{\mathrm{barrier}}) < \frac{1}{64(n+1)^2} \to 0$ and $\alpha_{\mathrm{barrier}} \notin \mathbb{Q}$, any finite attractor $F$ would pull back to a non-empty $\times 16$-invariant cluster subset $L \subseteq F$, forcing $16^{N_0 + j}\alpha_{\mathrm{barrier}} - 16^{N_0 + i}\alpha_{\mathrm{barrier}} \in \mathbb{Z}$ for some $i < j$ by pigeonhole on $L$ and contradicting $\alpha_{\mathrm{barrier}} \notin \mathbb{Q}$!
- **Why equidistribution STILL fails (`barrierOrbit_le_inv_fifteen` & `not_isEquidistributedModOne_barrierOrbit`):** Because the exponents $e_k = k^2 + 3k + 3$ grow quadratically, every past term with $e_k \le n$ shifts out as an exact integer under $16^n$, while the remaining terms $e_k > n$ sum to at most $\sum_{m=0}^\infty 16^{-(m+1)} = \frac{1}{15}$! Thus **$y_n \in [0, \frac{1}{15}]$ for every $n \in \mathbb{N}$** — the orbit *never once visits* $[1/2, 1]$!

> [!TIP]
> **The Exact Mathematical Wall Pinpointed by `PP-0169`**
> `decay_and_irrationality_insufficient_for_hypothesisA` proves that **soft qualitative and decay arguments cannot prove Borel normality of $\pi$**: any perturbation proof of Bailey–Crandall Hypothesis A must use a property that *separates* the slow rational polynomial kick $R(n) \asymp \frac{15}{64 n^2}$ from lacunary kicks $\rho(n) < R(n)$ — specifically controlling how dense rational denominators $(8k+1)(2k+1)(8k+5)(4k+3)$ inject carry bits across base-16 shifts before gaps can open.

### 5.4 Strengthened Hot-Spot Blowup & Integer-Polynomial Shift Exclusion ([HotSpotPolylog.lean](../../PhysProof/NumberTheory/Pi/HotSpotPolylog.lean), `PP-0180`–`PP-0181`)

Phase 2 pushed Rung 3's obstruction cartography two steps deeper in [HotSpotPolylog.lean](../../PhysProof/NumberTheory/Pi/HotSpotPolylog.lean#L2404-L2920):

1. **Even Pyateckii-Shapiro's Hot-Spot Relaxation ($C \gg 1$) Fails on `barrierAlpha` (`decay_and_irrationality_insufficient_for_hotSpot`, lines 2539–2690):**
   Since Pyateckii-Shapiro's Hot-Spot Lemma (§4.4) relaxes exact equidistribution ($C = 1$) to *any* finite upper multiplier $C > 0$, one might hope that $O(1/n^2)$ kick decay + irrationality at least bounds cylinder `limsup` density by *some* giant constant $C$. We prove unconditionally that it does **not**:
   - **`barrierAlpha_allZero_density_tendsto_one` (line 2539):** For *every* block length $k \in \mathbb{N}$, the asymptotic frequency of the all-zero hex word $0^k \in \{0, \dots, 15\}^k$ in `barrierAlpha` converges to **$1$** (not $16^{-k}$!), because quadratic spacing $e_m = m^2 + 3m + 3$ leaves $O(\sqrt{N})$ contaminated windows out of $N$.
   - **`barrierAlpha_cylinderDensity_blowup` & `barrierAlpha_fails_hotSpot` (lines 2634–2670):** Consequently, for every real threshold $M > 0$, choosing $k$ with $16^k \ge M$ exhibits a length-$k$ word whose `limsup` density is $\ge 1 \ge M / 16^k$, refuting `HasBoundedCylinderDensity 16 barrierAlpha C` for **every $C > 0$** (`decay_and_irrationality_insufficient_for_hotSpot`).
2. **Unconditional Polynomial-Shift & Periodic-Perturbation Attractor Exclusion (lines 2404 & 2724–2920):**
   Could linear combinations of shifted Bailey–Crandall iterates $\sum_{j=0}^{\deg P} P_j x_{n+j}$ lock onto a hidden periodic or rational geometric shadow orbit? Because Mathlib `v4.36.0` does not yet formalize Lindemann transcendence of $\pi$ (`Transcendental ℤ Real.pi`), we prove an **unconditional theorem** from `irrational_pi` and the $O(1/n^2)$ tracking bound `baileyCrandall_distInt_le`, with no use of transcendence:
   ```lean
   theorem baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set
       (P Q : Polynomial ℤ) (hP : P.eval 16 ≠ 0) {q : ℕ} (hq : 1 ≤ q)
       (F : Finset ℝ) (hF : F.Nonempty) :
       ¬ Tendsto
           (fun n : ℕ =>
             F.inf' hF fun c =>
               Real.distInt
                 (polyShiftOrbit P baileyCrandallOrbit n +
                   ((Q.eval ((16 : ℤ) ^ n) : ℤ) : ℝ) / (q : ℝ) - c))
           atTop (nhds 0)
   ```
   Notice that the condition $P(16) \neq 0$ is **sharp**: at $P(X) = X - 16$, $x_{n+1} - 16 x_n \equiv R(n+1) \to 0 \pmod 1$! As immediate corollaries, `baileyCrandallOrbit` cannot shadow any eventually periodic mod-1 sequence up to any finite offset set $F$ (`baileyCrandallOrbit_sub_eventually_periodic_not_tendsto_finite_set`, line 2849), nor any rational geometric orbit $16^n r$ for $r \in \mathbb{Q}$ (`baileyCrandallOrbit_sub_pow_rat_not_tendsto_finite_set`, line 2901).

---

## Part VI — Live Bare-Metal Wasm Observatory (`#lab/pi`) & Independent Browser `kernel.wasm` Closures

Everything proved and measured in this campaign is interactive and independently auditable in the browser at [**`https://physproof.thisness.us/#lab/pi`**](https://physproof.thisness.us/#lab/pi) (powered by [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live) with **`+0 B` cold-boot overhead** on `/`, strict CSP `script-src 'self' 'wasm-unsafe-eval'`, and an append-only `/lab-pi.json` research notebook):

1. **Bare-Metal `#![no_std]` Rust Wasm Spigot, Chaotic Attractor & Counter-Barrier Visualizer (`public/ui.wasm`, `11,660 B < 12 KiB` raw):**
   - **Live BBP Base-16 / Base-2 Spigot:** Computes isolated 8-hex-digit blocks of $\pi$ at arbitrary depth $d$ directly on the visitor's CPU via modular exponentiation $16^{d-k} \bmod (8k+j)$, cross-verified bit-for-bit (`32/32` bits) against our 10M Chudnovsky corpus from $d = 0$ (`243F6A88` in `0.09 ms`) through $d = 1{,}000{,}000$ (`6C65E52C`) and $d = 8{,}300{,}000$ (`10146C56`, decimal digit `~9,994,196`).
   - **Dual-Mode Bailey–Crandall Attractor Explorer:** Runs **Exact BBP-Anchored Mode** side-by-side against **Free-Running `f64` Shadow Mode**, letting visitors watch `COLAB-FALS-01` unfold visually at step $n = 14$ while comparing the $O(1/\sqrt{N})$ chaotic Weyl spiral of $\{16^n \pi\}$ against the $O(1/N)$ quasi-periodic cancellation of $\{n\pi\}$ ($49\times$ discrepancy separation already at $N = 1{,}024$).
   - **Side-by-Side Counter-Barrier Visualizer (`pi_counter_barrier_run` — $\pi$ vs. `barrierAlpha`):** Executes the exact Lean-proved `HypothesisABarrier.barrierOrbit` ($\rho(n) = 16^{-(n^2+2)}$) alongside `baileyCrandallOrbit` (real $\pi$), letting visitors watch `barrierOrbit`'s 16-bin histogram collapse (`14` empty hex bins, isolated quadratic spikes $m = k^2 + 3k + 3$ reaching $1/16$), stalled Weyl spiral (`|W_1(512)| = 0.9969` vs. `0.0493` for $\pi$), and Pyateckii-Shapiro $k=1/k=2$ Hot-Spot blowup (`15.3×` / `234×` at $N = 512$) in real time, backed by a dedicated 14-Gate verified `dossier-numbertheory.json` shard.
2. **One-Click In-Browser Independent Rust Kernel Verification (`15` Browser Closures + `118,315`-Decl Native Audit in `nanoda_lib 0.4.33`):**
   Every sub-12-MiB theorem closure below (`15` browser closures across The $\pi$ Lab, bringing the observatory to `79` browser closures total) was exported from Lean `v4.36.0` via `lean4export 3.1.0`, audited by `guards.ndjson_pin` (`policy_ok = True`, `0` `unsafe`, `0` `partial`, standard axioms `[Classical.choice, Quot.sound, propext]` only), and runs live inside a browser Web Worker executing unmodified upstream Rust **`nanoda_lib 0.4.33`**:

| Closure Key (`#verify` / `#lab/pi`) | Phase / Rung | Verified Lean 4 Declaration | Decls Checked | `.ndjson.gz` Size | Raw NDJSON Size | `kernel.wasm` Time |
| :--- | :---: | :--- | ---: | ---: | ---: | ---: |
| `pi_wall_normality` | Rung 1A | `PhysProof.NumberTheory.Pi.isBorelNormal_iff_isEquidistributedModOne_pow` | `15,336` | `9.70 MiB` (`10,170,112 B`) | `61,577,325 B` | `3.33 s` |
| `pi_bc_r_eq_bbp` | Rung 1A | `PhysProof.NumberTheory.Pi.baileyCrandallR_succ_eq_bbpTerm` | `12,099` | `7.26 MiB` (`7,611,537 B`) | `46,186,016 B` | `2.51 s` |
| `pi_bc_orbit_partial` | Rung 1A | `PhysProof.NumberTheory.Pi.baileyCrandallOrbit_eq_fract_partialSum` | `8,368` | `4.99 MiB` (`5,235,516 B`) | `31,823,473 B` | `1.86 s` |
| `pi_saha_ml_term_limit` | Rung 1B | `PhysProof.NumberTheory.Pi.origTerm_tendsto_madhavaLeibniz` | `10,817` | `6.51 MiB` (`6,824,508 B`) | `41,393,824 B` | `2.32 s` |
| `pi_tmd_defeat` | Rung 1B | `PhysProof.NumberTheory.Pi.tableMakersDilemma_defeat` | `17,775` | `11.77 MiB` (`12,339,973 B`) | `74,953,004 B` | `5.01 s` |
| `pi_exists_incompressible` | Rung 1B | `PhysProof.NumberTheory.Pi.exists_incompressible_string` | `5,881` | `3.55 MiB` (`3,717,863 B`) | `22,556,930 B` | `1.08 s` |
| `pi_bc_den_odd` | Rung 3 | `PhysProof.NumberTheory.Pi.HypothesisABarrier.baileyCrandallR_den_odd` | `8,711` | `5.28 MiB` (`5,531,317 B`) | `33,621,421 B` | `1.93 s` |
| `pi_not_well_dist_pow_mul` | Rung 3 | `PhysProof.NumberTheory.Pi.HypothesisABarrier.not_isWellDistributedModOne_pow_mul` | `13,425` | `8.16 MiB` (`8,554,011 B`) | `51,762,849 B` | `3.32 s` |
| `pi_bc_decay_barrier` | Rung 3 | `PhysProof.NumberTheory.Pi.HypothesisABarrier.decay_and_irrationality_insufficient_for_hypothesisA` | `17,287` | `11.52 MiB` (`12,075,356 B`) | `73,378,912 B` | `4.09 s` |
| `pi_stoneham_irrational` | Phase 2A | `PhysProof.NumberTheory.Pi.irrational_stoneham` | `15,701` | `9.34 MiB` (`9,797,546 B`) | `63,016,941 B` | `3.30 s` |
| `pi_stoneham_computable` | Phase 2A | `PhysProof.NumberTheory.Pi.stoneham_two_three_binarySeq_computable` | `16,416` | `10.09 MiB` (`10,580,614 B`) | `68,055,051 B` | `3.62 s` |
| `pi_hotspot_cyl_iff_int` | Phase 2B | `PhysProof.NumberTheory.Pi.hasBoundedCylinderDensity_iff_hasBoundedIntervalDensity` | `13,064` | `7.72 MiB` (`8,090,554 B`) | `52,065,304 B` | `2.94 s` |
| `pi_log2_tail_bound` | Phase 2B | `PhysProof.NumberTheory.Pi.logTwoTail_lt` | `15,611` | `9.18 MiB` (`9,630,199 B`) | `61,965,444 B` | `3.41 s` |
| `pi_pisq_tail_bound` | Phase 2B | `PhysProof.NumberTheory.Pi.abs_piSqTail_le` | `15,709` | `9.35 MiB` (`9,808,193 B`) | `63,133,843 B` | `3.34 s` |
| `pi_barrier_cyl_blowup` | Phase 2B | `PhysProof.NumberTheory.Pi.barrierAlpha_cylinderDensity_blowup` | `17,302` | `10.48 MiB` (`10,993,929 B`) | `70,825,696 B` | `3.71 s` |
| *Native CLI Certificate* | Rung 2 | `OAI.PiExponent.main` & `OAI.PiExponent.flint_hills_summable` | **`118,315`** | `193.05 MiB` (`202,423,054 B`) | `1,276,427,577 B` | **`104.07 s` (Native Rust)** |

*(Measure-theory-heavy closures exceeding the 20 MiB browser-tab download cap — such as `bbp_pi_identity` at `43,104` decls, `baileyCrandall_equidistributed_implies_borelNormal_2` at `47,310` decls, `pi_algorithmic_randomness_duality` at `45,090` decls, and the `193.05 MiB` Rung 2 `OAI` closure — are honestly badged without oversize browser downloads and verified via Colab `RootGates.lean` + native `nanoda_lib 0.4.33`.)*

---

## Part VII — Reproducibility, Licensing Isolation & Primary References

### 7.1 Targeted & Full-Gate Verification Commands

```bash
# Fetch precompiled Mathlib v4.36.0 caches
lake exe cache get

# Build the vendored 869-file Apache-2.0 OAI PiExponent library & run standalone leanchecker
lake build OAI.NumberTheory.PiExponent.Main
lake env leanchecker OAI.NumberTheory.PiExponent.Main

# Build all 8 CC0-1.0 PhysProof.NumberTheory.Pi modules
lake build PhysProof.NumberTheory.Pi.BorelNormality
lake build PhysProof.NumberTheory.Pi.BaileyCrandall
lake build PhysProof.NumberTheory.Pi.SahaSinhaSeries
lake build PhysProof.NumberTheory.Pi.DigitDecidability
lake build PhysProof.NumberTheory.Pi.HypothesisABarrier
lake build PhysProof.NumberTheory.Pi.PiExponentBridge
lake build PhysProof.NumberTheory.Pi.NormalWitness
lake build PhysProof.NumberTheory.Pi.HotSpotPolylog

# Verify permanent tags, headline scope ledger, omnibus, pure-kernel closures, 8 root linters, and 0-sorry vendor gates
lake build PhysProof.Validation.TagRegistry
lake build PhysProof.Validation.HeadlineScopeLedger
lake build PhysProof.Validation.Omnibus
lake build PhysProof.Validation.RootGates
```

### 7.2 Licensing & Trust-Surface Isolation

- **Public-Domain Layer-6 Formalization (`CC0-1.0`):** All modules under [`PhysProof/NumberTheory/Pi/`](../../PhysProof/NumberTheory/Pi/) are original clean-room works dedicated to the public domain under [LICENSE](../../LICENSE) (`CC0 1.0 Universal`).
- **Third-Party Apache-2.0 Isolation:** [`vendor/openai-pi-exponent/`](../../vendor/openai-pi-exponent/) (`869` files + `LICENSE`, Copyright 2026 OpenAI, adapted from [`https://github.com/openai/math`](https://github.com/openai/math) commit `0a7d702ba75db81ba09de7600adeefcd637588c1`) and [`PhysProof/ThirdParty/DeepMind/PaperLib/NumberTheory/Equidistribution/`](../../PhysProof/ThirdParty/DeepMind/PaperLib/NumberTheory/Equidistribution/) (Copyright 2026 Google LLC, adapted from `google-deepmind/formal-papers` commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`) retain their full Apache-2.0 notices and are enumerated in [NOTICE.md](../../NOTICE.md) and [LICENSES/third-party-manifest.json](../../LICENSES/third-party-manifest.json), verified at `0` violations by `check_lean_hygiene.py --vendor-audit`.

### 7.3 Primary References & Connected Dossiers

1. **É. Borel (1909),** *"Les probabilités dénombrables et leurs applications arithmétiques,"* Rend. Circ. Mat. Palermo **27**, 247–271.
2. **H. Weyl (1916),** *"Über die Gleichverteilung von Zahlen mod. Eins,"* Math. Ann. **77**, 313–352.
3. **D. D. Wall (1949),** *"Normal Numbers,"* Ph.D. Thesis, University of California, Berkeley.
4. **P. Erdős & P. Turán (1948),** *"On a problem in the theory of uniform distribution. I, II,"* Indag. Math. **10**, 370–378, 406–413.
5. **I. I. Pyateckii-Shapiro (1951),** *"On the distribution of the fractional parts of the exponential function,"* Izv. Akad. Nauk SSSR Ser. Mat. **15**, 47–52.
6. **P. Martin-Löf (1966),** *"The definition of random sequences,"* Inform. and Control **9**(6), 602–619.
7. **R. G. Stoneham (1973),** *"On absolute $(j, \varepsilon)$-normality in the rational fractions with applications to normal numbers,"* Acta Arith. **22**, 277–286.
8. **D. H. Bailey, P. B. Borwein & S. Plouffe (1997),** *"On the rapid computation of various polylogarithmic constants,"* Math. Comp. **66**(218), 903–913.
9. **D. H. Bailey & R. E. Crandall (2001),** *"On the random character of fundamental constant expansions,"* Exp. Math. **10**(2), 175–190.
10. **D. H. Bailey & R. E. Crandall (2002),** *"Random generators and normal numbers,"* Exp. Math. **11**(4), 527–546.
11. **M. A. Alekseyev (2011),** *"On convergence of the Flint Hills series,"* `arXiv:1104.5100`.
12. **D. Zeilberger & W. Zudilin (2020),** *"The irrationality measure of $\pi$ is at most $7.103205334137\dots$,"* Moscow J. Comb. Number Theory **9**(4), 407–419 (`arXiv:1912.06345`).
13. **A. P. Saha & A. Sinha (2024),** *"Field Theory Expansions of String Theory Amplitudes,"* Phys. Rev. Lett. **132**, 221601 (`DOI: 10.1103/PhysRevLett.132.221601`).
14. **H. Rosengren (2024),** *"String theory amplitudes and partial fractions,"* `arXiv:2406.12575`.
15. **OpenAI (2026),** *"`OAI.NumberTheory.PiExponent`: Irrationality Exponent of $\pi$ and Flint Hills Series in Lean 4,"* [`https://github.com/openai/math`](https://github.com/openai/math), commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache-2.0).
16. **Companion Empirical Baseline & Blueprint:** [2026-12-14_pi_deep_analysis_dossier.md](2026-12-14_pi_deep_analysis_dossier.md) · [2026-12-14_pi_campaign_launch_prompt.md](../blueprints/2026-12-14_pi_campaign_launch_prompt.md) · [TRUST.md](../../TRUST.md).
