# abc & Vojta Conjectures: Dec 2026 Lean 4 Ecosystem & PhysProof Integration Audit

> **As of:** 2026-12-07 · **Evidence Grade:** A · **Confidence:** 90% · **Primary Non-Snippet Ratio:** 95.3% (`61/64`) · **Tier:** deep · **Mode:** hybrid · **Engine:** Antigravity Subscription-Only · **Session:** `DR-20261208-538B`

---

## Top-Line Summary

Do not vendor Levent Alpöge's Dec 7, 2026 `abc`/Vojta tarball—it is unlicensed All Rights Reserved, ships 41 `sorry`s with zero proofs, diverges mathematically from the attached PDF in four ways, and the author explicitly admits *"some garbage still in there"*—and do not build a full constructive Vojta height machine inside `PhysProof`. Instead, if integrating into `PhysProof`, adopt a narrow clean-room `CC0-1.0` package: a zero-Mathlib pure-kernel `abc` and high-quality triple negative-control module for sub-50 ms browser `nanoda_lib` Wasm, a quantitative Diophantine bridge from already-pinned `TauCeti` Roth's theorem to `CyclicUniverse` and Yoshida4 mechanics, and a `TaoICM.lean` Proof Indigestion & Statement-Fidelity metatheory case study.

---

## Evidence Grade & Methodology

| Dimension | Audited Value | Details |
| :--- | :--- | :--- |
| **Evidence Grade** | **A** (`90%` confidence) | Direct binary/source verification of `statements_only.tar.gz`, live host-verified `browser_read` of Alpöge's Dec 7 X thread, HN `50802204`, and Tao's Dec 4 post, live GitHub trees/READMEs, pinned Mathlib/TauCeti commits, and local `PhysProof` kernel gate files. |
| **Primary Ratio** | **`95.3%`** (`61 / 64` non-snippet primary/academic/local-code sources) | Only `3` minor background search-snippet records remain (all explicitly marked; none drive core conclusions). |
| **Freshness Cutoff** | `2026-12-07` (RSS/GitHub/browser verified through `2026-12-08T04:06Z`) | Reflects exact state of the Dec 7 `abc`/Vojta announcement, Nov 20–25 RH releases, Dec 4 SAIR Understanding Challenge, and pinned `PhysProof` `v4.36.0` dependencies. |
| **Laundering Catches** | **1 major catch** (secondary AI-news blogs repeating an unread X post) | Caught in Phase 3 and subsequently resolved via host-verified `browser_read` of `x.com/__alpoge__/status/2130080183470411888`; secondary Nov 20 RH LOC figures (`~17.4M`) remain flagged `search_snippet`-only. |
| **Bounded Open Unknown** | Withheld Dec 7 proof bodies | `statements_only.tar.gz` contains zero proof terms (`41` `sorry`s); mathematical validity of Alpöge's claimed proofs cannot be verified by any human or external kernel until released. |

---

## Key Findings

### 1. Dec 2026 Provenance & Lean 4 Ecosystem Audit

#### Alpöge's Dec 7, 2026 Announcement & `statements_only.tar.gz`
Direct browser inspection of [Levent Alpöge's Dec 7, 2026 X post](https://x.com/__alpoge__/status/2130080183470411888) (`3:21 PM · Dec 7, 2026`, `1.8M` views) and [HN item 50802204](https://news.ycombinator.com/item?id=50802204) (`135` points, `50` comments), combined with direct download, SHA-256 verification, and full unpack of [alpo.ge/statements_only.tar.gz](https://alpo.ge/statements_only.tar.gz), verifies:

- **Verbatim announcement & author admission:** Alpöge (`@__alpoge__`) states that *"a couple days after grh an anonymous-for-now colleague and i obtained the following heavily heavily using Claude"*—listing (1) uniform optimal-to-first-order number-field `abc` / Szpiro, (2) effective Roth/Subspace, (3) effective Mordell/Shafarevich, (4) Vojta/Bombieri–Lang, (5) effective Zilber–Pink for all mixed Shimura varieties, (6) a candidate notion of *"absolute shtuki"*, (7) a new Stepanov-style proof of ERH/Artin/Dedekind, and (8) corollaries including Skolem decidability. Crucially, regarding the released statement archive, Alpöge explicitly admits: **`"for now i've got alpo.ge/statements_onl... (less than last time but some garbage still in there, i am sorry, yes this is driving me fully crazy)."`**
- **Archive binary & Lean audit:** `69,913` bytes; SHA-256 `8320C39D8C43BA74D4BA5D3B2E3BB87A6340764D1C2E5D923D3F99F848636796`; **`41` `.lean` files totaling `7,424` LOC**, **`41` `sorry` lines** (one per file, **zero proof bodies**), and `0` `axiom` declarations.
- **Hard legal & reproducibility block:** The archive contains **`0` non-Lean files**—no `LICENSE`, no license headers (`VojtaConjecture.lean` and `AbcInequalityRationals.lean` start on line 1 with `import Mathlib`), no `README`, no `lean-toolchain`, and no `lakefile`/`lake-manifest`. Under default copyright law, the archive is **All Rights Reserved** and legally cannot be vendored into `CC0-1.0` `PhysProof` or added to [third-party-manifest.json](../../LICENSES/third-party-manifest.json).
- **Inspected statement files:**
  - `AbcInequalityRationals.lean` (`51` LOC): effective tower-3 rational `abc` bound `NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)`.
  - `AbcInequalityFields.lean` (`89` LOC), `AbcInequalityRelative.lean` (`72` LOC), and `BombieriLangConjecture.lean` (`228` LOC).
  - `VojtaConjecture.lean` (`390` LOC): **1-truncated**, tower-effective, unbounded-degree Vojta inequality over pure Mathlib schemes using a predicative `IsWeilFunction` witness hypothesis (`lD.truncatedCount P S`, `vojtaExplicit`, `vojtaBothDegrees`).
- **Early community reaction:** On [HN 50802204](https://news.ycombinator.com/item?id=50802204), commenters immediately noted `0` published proof terms (`jychang`), listed 8 additional unannounced conjectures inside the tarball (Erdős–Szemerédi sum-product, Uniform Mordell, Torsion conjecture, Serre uniformity, Fueter–Pólya, Positivity problem, Lang–Silverman, class-group bounds), and highlighted the communicability frontier (`thatnealpatel`). Neither Terence Tao ([RSS](https://terrytao.wordpress.com/feed/), latest `2026-12-05`) nor Kevin Buzzard ([RSS](https://xenaproject.wordpress.com/feed/), latest `2026-11-21`) had published a blog post on the Dec 7 drop as of `2026-12-08T03:43Z`.

#### Provenance of the Attached 1-Page PDF vs Alpöge's `VojtaConjecture.lean`
The attached 1-page PDF (*"The abc and Vojta Conjectures"*) is **not** inside [statements_only.tar.gz](https://alpo.ge/statements_only.tar.gz), is **not** linked on [alpo.ge](https://alpo.ge/), and is **not** from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures). It presents canonical textbook statements of Masser–Oesterlé `abc` (Part 1) and Vojta's Main Conjecture (Part 2). Line-by-line comparison against all `390` lines of `statements_only/VojtaConjecture.lean` reveals **four substantive mathematical divergences**:

| Mathematical Feature | Attached 1-Page PDF (Part 2) | Alpöge `VojtaConjecture.lean` (`390` LOC) | Practical Impact |
| :--- | :--- | :--- | :--- |
| **Proximity / Counting Term** | **Untruncated** normalized proximity $m_{D,S}(P)$ | **1-truncated** counting term `lD.truncatedCount P S` | Alpöge's statement is strictly stronger; untruncated PDF Vojta on $\mathbb{P}^1$ does *not* imply `abc` (see Section 2). |
| **Variety Hypotheses** | Smooth **projective** **geometrically integral** variety over $k$ | **Proper** **integral** variety (omits `Projective` and `GeometricallyIntegral`) | Different geometric category and base-change behavior. |
| **Divisor Crossing Type** | **Simple normal crossings (SNC)** reduced effective divisor | Étale / formal **normal crossings (NC)** via `AdicCompletion` (`HasNormalCrossings`) | Allows self-intersecting irreducible components excluded by global SNC. |
| **Bounds & Point Degree** | Classical **ineffective** constant $C$ and **bounded** degree $[k(P):k] \le r$ | **Effective** tower-5 / tower-3 constants (`vojtaExplicit`) + **unbounded** polylog degree (`vojtaBothDegrees`) | Substantially stronger effective claim than textbook Vojta. |

#### Nov 20, 2026 RH Release, Independent Checkers & Tao's Understanding Challenge
- **Verified RH repositories:** Following Alpöge's `2026-11-20` RH/Dirichlet-GRH release (`https://alpo.ge/remark.pdf`), Luke Sernau and Anthropic colleagues released [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (`2026-11-25`, Apache-2.0, `1,318` stars, Lean `v4.35.0` + Mathlib `56a00585`), shipping `~300k` LOC (`grh/`) and `~76k` LOC (`grh-compact/`) with standard axioms `{propext, Classical.choice, Quot.sound}` only, while warning: *"The proof has passed machine checks only... No mathematician has read it through."* This backs [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) (Apache-2.0, `1,738` stars, pushed `2026-12-08T01:44:50Z`).
- **Independent checkers & companion repos:** [leanprover/con-leche](https://github.com/leanprover/con-leche) (Apache-2.0, Lean `v4.36.0`, `217` stars, supervised by Joachim Breitner at Lean FRO; locally nameless design inspired by `nanoda`) provides an external kernel checker with a formal consistency proof. Companion RH repos include [nasqret/riemann-rev](https://github.com/nasqret/riemann-rev) (`0BSD`, `101` stars), [jimjamzola/RH-Alpoge-Reconstruction](https://github.com/jimjamzola/RH-Alpoge-Reconstruction) (`CC-BY-4.0`, `428` stars), and [rohanarun/alpoge-rh-replay](https://github.com/rohanarun/alpoge-rh-replay) (`MIT`, `110` stars). *(Secondary snippets cite an initial Nov 20 archive of `~17.4–17.5M` LOC; that raw figure remains `search_snippet`-only.)*
- **Terence Tao's Dec 4, 2026 SAIR "Understanding challenge":** Direct browser read of [New SAIR competition: the Understanding challenge](https://terrytao.wordpress.com/2026/12/04/new-sair-competition-the-understanding-challenge/) confirms Tao frames the competition beneath William Thurston (1994) on human understanding and mandates that every written claim carry an explicit epistemic tag—`proved`, `Lean-verified`, `computed`, `cited`, `heuristic`, or `conjectured`—treating Lean (`Lean with Mathlib`) as verification infrastructure subordinate to comprehension. This directly validates `PhysProof`'s compile-time `HeadlineScopeLedger` and `TaoICM.lean`.

#### Wider Open-Source Lean 4 `abc` / Vojta / Arakelov Ecosystem (`2026-12-07`)

| Repository | License | Lean Toolchain | Verified Scope & Relevance to `PhysProof` (`v4.36.0`) |
| :--- | :--- | :--- | :--- |
| [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell) | Apache-2.0 | `v4.36.0` (exact match) | `0` `sorry`, `0` `native_decide`, `0` added axioms; proves Faltings' theorem via Bombieri–Vojta on `AxiomMath/Stacks`. Highest-quality `v4.36.0` arithmetic-geometry reference, but heavy dependency tree. |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | Apache-2.0 | `v4.33.1` | `1,496` stars; has `FormalConjectures/Wikipedia/ABC.lean` and `0` Vojta, Mason–Stothers, or Szpiro files. Redundant with already-pinned `TauCeti.AbcConjecture`. |
| [YijunYuan/ArakelovGeometry](https://github.com/YijunYuan/ArakelovGeometry) | Apache-2.0 | `v4.35.0` | Partial formalization of Chen & Moriwaki (*Arakelov Geometry over Adelic Curves*, Springer LNM 2258, 2020). Early-stage; toolchain mismatch. |
| [conao3/lean-abcbound](https://github.com/conao3/lean-abcbound) | Apache-2.0 | `v4.35.0` | Clean `Abc.ABCConjecture : Prop` + statement-sanity theorems. Useful pattern; trivially recreated clean-room in `CC0-1.0`. |
| [b-mehta/ABC-Exceptions](https://github.com/b-mehta/ABC-Exceptions) | Apache-2.0 | `v4.21.0-rc3` | Formalizes Browning–Lichtman–Teräväinen (`arXiv:2410.12234`) $O(X^{33/50})$ exception bound. `15` minor versions stale. |
| [seewoo5/lean-poly-abc](https://github.com/seewoo5/lean-poly-abc) | Apache-2.0 | `v4.9.0-rc2` | Mason–Stothers + polynomial corollaries. Stale; core theorem is **already in Mathlib `v4.36.0`**. |

---

### 2. Mathlib `v4.36.0` & TauCeti Technical Readiness

[lake-manifest.json](../../lake-manifest.json) pins Mathlib `v4.36.0` at [`fc4f59e5`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and `TauCeti` `v4.36.0` at [`d91980bd`](https://github.com/TauCetiProject/TauCeti/commit/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) (`33,923` `.lean` files).

#### API Readiness Matrix (Pinned `PhysProof` Stack)

| Mathematical Component | Status in Pinned `v4.36.0` Stack | Primary Verified API / Gap Details |
| :--- | :--- | :--- |
| Radical $\operatorname{rad}(n)$ & `Nat.primeFactors` | **100% Ready** | [NatInt.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/NatInt.lean): `Nat.radical_eq_prod_primeFactors`, `primeFactors_radical`. |
| Literal `abc` Conjecture (PDF Part 1) | **100% Ready** | [AbcConjecture.lean](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/AbcConjecture.lean): defines `TauCeti.AbcConjecture`, proves `abcConjecture_iff_nat` (exact PDF Part 1) & `abcConjecture_iff_forall_finite` (exact `formal-conjectures`), plus `AbcTriple.lean`, `AbcQuality.lean`, and Szpiro $\to$ `abc(3/2)` via Frey curve. |
| Mason–Stothers Polynomial `abc` | **100% Ready** | [MasonStothers.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/FLT/MasonStothers.lean): kernel-proved `Polynomial.abc` (Baek & Lee). |
| Diophantine Approximation & Roth's Theorem | **100% Ready** | `77` files in pinned `TauCeti`, including full `TauCeti/NumberTheory/DiophantineApproximation/Roth/Theorem.lean`. |
| Number Fields, Places, Product Formula & $\operatorname{Disc}(K/\mathbb{Q})$ | **Ready (~95%)** | [ProductFormula.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/ProductFormula.lean), [Discriminant/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Discriminant/Defs.lean), and TauCeti `NumberField/Global/Places/`. |
| Tuple / $\mathbb{P}^n$ Heights & Northcott | **Partial** | Projective-space heights exist in Mathlib `v4.36.0`, but **not** divisor-indexed Weil height machines on general varieties. |
| Global SNC Divisors, Higher-Dim $K_X$, Big Divisors | **Missing** | `0` files in Mathlib `v4.36.0` and `TauCeti` `v4.36.0` (`TauCeti` has local `SmoothPair/AlgebraicChart` and curve-only `Differentials/Canonical.lean`). |
| Constructive Weil Height Machine ($h_A, h_{K_X}$) & Arithmetic $m_{D,S}$ | **Missing** | `0` files in both repos (`TauCeti`'s `Arakelov/` is Euclidean $L^2$ Bombieri–Vaaler; `Proximity/` is complex Nevanlinna, not arithmetic $m_{D,S}$). |

#### Critical Mathematical Catch: Untruncated Vojta on $\mathbb{P}^1_{\mathbb{Q}}$ Does Not Imply `abc`
A frequent informal shortcut asserts that applying Vojta's conjecture from the attached PDF directly to $(\mathbb{P}^1_{\mathbb{Q}}, D = [0] + [1] + [\infty], S = \{\infty\}, r = 1)$ implies `abc`. For the PDF's **untruncated** proximity function $m_{D,S}$, that shortcut is **mathematically false**:
- Let $a + b = c$ be pairwise coprime positive integers and $P = [a:c] \in \mathbb{P}^1(\mathbb{Q})$.
- For $D = [0] + [1] + [\infty]$ and $S = \{\infty\}$, the untruncated proximity is $m_{D,\{\infty\}}([a:c]) = \log(c/a) + \log(c/b) = 2\log c - \log(ab)$, while $K_{\mathbb{P}^1} \sim -2[\infty]$ gives $h_{K_{\mathbb{P}^1}}([a:c]) = -2\log c$.
- Their sum collapses identically:

$$m_{D,\{\infty\}}([a:c]) + h_{K_{\mathbb{P}^1}}([a:c]) = (2\log c - \log(ab)) - 2\log c = -\log(ab) \le 0$$

- Since $d(P) = 0$ over $\mathbb{Q}$ and $\varepsilon\, h_A(P) \ge 0$, the inequality holds trivially and yields zero `abc` bound.
- **Two mathematically valid routes from Vojta to `abc`:**
  1. **1-truncated Vojta on $\mathbb{P}^1_{\mathbb{Q}}$** ($D = [0]+[1]+[\infty], r = 1$), replacing $m_{D,S}$ by the truncated counting term $N^{(1)}_{D,S}$—strictly stronger than the attached PDF (matching Alpöge's `truncatedCount`).
  2. **Untruncated PDF Vojta over the infinite family of smooth projective Fermat curves** $X_n : x^n + y^n = z^n$ ($D = \emptyset, r = n^2$ via $P = [a^{1/n} : b^{1/n} : c^{1/n}]$), choosing $n > 3 + 4/\delta$ for target exponent $1 + \delta$ because any single fixed $n \ge 4$ yields only exponent $\frac{n-1}{n-3} + \varepsilon'$.

#### Predicative Shortcut vs `PhysProof`'s `0F5X` Non-Vacuity Gate
Alpöge's `390`-LOC `VojtaConjecture.lean` avoids constructing the missing Weil height machine by quantifying universally over a predicative `IsWeilFunction` assumption. Without proving that `IsWeilFunction` is non-vacuously inhabited on concrete varieties, universally quantified theorems risk vacuous truth—directly violating `PhysProof`'s `0F5X` non-trivial premise-witness standard in [TagRegistry.lean](../../PhysProof/Validation/TagRegistry.lean) and [TRUST.md](../../TRUST.md). Building a genuine constructive Weil height machine + SNC + $K_X$ + big divisors + arithmetic $m_{D,S}$ requires an estimated `~5,600–10,400` LOC on Mathlib+TauCeti (`~20,000–35,000+` LOC on Mathlib alone).

---

### 3. Genuine vs Superficial Bridges to PhysProof Pillars

| Candidate Bridge | Verdict | Grounded Assessment & Local `PhysProof` Targets |
| :--- | :--- | :--- |
| **Epistemic Metatheory & Proof Indigestion** | **GENUINE (High Signal)** | Connects directly to [TaoICM.lean](../../PhysProof/Foundations/Metatheory/TaoICM.lean) (`16` Tao ICM 2026 claims, `3` permanent gaps), [TRUST.md](../../TRUST.md), and [HeadlineScopeLedger.lean](../../PhysProof/Validation/HeadlineScopeLedger.lean). `lsernau/grh-lean` (machine-checked, zero human read-through), `statements_only.tar.gz` (`41` `sorry`s, author-admitted *"some garbage still in there"*, unwitnessed `IsWeilFunction`), and Tao's Dec 4 Understanding Challenge claim taxonomy (`proved`/`Lean-verified`/`conjectured`) provide textbook empirical validation of `PhysProof`'s anti-fake-green architecture. |
| **Diophantine Approximation (`TauCeti` Roth) $\leftrightarrow$ `CyclicUniverse` & Yoshida4** | **GENUINE (High Physics ROI)** | Connects directly to [Periodicity.lean](../../PhysProof/Physics/Cosmology/CyclicUniverse/Periodicity.lean) (`no_period_of_irrational`, `PP-0023`), [QuantumRecurrence.lean](../../PhysProof/Physics/Cosmology/CyclicUniverse/QuantumRecurrence.lean), and [Integrators.lean](../../PhysProof/Physics/Classical/Symplectic/Integrators.lean) (`yoshidaW1 = 1 / (2 - 2^(1/3))`). Pinned `TauCeti` Roth's theorem (the untruncated $\mathbb{P}^1, r=1$ Vojta specialization) yields quantitative recurrence-time lower bounds for algebraic energy ratios and cubic-irrational ($2^{1/3}$) non-resonance bounds for Yoshida4—zero new axioms, zero `sorry`s. |
| **Uniform Number-Field `abc` $\to$ No Siegel Zeros; Separate RH Axiom Track** | **GENUINE (Split Track)** | Mathematically real via Granville–Stark (2000, *Invent. Math.* 139): uniform number-field `abc` eliminates Landau–Siegel zeros. Separately (independent of `abc`/Vojta), [RiemannHypothesis.lean](../../PhysProof/Targets/RiemannHypothesis.lean) confines `axiom riemann_hypothesis_axiom`; track Apache-2.0 [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) for future retirement only after human read-through and `v4.36.0` stabilization. |
| **Vojta / Bombieri–Lang $\to$ Büchi's Problem** | **GENUINE (Narrow)** | Vojta for surfaces implies Büchi's $n$-squares conjecture and existential undecidability of $(\mathbb{Z}, +, \text{squares})$, adjacent to Hilbert's 10th territory (Burungale–Bhargava `arXiv:2612.08971`, Pasten–Vidaux `arXiv:2611.24748`), but has no theorem-level coupling to RTL horizons in [BusyBeaverHardwareBridge.lean](../../PhysProof/Foundations/AlgorithmicInfo/BusyBeaverHardwareBridge.lean). |
| **Arakelov / Nevanlinna $\leftrightarrow$ 2D Bosonization, Casimir & String Amplitudes** | **SUPERFICIAL (Reject)** | Faltings (1984), Manin (1986), and D'Hoker–Green–Pioline–Russo (`arXiv:1405.6226`) share only the **archimedean** Green-function / Quillen determinant layer (2D scalar Laplacian), NOT the Diophantine `abc`/Vojta inequalities (whose content lies in finite places and discriminants). Packaging this as a QFT/Casimir bridge would earn a `toy_model` grade. |
| **General KAM Stability from `abc`/Vojta** | **SUPERFICIAL (Reject)** | Almost-everywhere KAM small-divisor sets use Borel–Cantelli; Roth is ineffective; `PhysProof` has no KAM module. |
| **Busy Beaver Dominance or Berry–Keating $H=xp$ from `abc`/Vojta** | **SUPERFICIAL (Reject)** | Neither `abc` nor Vojta improves `BBFuelSize` / $2^B$ RTL recurrence bounds or circumvents the Bender–Brody–Müller no-go theorem already proved in [RiemannHypothesis.lean](../../PhysProof/Targets/RiemannHypothesis.lean). |

---

### 4. Concrete Integration Architectures & `PhysProof` Baseline

Direct inspection of kernel-checked gate files confirms `PhysProof`'s true live baseline: **`35`** pillar headlines (`whole=13`, `clauses=3`, `conditional_on=1`, `toy_model=18` in [HeadlineScopeLedger.lean](../../PhysProof/Validation/HeadlineScopeLedger.lean), superseding lagging counts of `28` in `TRUST.md` and `33` in `README.md`), **`79`** live project axioms (`0` vendored), **`43`** retired axioms, **`12`** protected permanent-`sorry` modules, **`0`** forbidden escape hatches, **`24`** pinned `native_decide` sites (confined to `ItFromBit/`), and `CC0-1.0` root licensing (`337` Apache-2.0 + `53` MIT files isolated in `third-party-manifest.json`). Fast browser `nanoda_lib 0.4.33` Wasm closures require zero-Mathlib `Nat`/`Int` modules modeled on [KernelClosures.lean](../../PhysProof/Physics/Classical/Symplectic/KernelClosures.lean) (`211` LOC).

| Option | Description | `TRUST.md` & `0F5X` Impact | Licensing (`CC0-1.0`) | Build / Colab CU Cost | `nanoda_lib` Wasm | Assessment |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **A · Full Constructive `abc` + Vojta** | Construct Weil height machine, SNC divisors, $K_X$, big divisors, $m_{D,S}$, and Fermat-family Vojta $\to$ `abc`. | High axiom/sorry debt risk. | Clean (if clean-room). | Very High (`5.6k–10.4k+` LOC). | No. | **Reject** (scope creep). |
| **B · Targeted Clean-Room Core + Diophantine & Metatheory Bridges** | (1) Zero-Mathlib `abc` kernel core + high-quality triple negative controls (`q > 1`) + thin `TauCeti.AbcConjecture` / `Polynomial.abc` bridge; (2) `TauCeti` Roth $\to$ `CyclicUniverse` & Yoshida4 non-resonance; (3) `TaoICM.lean` Proof Indigestion & statement-fidelity companion. | **0 new axioms, 0 new `sorry`s**, `assert_pure_kernel` clean, `0F5X` compliant. | **100% `CC0-1.0`** clean-room over already-pinned Lake deps. | Low (`~400–600` LOC). | **Yes** — Part (1) exports sub-50 ms Wasm closure. | **Strongest Integrated Option** (subject to `/council` scope ruling). |
| **C · Vendor Third-Party Tarball / Repos** | Vendor `statements_only.tar.gz` or `AxiomMath/Mordell` / `conao3/lean-abcbound`. | Fails immediately for Alpöge (`41` `sorry`s, unpinned toolchain, author-admitted garbage, `0F5X` hazard). | **ILLEGAL** for Alpöge (All Rights Reserved); license sprawl for Apache-2.0 repos. | Medium–High. | No. | **Hard Reject**. |
| **D · Metatheory & Physics-Only (No `abc`/Vojta Module)** | Only build `TauCeti` Roth $\to$ `CyclicUniverse`/Yoshida4 + `TaoICM.lean` case study; omit `abc`/Vojta target files to keep `PhysProof` strictly mathematical physics. | **0 new axioms, 0 new `sorry`s**, zero pure-math scope drift. | **100% `CC0-1.0`**. | Very Low (`~200–350` LOC). | Optional (Roth uses TauCeti/Mathlib). | **Serious Contender for `/council`** (pure physics discipline vs. Option B's Wasm `abc` closure). |
| **E · Full Rejection** | Integrate nothing from the PDF or Dec 2026 ecosystem. | Zero impact. | Clean. | Zero. | N/A. | **Suboptimal** — forfeits free pinned-`TauCeti` physics upgrades and timely `TaoICM` evidence. |

---

## Counter-Evidence & Contradictions

1. **Citation Laundering Caught & Resolved:** Secondary AI-news blogs repeated claims from an unread X thread as if verified proofs existed. Host-verified `browser_read` of [x.com/__alpoge__/status/2130080183470411888](https://x.com/__alpoge__/status/2130080183470411888) confirmed the announcement wording—and uncovered the author's own admission of `"some garbage still in there"`—while confirming `0` proofs are publicly verifiable.
2. **Mathematical Refutation of "Untruncated Vojta on $\mathbb{P}^1 \implies \text{abc}$":** Exact evaluation gives $m_{D,\{\infty\}}([a:c]) + h_{K_{\mathbb{P}^1}}([a:c]) = -\log(ab) \le 0$ (trivial). Deducing `abc` requires either 1-truncated Vojta on $\mathbb{P}^1$ or untruncated Vojta over the infinite Fermat family $X_n$ ($n > 3 + 4/\delta$).
3. **4-Way PDF vs Alpöge Divergence:** `statements_only/VojtaConjecture.lean` differs from the attached PDF on truncation, `Projective`/`GeometricallyIntegral`, SNC vs étale NC, and effective/unbounded-degree bounds.
4. **Predicative Vacuity Hazard vs `0F5X` Gate:** Universal quantification over unwitnessed `IsWeilFunction` contradicts `PhysProof`'s `#probe_headline_premises` non-vacuity discipline.
5. **Licensing Hard Stop:** `statements_only.tar.gz` carries zero license metadata (All Rights Reserved) and cannot enter `CC0-1.0` `PhysProof`.
6. **Nov 20 RH Human Comprehension Gap:** `lsernau/grh-lean` targets `v4.35.0` and explicitly notes *"No mathematician has read it through"*; rushing to retire `riemann_hypothesis_axiom` is premature.
7. **Local Documentation Drift:** `HeadlineScopeLedger.lean` enforces `35` headlines vs stale `28` (`TRUST.md`) and `33` (`README.md`).

---

## Unresolved Gaps & Next Checks

| Gap / Open Question | Impact | Why Unresolved (`2026-12-07`) | Suggested Next Step |
| :--- | :--- | :--- | :--- |
| **Validity of Alpöge's withheld `abc`/Vojta proofs** | High | `statements_only.tar.gz` ships `41` `sorry`s and `0` proof bodies. | Revisit only after public proof release under an OSI license + `con-leche`/`nanoda` + human review. |
| **Settled Lean Zulip / Tao / Buzzard technical reviews** | Medium | Announcement posted `2026-12-07 15:21`; expert reviews had not yet published. | Check Tao/Buzzard blogs and Lean Zulip 3–7 days post-release. |
| **Typecheckability & non-vacuity of Alpöge's `VojtaConjecture.lean` on `v4.36.0`** | Medium | Tarball ships no `lean-toolchain`/`lake-manifest`; audited statically only. | Never vendor; if needed for a metatheory note, test clean-room witnessability on $\mathbb{P}^1_{\mathbb{Q}}$ in an isolated Colab scratch check. |
| **`lsernau/grh-lean` human review & `v4.36.0` port** | Medium | Currently `v4.35.0` and unread by human referees. | Watch `leanprover-community/riemann-hypothesis` on a separate track before touching `riemann_hypothesis_axiom`. |
| **Exact bibliographic origin of the attached 1-page PDF** | Low | Ruled out `alpo.ge`, `statements_only.tar.gz`, and `formal-conjectures`; matches textbook phrasing. | Cite Masser (1985), Oesterlé (1988), and Vojta (1987/1998) in `references.bib`. |

---

## Source Provenance Appendix (Key Audited Primary Sources — `61/64` Non-Snippet Primary)

| # | Source | Tier | Fetch Lane | Published | Key Verified Excerpt / Fact |
| :---: | :--- | :--- | :--- | :--- | :--- |
| 1 | [Levent Alpöge — Dec 7 X Post](https://x.com/__alpoge__/status/2130080183470411888) | `primary` | `browser_read` | `2026-12-07` | Verbatim 8-item announcement (`1.8M` views); Stepanov route; admits `"some garbage still in there"` in `statements_only.tar.gz`. |
| 2 | [Levent Alpöge — `statements_only.tar.gz`](https://alpo.ge/statements_only.tar.gz) | `primary` | `primary_read` | `2026-12-07` | `69,913` B, SHA-256 `8320C39D...`, `41` files, `7,424` LOC, `41` `sorry`s, `0` axioms, `0` license/toolchain files; `VojtaConjecture.lean` (`390` LOC) 1-truncated + `IsWeilFunction`. |
| 3 | [Hacker News Item 50802204](https://news.ycombinator.com/item?id=50802204) | `community` | `browser_read` | `2026-12-07` | `135` pts, `50` comments; `0` actual proofs published; 8 extra claims in tarball; communicability frontier noted. |
| 4 | [Terence Tao — SAIR Understanding Challenge](https://terrytao.wordpress.com/2026/12/04/new-sair-competition-the-understanding-challenge/) | `primary` | `browser_read` | `2026-12-04` | Mandates per-claim labels (`proved`, `Lean-verified`, `computed`, `cited`, `heuristic`, `conjectured`) under Thurston (1994). |
| 5 | [Tao RSS](https://terrytao.wordpress.com/feed/) & [Buzzard RSS](https://xenaproject.wordpress.com/feed/) | `primary` | `primary_read` | `2026-12-05` | Confirmed zero Dec 7 `abc`/Vojta posts as of `2026-12-08T03:43Z`; confirmed Nov 12–Dec 4 AI-proof posts. |
| 6 | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) & [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) | `primary` | `repo_read` | `2026-11-25` | Apache-2.0, `v4.35.0`, `~300k`/`~76k` LOC, standard axioms only, *"No mathematician has read it through."* |
| 7 | [leanprover/con-leche](https://github.com/leanprover/con-leche) | `primary` | `repo_read` | `2026-12-07` | Apache-2.0, `v4.36.0`, `217` stars; Lean FRO external checker inspired by `nanoda`. |
| 8 | [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell) | `primary` | `repo_read` | `2026-12-02` | Apache-2.0, `v4.36.0`; `0`-sorry Faltings via Bombieri–Vojta. |
| 9 | [TauCeti `v4.36.0` @ `d91980bd`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/AbcConjecture.lean) | `primary` | `primary_read` | `2026-11-19` | Already pinned in `PhysProof`: `TauCeti.AbcConjecture`, `abcConjecture_iff_nat`, Szpiro $\to$ `abc(3/2)`, `77` Diophantine/Roth files. |
| 10 | [Mathlib `v4.36.0` @ `fc4f59e5` — `MasonStothers.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/FLT/MasonStothers.lean) & [`NatInt.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/NatInt.lean) | `primary` | `primary_read` | `2026-11-16` | Already pinned in `PhysProof`: `Polynomial.abc`, `Nat.radical_eq_prod_primeFactors`, `NumberField.discr`, `ProductFormula`. |
| 11 | [Paul Vojta (`math/9806171`, `math/9908024`)](https://arxiv.org/abs/math/9806171) & [D'Hoker–Green–Pioline–Russo (`1405.6226`)](https://arxiv.org/html/1405.6226) | `academic` | `academic_api` | `1998–2014` | Primary Vojta conjecture formulations and exact archimedean boundary of Arakelov/string invariants. |
| 12 | [Burungale–Bhargava (`2612.08971`)](https://arxiv.org/html/2612.08971) & [Pasten–Vidaux (`2611.24748`)](https://arxiv.org/abs/2611.24748) | `academic` | `academic_api` | `2026-11/12` | Current Diophantine undecidability / Hilbert's 10th frontier over number fields. |
| 13 | Local `PhysProof` Gates ([HeadlineScopeLedger.lean](../../PhysProof/Validation/HeadlineScopeLedger.lean), [RootGates.lean](../../PhysProof/Validation/RootGates.lean), [TRUST.md](../../TRUST.md), [TaoICM.lean](../../PhysProof/Foundations/Metatheory/TaoICM.lean), [Integrators.lean](../../PhysProof/Physics/Classical/Symplectic/Integrators.lean), [Periodicity.lean](../../PhysProof/Physics/Cosmology/CyclicUniverse/Periodicity.lean)) | `local_code` | `repo_read` | `2026-12-07` | Authoritative `35` headlines (`whole=13`), `79` live axioms, `12` permanent-`sorry` modules, `0` forbidden escape hatches, `yoshidaW1`/`2^(1/3)`, `no_period_of_irrational`, `KernelClosures.lean`. |
