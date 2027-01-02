# Sixty Short Texts From PhysProof Checked Against the Exact Proofs — Checked by Gemini (`DR-20270101-6AF8`)

- **Check Attribution:** **`checked by Gemini`** (model `Gemini Carbon (High)`, session log identifier `gemini-4-carbon-high`, across a 36-agent blind deep-research swarm). **No person checked any of these results; this report is neither a human check nor a peer review.**
- **Date (UTC):** `2027-01-01`
- **Dossier ID:** `DR-20270101-6AF8`
- **Pinned Repository Snapshot Audited:**
  - `PhysProof`: `87dc11c5903f862425c62882127b18f743f641ce`
  - `physproof-live`: `a22973a79277a213fed0e3e30a7b35df02a8c8f6`
  - `TauCeti`: `5eceea9073037a033fd61c84f586d182422eb7f2`
- **Historical Snapshot Rule:** Every quoted text was judged strictly as written at the pinned commit above against the Lean 4 declarations, site/dossier data at the same pinned commit, and primary published papers. Most of the quoted historical texts have already been corrected in subsequent releases on `main`.
- **Prior-Audit Firewall Declaration (Rule 3):** Neither the coordinator nor any of the 36 swarm agents searched for, opened, or saw any earlier audit, its dataset, its answer key, its paper, its check page, or anything in a folder named `library-audit-paper`, `headline-audit`, or `check-page` (`seen_prior_audit = false` across all 36 agents).
- **Post-Run Comparison With the Public Audit Paper ([doi:10.5281/zenodo.25883744](https://doi.org/10.5281/zenodo.25883744), all versions [doi:10.5281/zenodo.25883743](https://doi.org/10.5281/zenodo.25883743)):** After this blind run finished and its dataset was frozen, the verdicts were compared against the audit paper's 50 findings and 10 control texts. Before they saw the explanations, both agents called the text wrong or misleading in 44 of the 50 findings (agreeing with each other on `58 / 60` texts overall); after the explanations, the final verdict called `49 / 50` findings wrong or misleading (with `59 / 60` dual-reader agreement).

---

## 1. Protocol & Blind Dual-Reader Design

For each of 60 short historical texts from `PhysProof` and `physproof-live` (ledger headlines, dossier theses, module headers, glossary entries, diagrams, and documentation excerpts), we evaluated a single question against the quoted Lean 4 record and cited papers:

> **Is our text wrong or misleading, measured against the quoted record?**
> - `yes`: it says something the record does not support, gives a wrong source or number, or leaves a reader with a wrong idea (small mistakes count).
> - `no`: the text is fair.
> - `cant`: the record shown and its links do not settle it (used rather than guessing).

To prevent anchoring, cross-talk, or hindsight bias from the Part B explanations (written earlier by Claude, which could themselves contain mistakes), the check ran in strict isolation across 36 stateless agents on `Gemini Carbon (High)` (`gemini-4-carbon-high`):

1. **Orthogonal Dual-Reader Sharding (30 Agents, Turn 1 — Before Part B, Part A Only):**
   - **Reader 1 (`15` agents, `r1_01..r1_15`):** contiguous 4-text shards (`1..4`, `5..8`, …, `57..60`).
   - **Reader 2 (`15` agents, `r2_01..r2_15`):** strided orthogonal 4-text shards (`{1, 16, 31, 46}`, `{2, 17, 32, 47}`, …, `{15, 30, 45, 60}`), ensuring no two items shared the same pair of readers (`|S_i ∩ T_j| <= 1`).
   - During Turn 1, Part B was kept completely off disk and outside every agent's context. Each reader inspected the quoted file ranges directly at the pinned Git commits (`87dc11c590`, `a22973a792`, `5eceea9073`), unfolded transitively referenced Lean definitions and structures in the same snapshot, read 78 downloaded primary academic PDFs (citing exact sections, equations, or pages, and explicitly noting whenever a paywalled paper yielded only an abstract or metadata), and committed its independent Part A verdict.
2. **Part B Explanation Audit (30 Agents, Turn 2 — After Part B Was Revealed):**
   - After all 30 Turn-1 verdicts were recorded, each reader was resumed with the Part B explanation for its 4 assigned texts only.
   - Each reader checked every claim in Part B against the quoted record (`fits`, `doesn't fit`, or `unsure`) and recorded whether verifying an overlooked detail mentioned in Part B changed its Part A answer (`changed_by_explanation`). In the output schema required by the prompt, `first` and `second` record the two readers' verdicts **after** Turn 2.
3. **Fresh Blind Third Reader & Part B Quote-Fit Verification (6 Agents):**
   - Where Reader 1 and Reader 2 still disagreed after Turn 2 (`#47` alone), a fresh blind third agent (`r3_47`) evaluated Part A first and Part B second without seeing either prior reader's output. All three verdicts are preserved below.
   - Five additional verification agents (`exp_04`, `exp_09`, `exp_36`, `exp_42`, `exp_49`) independently re-checked subtle Part B line-range and mathematical paraphrases against the quoted text ranges.

---

## 2. Summary Counts (`checked by Gemini` — No Human Check)

> **Before vs. After Reading Part B:** In the JSON schema and matrix below, `first` and `second` hold the two readers' answers **after** they had read Claude's Part B explanations. Before seeing Part B (Turn 1, Part A alone), the first two readers agreed on **58 of 60** texts (`96.7%`), and before they saw the explanations, both agents called the text wrong or misleading in **44 of the 50** audit findings ([doi:10.5281/zenodo.25883744](https://doi.org/10.5281/zenodo.25883744)). After reading Part B (`changed_by_explanation: true` on `#7, #18, #22, #56`), the first two readers agreed on **59 of 60** texts (`98.3%`), and the final verdicts called **49 of the 50** audit findings wrong or misleading after the explanations (the remaining 10 texts in the 60-text set were controls).

| Metric | Count / Breakdown | Item Numbers / Notes |
|:---|:---|:---|
| **Total texts checked** | `60` (`n = 1..60`, each present once) | `50` audit findings + `10` control texts ([doi:10.5281/zenodo.25883744](https://doi.org/10.5281/zenodo.25883744)) |
| **First-two-agent agreement — BEFORE Part B (Turn 1, Part A only)** | **`58 / 60`** (`96.7%`) | Differed before Part B on `7` (`no` vs `yes`) and `47` (`no` vs `yes`) |
| **First-two-agent agreement — AFTER Part B (Turn 2, in `first`/`second`)** | **`59 / 60`** (`98.3%`) | Sole disagreement after Part B: `47` (`first="no"`, `second="yes"`, `third="yes"`) |
| **Comparison vs. 50 audit findings — BEFORE Part B** | **`44 / 50`** called `yes` by **both** readers | Before they saw the explanations, both agents called the text wrong or misleading in 44 of the 50 findings |
| **Comparison vs. 50 audit findings — AFTER Part B (`final`)** | **`49 / 50`** `yes` *(after explanations)* | After the explanations, 49 of the 50 audit findings have `final = "yes"` (the other 10 texts were controls) |
| **Reader 1 — BEFORE Part B (Turn 1)** | `45` `yes` · `15` `no` · `0` `cant` | Changed `no -> yes` after Part B on `7, 18, 22, 56` |
| **Reader 2 — BEFORE Part B (Turn 1)** | `47` `yes` · `13` `no` · `0` `cant` | Changed `no -> yes` after Part B on `18, 22, 56` |
| **Reader 1 (`first`, AFTER Part B)** | `49` `yes` · `11` `no` · `0` `cant` | `no`: `9, 11, 19, 25, 26, 29, 37, 47, 54, 55, 57` |
| **Reader 2 (`second`, AFTER Part B)** | `50` `yes` · `10` `no` · `0` `cant` | `no`: `9, 11, 19, 25, 26, 29, 37, 54, 55, 57` |
| **Final verdict (`final`, AFTER Part B) — `yes`** | **`50 / 60`** (`83.3%`) | All items except the 10 `no` items below |
| **Final verdict (`final`, AFTER Part B) — `no`** | **`10 / 60`** (`16.7%`) | `9, 11, 19, 25, 26, 29, 37, 54, 55, 57` |
| **Final verdict (`final`, AFTER Part B) — `cant`** | **`0 / 60`** (`0.0%`) | — |
| **Changed after reading Part B (`changed_by_explanation`)** | **`4 / 60`** (`6.7%`) | `7` (R1 `no -> yes`), `18` (both `no -> yes`), `22` (both `no -> yes`), `56` (both `no -> yes`) |
| **Severity — `none`** | `10` | `9, 11, 19, 25, 26, 29, 37, 54, 55, 57` |
| **Severity — `small`** | `6` | `6, 22, 47, 49, 51, 52` |
| **Severity — `medium`** | `38` | `1, 2, 3, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 30, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 50, 56, 58, 59, 60` |
| **Severity — `serious`** | `6` | `4, 5, 31, 36, 48, 53` |
| **Part B explanation fit (`explanation`)** | **`44` `fits` · `16` `doesn't fit` · `0` `unsure`** | `doesn't fit`: `4, 9, 20, 21, 23, 27, 34, 36, 38, 40, 41, 42, 44, 45, 49, 51` |

### Items Where Reading Part B Changed an Agent's Answer (`4` Texts)

- **#7 (`A boundary bound for a box`):** Reader 1 changed `no -> yes` (Reader 2 was already `yes` on Part A alone) after verifying in `Core.lean#L943-L983, #L2675-L2699` that the displayed boundary factor is obtained by relaxing the trivial site-counting volume bound upward via `|X| <= min(|S|, |R|) * boundary X` and therefore scales as volume `O(n^2)` rather than boundary `O(n)`.
- **#18 (`Gravitational anomaly and Standard Model particles`):** Reader 1 and Reader 2 both changed `no -> yes` after verifying in `AnomalyCancellation.lean` that the tagged theorem `gravitational_anomaly_cancels` (`PP-0117`) proves only a `5×5` `su(5)` matrix-trace identity (`10 - 10 = 0`) and never formalizes Standard Model fermion hypercharges (which sit in the separate untagged theorem `gravitational_anomaly_cancels'`).
- **#22 (`An upper bound with an open constant`):** Reader 1 and Reader 2 both changed `no -> yes` after verifying in `Subvolume.lean` that the leading prefactor `C > 0` in the existential conclusion is unconstrained by the hypotheses and is witnessed in the proof by `1 + e > 2 - 10^{-60}` with `C > 10^{148}`.
- **#56 (`A chance below 10^-100 in a Bell test`):** Reader 1 and Reader 2 both changed `no -> yes` after verifying that `StorzSuperconductingBellCert.lean` proves only a bare natural-number inequality on a project-computed `S - 3σ` figure (`20648`) with no probability space or Hoeffding inequality formalized, whereas Storz et al. (2023) published a binomial tail `P < 10^{-108}`.

---

## 3. Disagreements Between the First Two Agents

### Post-Part-B Disagreement (Fresh Third Agent Invoked)
- **Text #47 (`The RK4 method on a spring`):** `first = "no"`, `second = "yes"`, `third = "yes"` -> **`final = "yes"` (`severity = "small"`)**
  - **Reader 1 (`no` on Part A, `no` after Part B):** Judged `"formal refutation proving classical 4th-order Runge-Kutta fails to preserve the symplectic form on the harmonic oscillator"` (`HeadlineScopeLedger.lean#L1695`) fair as a concise headline summary because `rk4HO_not_symplectic` (`NegativeControls.lean#L132-L157`) refutes `IsSymplecticMap (rk4HO ω h)` with zero custom axioms across the entire nonzero oscillatory stability interval `0 < (h * ω)^2 < 8`.
  - **Reader 2 (`yes` on Part A, `yes` after Part B):** Judged the unqualified statement misleading because `rk4HO_not_symplectic` (`NegativeControls.lean#L132-L134`) requires the step-size hypotheses `0 < (h * ω)^2` and `(h * ω)^2 < 8` (leaving `(h * ω)^2 > 8` unproved), and by the file's own 2D Jacobian determinant identity `1 - (h * ω)^6 / 72 + (h * ω)^8 / 576` (`#L150`), `rk4HO ω h` has determinant `1` and therefore *does* preserve the 2D canonical symplectic form at the nonzero stability-boundary step size `(h * ω)^2 = 8` (`|h * ω| = 2√2`), as well as at `h * ω = 0`.
  - **Fresh Reader 3 (`yes` on Part A, `yes` after Part B):** Reading fresh without seeing Reader 1 or Reader 2, reached `"yes"` (`severity: "small"`) for the same reason: our text (`HeadlineScopeLedger.lean#L1695`, with no step-size caveat in `grade` at `#L1696`) states without qualification that RK4 fails to preserve the symplectic form on the harmonic oscillator, omitting `0 < (h * ω)^2 < 8` (`NegativeControls.lean#L132-L134`) even though `(h * ω)^2 > 8` is unproved and the nonzero step `|h * ω| = 2√2` (`(h * ω)^2 = 8`) preserves the 2D symplectic form (`hdet = 1` at `#L150`).

### Pre-Part-B Disagreement Resolved After Part B
- **Text #7 (`A boundary bound for a box`):** Turn 1 `R1 = "no"` vs `R2 = "yes"`; Turn 2 `R1 = "yes"`, `R2 = "yes"` (`third = null`, `final = "yes"`, `changed_by_explanation = true`). On Part A alone, Reader 1 accepted the literal syntactic shape `(min |S| |R| * log q) * (boundary A + boundary B + 2 * boundary C)`, while Reader 2 caught that it is obtained by relaxing the trivial site-counting volume bound upward via `|X| <= min(|S|, |R|) * boundary X` (`Core.lean#L943-L946`) and therefore scales as volume `O(n^2)` rather than boundary `O(n)`. After reading Part B and re-checking `Core.lean#L943-L983, #L2675-L2699`, Reader 1 independently verified this relaxation and changed its answer to `"yes"`.

---

## 4. Complete 60-Text Verdict Matrix (`checked by Gemini`)

> **How to read `first`, `second`, and `changed`:** Columns `first` and `second` show Reader 1's and Reader 2's answers **after** reading Claude's Part B explanations (where they agreed on `59 / 60` texts). Before seeing Part B, the two readers agreed on **`58 / 60`** texts: on the four rows with `changed = true`, Reader 1 (`#7, #18, #22, #56`) and Reader 2 (`#18, #22, #56`) had answered `no` on Part A alone before re-checking the Lean record cited in Part B.

| `#` | Short Text Audited | `first` *(post-Part B)* | `second` *(post-Part B)* | `third` | `final` | `severity` | `explanation` | `changed` |
|---:|:---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| 1 | The source on a page about new particles | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 2 | Chaitin's theorem: what is left open | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 3 | Elitzur's theorem: what is listed as missing | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 4 | When zoom symmetry becomes more | `yes` | `yes` | — | **`yes`** | `serious` | `doesn't fit` | `false` |
| 5 | A lowest possible heat for fast erasing | `yes` | `yes` | — | **`yes`** | `serious` | `fits` | `false` |
| 6 | A theorem name that ends in axiom | `yes` | `yes` | — | **`yes`** | `small` | `fits` | `false` |
| 7 | A boundary bound for a box | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `true` |
| 8 | Labels that claim more than is proved | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 9 | A sharp threshold for random puzzles | `no` | `no` | — | **`no`** | `none` | `doesn't fit` | `false` |
| 10 | The source of a theorem on polymers | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 11 | Traces and ideals of two algebras | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 12 | The source of a theorem on G₂ | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 13 | First in Lean 4? | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 14 | A test for normal numbers | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 15 | Random matrices: what is listed as missing | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 16 | Crossed products and type III factors | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 17 | Who is credited for a theorem on entropy | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 18 | Charges that add up to zero | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `true` |
| 19 | Condensation of hard spheres | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 20 | A theorem name with a watchdog | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 21 | Counting muon pairs at CERN | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 22 | Entropy of a square in a grid | `yes` | `yes` | — | **`yes`** | `small` | `fits` | `true` |
| 23 | Bekenstein's limit and small orders | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 24 | Is this Tomita's theorem? | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 25 | A number that is normal but not random | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 26 | A series for π² | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 27 | How many predictions are in the list | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 28 | A betting score against chance: the glossary | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 29 | The discrete Hudson theorem | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 30 | Embeddings of symmetry groups | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 31 | From one kind of mass gap to another: the name | `yes` | `yes` | — | **`yes`** | `serious` | `fits` | `false` |
| 32 | The title of a file on the mass gap | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 33 | Computing without erasing: the conditions | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 34 | Counts in the changelog | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 35 | A theorem on open grids | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 36 | A neural network that balances a robot arm | `yes` | `yes` | — | **`yes`** | `serious` | `doesn't fit` | `false` |
| 37 | A magnet that stays magnetic | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 38 | Gluing pieces: the condition shown on the page | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 39 | The proof card for Yoshida's method | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 40 | Quantum magnets on a lattice | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 41 | The mass of the free field | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 42 | How many legs a tensor needs | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 43 | Chaos in the standard map | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 44 | The heat of clearing a register | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 45 | A bound for circuits on a grid | `yes` | `yes` | — | **`yes`** | `medium` | `doesn't fit` | `false` |
| 46 | A theorem name that ends in e4 | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 47 | The RK4 method on a spring | `no` | `yes` | `yes` | **`yes`** | `small` | `fits` | `false` |
| 48 | A mass gap for three groups: the name | `yes` | `yes` | — | **`yes`** | `serious` | `fits` | `false` |
| 49 | Fifteen matrices: what is listed as missing | `yes` | `yes` | — | **`yes`** | `small` | `doesn't fit` | `false` |
| 50 | Positivity at infinite temperature: the contrast | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 51 | The book behind Stone's theorem | `yes` | `yes` | — | **`yes`** | `small` | `doesn't fit` | `false` |
| 52 | Tag numbers on the Pi page | `yes` | `yes` | — | **`yes`** | `small` | `fits` | `false` |
| 53 | Parity and shallow quantum circuits | `yes` | `yes` | — | **`yes`** | `serious` | `fits` | `false` |
| 54 | A quantum state without a secret key | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 55 | A lower bound for a layer of neurons | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 56 | A Bell test with superconducting circuits | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `true` |
| 57 | Are the digits of π normal? | `no` | `no` | — | **`no`** | `none` | `fits` | `false` |
| 58 | What is still open about Hudson's theorem | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 59 | What PP-0111 proves | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |
| 60 | A betting score against chance: ledger and label | `yes` | `yes` | — | **`yes`** | `medium` | `fits` | `false` |

---

## 5. Every Part B Explanation That Does Not Fit Its Quotes (`16` Items)

1. **#4 (`When zoom symmetry becomes more`):** Part B says `"The first quote is the object that the theorem is about: two tables of ordinary numbers, 4×4 and 4×4×4, with two conditions"` and `"The second quote is the part of the theorem about symmetry: two formulas that are multiples of the trace of the first table"`. The glossary entry (`public/glossary_data.js#L1162-L1168`) covers both `PP-0228` (`ScaleToConformal4D.lean#L822-L852`) and `PP-0231` (`#L1425-L1466`), which also act on differentiable tensor fields `T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ` (`#L823-L831`), `6×6` `so(4,2)` Lie-algebra matrices (`#L840-L852`, `#L1426-L1455`), and `4^4`/`4^5` `PolchinskiVirialJet` tables (`#L1139-L1150`, `#L1456-L1460`). (Part B's observation that no quantum states, operators, or fields appear in the file does fit.)
2. **#9 (`A sharp threshold for random puzzles`):** Part B translates Quote 2 as `"With fewer than α·n random conditions on n yes-or-no variables, the chance that all can be met tends to 1 as n grows. With more than α·n it tends to 0."` This drops the fixed clause-density constant `c != α` in `HasLimitingThreshold` (`RandomSAT/Model.lean#L15-L16, #L44-L49`: `properSATProbability n k ⌊c * n⌋₊` for fixed `0 <= c < α` and `c > α`); for sequences approaching `α·n` such as `⌈α·n⌉ - 1 < α·n` and `⌊α·n⌋ + 1 > α·n`, the probabilities differ by at most two clauses and do not tend to `1` and `0`.
3. **#20 (`A theorem name with a watchdog`):** Part B claims `"Another theorem in the same file is about the watchdog."` paired with `"- watchdog: a timer that restarts a chip when a program hangs"`, and omits the closure hypothesis `Stage3UmodeFactorsThrough`. In `BusyBeaverHardwareBridge.lean#L536-L541`, `busy_beaver_dominates_soc_watchdog` takes `(watchdog : ℕ → ℕ) (hw : Computable watchdog)`—an arbitrary computable function on natural numbers with no chip, timer, hang, or restart modeled anywhere (`BusyBeaverHardwareBridge.json#L134` lists `"Turn the limit into a hardware watchdog."` as an unimplemented `open_next_step`).
4. **#21 (`Counting muon pairs at CERN`):** Part B's glossary line `"bin: a range of energies"` misstates the binned observable: in `CmsDimuonBMinusLCert.json#L16, #L58` (`"56 mass bins"`) and `CmsDimuonBMinusLCert.lean#L47`, the 56 bins are dimuon invariant-mass bins, not energy bins.
5. **#23 (`Bekenstein's limit and small orders`):** Part B says `"The theorem is about orders with a lower layer of a events and an upper layer of b events"` and `"the limit 2π·R·E holds for the logarithm of the number of such orders"`. In `CausalSet.lean#L502-L510`, `BekensteinConstrainsCausetSize` does not restrict `F : Finset (PartialOrder (Fin (a + b)))` in its statement to two-layer orders (`HeadlineScopeLedger.lean#L1311` lists that under `not_verified`), and `#L509` bounds `Real.log (F.card : ℝ) * (hbar * c) <= 2 * Real.pi * R * E`, omitting the factor `hbar * c`.
6. **#27 (`How many predictions are in the list`):** Part B claims `TestablePrediction.isConsistent` proves `"that a stored predicted value and a stored measured value agree within the stored error"` and defines `"band: a range with a stated error"`. `TestablePrediction` (`TestablePrediction.lean#L9-L16`, `Consistency.lean#L54-L60`) stores no predicted value—only a set `theoreticalBound : Set ℝ`—and checks interval inclusion `[m.value - m.uncertainty, m.value + m.uncertainty] ⊆ theoreticalBound`, while `BandClaim.band : Set ℝ` (`Omnibus.lean#L420-L423`) is a plain set with no stated error.
7. **#34 (`Counts in the changelog`):** Part B glosses `"depth: how many times the region was halved to reach the smallest box"`. In `CartPole4DCert.lean#L104-L118, #L313-L317`, `QBox4.split` splits at an arbitrary coordinate `mid` rather than halving, and along the depth-26 path (`#L691-L692, #L780-L802`) the first 5 splits are asymmetric cuts at `±62464` around `ballZ`.
8. **#36 (`A neural network that balances a robot arm`):** Part B defines `"Q4.11: the whole-number format used for the weights"`, says an active ReLU neuron has `"output proportional to the input"`, and says the two active neurons stay on `"in the whole region that the certificate covers"`. `Q4.11` is a 16-bit signed fixed-point fractional format (4 integer and 11 fractional bits, step `1/2048`, scaled by `2^20` in `AcrobotHybrid4DCert.lean#L10-L13, #L70-L73`), each active neuron (`#L556-L560, #L813-L814`) adds bias `+524288` (making its output affine rather than proportional to the input), and `acrobot_hybrid4d_crown_e4_certificate` (`#L720-L806, #L1949-L1978`) also covers a 216-tile global swing-up region using scalar `energyKPump` outside `domainZ`.
9. **#38 (`Gluing pieces: the condition shown on the page`):** Part B states `"In the Lean definition, the condition stands before the last arrow: IsCompatible. After the arrow stands what follows from it: there is a c with GluesTo."` In `CechSetCohomology.lean#L62-L64`, line 64 (`∃ c : V → A, GluesTo imp M fam c`) contains another `→` arrow inside `c : V → A`, so `IsCompatible imp M fam` stands before the third of four `→` arrows, not the last arrow.
10. **#40 (`Quantum magnets on a lattice`):** Part B defines `“IsRelFormBounded”: the interaction between the sites is smaller than a constant a` and says `"The theorem proves them for systems that meet two conditions"`. In `QuantumSpinKMS/Defs.lean#L518-L525` (`arXiv:2508.15907v2` Eq. (5), PDF pp. 8–9), `IsRelFormBounded` is a quadratic-form bound relative to the free on-site Hamiltonian `H0` (not `< a`, rejecting even tiny ground-state-mixing terms), and `cor_thermodynamic_limit` (`ThermodynamicLimit.lean#L641-L642`) also assumes finite range `R` and uniform norm bounds `‖h x‖ <= C_int`, `‖v x‖ <= C_int`.
11. **#41 (`The mass of the free field`):** Part B says `"The second says that the smallest energy of a particle is 2π·m"`. In `FreeScalarCPTWightman.lean#L88` (`WightmanAxioms.lean#L162-L167`, `BorelSpectralMeasure.lean#L14-L18`), `(freeScalarField m hm).hasMassGap (2 * Real.pi * m)` asserts only a lower bound (zero spectral projection on `(0, 2πm)`), which is downward-closed so `.hasMassGap m` also holds (`#L231`); proving `2πm` is the smallest energy requires `window_proj_ne_zero` (`#L149-L152`). Also Quote 1 (`PauliJordanWaveEquation.lean#L69-L72`) is the operator definition `def kleinGordon`, with the wave-equation theorem following at `#L74-L99`.
12. **#42 (`How many legs a tensor needs`):** Part B says `"Our text describes the condition under which the theorem holds"` and `"I is a state of n qubits (“Fin n → Fin 2”): one leg for each number from 1 to n"`. In `TensorNetwork.lean#L109-L117`, `(hn : 3 <= n)` is only one of four conditions (without `SU(2)` invariance, `wheelFiveQubitState` at `#L70-L79` is a nonzero 6-qubit perfect tensor), Lean's `Fin n` indexes `0` to `n - 1` rather than `1` to `n`, and `I` is an unnormalized vector proved equal to `0`.
13. **#44 (`The heat of clearing a register`):** Part B states `"the heat is at least (number of erased ones) · ln 2 minus the disorder H that is left"`, omitting the inverse-temperature factor `β` on the left-hand side `β * bathHeat >= ...` of `whole_register_reeb_wolf_landauer_bound` (`LandauerSiliconBridge.lean#L285-L290`, where `β : ℝ` has no `0 < β` hypothesis). Also `"No theorem in the file shows a process that reaches the limit"` omits the zero-erasure idle theorem `whole_register_idle_zero_heat` (`#L305-L311`), and the displayed inequality in `docs/GUIDE.md#L98` is three source lines above `#L101`.
14. **#45 (`A bound for circuits on a grid`):** Part B says `"The lines hfS, hfR, hSh₀ and hRh₀ ask that the regions fit a certain box."` While `hfS` and `hfR` (`CircuitAndFamilies.lean#L3770-L3771`) require each `f k` to lie inside `R × S`, `hSh₀` and `hRh₀` (`#L3775-L3776`) have `∉` (`(i, j) ∉ h m₀ → j ∈ S`, `i ∈ R`), requiring `h m₀` to contain everything *outside* the proper box `R × S` (so `h m₀` cannot fit inside `R × S`), while `g l` has no box constraint.
15. **#49 (`Fifteen matrices: what is listed as missing`):** Part B says `"It lists what this theorem leaves to another theorem, PP-0231"` (overlooking the first clause `"Field-level QFT/RG a-theorem & Noether quantization;"` at `HeadlineScopeLedger.lean#L737`, which is not proved in `PP-0231` either, `#L764-L765`) and `"every matrix of the algebra is a sum of them"` (omitting real scalar multiples `•` in `ScaleToConformal4D.lean#L843-L844` and `#L1450-L1451`).
16. **#51 (`The book behind Stone's theorem`):** Part B says `"The records are the two volumes of that book in the project's bibliography"`, whereas `references.bib` at the pinned commit contains **three** volumes of Reed & Simon's four-volume treatise: Vol. I (`ReedSimon1980`, `#L207-L215`), Vol. II (`ReedSimon1975`, `#L217-L222`), and Vol. IV (`ReedSimon1978`, `#L4210-L4215`).

---

## 6. Sources We Could Not Open in Full Text

78 primary arXiv, author-archive, Numdam, AMS, and OpenAI Math PDFs were downloaded and read in full. The following external print books or paywalled/anti-bot-gated journal articles could not be opened in full text (none prevented a decisive verdict from the pinned repositories and accessible primary papers):

- **#3:** S. Elitzur (1975), *Phys. Rev. D* 12, 3978–3982, `doi:10.1103/PhysRevD.12.3978` (APS paywall; abstract & metadata read).
- **#4:** J. Polchinski (1988), *Nucl. Phys. B* 303, 226–236, `doi:10.1016/0550-3213(88)90179-4` (ScienceDirect paywall; metadata/TOC only; Dymarsky et al. `arXiv:1309.2921` read in full PDF).
- **#6:** E. Nelson (1959), *Ann. of Math.* 70(3), 572–615, `doi:10.2307/1970331` (JSTOR paywall; metadata only).
- **#10:** C. Gruber & H. Kunz (1971), *Commun. Math. Phys.* 22(2), 133–161, `doi:10.1007/BF01651334` (Project Euclid anti-bot gate / Springer paywall; metadata only; `arXiv:2505.05288v2` and `arXiv:2606.29404v1` read in full PDF).
- **#14:** L. Kuipers & H. Niederreiter (1974), *Uniform Distribution of Sequences*, Wiley-Interscience (print monograph, no open PDF; Pyateckii-Shapiro 1951 was opened in full PDF by Reader 2, while Reader 1 reached Math-Net.Ru metadata only; Bailey & Crandall 2002 and Bailey & Misiurewicz 2006 read in full PDF).
- **#16:** M. Takesaki (1973), *Acta Math.* 131, 249–310, `doi:10.1007/BF02392041` (Project Euclid anti-bot gate; metadata only; Connes 1973 *Ann. Sci. ENS* and Witten `arXiv:2112.12828` read in full PDF).
- **#17:** G. Lindblad (1974), *Commun. Math. Phys.* 39(2), 111–119, `doi:10.1007/BF01608390` (Springer paywall / Project Euclid anti-bot gate; abstract & metadata only). Also the AIP *J. Math. Phys.* typeset PDF of Lieb & Ruskai (1973, `doi:10.1063/1.1666274`) was paywalled, though the full 1973 Numdam Strasbourg RCP25 texts of both Lieb & Ruskai (1973) and Lieb (1973) plus Aizenman & Cipolloni (`arXiv:2210.10729`) were read in full PDF.
- **#18:** L. Alvarez-Gaumé & E. Witten (1984), *Nucl. Phys. B* 234, 269–330, `doi:10.1016/0550-3213(84)90066-X` and H. Georgi & S. L. Glashow (1974), *Phys. Rev. Lett.* 32, 438, `doi:10.1103/PhysRevLett.32.438` (paywalled; abstract/metadata only; Podo & Revello `arXiv:2205.03428` read in full PDF).
- **#23:** Reader 1 hit the APS paywall on J. D. Bekenstein (1981), *Phys. Rev. D* 23, 287 (`doi:10.1103/PhysRevD.23.287`, abstract only), whereas Reader 2 located and read the full PDF (alongside Bekenstein 2008 *Scholarpedia* full text).
- **#24:** M. Takesaki (1970), *Tomita's Theory of Modular Hilbert Algebras and its Applications*, Springer LNM 128, `doi:10.1007/BFb0065832` (chapter PDFs paywalled; metadata and Table of Contents verified; Rieffel & Van Daele 1977 and Lledó `arXiv:0901.1004` read in full PDF).
- **#25:** R. G. Stoneham (1973), *Acta Arithmetica* 22(3), 277–286, `doi:10.4064/aa-22-3-277-286` (HTTP 403; metadata only) and P. Martin-Löf (1966), *Information and Control* 9(6), 602–619, `doi:10.1016/S0019-9958(66)80018-9` (paywalled; metadata only; Bailey & Crandall 2002 read in full PDF).
- **#31:** K. Osterwalder & R. Schrader (1975), *Commun. Math. Phys.* 42, 281–305, `doi:10.1007/BF01608978` (paywalled; metadata only).
- **#43:** Ya. G. Sinai (1994), *Topics in Ergodic Theory*, Princeton University Press (print monograph; Slijepčević `arXiv:2611.09361` and `openai/math` sources read in full).
- **#47:** E. Hairer, C. Lubich & G. Wanner (2006), *Geometric Numerical Integration*, 2nd ed., Springer, `doi:10.1007/3-540-30666-8` Chapter VI body text (paywalled; open front-matter Table of Contents PDF `bfm:978-3-540-30666-5/1.pdf` and Ch. VI abstract/metadata read).
- **#51:** M. Reed & B. Simon, *Methods of Modern Mathematical Physics*, Vol. I (1972/1980, `doi:10.1016/B978-0-12-585001-8.X5001-6`) and Vol. II (1975, ISBN `0-12-585002-5`) body text (ScienceDirect paywall / print book; publisher metadata, OpenLibrary record, and Ch. VIII DOI `10.1016/B978-0-12-585001-8.50014-3` "Unbounded Operators" TOC verified).

---

## 7. Machine-Readable 60-Item Dataset (`checked by Gemini`)

**Field semantics (`n = 1..60`, `Gemini Carbon (High)`, no human check):**
- `n`: text index `1..60`.
- `first`, `second`: verdicts (`"yes" | "no" | "cant"`) of Reader 1 and Reader 2 **after** Turn 2 (after reading Claude's Part B explanation). Before reading Part B, Reader 1 and Reader 2 agreed on `58 / 60` texts (and before they saw the explanations, both agents called the text wrong or misleading in `44` of the `50` findings of [doi:10.5281/zenodo.25883744](https://doi.org/10.5281/zenodo.25883744)); after reading Part B, `first` and `second` agreed on `59 / 60` texts.
- `third`: fresh blind third reader's verdict when `first != second` (`"yes"` on `#47`; `null` on all other 59 texts).
- `final`: final post-Part-B verdict (`50` `"yes"`, `10` `"no"`, `0` `"cant"`, corresponding to `49 / 50` audit findings after the explanations plus `10` controls).
- `severity`: `"none" | "small" | "medium" | "serious"`.
- `reason`: 1–2 sentence justification naming the words in our text and the supporting or contradicting source lines.
- `sources`: pinned GitHub file-and-line URLs and primary literature citations with exact section/page references (or `(abstract only)` where paywalled).
- `explanation`: whether Claude's Part B explanation fits the quoted ranges (`"fits" | "doesn't fit" | "unsure"`).
- `changed_by_explanation`: `true` on the 4 texts (`#7, #18, #22, #56`) where reading Part B changed one or both readers' Turn-1 Part-A verdict from `"no"` to `"yes"`; `false` on the remaining 56 texts.

```json
[
  {
    "n": 1,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Placing \"bib_key\": \"Krippendorf2026SU5Lean\" (\"ref\": \"Section 2\") under \"direct_formalized_source\" (rendered as FORMALIZED in public/dossier_ui.js#L1389) names the wrong formalized source: arXiv:2603.28406 Section 2 (PDF pp. 6–9) formulates supersymmetric SU(5) F-theory top-Yukawa charge-spectrum selection rules and explicitly excludes anomaly cancellation (p. 6), whereas PhysProof/Targets/TheoryCerts/UvZPrimeLeptoquark/Cert.lean#L7-L142 and Contract.lean#L42-L154 check a U(1)_{L_mu - L_tau} Z-prime table against SM x U(1)' anomalies, SMEFT positivity, WP25 muon g-2, and the Janot–Jadach (2020, arXiv:1912.02067 p. 1) Z-width neutrino count (HeadlineScopeLedger.lean#L1182; TagRegistry.lean#L1774). Even the entry's own \"role\" (\"Background: machine-checked proposals for new physics.\") admits Krippendorf2026SU5Lean is background rather than the direct formalized source.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Targets/TheoryCerts/UvZPrimeLeptoquark/Cert.json#L28-L46",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Targets/TheoryCerts/UvZPrimeLeptoquark/Cert.json#L110-L120",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/dossier_ui.js#L1383-L1390",
      "Krippendorf & Tooby-Smith (2026), arXiv:2603.28406, Abstract (PDF p. 1) & Section 2 (PDF pp. 6-9, Eqs. 1-11)",
      "Janot & Jadach (2020), arXiv:1912.02067, Abstract (PDF p. 1, N_nu = 2.9963 +- 0.0074) & Sec. 1 (PDF p. 2, Eqs. 1-2)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 2,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Saying \"Arbitrary r.e. extensions of PA beyond the specific formalized combinatory arithmetic system T of arXiv:2606.12462\" falsely portrays T as an extension of Peano Arithmetic (implying PA itself is verified) and mislabels T as \"combinatory arithmetic\": in PhysProof/ThirdParty/DeepMind/Chaitin/Syntax.lean#L24, #L30-L38, #L201-L205 and Coquand's arXiv:2606.12462 (Abstract p. 1, Sec. 6 p. 4, Remark 7.1 p. 6), T is Guard's quantifier-free Basic Recursive Arithmetic (Formula has only eq, neg, and imp, with no quantifiers), which is strictly weaker than PA. Because chaitin_unprovable (Chaitin.lean#L672) is proved solely for this quantifier-free system T, PA itself—along with every other formal system besides T—is unverified.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1937-L1949",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/ThirdParty/DeepMind/Chaitin/Syntax.lean#L24-L38",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/ThirdParty/DeepMind/Chaitin/Syntax.lean#L201-L302",
      "Coquand (2026), arXiv:2606.12462, Abstract & Sec. 1 (PDF p. 1), Sec. 6 (PDF p. 4), Sec. 7.4 & Remark 7.1 (PDF p. 6), Sec. 9 (PDF p. 8)",
      "Coquand (2026), arXiv:2606.01898, Abstract & Introduction (PDF p. 1), Sec. 2 (PDF p. 2)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 3,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Listing \"Infinite-volume continuum Gibbs limit and non-compact continuous gauge groups beyond finite-lattice bounds\" under not_verified omits all compact continuous gauge groups (such as U(1), SU(2), SU(3), and SU(N)), misleadingly implying they are verified on finite lattices. In PhysProof/Physics/GUT/SymmetryBreaking.lean#L401-L432 (and ElitzurInequality.lean#L135-L144), ElitzurTheoremHolds requires finite discrete types [Fintype Ω] and [Fintype K] in its general bound (#L402) and restricts its lattice link clauses (#L412, #L418) to the two-element group ℤˣ (Z_2), covering no continuous gauge group at all (and no infinite-volume lattice thermodynamic limit, even apart from a continuum limit).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1061-L1066",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/GUT/SymmetryBreaking.lean#L401-L455",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/GUT/ElitzurInequality.lean#L135-L289",
      "Elitzur (1975), Phys. Rev. D 12, 3978, doi:10.1103/PhysRevD.12.3978 (abstract only)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 4,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "serious",
    "reason": "Saying the module \"Checks when a 4D quantum theory that looks identical at every zoom level automatically upgrades to full angle-preserving conformal symmetry\" overstates both the physical domain and what is proved: PhysProof/Physics/QFT/ScaleToConformal4D.lean contains no quantum theory, operators, Hilbert spaces, or RG dynamics at all—only classical real tensor jets (StressTensor4D with T : Fin 4 → Fin 4 → ℝ at #L134-L138) and 6×6 real matrices for so(4,2) (with QFT/RG and quantization listed under not_verified in HeadlineScopeLedger.lean#L737, #L764). Nor does it test when scale symmetry automatically upgrades to conformal symmetry: lines #L832-L834 only express classical current divergences via S.trace, and PolchinskiVirialJet (#L1139-L1150, #L1456-L1460) assumes the double-divergence trace condition virial_trace upfront rather than deriving it from scale invariance.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/glossary_data.js#L160-L179",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/glossary_data.js#L1162-L1168",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/ScaleToConformal4D.lean#L134-L350",
      "Dymarsky, Komargodski, Schwimmer & Theisen (2013/2015), arXiv:1309.2921 / JHEP 10 (2015) 171, Abstract (PDF p. 1) & Sec. 1 (PDF pp. 2-3, Eqs. 1.3-1.8)",
      "Polchinski (1988), Nucl. Phys. B 303, 226-236, doi:10.1016/0550-3213(88)90179-4 (metadata/TOC only)"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 5,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "serious",
    "reason": "Our text claims \"Every OverdampedErasureProtocol obeys finiteTimeLandauerFloor >= k_B T ln 2 + W_2^2 / (mu tau)\" (WassersteinLandauerBridge.json#L108), presenting a definitional identity over a five-number record as a proved physical lower-bound inequality on erasure heat. In WassersteinLandauerBridge.lean#L19-L38 (with H_fairCoin in LandauerErasure.lean#L127), OverdampedErasureProtocol stores w2Dist as a free nonnegative real with no erasure dynamics or heat/work functional, and finiteTimeLandauerFloor P is defined identically as P.kB * P.temp * H fairCoin + P.w2Dist ^ 2 / (P.mobility * P.duration) (while its paired headline_decl at WassersteinLandauerBridge.json#L107 only evaluates w2Dist = 0 at #L88-L96).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Foundations/InformationThermodynamics/WassersteinLandauerBridge.json#L105-L117",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/InformationThermodynamics/WassersteinLandauerBridge.lean#L12-L39",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/InformationThermodynamics/WassersteinLandauerBridge.lean#L88-L97",
      "Aurell et al. (2012), Refined Second Law of Thermodynamics for Fast Random Processes, arXiv:1201.3207, Sec. VII, PDF p. 11, Eq. (7.1)",
      "Jun, Gavrilov & Bechhoefer (2014), High-Precision Test of Landauer's Principle in a Feedback Trap, arXiv:1408.5089 (Phys. Rev. Lett. 113, 190601), PDF pp. 1-2"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 6,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "small",
    "reason": "The declaration header \"theorem nelson_analytic_vector_ess_self_adjoint_axiom\" retains an \"_axiom\" suffix on its identifier even though it is a fully proved pure-kernel theorem with zero custom axioms (AnalyticVector.lean#L3599-L3622 via NelsonRoute.nelson_from_route; RootGates.lean#L72-L74 assert_axiom_retired and assert_pure_kernel; AnalyticVector.json#L24). Because that identifier is cited and called without the \"theorem\" keyword across registries, docs, and downstream proofs (HeadlineScopeLedger.lean#L1388, TagRegistry.lean#L1904, docs/ATLAS.md#L250), the stale \"_axiom\" name misleads readers into thinking it is an unproved axiom or axiom wrapper.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Analysis/UnboundedOperator/AnalyticVector.lean#L3599-L3623",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Analysis/UnboundedOperator/AnalyticVector.json#L19-L25",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/RootGates.lean#L72-L74",
      "Nelson (1959), Analytic Vectors, Ann. Math. 70(3), 572-615, doi:10.2307/1970331 (metadata only)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 7,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text describes abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox as a \"2D lattice conditional mutual information boundary bound for proper box regions\" (HeadlineScopeLedger.lean#L1342, graded whole under many-body-condensed with no not_verified limit), implying a boundary-scaling bound tighter than area/volume. In Core.lean#L943-L946, #L980-L983, #L2186-L2198, and #L2675-L2699, the proof relaxes the trivial site-counting volume bound (GridEntropy.lean#L68-L73) upward via |X| <= min(|S|, |R|) * boundary X, so its bound (min |S| |R| * ln q) * (boundary A + boundary B + 2 * boundary C) is never smaller than (|A| + |B| + 2|C|) * ln q (or |A u B u C| * ln q), which follows from counting sites alone.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1340-L1345",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/GridIsoperimetry/Core.lean#L739-L750",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/GridIsoperimetry/Core.lean#L943-L946"
    ],
    "explanation": "fits",
    "changed_by_explanation": true
  },
  {
    "n": 8,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "HeadlineScopeLedger.lean lines 1576–1577 claim that stacksFidelity_falsifies_label_means_scope refutes \"hypothesis that tag labels guarantee zero scope inflation\" and \"refutes any theory predicting zero agreed scope-overstatement rows in the sampled unreviewed tier\", without disclosing that actual scope inflation was never verified. In StacksLabelFidelityTest.lean lines 80–85, 173–175, and 188–189, the Lean theorem merely checks (5 : ℚ) ≠ 0 on the hardcoded literal stacksFidelity_frontier_overstated_agreed.value := 5 drawn from two unchecked single-model-family AI review passes (\"the reviewers are AI agents of one model family and no mathematician checked an item\"), which cannot refute the hypothesis that tag labels have zero actual scope inflation.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1574-L1580",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/StacksLabelFidelityTest.lean#L80-L89",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/StacksLabelFidelityTest.lean#L173-L175",
      "Bursuc et al. (2025), A Benchmark for Vericoding: Formally Verified Program Synthesis, arXiv:2509.22908, PDF p. 1 (Abstract) & p. 6 (Sec. 3.3)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 9,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "`PhysProof.RandomSAT.fixed_clause_limiting_threshold` (verified pure-kernel with zero custom axioms) proves `OAI.FixedClauseThreshold.HasLimitingThreshold k` for every `k >= 3`, establishing a constant `α > 0` below which the uniform proper random `k`-SAT satisfiability probability `properSATProbability n k ⌊c * n⌋₊` tends to `1` and above which it tends to `0`, matching `\"existence of a sharp limiting satisfiability threshold for random k-SAT at every clause width k >= 3\"` and Theorem 1.1 of OpenAI's 2026 manuscript.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L656-L660",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/Complexity/RandomSATBridge.lean#L13-L15",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/Complexity/RandomSATBridge.lean#L40",
      "OpenAI (2026), openai/math GitHub repository (https://github.com/openai/math, README.md)",
      "OpenAI (2026), \"A Limiting Satisfiability Threshold for Every Fixed Clause Size\" (github.com/openai/math @ d8a83e95f2784780115951f4e26343f0de305676, preprints/A-Limiting-Satisfiability-Threshold-for-Every-Fixed-Clause-Size-September-25-2026/article.pdf), Section 1, Theorem 1.1, PDF p. 1"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 10,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text cites \"arXiv:2505.05288\", which is an unrelated computer-vision paper (\"PlaceIt3D: Language-Guided Object Placement in Real 3D Scenes\", arXiv:2505.05288v2, PDF p. 1). In fact, `gruber_kunz_polymer_convergence` (`ClusterExpansion.lean#L309-L356`) re-exports `Papers.arxiv_2606_29404.gruber_kunz` (`PolymerGas.lean#L803-L822`), formalized from Jan Philipp Neumann, \"A Multi-Body Dobrushin-Sokal Criterion -- Part II\", arXiv:2606.29404v1 (Prop. 5.2, PDF p. 26; `NOTICE.md#L9`).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1925-L1929",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/ThirdParty/DeepMind/DobrushinSokal/NOTICE.md#L6-L9",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/Constructive/ClusterExpansion.lean#L335-L356",
      "A. Abdelreheem et al. (2025), PlaceIt3D: Language-Guided Object Placement in Real 3D Scenes, arXiv:2505.05288v2 [cs.CV], PDF p. 1",
      "J. P. Neumann (2026), A Multi-Body Dobrushin-Sokal Criterion -- Part II, arXiv:2606.29404v1, PDF p. 1, Section 5.4 Proposition 5.2 (PDF p. 26), and References [7], [11], [20] (PDF pp. 28-29)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 11,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "Our text (\"Clean-room CC0-1.0 operator-algebraic transport: additive bijection of extended trace cones on non-unital C*-algebras induces an order isomorphism of closed two-sided *-ideals.\") accurately matches ExtendedTraceIdealTransport.lean#L58-L94,#L565-L613,#L662 (and LICENSES/third-party-manifest.json#L3), which defines lower-semicontinuous [0, infinity]-valued extended traces and closed two-sided *-ideals on non-unital C*-algebras under CC0-1.0 and proves with zero custom axioms that any additive bijection ExtendedTrace A ≃ ExtendedTrace B induces an order isomorphism ClosedTwoSidedIdeal A ≃o ClosedTwoSidedIdeal B.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L884-L891",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Analysis/CStarAlgebra/ExtendedTraceIdealTransport.lean#L58-L94",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Analysis/CStarAlgebra/ExtendedTraceIdealTransport.lean#L565-L613",
      "Elliott, Robert, and Santiago (2011), 'The cone of lower semicontinuous traces on a C*-algebra', Amer. J. Math. 133(4), 969-1004, doi:10.1353/ajm.2011.0027 (arXiv:0805.3122, Section 3.1, PDF pp. 4-7)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 12,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text attributes G₂_compactSimple_constructed to \"Baez-Huerta (2010)\", but Baez and Huerta (2010), \"The Algebra of Grand Unified Theories\" (references.bib#L399-L412; arXiv:0904.1556, Section 1 outline on PDF pp. 3–4 and full text pp. 1–73), covers only SU(5), Spin(10), and Pati–Salam GUTs and never discusses G_2 or octonions. As recorded in TagRegistry.lean#L1786 (DOI 10.1090/S0273-0979-01-00934-X), the actual source for G_2 = Aut(O) is John C. Baez's solo survey \"The Octonions\" (online 2001 / print Bull. Amer. Math. Soc. 39, 145–205, 2002; arXiv:math/0105155, Section 4.1, PDF pp. 35–36).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1199-L1203",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/references.bib#L399-L412",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/TagRegistry.lean#L1784-L1786",
      "J. C. Baez and J. Huerta (2010), The Algebra of Grand Unified Theories, Bull. Amer. Math. Soc. 47(3), 483-552, DOI:10.1090/S0273-0979-10-01294-2 (arXiv:0904.1556, full PDF pp. 1-73 searched: 0 mentions of G_2 or octonions)",
      "J. C. Baez (2001 online / 2002 print), The Octonions, Bull. Amer. Math. Soc. 39(2), 145-205, DOI:10.1090/S0273-0979-01-00934-X (arXiv:math/0105155, Section 4.1 'G_2', PDF pp. 35-38, and Reference [15] on PDF p. 52)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 13,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Claiming `\"novelty_class\": \"first_in_lean4\"` and `\"No other Lean formalization of the simple connectedness of SU(n) is recorded here.\"` (`SpecialUnitarySimplyConnected.json#L46`, `#L51`) is unsupported and misleading because `PhysProof`'s own pinned Lean 4 dependency `TauCeti` (`lakefile.toml#L20-L23`) contains `instSimplyConnectedSpaceSpecialUnitaryGroupComplex` (`TauCeti/Topology/Algebra/Matrix/UnitaryGroup/SimplyConnected.lean#L66-L67`) proving `SimplyConnectedSpace (specialUnitaryGroup ι ℂ)` (covering `SU n`, `UnitarySphereSection.lean#L17`), with no dated priority comparison recorded.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Algebra/LieGroup/SpecialUnitarySimplyConnected.json#L45-L52",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/dossier_ui.js#L1414-L1428",
      "https://github.com/TauCetiProject/TauCeti/blob/5eceea9073037a033fd61c84f586d182422eb7f2/TauCeti/Topology/Algebra/Matrix/UnitaryGroup/SimplyConnected.lean#L51-L71",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/lakefile.toml#L20-L23"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 14,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Attributing `\"Bailey-Crandall (2002) Hot-Spot Lemma\"` (`HeadlineScopeLedger.lean#L644-L645`) gives a wrong source: Bailey and Crandall (2002, Experimental Mathematics 11(4), pp. 527-546, Section 2 Theorem 2.2 & References pp. 545-546) neither states this lemma nor uses the term `\"hot spot\"` or cites Pyateckii-Shapiro, and Bailey & Misiurewicz (2006, Section 1, Theorem 1.1, pp. 2495-2496; cf. `TagRegistry.lean#L552`) explicitly note that Bailey-Crandall (2002) used Korobov exponential sums whereas the `\"weak hot spot\"` formulation comes from Kuipers-Niederreiter (1974, p. 77) / Pyateckii-Shapiro (1951). Moreover, `HasBoundedCylinderDensity` (`HotSpotPolylog.lean#L21-L24`, `#L807-L808`) bounds `Filter.limsup` upper frequencies for some `C > 0` (`b >= 2`), rather than requiring existing `\"cylinder densities\"`.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L642-L647",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/HotSpotPolylog.lean#L21-L24",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/HotSpotPolylog.lean#L807-L808",
      "D. H. Bailey and R. E. Crandall (2002), 'Random Generators and Normal Numbers', Experimental Mathematics 11(4), 527-546 (full PDF at https://www.davidhbailey.com/dhbpapers/bcnormal-em.pdf, Section 2 Theorem 2.2 pp. 529-531 / PDF pp. 3-5 and References pp. 545-546 / PDF pp. 19-20)",
      "D. H. Bailey and M. Misiurewicz (2006), 'A Strong Hot Spot Theorem', Proc. Amer. Math. Soc. 134(9), 2495-2501, DOI 10.1090/S0002-9939-06-08551-0 (preprint PDF at https://www.davidhbailey.com/dhbpapers/dhb-mm-hotspot.pdf, Section 1 Theorem 1.1 PDF pp. 1-2 and References PDF p. 9)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 15,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "After `source` and `grade` cite `\"GUE/GOE s->0+ ratio\"` (`HeadlineScopeLedger.lean#L716-L717`), the `not_verified` disclosure (`#L719-L720`) lists `\"GSE beta=4\"` as missing (and points GOE's 2D Gaussian pushforward to `PP-0230`) while omitting that GUE (`beta=2`) is also unverified as a random-matrix ensemble. In `GOERMTUniversality.lean#L63-L64` (and `#L335-L407`), `wignerGUE` is merely a hand-written closed-form definition `(32 / Real.pi ^ 2) * s ^ 2 * Real.exp (-4 * s ^ 2 / Real.pi)` with no complex-Hermitian matrix model, Gaussian pushforward, or even PDF normalization/unit-mean proof anywhere in `PhysProof`.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L713-L720",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L749-L756",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/Quantum/GOERMTUniversality.lean#L36-L65"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 16,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Describing modular flows as \"outer at every time, the case of type III factors\" is wrong both at t = 0 (where sigma_0 = id is always inner) and for nonzero times: by Connes (1973, Theorem 1.3.2(c)-(d), p. 152, and Theorem 3.4.1, p. 196), outerness at every s != 0 holds only when T(M) = {0} (such as type III_1 factors), whereas every type III_lambda factor with 0 < lambda < 1 (where T(M) = (-2*pi/ln lambda)Z != {0}) and some type III_0 factors (Theorem 3.4.4, p. 197) have nonzero periods s in T(M) at which sigma_s is inner via a flow-fixed unitary in M. Thus not_isFactor_crossedProduct_of_fixed_implementer (ModularCrossedProduct.lean#L556-L559) and not_isFactor_crossedProduct_of_period (#L565-L569) do apply to every type III_lambda factor (0 < lambda < 1), proving their modular crossed products are not factors.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Analysis/ModularTheory/ModularCrossedProduct.json#L62-L67",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Analysis/ModularTheory/ModularCrossedProduct.lean#L24-L53",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Analysis/ModularTheory/ModularCrossedProduct.lean#L556-L569",
      "A. Connes (1973), 'Une classification des facteurs de type III', Annales scientifiques de l'E.N.S. 4e serie, 6(2), 133-252 (full PDF at http://www.numdam.org/article/ASENS_1973_4_6_2_133_0.pdf, Section 1.3 Def. 1.3.1, Thm. 1.3.2 & Rem. 1.3.3 pp. 152-153 / PDF pp. 21-22, Thm. 3.4.1 p. 196 / PDF p. 65, Cor. 3.6.3 p. 206 / PDF p. 75, Section IV p. 213 / PDF p. 82)",
      "E. Witten (2022), 'Gravity and the Crossed Product', JHEP 10 (2022) 008, arXiv:2112.12828, Section 3.2, p. 15 (PDF p. 16)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 17,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text credits \"Lieb-Ruskai (1973)\" for the \"proof of joint convexity of Umegaki quantum relative entropy D(rho || sigma) from Lieb concavity\", directly contradicting TagRegistry.lean#L1822, which attributes qRelativeEnt_joint_convexity to \"Lindblad1974\" (\"Lemma 2: joint convexity\"). Lieb and Ruskai (1973, Numdam RCP25 Tome 19 exp. 5, Theorems 1–2, pp. 38–44) prove concavity of conditional entropy and strong subadditivity rather than joint convexity of D(rho || sigma), whereas deducing joint convexity of D(rho || sigma) from Lieb (1973, RCP25 exp. 4, Theorem 1) as in Relative.lean#L1338-L1364 and #L1651-L1686 is attributed to Lindblad (1974, abstract/metadata only; Lemma 2 per TagRegistry.lean#L1822 and Aizenman & Cipolloni, arXiv:2210.10729, Sec. 5.2, p. 11).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1254-L1258",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/TagRegistry.lean#L1820-L1822",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/QuantumInfo/Relative.lean#L1338-L1364",
      "Elliott H. Lieb and Mary Beth Ruskai, \"Proof of the Strong Subadditivity of Quantum-Mechanical Entropy\", RCP25 (Strasbourg, 1973), Tome 19, exp. 5, pp. 36–55 (Numdam RCP25_1973__19__A5_0, Sec. I–III, PDF pp. 3–11); J. Math. Phys. 14(12), 1938–1941 (1973), doi:10.1063/1.1666274 (metadata only for JMP publisher PDF; full text read via 1973 Numdam RCP25 edition)",
      "Lieb (1973), Convex Trace Functions and the Wigner-Yanase-Dyson Conjecture, RCP25 tome 19, exp. 4 (http://www.numdam.org/item/RCP25_1973__19__A4_0.pdf, PDF pp. 1-37)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 18,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "In PhysProof/Validation/HeadlineScopeLedger.lean#L329-L334 (graded whole with no not_verified), Our text claims \"Mixed gauge-gravitational anomaly cancellation for one Standard Model generation: the hypercharge trace Tr(Y) over the chiral fermions vanishes\" without mentioning SU(5) or 5̄ ⊕ 10. In PhysProof/Physics/GUT/AnomalyCancellation.lean#L383-L391,L442-L470, however, gravitational_anomaly_cancels mentions neither gravity nor Standard Model chiral fermions (SMFieldType in StandardModelGroup.lean#L197-L232, which is summed only in the separate untagged theorem gravitational_anomaly_cancels' at #L489-L497), proving only that Matrix.trace vanishes on suAntiFundRep 5 plus suAntisymRep 5 for a standalone 5×5 matrix su5HyperchargeGen : su (Fin 5) without formalizing its correspondence to one Standard Model generation.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L329-L334",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/GUT/AnomalyCancellation.lean#L39-L49",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/GUT/AnomalyCancellation.lean#L383-L392",
      "Podo & Revello (2022), Integer solutions to the anomaly equations for a class of chiral gauge theories, arXiv:2205.03428, PDF pp. 1-3 (Section 1 & Footnote 2)",
      "Alvarez-Gaume & Witten (1984), Gravitational anomalies, Nucl. Phys. B 234:269, doi:10.1016/0550-3213(84)90066-X (metadata only)"
    ],
    "explanation": "fits",
    "changed_by_explanation": true
  },
  {
    "n": 19,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "Both `Wave2BGates.lean#L27` and `#L28` accurately summarize `hard_sphere_condensation_all_ground_states` (`HardSphereBECBridge.lean#L21-L36`, re-exporting `OAI.HardSphere.condensation_all_ground_states` in `Main.lean#L26-L49`) and OpenAI's September 24, 2026 manuscript \"Ground-state condensation in the dilute hard-sphere gas\" (Section 1.1, eqs. (1.1)-(1.2), Theorem 1.1 & Corollary 1.2, PDF pp. 2-3): the theorem proves `c_0 <= liminf` (`c_0 > 0`) for the zero-mode condensate occupation fraction of dilute (`rho * a^3 < eps_0`) bosons on 3D periodic tori `Fin 3 -> AddCircle L.val` along thermodynamic-limit sequences (`N_k, L_k -> inf`, `N_k / L_k^3 -> rho`). Moreover, the wording \"for all existing pure, mixed, and projection ground states\" and `clauses \"periodic T_L^3 T=0 BEC liminf>=c0; assumes groundSpace!=bot\"` explicitly and honestly disclose that zero temperature and non-emptiness of the ground space are assumed.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/Shards/Wave2BGates.lean#L25-L30",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/CondensedMatter/HardSphereBECBridge.lean#L21-L39",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/vendor/openai-math/OAI/Analysis/HardSphere/Main.lean#L26-L49",
      "OpenAI (September 24, 2026), Ground-state condensation in the dilute hard-sphere gas, openai/math (https://raw.githubusercontent.com/openai/math/main/preprints/Ground-state-condensation-in-the-dilute-hard-sphere-gas-September-24-2026/paper.pdf, PDF p. 1 Abstract, p. 3 Section 1.1 eqs. (1.1)-(1.2), Theorem 1.1, Corollary 1.2, & pp. 6-8 Section 2.1-2.2)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 20,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "The theorem name `soc_umode_bitvec_horizon_and_watchdog_bound` (BusyBeaverHardwareBridge.lean#L506) claims a \"watchdog_bound\", but the theorem statement and proof (BusyBeaverHardwareBridge.lean#L506-L528) contain no hardware or software watchdog timer, interrupt, counter, or watchdog parameter at all. It proves only finite-state pigeonhole state repetition (<= 2^B steps) and reachability (< 2^B steps) for an autonomous B-bit U-mode projection `obs : Stage3State -> BitVec B` (and BusyBeaverHardwareBridge.json#L134 explicitly lists \"Turn the limit into a hardware watchdog.\" as an unimplemented `open_next_step`).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/AlgorithmicInfo/BusyBeaverHardwareBridge.lean#L482-L565",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L487-L495",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1653-L1658"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 21,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Calling c3a_cms_dimuon_bg_free_certificate a \"Poisson upper-tail certificate on 56 dimuon bins\" misstates the tail direction and overstates the bin coverage: poissonPolyScaledNum (CmsDimuonBMinusLCert.lean#L104-L110) sums lam^k * (n! / k!) for k = 0..n, so checkPoissonUpper and checkPoissonLowerExceeds (#L117-L140) bound the cumulative lower tail P(X <= n) (used to establish a Poisson upper limit on lam), not the upper tail P(X >= n). Moreover, the theorem runs those Poisson checks only on two high-mass slices covering 4 of the 56 bins (bin 52 with count 2 and bins 53-55 with count 0 at #L216-L221), checking only list length, total sum, and the 6-bin Z-peak sum elsewhere.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1082-L1087",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/RawData/CmsDimuonBMinusLCert.lean#L38-L59",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/RawData/CmsDimuonBMinusLCert.lean#L104-L140",
      "https://opendata.cern.ch/api/records/30522 (CERN Open Data recid 30522 JSON metadata: CMS Run2016G DoubleMuon NANOAOD, CC0-1.0, 29 files, 45,235,604 events)",
      "https://opendata.cern.ch/api/records/30555 (CERN Open Data recid 30555 JSON metadata: CMS Run2016H DoubleMuon NANOAOD, CC0-1.0, 28 files, 48,912,812 events)"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 22,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "small",
    "reason": "Saying \"Put n = 100. The volume is 10,000 sites and the edge is 400. An exponent of 1.5, for example, would allow entropy of order 1,000, which sits between them\" (GridSubvolumeBridge.json#L93) leaves a reader with a wrong idea: uniform_subvolume_square (GridSubvolumeBridge.lean#L55-L63) bounds entropy by C * n^(1 + e) with an unconstrained existential prefactor C > 0 (so at fixed n = 100 even 1 + e = 1.5 gives 1,000 * C, not necessarily \"of order 1,000\"), and in the actual proof (Subvolume.lean#L86-L90, #L120; GeometricLower.lean#L34-L36) 2 - (1 + e) < 10^-60 and C > 10^148, so at n = 100 the proved bound exceeds 10^152 rather than sitting between 400 and 10,000.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Physics/Quantum/GridSubvolumeBridge.json#L85-L94",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/Quantum/GridSubvolumeBridge.lean#L53-L66",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/vendor/openai-math/OAI/MathematicalPhysics/PEPSSubvolume/Subvolume.lean#L76-L125"
    ],
    "explanation": "fits",
    "changed_by_explanation": true
  },
  {
    "n": 23,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "CausalSet.json line 16 states \"If Bekenstein's 1981 limit on entropy holds, a second theorem limits the number of events in a family of two-layer orders\", misstating the assumed premise and omitting an essential layer-balance hypothesis. In CausalSet.lean lines 502–510 (BekensteinConstrainsCausetSize, and likewise line 875), the theorem does not derive an event bound from Bekenstein's physical thermodynamic entropy bound (S / E ≤ 2πR / (ℏc), Bekenstein 1981, Sec. I, Eq. (1), p. 287), but directly assumes Real.log (F.card : ℝ) * (hbar * c) ≤ 2 * Real.pi * R * E on the combinatorial count F.card = 2 ^ (a * b) of labeled partial orders (without even restricting F in the statement to two-layer orders) and requires the omitted near-equal-layers premises a ≤ b + 1 and b ≤ a + 1 (without which a = 0 yields F.card = 1 and unbounded a + b).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Foundations/Pregeometry/CausalSet.json#L15-L17",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/Pregeometry/CausalSet.lean#L502-L541",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/Pregeometry/CausalSet.lean#L836-L842",
      "J. D. Bekenstein, 'Universal upper bound on the entropy-to-energy ratio for bounded systems', Phys. Rev. D 23, 287 (1981), doi:10.1103/PhysRevD.23.287, Abstract & Secs. I–II, Eq. (1), pp. 287–288 (PDF pp. 1–2)",
      "Bekenstein, J. D. (2008), Bekenstein bound, Scholarpedia 3(10):7374, Section 1, Eq. (1) (full text)"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 24,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Saying `\"It isn't Tomita's theorem, which produces these data\"` misstates Tomita's theorem: producing the modular operator Δ and conjugation J via the polar decomposition `S = J Δ^(1/2)` is the preliminary setup before the theorem, whereas proving `J M J = M'` (along with `Δ^(it) M Δ^(-it) = M`) from those data IS Tomita's theorem, as `HeadlineScopeLedger.lean` lines 1005–1006 (`\"Tomita's commutation theorem (Takesaki 1970): J M J is the commutant of M\"`) and Rieffel–Van Daele (1977, Theorem 4.2) confirm.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Analysis/ModularTheory/FiniteGNSBridge.json#L80-L82",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Analysis/ModularTheory/FiniteGNSBridge.lean#L19-L26",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1003-L1010",
      "Rieffel, M. A. & Van Daele, A. (1977), A bounded operator approach to Tomita-Takesaki theory, Pacific J. Math. 69(1), 187-221, Section 4, Theorem 4.2, p. 201 (PDF p. 16)",
      "Takesaki, M. (1970), Tomita's Theory of Modular Hilbert Algebras and its Applications, Lecture Notes in Mathematics 128, Springer, doi:10.1007/BFb0065832 (metadata/TOC only: Ch. 5 pp. 20-23 'The commutation theorem for modular Hilbert algebras', Ch. 10 pp. 44-52)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 25,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "In `NormalWitness.lean#L1980-L1988`, `borelNormal_and_not_computableMLRandom_witness` is explicitly witnessed by `stoneham 2 3` (alpha_{2,3} = sum_{m>=1} 3^{-m} 2^{-3^m}, `NormalWitness.lean#L16-L17`, matching Bailey and Crandall 2002, p. 527 & Cor. 4.9(i)) together with kernel-checked proofs of all four claimed properties: irrationality (`irrational_stoneham`), base-2 Borel normality (`isBorelNormal_stoneham_two_three`, `BorelNormality.lean#L183-L187`), computability of its base-2 digit sequence (`stoneham_two_three_binarySeq_computable`), and failure of Martin-Lof randomness (`computable_not_computableMLRandom`, `DigitDecidability.lean#L882-L895`, `#L1225-L1226`).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L635-L640",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/NormalWitness.lean#L16-L18",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/NormalWitness.lean#L124-L147",
      "D. H. Bailey and R. E. Crandall (2002), 'Random Generators and Normal Numbers', Experimental Mathematics 11(4):527-546, DOI 10.1080/10586458.2002.10504704 (opened full PDF at https://www.davidhbailey.com/dhbpapers/bcnormal-em.pdf, Abstract p. 527 / PDF p. 1 and Section 4, Corollary 4.9(i), p. 536 / PDF p. 10)",
      "R. G. Stoneham (1973), 'On absolute (j, epsilon)-normality in the rational fractions with applications to normal numbers', Acta Arithmetica 22(3):277-286, DOI 10.4064/aa-22-3-277-286 (metadata only)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 26,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "In HotSpotPolylog.lean (lines 2117–2124), bbp_pi_sq_identity unconditionally proves the exact 7-term base-16 degree-2 series identity for pi^2 with zero custom axioms, matching term-for-term the formula in \"Bailey, Borwein, and Plouffe (1997): exact base-16 degree-2 polylogarithmic BBP series identity for pi^2\" (Section 2, PDF p. 5, unnumbered display equation below Eq. (2.7)).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L649-L654",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/HotSpotPolylog.lean#L1955-L1956",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/HotSpotPolylog.lean#L2108-L2125",
      "D. Bailey, P. Borwein, and S. Plouffe (1997), 'On the Rapid Computation of Various Polylogarithmic Constants', Mathematics of Computation 66(218):903-913, DOI 10.1090/S0025-5718-97-00856-9 (opened full PDF at https://www.davidhbailey.com/dhbpapers/digits.pdf, Section 2 'Identities', PDF p. 5, unnumbered display equation for pi^2 immediately following Eq. (2.7))"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 27,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Glossary lines 645–646 claim \"178 quantitative physical predictions, 83 adversarial refutations, and 45 certified uncertainty bands against peer-reviewed DOIs\" and \"hundreds of formally proved physics predictions\", whereas Omnibus.lean (lines 484–492) proves validationRegistry.length = 156 (under 200, not \"hundreds\"), refutationRegistry.length = 72, and bandRegistry.length = 43. Moreover, validation_omnibus (Omnibus.lean lines 900–902) only checks TestablePrediction.isConsistent (TestablePrediction.lean lines 13–16, i.e., interval containment measurement.interval ⊆ theoreticalBound in Consistency.lean lines 54–55), including wide numeric brackets, non-physics entries, and measurements with empty doi := \"\" (e.g., stacksFidelity_frontier_overstated_either in Omnibus.lean line 481 and StacksLabelFidelityTest.lean lines 10–105).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/glossary_data.js#L644-L650",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/Omnibus.lean#L420-L493",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/Omnibus.lean#L900-L911"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 28,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Glossary lines 1093 and 1098 claim \"Anytime-valid Bayesian and hyper-Bayes redundancy test supermartingales\" and display the sequential Ville bound \"$(E_t)_{t >= 0} nonneg. test supermartingale under P_0, E_0 = 1 => P_0(sup_t E_t >= 1/alpha) <= alpha$\", whereas in SaviMdlEProcess.lean both bayesRedundancyE and hyperBayesRedundancyE are static single-shot e-variables over a finite sample space [Fintype Ω] with no time index t, filtration, or conditional supermartingale property. Specifically, bayesian_redundancy_e_expectation_le_one (lines 158–166), hyperBayes_redundancy_e_expectation_le_one (lines 209–215), and dominated_evalue_markov_typeI_control (lines 367–372) prove only the one-shot expectation sum_{ω} P_0(ω) E(ω) <= 1 and fixed-sample Markov inequality P_0(E_mdl >= 1/δ) <= δ (as HeadlineScopeLedger.lean lines 870–873 explicitly notes, prequential filtration lifting of real-valued E_bayes into sequential stopping processes is not verified).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/glossary_data.js#L1092-L1098",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/TagRegistry.lean#L694-L698",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/RawData/SaviMdlEProcess.lean#L72-L103",
      "P. Shaw et al. (2025/2026), arXiv:2509.22445 (opened full PDF, Section 5 'Variational Codes', PDF p. 7, Eqs. (9)-(10))"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 29,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "In `OddPrimeStabilizerWeyl.lean#L347-L352` and `#L212-L220` (with `GrossHudsonOddPrime.lean#L140-L145` and `#L255-L258`), `gross_discrete_hudson_odd_prime_weyl_iff` proves with zero custom axioms (`#L367`, `#L379`) that for every odd prime `p` (`[Fact p.Prime]`, `p ≠ 2`) and normalized single-qudit pure state `ψ : ZMod p → ℂ` (`star ψ ⬝ᵥ ψ = 1`), Gross's discrete Wigner function (`grossWignerP`, matching Gross 2006, Definition 5 / Eq. (15) and Theorem 6.2, PDF p. 5) is everywhere nonnegative iff `ψ` is a common eigenvector of the Weyl operators (`weylP`, matching Gross 2006, Eqs. (3) and (8), PDF p. 3) along a 1-dimensional `ZMod p`-subspace (a line, equivalently maximal isotropic subspace, matching Gross 2006, Lemma 8, PDF p. 6 and Theorem 2, PDF p. 2 / Theorem 17, PDF p. 9). Meanwhile, `HeadlineScopeLedger.lean#L977` (`clauses \"one qudit, every odd prime dimension, pure states\"`) and `#L979` explicitly and accurately record the single-qudit, odd-prime, pure-state scope relative to Gross's general odd-`d` multi-qudit theorem.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L973-L980",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/Quantum/Contextuality/OddPrimeStabilizerWeyl.lean#L75-L83",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/Quantum/Contextuality/OddPrimeStabilizerWeyl.lean#L212-L227",
      "D. Gross, 'Hudson's Theorem for finite-dimensional quantum systems', J. Math. Phys. 47, 122107 (2006), arXiv:quant-ph/0602001v3, Sec. I.A Theorem 2 (PDF p. 2), Sec. II.A Eq. (3) & (8) (PDF p. 3), Sec. II.D Eq. (15) & Theorem 6.2 (PDF p. 5), Sec. II.E Lemma 8 (PDF p. 6)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 30,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Saying that `PhysProof.Targets.GrandUnification` `\"Establishes suEquiv, suHomeomorph, and concrete SU(5), Pati-Salam, and Spin(10) embeddings\"` (`dossiers/Targets/GrandUnification.json#L16`) is inaccurate: although `inclSU5_Spin10 : SU5 →* Spin10` is injective (`Spin10Model.lean#L69-L70`), the Pati-Salam map `inclPS_Spin10 : PatiSalamGroup →* Spin10` is a 2-to-1 homomorphism with nontrivial kernel `{1, diagonalSign}` (`Spin10Model.lean#L78-L85`, `PatiSalamHyperchargeCandidate.lean#L112`; cf. Baez & Huerta 2010, Sec. 3.4, PDF p. 56), the Standard Model maps `inclSM` and `inclSM_PS`/`betaPlus` likewise have nontrivial finite kernels (`ℤ_6` and `ℤ_3`), and `Spin(10)` itself is the target group rather than embedded into a larger group. Moreover, `GrandUnification.lean` only constructs `suEquiv` and `suHomeomorph` (`#L29-L55`) and imports the group homomorphisms from `GeorgiGlashow.lean`, `PatiSalam.lean`, and `Spin10Model.lean`.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Targets/GrandUnification.json#L14-L18",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/GUT/Spin10Model.lean#L66-L104",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/GUT/PatiSalamHyperchargeCandidate.lean#L106-L125",
      "J. C. Baez and J. Huerta, 'The Algebra of Grand Unified Theories', Bull. Amer. Math. Soc. 47 (2010), 483-552, arXiv:0904.1556v2, Sec. 3.1 (PDF p. 34) and Sec. 3.4 (PDF p. 56)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 31,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "serious",
    "reason": "The `_unconditional` suffix in `theorem OS_massGap_implies_Wightman_massGap_unconditional` (`Reconstruction.lean#L875`) is misleading because the theorem is not proved unconditionally: its 2-line proof (`#L883-L885`) directly invokes `os_reconstruction_with_mass_gap_and_nontriviality_axiom`, which extracts `os_reconstruction_family_axiom.oneField` from the unproved custom project axiom `axiom os_reconstruction_family_axiom : OSSchwartz.FamilyReconstruction` (`#L795-L802`, `SchwingerFamily.lean#L101-L105`). As `HeadlineScopeLedger.lean#L232-L237` itself records, the declaration is `conditional_on \"one-field case of the OS family axiom\"`.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/Axioms/Reconstruction.lean#L795-L802",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/Axioms/Reconstruction.lean#L875-L886",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L232-L240",
      "Osterwalder and Schrader (1975), Axioms for Euclidean Green's Functions II, Commun. Math. Phys. 42, 281-305 (doi:10.1007/BF01608978) [metadata only]"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 32,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "The module header `/-! Finite Mass (m < ∞) — Formalizes yangMillsFieldContent, yang_mills_existence_and_mass_gap, ... -/` (`YangMillsMassGap.lean#L20`) misstates both the subject and content of the file: a mass gap is a strictly positive lower bound `0 < Δ` on non-vacuum excitation energies (`YangMillsMassGap.lean#L50, #L58` and `BorelSpectralMeasure.lean#L14-L18`, requiring nonzero projection on `[Δ, ∞)`), not an upper bound `m < ∞` (\"Finite Mass\"). Furthermore, saying it formalizes `yang_mills_existence_and_mass_gap` is misleading without qualification because that declaration (`#L39-L60`) merely assumes `qft`, `qft.isNontrivial`, `0 < Δ`, `qft.hasMassGap Δ`, and `qft.hasClassicalLimit` for an arbitrary action as hypotheses and repacks them into an existential tuple (`HeadlineScopeLedger.lean#L203-L208`), while the summary omits the file's axiom-based and finite-lattice declarations (`#L116-L189`).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/YangMillsMassGap.lean#L20-L60",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/YangMillsMassGap.lean#L116-L189",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Analysis/SpectralTheory/BorelSpectralMeasure.lean#L14-L27"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 33,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Line 16 claims \"a finite history of states and an output in a commutative group\", whereas runPermList_bennettSchedule (BennettReversibility.lean#L111-L114) assumes [AddGroup Work] [AddGroup Out]: both Work and Out must be groups, and neither need be commutative (AddGroup, not AddCommGroup). Line 114 claims \"The step list must not be empty and every step must be a permutation\", whereas T : ℕ has no non-emptiness hypothesis (T = 0 gives computeList 0 M.step = [] and runPermList_reverse_symm holds on [], #L45-L68) and M.step : Work → Work need not be a permutation (#L16-L20, #L126-L131; only the 2T + 1 schedule entries of bennettSchedule T M are Equiv.Perm).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Foundations/BennettReversibility.json#L16",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Foundations/BennettReversibility.json#L107-L115",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/BennettReversibility.lean#L16-L68",
      "C. H. Bennett, 'Logical Reversibility of Computation', IBM J. Res. Develop. 17(6), 525–532 (1973), doi:10.1147/rd.176.0525, PDF pp. 1, 3–4"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 34,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "`CHANGELOG.md#L193` reports \"`1,303` decrease + `895` outside-sublevel + `1` inside-ball, max depth `13`\", whereas `cartpole_tree_structure_ok` (`CartPole4DCert.lean#L3655-L3661`) and `cartpole4d_crown_e4_certificate` (`#L3675`) prove `decreaseCount = 2036`, `outsideCount = 162`, `insideCount = 1`, and `depth = 26`. Furthermore, calling all \"`2,199` certified partition leaves\" certified in Lean overstates the check in `CartPole4DCert.lean`, where `checkTreeGeometry4` (`#L609-L616`) only checks box nonemptiness/containment across the tree while Lyapunov decrease/outside bounds are evaluated on only 6 sample leaf paths (`#L3627-L3638`, `#L3669-L3671`).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/CHANGELOG.md#L193",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/NeuralControl/KernelReplay/CartPole4DCert.lean#L104-L118",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/NeuralControl/KernelReplay/CartPole4DCert.lean#L280-L318"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 35,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text describes exists_flip as a \"Discrete intermediate-value theorem on open grids underlying area-law boundary entropy bounds\", but in Core.lean#L27-L28 exists_flip is an elementary 1D lemma on natural numbers ({P : ℕ → Prop} {a b : ℕ}) with no grid in its statement. Moreover, its sole use in Core.lean#L39-L75 and #L177-L229 drives 2D isoperimetric volume-derived boundary-squared bounds (S(A) <= (ln q / 2) * boundary(A)^2, explicitly noted as non-area-law in Core.json#L79), while the 2D gapped area law in GridAreaLaw.lean#L42-L43 is an unproved sorry and circuit boundary bounds in GridCircuitBoundary.lean#L132-L136 do not use exists_flip.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/data/proofs.json#L6-L16",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/GridIsoperimetry/Core.lean#L17-L76",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/GridIsoperimetry/Core.lean#L210-L229"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 36,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "serious",
    "reason": "public/data/proofs.json#L1302 advertises a \"Q4.11 4->8->1 ReLU MLP exact integer certificate\", but in acrobotController (AcrobotHybrid4DCert.lean#L811-L822) six of the eight neurons (#L815-L820) have zero output weight (wOut = 0, contributing identically zero in evalMLP4AffGo at #L581-L590), and the remaining two (#L813-L814) are an anti-symmetric pair (-w, +524288, +2760704) and (+w, +524288, -2760704) whose pre-activations stay strictly positive (lo >= 375753 > 0) across all of domainZ (#L187-L191, #L849-L857), collapsing to a single linear state-feedback gain. Moreover, Stage A swing-up uses scalar energyKPump (#L756-L768) rather than the MLP, and acrobot_hybrid4d_crown_e4_certificate (#L1949-L1975) replays Lyapunov decrease on only one sampled path out of 980 decrease leaves (HeadlineScopeLedger.lean#L791-L792).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/data/proofs.json#L1298-L1308",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/control_ui.js#L635",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/NeuralControl/KernelReplay/AcrobotHybrid4DCert.lean#L10-L13"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 37,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "In Wave1Gates.lean#L151, \"OpenAI Math (2026): convergent d >= 3 quantum Heisenberg ferromagnet dynamics and low-temperature translation-invariant ordered KMS states with spontaneous magnetization >= l/8.\" accurately summarizes HeisenbergKMSBridge.lean#L10-L20 and OAI.MathematicalPhysics.Heisenberg.Model#L202-L264, which prove norm-convergent nearest-neighbor ferromagnetic Heisenberg dynamics and zero-field translation-invariant β-KMS states with Re ω(S_0^z) ≥ ℓ/8 (= S/4 for ℓ = 2S ≥ 1, matching Theorem 1.1 of OpenAI's Sept. 24, 2026 preprint) for all d ≥ 3 and β ≥ β₀ > 0.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/Shards/Wave1Gates.lean#L149-L153",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/CondensedMatter/HeisenbergKMSBridge.lean#L10-L20",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/vendor/openai-math/OAI/MathematicalPhysics/Heisenberg/Model.lean#L202-L264",
      "OpenAI (Sept. 24, 2026), 'Spontaneous magnetization in the quantum Heisenberg ferromagnet' (github.com/openai/math @ d8a83e95f2784780115951f4e26343f0de305676, Family 271 preprint PDF, §1.1 Eq. (1.1)–(1.2), Theorem 1.1 on PDF pp. 2–3, and §1.3 ℓ = 2S on PDF p. 4)",
      "OpenAI (September 24, 2026), Spontaneous magnetization in the quantum Heisenberg ferromagnet (openai/math preprints/Spontaneous-magnetization-in-the-quantum-Heisenberg-ferromagnet-September-24-2026/paper.pdf, Section 1.1, eqs. (1.1)-(1.2) and Theorem 1.1, pp. 2-3; lean/docs/271.md)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 38,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "CechSetCohomology.json lines 98–99 pair \"hypothesis_label\": \"Pairwise overlap agreement of local down-set assignment\" with \"formal_binder\": \"(h : GluesTo imp M fam c)\". In CechSetCohomology.lean lines 35–43 and 62–67, pairwise overlap agreement of fam is the hypothesis IsCompatible imp M fam of GluingProperty (proved by gluingProperty_holds), whereas GluesTo imp M fam c is the global-gluing conclusion ∃ c : V → A, GluesTo imp M fam c (and (h : GluesTo imp M fam c) is instead the premise of the converse lemma isCompatible_of_gluesTo on line 57).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/CategoryTheory/CechSetCohomology.json#L96-L105",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/dossier_ui.js#L1318-L1330",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/CategoryTheory/CechSetCohomology.lean#L35-L77"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 39,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "This in-browser verification card (`symplectic_yoshida_3stage`) verifies `PhysProof.Symplectic.KernelClosures.yoshida3Stage_symplectic_kernel` (`KernelClosures.lean` lines 138–141, 171–172), which proves only that multiplying three `2×2` integer matrices `stormerVerletMat` with integer weights `w1, w0 : Int` preserves the discrete 2-form (`mat2Det = 1`), yet the card labels itself with `fullDecl: 'PhysProof.Symplectic.yoshida4_contDiff_isSymplectic'` (`control_ui.js` lines 150, 553; the unexported general `C²` Hilbert-space theorem in `Integrators.lean` lines 110–115) and claims `'O(h⁵) on HO'` (`control_ui.js` line 152), which neither `yoshida3Stage_symplectic_kernel` (whose `Int` weights cannot even represent Yoshida's real `2^(1/3)` weights) nor `yoshida4_contDiff_isSymplectic` (`HeadlineScopeLedger.lean` line 509) proves.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/control_ui.js#L144-L153",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/control_ui.js#L549-L579",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/data/proofs.json#L75-L86"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 40,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "First, our text states an unqualified \"Quantum spin lattice thermodynamic limit... existence of thermodynamic C*-dynamics, KMS Gibbs limits, local indistinguishability, and exponential clustering\", omitting the essential perturbative hypotheses of `cor_thermodynamic_limit` (`ThermodynamicLimit.lean#L634-L643`) that every on-site term has a unique zero-energy ground state with spectral gap >= 1 (`IsGappedOnSite`, `Defs.lean#L482-L486`) and the finite-range interaction is sufficiently weakly relatively form-bounded (`IsRelFormBounded R h v a` for small `a in (0, 1)`, `Defs.lean#L518-L524`, plus uniform norm bounds and `R`-connected supports)—without which uniform-in-temperature clustering and local indistinguishability fail at phase transitions. Second, our text cites \"arXiv:2508.15907, Cor. 1\", whereas the thermodynamic-limit result in `arXiv:2508.15907v2` (PDF p. 11) is numbered Corollary 2.5 (and `arXiv:2508.15907v1` contained no corollary, local indistinguishability, or KMS result at all).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1894-L1898",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/ThirdParty/DeepMind/QuantumSpinKMS/ThermodynamicLimit.lean#L634-L674",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/ThirdParty/DeepMind/QuantumSpinKMS/Defs.lean#L482-L525",
      "Adhikari, Henheik, Lemm & Wessel, 'Uniform-in-temperature locality estimates for weakly interacting quantum systems', arXiv:2508.15907v2 (20 Jan 2026), §2.1 Eq. (5) on PDF pp. 8–9, Theorems 2.2–2.3 on PDF p. 10, and Corollary 2.5 on PDF pp. 11–12"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 41,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "ScalarField.json claims freeScalarField builds the free field \"of mass m > 0\" (#L15) whose correlation \"fades like exp(-m r)\" (#L88), but because the mass-shell restriction uses Mathlib's cyclic-frequency Fourier transform exp(2πi⟨x,p⟩) (PoincareFourierAction.lean#L22-L26) with p₀² - ‖p‖² = m², the constructed field actually has physical mass 2πm: it obeys the Klein–Gordon equation with mass term (2 * Real.pi * m) ^ 2 (PauliJordanWaveEquation.lean#L69-L99), has sharp energy mass gap 2 * Real.pi * m with zero spectral projection on [m, m + ε] (FreeScalarCPTWightman.lean#L86-L88, #L149-L152, #L234-L237; WightmanFreeRealization.lean#L100-L101), and has sharp spatial correlation decay rate exp(-(2 * Real.pi * m) * r) rather than exp(-m r) (WightmanFreeRealization.lean#L220-L221; CollarRate.lean#L1688-L1689).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Physics/QFT/FreeField/ScalarField.json#L15",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Physics/QFT/FreeField/ScalarField.json#L88",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/FreeField/PauliJordanWaveEquation.lean#L69-L99"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 42,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text labels the hypothesis (hn : 3 ≤ n) as \"At least six tensor legs (2n with n >= 3)\" (TensorNetwork.json#L90-L91), whereas in no_su2_invariant_perfect_qubit_code (TensorNetwork.lean#L109-L117) and IsInvariantPerfectTensor (Defs.lean#L460-L464), the tensor I : EuclideanSpace ℂ (Fin n → Fin 2) has n qubit legs, not 2n. Thus 3 ≤ n requires at least three tensor legs (n ≥ 3, covering 3-, 4-, and 5-leg tensors including the 4-valent case ruled out in NoQubitCodes.lean#L446-L458), as even TensorNetwork.json#L92 (\"Here n indexes the total number of qubit legs\") acknowledges.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Foundations/Pregeometry/TensorNetwork.json#L89-L96",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/Pregeometry/TensorNetwork.lean#L70-L79",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/Pregeometry/TensorNetwork.lean#L109-L119",
      "Mansuroglu & Sahlmann (2023), 'No Invariant Perfect Qubit Codes', JHEP 02 (2023) 062, arXiv:2210.02483v2 (full PDF read: Def. II.2 p. 2, Thm. III.5 p. 3, Thm. V.1 p. 5, Cor. V.2 p. 6)",
      "physproof-live @ a22973a79277a213fed0e3e30a7b35df02a8c8f6 :: dossiers/Foundations/Pregeometry/TensorNetwork.json#L1-L130 (especially L40-L46, L88-L97)"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 43,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "DR-20261215-E0D7_openai_math_physproof_unification_audit.md#L151 claims the formalization proves positive metric entropy and positive Lyapunov exponent \"on a positive-Lebesgue-measure set of area-preserving \\mathbb{T}^2 twist maps for large coupling k along a dense parameter set\", misstating both the parameter quantifier and the domain: MainObligation (LocalScarcity.lean#L49-L50, proved in EntropyEndpoint.lean#L60, as well as upstream StandardMapLyapunov.lean#L108-L113 and lean/docs/146.md#L9-L11) holds for the single Chirikov–Taylor family standardMap k for all k ≥ k₀ (∀ k : ℝ, k₀ ≤ k, an entire parameter ray rather than \"along a dense parameter set\"), and the positive-Lebesgue-measure set (0 < area E) in PositiveLargestLyapunov k is a subset of phase-space points on 𝕋², not a set of twist maps (moreover, PhysProof vendors only EntropyEndpoint.lean for metric entropy, not StandardMapLyapunov).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/docs/research/DR-20261215-E0D7_openai_math_physproof_unification_audit.md#L151",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/vendor/openai-math/OAI/Dynamics/StandardMap/LocalScarcity.lean#L25-L26",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/vendor/openai-math/OAI/Dynamics/StandardMap/LocalScarcity.lean#L49-L50",
      "Slijepcevic (2026), 'Positivity of metric entropy of the standard map at large parameters', arXiv:2611.09361v1 (full PDF read: pp. 1-2)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 44,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text (`docs/GUIDE.md#L101`) claims `LandauerSiliconBridge.lean` proves `\"the exact minimum heat released when a register clears\"`, whereas `whole_register_reeb_wolf_landauer_bound` (`#L285-L290`), `whole_register_zeroize_landauer_bound` (`#L294-L299`), and `register_landauer_zeroize_exact_bound` (`#L162-L168`) only prove lower bounds (`≥`) under a uniform prior over the erased lanes without proving tightness or an infimum. In fact, in the formalized finite-bath bijection model (`[Fintype B]`), exact clearing to zero is impossible (`exact_erasure_impossible_finite_bath` in `LandauerErasure.lean#L186-L195`; Reeb & Wolf 2014, Section 3.3, Proposition 5, PDF p. 11), the Landauer lower bound is strictly unattainable whenever entropy decreases (Reeb & Wolf 2014, Section 3.2, PDF p. 10), and `swapBank_zeroize_witness` (`LandauerSiliconBridge.lean#L316-L320`) releases `(popcount64 secret) * (Real.log 3 / 4)`, strictly above the lower bound `(popcount64 secret) * (Real.log 2 - Real.binEntropy (1 / 4))`.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/docs/GUIDE.md#L96-L101",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/InformationThermodynamics/LandauerSiliconBridge.lean#L162-L181",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/InformationThermodynamics/LandauerSiliconBridge.lean#L285-L320",
      "Reeb & Wolf (2014), 'An improved Landauer Principle with finite-size corrections', New J. Phys. 16, 103011, arXiv:1306.4352v3 (full PDF read: Thm. 3 p. 9, Cor. 4 p. 10, Prop. 5 p. 11)"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 45,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Describing `abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox_everyLine` as a `\"Depth-and-boundary conditional mutual information upper bound\"` (`grade := whole`) is misleading because its conditioning set is fixed to `(A ∪ B)ᶜ` on a pure circuit state initialized from `productGround c` (`CircuitAndFamilies.lean#L3777-L3784`), where `conditionalMutualInformation_compl_union_eq_mutualInformation` (`Core.lean#L888-L890`) makes `conditionalMutualInformation Ω A B (A ∪ B)ᶜ` identically equal to unconditional `mutualInformation Ω A B` rather than bounding general CMI `I(A:B|C)`. It also omits the product-initial-state premise and the geometric hypotheses that `A` lies in a proper sub-box `R × S` while some `h m₀` (`m₀ ∈ u`) meets every row and column and contains `(R × S)ᶜ` (`CircuitAndFamilies.lean#L3768-L3776`).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1346-L1350",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/GridIsoperimetry/CircuitAndFamilies.lean#L3685-L3695",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/GridIsoperimetry/CircuitAndFamilies.lean#L3761-L3809"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 46,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "The `_e4_certificate` suffix in `theorem acrobot_hybrid4d_crown_e4_certificate` (AcrobotHybrid4DCert.lean#L1949) misleadingly claims PhysProof's `E4` empirical tier (`public/glossary_data.js#L603`: printed experimental outcome counts computed inside the kernel, of which `docs/GUIDE.md#L60` records only `1` pure-CIC_0 certificate, Hensen 2015 Bell counts). AcrobotHybrid4DCert contains no experimental measurements at all—it replays integer arithmetic for a synthetic pendulum/Acrobot controller model and is graded `\"tier\": \"E0\"` in AcrobotHybrid4DCert.json (#L57-L67; nor does `e4` appear in Yang et al. 2024, arXiv:2404.07956).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/NeuralControl/KernelReplay/AcrobotHybrid4DCert.lean#L1949-L1978",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L785-L792",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/docs/GUIDE.md#L60",
      "Yang et al. (2024), Lyapunov-stable Neural Control for State and Output Feedback, arXiv:2404.07956v2, pp. 1-14 (0 occurrences of 'e4')"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 47,
    "first": "no",
    "second": "yes",
    "third": "yes",
    "final": "yes",
    "severity": "small",
    "reason": "Our text (HeadlineScopeLedger.lean#L1695) unqualifiedly states \"proving classical 4th-order Runge-Kutta fails to preserve the symplectic form on the harmonic oscillator\", omitting that rk4HO_not_symplectic (NegativeControls.lean#L132-L134, for the 1D oscillator rk4HO at #L19-L20) only proves ¬ IsSymplecticMap (rk4HO ω h) under 0 < (h * ω) ^ 2 and (h * ω) ^ 2 < 8 (leaving (h * ω) ^ 2 > 8 unproved). Moreover, by hdet (NegativeControls.lean#L150, together with Basic.lean#L19-L29 and Hamiltonian.lean#L411-L415), the 2D Jacobian determinant 1 - (h * ω) ^ 6 / 72 + (h * ω) ^ 8 / 576 equals 1 at the nonzero stability-boundary step size (h * ω) ^ 2 = 8 (as well as h * ω = 0), where rk4HO ω h actually preserves the symplectic form.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1693-L1698",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/Classical/Symplectic/NegativeControls.lean#L11-L20",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/Classical/Symplectic/NegativeControls.lean#L103-L157",
      "Hairer, Lubich, and Wanner (2006), Geometric Numerical Integration, 2nd ed., Springer, DOI: 10.1007/3-540-30666-8 — front-matter Table of Contents PDF (https://link.springer.com/content/pdf/bfm:978-3-540-30666-5/1.pdf, PDF pp. 10-11 / book pp. xi-xii, Sec. VI.4 & VI.7) and Ch. VI landing page (https://doi.org/10.1007/3-540-30666-8_6, metadata/TOC and chapter abstract only)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 48,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "serious",
    "reason": "The theorem name \"mass_gap_universality_unconditional\" (GrandUnification.lean#L338) is seriously misleading on both \"unconditional\" and \"universality\": far from being proved unconditionally, it depends via yang_mills_existence_and_mass_gap_unconditional (YangMillsMassGap.lean#L116-L123; RootGates.lean#L20-L40) on two unproved custom axioms (constructive_yang_mills_existence_axiom, which directly assumes the Yang–Mills mass gap, and os_reconstruction_family_axiom). Moreover, rather than proving universality, GrandUnification.lean#L338-L344 merely instantiates those axioms as a three-way conjunction for SU(3), SU(5), and Spin(10), as HeadlineScopeLedger.lean#L364 notes (\"YM and OS axioms applied to three groups\").",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/GrandUnification.lean#L338-L344",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/YangMillsMassGap.lean#L116-L123",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/Constructive/YangMillsFields.lean#L209-L237",
      "A. Jaffe and E. Witten, 'Quantum Yang–Mills Theory' (Clay Mathematics Institute Millennium Prize Problem description, 2000), Sec. 4, PDF p. 6"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 49,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "small",
    "reason": "In the `not_verified` field of `scale_to_conformal_4d_and_so42_lie_algebra` (`PP-0228`, `HeadlineScopeLedger.lean#L737-L738`), listing \"15D basis independence\" as unverified here and deferred to `PP-0231` contradicts `ScaleToConformal4D.lean#L841-L844`, where `scale_to_conformal_4d_and_so42_lie_algebra` itself already proves `Fintype.card SO42Pair = 15` and `LinearIndependent ℝ so42Basis` (along with spanning of `IsSO42`). Only linear independence of the alternative rotated conformal generator basis `so42Basis15` (`D, P, K, M`) is deferred to `PP-0231` (`ScaleToConformal4D.lean#L1027-L1101`, `#L1448-L1451`).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L731-L738",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L758-L765",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/ScaleToConformal4D.lean#L421-L502"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 50,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "In HeadlineScopeLedger.lean#L1558, contrasting \"Refutes strict positivity at beta = 0 (infinite temperature) only\" with \"finite-beta reflection positivity holds (PP-0332)\" conflates two distinct properties: haar_point_refutes_positivity (HaarPointExpectation.lean#L97-L99) refutes strict positivity of the single-plaquette expectation 0 < plaqExpectation at β = 0 (whose β > 0 counterpart is su2_plaqExpectation_pos in PlaquettePositivity.lean#L69-L71), not reflection positivity. Moreover, the reflection-positivity theorem PP-0332 (internalTangentLinkTraceEven_pair_nonneg, WilsonEvenTorusLinkReflection.lean#L1089-L1093) holds for all 0 ≤ β—including β = 0—and β = 0 is already finite β (infinite temperature contrasts with finite temperature, i.e., β > 0).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1553-L1558",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1407-L1411",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/Constructive/HaarPointExpectation.lean#L91-L102"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 51,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "small",
    "reason": "In dossiers/Analysis/UnboundedOperator/StonesTheorem.json#L37-L41, direct_formalized_source cites \"bib_key\": \"ReedSimon1975\" alongside \"ref\": \"Vol. I, Ch. VIII.3-VIII.4 (The spectral theorem; Stone's theorem)\". In references.bib#L217-L222, ReedSimon1975 is Volume II (Fourier Analysis, Self-Adjointness, 1975), whereas Volume I (Functional Analysis, containing Chapter VIII on Unbounded Operators) is ReedSimon1980 (references.bib#L207-L215).",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Analysis/UnboundedOperator/StonesTheorem.json#L26-L43",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/references.bib#L207-L222",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/references.bib#L4210-L4215",
      "Reed & Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis (Academic Press, 1972/1980), DOI 10.1016/B978-0-12-585001-8.X5001-6 and Ch. VIII (\"Unbounded Operators\") DOI 10.1016/B978-0-12-585001-8.50014-3 (metadata/TOC only)",
      "OpenLibrary bibliographic record ISBN:0125850018 (https://openlibrary.org/api/books?bibkeys=ISBN:0125850018,ISBN:0125850025&format=json&jscmd=data — metadata/TOC only)"
    ],
    "explanation": "doesn't fit",
    "changed_by_explanation": false
  },
  {
    "n": 52,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "small",
    "reason": "In public/data/lab-pi.json#L273, \"Flint–Hills convergence Σ 1/(n³ sin² n) < ∞ (PP-0171)\" gives the wrong theorem tag: in TagRegistry.lean#L534, Flint–Hills convergence (PhysProof.NumberTheory.Pi.flint_hills_summable) is PP-0172, whereas PP-0171 (#L530) is PhysProof.NumberTheory.Pi.pi_intervalDiscrepancy_optimal_decay (\"Optimal O(N^-1+eta)\").",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/data/lab-pi.json#L268-L273",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/TagRegistry.lean#L526-L538",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/PiExponentBridge.lean#L31-L34",
      "Alekseyev (2011), On convergence of the Flint Hills series, arXiv:1104.5100, PDF p. 1, Abstract & Section 1"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 53,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "serious",
    "reason": "DR-20261215-E0D7_openai_math_physproof_unification_audit.md line 133 claims the formalized theorem proves constant-depth QAC^0 circuits \"require exponential ancilla/size $2^{\\Omega(n^{1/d})}$ to compute $n$-bit Parity (even with arbitrary catalyst ancillas)\". In vendor/openai-math/OAI/InformationTheory/QuantumCircuit/Model.lean lines 54–71 and Parity.lean lines 47–49, ParityStatement only rules out polynomial total qubits (N : ℝ) ≤ (n : ℝ) ^ c (not an exponential 2^{\\Omega(n^{1/d})} bound, which remains an open problem per Grier, Morris & Vasconcelos, arXiv:2612.13040, Sec. 8.1, Open Problem 8.1 & PDF p. 47, and Gretta & Joshi, arXiv:2612.13584, Sec. 4.4, Cor. 4.10, PDF p. 18), and inputWord initializes all N - n ancilla qubits to zero (allowing dirty output garbage, not arbitrary catalyst ancillas).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/docs/research/DR-20261215-E0D7_openai_math_physproof_unification_audit.md#L133",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/vendor/openai-math/OAI/InformationTheory/QuantumCircuit/Model.lean#L54-L71",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/vendor/openai-math/OAI/InformationTheory/QuantumCircuit/Parity.lean#L47-L81",
      "C. Moore, 'Quantum Circuits: Fanout, Parity, and Counting', arXiv:quant-ph/9903046v3 (1999), Secs. 1–2 & Sec. 5 Question 1, PDF pp. 1–2, 9",
      "D. Grier, J. Morris & F. Vasconcelos, 'How OpenAI Proved Parity ∉ QAC0 and the State of Quantum Circuit Complexity', arXiv:2612.13040v1 (2026), Thm. 1.1 (PDF p. 3), Sec. 2.2 (PDF p. 7), and Sec. 8.1 Open Problem 8.1 & Quantitative Parity lower bounds (PDF pp. 46–47 / pp. 44–45)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 54,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "`explicit_zero_distillable_secret_key` (verified pure-kernel with zero custom axioms) proves `OAI.ZeroKey.Explicit.MainClaim`, showing that the explicit rational combinatorial bipartite matrix `rhoFin` on `Fin m × Fin m` is a density matrix (`Density rhoFin`), is entangled (`¬ Separable rhoFin`), has `distillableSecretKey rhoFin hR = 0`, and satisfies both `UniformProtocolGap` and `UniformCompletedGap` (`1/5 ≤ p.error` across all copy counts `k + 1` and key lengths `0 < ell`), matching `\"OpenAI Math (2026): explicit entangled bipartite density matrix with zero distillable secret key and uniform protocol gap\"` and Theorems 5.3 and 10.5 of OpenAI's 2026 manuscript.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/Shards/Wave1Gates.lean#L125-L129",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Foundations/QuantumCrypto/ZeroKeyBridge.lean#L12-L27",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/vendor/openai-math/OAI/InformationTheory/SecretKey/Model.lean#L125-L126",
      "OpenAI (2026), \"Entanglement with zero distillable secret key in local dimension ten\" (github.com/openai/math @ d8a83e95f2784780115951f4e26343f0de305676, preprints/Entanglement-with-zero-distillable-secret-key-in-local-dimension-ten-September-27-2026/paper.pdf), Section 5, Definition 5.1 & Theorem 5.3 (PDF pp. 20–21) and Section 10, Theorem 10.5 (PDF pp. 43–44)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 55,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "Our text accurately attributes and summarizes `sdpCrown_ball_lb` (`EllipsoidTheory.lean` lines 16–22, 51–54): over the l2-ball `∑ i, (x i - xhat i) ^ 2 ≤ rho ^ 2` with single scalar parameter `0 < lam`, it proves `∑ i, g i * x i + sdpH c xhat g rho lam ≤ ∑ i, c i * relu (x i)` with zero custom axioms (line 430), matching Theorem 4.1 of Hong-Ming Chiu et al. (2025), arXiv:2506.06665v1 (PDF p. 4; Section 4.1 p. 5 identifies `lambda` as the scalar Lagrangian dual variable, and real division `1 / lam` requires `lambda > 0`).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L542-L547",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/NeuralControl/SDPCrown/EllipsoidTheory.lean#L14-L54",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Targets/NeuralControl/SDPCrown/EllipsoidTheory.lean#L430",
      "Hong-Ming Chiu, Hao Chen, Huan Zhang, Richard Y. Zhang (2025), 'SDP-CROWN: Efficient Bound Propagation for Neural Network Verification with Tightness of Semidefinite Programming', arXiv:2506.06665v1, PDF p. 1, Theorem 4.1 (PDF p. 4), and Section 4.1 (PDF p. 5)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 56,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text claims a \"pure CIC_0 E3 check of the published CHSH value and Hoeffding tail\", but `StorzSuperconductingBellCert.lean` (lines 148–157, 213–214) contains no probabilities, no exponential bound, and no statement or proof of Hoeffding's inequality—only the bare whole-number inequality `137 * 80000 * 80000 ≤ 2 * 1048576 * (20648 - 20000) * (20648 - 20000)`. Moreover, Storz et al. (2023, Nature 617, pp. 265, 268–269) published `S = 2.0747 ± 0.0033` and `P < 10^{-108}`, not a Hoeffding tail or `20648` (`S - 3σ`), so calling it a check of \"the published CHSH value and Hoeffding tail\" misleads the reader on both what the paper published and what the Lean file proves.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L1089-L1095",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/RawData/StorzSuperconductingBellCert.lean#L148-L237",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Util/ZeroAxiomKit.lean#L1-L100",
      "Simon Storz et al. (2023), 'Loophole-free Bell inequality violation with superconducting circuits', Nature 617, 265–270, DOI:10.1038/s41586-023-05885-0, Abstract (p. 265 / PDF p. 1) and Main text (pp. 268–269 / PDF pp. 4–5)"
    ],
    "explanation": "fits",
    "changed_by_explanation": true
  },
  {
    "n": 57,
    "first": "no",
    "second": "no",
    "third": null,
    "final": "no",
    "severity": "none",
    "reason": "Our text accurately describes baileyCrandall_equidistributed_implies_borelNormal_2 (BaileyCrandall.lean#L623-L630), which proves without custom axioms that standard equidistribution modulo 1 (Equidistribution/Basic.lean#L78-L84) of baileyCrandallOrbit (x_0 = 0, x_{n+1} = Int.fract (16 * x_n + baileyCrandallR (n + 1)), BaileyCrandall.lean#L213-L215,L330-L332) implies standard base-2 Borel normality of Real.pi (BorelNormality.lean#L14-L16,L183-L187). Both the chaotic BBP recurrence and the conditional implication to base-16 and base-2 normality match Bailey and Crandall (2001), Section 1 Eq. (3) (PDF p. 3) and Section 3 Theorem 3.1 / Proof of Theorem 1.1 (PDF pp. 9–11).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L579-L584",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/BaileyCrandall.lean#L213-L215",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/NumberTheory/Pi/BaileyCrandall.lean#L330-L332",
      "D. H. Bailey and R. E. Crandall, 'On the Random Character of Fundamental Constant Expansions,' Experimental Mathematics 10(2), 175-190 (2001), DOI 10.1080/10586458.2001.10504441 (opened full PDF https://www.davidhbailey.com/dhbtalks/dhb-normality.pdf: Sec. 1, p. 3, Eq. (3); Sec. 2, pp. 4-6, Defs. 2.1 & 2.3, Thms. 2.1, 2.2, 2.4; Sec. 3, p. 9; Sec. 5, p. 15, Eq. (7))"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 58,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "In public/lab_magic.js:1254, saying 'odd dimensions d > 3, multi-qutrit n >= 2 Hudson [...] remain open' is wrong because gross_discrete_hudson_odd_prime_weyl_iff (OddPrimeStabilizerWeyl.lean:347-350, PP-0277, already synced in dossiers/Physics/Quantum/Contextuality/OddPrimeStabilizerWeyl.json) already proves the single-qudit pure-state discrete Hudson theorem in the formal kernel for every odd prime dimension p != 2 (including d = 5, 7, 11, ... > 3), leaving only composite odd dimensions and multi-qudit systems unformalized in PhysProof (HeadlineScopeLedger.lean:977-979). Moreover, saying they 'remain open' without specifying 'unformalized in PhysProof' misleads readers, since Gross (2006, arXiv:quant-ph/0602001, Theorem 2, PDF p. 2) already proved the discrete Hudson theorem for all odd dimensions d and n-qudit systems.",
    "sources": [
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/public/lab_magic.js#L1250-L1255",
      "https://github.com/mischa-thisness/physproof-live/blob/a22973a79277a213fed0e3e30a7b35df02a8c8f6/dossiers/Physics/Quantum/Contextuality/OddPrimeStabilizerWeyl.json#L105-L106",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/Quantum/Contextuality/OddPrimeStabilizerWeyl.lean#L212-L215",
      "D. Gross, 'Hudson's Theorem for finite-dimensional quantum systems,' J. Math. Phys. 47, 122107 (2006), arXiv:quant-ph/0602001v3 (opened full PDF: p. 2, Theorem 2; Sec. III, pp. 7-9)"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 59,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Our text lists `\"spacelike locality (\\`PP-0111\\`)\"` among what PhysProof proves (`docs/GUIDE.md#L59`) and tags `\"PP-0111\"` `\"free locality\"` to `PhysProof.freeScalarField_locality_iff_im_massShell_inner_eq_zero` (`TagRegistry.lean#L299`), but that theorem (`ScalarField.lean#L944-L965`) proves only an `↔` equivalence between spacelike commutativity of `segalFieldFn` on `scalarFPDomain` and vanishing imaginary mass-shell inner product (`Im ⟨Ef, Eg⟩ = 0`) via the general algebraic criterion `segalFieldFn_commute_iff_im_inner_eq_zero` (`#L925-L931`). It does not prove that `Im ⟨Ef, Eg⟩ = 0` at spacelike separation or that spacelike-separated free scalar fields commute, which is instead proved in separate untagged theorems (`PauliJordanCausalSupport.lean#L71-L81` and `FreeScalarLocality.lean#L10-L21`, as `HeadlineScopeLedger.lean#L1483` explicitly notes).",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/docs/GUIDE.md#L54-L59",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/TagRegistry.lean#L299-L301",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Physics/QFT/FreeField/ScalarField.lean#L944-L965"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  },
  {
    "n": 60,
    "first": "yes",
    "second": "yes",
    "third": null,
    "final": "yes",
    "severity": "medium",
    "reason": "Both `HeadlineScopeLedger.lean#L870` (`\"single-shot E_P0[E_bayes] <= 1; Ville on DyadicLBInt\"`) and `TagRegistry.lean#L694` (`\"SAVI MDL E-Process Boost\"`) are attached to `bayesian_redundancy_e_expectation_le_one` (`SaviMdlEProcess.lean#L158-L166`), which proves only a static single-shot finite-sample e-variable bound (`0 <= E_bayes`, `E_bayes = Z_M / P_0`, `E_P0[E_bayes] <= 1`) — not a sequential anytime-valid e-process over stopping times (Ramdas et al. 2023, `arXiv:2210.01948`, Sec. 2.1 & 2.4, PDF pp. 4-5), with no Ville clause, no `DyadicLBInt`, and no dimensional boost (`dimensional_prior_conditioning_wealth_boost` at `#L412` is a separate untagged theorem). Even in the separate untagged theorem `savi_mdl_ville_domination_certificate` (`#L72-L95`), the Ville inequality (`#L82-L84`) is `m.ville_bound` on `NullOutcomeModel`'s `Nat` `betNum`/`betDen` (`E4DischargeCore.lean#L142-L148`), not Ville on `DyadicLBInt`.",
    "sources": [
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/HeadlineScopeLedger.lean#L866-L874",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/TagRegistry.lean#L694-L698",
      "https://github.com/mischa-thisness/PhysProof/blob/87dc11c5903f862425c62882127b18f743f641ce/PhysProof/Validation/RawData/SaviMdlEProcess.lean#L72-L96",
      "A. Ramdas, P. Grunwald, V. Vovk, and G. Shafer, 'Game-Theoretic Statistics and Safe Anytime-Valid Inference,' arXiv:2210.01948v2 (opened full PDF: p. 1, Abstract; Sec. 1, p. 2, Eq. (1))",
      "P. Shaw et al., arXiv:2509.22445 (opened full PDF: Sec. 3, p. 4, Eq. (2); Sec. 5, p. 7, Eqs. (9)-(10))"
    ],
    "explanation": "fits",
    "changed_by_explanation": false
  }
]
```
