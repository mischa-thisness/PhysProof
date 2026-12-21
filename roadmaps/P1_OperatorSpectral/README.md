# P1 · Operator Algebras, Spectral Theory & Measure Dynamics (`operator-spectral`)

**Scope:** Unbounded self-adjoint operators, Stone's theorem, Borel functional calculus, Tomita–Takesaki modular theory, Type $\mathrm{II}_1$ von Neumann factors, Hilbert–Schmidt & infinite-dimensional Jentzsch–Perron kernels, optimal transport ($W_2$ Brenier stability), Euclidean Sobolev embeddings, and reusable Mathlib extensions (`PhysProof/Mathlib/*`).

- **Project #3 Pillar:** `P1 · operator-spectral`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Unbounded Operator, Spectral, von Neumann Factor & Sobolev Foundation
- **Tags:** `PP-0006`, `PP-0038`, `PP-0101`, `PP-0102`, `PP-0160`, `PP-0182`, `PP-0183`, `PP-0184`, `PP-0185`, `PP-0186`, `PP-0187`, `PP-0188`, `PP-0189`, `PP-0190`, `PP-0213`, `PP-0224`, `PP-0229`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* (none)
- **Done criteria:** Pure-kernel Stone's unitary-group bijection (`PP-0006`), Borel PVM spectral theorem (`PP-0101`), Hilbert–Schmidt Riesz–Fredholm alternative (`PP-0038`, `PP-0160`), Type $\mathrm{II}_1$ single generation & interpolated free group factor isomorphism (`PP-0188`, `PP-0189`), Crouzeix constant-2 (`PP-0187`), Voiculescu free entropy separation (`PP-0213`), strong Kadison–Kastler stability (`PP-0224`), and Euclidean Rellich–Kondrachov $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$ (`PP-0229`) compiled cleanly with zero custom axioms.

## 2. [ ] Wave 3 OpenAI-Math Continuum Coulomb Hardness (`275 ContinuumCoulombHardness`, VMA-Gated)
- **Tags:** `PP-0229`, `PP-0219`, `PP-0223`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P1.1`, `P4.1`
- **Done criteria:** Bridge `EuclideanRellichAdapter.lean` ($H_0^1 \hookrightarrow L^2$, `PP-0229`) into the Wave 3 continuum Coulomb hardness cone (`275`) cleanly via Lean `v4.37.0` `module`-sealing or read-through proxy (`< 45,000` peak Linux VMAs per `CNL-20261220-BEA0`), verify zero custom axioms via `assert_pure_kernel`, register its `headline_scope` grade, and pass `RootGates` + blind 3-mode `/lean-audit`.

## 3. [x] Crossed-Product Type II_1 Entropy Bridge (Wave 4)
- **Tags:** `PP-0188`, `PP-0189`, `PP-0101`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`
- **Done criteria:** Landed `PhysProof/Analysis/ModularTheory/CrossedProductEntropyBridge.lean` (`8de572f7`, finite-tracial Witten–CLPW generalized entropy deficit $S_{\mathrm{gen}}(\sigma_\beta) - S_{\mathrm{gen}}(\rho) \ge 0$), verified `EXIT 0` across `RootGates` + `check_lean_hygiene.py --vendor-audit` + blind 3-mode `/lean-audit`.

## 4. [ ] Upstream CC0-1.0 Operator & PhysProof/Mathlib Transpiler Slices (`T1-1`, `T1-5`)
- **Tags:** `PP-0006`, `PP-0038`, `PP-0160`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P1.1`, `P9.2`
- **Done criteria:** `T1-1` (`PhysProof/Mathlib/*`, `8` files, `1,686` LOC) compiled & staged via `export_tauceti_pr.py`; complete `T1-5` (infinite-dimensional `Jentzsch*`/`ContinuousKernel*` + `<=750`-LOC split `AnalyticVector`) and submit clean `CC0-1.0` upstream PRs against `TauCeti` (`OperatorTheory` Layers 5–6) and `Mathlib4` upon human approval.

## 5. [ ] Pure-CIC_0 Integer Gram PSD (`CNL-20261220-BEA0` PR 3A) & Wave 1A Mathlib-Debt Retirement
- **Tags:** `PP-0188`, `PP-0189`, `PP-0101`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P1.1`, `P1.3`
- **Done criteria:** Land clean-room `CC0-1.0` pure-`CIC_0` `PhysProof/Analysis/Operator/IntegerGramPSDCert.lean` (`0` axioms, `0` Mathlib, `0` VMA bloat, browser Wasm closure), and retire provable Wave 1A `MathlibDebt` (`13` active) & `DegenerateStatements` (`9`) operator/measure axioms without statement weakening.
