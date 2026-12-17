# P1 · Operator Algebras, Spectral Theory & Measure Dynamics (`operator-spectral`)

**Scope:** Unbounded self-adjoint operators, Stone's theorem, Borel functional calculus, Tomita–Takesaki modular theory, Type $\mathrm{II}_1$ von Neumann factors, Hilbert–Schmidt & infinite-dimensional Jentzsch–Perron kernels, optimal transport ($W_2$ Brenier stability), Euclidean Sobolev embeddings, and reusable Mathlib extensions (`PhysProof/Mathlib/*`).

- **Project #3 Pillar:** `P1 · operator-spectral`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Unbounded Operator, Spectral, von Neumann Factor & Sobolev Foundation
- **Tags:** `PP-0006`, `PP-0038`, `PP-0101`, `PP-0102`, `PP-0160`, `PP-0182`, `PP-0183`, `PP-0184`, `PP-0185`, `PP-0186`, `PP-0187`, `PP-0188`, `PP-0189`, `PP-0190`, `PP-0213`, `PP-0224`, `PP-0229`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* (none)
- **Done criteria:** Pure-kernel Stone's unitary-group bijection (`PP-0006`), Borel PVM spectral theorem (`PP-0101`), Hilbert–Schmidt Riesz–Fredholm alternative (`PP-0038`, `PP-0160`), Type $\mathrm{II}_1$ single generation & interpolated free group factor isomorphism (`PP-0188`, `PP-0189`), Crouzeix constant-2 (`PP-0187`), Voiculescu free entropy separation (`PP-0213`), strong Kadison–Kastler stability (`PP-0224`), and Euclidean Rellich–Kondrachov $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$ (`PP-0229`) compiled cleanly with zero custom axioms.

## 2. [ ] Wave 3 OpenAI-Math Continuum Coulomb Hardness (`275 ContinuumCoulombHardness`)
- **Tags:** `PP-0229`, `PP-0219`, `PP-0223`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P1.1`, `P4.1`
- **Done criteria:** Bridge `EuclideanRellichAdapter.lean` ($H_0^1 \hookrightarrow L^2$, `PP-0229`) into the Wave 3 continuum Coulomb hardness cone (`275`) under `PhysProof/Analysis/Sobolev/` or `PhysProof/Physics/CondensedMatter/`, verify zero custom axioms via `assert_pure_kernel`, register its `headline_scope` grade, and pass `RootGates` + blind 3-mode `/lean-audit`.

## 3. [ ] Crossed-Product Type II_1 Entropy Bridge & Wave 1A Mathlib-Debt Retirement
- **Tags:** `PP-0188`, `PP-0189`, `PP-0101`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P1.1`
- **Done criteria:** Land `PhysProof/Analysis/ModularTheory/CrossedProductEntropyBridge.lean` proving finite/tracial Type $\mathrm{II}_1$ relative-entropy deficit $\Delta S = -D(\rho \| \tau_{\max}) \le 0$ linking `TomitaFundamental` and `FactorGenerationBridge`, retire Wave 1A `MathlibDebt` operator/measure axioms without statement weakening, and pass `RootGates` + `check_lean_hygiene.py --vendor-audit`.

## 4. [ ] Upstream CC0-1.0 Operator & PhysProof/Mathlib Transpiler Slices (`T1-1`, `T1-5`)
- **Tags:** `PP-0006`, `PP-0038`, `PP-0160`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P1.1`, `P9.2`
- **Done criteria:** Export `T1-1` (`PhysProof/Mathlib/*`, 7 clean-room `CC0-1.0` files excluding Apache-2.0 `SchurHadamard.lean`) and `T1-5` (infinite-dimensional `Jentzsch*`/`ContinuousKernel*` + `<=750`-LOC split `AnalyticVector`) via `export_tauceti_pr.py`, verifying `module` headers, docstrings, `0 set_option`, and clean upstream compilation against `TauCeti` (`OperatorTheory` Layers 5–6) and `Mathlib4`.
