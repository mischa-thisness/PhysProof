# DeepMind `formal-papers*` (43/43 Repos) → PhysProof: Verified Theorem Survey & Integration Proposal

**Top-Line Summary:** An exhaustive, independently verified audit of all **43 `google-deepmind/formal-papers*` repositories** enumerated **26,478 formalized papers** and **308,845 `.lean` files** (including **84,018 `PaperLib` modules**), of which **26,452 / 26,478 papers (99.90%)** are **100% kernel-pure** (`{propext, Classical.choice, Quot.sound}`, `0` `sorry`) on `leanprover/lean4:v4.36.0`—only **3 Lean commits and 478 Mathlib4 commits (20 days)** ahead of PhysProof (`v4.36.0-rc2`). These repositories contain verified, kernel-pure direct discharges or headline upgrades for **15+ of PhysProof's highest-priority axioms, vendored `sorry`s, and `toy_model`/`clauses` headlines** (including 7 `Metatheory` `IsDefEq` axioms/opaques, `sandwichedRenyiEntropy_DPI_ax`, `IsPerfectHaPPY`, `KillingFormNegativeDefinite`, `WilsonActionClassicalLimitHolds`, `LCQFT.*`, $\pi_3(SU(2))\cong\mathbb{Z}$ for `gribov_no_global_gauge_axiom`, `PP-0009`/`0010`, `PP-0018`/`0019`, and `PP-0022`/`0023`), while confirming sharp honest gaps where original formalization remains required.

> [!IMPORTANT]
> **Verification Status:** 43/43 repositories audited (`missing = 0`, `extra = 0`, `0` GitHub API truncations). Full transitive import BFS across **499 `PaperLib` modules** + **484 `PaperLib` modules** imported by all 76 audited Tier-1/pure-Mathlib papers confirmed **0 `@[megatheorem]`**, **0 `@[megatheorem_corollary]`**, **0 custom `axiom`**, **0 `sorry`/`admit`**, and **0 `native_decide`** leaks. Local `PhysProof` worktree remained strictly read-only and untouched throughout.

---

## 1. Executive Scorecard & Complete 43/43 Repository Census

Independently reconciled against the live `google-deepmind` organization (471 public repositories on `2026-12-05`; exactly **43** match `formal-papers*`, all Apache-2.0, `Copyright 2026 Google LLC`). Because GitHub's `/contents` endpoint silently truncates at 1,000 items (confirmed on `formal-papers-2025/arxiv`), every populated archive was enumerated via full `git ls-tree -r --name-only HEAD` and verified 1-to-1 against machine-readable catalogs.

| Repo / Group | Repos | Papers | `arxiv/` | `journals/` | `other/` | `.lean` Files | Kernel-Pure Papers | Non-Std Axioms | `sorry > 0` | Status |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| [`formal-papers`](https://github.com/google-deepmind/formal-papers) (`PaperLib`, `642cfe61`) | 1 | — | — | — | — | **84,018** | 7,765 / 7,816 audited (99.35%) | 51 audited files (67 `@[megatheorem]`) | 0 | **Verified** |
| `formal-papers-pre1500`, `1500s`–`1990s`, `2000`–`2003` | 19 | **0** | 0 | 0 | 0 | **0** | 0 | 0 | 0 | **Empty 5 KB scaffolds** (all 19 verified, `truncated=false`) |
| `formal-papers-2004` through `2007` | 4 | **9** | 8 | 1 | 0 | **60** | 9 (100%) | 0 | 0 | **Verified** (`2004`:2, `2005`:2, `2006`:2, `2007`:3) |
| `formal-papers-2008` through `2014` | 7 | **591** | 583 | 8 | 0 | **4,537** | 591 (100%) | 0 | 0 | **Verified** (`08`:46, `09`:62, `10`:77, `11`:64, `12`:106, `13`:109, `14`:127) |
| `formal-papers-2015` through `2019` | 5 | **1,004** | 970 | 5 | 29 | **8,370** | 1,004 (100%) | 0 | 0 | **Verified** (`15`:152, `16`:132, `17`:156, `18`:230, `19`:334) |
| `formal-papers-2020` through `2022` | 3 | **6,656** | 6,610 | 3 | 43 | **56,253** | 6,656 (100%) | 0 | 0 | **Verified** (`20`:733, `21`:2,756, `22`:3,167) |
| *(Subtotal: `2004`–`2022`)* | *(19)* | ***8,260*** | *8,171* | *17* | *72* | ***69,220*** | ***8,260 (100.00%)*** | ***0*** | *0* | *1:1 bijection (`catalog_pre_2022.tsv`)* |
| [`formal-papers-2023`](https://github.com/google-deepmind/formal-papers-2023) | 1 | **3,652** | 3,646 | 0 | 6 | **31,071** | **3,644** (99.78%) | **8** | 0 | **Verified** (`miss=0, ext=0`) |
| [`formal-papers-2024`](https://github.com/google-deepmind/formal-papers-2024) | 1 | **4,246** | 4,231 | 0 | 15 | **36,044** | **4,229** (99.60%) | **17** | 0 | **Verified** (`miss=0, ext=0`) |
| [`formal-papers-2025`](https://github.com/google-deepmind/formal-papers-2025) (`dbf49932`) | 1 | **4,837** | 4,824 | 2 | 11 | **41,732** | **4,837** (100.00%) | **0** | 0 | **Verified** (`miss=0, ext=0`) |
| [`formal-papers-2026`](https://github.com/google-deepmind/formal-papers-2026) (`18792c65`) | 1 | **5,483** | 5,463 | 1 | 19 | **46,760** | **5,482** (99.98%) | **1** (`2608.06810`) | 0 | **Verified** (`miss=0, ext=0`) |
| **GRAND TOTAL (`formal-papers*`)** | **43 / 43** | **26,478** | **26,335** | **20** | **123** | **308,845** | **26,452 / 26,478 (99.90%)** | **26 papers** | **0** | **100% COVERAGE PASS** |

### Clearly Separated Secondary Appendix (3 Adjacent Non-`formal-papers` DeepMind Lean Repos)
Excluded from all 43-repo counts above and audited separately for completeness:
- [`google-deepmind/formal-quantum-computation`](https://github.com/google-deepmind/formal-quantum-computation) (67 `.lean`, `v4.35.0`, Apache-2.0): Physlib `QuantumInfo` + Quantum Hoare Logic + Selinger Loewner $\omega$-CPO on partial density operators (`PartialDensityOperator.lean`). Useful API reference; discharges 0 PhysProof axioms.
- [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (2,227 `.lean`, `v4.33.1`, Apache-2.0): Unproved open conjecture statements only (`OpenQuantumProblems/{4,13,23,35}`, `MontgomeryPairCorrelationConjecture`, `RiemannHypothesis`). Statements-only cross-check; cannot discharge any axiom/`sorry`.
- [`google-deepmind/alphaproof-nexus-results`](https://github.com/google-deepmind/alphaproof-nexus-results) (71 `.lean`, `v4.27.0`, Apache-2.0): **Verifier catch (see §5.1):** `APNOutputs/AICollaborator/QuantumOptics/35.lean` leaves `ame_6_2_exists`, `ame_5_2_exists`, `ame_4_2_not_exists`, and `ame_7_2_not_exists` as **`sorry`** (lines 717–733)! Its genuine proved quantum result is **`yes_AME_11_5 : ExistsAME 11 5`** (L2138–2153, 11-qupent perfect tensor). For the 6-qubit HaPPY / AME(6,2) perfect tensor, use **`formal-papers-2022/arxiv/2210.02483`** instead (zero `sorry`, `v4.36.0`).

---

## 2. Toolchain, Dependency & License Compatibility Analysis

| Dimension | `PhysProof` (Local) | `google-deepmind/formal-papers*` | Migration & Porting Assessment |
|---|---|---|---|
| **Lean 4 Toolchain** | `leanprover/lean4:v4.36.0-rc2` | `leanprover/lean4:v4.36.0` | **+3 Lean commits** (`28b1ddb6`, `43c5deb0`, `611c117b`). Virtually zero core breakage. |
| **Mathlib4 Commit** | `9d581dfff2` (`2026-10-27`) | `fc4f59e577` (`2026-11-16`) | **+478 commits**, strictly linear fast-forward (20 days). Check `vendor/lean-quantuminfo/` on `v4.36.0`. |
| **Upstream Lake Deps** | Mathlib4 + vendored `vendor/lean-quantuminfo/` (MIT, 53 files) | Mathlib4 + **`TauCeti`** (`d91980bd`, Apache-2.0, strict standard-axiom CI) + `cslib` + `cslib-frontier` | **Critical verifier finding:** 16/20 apparently "Mathlib-only" `PaperLib` modules and >90% of physics papers transitively import `TauCeti` (1–119 modules). Very few physics targets need `cslib`. |
| **Lean 4 `module` System** | `0 / 1,372` files use `module` | `100%` enforced (`module`, `public import`, `@[expose]`) | Selective copied files require mechanical stripping of `module`/`public`/`@[expose]` keywords; Lake dependencies work cleanly as-is. |
| **Linter Alignment** | `autoImplicit = false`, `mathlibStandardSet = true`, + 7 PhysProof root linters | `autoImplicit = false`, `mathlibStandardSet = true`, `warn.sorry = true`, `warningAsError = true` | Strong baseline alignment; every ported theorem still requires `#print axioms`, all 7 PhysProof linters, and `/lean-audit`. |
| **License (`Apache-2.0` → `CC0-1.0`)** | Core `CC0-1.0` + established Apache-2.0 exception in [NOTICE.md](../../NOTICE.md) | Apache-2.0 (`Copyright 2026 Google LLC`) | **Cleanly compatible** via PhysProof's existing `NOTICE.md` + `LICENSES/Apache-2.0.txt` + per-directory `NOTICE.md` pattern (never relicense adapted files to CC0-1.0; keep `Copyright 2026 Google LLC`, commit SHAs, modification notes, and CC BY paper attribution comments). |

```mermaid
flowchart LR
    A["Wave 1: Zero-Dep Immediate Ports (v4.36.0-rc2)"] --> B["Strip module/public headers & verify on Colab"]
    B --> C["Immediate Discharges: 7 Metatheory axioms (2403.14064), Pure Lean Chaitin (2606.12462), Constructor Theory (2401.05364), 4 pure-ML PaperLib leaves"]
    C --> D["Decision Gate: Option B Upgrade"]
    D --> E["Bump PhysProof +3 Lean / +478 Mathlib to v4.36.0 + Pin Apache-2.0 TauCeti (skip Cslib)"]
    E --> F["Wave 2: Unlock >95% of Tier-1 Discharges (Sandwiched Renyi DPI, KillingCartan, 2502.16151 pi_3 SU2, 2607.19067 H=xp, 2601.10409 Recurrence, 2210.02483 HaPPY, 2606.29404 Cluster, 2508.15907 KMS, 2308.01051 phi4 RP, 2306.08449 AQFT)"]
```

---

## 3. Tier 1: Canonical Verified Direct Discharges & Headline Upgrades

All cross-repo overlaps between `PaperLib`, `2004–2022`, `2023–2024`, and `2025–2026` have been resolved to the **single strongest verified canonical source**. Every declaration below was verified in primary `.lean` source with **0 `sorry`**, **0 custom `axiom`**, **0 `@[megatheorem]`**, and **0 `native_decide`** across its full transitive closure. Transitive dependency counts are denoted **`tPL / tTC / tCS`** (`PaperLib` / `TauCeti` / `Cslib`).

### 3.1 Formal Metatheory (`Foundations/Metatheory/`) — 7 Direct Axiom/Opaque Discharges (Zero-Dep Wave 1!)
1. **[`formal-papers-2024/arxiv/2403.14064`](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2403.14064)** — Mario Carneiro (2024), *Lean4Lean: Verifying a Typechecker for Lean, in Lean* | **Pure Mathlib (`0 / 0 / 0`)**, `{propext, Quot.sound}` only!
   - **Verified Declarations:** `VEnv.IsDefEq` (13 inductive rules), `VEnv.IsDefEq.closedN`, `weakN`, `instL`, `instN`, `isType`, `instDF`, `joint_nonvacuity_metatheory`, `instDF_fails_without_ctxWF`.
   - **PhysProof Target:** Directly discharges **7 of 9** uninterpreted axioms/opaques in [VExpr.lean](../../PhysProof/Foundations/Metatheory/VExpr.lean), [Soundness.lean](../../PhysProof/Foundations/Metatheory/Soundness.lean), and [Lean4LeanAdapter.lean](../../PhysProof/Foundations/Metatheory/Lean4LeanAdapter.lean): `IsDefEq`, `OnCtx`, `WFEnv`, `AgreesWithLean4Lean`, `IsDefEq.closedN'`, `IsDefEq.weakN`, `IsDefEq.isType` (+ 3 adapter axioms).
   - **Exact Scope Boundary:** Does **NOT** discharge `IsDefEq.uniq` (`UniqueTypingConjecture` is explicitly an open `Prop` predicate in `Conjectures.lean`) nor `typeCheck_sound` / `self_verification_chain`.
2. **[`formal-papers-2026/arxiv/2606.12462`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.12462)** — Thierry Coquand (2026), *Auto formalisation of Chaitin and of the surprise incompleteness Theorem* | **100% Pure Lean 4 `Init` (`dML=0, 0 / 0 / 0`)**, 0 discrepancies!
   - **Verified Declarations:** `T_consistent` (`Syntax.lean:420`), `chaitin_internal` (`Chaitin.lean:686`), `chaitin_proof_transformer` (`Chaitin.lean:713`).
   - **PhysProof Target:** Instant drop-in for `Foundations/Metatheory/` & `Foundations/InfoTheory/Kolmogorov/` (note: operates in Basic Recursive Arithmetic $T$, so it enriches internal verification rather than closing Brainfuck `self_verification_chain`). Pair with truly pure-Mathlib `PaperLib/Computability/KolmogorovComplexity/Incompleteness.lean` (`4 / 0 / 0`).

### 3.2 Quantum Information & Matrix Analysis (`sandwichedRenyiEntropy_DPI_ax` + Vendored `QuantumInfo` Sorrys)
3. **[`formal-papers` (`PaperLib`)](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/InformationTheory)**:
   - `InformationTheory/QuantumEntropy/SandwichedRenyi.lean` (`7 / 24 / 0`): Beigi vertical-strip complex interpolation DPI for arbitrary PTP maps ($\alpha > 1$, `PosDef σ, Ψ σ`) + `Fin 2` strict-gap witness (`L1062`).
   - `InformationTheory/Quantum/PositiveDataProcessing.lean` (`14 / 26 / 0`): Müller–Hermes–Reeb Hadamard 3-lines proof + full `PosSemidef` Umegaki relative entropy DPI ($\alpha = 1$, `L937`) for arbitrary PTP maps.
   - `InformationTheory/QuantumEntropy/DataProcessing.lean` (`tTC=22`): `jointConvex_relativeEntropy` (`L467`) + `exists_kraus_of_isCompletelyPositiveMap_of_isTracePreservingMap` (`L921`).
   - `Analysis/Matrix/LiebConcavity.lean` (`tTC=7`): `concaveOn_re_trace_exp_add_cfc_log` (`L613`); `EntropyHolevoBridge.lean` (`tTC=76`): quantum Pinsker (`L822`), Holevo bound (`L982`), Araki–Lieb (`L1032`), Fannes–Audenaert (`L1197`).
   - **PhysProof Target:** **Directly retires PhysProof's sole vendored axiom `sandwichedRenyiEntropy_DPI_ax`** (verified in local `vendor/lean-quantuminfo/QuantumInfo/Finite/Entropy/DPI.lean:412` to cover `1 ≤ α`, matching `SandwichedRenyi` via $\sigma + \varepsilon I$ limit for $\alpha > 1$ + `PositiveDataProcessing` at $\alpha = 1$!) AND discharges vendored `sorry`s **`qRelativeEnt_joint_convexity`** and **`exists_kraus`**. *(Supersedes `2203.02789`, `2209.06118`, `2601.11040` [`dCS=6`], `2202.02184` [`dCS=4`], and commuting-only `2604.06908`.)*
4. **[`formal-papers-2025/arxiv/2510.00121`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2510.00121)** — Curt Healey (2025), *On a comprehensive review of a proof of Löwner's theorem* | `tPL=2 / tTC=6 / tCS=0` (direct; low deps)
   - **Verified Declarations:** `loewner_theorem` (`LoewnerTheorem.lean:1324`), $C^1$/$C^2$ Daleckii–Krein chain rules `deriv_cfc_comp` / `deriv_deriv_cfc_comp` (`MatrixChainRule.lean:944,1148`), `isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix` (`LoewnerMatrix.lean:638`).
   - **PhysProof Target:** Operator-monotone / Fréchet matrix calculus supporting vendored `lieb_thirring_le_one`, `trace_rpow_add_le`, and `Analysis/CStarAlgebra/`.
5. **High-Value QIT Complements:**
   - [`formal-papers-2024/arxiv/2408.03086`](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2408.03086) (`4 / 8 / 0`, full GKSL Lindblad + `exists_orthogonal_kraus_of_isCompletelyPositive`),
   - [`formal-papers-2023/arxiv/2307.13097`](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2307.13097) (`31 / 46 / 0`, Hansen: all 5 concavity/convexity regimes of $\mathrm{Tr}(K + H^* A^p H)^s$ + Ando convexity),
   - [`formal-papers-2024/arxiv/2411.19890`](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2411.19890) (`24 / 38 / 0`, *CMP* 2025: BKM metric, Umegaki DPI & reverse-DPI),
   - [`formal-papers-2022/arxiv/2211.13372`](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2211.13372) (Lin–Kim–Hsieh operator SSA + AQFT relative modular operators), [`2102.06708`](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2102.06708) (infinite-dim Fock `opRelativeEntropy` & Petz–Rényi $\alpha\to 1^-$), [`1609.08975`](https://github.com/google-deepmind/formal-papers-2016/tree/main/arxiv/1609.08975) (`PL=0`, universal $C^*$-algebra GNS adjunction).

### 3.3 Holographic Perfect Tensors (`IsPerfectHaPPY`)
6. **[`formal-papers-2022/arxiv/2210.02483`](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2210.02483)** — Refik Mansuroglu & Hanno Sahlmann (2022), *No Invariant Perfect Qubit Codes* | `11 / 37 / 0`
   - **Verified Declarations:** `isPerfectTensor_wheelFiveQubitState` (`NoQubitCodes.lean:722–920`), `no_invariant_perfect_qubit_code`, plus `PaperLib.InformationTheory.QuantumEntropy.ScottBound`.
   - **PhysProof Target:** **Genuine zero-`sorry`, `v4.36.0` witness for the 6-qubit AME(6,2) / HaPPY `[[5,1,3]]` perfect tensor** targeting `IsPerfectHaPPY` (`Foundations/Pregeometry/TensorNetwork.lean:208`) — plus the $SU(2)$-spin-network obstruction theorem! *(Replaces `alphaproof-nexus-results/35.lean`, whose `ame_6_2_exists` was caught as `sorry` by the verifier.)* Note: retiring `IsPerfectHaPPY.placeholder` still requires replacing the `opaque` declaration with a genuine `def`.

### 3.4 Gauge Theory, Principal Bundles, Gribov Obstruction & Wilson Limit (`gribov_no_global_gauge_axiom`, `WilsonActionClassicalLimitHolds`, `LieAlgValued{1,2}FormIsSmooth`, `PP-0001/0002/0011`)
7. **[`formal-papers-2025/arxiv/2502.16151`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2502.16151)** — Silvester G. A. Borsboom & Hessel B. Posthuma (*SciPost Phys.* 20, 2026), *Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills Theory* | `5 / 91 / 0`
   - **Verified Declarations:** `su2PiThreeEquiv : HomotopyGroup (Fin 3) TauCeti.SU2 1 ≃* Multiplicative ℤ` (`GaugeQuotientExamples.lean:206`), `su2QuotientEquiv` ($\mathcal{G}^I/\mathcal{G}^\infty_0 \simeq^* \mathbb{Z}\times SU(2)$, `L236`), `PrincipalConnection` (`Defs.lean:651`), `curvatureForm` (`Defs.lean:674`), `principalConnectionEquivAdjointLieFormOfRef_apply` (`AdjointBundleForms.lean:575`), `SmoothGaugeGroup`, `GaussConstraintSurface`, `FormHodgeConformal`.
   - **PhysProof Target:** Supplies the core topological obstruction $\pi_3(SU(2))\cong\mathbb{Z}$ for `gribov_no_global_gauge_axiom` (note: Singer's 1978 non-triviality of $\mathcal{A}\to\mathcal{A}/\mathcal{G}$ still requires an assembly step), genuine smooth principal connections/curvature/adjoint forms replacing `LieAlgValued{1,2}FormIsSmooth` and non-smooth `Connection.lean` (root blocker for `horizontalLift_exists_unconditional`/`horizontalLift_unique`), and continuum YM configuration space for `PP-0001`/`PP-0002`/`PP-0011`.
8. **[`formal-papers-2026/arxiv/2607.07692`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.07692)** — A. Arnal, F. Casas, J. L. Ruiz-Benito (2026), *Error bounds for the truncated Baker–Campbell–Hausdorff and Zassenhaus formulas in unitary problems* | `3 / 9 / 0` (low deps!)
   - **Verified Declarations:** `bchPhi_eq_dynkinBchPhi` (`BCHDynkin.lean:595`), `bch_three_explicit_bound` (`BCHExplicitBounds.lean:892`), `zassenhaus_bound_two` (`Zassenhaus.lean:1205`) for skew-adjoint elements in any complete $C^*$-ring.
   - **PhysProof Target:** **Directly discharges the $O(a^3)$ plaquette expansion behind `WilsonActionClassicalLimitHolds`** (stronger and lighter than `PaperLib/Geometry/Lie/Exponential/Expansions.lean` [`tTC=20`] and `2411.11184` [`tTC=46`]).
9. **[`formal-papers-2026/arxiv/2605.01028`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2605.01028)** — Hulak, Ramos, de Queiroz (2026), *Stokes' Theorem for Smooth Singular Cubes in Lean 4* | `0 / 5 / 0` (0 discrepancies!) & **[`formal-papers-2024/arxiv/2411.06296`](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2411.06296)** (full de Rham Theorem, `tTC=69`) & **`PaperLib/Geometry/PseudoRiemannian/ParallelTransport.lean`** (`2 / 23 / 0`, smooth Dyson-series ODE parallel transport template for restating `Connection.lean`).
   - **Verified Declarations:** `pullback_extDeriv` (`SingularCubes.lean:526`), `singularStokes` (`SingularCubes.lean:570`), `stokes_smooth`, `dd_zero_abstract`.
   - **PhysProof Target:** Upgrades `Geometry/FiberBundle/ExteriorDerivative.lean` and curvature/Chern–Simons integration.

### 3.5 Compact Lie Groups, Killing Form & GUT Anomaly Cancellation (`KillingFormNegativeDefinite`, `LieGroupRepIsSmooth`, `PP-0009`/`PP-0010`)
10. **[`PaperLib`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib) Compact Lie Bundle:**
    - `Topology/CompactGroup/PeterWeyl/KillingCartan.lean` (`21 / 119 / 0`) + essential non-circularity link **`Geometry/Lie/CompactLieAlgebra.lean`** (`17 / 102 / 0`, `LieGroup.isCompact_lieAlgebra_of_compactSpace`) + `Algebra/Lie/CompactChevalleyForm.lean` (`tTC=84`, `killingForm_compactChevalleyForm_self_neg` `L637`, `isSimple_compactChevalleyForm` `L702` for all `A–G`) + `TauCeti.Geometry.Lie.AutomaticSmoothness`.
    - **PhysProof Target:** **Directly discharges `KillingFormNegativeDefinite` and `LieGroupRepIsSmooth`** (and proves existence/simplicity of all compact simple real forms `A–G`; full Cartan–Killing classification *converse* for `compact_simple_classification` remains open).
11. **[`formal-papers-2022/arxiv/2205.03428`](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2205.03428)** — Alessandro Podo & Filippo Revello (2022), *Integer solutions to the anomaly cancellation equations* | `3 / 10 / 0` & **[`formal-papers-2025/arxiv/2507.22981`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2507.22981)** (Keppeler–Sjodahl–Telalovic, $N$-independent $SU(N)$ Weyl characters & King/Weyl dimension formula, `16 / 57 / 0`).
    - **Verified Declarations:** `suAntiFundRep`, `suAntisymRep` ($\Lambda^2(\mathbb{C}^N)$), `suSymRep`, `cubicTrace`, `hasDynkinIndex_suAntisymRep` (`2205.03428`); `specialUnitaryWeylChar_mul_eq_sum_pairPairMultiplicity` (`2507.22981/AppendixA.lean:288`).
    - **PhysProof Target:** **Upgrades `PP-0009` (`anomaly_cancels_su5`) and `PP-0010` (`gravitational_anomaly_cancels`) from `toy_model` → `whole`**! **Scope note:** `2205.03428`'s `ChiralMultiplet` pairs $(r_i, p_i)$ with $(\bar{r}_i, q_i)$ (vectorlike under $G_{\text{SM}}$), so proving Georgi–Glashow chiral `cubicTrace (suAntiFundRep 5) + cubicTrace (suAntisymRep 5) = 0` and $\mathrm{Tr}_{\bar{5}\oplus 10}(Y) = 0$ requires a short ~50-line bridge directly on top of `2205.03428`'s verified `suAntisymRep 5`, `suAntiFundRep 5`, and `cubicTrace` carriers.

### 3.6 Constructive QFT, Cluster Expansions, Reflection Positivity, RG, Mass Gap & Lattice Gauge (`uv_stability`, `mathlib_debt_limit_cluster_decomposition`, `PP-0005`, `PP-0007`, `ElitzurTheoremHolds`)
12. **[`formal-papers-2026/arxiv/2606.29404`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.29404)** (`0 / 1 / 0`, **near-pure Mathlib!**) & **[`formal-papers-2025/arxiv/2508.12078`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2508.12078)** (`2 / 1 / 0`) — Jan Philipp Neumann, *A Multi-Body Dobrushin–Sokal Criterion (Parts I & II)*
    - **Verified Declarations:** `dobrushin_sokal` (`DobrushinSokal.lean:527`), `volPartitionFun_eq_exp_volMayerSeries` (`PartitionMayerBounds.lean:572`), `gruber_kunz` (`PolymerGas.lean:836`), `ks_picard_convergence_of_dobrushin` (`2508.12078/CoveringBound.lean:1225`).
    - **PhysProof Target:** **Premier near-zero-dependency polymer Mayer cluster-expansion engine** for `uv_stability` (`Physics/QFT/Constructive/ClusterExpansion`) — strictly stronger and far lighter than `PaperLib`'s `HardcoreKoteckyPreiss.lean` (`35 / 17 / 0`).
13. **[`formal-papers-2025/arxiv/2508.15907`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2508.15907)** — Adhikari, Henheik, Lemm, Wessel (2025), *Uniform-in-temperature locality estimates for weakly interacting quantum systems* | `5 / 15 / 0`
    - **Verified Declarations:** `thermodynamicLimitState_DoC` (`ThermodynamicLimit.lean:605`: infinite-volume uniform-in-$\beta$ exponential clustering on `QuasiLocalSpinAlgebra (Lattice D) (Fin q)`), `isKMSState_thermodynamicLimitState` (`L651`), disordered XXZ witness.
    - **PhysProof Target:** **Direct engine for `mathlib_debt_limit_cluster_decomposition` and `Analysis/ModularTheory/` infinite-volume KMS states** (subsumes `PaperLib/Analysis/CStarAlgebra/QuasiLocalSpinExt.lean`, which was spun out of this paper).
14. **[`formal-papers-2023/arxiv/2308.01051`](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2308.01051)** — Benjamin Ziebell (*Lett. Math. Phys.* 2024), *$\theta$-splitting Densities and Reflection Positivity* | `13 / 40 / 0` & **[`formal-papers-2026/arxiv/2608.21523`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2608.21523)** — Thomas R. Harvey (2026) | `0 / 5 / 0`
    - **Verified Declarations:** `isReflectionPositive_withDensity_exp_of_isThetaSplitting`, `isReflectionPositive_phi4_schwartz` (continuum $\mathcal{D}^*_\beta$, $\mathcal{S}(\mathbb{R}^{d+1})$, $\mathbb{Z}^{d+1}$ with non-degenerate witnesses); `ae_eq_of_reflectionPositive` & `qft_limit_pointwise_noGo` (`2608.21523/NoGoHigherDim.lean:743,850`: $d \ge 2$ continuous Euclidean RP fields cannot be pointwise-defined, proving why OS QFT requires $\mathcal{S}'(\mathbb{R}^d)$!).
    - **PhysProof Target:** Major continuum upgrade to `Physics/QFT/Constructive/ReflectionPositivity.lean` & `PP-0005`. Pair with `PaperLib/Analysis/Distribution/{SchwartzKernel,SchwartzSpace/Nuclear}.lean` (`tTC=10, 17`), `PaperLib/Analysis/PositiveDefinite/MercerSeries.lean` (`tTC=18`) + `2403.18368` (Mercer–Young matrix kernels for `PP-0007` / `transferMatrix_spectral_square_root_exists`), and **`2610.37346`** (`2 / 5 / 0`, Henstock–Kurzweil Feynman path integral + `freeField_wick_theorem`).
15. **[`formal-papers-2026/arxiv/2609.18356`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.18356)** (Fabio Arz, inverse-limit real-space RG `limitRGT`, `theorem_2_11`, `IsDLRGibbsMeasure`, `tTC=11`) & **[`formal-papers-2026/arxiv/2607.10765`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.10765)** (Rayudu–Takahashi, 0 discrepancies, uniform-in-$n$ Lee–Yang `spectral_gap` $\ge h/4$ & `norm_exactCorr_le_decay`, `28 / 52 / 0`) & **[`formal-papers-2025/arxiv/2510.21186`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2510.21186)** (Collins–Matsumoto, generalized $U(n)$ `unitaryWeingarten_formula` + `haar_eq_map_descendingReflectionProduct`, `7 / 20 / 0`) + **`PaperLib/Probability/StatisticalMechanics/LatticeGauge.lean`** (`16 / 45 / 0`, arbitrary 2-complex $U(N)$ Wilson lattice gauge character expansion).
    - **PhysProof Target:** Core constructive QFT, real-space RG, spectral-gap, and Haar/Weingarten lattice-gauge engines (`uv_stability`, `latticeGapSurvivesContinuumLimit_unconditional`, `ElitzurTheoremHolds` stepping stone — none discharges 4D YM continuum limit or infinite-volume non-abelian Elitzur end-to-end).

### 3.7 AQFT, Haag–Kastler, Spin–Statistics & Lorentzian Spacetime (`LCQFT.*`, `HaagKastler`, `PP-0008`)
16. **[`PaperLib/Geometry/Lorentzian/BernalSanchezSplitting.lean`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Geometry/Lorentzian)** (`17 / 47 / 0`) + `CauchyGlobalHyperbolic.lean` + `GerochTime.lean` + `Chronology.lean` (`tTC=27`):
    - **Verified Declarations:** Smooth arbitrary-dimension Bernal–Sánchez orthogonal splitting `M × ℝ ≃ₘ^∞ Y` (`L490`) & Cauchy diffeomorphism uniqueness (`L535`) with sharpness counterexamples.
    - **PhysProof Target:** **Directly replaces `LCQFT.{IsGloballyHyperbolicP,HasCauchySurfaceP}` placeholders** with genuine Lorentzian manifold definitions (prerequisite for restating `haagKastler_is_lcqft_on_minkowski_unconditional`).
17. **[`formal-papers-2023/arxiv/2306.08449`](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2306.08449)** — Ciolli, Ruzzi, Vasselli (*CMP* 2024) | **`5 / 3 / 0` (ultra-low deps!)** & **[`formal-papers-2025/arxiv/2509.12911`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2509.12911)** — van Luijk, Stottmeister, Wilming (2025, 0 discrepancies) | `12 / 26 / 0`
    - **Verified Declarations:** Infinite-dimensional `ObservableNet` (`latticeNet`), `cocycleCStarEquivalence`, DHR rigid symmetric tensor $C^*$-category (`hasConjugate_of_hasFiniteStatistics`) in `2306.08449`; `uhlmannProperty_iff_hasHaagDuality` (`MainTheorem.lean:540`) & `gnsSpinVonNeumann_hasLocalTomography_of_pure` (`ManyBodyGNS.lean:667`) in `2509.12911`.
    - **PhysProof Target:** Major concrete infinite-dimensional AQFT & Haag duality foundation for `Physics/QFT/Axioms/HaagKastler.lean` (`borchers_wightman_hk_net`, `haagKastler_is_lcqft_on_minkowski_unconditional`).
18. **[`formal-papers-2023/arxiv/2304.11394`](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2304.11394)** — Feng (2023), *Spin Statistics and Field Equations for any Spin* | `2 / 31 / 0`
    - **Verified Declarations:** `fockFreeField`, `gradedBracket_fockFreeField_fockFreeFieldAdjoint_eq_zero_of_spacelike`, `spin_statistics_theorem`, `massive_dirac_eq`, `proca_iff_kg_and_lorenz`.
    - **PhysProof Target:** Extends PhysProof's `Physics/QFT/FreeField/` from free scalar to arbitrary-spin massive free fields (Weinberg–Feng Fock method; does not discharge interacting Wightman CPT axioms).

### 3.8 Unbounded Operators, Contraction Semigroups & Kato/Friedrichs Forms (`OSHamiltonian_axiom`)
19. **`PaperLib/Analysis/Semigroup/`** (Hille–Yosida / Lumer–Phillips) + **`PaperLib/Analysis/UnboundedOperator/{SpectralTheorem,BorelCalculus,StronglyContinuousGroupAccretiveStoneBridge}.lean`** (`tTC=15`, for genuinely NEW `stronglyCommute_tfae`, general `borelCalculus φ`, and `m`-accretive generator bridges — **NOT** duplicating PhysProof's already-proved `PP-0006` Stone's theorem!) + **[`formal-papers-2026/arxiv/2601.05025`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2601.05025)** (Groh, `theorem_3_3_spectralBound_eq_growthBound` $s(A)=\omega_0$ & `theorem_3_1_cstar` Laplace resolvent on positive $C^*$-$C_0$-semigroups, `18 / 58 / 0`) + **[`formal-papers-2025/arxiv/2510.15546`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2510.15546)** (Ennaceur–Jadlaoui, `friedrichsExtension_eq_closableFormOp` & `isSelfAdjoint_closableFormOp` + unbounded weighted simplicial Hodge Laplacians, `18 / 55 / 0`).
    - **PhysProof Target:** Directly advances **`OSHamiltonian_axiom`**, `Analysis/UnboundedOperator/`, `Analysis/CoulombForm/`, and `Foundations/Pregeometry/ReggeCalculus`.

### 3.9 Quantum Darwinism, Envariance, Born Rule & Superselection (`Foundations/QuantumDarwinism/`)
20. **[`formal-papers-2025/arxiv/2503.10400`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2503.10400)** (Sone et al., *NJP* 2025, `20 / 28 / 0`) + **[`formal-papers-2026/arxiv/2603.24619`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2603.24619)** (Marko Lela, **`2 / 3 / 0`**, 0 discrepancies!) + **[`formal-papers-2026/arxiv/2609.37375`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.37375)** (Andrew Lesniewski, `9 / 26 / 0`, 0 discrepancies!)
    - **Verified Declarations:** `isEnvariancePair_pure_iff_subspace_unitary`, `classicalCorrelation`, `quantumDiscord` (`2503.10400`); `RecordLayer.born_rule_of_sum_norm_sq_eq_one` + $L^2([0,1))$ infinite-dim witness (`2603.24619`); `InfiniteTensorSpace`, `kakutani_vonNeumann_dichotomy`, `BranchStructure.consistency_dichotomy_not_equiv` (`2609.37375`).
    - **PhysProof Target:** Massive upgrade to `Foundations/QuantumDarwinism/` (CPTP envariance, discord/$J$, infinite-dim Born rule uniqueness, von Neumann $\bigotimes_\infty$ macroscopic superselection). *(Supersedes classical-conditioning-only `2402.16740`; full finite-dim Korbicz–Horodecki–Horodecki `strong_qd_implies_approx_sbs` bridge remains an original step built on top.)*

### 3.10 Berry–Keating / Hilbert–Pólya, Spectral Action & Zeta Statistics (`PP-0018`/`0019`, `ConnesTraceFormulaHolds`, `MontgomeryPairCorrelationHolds`)
21. **[`formal-papers-2026/arxiv/2607.19067`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.19067)** — Kejun Liu (2026), *Metric completion of the Bender–Brody–Müller Hamiltonian* | `32 / 74 / 0` (0 discrepancies!) + **[`formal-papers-2023/arxiv/2308.11648`](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2308.11648)** (Chen–Ge, regularized $(XP)^2$ compact resolvent + Riemann–Siegel AFE $O(E^{-1/4})$, `9 / 24 / 0`)
    - **Verified Declarations:** `isEssentiallySelfAdjoint_dilationCore` (`Dilation.lean:473`), `mellinUnitary` (`MellinDilation.lean:581`), `aleph0_le_deficiencyIndices_formalBbmCoreOp` (`Deficiency.lean:605`), `no_selfAdjointBbmRealization_has_bbmEigenstate` (`MissingEigenstates.lean:588`), `paleyWienerLowerEquiv`.
    - **PhysProof Target:** **Upgrades `PP-0018`/`PP-0019` (`berryKeatingConjecture`)** from `toy_model` diagonal witness to the genuine unbounded $L^2((0,\infty))$ dilation operator $H = -i(x\partial_x + \tfrac{1}{2})$, Mellin diagonalization, BBM no-go theorem, and confining $(XP)^2$ operator! *(Supersedes `2404.11902`, which lacks an inner product or self-adjointness.)*
22. **[`formal-papers-2025/arxiv/2511.23257`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2511.23257)** — Alain Connes & Walter D. van Suijlekom (*CMP* 2025), *Quadratic Forms, Real Zeros and Echoes of the Spectral Action* | `41 / 92 / 0` + **`PaperLib/NumberTheory/ZetaZeroCorrelation/FormFactor.lean`** (`12 / 25 / 0`, Montgomery pair-correlation form factor conditional on Mathlib's `RiemannHypothesis`) + **`PaperLib/NumberTheory/LFunctions/PsiExplicitFormula.lean`** (`tTC=16`).
    - **PhysProof Target:** Advances Connes' spectral-action program (`thm_main`, `thmtoepcont`) and provides conditional Montgomery pair correlation alongside (without discharging) the open frontier axioms `ConnesTraceFormulaHolds` and `MontgomeryPairCorrelationHolds`.

### 3.11 Quantum Cyclic Universe & Recurrence (`PP-0022`/`PP-0023`)
23. **[`formal-papers-2026/arxiv/2601.10409`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2601.10409)** — Marcin Kotowski & Michał Oszmaniec (2026), *Tight bounds on recurrence time in closed quantum systems* | `14 / 34 / 0` + **`PaperLib/NumberTheory/Equidistribution/Multivariate.lean`** (`tTC=4`, Kronecker torus density) + **`PaperLib/Dynamics/Ergodic/UniqueErgodicity.lean`** (`tTC=4`)
    - **Verified Declarations:** `state_recTime_le` (`StateRecurrence.lean:614`), `unitary_recTime_lt_of_eigenvalue_gap` (`UnitaryRecurrence.lean:1438`), `thm_lower_bound_random` (`RandomHamiltonianLowerBound.lean:369`, $t_{\mathrm{rec}} > (1/(300\varepsilon))^{d-2}$), exact `arcsin` Mandelstam–Tamm QSL.
    - **PhysProof Target:** **Upgrades `PP-0022`/`PP-0023`** (`Physics/Cosmology/CyclicUniverse/{Periodicity,QuantumRecurrence}.lean`) from `clauses` → `whole` with quantitative state/unitary recurrence bounds, Kronecker torus density, and exponential generic-Hamiltonian recurrence lower bounds! *(Supersedes abstract ergodic papers `2002.06994`, `2108.01642`, `2406.01353`, `2301.00263`.)*

### 3.12 Many-Body Area Laws, Locality & Hamiltonian Complexity (`uniform_area_law_unconditional`, `cubitt_perez_wolf_encoding*`)
24. **[`formal-papers-2022/arxiv/2206.15292`](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2206.15292)** (Zhu–Li–Chen, **Detectability Lemma** `norm_sq_prod_reducedComplementProj_le` + AKLT, **`8 / 4 / 0`**) + **[`formal-papers-2024/arxiv/2402.10362`](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2402.10362)** (Arad–Kuwahara–Landau exponential energy-leakage bound + Trotter, **`0 / 3 / 0`**) + **[`formal-papers-2024/arxiv/2404.04172`](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2404.04172)** (Kim–Kuwahara–Saito, *PRL* 2025, `unconditionalThermalAreaLaw`, `21 / 53 / 0`) + **`PaperLib/Dynamics/SymbolicDynamics/{AperiodicZ2,WangTiling}.lean`** (**pure Mathlib `1 / 0 / 0`**) + **`PaperLib/Computability/Quantum/KitaevSoundness.lean`** (`9 / 0 / 1`).
    - **PhysProof Target:** Core engines for `Targets/GridAreaLaw.lean` and `cubitt_perez_wolf_encoding*`. **Exact Scope Warning:** `2404.04172` proves a *finite-temperature Gibbs mutual-information* area law (NOT zero-$T$ ground-state entanglement area law `uniform_area_law_unconditional`), and `2206.15292` proves Step 1 (Detectability Lemma), not full 1D/2D AGSP.

### 3.13 Constructor Theory (`Foundations/ConstructorTheory/`) — Zero-Dep Wave 1!
25. **[`formal-papers-2024/arxiv/2401.05364`](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2401.05364)** — Stefano Gogioso et al. (2024), *Constructor Theory as Process Theory* | **Pure Mathlib (`0 / 0 / 0`)**
    - **Verified Declarations:** Symmetric monoidal `RelCat` constructor theory + finite vs unbounded reversible bit-reset dichotomy (`not_isPossibleTask_finiteReversible_bitReset` / `isPossibleTask_unboundedReversible_bitReset`).
    - **Epistemic Guard:** Add as a parallel verified categorical module; **do NOT alter or discharge `PERMANENT-FRONTIER` `ConstructorRetainsAbility.placeholder`**.

---

## 4. Tier 2: High-Value Domain Additions Across All PhysProof Pillars (A–F)

All entries below are **100% kernel-pure** (`0` `sorry`, `0` custom axioms, `0` `@[megatheorem]` leaks) and verified non-duplicative against PhysProof's already-proved core.

### Domain A — Operator Theory, Functional Analysis & $C^*$/von Neumann Algebras
| Source | Authors / Citation | Key Verified Theorems & Modules | PhysProof Target |
|---|---|---|---|
| `2310.13296` | Kluber (2023) | `trotter_product_formula_domain` (unbounded self-adjoint Trotter via Stone) | `Analysis/UnboundedOperator/` |
| `2311.12870` | Damgaard (2023) | Non-perturbative Fock-space Dirac interaction self-adjointness without UV cutoff (`PL=0`) | `Analysis/UnboundedOperator/`, `FreeField/` |
| `2404.12286` | Hiroshima–Teranishi (2024) | Wiener–Itô Hermite $L^2(\mathbb{R})\simeq\ell^2$, unbounded CCR, Kennard uncertainty | `Analysis/UnboundedOperator/` |
| `2405.06812` | Bui–Huy–Luong–Minh (*JDE* 2025) | Unbounded perturbation of $C_0$-semigroups & exponential dichotomies | `OSHamiltonian_axiom` |
| `2409.06469` | Salzmann (2024) | Infinite-dim trace-class Lindblad semigroups, Duhamel & quantitative Quantum Zeno | `Physics/Quantum/` |
| `2608.07805` | Frank–Ivanisvili (2026) | Counterexample to Kato positive-commutator conjecture ($i[\arctan P, \arctan Q]$ trace class) | `Analysis/UnboundedOperator/` |
| `2606.04116` / `2610.21445` / `2403.17990` | Chen et al. / Jiao et al. / Huang–Luo | Infinite-dim Schatten-$p$ Carbery complex interpolation, sharp $S_1$ scale, weak-Schatten Hölder | `Analysis/SpectralTheory/` |
| `2505.21037` | Jorgensen–Tian (2025) | `factorization_iff_isGeneralizedPD` (generalized $C^*$-algebraic Stinespring/RKHS) | `Analysis/CStarAlgebra/` |
| `2507.08856` | Mestoudjian–Arrighi (2025) | `artinWedderburn_starAlgEquiv` for finite-dim von Neumann algebras (`TC=2, PL=1`) | `Analysis/CStarAlgebra/` |
| `2604.02117` / `2406.07219` | Aguilar et al. (2024/2026) | Non-unital $C^*$ Bures metric, fidelity, Rieffel compact quantum metric spaces | `Analysis/CStarAlgebra/` |
| `2409.15681` | Alvarez Avendaño et al. (2024) | Categorical Gelfand–Naimark `CommCStarAlg ≌ CompHausᵒᵖ` (`PL=0`) | `Analysis/SpectralTheory/` |
| `2309.10494` | Amrutam–Hartman–Oppelmayer (*JFA* 2024) | Amenable subalgebras of group vN algebras, Kaplansky density, tracial cond. exp. | `Analysis/ModularTheory/` |
| `2209.05290` / `2203.07696` / `2207.10706` | Aloisio et al. / Filonov et al. (*Inv. Math.*) / Krukowski | Quantitative vN ergodic rates; Pólya conjecture for balls; Fréchet Schwartz→Mellin | `Analysis/UnboundedOperator/`, `PP-0018/19` |
| `PaperLib` Domain A | Pure kernel modules | `Analysis/CStarAlgebra/Weight.lean` (**pure ML `0/0/0`**), `PureState`, `KaplanskyDensity`, `JointSpectral`, `BirmanSchwinger`, `ArakiExpansional`, `HartogsExtension/Kugelsatz`, `TubeDomain` (`tTC=25`), `PaleyWienerConvex` | `Analysis/` & QFT blocks |

### Domain B — QFT, Gauge Theory, Statistical Mechanics & Condensed Matter
| Source | Authors / Citation | Key Verified Theorems & Modules | PhysProof Target |
|---|---|---|---|
| `2609.05872` | Jiuhe Liu (2026) | Nilpotent BRST differentials (`brstQC_sq_eq_zero`), Faddeev–Popov action, `algebraic_gauge_fixing_independence` | `Physics/QFT/`, `Geometry/FiberBundle/` |
| `2504.09661` | Ağırbaş et al. (2025) | *Ising 100*: exact 2D Ising via all 7 methods (Kac–Ward, Kasteleyn, Onsager–Kaufman spinor, Jordan–Wigner, Yang–Baxter) | `Physics/QFT/Constructive/` |
| `2501.08151` | Bruned–Hou (2025) | BPHZ / Connes–Kreimer Hopf-algebra Feynman diagram renormalization (31k LOC) | `Physics/QFT/Constructive/` |
| `2609.04060` | Hainzl–Panza (2026) | Zero-$T$ BCS functional from reduced BCS Hamiltonian on fermionic Fock space (`TC=0, PL=1`) | `Physics/CondensedMatter/` |
| `2201.10128` | Madrid–Simon–Wells (2022) | **Pure Mathlib (`0/0/0`)** Ising comparison, Ginibre–Wells, Karamata majorization | `Physics/QFT/Constructive/` |
| `2012.03276` | Aoun (2020) | Sharpness of $q=2$ random-cluster (Ising) phase transition & exponential decay (`subcritical_exp_decay`) | `Physics/QFT/Constructive/` |
| `2105.05671` | Bochniak et al. (*JHEP* 2021) | Lattice 2-group higher-form gauge theory, Wilson/Polyakov surfaces, Wegner duality | `Physics/QFT/Constructive/` |
| `2409.19639` | Marcin Lis (*CMP* 2025) | Zeros of planar Ising models via discrete flat $SU(2)$ connections & Kac–Ward | `Physics/QFT/Constructive/`, `FiberBundle/` |
| `2406.06249` / `2406.04179` / `2404.07079` | Jansen–Neumann / Barvinok / Borel et al. | Hierarchical-cube DLR Gibbs & decay (0 discrepancies); multi-spin partition zeros; anisotropic Ising GKS | `uv_stability`, `Constructive/` |
| `2508.21276` / `2502.18105` / `2512.21436` | Van Raamsdonk / Nieuviarts / Giridhar et al. | UV-finite QFT entropy sums; twisted spectral triple Lorentz emergence; (2+1)D non-invertible symmetries | `Physics/QFT/`, `CondensedMatter/` |
| `2205.00835` / `2209.11850` / `2411.11415` | Koma / Herbst / Chewi–Stromme | Finite-vol $U(1)$ fermionic RP (`tTC=3`); $O(n)$ rotor Griffiths + OU; Bakry–Émery LSI/Poincaré | `Physics/QFT/Constructive/` |
| `PaperLib` Domain B | Pure kernel modules | `DobrushinUniqueness` (`tTC=2`), `IsingLeeYang` (`tTC=4`), `QuantumSpin/ReflectionPositivity` (`tTC=3`), `LiebRobinson` (`tTC=2`), `Penrose` polymer tree identity | `Physics/QFT/Constructive/` |

### Domain C — Differential & Lorentzian Geometry, Lie Theory & Discrete Geometry
| Source | Authors / Citation | Key Verified Theorems & Modules | PhysProof Target |
|---|---|---|---|
| `2505.07461` | Çakmak–Sarıoğlu (2025) | `chernCharacterTwoReal_eq_csPotential3`, Chern–Simons transgression & Pontryagin densities (`PL=0, TC=6`) | `Geometry/FiberBundle/` |
| `2509.02490` | von Blanckenburg–Giulini–Schwartz (*CQG* 2026) | `traceFreeEinsteinEquation_iff_exists_einsteinEquation`, unimodular gravity, contracted Bianchi | `Geometry/Riemannian/` (GR) |
| `2607.04905` | Bagchi et al. (*PLB* 2026) | 3+1 Schwarzschild & 2+1 BTZ Lorentzian metrics + Bekenstein/area/Verlinde bounds (`TC=2, PL=1`) | `Geometry/Riemannian/`, `Holography/` |
| `2508.13852` / `2402.16571` / `2306.17128` | Alías et al. / Dahinden–Jin / Galloway | GRW nullcones, Minkowski/de Sitter, Penrose trapped surfaces; Morse spacetimes; Sormani–Vega null distance | `Geometry/`, `LCQFT.*` |
| `2312.03439` / `2412.14677` / `2303.00156` | Kolesnikov–Polovinkina / Acus–Dargys / Lim | Exceptional **$F_4$** Chevalley group (`PL=0`); real/complex Clifford spinor tables (30k LOC); $SL(2,\mathbb{C})\to SO^+(1,3)$ | `Algebra/LieGroup/`, `Physics/GUT/` |
| `2401.01700` / `2206.09788` / `2204.12842` | Grabowska et al. / Fecko / Plymen | Atiyah–Tulczyjew `PrincipalConnection` Cartan curvature (`PL=0`); Minkowski/Galilean/Carrollian Hodge star; smooth `SU(2)` Dirac bundle | `Geometry/FiberBundle/` |
| `2607.10216` / `2401.15436` / `1209.5091` / `2201.06385` | Cunningham et al. / Ptáčková–Velho / Steenbergen et al. / Devriendt–Lambiotte | Simplicial stellar subdivisions/Pachner moves; Discrete Exterior Calculus & discrete Hodge star; simplicial Cheeger–Buser; Ollivier–Ricci curvature & flow | `Pregeometry/ReggeCalculus`, `Hauptvermutung` |
| `2410.12529` / `2312.00605` / `2403.19909` | Ferko et al. (*PRA* 2025) / Wong (*JHEP* 2025) / Wiegmann | Entanglement cohomology Hodge decomposition; extended TQFT edge modes & open-closed MPS; WZN chiral anomaly | `Physics/Quantum/`, `Physics/GUT/` |
| `PaperLib` Domain C | Pure kernel modules | `IndexTheory/{HodgeTheorem,ChernGaussBonnet,McKeanSinger,DiracBochner}`, `DiscreteDifferential/{DescartesGaussBonnet,PiecewiseFlat/RicciFlow}`, `CampbellMecke/Mecke` (`tTC=9`) | `Geometry/`, `Pregeometry/` |

### Domain D — Quantum Information, Holography, Many-Body Systems & Foundations
| Source | Authors / Citation | Key Verified Theorems & Modules | PhysProof Target |
|---|---|---|---|
| `2102.07535` / `2204.03192` | Avis–Hernández-Cuenca / Li et al. (*JHEP* 2022) | **Holographic entropy cone** polyhedrality & MMI; continuum Ryu–Takayanagi proof-by-contraction (`PL=0`) | `Targets/HolographicEntropy.lean` |
| `2207.07044` | Bravyi–Carleo–Gosset–Liu (*Quantum* 2023) | `theorem_rapid_mixing`: rapidly mixing Markov chain from any gapped many-body Hamiltonian | `Targets/GridAreaLaw.lean`, `SpectralGap/` |
| `2209.07940` / `2103.01729` | Frei / Mančinska–Prakash–Schafhauser | Connes Embedding $\implies$ Tsirelson; Schmidt decomposition uniqueness & Gowers–Hatami self-testing | `Physics/Quantum/`, `ModularTheory/` |
| `2309.00335` | Hironobu Yoshida (*PRA* 2024) | **Pure Mathlib (`0/0/0`)** GKSL Lindbladian NESS uniqueness + Jordan–Wigner CAR spin chains | `Physics/Quantum/`, `CondensedMatter/` |
| `2512.10247` / `2404.17577` / `2610.25249` | Chen–King / Nachtergaele-style / Henheik–Lemm–Wessel | Finite-lattice Lieb–Robinson + catalytic tomography; power-law open-spin LRB; low-$T$ NEASS Gibbs convergence | `HKClustering/`, `CondensedMatter/` |
| `2312.16991` / `2608.18536` / `2209.11405` | Zhao–Liu / Anand et al. / Cross et al. (*Quantum* 2024) | Complete **Toric Code** + approximate QEC Petz bounds; $O(\log n)$-depth good stabilizer codes (QGV); constant-soundness qLTC | `Physics/Quantum/`, QECC |
| `2205.08915` / `2602.05828` / `2410.08322` / `2410.04937` | Wilming (*Quantum* 2022) / Zhu et al. / Krumnow et al. / Afham–Ferrie | Exact catalytic entropy theorem + Uhlmann majorization; Petz recovery & quantum combs; Quantum de Finetti + fermionic CAR; generalized Bures/Rényi | `vendor/lean-quantuminfo`, `InfoThermo/` |
| `2511.01900` / `2005.08544` / `2310.14733` | Zilber / van Suijlekom / Gaudillot-Estrada–van Suijlekom | Continuous model theory of Dirac–vN QM & rigged Hilbert spaces; fuzzy sphere & compact-group spectral truncation GH convergence | `Physics/Quantum/`, `Pregeometry/` |
| `2206.09324` / `2211.16533` / `2404.13699` / `2301.12925` | Kye / Frembs–Cavalcanti / Malavolta et al. / Oufkir | CP-cone self-duality; Choi–Jamiołkowski variations; Golden–Thompson & Gentle Measurement; Matrix Bernstein | `vendor/lean-quantuminfo` |

### Domain E — Analytic Number Theory, Zeta/RH & Random Matrix Theory
| Source | Authors / Citation | Key Verified Theorems & Modules | PhysProof Target |
|---|---|---|---|
| `PaperLib` `SelbergZeta/CompactSurfacePillar` | Pure kernel (`tTC=76`) | Full Selberg zeta analytic continuation, simple zero at $s=1$, Gauss–Bonnet covolume, functional equation | `Targets/RiemannHypothesis.lean` |
| `2201.10676` / `2212.01411` | Goldston–Trudgian–Turnage-Butterbaugh / Roberts (*AAP* 2024) | Montgomery–Odlyzko zeta zero gap functional; unconditional multivariate Selberg CLT for $\log\|\zeta(1/2+it)\|$ | `MontgomeryPairCorrelationHolds`, `RH` |
| `2509.21518` / `2607.04316` / `2411.01385` | Nguyen / Moriya / Tan | Dedekind ERH zero-sum equivalence (0 discrepancies); Gaussian–Perron smoothed explicit formula; cosine zero-free region | `PP-0018`–`0021`, `ConnesTraceFormulaHolds` |
| `2204.11679` / `2505.05199` | Pappalardi–Foini–Kurchan (*PRL* 2022) / Campos Venuti et al. (*PRE* 2026) | **ETH + Free Probability + generalized KMS** (`PL=0`); spectral form factor moments & affine-independent non-degeneracy | `CyclicUniverse/`, Quantum Chaos |
| `2608.26038` / `2509.05487` / `2407.14168` / `2408.10068` / `2209.09386` | Feng–Yao / Sinclair–Wells / Lin–Qiu–Wang / Li / Pedreira | Rotated Wigner semicircle + Gaussian Wick; hyperpfaffian $\beta$-ensembles & Selberg integral; Ghosh–Peres determinantal point process rigidity; Marčenko–Pastur; Tracy–Widom $\beta=1,2,4$ | RMT / `MontgomeryPairCorrelationHolds` |
| `PaperLib` Domain E | Pure kernel modules | `RandomMatrix/{SemicircleLaw,DysonWeylIntegration}`, `Probability/FreeProbability/*` (28 files) | RMT Infrastructure |

### Domain F — Complexity, Computable Analysis, Neural UAT, AIT & Metatheory
| Source | Authors / Citation | Key Verified Theorems & Modules | PhysProof Target |
|---|---|---|---|
| `1911.08174` | Abel–Coquand (*LMCS* 2020) | **Pure Mathlib (`0/0/0`)** failure of normalization in impredicative type theory with proof-irrelevant `Prop` | `Foundations/Metatheory/` |
| `2205.03659` / `2206.06473` / `2303.13185` | Maggesi–Perini Brogi / Neth / Semenov–Shen–Vereshchagin | Gödel–Löb provability logic completeness; Solomonoff universal prior & dilemma; Kolmogorov algorithmic statistics & Symmetry of Information | `Foundations/Metatheory/`, `Awareness/`, `InfoTheory/` |
| `2403.02543` / `2411.00946` / `2409.12744` | Aaronson et al. / Buhrman–Le Gall–Weggemans / Hirahara et al. | `PDQMA = DQMA = NEXP` + Hadamard PCP (57k LOC); Håstad 3-query PCP + Quantum PCP; randomized time-bounded Kolmogorov `rKt` ↔ OWF *(note: uses `Cslib`)* | `Foundations/Complexity/` |
| `2402.13163` / `2601.06954` / `PaperLib` `PourElRichards` | Andrews et al. / Boche–Pohl–Poor (*ACHA* 2026) | Type-2 Effectivity & Weihrauch degree jump; arithmetic complexity & non-computability of Dirichlet PDE; Pour-El–Richards First Main Theorem | `Foundations/ComputableAnalysis/` |
| `2504.02445` / `2502.17950` / `2411.19152` / `1910.01545` / `2406.12264` | Schneider–Probst / Yserentant / Pérez-Salinas et al. / Guss–Salakhutdinov / Zappala | $L^2(\mathbb{R}^n)$ Wiener–Tauberian UAT (`PL=0`); **$N$-electron Coulomb wavefunction Barron regularity** (bridges `CoulombForm` + `Neural`!); quantum-circuit Cybenko UAT; infinite-dim non-polynomial & Banach operator UAT | `Foundations/Neural/`, `Analysis/CoulombForm/` |
| `2311.10156` / `PaperLib` `NeuralOperator`, `PinkusUniversal` | Cesa–Behboodi / `PaperLib` | Persistent local homology sheaf & cellular sheaf Laplacian; Fourier Neural Operator Sobolev UAT; Pinkus UAT (`tTC=1`) | `CategoryTheory/`, `Foundations/Neural/` |

*(77 additional deep-audited and metadata-verified Tier-3 supporting infrastructure papers—including `2509.14763` large-order eigenvalue perturbation, `2609.29605` 4D $\varphi^4$ Borel summation, `2510.07267` Davies generator LSI, `2609.23004` quasi-local Roe-algebra Cheeger, `2401.01634` $\mathfrak{sl}_n$/$\mathfrak{sp}_n$ PBW weights, `2402.01218` multitime quantum Kolmogorov extension, `2306.06478` diffeological de Rham, `2410.13078` topos branching spacetime, and `2509.14676` quantum harmonic Barron spaces—were cataloged in the pre-publication per-shard survey spreadsheets.)*

---

## 5. Independent Verifier Audit: Corrections, Anti-Duplication & Epistemic Quarantine

> [!CAUTION]
> **Never blindly import DeepMind formalizations without checking transitive imports, `README.md` formalization notes, and PhysProof anti-duplication.** Independent verification caught 1 hard factual error, 2 anti-duplication traps, 11 Tier-1 overclaims, 22 hidden transitive `TauCeti`/`Cslib` leaks, and 7 formally refuted preprints.

### 5.1 Hard Corrections & Anti-Duplication Catches
1. **Rejected `alphaproof-nexus-results/35.lean` for `ame_6_2_exists`:** Lines 717–733 leave `ame_5_2_exists`, `ame_6_2_exists`, `ame_4_2_not_exists`, and `ame_7_2_not_exists` as **`sorry`** (only `yes_AME_11_5` at L2138 is proved). **Fix:** Use `formal-papers-2022/arxiv/2210.02483` (`isPerfectTensor_wheelFiveQubitState`, zero `sorry`, `v4.36.0`) for `IsPerfectHaPPY`.
2. **Anti-Duplication — `PP-0006` (Stone's Theorem):** PhysProof ALREADY proves `BorelPVM.stoneGroupB` and `stonesEquivB` in pure kernel ([StonesTheorem.lean](../../PhysProof/Analysis/UnboundedOperator/StonesTheorem.lean)). Do **not** port `PaperLib/.../SpectralTheorem.lean` for `PP-0006` (upgrade `PP-0006 → whole` in-house in ~20 lines); retain `SpectralTheorem.lean` strictly for genuinely new `stronglyCommute_tfae`, `BorelCalculus`, and `m`-accretive bridges.
3. **Anti-Duplication — Picard–Lindelöf (`2512.24283`):** PhysProof ALREADY proves local Banach Picard–Lindelöf via Mathlib in [HorizontalLiftPicard.lean](../../PhysProof/Geometry/FiberBundle/HorizontalLiftPicard.lean); the real blocker for `Connection.lean` is non-smooth `PrincipalBundle` (use `2502.16151` + `PaperLib/.../ParallelTransport.lean`).
4. **False-Cognate Decoupling — `CheegerMullerTorsion.lean` ≠ `CheegerMullerSchraderHolds`:** `PaperLib`'s `CheegerMullerTorsion.lean` proves $S^1$ Ray–Singer = Reidemeister torsion (1978/79), unrelated to Regge curvature convergence (1984).
5. **11 Tier-1 Downgrades Enforced:** `2411.12932` (headline refuted + 1D only), `2411.01339` (superseded by `PaperLib`), `2404.11902` (bare algebraic quotient, no inner product/self-adjointness), `2306.17128` (not Malament), `2402.16740` (classical conditioning, not QD/SBS), `2211.00979` (consumes `TauCeti.DynkinType`, 11/13 Table 1 errata), `2205.00835` (finite-vol `U(1)` only), `2512.24283` (duplicates Mathlib), `2601.11040` (`dCS=6`, superseded by `PaperLib`), `2606.24693` (extends pure-ML `PaperLib` Kari tiles), and Bohr-recurrence papers `2002.06994`/`2108.01642`/`2406.01353`/`2301.00263` (superseded by `2601.10409`).

### 5.2 Complete Epistemic Quarantine Register (DO NOT Treat as Proved)
1. **7 Formally Refuted Preprints (Headline Theorems Machine-Disproved in Lean!):**
   - `2411.12932` (Ramm, Laplace: Thm 1 & Lem 1 disproved)
   - `2510.01950` (Cui–Gong, 1D Ising RG/LSI: Thms 4.6, 4.7, Cor 4.8, Thms 4.9, 5.2 disproved)
   - `2512.00238` (Cavalcanti–Hoff da Silva, spinor duals: Thm II.2, Thm IV.1, Cor IV.1 disproved)
   - `2511.05727` (Mallick–Téllez–van Wijland, dynamical RMT: Prop 52, Thm 3, Cor 68 disproved on quartic potential)
   - `2509.16270` (Fernandes, Halting ↔ power series: Thms 4–6 irreparably disproved)
   - `2501.04010` (Naudts–Zhang, modular subspaces: Prop 3.2 disproved + 7 formula errors)
   - `2603.04014` (Geuvers, polymorphic DTT: Lem 5.4 unrestricted soundness disproved; repaired stratified soundness valid)
   - *(Plus `2604.06908`: sandwiched Rényi convexity is pairwise-commuting ONLY—not general non-commuting DPI!)*
2. **26 Non-Standard-Axiom Papers (0.10% of 26,478 — 100% Excluded from All Tiers):**
   - **2023–2024 (25):** `2301.02337`, `2302.01084` (Malcev–Iwasawa/Knapp), `2302.02505`, `2303.09510` (RH/GRH), `2304.11646`, `2305.12803`, `2306.07076`, `2310.20239`, `2401.12523`, `2403.03614`, `2403.12195`, `2403.15595`, `2403.17959`, `2404.08724`, `2405.05279`, `2405.17091`, `2407.20023` (RH), `2410.02393`, `2410.04857`, `2410.22294`, `2411.00343`, `2411.05235`, `2411.05573` (RH), `2411.14634`, `2411.18655`.
   - **2025–2026 (1):** `2608.06810` (`Nat.mihailescu_catalan`).
   - **`PaperLib` (51 audited non-pure files, 67 `@[megatheorem]` axioms, 239 `@[megatheorem_corollary]` decls):** Key quarantined areas include `RandomPurification`, `LiebThirringGraphs`, `AtomicAsymptotics`, `WeylRemainder`/`SemiclassicalQuantumErgodicity`, `VonNeumannAlgebra/{TypeClassificationPillars,NestFactorization,UnitaryOrbitMajorization}`, `DysonDiffusion/EquilibriumPillar`, `SubcriticalIsingCoding`, planar `Percolation`, `MalcevIwasawa`, `Geometry/Lie/*Pillars`, and `BundleClasses`.

---

## 6. Recommended 3-Wave Integration Roadmap for PhysProof

| Wave | Scope & Toolchain Requirement | Concrete Deliverables & Immediate Impact | Verification & Legal Protocol |
|---|---|---|---|
| **Wave 1 (Immediate, Zero External Deps)** | Stay on `v4.36.0-rc2`; strip `module`/`public`/`@[expose]` only. | Port **`2403.14064`** (**discharges 7 `Metatheory` axioms/opaques!**), **`2606.12462`** (pure Lean Chaitin), **`2401.05364`** (Constructor Theory parallel module), **`2201.10128`** (Ising comparison), **`2309.00335`** (GKSL NESS + JW CAR), **`1911.08174`** (Abel–Coquand type theory), and the **4 truly pure-Mathlib `PaperLib` leaves** (`AperiodicZ2`, `WangTiling`, `KolmogorovComplexity/Incompleteness`, `CStarAlgebra/Weight`). Also upgrade **`PP-0006 → whole`** in-house (~20 lines). | Preserve `Copyright 2026 Google LLC` + Apache-2.0 headers; record commit SHAs in root & per-dir `NOTICE.md`; run `physproof-colab build`, `#print axioms`, all 7 root linters, and `/lean-audit`. |
| **Wave 2 (Recommended — Option B)** | Bump PhysProof **+3 Lean / +478 Mathlib commits** to `v4.36.0` (`Mathlib fc4f59e5`), verify `vendor/lean-quantuminfo/` compiles, and add Apache-2.0 **`TauCeti`** (`d91980bd`, standard-axiom CI) as a Lake dependency (**skip `Cslib`/`CslibFrontier`**). | Unlocks **>95% of all verified Tier-1 wins** without duplicating 100+ transitive `TauCeti` files: (1) retire `sandwichedRenyiEntropy_DPI_ax` + vendored `qRelativeEnt_joint_convexity`/`exists_kraus` via `PaperLib` QIT; (2) retire `KillingFormNegativeDefinite` & `LieGroupRepIsSmooth`; (3) upgrade `PP-0009`/`0010 → whole` (`2205.03428` + 50-line chiral bridge), `PP-0018`/`0019` (`2607.19067` + `2308.11648`), `PP-0022`/`0023 → whole` (`2601.10409`); (4) port `2210.02483` (`IsPerfectHaPPY` AME(6,2)), `2607.07692` (`WilsonActionClassicalLimitHolds`), `2606.29404` (`uv_stability` Dobrushin–Sokal), `2508.15907` (clustering + KMS), `2308.01051` ($\phi^4$ RP), `2306.08449` + `2509.12911` (AQFT/Haag duality), `2502.16151` ($\pi_3(SU(2))$ + smooth `PrincipalConnection`), `BernalSanchezSplitting` (`LCQFT.*`), and `2503.10400`/`2603.24619`/`2609.37375` (`QuantumDarwinism`). | Same Colab + 7-linter + `/lean-audit` + `NOTICE.md` gate; update `formalization.yaml` (`related_formalizations: adapts`) & `CHANGELOG.md`; never touch any of the 32 permanent `HONEST_OPEN_GAP` sorrys or permanent frontier axioms. |
| **Wave 3 (Selective Domain Expansion)** | Optional selective ports from Tier 2 (`BRST` `2609.05872`, `BPHZ` `2501.08151`, `Ising 100` `2504.09661`, `Chern–Simons` `2505.07461`, `Unimodular GR` `2509.02490`, `Holographic Entropy Cone` `2102.07535` + `2204.03192`, `F4` `2312.03439`, `SelbergZeta`, `Coulomb Barron` `2502.17950`). | Expands PhysProof's exhibition pillars with machine-checked mathematical physics landmarks. Evaluate `Cslib` only if pursuing complexity targets (`KitaevSoundness`, `2403.02543` `PDQMA=NEXP`, `2411.00946` Håstad PCP). | Standard Colab + epistemic audit per module. |

---

## 7. Unresolved & Confirmed Honest Gaps (Not in Any of the 43 Repos)

Even across **26,478 papers + 84,018 `PaperLib` modules**, the following PhysProof targets have **no complete discharge** in DeepMind's corpus (requiring original formalization or remaining permanent-by-design open frontiers):
1. **Causal Set Theory & Discrete Gravity:** `KleitmanRothschildHolds`, `MalamentTheoremHolds`, `RideoutSorkinClassificationHolds`, `MyrheimMeyerDimensionHolds`, `CheegerMullerSchraderHolds` (only partial stepping stones exist: `CampbellMecke`, `DescartesGaussBonnet`, `2607.10216` stellar subdivisions, `2401.15436` discrete exterior calculus).
2. **Ground-State Entanglement Area Law (`uniform_area_law_unconditional`):** Neither the 1D Hastings/AKLV Chebyshev-AGSP area law nor the open 2D general area law is present (`2206.15292` gives only the Detectability Lemma; `2404.04172` is finite-$T$ thermal mutual information).
3. **Wightman & Osterwalder–Schrader Reconstruction (`PP-0005`, `PP-0008`, `wightman_forward_tube_analyticity_axiom`, `os_reconstruction_*`):** Multivariable cone-supported tempered-distribution Paley–Wiener–Schwartz, Bochner's tube theorem, and assembled Wightman/OS reconstruction are absent (`PaperLib` `TubeDomain`, `HartogsExtension`, `SchwartzKernel`, and `2308.01051` are building blocks only).
4. **Full Cartan–Killing Classification Converse (`compact_simple_classification`) & Infinite-Volume Non-Abelian Elitzur (`ElitzurTheoremHolds`):** Compact Chevalley real forms `A–G` and $U(N)$ Weingarten/lattice gauge exist, not the exhaustiveness converse or infinite-volume non-abelian Elitzur proof.
5. **Remaining Metatheory Frontier (`IsDefEq.uniq`, `typeCheck_sound`, `self_verification_chain`):** `2403.14064` leaves `UniqueTypingConjecture` open and omits the imperative checker.
6. **Permanent-by-Design Research Frontiers (Protected — Do Not Discharge):** `constructive_yang_mills_existence_axiom`, `riemann_hypothesis_axiom`, `MontgomeryPairCorrelationHolds` (unconditional conjecture), `ConnesTraceFormulaHolds` (adelic formula), `ConstructorRetainsAbility.placeholder`, and all 32 `HONEST_OPEN_GAP` `sorry`s.

---

