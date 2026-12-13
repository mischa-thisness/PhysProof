# Clean-Room `PhysProof.QuantumInfo` Replacement — Audit & Scoping Blueprint

> [!NOTE]
> **Standalone Fork Retired (2026-12-12):** `mischa-thisness/lean-quantum-info` was updated with an archival notice (commit `98e165e`) and archived read-only on GitHub (`isArchived: true`). This blueprint scopes eliminating the remaining vendored copy (`PhysProof/vendor/lean-quantuminfo/`) inside `mischa-thisness/PhysProof`.

---

## 1. Empirical Audit of `PhysProof/vendor/lean-quantuminfo/`

| Metric | Current Vendored Footprint | Actual `PhysProof` Usage |
| :--- | :---: | :---: |
| Vendor files / LOC | `53` `.lean` files / `24,166` LOC | Only `13` vendor modules directly imported (`53/53` pulled via `Entropy.lean` barrel) |
| Direct `PhysProof/` importers | — | **`19` files** |
| Transitive `PhysProof/` dependents (excl. `All`/`RootGates`) | — | **`203` modules** |
| Raw `sorry` occurrences inside vendor | `18` across `10` vendor files | `0` needed (replacement targets **`0` `sorry`**) |
| Custom axioms inside vendor | `0` (`sandwichedRenyiEntropy_DPI_ax` already retired & verified pure-kernel in `RootGates.lean`) | Strictly `{propext, Classical.choice, Quot.sound}` |
| Unused heavy vendor baggage pulled by barrels | `SionMinimax` (`763 L`), `Majorization` (`1,038 L`), `Rpow` (`688 L`), `Schatten` (`~350 L`), most of `Relative` (`2,325 L`) & `DPI` (`1,206 L`) | **`0` calls** to `SionMinimax`, `qRelativeEnt`/`𝐃(`, or `HermitianMat.rpow` across all `1,666` `PhysProof/` files |

### The 19 Direct Importers in `PhysProof/`
1. `PhysProof/Foundations/InformationThermodynamics/QuantumLandauerErasure.lean` (`519 L`)
2. `PhysProof/Foundations/InformationThermodynamics/QuantumLandauerFullRank.lean` (`338 L`)
3. `PhysProof/Foundations/Pregeometry/FourQutritPerfectTensor.lean` (`235 L`)
4. `PhysProof/Foundations/QuantumCrypto/CQTraceDistance.lean` (`167 L`)
5. `PhysProof/Foundations/QuantumDarwinism/DensityOperator.lean` (`845 L`)
6. `PhysProof/Foundations/QuantumDarwinism/FiniteQuantumRecordDiscrimination.lean` (`334 L`)
7. `PhysProof/Foundations/QuantumDarwinism/QuantumInfoAdapter.lean` (`41 L`)
8. `PhysProof/Foundations/QuantumDarwinism/SpectrumBroadcastIndependenceBoundary.lean` (`583 L`)
9. `PhysProof/Foundations/QuantumDarwinism/SpectrumBroadcastQuantumCriterion.lean` (`763 L`)
10. `PhysProof/Physics/Quantum/FiniteEnsembleWitness.lean` (`153 L`)
11. `PhysProof/Physics/Quantum/GridBellGate.lean` (`120 L`)
12. `PhysProof/Physics/Quantum/GridEntropy.lean` (`136 L`)
13. `PhysProof/Physics/Quantum/GridMaximalCut.lean` (`103 L`)
14. `PhysProof/Physics/Quantum/HOMMeasurementBridge.lean` (`292 L`)
15. `PhysProof/Physics/Quantum/LocalEntropyChange.lean` (`50 L`)
16. `PhysProof/Physics/Quantum/PageWoottersTwoTimeInstrument.lean` (`405 L`)
17. `PhysProof/Physics/Quantum/PureMarginal.lean` (`109 L`)
18. `PhysProof/Physics/Quantum/SuperdenseCoding.lean` (`233 L`)
19. `PhysProof/Physics/Quantum/UniversalCloningBound.lean` (`234 L`)

---

## 2. Exact Clean-Room API Surface (8 Modular Pillars)

Across all `203` transitive `PhysProof` modules, the entire referenced surface reduces to **8 compact modules** (~`3,000–5,000` LOC total — an **~80% reduction** from `24,166` LOC):

| Pillar | Target Module (`PhysProof/QuantumInfo/`) | Required Definitions & API (from Live Audit) | Verifiable Parity Theorems (`assert_pure_kernel`) | Est. LOC |
| :---: | :--- | :--- | :--- | :---: |
| **1** | `Prob.lean` | `Prob` (`[0,1]` subtype), `Distribution d` (simplex), Shannon entropy `H₁` | `Prob.zero_le_coe`, `Prob.coe_le_one`, `Prob.coe_one_minus`, `H₁_nonneg` | `~250` |
| **2** | `HermitianMat.lean` | `HermitianMat d ℂ` (`{M // M.IsHermitian}`), Loewner order `0 ≤ A`, `⟪A, B⟫`, `diagonal`, `kronecker`, `nonSingular`, Mathlib `v4.36` `cfc`, `exp`, `log`, `posPart`, `projLE` | `inner_eq_re_trace`, `inner_mono`, `one_inner`, `trace_cfc_eq`, `sum_eigenvalues_eq_trace`, `mat_cfc_mul_apply`, `posPart_eq_cfc_max`, `projLE_zero_cfc`, `nonSingular_iff_ker_bot` | `~950` |
| **3** | `Ket.lean` & `Qubit.lean` | `Ket d` (unit vector), `Ket.basis`, `Ket.MES`, `Ket.prod`; `Qubit.X/Z/H/S/CNOT/controllize` | `Qubit.H_mul_X_eq_Z_mul_H`, `Qubit.H_mul_Z_eq_X_mul_H`, unitarity proofs | `~250` |
| **4** | `MState.lean` & `Entanglement.lean` | `MState d`, `pure`, `uniform`, `ofClassical`, `prod` (`⊗ᴹ`), `traceLeft`/`traceRight`, `relabel`, `SWAP`, `assoc`/`assoc'`, `purify`, `exp_val`, `IsPure`, `IsSeparable`, `IsEntangled` | `MState.U_conj_spectrum_eq`, `MState.purify_spec`, `Ket.MES_isEntangled`, `MState.pure_separable_iff_IsProd`, `MState.pure_separable_iff_traceLeft_pure`, `MState.IsSeparable_prod` | `~600` |
| **5** | `TraceDistance.lean` & `POVM.lean` | `Matrix.traceNorm`, `TrDistance ρ σ = 1/2 ‖ρ - σ‖₁`, `POVM ι d` (`mats`, `nonneg`, `normalized`, `measure`, `measureDiscard`) | `Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues`, `Matrix.traceNorm_nonneg`, `Matrix.traceNorm_zero_iff`, `traceDistance_eq_zero_iff`, `traceDistance_le_one`, `traceDistance_pos_of_ne` | `~350` |
| **6** | `Channel.lean` | `MatrixMap`, `CPTPMap` (`id`, `compose`, `prod`, `ofUnitary`, `ofEquiv`, `traceLeft`, `traceRight`, `replacement`, `of_kraus`, `conj`), Choi–Jamiołkowski (`choi_matrix`, `of_choi_matrix`) | `CPTPMap.CPTP_of_choi_PSD_Tr`, `CPTPMap.choi_PSD_of_CPTP`, `CPTPMap.Tr_of_choi_of_CPTP`, `MatrixMap.IsTracePreserving_iff_trace_choi`, `MatrixMap.choi_map_inv`, `MatrixMap.exists_kraus` | `~500` |
| **7** | `VonNeumann.lean` | `Sᵥₙ ρ`, `qMutualInfo ρ` | `Sᵥₙ_nonneg`, `Sᵥₙ_le_log_d`, `Sᵥₙ_ofClassical`, `Sᵥₙ_of_pure_zero`, `Sᵥₙ_of_partial_eq`, `Sᵥₙ_U_conj`, `Sᵥₙ_relabel`, `Sᵥₙ_of_SWAP_eq`, `Sᵥₙ_of_assoc_eq`, `Sᵥₙ_continuous`, `Sᵥₙ_eq_neg_trace_log`, `Sᵥₙ_eq_trace_cfc`, `qMutualInfo_symm` | `~450` |
| **8** | `SSA.lean` *(+ `DPI.lean` for `RootGates.lean` L354–358)* | `Sᵥₙ_strong_subadditivity`, `Sᵥₙ_subadditivity`, `Sᵥₙ_triangle_ineq_one_way`, `qMutualInfo_strong_subadditivity` *(+ `qRelativeEnt_joint_convexity`, `sandwichedRenyiEntropy_DPI`)* | All 12 headline SSA results + `qRelativeEnt_joint_convexity` + `sandwichedRenyiEntropy_DPI` verified pure-kernel (`0` `sorry`, `{propext, Classical.choice, Quot.sound}`) | `~400` (Option B) or `~1,200` (Option A) |

---

## 3. Two Clean-Room Architecture Options

### Option A — 100% In-House `CC0-1.0` Clean-Room (Zero Third-Party Dependency)
- Author all 8 pillars (`~4,500` LOC) directly on Mathlib `v4.36.0` inside `PhysProof/QuantumInfo/`.
- Prove Lieb's Concavity → Joint Convexity of Umegaki Relative Entropy → Strong Subadditivity (`Sᵥₙ_strong_subadditivity`), Subadditivity, Araki–Lieb Triangle Inequality, and Sandwiched Rényi DPI fresh without importing `ThirdParty/DeepMind/PaperLib`.
- **Pros:** Entire quantum-info layer is 100% `CC0-1.0` with zero copyright attribution obligations anywhere in `PhysProof/QuantumInfo/`.
- **Cons:** Higher proof engineering effort on Pillar 8 (`~2–3` focused `/theorem-solve` sessions on Colab).

### Option B — Fast Clean-Room Core (`CC0-1.0`) + Bridge to Existing Pure-Kernel `PaperLib` (Recommended for Speed)
- Author Pillars 1–7 (`~3,350` LOC) 100% clean-room `CC0-1.0` on Mathlib `v4.36.0` inside `PhysProof/QuantumInfo/`.
- For Pillar 8 (`SSA.lean` + `DPI.lean`), bridge `MState` / `CPTPMap` directly to `PhysProof`'s **already-compiled, pure-kernel** `LiebConcavity.lean`, `DataProcessing.lean`, and `SandwichedRenyi.lean` under `PhysProof/ThirdParty/DeepMind/PaperLib/` (Apache-2.0, already tracked in `NOTICE.md` and `LICENSES/third-party-manifest.json`).
- **Pros:** Eliminates `100%` of `vendor/lean-quantuminfo/` (`-24,166` LOC, `-18` raw `sorry`s, removes MIT vendor dependency completely) in ~half the time, with identical pure-kernel strength.
- **Cons:** Pillar 8 retains an internal import to already-present Apache-2.0 `PhysProof/ThirdParty/DeepMind/PaperLib/` (can be swapped out later if desired).

---

## 4. Verifiable Parity & Cutover Gate (Non-Negotiable)

Before deleting `vendor/lean-quantuminfo/` and removing the `QuantumInfo` library block from `PhysProof/lakefile.toml`:
1. **Shadow Build Parity:** Build `PhysProof.QuantumInfo.*` alongside `vendor/lean-quantuminfo/` first (zero breakage to `main`), with a dedicated `PhysProof/Validation/QuantumInfoParityGate.lean` asserting exact type-signature and `assert_pure_kernel` parity for every headline theorem (`Sᵥₙ_strong_subadditivity`, `Sᵥₙ_subadditivity`, `Sᵥₙ_triangle_ineq_one_way`, `qMutualInfo_strong_subadditivity`, `Sᵥₙ_continuous`, `CPTPMap.CPTP_of_choi_PSD_Tr`, `MatrixMap.exists_kraus`, `qRelativeEnt_joint_convexity`, `sandwichedRenyiEntropy_DPI`, `Ket.MES_isEntangled`, `MState.pure_separable_iff_*`, `traceDistance_eq_zero_iff`).
2. **Atomic Cutover:** Swap the `19` direct importers from `QuantumInfo.*` to `PhysProof.QuantumInfo.*`, delete `vendor/lean-quantuminfo/`, remove MIT `Timeroot/Lean-QuantumInfo` entries from `lakefile.toml` / `NOTICE.md` / `LICENSES/third-party-manifest.json`.
3. **Full Corpus Verification:** Full `lake build PhysProof` on Colab High-RAM with all `203` downstream modules + `RootGates.lean` + all `7` root linters passing (`0` errors, `0` new `sorry`s, `0` custom axioms, strictly `{propext, Classical.choice, Quot.sound}`).
