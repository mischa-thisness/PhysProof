# NOTICE — Third-Party Material and License Exceptions

PhysProof's original content is dedicated to the public domain under
[CC0 1.0 Universal](LICENSE). **CC0 can only waive the project's own
rights.** The third-party material below (and the companion Apache-2.0
integration modules listed in [LICENSES/third-party-manifest.json](LICENSES/third-party-manifest.json))
is not covered by that dedication; each entry retains its own license and
copyright notice.

## Redistributed in this repository

| Material | Location | License | Notes |
|----------|----------|---------|-------|
| Mathlib PR #37297 material (Schur product theorem, by TJHeeringa) | `PhysProof/Mathlib/SchurHadamard.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright (c) 2026 TJHeeringa. Partial backport retained under `PhysProof.SchurHadamard`. |
| AxiomMath/Stacks `StacksCore/Tactic` attribute helpers (by Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie) | `PhysProof/Util/PhysTagAttribute.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted to Lean v4.36.0-rc2 from https://github.com/AxiomMath/Stacks (commit `f8e70c5dd04bfabcb423d5e325461f527c85a5d6`); PhysProof additions are CC0-1.0. |
| AxiomMath/Stacks `StacksCore/Topology` cover and basis lemmas (by Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie) | `PhysProof/Topology/StacksCoreCover.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted to Lean v4.36.0-rc2 from https://github.com/AxiomMath/Stacks (commit `f8e70c5dd04bfabcb423d5e325461f527c85a5d6`); PhysProof additions are CC0-1.0. |
| OpenAI math modular recovery, Cook–Levin tableau, and counter simulation modules (53 files) | `PhysProof/Analysis/ModularTheory/` (25), `PhysProof/Foundations/Complexity/CookLevin/` (24), `PhysProof/Foundations/Computability/CounterUniversality/` (4) | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted from https://github.com/openai/math (commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`); see each directory's `NOTICE.md` and [LICENSES/third-party-manifest.json](LICENSES/third-party-manifest.json). |
| OpenAI math additional ported modules (30 files) | `PhysProof/Analysis/CoulombForm/**` (10), `PhysProof/Combinatorics/PlaneColoring/{Assembly,Basic,Covering,Lattice,MeasurableAssembly,MeasurableProper,Metric,Seven}.lean` (8), `PhysProof/Foundations/Complexity/{FiniteComposition,FiniteMachineTrace,QMA,QMAUnitary,QuantumEncoding}.lean` (5), `PhysProof/Physics/Quantum/{EntangledGames,GridState,IdentityChannelCapacity}.lean` (3), `PhysProof/Topology/{PresentationVanKampen,SphereCover}.lean` (2), `PhysProof/Analysis/Measure/Kolmogorov.lean` (1), `PhysProof/Analysis/SpectralGap/MeasureLogSobolev.lean` (1) | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted from https://github.com/openai/math (commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`); `Kolmogorov.lean` is explicitly retained under Apache-2.0 (not relicensed as CC0). Exact upstream paths recorded in [LICENSES/third-party-manifest.json](LICENSES/third-party-manifest.json). |
| PrimeNumberTheoremAnd complex analysis support (by Matteo Cipollina, Stefan Kebekus; 13 files) | `PhysProof/Analysis/ComplexAnalysis/Hadamard/` (11), `PhysProof/Analysis/ComplexAnalysis/Residues/{Rectangle,ResidueCalcOnRectangles}.lean` (2) | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright (c) 2025–2026 Matteo Cipollina, Stefan Kebekus. Derived from PrimeNumberTheoremAnd via `openai/math`'s `lean/patches/PrimeNumberTheoremAnd-lean4341.patch`; see each directory's `NOTICE.md`. |
| `mrdouglasny/bochner` Minlos concentration & measurable modification modules (by Michael R. Douglas; 3 files) | `PhysProof/Analysis/Measure/{MinlosConcentration,MinlosProjection,MinlosSupport}.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright (c) 2026 Michael R. Douglas. Adapted from https://github.com/mrdouglasny/bochner (commit `58405ecd328cf8383a1c0b53d37605fe61a0b3f6`). |
| `leanprover-community/batteries` legacy `checkUnivs` environment linter (by Floris van Doorn, Robert Y. Lewis, Arthur Paulino, Gabriel Ebner) | `PhysProof/Linter.lean` (`univParamsGrouped`, `badParams`, `checkUnivs`) | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright (c) 2020 Floris van Doorn. Adapted from `Batteries/Tactic/Lint/Misc.lean` (commit `bf597c77bf9b8e66720d724928207f5911533113`); original PhysProof linters in `PhysProof/Linter.lean` are CC0-1.0. |
| Companion SPDX Apache-2.0 integration modules & Qiskit CCX gate word (5 files) | `PhysProof/Foundations/Complexity/QMA{Classical,GateAction,Reversible,Toffoli}.lean` (4), `PhysProof/Topology/TwoChartSimplyConnected.lean` (1) | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Retained under `SPDX-License-Identifier: Apache-2.0` alongside their `openai/math` upstream modules. `QMAToffoli.lean` (`qmaToffoliGates`) uses the 33-gate CCX decomposition order from Qiskit (`https://github.com/Qiskit/qiskit`, commit `d6ec0bac4dd354a26cda24794d7ac68123bebdb6`, `crates/circuit/src/standard_gate/mod.rs:1316-1331`, Apache-2.0). |
| Timeroot/Lean-QuantumInfo (53-file transitive closure, by Alex Meiburg et al.) | `vendor/lean-quantuminfo/` | MIT — [vendor/lean-quantuminfo/LICENSE](vendor/lean-quantuminfo/LICENSE) | Copyright (c) 2024 Alex Meiburg. Vendored subset (`ClassicalInfo/` and `QuantumInfo/`, 53 files) from Lean v4.36.0-rc2 compatibility rev `9eed7dc0387f29f24f6f746163d4d9613de0c680` of https://github.com/Timeroot/Lean-QuantumInfo. |

## Dependencies (linked, not redistributed)

| Material | Reference | License | Notes |
|----------|-----------|---------|-------|
| Mathlib | `.lake/packages/mathlib` (`lake-manifest.json`, not committed) | Apache-2.0 | Build dependency (`v4.36.0-rc2`). |

## Machine-Readable Provenance Manifest

All **108** Apache-2.0 / SPDX-protected files under `PhysProof/` (and the vendored MIT tree `vendor/lean-quantuminfo/`) are indexed with exact upstream repositories, commits, source paths, and SHA-256 digests in [LICENSES/third-party-manifest.json](LICENSES/third-party-manifest.json). All other original in-house files in `PhysProof/` are governed solely by root [LICENSE](LICENSE) (CC0 1.0 Universal); any legacy Mathlib-style Apache-2.0 boilerplate remaining on purely in-house files outside that manifest is superseded by root CC0 1.0.
