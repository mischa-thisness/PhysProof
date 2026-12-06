# NOTICE — Third-Party Material and License Exceptions

PhysProof's original content is dedicated to the public domain under
[CC0 1.0 Universal](LICENSE). **CC0 can only waive the project's own
rights.** The third-party material below is not covered by that dedication;
each entry retains its own license and copyright notice.

## Redistributed in this repository

| Material | Location | License | Notes |
|----------|----------|---------|-------|
| Mathlib PR #37297 material (Schur product theorem, by TJHeeringa) | `PhysProof/Mathlib/SchurHadamard.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Partial backport retained under `PhysProof.SchurHadamard`. |
| AxiomMath/Stacks `StacksCore/Tactic` attribute helpers (by Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie) | `PhysProof/Util/PhysTagAttribute.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted to Lean v4.36.0-rc2 from https://github.com/AxiomMath/Stacks (commit `f8e70c5dd04bfabcb423d5e325461f527c85a5d6`). |
| AxiomMath/Stacks `StacksCore/Topology` cover and basis lemmas (by Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie) | `PhysProof/Topology/StacksCoreCover.lean` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted to Lean v4.36.0-rc2 from https://github.com/AxiomMath/Stacks (commit `f8e70c5dd04bfabcb423d5e325461f527c85a5d6`); consumed by `PhysProof/Geometry/FiberBundle/LocalTriviality.lean` (`exists_relatively_compact_refinement`). |
| OpenAI math modular recovery, Cook–Levin tableau, and counter simulation modules | `PhysProof/Analysis/ModularTheory/`, `PhysProof/Foundations/Complexity/CookLevin/`, `PhysProof/Foundations/Computability/CounterUniversality/` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Adapted from https://github.com/openai/math (commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`); see each directory's `NOTICE.md`. |
| PrimeNumberTheoremAnd complex analysis support (by Matteo Cipollina, Stefan Kebekus) | `PhysProof/Analysis/ComplexAnalysis/Hadamard/`, `PhysProof/Analysis/ComplexAnalysis/Residues/` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Derived from PrimeNumberTheoremAnd; see each directory's `NOTICE.md`. |
| Timeroot/Lean-QuantumInfo (53-file transitive closure, by Alex Meiburg et al.) | `vendor/lean-quantuminfo/` | MIT — [vendor/lean-quantuminfo/LICENSE](vendor/lean-quantuminfo/LICENSE) | Copyright (c) 2024 Alex Meiburg. Vendored subset (`ClassicalInfo/` and `QuantumInfo/`, 53 files) from Lean v4.36.0 compatibility rev `9eed7dc0387f29f24f6f746163d4d9613de0c680` of https://github.com/Timeroot/Lean-QuantumInfo; local adaptations retire `sandwichedRenyiEntropy_DPI_ax` and discharge 7 vendored `sorry`s. |
| Google DeepMind `formal-papers` (`PaperLib`, 114 modules) | `PhysProof/ThirdParty/DeepMind/PaperLib/` | Apache-2.0 — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright 2026 Google LLC. Ported from https://github.com/google-deepmind/formal-papers at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`; see `PaperLib/NOTICE.md`, `PaperLib/Lie/NOTICE.md`, `PaperLib/TrackD/NOTICE.md`, and `PaperLib/TrackE/NOTICE.md`. |
| Google DeepMind `formal-papers-2022` (`arXiv:2205.03428`, 2 modules; `arXiv:2210.02483`, 10 modules) | `PhysProof/ThirdParty/DeepMind/GUTAnomaly/`, `PhysProof/ThirdParty/DeepMind/HaPPYPerfectTensor/` | Apache-2.0 (code) / CC BY 4.0 (adapted source papers) — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright 2026 Google LLC. Ported from https://github.com/google-deepmind/formal-papers-2022 at commit `f1da17ed750fed9c44eb42691a62e7c37c955608`. Adapted from Podo & Revello (`arXiv:2205.03428`) and Mansuroglu & Sahlmann (`arXiv:2210.02483`); see each directory's `NOTICE.md`. |
| Google DeepMind `formal-papers-2023` (`arXiv:2306.08449`, 14 modules) | `PhysProof/ThirdParty/DeepMind/AQFTDHR/` | Apache-2.0 (code) / CC BY 4.0 (adapted source paper) — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright 2026 Google LLC. Ported from https://github.com/google-deepmind/formal-papers-2023 at commit `817f46184552b72ec77ee6943dfce191d9fe96c6`. Adapted from Ciolli, Ruzzi & Vasselli (`arXiv:2306.08449`); see `AQFTDHR/NOTICE.md`. |
| Google DeepMind `formal-papers-2024` (`arXiv:2403.14064`, 4 modules + umbrella; `arXiv:2401.05364`, 5 modules) | `PhysProof/ThirdParty/DeepMind/Lean4Lean/`, `PhysProof/ThirdParty/DeepMind/ConstructorTheory/` | Apache-2.0 (code) / CC BY 4.0 (adapted source papers) — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright 2026 Google LLC. Ported from https://github.com/google-deepmind/formal-papers-2024 at commit `61ed363f081fb42dc9522c8d155cd0b524d95828`. Adapted from Carneiro (`arXiv:2403.14064`) and Gogioso, Wang-Maścianica, Waseem, Scandolo & Coecke (`arXiv:2401.05364`); see each directory's `NOTICE.md`. |
| Google DeepMind `formal-papers-2025` (`arXiv:2508.15907`, 11 modules; `arXiv:2502.16151`, 13 modules) | `PhysProof/ThirdParty/DeepMind/QuantumSpinKMS/`, `PhysProof/ThirdParty/DeepMind/GaugePiThree/` | Apache-2.0 (code) / CC BY 4.0 (adapted source papers) — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright 2026 Google LLC. Ported from https://github.com/google-deepmind/formal-papers-2025 at commit `dbf4993261a477ad5c76c1189d1617b5ef27e5e4`. Adapted from Adhikari, Henheik, Lemm & Wessel (`arXiv:2508.15907`) and Borsboom & Posthuma (`arXiv:2502.16151`); see each directory's `NOTICE.md`. |
| Google DeepMind `formal-papers-2026` (`arXiv:2606.12462`, 18 modules + 2 umbrellas; `arXiv:2607.07692`, 7 modules; `arXiv:2601.10409`, 8 modules; `arXiv:2607.19067`, 7 modules; `arXiv:2606.29404`, 13 modules) | `PhysProof/ThirdParty/DeepMind/Chaitin/`, `BCHZassenhaus/`, `QuantumRecurrence/`, `BerryKeatingDilation/`, `DobrushinSokal/` | Apache-2.0 (code) / CC BY 4.0 (adapted source papers) — [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt) | Copyright 2026 Google LLC. Ported from https://github.com/google-deepmind/formal-papers-2026 at commit `18792c65c1a00793f457747d168fb4eef3dd5513`. Adapted from Coquand (`arXiv:2606.12462`), Arnal, Casas & Ruiz-Benito (`arXiv:2607.07692`), Kotowski & Oszmaniec (`arXiv:2601.10409`), Liu (`arXiv:2607.19067`), and Neumann (`arXiv:2606.29404`); see each directory's `NOTICE.md`. |

## Dependencies (linked, not redistributed)

| Material | Reference | License | Notes |
|----------|-----------|---------|-------|
| Mathlib | `.lake/packages/mathlib` (`lake-manifest.json`, not committed) | Apache-2.0 | Build dependency (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). |
| TauCetiProject/TauCeti | `.lake/packages/TauCeti` (`lake-manifest.json`, not committed) | Apache-2.0 | Upstream Lake dependency (`v4.36.0`, commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, https://github.com/TauCetiProject/TauCeti). |

## Note on per-file boilerplate headers

Some original in-house Lean files retain Mathlib-style Apache-2.0 header boilerplate.
The repository-level CC0 1.0 dedication and the third-party license exceptions listed
above govern.
