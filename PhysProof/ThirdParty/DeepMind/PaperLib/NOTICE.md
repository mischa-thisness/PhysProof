# NOTICE — `PhysProof/ThirdParty/DeepMind/PaperLib/`

The Lean 4 modules in this directory are ported from
[`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers)
at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6` (`PaperLib/`), licensed under the **Apache License, Version 2.0**
(see [LICENSES/Apache-2.0.txt](../../../../LICENSES/Apache-2.0.txt)).

Copyright 2026 Google LLC.

## Modifications from Upstream
- Prepended standard Apache-2.0 attribution headers referencing the exact upstream commit and file path.
- Retained Lean 4.36 `module` / `public` / `@[expose]` structure verbatim (matching Mathlib v4.36 and TauCeti v4.36 module semantics; required so `Real` stays opaque in `whnf`/`fun_prop`).
- Rewrote internal `PaperLib.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*`.
- In `LinearAlgebra/TraceNorm/DaySo.lean`, renamed `Matrix.traceNorm*` to `Matrix.nuclearNorm*` (and updated its `QuantumRecurrence` callers) to avoid a Lean constant-name collision with vendored `QuantumInfo.ForMathlib.MatrixNorm.TraceNorm.Matrix.traceNorm`.

## Ported Modules (Track B Quantum Information & Matrix Analysis Closure — 22 Files)

| Module (`PhysProof.ThirdParty.DeepMind.PaperLib.<X>`) | Upstream Path | Lines | Shared Consumers |
|---|---|---:|---|
| `Analysis.Matrix.HermitianInverse` | `PaperLib/Analysis/Matrix/HermitianInverse.lean` | 982 | Track D (`2601.10409`, `2210.02483`) |
| `Analysis.Matrix.Interlacing` | `PaperLib/Analysis/Matrix/Interlacing.lean` | 950 | Track D (`2601.10409`, `2210.02483`) |
| `Analysis.Matrix.LiebConcavity` | `PaperLib/Analysis/Matrix/LiebConcavity.lean` | 900 | Track E (`2508.15907`) |
| `Analysis.Matrix.Loewner.Basic` | `PaperLib/Analysis/Matrix/Loewner/Basic.lean` | 532 | Track E (`2508.15907`) |
| `Analysis.Matrix.NumericalRange` | `PaperLib/Analysis/Matrix/NumericalRange.lean` | 1148 | Track D (`2601.10409`) |
| `Analysis.Matrix.PosSemidefProjection` | `PaperLib/Analysis/Matrix/PosSemidefProjection.lean` | 567 | Track B only |
| `Analysis.Matrix.SchattenNorm` | `PaperLib/Analysis/Matrix/SchattenNorm.lean` | 976 | Track D (`2601.10409`) |
| `Analysis.Matrix.SpectralFunction` | `PaperLib/Analysis/Matrix/SpectralFunction.lean` | 1057 | Track D (`2601.10409`, `2210.02483`) |
| `Analysis.OperatorSpace.Choi` | `PaperLib/Analysis/OperatorSpace/Choi.lean` | 1021 | Track B only |
| `InformationTheory.Quantum.PositiveDataProcessing` | `PaperLib/InformationTheory/Quantum/PositiveDataProcessing.lean` | 1490 | Track B only |
| `InformationTheory.Quantum.PositiveMaps` | `PaperLib/InformationTheory/Quantum/PositiveMaps.lean` | 897 | Track B only |
| `InformationTheory.QuantumChannel.Defs` | `PaperLib/InformationTheory/QuantumChannel/Defs.lean` | 1322 | Track B only |
| `InformationTheory.QuantumEntropy.DataProcessing` | `PaperLib/InformationTheory/QuantumEntropy/DataProcessing.lean` | 1320 | Track B only |
| `InformationTheory.QuantumEntropy.Gibbs` | `PaperLib/InformationTheory/QuantumEntropy/Gibbs.lean` | 942 | Track D (`2601.10409`, `2210.02483`) |
| `InformationTheory.QuantumEntropy.Multipartite` | `PaperLib/InformationTheory/QuantumEntropy/Multipartite.lean` | 1233 | Track D (`2601.10409`, `2210.02483`) |
| `InformationTheory.QuantumEntropy.PositiveMap` | `PaperLib/InformationTheory/QuantumEntropy/PositiveMap.lean` | 1259 | Track D (`2601.10409`) |
| `InformationTheory.QuantumEntropy.QuantumChannels` | `PaperLib/InformationTheory/QuantumEntropy/QuantumChannels.lean` | 1314 | Track B only |
| `InformationTheory.QuantumEntropy.SandwichedRenyi` | `PaperLib/InformationTheory/QuantumEntropy/SandwichedRenyi.lean` | 1175 | Track B only |
| `LinearAlgebra.Matrix.DiagDominant` | `PaperLib/LinearAlgebra/Matrix/DiagDominant.lean` | 975 | Track B only |
| `LinearAlgebra.Matrix.Kronecker` | `PaperLib/LinearAlgebra/Matrix/Kronecker.lean` | 967 | Track D (`2601.10409`, `2210.02483`) |
| `LinearAlgebra.Matrix.PartialTranspose.Basic` | `PaperLib/LinearAlgebra/Matrix/PartialTranspose/Basic.lean` | 1014 | Track B only |
| `LinearAlgebra.Matrix.PartialTranspose.Copositive` | `PaperLib/LinearAlgebra/Matrix/PartialTranspose/Copositive.lean` | 1068 | Track B only |
