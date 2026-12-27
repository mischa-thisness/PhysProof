# Third-Party Attribution — `QuantumSpinKMS`

Copyright 2026 Google LLC.
Licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).

Ported from `https://github.com/google-deepmind/formal-papers-2025` at commit `dbf4993261a477ad5c76c1189d1617b5ef27e5e4` (`arxiv/2508.15907/`).

## Source Paper Attribution (CC BY 4.0)
Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Joscha Henheik, Marius Lemm, and Tom Wessel, "Uniform-in-temperature locality estimates for weakly interacting quantum systems", arXiv:2508.15907v1 (https://arxiv.org/abs/2508.15907v1), CC BY 4.0.
Original source paper attribution comments are preserved verbatim inside every ported `.lean` file. They say v1, but the paper title given there and Corollary 2.5 belong to version 2 of the paper. No endorsement by the original authors is implied.

## Files Included (11)
- `Defs.lean`
- `LatticeGeometry.lean`
- `PartitionAndCounting.lean`
- `ClusterOperators.lean`
- `FiniteRangeDynamics.lean`
- `ClusterExpansion.lean`
- `AnalyticBound.lean`
- `WlogShift.lean`
- `DecayOfCorrelations.lean`
- `LocalIndistinguishability.lean`
- `ThermodynamicLimit.lean`

## Modifications
- Rewrote `PaperLib.*` and `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*` while retaining Lean 4.36 `module` headers verbatim.
