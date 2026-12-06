# Third-Party Attribution — `DobrushinSokal`

Copyright 2026 Google LLC.
Licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).

Ported from `https://github.com/google-deepmind/formal-papers-2026` at commit `18792c65c1a00793f457747d168fb4eef3dd5513` (`arxiv/2606.29404/`).

## Source Paper Attribution (CC BY 4.0)
Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404v1 (https://arxiv.org/abs/2606.29404), CC BY 4.0.
Original source paper attribution comments are preserved verbatim inside every ported `.lean` file. No endorsement by the original authors is implied.

## Files Included (13)
- `Defs.lean`
- `Potentials.lean`
- `WeightProducts.lean`
- `PolymerGraphs.lean`
- `HypergraphPartition.lean`
- `ConditionalBoltzmann.lean`
- `ConvolutionSeries.lean`
- `PoissonConvolution.lean`
- `KirkwoodSalsburgKernel.lean`
- `CorrelationHierarchy.lean`
- `DobrushinSokal.lean`
- `PartitionMayerBounds.lean`
- `PolymerGas.lean`

## Modifications
- Rewrote `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.DobrushinSokal.*` while retaining Lean 4.36 `module` headers verbatim.
- Stated the base-case `simp` lemma `isSupportedOn_univ` (`Defs.lean`) in `↔ True` simp-normal form for PhysProof's `vacuousDecl` root linter.
