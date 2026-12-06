# Third-Party Attribution — `AQFTDHR`

Copyright 2026 Google LLC.
Licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).

Ported from `https://github.com/google-deepmind/formal-papers-2023` at commit `817f46184552b72ec77ee6943dfce191d9fe96c6` (`arxiv/2306.08449/`).

## Source Paper Attribution (CC BY 4.0)
Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, and Ezio Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology", arXiv:2306.08449 (Commun. Math. Phys. 2024, DOI: 10.1007/s00220-023-04919-y), CC BY 4.0.
Original source paper attribution comments are preserved verbatim inside every ported `.lean` file. No endorsement by the original authors is implied.

## Files Included (14)
- `Poset.lean`
- `Net.lean`
- `NetMorphisms.lean`
- `Cocycle.lean`
- `CategoryEquiv.lean`
- `TensorBraiding.lean`
- `LeftInverse.lean`
- `FiniteStatistics.lean`
- `SimpleConjugates.lean`
- `ConjugationDHR.lean`
- `Parastatistics.lean`
- `LatticeAlgebra.lean`
- `LatticeWitnesses.lean`
- `Counterexamples.lean`

## Modifications
- Rewrote `PaperLib.*` and `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*` while retaining Lean 4.36 `module` headers verbatim.
