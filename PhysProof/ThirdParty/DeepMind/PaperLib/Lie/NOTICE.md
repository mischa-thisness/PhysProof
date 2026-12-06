# Third-Party Notice — DeepMind `PaperLib` (Track C: Lie Algebras, Compact Groups, Free Algebra Formal Series)

This notice documents the 26 `PaperLib` modules ported into `PhysProof/ThirdParty/DeepMind/PaperLib/` for Track C (SU(5) GUT anomalies, compact Lie group Killing-Cartan theory, and Baker-Campbell-Hausdorff / Zassenhaus formal ODE infrastructure).

- **Upstream Repository:** `https://github.com/google-deepmind/formal-papers`
- **Upstream Commit:** `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`
- **Copyright:** Copyright 2026 Google LLC / The PaperLib contributors
- **License:** Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`)

## Ported Files (26 Modules)

### GUT Anomaly Dependencies (2)
- `PaperLib/Algebra/Lie/DynkinIndex.lean`
- `PaperLib/Algebra/Lie/Unitary.lean`

### BCH / Zassenhaus Dependencies (3)
- `PaperLib/Algebra/Lie/Zassenhaus/FormalODE.lean`
- `PaperLib/LinearAlgebra/FreeAlgebra/AugmentedFiltration/Coordinates.lean`
- `PaperLib/LinearAlgebra/FreeAlgebra/FormalSeries.lean`

### Killing-Cartan & Compact Lie Algebra Dependencies (21)
- `PaperLib/Algebra/Lie/Compact.lean`
- `PaperLib/Algebra/Lie/DoubleExtension.lean`
- `PaperLib/Algebra/Lie/InvertibleDerivation.lean`
- `PaperLib/Algebra/Lie/Normed.lean`
- `PaperLib/Algebra/Lie/Reductive.lean`
- `PaperLib/Algebra/NonAssoc/LeftSymmetric.lean`
- `PaperLib/Geometry/Lie/BiInvariant.lean`
- `PaperLib/Geometry/Lie/BiInvariantSplitting.lean`
- `PaperLib/Geometry/Lie/CompactLieAlgebra.lean`
- `PaperLib/Geometry/Lie/ComplexProduct.lean`
- `PaperLib/Geometry/Lie/IntegralLeaf/Correspondence.lean`
- `PaperLib/Geometry/Lie/LeftInvariantForm.lean`
- `PaperLib/Geometry/MetricLieGroup/Milnor.lean`
- `PaperLib/Geometry/Riemannian/BonnetMyers.lean`
- `PaperLib/Geometry/Riemannian/IndexForm.lean`
- `PaperLib/Geometry/Riemannian/ParallelTransport.lean`
- `PaperLib/Geometry/Riemannian/SecondVariation.lean`
- `PaperLib/GroupTheory/ArithmeticLattice/Cocompact.lean`
- `PaperLib/Topology/CompactGroup/Defs.lean`
- `PaperLib/Topology/CompactGroup/PeterWeyl/KillingCartan.lean`
- `PaperLib/Topology/LocallyCompactGroupLie/Basic.lean`

## Modifications

1. Prepended Apache-2.0 provenance headers noting source repository, commit SHA, and file path.
2. Rewrote `PaperLib.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*` while retaining Lean 4.36 `module`/`public`/`@[expose]` headers and all theorem statements and proofs verbatim.
