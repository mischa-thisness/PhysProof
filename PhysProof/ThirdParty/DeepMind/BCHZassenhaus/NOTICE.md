# Third-Party Notice — DeepMind Formalization of `arXiv:2607.07692` (`BCHZassenhaus`)

- **Upstream Repository:** `https://github.com/google-deepmind/formal-papers-2026`
- **Upstream Commit:** `18792c65c1a00793f457747d168fb4eef3dd5513`
- **Upstream Path:** `arxiv/2607.07692/Papers/arxiv_2607_07692/`
- **Code Copyright & License:** Copyright 2026 Google LLC; licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).

## Source Paper Attribution (Adapted Work)

- **Title:** *Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary problems*
- **Author(s):** A. Arnal, F. Casas, J. L. Ruiz-Benito
- **Copyright:** Copyright (c) 2026 A. Arnal, F. Casas, J. L. Ruiz-Benito (retained under CC BY 4.0)
- **Source:** https://arxiv.org/abs/2607.07692 (`arXiv:2607.07692v1`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
- **Adaptation Notice:** Adapted from the AI-generated Lean 4 formalization in `google-deepmind/formal-papers-2026`; no endorsement by or affiliation with the original authors is implied.

## Ported Files (7 Modules)

- `LieExpressions.lean`
- `UnitaryEstimates.lean`
- `BCHTwoOperators.lean`
- `BCHExplicitBounds.lean`
- `Zassenhaus.lean`
- `BCHDynkinWordSeries.lean`
- `BCHDynkin.lean`

## Modifications

1. Prepended Apache-2.0 provenance headers while retaining verbatim CC BY 4.0 paper attribution blocks.
2. Rewrote `PaperLib.*` and `Papers.arxiv_2607_07692.*` imports (including `import all`) to `PhysProof.ThirdParty.DeepMind.PaperLib.*` and `PhysProof.ThirdParty.DeepMind.BCHZassenhaus.*` while retaining Lean 4.36 `module`/`public`/`@[expose]` headers and all theorem statements and proofs verbatim.
