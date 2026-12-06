# Third-Party Notice — DeepMind Formalization of `arXiv:2205.03428` (`GUTAnomaly`)

- **Upstream Repository:** `https://github.com/google-deepmind/formal-papers-2022`
- **Upstream Commit:** `f1da17ed750fed9c44eb42691a62e7c37c955608`
- **Upstream Path:** `arxiv/2205.03428/Papers/arxiv_2205_03428/`
- **Code Copyright & License:** Copyright 2026 Google LLC; licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).

## Source Paper Attribution (Adapted Work)

- **Title:** *Integer solutions to the anomaly equations for a class of chiral gauge theories*
- **Author(s):** Alessandro Podo, Filippo Revello
- **Copyright:** Copyright (c) 2022 Alessandro Podo, Filippo Revello (retained under CC BY 4.0)
- **Source:** https://arxiv.org/abs/2205.03428 (`arXiv:2205.03428v1`); DOI: https://doi.org/10.1103/PhysRevD.106.116020
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
- **Adaptation Notice:** Adapted from the AI-generated Lean 4 formalization in `google-deepmind/formal-papers-2022`; no endorsement by or affiliation with the original authors is implied.

## Ported Files (2 Modules)

- `AnomalySystem.lean` (from `arxiv/2205.03428/Papers/arxiv_2205_03428/AnomalySystem.lean`)
- `ConcreteReps.lean` (from `arxiv/2205.03428/Papers/arxiv_2205_03428/ConcreteReps.lean`)

## Modifications

1. Prepended Apache-2.0 provenance headers while retaining verbatim CC BY 4.0 paper attribution blocks.
2. Rewrote `PaperLib.*` and `Papers.arxiv_2205_03428.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*` and `PhysProof.ThirdParty.DeepMind.GUTAnomaly.*` while retaining Lean 4.36 `module`/`public`/`@[expose]` headers and all theorem statements and proofs verbatim.
