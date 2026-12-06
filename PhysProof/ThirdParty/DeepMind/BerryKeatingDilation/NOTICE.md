# Third-Party Attribution — DeepMind `formal-papers-2026` (`arXiv:2607.19067`)

This directory (`PhysProof/ThirdParty/DeepMind/BerryKeatingDilation/`) contains the 7-file minimal closure ported from **Google DeepMind `formal-papers-2026`**:

- **Upstream Repository:** `https://github.com/google-deepmind/formal-papers-2026`
- **Pinned Commit:** `18792c65c1a00793f457747d168fb4eef3dd5513`
- **Upstream Path:** `arxiv/2607.19067/Papers/arxiv_2607_19067/{Defs, MellinDilation, Dilation, DeficiencyCriterion, Deficiency, MetricCompletion, MissingEigenstates}.lean`
- **Code Copyright & License:** Copyright 2026 Google LLC; licensed under the Apache License, Version 2.0 (see repository root `LICENSES/Apache-2.0.txt`).
- **Source Paper Attribution (CC BY 4.0):**
  Adapted from Kejun Liu, *"Metric completion of the Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates"*, `arXiv:2607.19067v1` (`https://arxiv.org/abs/2607.19067`). Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`), provided without warranties. No endorsement by the original authors is implied.

## Modifications from Upstream

1. Rewrote `PaperLib.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*` and `Papers.arxiv_2607_19067` imports/namespaces to `PhysProof.ThirdParty.DeepMind.BerryKeatingDilation` (retaining Lean v4.36 `module` headers verbatim).
2. Preserved upstream CC BY 4.0 attribution headers verbatim and kept all mathematical proofs intact with zero `sorry` and zero custom axioms.
