# Third-Party Attribution — DeepMind `formal-papers-2022` (`arXiv:2210.02483`)

This directory (`PhysProof/ThirdParty/DeepMind/HaPPYPerfectTensor/`) contains the 10-file minimal closure ported from **Google DeepMind `formal-papers-2022`**:

- **Upstream Repository:** `https://github.com/google-deepmind/formal-papers-2022`
- **Pinned Commit:** `f1da17ed750fed9c44eb42691a62e7c37c955608`
- **Upstream Path:** `arxiv/2210.02483/Papers/arxiv_2210_02483/{Defs, Repartitions, Intertwiner, Limitations, BinorCalculus, BridgeStates, NoFourValent, NoFourValentIrred, NoSixValent, NoQubitCodes}.lean`
- **Code Copyright & License:** Copyright 2026 Google LLC; licensed under the Apache License, Version 2.0 (see repository root `LICENSES/Apache-2.0.txt`).
- **Source Paper Attribution (CC BY 4.0):**
  Adapted from Refik Mansuroglu and Hanno Sahlmann, *"No invariant perfect qubit codes"*, `arXiv:2210.02483v1` (`https://arxiv.org/abs/2210.02483`, DOI: `https://doi.org/10.1007/JHEP02(2023)062`). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`), provided without warranties. No endorsement by the original authors is implied.

## Modifications from Upstream

1. Rewrote `PaperLib.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*` and `Papers.arxiv_2210_02483` imports/namespaces to `PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor` (retaining Lean v4.36 `module` headers verbatim).
2. Preserved upstream CC BY 4.0 attribution headers verbatim and kept all mathematical proofs intact with zero `sorry` and zero custom axioms.
