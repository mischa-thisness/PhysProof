# Third-Party Attribution — `ConstructorTheory`

Copyright 2026 Google LLC.
Licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).

Ported from `https://github.com/google-deepmind/formal-papers-2024` at commit `61ed363f081fb42dc9522c8d155cd0b524d95828` (`arxiv/2401.05364/`).

## Source Paper Attribution (CC BY 4.0)
Adapted (AI-generated Lean 4 formalization) from: Stefano Gogioso, Vincent Wang-Maścianica, Muhammad Hamza Waseem, Carlo Maria Scandolo, and Bob Coecke, "Constructor Theory as Process Theory", arXiv:2401.05364v1 (EPTCS 397, 2023, DOI: 10.4204/EPTCS.397.9), CC BY 4.0.
Original source paper attribution comments are preserved verbatim inside every ported `.lean` file. No endorsement by the original authors is implied.

## Files Included (5)
- `ConceivableTasks.lean`
- `PossibleTasks.lean`
- `PossibleTaskCategories.lean`
- `CoarseGraining.lean`
- `Examples.lean`

## Modifications
- Rewrote `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.ConstructorTheory.*` while retaining Lean 4.36 `module` headers verbatim.
- Stated base-case top-property membership lemmas (`conceivableTasksSubSMC_homProp`, `allTypeObjProp_apply`, `mem_chaoticBoolTask_rel`) in `↔ True` simp-normal form and inlined private `concrete_isTaskInducing` to satisfy PhysProof's `vacuousDecl` root linter.
