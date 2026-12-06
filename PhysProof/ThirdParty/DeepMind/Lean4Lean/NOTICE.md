# Third-Party Notice — `PhysProof/ThirdParty/DeepMind/Lean4Lean/`

## Upstream Provenance
- **Repository:** `https://github.com/google-deepmind/formal-papers-2024`
- **Commit SHA:** `61ed363f081fb42dc9522c8d155cd0b524d95828`
- **Original Paths:**
  - `arxiv/2403.14064/Papers/arxiv_2403_14064/Syntax.lean`
  - `arxiv/2403.14064/Papers/arxiv_2403_14064/Typing.lean`
  - `arxiv/2403.14064/Papers/arxiv_2403_14064/Metatheory.lean`
  - `arxiv/2403.14064/Papers/arxiv_2403_14064/Conjectures.lean`

## License & Attribution
- **Formalization Code:** Copyright 2026 Google LLC. Licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt` in repository root).
- **Source Paper Attribution (CC BY 4.0):** Adapted (AI-generated Lean 4 formalization) from Mario Carneiro, *"Lean4Lean: Verifying a Typechecker for Lean, in Lean"*, arXiv:2403.14064 (`https://arxiv.org/abs/2403.14064`). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`). No endorsement by the original authors is implied.

## Modifications Made in PhysProof
- Prepended Apache-2.0 attribution headers referencing the exact upstream commit SHA and original paths.
- Stripped Lean 4 module-system headers (`module`, `public import` → `import`, `public section` → `section`) for compatibility with PhysProof's non-module library layout.
- Rewrote module imports and namespaces from `Papers.arxiv_2403_14064` to `PhysProof.ThirdParty.DeepMind.Lean4Lean`.
- Added `import PhysProof.Linter` and `@[nolint vacuousDecl]` on the three base-case `simp` lemmas (`VLevel.wf_zero`, `VExpr.closedN_sort`, `VExpr.closedN_const`) in `Syntax.lean` whose recursive `def` clauses reduce definitionally to `True`.
- Added umbrella module `PhysProof/ThirdParty/DeepMind/Lean4Lean.lean`.
