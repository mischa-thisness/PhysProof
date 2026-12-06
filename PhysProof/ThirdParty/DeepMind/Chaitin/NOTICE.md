# Third-Party Notice — `PhysProof/ThirdParty/DeepMind/Chaitin/`

## Upstream Provenance
- **Repository:** `https://github.com/google-deepmind/formal-papers-2026`
- **Commit SHA:** `18792c65c1a00793f457747d168fb4eef3dd5513`
- **Original Directory:** `arxiv/2606.12462/Papers/arxiv_2606_12462/`
- **Files (18 modules, pure Lean 4 `Init` only):**
  `Pairing.lean`, `Syntax.lean`, `Deduction.lean`, `Arithmetic.lean`, `ListAppend.lean`, `Coding.lean`, `WellFormed.lean`, `SubstMachine.lean`, `Substitution.lean`, `AxiomChecker.lean`, `ProofMachine.lean`, `Verifier.lean`, `Internalize.lean`, `Parser.lean`, `CKMachine.lean`, `UniversalEval.lean`, `Chaitin.lean`, `Sorites.lean`.

## License & Attribution
- **Formalization Code:** Copyright 2026 Google LLC. Licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt` in repository root).
- **Source Paper Attribution (CC BY 4.0):** Adapted (AI-generated Lean 4 formalization) from Thierry Coquand, *"Auto formalisation of Chaitin and of the surprise incompleteness Theorem"*, arXiv:2606.12462 (`https://arxiv.org/abs/2606.12462`). Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`). No endorsement by the original authors is implied.

## Modifications Made in PhysProof
- Inserted Apache-2.0 attribution headers referencing the exact upstream commit SHA and original paths while preserving verbatim the CC BY 4.0 paper attribution block.
- Rewrote module imports and namespaces from `Papers.arxiv_2606_12462` to `PhysProof.ThirdParty.DeepMind.Chaitin`.
- Preserved Lean 4.36 `module` / `public` / `@[expose]` visibility boundaries on the 18 pure-`Init` Chaitin modules (necessary because the formalization relies on cross-module opacity of non-`@[expose]` definitions such as `cantorPair` and large object combinators to prevent `whnf` unfolding explosions in `Arithmetic` through `Sorites`).
- Removed one unused dead `private theorem term_subst_fresh_aux ... → True` in `Deduction.lean` (never referenced anywhere in the package) so `PhysProof.Linter.vacuousDecl` passes with 0 findings across all 1,248 Chaitin declarations.
- Added umbrella re-export modules `PhysProof/ThirdParty/DeepMind/Chaitin/All.lean` and `PhysProof/ThirdParty/DeepMind/Chaitin.lean`.
