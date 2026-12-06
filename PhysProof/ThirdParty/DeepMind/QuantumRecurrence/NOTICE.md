# Third-Party Attribution — DeepMind `formal-papers-2026` (`arXiv:2601.10409`)

This directory (`PhysProof/ThirdParty/DeepMind/QuantumRecurrence/`) contains the 8-file minimal closure ported from **Google DeepMind `formal-papers-2026`**:

- **Upstream Repository:** `https://github.com/google-deepmind/formal-papers-2026`
- **Pinned Commit:** `18792c65c1a00793f457747d168fb4eef3dd5513`
- **Upstream Path:** `arxiv/2601.10409/Papers/arxiv_2601_10409/{MetricRecurrence, QuantumSetup, InverseSpeedLimit, StateRecurrence, UnitaryRecurrence, RandomHamiltonianSetup, RandomHamiltonianGeometric, RandomHamiltonianLowerBound}.lean`
- **Code Copyright & License:** Copyright 2026 Google LLC; licensed under the Apache License, Version 2.0 (see repository root `LICENSES/Apache-2.0.txt`).
- **Source Paper Attribution (CC BY 4.0):**
  Adapted from Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence time in closed quantum systems"*, `arXiv:2601.10409v3` (`https://arxiv.org/abs/2601.10409`). Original paper copyright (c) 2026 Marcin Kotowski and Michał Oszmaniec, licensed under CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`), provided without warranties. No endorsement by the original authors or licensors is implied.

## Modifications from Upstream

1. Rewrote `PaperLib.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*` and `Papers.arxiv_2601_10409` imports/namespaces to `PhysProof.ThirdParty.DeepMind.QuantumRecurrence` (retaining Lean v4.36 `module` headers verbatim).
2. Preserved upstream CC BY 4.0 attribution headers verbatim and kept all mathematical proofs intact with zero `sorry` and zero custom axioms.
