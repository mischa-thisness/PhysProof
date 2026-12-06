# Third-Party Attribution — `GaugePiThree`

Copyright 2026 Google LLC.
Licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).

Ported from `https://github.com/google-deepmind/formal-papers-2025` at commit `dbf4993261a477ad5c76c1189d1617b5ef27e5e4` (`arxiv/2502.16151/`).

## Source Paper Attribution (CC BY 4.0)
Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom and Hessel B. Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills Theory", arXiv:2502.16151v4 (SciPost Phys. 20, 185 (2026), DOI: 10.21468/SciPostPhys.20.6.185), CC BY 4.0.
Original source paper attribution comments are preserved verbatim inside every ported `.lean` file. No endorsement by the original authors is implied.

## Files Included (13)
- `Defs.lean`
- `Connections.lean`
- `AdjointBundleForms.lean`
- `ConnectionAffineWitnesses.lean`
- `Space3Orientation.lean`
- `MomentumMap.lean`
- `MomentumMapVariation.lean`
- `GaussConstraintSurface.lean`
- `NullhomotopicSubgroup.lean`
- `LocalizableSymmetries.lean`
- `LocalizableQuotient.lean`
- `LocalizableQuotientMaps.lean`
- `GaugeQuotientExamples.lean`

## Modifications
- Rewrote `PaperLib.*` and `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*` while retaining Lean 4.36 `module` headers verbatim.
