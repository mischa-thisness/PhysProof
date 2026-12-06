# Third-Party Attribution — Track E `PaperLib` Modules

Copyright 2026 Google LLC.
Licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).

The 30 modules listed below are ported from `https://github.com/google-deepmind/formal-papers`
at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6` (`PaperLib/`):

- `PaperLib/AlgebraicTopology/Sphere/HopfHomotopy.lean`
- `PaperLib/AlgebraicTopology/Sphere/ProjectiveLine.lean`
- `PaperLib/Analysis/CStarAlgebra/KMSLimit.lean`
- `PaperLib/Analysis/CStarAlgebra/QuasiLocalSpinExt.lean`
- `PaperLib/Analysis/CStarCategory/AdditiveHull.lean`
- `PaperLib/Analysis/CStarCategory/Basic.lean`
- `PaperLib/Analysis/CStarCategory/Ideal.lean`
- `PaperLib/Analysis/CStarCategory/IdempotentCompletion.lean`
- `PaperLib/Analysis/VonNeumannAlgebra/CyclicSeparating.lean`
- `PaperLib/Combinatorics/SimpleGraph/ConnectedSubsets.lean`
- `PaperLib/Geometry/Lorentzian/Basic.lean`
- `PaperLib/Geometry/Lorentzian/BernalSanchezSplitting.lean`
- `PaperLib/Geometry/Lorentzian/CausalBump.lean`
- `PaperLib/Geometry/Lorentzian/CausalPushUp.lean`
- `PaperLib/Geometry/Lorentzian/CausalStability.lean`
- `PaperLib/Geometry/Lorentzian/FutureTimelikeExtension.lean`
- `PaperLib/Geometry/Lorentzian/GerochTime.lean`
- `PaperLib/Geometry/Lorentzian/LimitCurve.lean`
- `PaperLib/Geometry/Lorentzian/LipschitzCausal.lean`
- `PaperLib/Geometry/Lorentzian/LocalConeChart.lean`
- `PaperLib/Geometry/Lorentzian/ProductSpacetime.lean`
- `PaperLib/Geometry/Lorentzian/TemporalSmoothing.lean`
- `PaperLib/Geometry/Lorentzian/TemporalSplitting.lean`
- `PaperLib/Geometry/Lorentzian/TimeFunction.lean`
- `PaperLib/Geometry/Lorentzian/UnitSpeedCurve.lean`
- `PaperLib/Geometry/Lorentzian/WickMetric.lean`
- `PaperLib/Geometry/Lorentzian/WidenedMetric.lean`
- `PaperLib/Topology/FiberBundle/PrincipalEquiv/Basic.lean`
- `PaperLib/Topology/FiberBundle/PrincipalEquiv/GaugeGroup.lean`
- `PaperLib/Topology/Manifold/Contractible.lean`

## Modifications
- Rewrote `PaperLib.*` module imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*` while retaining Lean 4.36 `module`/`public`/`@[expose]` headers, `Mathlib.*`, and `TauCeti.*` imports verbatim.
- Stated the base-case top-ideal membership lemma `CStarIdeal.mem_top` (`Analysis/CStarCategory/Ideal.lean`) in `↔ True` simp-normal form to satisfy PhysProof's `vacuousDecl` root linter.
- Preserved original copyright notices verbatim inside each file.
