# Third-Party Attribution — DeepMind `PaperLib` (Track D Subset)

This directory (`PhysProof/ThirdParty/DeepMind/PaperLib/`) includes 36 Track D-exclusive library modules ported from **Google DeepMind `formal-papers`**:

- **Upstream Repository:** `https://github.com/google-deepmind/formal-papers`
- **Pinned Commit:** `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`
- **Copyright:** Copyright 2026 Google LLC
- **License:** Apache License, Version 2.0 (see repository root `LICENSES/Apache-2.0.txt`)

## Ported Track D Modules (36 files)

- **Torus & Equidistribution (7):**
  `Dynamics.Torus.{KroneckerApprox, KroneckerClosure, KroneckerContinuous}`,
  `NumberTheory.Equidistribution.{Basic, Multivariate, Polynomial, WeylCriterion}`
- **Farey & Zeta / L-Series (10):**
  `NumberTheory.Analytic.FareyArcs.{Basic, Defs, ReciprocalSum}`,
  `NumberTheory.ExplicitPrimeAbundancy.{ZetaBlaschke, ZetaGrowthBounds, ZetaMellinKernel, ZetaZeroCount}`,
  `NumberTheory.LSeries.DirichletEta.Series`,
  `NumberTheory.LSeries.LerchZeta`,
  `NumberTheory.LSeries.RiemannXi.Basic`
- **Unbounded Operators & Spectral Theory (12):**
  `Analysis.LaplaceTransform.BromwichRieszKernel`,
  `Analysis.Spectral.LebesgueDecomposition.{Basic, Decomposition, SelfAdjoint}`,
  `Analysis.UnboundedOperator.{Deficiency, EssentialSelfAdjoint, Friedrichs, Multiplication, RealMultiplication, SelfAdjointExtensions, SpectralTheorem, WeylSpectrum}`
- **Quantum Information & SU(2) Invariant Tensors (7):**
  `InformationTheory.QuantumEntropy.{QuantumChannel, ScottBound}`,
  `LinearAlgebra.TraceNorm.DaySo`,
  `RepresentationTheory.Invariant.Form.Pairing`,
  `RepresentationTheory.SU2.{ClebschGordan, FrobeniusSchur, RotationDescent}`

## Modifications from Upstream

1. Rewrote `PaperLib.*` module imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*` while keeping `Mathlib.*` and `TauCeti.*` imports and Lean v4.36 `module` headers intact (matching the 22 shared `PaperLib` modules owned by Track B in `PaperLib/NOTICE.md`).
2. Preserved all proofs and theorem statements without weakening or adding axioms or `sorry`.
