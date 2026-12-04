# Changelog

All notable changes to **PhysProof** are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added
- **Minimal Lean-Only `README.md` & `CHANGELOG.md`:** Added concise build verification commands (`lake exe cache get && lake build`), exact module counts (`1,369` `PhysProof/` + `53` vendored `vendor/lean-quantuminfo/`), and links to the honest axiom/sorry ledger on `physproof.thisness.us`.
- **Mechanical Statement-Shape & Degeneracy Probes (`PhysProof/Util/ProbeDegenerate.lean`, `PhysProof/Util/SorryCarriers.lean`):** Added `#probe_degenerate`, `#probe_unconditional`, computed `unusedExplicitBinders` / `syntacticallyVacuous` / `cheaplyProvable` checks in `HeadlineScope.lean`, and whole-environment gates for sorried definitions and horizontal-lift markers.

### Changed
- **Axiom & Statement Honesty Hardening (from Audit PR #2):**
  - Deprecated overclaiming `tsirelson_bound` in favor of `two_sqrt_two_eq_sqrt_eight` (preserving alias).
  - Added explicit `Prop` hypothesis forms for Yang–Mills existence (`YangMillsExistence`) and paper-oriented CPW spectral-gap reduction, plus axiom reach gates for RH and CPW encoding axioms.
  - Dropped placeholder-axiom default values from structure fields (`GlobHypSpacetime`, `LocMorphism`, `Constructor`, `HaPPYCode`) and hardened the `sorryInDef` linter to trace transitive `sorry` usage through theorems.
  - Clarified `Interactive/Explore.lean`, `Validation/HeadlineScopeLedger.lean`, and `FiberBundle/Connection.lean` comments to match actual kernel-verified scope.

## [Initial Standalone Kernel Extraction] — 2026-11-29

### Added
- Pure standalone Lean 4 (`v4.36.0-rc2`) + Mathlib kernel tree extracted from the 1,062-session `PhysProof-early` campaign (`1,367` `PhysProof/` modules + `53` vendored `vendor/lean-quantuminfo/` modules, `CC0-1.0` + `NOTICE.md`).
