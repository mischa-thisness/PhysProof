# Changelog

All notable changes to **PhysProof** are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added
- **Gate Coverage Hardening (`SEC-7` & `COR-12` — Colab Verified):**
  - **Declaring-Module Project Membership (`PhysProof/Util/ProjectScope.lean`, `PhysProof/Linter.lean`, `PhysProof/Util/AxiomCarriers.lean`, `PhysProof/Util/AxiomCooccurrence.lean`, `PhysProof/Util/SorryCarriers.lean`):** Replaced name-prefix heuristics with declaring-module checks (`PhysProof.ProjectScope.isPhysProofModuleDecl` / `isProjectDecl`) so declarations written outside `namespace PhysProof` inside project modules are linted and confined, and confinement gates fail closed on foreign carriers.
  - **Vendored Axiom Stratum Gate (`PhysProof/Axioms/LiveAxiomInventory.lean`, `PhysProof.lean`):** Added `vendoredLiveAxiomItems` (`["sandwichedRenyiEntropy_DPI_ax"]`) and two-sided root gate `assert_vendored_axiom_inventory_matches_env` (verified on Colab High-RAM: `lake build PhysProof` exit `0` across `21,030` jobs; `7` zero-error linters across `45,722` declarations).
- **Root `AGENTS.md` Epistemic & Live-Streaming Charter (`AGENTS.md`, `README.md`):** Added workspace agent instructions encoding PhysProof's epistemic rules, Colab-first build workflow with default live telemetry & trace streaming to `https://physproof.thisness.us/`, and updated companion links to point to `physproof-live` and `lean-os`.
- **Stacks Project Integration (Robustness, Identity & Interop — Colab Verified):**
  - **Active Specification Linters (`PhysProof/Linter.lean`, `PhysProof.lean`):** Wired `barePropField` directly to `findBarePropFields` (annotating `SheafOfSorriesAgenda` as `@[nolint barePropField]`), promoted `universeBumpWitness` (Stacks Tag `0780`) to a root zero-error linter (`7` active zero-error linters across `45,713` declarations), and pinned all `58` legacy `unusedPhysicsHyp` findings under a two-sided `#guard_msgs` gate in `PhysProof.lean`.
  - **Consumed Stacks `09UV` Cover Shrinking (`PhysProof/Geometry/FiberBundle/LocalTriviality.lean`):** Added pure-kernel `LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement` consuming `PhysProof.Topology.StacksCoreCover.relatively_compact_refinement` over compact Hausdorff bases.
  - **`0F5X`-Style Premise-Consistency & Non-Trivial Witness Registry (`PhysProof/Util/ProbePremises.lean`):** Added `#probe_premises`, `assert_premises_not_refutable`, `register_nontrivial_witness`, `#probe_headline_premises`, and `#probe_premises_json` guarding against vacuous implications (`premises → False`) and empty/zero-only premise structures (`11` verified witnesses; `14/20` headline project premise heads witnessed; `0` refutable / `0` bumped-universe headlines).
  - **Permanent `PP-XXXX` Tag Registry & JSON Exporters (`PhysProof/Util/PhysTagAttribute.lean`, `PhysProof/Validation/TagRegistry.lean`):** Added `#phys_tags_json`, `#lit_refs_json`, `#phys_tiers_json`, `assert_phys_tags_unique`, `verify_all_phys_tier_kernel_pure`, and `WIKIDATA`/`DLMF`/`ARXIV`/`DOI`/`PDG`/`CODATA` locators; tagged all `26` pillar headlines (`PP-0001`–`PP-0026`) and `25` flagship kernel-pure landmarks & refutations (`PP-0101`–`PP-0125`) with `66` structured literature citations.
  - **Live Environment Exporter & `formalization.yaml` v0.4 (`PhysProof/Util/FormalizationManifest.lean`, `formalization.yaml`):** Added `#formalization_env_json` and generated a schema-validated (`v0.4.schema.json`) root `formalization.yaml` directly from the compiled Lean `4.36.0-rc2` environment.
- **Minimal Lean-Only `README.md` & `CHANGELOG.md`:** Added concise build verification commands (`lake exe cache get && lake build`), exact module counts (`1,371` `PhysProof/` + `53` vendored `vendor/lean-quantuminfo/`), and links to the honest axiom/sorry ledger on `physproof.thisness.us`.
- **Mechanical Statement-Shape & Degeneracy Probes (`PhysProof/Util/ProbeDegenerate.lean`, `PhysProof/Util/SorryCarriers.lean`):** Added `#probe_degenerate`, `#probe_unconditional`, computed `unusedExplicitBinders` / `syntacticallyVacuous` / `cheaplyProvable` checks in `HeadlineScope.lean`, and whole-environment gates for sorried definitions and horizontal-lift markers.

### Removed
- **Pruned Unconsumed `StacksCoreSpectralSequence.lean`:** Removed `PhysProof/CategoryTheory/StacksCoreSpectralSequence.lean` (zero downstream consumers in `PhysProof/`, since `CechSetCohomology.lean` operates at the set level) along with its `PhysProof.lean` import and `NOTICE.md` row.

### Changed
- **Live Thought-Trace Auto-Start Guidance (`AGENTS.md`):** Documented that `physproof-colab stream-trace` auto-launches on session start when the companion hook is active and resolves its ingest token internally with caching (no manual shell credential reads).
- **Axiom & Statement Honesty Hardening (from Audit PR #2):**
  - Deprecated overclaiming `tsirelson_bound` in favor of `two_sqrt_two_eq_sqrt_eight` (preserving alias).
  - Added explicit `Prop` hypothesis forms for Yang–Mills existence (`YangMillsExistence`) and paper-oriented CPW spectral-gap reduction, plus axiom reach gates for RH and CPW encoding axioms.
  - Dropped placeholder-axiom default values from structure fields (`GlobHypSpacetime`, `LocMorphism`, `Constructor`, `HaPPYCode`) and hardened the `sorryInDef` linter to trace transitive `sorry` usage through theorems.
  - Clarified `Interactive/Explore.lean`, `Validation/HeadlineScopeLedger.lean`, and `FiberBundle/Connection.lean` comments to match actual kernel-verified scope.

## [Initial Standalone Kernel Extraction] — 2026-11-29

### Added
- Pure standalone Lean 4 (`v4.36.0-rc2`) + Mathlib kernel tree extracted from the 1,062-session `PhysProof-early` campaign (`1,367` `PhysProof/` modules + `53` vendored `vendor/lean-quantuminfo/` modules, `CC0-1.0` + `NOTICE.md`).
