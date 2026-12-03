# Decision register

Lean comments in this tree refer to owner decisions by id, in the form
`prop-YYYY-MM-DD-NNN` ("rather than a unilateral edit, see
prop-2026-08-09-001"). The proposals themselves were filed in the upstream
PhysProof-early repository (see `MIRROR.md`) and its proposal store is not
part of this repository. This file gives every id cited here one entry: its
status and what it is about.

`scripts/check-decisions.py` (`make decisions-check`, also run in CI) fails
when a Lean file cites an id that has no row here, or when a row's id is no
longer cited. To see where an id is cited:

```sh
python3 scripts/check-decisions.py --list
git grep -n prop-2026-08-09-001
```

## Status values

| Status | Meaning |
| --- | --- |
| `open` | Proposed; no decision yet. Do not make the change unilaterally. |
| `approved` | Approved upstream. Whether the change has been carried out in this tree must be checked in the cited files; many comments describe the state before or after it. |
| `rejected` | Rejected upstream. The cited code stays as it is. |
| `expired` | Lapsed upstream without a decision. Treat as `open`: re-propose before acting on it. |
| `done` | Carried out in this tree and checked. |
| `unrecorded` | Cited in Lean but not found in the upstream store. Treat as `open`. |

Statuses below were taken from the upstream proposal store on 2026-12-02.
Change a row's status in the same commit as the code change that carries a
decision out, and add a row when a new id is cited.

## Register

| Id | Status | Subject |
| --- | --- | --- |
| `prop-2026-04-25-003` | expired | Refactor `FockSpace.lean` in a dedicated multi-session block |
| `prop-2026-06-15-002` | expired | Connect a `WightmanTheory`'s translation representation to its spectral measure (Stone bridge) |
| `prop-2026-07-23-002` | approved | Retarget `BerryKeatingOperator.represents` to `RepresentsC`, the last measurable-statement consumer in the diagonal witness |
| `prop-2026-07-27-001` | approved | Add a `represents` field to `SpectralMeasure` / `JointSpectralMeasure`, whose operator parameter was decorative |
| `prop-2026-07-29-004` | approved | Bridge or unify three pairs of declarations that name the same object twice |
| `prop-2026-07-30-001` | approved | Retarget `K_hasGap_bounded` to the flat 102-instruction measure of the gap detector |
| `prop-2026-08-02-004` | approved | Deprecate and delete `spectral_theorem_axiom`, `spectral_theorem` and the `spectralPVM_exists_axiom` pair, superseded by the proved `spectral_theoremB` |
| `prop-2026-08-04-001` | approved | Upstream axiom-stratification script reported a phantom axiom from a string literal in `Linter.lean` |
| `prop-2026-08-04-004` | approved | The two `horizontalLift` ODE axioms cannot be retired as stated and have consumers: restate over a real derivative, or keep and re-document |
| `prop-2026-08-04-005` | approved | Upstream axiom-stratification script harvested quoted prose from `MathLibDebt.lean` comments as phantom axioms |
| `prop-2026-08-04-006` | approved | Soundness: `horizontalLift_ode_existence` and `horizontalLift_ode_uniqueness` are jointly inconsistent; at least one must change |
| `prop-2026-08-04-007` | approved | A `[Nontrivial G]` hypothesis does not contain the `horizontalLift` ODE inconsistency; revert or keep, and restate instead |
| `prop-2026-08-05-005` | approved | Attach `HasCausalOrder` to `GlobHypSpacetime`, using the interface `CausalStructure.lean` now supplies |
| `prop-2026-08-08-003` | approved | Retire the jointly inconsistent `horizontalLift` ODE axiom pair; both replacement theorems are proved |
| `prop-2026-08-08-005` | approved | Retire `weighted_stepFun_L2_convergence` (it makes the environment inconsistent) and migrate its carriers |
| `prop-2026-08-08-006` | approved | Move the Clay axiom's admissibility conditions from its conclusion to its hypotheses (as stated it is false) |
| `prop-2026-08-09-001` | expired | Flip the Cubitt-Perez-Garcia-Wolf halting axiom to match Theorem 1 of the cited paper; its direction is inverted |
| `prop-2026-08-09-002` | unrecorded | Restate the thermodynamic-limit decay hypothesis `hdec` in the `C_n(f)` form (the same change is filed as `prop-2026-08-10-001`) |
| `prop-2026-08-10-001` | expired | Restate the thermodynamic-limit decay hypothesis with a test-function-dependent constant `C_n(f)`; the uniform form collapses the limit |
| `prop-2026-08-12-007` | approved | Delete two zero-consumer carriers of the refuted `weighted_stepFun_L2_convergence` |
| `prop-2026-08-12-009` | approved | Carry out `prop-2026-08-08-005` as a predicate swap: restate the uniqueness chain over `PVMRepresentsC` |
| `prop-2026-08-12-012` | expired | Detect prose that still calls a refuted axiom "debt" |
| `prop-2026-08-12-013` | approved | Delete the all-sets spectral-Laplace chain from `WickRotation.lean` (refuted-axiom carrier, no code consumers) |
| `prop-2026-08-12-015` | approved | Replace the unwarranted parts of `AntiunitaryFunctionalCalculus.lean`, which has no cross-file consumers |
| `prop-2026-08-13-001` | approved | Delete the legacy measurable-grade uniqueness chain from `SpectralTheorem.lean` (two private axioms, no code consumers) |
| `prop-2026-08-13-002` | approved | Delete two zero-consumer measurable-grade wrappers in the diagonal functional calculus |
| `prop-2026-08-17-001` | approved | Create `Analysis/Measure/Cylindrical.lean` and `Analysis/Gaussian/HilbertGaussian.lean` (construction charter layers 3 and 4) |
| `prop-2026-08-19-003` | rejected | Restate `uv_stability` with a rate-bound clause |
| `prop-2026-08-20-001` | rejected | Restate `latticeGapSurvivesContinuumLimit_unconditional` with defined transfer eigenvalues, or accept the statement-bug tag |
| `prop-2026-08-20-003` | approved | `LocMorphism` is called an isometric embedding but carries no isometry field |
| `prop-2026-08-20-004` | approved | `QuantumToClassicalChain` advertises four stages but carries fields for two |
| `prop-2026-09-04-001` | approved | Soundness: `adjointFieldMap_exists_axiom` is refuted in the kernel; restate `OperatorValuedDistribution` with the adjoint-existence field its docstring names |
| `prop-2026-09-08-001` | approved | Soundness: `bisectLimit_is_eigenvalue_axiom` and `bisectNth_converges_to_ith_axiom` are each refuted in the kernel (3x3 countermodel) |
| `prop-2026-09-09-001` | approved | `schwingerDysonCondition` demands the time-ordered identity of the Wightman function, and sits inside the Clay axiom's conclusion |
| `prop-2026-09-09-002` | approved | Soundness: `freeScalarField_fieldMap_map_add_axiom` is refuted in the kernel; nine carriers including `free_scalar_has_mass_gap` |
| `prop-2026-09-09-003` | approved | Soundness: `@[implemented_by]` on `bfRun` is not spec-equal, so `native_decide` on the bitmap chain is unsound |
