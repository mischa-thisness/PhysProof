# Implementation Plan: PhysProof Unification, Anti-Laundering & Empirical Falsification Roadmap

**Grounded In:** Deep Research `DR-20261227-BF3D` (`Grade C`, `48%`, `170` primary works, `0` retractions; four claims `C14`, `C79`, `C81`, `C83` had quotation or source-link defects logged in the dossier and repaired in the local research ledger) · Executive Council `CNL-20261227-67FF` (`DEFER_FOR_TEST`, `73%`, `6/8` language-model vote / `58.5%` Borda, `hybrid` door) · Prior Ratified Council `CNL-20261223-3E70` (`PIVOT`, `75%`).

> [!IMPORTANT]
> **Status, 27 December 2026.** This plan was written against `41` live axioms. The combined landing (`claude/proofs-stack`) leaves `17`: it removes the six `PregeometryTarget` axioms and ten of the twelve stub theorems named here. Those axioms are withdrawn, not proved. Waves 1A and 2A are mostly overtaken, Gate 1's fixed number `41` no longer applies (compare against the count before the change), and the declaration and pin totals below (`73,779` / `61,465`, `3,089 -> 3,088`, `8 of 74 -> 5 of 64`) reflect the older state rather than the combined landing (`78,407` / `66,279`). Four points of Wave 1A were still open after the combined landing: `bmv_witness_requires_locc`; `all_reductions_are_physical` with the string-length clause in `universe_is_typechecker`; the `∃ kT_ln2, 0 < kT_ln2` clause in `pregeometry_thesis_unconditional_strong`; and the `1, 1, 0, 0, 1` entropy clause in `grand_unified_bootstrap_unconditional`. All four were closed on 27 December 2026; see the changelog. The new check `opaquePropField` covers structure and class fields, not ordinary hypotheses.

---

## Goal Description

None of the `170` works surveyed in `DR-20261227-BF3D` (`Grade C`, `48%`; the result of a literature survey, not a theorem that it cannot be done) derives interacting 3+1D relativistic chiral gauge QFT and 4D nonlinear Einstein gravity without adding geometric, symmetry, or holographic-dictionary assumptions—while four canonical phenomenology regimes are excluded or strongly constrained, Everpresent $\Lambda$ is constrained, and four empirical test windows remain open for 2026–2035. Live inspection of `PhysProof` (`Lean v4.37.0`) and `physproof-live` during `CNL-20261227-67FF` revealed four concrete defects that must be fixed in strict order before adding new unification or falsification theorems:

1. **Unlanded Vacuity Debt (`CNL-20261223-3E70` PR 1):** Twelve vacuous stubs—including degenerate zero-witness `*_unconditional` theorems (`0 <= 0`, `volume := fun _ => 0`, `0 < kT_ln2`), bare propositional modus ponens (`bmv_witness_requires_locc`), a floor witness in `grand_unified_bootstrap_unconditional`, and `(reductionPhysicsCorrespondence r).length > 0` in `DigitalPhysicsBootstrap.lean`—remain live on `main`.
2. **Typeclass Axiom-Laundering Hole (`Linter.lean:355` + `LiveAxiomInventory.lean:379`):** Wrapping opaque `.placeholder` axioms into typeclass/structure fields silently bypasses `barePropField` (which checks `Expr.isProp` only) and empties `.axiomInfo` collection, falsely converting unproved postulates into `kernel_pure` theorems.
3. **Public Observatory Score & Counter Laundering (`metadata_v2.py:2326-2500` + `extract_physproof.py:1563`):** Even *direct deletion* of consumer-free `.placeholder` axioms across ungraded modules (`PregeometryTarget`, `HolographicEntropy`, etc.) flips `has_opaque_placeholder = False`, jumping `sk_pure` (`0.0 -> 10.0`), `eta` (`0.20 -> 1.00`), and `PregeometryTarget`'s `gut_score` (`6.9 -> 44.4`) without a proof, while adding `assert_axiom_retired` inflates public `retired_axioms` on unproved deletions.
4. **Unproved Premise-Deletion Bar for New Physics:** Zero non-modus-tollens structural obstruction or tripartite-mediator experimental falsifier prototypes exist yet, while seven legacy bare-`(T : Prop)` falsifiers already pass `assert_pure_kernel`.

This plan executes a strictly unbundled four-wave sequence (**Wave 1A -> Wave 1B -> Wave 2A -> Wave 2B**) gated by the four automated Council `verify_cmd` checks (`G1`–`G4`):

```mermaid
flowchart LR
    W0["Wave 0: Fleet Lock & Sync Check\n(physproof-coord + git fetch)"]
    W1A["Wave 1A: Unbundled Vacuity Purge\n(Constant 41 Axioms, <=1 Session)"]
    W1B["Wave 1B: Anti-Laundering Patches\n(metadata_v2 + extract_physproof + Linter + DR Ledger)"]
    W2A["Wave 2A: Deletion-Only Placeholders\n(41 -> 35 PregeometryTarget, 0 Typeclass Wrapping)"]
    W2B["Wave 2B: One-by-One Obstructions & E0/E3 Falsifiers\n(Premise-Deletion Tested + Tripartite BMV Gate)"]

    W0 -->|"Gate G1 Fleet Hold Clear"| W1A
    W0 -->|"Parallel Off Critical Path"| W1B
    W1A -->|"Gate 1 + Colab RootGates + check:sync"| W2A
    W1B -->|"Gate 2 (0.0 Score Rise) + Gate 3 (Opaque-Prop Guard)"| W2A
    W2A -->|"41 -> 35 Verified on Main"| W2B
    W2B -->|"Gate 4 + Blind 3-Mode /lean-audit"| DONE["Verified Main + Live Sync"]
```

---

## Governance & Scope Constraints

> [!WARNING]
> **Protected Minority Dissent Honored (`Unbundled Wave 1A`):** Per `#1` Borda `claude-formal-guardian` (`0.837`) and `#2` Borda `claude-code-surgeon` (`0.796`), **Wave 1A MUST ship alone without altering the live axiom count**—never held back waiting on Wave 1B's `metadata_v2.py` patches, new linters, `DR-20261227-BF3D` ledger fixes, or Wave 2B prototypes.

> [!CAUTION]
> **Permanent Anti-Laundering Ban:** Zero opaque-`Prop` `.placeholder` axioms may ever be moved into Lean `structure`/`class` fields or bare hypothesis wrappers (`Gate 3`). Zero `.placeholder` axioms may be deleted without a matching proof unless Wave 1B proves `0.0` upward movement in `sk_pure`, `eta`, `gut_score`, and proved `retired_axioms` (`Gate 2`).

---

## Proposed Changes

### Wave 0 — Coordination & Clean Worktree Setup

- Check the coordination board and fetch both `origin` and `zima` before branching so `main` stays untouched until landing slots are free.
- Create isolated worktrees (`gemini/wave1a-vacuity-purge` and `gemini/wave1b-anti-laundering`) and coordinate Wave 2B against sibling BMV/mediator branches (`PP-0394..PP-0401`) to avoid duplicate theorems.

---

### Wave 1A — Unbundled Overdue Vacuity Purge at Constant `41` Axioms (`PhysProof` + Gate-21 Sync)

Ships the overdue `CNL-20261223-3E70` PR 1 vacuity purge plus the dead-leaf `DigitalPhysicsBootstrap.lean` string-length trim, keeping `allLiveAxiomCount = 41` strictly unchanged.

#### [MODIFY] `HolographicEntropy.lean`
- Delete the four degenerate `*_unconditional` stubs (`bousso_covariant_entropy_bound_unconditional`, `casini_bekenstein_from_relative_entropy_unconditional`, `holographic_principle_unconditional`, `entanglement_is_geometry_unconditional`, lines `165–188`) and their `assert_no_sorry` lines (`203–206`).
- Retain the genuinely proved 0-axiom `CasiniBoundHolds`, `casini_bekenstein_rindler_witness`, `casini_bound_negative_controls`, and `rt_subadditivity`, plus the three `.placeholder` axioms (`BoussoBoundHolds`, `HolographicPrincipleHolds`, `EntanglementIsGeometryHolds`) until Wave 2A.

#### [MODIFY] `PregeometryTarget.lean`
- Delete the six degenerate `*_unconditional` stubs (`bits_to_geometry_unconditional`, `geometry_to_gravity_unconditional`, `gravity_to_matter_unconditional`, `the_bootstrap_unconditional`, `universe_bit_count_bound_unconditional`, `pregeometry_thesis_unconditional`, lines `60–131`) and their `assert_no_sorry` lines (`219–224`).
- Repair `pregeometry_thesis_unconditional_strong` (lines `204–207`), which currently calls `the_bootstrap_unconditional` for `(∃ kT_ln2 : ℝ, 0 < kT_ln2)`: replace that trivial conjunct with the genuine `0`-axiom Landauer positivity theorem `∀ (n : ℕ) (T : ℝ) (hT : 0 < T), 0 < n → 0 < landauerBound n T hT` (discharged by `fun n T hT hn => landauerBound_pos n hn T hT` from `DigitalPhysicsBootstrap.lean:58`), preserving `assert_pure_kernel pregeometry_thesis_unconditional_strong`:

```lean
theorem pregeometry_thesis_unconditional_strong :
    (∀ (C : Type) [PhysProof.Pregeometry.CausalSet C],
      ∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
        Nonempty (PhysProof.Pregeometry.VolumeFaithfulEmbedding C M)) ∧
    (∃ (data : PhysProof.Jacobson.JacobsonData),
      PhysProof.Jacobson.ClausiusOnAllHorizons data ∧
      ∃ k, PhysProof.Jacobson.isNull k ∧
        data.ricci.eval k ≠ 0 ∧ data.stressEnergy.eval k ≠ 0) ∧
    (∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
      0 < M.dim ∧ 0 < M.volume Set.univ ∧
      ∃ x y : M.carrier, ¬ M.causalOrder x y ∧ ¬ M.causalOrder y x) ∧
    (∀ (n : ℕ) (T : ℝ) (hT : 0 < T), 0 < n → 0 < PhysProof.landauerBound n T hT) := by
  refine ⟨?_, geometry_to_gravity_unconditional_strong,
    gravity_to_matter_unconditional_strong,
    fun n T hT hn => PhysProof.landauerBound_pos n hn T hT⟩
  intro C _h
  exact bits_to_geometry_unconditional_strong C
```

#### [MODIFY] `GravEntanglementTest.lean`
- Delete bare propositional modus ponens `bmv_witness_requires_locc` (`L125–130`) and `assert_no_sorry bmv_witness_requires_locc` (`L695`). Leave `bmv_falsifier_no_entanglement` (`L177–181`) intact until Wave 2B replaces it (tracked in Gate 4's legacy allowlist of 7 symbols).

#### [MODIFY] `GrandUnification.lean`
- Replace the degenerate floor conjunct `(∃ (R E S A G : ℝ), 0 < R ∧ 0 < E ∧ 0 < G ∧ 0 ≤ S ∧ 0 ≤ A ∧ S ≤ A / (4 * G))` (closed by `⟨1, 1, 0, 0, 1, ...⟩`) in `grand_unified_bootstrap_unconditional` with the already-proved `0`-axiom `BekensteinVerificationBoundHolds` (`assert_pure_kernel BekensteinVerificationBoundHolds.placeholder`, verified at `GrandUnification.lean:385`):

```diff
-    (∃ (R E S A G : ℝ), 0 < R ∧ 0 < E ∧ 0 < G ∧
-      0 ≤ S ∧ 0 ≤ A ∧ S ≤ A / (4 * G)) := by
-  refine ⟨yang_mills_existence_and_mass_gap_unconditional _,
-    anomaly_cancels_su5,
-    ⟨by decide, fun spec fuel hfuel => it_from_bit spec fuel hfuel⟩, ?_⟩
-  refine ⟨1, 1, 0, 0, 1, one_pos, one_pos, one_pos, le_refl _, le_refl _, ?_⟩
-  norm_num
+    BekensteinVerificationBoundHolds :=
+  ⟨yang_mills_existence_and_mass_gap_unconditional _,
+   anomaly_cancels_su5,
+   ⟨by decide, fun spec fuel hfuel => it_from_bit spec fuel hfuel⟩,
+   BekensteinVerificationBoundHolds.placeholder⟩
```

#### [MODIFY] `DigitalPhysicsBootstrap.lean`
- Delete `all_reductions_are_physical` (`L88–90`) and `assert_pure_kernel all_reductions_are_physical` (`L345`).
- Trim only the `(∀ r ∈ rules, (reductionPhysicsCorrespondence r).length > 0)` conjunct from `universe_is_typechecker` (`L94–108`), keeping the 5-rule finset enumeration, `it_from_bit`, `kernel_simulable_by_bf`, and the B3 Landauer bridge intact.

#### [MODIFY] Coupled Registry, Pin & Documentation Files
- `LiveAxiomInventory.lean`: remove `"PhysProof.HolographicEntropy.bousso_covariant_entropy_bound_unconditional"` from `pinnedUnusedAnonPropHypDecls` (`allLiveAxiomCount = 41` stays unchanged).
- `partial_domain_junk.txt`: remove `PhysProof.HolographicEntropy.bousso_covariant_entropy_bound_unconditional: div` (total `3089 -> 3088`, `noTP 2602 -> 2601`, `div 1690 -> 1689`).
- `RootGates.lean`: update `#probe_unconditional` `#guard_msgs` (`8 of 74` -> `5 of 64`, removing the 3 deleted stubs), `#ratchet_partial_domain_junk` counts, and the exact audited/auto-gen declaration counts on `unusedPhysicsHyp` (`L258`) and `unusedPhysicsDataBinder` (`L279`) from the live Colab `RootGates` log.
- `HeadlineScopeLedger.lean`: update `grand_unified_bootstrap_unconditional` grade note (`<= 60` chars, e.g., `"conj 1 = YM axiom; conj 4 = finite Casini; toy gap"`) while keeping `grade := toy_model`, and explicitly register `PregeometryTarget.pregeometry_thesis_unconditional_strong` as `toy_model` (noting `countingSpacetime` self-embedding, claiming a `PP-XXXX` via `physproof-coord claim-pp` if also registering a tag).
- `CHANGELOG.md` + `python3 ../physproof-live/scripts/docs_gate.py write --repo .` (updating replicated totals across `README.md`, `TRUST.md`, `AGENTS.md`, `llms.txt`, `docs/ATLAS.md`, `docs/GUIDE.md`, `docs/facts.json`).
- **Gate-21 `physproof-live` Sync:** Re-run `extract_physproof.py`, `generate_exhibits.py`, `npm run sync:copy`, `npm run check:dossiers`, `npm run check:sync -- --live-ref HEAD`, add one plain-English entry in `chronicle/milestones.json` with a `feed` block, push `physproof-live` first, then push `PhysProof` `main`.

---

### Wave 1B — Parallel Off-Critical-Path Anti-Laundering, Opaque-`Prop` Linter & DR Ledger Repair

Runs in parallel with Wave 1A on separate branches/PRs so it **never blocks Wave 1A**, and serves as the mandatory unlock gate (`Gate 2` + `Gate 3`) before Wave 2A deletes any `.placeholder` axiom.

#### [MODIFY] `metadata_v2.py`
- Detect modules whose `.placeholder` frontier axioms were deleted without proof (by matching module path or former placeholder symbols against `retiredFrontierResearchItems` minus `assert_axiom_retired`, or an explicit `has_unproved_retired_placeholder` flag + ungraded `primary_grade == "none"` self-embedding pregeometry cap).
- Enforce that removing an unproved `.placeholder` axiom without discharging a concrete theorem keeps `sk_pure <= 0.0` (or capped to pre-deletion baseline) and `eta <= 0.20`, preventing the `6.9 -> 44.4` (`6.4x`) `gut_score` inflation on `PregeometryTarget` and the other 8/11 ungraded placeholder modules.

#### [MODIFY] `extract_physproof.py`
- Keep `retired_axioms` strictly counting **proved discharges** (`assert_axiom_retired` paired with a verified theorem / `assert_pure_kernel` check), and expose a separate `deleted_placeholder_axioms` (or `retired_frontier_unproved`) metric sourced from `retiredFrontierResearchItems` minus `assert_axiom_retired` so public `retired_axioms` in `TRUST.md` and `meta.json` never inflates on unproved deletions.

#### [MODIFY] `physproof-live/tests/` (New Anti-Laundering Unit Test)
- Add a deterministic unit test simulating deletion of the 6 `PregeometryTarget` `.placeholder` axioms (`allLiveAxiomCount: 41 -> 35`) and asserting:
  - `delta(sk_pure) <= 0.0`
  - `delta(eta) <= 0.0`
  - `delta(gut_score) <= 0.0`
  - `delta(retired_axioms) == 0`

#### [MODIFY] `Linter.lean`
- Add a new zero-error `@[env_linter] public def opaquePropField` (or extend `barePropField` with a helper `isProjectOpaqueProp env e`) that inspects both structure/class field types and theorem hypothesis binders for references to any `PhysProof.*` `opaque ... : Prop` constant (closing `L355`'s `(← whnf body).isProp` blind spot).
- Add positive and negative `#guard_msgs` unit tests in `PhysProof/Validation/` verifying that wrapping `opaque FooHolds : Prop` inside a `structure`/`class` fails the linter closed, and wire it into `RootGates.lean`'s `#lint only` block.

#### [MODIFY] `DR-20261227-BF3D` Research Ledger Hygiene
- (Done on 27 December 2026.) Patch the four deterministic quote-drift / SID-attachment defects flagged by Claude blind review (`C14` omitted sentences, `C79` API log string quote, `C81` spliced quote + missing `S179`, `C83` misattached `S35` -> `S179`+`S95`+`S113`) in the local research ledger without retroactively relaxing any prospective firewall rule.

---

### Wave 2A — Guarded Deletion-Only Placeholder Burn-Down (`41 -> 35`, Then Individual Triage)

**Entry Gate:** Wave 1A merged on `main` AND Wave 1B passing `Gate 2` + `Gate 3`.

#### [MODIFY] `PregeometryTarget.lean` & `LiveAxiomInventory.lean`
- Delete the 6 consumer-free `.placeholder` axioms (`PregeometryThesisHolds`, `BitsToGeometryHolds`, `GeometryToGravityHolds`, `GravityToMatterHolds`, `BootstrapHolds`, `UniverseBitCountBoundHolds`) and their trivial one-line wrappers (`L43–58`, `assert_no_sorry` `L213–218`).
- Move their 6 names into `retiredFrontierResearchItems` in `AxiomLists.lean` / `LiveAxiomInventory.lean` (`activeFrontierResearchItems_length`: `33 -> 27`, `retiredFrontierResearchItems_length`: `26 -> 32`, `allLiveAxiomCount_eq`: `41 -> 35`), with **zero** `assert_axiom_retired` additions in `RootGates.lean`.
- Run `extract_physproof.py` diff and verify `0.0` rise in `PregeometryTarget`'s `sk_pure`, `eta`, `gut_score`, and `retired_axioms`.

#### Individual Triage of Remaining 24 Pregeometry/Emergence Placeholders
- Skip any placeholder actively being discharged by sibling worktrees (`BarrettCraneAmplitudeHolds`, `BDActionContinuumLimitHolds`, `KleitmanRothschildHolds`, `SpinfoamBoundaryHolds`) until those branches land or close.
- Triage remaining consumer-free placeholders (`HolographicEntropy.lean:39,145,151`, `SymmetryRecovery.lean:494,581`, `CausalDynamicalTriangulations.lean:61,67`, `DimensionalEmergence.lean:47,67,73`, `ReggeCalculus.lean:151,157`, `TensorNetwork.lean:3354`, `WheelerDeWitt.lean:450`) one module per atomic PR: delete ungrounded prose placeholders or leave explicit typed `sorry` where a real concrete mathematical target exists — **zero** typeclass wrapping.

---

### Wave 2B — One-by-One Premise-Deletion-Gated Obstruction & `E0`/`E3` Falsifier Modules

**Entry Gate:** Wave 2A merged + `Gate 4` armed + coordination review of `claude/project-thread-3zknra` (`PP-0394..PP-0401`).

Every Wave 2B module ships in its **own single-module PR** and must pass a strict **6-Point Admission Bar**:
1. `0` custom axioms (`assert_pure_kernel` or `verify_all_phys_tier_zero_axiom`).
2. Compiled non-trivial witness/model satisfying all hypotheses (proving the premises are jointly consistent).
3. **Premise-Deletion Proof:** Deleting any single physical hypothesis deterministically breaks compilation (verified via a temporary negative control check before commit).
4. **Honest Evidence Grading (`AGENTS.md`):** Unmeasured future proposals (BMV, GQuEST) strictly `E0`; published experimental upper limits (LHAASO GRB 221009A, LISA Pathfinder) `E3`, but Cardiff QUEST 2025 `E0` here, because its sensitivity does not reach the predicted signal and no measured effect is compared; contested 2025–2026 EFT/LOCC assumptions stated as explicit conditional hypotheses (never presented as unconditional physical facts).
5. `0` new bare-`(T : Prop)` modus-tollens falsifiers (`Gate 4`).
6. Blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor`) + clean `physproof-forge` `spdx_audit`.

#### Planned Candidate Sequence (One PR Each, Ordered by Zero Fleet Collision)

1. **[NEW] `PhysProof/QuantumInfo/PurificationHaagDuality.lean`** *(Obstruction #1 · Finite-Dimensional `special_case` of PRL Jan 2026 `arXiv:2509.12911`)*
   - Finite-dimensional C\*-subalgebra `special_case` (the paper's primary result addresses infinite-dimensional von Neumann algebras) proving that for commuting subalgebras $(\mathcal{M}_A, \mathcal{M}_B)$ acting on a finite Hilbert space, uniqueness of purifications up to local unitaries on $\mathcal{M}_B$ holds **if and only if** Haag duality ($\mathcal{M}_B = \mathcal{M}_A'$) holds, paired with a concrete gauge/superselection sector counterexample where Haag duality fails and inequivalent purifications exist.
2. **[NEW] `PhysProof/Foundations/Pregeometry/MarolfGaussStep.lean`** *(Obstruction #2 · Finite-Dimensional Step of Marolf PRL 2015 `arXiv:1409.2509`, Graded `special_case`)*
   - Finite-dimensional algebraic step (not Marolf's full gravitational theorem, which requires a compatible notion of locality and does not constrain strictly linear spin-2 modes or sufficiently non-local maps): if the Hamiltonian $H$ belongs to a boundary subalgebra $\mathcal{A}_\partial$ and a bulk observable $O$ commutes with $\mathcal{A}_\partial$, then $O$ commutes with $H$ and does not evolve under time translation (noting that commuting with $H$ does **not** force $O$ to be constant on a degenerate ground space—e.g. $H = \sigma_z \otimes I$, $O = I \otimes \sigma_x$).
3. **[NEW] `PhysProof/Validation/QuantumGravity/GeontropicInterferometry.lean`** *(Empirical Window #1 · Cardiff QUEST PRL 2025 + Caltech GQuEST PRX 2025, both `E0`)*
   - Rational-interval verification of Fermilab Holometer transverse exclusion vs. Cardiff QUEST (`L = 1.83 m`, 13–80 MHz, displacement sensitivity $3 \times 10^{-20}\,\mathrm{m/\sqrt{Hz}}$, about $280\times$ in amplitude above the predicted peak for $\alpha = 1$, $1.07 \times 10^{-22}\,\mathrm{m/\sqrt{Hz}}$, so not yet constraining the Verlinde–Zurek prediction; Holometer and LIGO data limit $\alpha$ more strongly; `E0`: QUEST's sensitivity is compared with a model's formula, no measured effect) and GQuEST (`L = 5.0 m`, reduced $\bar{\ell}_p$ vs. unreduced $\ell_P$ conventions standardized) design target (`E0`), with explicit conditional EFT hypotheses fencing Verlinde-Zurek pixellon phenomenology against Aalsma-Bak (2025) / Kwon (2025) coherent-state horizon caveats.
4. **[NEW] `PhysProof/Validation/QuantumGravity/OSSWDMatterWaveWedge.lean` & Tripartite BMV Coordination** *(Empirical Window #2 · Strictly Coordinated With `claude/project-thread-3zknra` `PP-0394..PP-0401`)*
   - Inspect landed `PP-0394..PP-0401` (`ClassicalMediator`, `NewtonianEntanglement`, `AreaLimitPositionNoise`, `PositionFromBits`, `RecordCopiesDecoherence`, `SpeedLimits`) first to avoid duplication; ensure any BMV extension satisfies `CNL-20261223-3E70` Gate G3 (tripartite `A-M-B` sequential classical mediator with coherent-mediator positive control, explicitly fencing the Aziz & Howl Nature 2025 locality/QFT condition) and any OSSWD bound derives the `2x2` Schur PSD trade-off directly from a completely positive generator (`IsCompletelyPositive`), stating explicitly the rate convention ($2 D_2 D_0 \ge D_1^2$ in Oppenheim et al., or $4 D_0 D_p \ge F_G^2$ under rescaled momentum diffusion $D_p$), paired with LISA Pathfinder `E3` accelerometry limits.

---

## Verification Plan

### Automated Tests

All Lean compilation runs on **cloud CPU High-RAM** (`physproof-colab` for single-file checks; full `RootGates` only once the root build slot is free in `physproof-coord status`). Local workstations run Python/Node hygiene, unit tests, and Gate scripts only.

1. **Wave 1A Single-File & Root Build Checks (Colab):**
   ```bash
   physproof-colab --slot u1 -s pp-wave1a --stream-model "Gemini Neon (XHigh)" check \
     PhysProof/Targets/HolographicEntropy.lean \
     PhysProof/Targets/PregeometryTarget.lean \
     PhysProof/Validation/QuantumGravity/GravEntanglementTest.lean \
     PhysProof/Targets/GrandUnification.lean \
     PhysProof/Targets/DigitalPhysicsBootstrap.lean
   # After root slot clears in physproof-coord status:
   physproof-colab --slot u1 -s pp-wave1a --stream-model "Gemini Neon (XHigh)" build PhysProof.Validation.RootGates
   ```

2. **Council Gate 1 (Unbundled Wave 1A Purge & Constant Pre-Change Axiom Count Check):**
   ```bash
   export BASE_COUNT=$(git show "$(git merge-base origin/main HEAD)":PhysProof/Axioms/LiveAxiomInventory.lean | sed -nE 's/.*allLiveAxiomCount = ([0-9]+).*/\1/p' | head -n 1)
   python3 -c 'import os,pathlib,re,sys; base=os.environ["BASE_COUNT"]; names="bousso_covariant_entropy_bound_unconditional casini_bekenstein_from_relative_entropy_unconditional holographic_principle_unconditional entanglement_is_geometry_unconditional bits_to_geometry_unconditional geometry_to_gravity_unconditional gravity_to_matter_unconditional the_bootstrap_unconditional universe_bit_count_bound_unconditional pregeometry_thesis_unconditional bmv_witness_requires_locc all_reductions_are_physical".split(); pat=re.compile(r"\b(?:"+"|".join(names)+r")\b|0 ≤ S ∧ 0 ≤ A ∧ S ≤ A / \(4 \* G\)|0 < kT_ln2|reductionPhysicsCorrespondence r\)\.length"); files=[p for p in pathlib.Path("PhysProof").rglob("*") if p.is_file() and p.suffix in (".lean",".txt")]; bad=[f"{p}:{i}: {l.strip()}" for p in files for i,l in enumerate(p.read_text(encoding="utf-8").splitlines(),1) if pat.search(l)]; inv=pathlib.Path("PhysProof/Axioms/LiveAxiomInventory.lean").read_text(encoding="utf-8"); bad+=[] if f"allLiveAxiomCount = {base}" in inv else [f"axiom count drifted from pre-change baseline {base}"]; print("\n".join(bad) or f"PASS: purge complete at constant {base} axioms"); sys.exit(bool(bad))'
   ```

3. **Council Gate 2 (Zero Score-Laundering, Lean Hygiene, Docs Parity & Two-Repo Sync):**
   ```bash
   python3 ../physproof-live/scripts/check_lean_hygiene.py --physproof-dir . && \
   python3 ../physproof-live/scripts/docs_gate.py check --repo . && \
   (cd ../physproof-live && npm run verify && npm run check:sync -- --live-ref HEAD)
   ```

4. **Council Gate 3 (Anti-Quarantine Opaque-`Prop` Field & `def`+`.placeholder` Collision Guard):**
   ```bash
   python3 -c 'import pathlib,re,sys; root=pathlib.Path("PhysProof"); texts={p:p.read_text(encoding="utf-8") for p in root.rglob("*.lean")}; opaques=set(m for t in texts.values() for m in re.findall(r"^\s*(?:public\s+)?opaque\s+([A-Za-z0-9_]+)\s*:\s*Prop\b",t,re.M)); bad=[]; [bad.append(f"def+placeholder:{p}:{m}") for p,t in texts.items() for m in re.findall(r"^\s*(?:public\s+)?def\s+([A-Za-z0-9_]+Holds)\b",t,re.M) if re.search(rf"^\s*axiom\s+{re.escape(m)}\.placeholder\b",t,re.M)]; [bad.append(f"opaque-field:{p}:{m}") for p,t in texts.items() for blk in re.findall(r"^(?:public\s+)?(?:structure|class)\s+[\s\S]*?(?=\n(?:public\s+|private\s+)?(?:theorem|def|lemma|structure|class|end|namespace|axiom|opaque|noncomputable|instance|inductive)\b|\Z)",t,re.M) for m in re.findall(r":\s*(?:[A-Za-z0-9_.]+\.)?([A-Za-z0-9_]+)\b",blk) if m in opaques]; print("\n".join(bad) or f"PASS: 0 opaque-Prop fields or def+placeholder collisions ({len(opaques)} opaques scanned)"); sys.exit(bool(bad))'
   ```

5. **Council Gate 4 (Wave 2B Zero New Bare-`Prop` Modus-Tollens Falsifiers & SPDX Audit):**
   ```bash
   python3 -c 'import pathlib,re,sys; legacy={"bousso_falsifier_universe_entropy","bousso_falsifier_universe_entropy_tight","bmv_falsifier_no_entanglement","graviton_falsifier_superluminal","liv_falsifier_superluminal","area_theorem_falsifier","area_theorem_falsifier_gw250114"}; bad=[f"{p}:{i}: {m.group(1)}" for p in pathlib.Path("PhysProof").rglob("*.lean") for i,l in enumerate(p.read_text(encoding="utf-8").splitlines(),1) for m in [re.search(r"theorem\s+(\w*falsifier\w*)[^:=]*\(\s*\w+\s*:\s*Prop\s*\)",l)] if m and m.group(1) not in legacy]; print("\n".join(bad) or "PASS: 0 new bare-Prop modus-tollens falsifiers"); sys.exit(bool(bad))' && \
   (cd ../physproof-forge && python3 -m guards.spdx_audit --repo . --check-pyproject --check-source)
   ```

6. **Blind 3-Mode `/lean-audit`:** Run `lean-epistemic-auditor` across `vacuity_hunter`, `warrant_fidelity_auditor`, and `axiom_and_def_surface_auditor` on every Lean diff in Waves 1A, 1B, 2A, and 2B before merge.

### Manual Verification

1. **Before/After Public Observatory Score Audit (Wave 1B -> Wave 2A):** Inspect the generated `physproof-live/public/data/dossier-*.json` diff for `PregeometryTarget` and `HolographicEntropy` to confirm `0.0` upward movement in `sk_pure`, `eta`, `gut_score`, and `retired_axioms` when unproved placeholders are deleted.
2. **Fleet Coordination & Push Order:** Confirm `physproof-coord status` shows both root and site slots free before pushing `physproof-live` first and `PhysProof` `main` immediately after, then verify live `#journal` / `#live` rendering on `https://physproof.thisness.us/` with `npm run deploy:verify`.
3. **Brier Forecast Scoring:** Revisit `CNL-20261227-67FF` via `council_ledger_query(view="review")` on `2027-01-23` (Wave 1A merged, 78%), `2027-02-28` (Wave 1B/2A zero-laundering `41 -> 35`, 72%), and `2027-04-30` (first Wave 2B module merged, 61%).
