# Autonomous `/goal` Launch Prompt — Clean-Room `arXiv:2612.15100` Synthesis: Phases A, B & C (`DR-20261215-97B8`)

> [!TIP]
> **How to Launch in a Clean Session**
> 1. Open a fresh conversation in the **`PhysProof`** workspace (`main` branch).
> 2. Because `/goal` is a client-side harness slash command, type **`/goal`** followed by a space in the chat box, then **copy and paste the entire prompt block below** (everything inside the fenced `markdown` block).

---

## Copy-Paste Prompt (Paste After `/goal `)

```markdown
Execute **Phases A, B, and C end-to-end** of Grade-A Deep Research Dossier **`DR-20261215-97B8`** (*arXiv:2612.15100 Dynamic Dictionaries & Lean 4 Synthesis Across the PhysProof Stack*, `96%` confidence, `100%` primary sources, `24/24` verified claims) across `PhysProof` (Layer 6), `physproof-forge` (Layer 6.5), `physproof-lean` (`antigravity-sovereign-plugins`), and `physproof-live` (Layers 5 & 7), finishing only when every clean-room Lean `v4.36.0` module, Google Colab High-RAM build, `lean4export 3.1.0` + `nanoda_lib 0.4.33` Wasm32 closure check, blind 3-mode `/lean-audit`, `Gate 15` parity check, `CHANGELOG.md` update, commit/push, and live `https://physproof.thisness.us/` deployment check passes `100%` green.

### 0. Mandatory Research Grounding & Hard Clean-Room / Roadmap Firewalls

1. **Read the Governing Research Dossier First (Mandatory Context & Mathematical Specs):**
   - **Local / Repo Dossier (`PhysProof`):** [`docs/research/DR-20261215-97B8_arxiv_2612_15100_dynamic_dictionaries_physproof.md`](https://github.com/mischa-thisness/PhysProof/blob/main/docs/research/DR-20261215-97B8_arxiv_2612_15100_dynamic_dictionaries_physproof.md)
   - **Live Observatory Sanctuary Reader & Source Proxy:** `https://physproof.thisness.us/?src=docs/research/DR-20261215-97B8_arxiv_2612_15100_dynamic_dictionaries_physproof.md&repo=physproof` (also indexed in `DOCS ▾` and Remote MCP `physproof_docs_catalog` under tag `DR-20261215-97B8`)
   - **Evidence Ledger & Cortex Recall:** Query `research_ledger_query(session_id="DR-20261215-97B8")` (via `deep-research_ledger`) and `cortex_recall(query="DR-20261215-97B8 arXiv:2612.15100")`, and read `AGENTS.md` + `TRUST.md` in `PhysProof`, `physproof-forge`, and `physproof-live`.
   - **Primary Mathematical Reference (Spec-Only):** Sorrachai Yingchareonthawornchai and Goran Zuzic, *"Constant-Time Dynamic Dictionaries Need Randomness"*, `https://arxiv.org/abs/2612.15100` (`2026-12-09`).

2. **Non-Negotiable Legal, Toolchain & Council Firewalls (Instant Abort/Rollback on Breach):**
   - **HARD `CC-BY-4.0` Clean-Room Firewall:** `arXiv:2612.15100v1` and its bundled 16-file `anc/*.lean` tarball carry **only** arXiv's `CC-BY-4.0` license (`0` SPDX headers) and are **not** in `Apache-2.0` `cslib-community/cslib-frontier`. **NEVER** read, copy, vendor, or translate `anc/*.lean` source code. Author `100%` original clean-room `CC0-1.0` (`PhysProof`) and `MIT` (`physproof-forge`, `physproof-live`, `physproof-lean`) code directly from the non-copyrightable mathematical definitions in `DR-20261215-97B8` and `PhysProof`'s own types.
   - **Locked Lean `v4.36.0` & Zero `cslib` Coupling:** Keep `PhysProof` pinned strictly to `leanprover/lean4:v4.36.0` (`0` edits to `lean-toolchain` or `lakefile.toml` dependencies; `0` `cslib` or `cslib-frontier` imports).
   - **Wave 2 MVW2 & `v0.8.0` Roadmap Locks (`CNL-20261209-2612` & `CNL-20261214-7FEF`):**
     - Make **`0` edits** to `physproof-forge/guards/blind_review.py` or `REQUIRED_WAVE2_AUDIT_MODES` (frozen through `2027-01-05` MVW2).
     - Leave **Phase D** (`physproof-system` RV64 IPC note) untouched until `physproof-system` `v0.8.0` closes.
   - **Epistemic & Build Discipline:**
     - Use `model="inherit"` across all subagents/workflows (`browser` uses its default policy).
     - Offload all `PhysProof` Lean builds/checks to Google Colab High-RAM CPU via `physproof-colab` (`check`, `build`, `sync` — preserve any unrelated active sessions on the VM; never run `lake build` locally on `PhysProof`).
     - Typed `sorry` over weakened statements (though Phases A–C are fully constructive/provable with **`0` `sorry`s** and **`0` new axioms**); `0` forbidden escape hatches; `0` `bv_decide`; `0` new `native_decide`; `1`-line `/-! <Title> — <Summary>. -/` module header right after `import` (`0` `/--` docstrings, `0` `--` comments, `0` stray `#check`/`#print axioms`, verified by `physproof-live/scripts/check_lean_hygiene.py`).
     - Zero PII, zero surnames, zero personal emails, zero local workstation paths, and Keep-a-Changelog `CHANGELOG.md` updates in every touched repo.

---

### Phase A — Gate-0 Parametric Witnesses, Paired `not_verified` Scope Clauses & `CC-BY-4.0` SPDX Guard

1. **Paired `not_verified` Scope Clause in `PhysProof/Util/HeadlineScope.lean` & `HeadlineScopeLedger.lean`:**
   - Inspect `PhysProof/Util/HeadlineScope.lean` (`Entry`, `elabHeadlineScope`) and extend `headline_scope` with an optional backward-compatible `(not_verified := "...")` argument (`notVerified : String := ""` on `HeadlineScope.Entry`, capped at `maxNotVerifiedLength : Nat := 160`), mirroring Table 2 (*"What is verified in Lean"* vs. *"What is not verified in Lean"*) of `arXiv:2612.15100` Appendix B without breaking any of the 50 existing `headline_scope` declarations.
   - Populate concise, high-signal `(not_verified := "...")` clauses on at least `3–5` representative `PhysProof/Validation/HeadlineScopeLedger.lean` entries (plus the new Phase C headline entry if promoted, e.g., explicitly noting model boundaries such as finite-dimensional Hilbert spaces, discrete lattice/register models, or asymptotic vs. sub-cosmic parameter regimes).
   - Update `physproof-live/scripts/extract_physproof.py` (if it serializes `headline_scope` fields) so `not_verified` flows cleanly into dossier metadata without adding `+0 B` to `public/app.js` or `public/app.css`.

2. **Parametric Family Witness Metatheory & Anti-Vacuity Audit Upgrade (`StatementFidelity.lean` + `physproof-lean`):**
   - In `PhysProof/Foundations/Metatheory/StatementFidelity.lean`, extend single-point `HasWitness` (`∃ x : α, P x`) with clean-room parametric family witness combinators (`CC0-1.0`, `assert_pure_kernel`, `0` `sorry`):
     - `HasParametricWitness {ι : Type*} (Regime : ι → Prop) (α : ι → Type*) (Premise : ∀ i, α i → Prop) : Prop := ∀ i, Regime i → ∃ x : α i, Premise i x`
     - `tail_vacuous_spec_proves_contradiction`: if `∃ i, Regime i ∧ ¬ ∃ x : α i, Premise i x`, then at that regime index `i` both `∀ x, Premise i x → Q i x` and `∀ x, Premise i x → ¬ Q i x` hold simultaneously (demonstrating why single-point `N = 1` witnesses fail to catch asymptotic `∀ N ≥ N₀` vacuity).
     - `parametric_witness_blocks_regime_contradiction`: `HasParametricWitness Regime α Premise` blocks contradictory universal specs at every inhabited regime index `i` (`Regime i`).
     - Concrete `Nat` threshold separation theorem (`N = 0` inhabited while `∀ N ≥ 16` is uninhabited unless `HasParametricWitness (fun N => 16 ≤ N)` holds).
   - Update `physproof-lean` skill docs (`plugins/physproof-lean/skills/lean-audit/SKILL.md` and `theorem-solve/SKILL.md` in `antigravity-sovereign-plugins`, synced via `sync.py`) so `vacuity_hunter` requires **parametric regime witnesses** (`∀ N ≥ N₀, ∃ impl, Premise N impl`) and audits **quantifier nesting** (`∃ N₀, ∀ V` vs. `∀ V, ∃ N₀`) on asymptotic specs.

3. **Fail-Closed `CC-BY-4.0` / `arXiv-anc` Provenance Rule in `physproof-forge/guards/spdx_audit.py`:**
   - Without touching `guards/blind_review.py`, add a fail-closed source-check rule + unit test in `physproof-forge/guards/spdx_audit.py` and `tests/` rejecting `CC-BY-4.0` code headers or `cell_probe_membership_cslib_frontier` / verbatim `CslibFrontier.Computability.CellProbe` imports inside clean-room `CC0-1.0`/`MIT` codebases, and verify `python -m unittest` + `python guards/guard_mutation.py` pass `100%` (`66/66+` mutants killed).

---

### Phase B — Stratum 0 Pure-`CIC_0` (`import Init`) Cell-Probe Wasm Micro-Kernel (`< 50 KiB` gz, `< 30 ms`)

1. **Author Clean-Room `PhysProof/Foundations/Complexity/CellProbeCleanRoom0.lean` (`CC0-1.0`):**
   - Import **only** `PhysProof.Util.ZeroAxiomKit` (which imports only `Init` — strictly `0` Mathlib imports, `0` `BitVec`, `0` `Quot`, `0` `opaque`, `0` `Fin`/`Int` `==` `BEq` instances that pull `instLinearOrderPackage`, using `ZeroAxiomKit.finEq` / `Nat.beq` so unsuppressable `@[env_linter] tierZeroHygiene` passes with `0` errors!).
   - Formulate a self-contained, total, structurally recursive finite cell-probe model over `Mem0 (S V : Nat) := Fin S → Fin V`:
     1. **Mutable vs. Read-Once Clean-State Reduction:** Define a finite depth-`L` probe/write decision tree `MutProbeTree (S V Ans : Type)` (or `Fin`-indexed `DecisionTree0 S V`) that may both read and overwrite memory cells during a lookup, alongside a pure read-only decision tree `ReadOnlyTree0 S V` of depth `≤ L`. Define a total structurally recursive clean-state compiler `compileReadOnly0` tracking a finite association list ` List (Fin S × Fin V)` of cells written earlier along the current branch, and prove **`compileReadOnly0_sound`** (`∀ m, evalReadOnly0 (compileReadOnly0 L [] t) m = evalMutAnswer0 L t m`) and **`compileReadOnly0_depth_le`** (`depth0 (compileReadOnly0 L cache t) ≤ L`). *(This captures the clean-room finitary mathematical essence of why write-capable `≤ d`-probe lookups on clean states collapse to read-only `≤ d`-probe decision trees, valid for ALL finite `S, V, L` with zero asymptotic slack!)*
     2. **Finitary `d = 1` Deterministic Cell-Probe Collision & Write-Amplification Lower Bound:** Prove a constructive, zero-axiom finitary theorem showing that when universe size exceeds cell- times value-capacity (or across distinct single-key / pair states distinguished by `1`-probe membership queries over `S` cells of `V`-ary words), no fixed `1`-probe read-only scheme can separate more boolean membership indicator functions than `(S * V)` / finite tree count allows—forcing an adversary-selected insertion to mutate queried memory cells (`cellChanges0 ≥ 1` per forced epoch, scaling across `k` disjoint adversary epochs). Include a concrete executable `rfl` / kernel-reducible non-vacuity witness!
   - Register `PhysProof.Foundations.Complexity.CellProbeCleanRoom0` alphabetically in `PhysProof/All.lean`, tag/verify its headline theorem(s) under `verify_all_phys_tier_zero_axiom` / `assert_zero_axioms` in `PhysProof/Validation/RootGates.lean`, and verify via `physproof-colab build`.

2. **Export & Dual-Kernel Verify in `physproof-live` (`nanoda_lib 0.4.33` Wasm32):**
   - Export the new Stratum 0 `CIC_0` closure (`cell_probe_cic0` or similar canonical key) with `lean4export 3.1.0` (`.ndjson.gz`), pin its `type_cone` with `physproof-forge/guards/ndjson_pin.py`, and verify in `physproof-live` (`crates/physproof-kernel` / `wasm_verify_gate.mjs`) that:
     - `ok == true`, `zero_axioms == true` (`0` axioms, `0` `quots`, `0` `opaques`), `wasm_profile == "mobile_instant"`;
     - Compressed size **`< 50 KiB` gz** (`<< 250 KiB` K1 ceiling) and Wasm32 verification latency **`< 30 ms`**;
     - Re-stamp `TRUST.md` Tier-B inventory pins (`--stamp-trust`) and update closure counts cleanly if exported to `public/data/proofs.json` (`Gate 15 --self-test` `100%` green).

---

### Phase C — `CC0-1.0` Layer-6 Space-Bounded Landauer, Entropy-Reservoir & Cosmic-Headroom Bridges

1. **Author Clean-Room `PhysProof/Foundations/InformationThermodynamics/SpaceBoundedCellProbeThermo.lean` (`CC0-1.0`, Stratum 1 `assert_pure_kernel`):**
   - Connect finite cell-probe memory traces to `PhysProof`'s existing verified modules (`LandauerErasure.lean`, `LandauerSiliconBridge.lean`, `ReversibleComputation.lean`, `Wheeler/Reversibility.lean`, `Wheeler/InformationReduction.lean`, `QuantumCrypto/TwoUniversalHash.lean`, `QuantumCrypto/ClassicalLHL.lean`, and `Complexity/PhysicalSearchBudget.lean`), explicitly honoring all Disconfirmation Skeptic anti-conflation catches from `DR-20261215-97B8`:
     1. **Bridge C1 — Word-Mutation to Bit-Toggle & Local Lane-Reset Telescoping (`LandauerSiliconBridge`):**
        - Define `wordChanges` (count of indices `i : Fin S` where `m i ≠ m' i` over `Fin S → BitVec 64` or `BitReg w`), cumulative `traceWordChanges`, `traceBitToggles`, and `traceBitErasures` (`1 → 0` transitions).
        - Prove `wordChanges_le_bitToggles` (every mutated word flips `≥ 1` bit, establishing an unconditional CMOS `1/2 C V^2` capacitive switching floor) and the multi-step popcount telescoping inequality:
          `traceWordChanges ≤ traceBitToggles ∧ traceBitToggles ≤ 2 * traceBitErasures + S * w`
          coupled to `LandauerSiliconBridge.register_landauer_erasure_bound` for gate-local lane-reset architectures (plus a negative/separation witness showing a reversible word swap `U` has `wordChanges = 2` while global Shannon entropy drop `H (evolve U d) - H d = 0` in `LandauerErasure`, proving why naive `wordChanges * k_B T ln 2` is false without either local lane resets or space saturation!).
     2. **Bridge C2 — Space-Capped Online Reeb–Wolf Landauer Floor (Blocking Bennett History Deferral):**
        - Contrast `ReversibleComputation.bennett_reversibility` (unbounded `State : Type`) with a finite `S * w`-bit memory (`Fintype.card (Fin (S * w) → Bool) = 2 ^ (S * w)` via `Wheeler.info_computation_card`): prove via `Wheeler.finite_reversible_trichotomy` and `LandauerErasure.reeb_wolf_identity` that for any prior distribution `p_hist` over online operation histories mapped deterministically into an `S * w`-bit memory without external garbage storage, whenever `H p_hist > (S * w : ℝ) * Real.log 2`, the map cannot be injective and thermal bath dissipation satisfies:
          `bathHeat ≥ (H p_hist - (S * w : ℝ) * Real.log 2) / β > 0`.
     3. **Bridge C3 — Public-Seed Collapse, 2-Sample `wcMac61` Seed Recovery & Private Entropy Reservoir:**
        - Prove that any seeded family `P : Seed → DetScheme` evaluated at a fixed public or adversary-reconstructed seed `k₀` satisfies every deterministic lower bound pointwise (`P k₀`), connect `TwoUniversalHash.wcMac61_two_message_key_reuse_unique_key` (2 raw bucket/tag observations on distinct keys `m₁ ≠ m₂` uniquely expose `k ∈ KeyPair61`), and pair private oblivious collision bounds (`IsTwoUniversal`) with `ClassicalLHL.classical_leftover_hash_lemma` (seed extraction from imperfect physical min-entropy sources) and `LandauerSiliconBridge.register_landauer_zeroize_exact_bound` (post-epoch seed scrubbing cost).
     4. **Bridge C4 — Wheeler–Lloyd Cosmic Headroom Ceiling (`Φ < 399`) & RV64 (`w = 64`, `Φ < 6`) Placement:**
        - Define `keyHeadroom (N w : ℕ) : ℝ := min (Real.logb 2 N) (w - Real.logb 2 N) / Real.logb 2 w` cleanly in `CC0-1.0`.
        - Prove from `PhysicalSearchBudget.two_pow_crossover_universe` (`10^120 < 2^399`) that for every `N < 2 ^ 399` and `w ≥ 2`, `keyHeadroom N w < 399` (strictly below `2^32`), and for fixed RV64 word width `w = 64` and all `N ≥ 1`, `keyHeadroom N 64 ≤ 16 / 3` (`< 6`).
   - Register `PhysProof.Foundations.InformationThermodynamics.SpaceBoundedCellProbeThermo` alphabetically in `PhysProof/All.lean`, add non-trivial premise witnesses / `assert_no_sorry` / `assert_pure_kernel` checks (and a `HeadlineScopeLedger.lean` entry with an explicit `(not_verified := ...)` clause from Phase A!), and verify via `physproof-colab build`.

---

### Final Multi-Repo Verification, Blind 3-Mode `/lean-audit` & Live Deployment Gate

1. **Deterministic & Adversarial Verification:**
   - Run `python <physproof-live>/scripts/check_lean_hygiene.py --physproof-dir <PhysProof> --vendor-audit` (`0` violations).
   - Run full `physproof-colab build` on `PhysProof` (`0` errors, all `9` root linters in `RootGates.lean` green, `verify_all_phys_tier_zero_axiom` green, `HeadlineScopeLedger.lean` green).
   - Run blind 3-mode `/lean-audit` (`vacuity_hunter`, `warrant_fidelity_auditor`, `axiom_and_def_surface_auditor` via `lean-epistemic-auditor`) on both `CellProbeCleanRoom0.lean` and `SpaceBoundedCellProbeThermo.lean` — resolve any finding before sign-off.
   - Run `python -m unittest` and `python guards/guard_mutation.py` in `physproof-forge` (`100%` pass, `0` diff on `guards/blind_review.py`).
   - Run `npm run verify` in `physproof-live` (`app.js <= 131,800 B`, `app.css` `+0 B`, `Gate 15 --self-test` PASS, `privacy_scan.py` `0` findings).
2. **Changelog, Git Push, Corpus/Observatory Sync & Live Check:**
   - Update `CHANGELOG.md` (`## [Unreleased]`) and re-stamp `TRUST.md` Tier-B pins where counts changed across touched repositories (`PhysProof`, `physproof-forge`, `physproof-live`, `antigravity-sovereign-plugins`).
   - Commit and push cleanly with `mischa-thisness` noreply attribution (`0` PII), deploy `physproof-live` (`npm run deploy`) if `physproof-live` assets/closures changed, and verify live `https://physproof.thisness.us/` over HTTP (`200 OK`, updated closure/trust parity).
```
