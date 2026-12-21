# Continual Recursive Self-Improvement (`CRSI`), Self-Improvement Memory (`SIM`, `arXiv:2611.18856v2`) & Constitutional `Neon` Model-Floor Enforcement Across the PhysProof Stack

> **As of:** 2026-12-21 · **Scope:** Cross-Stack Architectural Synthesis & Verification Record (`PhysProof` L6 · `physproof-forge` L6.5 · `physproof-system` L1–L4 · `physproof-live` L5/L7 · `physproof-lean` Workflows) · **Kernel Authority:** `0` (`Zone-1` Untrusted Optimizer Memory Only) · **License:** `CC0-1.0`

## Executive Summary

This synthesis documents the clean-room architectural adaptation of Continual Recursive Self-Improvement (`CRSI`) and problem-indexed Self-Improvement Memory (`SIM`, [arXiv:2611.18856v2](https://arxiv.org/abs/2611.18856)) across the PhysProof four-repository verification stack, coupled with mechanical fail-closed enforcement of the **PhysProof Constitutional Model Floor (`>= Gemini Neon`)**.

In formal verification and mathematical physics, naive iterative self-improvement loops fail in three characteristic ways:
1. **Silent capability downgrade:** unvalidated `"inherit"` defaults or low-tier models (`Flash`, `Argon`, `Carbon`, `Hydrogen`, or active `7B` open-weights provers) silently lower mathematical reasoning fidelity and increase vacuity/statement-drift risk.
2. **Episodic amnesia & over-scaffolding:** discarding failed or reverted attempts causes repeated failure loops across sessions, while carrying brittle model-specific adapters across capability upgrades triggers `Table 1`-style over-scaffolding regression.
3. **Evaluation leakage & TCB self-modification:** tuning harnesses against held-out evaluation tasks or permitting optimizer memory to propose edits to kernel guards, linters, or `metal/tcb/*` violates PhysProof's non-negotiable `kernel_authority == 0` trust boundary.

All three failure modes are closed mechanically across the stack with zero external runtime dependencies (`pyproject.toml` `dependencies = []`), `+0 B` Wasm/ROM delta, and `100%` single-guard mutation test kill rates.

---

## 1. Constitutional Model-Floor Policy (`Gate G0-Model`)

Mechanically enforced via [`physproof-forge/guards/model_policy.py`](https://github.com/mischa-thisness/physproof-forge/blob/main/guards/model_policy.py), [`physproof-system/scripts/system_sim_ledger.py`](https://github.com/mischa-thisness/physproof-system/blob/main/scripts/system_sim_ledger.py), all three `physproof-lean` `run_workflow` scripts (`theorem_solve_workflow.py`, `blind_lean_audit_workflow.py`, `forge_blind_review_workflow.py`), and all four repository `AGENTS.md` charters:

| Policy Tier | Allowed Scope | Permitted Models | Enforcement Mechanism |
| :--- | :--- | :--- | :--- |
| **Floor (`>= Neon`)** | `standard` and `corpus_module_swarm` | `Gemini Neon` (`Low`, `Medium`, `High` [default], `XHigh`), `Orchestrator (Neon)` | Default `DEFAULT_PHYSPROOF_MODEL = "Gemini Neon (High)"`; validated before any subagent, swarm, or SIM stage call |
| **Sole Exception** | `corpus_module_swarm` ONLY (`target_module_count >= 50`) | `Gemini Helium` (`High`, `XHigh`, `Medium`, `Low`) alongside `Neon` | Mechanically gated on `run_scope == "corpus_module_swarm"` AND `target_module_count >= 50` (e.g., 1,787+ module corpus dossier & audit swarms) |
| **Hard-Banned (`0` Exceptions)** | Forbidden everywhere | `Argon` (`Gemini 4 Argon`), `Flash` (`flash`, `flash_lite`, `Gemini *-Flash`), `Carbon`, `Hydrogen`, blank/`"inherit"`, active `7B` open-weights provers | Fail-closed `ModelPolicyViolationError` / `ValueError`; `5` dedicated single-guard weakening mutants killed in `guards/guard_mutation.py` |

Legacy `7B` Hugging Face open-weights provers in `physproof-forge/forge/prover_swarm.py` (`MODEL_CANDIDATE_CHAIN`) are quarantined behind `SUB_NEON_OPEN_WEIGHTS_DISABLED = True` (offline historical reference only; active remote execution fails closed unless `>= Gemini Neon`).

---

## 2. Problem-Indexed Self-Improvement Memory (`ForgeSIM` & `SystemSIM`)

### 2.1 Causal Memory Representation (`arXiv:2611.18856v2` §3.2–3.3, Eqs. 2–3)

Both `ForgeSIM` (`physproof-forge/forge/sim_ledger.py`, schema `physproof-forge-sim/v1`) and `SystemSIM` (`physproof-system/scripts/system_sim_ledger.py`, schema `physproof-system-sim/v1`) implement pure-stdlib problem-indexed causal memory `(c_i, [(a_ij, o_ij, p_ij)])` with strictly `kernel_authority == 0`:

1. **Deterministic Root-Cause Consolidation (`aliases`):** `merge_duplicate_root_causes()` normalizes identical `root_cause` descriptions into the earliest `P_i`, recording `aliases[P_later] = P_earlier` without dropping a single attempt record.
2. **Pre-Commit Prediction Lock (`stage_attempt` → `commit_attempt_outcome`):** Every optimizer edit must declare a non-empty `predicted_targets` subset of `X_evolve`, explicit `touched_components`, `table4_category`, and validated `>= Neon` provenance **before** evaluation runs.
3. **`P8` Failure Persistence & Anti-Forgetting Retention (§D.3):** `commit_attempt_outcome` computes `fixed`, `missed`, `unexpected_fixes`, and `source_regressions` (previously passing targets broken by the candidate) and persists every `(a_ij, o_ij, p_ij)` record even when `fixed == []` or `reverted_or_replaced == True`.
4. **TCB Self-Modification Firewall:** `assert_sim_touched_components_allowed()` fails closed (`SimFirewallError`) on any path touching `guards/*`, `TRUST.md`, `Linter.lean`, `RootGates.lean`, `PermanentSorryRegistry.lean`, `metal/tcb/*`, `silicon/PhysProofSoC/Mutants/*`, `.github/*`, `..` traversal, or `guards.rsi_guard.is_immutable_path(...)`.
5. **Disjoint `X_evolve` / `X_heldout` Stratified Split Firewall:** `partition_evolve_heldout()` performs a deterministic SHA-256-seeded stratified 50/50 split (`12 evolve / 12 held_out` on `prover_swarm.py`'s 24 targets: `7 CIC_0 + 5 standard` per side; also wired into `tools/build_dossier_prepackets.py` for `M0` vacuity calibration vs. blind held-out evaluation). Raw held-out target IDs are never written to `sim_ledger.json` (only domain-separated SHA-256 digests are persisted for post-reload leakage checks), and any reference to a held-out ID in `predicted_targets`, `passed_targets`, or `render_sim_for_optimizer` fails closed with `HeldOutLeakageError`.
6. **Untruncated Prompt Rendering + Rule 9 (Frontier Capability Prune Pass):** `render_sim_for_optimizer()` renders the complete untruncated SIM history with Appendix A.2 Rules 1–8 plus **Rule 9**: whenever `carried_from` transitions to a higher capability/thinking tier (e.g., `High -> XHigh` or `Helium -> Neon`) or any `setting_dependent_adapter` accrues `>= 2` zero-fix attempts, it mandates evaluating a prune/simplify candidate to prevent `Table 1`-style over-scaffolding regression.
7. **Zero-PII Enforcement:** Every read, write, stage, commit, and prompt render executes `assert_zero_pii` fail-closed.

---

## 3. Table-4 Modularity, `P5 → P8` Quality Interlock & Cross-Stack Wiring

### 3.1 `physproof-forge` (Layer 6.5)

- **Table-4 4-Column Decoupling (`forge/prover_swarm.py`):**
  - **Col 1 (`reused_directly`):** `PersistentSleanRepl`, statement-pin, forbidden-tactics, and stock-Lean promotion firewalls.
  - **Col 2 (`reused_with_adaptation`):** `Table4BudgetConfig` (`k_round1`, `k_round2`, timeouts, CU/TTL budgets, `max_interlock_rejections = 2`).
  - **Col 3 (`inherited_and_extended`):** `TABLE4_COL3_TIER_RULES` separating pure `CIC_0` (`zero_axiom`) from Mathlib (`standard`) axiom & tactic surfaces.
  - **Col 4 (`setting_dependent_adapter`):** `Table4ModelAdapter` + `extract_lean_candidate_adapter()` isolating model-specific fence/body parsing.
- **Deadlock-Free `P5 → P8` Epistemic Quality Interlock (`check_epistemic_quality_interlock`):** Runs post-`slean` (`rc == 0`) and pre-stock-Lean promotion, flagging dead `have _ :=` discards, `> 15:1` proof-LOC bloat, and `$0` AST anti-fiat patterns (`AF-1` identity-slack and `AF-2` unused `_`-prefixed data binders) for Round-2 repair while strictly bounding rejections to `max_rej = 2` so promotion loops cannot deadlock.
- **Cross-Session Persistence & Class-C Provenance:** `campaigns/overnight_sidecar.py` and `campaigns/purity_overnight_runner.py` load/persist zero-PII `sim_ledger.json` across fresh-context night-shift windows and `25`-episode island resets (preserving `AUTONOMOUS_RSI_DEFAULT_ENABLED == False`), and `guards/pple_receipt.py` attaches optional `sim_ledger_sha256` on Class-C JSON receipts with `+0 B` change to the 96-byte binary `PPLE v1` wire format.
- **Full-Corpus Pre-Packet Gate:** `tools/build_dossier_prepackets.py` gates corpus-wide cone packet runs through `validate_corpus_swarm_model(model, len(all_mods))` (`corpus_module_swarm`, `>= 50` modules) and exposes `build_m0_vacuity_split()` for `M0` stratified calibration vs. blind held-out evaluation.

### 3.2 `physproof-system` (Layers 1–4 & `metal/`)

- **`scripts/system_sim_ledger.py` (`physproof-system-sim/v1`):** Enforces the `Neon` floor in standard scope, indexes Layer 1–4 & `metal/` attempts under canonical root causes `SYS-P1` (`CON_RON_WHNFCORE_FUEL`), `SYS-P2` (`POST_CODEGEN_CT_VIOLATION`), `SYS-P3` (`LP64_CALLEE_SAVED_CLOBBER`), `SYS-P4` (`ZERO_MATHLIB_TACTIC_OR_ESCAPE_LEAK`), `SYS-P5` (`CROSS_ISA_PCBM_IDIOM_TRANSFER`), and `SYS-P6` (`MUTANT_RETENTION_REGRESSION`), and evaluates `evaluate_repair_churn_gate()` (`<= 40%` Gen 2–3 repair churn + `100%` retention across `11` Lean RTL + `6` `CIC_0` CMOS + `6` forged-LRAT/VCG controls = `23/23`).
- **`os/scripts/rv64_cegis_superopt.py --sim-ledger`:** Optional deterministic seed emitter converting the `7` verified constant-time RV64IM crypto/field CEGIS traces into zero-PII `SystemSIM` records without modifying any `.lean` theorem or `.bin` ROM (`+0 B` Wasm delta).

---

## 4. Verification Summary

| Repository / Gate | Command | Result |
| :--- | :--- | :--- |
| `physproof-forge` Unit Tests | `python3 -m unittest discover -s tests -v` | **`386/386` PASS** (`0` failures, `0` skipped) |
| `physproof-forge` Mutation CI | `python3 -m guards.guard_mutation --repo . --workers 4` | **`134/134` KILLED (`100%`)** (`125` baseline + `9` new model-policy & SIM-firewall mutants, `0` survived) |
| `physproof-forge` Gate `G0-SPDX` | `python3 -m guards.spdx_audit --repo . --check-pyproject --check-source` | **PASS** (`dependencies = []`, `0` violations) |
| `physproof-system` Trust Surface | `python3 scripts/check_trust_surface.py` | **PASS** (`0` escape hatches, `0` external `metal/` deps, `+0 B` Wasm delta) |
| `physproof-system` OS Scripts | `python3 -m unittest discover -s os/scripts -p "test_*.py" -v` | **`27/27` PASS** (incl. `test_system_sim_ledger.py`) |
| `PhysProof` Hygiene | `check_lean_hygiene.py --physproof-dir <repo>` | **PASS** (`0` violations) |
| `physproof-lean` Workflows | `python3 -m unittest discover -s plugins/physproof-lean/tests -v` | **`10/10` PASS** (default `Gemini Neon (High)`, fail-closed bans across all 3 workflows) |
