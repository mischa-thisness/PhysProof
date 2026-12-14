# Implementation Plan & Goal: Tier-0 Pure-CIC (`CIC_0`) Zero-Axiom Stack ("Bit from Electron -> It from Bit")

> **Governing Ruling:** Executive Council [`CNL-20261214-7FEF`](../council/CNL-20261214-7FEF_tier0_zero_axiom_stack.md) (`APPROVE_WITH_GATES` · `94%` Confidence · `7/7` Unanimous · `hybrid` Door · Revisit `2027-01-10`)
> **Scope:** `PhysProof` (L6) · `physproof-system` (L0–L4) · `physproof-forge` (L6.5) · `physproof-live` (L5/L7)

---

## 1. Mission Goal ("Standing North Star")

Establish a mathematically airtight **Tier-0 Pure-CIC (`CIC_0`)** foundation across the 4-repo PhysProof stack where every Tier-0 proof closure satisfies:
$$\texttt{ok} \land \texttt{target\_found} \land \texttt{target\_is\_proof} \land (\texttt{axioms} = \varnothing) \land (\texttt{quots} = 0) \land (\texttt{opaques} = 0)$$
(`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`), anchored exclusively on **two explicit, empirically falsifiable physical contracts**:
1. **Bottom Physical Contract ("Bit from Electron" — `PhysProofSoC.Cmos0` / `SOC-014`):** Terminal-relative CMOS MOSFET millivolt static discipline ($0 \le V_{OL} < V_{IL} < V_{IH} < V_{OH} \le V_{DD}$, weak-rail drop $V_{DD} - V_{tn} < V_{OH}$, positive noise margins $NM_L, NM_H > 0$) refined through a 4-valued contention/metastability switch lattice (`{Low0, High1, MetaX, ShortConflict}`) to restoring gates (`INV`, `NAND2`, `NOR2`, `MUX2`), dual-phase master-slave `DFF`s, and `Fin n`-indexed hardware security/Landauer slices (`SOC-001`, `SOC-002`, `SOC-009`, `SOC-004`).
2. **Top Physical Contract ("It from Bit" — `EmpiricalKernel0` + `MicroKernel`):** Inhabited, SHA-256-pinned raw experimental datasets and typed `CalibrationContract` hypotheses (zero global measurement `axiom`s; zero `False`-explosion under $5\sigma$ inter-experiment tensions), paired one-way with Tier-1 `EmpiricalBridge.lean` proofs of `DataParity` (`rfl`) and `TheoryEnclosure` ($\text{theoreticalBound} \subseteq \text{thBox.toSetR}$).

> [!IMPORTANT]
> **Hard Architectural Guardrail:** All 33 existing `BitVec`/`String`/`omega` `.ndjson.gz` closures in `physproof-system` (`322` theorems) and all ~90 Mathlib continuum `Omnibus` files (`ℝ`, $L^2$, QFT) remain untouched in **Tier-1 `kernel_pure`** (`{propext, Classical.choice, Quot.sound}`), connected via one-way refinement and enclosure bridges.

---

## 2. Staged Execution Plan & Verification Gates

### Stage 0 — 4-Repo `CIC_0` Verifier, Pinning & Linter Hardening (Days 1–2 · Hard Gate `G0`)
1. **`physproof-live` (`crates/physproof-kernel/src/lib.rs` & Observatory UI):**
   - Fix `lib.rs:185-186` parse-error path so `parse_export_file` failure returns `standard_axioms_only: false, zero_axioms: false` (fail-closed).
   - Compute target-cone `VerifyReport.zero_axioms = ok && target_found && target_is_proof && axioms.is_empty() && quots == 0 && opaques == 0`.
   - Add **5 negative Rust regression tests** (corrupt NDJSON parse error, `Declar::Definition` non-proof target, `Quot.lift`-only closure, `String.Internal.append` opaque closure, and `propext`-bearing closure) + verify all `9` existing zero-axiom live closures pass `zero_axioms == true`.
   - Rebuild `public/kernel.wasm`; add `wasm_profile` (`"mobile_instant"` `<= 250 ms` / `<= 64 MiB` vs `"desktop_heavy_audit"` opt-in modal for `> 64 MiB` WHNF closures) and render the **`TIER-0 · ZERO AXIOMS (PURE CIC)`** badge.
2. **`physproof-forge` & `physproof-system`:**
   - Add `--tier zero_axiom` (`allowed_axioms = frozenset()`, `max_quots = 0`, `max_opaques = 0`, `require_target_is_proof = True`) to `physproof-forge/guards/ndjson_pin.py`, `physproof-system/scripts/ndjson_signature_gate.py`, and `physproof-system/scripts/export_proofs.py`.
3. **`PhysProof`:**
   - Extend `PhysProof.Tag.Tier` (`PhysProof/Util/PhysTagAttribute.lean`) to `.zeroAxiom | .kernelPure | .frontier` and add `verify_all_phys_tier_zero_axiom` in `RootGates.lean`.
   - Add transitive DAG-cone `assert_zero_axioms` in `PhysProof/Util/AssertPureKernel.lean` (rejecting `.axiomInfo`, `.quotInfo`, and `.opaqueInfo`).
   - Create `PhysProof/Util/ZeroAxiomKit.lean` (`<= 200` LOC `import Init` structural `Nat`/`Int`/`Fin`/`Bool` equality & ring helpers).
   - Register `@[env_linter]` `tierZeroHygiene` in `PhysProof/Linter.lean` + `RootGates.lean` to flag `Fin`/`Int` `BEq.beq` (`==`) and overlapping multi-column `match` wildcards inside `@[phys_tier zero_axiom]` declarations with line-exact fix hints.

### Stage 1 — 18-Closure Flagship `CIC_0` Pilot Sweep (Days 3–5 · Hard Gate `G1` by `2026-12-18`)
Upgrade all `9` eligible live `PhysProof` exports to join the `9` already-`CIC_0` closures (**`18/18` live `CIC_0` closures**):
1. **`DuffingCert.duffing_cert_tree_ok` (`592` cells):** Replace `simp [checkCertTree, Bool.and_eq_true, and_assoc]` at `PhysProof/Targets/NeuralControl/KernelReplay/CertTree.lean:146,153` with constructive `Bool` case splits (`522 -> ~511` decls, `CIC_0`, `wasm_profile: "desktop_heavy_audit"`).
2. **`MicroKernel.hensen2015_e4_certificate` (Nobel-era Delft Bell `E4`):** Sever the exact **`18`-lemma `Init` cut-set** (`11` `Nat` + `7` `Int` lemmas) in `PhysProof/Validation/RawData/MicroKernel.lean` using `ZeroAxiomKit`, pruning `242` `Init` + `propext` nodes (`928 -> ~710` decls, `-22%` size) with **byte-identical `kernel_statement_and_type_cone_sha256`**.
3. **`Symplectic.KernelClosures` (`6` symbolic conservation/blowup closures):** Replace `grind` and `omega` in `PhysProof/Physics/Classical/Symplectic/KernelClosures.lean:35-173` with `ZeroAxiomKit` `Int` polynomial identities (`1,474–2,717 -> <250` decls each, `15x–30x` shrinkage, `CIC_0`).
4. **`TheoryCerts.Mvw2Pilot`:** Replace `su3Rep == 3` (`Int` `BEq.beq`) at `PhysProof/Targets/TheoryCerts/Contract.lean:52` with structural `Int` equality (`CIC_0`).
5. **Gate `G1` Sign-Off:** Offload full build & hygiene check to Google Colab High-RAM via `physproof-colab`, export NDJSON closures, verify `18/18` pass `CIC_0` in `nanoda_lib 0.4.33` (`17/17` `mobile_instant` closures `<= 250 ms` & `<= 64 MiB`), and run blind 3-mode `/lean-audit`.

### Stage 2 — Option-C `PhysProofSoC.Cmos0` & 6 Hardware Mutants (Week 2 · Hard Gate `G2`)
1. **`physproof-system/silicon/PhysProofSoC/Cmos0.lean` (`import Init`, `CIC_0`):**
   - **`L0` Static-Discipline MOSFET Physics:** `ProcessCornerSpec` (`0 <= V_OL < V_IL < V_IH < V_OH <= V_DD`, `NM_L, NM_H > 0`, SKY130 witness), terminal-relative threshold conduction (`V_DD - V_tn < V_OH` so swapped NMOS pull-up fails restoration!), finite fanout resistive-divider bounds, and zero DC shoot-through.
   - **`L0.5` `SwitchLattice4` (`{Low0, High1, MetaX, ShortConflict}`):** Monotone series/parallel switch evaluation + soundness theorem linking `L0.5` states back to `L0` millivolt bands.
   - **`L1` Restoring Gates & Clocked Storage:** Complementary CMOS `INV`, `NAND2`, `NOR2`, `MUX2` noise-restoration theorems + dual-phase master-slave `DFF` with explicit integer `t_setup` / `t_hold` phase discipline and nodal capacitance toggle counter.
   - **`L2` `Fin n`-Indexed `RtlCore0` Lowering:** Structural transistor-level lowering of 64-bit **`SOC-001` (`pp_vault_gate`)** and **`SOC-002` (`pp_pmp_lock_byte`)**.
2. **`CmosMutants0.lean` (`6/6` Mandatory Killed Hardware Mutants):**
   - `MutantC1_SwappedRailDrop` (NMOS pull-up / PMOS pull-down fails `V_OH` via `V_DD - V_tn < V_OH`)
   - `MutantC2_MissingPullUpHighZ` (floating node evaluates to `MetaX`, not `High1`)
   - `MutantC3_CrowbarShort` (simultaneous pull-up + pull-down yields `ShortConflict`)
   - `MutantC4_CollapsedNoiseMargin` (`V_OH < V_IH` rejected by `ProcessCornerSpec`)
   - `MutantC5_MetastableInputForgery` (input in `(V_IL, V_IH)` cannot be proved to output deterministic `0`/`1`)
   - `MutantC6_DffSetupHoldOrOverlapRace` (phase overlap or setup violation propagates `MetaX`)
3. **`CmosBridge.lean` (Tier-1 `kernel_pure`):** One-way observational equivalence between `RtlCore0` (`Fin n -> Bool`) and `PhysProofSoC.RtlIr.evalExpr` (`String -> BitVec 128`).
4. **Gate `G2` & Kill Criterion `K1` Check:** Must verify at `CIC_0` within `<= 1,000` decls, `<= 250 KiB` `.ndjson.gz`, and `<= 300 ms` / `<= 64 MiB` 1T `kernel.wasm` + blind 3-mode `/lean-audit`.

### Stage 3 — Explosion-Proof `EmpiricalKernel0` & `TheoryEnclosure` Bridge (Week 3)
1. **`PhysProof/Validation/ZeroAxiom/EmpiricalKernel0.lean` (`import Init`, `CIC_0`):**
   - Typed `EmpiricalRecord` (SHA-256 dataset/DOI provenance, exact integer cross-multiplied `[loNum, hiNum] / den` brackets) + **inhabited** `CalibrationContract` witnesses (guarded by `vacuousDecl` + `0F5X` witness checks).
   - Enroll Hensen 2015 Bell `E4` + **`>= 20` flagship `Omnibus` benchmarks** (exact SI / CODATA / rational-bounded particle, condensed-matter, and metrology tests).
   - Prove **`>= 2` constructive $5\sigma$ inter-experiment tension certificates** (e.g., Planck CMB vs. SH0ES Cepheid $H_0$; electronic vs. muonic-hydrogen proton radius): `DisjointQ expA expB = true -> ¬ ExistsCommonValueQ expA expB` in `CIC_0` with **zero `False` explosion**.
2. **`PhysProof/Validation/ZeroAxiom/EmpiricalBridge.lean` (Tier-1 `kernel_pure`, `0` edits to existing `Omnibus` files):**
   - For every enrolled test, prove `DataParity` (`rfl` against the `Omnibus` `Measurement`) + **`TheoryEnclosure` (`pred.theoreticalBound ⊆ thBox.toSetR`)** + `SoundnessLift` to `Measurement.consistentWith`.
   - **Evaluate Dissent Trigger `D1`** after the first 10 bridges (`<= 5` LOC/test unlocks batch enrollment of ~180+ algebraic/rational `Omnibus` tests; `> 25` LOC/test caps Stage 3 at 20 flagships).

### Stage 4 — Thermodynamic Coupling, `SOC-014` Ledger & Live Spine Publication (Week 4)
1. Extend `Cmos0` + `CmosBridge` to **`SOC-009` (`pp_custom0_dec` zeroize strobe)** and **`SOC-004` (`LandauerTile` bit-slice)**, proving `bitErasures * E_Landauer <= E_cmos_switching` whenever `2 * E_Landauer <= C_unit * V_DD^2`.
2. Register **`SOC-014`** in `PhysProofSoC/SiliconScopeLedger.lean` (`v01Ledger.length = 14`), keeping `SOC-007` (Yosys SAT) and `SOC-008` (SPICE PDEs, RC delay, lithography, EM/DPA = `physicalTcb`) explicitly separated.
3. Pass `check_lean_hygiene.py --vendor-audit` (`0` violations), update `TRUST.md` and `CHANGELOG.md` across all 4 repos, sync R2 proof closures, and publish the interactive **"Electron -> Gate -> RTL -> Kernel -> Lab" (`CIC_0`)** verification chain on `https://physproof.thisness.us/#verify`.

---

## 3. Stage 0 + Stage 1 (`Gate G1`) Execution Specification

Execute **Stage 0 (`CIC_0` Verifier & Linter Hardening) + Stage 1 (`18/18` Live `CIC_0` Closures)** end-to-end against Google Colab High-RAM and `nanoda_lib 0.4.33` Wasm:

```text
/goal Execute Stage 0 (Gate G0) and Stage 1 (Gate G1) of Executive Council Ruling CNL-20261214-7FEF across PhysProof, physproof-forge, physproof-system, and physproof-live: (1) harden physproof-kernel/src/lib.rs (fail-closed parse error + target-cone zero_axioms = ok && target_found && target_is_proof && axioms.is_empty() && quots == 0 && opaques == 0 + 5 negative Rust tests + mobile_instant vs desktop_heavy_audit Wasm profiles), ndjson_pin.py, assert_zero_axioms, @[phys_tier zero_axiom], ZeroAxiomKit.lean (<=200 LOC), and @[env_linter] tierZeroHygiene (banning Fin/Int == and overlapping multi-column match); (2) strip all residual axioms/quots/opaques from DuffingCert.duffing_cert_tree_ok, MicroKernel.hensen2015_e4_certificate (18-lemma Init cut-set, preserving statement-cone SHA-256), all 6 symbolic Symplectic.KernelClosures theorems, and TheoryCerts.Mvw2Pilot; (3) verify clean Colab build via physproof-colab, 0 check_lean_hygiene.py violations, 18/18 live closures passing CIC_0 in nanoda_lib 0.4.33 Wasm (17/17 mobile_instant <=250 ms & <=64 MiB), and blind 3-mode /lean-audit sign-off.
```
