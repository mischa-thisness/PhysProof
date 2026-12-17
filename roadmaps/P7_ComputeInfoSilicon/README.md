# P7 · Computability, Information Thermodynamics & Proof-to-Silicon Bridges (`compute-info-silicon`)

**Scope:** The core $\mathcal{P} \cap \mathcal{C} \cap \mathcal{I}$ nexus coupling `PhysProof` directly to `PhysProofISA` and `PhysProofSoC` (`physproof-system` `SOC-001`–`SOC-014`): whole-register 64-bit Reeb–Wolf Landauer heat bounds (`PP-0027`, `PP-0134`), Shannon perfect-secrecy & $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC bridges (`PP-0028`, `PP-0135`–`PP-0136`), Radó Busy Beaver vs. 4-phase RV64 RTL recurrence horizons (`PP-0029`, `PP-0131`–`PP-0133`, `PP-0137`–`PP-0138`), pure-`CIC_0` `CellProbeCleanRoom0` (`PP-0210`) & space-bounded cell-probe thermodynamics (`PP-0211`), logspace derandomization (`PP-0191`), random $k$-SAT thresholds (`PP-0194`, `PP-0222`), and Courtade–Kumar (`PP-0197`).

- **Project #3 Pillar:** `P7 · compute-info-silicon`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Landauer Silicon, Shannon ITS Crypto, Busy Beaver RTL & Pure-CIC_0 Cell-Probe Foundation
- **Tags:** `PP-0015`, `PP-0016`, `PP-0017`, `PP-0027`, `PP-0028`, `PP-0029`, `PP-0131`, `PP-0132`, `PP-0133`, `PP-0134`, `PP-0135`, `PP-0136`, `PP-0137`, `PP-0138`, `PP-0191`, `PP-0192`, `PP-0194`, `PP-0195`, `PP-0196`, `PP-0197`, `PP-0210`, `PP-0211`, `PP-0222`, `SOC-001`, `SOC-002`, `SOC-003`, `SOC-004`, `SOC-005`, `SOC-006`, `SOC-009`, `SOC-010`, `SOC-011`, `SOC-012`, `SOC-013`, `SOC-014`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* (none)
- **Done criteria:** All three cross-layer proof-to-silicon bridges (`PP-0027`–`PP-0029`), zero `native_decide` across `ItFromBit/GapCorrectness*` (`24 -> 0`), pure-`CIC_0` `CellProbeCleanRoom0` (`PP-0210`), `SpaceBoundedCellProbeThermo` (`PP-0211`), and `physproof-system` `v0.8.0` `Cmos0`/`SOC-014` closures verified with zero forbidden escape hatches.

## 2. [ ] Phase 4 Silicon `pp_ct_mul_ctrl` SocCore Wiring & Stage-3 CEGIS ROM Splice
- **Tags:** `PP-0028`, `PP-0136`, `SOC-003`, `SOC-011`, `SOC-012`, `SOC-013`, `SOC-014`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P7.1`, `P3.2`
- **Done criteria:** In lockstep with `physproof-system#6/#7/#13-#19`, wire `pp_ct_mul_ctrl` (`SOC-012`) into `SocCore`, splice CEGIS `wc_mac_block_p61`/`p61_mul` into the Stage-3 ROM with `LeafFuncSysCtEquiv`, advance `PhysProof`'s Lake pin from `v0.6.0` to `v0.8.0+`, and verify all three Layer-6 silicon bridges (`PP-0027`–`PP-0029`) + `nanoda_lib` Wasm closures stay green.

## 3. [ ] Tier-0 Pure-CIC_0 Landauer/Crypto Wasm Closures & arXiv:2612.15100 Phase D IPC Bridge
- **Tags:** `PP-0027`, `PP-0028`, `PP-0210`, `PP-0211`, `SOC-004`, `SOC-014`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P7.1`, `P7.2`
- **Done criteria:** Expand Stratum-0 pure-`CIC_0` (`0`-axiom, zero-`Classical.choice`) finitary Landauer & ITS-crypto Wasm closures verifiable in browser `nanoda_lib`, and wire `arXiv:2612.15100` Phase D dynamic-dictionary cell-probe bounds across the RV64 IPC boundary into `physproof-system` (`PhysProof#35`).

## 4. [ ] Wasserstein-Landauer Excess Dissipation & Wheeler/ProbBridge Consolidation
- **Tags:** `PP-0027`, `PP-0134`, `PP-0182`, `PP-0197`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P7.1`, `P1.1`
- **Done criteria:** Land `Foundations/InformationThermodynamics/WassersteinLandauerBridge.lean` ($\Delta W_{\text{excess}} \ge W_2(p_0, p_\tau)^2 / (\mu \tau)$ linked to `BrenierStabilityBridge`), add `Foundations/InformationTheory/ProbBridge.lean` (`FinDist α ≃ ProbDistribution α`), consolidate `PhysProof/Wheeler/*` into `Foundations/ItFromBit/WheelerCatalogue.lean`, and promote `LandauerSiliconBridge` & `SourceCodingItsCryptoBridge` to dual `B3 Silicon + E3 Lab`.
