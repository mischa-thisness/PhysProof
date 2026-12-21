# P7 · Computability, Information Thermodynamics & Proof-to-Silicon Bridges (`compute-info-silicon`)

**Scope:** The core $\mathcal{P} \cap \mathcal{C} \cap \mathcal{I}$ nexus coupling `PhysProof` directly to `PhysProofISA` and `PhysProofSoC` (`physproof-system` `SOC-001`–`SOC-014`): whole-register 64-bit Reeb–Wolf Landauer heat bounds (`PP-0027`, `PP-0134`), Shannon perfect-secrecy & $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC bridges (`PP-0028`, `PP-0135`–`PP-0136`), Radó Busy Beaver vs. 4-phase RV64 RTL recurrence horizons (`PP-0029`, `PP-0131`–`PP-0133`, `PP-0137`–`PP-0138`), pure-`CIC_0` `CellProbeCleanRoom0` (`PP-0210`) & space-bounded cell-probe thermodynamics (`PP-0211`), logspace derandomization (`PP-0191`), random $k$-SAT thresholds (`PP-0194`, `PP-0222`), and Courtade–Kumar (`PP-0197`).

- **Project #3 Pillar:** `P7 · compute-info-silicon`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Landauer Silicon, Shannon ITS Crypto, Busy Beaver RTL & Pure-CIC_0 Cell-Probe Foundation
- **Tags:** `PP-0015`, `PP-0016`, `PP-0017`, `PP-0027`, `PP-0028`, `PP-0029`, `PP-0131`, `PP-0132`, `PP-0133`, `PP-0134`, `PP-0135`, `PP-0136`, `PP-0137`, `PP-0138`, `PP-0191`, `PP-0192`, `PP-0194`, `PP-0195`, `PP-0196`, `PP-0197`, `PP-0210`, `PP-0211`, `PP-0222`, `SOC-001`, `SOC-002`, `SOC-003`, `SOC-004`, `SOC-005`, `SOC-006`, `SOC-009`, `SOC-010`, `SOC-011`, `SOC-012`, `SOC-013`, `SOC-014`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* (none)
- **Done criteria:** All three cross-layer proof-to-silicon bridges (`PP-0027`–`PP-0029`), zero `native_decide` across `ItFromBit/GapCorrectness*` (`24 -> 0`), pure-`CIC_0` `CellProbeCleanRoom0` (`PP-0210`), `SpaceBoundedCellProbeThermo` (`PP-0211`), and `physproof-system` `v0.8.0` `Cmos0`/`SOC-014` closures verified with zero forbidden escape hatches.

## 2. [x] Phase 4 Silicon `pp_ct_mul_ctrl` SocCore Wiring, Stage-3 `P61` CEGIS Splice, `244`-Bit Dual-$P_{61}$ MAC & `noetheron-core-bdag`
- **Tags:** `PP-0028`, `PP-0136`, `SOC-003`, `SOC-011`, `SOC-012`, `SOC-013`, `SOC-014`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P7.1`, `P3.2`
- **Done criteria:** Wired `pp_ct_mul_ctrl` (`SOC-012`) into `SocCore`, spliced CEGIS `wc_mac_block_p61`/`p61_mul` into Stage-3 ROM with `LeafFuncSysCtEquiv`, shipped `244`-bit TRNG-gated dual-$P_{61}$ MAC across ISA/OS/Silicon, retired `8/8` `bv_decide` (`bv_decide_total <= 0`), and landed `2,052`-LOC `#![no_std]` `noetheron-core-bdag` + `noetheron.wasm` (`8.19 KiB`) + `44.5 ms` RV64GC QEMU self-verify (`physproof-system@73a50f6`).

## 3. [ ] RFC 8439 `ChaCha20-Poly1305` CT RV64IM Proofs, Multi-Checker Co-Anchors & `arXiv:2612.15100` Phase D IPC
- **Tags:** `PP-0027`, `PP-0028`, `PP-0210`, `PP-0211`, `SOC-004`, `SOC-014`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P7.1`, `P7.2`
- **Done criteria:** Formalize constant-time CEGIS RFC 8439 `ChaCha20` ARX quarter-round & `Poly1305` $F_{2^{130}-5}$ reduction in `physproof-system/os/PhysProofOS/SuperoptChaChaPoly.lean` (`0` `bv_decide`, closure `#120`), co-anchor in `Ethos 0.3.0`, `Carcara 1.2.0`, `mm0-c -DBARE`, and `noetheron-core-bdag`, and wire `arXiv:2612.15100` Phase D RV64 IPC bounds.

## 4. [x] Wasserstein-Landauer Excess Dissipation, Dual `B3+E4` Landauer & Wheeler/ProbBridge Consolidation
- **Tags:** `PP-0027`, `PP-0134`, `PP-0182`, `PP-0197`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P7.1`, `P1.1`
- **Done criteria:** Shipped `WassersteinLandauerBridge.lean`, `ProbBridge.lean`, `WheelerCatalogue.lean` (retiring `8` `Wheeler/*` micro-files), `CanonicalKPlain.lean`, and dual `B3 + E4` `LandauerRawBridge.lean` (`8de572f7`), passing `RootGates` + blind 3-mode `/lean-audit`.

## 5. [ ] `CNL-20261220-BC75` Ratified P1 (RV64-Only): Lean-Verified RV64IM Stage-0 VCG & Post-Hoc `.pcbm` Validation
- **Tags:** `SOC-014`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P7.2`, `P7.3`
- **Done criteria:** Per `CNL-20261220-BC75` (post-`2027-01-06` revisit), ground the RV64IM Stage-0 VCG in `PhysProofISA.Rv64Isa` + `Stage0LratValidation.lean` and close the Python→`.pcbm` VeriPhy seam with post-hoc RV64IM translation validation while keeping `physproof-forge` untrusted (`kernel_authority == 0`).
