# P6 · Gravity, Cosmology, Holography & Emergent Spacetime (`gravity-holography`)

**Scope:** Growth of the blue-shift factor at the Cauchy horizon of a Kerr black hole (which decides no form of strong cosmic censorship), Lorentzian Cauchy splitting, exact quantum cyclic-universe periodicity & Boltzmann-brain bounds, HaPPY perfect-tensor holographic quantum error correction, holographic entropy cones (Ryu–Takayanagi submodularity & MMI), causal-set Benincasa–Dowker action, and pregeometry frontiers.

- **Project #3 Pillar:** `P6 · gravity-holography`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Kerr Cauchy-Horizon Instability, Cyclic Cosmology & HaPPY QEC Foundation
- **Tags:** `PP-0022`, `PP-0023`, `PP-0024`, `PP-0025`, `PP-0026`, `PP-0227`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`, `P2.1`
- **Done criteria:** Pure-kernel quantum cyclic-universe periodicity & irrational non-return (`PP-0022`–`PP-0023`), $S_{\mathrm{QB}}$ entropy periodicity & Boltzmann-brain window bounds (`PP-0024`–`PP-0026`), Kerr Cauchy-horizon blue-shift instability (`PP-0227`), and `HaPPYPerfectTensor` / `QuantumRecurrence` foundations compiled cleanly.

## 2. [x] HaPPY Tensor <-> Holographic Entropy Cone & de Sitter Crossed-Product Bridge
- **Tags:** `PP-0227`, `PP-0022`, `PP-0023`, `PP-0024`, `PP-0025`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P6.1`, `P1.3`
- **Done criteria:** Shipped `PhysProof/Targets/HolographicEntropyCone.lean` (`8de572f7`, `cut_monogamyMI` + `HaPPYCode` cone membership) alongside `CrossedProductEntropyBridge.lean`, passing `RootGates` + blind 3-mode `/lean-audit`.

## 3. [x] Cyclic Cosmology & Benincasa-Dowker Bridges
- **Tags:** `PP-0227`, `PP-0124`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P6.1`, `P9.3`
- **Done criteria:** Shipped cosmology/causet/Kerr bridges under `PriorRegime` with locked citations and zero custom axioms. `CosmologyComplexityEmpiricalLadderTest.lean` (`8de572f7`) was later removed: it compared theorems with unrelated numbers, so those modules are `E0`.
