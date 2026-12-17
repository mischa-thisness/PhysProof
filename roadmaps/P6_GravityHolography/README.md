# P6 · Gravity, Cosmology, Holography & Emergent Spacetime (`gravity-holography`)

**Scope:** Kerr Cauchy-horizon blue-shift & Strong Cosmic Censorship instability, Lorentzian Cauchy splitting, exact quantum cyclic-universe periodicity & Boltzmann-brain bounds, HaPPY perfect-tensor holographic quantum error correction, holographic entropy cones (Ryu–Takayanagi submodularity & MMI), causal-set Benincasa–Dowker action, and pregeometry frontiers.

- **Project #3 Pillar:** `P6 · gravity-holography`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Kerr Cauchy-Horizon Instability, Cyclic Cosmology & HaPPY QEC Foundation
- **Tags:** `PP-0022`, `PP-0023`, `PP-0024`, `PP-0025`, `PP-0026`, `PP-0227`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`, `P2.1`
- **Done criteria:** Pure-kernel quantum cyclic-universe periodicity & irrational non-return (`PP-0022`–`PP-0023`), $S_{\mathrm{QB}}$ entropy periodicity & Boltzmann-brain window bounds (`PP-0024`–`PP-0026`), Kerr Cauchy-horizon blue-shift instability (`PP-0227`), and `HaPPYPerfectTensor` / `QuantumRecurrence` foundations compiled cleanly.

## 2. [ ] HaPPY Tensor <-> Holographic Entropy Cone & de Sitter Crossed-Product Bridge
- **Tags:** `PP-0227`, `PP-0022`, `PP-0023`, `PP-0024`, `PP-0025`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P6.1`, `P1.3`
- **Done criteria:** Extend `PhysProof/Targets/HolographicEntropyCone.lean` to prove `HaPPYCode.holographicEntropy` (`minCut * log bondDim`) satisfies `IsHolographic` submodularity and monogamy of mutual information (MMI), connect to `P1.3` tracial Type $\mathrm{II}_1$ de Sitter horizon entropy deficit, and pass `RootGates` + blind 3-mode `/lean-audit`.

## 3. [ ] Cyclic Cosmology & Benincasa-Dowker `E2 -> E3` Empirical Grounding
- **Tags:** `PP-0227`, `PP-0124`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P6.1`, `P9.3`
- **Done criteria:** Promote `CyclicUniverse.BoltzmannEntropy`, `BenincasaDowkerAction`, and Kerr horizon-area consistency bridges from `E2` to `E3` under `PriorRegime` with locked Crossref/arXiv citations and zero custom axioms, aligned with `LvkKerrAreaCert.lean`.
