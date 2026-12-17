# P4 · Statistical Mechanics, Condensed Matter & Many-Body Phases (`many-body-condensed`)

**Scope:** Spin glasses (critical SK mixing), 3D Heisenberg KMS spontaneous magnetization, high-$T$ quantum spin KMS clustering, 2D BKT universal jump & Bishop–Reppy `E3` empirical bridge, Laughlin $V_1$ FQHE Fock gap, dilute hard-sphere BEC, neutral-atom Coulomb stability / radii / ionization deficit, 2D triangular lattice universal optimality, and 2D gapped grid entanglement subvolume laws.

- **Project #3 Pillar:** `P4 · many-body-condensed`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Spin Phases, BKT Universal Jump, Laughlin Gap, Hard-Sphere BEC & Coulomb Stability Foundation
- **Tags:** `PP-0202`, `PP-0203`, `PP-0204`, `PP-0208`, `PP-0217`, `PP-0218`, `PP-0219`, `PP-0220`, `PP-0223`, `PP-0225`, `PP-0232`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`
- **Done criteria:** Pure-kernel critical SK lower bounds (`PP-0202`), 3D Heisenberg KMS magnetization (`PP-0203`), radial pair-potential transition (`PP-0204`), 2D gapped subvolume law (`PP-0208`), triangular lattice universal optimality (`PP-0217`), spherical $V_1$ Laughlin Fock gap (`PP-0218`), neutral-atom radii & ionization deficit (`PP-0219`, `PP-0223`), periodic hard-sphere BEC (`PP-0220`), and BKT universal jump + Bishop–Reppy 1978 `E3` empirical bridge (`PP-0225`, `PP-0232`) verified with zero custom axioms.

## 2. [ ] Quantum Spin Phase Diagram Bridge (High-T Clustering <-> Low-T KMS Order)
- **Tags:** `PP-0203`, `PP-0225`, `PP-0232`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P4.1`, `P2.1`
- **Done criteria:** Land `PhysProof/Physics/CondensedMatter/QuantumSpinPhaseDiagram.lean` bridging high-$T$ disordered exponential clustering (`DeepMind/QuantumSpinKMS`) and low-$T$ ordered spontaneous magnetization (`HeisenbergKMSBridge` `PP-0203`) via clean-room equivalence adapters without contaminating `CC0-1.0` core leaves; verify `RootGates` + blind 3-mode `/lean-audit`.

## 3. [ ] 1D Finite-Window Spectral-Gap Tiling Bridge (`Targets/SpectralGapTilingBridge.lean`)
- **Tags:** `PP-0208`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P4.1`, `P7.1`
- **Done criteria:** Land clean-room `PhysProof/Targets/SpectralGapTilingBridge.lean` formalizing the 1D finite-window Wang-tiling Hamiltonian penalty reduction linking `CookLevin` halting runs to local spin energy floors (zero custom axioms, non-trivial premise witness, `RootGates` + blind 3-mode `/lean-audit` PASS).
