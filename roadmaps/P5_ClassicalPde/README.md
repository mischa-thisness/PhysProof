# P5 · Geometric Mechanics, Kinetic PDEs & Certified Dynamical Control (`classical-pde`)

**Scope:** Pure-kernel symplectic integrators (Symplectic Euler, Störmer–Verlet, Yoshida 4th-order, nonlinear implicit midpoint, matrix Cayley), all-time harmonic shadow-Hamiltonian bounds, multi-DOF Discrete Noether conservation, kernel-proved negative controls (Explicit Euler blowup, RK4 decay, adaptive-step symplecticity break), higher-dimensional symplectic ball packing & Gromov width, kinetic PDEs (3D relativistic Vlasov–Maxwell, hard-sphere Boltzmann nonuniqueness, forced 3D Navier–Stokes Turing universality), and certified neural control (Q4.11 Duffing ZOH stability, α-CROWN & SDP-CROWN).

- **Project #3 Pillar:** `P5 · classical-pde`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Symplectic Integrators, Discrete Noether, Kinetic PDEs & Certified Neural Control Foundation
- **Tags:** `PP-0030`, `PP-0031`, `PP-0032`, `PP-0033`, `PP-0034`, `PP-0036`, `PP-0104`, `PP-0105`, `PP-0106`, `PP-0120`, `PP-0121`, `PP-0139`, `PP-0140`, `PP-0141`, `PP-0142`, `PP-0143`, `PP-0144`, `PP-0145`, `PP-0146`, `PP-0147`, `PP-0148`, `PP-0149`, `PP-0153`, `PP-0154`, `PP-0155`, `PP-0156`, `PP-0199`, `PP-0200`, `PP-0201`, `PP-0214`, `PP-0215`, `PP-0216`, `PP-0221`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`
- **Done criteria:** Full Track 5A geometric mechanics + negative controls (`PP-0030`–`PP-0033`, `PP-0139`–`PP-0144`), Q4.11 Duffing neural ZOH practical stability (`PP-0034`, `PP-0145`–`PP-0149`), SDP-CROWN / α-CROWN kernel certificates (`PP-0036`, `PP-0153`–`PP-0156`), and kinetic/symplectic bridges (`PP-0199`–`PP-0201`, `PP-0214`–`PP-0216`, `PP-0221`) compiled cleanly with zero custom axioms.

## 2. [ ] Tier-0 Pure-CIC_0 Symplectic Wasm Closures & Next CT-BaB / SDP-CROWN Target
- **Tags:** `PP-0030`, `PP-0032`, `PP-0034`, `PP-0036`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P5.1`, `P7.1`
- **Done criteria:** Add Stratum-0 pure-`CIC_0` (`0`-axiom, zero-`Classical.choice`) finitary symplectic invariant closures verifiable in browser `nanoda_lib` Wasm (`< 500 ms`), and verify the next vectorized CT-BaB / α/SDP-CROWN neural-control certificate emitted by `physproof-forge` (`physproof-forge#2/#9/#10`) with 1-LSB tamper rejection negative controls.

## 3. [ ] Upstream Symplectic & Discrete Noether PR Wave (`T1-3` -> TauCeti & Physlib)
- **Tags:** `PP-0030`, `PP-0031`, `PP-0032`, `PP-0033`, `PP-0139`, `PP-0140`, `PP-0141`, `PP-0142`, `PP-0143`, `PP-0144`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P5.1`, `P9.2`
- **Done criteria:** Export all `7` clean-room `CC0-1.0` files under `Physics/Classical/{Symplectic,DiscreteMechanics}` (`2,548` LOC, every file `< 530` LOC) via `export_tauceti_pr.py`, verifying clean compilation against `TauCeti` `OneStepMethodsForODEs` Layer 6.3 and `Physlib/ClassicalMechanics`.
