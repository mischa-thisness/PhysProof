# P5 · Geometric Mechanics, Kinetic PDEs & Certified Dynamical Control — Progress Log

Append-only record of kernel-verified milestones landed in `P5` (`classical-pde`).

- **2026-12-15 — Wave 2A/2B Symplectic & Kinetic PDE Bridges:** Shipped `BallPackingBridge.lean` (`PP-0214`, `whole`), `StandardMapEntropyBridge.lean` (`PP-0215`, `whole`), `VlasovMaxwellBridge.lean` (`PP-0216`, `clauses`), `BoltzmannNonuniquenessBridge.lean` (`PP-0221`, `whole`), `SymmetricPolarBridge.lean` (`PP-0201`, `whole`), `CoulombTransportBridge.lean` (`PP-0199`, `whole`), and `NavierStokesTuringBridge.lean` (`PP-0200`, `clauses`).
- **2026-12-08 — Certified Neural Control (`DuffingCert`, `α-CROWN`, `SDP-CROWN`):** Shipped Q4.11 Duffing neural ZOH practical stability (`PP-0034`, `PP-0145`–`PP-0149` including 1-LSB tamper & passive-$u=0$ rejections) and `SDPCrown` / `AlphaCrownBridge` (`PP-0036`, `PP-0153`–`PP-0156`).
- **2026-12-07 — Track 5A Geometric Mechanics & Negative Controls:** Shipped pure-kernel Störmer–Verlet (`PP-0030`), Yoshida 4th-order (`PP-0031`), shadow-Hamiltonian all-time harmonic energy bound (`PP-0032`), multi-DOF Discrete Noether (`PP-0033`, `PP-0141`), implicit midpoint & Cayley (`PP-0139`–`PP-0140`), and kernel-proved negative controls (`PP-0142`–`PP-0144`), all re-verifying in browser `nanoda_lib` Wasm.
