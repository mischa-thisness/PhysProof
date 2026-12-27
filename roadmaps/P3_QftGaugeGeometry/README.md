# P3 · Relativistic QFT, Gauge Bundles & Grand Unified Symmetries (`qft-gauge-geometry`)

**Scope:** 4D massive free scalar QFT (Fock CCR/CAR, spacelike locality, polydisc Goursat analyticity, Local Reeh–Schlieder, edge-of-the-wedge rigidity), 4D scale-to-conformal $\mathfrak{so}(4,2)$, strongly rational VOA conformal nets, $SU(5)$ & gravitational anomaly cancellation, Geck compact real $E_8$, Euclidean $\mathrm{Spin}(10)$ chiral 16-spinors, principal fiber bundles & Stacks `09UV`, even-torus Wilson lattice reflection positivity, and honestly quarantined Yang–Mills frontier targets.

- **Project #3 Pillar:** `P3 · qft-gauge-geometry`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Free Scalar QFT, Reeh-Schlieder, SU(5) Anomalies, so(4,2) & Gauge Bundles Foundation
- **Tags:** `PP-0001`, `PP-0002`, `PP-0003`, `PP-0004`, `PP-0005`, `PP-0007`, `PP-0008`, `PP-0009`, `PP-0010`, `PP-0011`, `PP-0012`, `PP-0013`, `PP-0014`, `PP-0107`, `PP-0108`, `PP-0109`, `PP-0110`, `PP-0111`, `PP-0112`, `PP-0113`, `PP-0114`, `PP-0115`, `PP-0116`, `PP-0122`, `PP-0128`, `PP-0129`, `PP-0130`, `PP-0205`, `PP-0228`, `PP-0231`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`
- **Done criteria:** Pure-kernel Bose/Fermi Fock CCR/CAR & Pauli exclusion (`PP-0107`–`PP-0109`), criterion for spacelike locality (`PP-0111`; locality itself: `freeScalarField_locality_constructed`), 4D polydisc analyticity & Local Reeh–Schlieder (`PP-0128`–`PP-0130`), $SU(5)$ & gravitational anomaly cancellation (`PP-0009`–`PP-0010`), principal bundle shrinking (`PP-0112`–`PP-0113`), Čech cohomology (`PP-0114`–`PP-0116`), VOA conformal net (`PP-0205`), and full 15D $\mathfrak{so}(4,2)$ Polchinski improvement (`PP-0228`, `PP-0231`) compiled cleanly with all open Millennium Yang–Mills targets explicitly graded `toy_model` / `conditional_on`.

## 2. [x] Full-Stack Lean v4.37.0 Toolchain Alignment & `< 45k`-VMA Native `module` Sharding
- **Tags:** `PP-0112`, `PP-0113`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P3.1`
- **Done criteria:** Upgraded all 4 repos (`PhysProof@ee39828a`, `physproof-system`, `physproof-forge`, `physproof-live@v0.18.80`) to `leanprover/lean4:v4.37.0` + Mathlib `b19a33db` + `TauCeti@5eceea90`, refactored TCB harness and `Wave2*`/`Wave3`/`DeepMindCore` shards to `< 45,000`-VMA native `module` syntax, and refreshed `116/116` `v4.37.0` browser Wasm closures + `.olean` cache.

## 3. [ ] WightmanTheory.hasClassicalLimit Premise Audit & Bidirectional TauCeti Connection Pull
- **Tags:** `PP-0008`, `PP-0112`, `PP-0129`, `PP-0205`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P3.1`, `P3.2`, `P1.1`
- **Done criteria:** (`AQFTDHRBridge.lean` shipped in Wave 4 `8de572f7`.) Audit `WightmanTheory.hasClassicalLimit` (`PhysProof#14`) to document or construct a non-vacuous Lorentzian `0F5X` premise witness without weakening `PP-0008`, and pull `TauCeti`'s `IsConnectionForm.existsUnique_isHorizontalMap` to retire the `2` fiber-bundle smoothness axioms and `2` `Connection.lean` `sorry`s.

## 4. [ ] Upstream RQFT Complex-Cone & Lie/Spin(10) Transpiler Slices (`T1-2`, `T2-2`)
- **Tags:** `PP-0128`, `PP-0129`, `PP-0130`, `PP-0009`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P3.1`, `P3.2`, `P9.2`
- **Done criteria:** `T1-2-forward-cone-gluing` (`6` files, `2,563` LOC, `6/6` `.olean`s compiled) staged via `export_tauceti_pr.py`; stage the clean 20-line `CompactSimple.lean` split unlocking Geck $E_8$ & $\mathrm{Spin}(10)$ upstream PRs (`T2-2`) and submit upon human approval.
