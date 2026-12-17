# P8 · Analytic Number Theory, Diophantine Dynamics & Spectral Zeta (`number-theory-zeta`)

**Scope:** The $\pi$ Lab (`mu(pi) = 2` & Flint Hills convergence `PP-0170`/`PP-0172`, optimal linear discrepancy `PP-0171`, Saha–Sinha string-amplitude $\pi$ series `PP-0166`, Wall's theorem & Pyateckii-Shapiro Hot-Spot equivalence `PP-0162`/`PP-0175`, BBP/Bailey–Crandall orbits for $\pi$, $\log 2$, and $\pi^2$ `PP-0164`–`PP-0165`/`PP-0176`–`PP-0179`, constructive Stoneham normal-vs-ML-random witness `PP-0173`–`PP-0174`, Hypothesis A / Hot-Spot counter-barrier `PP-0169`/`PP-0180`–`PP-0181`), complex analysis (`Hadamard`, `Residues`, `ForwardConeLaplace`, `Zeta*`), combinatorics, Berry–Keating spectral dilation no-go controls, and honestly quarantined `RiemannHypothesis.lean` (`toy_model`).

- **Project #3 Pillar:** `P8 · number-theory-zeta`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] The Pi Lab (mu(pi)=2, Borel Normality Barrier, Stoneham Witness) & Berry-Keating No-Go
- **Tags:** `PP-0018`, `PP-0019`, `PP-0162`, `PP-0163`, `PP-0164`, `PP-0165`, `PP-0166`, `PP-0167`, `PP-0168`, `PP-0169`, `PP-0170`, `PP-0171`, `PP-0172`, `PP-0173`, `PP-0174`, `PP-0175`, `PP-0176`, `PP-0177`, `PP-0178`, `PP-0179`, `PP-0180`, `PP-0181`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`
- **Done criteria:** All `12` pure-kernel `number-theory` headlines (`PP-0162`, `PP-0165`, `PP-0166`, `PP-0168`–`PP-0176`) and `20` `PP-0162`–`PP-0181` tags compiled cleanly, `118,315/118,315` declarations independently re-checked via Rust `nanoda_lib 0.4.33`, `15` browser Wasm closures live on `#lab/pi`, and `BerryKeatingDilation` no-go pins locked in `RootGates.lean`.

## 2. [ ] Wave 3 `382 PiPoly` Frontier, Pi Lab Rung-3 Barrier & Upstream Number-Theory Slice (`T2-3`)
- **Tags:** `PP-0162`, `PP-0165`, `PP-0170`, `PP-0173`, `PP-0175`, `PP-0180`, `PP-0181`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P8.1`, `P1.2`, `P9.2`
- **Done criteria:** Land Wave 3 `382 PiPoly` Diophantine polynomial bridge with `assert_pure_kernel` and `headline_scope`, extend The $\pi$ Lab Rung-3 $\Pi_3^0$ obstruction cartography without weakening `HypothesisABarrier`, and export clean-room `BorelNormality` / `NormalWitness` / `HotSpotPolylog` (`T2-3`) via `export_tauceti_pr.py` for `TauCeti` `ProbabilisticAndMetricNumberTheory` Layer 2.
