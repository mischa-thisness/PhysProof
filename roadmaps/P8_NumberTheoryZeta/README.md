# P8 · Analytic Number Theory, Diophantine Dynamics & Spectral Zeta (`number-theory-zeta`)

**Scope:** The $\pi$ Lab (`mu(pi) = 2` & Flint Hills convergence `PP-0170`/`PP-0172`, optimal linear discrepancy `PP-0171`, Saha–Sinha string-amplitude $\pi$ series `PP-0166`, Wall's theorem & Pyateckii-Shapiro Hot-Spot equivalence `PP-0162`/`PP-0175`, BBP/Bailey–Crandall orbits for $\pi$, $\log 2$, and $\pi^2$ `PP-0164`–`PP-0165`/`PP-0176`–`PP-0179`, constructive Stoneham normal-vs-ML-random witness `PP-0173`–`PP-0174`, Hypothesis A / Hot-Spot counter-barrier `PP-0169`/`PP-0180`–`PP-0181`), complex analysis (`Hadamard`, `Residues`, `ForwardConeLaplace`, `Zeta*`), combinatorics, Berry–Keating spectral dilation no-go controls, and honestly quarantined `RiemannHypothesis.lean` (`toy_model`).

- **Project #3 Pillar:** `P8 · number-theory-zeta`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] The Pi Lab (mu(pi)=2, Borel Normality Barrier, Stoneham Witness), Berry-Keating No-Go & Pure-CIC_0 `HasseWeilSpectralBridge`
- **Tags:** `PP-0018`, `PP-0019`, `PP-0162`, `PP-0163`, `PP-0164`, `PP-0165`, `PP-0166`, `PP-0167`, `PP-0168`, `PP-0169`, `PP-0170`, `PP-0171`, `PP-0172`, `PP-0173`, `PP-0174`, `PP-0175`, `PP-0176`, `PP-0177`, `PP-0178`, `PP-0179`, `PP-0180`, `PP-0181`, `PP-0234`, `PP-0235`, `PP-0236`, `PP-0237`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`
- **Done criteria:** All `12` pure-kernel `number-theory` headlines (`PP-0162`, `PP-0165`, `PP-0166`, `PP-0168`–`PP-0176`), `20` `PP-0162`–`PP-0181` tags, `15` `#lab/pi` Wasm closures, `BerryKeatingDilation` no-go pins, and clean-room `CC0-1.0` pure-`CIC_0` `HasseWeilSpectralBridge` (`PP-0234`–`PP-0237`, `4` `#lab/zeta` Wasm closures, `CNL-20261220-BEA0` Wave 1) verified cleanly.

## 2. [ ] Wave 3 `382 PiPoly` Frontier, Pi Lab Rung-3 Barrier & Upstream Number-Theory Slice (`T2-3`)
- **Tags:** `PP-0162`, `PP-0165`, `PP-0170`, `PP-0173`, `PP-0175`, `PP-0180`, `PP-0181`
- **Est. Sessions:** `1` · **Colab CU:** `3`
- *Needs:* `P8.1`, `P1.2`, `P9.2`
- **Done criteria:** Land Wave 3 `382 PiPoly` Diophantine polynomial bridge (under `CNL-20261214-1A9F` 6-Gate Watch) with `assert_pure_kernel` and `headline_scope`, extend The $\pi$ Lab Rung-3 $\Pi_3^0$ obstruction cartography without weakening `HypothesisABarrier`, and export clean-room `BorelNormality` / `NormalWitness` / `HotSpotPolylog` (`T2-3`) via `export_tauceti_pr.py`.

## 3. [x] `CNL-20261220-BEA0` Wave 2: Detached `0`-LLM-Token `WeakBSD` (`14,695`-Mod) Kernel Replay & Stock `leanchecker --fresh`
- **Tags:** `PP-0234`, `PP-0235`, `PP-0236`, `PP-0237`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P8.1`
- **Done criteria:** Completed `2026-12-21` ([receipt](../../docs/research/2026-12-21_weakbsd_wave2_kernel_replay_receipt.md), live Milestone `#2` `bsd-w02-weakbsd-kernel-replayed`): passed Gate `G2-1` (`714` modules in `333.5 s`, `0.332 CU`, peak `103` VMAs via `LD_PRELOAD` `MMAP=OFF`), built all `14,695/14,695` `OAI.NumberTheory.BSD.WeakBSD` `.olean`s on clean pinned `openai/math @ 25d68c07` + unpatched `Mathlib @ d13f23b723b8` + stock `Lean v4.34.1`, and passed canonical stock `lake env leanchecker --fresh OAI.NumberTheory.BSD.WeakBSD` (`rc = 0` in `7,435.6 s` / `123.9 min`, `158.97 GiB` peak `VmHWM`, `129,891` native VMAs, zero `LD_PRELOAD`) plus `WeakBSD.lean` elab, `ComparatorChallenges/BSD.lean`, and exact Clay DefEq with axioms strictly `[propext, Classical.choice, Quot.sound]`.
