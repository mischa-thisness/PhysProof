# P2 · Quantum Information, Channels, Darwinism & Cryptography (`quantum-info`)

**Scope:** Clean-room `CC0-1.0` `PhysProof/QuantumInfo/` (`15` files, `0` sorry, `0` axioms — `DiamondSDP`, `LiebRobinson`, `DPI`, `Relative`, `MState`), Strong Quantum Darwinism & Spectrum Broadcast Structures, Pretty Good Measurement decoding, authenticated quantum key distribution, bosonic EPNI, PPT² channels, entangled games, and GOE random-matrix universality.

- **Project #3 Pillar:** `P2 · quantum-info`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Clean-Room QuantumInfo, Darwinism, Channels, QKD & GOE RMT Foundation
- **Tags:** `PP-0037`, `PP-0103`, `PP-0126`, `PP-0127`, `PP-0157`, `PP-0158`, `PP-0159`, `PP-0193`, `PP-0198`, `PP-0206`, `PP-0207`, `PP-0209`, `PP-0212`, `PP-0226`, `PP-0230`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`
- **Done criteria:** Clean-room `CC0-1.0` `PhysProof/QuantumInfo/` (`15` files, `0` sorry, `0` custom axioms), von Neumann strong subadditivity (`PP-0103`), singular-safe PGM Holevo decoding (`PP-0126`), basis-free Strong QD → isometric SBS (`PP-0127`), authenticated PA composition (`PP-0037`), QAC⁰ parity (`PP-0193`), zero distillable key (`PP-0198`), qubit GAD capacity (`PP-0206`), bosonic EPNI (`PP-0209`), Dim-21 PPT² counterexample (`PP-0212`), and Gaussian-measure GOE Wigner surmise (`PP-0226`, `PP-0230`) compiled cleanly in pure kernel.

## 2. [ ] QIP 2027 Paper #166 Dupuis Rényi Privacy Amplification (`PP-0039`) & Axiom Retirement
- **Tags:** `PP-0037`, `PP-0157`, `PP-0158`, `PP-0159`
- **Est. Sessions:** `1` · **Colab CU:** `4`
- *Needs:* `P2.1`
- **Done criteria:** Complete the QIP 2027 Paper `#166` dual-use pilot proving composable Dupuis sandwiched Rényi privacy amplification (`PP-0039` target) over general non-diagonal `MState` ensembles, retire the superseded `QuantumDarwinism.strong_qd_implies_approx_sbs` axiom (`SpectrumBroadcast.lean:111`, already proved by `PP-0127`), and pass `RootGates` + blind 3-mode `/lean-audit`.

## 3. [ ] Upstream Clean-Room PhysProof/QuantumInfo Slices (`T1-4` -> Physlib & TauCeti)
- **Tags:** `PP-0103`, `PP-0126`, `PP-0127`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P2.1`, `P9.2`
- **Done criteria:** Stage `DiamondSDP.lean` and `LiebRobinson.lean` for `Physlib/QuantumInfo` (`v4.36.0` parity) and transpile the split `PhysProof/QuantumInfo/` cone (`<=750` LOC/file, `0` Apache-2.0 contamination) via `export_tauceti_pr.py` targeting `TauCeti` `TraceInequalitiesAndQuantumEntropy` Layers 2–4.
