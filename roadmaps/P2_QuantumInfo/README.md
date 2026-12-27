# P2 · Quantum Information, Channels, Darwinism & Cryptography (`quantum-info`)

**Scope:** Clean-room `CC0-1.0` `PhysProof/QuantumInfo/` (`15` files, `0` sorry, `0` axioms — `DiamondSDP`, `LiebRobinson`, `DPI`, `Relative`, `MState`), Strong Quantum Darwinism & Spectrum Broadcast Structures, Pretty Good Measurement decoding, authenticated quantum key distribution, bosonic EPNI, PPT² channels, entangled games, and GOE random-matrix universality.

- **Project #3 Pillar:** `P2 · quantum-info`
- **Status Snapshot:** [`STATUS.md`](STATUS.md) · **Milestone Log:** [`PROGRESS.md`](PROGRESS.md)

## 1. [x] Clean-Room QuantumInfo, Darwinism, Channels, QKD & GOE RMT Foundation
- **Tags:** `PP-0037`, `PP-0103`, `PP-0126`, `PP-0127`, `PP-0157`, `PP-0158`, `PP-0159`, `PP-0193`, `PP-0198`, `PP-0206`, `PP-0207`, `PP-0209`, `PP-0212`, `PP-0226`, `PP-0230`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P1.1`
- **Done criteria:** Clean-room `CC0-1.0` `PhysProof/QuantumInfo/` (`15` files, `0` sorry, `0` custom axioms), von Neumann strong subadditivity (`PP-0103`), singular-safe PGM Holevo decoding (`PP-0126`), basis-free Strong QD → isometric SBS (`PP-0127`), authenticated PA composition (`PP-0037`), QAC⁰ parity (`PP-0193`), zero distillable key (`PP-0198`), qubit GAD capacity (`PP-0206`), bosonic EPNI (`PP-0209`), Dim-21 PPT² counterexample (`PP-0212`), and Gaussian-measure GOE Wigner surmise (`PP-0226`, `PP-0230`) compiled cleanly in pure kernel.

## 2. [x] QIP 2027 Paper #166 Dupuis Rényi Privacy Amplification (`PP-0039`, `PP-0233`) & Axiom Retirement
- **Tags:** `PP-0037`, `PP-0039`, `PP-0157`, `PP-0158`, `PP-0159`, `PP-0233`
- **Est. Sessions:** `0` · **Colab CU:** `0`
- *Needs:* `P2.1`
- **Done criteria:** Landed clean-room `CC0-1.0` `PhysProof/Foundations/QuantumCrypto/RenyiPrivacyAmplification.lean` (`4,383` LOC, `0` sorry, `28/28` `assert_pure_kernel`, `PP-0039` `grade := clauses`, `PP-0233`, closing `5/5` QIP 2027 Mission `#166` theorems) and retired `QuantumDarwinism.strong_qd_implies_approx_sbs` (`74 -> 72` live axioms), passing `RootGates` + blind 3-mode `/lean-audit`.

## 3. [ ] Upstream Clean-Room PhysProof/QuantumInfo Slices (`T1-4` -> Physlib & TauCeti)
- **Tags:** `PP-0103`, `PP-0126`, `PP-0127`
- **Est. Sessions:** `1` · **Colab CU:** `2`
- *Needs:* `P2.1`, `P9.2`
- **Done criteria:** `T1-4-physlib-quantum-sdp-lr` (`3` files, `1,740` LOC, `LiebRobinson` `.olean` compiled) staged via `export_tauceti_pr.py`; complete split `PhysProof/QuantumInfo/` transpilation (`<=750` LOC/file, `0` Apache-2.0 bleed) and submit upstream PRs to `Physlib` and `TauCeti` upon human approval.
