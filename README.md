# PhysProof

Standalone Lean 4 + Mathlib formalization of mathematical physics, quantum information, and computational metatheory, with kernel-checked axiom and headline-scope ledgers.

- **Toolchain:** `leanprover/lean4:v4.36.0-rc2`
- **Modules:** **1,376** Lean modules under `PhysProof/` (+ root `PhysProof.lean` = **1,377** project modules) + **53** vendored modules under `vendor/lean-quantuminfo/`
- **Live Observatory & Honest Axiom/Sorry Ledger:** [physproof.thisness.us](https://physproof.thisness.us)
- **Machine-Readable Manifest (v0.4):** [formalization.yaml](formalization.yaml)
- **Bibliography & Citation:** [references.bib](references.bib) · [CITATION.cff](CITATION.cff)

## Build & Verify

```bash
lake exe cache get
lake build
```

To inspect the pinned headline-scope ledger, permanent `PP-XXXX` tag & `0F5X` premise-witness registry, permanent-sorry registry, validation omnibus, or full root verification gates:

```bash
lake build PhysProof.Validation.HeadlineScopeLedger
lake build PhysProof.Validation.TagRegistry
lake build PhysProof.Validation.PermanentSorryRegistry
lake build PhysProof.Validation.Omnibus
lake build PhysProof.Validation.RootGates
```

## Companion Repositories

- [**physproof-live**](https://github.com/mischa-thisness/physproof-live) — Live single-URL bare-metal observatory ([physproof.thisness.us](https://physproof.thisness.us)): Rust/Wasm SIMD128 module index, WebGPU dependency DAG, in-browser `nanoda_lib` Lean 4 kernel checker, live Colab build telemetry, and `#riscv`/`#soc` cockpits.
- [**physproof-soc**](https://github.com/mischa-thisness/physproof-soc) — Formally verified Lean 4 Proof-to-Transistor RISC-V SoC (RV64I, Locked PMP, CE-Gated Vault, F_{2^61-1} MAC, and Landauer telemetry; `SiliconScopeLedger` → `soc.json`).
- [**lean-os**](https://github.com/mischa-thisness/lean-os) — Formally verified RV64GC firmware stack (Rust + Charon/Aeneas + Lean 4 `bv_decide` + QEMU `virt`).
- [**lean-quantum-info**](https://github.com/mischa-thisness/lean-quantum-info) — Standalone PhysProof compatibility fork of `Timeroot/Lean-QuantumInfo`.
- [**physproof-site**](https://github.com/mischa-thisness/physproof-site) *(archived)* — Legacy Astro 5 monograph exhibition of `PhysProof-early`.
- [**PhysProof-early**](https://github.com/mischa-thisness/PhysProof-early) *(archived)* — Full 1,062-session historical research archive, journals, and multi-agent scripts.

## Changelog & License

- Release history: [CHANGELOG.md](CHANGELOG.md)
- License: [CC0 1.0 Universal](LICENSE) (see [NOTICE.md](NOTICE.md) and [LICENSES/third-party-manifest.json](LICENSES/third-party-manifest.json) for all third-party & vendored notices).
