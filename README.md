# PhysProof

Standalone Lean 4 + Mathlib formalization of mathematical physics, quantum information, and computational metatheory, with kernel-checked axiom and headline-scope ledgers.

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Modules:** **1,614** Lean modules under `PhysProof/` (+ root `PhysProof.lean` = **1,615** project modules) + **53** vendored modules under `vendor/lean-quantuminfo/`
- **Live Observatory & Honest Axiom/Sorry Ledger:** [physproof.thisness.us](https://physproof.thisness.us)
- **Machine-Readable Manifest (v0.4):** [formalization.yaml](formalization.yaml)
- **Trust Surface & Verification Contract:** [TRUST.md](TRUST.md)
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

- [**physproof-live**](https://github.com/mischa-thisness/physproof-live) — Live single-URL bare-metal observatory ([physproof.thisness.us](https://physproof.thisness.us)): Rust/Wasm SIMD128 module index, WebGPU dependency DAG, in-browser `nanoda_lib` Lean 4 kernel checker, live Colab build telemetry, and `#os`/`#soc` cockpits.
- [**physproof-system**](https://github.com/mischa-thisness/physproof-system) — Consolidated MIT zero-Mathlib systems stack (`isa/` `PhysProofISA` ← `{os/ PhysProofOS, silicon/ PhysProofSoC}` ← `integration/` `PhysProofSystem` + isolated `os-aeneas/`), pinned in `lakefile.toml` and directly coupled via `LandauerSiliconBridge` (`PP-0027`), `SourceCodingItsCryptoBridge` (`PP-0028`), and `BusyBeaverHardwareBridge` (`PP-0029`).
- [**lean-quantum-info**](https://github.com/mischa-thisness/lean-quantum-info) — Standalone PhysProof compatibility fork of `Timeroot/Lean-QuantumInfo`.
- [**physproof-soc**](https://github.com/mischa-thisness/physproof-soc) *(archived)* — Consolidated into `physproof-system` (`silicon/`, `integration/`).
- [**lean-os**](https://github.com/mischa-thisness/lean-os) *(archived)* — Consolidated into `physproof-system` (`isa/`, `os/`, `os-aeneas/`).
- [**physproof-site**](https://github.com/mischa-thisness/physproof-site) *(archived)* — Legacy Astro 5 monograph exhibition of `PhysProof-early`.
- [**PhysProof-early**](https://github.com/mischa-thisness/PhysProof-early) *(archived)* — Full 1,062-session historical research archive, journals, and multi-agent scripts.

## Changelog & License

- Release history: [CHANGELOG.md](CHANGELOG.md)
- License: [CC0 1.0 Universal](LICENSE) (see [NOTICE.md](NOTICE.md) and [LICENSES/third-party-manifest.json](LICENSES/third-party-manifest.json) for all third-party & vendored notices).
