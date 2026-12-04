# PhysProof

Standalone Lean 4 + Mathlib formalization of mathematical physics, quantum information, and computational metatheory, with kernel-checked axiom and headline-scope ledgers.

- **Toolchain:** `leanprover/lean4:v4.36.0-rc2`
- **Modules:** **1,369** Lean modules under `PhysProof/` + **53** vendored modules under `vendor/lean-quantuminfo/`
- **Interactive Monograph & Honest Axiom/Sorry Ledger:** [physproof.thisness.us](https://physproof.thisness.us)

## Build & Verify

```bash
lake exe cache get
lake build
```

To inspect every declaration using `sorry` or check the pinned headline-scope and axiom ledgers:

```bash
lake build PhysProof.Validation.HeadlineScopeLedger
lake build PhysProof.Validation.Omnibus
```

## Companion Repositories

- [**physproof-site**](https://github.com/mischa-thisness/physproof-site) — Astro 5 Swiss Architectural Monograph (`physproof.thisness.us`), interactive 32-shard Lean explorer, and honest epistemic/axiom ledger.
- [**PhysProof-early**](https://github.com/mischa-thisness/PhysProof-early) *(archived)* — Full 1,062-session historical research archive, journals, and multi-agent scripts.
- [**lean-quantum-info**](https://github.com/mischa-thisness/lean-quantum-info) — Standalone PhysProof compatibility fork of `Timeroot/Lean-QuantumInfo`.

## Changelog & License

- Release history: [CHANGELOG.md](CHANGELOG.md)
- License: [CC0 1.0 Universal](LICENSE) (see [NOTICE.md](NOTICE.md) and [LICENSES/](LICENSES/) for third-party vendored notices).
