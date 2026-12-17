# PhysProof North-Star Goal Cones (`goals/`)

Modeled directly on `TauCetiProject/TauCetiRoadmap` goal cones, each `goals/<NAME>.toml` manifest declares a small set of target roadmap section keys (`P1.2`, `P7.3`, ...). Running `.github/scripts/gen_goals.py --write` walks every `*Needs:*` dependency edge backward across all 9 pillars (`roadmaps/P*/README.md`), topologically sorts the full prerequisite cone, computes exact remaining single-session `/goal` and Colab CU budgets, and emits:

- **`goals/<NAME>-items.md`** — Deterministic topological execution checklist for that North-Star goal.
- **`goals/DIAGNOSTICS.md`** — Global dependency-graph audit verifying `0` unresolved `*Needs:*` references, `0` unresolved goal targets, `0` cycles, and `0` held blockers in active cones.

## Active North-Star Goal Manifests

| Goal ID | Manifest | Generated Cone | Focus |
| :--- | :--- | :--- | :--- |
| **`GUT-PCI`** | [`GUT-PCI.toml`](GUT-PCI.toml) | [`GUT-PCI-items.md`](GUT-PCI-items.md) | 6-Wave Corpus Dossier v3, 9-Pillar GUT-PCI Unification & Wave 4 bridges / `E4` certs |
| **`Lean-v437`** | [`Lean-v437.toml`](Lean-v437.toml) | [`Lean-v437-items.md`](Lean-v437-items.md) | Full-stack Lean `v4.37.0` alignment & bidirectional `TauCeti` connection pulls |
| **`Tier0-CIC0-Silicon`** | [`Tier0-CIC0-Silicon.toml`](Tier0-CIC0-Silicon.toml) | [`Tier0-CIC0-Silicon-items.md`](Tier0-CIC0-Silicon-items.md) | `physproof-system` Phase 4 `pp_ct_mul_ctrl` + Stage-3 CEGIS splice + `arXiv:2612.15100` Phase D + Tier-0 `CIC_0` closures |
| **`Upstream-TauCeti-Physlib`** | [`Upstream-TauCeti-Physlib.toml`](Upstream-TauCeti-Physlib.toml) | [`Upstream-TauCeti-Physlib-items.md`](Upstream-TauCeti-Physlib-items.md) | Wave 6 clean-room `CC0-1.0` PR exports (`TauCeti`/`Physlib`/`Mathlib4`) & OAIMath Wave 3 (`275`, `382`) |

## Diagnostics & Regeneration

- Live audit report: [`DIAGNOSTICS.md`](DIAGNOSTICS.md)
- Regenerate all cones: `python .github/scripts/gen_goals.py --write`
- CI drift check: `python .github/scripts/gen_goals.py --check`
