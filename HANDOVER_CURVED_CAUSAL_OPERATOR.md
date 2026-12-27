# Handover: mean Benincasa–Dowker operator, curved 1+1D and flat 3+1D

Branch `claude/burst-causal-action`, on top of `gemini/benincasa-dowker-2d` (e9611cb9). 17 new Lean modules in `PhysProof/Foundations/Pregeometry/`, no existing file changed, no `sorry`, no new axioms.

## What is proved

- `expected_layerSum_finiteVolume` (`PoissonLayerMean`): exact mean of the k-th layer sum for any finite measure and any measurable family of intervals, with a version for Minkowski space of any dimension and density.
- `expected_tipDAlembertian_tendsto_conformallyFlat2d` and `expected_tipDAlembertian_tendsto_near`: for the metric `w · (-dt² + dx²)` on a 1+1D diamond, the mean of the 2D operator at the future tip tends to `□_g φ - R φ / 2`. `w` needs to be smooth and positive only near the diamond.
- `expected_tipDAlembertian_tendsto_deSitter2d`: the de Sitter case, `R = 2`.
- `layerMean_const_density_tendsto`: the flat 1+1D integral needs no vanishing condition on the field at the far boundary, unlike `DiamondTestField`.
- `tendsto_expected_bdSample4`: in flat 3+1D, for smooth fields with compact support, the mean over Poisson sprinklings of a finite region tends to `-∂t² φ + Δφ` at the origin.
- `volume_pastInterval`: the volume of a causal interval in flat 3+1D is `π/24 · τ⁴`.

## What is not covered

- Means only. Nothing about single sprinklings or fluctuations.
- Curved results only for conformally flat 1+1D diamonds; 3+1D only flat.
- The action (sum over all points) is not extended; only the operator at one point.
- Layers count sample indices in the closed interval up to the tip. Equality with `dalembertianLayerSum` (defined on finite sets) is not proved.
- `scalarCurvature` is defined here as `-□_g log w`. The derivation from Christoffel symbols, with the same sign and `R = 2` for de Sitter, is in `ConformalCurvature.lean` on `claude/burst-curved-field`.

## Before landing

`PhysProof/All.lean`, the root gates, the ledger and the totals are untouched. No root build has been run. The placeholder for the general curved limit in `BenincasaDowkerAction.lean` is not discharged by these results.
