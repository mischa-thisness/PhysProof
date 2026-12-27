# Handover: mean 2D Benincasa–Dowker operator on conformally flat 1+1D diamonds

Branch `claude/burst-causal-action`, on top of `gemini/benincasa-dowker-2d` (e9611cb9). 9 new Lean modules in `PhysProof/Foundations/Pregeometry/`, no existing file changed, no `sorry`, no new axioms.

## What is proved

- `expected_layerSum_finiteVolume` (`PoissonLayerMean`): exact mean of the k-th layer sum for any finite measure and any measurable family of intervals, with a version for Minkowski space of any dimension and density.
- `expected_tipDAlembertian_tendsto_conformallyFlat2d` and `expected_tipDAlembertian_tendsto_near`: for the metric `w · (-dt² + dx²)` on a 1+1D diamond, the mean of the 2D operator at the future tip tends to `□_g φ - R φ / 2`. `w` needs to be smooth and positive only near the diamond.
- `expected_tipDAlembertian_tendsto_deSitter2d`: the de Sitter case, `R = 2`.
- `layerMean_const_density_tendsto`: the flat 1+1D integral needs no vanishing condition on the field at the far boundary, unlike `DiamondTestField`.

## What is not covered

- Means only. Nothing about single sprinklings or fluctuations.
- Only conformally flat 1+1D diamonds, and only the operator at the future tip. The flat 3+1D limit is in `claude/burst-axioms-a`, in a more general form than the one first written here.
- The action (sum over all points) is not extended; only the operator at one point.
- Layers count sample indices in the closed interval up to the tip. Equality with `dalembertianLayerSum` (defined on finite sets) is not proved.
- `scalarCurvature` is defined here as `-□_g log w`. The derivation from Christoffel symbols, with the same sign and `R = 2` for de Sitter, is in `ConformalCurvature.lean` on `claude/burst-curved-field`.

## Before landing

`PhysProof/All.lean`, the root gates, the ledger and the totals are untouched. No root build has been run. The placeholder for the general curved limit in `BenincasaDowkerAction.lean` is not discharged by these results.
