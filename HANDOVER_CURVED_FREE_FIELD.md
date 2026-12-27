# Handover: free scalar field on conformally flat 1+1D regions

Branch `claude/burst-curved-field`, on top of `gemini/lcqft-free-scalar` (4335b686). 13 new Lean modules in `PhysProof/Physics/QFT/LCQFTFreeScalar/`, no existing file changed, no `sorry`, no new axioms.

## What is proved

A *conformal region* is an open causally convex subset of the plane with the metric `w · (-dt² + dx²)`, `w` smooth and positive on it. Morphisms are smooth isometric embeddings that preserve orientation, time orientation and causal order and have a causally convex image.

- `ConformalRegion.toGreenSystem`, `conformalPush`, `conformal_einsteinCausality`, `conformal_timeSlice`: the massless field, a functor into C*-algebras.
- `NaturalPotential.toGreenSystem`, `potentialPush`, `potential_einsteinCausality`, `potential_timeSlice`: the same for `(-□_g + m² + ξR)φ = 0`, any `m`, `ξ`. Green operators are constructed, not assumed.
- `NaturalPotential.noncommutative_of_nonempty`: these algebras are noncommutative on every nonempty region.
- `potentialSolvableRet`, `potentialSolvableAdv`: `(∂ₜ² - ∂ₓ² + V)φ = f` for every smooth `V` on the plane.
- `deSitterPatch_scalarCurvature` (`R = 2`), `expandingUniverse_scalarCurvature` (any smooth positive scale factor, so contracting ones too), `gaussianPatch_scalarCurvature` (`2 e^{-t²}`), from Christoffel symbols; `deSitterPatch_not_flat`.
- `conformalPlaneSpacetime`: a curved `SmoothGlobHypSpacetime 1` for smooth positive `w` on the whole plane.

## What is not covered

- `SmoothLocCovCStarQFT` still has no example here: it needs an algebra for every globally hyperbolic spacetime of its dimension, including cylinders.
- Only 1+1D, only regions inside one conformally flat chart. No interactions, no states.
- The massless algebra is isomorphic to the flat one, because the massless field is conformally invariant in 1+1D.
- `RegionTimeSlice.lean` reaches Gemini's private compactness lemmas with `open private`.
- `RegionPotentialGreen.lean` takes solvability as a hypothesis; `KleinGordonFunctor.lean` discharges it with `PotentialWave.lean`.

## Before landing

`PhysProof/All.lean`, the root gates, the ledger and the totals are untouched. No root build has been run.
