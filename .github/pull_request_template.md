## Summary

<!-- What changes and why. -->

## Checklist

- [ ] `lake build` succeeds locally for the changed modules (and the root, if
      the change touches gates, axioms or `PhysProof.lean`). CI runs the full
      root build and its gates on this pull request.
- [ ] No new `sorry`, `axiom`, `native_decide` or `nolint` was added to make a
      gate pass.
- [ ] A new axiom is listed in `PhysProof.Axioms.allLiveAxiomItems` (the
      root `assert_live_axiom_inventory_matches_env` gate fails otherwise).
- [ ] A retired axiom gets an `assert_axiom_retired` pin in `PhysProof.lean`.
- [ ] A new module is imported from `PhysProof.lean`, so the root build (and
      therefore CI) elaborates it.
