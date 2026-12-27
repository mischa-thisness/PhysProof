# Handover: 2D Benincasa–Dowker Action & Discrete d'Alembertian Continuum Limit

## 1. Branch & Commit Metadata
- **Branch:** `gemini/benincasa-dowker-2d`
- **Base commit (`main`):** `14e207be0d15c297ee5f72fcd08ba22d1d04ff67`
- **Latest Lean commit:** `cd8ecae6b35e7681db602a4ea8cf4037389b194b`
- **Toolchain:** `leanprover/lean4:v4.37.0`
- **New Lean modules (only new files added; zero edits to existing files):**
  1. `PhysProof/Foundations/Pregeometry/BenincasaDowkerTwoDimensionalIntegrals.lean` (734 lines)
  2. `PhysProof/Foundations/Pregeometry/BenincasaDowkerTwoDimensionalLimit.lean` (2171 lines)
  3. `PhysProof/Foundations/Pregeometry/BenincasaDowkerTwoDimensionalDAlembertian.lean` (2349 lines)

## 2. Placeholder to Retire on Integration
- **Target placeholder in `PhysProof/Foundations/Pregeometry/BenincasaDowkerAction.lean`:**
  - `opaque BDActionContinuumLimitHolds : Prop`
  - `axiom BDActionContinuumLimitHolds.placeholder : BDActionContinuumLimitHolds`
  - `theorem bdAction_continuum_limit : BDActionContinuumLimitHolds := BDActionContinuumLimitHolds.placeholder`
- **Recommended landing action:** Drop the opaque placeholder and `bdAction_continuum_limit` (which have zero downstream callers; redirecting inside `BenincasaDowkerAction.lean` to `BenincasaDowkerTwoDimensionalLimit` would create a circular import since `BenincasaDowkerTwoDimensionalLimit` imports `BenincasaDowkerAction`), register `assert_axiom_retired "PhysProof.Pregeometry.BDActionContinuumLimitHolds.placeholder"` in `PhysProof/Validation/RootGates.lean`, and remove `"BDActionContinuumLimitHolds.placeholder"` from `PhysProof/Axioms/AxiomLists.lean` (line 64) and `formalization.yaml` (line 164). Clearly document that curved 2D manifolds and $d > 2$ remain open; do **not** claim the general curved $d$-dimensional limit is discharged.

## 3. Exact Lean Statements of Main Proved Theorems

### 3.1 `BenincasaDowkerTwoDimensionalIntegrals.lean`
- `integral_bdKernel2d_double (m : ℕ) : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * bdKernel2d m (x * y)) = -((1 : ℝ) / ((m : ℝ) + 2))`
- `integral_bds2011_kernel (r : ℝ) : r - 2 * r ^ 2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * bdsExpKernel (r * x * y)) = 1 - Real.exp (-r)`
- `tsum_integral_poisson_binomWeight (r : ℝ≥0) (k : ℕ) : (∑' m : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m k (x * y))) = (r : ℝ) ^ 2 * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * (((r : ℝ) * (x * y)) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * (x * y))))`

### 3.2 `BenincasaDowkerTwoDimensionalLimit.lean`
Directly evaluates `PhysProof.Pregeometry.benincasaDowkerAction 2 2` on the finite random causal set `SprinkledPoint (sprinkledFinset ω)` ordered by Minkowski `Precedes`, integrated against `MyrheimMeyerPoisson.poissonLaw D (intensity D density)` and `PoissonSpatial.finiteVolumeLaw`:

- **Exact connection to `benincasaDowkerAction 2 2`:**
  ```lean
  def causalSetAction2d (S : Finset Event) : ℝ :=
    @benincasaDowkerAction (SprinkledPoint S)
      (sprinkledPointCausalSet S)
      (Classical.decEq _)
      (sprinkledPointFintype S)
      (Classical.decRel _)
      2 2

  theorem causalSetAction2d_eq (S : Finset Event) :
      causalSetAction2d S =
        (S.card : ℝ) - 2 * causalSetIntervalCount 0 S +
          4 * causalSetIntervalCount 1 S - 2 * causalSetIntervalCount 2 S
  ```
- **Measurability, integrability, region containment, and a.e. noncollision:**
  - `measurable_sprinkledIntervalCount (k : ℕ) : Measurable (sprinkledIntervalCount k)`
  - `measurable_sprinkledAction : Measurable sprinkledAction`
  - `integrable_sprinkledIntervalCount (D : Diamond) (r : ℝ≥0) (k : ℕ) : Integrable (sprinkledIntervalCount k) (poissonLaw D r)`
  - `integrable_sprinkledAction (D : Diamond) (r : ℝ≥0) : Integrable sprinkledAction (poissonLaw D r)`
  - `sprinkledFinset_subset_region_ae (D : Diamond) (r : ℝ≥0) : ∀ᵐ ω ∂poissonLaw D r, ∀ p : SprinkledPoint (sprinkledFinset ω), p.val ∈ D.region`
  - `sprinkledPoint_card_eq_count_ae (D : Diamond) (r : ℝ≥0) : ∀ᵐ ω ∂poissonLaw D r, @Fintype.card (SprinkledPoint (sprinkledFinset ω)) (sprinkledPointFintype _) = ω.1`
  - `expected_sprinkledElementCount (D : Diamond) (r : ℝ≥0) : (∫ ω, ((sprinkledFinset ω).card : ℝ) ∂poissonLaw D r) = (r : ℝ)`
  - `expected_sprinkledAction_eq_alternating_sum (D : Diamond) (r : ℝ≥0) : (∫ ω, sprinkledAction ω ∂poissonLaw D r) = (∫ ω, ((sprinkledFinset ω).card : ℝ) ∂poissonLaw D r) - 2 * (∫ ω, sprinkledIntervalCount 0 ω ∂poissonLaw D r) + 4 * (∫ ω, sprinkledIntervalCount 1 ω ∂poissonLaw D r) - 2 * (∫ ω, sprinkledIntervalCount 2 ω ∂poissonLaw D r)`
- **Exact fixed-$n$ expectation (Brightwell's theorem, BDS 2011 Eq. 2.1):**
  - `expected_fixedSizeIntervalCount_add_two (D : Diamond) (m k : ℕ) : (∫ x, fixedSizeIntervalCount (m + 2) k x ∂D.iidLaw (m + 2)) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m k (x * y)`
  - `expected_fixedSizeAction_pos (D : Diamond) {n : ℕ} (hn : 1 ≤ n) : (∫ x, fixedSizeAction n x ∂D.iidLaw n) = 1`
  - `expected_sprinkledAction_given_size (D : Diamond) {r : ℝ≥0} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) : (∫ ω, sprinkledAction ω ∂ProbabilityTheory.cond (poissonLaw D r) ({n} ×ˢ (Set.univ : Set (ℕ → Event)))) = 1`
  - `expected_sprinkledAction_conditioned_nonempty (D : Diamond) {r : ℝ≥0} (hr : 0 < r) : (∫ ω, sprinkledAction ω ∂ProbabilityTheory.cond (poissonLaw D r) (Set.Ici 1 ×ˢ (Set.univ : Set (ℕ → Event)))) = 1`
- **Exact Poisson interval counts and finite-density expectation (BDS 2011 Eq. 2.2–2.4):**
  - `expected_sprinkledIntervalCount (D : Diamond) (r : ℝ≥0) (k : ℕ) : (∫ ω, sprinkledIntervalCount k ω ∂poissonLaw D r) = (r : ℝ) ^ 2 * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * (((r : ℝ) * (x * y)) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * (x * y))))`
  - `expected_sprinkledAction (D : Diamond) (r : ℝ≥0) : (∫ ω, sprinkledAction ω ∂poissonLaw D r) = 1 - Real.exp (-(r : ℝ))`
  - `expected_sprinkledAction_density (D : Diamond) (density : ℝ≥0) : (∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density)) = 1 - Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region))`
  - `expected_sprinkledAction_finiteVolume (D : Diamond) (density : ℝ≥0) : (∫ ω, sprinkledAction ω ∂PoissonSpatial.finiteVolumeLaw density ((volume : Measure Event).restrict D.region)) = 1 - Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region))`
- **Continuum limits, Glaser factor-of-2 bridge, and vanishing bulk curvature density:**
  - `expected_sprinkledAction_tendsto (D : Diamond) : Tendsto (fun density : ℝ≥0 => ∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density)) atTop (nhds 1)`
  - `expected_sprinkledAction_finiteVolume_tendsto (D : Diamond) : Tendsto (fun density : ℝ≥0 => ∫ ω, sprinkledAction ω ∂PoissonSpatial.finiteVolumeLaw density ((volume : Measure Event).restrict D.region)) atTop (nhds 1)`
  - `bd2d_glaser_factor_two : -bdAlpha 2 = 2 * bdElementCoefficient 2 ∧ -(bdBeta 2 * glaserCoefficient 2 1) = 2 * bdCoefficient 2 0 ∧ -(bdBeta 2 * glaserCoefficient 2 2) = 2 * bdCoefficient 2 1 ∧ -(bdBeta 2 * glaserCoefficient 2 3) = 2 * bdCoefficient 2 2`
  - `expected_bdgAction2d_tendsto (D : Diamond) : Tendsto (fun density : ℝ≥0 => ∫ ω, 2 * sprinkledAction ω ∂poissonLaw D (intensity D density)) atTop (nhds 2)`
  - `expected_sprinkledAction_per_expected_element_vanishes (D : Diamond) : ∀ ε : ℝ, 0 < ε → ∃ ρ₀ : ℝ≥0, 0 < ρ₀ ∧ ∀ density : ℝ≥0, ρ₀ ≤ density → |∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density)| ≤ ε * ((density : ℝ) * (volume : Measure Event).real D.region)`
  - `diamond_region_volume_real (D : Diamond) : (volume : Measure Event).real D.region = D.widthU * D.widthV / 2`
  - `expected_sprinkledAction_per_volume_vanishes_large_diamond (density : ℝ≥0) : ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → |∫ ω, sprinkledAction ω ∂poissonLaw (symmetricDiamond L hL) (intensity (symmetricDiamond L hL) density)| ≤ ε * (volume : Measure Event).real (symmetricDiamond L hL).region`
- **Non-degeneracy, single-realization fluctuation controls, and headline bundle:**
  - `sprinkledAction_twoPoint_zero_prob`, `sprinkledAction_twoPoint_two_prob`, `sprinkledAction_twoPoint_fluctuates`
  - `single_realization_controls`, `single_realization_controls_pos`
  - `expected_sprinkledAction_tilted_control` (boosted/tilted diamond of volume `12`)
  - `bdAction2d_flat_diamond_continuum_limit : BDAction2dFlatDiamondContinuumLimit`

### 3.3 `BenincasaDowkerTwoDimensionalDAlembertian.lean`
Directly evaluates `orderIntervalCount` on the augmented random causal set `insert D.future (sprinkledFinset ω)` for the Benincasa–Dowker (2010) 2D discrete wave operator $B^{(2)}_\rho \phi(x) = 2\rho(-\phi(x) + 2\sum_{L_0}\phi - 4\sum_{L_1}\phi + 2\sum_{L_2}\phi)$:

- `tipLayerSum_eq_finset_sum`, `measurable_dalembertianLayerSum`, `measurable_discreteDAlembertian2d`, `integrable_dalembertianLayerSum`, `integrable_discreteDAlembertian2d`
- `expected_dalembertianLayerSum (D : Diamond) (r : ℝ≥0) (k : ℕ) {phi : Event → ℝ} (hphi : Continuous phi) : (∫ ω, dalembertianLayerSum D k phi ω ∂poissonLaw D r) = (r : ℝ) * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, phi (D.place (1 - s, 1 - t)) * (((r : ℝ) * (s * t)) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * (s * t))))`
- `expected_discreteDAlembertian2d_integral`, `expected_discreteDAlembertian2d_ibp`
- `expected_discreteDAlembertian2d_tendsto (D : Diamond) (F : DiamondTestField D) : Tendsto (fun density : ℝ≥0 => ∫ ω, discreteDAlembertian2d D density F.phi ω ∂poissonLaw D (intensity D density)) atTop (nhds F.boxAtTip)`
- `expected_discreteDAlembertian2d_finiteVolume_tendsto (D : Diamond) (F : DiamondTestField D)`
- **General boost-invariant Minkowski wave-operator bridge (any `Diamond` + `ContDiffAt ℝ 2 F.phi D.future`):**
  ```lean
  theorem DiamondTestField.minkowskiBox_eq_boxAtTip {D : Diamond} (F : DiamondTestField D)
      (hC2 : ContDiffAt ℝ 2 F.phi D.future) :
      -deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
        deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2 =
      F.boxAtTip

  theorem expected_discreteDAlembertian2d_tendsto_minkowskiBox (D : Diamond)
      (F : DiamondTestField D) (hC2 : ContDiffAt ℝ 2 F.phi D.future) :
      Tendsto
        (fun density : ℝ≥0 =>
          ∫ ω, discreteDAlembertian2d D density F.phi ω ∂poissonLaw D (intensity D density))
        atTop
        (nhds (-deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
          deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2))
  ```
- **Constant-field flat-space scalar-curvature check ($B^{(2)}_\rho c \to 0$) & fluctuation controls:**
  - `expected_discreteDAlembertian2d_const`, `expected_discreteDAlembertian2d_const_tendsto`
  - `discreteDAlembertian2d_empty_eq`, `discreteDAlembertian2d_const_fluctuates`
- **Concrete witnesses (both symmetric and boosted diamonds):**
  - `diamondQuarticField (D : Diamond)`, `diamondQuarticField_contDiffAt`
  - `tiltedDiamond_quarticField_dalembertian_tendsto` (converges to `-2/3` on `tiltedDiamond` of volume `12`)
  - `quarticWaveField`, `quarticWaveField_boxAtTip`, `quarticWaveField_minkowskiBox_matches`, `quarticWaveField_dalembertian_tendsto` (converges to `-16` on `unitDiamond`)

## 4. Verification Output (Verbatim)

### 4.1 11 Root Linters (`#lint only ...`)
```text
-- Found 0 errors in 29 declarations (plus 46 automatically generated ones) in PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals with 11 linters

-- All linting checks passed!
-- Found 0 errors in 108 declarations (plus 101 automatically generated ones) in PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit with 11 linters

-- All linting checks passed!
-- Found 0 errors in 86 declarations (plus 98 automatically generated ones) in PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian with 11 linters

-- All linting checks passed!
```

### 4.2 `#ratchet_simp_and_mathlib_instances` Direct Module Probe
```text
PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals: simpEntries=0 instEntries=0
PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit: simpEntries=0 instEntries=0
PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian: simpEntries=0 instEntries=0
```
(`set_option genInjectivity false in` + `set_option genSizeOf false in` applied on both `SprinkledPoint` and `DiamondTestField`; zero global `@[simp]` lemmas and zero global instances.)

### 4.3 `check_lean_hygiene.py` Output
```text
Lean hygiene gate FAILED: 3 violation(s) across 3 project .lean files (337 protected Apache files) in 0.21s:
  [barrel_completeness] 3 finding(s):
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit` — would bypass root gates!)
```
Zero in-file hygiene violations; only the expected `[barrel_completeness]` entries because `PhysProof/All.lean` is not edited on this branch. Compiler warnings on all three modules: `0`.

### 4.4 Verbatim `#print axioms` Output
```text
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals.integral_bdKernel2d_double' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals.integral_bds2011_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals.tsum_integral_poisson_binomWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.causalSetAction2d_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.measurable_sprinkledAction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.integrable_sprinkledAction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_fixedSizeIntervalCount_add_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_fixedSizeAction_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledIntervalCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_bds2011_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_finiteVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_conditioned_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_finiteVolume_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bd2d_glaser_factor_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_bdgAction2d_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_per_expected_element_vanishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.diamond_region_volume_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_per_volume_vanishes_large_diamond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.single_realization_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.single_realization_controls_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.sprinkledFinset_subset_region_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.sprinkledPoint_card_eq_count_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledElementCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_eq_alternating_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.sprinkledAction_twoPoint_zero_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.sprinkledAction_twoPoint_two_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.sprinkledAction_twoPoint_fluctuates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.expected_sprinkledAction_tilted_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.tipLayerSum_eq_finset_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.measurable_dalembertianLayerSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.measurable_discreteDAlembertian2d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.integrable_dalembertianLayerSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.integrable_discreteDAlembertian2d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_fixedSizeTipLayerSum_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_dalembertianLayerSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_ibp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_finiteVolume_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.DiamondTestField.minkowskiBox_eq_boxAtTip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_const_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.discreteDAlembertian2d_empty_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.discreteDAlembertian2d_const_fluctuates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.diamondQuarticField_contDiffAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.tiltedDiamond_quarticField_dalembertian_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.quarticWaveField_boxAtTip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.quarticWaveField_minkowskiBox_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.quarticWaveField_dalembertian_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 5. Independent Blind Review Summary & Resolutions
An independent blind reviewer (`Gemini Neon (XHigh)`) audited all three modules against `BenincasaDowkerAction.lean`, the `MyrheimMeyer*` / `PoissonSpatial*` stack, and Benincasa–Dowker (2010), Benincasa–Dowker–Schmitzer (2011), and Buck–Dowker–Jubb–Surya (2015).

- **Critical / Blocking findings:** None (0 soundness bugs, 0 vacuous premises, 0 Bochner `0`-integral traps, 0 sign/Jacobian errors, 0 escape hatches, 0 edits to off-limits files).
- **Moderate findings — all resolved in `cd8ecae6`:**
  1. **General Minkowski d'Alembertian bridge (`DAlembertian.lean`):** Added `DiamondTestField.minkowskiBox_eq_boxAtTip` and `expected_discreteDAlembertian2d_tendsto_minkowskiBox`, proving via second-order Fréchet derivatives and Schwarz symmetry (`ContDiffAt.isSymmSndFDerivAt`) that `F.boxAtTip = -∂_t^2 φ + ∂_x^2 φ` at `D.future` for **every** 2D diamond `D` (including arbitrary boosts/tilts) and every `C^2`-at-tip `DiamondTestField D`, plus arbitrary-diamond `diamondQuarticField` and boosted `tiltedDiamond_quarticField_dalembertian_tendsto`.
  2. **Dowker–Glaser `d = 2` factor-of-2 bridge (`Limit.lean`):** Added `bd2d_glaser_factor_two` proving `-bdAlpha 2 = 2 * bdElementCoefficient 2` and `-(bdBeta 2 * glaserCoefficient 2 (k + 1)) = 2 * bdCoefficient 2 k` for `k = 0, 1, 2`.
  3. **Constant-field curvature check, `finiteVolumeLaw` corollary & fluctuation control (`DAlembertian.lean`):** Added `expected_discreteDAlembertian2d_const` (`= 2 ρ c (ρ V - 1) e^{-ρ V}`), `expected_discreteDAlembertian2d_const_tendsto` (`→ 0`), `expected_discreteDAlembertian2d_finiteVolume_tendsto`, `discreteDAlembertian2d_empty_eq`, and `discreteDAlembertian2d_const_fluctuates`, and removed 2 dead local `rfl` bindings.
  4. **Absolute-value density bounds & 2-point fluctuation bundle (`Limit.lean`):** Upgraded `expected_sprinkledAction_per_expected_element_vanishes` and `expected_sprinkledAction_per_volume_vanishes_large_diamond` to `|∫ ...| ≤ ...`, and added `single_realization_controls_pos` bundling `sprinkledAction_twoPoint_fluctuates`.
- **Root-gate ratchet catch (resolved in `cd8ecae6`):** Direct `simpExtension` inspection detected 2 auto-generated global simp lemmas (`*.mk.sizeOf_spec`, `*.mk.injEq`) and 1 `*._sizeOf_inst` per `structure`. Adding `set_option genInjectivity false in` + `set_option genSizeOf false in` brought all three modules to `simpEntries=0 instEntries=0`.

## 6. Scope & Remaining Gaps (Honest Boundaries)
- **Covered:**
  - Exact fixed-$n$ expectation (`1` for $n \ge 1$) and exact Poisson interval expectations $\mathbb{E}_\rho[N_k]$ on any flat 2D Minkowski causal diamond `D` (arbitrary past/future timelike endpoints, including boosted/tilted diamonds).
  - Exact finite-density expectation $\mathbb{E}_\rho[S^{(2)}] = 1 - e^{-\rho V}$ of `benincasaDowkerAction 2 2` on the actual Poisson-sprinkled causal set, continuum limits `1` (BD 2010 / BDS 2011) and `2` (BDG / BDJS 2015 joint term), and vanishing bulk curvature density as $\rho \to \infty$ or $V \to \infty$.
  - Exact expectation and $\rho \to \infty$ continuum limit of the 2D flat-space discrete d'Alembertian $B^{(2)}_\rho \phi(D.\text{future}) \to (-\partial_t^2 + \partial_x^2)\phi(D.\text{future})$ for `C^2`-at-tip `DiamondTestField`s (plus exact exponential vanishing on constant fields).
  - Single-realization fluctuation controls proving that individual sprinklings fluctuate away from the mean.
- **Not covered:**
  - Curved 2D Lorentzian manifolds (non-zero Ricci scalar $R \neq 0$) and Riemann normal-coordinate curvature expansions.
  - Higher dimensions ($d = 4$ or general $d \ge 3$ Benincasa–Dowker–Glaser action and d'Alembertian).
  - General non-diamond 2D causally convex regions (BDS 2011 Euler-characteristic $F - E + V$ corner theorem for null-tiled polygons).
  - Variance, almost-sure convergence, or non-local smearing scale $\ell_k$ (the unsmeared discrete action and d'Alembertian have diverging variance as $\rho \to \infty$; only the expectation converges).
  - Test fields whose past-null boundary derivatives on the diamond's past edges do not vanish (except constant fields, handled directly).

## 7. Exact Integration Snippets

### 7.1 `PhysProof/All.lean` (alphabetical, right after `BenincasaDowkerAction`)
```lean
import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian
import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit
```

### 7.2 `references.bib` (verified primary records)
`BenincasaDowker2010` is already present in `references.bib`. Add:
```bibtex
@article{BenincasaDowkerSchmitzer2011,
  author        = {Benincasa, Dionigi M. T. and Dowker, Fay and Schmitzer, Bernhard},
  title         = {The Random Discrete Action for 2-Dimensional Spacetime},
  journal       = {Classical and Quantum Gravity},
  volume        = {28},
  number        = {10},
  pages         = {105018},
  year          = {2011},
  eprint        = {1011.5191},
  archivePrefix = {arXiv},
  primaryClass  = {gr-qc},
  doi           = {10.1088/0264-9381/28/10/105018},
  url           = {https://doi.org/10.1088/0264-9381/28/10/105018}
}

@article{BuckDowkerJubbSurya2015,
  author        = {Buck, Michel and Dowker, Fay and Jubb, Ian and Surya, Sumati},
  title         = {Boundary Terms for Causal Sets},
  journal       = {Classical and Quantum Gravity},
  volume        = {32},
  number        = {20},
  pages         = {205004},
  year          = {2015},
  eprint        = {1502.05388},
  archivePrefix = {arXiv},
  primaryClass  = {gr-qc},
  doi           = {10.1088/0264-9381/32/20/205004},
  url           = {https://doi.org/10.1088/0264-9381/32/20/205004}
}
```

### 7.3 `PhysProof/Validation/TagRegistry.lean`
Import `PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit` and `PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian`, and claim fresh `PP-XXXX` / `PP-YYYY` IDs via `physproof-coord claim-pp --count 2` at landing time. All comments below are strictly `<= 24` chars, and all project premise heads are witnessed (`#probe_headline_premises`: `245 headlines probed: 0 refutable, 0 bumped-universe, 156/156 project premise heads witnessed`; `assert_headline_premises_witnessed` passes):
```lean
add_to_phys_tag "PP-XXXX" "2D BD action limit" PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit
add_to_lit_ref BIB "BenincasaDowker2010" "2D BD action" PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit
add_to_lit_ref BIB "BenincasaDowkerSchmitzer2011" "2D diamond mean 1-e^-r" PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit
add_to_lit_ref BIB "BuckDowkerJubbSurya2015" "2D joint term 2" PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit

add_to_phys_tag "PP-YYYY" "2D BD d'Alembertian" PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox
add_to_lit_ref BIB "BenincasaDowker2010" "2D discrete box limit" PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox

register_nontrivial_witness
  PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.DiamondTestField
  PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.quarticWaveField
  PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.quarticWaveField_boxAtTip
  "quartic wave test field (t^2 - x^2)^2 on unitDiamond with Box phi = -16 at the tip"

assert_premises_not_refutable PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit
assert_premises_not_refutable PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox
```

### 7.4 `PhysProof/Validation/HeadlineScopeLedger.lean`
Evidence tier: **`E0`** (pure mathematical physics / probability theory; no measured physical data). All text limits verified (`grade <= 60`, `source <= 200`, `not_verified <= 160`):
```lean
headline_scope PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit
  (pillar := "gravity-holography")
  (source := "Benincasa-Dowker (2010) / Benincasa-Dowker-Schmitzer (2011) / Buck-Dowker-Jubb-Surya (2015): exact mean 1 - exp(-rho V) -> 1 (and 2 with Glaser factor) of 2D BD action on Poisson-sprinkled diamonds.")
  (grade := special_case "flat 2D diamond Poisson mean -> 1 (Glaser -> 2)")
  (axioms := [])
  (not_verified := "Curved 2D or d>2 spacetimes, general non-diamond regions, variance/a.s. convergence, and smeared non-local damping.")

headline_scope PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox
  (pillar := "gravity-holography")
  (source := "Benincasa-Dowker (2010): mean of the 2D discrete causal-set d'Alembertian over Poisson sprinklings on any flat 2D diamond converges to (-d_t^2 + d_x^2) phi at the future tip.")
  (grade := special_case "flat 2D diamond mean B^(2) phi -> Box phi at tip")
  (axioms := [])
  (not_verified := "Curved 2D or d>2 spacetimes, fields not vanishing on the past null edges (except constants), and variance/a.s. convergence.")
```

### 7.5 `PhysProof/Validation/RootGates.lean`
- Add `assert_pure_kernel` for `bdAction2d_flat_diamond_continuum_limit`, `expected_sprinkledAction_tendsto`, `expected_bdgAction2d_tendsto`, `bd2d_glaser_factor_two`, `single_realization_controls_pos`, `expected_discreteDAlembertian2d_tendsto_minkowskiBox`, and `expected_discreteDAlembertian2d_const_tendsto`.
- When dropping `BDActionContinuumLimitHolds.placeholder` in `BenincasaDowkerAction.lean`, add `assert_axiom_retired "PhysProof.Pregeometry.BDActionContinuumLimitHolds.placeholder"` in `RootGates.lean`, remove `"BDActionContinuumLimitHolds.placeholder"` from `PhysProof/Axioms/AxiomLists.lean` (line 64) and `formalization.yaml` (line 164), and decrement the live axiom pin by 1.

### 7.6 `docs/ATLAS.md`
```markdown
| `PP-XXXX` | `gravity-holography` | `PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit.bdAction2d_flat_diamond_continuum_limit` | `special_case` | **`0`** | flat 2D diamond Poisson mean -> 1 (Glaser -> 2) (Benincasa-Dowker (2010) / Benincasa-Dowker-Schmitzer (2011) / Buck-Dowker-Jubb-Surya (2015): exact mean 1 - exp(-rho V) -> 1 (and 2 with Glaser factor) of 2D BD action on Poisson-sprinkled diamonds.) |
| `PP-YYYY` | `gravity-holography` | `PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian.expected_discreteDAlembertian2d_tendsto_minkowskiBox` | `special_case` | **`0`** | flat 2D diamond mean B^(2) phi -> Box phi at tip (Benincasa-Dowker (2010): mean of the 2D discrete causal-set d'Alembertian over Poisson sprinklings on any flat 2D diamond converges to (-d_t^2 + d_x^2) phi at the future tip.) |
```

## 8. Per-Module Dossier Page Texts (Explicit Hypotheses & Limits)

### 8.1 `PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals`
- **`plain_thesis`:** Evaluates the two-dimensional polynomial and exponential kernel integrals and Poisson–binomial series interchange underlying the flat-diamond Benincasa–Dowker mean.
- **`formal_envelope`:** Assuming nonnegative Poisson intensity `r` and natural indices `m, k`, proves exact unit-square integrals `-(1 / (m + 2))` and `1 - exp(-r)` plus Fubini–Tonelli interchange for expected interval counts.
- **`proof_engine`:** Elementary real calculus, dominated convergence, and Fubini–Tonelli integration on `[0, 1]^2`.
- **`limits`:** Pure calculus and measure-theoretic integration identities (`E0`); does not by itself construct a causal set or sprinkling law (those live in `BenincasaDowkerTwoDimensionalLimit`).

### 8.2 `PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit`
- **`plain_thesis`:** If events follow a uniform Poisson sprinkling in any flat 2D causal diamond of volume `V`, the mean Benincasa–Dowker action equals `1 - exp(-rho V)`, tending to `1` (or `2` with the Dowker–Glaser factor) while bulk densities vanish.
- **`formal_envelope`:** Evaluates `benincasaDowkerAction` on `poissonLaw` and `finiteVolumeLaw` for every diamond `D`. Assuming `n >= 1` or nonempty conditioning at `r > 0`, the mean is `1`, while two-point sprinklings take `0` and `2` positively.
- **`proof_engine`:** Conditional iid integrals, Poisson series interchange, and exact kernel cancellation.
- **`limits`:** Flat two-dimensional causal diamonds only (`E0`). Does not prove curved two-dimensional manifolds, four-dimensional or general `d > 2` spacetimes, non-diamond causally convex regions, variance bounds, almost-sure convergence, or non-local smearing.

### 8.3 `PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian`
- **`plain_thesis`:** If a field is twice differentiable at a flat 2D diamond's tip, has globally continuous null derivatives, and has `phi`, `ft`, `fst` vanishing on the entire past null lines, its mean discrete d'Alembertian tends to `(-d_t^2 + d_x^2) phi`.
- **`formal_envelope`:** Holds for every boosted 2D diamond `D`, `DiamondTestField D` (global continuity of `ft, fst, fsst, fsstt` and full past-null-line vanishing), and `ContDiffAt ℝ 2 F.phi D.future`; constant fields vanish exponentially.
- **`proof_engine`:** Null-coordinate integration by parts and dominated convergence over Poisson sprinklings.
- **`limits`:** Flat two-dimensional diamonds only (`E0`). Requires global `ℝ²` mixed regularity (`fsstt` continuous) and entire past-null-line vanishing of `phi`, `ft`, and `fst` for non-constant fields, and proves expectation convergence only (the unsmeared discrete d'Alembertian has diverging variance as `rho -> ∞`).

### 8.4 `PhysProof.Foundations.Pregeometry.BenincasaDowkerAction` (Update Note)
- Update `open_next_step` and `audit_notes` on landing: the 2D flat-diamond expectation continuum limit (and 2D flat-space discrete d'Alembertian limit) are now proved in `BenincasaDowkerTwoDimensionalLimit` and `BenincasaDowkerTwoDimensionalDAlembertian` with zero custom axioms, leaving curved 2D and $d > 2$ continuum limits open.

## 9. Chronicle Milestone Draft (`chronicle/milestones.json`)
Schema-validated against `chronicle_build.validate_chronicle_source` (refresh `date_utc`, `commits`, `metrics`, `deltas`, `pp_tags`, and `worker_rev` at merge time):

```json
{
  "id": "benincasa-dowker-2d-continuum-limit",
  "short_label": "2D discrete gravity action limit",
  "date_utc": "2026-12-27T00:25:00Z",
  "title": "Average 2D Benincasa-Dowker action and wave operator reach their continuum limits",
  "summary": "If events are scattered at random by a Poisson process into any flat two-dimensional causal diamond of volume V, the average Benincasa-Dowker action of the resulting random causal set equals 1 - exp(-rho V) at every density rho, and equals 1 exactly when conditioned on at least one point. As density grows without bound, the average tends to 1 (and to 2 under the Dowker-Glaser normalization, matching the two-dimensional corner boundary term), while the average action per expected element and per large-diamond volume vanish, matching flat space with zero curvature. Single realizations still fluctuate: on two-point sprinklings, both 0 and 2 occur with positive probability. In the same setting, the average two-dimensional discrete d'Alembertian at the diamond's future tip converges to the continuum Minkowski wave operator (-d_t^2 + d_x^2) phi for every boosted or scaled diamond if the field is twice differentiable at the tip and vanishes, together with its required past-directed null derivatives in DiamondTestField (ft and fst, with globally continuous mixed derivatives), on the entire past null lines; separately, it vanishes exponentially on constant fields. Retiring the placeholder axiom BDActionContinuumLimitHolds.placeholder removes an unproved claim while the general curved-space continuum limit, higher dimensions, non-diamond regions, and almost-sure or variance convergence stay open.",
  "commits": {
    "physproof": "cd8ecae6b35e7681db602a4ea8cf4037389b194b",
    "physproof_system": "c6d328975abadedabcbec203c563f55ad07be1d2",
    "physproof_live": "990107ae387d6f61ee97d7ab8094073b163454ae"
  },
  "toolchain": "leanprover/lean4:v4.37.0",
  "worker_rev": "0.19.81",
  "audit_verdict": {
    "status": "PASS",
    "lean_audit": "All three new 2D Benincasa-Dowker modules build with zero warnings on stock Lean v4.37.0, pass all 11 root linters with 0 errors across 223 declarations (+ 245 auto-generated), emit 0 global simp lemmas and 0 global instances, and pass #probe_headline_premises and assert_headline_premises_witnessed (245 headlines probed: 0 refutable, 0 bumped-universe, 156/156 project premise heads witnessed). An independent blind reviewer audited the branch before handover and all four moderate findings were resolved and re-verified.",
    "escape_hatches": 0,
    "print_axioms": "All 54 checked theorems across the three modules depend strictly on [propext, Classical.choice, Quot.sound] with zero custom axioms and zero sorry."
  },
  "metrics": {
    "dual_b3_e3": 2,
    "b3_edges": 19,
    "e3_modules": 33,
    "e3_witnesses": 659,
    "whole_headlines": 142,
    "deep_dossiers": 1919,
    "live_axioms": 58,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 4,
    "val_404_dois": 0,
    "wasm_proofs": 146
  },
  "deltas": {
    "dual_b3_e3": 0,
    "b3_edges": 0,
    "e3_modules": 0,
    "e3_witnesses": 0,
    "whole_headlines": 0,
    "deep_dossiers": 3,
    "live_axioms": -1,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 0,
    "val_404_dois": 0,
    "wasm_proofs": 0
  },
  "touched_modules": {
    "added": [
      "PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian",
      "PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals",
      "PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit"
    ],
    "b3_promoted": [],
    "e3_promoted": [],
    "dual_b3_e3": [],
    "refactored_or_repaired": [
      "PhysProof.Foundations.Pregeometry.BenincasaDowkerAction"
    ],
    "root_gates": [
      "PhysProof.Validation.RootGates"
    ]
  },
  "pp_tags": [],
  "rtl_blocks": [],
  "eb_migrations": [],
  "adversarial_audit_catches": [
    {
      "id": "bd2d-minkowski-box-bridge",
      "title": "Discrete d'Alembertian limit initially checked Minkowski wave operator only on one unboosted polynomial",
      "module": "PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian",
      "severity": "moderate",
      "caught_before_merge": true,
      "rejected_shortcut": "Defining boxAtTip in diamond null coordinates and checking equality with (-d_t^2 + d_x^2) phi only for a single quartic field on the unit diamond.",
      "kernel_fix": "Proved DiamondTestField.minkowskiBox_eq_boxAtTip and expected_discreteDAlembertian2d_tendsto_minkowskiBox via second-order Frechet derivatives and Schwarz symmetry for arbitrary boosted 2D diamonds."
    },
    {
      "id": "bd2d-glaser-factor-bridge",
      "title": "Factor-of-2 Glaser boundary limit lacked formal algebraic link to bdAlpha/bdBeta/glaserCoefficient",
      "module": "PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit",
      "severity": "moderate",
      "caught_before_merge": true,
      "rejected_shortcut": "Multiplying sprinkledAction by literal 2 without proving equality with the d=2 Dowker-Glaser coefficient definitions in BenincasaDowkerAction.lean.",
      "kernel_fix": "Proved bd2d_glaser_factor_two connecting -bdAlpha 2 and -(bdBeta 2 * glaserCoefficient 2 (k+1)) to 2 * bdElementCoefficient 2 and 2 * bdCoefficient 2 k for k = 0, 1, 2."
    },
    {
      "id": "bd2d-auto-simp-ratchet",
      "title": "New structure declarations emitted auto-generated global sizeOf_spec and mk.injEq simp lemmas",
      "module": "PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit",
      "severity": "high",
      "caught_before_merge": true,
      "rejected_shortcut": "Leaving default structure elaboration, which would add 4 global simp entries and exceed RootGates globalSimpAllCeiling.",
      "kernel_fix": "Added set_option genInjectivity false and set_option genSizeOf false on SprinkledPoint and DiamondTestField, verified 0 simp and 0 instance entries across all three modules."
    }
  ],
  "links": [],
  "feed": {
    "tag": "PHYSICS",
    "title": "Random discrete gravity averages out to the flat-space continuum.",
    "text": "In flat 2D diamonds, the mean action reaches its continuum limit; the wave operator matches for fields vanishing with their null derivatives on past null lines, and separately for constants. After removing the placeholder, the general curved limit stays open."
  }
}
```
