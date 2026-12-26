/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Tightness from Uniform Second Moments (Mitoma-Chebyshev)

Proves that a family of probability measures on `Configuration E` with
uniform second moment bounds is tight.

## Main results

- `configuration_tight_of_uniform_second_moments` — the full criterion (0 sorries)

## Key intermediate results

- `DyninMityaginSpace.instBaireSpace` — DM spaces are Baire spaces
  (countable seminorms → pseudometrizable, completeness → Baire)
- `dm_sequentialSpace` — DM spaces are sequential (first countable from
  countably generated uniformity)
- `lowerSemicontinuous_second_moment` — `f ↦ ∫ (ω f)² dμ` is lower
  semicontinuous (sequential Fatou via `lintegral_liminf_le`)
- `uniform_bound_from_pointwise` — Banach-Steinhaus / barrel theorem:
  pointwise bounded second moments → uniform seminorm bound
- `coordBox_isCompact` — compactness of coordinate boxes as closed subsets
  of the continuous image of a compact product box (Tychonoff + DM reconstruction)
-/

module

public import GaussianField.Construction
public import Nuclear.DyninMityagin
public import Nuclear.NuclearSpace
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

noncomputable section

namespace GaussianField

open MeasureTheory Filter Topology
open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [hDM : DyninMityaginSpace E]

/-! ## BaireSpace for DyninMityaginSpace -/

/-- A DyninMityaginSpace is a Baire space.

Proof: Countable seminorms → countably generated uniformity → pseudometrizable.
Together with completeness (class field) → completely pseudometrizable → Baire. -/
instance DyninMityaginSpace.instBaireSpace : BaireSpace E := by
  haveI := hDM.h_countable
  letI : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  haveI : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  haveI : (nhds (0 : E)).IsCountablyGenerated := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf hDM.p).mp hDM.h_with]
    exact Filter.iInf.isCountablyGenerated _
  haveI : (uniformity E).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  haveI : CompleteSpace E := hDM.h_completeSpace
  infer_instance

/-! ## Uniform bound from pointwise second moments (barrel theorem) -/

/-! ## Growth bound on basis moments -/

/-! ## Coordinate box -/

/-! ## Chebyshev + union bound -/

/-! ## Main theorem -/

end GaussianField

end
