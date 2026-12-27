/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Lattice Sites — Types and Geometry

Defines lattice site types for both finite (periodic boundary conditions)
and infinite lattices, along with nearest-neighbor structure and ℓ¹ norm.

## Main definitions

- `FinLatticeSites d N` — sites of the discrete torus (ℤ/Nℤ)^d
- `InfLatticeSites d` — sites of ℤ^d
- `latticeNorm` — ℓ¹ norm on ℤ^d
- `neighbors` — nearest neighbors on ℤ^d
- `neighborsFinite` — nearest neighbors with periodic BC
-/

import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Real.Basic

noncomputable section

namespace GaussianField

/-! ## Site types -/

/-- Finite lattice sites: the discrete torus (ℤ/Nℤ)^d with periodic BC. -/
abbrev FinLatticeSites (d : ℕ) (N : ℕ) := Fin d → ZMod N

/-! ## ℓ¹ norm on ℤ^d -/

/-- The ℓ¹ norm on ℤ^d: `∑ i, |x i|`. Used as weight in rapid-decay seminorms. -/
def latticeNorm {d : ℕ} (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, |(x i : ℝ)|

theorem latticeNorm_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ latticeNorm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-! ## Standard basis vectors in ℤ^d -/

/-! ## Nearest neighbors -/

/-! ## Cardinality -/

end GaussianField
