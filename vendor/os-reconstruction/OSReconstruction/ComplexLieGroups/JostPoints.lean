/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import OSReconstruction.ComplexLieGroups.BHWCore
public import OSReconstruction.ComplexLieGroups.GeodesicConvexity
public import OSReconstruction.SCV.IdentityTheorem
public import OSReconstruction.SCV.TotallyRealIdentity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

@[expose] public section

noncomputable section

open Complex Topology Matrix LorentzLieGroup Classical Filter NormedSpace BHW
open scoped Matrix.Norms.Operator

variable {d : ℕ}

namespace BHW

open BHWCore

/-- A real vector is spacelike if its Minkowski norm is positive:
    -ζ₀² + ζ₁² + ... + ζ_d² > 0, i.e., spatial norm exceeds time component. -/
def IsSpacelike (d : ℕ) (ζ : Fin (d + 1) → ℝ) : Prop :=
  ∑ μ, minkowskiSignature d μ * ζ μ ^ 2 > 0

/-- Embed a real configuration as a complex one. -/
def realEmbed (x : Fin n → Fin (d + 1) → ℝ) : Fin n → Fin (d + 1) → ℂ :=
  fun k μ => (x k μ : ℂ)

-- The Wick rotation matrix: exp(-iπ/2 K₁) where K₁ is the boost generator.
-- Entries: Λ_{0,1} = Λ_{1,0} = -i, Λ_{μ,μ} = 1 for μ ≥ 2, all others 0.
noncomputable def wickMatrix (d : ℕ) (hd : 1 ≤ d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun μ ν =>
    if μ = (0 : Fin (d + 1)) ∧ ν = ⟨1, by omega⟩ then -Complex.I
    else if μ = ⟨1, by omega⟩ ∧ ν = (0 : Fin (d + 1)) then -Complex.I
    else if μ = ν ∧ μ ≠ (0 : Fin (d + 1)) ∧ μ ≠ ⟨1, by omega⟩ then 1
    else 0

-- Column simplification: column 0 is nonzero only at row ⟨1,_⟩

-- Column simplification: column ⟨1,_⟩ is nonzero only at row 0

-- Column simplification: for μ ≥ 2, column μ is nonzero only at row μ

-- Support lemma: wickMatrix nonzero implies specific row-column pattern

-- Row lemma: row 0 is nonzero only at column ⟨1,_⟩

-- Row lemma: row ⟨1,_⟩ is nonzero only at column 0

-- Row lemma: for μ ≥ 2, row μ is nonzero only at column μ

-- The Wick rotation preserves the Minkowski metric (componentwise)

-- The Wick rotation has determinant 1

-- The Wick rotation as a ComplexLorentzGroup element

/-- Product-type version of the identity theorem for totally real submanifolds.
    Needed for our forward tube which lives in `Fin n → Fin (d+1) → ℂ`. -/
theorem identity_theorem_totally_real_product
    {D : Set (Fin n → Fin (d + 1) → ℂ)} (hD_open : IsOpen D)
    (hD_conn : IsConnected D)
    {f : (Fin n → Fin (d + 1) → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {V : Set (Fin n → Fin (d + 1) → ℝ)} (hV_open : IsOpen V)
    (hV_ne : V.Nonempty)
    (hV_sub : ∀ x ∈ V, realEmbed x ∈ D)
    (hf_zero : ∀ x ∈ V, f (realEmbed x) = 0) :
    ∀ z ∈ D, f z = 0 :=
  SCV.identity_theorem_totally_real_product hD_open hD_conn hf hV_open hV_ne hV_sub hf_zero

-- Row simplification lemmas for the spatial rotation matrix.

-- The spatial rotation preserves the Minkowski metric.

-- The spatial rotation has determinant 1.
-- Strategy: MᵀηM = η gives det²=1. Then we use a continuous path argument:
-- the family M(t) for t ∈ [0,1] where M(0)=I and M(1)=M is continuous
-- with det(M(t))² = 1, so det is constant = det(I) = 1.
-- We implement this via the matrix equation approach and the intermediate value theorem.

-- The spatial rotation as a ComplexLorentzGroup element.

-- The action of the spatial rotation on a single vector:
-- (R·v)_0 = v_0 (time fixed)
-- (R·v)_1 = c * v_1 + s * v_2  where c = a/r, s = b/r
-- (R·v)_2 = -s * v_1 + c * v_2
-- (R·v)_μ = v_μ  for μ ≥ 3

end BHW

end
