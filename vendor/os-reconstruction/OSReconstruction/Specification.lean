/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import OSReconstruction.Wightman.Reconstruction.Core
public import OSReconstruction.Wightman.Reconstruction.WickRotation.EuclideanPositiveTime
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Input of the chronological core

Core supplies the Schwartz test space and the reflection operations. This file
states the weak scalar data from which the core of the reconstruction works.
All dimensions below are positive spatial dimensions; spacetime has dimension d+1.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped SchwartzMap
open Topology
variable (d : ℕ) [NeZero d]

def OSInnerProduct (S : SchwingerFunctions d) (F G : BorchersSequence d) : ℂ :=
  ∑ n ∈ Finset.range (F.bound + 1),
    ∑ m ∈ Finset.range (G.bound + 1),
      S (n + m) (ZeroDiagonalSchwartz.ofClassical
        ((F.funcs n).osConjTensorProduct (G.funcs m)))

/-- Configurations of `n + m` points in the order of a reflected product. The
times decrease along the first block, increase along the second, and every time
of the first block lies below every time of the second. No sign is required, so
the region is invariant under translations. -/
def ReflectedChronologicalRegion (d n m : ℕ) : Set (NPointDomain d (n + m)) :=
  { x | (∀ i j : Fin n, i < j → splitFirst n m x j 0 < splitFirst n m x i 0) ∧
    (∀ i j : Fin m, i < j → splitLast n m x i 0 < splitLast n m x j 0) ∧
    ∀ (i : Fin n) (j : Fin m), splitFirst n m x i 0 < splitLast n m x j 0 }

/-- The time axis of a rotated frame. A `DirectionalBranch d S R` is what one
rotated time direction must supply to the core of the reconstruction.

The matrix `R` maps the original coordinates to a frame whose time axis is the
chosen direction, and all sources below are written in that frame. The data are
a complex inner product space, a holomorphic family of contractions `evolution`
on the right half-plane, and two families of vectors, `left` and `right`,
indexed by time-ordered test functions in the rotated frame.

The two vectors may differ and nothing here says that the rotated Schwinger
functions are reflection positive. For a rotation-invariant scalar family one
takes `left = right =` the Osterwalder-Schrader vector of the same source. -/
structure DirectionalBranch (d : ℕ) [NeZero d] (S : SchwingerFunctions d)
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) where
  H : Type
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  evolution : ℂ → H →L[ℂ] H
  evolution_norm_le_one : ∀ z : ℂ, 0 < z.re → ‖evolution z‖ ≤ 1
  evolution_differentiableOn : ∀ x y : H,
    DifferentiableOn ℂ (fun z => @inner ℂ H _ x (evolution z y)) {z : ℂ | 0 < z.re}
  left : ∀ n : ℕ, OSReconstruction.euclideanPositiveTimeSubmodule (d := d) n →L[ℂ] H
  right : ∀ n : ℕ, OSReconstruction.euclideanPositiveTimeSubmodule (d := d) n →L[ℂ] H
  /-- Translations of the right source that do not lower the rotated time are
  contractions. -/
  right_translate_norm_le : ∀ (n : ℕ) (v : SpacetimeDim d), 0 ≤ v 0 →
    ∀ f g : OSReconstruction.euclideanPositiveTimeSubmodule (d := d) n,
      (∀ x, g.1 x = f.1 (fun i => x i - v)) → ‖right n g‖ ≤ ‖right n f‖
  /-- The real edge. The matrix element at real time `t` is the Schwinger
  function, evaluated in the original coordinates. This is required only when
  the resulting source is time-ordered in the original coordinates too. -/
  edge : ∀ (n m : ℕ) (f : OSReconstruction.euclideanPositiveTimeSubmodule (d := d) n)
    (g : OSReconstruction.euclideanPositiveTimeSubmodule (d := d) m) (t : ℝ), 0 < t →
    ∀ h : ZeroDiagonalSchwartz d (n + m),
      (∀ x, h.1 x =
        starRingEnd ℂ (f.1 (fun i => timeReflection d (R.mulVec (splitFirst n m x i)))) *
          g.1 (fun j => R.mulVec (splitLast n m x j) -
            (fun μ => if μ = 0 then t else 0))) →
      tsupport (h.1 : NPointDomain d (n + m) → ℂ) ⊆ ReflectedChronologicalRegion d n m →
      @inner ℂ H _ (left n f) (evolution (t : ℂ) (right m g)) = S (n + m) h

attribute [instance] DirectionalBranch.normedAddCommGroup
  DirectionalBranch.innerProductSpace

/-- Chronological Schwinger data, the input of the core of the reconstruction.

`S n` is a tempered functional on the test functions that vanish to infinite
order wherever two of the times coincide (`ZeroDiagonalSchwartz` is defined with
that equal-time locus in this copy). Reality, translation invariance, reflection
positivity and permutation symmetry are the usual ones. There is no cluster
axiom. Rotation invariance is replaced by the field `direction`, one
`DirectionalBranch` for every proper rotation. -/
structure ChronologicalSchwingerData (d : ℕ) [NeZero d] where
  S : SchwingerFunctions d
  E0_tempered : ∀ n, Continuous (S n)
  E0_linear : ∀ n, IsLinearMap ℂ (S n)
  E0_reality : ∀ (n : ℕ) (f g : ZeroDiagonalSchwartz d n),
    (∀ x, g.1 x = starRingEnd ℂ (f.1 (timeReflectionN d x))) →
    starRingEnd ℂ (S n f) = S n g
  E1_translation_invariant : ∀ (n : ℕ) (a : SpacetimeDim d)
    (f g : ZeroDiagonalSchwartz d n),
    (∀ x, g.1 x = f.1 (fun i => x i + a)) →
    S n f = S n g
  E2_reflection_positive : ∀ (F : BorchersSequence d),
    (∀ n, tsupport ((F.funcs n : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
      OrderedPositiveTimeRegion d n) →
    (OSInnerProduct d S F F).re ≥ 0
  E3_symmetric : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f g : ZeroDiagonalSchwartz d n),
    (∀ x, g.1 x = f.1 (fun i => x (σ i))) →
    S n f = S n g
  direction : ∀ R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
    R.transpose * R = 1 → R.det = 1 → DirectionalBranch d S R
  /-- At each arity the directional vectors are bounded by one Schwartz
  seminorm, uniformly in the rotation. It follows from
  `OSArityLinearGrowthCondition.direction_left` and `direction_right`, see
  `ChronologicalSchwingerData.direction_bound_of_growth`. -/
  direction_bound : ∀ n : ℕ, ∃ (L : ℕ) (K : ℝ), 0 ≤ K ∧
    ∀ (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hR : R.transpose * R = 1)
      (hdet : R.det = 1) (f : OSReconstruction.euclideanPositiveTimeSubmodule (d := d) n),
      ‖(direction R hR hdet).left n f‖ ^ 2 ≤ K * ((Finset.Iic (L, L)).sup
          (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1) ^ 2 ∧
      ‖(direction R hR hdet).right n f‖ ^ 2 ≤ K * ((Finset.Iic (L, L)).sup
          (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1) ^ 2

namespace OSReconstruction

/-- The OS-II source seminorm retains every weight/derivative pair through
the arity-linear bound, including `(0, 0)` at arity zero. -/
noncomputable def osArityLinearSchwartzSeminorm
    (d n s : Nat) : Seminorm Real (SchwartzNPoint d n) :=
  (Finset.Iic (n * s, n * s)).sup
    (schwartzSeminormFamily Real (NPointDomain d n) Complex)

/-- The growth hypothesis. The Schwartz orders grow linearly in the arity and
the coefficient has an exponential and factorial majorant. The last two fields
ask for the same type of bound for the vectors of every rotated direction. The
right-hand side is the one that `growth_estimate` implies for the
Osterwalder-Schrader vector of an `n`-point source. -/
structure OSArityLinearGrowthCondition
    (d : Nat) [NeZero d] (OS : ChronologicalSchwingerData d) where
  normalized_zero : ∀ f : ZeroDiagonalSchwartz d 0, OS.S 0 f = f.1 0
  sobolev_index : Nat
  alpha : Real
  beta : Real
  gamma : Real
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  growth_estimate : ∀ (n : Nat) (f : ZeroDiagonalSchwartz d n),
    ‖OS.S n f‖ ≤ alpha * beta ^ n * (n.factorial : Real) ^ gamma *
      osArityLinearSchwartzSeminorm d n sobolev_index f.1
  direction_left : ∀ (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hR : R.transpose * R = 1) (hdet : R.det = 1) (n : ℕ)
    (f : euclideanPositiveTimeSubmodule (d := d) n),
    ‖(OS.direction R hR hdet).left n f‖ ^ 2 ≤
      (alpha * beta ^ (n + n) * ((n + n).factorial : ℝ) ^ gamma) *
        ((2 : ℝ) ^ ((n + n) * sobolev_index + (n + n) * sobolev_index + 1) *
          ((Finset.Iic ((n + n) * sobolev_index, (n + n) * sobolev_index)).sup
            (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1) ^ 2)
  direction_right : ∀ (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hR : R.transpose * R = 1) (hdet : R.det = 1) (n : ℕ)
    (f : euclideanPositiveTimeSubmodule (d := d) n),
    ‖(OS.direction R hR hdet).right n f‖ ^ 2 ≤
      (alpha * beta ^ (n + n) * ((n + n).factorial : ℝ) ^ gamma) *
        ((2 : ℝ) ^ ((n + n) * sobolev_index + (n + n) * sobolev_index + 1) *
          ((Finset.Iic ((n + n) * sobolev_index, (n + n) * sobolev_index)).sup
            (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1) ^ 2)

end OSReconstruction

/-- Public OS-II linear growth is the arity-linear condition. The former
fixed exact-index condition is not an equivalent reconstruction input. -/
abbrev OSLinearGrowthCondition (d : Nat) [NeZero d]
    (OS : ChronologicalSchwingerData d) :=
  OSReconstruction.OSArityLinearGrowthCondition d OS

/-- Uncurrying `(Fin n → Fin d → 𝕜) ≃ₗ (Fin n × Fin d → 𝕜)`. -/
def uncurryLinearEquiv (n d : ℕ) (𝕜 : Type*) [CommSemiring 𝕜] :
    (Fin n → Fin d → 𝕜) ≃ₗ[𝕜] (Fin n × Fin d → 𝕜) :=
  { (Equiv.curry (Fin n) (Fin d) 𝕜).symm with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Concrete flattening `(Fin n → Fin d → 𝕜) ≃ₗ (Fin (n * d) → 𝕜)`.
    Composition of uncurrying with reindexing via `finProdFinEquiv`. -/
def flattenLinearEquiv (n d : ℕ) (𝕜 : Type*) [CommSemiring 𝕜] :
    (Fin n → Fin d → 𝕜) ≃ₗ[𝕜] (Fin (n * d) → 𝕜) :=
  (uncurryLinearEquiv n d 𝕜).trans (LinearEquiv.funCongrLeft 𝕜 𝕜 finProdFinEquiv.symm)

/-- The flattening is a continuous linear equivalence over ℂ.
    Concrete: `f ↦ fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2`. -/
def flattenCLEquiv (n d : ℕ) :
    (Fin n → Fin d → ℂ) ≃L[ℂ] (Fin (n * d) → ℂ) :=
  (flattenLinearEquiv n d ℂ).toContinuousLinearEquiv

/-- The real version of the flattening. -/
def flattenCLEquivReal (n d : ℕ) :
    (Fin n → Fin d → ℝ) ≃L[ℝ] (Fin (n * d) → ℝ) :=
  (flattenLinearEquiv n d ℝ).toContinuousLinearEquiv

end
