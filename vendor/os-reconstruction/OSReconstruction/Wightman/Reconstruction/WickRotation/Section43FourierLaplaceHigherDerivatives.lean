/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness

@[expose] public section

noncomputable section

open scoped Topology FourierTransform LineDeriv
open Set MeasureTheory

namespace OSReconstruction

/-- A single derivative slot in the Section 4.3 Fourier-Laplace integrand.

`time k` means the derivative hits the Laplace exponential and contributes the
time-coordinate scalar from the direction.  `spatial i` means the derivative
hits the spatial Fourier argument and contributes the `i`th spatial-coordinate
scalar from the direction. -/
inductive Section43DerivativeAtom (d n : ℕ) where
  | time (k : Fin n)
  | spatial (i : Fin n × Fin d)
  deriving DecidableEq, Fintype

/-- A length-`r` derivative word records which factor each derivative slot hits.
The slot order follows `iteratedFDeriv_succ_apply_left`: index `0` is the
newest derivative direction when passing from `r` to `r + 1`. -/
abbrev Section43DerivativeWord (d n r : ℕ) :=
  Fin r → Section43DerivativeAtom d n

/-- Prepend one derivative atom to a word. -/
def section43DerivativeWordCons
    (d n r : ℕ)
    (head : Section43DerivativeAtom d n)
    (tail : Section43DerivativeWord d n r) :
    Section43DerivativeWord d n (r + 1) :=
  Fin.cons head tail

/-- Drop the newest derivative slot from a nonempty derivative word. -/
def section43DerivativeWordTail
    (d n r : ℕ)
    (a : Section43DerivativeWord d n (r + 1)) :
    Section43DerivativeWord d n r :=
  fun j => a j.succ

/-- Drop the newest direction from a nonempty direction tuple. -/
def section43DirectionTail
    (d n r : ℕ) [NeZero d]
    (m : Fin (r + 1) → NPointDomain d n) :
    Fin r → NPointDomain d n :=
  fun j => m j.succ

/-- The transported Schwartz input attached to a derivative word.  Spatial atoms
apply the already compiled coordinate multiplier transport; time atoms leave the
input unchanged. -/
noncomputable def section43DerivativeWordInput
    (d n : ℕ) [NeZero d] :
    (r : ℕ) → SchwartzNPoint d n → Section43DerivativeWord d n r → SchwartzNPoint d n
  | 0, F, _ => F
  | r + 1, F, a =>
      let old := section43DerivativeWordInput d n r F
        (section43DerivativeWordTail d n r a)
      match a 0 with
      | Section43DerivativeAtom.time _ => old
      | Section43DerivativeAtom.spatial i =>
          section43SpatialMultiplierTransport d n old i

@[simp] theorem section43DerivativeWordInput_cons_time
    (d n r : ℕ) [NeZero d]
    (F : SchwartzNPoint d n) (k : Fin n)
    (tail : Section43DerivativeWord d n r) :
    section43DerivativeWordInput d n (r + 1) F
      (section43DerivativeWordCons d n r
        (Section43DerivativeAtom.time k) tail) =
      section43DerivativeWordInput d n r F tail := by
  rfl

@[simp] theorem section43DerivativeWordInput_cons_spatial
    (d n r : ℕ) [NeZero d]
    (F : SchwartzNPoint d n) (i : Fin n × Fin d)
    (tail : Section43DerivativeWord d n r) :
    section43DerivativeWordInput d n (r + 1) F
      (section43DerivativeWordCons d n r
        (Section43DerivativeAtom.spatial i) tail) =
      section43SpatialMultiplierTransport d n
        (section43DerivativeWordInput d n r F tail) i := by
  rfl

/-- Scalar factor carried by a derivative word after evaluating it on the
direction tuple `m`. -/
noncomputable def section43DerivativeWordScalar
    (d n : ℕ) [NeZero d] :
    (r : ℕ) → Section43DerivativeWord d n r →
      (Fin n → ℝ) → (Fin r → NPointDomain d n) → ℂ
  | 0, _a, _τ, _m => 1
  | r + 1, a, τ, m =>
      let old := section43DerivativeWordScalar d n r
        (section43DerivativeWordTail d n r a) τ
        (section43DirectionTail d n r m)
      match a 0 with
      | Section43DerivativeAtom.time k =>
          (-((τ k : ℂ) *
            (section43QTime (d := d) (n := n) (m 0) k : ℂ))) * old
      | Section43DerivativeAtom.spatial i =>
          ((section43QSpatial (d := d) (n := n) (m 0) i : ℝ) : ℂ) * old

@[simp] theorem section43DerivativeWordScalar_cons_time
    (d n r : ℕ) [NeZero d]
    (k : Fin n) (tail : Section43DerivativeWord d n r)
    (τ : Fin n → ℝ) (head : NPointDomain d n)
    (directions : Fin r → NPointDomain d n) :
    section43DerivativeWordScalar d n (r + 1)
      (section43DerivativeWordCons d n r
        (Section43DerivativeAtom.time k) tail)
      τ (Fin.cons head directions) =
      (-((τ k : ℂ) *
        (section43QTime (d := d) (n := n) head k : ℂ))) *
        section43DerivativeWordScalar d n r tail τ directions := by
  rfl

@[simp] theorem section43DerivativeWordScalar_cons_spatial
    (d n r : ℕ) [NeZero d]
    (i : Fin n × Fin d) (tail : Section43DerivativeWord d n r)
    (τ : Fin n → ℝ) (head : NPointDomain d n)
    (directions : Fin r → NPointDomain d n) :
    section43DerivativeWordScalar d n (r + 1)
      (section43DerivativeWordCons d n r
        (Section43DerivativeAtom.spatial i) tail)
      τ (Fin.cons head directions) =
      ((section43QSpatial (d := d) (n := n) head i : ℝ) : ℂ) *
        section43DerivativeWordScalar d n r tail τ directions := by
  rfl

end OSReconstruction
