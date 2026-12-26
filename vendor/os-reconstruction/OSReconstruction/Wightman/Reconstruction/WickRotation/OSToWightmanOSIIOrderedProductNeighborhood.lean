/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import OSReconstruction.Wightman.Reconstruction.UniversalProjection
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIEuclideanRotationSource

@[expose] public section

noncomputable section

open Set
open Topology
open scoped Classical

namespace OSReconstruction

variable {d k : ℕ} [NeZero d]

/-- The Euclidean time coordinate seen after applying a real rotation. -/
def osiiRotatedTime
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (y : SpacetimeDim d) : ℝ :=
  (R.mulVec y) 0

/-- The open time cell around the `q`th point of a configuration.

For every point with smaller rotated center time, the cell lies above the
midpoint; for every point with larger rotated center time, it lies below the
midpoint. Thus cells belonging to distinct center times are disjoint and
retain the same order throughout their product. -/
def osiiOrderedTimeCell
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (t : Fin k → ℝ) (q : Fin k) :
    Set (SpacetimeDim d) :=
  (⋂ r : Fin k,
      if t r < t q then
        {y | (t r + t q) / 2 < osiiRotatedTime R y}
      else Set.univ) ∩
    ⋂ r : Fin k,
      if t q < t r then
        {y | osiiRotatedTime R y < (t q + t r) / 2}
      else Set.univ

omit [NeZero d] in
theorem continuous_osiiRotatedTime
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Continuous (osiiRotatedTime R) := by
  unfold osiiRotatedTime Matrix.mulVec dotProduct
  fun_prop

omit [NeZero d] in
theorem isOpen_osiiOrderedTimeCell
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (t : Fin k → ℝ) (q : Fin k) :
    IsOpen (osiiOrderedTimeCell R t q) := by
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro r
    split_ifs
    · exact isOpen_lt continuous_const (continuous_osiiRotatedTime R)
    · exact isOpen_univ
  · apply isOpen_iInter_of_finite
    intro r
    split_ifs
    · exact isOpen_lt (continuous_osiiRotatedTime R) continuous_const
    · exact isOpen_univ

omit [NeZero d] in
theorem mem_osiiOrderedTimeCell_self
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin k → SpacetimeDim d)
    (q : Fin k)
    (ht : ∀ i, osiiRotatedTime R (x i) = t i) :
    x q ∈ osiiOrderedTimeCell R t q := by
  constructor
  · rw [Set.mem_iInter]
    intro r
    by_cases hrq : t r < t q
    · simp only [hrq, if_true, Set.mem_setOf_eq]
      rw [ht q]
      linarith
    · simp [hrq]
  · rw [Set.mem_iInter]
    intro r
    by_cases hqr : t q < t r
    · simp only [hqr, if_true, Set.mem_setOf_eq]
      rw [ht q]
      linarith
    · simp [hqr]

omit [NeZero d] in
theorem osiiOrderedTimeCell_lt
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (t : Fin k → ℝ)
    {q r : Fin k} (hqr : t q < t r)
    {y z : SpacetimeDim d}
    (hy : y ∈ osiiOrderedTimeCell R t q)
    (hz : z ∈ osiiOrderedTimeCell R t r) :
    osiiRotatedTime R y < osiiRotatedTime R z := by
  have hy_upper := Set.mem_iInter.mp hy.2 r
  have hz_lower := Set.mem_iInter.mp hz.1 q
  simp only [hqr, if_true, Set.mem_setOf_eq] at hy_upper hz_lower
  linarith

/-- A product neighborhood carrying one fixed proper rotation and one fixed
strict chronological ordering permutation. -/
structure OSIIOrderedProductNeighborhood
    (x : NPointDomain d k) where
  rotation : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  orthogonal : rotation.transpose * rotation = 1
  det_one : rotation.det = 1
  order : Equiv.Perm (Fin k)
  cell : Fin k → Set (SpacetimeDim d)
  cell_open : ∀ i, IsOpen (cell i)
  center_mem : ∀ i, x i ∈ cell i
  ordered :
    ∀ (y : NPointDomain d k),
      (∀ i, y i ∈ cell i) →
      ∀ i j : Fin k, i < j →
        osiiRotatedTime rotation (y (order i)) <
          osiiRotatedTime rotation (y (order j))

namespace OSIIOrderedProductNeighborhood

end OSIIOrderedProductNeighborhood

/-- A compact factorized source whose one-point supports have one uniform
strict chronological order after a proper Euclidean rotation. -/
structure OSIIOrderedCompactProductSource (d k : ℕ) [NeZero d] where
  factors : Fin k → SchwartzSpacetime d
  factor_compact :
    ∀ i, HasCompactSupport
      ((factors i : SchwartzSpacetime d) : SpacetimeDim d → ℂ)
  rotation : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  orthogonal : rotation.transpose * rotation = 1
  det_one : rotation.det = 1
  order : Equiv.Perm (Fin k)
  ordered_support :
    ∀ i j : Fin k, i < j →
      ∀ y ∈ tsupport
          ((factors (order i) : SchwartzSpacetime d) :
            SpacetimeDim d → ℂ),
        ∀ z ∈ tsupport
            ((factors (order j) : SchwartzSpacetime d) :
              SpacetimeDim d → ℂ),
          osiiRotatedTime rotation y < osiiRotatedTime rotation z

namespace OSIIOrderedCompactProductSource

end OSIIOrderedCompactProductSource

end OSReconstruction
