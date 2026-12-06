import PhysProof.Analysis.FunctionalIntegral.ReflectionPositivity
import PhysProof.Physics.QFT.Axioms.OsterwalderSchrader
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The two positive-time half-spaces of the OS road are one set — `ReflPos.positiveTimeHalfSpace = positiveHalfSpace`; both are `{x ∈ ℝ⁴ | 0 < x₀}`. -/

namespace PhysProof

theorem mem_positiveTimeHalfSpace_iff (x : EuclideanSpace4) :
    x ∈ ReflPos.positiveTimeHalfSpace ↔ 0 < x 0 :=
  Iff.rfl

theorem mem_positiveHalfSpace_iff (x : EuclideanSpace4) :
    x ∈ positiveHalfSpace ↔ 0 < x 0 :=
  Iff.rfl

theorem mem_positiveTimeHalfSpace_iff_mem_positiveHalfSpace (x : EuclideanSpace4) :
    x ∈ ReflPos.positiveTimeHalfSpace ↔ x ∈ positiveHalfSpace :=
  (mem_positiveTimeHalfSpace_iff x).trans (mem_positiveHalfSpace_iff x).symm

theorem positiveTimeHalfSpace_eq_positiveHalfSpace :
    ReflPos.positiveTimeHalfSpace = positiveHalfSpace :=
  Set.ext mem_positiveTimeHalfSpace_iff_mem_positiveHalfSpace

theorem supportedInPositiveTime_iff_forall_mem_positiveHalfSpace (f : EuclideanSpace4 → ℝ) :
    ReflPos.supportedInPositiveTime f ↔ ∀ x, f x ≠ 0 → x ∈ positiveHalfSpace := by
  rw [ReflPos.supportedInPositiveTime, positiveTimeHalfSpace_eq_positiveHalfSpace]

theorem euclideanTimeReflection_apply_zero (x : EuclideanSpace4) :
    ReflPos.euclideanTimeReflection x 0 = -(x 0) := by
  simp [ReflPos.euclideanTimeReflection]

theorem euclideanTimeReflection_mem_positiveHalfSpace_iff (x : EuclideanSpace4) :
    ReflPos.euclideanTimeReflection x ∈ positiveHalfSpace ↔ x 0 < 0 := by
  rw [mem_positiveHalfSpace_iff, euclideanTimeReflection_apply_zero, neg_pos]

theorem unitTimePoint_apply_zero : ReflPos.unitTimePoint 0 = 1 := by
  simp [ReflPos.unitTimePoint]

theorem unitTimePoint_apply_one : ReflPos.unitTimePoint 1 = 0 := by
  simp [ReflPos.unitTimePoint]

theorem unitTimePoint_mem_positiveHalfSpace : ReflPos.unitTimePoint ∈ positiveHalfSpace :=
  positiveTimeHalfSpace_eq_positiveHalfSpace ▸ ReflPos.unitTimePoint_mem

theorem zero_notMem_positiveHalfSpace : (0 : EuclideanSpace4) ∉ positiveHalfSpace := by
  rw [mem_positiveHalfSpace_iff]
  simp

theorem positiveHalfSpace_nonempty_ne_univ :
    positiveHalfSpace.Nonempty ∧ positiveHalfSpace ≠ Set.univ :=
  ⟨⟨_, unitTimePoint_mem_positiveHalfSpace⟩,
   fun h => zero_notMem_positiveHalfSpace (h ▸ Set.mem_univ _)⟩

theorem positiveHalfSpace_ne_closedHalfSpace :
    positiveHalfSpace ≠ {x : EuclideanSpace4 | 0 ≤ x 0} := by
  intro h
  have h0 : (0 : EuclideanSpace4) ∈ {x : EuclideanSpace4 | 0 ≤ x 0} := by simp
  rw [← h] at h0
  exact zero_notMem_positiveHalfSpace h0

theorem positiveHalfSpace_ne_negativeTimeHalfSpace :
    positiveHalfSpace ≠ {x : EuclideanSpace4 | x 0 < 0} := by
  intro h
  have h1 := unitTimePoint_mem_positiveHalfSpace
  rw [h] at h1
  change ReflPos.unitTimePoint 0 < 0 at h1
  rw [unitTimePoint_apply_zero] at h1
  norm_num at h1

theorem positiveHalfSpace_ne_spatialHalfSpace :
    positiveHalfSpace ≠ {x : EuclideanSpace4 | 0 < x 1} := by
  intro h
  have h1 := unitTimePoint_mem_positiveHalfSpace
  rw [h] at h1
  change 0 < ReflPos.unitTimePoint 1 at h1
  rw [unitTimePoint_apply_one] at h1
  exact lt_irrefl _ h1

theorem originIndicator_closed_not_supportedInPositiveTime :
    (∀ x : EuclideanSpace4,
        ({0} : Set EuclideanSpace4).indicator (1 : EuclideanSpace4 → ℝ) x ≠ 0 → 0 ≤ x 0) ∧
      ¬ ReflPos.supportedInPositiveTime
          (({0} : Set EuclideanSpace4).indicator (1 : EuclideanSpace4 → ℝ)) := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · have hx0 : x = 0 := by
      by_contra hne
      exact hx (Set.indicator_of_notMem (by simpa using hne) _)
    subst hx0
    simp
  · refine zero_notMem_positiveHalfSpace
      ((supportedInPositiveTime_iff_forall_mem_positiveHalfSpace _).1 h 0 ?_)
    simp

example : EuclideanSpace.single (0 : Fin 4) (2 : ℝ) ∈ positiveHalfSpace := by
  refine (mem_positiveTimeHalfSpace_iff_mem_positiveHalfSpace _).1 ?_
  rw [mem_positiveTimeHalfSpace_iff]
  simp

example : EuclideanSpace.single (0 : Fin 4) (-3 : ℝ) ∉ ReflPos.positiveTimeHalfSpace := by
  rw [mem_positiveTimeHalfSpace_iff_mem_positiveHalfSpace, mem_positiveHalfSpace_iff]
  simp

example (f : EuclideanSpace4 → ℝ) (hf : ReflPos.supportedInPositiveTime f) :
    ∀ x, f x ≠ 0 → x ∈ positiveHalfSpace :=
  (supportedInPositiveTime_iff_forall_mem_positiveHalfSpace f).1 hf

example : ReflPos.euclideanTimeReflection ReflPos.unitTimePoint ∉ positiveHalfSpace := by
  rw [euclideanTimeReflection_mem_positiveHalfSpace_iff, unitTimePoint_apply_zero]
  norm_num

assert_pure_kernel mem_positiveTimeHalfSpace_iff
assert_pure_kernel mem_positiveHalfSpace_iff
assert_pure_kernel mem_positiveTimeHalfSpace_iff_mem_positiveHalfSpace
assert_pure_kernel positiveTimeHalfSpace_eq_positiveHalfSpace
assert_pure_kernel supportedInPositiveTime_iff_forall_mem_positiveHalfSpace
assert_pure_kernel euclideanTimeReflection_apply_zero
assert_pure_kernel euclideanTimeReflection_mem_positiveHalfSpace_iff
assert_pure_kernel unitTimePoint_apply_zero
assert_pure_kernel unitTimePoint_apply_one
assert_pure_kernel unitTimePoint_mem_positiveHalfSpace
assert_pure_kernel zero_notMem_positiveHalfSpace
assert_pure_kernel positiveHalfSpace_nonempty_ne_univ
assert_pure_kernel positiveHalfSpace_ne_closedHalfSpace
assert_pure_kernel positiveHalfSpace_ne_negativeTimeHalfSpace
assert_pure_kernel positiveHalfSpace_ne_spatialHalfSpace
assert_pure_kernel originIndicator_closed_not_supportedInPositiveTime

end PhysProof
