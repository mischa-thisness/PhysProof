import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalExpectation
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Sprinkling in a Ball of Minkowski Space — Some ball in the norm max(|t|, |x|) is large enough, for each smooth compactly supported field and event, that the expected layered operator tends to the flat wave operator. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Filter Topology PhysProof.Pregeometry.PoissonSpatial
open scoped ContDiff NNReal

noncomputable section

theorem sprinkledLayerSum_eq_sum_filter (φ : Event4 → ℝ) (x : Event4) (k n : ℕ)
    (z : ℕ → Event4) [∀ y, DecidablePred (· ∈ openInterval y x)]
    [DecidablePred (· ∈ chronologicalPast x)] :
    sprinkledLayerSum (fun y => openInterval y x) k ((chronologicalPast x).indicator φ) (n, z) =
      ∑ i ∈ (Finset.range n).filter (fun i => z i ∈ chronologicalPast x ∧
        ((Finset.range n).filter (fun j => z j ∈ openInterval (z i) x)).card = k), φ (z i) := by
  rw [Finset.sum_filter, sprinkledLayerSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [layerWeight, countIn_eq_card]
  simp only [Nat.cast_inj]
  by_cases h1 : z i ∈ chronologicalPast x
  · by_cases h2 : ((Finset.range n).filter (fun j => z j ∈ openInterval (z i) x)).card = k
    · rw [indicator_of_mem h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one]
    · rw [if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
  · rw [indicator_of_notMem h1, zero_mul]
    exact (if_neg fun h => h1 h.1).symm

theorem isFiniteMeasure_ball (R : ℝ) :
    IsFiniteMeasure ((volume : Measure Event4).restrict (Metric.closedBall 0 R)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (isCompact_closedBall (0 : Event4) R).measure_lt_top

theorem neZero_ball {R : ℝ} (hR : 0 < R) :
    NeZero ((volume : Measure Event4).restrict (Metric.closedBall 0 R)) := by
  have hh := volume_event_isAddHaar
  refine ⟨fun h => ?_⟩
  rw [Measure.restrict_eq_zero] at h
  exact (Metric.measure_closedBall_pos volume (0 : Event4) hR).ne' h

theorem exists_ball_expected_sprinkledOperator_tendsto_minkowski {φ : Event4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (x : Event4) :
    ∃ (R : ℝ) (_ : IsFiniteMeasure ((volume : Measure Event4).restrict (Metric.closedBall 0 R)))
      (_ : NeZero ((volume : Measure Event4).restrict (Metric.closedBall 0 R))),
      0 < R ∧ Tendsto (fun ρ : ℝ≥0 => ∫ s, sprinkledOperator ρ φ x s
        ∂finiteVolumeLaw ρ ((volume : Measure Event4).restrict (Metric.closedBall 0 R))) atTop
        (𝓝 (waveOperator φ x)) := by
  obtain ⟨R, hR, hreg⟩ := ball_containsPastOf hs x
  have h1 := isFiniteMeasure_ball R
  have h2 := neZero_ball hR
  exact ⟨R, h1, h2, hR,
    expected_sprinkledOperator_tendsto_waveOperator_minkowski _ hφ hs x hreg⟩

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry sprinkledLayerSum_eq_sum_filter
assert_pure_kernel sprinkledLayerSum_eq_sum_filter
assert_no_sorry exists_ball_expected_sprinkledOperator_tendsto_minkowski
assert_pure_kernel exists_ball_expected_sprinkledOperator_tendsto_minkowski
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
