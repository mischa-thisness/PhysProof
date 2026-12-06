import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.Empirical
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS · rich A4 — interval→point bridge — The bridge that lets the rich capstone satisfy the Core A4 SHAPE over the REAL nine-entry PDG/CODATA benchmark. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem

noncomputable def IntervalBenchmarkExperiment.toPoint
    (e : IntervalBenchmarkExperiment) : BenchmarkExperiment where
  predicted  := (e.predictedLo + e.predictedHi) / 2
  measured   := (e.measured.value : ℝ)
  errorBound := (e.predictedHi - e.predictedLo) / 2

noncomputable def IntervalBenchmark.pointProjection
    (B : IntervalBenchmark) : EmpiricalBenchmark where
  experiments := B.experiments.map IntervalBenchmarkExperiment.toPoint
  nonempty := by
    intro h
    exact B.nonempty (List.map_eq_nil_iff.mp h)

theorem toPoint_anchored_of_consistent (e : IntervalBenchmarkExperiment)
    (h : e.measured.consistentWith (Set.Icc e.predictedLo e.predictedHi)) :
    |e.toPoint.predicted - e.toPoint.measured| ≤ 1 * e.toPoint.errorBound := by
  rw [Measurement.consistentWith_Icc_iff] at h
  obtain ⟨hlo, hhi⟩ := h
  have hu : (0 : ℝ) ≤ (e.measured.uncertainty : ℝ) := by
    exact_mod_cast e.measured.uncertainty_nonneg
  simp only [IntervalBenchmarkExperiment.toPoint, one_mul]
  rw [abs_le]
  constructor <;> linarith

theorem toPoint_errorBound_pos (e : IntervalBenchmarkExperiment)
    (hlt : e.predictedLo < e.predictedHi) : 0 < e.toPoint.errorBound := by
  simp only [IntervalBenchmarkExperiment.toPoint]
  linarith

theorem anchoredInterval_pointProjection {B : IntervalBenchmark}
    (h : EmpiricallyAnchoredInterval B) :
    ∀ e ∈ B.pointProjection.experiments,
      |e.predicted - e.measured| ≤ 1 * e.errorBound := by
  intro e he
  simp only [IntervalBenchmark.pointProjection, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact toPoint_anchored_of_consistent e' (h e' he')

theorem pointProjection_pdg_anchored :
    ∀ e ∈ pdgCodataBenchmarkEmpirical.pointProjection.experiments,
      |e.predicted - e.measured| ≤ 1 * e.errorBound :=
  anchoredInterval_pointProjection physproof_A4_empirical

example (e : IntervalBenchmarkExperiment)
    (h : e.measured.consistentWith (Set.Icc e.predictedLo e.predictedHi)) :
    |e.toPoint.predicted - e.toPoint.measured| ≤ 1 * e.toPoint.errorBound :=
  toPoint_anchored_of_consistent e h
example : pdgCodataBenchmarkEmpirical.pointProjection.experiments.length = 9 := by
  simp [IntervalBenchmark.pointProjection, pdgCodataBenchmarkEmpirical]

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry toPoint_anchored_of_consistent
assert_no_sorry toPoint_errorBound_pos
assert_no_sorry anchoredInterval_pointProjection
assert_no_sorry pointProjection_pdg_anchored
assert_pure_kernel toPoint_anchored_of_consistent
assert_pure_kernel toPoint_errorBound_pos
assert_pure_kernel anchoredInterval_pointProjection
assert_pure_kernel pointProjection_pdg_anchored
end PhysProof.Awareness
