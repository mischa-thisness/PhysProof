import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.PhysProof
import Mathlib.Util.AssertNoSorry

/-! AWARENESS · A4 invariance under benchmark revision (§8.1) — Paper §8.1 "overfitting objection" response — now a closed theorem rather than a planted hostage. -/

namespace PhysProof.Awareness

structure CompatibleExperiment (e₁ e₂ : BenchmarkExperiment) : Prop where
  same_predicted : e₁.predicted = e₂.predicted
  same_measured : e₁.measured = e₂.measured
  same_error_bound : e₁.errorBound = e₂.errorBound

def CompatibleRevision (B₁ B₂ : EmpiricalBenchmark) : Prop :=
  B₁.experiments.length = B₂.experiments.length ∧
  ∀ i : Fin B₁.experiments.length,
    ∃ h : i.val < B₂.experiments.length,
      CompatibleExperiment
        (B₁.experiments.get i)
        (B₂.experiments.get ⟨i.val, h⟩)

def PhysicalAwareSystem.withBenchmark
    (S : PhysicalAwareSystem) (B : EmpiricalBenchmark) :
    PhysicalAwareSystem where
  P          := S.P
  A          := S.A
  f          := S.f
  classifier := S.classifier
  benchmark  := B

theorem A4_invariance_under_benchmark_revision
    (S : PhysicalAwareSystem) (ε : ℝ)
    (B₁ B₂ : EmpiricalBenchmark) (h : CompatibleRevision B₁ B₂) :
    PhysicalAwareSystem.IsAware (S.withBenchmark B₁) ε ↔
    PhysicalAwareSystem.IsAware (S.withBenchmark B₂) ε := by
  have hlist : B₁.experiments = B₂.experiments := by
    apply List.ext_get h.1
    intro n h₁ h₂
    obtain ⟨_, compat⟩ := h.2 ⟨n, h₁⟩
    have hp  := compat.same_predicted
    have hm  := compat.same_measured
    have heb := compat.same_error_bound
    rcases hget1 : B₁.experiments.get ⟨n, h₁⟩ with ⟨p₁, m₁, eb₁⟩
    rcases hget2 : B₂.experiments.get ⟨n, h₂⟩ with ⟨p₂, m₂, eb₂⟩
    rw [hget1, hget2] at hp hm heb
    simp_all
  have hB : B₁ = B₂ := by
    cases B₁
    cases B₂
    simp_all
  rw [hB]

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry A4_invariance_under_benchmark_revision
end PhysProof.Awareness
