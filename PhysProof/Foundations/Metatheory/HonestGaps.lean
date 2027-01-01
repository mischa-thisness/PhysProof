import PhysProof.Foundations.Awareness.Core

/-! Honest Open Gaps (In-Verse Elephant §8) — Two open gaps the paper The In-Verse Elephant, Compiled §8 admits PhysProof does NOT close. -/

namespace PhysProof.Metatheory.HonestGaps

open PhysProof.Awareness
open PhysicalAwareSystem

theorem predicate_extension_gap :
    ∀ (A : DiscreteAlphabet) (pred determinate : List A.sym → Prop),
      (∃ b : List A.sym, ¬ determinate b) →
      ∃ (model1 model2 : List A.sym → Bool),
        (∀ x, determinate x → (model1 x = true ↔ pred x)) ∧
        (∀ x, determinate x → (model2 x = true ↔ pred x)) ∧
        model1 ≠ model2 := by
  sorry

theorem vagueness_ontological_gap :
    ∀ (bench : EmpiricalBenchmark),
      ∀ e ∈ bench.experiments,
        ∃ r : ℝ, e.measured = r := by
  sorry

def acknowledgedGaps : List String :=
  [ "predicate_extension_gap"
  , "vagueness_ontological_gap"
  ]

example : acknowledgedGaps.length = 2 := rfl

end PhysProof.Metatheory.HonestGaps
