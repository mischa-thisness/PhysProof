import PhysProof.Foundations.Awareness.Core

/-! Honest Open Gaps (In-Verse Elephant §8) — Three open gaps the paper The In-Verse Elephant, Compiled §8 admits PhysProof does NOT close. -/

namespace PhysProof.Metatheory.HonestGaps

open PhysProof.Awareness
open PhysicalAwareSystem

theorem is_implies_ought_gap :
    ∀ (S : PhysicalAwareSystem) (ε : ℝ),
      PhysicalAwareSystem.EmpiricallyAnchored S ε →
      ∃ (moral_output : S.P.state → Prop)
        (moral_benchmark : EmpiricalBenchmark),
        (∀ p : S.P.state, moral_output p ∨ ¬ moral_output p) ∧
        moral_benchmark ≠ S.benchmark := by
  sorry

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
  [ "is_implies_ought_gap"
  , "predicate_extension_gap"
  , "vagueness_ontological_gap"
  ]

example : acknowledgedGaps.length = 3 := rfl

end PhysProof.Metatheory.HonestGaps
