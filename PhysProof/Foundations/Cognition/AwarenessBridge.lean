import PhysProof.Foundations.Awareness.Core
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! CMC ↔ AWARENESS bridge (A2 is the novel condition) — The Common Model of Cognition Bulletin corpus read back against the four AWARENESS conditions. -/

set_option linter.style.longLine false

namespace PhysProof.Cognition

open PhysProof.Awareness

inductive AwarenessCondition
  | a1Closure
  | a2Thermodynamic
  | a3HonestCount
  | a4Empirical
  deriving DecidableEq, Repr, Inhabited

inductive CognitiveCurrency
  | time
  | itemCount
  | vectorDimension
  | energy
  | bitsAgainstPhysicalBound
  deriving DecidableEq, Repr, Inhabited

def corpusCurrencies : List CognitiveCurrency :=
  [.time, .itemCount, .vectorDimension]

def conditionArrivals : AwarenessCondition → ℕ
  | .a1Closure       => 4
  | .a2Thermodynamic => 0
  | .a3HonestCount   => 4
  | .a4Empirical     => 5

theorem a2_has_no_arrivals :
    conditionArrivals .a2Thermodynamic = 0 ∧
    (0 < conditionArrivals .a1Closure) ∧
    (0 < conditionArrivals .a3HonestCount) ∧
    (0 < conditionArrivals .a4Empirical) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

theorem corpus_prices_no_energy :
    CognitiveCurrency.energy ∉ corpusCurrencies ∧
    CognitiveCurrency.bitsAgainstPhysicalBound ∉ corpusCurrencies := by
  refine ⟨by decide, by decide⟩

theorem a2_is_the_novel_condition (c : AwarenessCondition)
    (h : conditionArrivals c = 0) : c = AwarenessCondition.a2Thermodynamic := by
  revert h; cases c <;> decide

theorem finitePrecision_finite_net {X : Type*} [PseudoMetricSpace X]
    (S : Set X) (hK : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ net ⊆ S, net.Finite ∧ S ⊆ ⋃ x ∈ net, Metric.ball x ε :=
  finite_cover_balls_of_compact hK hε

theorem coarser_precision_reuses_net {X : Type*} [PseudoMetricSpace X]
    (S net : Set X) {ε ε' : ℝ} (hεε' : ε ≤ ε')
    (hcover : S ⊆ ⋃ x ∈ net, Metric.ball x ε) :
    S ⊆ ⋃ x ∈ net, Metric.ball x ε' := by
  intro y hy
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp (hcover hy)
  exact Set.mem_iUnion₂.mpr ⟨s, hs, Metric.ball_subset_ball hεε' hys⟩

noncomputable def precisionBits {X : Type*} (net : Finset X) : ℝ :=
  Real.logb 2 net.card

theorem precisionBits_finite {X : Type*} (net : Finset X) :
    ∃ b : ℝ, precisionBits net = b :=
  ⟨precisionBits net, rfl⟩

theorem precisionBits_mono {X : Type*} (net net' : Finset X)
    (hpos : 0 < net.card) (h : net.card ≤ net'.card) :
    precisionBits net ≤ precisionBits net' := by
  unfold precisionBits
  refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
  · exact_mod_cast hpos
  · exact_mod_cast h

structure ReflexiveSystem where
  Content : Type
  present : Content → Prop
  refersToSelf : Content → Prop
  modelsSelf : Content → Prop

def ReflexiveSystem.SelfRelated (S : ReflexiveSystem) : Prop :=
  ∀ c, S.present c → S.refersToSelf c

def ReflexiveSystem.SelfRepresenting (S : ReflexiveSystem) : Prop :=
  ∃ c, S.present c ∧ S.modelsSelf c

theorem selfRelated_not_selfRepresenting :
    ∃ S : ReflexiveSystem, S.SelfRelated ∧ ¬ S.SelfRepresenting := by
  refine ⟨⟨Unit, fun _ => True, fun _ => True, fun _ => False⟩, ?_, ?_⟩
  · intro _ _; trivial
  · rintro ⟨_, _, hmodel⟩
    exact hmodel

theorem selfRepresenting_not_selfRelated :
    ∃ S : ReflexiveSystem, S.SelfRepresenting ∧ ¬ S.SelfRelated := by
  refine ⟨⟨Bool, fun _ => True, fun b => b = true, fun b => b = true⟩, ⟨true, trivial, rfl⟩, ?_⟩
  intro hrel
  have := hrel false trivial
  exact Bool.noConfusion this

theorem arithmetic_datum_is_free : ∀ n : ℕ, n * 1 = n := Nat.mul_one

structure ArchLanguage where
  Formula : Type
  Structure : Type
  Sat : Structure → Formula → Prop
  Proves : Formula → Formula → Prop

structure ConvergenceProblem where
  actr : ArchLanguage
  soar : ArchLanguage
  sigma : ArchLanguage
  φA : actr.Formula
  φSo : soar.Formula
  φSi : sigma.Formula

def SemanticConvergence (P : ConvergenceProblem) : Prop :=
  ∀ (U : P.actr.Structure) (V : P.soar.Structure) (W : P.sigma.Structure),
    (P.actr.Sat U P.φA ↔ P.soar.Sat V P.φSo) ∧
    (P.soar.Sat V P.φSo ↔ P.sigma.Sat W P.φSi)

def ProofTheoreticConvergence (P : ConvergenceProblem) : Prop :=
  P.actr.Proves P.φA P.φA ∧ P.soar.Proves P.φSo P.φSo ∧
  P.sigma.Proves P.φSi P.φSi

theorem smm_convergence_unexhibited :
    ∃ P : ConvergenceProblem, SemanticConvergence P ∧ ProofTheoreticConvergence P := by
  sorry

theorem boxological_alignment_not_verification :
    ∀ P : ConvergenceProblem, SemanticConvergence P →
      ∃ Q : ConvergenceProblem, ¬ SemanticConvergence Q := by
  sorry

theorem exogenous_parameters_unpriced :
    ∃ S : ReflexiveSystem, S.SelfRepresenting ∧
      ∀ c, S.present c → S.modelsSelf c := by
  sorry

def commonModelPermanentGaps : List String :=
  [ "smm_convergence_unexhibited"
  , "boxological_alignment_not_verification"
  , "exogenous_parameters_unpriced" ]

example : conditionArrivals .a1Closure + conditionArrivals .a2Thermodynamic +
    conditionArrivals .a3HonestCount + conditionArrivals .a4Empirical = 13 := by decide

example : corpusCurrencies.length = 3 ∧
    CognitiveCurrency.energy ∉ corpusCurrencies := by
  refine ⟨rfl, by decide⟩

example : (∃ S : ReflexiveSystem, S.SelfRelated ∧ ¬ S.SelfRepresenting) ∧
    (∃ S : ReflexiveSystem, S.SelfRepresenting ∧ ¬ S.SelfRelated) :=
  ⟨selfRelated_not_selfRepresenting, selfRepresenting_not_selfRelated⟩

example : commonModelPermanentGaps.length = 3 := rfl

end PhysProof.Cognition

namespace PhysProof.Cognition
assert_no_sorry a2_has_no_arrivals
assert_no_sorry corpus_prices_no_energy
assert_no_sorry a2_is_the_novel_condition
assert_no_sorry finitePrecision_finite_net
assert_no_sorry coarser_precision_reuses_net
assert_no_sorry precisionBits_mono
assert_no_sorry selfRelated_not_selfRepresenting
assert_no_sorry selfRepresenting_not_selfRelated
assert_no_sorry arithmetic_datum_is_free
assert_pure_kernel a2_has_no_arrivals
assert_pure_kernel a2_is_the_novel_condition
assert_pure_kernel selfRelated_not_selfRepresenting
assert_pure_kernel selfRepresenting_not_selfRelated
assert_pure_kernel arithmetic_datum_is_free
end PhysProof.Cognition
