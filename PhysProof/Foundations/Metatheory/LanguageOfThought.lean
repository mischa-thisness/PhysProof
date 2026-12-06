import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.AlphabetRelativity
import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Language of Thought (Kean et al. 2026, compiled) — Kean et al., Evidence from formal logical reasoning reveals that the language of thought is not natural language. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.LanguageOfThought

open PhysProof.Awareness
open PhysicalAwareSystem
open PhysProof.Awareness.AlphabetRelativity
open PhysProof.InformationTheory

inductive LotClaim
  | languageNetworkSilentInDeduction
  | aphasicsReasonAtControlLevel
  | inductionRecruitsMultipleDemand
  | deductionDissociatesFromMultipleDemand
  | reportMediumNeedNotBeThoughtMedium
  | dissociationIsNotEncapsulation
  | closureIsExecutionNotExpression
  | faithfulRelabellingIsFree
  | formalizationImprovesReasoning
  | linguisticVaguenessObstructsInference
  | singleChannelReportIsNotIndependentEvidence
  | logicalFormatPositivelyCharacterized
  | languageIsSpecialAmongCompressionTools
  | developmentalOriginOfTheDissociation
  deriving DecidableEq, Inhabited, Repr, BEq

inductive LotVerdict
  | provenInHouse
  | empiricallyAnchored
  | scopeBoundary
  | selfApplied
  | permanentGap
  | outOfScope
  deriving DecidableEq, Inhabited, Repr, BEq

def classifyLotClaim : LotClaim → LotVerdict
  | .languageNetworkSilentInDeduction           => .empiricallyAnchored
  | .aphasicsReasonAtControlLevel               => .empiricallyAnchored
  | .inductionRecruitsMultipleDemand            => .empiricallyAnchored
  | .deductionDissociatesFromMultipleDemand     => .empiricallyAnchored
  | .reportMediumNeedNotBeThoughtMedium         => .scopeBoundary
  | .dissociationIsNotEncapsulation             => .scopeBoundary
  | .closureIsExecutionNotExpression            => .provenInHouse
  | .faithfulRelabellingIsFree                  => .provenInHouse
  | .formalizationImprovesReasoning             => .selfApplied
  | .linguisticVaguenessObstructsInference      => .selfApplied
  | .singleChannelReportIsNotIndependentEvidence => .permanentGap
  | .logicalFormatPositivelyCharacterized       => .permanentGap
  | .languageIsSpecialAmongCompressionTools     => .permanentGap
  | .developmentalOriginOfTheDissociation       => .outOfScope

theorem languageNetworkSilentInDeduction_verdict :
    classifyLotClaim .languageNetworkSilentInDeduction = .empiricallyAnchored := rfl

theorem aphasicsReasonAtControlLevel_verdict :
    classifyLotClaim .aphasicsReasonAtControlLevel = .empiricallyAnchored := rfl

theorem inductionRecruitsMultipleDemand_verdict :
    classifyLotClaim .inductionRecruitsMultipleDemand = .empiricallyAnchored := rfl

theorem deductionDissociatesFromMultipleDemand_verdict :
    classifyLotClaim .deductionDissociatesFromMultipleDemand = .empiricallyAnchored := rfl

theorem reportMediumNeedNotBeThoughtMedium_verdict :
    classifyLotClaim .reportMediumNeedNotBeThoughtMedium = .scopeBoundary := rfl

theorem dissociationIsNotEncapsulation_verdict :
    classifyLotClaim .dissociationIsNotEncapsulation = .scopeBoundary := rfl

theorem closureIsExecutionNotExpression_verdict :
    classifyLotClaim .closureIsExecutionNotExpression = .provenInHouse := rfl

theorem faithfulRelabellingIsFree_verdict :
    classifyLotClaim .faithfulRelabellingIsFree = .provenInHouse := rfl

theorem formalizationImprovesReasoning_verdict :
    classifyLotClaim .formalizationImprovesReasoning = .selfApplied := rfl

theorem linguisticVaguenessObstructsInference_verdict :
    classifyLotClaim .linguisticVaguenessObstructsInference = .selfApplied := rfl

theorem singleChannelReportIsNotIndependentEvidence_verdict :
    classifyLotClaim .singleChannelReportIsNotIndependentEvidence = .permanentGap := rfl

theorem logicalFormatPositivelyCharacterized_verdict :
    classifyLotClaim .logicalFormatPositivelyCharacterized = .permanentGap := rfl

theorem languageIsSpecialAmongCompressionTools_verdict :
    classifyLotClaim .languageIsSpecialAmongCompressionTools = .permanentGap := rfl

theorem developmentalOriginOfTheDissociation_verdict :
    classifyLotClaim .developmentalOriginOfTheDissociation = .outOfScope := rfl

theorem report_medium_need_not_be_thought_medium :
    execSystem.f.enc = inertSystem.f.enc ∧
    execSystem.f.f = inertSystem.f.f ∧
    A1Rich execSystem ∧ ¬ A1Rich inertSystem :=
  a1Rich_not_determined_by_expressive_data

theorem closure_is_execution_not_expression :
    execSystem.P = inertSystem.P ∧
    execSystem.A = inertSystem.A ∧
    execSystem.f.enc = inertSystem.f.enc ∧
    execSystem.f.f = inertSystem.f.f ∧
    execSystem.classifier = inertSystem.classifier ∧
    execSystem.benchmark = inertSystem.benchmark ∧
    PhysicalAwareSystem.IsAware execSystem 0.03 ∧
    ¬ PhysicalAwareSystem.IsAware inertSystem 0.03 :=
  isAware_not_determined_by_expressive_data

def allLotClaims : List LotClaim :=
  [ .languageNetworkSilentInDeduction, .aphasicsReasonAtControlLevel,
    .inductionRecruitsMultipleDemand, .deductionDissociatesFromMultipleDemand,
    .reportMediumNeedNotBeThoughtMedium, .dissociationIsNotEncapsulation,
    .closureIsExecutionNotExpression, .faithfulRelabellingIsFree,
    .formalizationImprovesReasoning, .linguisticVaguenessObstructsInference,
    .singleChannelReportIsNotIndependentEvidence,
    .logicalFormatPositivelyCharacterized,
    .languageIsSpecialAmongCompressionTools,
    .developmentalOriginOfTheDissociation ]

theorem lot_claims_audit :
    (allLotClaims.filter (fun c => classifyLotClaim c == .provenInHouse)).length = 2 ∧
    (allLotClaims.filter (fun c => classifyLotClaim c == .empiricallyAnchored)).length = 4 ∧
    (allLotClaims.filter (fun c => classifyLotClaim c == .scopeBoundary)).length = 2 ∧
    (allLotClaims.filter (fun c => classifyLotClaim c == .selfApplied)).length = 2 ∧
    (allLotClaims.filter (fun c => classifyLotClaim c == .permanentGap)).length = 3 ∧
    (allLotClaims.filter (fun c => classifyLotClaim c == .outOfScope)).length = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem single_channel_report_independence_gap :
    ∀ (S : PhysicalAwareSystem) (ε : ℝ),
      PhysicalAwareSystem.IsAware S ε →
      ∃ (verifier : List S.A.sym → ProofKind)
        (independentBenchmark : EmpiricalBenchmark),
        (∀ d : List S.A.sym,
          verifier d = S.classifier.classify d ∨
          verifier d ≠ S.classifier.classify d) ∧
        independentBenchmark ≠ S.benchmark := by
  sorry

theorem lot_positive_format_open :
    ∀ (P : PhysicalSystem),
      ∃ (A : DiscreteAlphabet) (g : Alphabetizer P A),
        Closure g ∧ (∃ c₀ c₁ x, g.interp c₀ x ≠ g.interp c₁ x) := by
  sorry

theorem language_as_compression_tool_uncompared
    {α : Type} [Fintype α] (d : FinDist α) :
    ∃ a_ling a_nonling : FinDist α,
      crossEntropy d a_ling = crossEntropy d a_nonling := by
  sorry

def lotPermanentGaps : List String :=
  [ "single_channel_report_independence_gap"
  , "lot_positive_format_open"
  , "language_as_compression_tool_uncompared" ]

example : ∀ c : LotClaim, ∃ v : LotVerdict, classifyLotClaim c = v :=
  fun c => ⟨classifyLotClaim c, rfl⟩

example : allLotClaims.length = 14 := rfl

example :
    (allLotClaims.filter (fun c => classifyLotClaim c == .permanentGap)).length =
      lotPermanentGaps.length := by decide

example :
    (allLotClaims.filter (fun c =>
      (classifyLotClaim c == .provenInHouse) ||
      (classifyLotClaim c == .empiricallyAnchored))).length = 6 := by decide

end PhysProof.Metatheory.LanguageOfThought

namespace PhysProof.Metatheory.LanguageOfThought
assert_no_sorry classifyLotClaim
assert_no_sorry lot_claims_audit
assert_no_sorry report_medium_need_not_be_thought_medium
assert_no_sorry closure_is_execution_not_expression
assert_pure_kernel classifyLotClaim
assert_pure_kernel lot_claims_audit
assert_pure_kernel report_medium_need_not_be_thought_medium
assert_pure_kernel closure_is_execution_not_expression
end PhysProof.Metatheory.LanguageOfThought
