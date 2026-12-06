import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.Separation
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Chiang Test (AWARENESS adversarial audit) — Ted Chiang's Atlantic essay No, Artificial Intelligence Is Not Conscious (2026-06-03) compiled into a machine-checkable adversarial. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.Chiang

open PhysProof.Awareness
open PhysicalAwareSystem

inductive ChiangCharge
  | transcriptIsFiction
  | wordDocumentReductio
  | textIsDeepfakeMedium
  | firstPersonIsDishonest
  | embodimentRequired
  | moralReasoningIsSubjective
  | moralAgencyNeedsLiability
  | thoughtExperimentMustFollowImplications
  deriving DecidableEq, Inhabited, Repr, BEq

inductive ChiangVerdict
  | concededInAdvance
  | closedViaCondition
  | selfApplied
  | openTension
  deriving DecidableEq, Inhabited, Repr, BEq

def classifyChiangCharge : ChiangCharge → ChiangVerdict
  | .transcriptIsFiction                     => .concededInAdvance
  | .wordDocumentReductio                    => .closedViaCondition
  | .textIsDeepfakeMedium                    => .selfApplied
  | .firstPersonIsDishonest                  => .openTension
  | .embodimentRequired                      => .concededInAdvance
  | .moralReasoningIsSubjective              => .concededInAdvance
  | .moralAgencyNeedsLiability               => .concededInAdvance
  | .thoughtExperimentMustFollowImplications => .selfApplied

theorem transcriptIsFiction_verdict :
    classifyChiangCharge .transcriptIsFiction = .concededInAdvance := rfl

theorem wordDocumentReductio_verdict :
    classifyChiangCharge .wordDocumentReductio = .closedViaCondition := rfl

theorem textIsDeepfakeMedium_verdict :
    classifyChiangCharge .textIsDeepfakeMedium = .selfApplied := rfl

theorem firstPersonIsDishonest_verdict :
    classifyChiangCharge .firstPersonIsDishonest = .openTension := rfl

theorem embodimentRequired_verdict :
    classifyChiangCharge .embodimentRequired = .concededInAdvance := rfl

theorem moralReasoningIsSubjective_verdict :
    classifyChiangCharge .moralReasoningIsSubjective = .concededInAdvance := rfl

theorem moralAgencyNeedsLiability_verdict :
    classifyChiangCharge .moralAgencyNeedsLiability = .concededInAdvance := rfl

theorem thoughtExperimentMustFollowImplications_verdict :
    classifyChiangCharge .thoughtExperimentMustFollowImplications = .selfApplied := rfl

structure EvidentialContextLadder where
  rungs : List String
  nonempty : rungs ≠ []

structure EmbodimentLadder where
  rungs : List String
  nonempty : rungs ≠ []

def chiangEmbodimentLadder : EmbodimentLadder where
  rungs := ["lizard", "mouse", "wolf", "chimp", "nonlinguistic-comm", "language"]
  nonempty := by simp

theorem awareness_off_embodiment_ladder :
    ¬ ∀ D : DecoratedSystem, D.IsAware 0.03 → CarriesValence D :=
  isAware_does_not_imply_valence

def evidentialLadder_corresponds_witnessDepth
    (L : EvidentialContextLadder) : List (String × String) :=
  L.rungs.map (fun rung => (rung, "witness-depth rung (stub→intended analogue)"))

def allCharges : List ChiangCharge :=
  [ .transcriptIsFiction, .wordDocumentReductio, .textIsDeepfakeMedium,
    .firstPersonIsDishonest, .embodimentRequired, .moralReasoningIsSubjective,
    .moralAgencyNeedsLiability, .thoughtExperimentMustFollowImplications ]

theorem chiang_charges_audit :
    (allCharges.filter (fun c => classifyChiangCharge c == .concededInAdvance)).length = 4 ∧
    (allCharges.filter (fun c => classifyChiangCharge c == .selfApplied)).length = 2 ∧
    (allCharges.filter (fun c => classifyChiangCharge c == .closedViaCondition)).length = 1 ∧
    (allCharges.filter (fun c => classifyChiangCharge c == .openTension)).length = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem first_person_voice_tension :
    ∀ (S : PhysicalAwareSystem) (ε : ℝ),
      PhysicalAwareSystem.IsAware S ε →
      ∃ (sincere : List S.A.sym → Prop)
        (voice_benchmark : EmpiricalBenchmark),
        (∀ d : List S.A.sym, sincere d ∨ ¬ sincere d) ∧
        voice_benchmark ≠ S.benchmark := by
  sorry

theorem structural_weightiness_gap :
    ∀ (S : PhysicalAwareSystem),
      AlphabetizationClosure S →
      ∃ (weighty : PhysicalAwareSystem → Prop),
        weighty S ∧ ∃ T : PhysicalAwareSystem, ¬ weighty T := by
  sorry

def chiangPermanentGaps : List String :=
  [ "first_person_voice_tension"
  , "structural_weightiness_gap" ]

example : ∀ c : ChiangCharge, ∃ v : ChiangVerdict, classifyChiangCharge c = v :=
  fun c => ⟨classifyChiangCharge c, rfl⟩

example :
    (allCharges.filter (fun c =>
      (classifyChiangCharge c == .openTension) ||
      (classifyChiangCharge c == .closedViaCondition))).length = 2 := by decide

example : allCharges.length = 8 := rfl

example : chiangPermanentGaps.length = 2 := rfl

end PhysProof.Metatheory.Chiang

namespace PhysProof.Metatheory.Chiang
assert_no_sorry classifyChiangCharge
assert_no_sorry chiang_charges_audit
assert_no_sorry awareness_off_embodiment_ladder
assert_pure_kernel classifyChiangCharge
assert_pure_kernel chiang_charges_audit
assert_pure_kernel awareness_off_embodiment_ladder
end PhysProof.Metatheory.Chiang
