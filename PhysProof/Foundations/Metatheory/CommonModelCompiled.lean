import PhysProof.Foundations.Cognition.CommonModel
import PhysProof.Foundations.Cognition.CognitiveCycle
import PhysProof.Foundations.Cognition.HolographicMemory
import PhysProof.Foundations.Cognition.SuperTuring
import PhysProof.Foundations.Cognition.AwarenessBridge
import PhysProof.Validation.CognitiveArchitectureTest
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Common Model, Compiled (register sort) — The Common Model of Cognition Bulletin corpus as a register-sort. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.CommonModel

open PhysProof.Cognition

inductive CMCClaim
  | workingMemoryIsGlobalHub
  | controlAndCommunicationSeparate
  | alternativesAreDistinctHypotheses
  | daisyChainHasNoHub
  | bindingIsCommutativeAssociative
  | fanEffectFromGeometry
  | roleSensitivityNeedsNonCommutativity
  | finitePrecisionFiniteInformation
  | parallelismCannotBeatSerialSelector
  | newellBandsPartitionTime
  | cognitiveCycleIsInCognitiveBand
  | thermalVoltageIs25mV
  | mixedCMCPosteriorIs65Percent
  | cmcPreferredOnHumanFMRI
  | cognitiveCycleIs50ms
  | brainIsSuperTuring
  | standardModelConvergenceHolds
  | boxologyIsVerification
  | parametersAreEndogenous
  | humanCognitionFixesNorms
  deriving DecidableEq, Repr, Inhabited

inductive CMCVerdict
  | provenInHouse
  | correctedInHouse
  | empiricallyAnchored
  | notFinitelyTestable
  | permanentGap
  | openElsewhere
  deriving DecidableEq, Repr, Inhabited

def classifyCMCClaim : CMCClaim → CMCVerdict
  | .workingMemoryIsGlobalHub            => .provenInHouse
  | .controlAndCommunicationSeparate     => .provenInHouse
  | .alternativesAreDistinctHypotheses   => .provenInHouse
  | .daisyChainHasNoHub                  => .provenInHouse
  | .bindingIsCommutativeAssociative     => .provenInHouse
  | .fanEffectFromGeometry               => .provenInHouse
  | .roleSensitivityNeedsNonCommutativity => .provenInHouse
  | .finitePrecisionFiniteInformation    => .provenInHouse
  | .parallelismCannotBeatSerialSelector => .provenInHouse
  | .newellBandsPartitionTime            => .correctedInHouse
  | .cognitiveCycleIsInCognitiveBand     => .correctedInHouse
  | .thermalVoltageIs25mV                => .correctedInHouse
  | .mixedCMCPosteriorIs65Percent        => .correctedInHouse
  | .cmcPreferredOnHumanFMRI             => .empiricallyAnchored
  | .cognitiveCycleIs50ms                => .empiricallyAnchored
  | .brainIsSuperTuring                  => .notFinitelyTestable
  | .standardModelConvergenceHolds       => .permanentGap
  | .boxologyIsVerification              => .permanentGap
  | .parametersAreEndogenous             => .permanentGap
  | .humanCognitionFixesNorms            => .openElsewhere

def allClaims : List CMCClaim :=
  [ .workingMemoryIsGlobalHub, .controlAndCommunicationSeparate,
    .alternativesAreDistinctHypotheses, .daisyChainHasNoHub,
    .bindingIsCommutativeAssociative, .fanEffectFromGeometry,
    .roleSensitivityNeedsNonCommutativity, .finitePrecisionFiniteInformation,
    .parallelismCannotBeatSerialSelector, .newellBandsPartitionTime,
    .cognitiveCycleIsInCognitiveBand, .thermalVoltageIs25mV,
    .mixedCMCPosteriorIs65Percent, .cmcPreferredOnHumanFMRI,
    .cognitiveCycleIs50ms, .brainIsSuperTuring,
    .standardModelConvergenceHolds, .boxologyIsVerification,
    .parametersAreEndogenous, .humanCognitionFixesNorms ]

theorem cmc_claims_audit :
    (allClaims.filter (fun c => classifyCMCClaim c = .provenInHouse)).length = 9 ∧
    (allClaims.filter (fun c => classifyCMCClaim c = .correctedInHouse)).length = 4 ∧
    (allClaims.filter (fun c => classifyCMCClaim c = .empiricallyAnchored)).length = 2 ∧
    (allClaims.filter (fun c => classifyCMCClaim c = .notFinitelyTestable)).length = 1 ∧
    (allClaims.filter (fun c => classifyCMCClaim c = .permanentGap)).length = 3 ∧
    (allClaims.filter (fun c => classifyCMCClaim c = .openElsewhere)).length = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def architecturalClaims : List CMCClaim :=
  [ .workingMemoryIsGlobalHub, .controlAndCommunicationSeparate,
    .alternativesAreDistinctHypotheses, .daisyChainHasNoHub,
    .bindingIsCommutativeAssociative, .fanEffectFromGeometry,
    .roleSensitivityNeedsNonCommutativity, .finitePrecisionFiniteInformation,
    .parallelismCannotBeatSerialSelector ]

def quantitativeClaims : List CMCClaim :=
  [ .newellBandsPartitionTime, .cognitiveCycleIsInCognitiveBand,
    .thermalVoltageIs25mV, .mixedCMCPosteriorIs65Percent,
    .cmcPreferredOnHumanFMRI, .cognitiveCycleIs50ms ]

theorem architecture_survives_arithmetic_does_not :
    (architecturalClaims.filter
      (fun c => classifyCMCClaim c = .provenInHouse)).length = 9 ∧
    architecturalClaims.length = 9 ∧
    (quantitativeClaims.filter
      (fun c => classifyCMCClaim c = .correctedInHouse)).length = 4 ∧
    quantitativeClaims.length = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem architectural_and_quantitative_are_disjoint :
    ∀ c ∈ architecturalClaims, c ∉ quantitativeClaims := by decide

example : mixedCMC.IsHub CMCModule.workingMemory ∧
    ∀ c : CMCModule, mixedCMC.IsHub c → c = CMCModule.workingMemory :=
  ⟨mixedCMC_workingMemory_isHub, mixedCMC_hub_unique⟩

example : ¬ mixedCMC.IsHub CMCModule.proceduralMemory :=
  mixedCMC_proceduralMemory_not_hub

example : mixedCMC.links ≠ starProcedural.links := mixedCMC_ne_starProcedural

example : ∀ h : CMCModule,
    ¬ (daisyChain [CMCModule.perception, .workingMemory, .proceduralMemory,
                   .declarativeLTM, .action]).IsHub h :=
  daisyChain_no_hub (by decide) (by decide) (by decide) (by decide)

example (f g h : ZMod 256 → ℝ) :
    f ⊛ g = g ⊛ f ∧ (f ⊛ g) ⊛ h = f ⊛ (g ⊛ h) ∧ (kdelta 0) ⊛ f = f :=
  ⟨circConv_comm f g, circConv_assoc f g h, circConv_delta_left f⟩

example : 1 / Real.sqrt (3 : ℝ) < 1 / Real.sqrt (2 : ℝ) :=
  fan_cosine_strictAnti (by norm_num) (by norm_num)

example : ¬ ∃ x r y : ZMod 256 → ℝ, (x ⊛ r) ⊛ y ≠ (y ⊛ r) ⊛ x :=
  circConv_no_roleSensitive_pair

example (S : Set ℝ) (hK : IsCompact S) :
    ∃ net ⊆ S, net.Finite ∧ S ⊆ ⋃ x ∈ net, Metric.ball x (1 / 100) :=
  finitePrecision_finite_net S hK (by norm_num)

example (a b c d : ℝ) :
    (cmcParallelNet a b c d).capacity ≤ (cognitiveCycleRate : ℝ) :=
  cmcParallel_throughput_le_cycleRate a b c d

example : (86400 : ℚ) / 3600 = 24 ∧ (60 : ℚ) ∈ Set.Ico (10 : ℚ) 100 :=
  ⟨newell_verbalBands_not_contiguous.2.1, newell_bins_not_disjoint.1⟩

example : cognitiveCyclePeriod ∉ Set.Icc ((1 : ℚ) / 10) 10 :=
  cognitiveCycle_in_biological_decade.1

example : thermalVoltage 290 < 2500 / 100000 ∧
    (2670 : ℚ) / 100000 < thermalVoltage 310 :=
  ⟨thermal_voltage_is_290K_not_310K.2.1, thermal_voltage_is_290K_not_310K.2.2.1⟩

example : (620 : ℚ) / 1000 + 300 / 1000 + 80 / 1000 = 1 ∧
    (65 : ℚ) / 100 + 300 / 1000 + 80 / 1000 ≠ 1 :=
  bms_normalization_refutes_text_value

example (s : ℕ → ℝ) (N : ℕ) :
    ∃ t : ℕ → ℝ, Function.Periodic t (N + 1) ∧ ∀ k ≤ N, t k = s k :=
  no_finite_observation_separates s N

def cmcPermanentGapPointers : List String :=
  [ "PhysProof.Cognition.smm_convergence_unexhibited"
  , "PhysProof.Cognition.boxological_alignment_not_verification"
  , "PhysProof.Cognition.exogenous_parameters_unpriced" ]

def cmcOpenElsewherePointer : String :=
  "PhysProof.Metatheory.HonestGaps.is_implies_ought_gap"

example : allClaims.length = 20 := rfl

example : ∀ c : CMCClaim, ∃ v : CMCVerdict, classifyCMCClaim c = v :=
  fun c => ⟨classifyCMCClaim c, rfl⟩

example : (allClaims.filter (fun c => classifyCMCClaim c = .correctedInHouse)).length = 4 ∧
    (allClaims.filter (fun c => classifyCMCClaim c = .correctedInHouse)) =
      (quantitativeClaims.filter (fun c => classifyCMCClaim c = .correctedInHouse)) := by
  refine ⟨by decide, by decide⟩

example : cmcPermanentGapPointers.length = 3 ∧ cmcOpenElsewherePointer ≠ "" := by
  refine ⟨rfl, by decide⟩

end PhysProof.Metatheory.CommonModel

namespace PhysProof.Metatheory.CommonModel
assert_no_sorry classifyCMCClaim
assert_no_sorry cmc_claims_audit
assert_no_sorry architecture_survives_arithmetic_does_not
assert_no_sorry architectural_and_quantitative_are_disjoint
assert_pure_kernel classifyCMCClaim
assert_pure_kernel cmc_claims_audit
assert_pure_kernel architecture_survives_arithmetic_does_not
assert_pure_kernel architectural_and_quantitative_are_disjoint
end PhysProof.Metatheory.CommonModel
