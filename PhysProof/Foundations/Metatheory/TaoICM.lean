import PhysProof.Foundations.ProofEconomy.Pipeline
import PhysProof.Foundations.ProofEconomy.Goodhart
import PhysProof.Foundations.ProofEconomy.ExpositionChannel
import PhysProof.Foundations.Metatheory.HonestGaps
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Tao ICM 2026 (Proof Indigestion, compiled) — Terence Tao's ICM 2026 public lecture Mathematics in the age of AI (2026-07-24) compiled into a machine-checkable register-sort. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.TaoICM

open PhysProof.ProofEconomy
open PhysProof.InformationTheory

inductive TaoClaim
  | crisisInValuesMirrorsFoundations
  | capabilityConjectureIsAFamily
  | analysisIsOrthogonalToCapability
  | goalsWereCorrelatedThenDiverge
  | goodhartAppliesToProofMetrics
  | problemSolvingIsAFlowNetwork
  | accelerationSaturatesAtTheBottleneck
  | backlogsAccumulateAtOverfedStages
  | scarcityToAbundanceIsARegimeChange
  | aiExpositionInvertsEmphasis
  | frictionIsInformationNotNoise
  | verificationCanOutrunUnderstanding
  | digestionIsUnderweightedVsGeneration
  | communityAcceptanceIsExternal
  | expertTalkGateIsTheRightRule
  | valuesMustBeCodified
  deriving DecidableEq, Inhabited, Repr, BEq

inductive Verdict
  | provenInHouse
  | partialAnalogy
  | empiricallyAnchored
  | selfApplied
  | permanentGap
  deriving DecidableEq, Inhabited, Repr, BEq

def classifyTaoClaim : TaoClaim → Verdict
  | .crisisInValuesMirrorsFoundations   => .partialAnalogy
  | .capabilityConjectureIsAFamily      => .provenInHouse
  | .analysisIsOrthogonalToCapability   => .provenInHouse
  | .goalsWereCorrelatedThenDiverge     => .provenInHouse
  | .goodhartAppliesToProofMetrics      => .provenInHouse
  | .problemSolvingIsAFlowNetwork       => .provenInHouse
  | .accelerationSaturatesAtTheBottleneck => .provenInHouse
  | .backlogsAccumulateAtOverfedStages  => .provenInHouse
  | .scarcityToAbundanceIsARegimeChange => .provenInHouse
  | .aiExpositionInvertsEmphasis        => .empiricallyAnchored
  | .frictionIsInformationNotNoise      => .provenInHouse
  | .verificationCanOutrunUnderstanding => .selfApplied
  | .digestionIsUnderweightedVsGeneration => .selfApplied
  | .communityAcceptanceIsExternal      => .permanentGap
  | .expertTalkGateIsTheRightRule       => .permanentGap
  | .valuesMustBeCodified               => .permanentGap

structure CapabilitySpec where
  horizonYears : ℝ
  costUSD : ℝ
  supervision : ℝ
  taskBreadth : ℝ
  fieldBreadth : ℝ
  successRate : ℝ
  quality : ℝ

def CapabilitySpec.atLeastAsStrong (s t : CapabilitySpec) : Prop :=
  s.horizonYears ≤ t.horizonYears ∧ s.costUSD ≤ t.costUSD ∧
  s.supervision ≤ t.supervision ∧ t.taskBreadth ≤ s.taskBreadth ∧
  t.fieldBreadth ≤ s.fieldBreadth ∧ t.successRate ≤ s.successRate ∧
  t.quality ≤ s.quality

theorem CapabilitySpec.atLeastAsStrong_refl (s : CapabilitySpec) : s.atLeastAsStrong s :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem CapabilitySpec.atLeastAsStrong_trans {s t u : CapabilitySpec}
    (h₁ : s.atLeastAsStrong t) (h₂ : t.atLeastAsStrong u) : s.atLeastAsStrong u :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
   h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.1.trans h₁.2.2.2.2.1,
   h₂.2.2.2.2.2.1.trans h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.2.trans h₁.2.2.2.2.2.2⟩

theorem capability_order_not_total :
    ∃ s t : CapabilitySpec, ¬ s.atLeastAsStrong t ∧ ¬ t.atLeastAsStrong s := by
  refine ⟨⟨1, 1000, 0, 1, 1, 1, 1⟩, ⟨5, 10, 0, 1, 1, 1, 1⟩, ?_, ?_⟩
  · intro h
    have hc := h.2.1
    simp only [CapabilitySpec.atLeastAsStrong] at hc
    norm_num at hc
  · intro h
    have hh := h.1
    simp only [CapabilitySpec.atLeastAsStrong] at hh
    norm_num at hh

def WorkingHypothesis (gen : ℕ → ℝ) : Prop := ∀ B : ℝ, ∃ t : ℕ, B < gen t

theorem indigestion_under_WH {gen : ℕ → ℝ} (hWH : WorkingHypothesis gen)
    (service B : ℝ) :
    ∃ t : ℕ, service < gen t ∧ ∃ k : ℕ, B < backlog (gen t) service k := by
  obtain ⟨t, ht⟩ := hWH service
  exact ⟨t, ht, backlog_unbounded ht B⟩

theorem indigestion_unconditional {arrival service : ℝ} (h : service < arrival) (B : ℝ) :
    ∃ k : ℕ, B < backlog arrival service k :=
  backlog_unbounded h B

theorem analysis_orthogonal_to_capability :
    (∀ (gen : ℕ → ℝ), WorkingHypothesis gen → ∀ service B : ℝ,
        ∃ t : ℕ, service < gen t ∧ ∃ k : ℕ, B < backlog (gen t) service k) ∧
    (∀ arrival service : ℝ, service < arrival → ∀ B : ℝ,
        ∃ k : ℕ, B < backlog arrival service k) :=
  ⟨fun _gen hWH service B => indigestion_under_WH hWH service B,
   fun _ _ h B => indigestion_unconditional h B⟩

example : ∃ s t : CapabilitySpec, ¬ s.atLeastAsStrong t ∧ ¬ t.atLeastAsStrong s :=
  capability_order_not_total

example :
    (∀ (gen : ℕ → ℝ), WorkingHypothesis gen → ∀ service B : ℝ,
        ∃ t : ℕ, service < gen t ∧ ∃ k : ℕ, B < backlog (gen t) service k) ∧
    (∀ arrival service : ℝ, service < arrival → ∀ B : ℝ,
        ∃ k : ℕ, B < backlog arrival service k) :=
  analysis_orthogonal_to_capability

example :
    (∀ i, IsMaxOn (twoGoals i) naturalRegime 1) ∧
    (∀ p : ℝ → ℝ, FaithfulProxy p twoGoals extendedRegime →
      ¬ ∃ x ∈ extendedRegime, IsMaxOn p extendedRegime x) :=
  tao_divergence

example (B : ℝ) : ∃ x : ℝ, B < countProxy x ∧ regimeValue x < -B :=
  goodhart_decoupling B

example {p v : ℝ → ℝ} {A : Set ℝ} (h : AlignedOn p v A) {x : ℝ} (hx : x ∈ A) :
    IsMaxOn p A x ↔ IsMaxOn v A x :=
  isMaxOn_iff_of_alignedOn h hx

example {n : Net} (h : n.IsChain) :
    IsLeast {c : ℝ | c ∈ n.stageCaps} n.capacity :=
  Net.chain_capacity_isLeast h

example (b a : Net) : (Net.series a b).capacity ≤ b.capacity := Net.saturation b a

example (ver expo pub canon : ℝ) :
    ∀ gen' : ℝ, (taoChain gen' ver expo pub canon).capacity
      ≤ min ver (min expo (min pub canon)) :=
  taoChain_generation_saturates ver expo pub canon

example {arrival service : ℝ} (h : arrival ≤ service) (k : ℕ) :
    backlog arrival service k = 0 :=
  backlog_eq_zero_of_le h k

example {arrival service : ℝ} (h : service < arrival) (B : ℝ) :
    ∃ k : ℕ, B < backlog arrival service k :=
  backlog_unbounded h B

example (g d : ℝ) :
    (g ≤ d → (Net.series (.stage "generation" g) (.stage "downstream" d)).capacity = g) ∧
    (d ≤ g → (Net.series (.stage "generation" g) (.stage "downstream" d)).capacity = d) ∧
    (∀ g' : ℝ, d ≤ g' →
      (Net.series (.stage "generation" g') (.stage "downstream" d)).capacity = d) :=
  bottleneck_migrates g d

example {α : Type} [Fintype α] (d a : FinDist α) (ha : ∀ i, 0 < a.prob i) :
    readingCost d a - H d = klDivD d a :=
  friction_value_eq_klDiv d a ha

example {α : Type} [Fintype α] [Nonempty α] (d d' : FinDist α) :
    readingCost d (uniformDist α) = readingCost d' (uniformDist α) :=
  flattening_carries_no_signal d d'

example :
    readingCost (uniformDist (Fin 2)) (uniformDist (Fin 2))
      < readingCost (uniformDist (Fin 2)) skewCoin :=
  misleading_worse_than_flat

theorem crisisInValuesMirrorsFoundations_exhibit :
    classifyTaoClaim .crisisInValuesMirrorsFoundations = .partialAnalogy := rfl

theorem capabilityConjectureIsAFamily_exhibit :
    classifyTaoClaim .capabilityConjectureIsAFamily = .provenInHouse := rfl

theorem analysisIsOrthogonalToCapability_exhibit :
    classifyTaoClaim .analysisIsOrthogonalToCapability = .provenInHouse := rfl

theorem goalsWereCorrelatedThenDiverge_exhibit :
    classifyTaoClaim .goalsWereCorrelatedThenDiverge = .provenInHouse := rfl

theorem goodhartAppliesToProofMetrics_exhibit :
    classifyTaoClaim .goodhartAppliesToProofMetrics = .provenInHouse := rfl

theorem problemSolvingIsAFlowNetwork_exhibit :
    classifyTaoClaim .problemSolvingIsAFlowNetwork = .provenInHouse := rfl

theorem accelerationSaturatesAtTheBottleneck_exhibit :
    classifyTaoClaim .accelerationSaturatesAtTheBottleneck = .provenInHouse := rfl

theorem backlogsAccumulateAtOverfedStages_exhibit :
    classifyTaoClaim .backlogsAccumulateAtOverfedStages = .provenInHouse := rfl

theorem scarcityToAbundanceIsARegimeChange_exhibit :
    classifyTaoClaim .scarcityToAbundanceIsARegimeChange = .provenInHouse := rfl

theorem aiExpositionInvertsEmphasis_exhibit :
    classifyTaoClaim .aiExpositionInvertsEmphasis = .empiricallyAnchored := rfl

theorem frictionIsInformationNotNoise_exhibit :
    classifyTaoClaim .frictionIsInformationNotNoise = .provenInHouse := rfl

theorem verificationCanOutrunUnderstanding_exhibit :
    classifyTaoClaim .verificationCanOutrunUnderstanding = .selfApplied := rfl

theorem digestionIsUnderweightedVsGeneration_exhibit :
    classifyTaoClaim .digestionIsUnderweightedVsGeneration = .selfApplied := rfl

theorem communityAcceptanceIsExternal_exhibit :
    classifyTaoClaim .communityAcceptanceIsExternal = .permanentGap := rfl

theorem expertTalkGateIsTheRightRule_exhibit :
    classifyTaoClaim .expertTalkGateIsTheRightRule = .permanentGap := rfl

theorem valuesMustBeCodified_exhibit :
    classifyTaoClaim .valuesMustBeCodified = .permanentGap := rfl

def allTaoClaims : List TaoClaim :=
  [ .crisisInValuesMirrorsFoundations, .capabilityConjectureIsAFamily,
    .analysisIsOrthogonalToCapability, .goalsWereCorrelatedThenDiverge,
    .goodhartAppliesToProofMetrics, .problemSolvingIsAFlowNetwork,
    .accelerationSaturatesAtTheBottleneck, .backlogsAccumulateAtOverfedStages,
    .scarcityToAbundanceIsARegimeChange, .aiExpositionInvertsEmphasis,
    .frictionIsInformationNotNoise, .verificationCanOutrunUnderstanding,
    .digestionIsUnderweightedVsGeneration, .communityAcceptanceIsExternal,
    .expertTalkGateIsTheRightRule, .valuesMustBeCodified ]

theorem tao_claims_audit :
    (allTaoClaims.filter (fun c => classifyTaoClaim c == .provenInHouse)).length = 9 ∧
    (allTaoClaims.filter (fun c => classifyTaoClaim c == .partialAnalogy)).length = 1 ∧
    (allTaoClaims.filter (fun c => classifyTaoClaim c == .empiricallyAnchored)).length = 1 ∧
    (allTaoClaims.filter (fun c => classifyTaoClaim c == .selfApplied)).length = 2 ∧
    (allTaoClaims.filter (fun c => classifyTaoClaim c == .permanentGap)).length = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem community_acceptance_not_author_optimizable :
    ∀ (Artifact : Type) (a₀ a₁ : Artifact), a₀ ≠ a₁ →
      ∃ (authorEffort : Artifact → ℝ) (accepted : Artifact → Prop),
        authorEffort a₀ = authorEffort a₁ ∧ accepted a₀ ∧ ¬ accepted a₁ := by
  sorry

theorem expert_talk_gate_has_no_verifier :
    ∀ (Result : Type) (verified : Result → Prop) (r₀ r₁ : Result),
      verified r₀ → verified r₁ → r₀ ≠ r₁ →
      ∃ passesTalkGate : Result → Prop,
        passesTalkGate r₀ ∧ ¬ passesTalkGate r₁ := by
  sorry

theorem values_codification_meets_is_ought :
    ∀ (Practice : Type) (describes : Practice → Prop) (p₀ p₁ : Practice),
      describes p₀ → describes p₁ → p₀ ≠ p₁ →
      ∃ endorsed : Practice → Prop,
        endorsed p₀ ∧ ¬ endorsed p₁ := by
  sorry

def taoPermanentGaps : List String :=
  [ "community_acceptance_not_author_optimizable"
  , "expert_talk_gate_has_no_verifier"
  , "values_codification_meets_is_ought" ]

example : ∀ c : TaoClaim, ∃ v : Verdict, classifyTaoClaim c = v :=
  fun c => ⟨classifyTaoClaim c, rfl⟩

example : allTaoClaims.length = 16 := rfl

example : (allTaoClaims.filter (fun c => classifyTaoClaim c != .provenInHouse)).length = 7 := by
  decide

example : taoPermanentGaps.length = 3 := rfl

example (s : CapabilitySpec) : s.atLeastAsStrong s := CapabilitySpec.atLeastAsStrong_refl s

end PhysProof.Metatheory.TaoICM

namespace PhysProof.Metatheory.TaoICM
assert_no_sorry classifyTaoClaim
assert_no_sorry tao_claims_audit
assert_no_sorry capability_order_not_total
assert_no_sorry indigestion_under_WH
assert_no_sorry indigestion_unconditional
assert_no_sorry analysis_orthogonal_to_capability
assert_pure_kernel classifyTaoClaim
assert_pure_kernel tao_claims_audit
assert_pure_kernel capability_order_not_total
assert_pure_kernel indigestion_under_WH
assert_pure_kernel indigestion_unconditional
end PhysProof.Metatheory.TaoICM
