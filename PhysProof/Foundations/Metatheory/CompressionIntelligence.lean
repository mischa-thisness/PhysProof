import PhysProof.Foundations.InformationTheory.ShannonEntropy
import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import PhysProof.Foundations.InformationTheory.SourceCoding
import PhysProof.Foundations.InformationTheory.LossUniqueness
import PhysProof.Foundations.AlgorithmicInfo.KolmogorovComplexity
import PhysProof.Foundations.AlgorithmicInfo.AlgorithmicProbability
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Compression Is Intelligence (series thesis audit) — 3Blue1Brown's Compression is Intelligence series compiled into a machine-checkable register-sort: Part 1, Reinventing Entropy. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.Compression

open PhysProof.InformationTheory

inductive EntropyClaim
  | entropyIsExpectedSurprisal
  | entropyIsCompressionLimit
  | kraftBoundsCodeLengths
  | crossEntropyUpperBoundsEntropy
  | crossEntropyIsPretrainingLoss
  | compressionIsIntelligence
  | optimalCompressorIsIdeal
  | scalingApproachesEntropyFloor
  deriving DecidableEq, Inhabited, Repr, BEq

inductive ClaimDisposition
  | provenInHouse
  | trueIdentityModelingClaim
  | statedCorrespondence
  | empiricallyCorrelated
  | permanentGap
  deriving DecidableEq, Inhabited, Repr, BEq

def classifyEntropyClaim : EntropyClaim → ClaimDisposition
  | .entropyIsExpectedSurprisal    => .provenInHouse
  | .entropyIsCompressionLimit     => .provenInHouse
  | .kraftBoundsCodeLengths        => .provenInHouse
  | .crossEntropyUpperBoundsEntropy => .provenInHouse
  | .crossEntropyIsPretrainingLoss => .trueIdentityModelingClaim
  | .compressionIsIntelligence     => .statedCorrespondence
  | .optimalCompressorIsIdeal      => .permanentGap
  | .scalingApproachesEntropyFloor => .empiricallyCorrelated

example {α : Type} [Fintype α] (p : FinDist α) :
    H p = ∑ i, p.prob i * infoContent p i ∧ 0 ≤ H p :=
  ⟨H_eq_expected_surprisal p, H_nonneg p⟩

example {α : Type} [Fintype α] (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    (∃ ℓ : α → ℕ, kraftAdmissible ℓ ∧ Hb p ≤ L p ℓ ∧ L p ℓ < Hb p + 1) ∧
    (∀ ℓ : α → ℕ, kraftAdmissible ℓ → Hb p ≤ L p ℓ) :=
  ⟨source_coding_theorem p hp, fun ℓ h => entropy_le_expected_length p ℓ h⟩

example {α : Type} [Fintype α] (p : FinDist α) (hp : ∀ i, 0 < p.prob i) :
    kraftAdmissible (shannonCode p) :=
  shannonCode_kraft_admissible p hp

example {α : Type} [Fintype α] (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    H p ≤ crossEntropy p q :=
  gibbs_inequality p q hq

example {α : Type} [Fintype α] (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    crossEntropy p q = H p + klDivD p q :=
  crossEntropy_eq_H_add_kl p q hq

theorem entropyIsExpectedSurprisal_exhibit :
    classifyEntropyClaim .entropyIsExpectedSurprisal = .provenInHouse := rfl

theorem entropyIsCompressionLimit_exhibit :
    classifyEntropyClaim .entropyIsCompressionLimit = .provenInHouse := rfl

theorem kraftBoundsCodeLengths_exhibit :
    classifyEntropyClaim .kraftBoundsCodeLengths = .provenInHouse := rfl

theorem crossEntropyUpperBoundsEntropy_exhibit :
    classifyEntropyClaim .crossEntropyUpperBoundsEntropy = .provenInHouse := rfl

theorem crossEntropyIsPretrainingLoss_exhibit :
    classifyEntropyClaim .crossEntropyIsPretrainingLoss = .trueIdentityModelingClaim := rfl

theorem compressionIsIntelligence_exhibit :
    classifyEntropyClaim .compressionIsIntelligence = .statedCorrespondence := rfl

theorem optimalCompressorIsIdeal_exhibit :
    classifyEntropyClaim .optimalCompressorIsIdeal = .permanentGap := rfl

theorem scalingApproachesEntropyFloor_exhibit :
    classifyEntropyClaim .scalingApproachesEntropyFloor = .empiricallyCorrelated := rfl

def allEntropyClaims : List EntropyClaim :=
  [ .entropyIsExpectedSurprisal, .entropyIsCompressionLimit, .kraftBoundsCodeLengths,
    .crossEntropyUpperBoundsEntropy, .crossEntropyIsPretrainingLoss,
    .compressionIsIntelligence, .optimalCompressorIsIdeal, .scalingApproachesEntropyFloor ]

theorem compression_claims_audit :
    (allEntropyClaims.filter (fun c => classifyEntropyClaim c == .provenInHouse)).length = 4 ∧
    (allEntropyClaims.filter (fun c => classifyEntropyClaim c == .trueIdentityModelingClaim)).length = 1 ∧
    (allEntropyClaims.filter (fun c => classifyEntropyClaim c == .statedCorrespondence)).length = 1 ∧
    (allEntropyClaims.filter (fun c => classifyEntropyClaim c == .empiricallyCorrelated)).length = 1 ∧
    (allEntropyClaims.filter (fun c => classifyEntropyClaim c == .permanentGap)).length = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem compression_is_not_understanding :
    ∀ {α : Type} [Fintype α] (p q : FinDist α), (∀ i, 0 < q.prob i) →
      (∃ r₀ : FinDist α, r₀ ≠ p) →
      ∃ understands : FinDist α → Prop,
        understands p ∧ ∃ r : FinDist α, ¬ understands r := by
  sorry

theorem optimal_compressor_unrealizable :
    ∀ {α : Type} [Fintype α] (_p : FinDist α),
      ∃ (attainsOptimum : (α → ℕ) → Prop) (ℓ_ideal : α → ℕ),
        attainsOptimum ℓ_ideal ∧ ∃ ℓ_real : α → ℕ, ¬ attainsOptimum ℓ_real := by
  sorry

theorem loss_minimization_is_not_agency :
    ∀ {α : Type} [Fintype α] (p : FinDist α),
      (∃ r₀ : FinDist α, r₀ ≠ p) →
      ∃ bearsAgency : FinDist α → Prop,
        bearsAgency p ∧ ∃ r : FinDist α, ¬ bearsAgency r := by
  sorry

def compressionPermanentGaps : List String :=
  [ "compression_is_not_understanding"
  , "optimal_compressor_unrealizable"
  , "loss_minimization_is_not_agency" ]

inductive CrossEntropyClaim
  | zippingRecoversLanguageTrees
  | crossEntropyIsMismatchedCodeCost
  | crossEntropyMinimizedAtTruth
  | crossEntropyIsAsymmetric
  | pretrainingLossIsAvgSurprisal
  | onlyLogMakesTruthOptimal
  | distillationSoftensTheTarget
  | klIsWastedBits
  | trainingLLMsIsCompression
  deriving DecidableEq, Inhabited, Repr, BEq

def classifyCrossEntropyClaim : CrossEntropyClaim → ClaimDisposition
  | .zippingRecoversLanguageTrees     => .empiricallyCorrelated
  | .crossEntropyIsMismatchedCodeCost => .provenInHouse
  | .crossEntropyMinimizedAtTruth     => .provenInHouse
  | .crossEntropyIsAsymmetric         => .provenInHouse
  | .pretrainingLossIsAvgSurprisal    => .trueIdentityModelingClaim
  | .onlyLogMakesTruthOptimal         => .provenInHouse
  | .distillationSoftensTheTarget     => .trueIdentityModelingClaim
  | .klIsWastedBits                   => .provenInHouse
  | .trainingLLMsIsCompression        => .statedCorrespondence

example {α : Type} [Fintype α] (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    ∃ ℓ : α → ℕ, kraftAdmissible ℓ ∧
      crossEntropyB p q ≤ L p ℓ ∧ L p ℓ < crossEntropyB p q + 1 :=
  crossEntropy_coding_theorem p q hq

example : crossEntropyB robotNew robotOld = 21 / 8 ∧ Hb robotNew = 7 / 4 :=
  ⟨robot_crossEntropyB, robot_Hb⟩

example {α : Type} [Fintype α] (p q : FinDist α) (hq : ∀ i, 0 < q.prob i)
    (hp : ∀ i, 0 < p.prob i) :
    (klDivD p q = 0 ↔ p = q) ∧
    IsLeast ((crossEntropy p) '' {r : FinDist α | ∀ i, 0 < r.prob i}) (H p) :=
  ⟨klDivD_eq_zero_iff p q hq, crossEntropy_isLeast p hp⟩

example :
    crossEntropy skewCoin (uniformDist (Fin 2))
      < crossEntropy (uniformDist (Fin 2)) skewCoin ∧
    klDivD skewCoin (uniformDist (Fin 2))
      < klDivD (uniformDist (Fin 2)) skewCoin :=
  ⟨crossEntropy_asymm_witness, klDivD_asymm_witness⟩

example {α : Type} [Fintype α] [DecidableEq α] (a : α) (q : FinDist α) :
    crossEntropy (dirac a) q = - Real.log (q.prob a) :=
  crossEntropy_dirac a q

example (F F' : ℝ → ℝ)
    (hF : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (F' x) x)
    (hmin : ChordMinAtTruth F)
    (hanti : StrictAntiOn F (Set.Ioo (0:ℝ) 1)) :
    ∃ a d : ℝ, 0 < a ∧ ∀ x ∈ Set.Ioo (0:ℝ) 1,
      F x = -a * Real.log x + d :=
  loss_forced_to_neg_log F F' hF hmin hanti

example (a d : ℝ) (ha : 0 ≤ a) (F : ℝ → ℝ)
    (hFeq : ∀ x ∈ Set.Ioo (0:ℝ) 1, F x = -a * Real.log x + d) :
    ChordMinAtTruth F :=
  negLog_chordMinAtTruth a d ha F hFeq

example {α : Type} [Fintype α] (t : FinDist α) {S : Set (FinDist α)}
    (hS : ∀ s ∈ S, ∀ i, 0 < s.prob i) {s₀ : FinDist α} (hs₀ : s₀ ∈ S) :
    IsMinOn (fun s => crossEntropy t s) S s₀ ↔
      IsMinOn (fun s => klDivD t s) S s₀ :=
  crossEntropy_isMinOn_iff_klDivD t hS hs₀

example {α : Type} [Fintype α] (p q : FinDist α) (hq : ∀ i, 0 < q.prob i) :
    klDivD p q = crossEntropy p q - H p ∧
    klDivD p q / Real.log 2 = crossEntropyB p q - Hb p :=
  ⟨klDivD_eq_crossEntropy_sub_H p q hq, klDivD_div_log_two p q hq⟩

example : klDivD robotNew robotOld / Real.log 2 = 7 / 8 := robot_wasted_bits

theorem zippingRecoversLanguageTrees_exhibit :
    classifyCrossEntropyClaim .zippingRecoversLanguageTrees
      = .empiricallyCorrelated := rfl

theorem crossEntropyIsMismatchedCodeCost_exhibit :
    classifyCrossEntropyClaim .crossEntropyIsMismatchedCodeCost
      = .provenInHouse := rfl

theorem crossEntropyMinimizedAtTruth_exhibit :
    classifyCrossEntropyClaim .crossEntropyMinimizedAtTruth
      = .provenInHouse := rfl

theorem crossEntropyIsAsymmetric_exhibit :
    classifyCrossEntropyClaim .crossEntropyIsAsymmetric
      = .provenInHouse := rfl

theorem pretrainingLossIsAvgSurprisal_exhibit :
    classifyCrossEntropyClaim .pretrainingLossIsAvgSurprisal
      = .trueIdentityModelingClaim := rfl

theorem onlyLogMakesTruthOptimal_exhibit :
    classifyCrossEntropyClaim .onlyLogMakesTruthOptimal
      = .provenInHouse := rfl

theorem distillationSoftensTheTarget_exhibit :
    classifyCrossEntropyClaim .distillationSoftensTheTarget
      = .trueIdentityModelingClaim := rfl

theorem klIsWastedBits_exhibit :
    classifyCrossEntropyClaim .klIsWastedBits = .provenInHouse := rfl

theorem trainingLLMsIsCompression_exhibit :
    classifyCrossEntropyClaim .trainingLLMsIsCompression
      = .statedCorrespondence := rfl

def allCrossEntropyClaims : List CrossEntropyClaim :=
  [ .zippingRecoversLanguageTrees, .crossEntropyIsMismatchedCodeCost,
    .crossEntropyMinimizedAtTruth, .crossEntropyIsAsymmetric,
    .pretrainingLossIsAvgSurprisal, .onlyLogMakesTruthOptimal,
    .distillationSoftensTheTarget, .klIsWastedBits,
    .trainingLLMsIsCompression ]

theorem part2_claims_audit :
    (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .provenInHouse)).length = 5 ∧
    (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .trueIdentityModelingClaim)).length = 2 ∧
    (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .statedCorrespondence)).length = 1 ∧
    (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .empiricallyCorrelated)).length = 1 ∧
    (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .permanentGap)).length = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem series_claims_audit :
    (allEntropyClaims.filter
      (fun c => classifyEntropyClaim c == .provenInHouse)).length
    + (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .provenInHouse)).length = 9 ∧
    (allEntropyClaims.filter
      (fun c => classifyEntropyClaim c == .trueIdentityModelingClaim)).length
    + (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .trueIdentityModelingClaim)).length = 3 ∧
    (allEntropyClaims.filter
      (fun c => classifyEntropyClaim c == .statedCorrespondence)).length
    + (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .statedCorrespondence)).length = 2 ∧
    (allEntropyClaims.filter
      (fun c => classifyEntropyClaim c == .empiricallyCorrelated)).length
    + (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .empiricallyCorrelated)).length = 2 ∧
    (allEntropyClaims.filter
      (fun c => classifyEntropyClaim c == .permanentGap)).length
    + (allCrossEntropyClaims.filter
      (fun c => classifyCrossEntropyClaim c == .permanentGap)).length = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

example : ∀ c : EntropyClaim, ∃ v : ClaimDisposition, classifyEntropyClaim c = v :=
  fun c => ⟨classifyEntropyClaim c, rfl⟩

example :
    (allEntropyClaims.filter (fun c => classifyEntropyClaim c != .provenInHouse)).length = 4 := by
  decide

example : allEntropyClaims.length = 8 := rfl

example : allCrossEntropyClaims.length = 9 := rfl
example : allEntropyClaims.length + allCrossEntropyClaims.length = 17 := rfl

example : ∀ c : CrossEntropyClaim,
    ∃ v : ClaimDisposition, classifyCrossEntropyClaim c = v :=
  fun c => ⟨classifyCrossEntropyClaim c, rfl⟩

example : compressionPermanentGaps.length = 3 := rfl

end PhysProof.Metatheory.Compression

namespace PhysProof.Metatheory.Compression
assert_no_sorry classifyEntropyClaim
assert_no_sorry compression_claims_audit
assert_no_sorry classifyCrossEntropyClaim
assert_no_sorry part2_claims_audit
assert_no_sorry series_claims_audit
assert_pure_kernel classifyEntropyClaim
assert_pure_kernel compression_claims_audit
assert_pure_kernel classifyCrossEntropyClaim
assert_pure_kernel part2_claims_audit
assert_pure_kernel series_claims_audit
end PhysProof.Metatheory.Compression
