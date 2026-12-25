import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.RawData.MicroKernel

/-! Generic E4 Discharge Core — Provenance, fold-linked wealth, temporal lock, and tier honesty. -/

namespace PhysProof.Validation.RawData

inductive DataDomain where
  | BellOptics
  | Cosmology
  | Collider
  | Neutrino
  | GravitationalWave
  | TabletopPrecision
  | QuantumProcessor
deriving DecidableEq, Repr

inductive EmpiricalTier where
  | E4RawKernel
  | E35OffKernelReduction
  | E3PublishedValue
deriving DecidableEq, Repr

def EmpiricalTier.code : EmpiricalTier → Nat
  | .E4RawKernel => 4
  | .E35OffKernelReduction => 5
  | .E3PublishedValue => 3

def EmpiricalTier.tierLabel : EmpiricalTier → String
  | .E4RawKernel => "tier_e4_kernel_statistical_reduction"
  | .E35OffKernelReduction => "tier_e35_off_kernel_reduction"
  | .E3PublishedValue => "tier_e3_published_value"

structure RawDatasetProvenance where
  experimentName : String
  doi : String
  sha256 : String
  licenseSpdx : String
  publishedCountSummary : String
  rawArchiveUrl : String
  trialCount : Nat
  dataReleaseTimestampUtc : Nat
  zeroBundledRawData : Bool := true
deriving DecidableEq, Repr

inductive CausalStatus where
  | RetrospectiveCanonical
  | PostHocSandboxInvalid
  | ProspectivePreCommitted
deriving DecidableEq, Repr

def CausalStatus.isValidForE4 : CausalStatus → Bool
  | .RetrospectiveCanonical => true
  | .PostHocSandboxInvalid => false
  | .ProspectivePreCommitted => true

theorem postHocSandbox_invalid_for_E4 :
    CausalStatus.isValidForE4 CausalStatus.PostHocSandboxInvalid = false :=
  rfl

theorem retrospectiveCanonical_valid_for_E4 :
    CausalStatus.isValidForE4 CausalStatus.RetrospectiveCanonical = true :=
  rfl

theorem prospectivePreCommitted_valid_for_E4 :
    CausalStatus.isValidForE4 CausalStatus.ProspectivePreCommitted = true :=
  rfl

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isSha256Hex (s : String) : Bool :=
  s.length == 64 && s.toList.all isLowerHexChar

def isNonEmptyScope (s : String) : Bool :=
  Nat.blt 0 s.length

structure PreRegistrationCommitment where
  commitmentSha256 : String
  preRegTimestampUtc : Nat
  dataReleaseTimestampUtc : Nat
  holdoutManifestHash : String
deriving DecidableEq, Repr

def PreRegistrationCommitment.isValidPreCommitment (c : PreRegistrationCommitment) : Bool :=
  isSha256Hex c.commitmentSha256 &&
    Nat.blt c.preRegTimestampUtc c.dataReleaseTimestampUtc &&
    isSha256Hex c.holdoutManifestHash

def checkCausalAndPreReg (cs : CausalStatus) (preReg : Option PreRegistrationCommitment) : Bool :=
  match cs with
  | .RetrospectiveCanonical => true
  | .PostHocSandboxInvalid => false
  | .ProspectivePreCommitted =>
    match preReg with
    | some c => c.isValidPreCommitment
    | none => false

def checkCausalTimestampLock (cs : CausalStatus) (preReg : Option PreRegistrationCommitment)
    (dataReleaseTimestampUtc analysisCommitTimestampUtc : Nat) : Bool :=
  match cs with
  | .RetrospectiveCanonical => Nat.ble dataReleaseTimestampUtc analysisCommitTimestampUtc
  | .PostHocSandboxInvalid => false
  | .ProspectivePreCommitted =>
    match preReg with
    | some c =>
      c.isValidPreCommitment &&
        (c.dataReleaseTimestampUtc == dataReleaseTimestampUtc) &&
        (c.preRegTimestampUtc == analysisCommitTimestampUtc)
    | none => false

def listNoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ listNoDup xs

theorem listNoDup_zero_one : listNoDup [0, 1] := by
  refine ⟨?_, ?_, trivial⟩
  · intro h
    cases h with
    | tail _ h2 => cases h2
  · intro h
    cases h

theorem negControl_duplicate_outcomes_rejected : ¬ listNoDup [0, 1, 1] := by
  intro h
  exact h.2.1 (List.Mem.head [])

structure NullOutcomeModel (α : Type) where
  outcomes : List α
  outcomesNoDup : listNoDup outcomes
  nullKernel : List α → α → Nat
  nullDen : Nat
  nullDen_pos : 0 < nullDen
  nullNormalized : ∀ h, MicroKernel.listSum outcomes (fun x => nullKernel h x) = nullDen
  betNum : Nat → List α → α → Nat
  betDen : Nat
  betDen_pos : 0 < betDen
  supermartingale :
    ∀ t h, MicroKernel.listSum outcomes (fun x => nullKernel h x * betNum t h x) ≤
      nullDen * betDen

theorem NullOutcomeModel.ville_bound {α : Type} (m : NullOutcomeModel α)
    (n initW thresh : Nat) :
    thresh * MicroKernel.hitMass m.outcomes m.nullKernel m.nullDen
        m.betNum m.betDen n [] initW thresh ≤
      initW * m.nullDen ^ n :=
  MicroKernel.finiteTree_ville_bound m.outcomes m.nullKernel m.nullDen
    m.betNum m.betDen m.betDen_pos m.supermartingale n initW thresh

structure WealthFactorBlock where
  outcome : Nat
  factor : MicroKernel.DyadicLBInt
  count : Nat
deriving DecidableEq, Repr

def WealthFactorBlock.LinkedToNullModel (m : NullOutcomeModel Nat)
    (b : WealthFactorBlock) : Prop :=
  b.outcome ∈ m.outcomes ∧
  (∀ h, 0 < m.nullKernel h b.outcome) ∧
  (∀ t h,
    b.factor.mant * m.betDen * MicroKernel.pow2Num b.factor.exp ≤
      m.betNum t h b.outcome * MicroKernel.pow2Den b.factor.exp)

def repeatOutcome (x : Nat) : Nat → List Nat → List Nat
  | 0, h => h
  | n + 1, h => repeatOutcome x n (x :: h)

def foldRealizedNullProbNumStep (m : NullOutcomeModel Nat) (x : Nat) :
    Nat → List Nat → Nat
  | 0, _ => 1
  | n + 1, h => m.nullKernel h x * foldRealizedNullProbNumStep m x n (x :: h)

def foldRealizedNullProbNum (m : NullOutcomeModel Nat) :
    List Nat → List WealthFactorBlock → Nat
  | _, [] => 1
  | h, b :: bs =>
    foldRealizedNullProbNumStep m b.outcome b.count h *
      foldRealizedNullProbNum m (repeatOutcome b.outcome b.count h) bs

def foldNullProbDen (m : NullOutcomeModel Nat) : List WealthFactorBlock → Nat
  | [] => 1
  | b :: bs => m.nullDen ^ b.count * foldNullProbDen m bs

def foldWealthExact : List WealthFactorBlock → MicroKernel.DyadicLBInt
  | [] => ⟨1, 0⟩
  | b :: bs =>
    MicroKernel.DyadicLBInt.mulExact
      (MicroKernel.DyadicLBInt.powExact b.factor b.count)
      (foldWealthExact bs)

def foldBlockCount : List WealthFactorBlock → Nat
  | [] => 0
  | b :: bs => b.count + foldBlockCount bs

theorem foldWealthExact_singleton (b : WealthFactorBlock) :
    foldWealthExact [b] = MicroKernel.DyadicLBInt.powExact b.factor b.count := by
  unfold foldWealthExact
  exact MicroKernel.DyadicLBInt.mulExact_one_right _

theorem foldWealthExact_pair (b₁ b₂ : WealthFactorBlock) :
    foldWealthExact [b₁, b₂] =
      MicroKernel.DyadicLBInt.mulExact
        (MicroKernel.DyadicLBInt.powExact b₁.factor b₁.count)
        (MicroKernel.DyadicLBInt.powExact b₂.factor b₂.count) := by
  unfold foldWealthExact
  rw [foldWealthExact_singleton]

structure E4DischargeCore where
  domain : DataDomain
  provenance : RawDatasetProvenance
  provenanceSha256Valid : isSha256Hex provenance.sha256 = true
  zeroBundledRawDataValid : provenance.zeroBundledRawData = true
  causalStatus : CausalStatus
  causalStatusValid : causalStatus.isValidForE4 = true
  analysisCommitTimestampUtc : Nat
  preReg : Option PreRegistrationCommitment
  retrospectiveRequiresReleased :
    causalStatus = CausalStatus.RetrospectiveCanonical →
      provenance.dataReleaseTimestampUtc ≤ analysisCommitTimestampUtc
  prospectiveRequiresPreReg :
    causalStatus = CausalStatus.ProspectivePreCommitted →
      ∃ c, preReg = some c ∧
        c.isValidPreCommitment = true ∧
        c.dataReleaseTimestampUtc = provenance.dataReleaseTimestampUtc ∧
        c.preRegTimestampUtc = analysisCommitTimestampUtc
  etier : EmpiricalTier
  kernelScope : String
  offKernelReductionScope : String
  kernelScopeNonEmpty : isNonEmptyScope kernelScope = true
  etierHonestyValid :
    etier = EmpiricalTier.E4RawKernel → isNonEmptyScope offKernelReductionScope = false
  e35DisclosesOffKernel :
    etier = EmpiricalTier.E35OffKernelReduction → isNonEmptyScope offKernelReductionScope = true
  e3HasNoDischarge : etier ≠ EmpiricalTier.E3PublishedValue
  heraldingFilterKernelChecked : Bool
  externalIngestionScope : String
  externalIngestionDisclosed :
    heraldingFilterKernelChecked = false → isNonEmptyScope externalIngestionScope = true
  isSyntheticFixture : Bool
  nullHypothesisScope : String
  nullHypothesisScopeNonEmpty : isNonEmptyScope nullHypothesisScope = true
  nullModelKernelChecked : Bool
  nullModelAssumptionScope : String
  nullModelAssumptionDisclosed :
    nullModelKernelChecked = false → isNonEmptyScope nullModelAssumptionScope = true
  e4RequiresGroundedEmpirical :
    etier = EmpiricalTier.E4RawKernel →
      isSyntheticFixture = false ∧
        isNonEmptyScope provenance.doi = true ∧
        nullModelKernelChecked = true
  nonOverlappingBlockCount : Nat
  blockCount_pos : 0 < nonOverlappingBlockCount
  nullModel : NullOutcomeModel Nat
  wealthBlocks : List WealthFactorBlock
  wealthBlocksLinked : ∀ b, b ∈ wealthBlocks → b.LinkedToNullModel nullModel
  wealthFoldCountValid :
    nonOverlappingBlockCount ≤ foldBlockCount wealthBlocks ∧
      foldBlockCount wealthBlocks ≤ provenance.trialCount
  villeWealthLB : MicroKernel.DyadicLBInt
  villeWealthLB_sound :
    MicroKernel.DyadicLBInt.le villeWealthLB (foldWealthExact wealthBlocks)
  villeThreshNum : Nat
  villeThreshDen : Nat
  villeThreshNum_pos : 0 < villeThreshNum
  villeThreshDen_pos : 0 < villeThreshDen
  villeWealthExceeds :
    villeThreshNum * MicroKernel.pow2Den villeWealthLB.exp ≤
      villeThreshDen * villeWealthLB.mant * MicroKernel.pow2Num villeWealthLB.exp
  summaryStatisticLabel : String

def E4DischargeCore.villeWealthExact (e : E4DischargeCore) : MicroKernel.DyadicLBInt :=
  foldWealthExact e.wealthBlocks

def E4DischargeCore.effectiveEpistemicClass (e : E4DischargeCore) : String :=
  if e.isSyntheticFixture then
    "synthetic_schema_fixture"
  else
    match e.etier with
    | .E35OffKernelReduction => "class_c_empirical_unverified_by_kernel"
    | .E3PublishedValue => "class_c_empirical_unverified_by_kernel"
    | .E4RawKernel =>
      if e.nullModelKernelChecked && e.heraldingFilterKernelChecked then
        "class_a_raw_kernel_verified"
      else if e.nullModelKernelChecked then
        "class_a_raw_kernel_conditional_ingestion"
      else
        "class_c_empirical_unverified_by_kernel"

private theorem and_eq_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem and_eq_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

private theorem listSum_mem_le {α : Type} (l : List α) (f : α → Nat) {x : α} (hx : x ∈ l) :
    f x ≤ MicroKernel.listSum l f := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    cases hx with
    | head => exact Nat.le_add_right (f x) (MicroKernel.listSum as f)
    | tail _ hmem =>
      exact Nat.le_trans (ih hmem) (Nat.le_add_left (MicroKernel.listSum as f) (f a))

private theorem block_nullKernel_mul_factor_le_at (m : NullOutcomeModel Nat)
    (b : WealthFactorBlock) (h : List Nat) (hlink : b.LinkedToNullModel m) :
    m.nullKernel h b.outcome * b.factor.mant * MicroKernel.pow2Num b.factor.exp ≤
      m.nullDen * MicroKernel.pow2Den b.factor.exp := by
  have hsup : m.nullKernel h b.outcome * m.betNum 0 h b.outcome ≤ m.nullDen * m.betDen :=
    Nat.le_trans
      (listSum_mem_le m.outcomes (fun x => m.nullKernel h x * m.betNum 0 h x) hlink.1)
      (m.supermartingale 0 h)
  have h1 := Nat.mul_le_mul_left (m.nullKernel h b.outcome) (hlink.2.2 0 h)
  have h2 :
      m.nullKernel h b.outcome * (m.betNum 0 h b.outcome * MicroKernel.pow2Den b.factor.exp) ≤
      (m.nullDen * MicroKernel.pow2Den b.factor.exp) * m.betDen := by
    rw [← Nat.mul_assoc (m.nullKernel h b.outcome)]
    have hstep := Nat.mul_le_mul_right (MicroKernel.pow2Den b.factor.exp) hsup
    rw [Nat.mul_assoc m.nullDen m.betDen (MicroKernel.pow2Den b.factor.exp),
        Nat.mul_comm m.betDen (MicroKernel.pow2Den b.factor.exp),
        ← Nat.mul_assoc m.nullDen (MicroKernel.pow2Den b.factor.exp) m.betDen] at hstep
    exact hstep
  have h3 := Nat.le_trans h1 h2
  have hlhs :
      m.nullKernel h b.outcome *
          (b.factor.mant * m.betDen * MicroKernel.pow2Num b.factor.exp) =
      (m.nullKernel h b.outcome * b.factor.mant * MicroKernel.pow2Num b.factor.exp) * m.betDen := by
    rw [Nat.mul_assoc b.factor.mant m.betDen (MicroKernel.pow2Num b.factor.exp),
        Nat.mul_comm m.betDen (MicroKernel.pow2Num b.factor.exp),
        ← Nat.mul_assoc b.factor.mant (MicroKernel.pow2Num b.factor.exp) m.betDen,
        ← Nat.mul_assoc (m.nullKernel h b.outcome),
        ← Nat.mul_assoc (m.nullKernel h b.outcome) b.factor.mant]
  rw [hlhs] at h3
  exact Nat.le_of_mul_le_mul_right h3 m.betDen_pos

private theorem nat_four_interchange (a b c d : Nat) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Nat.mul_assoc a b (c * d), ← Nat.mul_assoc b c d, Nat.mul_comm b c,
      Nat.mul_assoc c b d, ← Nat.mul_assoc a c (b * d)]

private theorem mulExact_null_bound {p1 q1 p2 q2 : Nat} {a b : MicroKernel.DyadicLBInt}
    (h1 : p1 * a.mant * MicroKernel.pow2Num a.exp ≤ q1 * MicroKernel.pow2Den a.exp)
    (h2 : p2 * b.mant * MicroKernel.pow2Num b.exp ≤ q2 * MicroKernel.pow2Den b.exp) :
    (p1 * p2) * (MicroKernel.DyadicLBInt.mulExact a b).mant *
        MicroKernel.pow2Num (MicroKernel.DyadicLBInt.mulExact a b).exp ≤
      (q1 * q2) * MicroKernel.pow2Den (MicroKernel.DyadicLBInt.mulExact a b).exp := by
  unfold MicroKernel.DyadicLBInt.mulExact
  have hprod := Nat.mul_le_mul h1 h2
  have hscale := Nat.mul_le_mul_right (MicroKernel.pow2Den (a.exp + b.exp)) hprod
  have hadd := MicroKernel.pow2_add_int a.exp b.exp
  have hlhs :
      (p1 * a.mant * MicroKernel.pow2Num a.exp) *
          (p2 * b.mant * MicroKernel.pow2Num b.exp) *
          MicroKernel.pow2Den (a.exp + b.exp) =
      ((p1 * p2) * (a.mant * b.mant) * MicroKernel.pow2Num (a.exp + b.exp)) *
          (MicroKernel.pow2Den a.exp * MicroKernel.pow2Den b.exp) := by
    rw [nat_four_interchange (p1 * a.mant) (MicroKernel.pow2Num a.exp)
          (p2 * b.mant) (MicroKernel.pow2Num b.exp),
        nat_four_interchange p1 a.mant p2 b.mant,
        Nat.mul_assoc ((p1 * p2) * (a.mant * b.mant))
          (MicroKernel.pow2Num a.exp * MicroKernel.pow2Num b.exp)
          (MicroKernel.pow2Den (a.exp + b.exp)),
        ← hadd,
        ← Nat.mul_assoc ((p1 * p2) * (a.mant * b.mant))
          (MicroKernel.pow2Num (a.exp + b.exp))
          (MicroKernel.pow2Den a.exp * MicroKernel.pow2Den b.exp)]
  have hrhs :
      (q1 * MicroKernel.pow2Den a.exp) * (q2 * MicroKernel.pow2Den b.exp) *
          MicroKernel.pow2Den (a.exp + b.exp) =
      ((q1 * q2) * MicroKernel.pow2Den (a.exp + b.exp)) *
          (MicroKernel.pow2Den a.exp * MicroKernel.pow2Den b.exp) := by
    rw [nat_four_interchange q1 (MicroKernel.pow2Den a.exp) q2 (MicroKernel.pow2Den b.exp),
        Nat.mul_assoc (q1 * q2) (MicroKernel.pow2Den a.exp * MicroKernel.pow2Den b.exp)
          (MicroKernel.pow2Den (a.exp + b.exp)),
        Nat.mul_comm (MicroKernel.pow2Den a.exp * MicroKernel.pow2Den b.exp)
          (MicroKernel.pow2Den (a.exp + b.exp)),
        ← Nat.mul_assoc (q1 * q2) (MicroKernel.pow2Den (a.exp + b.exp))
          (MicroKernel.pow2Den a.exp * MicroKernel.pow2Den b.exp)]
  rw [hlhs, hrhs] at hscale
  exact Nat.le_of_mul_le_mul_right hscale
    (Nat.mul_pos (MicroKernel.pow2Den_pos a.exp) (MicroKernel.pow2Den_pos b.exp))

private theorem block_powExact_realized_null_bound (m : NullOutcomeModel Nat)
    (b : WealthFactorBlock) (hlink : b.LinkedToNullModel m) :
    ∀ (n : Nat) (h : List Nat),
      foldRealizedNullProbNumStep m b.outcome n h *
          (MicroKernel.DyadicLBInt.powExact b.factor n).mant *
          MicroKernel.pow2Num (MicroKernel.DyadicLBInt.powExact b.factor n).exp ≤
        m.nullDen ^ n *
          MicroKernel.pow2Den (MicroKernel.DyadicLBInt.powExact b.factor n).exp
  | 0, _ => by
    unfold foldRealizedNullProbNumStep MicroKernel.DyadicLBInt.powExact
    have hz : b.factor.exp * Int.ofNat 0 = 0 := Int.mul_zero b.factor.exp
    rw [hz]
    exact Nat.le_refl 1
  | n + 1, h => by
    unfold foldRealizedNullProbNumStep
    have hhead := block_nullKernel_mul_factor_le_at m b h hlink
    have htail := block_powExact_realized_null_bound m b hlink n (b.outcome :: h)
    have hmul := mulExact_null_bound hhead htail
    have hexp : b.factor.exp + b.factor.exp * Int.ofNat n =
        b.factor.exp * Int.ofNat (n + 1) := by
      have hsucc : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hsucc, Int.mul_add, Int.mul_one, Int.add_comm]
    have hpow_m : b.factor.mant * b.factor.mant ^ n = b.factor.mant ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpow_d : m.nullDen * m.nullDen ^ n = m.nullDen ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    unfold MicroKernel.DyadicLBInt.mulExact MicroKernel.DyadicLBInt.powExact at hmul
    unfold MicroKernel.DyadicLBInt.powExact
    rw [hpow_m, hexp, hpow_d] at hmul
    exact hmul

theorem foldRealizedNullProb_mul_foldWealthExact_le (m : NullOutcomeModel Nat)
    (bs : List WealthFactorBlock) (h : List Nat)
    (hlink : ∀ b, b ∈ bs → b.LinkedToNullModel m) :
    foldRealizedNullProbNum m h bs * (foldWealthExact bs).mant *
        MicroKernel.pow2Num (foldWealthExact bs).exp ≤
      foldNullProbDen m bs * MicroKernel.pow2Den (foldWealthExact bs).exp := by
  induction bs generalizing h with
  | nil => exact Nat.le_refl 1
  | cons b rest ih =>
    unfold foldRealizedNullProbNum foldNullProbDen foldWealthExact
    have hb := block_powExact_realized_null_bound m b (hlink b (List.Mem.head _)) b.count h
    have hrest :=
      ih (repeatOutcome b.outcome b.count h) (fun x hx => hlink x (List.Mem.tail _ hx))
    exact mulExact_null_bound hb hrest

theorem negControl_fixed_null_high_factor_rejected :
    ¬ (MicroKernel.listSum [0, 1]
        (fun x => (if x == 1 then 3 else 1) * (if x == 1 then 2 else 0)) ≤ 4 * 1) := by
  intro h
  have hle : 6 ≤ 4 := h
  exact Nat.not_le_of_gt (Nat.le_of_ble_eq_true (show Nat.blt 4 6 = true from rfl)) hle

theorem negControl_certainty_gt_one_violates_supermartingale :
    ¬ (MicroKernel.listSum [1] (fun _ => 1 * 21) ≤ 1 * 16) := by
  intro h
  have hle : 21 ≤ 16 := h
  exact Nat.not_le_of_gt (Nat.le_of_ble_eq_true (show Nat.blt 16 21 = true from rfl)) hle

theorem negControl_unnormalized_subprob_rejected :
    MicroKernel.listSum [1] (fun _ => 1) ≠ 2 := by
  intro h
  have heq : 1 = 2 := h
  cases heq

theorem negControl_zero_null_kernel_outcome_rejected (m : NullOutcomeModel Nat)
    (b : WealthFactorBlock) (h : List Nat) (hzero : m.nullKernel h b.outcome = 0) :
    ¬ b.LinkedToNullModel m := by
  intro hlink
  have hpos := hlink.2.1 h
  rw [hzero] at hpos
  exact Nat.not_lt_zero 0 hpos

theorem isValidPreCommitment_lt_timestamp {c : PreRegistrationCommitment}
    (h : c.isValidPreCommitment = true) :
    c.preRegTimestampUtc < c.dataReleaseTimestampUtc := by
  unfold PreRegistrationCommitment.isValidPreCommitment at h
  have h12 := and_eq_true_left h
  have hlt := and_eq_true_right h12
  exact Nat.le_of_ble_eq_true hlt

theorem E4DischargeCore.causal_firewall_enforced (e : E4DischargeCore) :
    e.causalStatus ≠ CausalStatus.PostHocSandboxInvalid := by
  intro h
  have hv := e.causalStatusValid
  rw [h] at hv
  cases hv

theorem E4DischargeCore.bundled_raw_data_rejected (e : E4DischargeCore) :
    e.provenance.zeroBundledRawData = true ∧ e.provenance.zeroBundledRawData ≠ false := by
  refine ⟨e.zeroBundledRawDataValid, ?_⟩
  intro hfalse
  have htrue := e.zeroBundledRawDataValid
  rw [hfalse] at htrue
  cases htrue

theorem E4DischargeCore.already_released_locked_to_retrospective (e : E4DischargeCore)
    (hReleased : e.provenance.dataReleaseTimestampUtc ≤ e.analysisCommitTimestampUtc) :
    e.causalStatus = CausalStatus.RetrospectiveCanonical := by
  cases hcs : e.causalStatus with
  | RetrospectiveCanonical => rfl
  | PostHocSandboxInvalid =>
    exact False.elim (e.causal_firewall_enforced hcs)
  | ProspectivePreCommitted =>
    rcases e.prospectiveRequiresPreReg hcs with ⟨c, _, hval, hrel, hpre⟩
    have hlt := isValidPreCommitment_lt_timestamp hval
    rw [hrel, hpre] at hlt
    exact False.elim (Nat.not_le_of_gt hlt hReleased)

theorem E4DischargeCore.unreleased_requires_prospective (e : E4DischargeCore)
    (hFuture : e.analysisCommitTimestampUtc < e.provenance.dataReleaseTimestampUtc) :
    e.causalStatus = CausalStatus.ProspectivePreCommitted := by
  cases hcs : e.causalStatus with
  | ProspectivePreCommitted => rfl
  | PostHocSandboxInvalid =>
    exact False.elim (e.causal_firewall_enforced hcs)
  | RetrospectiveCanonical =>
    have hle := e.retrospectiveRequiresReleased hcs
    exact False.elim (Nat.not_le_of_gt hFuture hle)

theorem E4DischargeCore.offKernel_forces_e35 (e : E4DischargeCore)
    (hOff : isNonEmptyScope e.offKernelReductionScope = true) :
    e.etier = EmpiricalTier.E35OffKernelReduction ∧ e.etier.code = 5 := by
  cases het : e.etier with
  | E35OffKernelReduction => exact ⟨rfl, rfl⟩
  | E3PublishedValue => exact absurd het e.e3HasNoDischarge
  | E4RawKernel =>
    have hempty := e.etierHonestyValid het
    rw [hempty] at hOff
    cases hOff

theorem E4DischargeCore.e4_implies_zero_offKernel (e : E4DischargeCore)
    (hE4 : e.etier = EmpiricalTier.E4RawKernel) :
    isNonEmptyScope e.offKernelReductionScope = false ∧ e.etier.code = 4 := by
  refine ⟨e.etierHonestyValid hE4, ?_⟩
  rw [hE4]
  rfl

theorem E4DischargeCore.unverified_heralding_disclosed (e : E4DischargeCore)
    (hUnchecked : e.heraldingFilterKernelChecked = false) :
    isNonEmptyScope e.externalIngestionScope = true :=
  e.externalIngestionDisclosed hUnchecked

theorem E4DischargeCore.all_wealthBlocks_linked (e : E4DischargeCore) :
    ∀ b, b ∈ e.wealthBlocks → b.LinkedToNullModel e.nullModel :=
  e.wealthBlocksLinked

theorem E4DischargeCore.ville_hitting_mass_bound (e : E4DischargeCore)
    (n initW thresh : Nat) :
    thresh * MicroKernel.hitMass e.nullModel.outcomes e.nullModel.nullKernel
        e.nullModel.nullDen e.nullModel.betNum e.nullModel.betDen n [] initW thresh ≤
      initW * e.nullModel.nullDen ^ n :=
  e.nullModel.ville_bound n initW thresh

theorem E4DischargeCore.ville_threshold_bound (e : E4DischargeCore) :
    e.villeThreshNum * MicroKernel.hitMass e.nullModel.outcomes e.nullModel.nullKernel
        e.nullModel.nullDen e.nullModel.betNum e.nullModel.betDen
        e.nonOverlappingBlockCount [] e.villeThreshDen e.villeThreshNum ≤
      e.villeThreshDen * e.nullModel.nullDen ^ e.nonOverlappingBlockCount :=
  e.nullModel.ville_bound e.nonOverlappingBlockCount e.villeThreshDen e.villeThreshNum

theorem E4DischargeCore.ville_fold_horizon_bound (e : E4DischargeCore) :
    e.villeThreshNum * MicroKernel.hitMass e.nullModel.outcomes e.nullModel.nullKernel
        e.nullModel.nullDen e.nullModel.betNum e.nullModel.betDen
        (foldBlockCount e.wealthBlocks) [] e.villeThreshDen e.villeThreshNum ≤
      e.villeThreshDen * e.nullModel.nullDen ^ (foldBlockCount e.wealthBlocks) :=
  e.nullModel.ville_bound (foldBlockCount e.wealthBlocks) e.villeThreshDen e.villeThreshNum

theorem E4DischargeCore.realized_path_null_prob_le_inv_thresh (e : E4DischargeCore) :
    e.villeThreshNum * foldRealizedNullProbNum e.nullModel [] e.wealthBlocks ≤
      e.villeThreshDen * foldNullProbDen e.nullModel e.wealthBlocks := by
  let ex := foldWealthExact e.wealthBlocks
  let lb := e.villeWealthLB
  let pNum := foldRealizedNullProbNum e.nullModel [] e.wealthBlocks
  let pDen := foldNullProbDen e.nullModel e.wealthBlocks
  have hfold : pNum * ex.mant * MicroKernel.pow2Num ex.exp ≤
      pDen * MicroKernel.pow2Den ex.exp :=
    foldRealizedNullProb_mul_foldWealthExact_le e.nullModel e.wealthBlocks [] e.wealthBlocksLinked
  have hsound : lb.mant * MicroKernel.pow2Num lb.exp * MicroKernel.pow2Den ex.exp ≤
      ex.mant * MicroKernel.pow2Num ex.exp * MicroKernel.pow2Den lb.exp :=
    e.villeWealthLB_sound
  have hexceed : e.villeThreshNum * MicroKernel.pow2Den lb.exp ≤
      e.villeThreshDen * lb.mant * MicroKernel.pow2Num lb.exp :=
    e.villeWealthExceeds
  have s1 :
      (e.villeThreshNum * pNum) * (MicroKernel.pow2Den lb.exp * MicroKernel.pow2Den ex.exp) ≤
      (e.villeThreshDen * pNum) *
        (lb.mant * MicroKernel.pow2Num lb.exp * MicroKernel.pow2Den ex.exp) := by
    have hm := Nat.mul_le_mul_right (pNum * MicroKernel.pow2Den ex.exp) hexceed
    have hl :
        (e.villeThreshNum * MicroKernel.pow2Den lb.exp) * (pNum * MicroKernel.pow2Den ex.exp) =
        (e.villeThreshNum * pNum) * (MicroKernel.pow2Den lb.exp * MicroKernel.pow2Den ex.exp) :=
      nat_four_interchange e.villeThreshNum (MicroKernel.pow2Den lb.exp)
        pNum (MicroKernel.pow2Den ex.exp)
    have hr :
        (e.villeThreshDen * lb.mant * MicroKernel.pow2Num lb.exp) *
            (pNum * MicroKernel.pow2Den ex.exp) =
        (e.villeThreshDen * pNum) *
            (lb.mant * MicroKernel.pow2Num lb.exp * MicroKernel.pow2Den ex.exp) := by
      rw [Nat.mul_assoc e.villeThreshDen lb.mant (MicroKernel.pow2Num lb.exp),
          nat_four_interchange e.villeThreshDen (lb.mant * MicroKernel.pow2Num lb.exp)
            pNum (MicroKernel.pow2Den ex.exp)]
    rw [hl, hr] at hm
    exact hm
  have s2 :
      (e.villeThreshDen * pNum) *
          (lb.mant * MicroKernel.pow2Num lb.exp * MicroKernel.pow2Den ex.exp) ≤
      (e.villeThreshDen * pDen) *
          (MicroKernel.pow2Den lb.exp * MicroKernel.pow2Den ex.exp) := by
    have hm1 := Nat.mul_le_mul_left (e.villeThreshDen * pNum) hsound
    have hm2 := Nat.mul_le_mul_left e.villeThreshDen
      (Nat.mul_le_mul_right (MicroKernel.pow2Den lb.exp) hfold)
    have hmid :
        (e.villeThreshDen * pNum) *
            (ex.mant * MicroKernel.pow2Num ex.exp * MicroKernel.pow2Den lb.exp) =
        e.villeThreshDen * (pNum * ex.mant * MicroKernel.pow2Num ex.exp *
            MicroKernel.pow2Den lb.exp) := by
      rw [Nat.mul_assoc e.villeThreshDen pNum,
          ← Nat.mul_assoc pNum (ex.mant * MicroKernel.pow2Num ex.exp) (MicroKernel.pow2Den lb.exp),
          ← Nat.mul_assoc pNum ex.mant (MicroKernel.pow2Num ex.exp)]
    have hfin :
        e.villeThreshDen * (pDen * MicroKernel.pow2Den ex.exp * MicroKernel.pow2Den lb.exp) =
        (e.villeThreshDen * pDen) *
            (MicroKernel.pow2Den lb.exp * MicroKernel.pow2Den ex.exp) := by
      rw [Nat.mul_assoc pDen (MicroKernel.pow2Den ex.exp) (MicroKernel.pow2Den lb.exp),
          Nat.mul_comm (MicroKernel.pow2Den ex.exp) (MicroKernel.pow2Den lb.exp),
          ← Nat.mul_assoc e.villeThreshDen pDen]
    rw [hmid] at hm1
    rw [hfin] at hm2
    exact Nat.le_trans hm1 hm2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans s1 s2)
    (Nat.mul_pos (MicroKernel.pow2Den_pos lb.exp) (MicroKernel.pow2Den_pos ex.exp))

theorem E4DischargeCore.synthetic_fixture_cannot_be_e4 (e : E4DischargeCore)
    (hSyn : e.isSyntheticFixture = true) :
    e.etier ≠ EmpiricalTier.E4RawKernel := by
  intro hE4
  have hfalse := (e.e4RequiresGroundedEmpirical hE4).1
  rw [hSyn] at hfalse
  cases hfalse

theorem E4DischargeCore.ungrounded_null_cannot_be_e4 (e : E4DischargeCore)
    (hUnchecked : e.nullModelKernelChecked = false) :
    e.etier ≠ EmpiricalTier.E4RawKernel := by
  intro hE4
  have htrue := (e.e4RequiresGroundedEmpirical hE4).2.2
  rw [hUnchecked] at htrue
  cases htrue

theorem E4DischargeCore.empty_doi_cannot_be_e4 (e : E4DischargeCore)
    (hNoDoi : isNonEmptyScope e.provenance.doi = false) :
    e.etier ≠ EmpiricalTier.E4RawKernel := by
  intro hE4
  have htrue := (e.e4RequiresGroundedEmpirical hE4).2.1
  rw [hNoDoi] at htrue
  cases htrue

theorem E4DischargeCore.wealthBlocks_nonempty (e : E4DischargeCore) :
    e.wealthBlocks ≠ [] := by
  intro hempty
  have hpos := e.blockCount_pos
  have hle := e.wealthFoldCountValid.1
  rw [hempty] at hle
  change e.nonOverlappingBlockCount ≤ 0 at hle
  exact Nat.not_le_of_gt hpos hle

theorem postHocSandbox_rejected :
    (∀ e : E4DischargeCore, e.causalStatus ≠ CausalStatus.PostHocSandboxInvalid) ∧
    (∀ pr : Option PreRegistrationCommitment,
      checkCausalAndPreReg CausalStatus.PostHocSandboxInvalid pr = false) :=
  ⟨fun e => e.causal_firewall_enforced, fun _ => rfl⟩

theorem prospective_without_prereg_rejected :
    (∀ e : E4DischargeCore,
      e.causalStatus = CausalStatus.ProspectivePreCommitted →
      e.preReg = none → False) ∧
    (∀ (e : E4DischargeCore) (c : PreRegistrationCommitment),
      e.causalStatus = CausalStatus.ProspectivePreCommitted →
      e.preReg = some c →
      c.dataReleaseTimestampUtc ≤ c.preRegTimestampUtc → False) ∧
    checkCausalAndPreReg CausalStatus.ProspectivePreCommitted none = false := by
  refine ⟨?_, ?_, rfl⟩
  · intro e hcs hnone
    rcases e.prospectiveRequiresPreReg hcs with ⟨c, hsome, _, _, _⟩
    rw [hnone] at hsome
    cases hsome
  · intro e c hcs hsome hge
    rcases e.prospectiveRequiresPreReg hcs with ⟨c', hsome', hval, _, _⟩
    rw [hsome] at hsome'
    injection hsome' with hc
    rw [← hc] at hval
    have hlt := isValidPreCommitment_lt_timestamp hval
    exact Nat.not_le_of_gt hlt hge

def sampleRetroactiveCommitment : PreRegistrationCommitment where
  commitmentSha256 :=
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  preRegTimestampUtc := 1775001600
  dataReleaseTimestampUtc := 1775001600
  holdoutManifestHash :=
    "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210"

theorem negControl_retroactive_prereg_rejected :
    sampleRetroactiveCommitment.isValidPreCommitment = false ∧
    checkCausalAndPreReg CausalStatus.ProspectivePreCommitted
      (some sampleRetroactiveCommitment) = false ∧
    checkCausalTimestampLock CausalStatus.ProspectivePreCommitted
      (some sampleRetroactiveCommitment) 1775001600 1775001600 = false ∧
    checkCausalTimestampLock CausalStatus.RetrospectiveCanonical
      none 1775001600 1775001600 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

def sampleValidCosmologyCommitment : PreRegistrationCommitment where
  commitmentSha256 :=
    "a3f5c8e1902b4d6f8a1c3e5079b2d4f6a8c0e21436587a9cbe0d2f416385a7c9"
  preRegTimestampUtc := 1767225600
  dataReleaseTimestampUtc := 1775001600
  holdoutManifestHash :=
    "1b3d5f7902468ace1b3d5f7902468ace1b3d5f7902468ace1b3d5f7902468ace"

def sampleCosmologyProspectiveProvenance : RawDatasetProvenance where
  experimentName := "Pre-Registered Cosmology Holdout E-Process Witness"
  doi := ""
  sha256 :=
    "1b3d5f7902468ace1b3d5f7902468ace1b3d5f7902468ace1b3d5f7902468ace"
  licenseSpdx := "CC0-1.0 (structural witness; zero bundled external data)"
  publishedCountSummary :=
    "12 non-overlapping sky-patch e-process blocks; fold-linked dyadic wealth LB (21/16)^12 >= 20"
  rawArchiveUrl := "https://physproof.thisness.us/#verify"
  trialCount := 12
  dataReleaseTimestampUtc := 1775001600
  zeroBundledRawData := true

def sampleBinaryNullModel : NullOutcomeModel Nat where
  outcomes := [0, 1]
  outcomesNoDup := listNoDup_zero_one
  nullKernel := fun _ x => if x == 1 then 3 else 1
  nullDen := 4
  nullDen_pos := Nat.succ_pos 3
  nullNormalized := fun _ => rfl
  betNum := fun _ _ x => if x == 1 then 21 else 0
  betDen := 16
  betDen_pos := Nat.succ_pos 15
  supermartingale := fun _ _ => Nat.le_of_ble_eq_true rfl

def sampleBlockFactor : MicroKernel.DyadicLBInt := ⟨21, -4⟩

def sampleWealthBlock : WealthFactorBlock :=
  ⟨1, sampleBlockFactor, 12⟩

def sampleFoldWealthBlocks : List WealthFactorBlock :=
  [sampleWealthBlock]

theorem sampleFoldWealthBlocks_linked :
    ∀ b, b ∈ sampleFoldWealthBlocks → b.LinkedToNullModel sampleBinaryNullModel := by
  intro b hb
  cases hb with
  | head =>
    refine ⟨List.Mem.tail 0 (List.Mem.head []), fun _ => Nat.succ_pos 2, fun _ _ => ?_⟩
    exact Nat.le_of_ble_eq_true rfl
  | tail _ htail => cases htail

theorem negControl_inflated_block_factor_rejected :
    ¬ (WealthFactorBlock.mk 1 ⟨22, -4⟩ 12).LinkedToNullModel sampleBinaryNullModel := by
  intro h
  have hle : 22 * 16 * 1 ≤ 21 * 16 := h.2.2 0 []
  exact Nat.not_le_of_gt (Nat.le_of_ble_eq_true (show Nat.blt (21 * 16) (22 * 16 * 1) = true from rfl)) hle

def sampleFoldWealthLB : MicroKernel.DyadicLBInt :=
  MicroKernel.DyadicLBInt.powLB sampleBlockFactor 12

theorem sampleFoldWealthLB_sound :
    MicroKernel.DyadicLBInt.le sampleFoldWealthLB (foldWealthExact sampleFoldWealthBlocks) := by
  unfold sampleFoldWealthLB sampleFoldWealthBlocks sampleWealthBlock
  rw [foldWealthExact_singleton]
  exact MicroKernel.DyadicLBInt.powLB_le sampleBlockFactor 12
    (Nat.le_of_ble_eq_true (show Nat.blt 12 (2 ^ 16) = true from rfl))

def sampleCosmologyProspectiveCore : E4DischargeCore where
  domain := DataDomain.Cosmology
  provenance := sampleCosmologyProspectiveProvenance
  provenanceSha256Valid := rfl
  zeroBundledRawDataValid := rfl
  causalStatus := CausalStatus.ProspectivePreCommitted
  causalStatusValid := rfl
  analysisCommitTimestampUtc := 1767225600
  preReg := some sampleValidCosmologyCommitment
  retrospectiveRequiresReleased := fun h => by cases h
  prospectiveRequiresPreReg := fun _ => ⟨sampleValidCosmologyCommitment, rfl, rfl, rfl, rfl⟩
  etier := EmpiricalTier.E35OffKernelReduction
  kernelScope := "dyadic-block-martingale-e-process-fold-cosmology-v1"
  offKernelReductionScope := "synthetic-schema-fixture-not-empirical-raw-reduction"
  kernelScopeNonEmpty := rfl
  etierHonestyValid := fun h => by cases h
  e35DisclosesOffKernel := fun _ => rfl
  e3HasNoDischarge := fun h => by cases h
  heraldingFilterKernelChecked := true
  externalIngestionScope := ""
  externalIngestionDisclosed := fun h => by cases h
  isSyntheticFixture := true
  nullHypothesisScope := "synthetic-binary-null-3-over-4-schema-fixture"
  nullHypothesisScopeNonEmpty := rfl
  nullModelKernelChecked := false
  nullModelAssumptionScope := "synthetic-unit-test-binary-null-3-over-4-not-derived-from-physics"
  nullModelAssumptionDisclosed := fun _ => rfl
  e4RequiresGroundedEmpirical := fun h => by cases h
  nonOverlappingBlockCount := 12
  blockCount_pos := Nat.succ_pos 11
  nullModel := sampleBinaryNullModel
  wealthBlocks := sampleFoldWealthBlocks
  wealthBlocksLinked := sampleFoldWealthBlocks_linked
  wealthFoldCountValid := ⟨Nat.le_refl 12, Nat.le_refl 12⟩
  villeWealthLB := sampleFoldWealthLB
  villeWealthLB_sound := sampleFoldWealthLB_sound
  villeThreshNum := 20
  villeThreshDen := 1
  villeThreshNum_pos := Nat.succ_pos 19
  villeThreshDen_pos := Nat.succ_pos 0
  villeWealthExceeds := Nat.le_of_ble_eq_true rfl
  summaryStatisticLabel := "block-martingale-e-process-cosmology-v1"

theorem prospective_valid_prereg_accepted :
    sampleCosmologyProspectiveCore.domain = DataDomain.Cosmology ∧
    sampleCosmologyProspectiveCore.causalStatus = CausalStatus.ProspectivePreCommitted ∧
    sampleCosmologyProspectiveCore.isSyntheticFixture = true ∧
    sampleCosmologyProspectiveCore.etier = EmpiricalTier.E35OffKernelReduction ∧
    sampleCosmologyProspectiveCore.effectiveEpistemicClass = "synthetic_schema_fixture" ∧
    sampleValidCosmologyCommitment.isValidPreCommitment = true ∧
    checkCausalAndPreReg sampleCosmologyProspectiveCore.causalStatus
      sampleCosmologyProspectiveCore.preReg = true ∧
    checkCausalTimestampLock sampleCosmologyProspectiveCore.causalStatus
      sampleCosmologyProspectiveCore.preReg
      sampleCosmologyProspectiveCore.provenance.dataReleaseTimestampUtc
      sampleCosmologyProspectiveCore.analysisCommitTimestampUtc = true ∧
    sampleValidCosmologyCommitment.preRegTimestampUtc <
      sampleValidCosmologyCommitment.dataReleaseTimestampUtc :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, isValidPreCommitment_lt_timestamp rfl⟩

def sampleQuantumProcessorProvenance : RawDatasetProvenance where
  experimentName := "Retrospective QPU Shot-Histogram E3.5 Structural Witness"
  doi := ""
  sha256 :=
    "2c4e680a13579bdf2c4e680a13579bdf2c4e680a13579bdf2c4e680a13579bdf"
  licenseSpdx := "CC0-1.0 (structural witness; zero bundled external data)"
  publishedCountSummary :=
    "12 non-overlapping QPU circuit blocks; E3.5 off-kernel float64 shot reduction + kernel dual witness"
  rawArchiveUrl := "https://physproof.thisness.us/#verify"
  trialCount := 12
  dataReleaseTimestampUtc := 1735689600
  zeroBundledRawData := true

def sampleQuantumProcessorE35Core : E4DischargeCore where
  domain := DataDomain.QuantumProcessor
  provenance := sampleQuantumProcessorProvenance
  provenanceSha256Valid := rfl
  zeroBundledRawDataValid := rfl
  causalStatus := CausalStatus.RetrospectiveCanonical
  causalStatusValid := rfl
  analysisCommitTimestampUtc := 1775001600
  preReg := none
  retrospectiveRequiresReleased := fun _ => Nat.le_of_ble_eq_true rfl
  prospectiveRequiresPreReg := fun h => by cases h
  etier := EmpiricalTier.E35OffKernelReduction
  kernelScope := "rational-dual-sdp-witness-and-dyadic-block-fold"
  offKernelReductionScope := "off-kernel-float64-qpu-shot-histogram-reduction"
  kernelScopeNonEmpty := rfl
  etierHonestyValid := fun h => by cases h
  e35DisclosesOffKernel := fun _ => rfl
  e3HasNoDischarge := fun h => by cases h
  heraldingFilterKernelChecked := false
  externalIngestionScope := "raw-iq-readout-to-bitstring-demodulation-off-kernel"
  externalIngestionDisclosed := fun _ => rfl
  isSyntheticFixture := true
  nullHypothesisScope := "synthetic-binary-null-3-over-4-qpu-schema-fixture"
  nullHypothesisScopeNonEmpty := rfl
  nullModelKernelChecked := false
  nullModelAssumptionScope := "synthetic-unit-test-binary-null-3-over-4-not-derived-from-physics"
  nullModelAssumptionDisclosed := fun _ => rfl
  e4RequiresGroundedEmpirical := fun h => by cases h
  nonOverlappingBlockCount := 12
  blockCount_pos := Nat.succ_pos 11
  nullModel := sampleBinaryNullModel
  wealthBlocks := sampleFoldWealthBlocks
  wealthBlocksLinked := sampleFoldWealthBlocks_linked
  wealthFoldCountValid := ⟨Nat.le_refl 12, Nat.le_refl 12⟩
  villeWealthLB := sampleFoldWealthLB
  villeWealthLB_sound := sampleFoldWealthLB_sound
  villeThreshNum := 20
  villeThreshDen := 1
  villeThreshNum_pos := Nat.succ_pos 19
  villeThreshDen_pos := Nat.succ_pos 0
  villeWealthExceeds := Nat.le_of_ble_eq_true rfl
  summaryStatisticLabel := "qpu-dual-sdp-e35-witness-v1"

theorem sample_qpu_e35_locked_and_disclosed :
    sampleQuantumProcessorE35Core.domain = DataDomain.QuantumProcessor ∧
    sampleQuantumProcessorE35Core.causalStatus = CausalStatus.RetrospectiveCanonical ∧
    sampleQuantumProcessorE35Core.isSyntheticFixture = true ∧
    sampleQuantumProcessorE35Core.etier = EmpiricalTier.E35OffKernelReduction ∧
    sampleQuantumProcessorE35Core.etier.code = 5 ∧
    sampleQuantumProcessorE35Core.effectiveEpistemicClass = "synthetic_schema_fixture" ∧
    sampleQuantumProcessorE35Core.heraldingFilterKernelChecked = false ∧
    isNonEmptyScope sampleQuantumProcessorE35Core.externalIngestionScope = true ∧
    sampleQuantumProcessorE35Core.provenance.zeroBundledRawData = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure ArbBall where
  mid : Int
  rad : Nat
  exp : Int
deriving DecidableEq, Repr

def ArbBall.loScaled (b : ArbBall) : Int :=
  b.mid - (b.rad : Int)

def ArbBall.hiScaled (b : ArbBall) : Int :=
  b.mid + (b.rad : Int)

def ArbBall.containsScaled (b : ArbBall) (x : Int) : Prop :=
  b.loScaled ≤ x ∧ x ≤ b.hiScaled

def ArbBall.strictlyPositive (b : ArbBall) : Bool :=
  decide (0 < b.loScaled)

def ArbBall.addSameExp (a b : ArbBall) (hexp : a.exp = b.exp := by rfl) : ArbBall :=
  let _ := hexp
  ⟨a.mid + b.mid, a.rad + b.rad, a.exp⟩

def ArbBall.neg (a : ArbBall) : ArbBall :=
  ⟨-a.mid, a.rad, a.exp⟩

def ArbBall.subSameExp (a b : ArbBall) (hexp : a.exp = b.exp := by rfl) : ArbBall :=
  let _ := hexp
  ⟨a.mid - b.mid, a.rad + b.rad, a.exp⟩

def ArbBall.mul (a b : ArbBall) : ArbBall :=
  let radTerm := a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad
  ⟨a.mid * b.mid, radTerm, a.exp + b.exp⟩

theorem ArbBall.mid_mem (b : ArbBall) : b.containsScaled b.mid := by
  unfold ArbBall.containsScaled ArbBall.loScaled ArbBall.hiScaled
  omega

theorem ArbBall.strictlyPositive_sound (b : ArbBall) (x : Int)
    (hpos : b.strictlyPositive = true) (hx : b.containsScaled x) :
    0 < x := by
  unfold ArbBall.strictlyPositive at hpos
  have hlo : 0 < b.loScaled := of_decide_eq_true hpos
  exact Int.lt_of_lt_of_le hlo hx.1

theorem ArbBall.addSameExp_sound (a b : ArbBall) (hexp : a.exp = b.exp) (x y : Int)
    (hx : a.containsScaled x) (hy : b.containsScaled y) :
    (a.addSameExp b hexp).containsScaled (x + y) ∧ (a.addSameExp b hexp).exp = b.exp := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  dsimp only [ArbBall.containsScaled, ArbBall.loScaled, ArbBall.hiScaled, ArbBall.addSameExp] at *
  exact ⟨⟨by omega, by omega⟩, hexp⟩

theorem ArbBall.subSameExp_sound (a b : ArbBall) (hexp : a.exp = b.exp) (x y : Int)
    (hx : a.containsScaled x) (hy : b.containsScaled y) :
    (a.subSameExp b hexp).containsScaled (x - y) ∧ (a.subSameExp b hexp).exp = b.exp := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  dsimp only [ArbBall.containsScaled, ArbBall.loScaled, ArbBall.hiScaled, ArbBall.subSameExp] at *
  exact ⟨⟨by omega, by omega⟩, hexp⟩

theorem ArbBall.neg_sound (a : ArbBall) (x : Int)
    (hx : a.containsScaled x) :
    a.neg.containsScaled (-x) := by
  rcases hx with ⟨hx1, hx2⟩
  dsimp only [ArbBall.containsScaled, ArbBall.loScaled, ArbBall.hiScaled, ArbBall.neg] at *
  constructor <;> omega

private theorem neg_natAbs_le_self : ∀ z : Int, -(z.natAbs : Int) ≤ z
  | Int.ofNat n => by change -((n : Nat) : Int) ≤ (n : Int); omega
  | Int.negSucc n => by
      change -((n + 1 : Nat) : Int) ≤ Int.negSucc n
      rw [Int.negSucc_eq]
      omega

private theorem int_mul_le_natAbs_mul (u v : Int) (ru rv : Nat)
    (hu : -(ru : Int) ≤ u ∧ u ≤ (ru : Int))
    (hv : -(rv : Int) ≤ v ∧ v ≤ (rv : Int)) :
    -((ru * rv : Nat) : Int) ≤ u * v ∧ u * v ≤ ((ru * rv : Nat) : Int) := by
  have h1 : u.natAbs ≤ ru := by omega
  have h2 : v.natAbs ≤ rv := by omega
  have hmul : (u * v).natAbs ≤ ru * rv := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h1 h2
  have hle : u * v ≤ ((u * v).natAbs : Int) := Int.le_natAbs
  have hge : -((u * v).natAbs : Int) ≤ u * v := neg_natAbs_le_self (u * v)
  have hcast : ((u * v).natAbs : Int) ≤ ((ru * rv : Nat) : Int) := Int.ofNat_le.mpr hmul
  omega

theorem ArbBall.mul_sound (a b : ArbBall) (x y : Int)
    (hx : a.containsScaled x) (hy : b.containsScaled y) :
    (a.mul b).containsScaled (x * y) ∧ (a.mul b).exp = a.exp + b.exp := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  dsimp only [ArbBall.containsScaled, ArbBall.loScaled, ArbBall.hiScaled, ArbBall.mul] at *
  let dx : Int := x - a.mid
  let dy : Int := y - b.mid
  have hdx : -(a.rad : Int) ≤ dx ∧ dx ≤ (a.rad : Int) := ⟨by omega, by omega⟩
  have hdy : -(b.rad : Int) ≤ dy ∧ dy ≤ (b.rad : Int) := ⟨by omega, by omega⟩
  have hma : -(a.mid.natAbs : Int) ≤ a.mid ∧ a.mid ≤ (a.mid.natAbs : Int) :=
    ⟨neg_natAbs_le_self a.mid, Int.le_natAbs⟩
  have hmb : -(b.mid.natAbs : Int) ≤ b.mid ∧ b.mid ≤ (b.mid.natAbs : Int) :=
    ⟨neg_natAbs_le_self b.mid, Int.le_natAbs⟩
  have ht1 := int_mul_le_natAbs_mul a.mid dy a.mid.natAbs b.rad hma hdy
  have ht2 := int_mul_le_natAbs_mul b.mid dx b.mid.natAbs a.rad hmb hdx
  have ht3 := int_mul_le_natAbs_mul dx dy a.rad b.rad hdx hdy
  have hexpand : x * y - a.mid * b.mid = a.mid * dy + b.mid * dx + dx * dy := by
    have hxm : x = a.mid + dx := by omega
    have hym : y = b.mid + dy := by omega
    rw [hxm, hym, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm dx b.mid]
    omega
  have hrad :
      ((a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad : Nat) : Int) =
      ((a.mid.natAbs * b.rad : Nat) : Int) + ((b.mid.natAbs * a.rad : Nat) : Int) +
      ((a.rad * b.rad : Nat) : Int) := by
    omega
  refine ⟨⟨?_, ?_⟩, rfl⟩ <;> omega

def listDisjoint (a b : List String) : Bool :=
  a.all (fun x => !b.contains x)

theorem listDisjoint_empty_left (b : List String) : listDisjoint [] b = true := rfl

theorem listDisjoint_shared_ancestor_rejected (anc : String) (a b : List String) :
    listDisjoint (anc :: a) (anc :: b) = false := by
  simp [listDisjoint]

structure ApparatusModel where
  instrumentId : String
  analogSystematicHalfWidth : Nat
  systematic_pos : 0 < analogSystematicHalfWidth
  adcBitDepth : Nat
  adcBitDepth_pos : 0 < adcBitDepth
  calAncestors : List String
  calAncestorsNonEmpty : calAncestors ≠ []

theorem ApparatusModel.systematic_ne_zero (m : ApparatusModel) :
    m.analogSystematicHalfWidth ≠ 0 :=
  Nat.ne_of_gt m.systematic_pos

structure IndependentEProcessReceipt where
  receiptId : String
  eValueLB : MicroKernel.DyadicLBInt
  apparatus : ApparatusModel

def combineIndependentEProcesses (p1 p2 : IndependentEProcessReceipt)
    (hDisjoint : listDisjoint p1.apparatus.calAncestors p2.apparatus.calAncestors = true) :
    MicroKernel.DyadicLBInt :=
  let _ := hDisjoint
  MicroKernel.DyadicLBInt.mulExact p1.eValueLB p2.eValueLB

theorem combineIndependentEProcesses_shared_cal_rejected :
    listDisjoint ["CODATA-2022-alpha", "Rb87-recoil"] ["CODATA-2022-alpha", "Cs133-recoil"] = false :=
  rfl

structure BranchedConstant where
  symbol : String
  branchA : String
  branchB : String
  tensionSqNum : Nat
  tensionSqDen : Nat
  tensionSqDen_pos : 0 < tensionSqDen

def BranchedConstant.isQuarantined (bc : BranchedConstant) : Bool :=
  Nat.blt (9 * bc.tensionSqDen) bc.tensionSqNum

def rbCsAlphaBranch : BranchedConstant where
  symbol := "alpha_inv"
  branchA := "Morel2020_Rb87"
  branchB := "Parker2018_Cs133"
  tensionSqNum := 301401
  tensionSqDen := 10000
  tensionSqDen_pos := Nat.succ_pos 9999

def neutronLifetimeBranch : BranchedConstant where
  symbol := "tau_n"
  branchA := "Bottle_UCNtau"
  branchB := "Beam_NIST"
  tensionSqNum := 1936
  tensionSqDen := 100
  tensionSqDen_pos := Nat.succ_pos 99

def muonG2WP25ControlBranch : BranchedConstant where
  symbol := "a_mu"
  branchA := "FNAL_2025_Final"
  branchB := "WP25_Lattice_BMW"
  tensionSqNum := 36
  tensionSqDen := 100
  tensionSqDen_pos := Nat.succ_pos 99

theorem branched_constants_quarantine_controls :
    rbCsAlphaBranch.isQuarantined = true ∧
    neutronLifetimeBranch.isQuarantined = true ∧
    muonG2WP25ControlBranch.isQuarantined = false :=
  ⟨rfl, rfl, rfl⟩

structure OedPreCommittedWitness where
  witnessId : String
  causalStatus : CausalStatus
  causalLocked : causalStatus = CausalStatus.ProspectivePreCommitted
  preReg : PreRegistrationCommitment
  preRegValid : preReg.isValidPreCommitment = true
  apparatus : ApparatusModel
  eigLowerBall : ArbBall
  eigStrictlyPositive : eigLowerBall.strictlyPositive = true
  targetBranch : BranchedConstant
  targetBranchQuarantined : targetBranch.isQuarantined = true

theorem OedPreCommittedWitness.epistemic_class_A_eligible (w : OedPreCommittedWitness) :
    w.causalStatus.isValidForE4 = true ∧
    w.preReg.preRegTimestampUtc < w.preReg.dataReleaseTimestampUtc ∧
    0 < w.eigLowerBall.loScaled ∧
    0 < w.apparatus.analogSystematicHalfWidth := by
  refine ⟨?_, isValidPreCommitment_lt_timestamp w.preRegValid, ?_, w.apparatus.systematic_pos⟩
  · rw [w.causalLocked]; rfl
  · exact of_decide_eq_true w.eigStrictlyPositive

structure E4CertificateDescriptor where
  certId : String
  moduleName : String
  certTheoremName : String
  domain : DataDomain
  etier : EmpiricalTier
  causalStatus : CausalStatus
  causalStatusValid : causalStatus.isValidForE4 = true
  isZeroAxiomCic0 : Bool
  witnessPassed : Bool

assert_pure_kernel postHocSandbox_invalid_for_E4
assert_pure_kernel retrospectiveCanonical_valid_for_E4
assert_pure_kernel prospectivePreCommitted_valid_for_E4
assert_pure_kernel listNoDup_zero_one
assert_pure_kernel negControl_duplicate_outcomes_rejected
assert_pure_kernel NullOutcomeModel.ville_bound
assert_pure_kernel foldWealthExact_singleton
assert_pure_kernel foldWealthExact_pair
assert_pure_kernel foldRealizedNullProb_mul_foldWealthExact_le
assert_pure_kernel negControl_fixed_null_high_factor_rejected
assert_pure_kernel negControl_certainty_gt_one_violates_supermartingale
assert_pure_kernel negControl_unnormalized_subprob_rejected
assert_pure_kernel negControl_zero_null_kernel_outcome_rejected
assert_pure_kernel negControl_inflated_block_factor_rejected
assert_pure_kernel isValidPreCommitment_lt_timestamp
assert_pure_kernel E4DischargeCore.causal_firewall_enforced
assert_pure_kernel E4DischargeCore.bundled_raw_data_rejected
assert_pure_kernel E4DischargeCore.already_released_locked_to_retrospective
assert_pure_kernel E4DischargeCore.unreleased_requires_prospective
assert_pure_kernel E4DischargeCore.offKernel_forces_e35
assert_pure_kernel E4DischargeCore.e4_implies_zero_offKernel
assert_pure_kernel E4DischargeCore.unverified_heralding_disclosed
assert_pure_kernel E4DischargeCore.all_wealthBlocks_linked
assert_pure_kernel E4DischargeCore.ville_hitting_mass_bound
assert_pure_kernel E4DischargeCore.ville_threshold_bound
assert_pure_kernel E4DischargeCore.ville_fold_horizon_bound
assert_pure_kernel E4DischargeCore.realized_path_null_prob_le_inv_thresh
assert_pure_kernel E4DischargeCore.synthetic_fixture_cannot_be_e4
assert_pure_kernel E4DischargeCore.ungrounded_null_cannot_be_e4
assert_pure_kernel E4DischargeCore.empty_doi_cannot_be_e4
assert_pure_kernel E4DischargeCore.wealthBlocks_nonempty
assert_pure_kernel postHocSandbox_rejected
assert_pure_kernel prospective_without_prereg_rejected
assert_pure_kernel negControl_retroactive_prereg_rejected
assert_pure_kernel sampleFoldWealthBlocks_linked
assert_pure_kernel sampleFoldWealthLB_sound
assert_pure_kernel prospective_valid_prereg_accepted
assert_pure_kernel sample_qpu_e35_locked_and_disclosed
assert_pure_kernel ArbBall.mid_mem
assert_pure_kernel ArbBall.strictlyPositive_sound
assert_pure_kernel ArbBall.addSameExp_sound
assert_pure_kernel ArbBall.subSameExp_sound
assert_pure_kernel ArbBall.neg_sound
assert_pure_kernel ArbBall.mul_sound
assert_pure_kernel listDisjoint_empty_left
assert_pure_kernel listDisjoint_shared_ancestor_rejected
assert_pure_kernel ApparatusModel.systematic_ne_zero
assert_pure_kernel combineIndependentEProcesses_shared_cal_rejected
assert_pure_kernel branched_constants_quarantine_controls
assert_pure_kernel OedPreCommittedWitness.epistemic_class_A_eligible

end PhysProof.Validation.RawData
