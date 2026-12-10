import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.RawData.MicroKernel

/-! Generic E4 Discharge Core — Domain-agnostic provenance, causal firewall & pre-registration. -/

namespace PhysProof.Validation.RawData

inductive DataDomain where
  | BellOptics
  | Cosmology
  | Collider
  | Neutrino
  | GravitationalWave
  | TabletopPrecision
deriving DecidableEq, Repr

structure RawDatasetProvenance where
  experimentName : String
  doi : String
  sha256 : String
  licenseSpdx : String
  publishedCountSummary : String
  rawArchiveUrl : String
  trialCount : Nat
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

structure E4DischargeCore where
  domain : DataDomain
  provenance : RawDatasetProvenance
  provenanceSha256Valid : isSha256Hex provenance.sha256 = true
  causalStatus : CausalStatus
  causalStatusValid : causalStatus.isValidForE4 = true
  preReg : Option PreRegistrationCommitment
  prospectiveRequiresPreReg :
    causalStatus = CausalStatus.ProspectivePreCommitted →
      ∃ c, preReg = some c ∧ c.isValidPreCommitment = true
  nonOverlappingBlockCount : Nat
  blockCount_pos : 0 < nonOverlappingBlockCount
  villeWealthLB : MicroKernel.DyadicLBInt
  villeWealthExact : MicroKernel.DyadicLBInt
  villeWealthLB_sound : MicroKernel.DyadicLBInt.le villeWealthLB villeWealthExact
  villeThreshNum : Nat
  villeThreshDen : Nat
  villeThreshNum_pos : 0 < villeThreshNum
  villeThreshDen_pos : 0 < villeThreshDen
  villeWealthExceeds :
    villeThreshNum * MicroKernel.pow2Den villeWealthLB.exp ≤
      villeThreshDen * villeWealthLB.mant * MicroKernel.pow2Num villeWealthLB.exp
  summaryStatisticLabel : String

private theorem and_eq_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem and_eq_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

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
    rcases e.prospectiveRequiresPreReg hcs with ⟨c, hsome, _⟩
    rw [hnone] at hsome
    cases hsome
  · intro e c hcs hsome hge
    rcases e.prospectiveRequiresPreReg hcs with ⟨c', hsome', hval⟩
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
      (some sampleRetroactiveCommitment) = false :=
  ⟨rfl, rfl⟩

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
    "12 non-overlapping sky-patch e-process blocks; dyadic wealth LB = 21/1"
  rawArchiveUrl := "https://physproof.thisness.us/#verify"
  trialCount := 12
  zeroBundledRawData := true

def sampleCosmologyProspectiveCore : E4DischargeCore where
  domain := DataDomain.Cosmology
  provenance := sampleCosmologyProspectiveProvenance
  provenanceSha256Valid := rfl
  causalStatus := CausalStatus.ProspectivePreCommitted
  causalStatusValid := rfl
  preReg := some sampleValidCosmologyCommitment
  prospectiveRequiresPreReg := fun _ => ⟨sampleValidCosmologyCommitment, rfl, rfl⟩
  nonOverlappingBlockCount := 12
  blockCount_pos := Nat.succ_pos 11
  villeWealthLB := ⟨21, 0⟩
  villeWealthExact := ⟨21, 0⟩
  villeWealthLB_sound := MicroKernel.DyadicLBInt.le_refl ⟨21, 0⟩
  villeThreshNum := 20
  villeThreshDen := 1
  villeThreshNum_pos := Nat.succ_pos 19
  villeThreshDen_pos := Nat.succ_pos 0
  villeWealthExceeds := Nat.le_of_ble_eq_true rfl
  summaryStatisticLabel := "block-martingale-e-process-cosmology-v1"

theorem prospective_valid_prereg_accepted :
    sampleCosmologyProspectiveCore.domain = DataDomain.Cosmology ∧
    sampleCosmologyProspectiveCore.causalStatus = CausalStatus.ProspectivePreCommitted ∧
    sampleValidCosmologyCommitment.isValidPreCommitment = true ∧
    checkCausalAndPreReg sampleCosmologyProspectiveCore.causalStatus
      sampleCosmologyProspectiveCore.preReg = true ∧
    sampleValidCosmologyCommitment.preRegTimestampUtc <
      sampleValidCosmologyCommitment.dataReleaseTimestampUtc :=
  ⟨rfl, rfl, rfl, rfl, isValidPreCommitment_lt_timestamp rfl⟩

assert_pure_kernel postHocSandbox_invalid_for_E4
assert_pure_kernel retrospectiveCanonical_valid_for_E4
assert_pure_kernel prospectivePreCommitted_valid_for_E4
assert_pure_kernel isValidPreCommitment_lt_timestamp
assert_pure_kernel E4DischargeCore.causal_firewall_enforced
assert_pure_kernel postHocSandbox_rejected
assert_pure_kernel prospective_without_prereg_rejected
assert_pure_kernel negControl_retroactive_prereg_rejected
assert_pure_kernel prospective_valid_prereg_accepted

end PhysProof.Validation.RawData
