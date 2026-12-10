import Mathlib.Data.Rat.Defs
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.RawData.MicroKernel
import PhysProof.Validation.RawData.E4DischargeCore

/-! Raw-Data E4 Discharge — CHSH RawDataDischarge record bridged to generic E4DischargeCore. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.RawData

structure PhysicalAssumptions where
  spacelikeSeparated : Bool
  rngBiasBound : ℚ
  heraldingFilterKernelChecked : Bool := false
  fairSamplingScope : String
  parserSpecHash : String
deriving DecidableEq, Repr

assert_no_sorry postHocSandbox_invalid_for_E4
assert_pure_kernel postHocSandbox_invalid_for_E4
assert_pure_kernel retrospectiveCanonical_valid_for_E4
assert_pure_kernel prospectivePreCommitted_valid_for_E4

structure RawDataDischarge where
  provenance : RawDatasetProvenance
  provenanceSha256Valid : isSha256Hex provenance.sha256 = true
  assumptions : PhysicalAssumptions
  causalStatus : CausalStatus
  causalStatusValid : causalStatus.isValidForE4 = true
  bet : MicroKernel.ChshBet
  tauNum : Nat
  tauDen : Nat
  tauDen_pos : 0 < tauDen
  tau_bound_valid : 4 * tauNum ≤ tauDen
  rngBiasBound_eq : assumptions.rngBiasBound = (tauNum : ℚ) / tauDen
  xiNum : Nat
  xiDen : Nat
  xiDen_pos : 0 < xiDen
  xi_le_one : xiNum ≤ xiDen
  xi_ub_sound :
    (3 * tauDen * tauDen + 12 * (tauNum * tauDen + tauNum * tauNum)) * xiDen ≤
      xiNum * (4 * tauDen * tauDen)
  admissible : MicroKernel.IsSettingConditionalAdmissible bet tauNum tauDen xiNum xiDen
  nTrials : Nat
  kWins : Nat
  kWins_le_nTrials : kWins ≤ nTrials
  trialCount_eq : provenance.trialCount = nTrials
  tailBoundNum : Nat
  tailBoundDen : Nat
  tailBoundDen_pos : 0 < tailBoundDen
  fixedHorizonPBound : ℚ
  fixedHorizonPBound_eq : fixedHorizonPBound = (tailBoundNum : ℚ) / tailBoundDen
  fixedHorizonPBound_pos : 0 < fixedHorizonPBound
  fixedHorizonPBound_lt_one : fixedHorizonPBound < 1
  fixedHorizonRejection :
    MicroKernel.binomTailNum nTrials kWins xiNum (xiDen - xiNum) * tailBoundDen ≤
      tailBoundNum * xiDen ^ nTrials
  villeWealthLB : MicroKernel.DyadicLBInt
  villeWealthExact : MicroKernel.DyadicLBInt
  winFactor : MicroKernel.DyadicLBInt
  lossFactor : MicroKernel.DyadicLBInt
  winFactor_eq :
    winFactor.mant * bet.den * MicroKernel.pow2Num winFactor.exp =
      bet.factor false false true * MicroKernel.pow2Den winFactor.exp
  lossFactor_eq :
    lossFactor.mant * bet.den * MicroKernel.pow2Num lossFactor.exp =
      bet.factor false false false * MicroKernel.pow2Den lossFactor.exp
  villeWealthExact_eq :
    villeWealthExact =
      MicroKernel.DyadicLBInt.mulExact
        (MicroKernel.DyadicLBInt.powExact winFactor kWins)
        (MicroKernel.DyadicLBInt.powExact lossFactor (nTrials - kWins))
  villeWealthLB_sound : MicroKernel.DyadicLBInt.le villeWealthLB villeWealthExact
  villeThreshNum : Nat
  villeThreshDen : Nat
  villeThreshNum_pos : 0 < villeThreshNum
  villeThreshDen_pos : 0 < villeThreshDen
  anytimeVillePBound : ℚ
  anytimeVillePBound_pos : 0 < anytimeVillePBound
  anytimeVillePBound_le_one : anytimeVillePBound ≤ 1
  villeWealthExceeds :
    villeThreshNum * MicroKernel.pow2Den villeWealthLB.exp ≤
      villeThreshDen * villeWealthLB.mant * MicroKernel.pow2Num villeWealthLB.exp
  anytimeVillePBound_ge : (villeThreshDen : ℚ) / villeThreshNum ≤ anytimeVillePBound

theorem RawDataDischarge.causal_firewall_enforced (d : RawDataDischarge) :
    d.causalStatus ≠ CausalStatus.PostHocSandboxInvalid := by
  intro h
  have hv := d.causalStatusValid
  rw [h] at hv
  cases hv

def RawDataDischarge.toE4Core (d : RawDataDischarge)
    (preReg : Option PreRegistrationCommitment)
    (hPre : d.causalStatus = CausalStatus.ProspectivePreCommitted →
      ∃ c, preReg = some c ∧ c.isValidPreCommitment = true)
    (hTrialsPos : 0 < d.nTrials) : E4DischargeCore where
  domain := DataDomain.BellOptics
  provenance := d.provenance
  provenanceSha256Valid := d.provenanceSha256Valid
  causalStatus := d.causalStatus
  causalStatusValid := d.causalStatusValid
  preReg := preReg
  prospectiveRequiresPreReg := hPre
  nonOverlappingBlockCount := d.nTrials
  blockCount_pos := hTrialsPos
  villeWealthLB := d.villeWealthLB
  villeWealthExact := d.villeWealthExact
  villeWealthLB_sound := d.villeWealthLB_sound
  villeThreshNum := d.villeThreshNum
  villeThreshDen := d.villeThreshDen
  villeThreshNum_pos := d.villeThreshNum_pos
  villeThreshDen_pos := d.villeThreshDen_pos
  villeWealthExceeds := d.villeWealthExceeds
  summaryStatisticLabel := "chsh-setting-conditional-ville-e-process"

def RawDataDischarge.toRetrospectiveE4Core (d : RawDataDischarge)
    (hRetro : d.causalStatus = CausalStatus.RetrospectiveCanonical)
    (hTrialsPos : 0 < d.nTrials) : E4DischargeCore :=
  d.toE4Core none (fun hPros => by rw [hRetro] at hPros; cases hPros) hTrialsPos

theorem RawDataDischarge.toE4Core_preserves_provenance (d : RawDataDischarge)
    (preReg : Option PreRegistrationCommitment)
    (hPre : d.causalStatus = CausalStatus.ProspectivePreCommitted →
      ∃ c, preReg = some c ∧ c.isValidPreCommitment = true)
    (hTrialsPos : 0 < d.nTrials) :
    (d.toE4Core preReg hPre hTrialsPos).provenance = d.provenance ∧
    (d.toE4Core preReg hPre hTrialsPos).domain = DataDomain.BellOptics ∧
    (d.toE4Core preReg hPre hTrialsPos).causalStatus ≠ CausalStatus.PostHocSandboxInvalid :=
  ⟨rfl, rfl, (d.toE4Core preReg hPre hTrialsPos).causal_firewall_enforced⟩

assert_no_sorry RawDataDischarge.causal_firewall_enforced
assert_no_sorry RawDataDischarge.toE4Core_preserves_provenance
assert_pure_kernel RawDataDischarge.causal_firewall_enforced
assert_pure_kernel RawDataDischarge.toE4Core_preserves_provenance

end PhysProof.Validation.RawData
