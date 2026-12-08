import Mathlib.Data.Rat.Defs
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.RawData.MicroKernel

/-! Raw-Data E4 Discharge Contract — Provenance, explicit PhysicalAssumptions TCB, 3-state CausalStatus firewall, and RawDataDischarge record. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.RawData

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

structure PhysicalAssumptions where
  spacelikeSeparated : Bool
  rngBiasBound : ℚ
  heraldingFilterKernelChecked : Bool := false
  fairSamplingScope : String
  parserSpecHash : String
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

assert_no_sorry postHocSandbox_invalid_for_E4
assert_pure_kernel postHocSandbox_invalid_for_E4
assert_pure_kernel retrospectiveCanonical_valid_for_E4
assert_pure_kernel prospectivePreCommitted_valid_for_E4

structure RawDataDischarge where
  provenance : RawDatasetProvenance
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

assert_no_sorry RawDataDischarge.causal_firewall_enforced
assert_pure_kernel RawDataDischarge.causal_firewall_enforced

end PhysProof.Validation.RawData
