import PhysProof.Foundations.PhysicalConstants
import PhysProof.Validation.MutationTest
import PhysProof.Validation.RawData.E4DischargeCore
import PhysProof.Util.AssertPureKernel

/-! Wave 1A Mutant Controls — Compile-time `#check_failure` and constructive negative controls for quotient charts, dimensional locks, point predictions, and E4 ArbBall guards. -/

set_option linter.style.longLine false
namespace PhysProof.Wave1AMutantControls

open PhysProof
open PhysProof.Validation.RawData

private def meterMeasurement : Measurement where
  experimentName := "1 m control"
  source := "mutant"
  doi := ""
  year := 2026
  value := 1
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.length_

private def kgMeasurement : Measurement where
  experimentName := "1 kg control"
  source := "mutant"
  doi := ""
  year := 2026
  value := 1
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

#check_failure (PhysConst.oneMeter.toCoord .SI) + (PhysConst.planckLength.toCoord .Planck)

#check_failure (PhysConst.hbarChart .SI) + (PhysConst.hbarChart .Natural)

#check_failure (PhysConst.hbarChart .Natural) + (PhysConst.cChart .Natural)

#check_failure meterMeasurement.addValues kgMeasurement

#check_failure meterMeasurement.subValues kgMeasurement

#check_failure ({
  measurement := meterMeasurement
  predictedValue := 1
  predictedUncertainty := 0
  predictedUncertainty_nonneg := le_refl 0
  predictedDimension := Dimension.mass_
  dimMatch := rfl
  combinedVarPos := by simp [meterMeasurement]; norm_num
} : PointPrediction)

#check_failure ({
  instrumentId := "zero-sys-mutant"
  analogSystematicHalfWidth := 0
  systematic_pos := by decide
  adcBitDepth := 16
  adcBitDepth_pos := Nat.succ_pos 15
  calAncestors := ["NIST-SI"]
  calAncestorsNonEmpty := by decide
} : ApparatusModel)

#check_failure ({
  instrumentId := "empty-cal-ancestors-mutant"
  analogSystematicHalfWidth := 10
  systematic_pos := Nat.succ_pos 9
  adcBitDepth := 16
  adcBitDepth_pos := Nat.succ_pos 15
  calAncestors := []
  calAncestorsNonEmpty := by decide
} : ApparatusModel)

#check_failure (ArbBall.mk 1 0 0).addSameExp (ArbBall.mk 1 0 10)

private def validApparatusA : ApparatusModel where
  instrumentId := "Rb87-interferometer"
  analogSystematicHalfWidth := 12
  systematic_pos := Nat.succ_pos 11
  adcBitDepth := 16
  adcBitDepth_pos := Nat.succ_pos 15
  calAncestors := ["Rb87-recoil", "CODATA-2022-alpha"]
  calAncestorsNonEmpty := by decide

private def validApparatusB : ApparatusModel where
  instrumentId := "Cs133-interferometer"
  analogSystematicHalfWidth := 15
  systematic_pos := Nat.succ_pos 14
  adcBitDepth := 16
  adcBitDepth_pos := Nat.succ_pos 15
  calAncestors := ["Cs133-recoil", "CODATA-2022-alpha"]
  calAncestorsNonEmpty := by decide

private def sharedReceiptA : IndependentEProcessReceipt where
  receiptId := "rec-A"
  eValueLB := ⟨3, 0⟩
  apparatus := validApparatusA

private def sharedReceiptB : IndependentEProcessReceipt where
  receiptId := "rec-B"
  eValueLB := ⟨4, 0⟩
  apparatus := validApparatusB

#check_failure combineIndependentEProcesses sharedReceiptA sharedReceiptB rfl

private def validPreReg : PreRegistrationCommitment where
  commitmentSha256 :=
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  preRegTimestampUtc := 1767225600
  dataReleaseTimestampUtc := 1770000000
  holdoutManifestHash :=
    "abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789"

private def zeroCrossingBall : ArbBall := ⟨5, 10, -10⟩

private def positiveEigBall : ArbBall := ⟨128, 12, -10⟩

#check_failure ({
  witnessId := "retro-oed-mutant"
  causalStatus := CausalStatus.RetrospectiveCanonical
  causalLocked := rfl
  preReg := validPreReg
  preRegValid := rfl
  apparatus := validApparatusA
  eigLowerBall := positiveEigBall
  eigStrictlyPositive := rfl
  targetBranch := rbCsAlphaBranch
  targetBranchQuarantined := rfl
} : OedPreCommittedWitness)

#check_failure ({
  witnessId := "posthoc-oed-mutant"
  causalStatus := CausalStatus.PostHocSandboxInvalid
  causalLocked := rfl
  preReg := validPreReg
  preRegValid := rfl
  apparatus := validApparatusA
  eigLowerBall := positiveEigBall
  eigStrictlyPositive := rfl
  targetBranch := rbCsAlphaBranch
  targetBranchQuarantined := rfl
} : OedPreCommittedWitness)

#check_failure ({
  witnessId := "zero-eig-mutant"
  causalStatus := CausalStatus.ProspectivePreCommitted
  causalLocked := rfl
  preReg := validPreReg
  preRegValid := rfl
  apparatus := validApparatusA
  eigLowerBall := zeroCrossingBall
  eigStrictlyPositive := rfl
  targetBranch := rbCsAlphaBranch
  targetBranchQuarantined := rfl
} : OedPreCommittedWitness)

#check_failure ({
  witnessId := "unquarantined-wp25-control-mutant"
  causalStatus := CausalStatus.ProspectivePreCommitted
  causalLocked := rfl
  preReg := validPreReg
  preRegValid := rfl
  apparatus := validApparatusA
  eigLowerBall := positiveEigBall
  eigStrictlyPositive := rfl
  targetBranch := muonG2WP25ControlBranch
  targetBranchQuarantined := rfl
} : OedPreCommittedWitness)

#check_failure ({
  measurement := meterMeasurement
  lowerBound := 0
  upperBound := 1
  boundValid := by norm_num
  theoreticalBound := (Set.univ : Set ℝ)
  boundEq := rfl
  slackFactor := 0
  slackFactor_nonneg := le_refl 0
  slackBoundValid := by norm_num
  refutable := ⟨0, by simp⟩
} : InequalityPrediction)

theorem univ_not_refutable : ¬ ∃ x : ℝ, x ∉ (Set.univ : Set ℝ) := by
  intro ⟨x, hx⟩
  exact hx (Set.mem_univ x)

theorem zero_crossing_ball_not_positive :
    zeroCrossingBall.strictlyPositive = false :=
  rfl

theorem wave1a_epistemic_ratchet_bundle :
    UnitChart.SI.basisDet = 1 ∧
    UnitChart.Natural.basisDet = 1 ∧
    UnitChart.Planck.basisDet = -2 ∧
    (PhysConst.alphaFineStructure.toCoord .SI).val =
      (PhysConst.alphaFineStructure.toCoord .Planck).val ∧
    (PhysConst.alphaFineStructure.toCoord .Planck).val ≠ 1 ∧
    (PhysConst.oneMeter.toCoord .SI).val ≠ (PhysConst.planckLength.toCoord .SI).val ∧
    ¬ alphaInverseMutantPointPred.consistentWithinSigma 5 ∧
    ¬ alphaS5SigmaMutantPointPred.consistentWithinSigma 3 ∧
    rbCsAlphaBranch.isQuarantined = true ∧
    neutronLifetimeBranch.isQuarantined = true ∧
    muonG2WP25ControlBranch.isQuarantined = false ∧
    zeroCrossingBall.strictlyPositive = false ∧
    positiveEigBall.strictlyPositive = true ∧
    listDisjoint ["CODATA-2022-alpha", "Rb87-recoil"] ["CODATA-2022-alpha", "Cs133-recoil"] = false :=
  ⟨UnitChart.basisDet_values.1,
   UnitChart.basisDet_values.2.1,
   UnitChart.basisDet_values.2.2,
   PhysConst.alpha_chart_invariant .SI .Planck,
   (PhysConst.alpha_not_collapsed_to_one .Planck).2.2,
   PhysConst.meter_ne_planckLength_in_SI.1,
   alpha_mutant_killed_by_point_prediction.2.2.2.1,
   alpha_mutant_killed_by_point_prediction.2.2.2.2.2.2.2,
   branched_constants_quarantine_controls.1,
   branched_constants_quarantine_controls.2.1,
   branched_constants_quarantine_controls.2.2,
   zero_crossing_ball_not_positive,
   rfl,
   combineIndependentEProcesses_shared_cal_rejected⟩

def hbarSIArbBall43 : ArbBall := ⟨1054571817, 1, -43⟩

def hbarSIArbBall46 : ArbBall := ⟨1054571817646, 1, -46⟩

theorem hbarSI_enclosed_by_arbBall43 :
    hbarSIArbBall43.strictlyPositive = true ∧
    (hbarSIArbBall43.loScaled : ℝ) / (10 : ℝ) ^ 43 < PhysConst.hbarSI.siVal ∧
    PhysConst.hbarSI.siVal < (hbarSIArbBall43.hiScaled : ℝ) / (10 : ℝ) ^ 43 := by
  refine ⟨rfl, ?_, ?_⟩
  · simpa [hbarSIArbBall43, ArbBall.loScaled] using PhysConst.hbarSI_interval_43.1
  · simpa [hbarSIArbBall43, ArbBall.hiScaled] using PhysConst.hbarSI_interval_43.2

theorem hbarSI_enclosed_by_arbBall46 :
    hbarSIArbBall46.strictlyPositive = true ∧
    (hbarSIArbBall46.loScaled : ℝ) / (10 : ℝ) ^ 46 < PhysConst.hbarSI.siVal ∧
    PhysConst.hbarSI.siVal < (hbarSIArbBall46.hiScaled : ℝ) / (10 : ℝ) ^ 46 := by
  refine ⟨rfl, ?_, ?_⟩
  · simpa [hbarSIArbBall46, ArbBall.loScaled] using PhysConst.hbarSI_interval_46.1
  · simpa [hbarSIArbBall46, ArbBall.hiScaled] using PhysConst.hbarSI_interval_46.2

assert_pure_kernel univ_not_refutable
assert_pure_kernel zero_crossing_ball_not_positive
assert_pure_kernel hbarSI_enclosed_by_arbBall43
assert_pure_kernel hbarSI_enclosed_by_arbBall46
assert_pure_kernel wave1a_epistemic_ratchet_bundle

end PhysProof.Wave1AMutantControls
