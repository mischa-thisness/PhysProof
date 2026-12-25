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
  provenanceDoiNonEmpty : isNonEmptyScope provenance.doi = true
  zeroBundledRawDataValid : provenance.zeroBundledRawData = true
  assumptions : PhysicalAssumptions
  externalIngestionDisclosed :
    assumptions.heraldingFilterKernelChecked = false →
      isNonEmptyScope assumptions.fairSamplingScope = true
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
  xi_lt_one : xiNum < xiDen
  xi_ub_sound :
    (3 * tauDen * tauDen + 12 * (tauNum * tauDen + tauNum * tauNum)) * xiDen ≤
      xiNum * (4 * tauDen * tauDen)
  admissible : MicroKernel.IsSettingConditionalAdmissible bet tauNum tauDen xiNum xiDen
  bet_winOnly :
    ∀ a b corr,
      bet.factor a b corr =
        if MicroKernel.chshWin a b corr then
          bet.factor false false true
        else
          bet.factor false false false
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

theorem RawDataDischarge.already_released_locked_to_retrospective (d : RawDataDischarge)
    (hReleased : d.provenance.dataReleaseTimestampUtc ≤ d.analysisCommitTimestampUtc) :
    d.causalStatus = CausalStatus.RetrospectiveCanonical := by
  cases hcs : d.causalStatus with
  | RetrospectiveCanonical => rfl
  | PostHocSandboxInvalid =>
    exact False.elim (d.causal_firewall_enforced hcs)
  | ProspectivePreCommitted =>
    rcases d.prospectiveRequiresPreReg hcs with ⟨c, _, hval, hrel, hpre⟩
    have hlt := isValidPreCommitment_lt_timestamp hval
    rw [hrel, hpre] at hlt
    exact False.elim (Nat.not_le_of_gt hlt hReleased)

theorem RawDataDischarge.unreleased_requires_prospective (d : RawDataDischarge)
    (hFuture : d.analysisCommitTimestampUtc < d.provenance.dataReleaseTimestampUtc) :
    d.causalStatus = CausalStatus.ProspectivePreCommitted := by
  cases hcs : d.causalStatus with
  | ProspectivePreCommitted => rfl
  | PostHocSandboxInvalid =>
    exact False.elim (d.causal_firewall_enforced hcs)
  | RetrospectiveCanonical =>
    have hle := d.retrospectiveRequiresReleased hcs
    exact False.elim (Nat.not_le_of_gt hFuture hle)

theorem RawDataDischarge.unverified_heralding_disclosed (d : RawDataDischarge)
    (hUnchecked : d.assumptions.heraldingFilterKernelChecked = false) :
    isNonEmptyScope d.assumptions.fairSamplingScope = true :=
  d.externalIngestionDisclosed hUnchecked

private theorem rawDataDischarge_xiNum_pos (d : RawDataDischarge) : 0 < d.xiNum := by
  have h3 : 0 < 3 * d.tauDen * d.tauDen :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 2) d.tauDen_pos) d.tauDen_pos
  have hpos :
      0 < (3 * d.tauDen * d.tauDen +
        12 * (d.tauNum * d.tauDen + d.tauNum * d.tauNum)) * d.xiDen :=
    Nat.mul_pos (Nat.lt_of_lt_of_le h3 (Nat.le_add_right _ _)) d.xiDen_pos
  have hrhs : 0 < d.xiNum * (4 * d.tauDen * d.tauDen) :=
    Nat.lt_of_lt_of_le hpos d.xi_ub_sound
  cases h : d.xiNum with
  | zero =>
    rw [h, Nat.zero_mul] at hrhs
    exact False.elim (Nat.not_lt_zero 0 hrhs)
  | succ k => exact Nat.succ_pos k

def RawDataDischarge.toNullModel (d : RawDataDischarge) : NullOutcomeModel Nat where
  outcomes := [0, 1]
  outcomesNoDup := listNoDup_zero_one
  nullKernel := fun _ x => if x == 1 then d.xiNum else d.xiDen - d.xiNum
  nullDen := d.xiDen
  nullDen_pos := d.xiDen_pos
  nullNormalized := fun _ => by
    change (d.xiDen - d.xiNum) + (d.xiNum + 0) = d.xiDen
    rw [Nat.add_zero, Nat.sub_add_cancel d.xi_le_one]
  betNum := fun _ _ x =>
    if x == 1 then d.bet.factor false false true else d.bet.factor false false false
  betDen := d.bet.den
  betDen_pos := d.bet.denPos
  supermartingale := fun _ _ => by
    change (d.xiDen - d.xiNum) * d.bet.factor false false false +
        (d.xiNum * d.bet.factor false false true + 0) ≤
      d.xiDen * d.bet.den
    rw [Nat.add_zero, Nat.add_comm]
    exact (d.admissible.2 (false, false) (List.Mem.head _)).1

def RawDataDischarge.toE4Core (d : RawDataDischarge)
    (hTrialsPos : 0 < d.nTrials) : E4DischargeCore where
  domain := DataDomain.BellOptics
  provenance := d.provenance
  provenanceSha256Valid := d.provenanceSha256Valid
  zeroBundledRawDataValid := d.zeroBundledRawDataValid
  causalStatus := d.causalStatus
  causalStatusValid := d.causalStatusValid
  analysisCommitTimestampUtc := d.analysisCommitTimestampUtc
  preReg := d.preReg
  retrospectiveRequiresReleased := d.retrospectiveRequiresReleased
  prospectiveRequiresPreReg := d.prospectiveRequiresPreReg
  etier := EmpiricalTier.E4RawKernel
  kernelScope := "chsh-setting-conditional-ville-e-process-and-elkouss-wehner-binomial-tail"
  offKernelReductionScope := ""
  kernelScopeNonEmpty := rfl
  etierHonestyValid := fun _ => rfl
  e35DisclosesOffKernel := fun h => by cases h
  e3HasNoDischarge := fun h => by cases h
  heraldingFilterKernelChecked := d.assumptions.heraldingFilterKernelChecked
  externalIngestionScope :=
    if d.assumptions.heraldingFilterKernelChecked then "" else d.assumptions.fairSamplingScope
  externalIngestionDisclosed := fun hFalse => by
    rw [hFalse]
    exact d.externalIngestionDisclosed hFalse
  isSyntheticFixture := false
  nullHypothesisScope := "lhv-setting-conditional-chsh-with-tau-rng-bias"
  nullHypothesisScopeNonEmpty := rfl
  nullModelKernelChecked := true
  nullModelAssumptionScope := ""
  nullModelAssumptionDisclosed := fun h => by cases h
  e4RequiresGroundedEmpirical := fun _ => ⟨rfl, d.provenanceDoiNonEmpty, rfl⟩
  nonOverlappingBlockCount := d.nTrials
  blockCount_pos := hTrialsPos
  nullModel := d.toNullModel
  wealthBlocks :=
    [⟨1, d.winFactor, d.kWins⟩,
     ⟨0, d.lossFactor, d.nTrials - d.kWins⟩]
  wealthBlocksLinked := by
    intro b hb
    cases hb with
    | head =>
      exact ⟨List.Mem.tail 0 (List.Mem.head []),
        fun _ => rawDataDischarge_xiNum_pos d,
        fun _ _ => Nat.le_of_eq d.winFactor_eq⟩
    | tail _ hb2 =>
      cases hb2 with
      | head =>
        exact ⟨List.Mem.head _,
          fun _ => Nat.sub_pos_of_lt d.xi_lt_one,
          fun _ _ => Nat.le_of_eq d.lossFactor_eq⟩
      | tail _ hnil => cases hnil
  wealthFoldCountValid := by
    have hsum :
        foldBlockCount
          [⟨1, d.winFactor, d.kWins⟩,
           ⟨0, d.lossFactor, d.nTrials - d.kWins⟩] =
        d.nTrials := by
      change d.kWins + ((d.nTrials - d.kWins) + 0) = d.nTrials
      rw [Nat.add_zero, Nat.add_sub_of_le d.kWins_le_nTrials]
    rw [hsum, d.trialCount_eq]
    exact ⟨Nat.le_refl d.nTrials, Nat.le_refl d.nTrials⟩
  villeWealthLB := d.villeWealthLB
  villeWealthLB_sound := by
    rw [foldWealthExact_pair, ← d.villeWealthExact_eq]
    exact d.villeWealthLB_sound
  villeThreshNum := d.villeThreshNum
  villeThreshDen := d.villeThreshDen
  villeThreshNum_pos := d.villeThreshNum_pos
  villeThreshDen_pos := d.villeThreshDen_pos
  villeWealthExceeds := d.villeWealthExceeds
  summaryStatisticLabel := "chsh-setting-conditional-ville-e-process"

def RawDataDischarge.toRetrospectiveE4Core (d : RawDataDischarge)
    (hTrialsPos : 0 < d.nTrials) : E4DischargeCore :=
  d.toE4Core hTrialsPos

theorem RawDataDischarge.toE4Core_preserves_provenance (d : RawDataDischarge)
    (hTrialsPos : 0 < d.nTrials) :
    (d.toE4Core hTrialsPos).provenance = d.provenance ∧
    (d.toE4Core hTrialsPos).domain = DataDomain.BellOptics ∧
    (d.toE4Core hTrialsPos).etier = EmpiricalTier.E4RawKernel ∧
    (d.toE4Core hTrialsPos).offKernelReductionScope = "" ∧
    (d.toE4Core hTrialsPos).heraldingFilterKernelChecked = d.assumptions.heraldingFilterKernelChecked ∧
    (d.toE4Core hTrialsPos).provenance.zeroBundledRawData = true ∧
    (d.toE4Core hTrialsPos).causalStatus ≠ CausalStatus.PostHocSandboxInvalid :=
  ⟨rfl, rfl, rfl, rfl, rfl, d.zeroBundledRawDataValid, (d.toE4Core hTrialsPos).causal_firewall_enforced⟩

theorem RawDataDischarge.lhvMixture_ville_bound (d : RawDataDischarge) (W : Nat)
    (mixWeight : List MicroKernel.ChshOutcome → MicroKernel.SettingCorner →
      MicroKernel.LhvVertex → Nat)
    (hWeightSum : ∀ h,
      MicroKernel.listSum (MicroKernel.biasedSettingCorners d.tauNum d.tauDen)
        (fun q => MicroKernel.listSum MicroKernel.allLhvVertices (fun v => mixWeight h q v)) ≤ W) :
    d.villeThreshNum * MicroKernel.hitMass MicroKernel.allChshOutcomes
      (MicroKernel.lhvMixtureKernel d.tauNum d.tauDen mixWeight)
      (W * MicroKernel.settingCornerDen d.tauDen)
      (fun _ _ o => d.bet.factor o.a o.b o.corr)
      d.bet.den d.nTrials [] d.villeThreshDen d.villeThreshNum ≤
      d.villeThreshDen * (W * MicroKernel.settingCornerDen d.tauDen) ^ d.nTrials :=
  MicroKernel.lhvMixture_ville_bound d.bet d.tauNum d.tauDen d.xiNum d.xiDen W d.nTrials
    d.villeThreshDen d.villeThreshNum d.admissible mixWeight hWeightSum

def negControlAsymmetricBet : MicroKernel.ChshBet where
  den := 100
  denPos := Nat.succ_pos 99
  factor := fun a b corr =>
    if !a && !b then (if corr then 50 else 150) else 0

theorem negControl_asymmetric_bet_rejected :
    ¬ (∀ a b corr,
      negControlAsymmetricBet.factor a b corr =
        if MicroKernel.chshWin a b corr then
          negControlAsymmetricBet.factor false false true
        else
          negControlAsymmetricBet.factor false false false) := by
  intro h
  have h1 := h true false true
  cases h1

assert_no_sorry RawDataDischarge.causal_firewall_enforced
assert_no_sorry RawDataDischarge.already_released_locked_to_retrospective
assert_no_sorry RawDataDischarge.unreleased_requires_prospective
assert_no_sorry RawDataDischarge.unverified_heralding_disclosed
assert_no_sorry RawDataDischarge.lhvMixture_ville_bound
assert_no_sorry RawDataDischarge.toE4Core_preserves_provenance
assert_pure_kernel RawDataDischarge.causal_firewall_enforced
assert_pure_kernel RawDataDischarge.already_released_locked_to_retrospective
assert_pure_kernel RawDataDischarge.unreleased_requires_prospective
assert_pure_kernel RawDataDischarge.unverified_heralding_disclosed
assert_pure_kernel RawDataDischarge.lhvMixture_ville_bound
assert_pure_kernel negControl_asymmetric_bet_rejected
assert_pure_kernel RawDataDischarge.toE4Core_preserves_provenance

end PhysProof.Validation.RawData
