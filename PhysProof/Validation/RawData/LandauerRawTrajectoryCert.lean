import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Landauer Published-Average E3 Cert — Pure CIC_0 rational ln(2) bracket against four printed mean erasure works from Bérut (2012) and Jun (2014). -/

namespace PhysProof.Validation.RawData.LandauerRawTrajectoryCert

open PhysProof.ZeroAxiomKit

def landauerEmpiricalTierCode : Nat := 3
def landauerCausalStatus : String := "RetrospectiveCanonical"
def landauerZeroBundledRawData : Bool := true
def landauerBerut2012Doi : String := "10.1038/nature10872"
def landauerJun2014Doi : String := "10.1103/PhysRevLett.113.190601"

def ln2Lo1e6 : Int := 693147
def ln2Hi1e6 : Int := 693148

def intLeBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLtBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

private theorem of_intLeBool {a b : Int} (h : intLeBool a b = true) : a ≤ b := by
  unfold intLeBool at h
  cases hd : b - a with
  | ofNat k =>
    change Int.NonNeg (b - a)
    rw [hd]
    exact Int.NonNeg.mk k
  | negSucc _ => rw [hd] at h; cases h

private theorem ofNat_succ_sub_one (m : Nat) : Int.ofNat (m + 1) - (1 : Int) = Int.ofNat m := by
  change (match 1 - (m + 1) with | 0 => Int.ofNat ((m + 1) - 1) | k + 1 => Int.negSucc k) = Int.ofNat m
  rw [Nat.succ_sub_succ, Nat.zero_sub, Nat.succ_sub_succ, Nat.sub_zero]

private theorem of_intLtBool {a b : Int} (h : intLtBool a b = true) : a < b := by
  unfold intLtBool at h
  cases hd : b - a with
  | ofNat k =>
    cases k with
    | zero => rw [hd] at h; cases h
    | succ m =>
      change Int.NonNeg (b - (a + 1))
      have hsub : b - (a + 1) = (b - a) - 1 := by
        rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, ← int_sub_eq_add_neg,
            ← int_sub_eq_add_neg]
      rw [hsub, hd, ofNat_succ_sub_one]
      exact Int.NonNeg.mk m
  | negSucc _ => rw [hd] at h; cases h

def natPow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * natPow3 n

def ln2CommonDen : Nat := 45045 * natPow3 15

def ln2TermNum (k : Nat) : Nat :=
  2 * (45045 / (2 * k + 1)) * natPow3 (15 - (2 * k + 1))

def ln2SeriesNum : Nat → Nat
  | 0 => 0
  | n + 1 => ln2SeriesNum n + ln2TermNum n

def ln2SeriesNum8 : Nat := ln2SeriesNum 8

def ln2TailUpperNum : Nat := 1
def ln2TailUpperDen : Nat := 68 * natPow3 15

def ln2UpperNum8 : Nat := ln2SeriesNum8 * 68 + 45045
def ln2UpperDen8 : Nat := ln2CommonDen * 68

def checkLn2RationalBracket : Bool :=
  Nat.blt (693147 * ln2CommonDen) (ln2SeriesNum8 * 1000000) &&
  Nat.blt (ln2UpperNum8 * 1000000) (693148 * ln2UpperDen8)

theorem ln2_rational_bracket_exact :
    693147 * ln2CommonDen < ln2SeriesNum8 * 1000000 ∧
    ln2UpperNum8 * 1000000 < 693148 * ln2UpperDen8 ∧
    checkLn2RationalBracket = true :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩

structure LandauerTrajectory where
  idCode : Nat
  wMean1e6 : Int
  sigma1e6 : Int
  nTrajectories : Nat
  isFiniteTime : Bool

def checkLandauerTrajectory (t : LandauerTrajectory) : Bool :=
  intLtBool 0 t.sigma1e6 &&
  Nat.ble 100 t.nTrajectories &&
  intLeBool ln2Hi1e6 t.wMean1e6 &&
  (if t.isFiniteTime then
    intLeBool ln2Hi1e6 (t.wMean1e6 - 3 * t.sigma1e6)
  else
    intLeBool (95 * ln2Hi1e6) ((t.wMean1e6 - t.sigma1e6) * 100) &&
    intLeBool ln2Hi1e6 (t.wMean1e6 + t.sigma1e6))

theorem checkLandauerTrajectory_sound {t : LandauerTrajectory}
    (h : checkLandauerTrajectory t = true) :
    0 < t.sigma1e6 ∧ 100 ≤ t.nTrajectories ∧ ln2Hi1e6 ≤ t.wMean1e6 := by
  have h123 := bool_and_left h
  have h12 := bool_and_left h123
  exact ⟨of_intLtBool (bool_and_left h12),
         Nat.le_of_ble_eq_true (bool_and_right h12),
         of_intLeBool (bool_and_right h123)⟩

def isSubLandauerViolation (t : LandauerTrajectory) (nSigma : Int) : Bool :=
  intLtBool 0 t.sigma1e6 &&
  intLtBool 0 nSigma &&
  intLtBool (t.wMean1e6 + nSigma * t.sigma1e6) ln2Lo1e6

def berut2012Asymptotic : LandauerTrajectory := ⟨1, 710000, 50000, 600, false⟩
def berut2012Tau5s : LandauerTrajectory := ⟨2, 1050000, 70000, 600, true⟩
def jun2014Asymptotic : LandauerTrajectory := ⟨3, 710000, 30000, 1000, false⟩
def jun2014Finite4Tau0 : LandauerTrajectory := ⟨4, 860000, 30000, 1000, true⟩

def mutantSubLandauerAsymptotic : LandauerTrajectory := ⟨901, 520000, 30000, 1000, false⟩
def mutantSubLandauerFiniteTime : LandauerTrajectory := ⟨902, 700000, 30000, 1000, true⟩

def allPublishedTrajectories : List LandauerTrajectory :=
  [berut2012Asymptotic, berut2012Tau5s, jun2014Asymptotic, jun2014Finite4Tau0]

def allMutantControls : List LandauerTrajectory :=
  [mutantSubLandauerAsymptotic, mutantSubLandauerFiniteTime]

def checkInverseVarCombinedAsymptotic (t1 t2 : LandauerTrajectory) : Bool :=
  let s1sq := t1.sigma1e6 * t1.sigma1e6
  let s2sq := t2.sigma1e6 * t2.sigma1e6
  let wNum := t1.wMean1e6 * s2sq + t2.wMean1e6 * s1sq
  let wDen := s1sq + s2sq
  intLtBool 0 s1sq && intLtBool 0 s2sq && intLtBool 0 wDen &&
  intLeBool (1024 * ln2Hi1e6 * wDen) (1000 * wNum) &&
  intLtBool (s1sq * s2sq) (26000 * 26000 * wDen)

theorem negControl_subLandauer_asymptotic_rejected :
    checkLandauerTrajectory mutantSubLandauerAsymptotic = false ∧
    isSubLandauerViolation mutantSubLandauerAsymptotic 5 = true ∧
    ¬ (ln2Hi1e6 ≤ mutantSubLandauerAsymptotic.wMean1e6) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have hnn : Int.NonNeg (520000 - 693148) := h
  cases hnn

theorem negControl_subLandauer_finiteTime_rejected :
    checkLandauerTrajectory mutantSubLandauerFiniteTime = false ∧
    ¬ (ln2Hi1e6 ≤ mutantSubLandauerFiniteTime.wMean1e6 - 3 * mutantSubLandauerFiniteTime.sigma1e6) := by
  refine ⟨rfl, ?_⟩
  intro h
  have hnn : Int.NonNeg (610000 - 693148) := h
  cases hnn

theorem landauer_raw_trajectory_certificate :
    landauerEmpiricalTierCode = 3 ∧
    landauerZeroBundledRawData = true ∧
    checkLn2RationalBracket = true ∧
    allPublishedTrajectories.length = 4 ∧
    allPublishedTrajectories.all checkLandauerTrajectory = true ∧
    (0 < berut2012Asymptotic.sigma1e6 ∧ ln2Hi1e6 ≤ berut2012Asymptotic.wMean1e6) ∧
    (0 < jun2014Asymptotic.sigma1e6 ∧ ln2Hi1e6 ≤ jun2014Asymptotic.wMean1e6) ∧
    checkInverseVarCombinedAsymptotic berut2012Asymptotic jun2014Asymptotic = true ∧
    allMutantControls.all (fun m => !checkLandauerTrajectory m) = true ∧
    isSubLandauerViolation mutantSubLandauerAsymptotic 5 = true ∧
    ¬ (ln2Hi1e6 ≤ mutantSubLandauerAsymptotic.wMean1e6) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   ⟨(checkLandauerTrajectory_sound (t := berut2012Asymptotic) rfl).1,
    (checkLandauerTrajectory_sound (t := berut2012Asymptotic) rfl).2.2⟩,
   ⟨(checkLandauerTrajectory_sound (t := jun2014Asymptotic) rfl).1,
    (checkLandauerTrajectory_sound (t := jun2014Asymptotic) rfl).2.2⟩,
   rfl, rfl, rfl, negControl_subLandauer_asymptotic_rejected.2.2⟩

assert_zero_axioms ln2_rational_bracket_exact
assert_zero_axioms checkLandauerTrajectory_sound
assert_zero_axioms negControl_subLandauer_asymptotic_rejected
assert_zero_axioms negControl_subLandauer_finiteTime_rejected
assert_zero_axioms landauer_raw_trajectory_certificate

end PhysProof.Validation.RawData.LandauerRawTrajectoryCert
