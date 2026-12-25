import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Storz 2023 Superconducting Bell E3 Cert — Pure CIC_0 check of the published CHSH S > 2; the win table is worked back from S and is not observed counts. -/

namespace PhysProof.Validation.RawData.StorzSuperconductingBellCert

open PhysProof.ZeroAxiomKit

def storzEmpiricalTierCode : Nat := 3
def storzCausalStatus : String := "RetrospectiveCanonical"
def storzZeroBundledRawData : Bool := true
def storz2023Doi : String := "10.1038/s41586-023-05885-0"
def storz2023Arxiv : String := "2303.00051"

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

def spinVal (b : Bool) : Int :=
  if b then 1 else -1

def chshDeterministicS (a0 a1 b0 b1 : Bool) : Int :=
  spinVal a0 * spinVal b0 +
  spinVal a0 * spinVal b1 +
  spinVal a1 * spinVal b0 -
  spinVal a1 * spinVal b1

theorem chsh_deterministic_lhv_bound (a0 a1 b0 b1 : Bool) :
    -2 ≤ chshDeterministicS a0 a1 b0 b1 ∧ chshDeterministicS a0 a1 b0 b1 ≤ 2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    exact ⟨of_intLeBool rfl, of_intLeBool rfl⟩

structure ChshSummary where
  idCode : Nat
  nTrials : Nat
  sMean1e4 : Int
  sigma1e4 : Int

def chshLocalBound1e4 : Int := 20000
def tsirelsonLo1e4 : Int := 28284
def tsirelsonHi1e4 : Int := 28285

theorem tsirelson_rational_bracket :
    tsirelsonLo1e4 * tsirelsonLo1e4 < 800000000 ∧
    800000000 < tsirelsonHi1e4 * tsirelsonHi1e4 :=
  ⟨of_intLtBool rfl, of_intLtBool rfl⟩

def checkChshViolation (c : ChshSummary) (tenthSigma : Int) : Bool :=
  intLtBool 0 c.sigma1e4 &&
  Nat.ble 1000000 c.nTrials &&
  intLtBool chshLocalBound1e4 c.sMean1e4 &&
  intLtBool (c.sMean1e4 * c.sMean1e4) 800000000 &&
  intLtBool chshLocalBound1e4 (c.sMean1e4 - 3 * c.sigma1e4) &&
  intLtBool (tenthSigma * c.sigma1e4) (10 * (c.sMean1e4 - chshLocalBound1e4))

theorem checkChshViolation_sound {c : ChshSummary} {k : Int}
    (h : checkChshViolation c k = true) :
    0 < c.sigma1e4 ∧
    1000000 ≤ c.nTrials ∧
    chshLocalBound1e4 < c.sMean1e4 ∧
    c.sMean1e4 * c.sMean1e4 < 800000000 ∧
    chshLocalBound1e4 < c.sMean1e4 - 3 * c.sigma1e4 ∧
    k * c.sigma1e4 < 10 * (c.sMean1e4 - chshLocalBound1e4) := by
  have h12345 := bool_and_left h
  have h1234 := bool_and_left h12345
  have h123 := bool_and_left h1234
  have h12 := bool_and_left h123
  exact ⟨of_intLtBool (bool_and_left h12),
         Nat.le_of_ble_eq_true (bool_and_right h12),
         of_intLtBool (bool_and_right h123),
         of_intLtBool (bool_and_right h1234),
         of_intLtBool (bool_and_right h12345),
         of_intLtBool (bool_and_right h)⟩

structure ChshCountTable where
  n00 : Nat
  win00 : Nat
  n01 : Nat
  win01 : Nat
  n10 : Nat
  win10 : Nat
  n11 : Nat
  win11 : Nat

def ChshCountTable.totalTrials (t : ChshCountTable) : Nat :=
  t.n00 + t.n01 + t.n10 + t.n11

def ChshCountTable.totalWins (t : ChshCountTable) : Nat :=
  t.win00 + t.win01 + t.win10 + t.win11

def checkBalancedTableViolatesLhv (t : ChshCountTable) : Bool :=
  Nat.blt 0 t.n00 &&
  Nat.beq t.n00 t.n01 && Nat.beq t.n00 t.n10 && Nat.beq t.n00 t.n11 &&
  Nat.ble t.win00 t.n00 && Nat.ble t.win01 t.n01 &&
  Nat.ble t.win10 t.n10 && Nat.ble t.win11 t.n11 &&
  Nat.blt (3 * t.totalTrials) (4 * t.totalWins)

theorem checkBalancedTableViolatesLhv_sound {t : ChshCountTable}
    (h : checkBalancedTableViolatesLhv t = true) :
    3 * t.totalTrials < 4 * t.totalWins :=
  Nat.le_of_ble_eq_true (bool_and_right h)

def checkHoeffdingExponentGe (nTrials sLo1e4 minExponent : Nat) : Bool :=
  Nat.blt 20000 sLo1e4 &&
  let epsNum := sLo1e4 - 20000
  Nat.ble (minExponent * 80000 * 80000) (2 * nTrials * epsNum * epsNum)

theorem checkHoeffdingExponentGe_sound {nTrials sLo1e4 minExponent : Nat}
    (h : checkHoeffdingExponentGe nTrials sLo1e4 minExponent = true) :
    20000 < sLo1e4 ∧
    minExponent * 80000 * 80000 ≤ 2 * nTrials * (sLo1e4 - 20000) * (sLo1e4 - 20000) :=
  ⟨Nat.le_of_ble_eq_true (bool_and_left h), Nat.le_of_ble_eq_true (bool_and_right h)⟩

def storz2023Summary : ChshSummary := ⟨1, 1048576, 20747, 33⟩

def storz2023TableFromPublishedS : ChshCountTable where
  n00 := 262144
  win00 := 199056
  n01 := 262144
  win01 := 199056
  n10 := 262144
  win10 := 199056
  n11 := 262144
  win11 := 199055

def mutantLhvBoundarySummary : ChshSummary := ⟨901, 1048576, 20000, 33⟩
def mutantPopescuRohrlichSummary : ChshSummary := ⟨902, 1048576, 30000, 33⟩
def mutantSub5SigmaNoiseSummary : ChshSummary := ⟨903, 1048576, 20050, 33⟩

def mutantLhvCountTable : ChshCountTable where
  n00 := 262144
  win00 := 196608
  n01 := 262144
  win01 := 196608
  n10 := 262144
  win10 := 196608
  n11 := 262144
  win11 := 196608

theorem negControl_lhv_and_tsirelson_mutants_rejected :
    checkChshViolation mutantLhvBoundarySummary 226 = false ∧
    checkChshViolation mutantPopescuRohrlichSummary 226 = false ∧
    checkChshViolation mutantSub5SigmaNoiseSummary 50 = false ∧
    checkBalancedTableViolatesLhv mutantLhvCountTable = false ∧
    ¬ (chshLocalBound1e4 < mutantLhvBoundarySummary.sMean1e4) ∧
    ¬ (mutantPopescuRohrlichSummary.sMean1e4 * mutantPopescuRohrlichSummary.sMean1e4 < 800000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro h
    have hnn : Int.NonNeg (20000 - (20000 + 1)) := h
    cases hnn
  · intro h
    have hnn : Int.NonNeg (800000000 - (30000 * 30000 + 1)) := h
    cases hnn

theorem storz_superconducting_bell_certificate :
    storzEmpiricalTierCode = 3 ∧
    storzZeroBundledRawData = true ∧
    (∀ a0 a1 b0 b1 : Bool,
      -2 ≤ chshDeterministicS a0 a1 b0 b1 ∧ chshDeterministicS a0 a1 b0 b1 ≤ 2) ∧
    checkChshViolation storz2023Summary 226 = true ∧
    chshLocalBound1e4 < storz2023Summary.sMean1e4 ∧
    storz2023Summary.sMean1e4 * storz2023Summary.sMean1e4 < 800000000 ∧
    chshLocalBound1e4 < storz2023Summary.sMean1e4 - 3 * storz2023Summary.sigma1e4 ∧
    226 * storz2023Summary.sigma1e4 < 10 * (storz2023Summary.sMean1e4 - chshLocalBound1e4) ∧
    storz2023TableFromPublishedS.totalTrials = 1048576 ∧
    storz2023TableFromPublishedS.totalWins = 796223 ∧
    3 * storz2023TableFromPublishedS.totalTrials < 4 * storz2023TableFromPublishedS.totalWins ∧
    checkHoeffdingExponentGe 1048576 20648 137 = true ∧
    137 * 80000 * 80000 ≤ 2 * 1048576 * (20648 - 20000) * (20648 - 20000) ∧
    checkChshViolation mutantLhvBoundarySummary 226 = false ∧
    checkChshViolation mutantPopescuRohrlichSummary 226 = false ∧
    checkBalancedTableViolatesLhv mutantLhvCountTable = false :=
  ⟨rfl, rfl,
   chsh_deterministic_lhv_bound,
   rfl,
   (checkChshViolation_sound (c := storz2023Summary) (k := 226) rfl).2.2.1,
   (checkChshViolation_sound (c := storz2023Summary) (k := 226) rfl).2.2.2.1,
   (checkChshViolation_sound (c := storz2023Summary) (k := 226) rfl).2.2.2.2.1,
   (checkChshViolation_sound (c := storz2023Summary) (k := 226) rfl).2.2.2.2.2,
   rfl, rfl,
   checkBalancedTableViolatesLhv_sound (t := storz2023TableFromPublishedS) rfl,
   rfl,
   (checkHoeffdingExponentGe_sound (nTrials := 1048576) (sLo1e4 := 20648) (minExponent := 137) rfl).2,
   rfl, rfl, rfl⟩

assert_zero_axioms chsh_deterministic_lhv_bound
assert_zero_axioms tsirelson_rational_bracket
assert_zero_axioms checkChshViolation_sound
assert_zero_axioms checkBalancedTableViolatesLhv_sound
assert_zero_axioms checkHoeffdingExponentGe_sound
assert_zero_axioms negControl_lhv_and_tsirelson_mutants_rejected
assert_zero_axioms storz_superconducting_bell_certificate

end PhysProof.Validation.RawData.StorzSuperconductingBellCert
