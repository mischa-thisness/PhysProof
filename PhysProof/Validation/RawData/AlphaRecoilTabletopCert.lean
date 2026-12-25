import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Alpha-Recoil Tabletop E3 Cert — Pure CIC_0 Rb-87 vs Cs-133 tension bounds on four published 1/alpha values and errors. -/

namespace PhysProof.Validation.RawData.AlphaRecoilTabletopCert

open PhysProof.ZeroAxiomKit

def alphaEmpiricalTierCode : Nat := 3
def alphaCausalStatus : String := "RetrospectiveCanonical"
def alphaZeroBundledRawData : Bool := true
def alphaRb87Morel2020Doi : String := "10.1038/s41586-020-2964-7"
def alphaCs133Parker2018Doi : String := "10.1126/science.aap7706"
def alphaAeFan2023Doi : String := "10.1103/PhysRevLett.130.071801"
def alphaCodata2022Doi : String := "10.1103/RevModPhys.97.025002"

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

structure AlphaInvMeasurement where
  idCode : Nat
  val1e9 : Int
  sigma1e9 : Int

def exceedsTensionTenthSigma (a b : AlphaInvMeasurement) (tenthSigma : Int) : Bool :=
  let diff := a.val1e9 - b.val1e9
  let varSum := a.sigma1e9 * a.sigma1e9 + b.sigma1e9 * b.sigma1e9
  intLtBool 0 a.sigma1e9 &&
  intLtBool 0 b.sigma1e9 &&
  intLtBool 0 tenthSigma &&
  intLtBool (tenthSigma * tenthSigma * varSum) (100 * diff * diff)

theorem exceedsTensionTenthSigma_sound {a b : AlphaInvMeasurement} {k : Int}
    (h : exceedsTensionTenthSigma a b k = true) :
    0 < a.sigma1e9 ∧ 0 < b.sigma1e9 ∧
    k * k * (a.sigma1e9 * a.sigma1e9 + b.sigma1e9 * b.sigma1e9) <
      100 * (a.val1e9 - b.val1e9) * (a.val1e9 - b.val1e9) := by
  have h123 := bool_and_left h
  have h12 := bool_and_left h123
  exact ⟨of_intLtBool (bool_and_left h12),
         of_intLtBool (bool_and_right h12),
         of_intLtBool (bool_and_right h)⟩

def consistentWithinNSigma (a b : AlphaInvMeasurement) (nSigma : Int) : Bool :=
  let diff := a.val1e9 - b.val1e9
  let varSum := a.sigma1e9 * a.sigma1e9 + b.sigma1e9 * b.sigma1e9
  intLtBool 0 a.sigma1e9 &&
  intLtBool 0 b.sigma1e9 &&
  intLtBool 0 nSigma &&
  intLeBool (diff * diff) (nSigma * nSigma * varSum)

def globalThreeWayChi2Num (a b c : AlphaInvMeasurement) : Int :=
  let s1sq := a.sigma1e9 * a.sigma1e9
  let s2sq := b.sigma1e9 * b.sigma1e9
  let s3sq := c.sigma1e9 * c.sigma1e9
  let d12 := a.val1e9 - b.val1e9
  let d13 := a.val1e9 - c.val1e9
  let d23 := b.val1e9 - c.val1e9
  s3sq * d12 * d12 + s2sq * d13 * d13 + s1sq * d23 * d23

def globalThreeWayChi2Den (a b c : AlphaInvMeasurement) : Int :=
  let s1sq := a.sigma1e9 * a.sigma1e9
  let s2sq := b.sigma1e9 * b.sigma1e9
  let s3sq := c.sigma1e9 * c.sigma1e9
  s2sq * s3sq + s1sq * s3sq + s1sq * s2sq

def globalThreeWayChi2Exceeds (a b c : AlphaInvMeasurement) (chi2Min : Int) : Bool :=
  let num := globalThreeWayChi2Num a b c
  let den := globalThreeWayChi2Den a b c
  intLtBool 0 a.sigma1e9 && intLtBool 0 b.sigma1e9 && intLtBool 0 c.sigma1e9 &&
  intLtBool 0 den && intLtBool (chi2Min * den) num

theorem globalThreeWayChi2Exceeds_sound {a b c : AlphaInvMeasurement} {chi2Min : Int}
    (h : globalThreeWayChi2Exceeds a b c chi2Min = true) :
    0 < globalThreeWayChi2Den a b c ∧
    chi2Min * globalThreeWayChi2Den a b c < globalThreeWayChi2Num a b c :=
  ⟨of_intLtBool (bool_and_right (bool_and_left h)),
   of_intLtBool (bool_and_right h)⟩

def rb87Morel2020 : AlphaInvMeasurement := ⟨1, 137035999206, 11⟩
def cs133Parker2018 : AlphaInvMeasurement := ⟨2, 137035999046, 27⟩
def aeFan2023Qed : AlphaInvMeasurement := ⟨3, 137035999166, 15⟩
def codata2022World : AlphaInvMeasurement := ⟨4, 137035999177, 21⟩

def mutantZeroTensionRb87 : AlphaInvMeasurement := ⟨901, 137035999166, 11⟩
def mutantZeroTensionCs133 : AlphaInvMeasurement := ⟨902, 137035999166, 27⟩
def mutantInflatedSigmaRb87 : AlphaInvMeasurement := ⟨903, 137035999206, 110⟩
def mutantInflatedSigmaCs133 : AlphaInvMeasurement := ⟨904, 137035999046, 270⟩

def checkFourWayAlphaTension (rb cs ae codata : AlphaInvMeasurement) : Bool :=
  exceedsTensionTenthSigma rb cs 54 &&
  exceedsTensionTenthSigma cs ae 38 &&
  exceedsTensionTenthSigma rb ae 21 &&
  intLtBool cs.val1e9 ae.val1e9 &&
  intLtBool ae.val1e9 rb.val1e9 &&
  consistentWithinNSigma ae codata 1 &&
  globalThreeWayChi2Exceeds rb cs ae 31

theorem negControl_zero_tension_rejected :
    checkFourWayAlphaTension mutantZeroTensionRb87 mutantZeroTensionCs133 aeFan2023Qed codata2022World = false ∧
    exceedsTensionTenthSigma mutantZeroTensionRb87 mutantZeroTensionCs133 54 = false ∧
    globalThreeWayChi2Num mutantZeroTensionRb87 mutantZeroTensionCs133 aeFan2023Qed = 0 :=
  ⟨rfl, rfl, rfl⟩

theorem negControl_inflated_sigma_rejected :
    checkFourWayAlphaTension mutantInflatedSigmaRb87 mutantInflatedSigmaCs133 aeFan2023Qed codata2022World = false ∧
    exceedsTensionTenthSigma mutantInflatedSigmaRb87 mutantInflatedSigmaCs133 54 = false :=
  ⟨rfl, rfl⟩

theorem alpha_recoil_tabletop_certificate :
    alphaEmpiricalTierCode = 3 ∧
    alphaZeroBundledRawData = true ∧
    checkFourWayAlphaTension rb87Morel2020 cs133Parker2018 aeFan2023Qed codata2022World = true ∧
    54 * 54 * (rb87Morel2020.sigma1e9 * rb87Morel2020.sigma1e9 +
      cs133Parker2018.sigma1e9 * cs133Parker2018.sigma1e9) <
      100 * (rb87Morel2020.val1e9 - cs133Parker2018.val1e9) *
        (rb87Morel2020.val1e9 - cs133Parker2018.val1e9) ∧
    38 * 38 * (cs133Parker2018.sigma1e9 * cs133Parker2018.sigma1e9 +
      aeFan2023Qed.sigma1e9 * aeFan2023Qed.sigma1e9) <
      100 * (cs133Parker2018.val1e9 - aeFan2023Qed.val1e9) *
        (cs133Parker2018.val1e9 - aeFan2023Qed.val1e9) ∧
    21 * 21 * (rb87Morel2020.sigma1e9 * rb87Morel2020.sigma1e9 +
      aeFan2023Qed.sigma1e9 * aeFan2023Qed.sigma1e9) <
      100 * (rb87Morel2020.val1e9 - aeFan2023Qed.val1e9) *
        (rb87Morel2020.val1e9 - aeFan2023Qed.val1e9) ∧
    31 * globalThreeWayChi2Den rb87Morel2020 cs133Parker2018 aeFan2023Qed <
      globalThreeWayChi2Num rb87Morel2020 cs133Parker2018 aeFan2023Qed ∧
    checkFourWayAlphaTension mutantZeroTensionRb87 mutantZeroTensionCs133 aeFan2023Qed codata2022World = false ∧
    checkFourWayAlphaTension mutantInflatedSigmaRb87 mutantInflatedSigmaCs133 aeFan2023Qed codata2022World = false :=
  ⟨rfl, rfl, rfl,
   (exceedsTensionTenthSigma_sound (a := rb87Morel2020) (b := cs133Parker2018) (k := 54) rfl).2.2,
   (exceedsTensionTenthSigma_sound (a := cs133Parker2018) (b := aeFan2023Qed) (k := 38) rfl).2.2,
   (exceedsTensionTenthSigma_sound (a := rb87Morel2020) (b := aeFan2023Qed) (k := 21) rfl).2.2,
   (globalThreeWayChi2Exceeds_sound (a := rb87Morel2020) (b := cs133Parker2018) (c := aeFan2023Qed) (chi2Min := 31) rfl).2,
   rfl, rfl⟩

assert_zero_axioms exceedsTensionTenthSigma_sound
assert_zero_axioms globalThreeWayChi2Exceeds_sound
assert_zero_axioms negControl_zero_tension_rejected
assert_zero_axioms negControl_inflated_sigma_rejected
assert_zero_axioms alpha_recoil_tabletop_certificate

end PhysProof.Validation.RawData.AlphaRecoilTabletopCert
