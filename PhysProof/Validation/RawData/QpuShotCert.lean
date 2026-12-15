import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! QPU Shot E3.5 Cert — Init-only O(1) rational dual-SDP and 6-archive C5 witness. -/

namespace PhysProof.Validation.RawData.QpuShotCert

open PhysProof.ZeroAxiomKit

inductive NoiseModelScope where
  | effectiveSingleQubitPauli
  | fullProcessTomography
deriving DecidableEq, Repr

def c5EmpiricalTierCode : Nat := 5
def c5CausalStatus : String := "RetrospectiveCanonical"
def c5TrustTier : String := "class_c_empirical_unverified_by_kernel"
def c5SpdxPolicy : String := "CC-BY-4.0 runtime-only (/tmp evicted); 0 B raw data in PhysProof/R2"
def c5NoiseModelScopeKind : NoiseModelScope := NoiseModelScope.effectiveSingleQubitPauli
def c5NoiseModelScope : String :=
  "Effective 1-qubit Pauli-noise model Phi_p (p_err = 1 - F_arm_a), not full process tomography"
def c5ZeroBundledRawData : Bool := true

structure QpuArchiveSummary where
  zenodoId : Nat
  doi : String
  sha256 : String
  sha256Nat : Nat
  sizeBytes : Nat
  empiricallyParsed : Bool
  nShots : Nat
  hoeffdingEpsNum : Nat
  hoeffdingEpsDen : Nat

def zenodo14641262QuEra : QpuArchiveSummary where
  zenodoId := 14641262
  doi := "10.5281/zenodo.14641262"
  sha256 := "2dfd0939880d54726879b1b57574c5e5a78c858e83bc8d21faf4262c8302854d"
  sha256Nat := 0x2dfd0939880d54726879b1b57574c5e5a78c858e83bc8d21faf4262c8302854d
  sizeBytes := 714911
  empiricallyParsed := true
  nShots := 1000
  hoeffdingEpsNum := 70369
  hoeffdingEpsDen := 1000000

def zenodo17817109TrappedIon : QpuArchiveSummary where
  zenodoId := 17817109
  doi := "10.5281/zenodo.17817109"
  sha256 := "e0b35369617bc4ecf1881d92a677f6157404033d7d617a2cb959b0b770d9ffa3"
  sha256Nat := 0xe0b35369617bc4ecf1881d92a677f6157404033d7d617a2cb959b0b770d9ffa3
  sizeBytes := 111888154
  empiricallyParsed := true
  nShots := 6400
  hoeffdingEpsNum := 27816
  hoeffdingEpsDen := 1000000

def zenodo20768087IbmHeron : QpuArchiveSummary where
  zenodoId := 20768087
  doi := "10.5281/zenodo.20768087"
  sha256 := "61ce8e64d45efb1bb4fd8bd883a6bd9232fb0f3d577a3be6bb945e6fb422dfbe"
  sha256Nat := 0x61ce8e64d45efb1bb4fd8bd883a6bd9232fb0f3d577a3be6bb945e6fb422dfbe
  sizeBytes := 9021652
  empiricallyParsed := true
  nShots := 164864
  hoeffdingEpsNum := 5480
  hoeffdingEpsDen := 1000000

def zenodo23339851IbmGeoPump : QpuArchiveSummary where
  zenodoId := 23339851
  doi := "10.5281/zenodo.23339851"
  sha256 := "e4ff6c88f2f3acd928d272639be6e8ad13cdaf3ee543eb028b5196084b6eab08"
  sha256Nat := 0xe4ff6c88f2f3acd928d272639be6e8ad13cdaf3ee543eb028b5196084b6eab08
  sizeBytes := 5553775
  empiricallyParsed := true
  nShots := 18000
  hoeffdingEpsNum := 16586
  hoeffdingEpsDen := 1000000

def zenodo23683180Shadows : QpuArchiveSummary where
  zenodoId := 23683180
  doi := "10.5281/zenodo.23683180"
  sha256 := "d98bf24dad2765aa6944d4a999d5a54aa3959660dde1a24173a0a16779b6e51e"
  sha256Nat := 0xd98bf24dad2765aa6944d4a999d5a54aa3959660dde1a24173a0a16779b6e51e
  sizeBytes := 1046666657
  empiricallyParsed := false
  nShots := 0
  hoeffdingEpsNum := 0
  hoeffdingEpsDen := 1000000

def zenodo24031814Osiris : QpuArchiveSummary where
  zenodoId := 24031814
  doi := "10.5281/zenodo.24031814"
  sha256 := "320115b06dff708c415a62a14a8c7883e1fc7868f9aba428c1af837033730978"
  sha256Nat := 0x320115b06dff708c415a62a14a8c7883e1fc7868f9aba428c1af837033730978
  sizeBytes := 285606
  empiricallyParsed := true
  nShots := 18432
  hoeffdingEpsNum := 24586
  hoeffdingEpsDen := 1000000

def c5VerifiedArchives : List QpuArchiveSummary :=
  [ zenodo14641262QuEra,
    zenodo17817109TrappedIon,
    zenodo20768087IbmHeron,
    zenodo23339851IbmGeoPump,
    zenodo23683180Shadows,
    zenodo24031814Osiris ]

def c5BlockedZenodoIds : List Nat :=
  [11399276, 23298119]

def sha256UpperBound : Nat :=
  0x10000000000000000000000000000000000000000000000000000000000000000

def natListNotContains (xs : List Nat) (v : Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest => if Nat.beq x v then false else natListNotContains rest v

def checkArchiveHonest (a : QpuArchiveSummary) : Bool :=
  Nat.blt 0 a.sha256Nat &&
  Nat.blt a.sha256Nat sha256UpperBound &&
  Nat.blt 0 a.sizeBytes &&
  Nat.blt 0 a.hoeffdingEpsDen &&
  natListNotContains c5BlockedZenodoIds a.zenodoId &&
  (if a.empiricallyParsed then
    Nat.blt 0 a.nShots && Nat.blt 0 a.hoeffdingEpsNum
  else
    Nat.beq a.nShots 0 && Nat.beq a.hoeffdingEpsNum 0)

def checkEmpiricalArchiveValid (a : QpuArchiveSummary) : Bool :=
  a.empiricallyParsed && Nat.blt 0 a.nShots && Nat.blt 0 a.hoeffdingEpsNum

def countEmpiricalParsed : List QpuArchiveSummary → Nat
  | [] => 0
  | a :: rest => (if a.empiricallyParsed then 1 else 0) + countEmpiricalParsed rest

def c5ArchiveListClean : List QpuArchiveSummary → Bool
  | [] => true
  | a :: rest => checkArchiveHonest a && c5ArchiveListClean rest

def c5ArchivesClean : Bool :=
  c5ArchiveListClean c5VerifiedArchives

def intLeBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLtBool (a b : Int) : Bool :=
  intLeBool (a + 1) b

private theorem of_intLeBool {a b : Int} (h : intLeBool a b = true) : a ≤ b := by
  unfold intLeBool at h
  cases hd : b - a with
  | ofNat k =>
    change Int.NonNeg (b - a)
    rw [hd]
    exact Int.NonNeg.mk k
  | negSucc k => rw [hd] at h; cases h

def dephasingBlockDet (pNum zNum : Int) : Int :=
  zNum * zNum - (zNum - 2 * pNum) * (zNum - 2 * pNum)

private theorem int_add_sub_cancel (a b : Int) : a + b - b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_neg_cancel, int_add_zero]

private theorem int_sub_zero (a : Int) : a - 0 = a := by
  rw [int_sub_eq_add_neg]
  exact int_add_zero a

private theorem int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

private theorem int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

private theorem int_sub_sub (a b c : Int) : a - b - c = a - (b + c) := by
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc]

private theorem int_add_right_cancel {a b c : Int} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (fun x => x - c) h
  rw [int_add_sub_cancel, int_add_sub_cancel] at h1
  exact h1

theorem dephasingBlockDet_eq_four_mul (pNum zNum : Int) :
    dephasingBlockDet pNum zNum = 4 * pNum * (zNum - pNum) := by
  apply int_add_right_cancel (c := (zNum - 2 * pNum) * (zNum - 2 * pNum))
  unfold dephasingBlockDet
  rw [int_sub_add_cancel]
  have h1 : 4 * pNum * (zNum - pNum) = 4 * (pNum * zNum) - 4 * (pNum * pNum) := by
    rw [int_mul_sub, int_mul_assoc, int_mul_assoc]
  have h2 : (zNum - 2 * pNum) * (zNum - 2 * pNum) =
      zNum * zNum - 4 * (pNum * zNum) + 4 * (pNum * pNum) := by
    rw [int_sub_mul, int_mul_sub, int_mul_sub]
    have ha : zNum * (2 * pNum) = 2 * (pNum * zNum) := by
      rw [int_mul_comm zNum (2 * pNum), int_mul_assoc]
    have hb : 2 * pNum * zNum = 2 * (pNum * zNum) := int_mul_assoc 2 pNum zNum
    have hc : 2 * pNum * (2 * pNum) = 4 * (pNum * pNum) := by
      rw [int_mul_assoc 2 pNum (2 * pNum), ← int_mul_assoc pNum 2 pNum,
          int_mul_comm pNum 2, int_mul_assoc 2 pNum pNum, ← int_mul_assoc 2 2 (pNum * pNum)]
      rfl
    have h4 : 2 * (pNum * zNum) + 2 * (pNum * zNum) = 4 * (pNum * zNum) := by
      rw [← int_add_mul]
      rfl
    rw [ha, hb, hc, int_sub_sub, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_neg_add, int_neg_add, int_neg_neg,
        ← int_add_assoc (-(2 * (pNum * zNum))),
        ← int_neg_add, h4, ← int_add_assoc, ← int_sub_eq_add_neg]
  rw [h1, h2]
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc (4 * (pNum * zNum)),
      int_add_comm (-(4 * (pNum * pNum))), int_add_assoc (zNum * zNum + -(4 * (pNum * zNum))),
      int_add_comm (4 * (pNum * pNum)), int_neg_add_cancel, int_add_zero,
      ← int_add_assoc, int_add_comm (4 * (pNum * zNum)) (zNum * zNum),
      int_add_assoc, int_add_neg_cancel, int_add_zero]

def checkDephasingDualSDP (pNum zNum den : Int) : Bool :=
  intLtBool 0 den &&
  intLeBool 0 pNum &&
  intLeBool pNum den &&
  intLeBool 0 zNum &&
  intLeBool 0 (dephasingBlockDet pNum zNum)

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

theorem checkDephasingDualSDP_sound {pNum zNum den : Int}
    (h : checkDephasingDualSDP pNum zNum den = true) (hp : 0 < pNum) :
    0 < den ∧ pNum ≤ zNum ∧ 2 * pNum ≤ 2 * zNum := by
  have hden : 0 < den :=
    of_intLeBool (bool_and_left (bool_and_left (bool_and_left (bool_and_left h))))
  have hdet_nn : 0 ≤ dephasingBlockDet pNum zNum :=
    of_intLeBool (bool_and_right h)
  rw [dephasingBlockDet_eq_four_mul] at hdet_nn
  have hle : pNum ≤ zNum := by
    cases hd : zNum - pNum with
    | ofNat k =>
      change Int.NonNeg (zNum - pNum)
      rw [hd]
      exact Int.NonNeg.mk k
    | negSucc k =>
      cases hpv : pNum with
      | ofNat m =>
        cases m with
        | zero =>
          rw [hpv] at hp
          exact False.elim (by cases hp)
        | succ m' =>
          rw [hd, hpv] at hdet_nn
          change Int.NonNeg (Int.ofNat (4 * (m' + 1)) * Int.negSucc k - 0) at hdet_nn
          rw [int_sub_zero] at hdet_nn
          have hmul : Int.ofNat (4 * (m' + 1)) * Int.negSucc k =
              Int.negSucc (4 * (m' + 1) * (k + 1) - 1) := by
            change Int.negOfNat (4 * (m' + 1) * Nat.succ k) = _
            have hpos : 4 * (m' + 1) * Nat.succ k = (4 * (m' + 1) * (k + 1) - 1) + 1 :=
              (nat_sub_add_cancel
                (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 3) (Nat.succ_pos m'))
                  (Nat.succ_pos k))).symm
            rw [hpos]
            rfl
          rw [hmul] at hdet_nn
          cases hdet_nn
      | negSucc m =>
        rw [hpv] at hp
        exact False.elim (by cases hp)
  have h2 : 2 * pNum ≤ 2 * zNum := by
    have hnn : Int.NonNeg (zNum - pNum) := hle
    cases hd : zNum - pNum with
    | ofNat k =>
      have hsub : 2 * zNum - 2 * pNum = Int.ofNat (2 * k) := by
        rw [← int_mul_sub, hd]
        rfl
      change Int.NonNeg (2 * zNum - 2 * pNum)
      rw [hsub]
      exact Int.NonNeg.mk (2 * k)
    | negSucc k =>
      rw [hd] at hnn
      cases hnn
  exact ⟨hden, hle, h2⟩

def lnTwoDivDeltaUpper1e4 : Nat := 99035

def checkThreeBasisHoeffdingSlack (epsNum epsDen shotsPerBasis : Nat) : Bool :=
  Nat.blt 0 shotsPerBasis &&
  Nat.blt 0 epsDen &&
  Nat.ble (3 * epsDen * epsDen * lnTwoDivDeltaUpper1e4)
    (8 * shotsPerBasis * epsNum * epsNum * 10000)

theorem checkThreeBasisHoeffdingSlack_sound {epsNum epsDen shotsPerBasis : Nat}
    (h : checkThreeBasisHoeffdingSlack epsNum epsDen shotsPerBasis = true) :
    0 < shotsPerBasis ∧ 0 < epsDen ∧
    3 * epsDen * epsDen * lnTwoDivDeltaUpper1e4 ≤
      8 * shotsPerBasis * epsNum * epsNum * 10000 :=
  ⟨Nat.le_of_ble_eq_true (bool_and_left (bool_and_left h)),
   Nat.le_of_ble_eq_true (bool_and_right (bool_and_left h)),
   Nat.le_of_ble_eq_true (bool_and_right h)⟩

def listHeadNat : List Nat → Nat
  | [] => 0
  | x :: _ => x

def listLastNat : List Nat → Nat
  | [] => 0
  | x :: xs =>
    match xs with
    | [] => x
    | y :: ys => listLastNat (y :: ys)

def osirisArmACircuits : Nat := 9
def osirisArmAShotsPerCircuit : Nat := 2048
def osirisArmAShotsPerBasis : Nat := 6144
def osirisHp002UniqueJobShots : Nat := 73728
def osirisUniqueTotalShots : Nat := 156672
def osirisPErrNum : Int := 806
def osirisZDiagNum : Int := 1052
def osirisDen : Int := 10000
def osirisBadZDiagNum : Int := 805

def heronSyndromeBits : Nat := 31051776
def heronSyndromeOnes : Nat := 6032412

def trappedIonCorrByDist : List Nat :=
  [860938, 311563, 305000, 321719, 286250, 312812, 284687, 265937]

def queraPerfectLoads : Nat := 946
def queraTotalShots : Nat := 1000
def queraUnmaskedMeanE6 : Nat := 781400
def queraMaskedMeanE6 : Nat := 780147

theorem c5_qpu_dual_sdp_e35_certificate :
    c5EmpiricalTierCode = 5 ∧
    c5ZeroBundledRawData = true ∧
    (c5NoiseModelScopeKind = NoiseModelScope.effectiveSingleQubitPauli ∧
      c5NoiseModelScopeKind ≠ NoiseModelScope.fullProcessTomography) ∧
    c5VerifiedArchives.length = 6 ∧
    countEmpiricalParsed c5VerifiedArchives = 5 ∧
    c5ArchivesClean = true ∧
    checkEmpiricalArchiveValid zenodo23683180Shadows = false ∧
    (osirisArmACircuits * osirisArmAShotsPerCircuit = zenodo24031814Osiris.nShots ∧
      3 * osirisArmAShotsPerBasis = zenodo24031814Osiris.nShots ∧
      zenodo24031814Osiris.nShots * 4 = osirisHp002UniqueJobShots) ∧
    checkDephasingDualSDP osirisPErrNum osirisZDiagNum osirisDen = true ∧
    (0 < osirisDen ∧ osirisPErrNum ≤ osirisZDiagNum ∧
      2 * osirisPErrNum ≤ 2 * osirisZDiagNum) ∧
    (403 * osirisDen = 2500 * (2 * osirisPErrNum) ∧
      263 * osirisDen = 1250 * (2 * osirisZDiagNum) ∧
      123 * osirisDen = 5000 * (osirisZDiagNum - osirisPErrNum)) ∧
    checkThreeBasisHoeffdingSlack 123 5000 osirisArmAShotsPerBasis = true ∧
    (3 * 5000 * 5000 * lnTwoDivDeltaUpper1e4 ≤
      8 * osirisArmAShotsPerBasis * 123 * 123 * 10000) ∧
    checkThreeBasisHoeffdingSlack 28 10000 osirisArmAShotsPerBasis = false ∧
    checkThreeBasisHoeffdingSlack 0 10000 osirisArmAShotsPerBasis = false ∧
    (0 < heronSyndromeBits ∧ heronSyndromeOnes < heronSyndromeBits) ∧
    (queraUnmaskedMeanE6 - queraMaskedMeanE6 = 1253 ∧
      queraPerfectLoads < queraTotalShots) ∧
    (listHeadNat trappedIonCorrByDist = 860938 ∧
      listLastNat trappedIonCorrByDist = 265937 ∧
      listLastNat trappedIonCorrByDist < listHeadNat trappedIonCorrByDist) ∧
    checkDephasingDualSDP osirisPErrNum osirisBadZDiagNum osirisDen = false ∧
    dephasingBlockDet osirisPErrNum osirisBadZDiagNum = -3224 :=
  ⟨rfl, rfl,
   ⟨rfl, by intro h; cases h⟩,
   rfl, rfl, rfl, rfl,
   ⟨rfl, rfl, rfl⟩,
   rfl,
   checkDephasingDualSDP_sound (den := osirisDen) rfl (Int.NonNeg.mk 805),
   ⟨rfl, rfl, rfl⟩,
   rfl,
   (checkThreeBasisHoeffdingSlack_sound rfl).2.2,
   rfl, rfl,
   ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩,
   ⟨rfl, Nat.le_of_ble_eq_true rfl⟩,
   ⟨rfl, rfl, Nat.le_of_ble_eq_true rfl⟩,
   rfl, rfl⟩

assert_zero_axioms dephasingBlockDet_eq_four_mul
assert_zero_axioms checkDephasingDualSDP_sound
assert_zero_axioms checkThreeBasisHoeffdingSlack_sound
assert_zero_axioms c5_qpu_dual_sdp_e35_certificate

end PhysProof.Validation.RawData.QpuShotCert
