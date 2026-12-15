import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Cosmology C4 LDL^T Cert — Init-only E3.5 BAO/SNe/CMB rational ellipsoid and ablation checks. -/

namespace PhysProof.Validation.RawData.CosmologyLDLCert

open PhysProof.ZeroAxiomKit

def c4EmpiricalTierCode : Nat := 5
def c4CausalStatus : String := "RetrospectiveCanonical"
def c4DesiDr3CausalStatus : String := "ProspectivePreCommitted"
def c4DesiDr3PreRegUtc : String := "2026-12-14T12:44:41Z"
def c4Sku : String := "cpu-highram"
def c4Fp64Hardware : String := "x86_64_native_ieee754_float64"
def c4GpuFallbackReason : String := "colab_a100_h100_http_503_service_unavailable"
def c4ZeroBundledRawData : Bool := true

def sha256Bound : Nat := 2 ^ 256

def isValidSha256 (h : Nat) : Bool :=
  Nat.blt 0 h && Nat.blt h sha256Bound

def c4CandlDataSha256 : Nat :=
  0xaecd6dfb6445489489fe5a4c015bbc86ba51cc2d4107d6c93d3c0a52599e5da8

def c4Union3Sha256 : Nat :=
  0x99de016dcd027a6cbf4d9b3ceac874ae953984ad5a308f398538728e794a6fa5

def c4DesiDr3ManifestSha256 : Nat :=
  0xd76be090477878eebb772d8b494d9ea60938fe48db8879971c31326fd217a8d1

structure QPair where
  num : Int
  den : Nat
  deriving DecidableEq

def qValid (x : QPair) : Bool :=
  Nat.blt 0 x.den

def intLtBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat n =>
    match n with
    | 0 => false
    | Nat.succ _ => true
  | Int.negSucc _ => false

def intLeBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intEqBool (a b : Int) : Bool :=
  intLeBool a b && intLeBool b a

def qPos (x : QPair) : Bool :=
  qValid x && intLtBool 0 x.num

def qEq (a b : QPair) : Bool :=
  qValid a && qValid b &&
    intEqBool (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)

def qLt (a b : QPair) : Bool :=
  qValid a && qValid b &&
    intLtBool (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)

def qAdd (a b : QPair) : QPair :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩

def qSub (a b : QPair) : QPair :=
  ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩

def qMul (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den⟩

structure Sym2Q where
  c00 : QPair
  c01 : QPair
  c11 : QPair

structure LDL2Witness where
  d0 : QPair
  d1 : QPair
  l10 : QPair

structure Vec2Q where
  v0 : QPair
  v1 : QPair

def evalEllipsoidD2 (w : LDL2Witness) (dx : Vec2Q) : QPair :=
  if qPos w.d0 && qPos w.d1 && qValid w.l10 && qValid dx.v0 && qValid dx.v1 then
    let y0 := dx.v0
    let y1 := qSub dx.v1 (qMul w.l10 y0)
    let num : Int :=
      y0.num * y0.num * Int.ofNat (y1.den * y1.den) * Int.ofNat w.d0.den * w.d1.num +
      y1.num * y1.num * Int.ofNat (y0.den * y0.den) * Int.ofNat w.d1.den * w.d0.num
    let den : Nat :=
      y0.den * y0.den * y1.den * y1.den * w.d0.num.natAbs * w.d1.num.natAbs
    ⟨num, den⟩
  else
    ⟨0, 0⟩

def checkLDL2Fact (C : Sym2Q) (w : LDL2Witness) : Bool :=
  qPos w.d0 && qPos w.d1 && qValid w.l10 &&
  qEq C.c00 w.d0 &&
  qEq C.c01 (qMul w.l10 w.d0) &&
  qEq C.c11 (qAdd (qMul (qMul w.l10 w.l10) w.d0) w.d1)

def checkForwardSub (w : LDL2Witness) (dx y : Vec2Q) : Bool :=
  qValid w.l10 && qValid dx.v0 && qValid dx.v1 && qValid y.v0 && qValid y.v1 &&
  qEq y.v0 dx.v0 &&
  qEq (qAdd (qMul w.l10 y.v0) y.v1) dx.v1

def checkMahalanobisSq (w : LDL2Witness) (y : Vec2Q) (d2 : QPair) : Bool :=
  let lhsNum : Int :=
    y.v0.num * y.v0.num * Int.ofNat (y.v1.den * y.v1.den) *
      Int.ofNat w.d0.den * w.d1.num +
    y.v1.num * y.v1.num * Int.ofNat (y.v0.den * y.v0.den) *
      Int.ofNat w.d1.den * w.d0.num
  let lhsDen : Int :=
    Int.ofNat (y.v0.den * y.v0.den * y.v1.den * y.v1.den) * w.d0.num * w.d1.num
  qPos w.d0 && qPos w.d1 && qValid y.v0 && qValid y.v1 && qValid d2 &&
    intEqBool (lhsNum * Int.ofNat d2.den) (d2.num * lhsDen)

def checkFullEllipsoid
    (C : Sym2Q) (w : LDL2Witness) (dx y : Vec2Q) (d2 : QPair) : Bool :=
  checkLDL2Fact C w && checkForwardSub w dx y && checkMahalanobisSq w y d2

private theorem int_add_sub_cancel (a b : Int) : a + b - b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_neg_cancel, int_add_zero]

theorem int_ldlt_det_identity (d0 d1 l : Int) :
    d0 * (l * l * d0 + d1) - (l * d0) * (l * d0) = d0 * d1 := by
  have h1 : d0 * (l * l * d0 + d1) = d0 * (l * l * d0) + d0 * d1 :=
    int_mul_add d0 (l * l * d0) d1
  have h2 : d0 * (l * l * d0) = (l * d0) * (l * d0) := by
    calc
      d0 * (l * l * d0) = d0 * (l * (l * d0)) := by rw [int_mul_assoc]
      _ = d0 * l * (l * d0) := by rw [int_mul_assoc]
      _ = l * d0 * (l * d0) := by rw [int_mul_comm d0 l]
  rw [h1, h2, int_add_comm ((l * d0) * (l * d0)) (d0 * d1), int_add_sub_cancel]

private theorem int_mul_nonneg {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a * b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n =>
      exact Int.NonNeg.mk (m * n)

private theorem int_add_nonneg {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a + b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n =>
      exact Int.NonNeg.mk (m + n)

theorem int_sq_nonneg (x : Int) : Int.NonNeg (x * x) := by
  cases x with
  | ofNat n =>
    exact Int.NonNeg.mk (n * n)
  | negSucc n =>
    exact Int.NonNeg.mk ((n + 1) * (n + 1))

theorem int_mahalanobis_num_nonneg (y0 y1 d0 d1 : Int)
    (hd0 : Int.NonNeg d0) (hd1 : Int.NonNeg d1) :
    Int.NonNeg (y0 * y0 * d1 + y1 * y1 * d0) :=
  int_add_nonneg
    (int_mul_nonneg (int_sq_nonneg y0) hd1)
    (int_mul_nonneg (int_sq_nonneg y1) hd0)

def checkLyaBaoOrder (dm1e4 dh1e4 : Nat) : Bool :=
  Nat.blt 0 dh1e4 && Nat.blt (3 * dh1e4) dm1e4

def c4DesiDr2LyaDM1e4 : Nat := 389889
def c4DesiDr2LyaDH1e4 : Nat := 86315

structure PriorSweep where
  dlnBNarrow1e5 : Int
  dlnBNom1e5 : Int
  dlnBWide1e5 : Int
  dGNarrow1e4 : Nat
  dGNom1e4 : Nat
  dGWide1e4 : Nat

def isPriorRobustPositive (s : PriorSweep) : Bool :=
  intLtBool 0 s.dlnBNarrow1e5 &&
  intLtBool 0 s.dlnBNom1e5 &&
  intLtBool 0 s.dlnBWide1e5 &&
  Nat.blt 0 s.dGNarrow1e4 &&
  Nat.blt 0 s.dGNom1e4 &&
  Nat.blt 0 s.dGWide1e4

def hasPriorSignReversal (s : PriorSweep) : Bool :=
  intLtBool 0 s.dlnBNarrow1e5 &&
  (intLtBool s.dlnBNom1e5 0 || intLtBool s.dlnBWide1e5 0)

private theorem intLtBool_asym (a : Int)
    (h1 : intLtBool 0 a = true) (h2 : intLtBool a 0 = true) : False := by
  unfold intLtBool at h1 h2
  cases a with
  | ofNat n =>
    cases n with
    | zero => cases h1
    | succ k => cases h2
  | negSucc k => cases h1

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => cases h

theorem priorRobust_and_reversal_disjoint (s : PriorSweep)
    (hRob : isPriorRobustPositive s = true)
    (hRev : hasPriorSignReversal s = true) : False := by
  unfold isPriorRobustPositive at hRob
  unfold hasPriorSignReversal at hRev
  have hNom : intLtBool 0 s.dlnBNom1e5 = true :=
    bool_and_right (bool_and_left (bool_and_left (bool_and_left (bool_and_left hRob))))
  have hW : intLtBool 0 s.dlnBWide1e5 = true :=
    bool_and_right (bool_and_left (bool_and_left (bool_and_left hRob)))
  have hOr : (intLtBool s.dlnBNom1e5 0 || intLtBool s.dlnBWide1e5 0) = true :=
    bool_and_right hRev
  cases hNomNeg : intLtBool s.dlnBNom1e5 0 with
  | true => exact intLtBool_asym s.dlnBNom1e5 hNom hNomNeg
  | false =>
    rw [hNomNeg] at hOr
    exact intLtBool_asym s.dlnBWide1e5 hW hOr

def chi2TwoDof95Q : QPair := ⟨59915, 10000⟩
def chi2TwoDof2SigmaQ : QPair := ⟨61801, 10000⟩
def chi2TwoDof3SigmaQ : QPair := ⟨11829, 1000⟩

def union3Cov : Sym2Q :=
  ⟨⟨8719, 1000000⟩, ⟨-5669, 200000⟩, ⟨106323, 1000000⟩⟩
def union3LDL : LDL2Witness :=
  ⟨⟨8719, 1000000⟩, ⟨30897803, 2179750000⟩, ⟨-28345, 8719⟩⟩
def union3Dx : Vec2Q := ⟨⟨681, 2000⟩, ⟨-2777, 2500⟩⟩
def union3Y : Vec2Q := ⟨⟨681, 2000⟩, ⟨-335927, 87190000⟩⟩
def union3D2 : QPair := ⟨164357431891, 12359121200⟩
def union3Sweep : PriorSweep := ⟨399937, 257572, 8678, 40154, 47966, 46450⟩

def pantheonCov : Sym2Q :=
  ⟨⟨601, 200000⟩, ⟨-5267, 500000⟩, ⟨2401, 50000⟩⟩
def pantheonLDL : LDL2Witness :=
  ⟨⟨601, 200000⟩, ⟨1041717, 93906250⟩, ⟨-10534, 3005⟩⟩
def pantheonDx : Vec2Q := ⟨⟨789, 5000⟩, ⟨-73, 125⟩⟩
def pantheonY : Vec2Q := ⟨⟨789, 5000⟩, ⟨-231637, 7512500⟩⟩
def pantheonD2 : QPair := ⟨348857329, 41668680⟩
def pantheonSweep : PriorSweep := ⟨25927, -202867, -424647, 48039, 49201, 50851⟩

def dovekieCov : Sym2Q :=
  ⟨⟨3467, 1000000⟩, ⟨-13111, 1000000⟩, ⟨12113, 200000⟩⟩
def dovekieLDL : LDL2Witness :=
  ⟨⟨3467, 1000000⟩, ⟨19040267, 1733500000⟩, ⟨-13111, 3467⟩⟩
def dovekieDx : Vec2Q := ⟨⟨391, 2000⟩, ⟨-7243, 10000⟩⟩
def dovekieY : Vec2Q := ⟨⟨391, 2000⟩, ⟨130131, 8667500⟩⟩
def dovekieD2 : QPair := ⟨21029088289, 1904026700⟩
def dovekieSweep : PriorSweep := ⟨199066, -36776, -237872, 49010, 56950, 49802⟩

def desy5Cov : Sym2Q :=
  ⟨⟨3267, 1000000⟩, ⟨-6097, 500000⟩, ⟨877, 15625⟩⟩
def desy5LDL : LDL2Witness :=
  ⟨⟨3267, 1000000⟩, ⟨1733827, 163350000⟩, ⟨-12194, 3267⟩⟩
def desy5Dx : Vec2Q := ⟨⟨493, 2000⟩, ⟨-1689, 2000⟩⟩
def desy5Y : Vec2Q := ⟨⟨493, 2000⟩, ⟨493679, 6534000⟩⟩
def desy5D2 : QPair := ⟨2654367103, 138706160⟩
def desy5Sweep : PriorSweep := ⟨494153, 346473, 93937, 47971, 49690, 48408⟩

def desy5NssShiftNeg036D2 : QPair := ⟨12373129497, 2768379500⟩
def desy5NssShiftNeg036DlnB1e5 : Int := -410593
def desy5NssShiftNeg040D2 : QPair := ⟨2738921863, 793106850⟩
def desy5NssShiftNeg040DlnB1e5 : Int := -442823

def ellipsoidCov : Sym2Q :=
  ⟨⟨33, 10000⟩, ⟨-61, 5000⟩, ⟨561, 10000⟩⟩
def ellipsoidLDL : LDL2Witness :=
  ⟨⟨33, 10000⟩, ⟨3629, 330000⟩, ⟨-122, 33⟩⟩

def ellNeg040Dx : Vec2Q := ⟨⟨919, 10000⟩, ⟨-1959, 5000⟩⟩
def ellNeg040Y : Vec2Q := ⟨⟨919, 10000⟩, ⟨-2147, 41250⟩⟩
def ellNeg040D2 : QPair := ⟨1071747, 382000⟩

def ellNeg036Dx : Vec2Q := ⟨⟨537, 5000⟩, ⟨-4371, 10000⟩⟩
def ellNeg036Y : Vec2Q := ⟨⟨537, 5000⟩, ⟨-881, 22000⟩⟩
def ellNeg036D2 : QPair := ⟨132139413, 36290000⟩

def ellZeroDx : Vec2Q := ⟨⟨493, 2000⟩, ⟨-1689, 2000⟩⟩
def ellZeroY : Vec2Q := ⟨⟨493, 2000⟩, ⟨4409, 66000⟩⟩
def ellZeroD2 : QPair := ⟨13658547, 725800⟩

def ellPos036Dx : Vec2Q := ⟨⟨3857, 10000⟩, ⟨-12519, 10000⟩⟩
def ellPos036Y : Vec2Q := ⟨⟨3857, 10000⟩, ⟨57427, 330000⟩⟩
def ellPos036D2 : QPair := ⟨1388715, 29032⟩

def ellPos040Dx : Vec2Q := ⟨⟨1003, 2500⟩, ⟨-3243, 2500⟩⟩
def ellPos040Y : Vec2Q := ⟨⟨1003, 2500⟩, ⟨15347, 82500⟩⟩
def ellPos040D2 : QPair := ⟨23553558, 453625⟩

def desy5SlopeW0 : QPair := ⟨1933, 500⟩
def desy5SlopeWa : QPair := ⟨-45269, 4000⟩

def desy5AffineDx (dm : QPair) : Vec2Q :=
  ⟨qAdd ellZeroDx.v0 (qMul desy5SlopeW0 dm),
   qAdd ellZeroDx.v1 (qMul desy5SlopeWa dm)⟩

def dmCrit2SigmaLo : QPair := ⟨-2688, 100000⟩
def dmCrit2SigmaHi : QPair := ⟨-2686, 100000⟩
def dmCrit95Lo : QPair := ⟨-2746, 100000⟩
def dmCrit95Hi : QPair := ⟨-2745, 100000⟩
def efstathiouMeasuredQ : QPair := ⟨-36, 1000⟩
def efstathiouUpper2SigmaQ : QPair := ⟨-20, 1000⟩

def indefiniteCovMutant : Sym2Q :=
  ⟨⟨33, 10000⟩, ⟨-61, 5000⟩, ⟨44, 1000⟩⟩
def indefiniteLDLMutant : LDL2Witness :=
  ⟨⟨33, 10000⟩, ⟨-91, 82500⟩, ⟨-122, 33⟩⟩
def corruptedEllZeroY : Vec2Q := ⟨⟨493, 2000⟩, ⟨-4409, 66000⟩⟩

theorem c4_metadata_and_precommitment_ok :
    c4EmpiricalTierCode = 5 ∧
    c4ZeroBundledRawData = true ∧
    isValidSha256 c4CandlDataSha256 = true ∧
    isValidSha256 c4Union3Sha256 = true ∧
    isValidSha256 c4DesiDr3ManifestSha256 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem c4_desi_dr2_lya_aligned_and_transpose_rejected :
    checkLyaBaoOrder c4DesiDr2LyaDM1e4 c4DesiDr2LyaDH1e4 = true ∧
    checkLyaBaoOrder c4DesiDr2LyaDH1e4 c4DesiDr2LyaDM1e4 = false :=
  ⟨rfl, rfl⟩

theorem c4_four_compilations_ldlt_verified :
    checkFullEllipsoid union3Cov union3LDL union3Dx union3Y union3D2 = true ∧
    checkFullEllipsoid pantheonCov pantheonLDL pantheonDx pantheonY pantheonD2 = true ∧
    checkFullEllipsoid dovekieCov dovekieLDL dovekieDx dovekieY dovekieD2 = true ∧
    checkFullEllipsoid desy5Cov desy5LDL desy5Dx desy5Y desy5D2 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem c4_four_compilations_sigma_and_prior_reversal :
    qLt chi2TwoDof3SigmaQ union3D2 = true ∧
    qLt chi2TwoDof95Q pantheonD2 = true ∧
    qLt pantheonD2 chi2TwoDof3SigmaQ = true ∧
    qLt chi2TwoDof95Q dovekieD2 = true ∧
    qLt dovekieD2 chi2TwoDof3SigmaQ = true ∧
    qLt chi2TwoDof3SigmaQ desy5D2 = true ∧
    isPriorRobustPositive union3Sweep = true ∧
    hasPriorSignReversal pantheonSweep = true ∧
    hasPriorSignReversal dovekieSweep = true ∧
    isPriorRobustPositive desy5Sweep = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem c4_desy5_efstathiou_delta_mzp_ablation_verified :
    checkFullEllipsoid ellipsoidCov ellipsoidLDL ellNeg040Dx ellNeg040Y ellNeg040D2 = true ∧
    checkFullEllipsoid ellipsoidCov ellipsoidLDL ellNeg036Dx ellNeg036Y ellNeg036D2 = true ∧
    checkFullEllipsoid ellipsoidCov ellipsoidLDL ellZeroDx ellZeroY ellZeroD2 = true ∧
    checkFullEllipsoid ellipsoidCov ellipsoidLDL ellPos036Dx ellPos036Y ellPos036D2 = true ∧
    checkFullEllipsoid ellipsoidCov ellipsoidLDL ellPos040Dx ellPos040Y ellPos040D2 = true ∧
    qLt chi2TwoDof3SigmaQ ellZeroD2 = true ∧
    qLt ellNeg036D2 chi2TwoDof95Q = true ∧
    qLt ellNeg040D2 chi2TwoDof95Q = true ∧
    qLt desy5NssShiftNeg036D2 chi2TwoDof95Q = true ∧
    qLt desy5NssShiftNeg040D2 chi2TwoDof95Q = true ∧
    intLtBool desy5NssShiftNeg036DlnB1e5 0 = true ∧
    intLtBool desy5NssShiftNeg040DlnB1e5 0 = true ∧
    qLt (evalEllipsoidD2 ellipsoidLDL (desy5AffineDx dmCrit2SigmaLo)) chi2TwoDof2SigmaQ = true ∧
    qLt chi2TwoDof2SigmaQ (evalEllipsoidD2 ellipsoidLDL (desy5AffineDx dmCrit2SigmaHi)) = true ∧
    qLt (evalEllipsoidD2 ellipsoidLDL (desy5AffineDx dmCrit95Lo)) chi2TwoDof95Q = true ∧
    qLt chi2TwoDof95Q (evalEllipsoidD2 ellipsoidLDL (desy5AffineDx dmCrit95Hi)) = true ∧
    qLt efstathiouMeasuredQ dmCrit95Lo = true ∧
    qLt dmCrit2SigmaHi efstathiouUpper2SigmaQ = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem c4_negative_controls_rejected :
    checkLDL2Fact indefiniteCovMutant indefiniteLDLMutant = false ∧
    checkForwardSub ellipsoidLDL ellZeroDx corruptedEllZeroY = false ∧
    checkLyaBaoOrder c4DesiDr2LyaDH1e4 c4DesiDr2LyaDM1e4 = false ∧
    qLt ellZeroD2 ellPos036D2 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem c4_cosmology_ldlt_e35_certificate :
    c4EmpiricalTierCode = 5 ∧
    c4ZeroBundledRawData = true ∧
    isValidSha256 c4DesiDr3ManifestSha256 = true ∧
    checkLyaBaoOrder c4DesiDr2LyaDM1e4 c4DesiDr2LyaDH1e4 = true ∧
    checkLyaBaoOrder c4DesiDr2LyaDH1e4 c4DesiDr2LyaDM1e4 = false ∧
    checkFullEllipsoid union3Cov union3LDL union3Dx union3Y union3D2 = true ∧
    checkFullEllipsoid pantheonCov pantheonLDL pantheonDx pantheonY pantheonD2 = true ∧
    checkFullEllipsoid dovekieCov dovekieLDL dovekieDx dovekieY dovekieD2 = true ∧
    checkFullEllipsoid desy5Cov desy5LDL desy5Dx desy5Y desy5D2 = true ∧
    isPriorRobustPositive union3Sweep = true ∧
    isPriorRobustPositive desy5Sweep = true ∧
    hasPriorSignReversal pantheonSweep = true ∧
    hasPriorSignReversal dovekieSweep = true ∧
    checkFullEllipsoid ellipsoidCov ellipsoidLDL ellZeroDx ellZeroY ellZeroD2 = true ∧
    checkFullEllipsoid ellipsoidCov ellipsoidLDL ellNeg036Dx ellNeg036Y ellNeg036D2 = true ∧
    checkFullEllipsoid ellipsoidCov ellipsoidLDL ellPos036Dx ellPos036Y ellPos036D2 = true ∧
    qLt chi2TwoDof3SigmaQ ellZeroD2 = true ∧
    qLt ellNeg036D2 chi2TwoDof95Q = true ∧
    qLt ellZeroD2 ellPos036D2 = true ∧
    intLtBool desy5NssShiftNeg036DlnB1e5 0 = true ∧
    qLt (evalEllipsoidD2 ellipsoidLDL (desy5AffineDx dmCrit2SigmaLo)) chi2TwoDof2SigmaQ = true ∧
    qLt chi2TwoDof2SigmaQ (evalEllipsoidD2 ellipsoidLDL (desy5AffineDx dmCrit2SigmaHi)) = true ∧
    qLt efstathiouMeasuredQ dmCrit2SigmaLo = true ∧
    checkLDL2Fact indefiniteCovMutant indefiniteLDLMutant = false ∧
    checkForwardSub ellipsoidLDL ellZeroDx corruptedEllZeroY = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

assert_zero_axioms int_ldlt_det_identity
assert_zero_axioms int_sq_nonneg
assert_zero_axioms int_mahalanobis_num_nonneg
assert_zero_axioms priorRobust_and_reversal_disjoint
assert_zero_axioms c4_metadata_and_precommitment_ok
assert_zero_axioms c4_desi_dr2_lya_aligned_and_transpose_rejected
assert_zero_axioms c4_four_compilations_ldlt_verified
assert_zero_axioms c4_four_compilations_sigma_and_prior_reversal
assert_zero_axioms c4_desy5_efstathiou_delta_mzp_ablation_verified
assert_zero_axioms c4_negative_controls_rejected
assert_zero_axioms c4_cosmology_ldlt_e35_certificate

end PhysProof.Validation.RawData.CosmologyLDLCert
