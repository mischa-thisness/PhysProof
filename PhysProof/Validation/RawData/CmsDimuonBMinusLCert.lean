import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! CMS dimuon counts — Init-only E3.5 background-free Poisson and Drell-Yan CL_s checks on bins tallied outside the kernel. The U(1)_{B-L} charges are only checked to be nonzero; no Z' signal is modelled. -/

namespace PhysProof.Validation.RawData.CmsDimuonBMinusLCert

open PhysProof.ZeroAxiomKit

def c3aBgFreeEmpiricalTierCode : Nat := 5
def c3aDrellYanBgFitTierCode : Nat := 5
def c3aCausalStatus : String := "RetrospectiveCanonical"
def c3aSpdxTier : String := "CC0-1.0"
def c3aTransport : String := "xrdcp_root"
def c3aZeroBundledRawData : Bool := true
def c3aFilesProcessed : Nat := 57
def c3aTotalBytesStreamed : Nat := 88254727094
def c3aTotalEventsScanned : Nat := 94148416
def c3aTotalDimuonPairs : Nat := 12222327
def c3aRecids : List Nat := [30522, 30555]

structure GaugeQuarkCharges where
  qQ3 : Int
  qu3 : Int
  qd3 : Int

def intAbsSq (x : Int) : Nat := (x * x).natAbs

def quarkCouplingSq (g : GaugeQuarkCharges) : Nat :=
  intAbsSq g.qQ3 + intAbsSq g.qu3 + intAbsSq g.qd3

def isDrellYanHold (g : GaugeQuarkCharges) : Bool :=
  Nat.beq (quarkCouplingSq g) 0

def u1BMinusLQuarks : GaugeQuarkCharges := ⟨1, 1, 1⟩
def u1LmuLtauQuarks : GaugeQuarkCharges := ⟨0, 0, 0⟩

def cmsDimuonCounts : List Nat :=
  [ 35278, 33379, 120120, 181686, 223036, 165601, 279398, 656285,
    1164759, 2137528, 1683292, 1629690, 1873375, 835851, 269306, 187818,
    91617, 94582, 50723, 32522, 22715, 23511, 16157, 14393,
    9473, 6707, 4652, 3429, 2425, 2667, 1862, 1638,
    998, 689, 437, 324, 241, 198, 153, 99,
    67, 41, 35, 31, 26, 32, 15, 10,
    3, 9, 4, 2, 2, 0, 0, 0 ]

def cmsHighMassQ1e4 : List Nat :=
  [ 0, 20374, 0, 3774, 0, 0, 16116, 13957,
    0, 562, 0, 0, 1278, 0, 7179, 0,
    0, 0, 0, 1581, 7812, 2739, 0, 0,
    0, 38532, 87, 0, 2288, 0, 0, 0 ]

def natListSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natListSum xs

def sliceSum (xs : List Nat) (start len : Nat) : Nat :=
  natListSum ((xs.drop start).take len)

def natListMax : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let m := natListMax xs
    if Nat.ble m x then x else m

def countUpcrossings : List Nat → Nat → Nat
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: rest, u0 =>
    let hit := if Nat.blt a u0 && Nat.ble u0 b then 1 else 0
    hit + countUpcrossings (b :: rest) u0

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def expTaylorScaledNum (p q K : Nat) : Nat :=
  let rec go (k : Nat) (acc : Nat) : Nat :=
    let term := p ^ k * q ^ (K - k) * (fact K / fact k)
    match k with
    | 0 => acc + term
    | k' + 1 => go k' (acc + term)
  go K 0

def expTaylorScaledDen (q K : Nat) : Nat :=
  q ^ K * fact K

def expUpperScaledNum (p q K : Nat) : Nat :=
  let gap := q * (K + 2) - p
  expTaylorScaledNum p q K * ((K + 1) * gap) + p ^ (K + 1) * (K + 2)

def expUpperScaledDen (p q K : Nat) : Nat :=
  let gap := q * (K + 2) - p
  q ^ K * fact K * ((K + 1) * gap)

theorem expUpperScaled_ge_lower (p q K : Nat) :
    expTaylorScaledNum p q K * expUpperScaledDen p q K ≤
      expUpperScaledNum p q K * expTaylorScaledDen q K := by
  unfold expUpperScaledNum expUpperScaledDen expTaylorScaledDen
  rw [nat_add_mul, Nat.mul_comm (q ^ K * fact K) ((K + 1) * (q * (K + 2) - p)),
      ← nat_mul_assoc]
  exact Nat.le_add_right _ _

def poissonPolyScaledNum (lam n : Nat) : Nat :=
  let rec go (k : Nat) (acc : Nat) : Nat :=
    let term := lam ^ k * (fact n / fact k)
    match k with
    | 0 => acc + term
    | k' + 1 => go k' (acc + term)
  go n 0

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

def checkPoissonUpper (lam n K alphaNum alphaDen : Nat) : Bool :=
  Nat.blt 0 alphaDen &&
  Nat.ble
    (poissonPolyScaledNum lam n * expTaylorScaledDen 1 K * alphaDen)
    (alphaNum * fact n * expTaylorScaledNum lam 1 K)

def checkPoissonLowerExceeds (lam n K alphaNum alphaDen : Nat) : Bool :=
  Nat.blt 0 alphaDen &&
  Nat.blt lam (K + 2) &&
  Nat.blt
    (alphaNum * fact n * expUpperScaledNum lam 1 K)
    (poissonPolyScaledNum lam n * expUpperScaledDen lam 1 K * alphaDen)

theorem checkPoissonUpper_sound {lam n K alphaNum alphaDen : Nat}
    (h : checkPoissonUpper lam n K alphaNum alphaDen = true) :
    poissonPolyScaledNum lam n * expTaylorScaledDen 1 K * alphaDen ≤
      alphaNum * fact n * expTaylorScaledNum lam 1 K :=
  Nat.le_of_ble_eq_true (bool_and_right h)

theorem checkPoissonLowerExceeds_sound {lam n K alphaNum alphaDen : Nat}
    (h : checkPoissonLowerExceeds lam n K alphaNum alphaDen = true) :
    alphaNum * fact n * expUpperScaledNum lam 1 K <
      poissonPolyScaledNum lam n * expUpperScaledDen lam 1 K * alphaDen :=
  Nat.le_of_ble_eq_true (bool_and_right h)

theorem expTaylorScaledNum_mono_step (p q K : Nat) :
    expTaylorScaledNum p q K * (q * (K + 1)) ≤ expTaylorScaledNum p q (K + 1) →
    expTaylorScaledNum p q K * expTaylorScaledDen q (K + 1) ≤
      expTaylorScaledNum p q (K + 1) * expTaylorScaledDen q K := by
  intro h
  unfold expTaylorScaledDen
  have hpow : q ^ (K + 1) = q ^ K * q := Nat.pow_succ q K
  have hfact : fact (K + 1) = (K + 1) * fact K := rfl
  rw [hpow, hfact]
  have hr : q ^ K * q * ((K + 1) * fact K) = (q * (K + 1)) * (q ^ K * fact K) := by
    rw [nat_mul_assoc (q ^ K) q ((K + 1) * fact K),
        ← nat_mul_assoc q (K + 1) (fact K),
        Nat.mul_comm (q ^ K) ((q * (K + 1)) * fact K),
        nat_mul_assoc (q * (K + 1)) (fact K) (q ^ K),
        Nat.mul_comm (fact K) (q ^ K)]
  rw [hr, ← nat_mul_assoc]
  exact Nat.mul_le_mul_right (q ^ K * fact K) h

def checkChernoffBlockCLs95 (nObs lamNum lamDen nBlocks blkEvents K ratioNum ratioDen
    clbNum clbDen : Nat) : Bool :=
  Nat.beq (nBlocks * blkEvents) nObs &&
  Nat.blt (nObs * lamDen) lamNum &&
  Nat.blt 0 clbNum && Nat.blt 0 clbDen && Nat.blt 0 ratioDen &&
  let diffNum := lamNum - nObs * lamDen
  let expNum := expTaylorScaledNum diffNum (lamDen * nBlocks) K
  let expDen := expTaylorScaledDen (lamDen * nBlocks) K
  Nat.ble (lamNum ^ blkEvents * expDen * ratioDen)
    ((nObs * lamDen) ^ blkEvents * expNum * ratioNum) &&
  Nat.ble (20 * ratioNum ^ nBlocks * clbDen) (ratioDen ^ nBlocks * clbNum)

def checkChernoffSplitCLs95 (nObs lamNum lamDen nExpBlocks K clbNum clbDen : Nat) : Bool :=
  Nat.blt (nObs * lamDen) lamNum &&
  Nat.blt 0 clbNum && Nat.blt 0 clbDen && Nat.blt 0 nExpBlocks &&
  let diffNum := lamNum - nObs * lamDen
  let expNum := expTaylorScaledNum diffNum (lamDen * nExpBlocks) K
  let expDen := expTaylorScaledDen (lamDen * nExpBlocks) K
  Nat.ble (20 * lamNum ^ nObs * expDen ^ nExpBlocks * clbDen)
    ((nObs * lamDen) ^ nObs * expNum ^ nExpBlocks * clbNum)

def checkExactPoissonCLsNotExcluded95 (nObs lamNum lamDen nExpBlocks K clbNum clbDen : Nat) : Bool :=
  Nat.blt 0 clbNum && Nat.blt 0 clbDen && Nat.blt 0 nExpBlocks &&
  Nat.blt lamNum (lamDen * nExpBlocks * (K + 2)) &&
  let polyNum := expTaylorScaledNum lamNum lamDen nObs
  let polyDen := expTaylorScaledDen lamDen nObs
  let expHiNum := expUpperScaledNum lamNum (lamDen * nExpBlocks) K
  let expHiDen := expUpperScaledDen lamNum (lamDen * nExpBlocks) K
  Nat.blt (polyDen * expHiNum ^ nExpBlocks * clbNum)
    (20 * polyNum * expHiDen ^ nExpBlocks * clbDen)

def checkGrossVitellsUpper (pLocalNum pLocalDen nUp expNum expDen pGlobNum pGlobDen : Nat) : Bool :=
  Nat.blt 0 pLocalDen && Nat.blt 0 expNum && Nat.blt 0 pGlobDen &&
  Nat.ble
    ((pLocalNum * expNum + nUp * pLocalDen * expDen) * pGlobDen)
    (pGlobNum * pLocalDen * expNum)

theorem checkGrossVitellsUpper_sound
    {pLocalNum pLocalDen nUp expNum expDen pGlobNum pGlobDen : Nat}
    (h : checkGrossVitellsUpper pLocalNum pLocalDen nUp expNum expDen pGlobNum pGlobDen = true) :
    (pLocalNum * expNum + nUp * pLocalDen * expDen) * pGlobDen ≤
      pGlobNum * pLocalDen * expNum :=
  Nat.le_of_ble_eq_true (bool_and_right h)

def gvExpLowerNum : Nat := expTaylorScaledNum 7133 5000 10
def gvExpLowerDen : Nat := expTaylorScaledDen 5000 10

theorem c3a_cms_dimuon_bg_free_certificate :
    c3aBgFreeEmpiricalTierCode = 5 ∧
    c3aZeroBundledRawData = true ∧
    c3aFilesProcessed = 57 ∧
    c3aRecids = [30522, 30555] ∧
    cmsDimuonCounts.length = 56 ∧
    natListSum cmsDimuonCounts = 11858891 ∧
    (sliceSum cmsDimuonCounts 8 6 = 9324495 ∧
      76 * c3aTotalDimuonPairs < 100 * sliceSum cmsDimuonCounts 8 6) ∧
    (sliceSum cmsDimuonCounts 52 1 = 2 ∧
      sliceSum cmsDimuonCounts 53 3 = 0) ∧
    checkPoissonUpper 3 (sliceSum cmsDimuonCounts 53 3) 14 49788 1000000 = true ∧
    checkPoissonUpper 6 (sliceSum cmsDimuonCounts 53 3) 20 2479 1000000 = true ∧
    checkPoissonUpper 7 (sliceSum cmsDimuonCounts 52 1) 22 29637 1000000 = true ∧
    checkPoissonLowerExceeds 2 (sliceSum cmsDimuonCounts 53 3) 10 5 100 = true ∧
    (0 < quarkCouplingSq u1BMinusLQuarks ∧ isDrellYanHold u1BMinusLQuarks = false) ∧
    (quarkCouplingSq u1LmuLtauQuarks = 0 ∧ isDrellYanHold u1LmuLtauQuarks = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   ⟨rfl, Nat.le_of_ble_eq_true rfl⟩,
   ⟨rfl, rfl⟩,
   rfl, rfl, rfl, rfl,
   ⟨Nat.le_of_ble_eq_true rfl, rfl⟩,
   ⟨rfl, rfl⟩⟩

theorem c3a_cms_dimuon_drell_yan_e35_certificate :
    c3aDrellYanBgFitTierCode = 5 ∧
    c3aZeroBundledRawData = true ∧
    (sliceSum cmsDimuonCounts 33 3 = 1450 ∧
      sliceSum cmsDimuonCounts 43 3 = 89 ∧
      sliceSum cmsDimuonCounts 48 4 = 18) ∧
    (cmsHighMassQ1e4.length = 32 ∧
      countUpcrossings cmsHighMassQ1e4 10000 = 3 ∧
      natListMax cmsHighMassQ1e4 = 38532 ∧
      natListMax cmsHighMassQ1e4 < 250000) ∧
    checkGrossVitellsUpper 24826 1000000 (countUpcrossings cmsHighMassQ1e4 10000)
      gvExpLowerNum gvExpLowerDen 7452 10000 = true ∧
    ((24826 * gvExpLowerNum +
        countUpcrossings cmsHighMassQ1e4 10000 * 1000000 * gvExpLowerDen) * 10000 ≤
      7452 * 1000000 * gvExpLowerNum) ∧
    (24826 * 20 < 1000000 ∧ 10000 < 7452 * 20) ∧
    checkChernoffBlockCLs95 (sliceSum cmsDimuonCounts 33 3) 177292 100 145 10 10 81 100 2214 10000 = true ∧
    checkChernoffSplitCLs95 (sliceSum cmsDimuonCounts 43 3) 11883 100 20 8 8507 10000 = true ∧
    checkExactPoissonCLsNotExcluded95 (sliceSum cmsDimuonCounts 48 4) 2378 100 16 8 6013 10000 = true ∧
    (quarkCouplingSq u1LmuLtauQuarks = 0 ∧ isDrellYanHold u1LmuLtauQuarks = true) :=
  ⟨rfl, rfl,
   ⟨rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩,
   rfl,
   checkGrossVitellsUpper_sound rfl,
   ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩,
   rfl, rfl, rfl,
   ⟨rfl, rfl⟩⟩

assert_zero_axioms expUpperScaled_ge_lower
assert_zero_axioms checkPoissonUpper_sound
assert_zero_axioms checkPoissonLowerExceeds_sound
assert_zero_axioms expTaylorScaledNum_mono_step
assert_zero_axioms checkGrossVitellsUpper_sound
assert_zero_axioms c3a_cms_dimuon_bg_free_certificate
assert_zero_axioms c3a_cms_dimuon_drell_yan_e35_certificate

end PhysProof.Validation.RawData.CmsDimuonBMinusLCert
