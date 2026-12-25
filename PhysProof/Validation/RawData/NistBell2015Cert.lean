import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit
import PhysProof.Validation.RawData.MicroKernel

/-! NIST Photonic Bell E3.5 Cert — Init-only K=1 biased-setting (tau=1/2000) holdout Ville bounds on counts tallied from the raw files outside the kernel. -/

namespace PhysProof.Validation.RawData.NistBell2015Cert

open PhysProof.Validation.RawData.MicroKernel
open PhysProof.ZeroAxiomKit

private theorem nat_succ_ne_zero (n : Nat) : n + 1 ≠ 0 :=
  fun h => Nat.noConfusion h

private theorem nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  rw [heq, nat_beq_refl] at h
  cases h

private theorem nat_pow_lt_pow_left {a b : Nat} (h : a < b) : ∀ {n : Nat}, n ≠ 0 → a ^ n < b ^ n
  | 0, h0 => False.elim (h0 rfl)
  | 1, _ => by
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact h
  | n + 2, _ => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_lt (nat_pow_lt_pow_left h (nat_succ_ne_zero n)) h

def nistPefDen : Nat := 1000000000
def nistTauNum : Nat := 1
def nistTauDen : Nat := 2000

def nistCalibrationRunCode : Nat := 111
def nistBlockedRunCode : Nat := 331
def nistHoldoutRunCodes : List Nat := [1704, 254, 1945, 343]

def nistCal0111Bet : Bell16Bet where
  den := nistPefDen
  denPos := Nat.succ_pos 999999999
  factor := fun x y a b =>
    match x, y, a, b with
    | false, false, false, false => 1000000000
    | false, false, false, true => 996454406
    | false, false, true, false => 998516338
    | false, false, true, true => 1003916936
    | false, true, false, false => 1000000000
    | false, true, false, true => 1000000000
    | false, true, true, false => 992521769
    | false, true, true, true => 1001477739
    | true, false, false, false => 1000000000
    | true, false, false, true => 994583701
    | true, false, true, false => 999999996
    | true, false, true, true => 1003531435
    | true, true, false, false => 1000000000
    | true, true, false, true => 1000000000
    | true, true, true, false => 1000000003
    | true, true, true, true => 991044033

def nistCal0111Factors : Bell16Factors :=
  ⟨⟨340282366920938463463374607431768211456, -128⟩,
   ⟨339075863802477785572949647203905778676, -128⟩,
   ⟨339777502903867810060795610134956779367, -128⟩,
   ⟨341615231174096296484698984113103571907, -128⟩,
   ⟨340282366920938463463374607431768211456, -128⟩,
   ⟨340282366920938463463374607431768211456, -128⟩,
   ⟨337737656775876926896810432077859132032, -128⟩,
   ⟨340785215445549844147434511160779825181, -128⟩,
   ⟨340282366920938463463374607431768211456, -128⟩,
   ⟨338439295877266951384656395008910132724, -128⟩,
   ⟨340282365559808995779620753578269781728, -128⟩,
   ⟨341484051981365907786095389738564017829, -128⟩,
   ⟨340282366920938463463374607431768211456, -128⟩,
   ⟨340282366920938463463374607431768211456, -128⟩,
   ⟨340282367941785564226189997821892033751, -128⟩,
   ⟨337234809272112646975565918738971340602, -128⟩⟩

def nist1945Counts : Bell16Counts :=
  ⟨45630661, 10722, 10935, 21987,
   45566858, 81440, 10170, 22623,
   45536474, 10772, 72146, 22032,
   45464052, 104338, 94112, 533⟩

def nist1704Counts : Bell16Counts :=
  ⟨89056671, 24276, 21982, 43029,
   88911291, 153042, 19887, 45209,
   88877274, 20240, 144848, 47087,
   88710325, 197753, 190353, 1307⟩

def nist0254Counts : Bell16Counts :=
  ⟨50883983, 12054, 10697, 21538,
   50805193, 86787, 10082, 22504,
   50800359, 10351, 79245, 22999,
   50704404, 109236, 101637, 393⟩

def nist0343Counts : Bell16Counts :=
  ⟨26763730, 6869, 5981, 12600,
   26707719, 49095, 5759, 12573,
   26705300, 6093, 44709, 12892,
   26657638, 61303, 57070, 265⟩

def nistHoldoutRecords : List (Nat × Bell16Counts) :=
  [(1704, nist1704Counts), (254, nist0254Counts), (1945, nist1945Counts), (343, nist0343Counts)]

def nistBiasedNoClickCounts (a b c e : Nat) : Bell16Counts :=
  ⟨a, 0, 0, 0, b, 0, 0, 0, c, 0, 0, 0, e, 0, 0, 0⟩

def nistClickVertexCounts (n : Nat) : Bell16Counts :=
  ⟨0, 0, 0, n, 0, 0, 0, n, 0, 0, 0, n, 0, 0, 0, n⟩

def nistNegCtrlLhvBiased100MCounts : Bell16Counts :=
  nistBiasedNoClickCounts 25050025 24999975 24999975 24950025

def nistNegCtrlLhvClick100MCounts : Bell16Counts :=
  nistClickVertexCounts 25000000

def nist1945WealthLB : DyadicLBInt :=
  nist1945Counts.wealthLB nistCal0111Factors

def nist1704WealthLB : DyadicLBInt :=
  nist1704Counts.wealthLB nistCal0111Factors

def nist0254WealthLB : DyadicLBInt :=
  nist0254Counts.wealthLB nistCal0111Factors

def nist0343WealthLB : DyadicLBInt :=
  nist0343Counts.wealthLB nistCal0111Factors

def nistCombinedWealthLB : DyadicLBInt :=
  DyadicLBInt.mulLB128
    (DyadicLBInt.mulLB128 nist1704WealthLB nist0254WealthLB)
    (DyadicLBInt.mulLB128 nist1945WealthLB nist0343WealthLB)

def nistCal0111Sha256 : String :=
  "8e03940944cf29ae8574e25ea993f90327361cd7b23616de38d1a884110cc7bf"

def nistCal0111Merkle8M : String :=
  "f6278b013d8c85add30ebd1623895dc6f1b3ab6c162b889191476235c899b400"

def nist1945Sha256 : String :=
  "3c53402c093cd65ea1492a44ee37ec0475be47d89cfba09aab32092502aa32c9"

def nist1945Merkle8M : String :=
  "bfb4656597d066095fa4a718ff29d8f4306c788a1356205c89aa57155d47f7d1"

def nist1704Sha256 : String :=
  "7df9c85f9b1167f82d943f2de4b20c1670d973d3be21f1105c11b119f474a931"

def nist1704Merkle8M : String :=
  "1507a25c9a6d0004c9a2a9a0ef3fa4f67b02dcf1dbebf11c58705517d347aafc"

def nist0254Sha256 : String :=
  "c24da944771422a0164149082755f99fc33d5b52fc61680c4c44afe9da961798"

def nist0254Merkle8M : String :=
  "d145c9bc6bf3f2844520cbd16ef47c1a3cb7c3d5738c84ef54727201df06b34c"

def nist0343Sha256 : String :=
  "94af31f6f8cadda9ed21fdf1adb7d6154a05a33bba551c11619e5df70b800f06"

def nist0343Merkle8M : String :=
  "cf6484f4ccf44c9c51f9b501135e042421788f19a543a7c96d5e8740ce7dc537"

theorem nist_01_11_pef_admissible :
    IsLhv16VertexAdmissible nistCal0111Bet nistTauNum nistTauDen :=
  isLhv16VertexAdmissible_of_check rfl

theorem nist_01_11_factors_leBet :
    nistCal0111Factors.leBet nistCal0111Bet :=
  Bell16Factors.leBet_of_check rfl

private theorem nist1945_allLtPow32 : nist1945Counts.allLtPow32 :=
  Bell16Counts.allLtPow32_of_check rfl

private theorem nist1704_allLtPow32 : nist1704Counts.allLtPow32 :=
  Bell16Counts.allLtPow32_of_check rfl

private theorem nist0254_allLtPow32 : nist0254Counts.allLtPow32 :=
  Bell16Counts.allLtPow32_of_check rfl

private theorem nist0343_allLtPow32 : nist0343Counts.allLtPow32 :=
  Bell16Counts.allLtPow32_of_check rfl

theorem negControl_bell16_biased_overBet_rejected :
    ¬ IsLhv16VertexAdmissible bell16OverBet nistTauNum nistTauDen := by
  intro hAdm
  have hq : prodSettingCorner nistTauNum nistTauDen false false ∈
      biasedSettingCorners nistTauNum nistTauDen := List.Mem.head _
  have hv : (⟨false, false, false, false⟩ : LhvVertex) ∈ allLhvVertices := List.Mem.head _
  have hle := hAdm _ hq _ hv
  have hfail :
      ¬ (listSum allSettings
          (fun xy =>
            (prodSettingCorner nistTauNum nistTauDen false false).get xy.1 xy.2 *
              bell16OverBet.factor xy.1 xy.2
                (lhvA ⟨false, false, false, false⟩ xy.1)
                (lhvB ⟨false, false, false, false⟩ xy.2)) ≤
        settingCornerDen nistTauDen * bell16OverBet.den) :=
    Nat.not_le_of_gt (Nat.le_of_ble_eq_true rfl)
  exact hfail hle

private theorem inv_bound_of_wealth_lb {d : DyadicLBInt} {wNum wDen pNum pDen : Nat}
    (hwDen : 0 < wDen)
    (hw : wNum * pow2Den d.exp ≤ wDen * d.mant * pow2Num d.exp)
    (hcross : wDen * pDen ≤ pNum * wNum) :
    pDen * pow2Den d.exp ≤ pNum * d.mant * pow2Num d.exp := by
  have h1 : wDen * (pDen * pow2Den d.exp) ≤ pNum * (wNum * pow2Den d.exp) := by
    rw [← nat_mul_assoc, ← nat_mul_assoc]
    exact Nat.mul_le_mul_right (pow2Den d.exp) hcross
  have h2 : pNum * (wNum * pow2Den d.exp) ≤ wDen * (pNum * d.mant * pow2Num d.exp) := by
    have hmul := Nat.mul_le_mul_left pNum hw
    have hrhs : pNum * (wDen * d.mant * pow2Num d.exp) = wDen * (pNum * d.mant * pow2Num d.exp) := by
      rw [← nat_mul_assoc, ← nat_mul_assoc, Nat.mul_comm pNum wDen, nat_mul_assoc, nat_mul_assoc,
        ← nat_mul_assoc pNum]
    rw [hrhs] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hwDen

private theorem inv_bound_of_wealth_lb_unit {d : DyadicLBInt} {wNum pNum pDen : Nat}
    (hw : wNum * pow2Den d.exp ≤ d.mant * pow2Num d.exp)
    (hcross : pDen ≤ pNum * wNum) :
    pDen * pow2Den d.exp ≤ pNum * d.mant * pow2Num d.exp := by
  have h1 : pDen * pow2Den d.exp ≤ pNum * (wNum * pow2Den d.exp) := by
    rw [← nat_mul_assoc]
    exact Nat.mul_le_mul_right (pow2Den d.exp) hcross
  have h2 : pNum * (wNum * pow2Den d.exp) ≤ pNum * d.mant * pow2Num d.exp := by
    rw [nat_mul_assoc]
    exact Nat.mul_le_mul_left pNum hw
  exact Nat.le_trans h1 h2

theorem nist_19_45_certificate :
    nist1945Counts.totalTrials = 182659855 ∧
    IsLhv16VertexAdmissible nistCal0111Bet nistTauNum nistTauDen ∧
    nist1945WealthLB.leRat (nist1945Counts.betProductNum nistCal0111Bet)
      (nistCal0111Bet.den ^ nist1945Counts.totalTrials) ∧
    (2155 * pow2Den nist1945WealthLB.exp ≤
      100 * nist1945WealthLB.mant * pow2Num nist1945WealthLB.exp) ∧
    (100000 * pow2Den nist1945WealthLB.exp ≤
      4641 * nist1945WealthLB.mant * pow2Num nist1945WealthLB.exp) ∧
    (∀ (W : Nat) (mixWeight : List Bell16Outcome → SettingCorner → LhvVertex → Nat),
      (∀ h, listSum (biasedSettingCorners nistTauNum nistTauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) →
      2155 * hitMass allBell16Outcomes
        (lhv16MixtureKernel (biasedSettingCorners nistTauNum nistTauDen) mixWeight)
        (W * settingCornerDen nistTauDen)
        (fun _ _ o => nistCal0111Bet.factor o.x o.y o.aOut o.bOut)
        nistCal0111Bet.den 182659855 [] 100 2155 ≤
        100 * (W * settingCornerDen nistTauDen) ^ 182659855) ∧
    ¬ IsLhv16VertexAdmissible bell16OverBet nistTauNum nistTauDen := by
  have hw : 2155 * pow2Den nist1945WealthLB.exp ≤
      100 * nist1945WealthLB.mant * pow2Num nist1945WealthLB.exp :=
    DyadicLBInt.geRat_of_match rfl
  exact ⟨rfl,
    nist_01_11_pef_admissible,
    nist1945Counts.wealthLB_leRat_bet nistCal0111Factors nistCal0111Bet
      nist1945_allLtPow32 nist_01_11_factors_leBet,
    hw,
    inv_bound_of_wealth_lb (Nat.succ_pos 99) hw (Nat.le_of_ble_eq_true rfl),
    fun W mixWeight hW =>
      lhv16Mixture_ville_bound nistCal0111Bet
        (biasedSettingCorners nistTauNum nistTauDen) (settingCornerDen nistTauDen)
        W 182659855 100 2155 nist_01_11_pef_admissible mixWeight hW,
    negControl_bell16_biased_overBet_rejected⟩

theorem nist_17_04_completeblind_certificate :
    nist1704Counts.totalTrials = 356464574 ∧
    IsLhv16VertexAdmissible nistCal0111Bet nistTauNum nistTauDen ∧
    nist1704WealthLB.leRat (nist1704Counts.betProductNum nistCal0111Bet)
      (nistCal0111Bet.den ^ nist1704Counts.totalTrials) ∧
    (68720 * pow2Den nist1704WealthLB.exp ≤
      nist1704WealthLB.mant * pow2Num nist1704WealthLB.exp) ∧
    (1000000000 * pow2Den nist1704WealthLB.exp ≤
      14552 * nist1704WealthLB.mant * pow2Num nist1704WealthLB.exp) ∧
    (∀ (W : Nat) (mixWeight : List Bell16Outcome → SettingCorner → LhvVertex → Nat),
      (∀ h, listSum (biasedSettingCorners nistTauNum nistTauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) →
      68720 * hitMass allBell16Outcomes
        (lhv16MixtureKernel (biasedSettingCorners nistTauNum nistTauDen) mixWeight)
        (W * settingCornerDen nistTauDen)
        (fun _ _ o => nistCal0111Bet.factor o.x o.y o.aOut o.bOut)
        nistCal0111Bet.den 356464574 [] 1 68720 ≤
        1 * (W * settingCornerDen nistTauDen) ^ 356464574) ∧
    ¬ IsLhv16VertexAdmissible bell16OverBet nistTauNum nistTauDen := by
  have hw : 68720 * pow2Den nist1704WealthLB.exp ≤
      nist1704WealthLB.mant * pow2Num nist1704WealthLB.exp :=
    DyadicLBInt.geUnit_of_match rfl
  exact ⟨rfl,
    nist_01_11_pef_admissible,
    nist1704Counts.wealthLB_leRat_bet nistCal0111Factors nistCal0111Bet
      nist1704_allLtPow32 nist_01_11_factors_leBet,
    hw,
    inv_bound_of_wealth_lb_unit hw (Nat.le_of_ble_eq_true rfl),
    fun W mixWeight hW =>
      lhv16Mixture_ville_bound nistCal0111Bet
        (biasedSettingCorners nistTauNum nistTauDen) (settingCornerDen nistTauDen)
        W 356464574 1 68720 nist_01_11_pef_admissible mixWeight hW,
    negControl_bell16_biased_overBet_rejected⟩

theorem nist_02_54_certificate :
    nist0254Counts.totalTrials = 203681462 ∧
    IsLhv16VertexAdmissible nistCal0111Bet nistTauNum nistTauDen ∧
    nist0254WealthLB.leRat (nist0254Counts.betProductNum nistCal0111Bet)
      (nistCal0111Bet.den ^ nist0254Counts.totalTrials) ∧
    (7960 * pow2Den nist0254WealthLB.exp ≤
      100 * nist0254WealthLB.mant * pow2Num nist0254WealthLB.exp) ∧
    (1000000 * pow2Den nist0254WealthLB.exp ≤
      12563 * nist0254WealthLB.mant * pow2Num nist0254WealthLB.exp) ∧
    (∀ (W : Nat) (mixWeight : List Bell16Outcome → SettingCorner → LhvVertex → Nat),
      (∀ h, listSum (biasedSettingCorners nistTauNum nistTauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) →
      7960 * hitMass allBell16Outcomes
        (lhv16MixtureKernel (biasedSettingCorners nistTauNum nistTauDen) mixWeight)
        (W * settingCornerDen nistTauDen)
        (fun _ _ o => nistCal0111Bet.factor o.x o.y o.aOut o.bOut)
        nistCal0111Bet.den 203681462 [] 100 7960 ≤
        100 * (W * settingCornerDen nistTauDen) ^ 203681462) := by
  have hw : 7960 * pow2Den nist0254WealthLB.exp ≤
      100 * nist0254WealthLB.mant * pow2Num nist0254WealthLB.exp :=
    DyadicLBInt.geRat_of_match rfl
  exact ⟨rfl,
    nist_01_11_pef_admissible,
    nist0254Counts.wealthLB_leRat_bet nistCal0111Factors nistCal0111Bet
      nist0254_allLtPow32 nist_01_11_factors_leBet,
    hw,
    inv_bound_of_wealth_lb (Nat.succ_pos 99) hw (Nat.le_of_ble_eq_true rfl),
    fun W mixWeight hW =>
      lhv16Mixture_ville_bound nistCal0111Bet
        (biasedSettingCorners nistTauNum nistTauDen) (settingCornerDen nistTauDen)
        W 203681462 100 7960 nist_01_11_pef_admissible mixWeight hW⟩

theorem nist_03_43_certificate :
    nist0343Counts.totalTrials = 107109596 ∧
    IsLhv16VertexAdmissible nistCal0111Bet nistTauNum nistTauDen ∧
    nist0343WealthLB.leRat (nist0343Counts.betProductNum nistCal0111Bet)
      (nistCal0111Bet.den ^ nist0343Counts.totalTrials) ∧
    (3623 * pow2Den nist0343WealthLB.exp ≤
      1000 * nist0343WealthLB.mant * pow2Num nist0343WealthLB.exp) ∧
    (10000 * pow2Den nist0343WealthLB.exp ≤
      2761 * nist0343WealthLB.mant * pow2Num nist0343WealthLB.exp) ∧
    (∀ (W : Nat) (mixWeight : List Bell16Outcome → SettingCorner → LhvVertex → Nat),
      (∀ h, listSum (biasedSettingCorners nistTauNum nistTauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) →
      3623 * hitMass allBell16Outcomes
        (lhv16MixtureKernel (biasedSettingCorners nistTauNum nistTauDen) mixWeight)
        (W * settingCornerDen nistTauDen)
        (fun _ _ o => nistCal0111Bet.factor o.x o.y o.aOut o.bOut)
        nistCal0111Bet.den 107109596 [] 1000 3623 ≤
        1000 * (W * settingCornerDen nistTauDen) ^ 107109596) := by
  have hw : 3623 * pow2Den nist0343WealthLB.exp ≤
      1000 * nist0343WealthLB.mant * pow2Num nist0343WealthLB.exp :=
    DyadicLBInt.geRat_of_match rfl
  exact ⟨rfl,
    nist_01_11_pef_admissible,
    nist0343Counts.wealthLB_leRat_bet nistCal0111Factors nistCal0111Bet
      nist0343_allLtPow32 nist_01_11_factors_leBet,
    hw,
    inv_bound_of_wealth_lb (Nat.succ_pos 999) hw (Nat.le_of_ble_eq_true rfl),
    fun W mixWeight hW =>
      lhv16Mixture_ville_bound nistCal0111Bet
        (biasedSettingCorners nistTauNum nistTauDen) (settingCornerDen nistTauDen)
        W 107109596 1000 3623 nist_01_11_pef_admissible mixWeight hW⟩

private theorem pow_quad_eq (a b c e : Nat) :
    (nistBiasedNoClickCounts a b c e).betProductNum nistCal0111Bet =
      nistCal0111Bet.den ^ (nistBiasedNoClickCounts a b c e).totalTrials := by
  unfold Bell16Counts.betProductNum nistBiasedNoClickCounts nistCal0111Bet
    nistPefDen Bell16Counts.totalTrials
  dsimp only
  rw [Nat.pow_zero]
  repeat rw [Nat.mul_one]
  repeat rw [Nat.add_zero]
  rw [← nat_pow_add, ← nat_pow_add, ← nat_pow_add, ← Nat.add_assoc]

private theorem nistNegCtrl_biased_exact_eq :
    nistNegCtrlLhvBiased100MCounts.betProductNum nistCal0111Bet =
      nistCal0111Bet.den ^ nistNegCtrlLhvBiased100MCounts.totalTrials := by
  have h : nistNegCtrlLhvBiased100MCounts =
      nistBiasedNoClickCounts 25050025 24999975 24999975 24950025 := rfl
  rw [h]
  exact pow_quad_eq 25050025 24999975 24999975 24950025

private theorem click_quad_lt (n : Nat) (hn : n ≠ 0) :
    (nistClickVertexCounts n).betProductNum nistCal0111Bet <
      nistCal0111Bet.den ^ (nistClickVertexCounts n).totalTrials := by
  unfold Bell16Counts.betProductNum nistClickVertexCounts nistCal0111Bet
    nistPefDen Bell16Counts.totalTrials
  dsimp only
  rw [Nat.pow_zero]
  repeat rw [Nat.one_mul]
  repeat rw [Nat.zero_add]
  rw [← nat_mul_pow, ← nat_mul_pow, ← nat_mul_pow]
  have hden :
      1000000000 ^ (n + n + n + n) =
      ((1000000000 * 1000000000) * (1000000000 * 1000000000)) ^ n := by
    rw [nat_mul_pow, nat_mul_pow, ← nat_pow_add, ← nat_pow_add, ← Nat.add_assoc]
  rw [hden]
  exact nat_pow_lt_pow_left (Nat.le_of_ble_eq_true rfl) hn

private theorem nistNegCtrl_click_exact_lt :
    nistNegCtrlLhvClick100MCounts.betProductNum nistCal0111Bet <
      nistCal0111Bet.den ^ nistNegCtrlLhvClick100MCounts.totalTrials := by
  have h : nistNegCtrlLhvClick100MCounts = nistClickVertexCounts 25000000 := rfl
  rw [h]
  exact click_quad_lt 25000000 (nat_succ_ne_zero 24999999)

theorem nist_negControl_lhv_biased_100M_certificate :
    nistNegCtrlLhvBiased100MCounts.totalTrials = 100000000 ∧
    nistNegCtrlLhvBiased100MCounts.betProductNum nistCal0111Bet ≤
      nistCal0111Bet.den ^ nistNegCtrlLhvBiased100MCounts.totalTrials ∧
    nistNegCtrlLhvClick100MCounts.totalTrials = 100000000 ∧
    nistNegCtrlLhvClick100MCounts.betProductNum nistCal0111Bet <
      nistCal0111Bet.den ^ nistNegCtrlLhvClick100MCounts.totalTrials :=
  ⟨rfl, nistNegCtrl_biased_exact_eq ▸ Nat.le_refl _, rfl, nistNegCtrl_click_exact_lt⟩

def nistCombinedTotalTrials : Nat := 849915487

private theorem nat_not_mem_four {x a b c d : Nat}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d) :
    x ∉ [a, b, c, d] := by
  intro hm
  cases hm with
  | head => exact ha rfl
  | tail _ hm =>
    cases hm with
    | head => exact hb rfl
    | tail _ hm =>
      cases hm with
      | head => exact hc rfl
      | tail _ hm =>
        cases hm with
        | head => exact hd rfl
        | tail _ hm => cases hm

theorem nist_combined_four_holdouts_certificate :
    nistCalibrationRunCode ∉ nistHoldoutRunCodes ∧
    nistBlockedRunCode ∉ nistHoldoutRunCodes ∧
    nistHoldoutRecords.map Prod.fst = nistHoldoutRunCodes ∧
    listSum nistHoldoutRecords (fun r => r.2.totalTrials) = nistCombinedTotalTrials ∧
    IsLhv16VertexAdmissible nistCal0111Bet nistTauNum nistTauDen ∧
    nistCombinedWealthLB.leRat
      ((nist1704Counts.betProductNum nistCal0111Bet *
          nist0254Counts.betProductNum nistCal0111Bet) *
        (nist1945Counts.betProductNum nistCal0111Bet *
          nist0343Counts.betProductNum nistCal0111Bet))
      (nistCal0111Bet.den ^ nistCombinedTotalTrials) ∧
    (427209645 * pow2Den nistCombinedWealthLB.exp ≤
      nistCombinedWealthLB.mant * pow2Num nistCombinedWealthLB.exp) ∧
    (1000000000000 * pow2Den nistCombinedWealthLB.exp ≤
      2341 * nistCombinedWealthLB.mant * pow2Num nistCombinedWealthLB.exp) ∧
    (∀ (W : Nat) (mixWeight : List Bell16Outcome → SettingCorner → LhvVertex → Nat),
      (∀ h, listSum (biasedSettingCorners nistTauNum nistTauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) →
      427209645 * hitMass allBell16Outcomes
        (lhv16MixtureKernel (biasedSettingCorners nistTauNum nistTauDen) mixWeight)
        (W * settingCornerDen nistTauDen)
        (fun _ _ o => nistCal0111Bet.factor o.x o.y o.aOut o.bOut)
        nistCal0111Bet.den nistCombinedTotalTrials [] 1 427209645 ≤
        1 * (W * settingCornerDen nistTauDen) ^ nistCombinedTotalTrials) := by
  have h1704 := nist1704Counts.wealthLB_leRat_bet nistCal0111Factors nistCal0111Bet
    nist1704_allLtPow32 nist_01_11_factors_leBet
  have h0254 := nist0254Counts.wealthLB_leRat_bet nistCal0111Factors nistCal0111Bet
    nist0254_allLtPow32 nist_01_11_factors_leBet
  have h1945 := nist1945Counts.wealthLB_leRat_bet nistCal0111Factors nistCal0111Bet
    nist1945_allLtPow32 nist_01_11_factors_leBet
  have h0343 := nist0343Counts.wealthLB_leRat_bet nistCal0111Factors nistCal0111Bet
    nist0343_allLtPow32 nist_01_11_factors_leBet
  have hA := DyadicLBInt.leRat_of_le (DyadicLBInt.mulLB128_le _ _)
    (DyadicLBInt.leRat_mulExact h1704 h0254)
  have hB := DyadicLBInt.leRat_of_le (DyadicLBInt.mulLB128_le _ _)
    (DyadicLBInt.leRat_mulExact h1945 h0343)
  have hAll := DyadicLBInt.leRat_of_le (DyadicLBInt.mulLB128_le _ _)
    (DyadicLBInt.leRat_mulExact hA hB)
  have hden :
      (nistCal0111Bet.den ^ nist1704Counts.totalTrials *
        nistCal0111Bet.den ^ nist0254Counts.totalTrials) *
      (nistCal0111Bet.den ^ nist1945Counts.totalTrials *
        nistCal0111Bet.den ^ nist0343Counts.totalTrials) =
      nistCal0111Bet.den ^ nistCombinedTotalTrials := by
    rw [← nat_pow_add, ← nat_pow_add, ← nat_pow_add]
    exact congrArg (fun e => nistCal0111Bet.den ^ e) rfl
  rw [hden] at hAll
  have hw : 427209645 * pow2Den nistCombinedWealthLB.exp ≤
      nistCombinedWealthLB.mant * pow2Num nistCombinedWealthLB.exp :=
    DyadicLBInt.geUnit_of_match rfl
  have hcal : nistCalibrationRunCode ∉ nistHoldoutRunCodes :=
    nat_not_mem_four (nat_ne_of_beq_false rfl) (nat_ne_of_beq_false rfl)
      (nat_ne_of_beq_false rfl) (nat_ne_of_beq_false rfl)
  have hblk : nistBlockedRunCode ∉ nistHoldoutRunCodes :=
    nat_not_mem_four (nat_ne_of_beq_false rfl) (nat_ne_of_beq_false rfl)
      (nat_ne_of_beq_false rfl) (nat_ne_of_beq_false rfl)
  exact ⟨hcal, hblk, rfl, rfl, nist_01_11_pef_admissible, hAll, hw,
    inv_bound_of_wealth_lb_unit hw (Nat.le_of_ble_eq_true rfl),
    fun W mixWeight hW =>
      lhv16Mixture_ville_bound nistCal0111Bet
        (biasedSettingCorners nistTauNum nistTauDen) (settingCornerDen nistTauDen)
        W nistCombinedTotalTrials 1 427209645 nist_01_11_pef_admissible mixWeight hW⟩

assert_zero_axioms nist_01_11_pef_admissible
assert_zero_axioms nist_01_11_factors_leBet
assert_zero_axioms negControl_bell16_biased_overBet_rejected
assert_zero_axioms nist_19_45_certificate
assert_zero_axioms nist_17_04_completeblind_certificate
assert_zero_axioms nist_02_54_certificate
assert_zero_axioms nist_03_43_certificate
assert_zero_axioms nist_negControl_lhv_biased_100M_certificate
assert_zero_axioms nist_combined_four_holdouts_certificate

end PhysProof.Validation.RawData.NistBell2015Cert
