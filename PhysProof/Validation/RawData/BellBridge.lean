import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.RawData.MicroKernel
import PhysProof.Validation.RawData.RawDataDischarge

/-! Raw-Data Bell Bridge — CI-only Mathlib bridge linking MicroKernel to BellTheorem.chsh_pointwise, Q/R DyadicLBInt, Finset binomial sums, and Hensen 2015 E4. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.RawData.BellBridge

open PhysProof.Validation.RawData.MicroKernel

def lhvSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem abs_lhvSign_le_one (b : Bool) : |lhvSign b| ≤ 1 := by
  cases b <;> simp [lhvSign]

def lhvVertexChshExpr (v : LhvVertex) : ℝ :=
  lhvSign v.a0 * lhvSign v.b0 +
  lhvSign v.a0 * lhvSign v.b1 +
  lhvSign v.a1 * lhvSign v.b0 -
  lhvSign v.a1 * lhvSign v.b1

theorem lhvVertex_chsh_bound_via_bellTheorem (v : LhvVertex) :
    |lhvVertexChshExpr v| ≤ 2 :=
  chsh_pointwise (lhvSign v.a0) (lhvSign v.a1) (lhvSign v.b0) (lhvSign v.b1)
    (abs_lhvSign_le_one v.a0) (abs_lhvSign_le_one v.a1)
    (abs_lhvSign_le_one v.b0) (abs_lhvSign_le_one v.b1)

theorem lhvVertex_chsh_eq_winCount (v : LhvVertex) :
    lhvVertexChshExpr v = 2 * (lhvWinCount v : ℝ) - 4 := by
  cases v with
  | mk a0 a1 b0 b1 =>
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      norm_num [lhvVertexChshExpr, lhvSign, lhvWinCount, allSettings, listSum, chshWin, lhvCorr]

theorem lhvVertex_winCount_le_three_via_chsh_pointwise (v : LhvVertex) :
    lhvWinCount v ≤ 3 := by
  have hbound : lhvVertexChshExpr v ≤ 2 := (abs_le.mp (lhvVertex_chsh_bound_via_bellTheorem v)).2
  rw [lhvVertex_chsh_eq_winCount] at hbound
  have hreal : (lhvWinCount v : ℝ) ≤ (3 : ℕ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp hreal

noncomputable def lhvVertexToModel (v : LhvVertex) : LocalHiddenVariableModel where
  Lam := Unit
  inst_meas := inferInstance
  mu := MeasureTheory.Measure.dirac ()
  prob := inferInstance
  A := fun a _ => if a = 0 then lhvSign v.a0 else lhvSign v.a1
  B := fun b _ => if b = 0 then lhvSign v.b0 else lhvSign v.b1
  A_measurable := fun _ => measurable_const
  B_measurable := fun _ => measurable_const
  A_bound := fun a _ => by
    split_ifs
    · exact abs_lhvSign_le_one v.a0
    · exact abs_lhvSign_le_one v.a1
  B_bound := fun b _ => by
    split_ifs
    · exact abs_lhvSign_le_one v.b0
    · exact abs_lhvSign_le_one v.b1

theorem lhvVertexToModel_chsh_eq (v : LhvVertex) :
    (lhvVertexToModel v).correlation 0 0 + (lhvVertexToModel v).correlation 0 1 +
    (lhvVertexToModel v).correlation 1 0 - (lhvVertexToModel v).correlation 1 1 =
      lhvVertexChshExpr v := by
  have hdir : ∀ c : ℝ, ∫ _ : Unit, c ∂MeasureTheory.Measure.dirac () = c := by
    intro c
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  unfold lhvVertexToModel LocalHiddenVariableModel.correlation lhvVertexChshExpr
  dsimp only
  simp only [↓reduceIte, one_ne_zero, hdir]

def dyadicToRat (d : DyadicLBInt) : ℚ :=
  (d.mant : ℚ) * (2 : ℚ) ^ d.exp

def dyadicToReal (d : DyadicLBInt) : ℝ :=
  (dyadicToRat d : ℝ)

theorem zpow_two_eq_pow2Num_div_pow2Den (e : Int) :
    (2 : ℚ) ^ e = (pow2Num e : ℚ) / (pow2Den e : ℚ) := by
  cases e with
  | ofNat n =>
    simp [pow2Num, pow2Den, fastPow2_eq_pow]
  | negSucc n =>
    simp [pow2Num, pow2Den, fastPow2_eq_pow, zpow_negSucc]

theorem dyadicToRat_eq_frac (d : DyadicLBInt) :
    dyadicToRat d = ((d.mant * pow2Num d.exp : Nat) : ℚ) / (pow2Den d.exp : ℚ) := by
  unfold dyadicToRat
  rw [zpow_two_eq_pow2Num_div_pow2Den]
  push_cast
  ring

theorem dyadicLBInt_le_iff_toRat (a b : DyadicLBInt) :
    DyadicLBInt.le a b ↔ dyadicToRat a ≤ dyadicToRat b := by
  rw [dyadicToRat_eq_frac, dyadicToRat_eq_frac]
  have ha_pos : (0 : ℚ) < (pow2Den a.exp : ℚ) := Nat.cast_pos.mpr (pow2Den_pos a.exp)
  have hb_pos : (0 : ℚ) < (pow2Den b.exp : ℚ) := Nat.cast_pos.mpr (pow2Den_pos b.exp)
  rw [div_le_div_iff₀ ha_pos hb_pos]
  unfold DyadicLBInt.le
  norm_cast

theorem dyadicToRat_mulExact (a b : DyadicLBInt) :
    dyadicToRat (DyadicLBInt.mulExact a b) = dyadicToRat a * dyadicToRat b := by
  unfold dyadicToRat DyadicLBInt.mulExact
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  push_cast
  ring

theorem dyadicToRat_powExact (base : DyadicLBInt) (n : Nat) :
    dyadicToRat (DyadicLBInt.powExact base n) = (dyadicToRat base) ^ n := by
  unfold dyadicToRat DyadicLBInt.powExact
  rw [mul_pow, ← zpow_natCast ((2 : ℚ) ^ base.exp) n, ← zpow_mul]
  push_cast
  rfl

theorem dyadicLBInt_mulLB_toRat_le (a b : DyadicLBInt) :
    dyadicToRat (DyadicLBInt.mulLB a b) ≤ dyadicToRat a * dyadicToRat b := by
  rw [← dyadicToRat_mulExact]
  exact (dyadicLBInt_le_iff_toRat _ _).mp (DyadicLBInt.mulLB_le a b)

theorem dyadicLBInt_powLB_toRat_le (base : DyadicLBInt) (n : Nat) (hn : n < 2 ^ 16) :
    dyadicToRat (DyadicLBInt.powLB base n) ≤ (dyadicToRat base) ^ n := by
  rw [← dyadicToRat_powExact]
  exact (dyadicLBInt_le_iff_toRat _ _).mp (DyadicLBInt.powLB_le base n hn)

theorem dyadicLBInt_mulLB_toReal_le (a b : DyadicLBInt) :
    dyadicToReal (DyadicLBInt.mulLB a b) ≤ dyadicToReal a * dyadicToReal b := by
  unfold dyadicToReal
  exact_mod_cast dyadicLBInt_mulLB_toRat_le a b

theorem dyadicLBInt_powLB_toReal_le (base : DyadicLBInt) (n : Nat) (hn : n < 2 ^ 16) :
    dyadicToReal (DyadicLBInt.powLB base n) ≤ (dyadicToReal base) ^ n := by
  unfold dyadicToReal
  exact_mod_cast dyadicLBInt_powLB_toRat_le base n hn

private theorem choose_step_down (n j : Nat) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    Nat.choose n j * j / (n - j + 1) = Nat.choose n (j - 1) := by
  have h1 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj1).symm
  have h2 : n - (j - 1) = n - j + 1 := by omega
  have hrec : Nat.choose n ((j - 1) + 1) * ((j - 1) + 1) =
      Nat.choose n (j - 1) * (n - (j - 1)) :=
    Nat.choose_succ_right_eq n (j - 1)
  rw [← h1, h2] at hrec
  rw [hrec]
  exact Nat.mul_div_cancel (Nat.choose n (j - 1)) (Nat.succ_pos (n - j))

theorem binomTailDown_eq_finset_sum :
    ∀ (rem n j p q acc : Nat),
      j ≤ n → rem ≤ j + 1 →
      binomTailDown rem n j (Nat.choose n j) p q acc =
        acc + ∑ i ∈ Finset.Icc (j + 1 - rem) j, Nat.choose n i * p ^ i * q ^ (n - i)
  | 0, _, j, _, _, acc, _, _ => by
    have hempty : Finset.Icc (j + 1 - 0) j = ∅ := by simp
    rw [hempty, Finset.sum_empty, Nat.add_zero]
    rfl
  | 1, n, j, p, q, acc, _, _ => by
    have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
    rw [hsub, Finset.Icc_self, Finset.sum_singleton]
    rfl
  | r + 2, n, j, p, q, acc, hjn, hrem => by
    have hj1 : 1 ≤ j := by omega
    have hj_prev_le : j - 1 ≤ n := Nat.le_trans (Nat.sub_le j 1) hjn
    have hrem_prev : r + 1 ≤ (j - 1) + 1 := by omega
    unfold binomTailDown
    rw [choose_step_down n j hj1 hjn]
    rw [binomTailDown_eq_finset_sum (r + 1) n (j - 1) p q
      (acc + Nat.choose n j * p ^ j * q ^ (n - j)) hj_prev_le hrem_prev]
    have hlo : (j - 1) + 1 - (r + 1) = j + 1 - (r + 2) := by omega
    have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
    rw [hlo]
    have hsum :
        ∑ i ∈ Finset.Icc (j + 1 - (r + 2)) j, Nat.choose n i * p ^ i * q ^ (n - i) =
        (∑ i ∈ Finset.Icc (j + 1 - (r + 2)) (j - 1), Nat.choose n i * p ^ i * q ^ (n - i)) +
          Nat.choose n j * p ^ j * q ^ (n - j) := by
      have htop : j + 1 - (r + 2) ≤ (j - 1) + 1 := by omega
      have hs := Finset.sum_Icc_succ_top htop (fun i => Nat.choose n i * p ^ i * q ^ (n - i))
      rw [hj_eq] at hs
      exact hs
    rw [hsum]
    ring

theorem binomTailNum_eq_finset_sum (n k p q : Nat) (hkn : k ≤ n) :
    binomTailNum n k p q =
      ∑ i ∈ Finset.Icc k n, Nat.choose n i * p ^ i * q ^ (n - i) := by
  simp only [binomTailNum, hkn, ↓reduceIte]
  have hrem : n - k + 1 ≤ n + 1 := by omega
  have hlo : n + 1 - (n - k + 1) = k := by omega
  have h := binomTailDown_eq_finset_sum (n - k + 1) n n p q 0 (Nat.le_refl n) hrem
  rw [Nat.choose_self, hlo, Nat.zero_add] at h
  exact h

def hensenFig4aCHSHRat : ℚ :=
  (46 - 7 : ℚ) / 53 + (63 - 16 : ℚ) / 79 + (46 - 16 : ℚ) / 62 - (10 - 41 : ℚ) / 51

def hensenFig4aCHSHReal : ℝ :=
  (hensenFig4aCHSHRat : ℝ)

theorem hensenFig4aCHSHRat_eq_micro :
    hensenFig4aCHSHRat = (hensenFig4a.chshNum : ℚ) / (hensenFig4a.chshDen : ℚ) := by
  norm_num [hensenFig4aCHSHRat, hensenFig4a, Fig4aCounts.chshNum, Fig4aCounts.chshDen,
    Fig4aCounts.n00, Fig4aCounts.n01, Fig4aCounts.n10, Fig4aCounts.n11]

private theorem binom_tail_real_le_of_nat (n k p q D num den : Nat)
    (hkn : k ≤ n) (hD : 0 < D) (hden : 0 < den)
    (hnat : binomTailNum n k p q * den ≤ num * D ^ n) :
    (∑ j ∈ Finset.Icc k n,
      (Nat.choose n j : ℝ) * ((p : ℝ) / (D : ℝ)) ^ j * ((q : ℝ) / (D : ℝ)) ^ (n - j)) ≤
      (num : ℝ) / (den : ℝ) := by
  rw [binomTailNum_eq_finset_sum n k p q hkn] at hnat
  have hreal :
      ((∑ j ∈ Finset.Icc k n, Nat.choose n j * p ^ j * q ^ (n - j) : Nat) : ℝ) * (den : ℝ) ≤
        (num : ℝ) * (D : ℝ) ^ n := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow] using h
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDn_pos : (0 : ℝ) < (D : ℝ) ^ n := pow_pos hD_pos n
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hrew :
      (∑ j ∈ Finset.Icc k n,
        (Nat.choose n j : ℝ) * ((p : ℝ) / (D : ℝ)) ^ j * ((q : ℝ) / (D : ℝ)) ^ (n - j)) =
      ((∑ j ∈ Finset.Icc k n, Nat.choose n j * p ^ j * q ^ (n - j) : Nat) : ℝ) / (D : ℝ) ^ n := by
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hpow : (D : ℝ) ^ j * (D : ℝ) ^ (n - j) = (D : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_pow, div_pow, ← hpow]
    ring
  rw [hrew, div_le_div_iff₀ hDn_pos hden_pos]
  exact hreal

theorem hensen2015_elkouss_wehner_real_p_le :
    (∑ j ∈ Finset.Icc 196 245,
      (Nat.choose 245 j : ℝ) * (300013 / 400000 : ℝ) ^ j * (99987 / 400000 : ℝ) ^ (245 - j)) ≤
      39175 / 1000000 := by
  have h := binom_tail_real_le_of_nat 245 196 300013 99987 400000 39175 1000000
    (by decide) (by decide) (by decide) hensen_elkouss_wehner_p_le
  simpa only [Nat.cast_ofNat] using h

theorem hensen2015_ville_wealth_real_bounds :
    (52367 / 10000 : ℝ) ≤ dyadicToReal hensenVilleWealthLB ∧
    dyadicToReal hensenVilleWealthLB ≤ (1092 / 1024 : ℝ) ^ 196 * (819 / 1024 : ℝ) ^ 49 ∧
    1 / dyadicToReal hensenVilleWealthLB ≤ 1910 / 10000 := by
  have hge_nat := hensen_ville_wealth_ge
  have hp_nat := hensen_ville_p_le
  have hden_pos : (0 : ℚ) < (pow2Den hensenVilleWealthLB.exp : ℚ) :=
    Nat.cast_pos.mpr (pow2Den_pos hensenVilleWealthLB.exp)
  have hge_rat : (52367 / 10000 : ℚ) ≤ dyadicToRat hensenVilleWealthLB := by
    rw [dyadicToRat_eq_frac, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 10000) hden_pos]
    have hq : ((52367 * pow2Den hensenVilleWealthLB.exp : Nat) : ℚ) ≤
        ((10000 * hensenVilleWealthLB.mant * pow2Num hensenVilleWealthLB.exp : Nat) : ℚ) := by
      exact_mod_cast hge_nat
    push_cast at hq ⊢
    linarith
  have hge_real : (52367 / 10000 : ℝ) ≤ dyadicToReal hensenVilleWealthLB := by
    unfold dyadicToReal
    have h := (Rat.cast_le (K := ℝ)).mpr hge_rat
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hsound_rat : dyadicToRat hensenVilleWealthLB ≤ dyadicToRat hensenVilleWealthExact :=
    (dyadicLBInt_le_iff_toRat _ _).mp hensen_ville_wealthLB_sound
  have hexact_rat :
      dyadicToRat hensenVilleWealthExact = (1092 / 1024 : ℚ) ^ 196 * (819 / 1024 : ℚ) ^ 49 := by
    unfold hensenVilleWealthExact hensenWinFactor hensenLossFactor hensenFig4a
    rw [dyadicToRat_mulExact, dyadicToRat_powExact, dyadicToRat_powExact]
    norm_num [dyadicToRat, Fig4aCounts.totalWins, Fig4aCounts.totalLosses]
  have hle_real : dyadicToReal hensenVilleWealthLB ≤ (1092 / 1024 : ℝ) ^ 196 * (819 / 1024 : ℝ) ^ 49 := by
    unfold dyadicToReal
    rw [hexact_rat] at hsound_rat
    have h := (Rat.cast_le (K := ℝ)).mpr hsound_rat
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  have hp_rat : 1 / dyadicToRat hensenVilleWealthLB ≤ 1910 / 10000 := by
    have hpos_rat : (0 : ℚ) < dyadicToRat hensenVilleWealthLB := by linarith
    rw [div_le_div_iff₀ hpos_rat (by norm_num : (0 : ℚ) < 10000)]
    rw [dyadicToRat_eq_frac]
    have hq : ((10000 * pow2Den hensenVilleWealthLB.exp : Nat) : ℚ) ≤
        ((1910 * hensenVilleWealthLB.mant * pow2Num hensenVilleWealthLB.exp : Nat) : ℚ) := by
      exact_mod_cast hp_nat
    have hmul : (10000 : ℚ) * (pow2Den hensenVilleWealthLB.exp : ℚ) ≤
        (1910 : ℚ) * ((hensenVilleWealthLB.mant * pow2Num hensenVilleWealthLB.exp : Nat) : ℚ) := by
      push_cast at hq ⊢
      linarith
    rw [one_mul, mul_div_assoc', le_div_iff₀ hden_pos]
    exact hmul
  have hp_real : 1 / dyadicToReal hensenVilleWealthLB ≤ 1910 / 10000 := by
    unfold dyadicToReal
    have h := (Rat.cast_le (K := ℝ)).mpr hp_rat
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  exact ⟨hge_real, hle_real, hp_real⟩

theorem hensen2015_e4_bell_violation_bridge (model : LocalHiddenVariableModel) :
    |model.correlation 0 0 + model.correlation 0 1 +
     model.correlation 1 0 - model.correlation 1 1| < hensenFig4aCHSHReal ∧
    (3 * hensenTauDen * hensenTauDen +
      12 * (hensenTauNum * hensenTauDen + hensenTauNum * hensenTauNum)) * hensenXiDen ≤
      hensenXiNum * (4 * hensenTauDen * hensenTauDen) ∧
    (∑ j ∈ Finset.Icc 196 245,
      (Nat.choose 245 j : ℝ) * (300013 / 400000 : ℝ) ^ j * (99987 / 400000 : ℝ) ^ (245 - j)) ≤
      39175 / 1000000 ∧
    IsSettingConditionalAdmissible hensenDyadicBet
      hensenTauNum hensenTauDen hensenXiNum hensenXiDen ∧
    (52367 / 10000 : ℝ) ≤ dyadicToReal hensenVilleWealthLB ∧
    dyadicToReal hensenVilleWealthLB ≤ (1092 / 1024 : ℝ) ^ 196 * (819 / 1024 : ℝ) ^ 49 ∧
    1 / dyadicToReal hensenVilleWealthLB ≤ 1910 / 10000 ∧
    (∀ (W : Nat) (mixWeight : List ChshOutcome → SettingCorner → LhvVertex → Nat),
      (∀ h, listSum (biasedSettingCorners hensenTauNum hensenTauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) →
      52367 * hitMass allChshOutcomes
        (lhvMixtureKernel hensenTauNum hensenTauDen mixWeight)
        (W * settingCornerDen hensenTauDen)
        (fun _ _ o => hensenDyadicBet.factor o.a o.b o.corr)
        hensenDyadicBet.den 245 [] 10000 52367 ≤
        10000 * (W * settingCornerDen hensenTauDen) ^ 245) := by
  have hchsh := chsh_inequality model
  have hS_gt : (2 : ℝ) < hensenFig4aCHSHReal := by
    unfold hensenFig4aCHSHReal hensenFig4aCHSHRat
    norm_num
  have hvb := hensen2015_ville_wealth_real_bounds
  exact ⟨lt_of_le_of_lt hchsh hS_gt,
    hensen_xi_ub_sound,
    hensen2015_elkouss_wehner_real_p_le,
    hensen_dyadicBet_admissible,
    hvb.1, hvb.2.1, hvb.2.2,
    fun W mixWeight hW =>
      lhvMixture_ville_bound hensenDyadicBet
        hensenTauNum hensenTauDen hensenXiNum hensenXiDen W 245 10000 52367
        hensen_dyadicBet_admissible mixWeight hW⟩

def hensen2015Provenance : RawDatasetProvenance where
  experimentName := "Hensen 2015 Loophole-Free Bell Test (Delft NV Centers, Fig. 4a E4)"
  doi := "10.1038/nature15759"
  sha256 := "c28eb0f075759aef620a0b2e00a70fd675ce712bc8214d11c103f5a3d29492c0"
  licenseSpdx := "4TU-General-Terms-2016 (external DOI/SHA-256 reference only; zero raw data bundled)"
  publishedCountSummary := "arXiv:1508.05949 Fig. 4a counts: (46,7), (63,16), (46,16), (10,41); n=245, k=196, S=2.4225"
  rawArchiveUrl := "https://doi.org/10.4121/uuid:6e19e9b2-4a2d-40b5-8dd3-a660bf3c0a31"
  trialCount := 245
  dataReleaseTimestampUtc := 1445385600
  zeroBundledRawData := true

def hensen2015Assumptions : PhysicalAssumptions where
  spacelikeSeparated := true
  rngBiasBound := 108 / 10000000
  heraldingFilterKernelChecked := false
  fairSamplingScope := "event-ready two-photon heralding at location C (SI Sec. E/K); 245 heralded trials"
  parserSpecHash := "hensen2015-si-ek-integer-window-v1"

def hensen2015RawDataDischarge : RawDataDischarge where
  provenance := hensen2015Provenance
  provenanceSha256Valid := rfl
  provenanceDoiNonEmpty := rfl
  zeroBundledRawDataValid := rfl
  assumptions := hensen2015Assumptions
  externalIngestionDisclosed := fun _ => rfl
  causalStatus := CausalStatus.RetrospectiveCanonical
  causalStatusValid := rfl
  analysisCommitTimestampUtc := 1775001600
  preReg := none
  retrospectiveRequiresReleased := fun _ => by decide
  prospectiveRequiresPreReg := fun h => by cases h
  bet := hensenDyadicBet
  tauNum := hensenTauNum
  tauDen := hensenTauDen
  tauDen_pos := by norm_num [hensenTauDen]
  tau_bound_valid := by norm_num [hensenTauNum, hensenTauDen]
  rngBiasBound_eq := by norm_num [hensen2015Assumptions, hensenTauNum, hensenTauDen]
  xiNum := hensenXiNum
  xiDen := hensenXiDen
  xiDen_pos := by norm_num [hensenXiDen]
  xi_le_one := by norm_num [hensenXiNum, hensenXiDen]
  xi_lt_one := by norm_num [hensenXiNum, hensenXiDen]
  xi_ub_sound := hensen_xi_ub_sound
  admissible := hensen_dyadicBet_admissible
  bet_winOnly := fun a b corr => by cases a <;> cases b <;> cases corr <;> rfl
  nTrials := hensenFig4a.totalTrials
  kWins := hensenFig4a.totalWins
  kWins_le_nTrials := by decide
  trialCount_eq := rfl
  tailBoundNum := 39175
  tailBoundDen := 1000000
  tailBoundDen_pos := by norm_num
  fixedHorizonPBound := 39175 / 1000000
  fixedHorizonPBound_eq := by norm_num
  fixedHorizonPBound_pos := by norm_num
  fixedHorizonPBound_lt_one := by norm_num
  fixedHorizonRejection := hensen_elkouss_wehner_p_le
  villeWealthLB := hensenVilleWealthLB
  villeWealthExact := hensenVilleWealthExact
  winFactor := hensenWinFactor
  lossFactor := hensenLossFactor
  winFactor_eq := rfl
  lossFactor_eq := rfl
  villeWealthExact_eq := rfl
  villeWealthLB_sound := hensen_ville_wealthLB_sound
  villeThreshNum := 52367
  villeThreshDen := 10000
  villeThreshNum_pos := by norm_num
  villeThreshDen_pos := by norm_num
  anytimeVillePBound := 1910 / 10000
  anytimeVillePBound_pos := by norm_num
  anytimeVillePBound_le_one := by norm_num
  villeWealthExceeds := hensen_ville_wealth_ge
  anytimeVillePBound_ge := by norm_num

def hensen2015E4Core : E4DischargeCore :=
  hensen2015RawDataDischarge.toE4Core (by decide)

theorem hensen2015E4Core_locked_and_e4 :
    hensen2015E4Core.causalStatus = CausalStatus.RetrospectiveCanonical ∧
    hensen2015E4Core.isSyntheticFixture = false ∧
    hensen2015E4Core.nullModelKernelChecked = true ∧
    hensen2015E4Core.etier = EmpiricalTier.E4RawKernel ∧
    hensen2015E4Core.etier.code = 4 ∧
    hensen2015E4Core.effectiveEpistemicClass =
      "class_a_raw_kernel_conditional_ingestion" ∧
    hensen2015E4Core.offKernelReductionScope = "" ∧
    hensen2015E4Core.heraldingFilterKernelChecked = false ∧
    isNonEmptyScope hensen2015E4Core.externalIngestionScope = true ∧
    hensen2015E4Core.provenance.zeroBundledRawData = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

assert_no_sorry lhvVertex_chsh_bound_via_bellTheorem
assert_no_sorry lhvVertex_winCount_le_three_via_chsh_pointwise
assert_no_sorry dyadicLBInt_le_iff_toRat
assert_no_sorry dyadicLBInt_mulLB_toRat_le
assert_no_sorry dyadicLBInt_powLB_toRat_le
assert_no_sorry binomTailNum_eq_finset_sum
assert_no_sorry hensen2015_elkouss_wehner_real_p_le
assert_no_sorry hensen2015_ville_wealth_real_bounds
assert_no_sorry hensen2015_e4_bell_violation_bridge

assert_pure_kernel lhvVertex_chsh_bound_via_bellTheorem
assert_pure_kernel lhvVertex_chsh_eq_winCount
assert_pure_kernel lhvVertex_winCount_le_three_via_chsh_pointwise
assert_pure_kernel lhvVertexToModel_chsh_eq
assert_pure_kernel dyadicLBInt_le_iff_toRat
assert_pure_kernel dyadicLBInt_mulLB_toRat_le
assert_pure_kernel dyadicLBInt_powLB_toRat_le
assert_pure_kernel dyadicLBInt_mulLB_toReal_le
assert_pure_kernel dyadicLBInt_powLB_toReal_le
assert_pure_kernel binomTailNum_eq_finset_sum
assert_pure_kernel hensenFig4aCHSHRat_eq_micro
assert_pure_kernel hensen2015_elkouss_wehner_real_p_le
assert_pure_kernel hensen2015_ville_wealth_real_bounds
assert_pure_kernel hensen2015_e4_bell_violation_bridge
assert_pure_kernel hensen2015RawDataDischarge
assert_pure_kernel hensen2015E4Core
assert_pure_kernel hensen2015E4Core_locked_and_e4

end PhysProof.Validation.RawData.BellBridge
