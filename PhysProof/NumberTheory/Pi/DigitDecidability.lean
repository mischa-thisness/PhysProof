import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Foundations.ComputableAnalysis.ComputableReal
import PhysProof.Foundations.Probability.MartinLofRandomness
import PhysProof.NumberTheory.Pi.BorelNormality
import PhysProof.Util.AssertPureKernel

/-! Digit Decidability & Randomness Duality of π — Run bounds, decidability, ML non-randomness. -/

namespace PhysProof.NumberTheory.Pi

open Finset Filter Topology

private lemma wordVal_const_zero (b L : ℕ) (hb : 0 < b) :
    wordVal b (fun _ : Fin L => (⟨0, hb⟩ : Fin b)) = 0 := by
  unfold wordVal
  simp

private lemma wordVal_const_pred (b : ℕ) (hb : 1 ≤ b) :
    ∀ L : ℕ, wordVal b (fun _ : Fin L => (⟨b - 1, by omega⟩ : Fin b)) = b ^ L - 1
  | 0 => by simp [wordVal]
  | L + 1 => by
    rw [wordVal_succ]
    have ih := wordVal_const_pred b hb L
    change (b - 1) * b ^ L + wordVal b (fun _ : Fin L => (⟨b - 1, by omega⟩ : Fin b)) =
      b ^ (L + 1) - 1
    rw [ih]
    have hpow : 1 ≤ b ^ L := Nat.one_le_pow L b (by omega)
    have hmul : (b - 1) * b ^ L + b ^ L = b ^ (L + 1) := by
      calc (b - 1) * b ^ L + b ^ L = ((b - 1) + 1) * b ^ L := by ring
        _ = b * b ^ L := by rw [Nat.sub_add_cancel hb]
        _ = b ^ (L + 1) := (pow_succ' b L).symm
    omega

theorem zeroRun_iff_fract_lt {b : ℕ} (hb : 0 < b) (α : ℝ) (n L : ℕ) :
    (∀ i : ℕ, i < L → baseDigit b α (n + i) = 0) ↔
      Int.fract ((b : ℝ) ^ n * α) < 1 / (b : ℝ) ^ L := by
  let w : Fin L → Fin b := fun _ => ⟨0, hb⟩
  have hiff := wordMatches_iff_fract_mem_Ico hb α w n
  rw [wordVal_const_zero b L hb] at hiff
  simp only [Nat.cast_zero, zero_div, zero_add] at hiff
  have hwm : wordMatches b α w n ↔ ∀ i : ℕ, i < L → baseDigit b α (n + i) = 0 := by
    unfold wordMatches
    constructor
    · intro h i hi; exact h ⟨i, hi⟩
    · intro h i; exact h i.1 i.2
  rw [← hwm, hiff]
  exact ⟨fun h => h.2, fun h => ⟨Int.fract_nonneg _, h⟩⟩

theorem maxDigitRun_iff_fract_ge {b : ℕ} (hb : 2 ≤ b) (α : ℝ) (n L : ℕ) :
    (∀ i : ℕ, i < L → baseDigit b α (n + i) = b - 1) ↔
      1 - 1 / (b : ℝ) ^ L ≤ Int.fract ((b : ℝ) ^ n * α) := by
  have hb0 : 0 < b := by omega
  have hb1 : 1 ≤ b := by omega
  let w : Fin L → Fin b := fun _ => ⟨b - 1, by omega⟩
  have hiff := wordMatches_iff_fract_mem_Ico hb0 α w n
  rw [wordVal_const_pred b hb1 L] at hiff
  have hpow_ge : 1 ≤ b ^ L := Nat.one_le_pow L b hb0
  have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  have hcast : ((b ^ L - 1 : ℕ) : ℝ) = (b : ℝ) ^ L - 1 := by
    rw [Nat.cast_sub hpow_ge]
    push_cast
    rfl
  rw [hcast] at hiff
  have hlo_eq : ((b : ℝ) ^ L - 1) / (b : ℝ) ^ L = 1 - 1 / (b : ℝ) ^ L := by
    field_simp [hbL_pos.ne']
  have hhi_eq : ((b : ℝ) ^ L - 1 + 1) / (b : ℝ) ^ L = 1 := by
    field_simp [hbL_pos.ne']
    ring
  rw [hlo_eq, hhi_eq] at hiff
  have hwm : wordMatches b α w n ↔ ∀ i : ℕ, i < L → baseDigit b α (n + i) = b - 1 := by
    unfold wordMatches
    constructor
    · intro h i hi; exact h ⟨i, hi⟩
    · intro h i; exact h i.1 i.2
  rw [← hwm, hiff]
  exact ⟨fun h => h.1, fun h => ⟨h, Int.fract_lt_one _⟩⟩

private lemma rpow_pow_nat_eq (b : ℕ) (n : ℕ) (r : ℝ) :
    (((b ^ n : ℕ) : ℝ) ^ r) = (b : ℝ) ^ (r * (n : ℝ)) := by
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  push_cast
  rw [← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_mul hb_nn, mul_comm]

theorem tableMakersDilemma_defeat_zeroRun {b : ℕ} (hb : 2 ≤ b) {α M C : ℝ}
    (hα : HasEffectiveIrrationalityBound α M C) {K : ℕ} (hK : 1 ≤ C * (b : ℝ) ^ K)
    (n L : ℕ) (hrun : ∀ i : ℕ, i < L → baseDigit b α (n + i) = 0) :
    (L : ℝ) < (M - 1) * (n : ℝ) + (K : ℝ) := by
  have hb0 : 0 < b := by omega
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hfract := (zeroRun_iff_fract_lt hb0 α n L).mp hrun
  have hdist_le : Real.distInt ((b : ℝ) ^ n * α) < 1 / (b : ℝ) ^ L := by
    rw [← Real.distInt_fract]
    calc Real.distInt (Int.fract ((b : ℝ) ^ n * α))
        ≤ |Int.fract ((b : ℝ) ^ n * α)| := Real.distInt_le_abs _
      _ = Int.fract ((b : ℝ) ^ n * α) := abs_of_nonneg (Int.fract_nonneg _)
      _ < 1 / (b : ℝ) ^ L := hfract
  have hq : 1 ≤ b ^ n := Nat.one_le_pow n b hb0
  have hdist_ge := hα.distInt_nat_mul_ge hq
  have hcast_q : ((b ^ n : ℕ) : ℝ) * α = (b : ℝ) ^ n * α := by push_cast; rfl
  rw [hcast_q, rpow_pow_nat_eq b n (M - 1)] at hdist_ge
  have hlt : C / (b : ℝ) ^ ((M - 1) * (n : ℝ)) < 1 / (b : ℝ) ^ L :=
    lt_of_le_of_lt hdist_ge hdist_le
  have hden1 : 0 < (b : ℝ) ^ ((M - 1) * (n : ℝ)) := Real.rpow_pos_of_pos hb_pos _
  have hden2 : 0 < (b : ℝ) ^ L := pow_pos hb_pos L
  have hmul : C * (b : ℝ) ^ L < (b : ℝ) ^ ((M - 1) * (n : ℝ)) := by
    have := (div_lt_div_iff₀ hden1 hden2).mp hlt
    linarith
  have hpow_lt : (b : ℝ) ^ (L : ℝ) < (b : ℝ) ^ ((M - 1) * (n : ℝ) + (K : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_add hb_pos, Real.rpow_natCast]
    have hbK_pos : 0 < (b : ℝ) ^ K := pow_pos hb_pos K
    have hstep : (b : ℝ) ^ L ≤ C * (b : ℝ) ^ K * (b : ℝ) ^ L := by nlinarith
    have hstep2 : C * (b : ℝ) ^ K * (b : ℝ) ^ L = (b : ℝ) ^ K * (C * (b : ℝ) ^ L) := by ring
    have hstep3 : (b : ℝ) ^ K * (C * (b : ℝ) ^ L) <
        (b : ℝ) ^ K * (b : ℝ) ^ ((M - 1) * (n : ℝ)) := mul_lt_mul_of_pos_left hmul hbK_pos
    linarith
  exact (Real.rpow_lt_rpow_left_iff hb1).mp hpow_lt

theorem tableMakersDilemma_defeat_maxDigitRun {b : ℕ} (hb : 2 ≤ b) {α M C : ℝ}
    (hα : HasEffectiveIrrationalityBound α M C) {K : ℕ} (hK : 1 ≤ C * (b : ℝ) ^ K)
    (n L : ℕ) (hrun : ∀ i : ℕ, i < L → baseDigit b α (n + i) = b - 1) :
    (L : ℝ) ≤ (M - 1) * (n : ℝ) + (K : ℝ) := by
  have hb0 : 0 < b := by omega
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hfract := (maxDigitRun_iff_fract_ge hb α n L).mp hrun
  have hdist_le : Real.distInt ((b : ℝ) ^ n * α) ≤ 1 / (b : ℝ) ^ L := by
    rw [← Real.distInt_fract]
    calc Real.distInt (Int.fract ((b : ℝ) ^ n * α))
        ≤ |Int.fract ((b : ℝ) ^ n * α) - (1 : ℤ)| := Real.distInt_le_abs_sub_int _ 1
      _ = 1 - Int.fract ((b : ℝ) ^ n * α) := by
        rw [Int.cast_one, abs_of_neg (by linarith [Int.fract_lt_one ((b : ℝ) ^ n * α)])]
        ring
      _ ≤ 1 / (b : ℝ) ^ L := by linarith
  have hq : 1 ≤ b ^ n := Nat.one_le_pow n b hb0
  have hdist_ge := hα.distInt_nat_mul_ge hq
  have hcast_q : ((b ^ n : ℕ) : ℝ) * α = (b : ℝ) ^ n * α := by push_cast; rfl
  rw [hcast_q, rpow_pow_nat_eq b n (M - 1)] at hdist_ge
  have hle : C / (b : ℝ) ^ ((M - 1) * (n : ℝ)) ≤ 1 / (b : ℝ) ^ L :=
    le_trans hdist_ge hdist_le
  have hden1 : 0 < (b : ℝ) ^ ((M - 1) * (n : ℝ)) := Real.rpow_pos_of_pos hb_pos _
  have hden2 : 0 < (b : ℝ) ^ L := pow_pos hb_pos L
  have hmul : C * (b : ℝ) ^ L ≤ (b : ℝ) ^ ((M - 1) * (n : ℝ)) := by
    have := (div_le_div_iff₀ hden1 hden2).mp hle
    linarith
  have hpow_le : (b : ℝ) ^ (L : ℝ) ≤ (b : ℝ) ^ ((M - 1) * (n : ℝ) + (K : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_add hb_pos, Real.rpow_natCast]
    have hbK_pos : 0 < (b : ℝ) ^ K := pow_pos hb_pos K
    have hstep : (b : ℝ) ^ L ≤ C * (b : ℝ) ^ K * (b : ℝ) ^ L := by nlinarith
    have hstep2 : C * (b : ℝ) ^ K * (b : ℝ) ^ L = (b : ℝ) ^ K * (C * (b : ℝ) ^ L) := by ring
    have hstep3 : (b : ℝ) ^ K * (C * (b : ℝ) ^ L) ≤
        (b : ℝ) ^ K * (b : ℝ) ^ ((M - 1) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hmul hbK_pos.le
    linarith
  exact (Real.rpow_le_rpow_left_iff hb1).mp hpow_le

theorem tableMakersDilemma_defeat {b : ℕ} (hb : 2 ≤ b) {α M C : ℝ}
    (hα : HasEffectiveIrrationalityBound α M C) :
    ∃ K : ℕ, ∀ (n L : ℕ),
      ((∀ i : ℕ, i < L → baseDigit b α (n + i) = 0) ∨
        (∀ i : ℕ, i < L → baseDigit b α (n + i) = b - 1)) →
      (L : ℝ) ≤ (M - 1) * (n : ℝ) + (K : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (C⁻¹)
  have hpow_ge : (K : ℝ) ≤ (b : ℝ) ^ K := by
    have hnat : ∀ m : ℕ, m ≤ b ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
        calc k + 1 ≤ b ^ k + b ^ k := by omega
          _ = 2 * b ^ k := by ring
          _ ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hb
          _ = b ^ (k + 1) := (pow_succ' b k).symm
    exact_mod_cast hnat K
  have hCK : 1 ≤ C * (b : ℝ) ^ K := by
    have h := mul_lt_mul_of_pos_left (lt_of_lt_of_le hK hpow_ge) hα.1
    rw [mul_inv_cancel₀ hα.1.ne'] at h
    exact h.le
  refine ⟨K, fun n L hrun => ?_⟩
  rcases hrun with h0 | hmax
  · exact (tableMakersDilemma_defeat_zeroRun hb hα hCK n L h0).le
  · exact tableMakersDilemma_defeat_maxDigitRun hb hα hCK n L hmax

theorem tableMakersDilemma_defeat_nat {b Mnat K : ℕ} (hb : 2 ≤ b) {α M C : ℝ}
    (hα : HasEffectiveIrrationalityBound α M C) (hM : M ≤ (Mnat : ℝ))
    (hK : 1 ≤ C * (b : ℝ) ^ K) (n L : ℕ)
    (hrun : (∀ i : ℕ, i < L → baseDigit b α (n + i) = 0) ∨
      (∀ i : ℕ, i < L → baseDigit b α (n + i) = b - 1)) :
    L ≤ (Mnat - 1) * n + K := by
  have hreal : (L : ℝ) ≤ (M - 1) * (n : ℝ) + (K : ℝ) := by
    rcases hrun with h0 | hmax
    · exact (tableMakersDilemma_defeat_zeroRun hb hα hK n L h0).le
    · exact tableMakersDilemma_defeat_maxDigitRun hb hα hK n L hmax
  have hM1 : 1 ≤ Mnat := by
    have : (2 : ℝ) ≤ (Mnat : ℝ) := le_trans hα.2.1 hM
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (Mnat : ℝ))
  have hcast : ((Mnat - 1 : ℕ) : ℝ) = (Mnat : ℝ) - 1 := by
    rw [Nat.cast_sub hM1, Nat.cast_one]
  have hle : (L : ℝ) ≤ (((Mnat - 1) * n + K : ℕ) : ℝ) := by
    push_cast
    rw [hcast]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact_mod_cast hle

def ratBaseDigit (b : ℕ) (q : ℚ) (n : ℕ) : ℕ :=
  (⌊(b : ℚ) ^ (n + 1) * q⌋ - (b : ℤ) * ⌊(b : ℚ) ^ n * q⌋).toNat

theorem baseDigit_eq_floor_sub_mul_floor {b : ℕ} (hb : 0 < b) (α : ℝ) (n : ℕ) :
    baseDigit b α n =
      (⌊(b : ℝ) ^ (n + 1) * α⌋ - (b : ℤ) * ⌊(b : ℝ) ^ n * α⌋).toNat := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hrew : (b : ℝ) * Int.fract ((b : ℝ) ^ n * α) =
      (b : ℝ) ^ (n + 1) * α - (((b : ℤ) * ⌊(b : ℝ) ^ n * α⌋ : ℤ) : ℝ) := by
    rw [Int.fract, pow_succ']
    push_cast
    ring
  have hfl : ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * α)⌋ =
      ⌊(b : ℝ) ^ (n + 1) * α⌋ - (b : ℤ) * ⌊(b : ℝ) ^ n * α⌋ := by
    rw [hrew, Int.floor_sub_intCast]
  unfold baseDigit
  have hnn : 0 ≤ (b : ℝ) * Int.fract ((b : ℝ) ^ n * α) :=
    mul_nonneg hbpos.le (Int.fract_nonneg _)
  have hcast : ((⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * α)⌋₊ : ℕ) : ℤ) =
      ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * α)⌋ :=
    Int.natCast_floor_eq_floor hnn
  rw [← hfl, ← hcast, Int.toNat_natCast]

private lemma floor_eq_of_abs_sub_lt_distInt {u v : ℝ} (h : |u - v| < Real.distInt u) :
    ⌊v⌋ = ⌊u⌋ := by
  have h1 : Real.distInt u ≤ u - (⌊u⌋ : ℝ) := by
    have := Real.distInt_le_abs_sub_int u ⌊u⌋
    rwa [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le u))] at this
  have h2 : Real.distInt u ≤ ((⌊u⌋ : ℝ) + 1) - u := by
    have := Real.distInt_le_abs_sub_int u (⌊u⌋ + 1)
    rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith [Int.lt_floor_add_one u])] at this
    linarith
  rw [abs_lt] at h
  rw [Int.floor_eq_iff]
  exact ⟨by linarith, by linarith⟩

theorem ratBaseDigit_eq_baseDigit_of_approx {b : ℕ} (hb : 2 ≤ b) {α M C : ℝ}
    (hα : HasEffectiveIrrationalityBound α M C) (q : ℚ) (n : ℕ)
    (herr : |α - (q : ℝ)| < C / ((b : ℝ) ^ (n + 1)) ^ M) :
    ratBaseDigit b q n = baseDigit b α n := by
  have hb0 : 0 < b := by omega
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hfloor_eq : ∀ m : ℕ, m ≤ n + 1 →
      ⌊(b : ℚ) ^ m * q⌋ = ⌊(b : ℝ) ^ m * α⌋ := by
    intro m hm
    have hq_pos : 1 ≤ b ^ m := Nat.one_le_pow m b hb0
    have hdist := hα.distInt_nat_mul_ge hq_pos
    have hcast_m : ((b ^ m : ℕ) : ℝ) = (b : ℝ) ^ m := by push_cast; rfl
    rw [hcast_m] at hdist
    have hbm_pos : 0 < (b : ℝ) ^ m := pow_pos hb_pos m
    have hbn1_pos : 0 < (b : ℝ) ^ (n + 1) := pow_pos hb_pos (n + 1)
    have hpow_le : ((b : ℝ) ^ m) ^ M ≤ ((b : ℝ) ^ (n + 1)) ^ M := by
      apply Real.rpow_le_rpow hbm_pos.le
      · exact pow_le_pow_right₀ hb1 hm
      · linarith [hα.2.1]
    have hlt : |(b : ℝ) ^ m * α - (b : ℝ) ^ m * (q : ℝ)| <
        Real.distInt ((b : ℝ) ^ m * α) := by
      have hfactor : |(b : ℝ) ^ m * α - (b : ℝ) ^ m * (q : ℝ)| =
          (b : ℝ) ^ m * |α - (q : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_pos hbm_pos]
      rw [hfactor]
      have hpow_split : ((b : ℝ) ^ m) ^ M = ((b : ℝ) ^ m) ^ (M - 1) * (b : ℝ) ^ m := by
        rw [← Real.rpow_add_one hbm_pos.ne', sub_add_cancel]
      have hstep : (b : ℝ) ^ m * |α - (q : ℝ)| < C / ((b : ℝ) ^ m) ^ (M - 1) := by
        calc (b : ℝ) ^ m * |α - (q : ℝ)|
            < (b : ℝ) ^ m * (C / ((b : ℝ) ^ (n + 1)) ^ M) :=
              mul_lt_mul_of_pos_left herr hbm_pos
          _ ≤ (b : ℝ) ^ m * (C / ((b : ℝ) ^ m) ^ M) := by
              apply mul_le_mul_of_nonneg_left _ hbm_pos.le
              exact div_le_div_of_nonneg_left hα.1.le (Real.rpow_pos_of_pos hbm_pos M) hpow_le
          _ = C / ((b : ℝ) ^ m) ^ (M - 1) := by
              rw [hpow_split]
              field_simp [hbm_pos.ne', (Real.rpow_pos_of_pos hbm_pos (M - 1)).ne']
      exact lt_of_lt_of_le hstep hdist
    have hflR := floor_eq_of_abs_sub_lt_distInt hlt
    have hcast_fl : (⌊(b : ℚ) ^ m * q⌋ : ℤ) = ⌊((b : ℚ) ^ m * q : ℚ)⌋ := rfl
    have hq_cast : (((b : ℚ) ^ m * q : ℚ) : ℝ) = (b : ℝ) ^ m * (q : ℝ) := by
      push_cast; rfl
    have hfl_rat : ⌊(b : ℚ) ^ m * q⌋ = ⌊(b : ℝ) ^ m * (q : ℝ)⌋ := by
      rw [← hq_cast]
      exact (Int.floor_eq_iff.mpr (by
        have h1 := Int.floor_le ((b : ℚ) ^ m * q)
        have h2 := Int.lt_floor_add_one ((b : ℚ) ^ m * q)
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)).symm
    rw [hfl_rat, hflR]
  rw [baseDigit_eq_floor_sub_mul_floor hb0 α n]
  unfold ratBaseDigit
  rw [hfloor_eq (n + 1) le_rfl, hfloor_eq n (Nat.le_succ n)]

def totalBaseDigit (b Mnat C₀ : ℕ) (x : ComputableReal) (n : ℕ) : ℕ :=
  ratBaseDigit b (x.approx (C₀ * b ^ (Mnat * (n + 1)))) n

theorem totalBaseDigit_eq_baseDigit {b Mnat C₀ : ℕ} (hb : 2 ≤ b)
    (x : ComputableReal) {M C : ℝ} (hα : HasEffectiveIrrationalityBound x.toReal M C)
    (hM : M ≤ (Mnat : ℝ)) (hC₀ : 1 ≤ C * (C₀ : ℝ)) (n : ℕ) :
    totalBaseDigit b Mnat C₀ x n = baseDigit b x.toReal n := by
  unfold totalBaseDigit
  refine ratBaseDigit_eq_baseDigit_of_approx hb hα _ n ?_
  set k : ℕ := C₀ * b ^ (Mnat * (n + 1))
  have heb := x.error_bound k
  have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := by nlinarith [hα.1]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hbn1_ge : (1 : ℝ) ≤ (b : ℝ) ^ (n + 1) := one_le_pow₀ hb1
  have hpow_le : ((b : ℝ) ^ (n + 1)) ^ M ≤ (b : ℝ) ^ (Mnat * (n + 1)) := by
    calc ((b : ℝ) ^ (n + 1)) ^ M
        ≤ ((b : ℝ) ^ (n + 1)) ^ (Mnat : ℝ) := Real.rpow_le_rpow_of_exponent_le hbn1_ge hM
      _ = ((b : ℝ) ^ (n + 1)) ^ Mnat := Real.rpow_natCast _ Mnat
      _ = (b : ℝ) ^ (Mnat * (n + 1)) := by rw [← pow_mul, mul_comm]
  have hk_cast : (k : ℝ) = (C₀ : ℝ) * (b : ℝ) ^ (Mnat * (n + 1)) := by
    dsimp only [k]; push_cast; rfl
  have hk_pos : 0 < (k : ℝ) := by rw [hk_cast]; positivity
  have hlt1 : 1 / ((k : ℝ) + 1) < 1 / (k : ℝ) :=
    one_div_lt_one_div_of_lt hk_pos (by linarith)
  have hle2 : 1 / (k : ℝ) ≤ C / ((b : ℝ) ^ (n + 1)) ^ M := by
    rw [hk_cast, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (pow_pos hb_pos _) M)]
    have hmul := mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hα.1.le hC₀_pos.le)
    have h1 : ((b : ℝ) ^ (n + 1)) ^ M ≤ (C * (C₀ : ℝ)) * ((b : ℝ) ^ (n + 1)) ^ M := by
      have hp : 0 ≤ ((b : ℝ) ^ (n + 1)) ^ M := (Real.rpow_pos_of_pos (pow_pos hb_pos _) M).le
      nlinarith
    linarith
  exact lt_of_le_of_lt heb (lt_of_lt_of_le hlt1 hle2)

def polynomialLookaheadDepth (Mnat K n : ℕ) : ℕ :=
  Mnat * (n + 1) + K + 1

theorem polynomial_lookahead_digit_decidability {b Mnat K : ℕ} (hb : 2 ≤ b)
    {α M C : ℝ} (hα : HasEffectiveIrrationalityBound α M C)
    (hM : M ≤ (Mnat : ℝ)) (hK : 1 ≤ C * (b : ℝ) ^ K)
    (approx : ℕ → ℚ)
    (happrox : ∀ L : ℕ, |α - (approx L : ℝ)| ≤ 1 / (b : ℝ) ^ L) (n : ℕ) :
    ratBaseDigit b (approx (polynomialLookaheadDepth Mnat K n)) n = baseDigit b α n := by
  refine ratBaseDigit_eq_baseDigit_of_approx hb hα _ n ?_
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hbn1_ge : (1 : ℝ) ≤ (b : ℝ) ^ (n + 1) := one_le_pow₀ hb1.le
  have hpow_le : ((b : ℝ) ^ (n + 1)) ^ M ≤ (b : ℝ) ^ (Mnat * (n + 1)) := by
    calc ((b : ℝ) ^ (n + 1)) ^ M
        ≤ ((b : ℝ) ^ (n + 1)) ^ (Mnat : ℝ) := Real.rpow_le_rpow_of_exponent_le hbn1_ge hM
      _ = ((b : ℝ) ^ (n + 1)) ^ Mnat := Real.rpow_natCast _ Mnat
      _ = (b : ℝ) ^ (Mnat * (n + 1)) := by rw [← pow_mul, mul_comm]
  have herr := happrox (polynomialLookaheadDepth Mnat K n)
  unfold polynomialLookaheadDepth at herr
  have hlt : 1 / (b : ℝ) ^ (Mnat * (n + 1) + K + 1) < C / ((b : ℝ) ^ (n + 1)) ^ M := by
    rw [div_lt_div_iff₀ (pow_pos hb_pos _) (Real.rpow_pos_of_pos (pow_pos hb_pos _) M)]
    have hpow_exp : (b : ℝ) ^ (Mnat * (n + 1) + K + 1) =
        (b : ℝ) ^ (Mnat * (n + 1)) * (b : ℝ) ^ K * (b : ℝ) := by
      rw [pow_add, pow_add, pow_one]
    rw [hpow_exp]
    have h1 : ((b : ℝ) ^ (n + 1)) ^ M ≤ C * (b : ℝ) ^ K * (b : ℝ) ^ (Mnat * (n + 1)) := by
      have hp : 0 ≤ ((b : ℝ) ^ (n + 1)) ^ M := (Real.rpow_pos_of_pos (pow_pos hb_pos _) M).le
      have h2 : ((b : ℝ) ^ (n + 1)) ^ M ≤ (C * (b : ℝ) ^ K) * ((b : ℝ) ^ (n + 1)) ^ M := by
        nlinarith
      have h3 : (C * (b : ℝ) ^ K) * ((b : ℝ) ^ (n + 1)) ^ M ≤
          (C * (b : ℝ) ^ K) * (b : ℝ) ^ (Mnat * (n + 1)) :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hα.1.le (pow_nonneg hb_pos.le K))
      linarith
    have hpos_prod : 0 < C * ((b : ℝ) ^ (Mnat * (n + 1)) * (b : ℝ) ^ K) :=
      mul_pos hα.1 (mul_pos (pow_pos hb_pos _) (pow_pos hb_pos _))
    have hstrict : C * ((b : ℝ) ^ (Mnat * (n + 1)) * (b : ℝ) ^ K) * 1 <
        C * ((b : ℝ) ^ (Mnat * (n + 1)) * (b : ℝ) ^ K) * (b : ℝ) :=
      mul_lt_mul_of_pos_left hb1 hpos_prod
    linarith
  exact lt_of_le_of_lt herr hlt

private lemma alternating_rat_sum_bounds (a : ℕ → ℚ) (hnn : ∀ k, 0 ≤ a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) :
    ∀ d : ℕ, 0 ≤ ∑ k ∈ Finset.range d, (-1 : ℚ) ^ k * a k ∧
      ∑ k ∈ Finset.range d, (-1 : ℚ) ^ k * a k ≤ a 0 := by
  intro d
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    match d with
    | 0 => exact ⟨by simp, by simpa using hnn 0⟩
    | 1 => simp [hnn 0]
    | d + 2 =>
      have htail := ih d (by omega) (fun k => a (k + 2)) (fun k => hnn (k + 2))
        (fun k => hanti (k + 2))
      have hneg2 : ∀ k : ℕ, (-1 : ℚ) ^ (k + 2) = (-1 : ℚ) ^ k := fun k => by
        rw [pow_add]; norm_num
      have hsplit :
          ∑ k ∈ Finset.range (d + 2), (-1 : ℚ) ^ k * a k =
            a 0 - a 1 + ∑ k ∈ Finset.range d, (-1 : ℚ) ^ k * a (k + 2) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp_rw [hneg2]
        simp only [pow_zero, one_mul]
        ring
      rw [hsplit]
      have h10 : a 1 ≤ a 0 := hanti 0
      have h21 : a 2 ≤ a 1 := hanti 1
      exact ⟨by linarith [htail.1], by linarith [htail.2]⟩

private lemma alternating_rat_diff_bound (a : ℕ → ℚ) (hnn : ∀ k, 0 ≤ a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (M N : ℕ) (hMN : M ≤ N) :
    |∑ k ∈ Finset.range N, (-1 : ℚ) ^ k * a k -
      ∑ k ∈ Finset.range M, (-1 : ℚ) ^ k * a k| ≤ a M := by
  have hsub :
      ∑ k ∈ Finset.range N, (-1 : ℚ) ^ k * a k -
        ∑ k ∈ Finset.range M, (-1 : ℚ) ^ k * a k =
      (-1 : ℚ) ^ M * ∑ j ∈ Finset.range (N - M), (-1 : ℚ) ^ j * a (M + j) := by
    rw [← Finset.sum_range_add_sum_Ico _ hMN, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - M) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨M + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hkeq : M + (k - M) = k := by omega
      rw [hkeq, ← mul_assoc, ← pow_add, hkeq]
  rw [hsub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hb := alternating_rat_sum_bounds (fun j => a (M + j)) (fun j => hnn (M + j))
    (fun j => hanti (M + j)) (N - M)
  rw [abs_of_nonneg hb.1]
  simpa only [Nat.add_zero] using hb.2

def piLeibnizApprox (n : ℕ) : ℚ :=
  4 * ∑ k ∈ Finset.range (2 * n + 2), (-1 : ℚ) ^ k / (2 * (k : ℚ) + 1)

def computablePi : ComputableReal where
  approx := piLeibnizApprox
  cauchy_rate := by
    intro m n
    let a : ℕ → ℚ := fun k => 1 / (2 * (k : ℚ) + 1)
    have hnn : ∀ k, 0 ≤ a k := fun k => by dsimp only [a]; positivity
    have hanti : ∀ k, a (k + 1) ≤ a k := fun k => by
      dsimp only [a]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith
    have hrew : ∀ r : ℕ,
        piLeibnizApprox r = 4 * ∑ k ∈ Finset.range (2 * r + 2), (-1 : ℚ) ^ k * a k := by
      intro r
      unfold piLeibnizApprox
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [a]; ring
    rw [hrew m, hrew n, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4)]
    have hbound :
        |∑ k ∈ Finset.range (2 * m + 2), (-1 : ℚ) ^ k * a k -
          ∑ k ∈ Finset.range (2 * n + 2), (-1 : ℚ) ^ k * a k| ≤
        a (2 * min m n + 2) := by
      rcases le_total m n with hmn | hnm
      · rw [min_eq_left hmn, abs_sub_comm]
        exact alternating_rat_diff_bound a hnn hanti (2 * m + 2) (2 * n + 2) (by omega)
      · rw [min_eq_right hnm]
        exact alternating_rat_diff_bound a hnn hanti (2 * n + 2) (2 * m + 2) (by omega)
    calc 4 * |∑ k ∈ Finset.range (2 * m + 2), (-1 : ℚ) ^ k * a k -
            ∑ k ∈ Finset.range (2 * n + 2), (-1 : ℚ) ^ k * a k|
        ≤ 4 * a (2 * min m n + 2) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ ≤ 1 / (((min m n : ℕ) : ℚ) + 1) := by
        dsimp only [a]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        linarith

theorem computablePi_toReal : computablePi.toReal = Real.pi := by
  have h1 :
      Tendsto (fun n : ℕ => (computablePi.approx n : ℝ)) atTop (nhds computablePi.toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat) (fun _ => norm_nonneg _) fun n => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact computablePi.error_bound n
  have h2 : Tendsto (fun n : ℕ => (computablePi.approx n : ℝ)) atTop (nhds Real.pi) := by
    have hcast : ∀ n : ℕ, (computablePi.approx n : ℝ) =
        4 * ∑ k ∈ Finset.range (2 * n + 2), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by
      intro n
      change (piLeibnizApprox n : ℝ) = _
      unfold piLeibnizApprox
      push_cast
      rfl
    simp_rw [hcast]
    have hsub : Tendsto (fun n : ℕ => 2 * n + 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have hlim := (Real.tendsto_sum_pi_div_four.comp hsub).const_mul 4
    have hpi : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
    rwa [hpi] at hlim
  exact tendsto_nhds_unique h1 h2

noncomputable def piBinarySeq : InfSequence :=
  fun n => decide (baseDigit 2 Real.pi n = 1)

private def piPairedRat : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let p := piPairedRat k
    let d := (4 * k + 1) * (4 * k + 3)
    (p.1 * d + 8 * p.2, p.2 * d)

private lemma piPairedRat_den_pos : ∀ k : ℕ, 0 < (piPairedRat k).2
  | 0 => by simp [piPairedRat]
  | k + 1 => by
    simp only [piPairedRat]
    exact Nat.mul_pos (piPairedRat_den_pos k) (by positivity)

private lemma piPairedRat_eq_sum : ∀ k : ℕ,
    ((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ) =
      4 * ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)
  | 0 => by simp [piPairedRat]
  | k + 1 => by
    have ih := piPairedRat_eq_sum k
    have hden : ((piPairedRat k).2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (piPairedRat_den_pos k))
    have h1 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
    have hd : ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3)) ≠ 0 := mul_ne_zero h1 h3
    simp only [piPairedRat]
    push_cast
    have hstep :
        (((piPairedRat k).1 : ℝ) * ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3)) +
            8 * ((piPairedRat k).2 : ℝ)) /
          (((piPairedRat k).2 : ℝ) * ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3))) =
        ((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ) +
          4 * (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) := by
      field_simp [hden, h1, h3]
      ring
    rw [hstep, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, heven]; norm_num
    rw [heven, hodd]
    push_cast
    ring

private lemma piPairedRat_bounds (k : ℕ) :
    ((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ) < Real.pi ∧
      Real.pi < ((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2 : ℝ) /
        (((piPairedRat k).2 : ℝ) * (4 * (k : ℝ) + 1)) := by
  have hden : ((piPairedRat k).2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (piPairedRat_den_pos k))
  have h4k1 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
  let s : ℕ → ℝ := fun N => 4 * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1)
  have hs_lim : Tendsto s atTop (nhds Real.pi) := by
    have h := Real.tendsto_sum_pi_div_four.const_mul 4
    have hpi : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
    rwa [hpi] at h
  have hpair_pos : ∀ j : ℕ, 0 < s (2 * (j + 1)) - s (2 * j) := by
    intro j
    dsimp only [s]
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, heven]; norm_num
    rw [heven, hodd]
    push_cast
    have h1 : (0 : ℝ) < 4 * (j : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < 4 * (j : ℝ) + 3 := by positivity
    have hlt : 1 / (4 * (j : ℝ) + 3) < 1 / (4 * (j : ℝ) + 1) :=
      one_div_lt_one_div_of_lt h1 (by linarith)
    have hdiff :
        4 * (∑ x ∈ Finset.range (2 * j), (-1 : ℝ) ^ x / (2 * (x : ℝ) + 1) +
            1 / (2 * (2 * (j : ℝ)) + 1) + -1 / (2 * (2 * (j : ℝ) + 1) + 1)) -
          4 * ∑ x ∈ Finset.range (2 * j), (-1 : ℝ) ^ x / (2 * (x : ℝ) + 1) =
        4 * (1 / (4 * (j : ℝ) + 1) - 1 / (4 * (j : ℝ) + 3)) := by ring
    rw [hdiff]
    linarith
  have hodd_neg : ∀ j : ℕ, s (2 * (j + 1) + 1) < s (2 * j + 1) := by
    intro j
    dsimp only [s]
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num
    rw [h1, h2]
    push_cast
    have ha : (0 : ℝ) < 4 * (j : ℝ) + 3 := by positivity
    have hlt : 1 / (4 * (j : ℝ) + 5) < 1 / (4 * (j : ℝ) + 3) :=
      one_div_lt_one_div_of_lt ha (by linarith)
    have hdiff :
        4 * (∑ x ∈ Finset.range (2 * j + 1), (-1 : ℝ) ^ x / (2 * (x : ℝ) + 1) +
            -1 / (2 * (2 * (j : ℝ) + 1) + 1) + 1 / (2 * (2 * (j : ℝ) + 2) + 1)) -
          4 * ∑ x ∈ Finset.range (2 * j + 1), (-1 : ℝ) ^ x / (2 * (x : ℝ) + 1) =
        4 * (1 / (4 * (j : ℝ) + 5) - 1 / (4 * (j : ℝ) + 3)) := by ring
    linarith
  have heven_mono : StrictMono (fun j => s (2 * j)) :=
    strictMono_nat_of_lt_succ fun j => by linarith [hpair_pos j]
  have hodd_anti : StrictAnti (fun j => s (2 * j + 1)) :=
    strictAnti_nat_of_succ_lt hodd_neg
  have heven_lim : Tendsto (fun j => s (2 * j)) atTop (nhds Real.pi) :=
    hs_lim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hodd_lim : Tendsto (fun j => s (2 * j + 1)) atTop (nhds Real.pi) :=
    hs_lim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hlo : s (2 * k) < Real.pi := by
    have hle : s (2 * (k + 1)) ≤ Real.pi :=
      ge_of_tendsto heven_lim (Filter.eventually_atTop.mpr
        ⟨k + 1, fun m hm => heven_mono.monotone hm⟩)
    exact lt_of_lt_of_le (heven_mono (Nat.lt_succ_self k)) hle
  have hhi : Real.pi < s (2 * k + 1) := by
    have hge : Real.pi ≤ s (2 * (k + 1) + 1) :=
      le_of_tendsto hodd_lim (Filter.eventually_atTop.mpr
        ⟨k + 1, fun m hm => hodd_anti.antitone hm⟩)
    exact lt_of_le_of_lt hge (hodd_anti (Nat.lt_succ_self k))
  have hs_lo : ((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ) = s (2 * k) :=
    piPairedRat_eq_sum k
  have hs_hi :
      ((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2 : ℝ) /
        (((piPairedRat k).2 : ℝ) * (4 * (k : ℝ) + 1)) = s (2 * k + 1) := by
    have hstep :
        ((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2 : ℝ) /
          (((piPairedRat k).2 : ℝ) * (4 * (k : ℝ) + 1)) =
        ((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ) + 4 / (4 * (k : ℝ) + 1) := by
      field_simp [hden, h4k1]
    rw [hstep, hs_lo]
    dsimp only [s]
    rw [Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [heven]
    push_cast
    ring
  rw [hs_lo, hs_hi]
  exact ⟨hlo, hhi⟩

private lemma primrec_piPairedRat : Primrec piPairedRat := by
  have hstep : Primrec₂ (fun (k : ℕ) (p : ℕ × ℕ) =>
      let d := (4 * k + 1) * (4 * k + 3)
      (p.1 * d + 8 * p.2, p.2 * d)) := by
    have hd : Primrec (fun x : ℕ × (ℕ × ℕ) => (4 * x.1 + 1) * (4 * x.1 + 3)) := by
      have h4k : Primrec (fun x : ℕ × (ℕ × ℕ) => 4 * x.1) :=
        Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst
      exact Primrec.nat_mul.comp
        (Primrec.nat_add.comp h4k (Primrec.const 1))
        (Primrec.nat_add.comp h4k (Primrec.const 3))
    have hp1 : Primrec (fun x : ℕ × (ℕ × ℕ) => x.2.1) := Primrec.fst.comp Primrec.snd
    have hp2 : Primrec (fun x : ℕ × (ℕ × ℕ) => x.2.2) := Primrec.snd.comp Primrec.snd
    exact Primrec.pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hd)
        (Primrec.nat_mul.comp (Primrec.const 8) hp2))
      (Primrec.nat_mul.comp hp2 hd)
  exact (Primrec.nat_rec₁ (0, 1) hstep).of_eq fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [piPairedRat, ih]

private def piLoFloor (n k : ℕ) : ℕ :=
  (2 ^ (n + 1) * (piPairedRat k).1) / (piPairedRat k).2

private def piHiFloor (n k : ℕ) : ℕ :=
  (2 ^ (n + 1) * ((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2)) /
    ((piPairedRat k).2 * (4 * k + 1))

private def piBitStep (n k : ℕ) : Option Bool :=
  if piLoFloor n k = piHiFloor n k then some (decide (piLoFloor n k % 2 = 1)) else none

private lemma primrec₂_piBitStep : Primrec₂ piBitStep := by
  have hpow2 : Primrec (fun x : ℕ × ℕ => 2 ^ (x.1 + 1)) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  have hp : Primrec (fun x : ℕ × ℕ => piPairedRat x.2) := primrec_piPairedRat.comp Primrec.snd
  have hp1 : Primrec (fun x : ℕ × ℕ => (piPairedRat x.2).1) := Primrec.fst.comp hp
  have hp2 : Primrec (fun x : ℕ × ℕ => (piPairedRat x.2).2) := Primrec.snd.comp hp
  have h4k1 : Primrec (fun x : ℕ × ℕ => 4 * x.2 + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) (Primrec.const 1)
  have hlo : Primrec (fun x : ℕ × ℕ => piLoFloor x.1 x.2) :=
    Primrec.nat_div.comp (Primrec.nat_mul.comp hpow2 hp1) hp2
  have hhi : Primrec (fun x : ℕ × ℕ => piHiFloor x.1 x.2) :=
    Primrec.nat_div.comp
      (Primrec.nat_mul.comp hpow2
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 h4k1)
          (Primrec.nat_mul.comp (Primrec.const 4) hp2)))
      (Primrec.nat_mul.comp hp2 h4k1)
  have hpred : PrimrecPred (fun x : ℕ × ℕ => piLoFloor x.1 x.2 = piHiFloor x.1 x.2) :=
    Primrec.eq.comp hlo hhi
  have hbit : Primrec (fun x : ℕ × ℕ => decide (piLoFloor x.1 x.2 % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp hlo (Primrec.const 2)) (Primrec.const 1)).decide
  exact Primrec.ite hpred (Primrec.option_some.comp hbit) (Primrec.const none)

private lemma baseDigit_eq_natFloor_mod {b : ℕ} (hb : 0 < b) {α : ℝ}
    (hα : 0 ≤ α) (n : ℕ) :
    baseDigit b α n = ⌊(b : ℝ) ^ (n + 1) * α⌋₊ % b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 : 0 ≤ (b : ℝ) ^ n * α := mul_nonneg (pow_nonneg hb_pos.le n) hα
  have h2 : 0 ≤ (b : ℝ) ^ (n + 1) * α := mul_nonneg (pow_nonneg hb_pos.le (n + 1)) hα
  have hsplit : (b : ℝ) ^ (n + 1) * α =
      ((b * ⌊(b : ℝ) ^ n * α⌋₊ : ℕ) : ℝ) +
        (b : ℝ) * Int.fract ((b : ℝ) ^ n * α) := by
    have hfl : ((⌊(b : ℝ) ^ n * α⌋₊ : ℕ) : ℝ) = (⌊(b : ℝ) ^ n * α⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_floor_eq_floor h1]
    rw [Int.fract, ← hfl, pow_succ']
    push_cast
    ring
  have hfl_add : ⌊(b : ℝ) ^ (n + 1) * α⌋₊ =
      b * ⌊(b : ℝ) ^ n * α⌋₊ + baseDigit b α n := by
    unfold baseDigit
    rw [hsplit, Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hb_pos.le (Int.fract_nonneg _)))]
    have hfl_le : (⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * α)⌋₊ : ℝ) ≤
        (b : ℝ) * Int.fract ((b : ℝ) ^ n * α) :=
      Nat.floor_le (mul_nonneg hb_pos.le (Int.fract_nonneg _))
    have hfl_lt : (b : ℝ) * Int.fract ((b : ℝ) ^ n * α) <
        (⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * α)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [hfl_add, Nat.mul_add_mod, Nat.mod_eq_of_lt (baseDigit_lt hb α n)]

private lemma natDiv_eq_natFloor_div (a d : ℕ) (hd : 0 < d) :
    a / d = ⌊(a : ℝ) / (d : ℝ)⌋₊ := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  symm
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) hdR.le),
    le_div_iff₀ hdR, div_lt_iff₀ hdR]
  have h1 : a / d * d ≤ a := Nat.div_mul_le_self a d
  have h2 : a < (a / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := a) hd
    linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma piLoFloor_le_and_le_piHiFloor (n k : ℕ) :
    piLoFloor n k ≤ ⌊(2 : ℝ) ^ (n + 1) * Real.pi⌋₊ ∧
      ⌊(2 : ℝ) ^ (n + 1) * Real.pi⌋₊ ≤ piHiFloor n k := by
  have hden := piPairedRat_den_pos k
  have hden2 : 0 < (piPairedRat k).2 * (4 * k + 1) := Nat.mul_pos hden (by omega)
  have ⟨hlo, hhi⟩ := piPairedRat_bounds k
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hlo_eq : piLoFloor n k =
      ⌊(2 : ℝ) ^ (n + 1) * (((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ))⌋₊ := by
    unfold piLoFloor
    rw [natDiv_eq_natFloor_div _ _ hden]
    push_cast
    rw [mul_div_assoc]
  have hhi_eq : piHiFloor n k =
      ⌊(2 : ℝ) ^ (n + 1) *
        (((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2 : ℝ) /
          (((piPairedRat k).2 : ℝ) * (4 * (k : ℝ) + 1)))⌋₊ := by
    unfold piHiFloor
    rw [natDiv_eq_natFloor_div _ _ hden2]
    push_cast
    rw [mul_div_assoc]
  rw [hlo_eq, hhi_eq]
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hlo.le hpow_pos.le),
    Nat.floor_mono (mul_le_mul_of_nonneg_left hhi.le hpow_pos.le)⟩

private lemma exists_piLoFloor_eq_piHiFloor (n : ℕ) :
    ∃ k : ℕ, piLoFloor n k = piHiFloor n k := by
  have hnot_int : ∀ z : ℤ, (2 : ℝ) ^ (n + 1) * Real.pi ≠ (z : ℝ) := by
    intro z hz
    apply irrational_pi
    refine ⟨(z : ℚ) / (2 : ℚ) ^ (n + 1), ?_⟩
    push_cast
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [div_eq_iff h2, mul_comm, hz]
  set m : ℕ := ⌊(2 : ℝ) ^ (n + 1) * Real.pi⌋₊
  have hpi_nn : 0 ≤ (2 : ℝ) ^ (n + 1) * Real.pi := mul_nonneg (by positivity) Real.pi_pos.le
  have hm_le : (m : ℝ) < (2 : ℝ) ^ (n + 1) * Real.pi :=
    lt_of_le_of_ne (Nat.floor_le hpi_nn)
      (fun heq => hnot_int (m : ℤ) (by push_cast; exact heq.symm))
  have hm_lt : (2 : ℝ) ^ (n + 1) * Real.pi < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  set δ : ℝ :=
    min ((2 : ℝ) ^ (n + 1) * Real.pi - (m : ℝ)) ((m : ℝ) + 1 - (2 : ℝ) ^ (n + 1) * Real.pi)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 : ℝ) ^ (n + 1) * 4 / δ)
  refine ⟨k, ?_⟩
  have hden := piPairedRat_den_pos k
  have hden2 : 0 < (piPairedRat k).2 * (4 * k + 1) := Nat.mul_pos hden (by omega)
  have ⟨hlo, hhi⟩ := piPairedRat_bounds k
  have hgap :
      ((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2 : ℝ) /
        (((piPairedRat k).2 : ℝ) * (4 * (k : ℝ) + 1)) -
      ((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ) =
      4 / (4 * (k : ℝ) + 1) := by
    have hdenR : ((piPairedRat k).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
    have h4k1 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hdenR, h4k1]
    ring
  have hsmall : (2 : ℝ) ^ (n + 1) * (4 / (4 * (k : ℝ) + 1)) < δ := by
    have h4k1 : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
    have h1 : (2 : ℝ) ^ (n + 1) * 4 < δ * (k : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hk
      linarith
    have h2 : (2 : ℝ) ^ (n + 1) * 4 < δ * (4 * (k : ℝ) + 1) := by nlinarith
    rw [mul_div_assoc', div_lt_iff₀ h4k1]
    linarith
  have hlo_ge_m :
      (m : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ)) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hdiff_lt : (2 : ℝ) ^ (n + 1) * Real.pi -
        (2 : ℝ) ^ (n + 1) * (((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ)) < δ := by
      have hsub_le : Real.pi - ((piPairedRat k).1 : ℝ) / ((piPairedRat k).2 : ℝ) <
          4 / (4 * (k : ℝ) + 1) := by linarith
      have := mul_lt_mul_of_pos_left hsub_le hpow_pos
      linarith
    have hδ_le : δ ≤ (2 : ℝ) ^ (n + 1) * Real.pi - (m : ℝ) := min_le_left _ _
    linarith
  have hhi_lt_m1 : (2 : ℝ) ^ (n + 1) *
      (((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2 : ℝ) /
        (((piPairedRat k).2 : ℝ) * (4 * (k : ℝ) + 1))) < (m : ℝ) + 1 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hdiff_lt : (2 : ℝ) ^ (n + 1) *
        (((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2 : ℝ) /
          (((piPairedRat k).2 : ℝ) * (4 * (k : ℝ) + 1))) -
        (2 : ℝ) ^ (n + 1) * Real.pi < δ := by
      have hsub_le : ((piPairedRat k).1 * (4 * k + 1) + 4 * (piPairedRat k).2 : ℝ) /
          (((piPairedRat k).2 : ℝ) * (4 * (k : ℝ) + 1)) - Real.pi <
          4 / (4 * (k : ℝ) + 1) := by
        linarith
      have := mul_lt_mul_of_pos_left hsub_le hpow_pos
      linarith
    have hδ_le : δ ≤ (m : ℝ) + 1 - (2 : ℝ) ^ (n + 1) * Real.pi := min_le_right _ _
    linarith
  have hlo_eq : piLoFloor n k = m := by
    have ⟨h1, _⟩ := piLoFloor_le_and_le_piHiFloor n k
    have h2 : m ≤ piLoFloor n k := by
      unfold piLoFloor
      rw [natDiv_eq_natFloor_div _ _ hden]
      push_cast
      rw [mul_div_assoc]
      exact Nat.le_floor hlo_ge_m
    omega
  have hhi_eq : piHiFloor n k = m := by
    have ⟨_, h1⟩ := piLoFloor_le_and_le_piHiFloor n k
    have h2 : piHiFloor n k < m + 1 := by
      unfold piHiFloor
      rw [natDiv_eq_natFloor_div _ _ hden2]
      push_cast
      rw [mul_div_assoc]
      exact (Nat.floor_lt (by positivity)).mpr (by push_cast; exact hhi_lt_m1)
    omega
  omega

theorem piBinarySeq_computable : Computable piBinarySeq := by
  refine Partrec.of_eq_tot (Partrec.rfindOpt primrec₂_piBitStep.to_comp) fun n => ?_
  obtain ⟨k, hk⟩ := exists_piLoFloor_eq_piHiFloor n
  have hdom : (Nat.rfindOpt (piBitStep n)).Dom := by
    rw [Nat.rfindOpt_dom]
    refine ⟨k, decide (piLoFloor n k % 2 = 1), ?_⟩
    simp [piBitStep, hk]
  rw [Part.mem_eq]
  refine ⟨hdom, ?_⟩
  have hmem : (Nat.rfindOpt (piBitStep n)).get hdom ∈ Nat.rfindOpt (piBitStep n) :=
    Part.get_mem hdom
  obtain ⟨k', hk'⟩ := Nat.rfindOpt_spec hmem
  simp only [piBitStep, Option.mem_def] at hk'
  split_ifs at hk' with heq
  injection hk' with hval
  rw [← hval]
  have ⟨h1, h2⟩ := piLoFloor_le_and_le_piHiFloor n k'
  have hfl : piLoFloor n k' = ⌊(2 : ℝ) ^ (n + 1) * Real.pi⌋₊ := by omega
  unfold piBinarySeq
  rw [baseDigit_eq_natFloor_mod (by norm_num : 0 < 2) Real.pi_pos.le n, hfl]
  norm_cast

theorem piBinaryPrefix_computable :
    Computable (fun m : ℕ => seqPrefix piBinarySeq m) := by
  have hrec : Computable (fun m : ℕ =>
      Nat.rec (motive := fun _ => List Bool) [] (fun y ih => ih ++ [piBinarySeq y]) m) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (Primrec.list_concat.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (piBinarySeq_computable.comp (Computable.fst.comp Computable.snd))).to₂
  refine hrec.of_eq fun m => ?_
  induction m with
  | zero => simp [seqPrefix]
  | succ m ih =>
    simp only [seqPrefix, List.range_succ, List.map_append, List.map_singleton] at ih ⊢
    rw [← ih]

noncomputable def cylWeight (o : Option (List Bool)) : ℝ :=
  match o with
  | none => 0
  | some w => ((2 : ℝ) ^ w.length)⁻¹

private lemma cylWeight_nonneg (o : Option (List Bool)) : 0 ≤ cylWeight o := by
  cases o with
  | none => simp [cylWeight]
  | some w => unfold cylWeight; positivity

structure ComputableMLTest where
  enum : ℕ → ℕ → Option (List Bool)
  enum_computable : Computable₂ enum
  nested : ∀ m s,
    (∃ k w, enum (m + 1) k = some w ∧ seqPrefix s w.length = w) →
    (∃ k w, enum m k = some w ∧ seqPrefix s w.length = w)
  measureBound : ∀ m K : ℕ,
    ∑ k ∈ Finset.range K, cylWeight (enum m k) ≤ ((2 : ℝ) ^ m)⁻¹

def ComputableMLTest.level (T : ComputableMLTest) (m : ℕ) : Set InfSequence :=
  { s : InfSequence | ∃ k w, T.enum m k = some w ∧ seqPrefix s w.length = w }

def ComputableMLRandom (s : InfSequence) : Prop :=
  ∀ T : ComputableMLTest, ∃ m : ℕ, s ∉ T.level m

private lemma countable_computable₂_enum :
    Countable { f : ℕ → ℕ → Option (List Bool) // Computable₂ f } := by
  let g : { f : ℕ → ℕ → Option (List Bool) // Computable₂ f } →
      { h : ℕ → ℕ // Computable h } :=
    fun f => ⟨fun p => Encodable.encode (f.1 (Nat.unpair p).1 (Nat.unpair p).2),
      Primrec.encode.to_comp.comp (f.2.comp
        (Primrec.fst.comp Primrec.unpair).to_comp
        (Primrec.snd.comp Primrec.unpair).to_comp)⟩
  refine Function.Injective.countable (f := g) fun f₁ f₂ h => ?_
  apply Subtype.ext
  funext m k
  have hp := congrFun (congrArg Subtype.val h) (Nat.pair m k)
  simp only [g, Nat.unpair_pair] at hp
  exact Encodable.encode_injective hp

private noncomputable def strictCov (c : ℕ → Option (List Bool)) (u : List Bool) : ℝ :=
  ∑' p : ℕ, match c p with
    | none => 0
    | some w => if u <+: w then ((2 : ℝ) ^ w.length)⁻¹ else 0

private lemma strictCov_term_le (c : ℕ → Option (List Bool)) (u : List Bool) (p : ℕ) :
    (match c p with
      | none => (0 : ℝ)
      | some w => if u <+: w then ((2 : ℝ) ^ w.length)⁻¹ else 0) ≤ cylWeight (c p) := by
  cases h : c p with
  | none => simp [cylWeight]
  | some w =>
    simp only [cylWeight]
    split_ifs
    · exact le_rfl
    · positivity

private lemma strictCov_term_nonneg (c : ℕ → Option (List Bool)) (u : List Bool) (p : ℕ) :
    0 ≤ (match c p with
      | none => (0 : ℝ)
      | some w => if u <+: w then ((2 : ℝ) ^ w.length)⁻¹ else 0) := by
  cases c p with
  | none => exact le_rfl
  | some w => dsimp only; split_ifs <;> positivity

private lemma strictCov_summable (c : ℕ → Option (List Bool))
    (hsum : Summable (fun p => cylWeight (c p))) (u : List Bool) :
    Summable (fun p : ℕ => match c p with
      | none => (0 : ℝ)
      | some w => if u <+: w then ((2 : ℝ) ^ w.length)⁻¹ else 0) :=
  Summable.of_nonneg_of_le (strictCov_term_nonneg c u) (strictCov_term_le c u) hsum

private lemma ne_some_of_strictCov_lt (c : ℕ → Option (List Bool))
    (hsum : Summable (fun p => cylWeight (c p))) (u : List Bool)
    (hlt : strictCov c u < ((2 : ℝ) ^ u.length)⁻¹) (p : ℕ) :
    c p ≠ some u := by
  intro hp
  have hle : ((2 : ℝ) ^ u.length)⁻¹ ≤ strictCov c u := by
    have hterm := (strictCov_summable c hsum u).le_tsum p (fun q _ => strictCov_term_nonneg c u q)
    simpa only [strictCov, hp, List.prefix_refl, ↓reduceIte] using hterm
  linarith

private lemma strictCov_split (c : ℕ → Option (List Bool))
    (hsum : Summable (fun p => cylWeight (c p))) (u : List Bool)
    (hlt : strictCov c u < ((2 : ℝ) ^ u.length)⁻¹) :
    strictCov c (u ++ [false]) + strictCov c (u ++ [true]) = strictCov c u := by
  unfold strictCov
  rw [← (strictCov_summable c hsum (u ++ [false])).tsum_add
    (strictCov_summable c hsum (u ++ [true]))]
  congr 1
  funext p
  cases hp : c p with
  | none => simp
  | some w =>
    by_cases hpre : u <+: w
    · obtain ⟨t, rfl⟩ := hpre
      cases t with
      | nil =>
        exfalso
        rw [List.append_nil] at hp
        exact ne_some_of_strictCov_lt c hsum u hlt p hp
      | cons b rest =>
        have hpf : (u ++ [false] <+: u ++ b :: rest) ↔ b = false := by
          simp [List.prefix_append_right_inj, List.cons_prefix_cons]
        have hpt : (u ++ [true] <+: u ++ b :: rest) ↔ b = true := by
          simp [List.prefix_append_right_inj, List.cons_prefix_cons]
        cases b <;> simp [hpf, hpt]
    · have hnf : ¬ (u ++ [false] <+: w) := fun h => hpre ((List.prefix_append u [false]).trans h)
      have hnt : ¬ (u ++ [true] <+: w) := fun h => hpre ((List.prefix_append u [true]).trans h)
      simp [hpre, hnf, hnt]

private lemma exists_avoiding_seq (c : ℕ → Option (List Bool))
    (hbound : ∀ N : ℕ, ∑ p ∈ Finset.range N, cylWeight (c p) ≤ 1 / 2) :
    ∃ s : InfSequence,
      ∀ (p : ℕ) (w : List Bool), c p = some w → seqPrefix s w.length ≠ w := by
  have hsum : Summable (fun p => cylWeight (c p)) :=
    summable_of_sum_range_le (fun p => cylWeight_nonneg (c p)) hbound
  have htsum_le : ∑' p : ℕ, cylWeight (c p) ≤ 1 / 2 :=
    hsum.tsum_le_of_sum_range_le hbound
  let nextBit : List Bool → Bool := fun u =>
    if strictCov c (u ++ [false]) < ((2 : ℝ) ^ (u.length + 1))⁻¹ then false else true
  let uSeq : ℕ → List Bool := Nat.rec [] fun _ u => u ++ [nextBit u]
  have hu_len : ∀ n : ℕ, (uSeq n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [uSeq, ih]
  have hu_lt : ∀ n : ℕ, strictCov c (uSeq n) < ((2 : ℝ) ^ n)⁻¹ := by
    intro n
    induction n with
    | zero =>
      have hnil : strictCov c [] = ∑' p : ℕ, cylWeight (c p) := by
        unfold strictCov cylWeight
        refine tsum_congr fun p => ?_
        cases c p <;> simp
      change strictCov c [] < ((2 : ℝ) ^ 0)⁻¹
      rw [hnil]
      norm_num
      linarith
    | succ n ih =>
      have hu_ih : strictCov c (uSeq n) < ((2 : ℝ) ^ (uSeq n).length)⁻¹ := by
        rw [hu_len n]; exact ih
      have hsplit := strictCov_split c hsum (uSeq n) hu_ih
      have hhalf :
          ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ := by
        rw [pow_succ]; ring
      change strictCov c (uSeq n ++ [nextBit (uSeq n)]) < ((2 : ℝ) ^ (n + 1))⁻¹
      dsimp only [nextBit]
      rw [hu_len n]
      split_ifs with hfalse
      · exact hfalse
      · push Not at hfalse
        linarith
  let s : InfSequence := fun n => nextBit (uSeq n)
  have hpre : ∀ n : ℕ, seqPrefix s n = uSeq n := by
    intro n
    induction n with
    | zero => simp [seqPrefix, uSeq]
    | succ n ih =>
      simp only [seqPrefix, List.range_succ, List.map_append, List.map_singleton] at ih ⊢
      rw [ih]
  refine ⟨s, fun p w hp hw => ?_⟩
  rw [hpre w.length] at hw
  have hlt : strictCov c (uSeq w.length) < ((2 : ℝ) ^ (uSeq w.length).length)⁻¹ := by
    rw [hu_len w.length]; exact hu_lt w.length
  rw [← hw] at hp
  exact ne_some_of_strictCov_lt c hsum (uSeq w.length) hlt p hp

theorem exists_computableMLRandom : ∃ s : InfSequence, ComputableMLRandom s := by
  let V := { f : ℕ → ℕ → Option (List Bool) //
    Computable₂ f ∧
      ∀ m K : ℕ, ∑ k ∈ Finset.range K, cylWeight (f m k) ≤ ((2 : ℝ) ^ m)⁻¹ }
  have hV_nonempty : Nonempty V := ⟨⟨fun _ _ => none,
    (Computable.const none).to₂, fun m K => by
      simp only [cylWeight, Finset.sum_const_zero]
      positivity⟩⟩
  have hV_countable : Countable V := by
    have : Countable { f : ℕ → ℕ → Option (List Bool) // Computable₂ f } :=
      countable_computable₂_enum
    let emb : V → { f : ℕ → ℕ → Option (List Bool) // Computable₂ f } :=
      fun x => ⟨x.1, x.2.1⟩
    exact Function.Injective.countable (f := emb) fun a b h =>
      Subtype.ext (congrArg
        (fun z : { f : ℕ → ℕ → Option (List Bool) // Computable₂ f } => z.1) h)
  obtain ⟨φ, hφ⟩ := exists_surjective_nat V
  let c : ℕ → Option (List Bool) := fun p =>
    (φ (Nat.unpair p).1).1 ((Nat.unpair p).1 + 2) (Nat.unpair p).2
  have hc_bound : ∀ N : ℕ, ∑ p ∈ Finset.range N, cylWeight (c p) ≤ 1 / 2 := by
    intro N
    have hsub : (Finset.range N).image Nat.unpair ⊆ Finset.range N ×ˢ Finset.range N := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [Finset.mem_range] at hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Nat.unpair_left_le p) hp,
        lt_of_le_of_lt (Nat.unpair_right_le p) hp⟩
    have himg : ∑ p ∈ Finset.range N, cylWeight (c p) =
        ∑ x ∈ (Finset.range N).image Nat.unpair, cylWeight ((φ x.1).1 (x.1 + 2) x.2) := by
      rw [Finset.sum_image (fun a _ b _ h => by
        simpa only [Nat.pair_unpair] using congrArg (fun q => Nat.pair q.1 q.2) h)]
    have hgeom : ∑ e ∈ Finset.range N, ((2 : ℝ) ^ (e + 2))⁻¹ ≤ 1 / 2 := by
      have hge : ∀ M : ℕ, ∑ e ∈ Finset.range M, ((2 : ℝ) ^ (e + 2))⁻¹ =
          1 / 2 - 1 / (2 * (2 : ℝ) ^ M) := by
        intro M
        induction M with
        | zero => norm_num
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, pow_succ, pow_succ]
          ring
      rw [hge N]
      have hpos : (0 : ℝ) ≤ 1 / (2 * (2 : ℝ) ^ N) := by positivity
      linarith
    calc ∑ p ∈ Finset.range N, cylWeight (c p)
        = ∑ x ∈ (Finset.range N).image Nat.unpair, cylWeight ((φ x.1).1 (x.1 + 2) x.2) := himg
      _ ≤ ∑ x ∈ Finset.range N ×ˢ Finset.range N, cylWeight ((φ x.1).1 (x.1 + 2) x.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => cylWeight_nonneg _
      _ = ∑ e ∈ Finset.range N, ∑ k ∈ Finset.range N, cylWeight ((φ e).1 (e + 2) k) :=
          Finset.sum_product _ _ _
      _ ≤ ∑ e ∈ Finset.range N, ((2 : ℝ) ^ (e + 2))⁻¹ :=
          Finset.sum_le_sum fun e _ => (φ e).2.2 (e + 2) N
      _ ≤ 1 / 2 := hgeom
  obtain ⟨s, hs⟩ := exists_avoiding_seq c hc_bound
  refine ⟨s, fun T => ?_⟩
  obtain ⟨e, he⟩ := hφ ⟨T.enum, T.enum_computable, T.measureBound⟩
  refine ⟨e + 2, fun hmem => ?_⟩
  obtain ⟨k, w, hwk, hpre⟩ := hmem
  have hcp : c (Nat.pair e k) = some w := by
    dsimp only [c]
    rw [Nat.unpair_pair, congrArg Subtype.val he]
    exact hwk
  exact hs (Nat.pair e k) w hcp hpre

noncomputable def piMLTest : MLTest where
  level m := { s : InfSequence | seqPrefix s m = seqPrefix piBinarySeq m }
  nested m s hs := by
    change seqPrefix s (m + 1) = seqPrefix piBinarySeq (m + 1) at hs
    change seqPrefix s m = seqPrefix piBinarySeq m
    have htake := congrArg (List.take m) hs
    have hpref : ∀ t : InfSequence, (seqPrefix t (m + 1)).take m = seqPrefix t m := by
      intro t
      simp [seqPrefix, List.range_succ]
    rwa [hpref s, hpref piBinarySeq] at htake
  coverBound m n hmn := by
    let f : (Fin (n - m) → Bool) → List Bool :=
      fun g => seqPrefix piBinarySeq m ++ List.ofFn g
    have hsub : prefixesAt { s : InfSequence | seqPrefix s m = seqPrefix piBinarySeq m } n ⊆
        Set.range f := by
      intro w ⟨hlen, s, hs, hsw⟩
      change seqPrefix s m = seqPrefix piBinarySeq m at hs
      refine ⟨fun i => s (m + i.1), ?_⟩
      dsimp only [f]
      rw [← hsw]
      apply List.ext_getElem
      · simp [seqPrefix, List.length_ofFn, Nat.add_sub_of_le hmn]
      · intro i h1 h2
        rw [List.length_append, seqPrefix_length, List.length_ofFn] at h1
        rw [seqPrefix_length] at h2
        by_cases him : i < m
        · rw [List.getElem_append_left (by rw [seqPrefix_length]; exact him)]
          have hget := congrArg (fun l : List Bool => l[i]?) hs
          simp only [seqPrefix, List.getElem?_map, List.getElem?_range him,
            Option.map_some, Option.some.injEq] at hget
          simp [seqPrefix, hget]
        · rw [List.getElem_append_right (by rw [seqPrefix_length]; omega)]
          simp only [List.getElem_ofFn, seqPrefix, List.getElem_map, List.getElem_range,
            List.length_map, List.length_range]
          have : m + (i - m) = i := by omega
          rw [this]
    calc (prefixesAt { s : InfSequence | seqPrefix s m = seqPrefix piBinarySeq m } n).ncard
        ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.finite_range f)
      _ = ((Finset.univ.image f : Finset (List Bool)) : Set (List Bool)).ncard := by
          congr 1
          ext w
          simp
      _ = (Finset.univ.image f).card := Set.ncard_coe_finset _
      _ ≤ (Finset.univ : Finset (Fin (n - m) → Bool)).card := Finset.card_image_le
      _ = 2 ^ (n - m) := by simp

noncomputable def piComputableMLTest : ComputableMLTest where
  enum m k := if k = 0 then some (seqPrefix piBinarySeq m) else none
  enum_computable := by
    have hnat : Computable₂ (fun m k : ℕ =>
        Nat.casesOn (motive := fun _ => Option (List Bool)) k
          (some (seqPrefix piBinarySeq m)) (fun _ => none)) :=
      Computable.nat_casesOn Computable.snd
        (Computable.option_some.comp (piBinaryPrefix_computable.comp Computable.fst))
        (Computable.const none).to₂
    exact hnat.of_eq fun p => by cases p.2 <;> rfl
  nested m s := by
    rintro ⟨k, w, hwk, hpre⟩
    split_ifs at hwk with hk
    injection hwk with hw
    subst hw
    refine ⟨0, seqPrefix piBinarySeq m, by simp, ?_⟩
    rw [seqPrefix_length] at hpre ⊢
    exact piMLTest.nested m hpre
  measureBound m K := by
    cases K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ K =>
      rw [Finset.sum_range_succ']
      have hzero : ∑ k ∈ Finset.range K,
          cylWeight (if k + 1 = 0 then some (seqPrefix piBinarySeq m) else none) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [cylWeight]
      rw [hzero, zero_add]
      simp [cylWeight, seqPrefix_length]

theorem piComputableMLTest_level_eq_piMLTest (m : ℕ) :
    piComputableMLTest.level m = piMLTest.level m := by
  ext s
  simp only [ComputableMLTest.level, piComputableMLTest, piMLTest, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, w, hwk, hpre⟩
    split_ifs at hwk with hk
    injection hwk with hw
    subst hw
    simpa only [seqPrefix_length] using hpre
  · intro hs
    exact ⟨0, seqPrefix piBinarySeq m, by simp, by simpa only [seqPrefix_length] using hs⟩

theorem piBinarySeq_fails_piMLTest : fails_test piBinarySeq piMLTest :=
  fun _ => rfl

theorem piBinarySeq_not_computableMLRandom : ¬ ComputableMLRandom piBinarySeq := by
  intro hrand
  obtain ⟨m, hm⟩ := hrand piComputableMLTest
  rw [piComputableMLTest_level_eq_piMLTest] at hm
  exact hm rfl

theorem piBinarySeq_not_MLRandom : ¬ MLRandom piBinarySeq :=
  fun hrand => by
    obtain ⟨m, hm⟩ := hrand piMLTest
    exact hm rfl

private lemma computable_seqPrefix {s : InfSequence} (hs : Computable s) :
    Computable (fun m : ℕ => seqPrefix s m) := by
  have hrec : Computable (fun m : ℕ =>
      Nat.rec (motive := fun _ => List Bool) [] (fun y ih => ih ++ [s y]) m) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (Primrec.list_concat.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (hs.comp (Computable.fst.comp Computable.snd))).to₂
  refine hrec.of_eq fun m => ?_
  induction m with
  | zero => simp [seqPrefix]
  | succ m ih =>
    simp only [seqPrefix, List.range_succ, List.map_append, List.map_singleton] at ih ⊢
    rw [← ih]

theorem computable_not_computableMLRandom (s : InfSequence) (hs : Computable s) :
    ¬ ComputableMLRandom s := by
  let T : ComputableMLTest :=
    { enum := fun m k => if k = 0 then some (seqPrefix s m) else none
      enum_computable := by
        have hnat : Computable₂ (fun m k : ℕ =>
            Nat.casesOn (motive := fun _ => Option (List Bool)) k
              (some (seqPrefix s m)) (fun _ => none)) :=
          Computable.nat_casesOn Computable.snd
            (Computable.option_some.comp ((computable_seqPrefix hs).comp Computable.fst))
            (Computable.const none).to₂
        exact hnat.of_eq fun p => by cases p.2 <;> rfl
      nested := fun m t => by
        rintro ⟨k, w, hwk, hpre⟩
        split_ifs at hwk with hk
        injection hwk with hw
        subst hw
        refine ⟨0, seqPrefix s m, by simp, ?_⟩
        rw [seqPrefix_length] at hpre ⊢
        have htake := congrArg (List.take m) hpre
        have hpref : ∀ u : InfSequence, (seqPrefix u (m + 1)).take m = seqPrefix u m := by
          intro u
          simp [seqPrefix, List.range_succ]
        rwa [hpref t, hpref s] at htake
      measureBound := fun m K => by
        cases K with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          positivity
        | succ K =>
          rw [Finset.sum_range_succ']
          have hzero : ∑ k ∈ Finset.range K,
              cylWeight (if k + 1 = 0 then some (seqPrefix s m) else none) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            simp [cylWeight]
          rw [hzero, zero_add]
          simp [cylWeight, seqPrefix_length] }
  intro hrand
  obtain ⟨m, hm⟩ := hrand T
  exact hm ⟨0, seqPrefix s m, by simp [T], by simp [seqPrefix_length]⟩

structure ComputableBitMachine where
  eval : List Bool →. List Bool
  eval_partrec : Partrec eval

def Producible (M : ComputableBitMachine) (w : List Bool) : Prop :=
  ∃ p : List Bool, w ∈ M.eval p

noncomputable def K_plain (M : ComputableBitMachine) (w : List Bool) : ℕ :=
  open Classical in
  if h : ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ w ∈ M.eval p then
    Nat.find h
  else
    0

theorem K_plain_spec (M : ComputableBitMachine) {w : List Bool} (hw : Producible M w) :
    ∃ p : List Bool, p.length = K_plain M w ∧ w ∈ M.eval p := by
  classical
  obtain ⟨p₀, hp₀⟩ := hw
  have hex : ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ w ∈ M.eval p :=
    ⟨p₀.length, p₀, rfl, hp₀⟩
  unfold K_plain
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem K_plain_le_of_eval (M : ComputableBitMachine) {p w : List Bool} (hp : w ∈ M.eval p) :
    K_plain M w ≤ p.length := by
  classical
  have hex : ∃ n : ℕ, ∃ q : List Bool, q.length = n ∧ w ∈ M.eval q :=
    ⟨p.length, p, rfl, hp⟩
  unfold K_plain
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨p, rfl, hp⟩

def BitSimulates (U M : ComputableBitMachine) (c : ℕ) : Prop :=
  ∀ (p w : List Bool), w ∈ M.eval p → ∃ q : List Bool, w ∈ U.eval q ∧ q.length ≤ p.length + c

def IsUniversalBitMachine (U : ComputableBitMachine) : Prop :=
  ∀ M : ComputableBitMachine, ∃ c : ℕ, BitSimulates U M c

theorem K_plain_le_of_bitSimulates {U M : ComputableBitMachine} {c : ℕ}
    (hsim : BitSimulates U M c) {w : List Bool} (hw : Producible M w) :
    Producible U w ∧ K_plain U w ≤ K_plain M w + c := by
  obtain ⟨p, hplen, hp⟩ := K_plain_spec M hw
  obtain ⟨q, hq, hqlen⟩ := hsim p w hp
  refine ⟨⟨q, hq⟩, ?_⟩
  have hle := K_plain_le_of_eval U hq
  omega

def idBitMachine : ComputableBitMachine where
  eval := Part.some
  eval_partrec := Partrec.some

theorem producible_of_isUniversal (U : ComputableBitMachine)
    (hU : IsUniversalBitMachine U) (w : List Bool) : Producible U w := by
  obtain ⟨_, hsim⟩ := hU idBitMachine
  obtain ⟨q, hq, _⟩ := hsim w w (Part.mem_some w)
  exact ⟨q, hq⟩

private def splitUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (splitUnary rest).map fun q => (q.1 + 1, q.2)

private lemma splitUnary_encode (e : ℕ) (p : List Bool) :
    splitUnary (List.replicate e true ++ (false :: p)) = some (e, p) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [List.replicate_succ, List.cons_append, splitUnary, ih, Option.map_some]

private lemma primrec_splitUnary : Primrec splitUnary := by
  have hstep : Primrec (fun x : Bool × List Bool × Option (ℕ × List Bool) =>
      cond x.1 (x.2.2.map fun q => (q.1 + 1, q.2)) (some (0, x.2.1))) :=
    Primrec.cond Primrec.fst
      ((Primrec.option_map₁
        (Primrec.pair (Primrec.succ.comp Primrec.fst) Primrec.snd)).comp
        (Primrec.snd.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.pair (Primrec.const 0) (Primrec.fst.comp Primrec.snd)))
  have hrec : Primrec (fun l : List Bool =>
      List.recOn (motive := fun _ => Option (ℕ × List Bool)) l none
        fun b rest ih => cond b (ih.map fun q => (q.1 + 1, q.2)) (some (0, rest))) :=
    Primrec.list_rec Primrec.id (Primrec.const none) (hstep.comp Primrec.snd).to₂
  refine hrec.of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · rfl
    · exact congrArg (Option.map fun q => (q.1 + 1, q.2)) ih

private def universalBitEval (q : List Bool) : Part (List Bool) :=
  ((splitUnary q : Part (ℕ × List Bool)).bind fun ep =>
    Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code ep.1)
      (Encodable.encode ep.2)).bind
    fun m => (Encodable.decode (α := List Bool) m : Part (List Bool))

private lemma partrec_universalBitEval : Partrec universalBitEval := by
  have hsplit : Partrec (fun q : List Bool => (splitUnary q : Part (ℕ × List Bool))) :=
    Computable.ofOption primrec_splitUnary.to_comp
  have heval : Partrec (fun q : List Bool =>
      (splitUnary q : Part (ℕ × List Bool)).bind fun ep =>
        Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code ep.1)
          (Encodable.encode ep.2)) :=
    hsplit.bind
      (Nat.Partrec.Code.eval_part.comp
        ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.snd))
        (Computable.encode.comp (Computable.snd.comp Computable.snd))).to₂
  exact heval.bind (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂

def universalBitMachine : ComputableBitMachine where
  eval := universalBitEval
  eval_partrec := partrec_universalBitEval

theorem universalBitMachine_isUniversal : IsUniversalBitMachine universalBitMachine := by
  intro M
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp M.eval_partrec
  refine ⟨Encodable.encode code + 1, fun p w hw => ?_⟩
  let e := Encodable.encode code
  refine ⟨List.replicate e true ++ (false :: p), ?_, ?_⟩
  · change w ∈ universalBitEval (List.replicate e true ++ (false :: p))
    unfold universalBitEval
    rw [Part.mem_bind_iff]
    refine ⟨Encodable.encode w, ?_, ?_⟩
    · rw [Part.mem_bind_iff]
      refine ⟨(e, p), ?_, ?_⟩
      · rw [splitUnary_encode]
        simp
      · change Encodable.encode w ∈
          Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode code))
            (Encodable.encode p)
        rw [Denumerable.ofNat_encode, hcode]
        simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.mem_map_iff]
        exact ⟨w, hw, rfl⟩
    · simp [Encodable.encodek]
  · simp [List.length_append, List.length_replicate]
    omega

theorem exists_universalBitMachine : ∃ U : ComputableBitMachine, IsUniversalBitMachine U :=
  ⟨universalBitMachine, universalBitMachine_isUniversal⟩

private lemma ofFn_bool_injective (k : ℕ) :
    Function.Injective (List.ofFn : (Fin k → Bool) → List Bool) := by
  intro f g h
  funext i
  have h1 : (List.ofFn f)[i.1]? = (List.ofFn g)[i.1]? := congrArg (·[i.1]?) h
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    List.getElem_ofFn, List.getElem_ofFn] at h1
  exact Option.some.inj h1

private lemma sum_pow_two_add_one (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem exists_incompressible_string (U : ComputableBitMachine)
    (hU : IsUniversalBitMachine U) (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ Producible U w ∧ n ≤ K_plain U w := by
  classical
  let strings : Finset (List Bool) :=
    (Finset.univ : Finset (Fin n → Bool)).image List.ofFn
  let shortProgs : Finset (List Bool) :=
    (Finset.range n).biUnion fun k =>
      (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
  have hstrings_card : strings.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (ofFn_bool_injective n)]
    simp
  have hshort_card : shortProgs.card < 2 ^ n := by
    have hle : shortProgs.card ≤ ∑ k ∈ Finset.range n, 2 ^ k := by
      calc shortProgs.card
          ≤ ∑ k ∈ Finset.range n,
              ((Finset.univ : Finset (Fin k → Bool)).image List.ofFn).card :=
            Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.range n, 2 ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.card_image_of_injective _ (ofFn_bool_injective k)]
            simp
    have hsum := sum_pow_two_add_one n
    omega
  by_contra hall
  push Not at hall
  have hlt : ∀ w ∈ strings, K_plain U w < n := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨f, _, rfl⟩ := hw
    exact hall (List.ofFn f) (by simp) (producible_of_isUniversal U hU _)
  let prog : List Bool → List Bool := fun w =>
    Classical.choose (K_plain_spec U (producible_of_isUniversal U hU w))
  have hprog_spec : ∀ w : List Bool,
      (prog w).length = K_plain U w ∧ w ∈ U.eval (prog w) :=
    fun w => Classical.choose_spec (K_plain_spec U (producible_of_isUniversal U hU w))
  have hmaps : Set.MapsTo prog (strings : Set (List Bool)) (shortProgs : Set (List Bool)) := by
    intro w hw
    have hplen : (prog w).length < n := by
      rw [(hprog_spec w).1]
      exact hlt w hw
    change prog w ∈ shortProgs
    rw [Finset.mem_biUnion]
    refine ⟨(prog w).length, Finset.mem_range.mpr hplen, ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin (prog w).length => (prog w)[i.1], Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  have hinj : Set.InjOn prog (strings : Set (List Bool)) := by
    intro w₁ _ w₂ _ heq
    have h1 := (hprog_spec w₁).2
    have h2 := (hprog_spec w₂).2
    rw [heq] at h1
    exact Part.mem_unique h1 h2
  have hcard_le : strings.card ≤ shortProgs.card :=
    Finset.card_le_card_of_injOn prog hmaps hinj
  omega

def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest

def natToBits (n : ℕ) : List Bool :=
  if h : n = 0 then []
  else decide (n % 2 = 1) :: natToBits (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [natToBits, bitsToNat]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hrec := ih (n / 2) hlt
      rw [natToBits]
      simp only [h0, ↓reduceDIte, bitsToNat, hrec]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

theorem natToBits_length_le (n : ℕ) : (natToBits n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [natToBits]
    · by_cases h1 : n = 1
      · subst h1
        simp [natToBits]
      · have hge2 : 2 ≤ n := by omega
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hrec := ih (n / 2) hlt
        have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide) hge2
        rw [natToBits]
        simp only [h0, ↓reduceDIte, List.length_cons]
        omega

private lemma primrec_bitsToNat : Primrec bitsToNat := by
  have hstep : Primrec (fun x : Bool × List Bool × ℕ => cond x.1 1 0 + 2 * x.2.2) :=
    Primrec.nat_add.comp
      (Primrec.cond Primrec.fst (Primrec.const 1) (Primrec.const 0))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  have hrec : Primrec (fun l : List Bool =>
      List.recOn (motive := fun _ => ℕ) l 0 fun b _ ih => cond b 1 0 + 2 * ih) :=
    Primrec.list_rec Primrec.id (Primrec.const 0) (hstep.comp Primrec.snd).to₂
  refine hrec.of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · exact congrArg (fun k => 0 + 2 * k) ih
    · exact congrArg (fun k => 1 + 2 * k) ih

private lemma bodd_eq_decide_mod_two (n : ℕ) : Nat.bodd n = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.bodd_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

private lemma primrec_natToBits : Primrec natToBits := by
  let step : ℕ × List Bool → ℕ × List Bool := fun st =>
    Nat.casesOn (motive := fun _ => ℕ × List Bool) st.1 (0, st.2) fun _ =>
      (Nat.div2 st.1, Nat.bodd st.1 :: st.2)
  have hstep : Primrec step :=
    Primrec.nat_casesOn Primrec.fst
      (Primrec.pair (Primrec.const 0) Primrec.snd)
      ((Primrec.pair (Primrec.nat_div2.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.fst) Primrec.snd)).comp
        Primrec.fst).to₂
  have hiter : Primrec (fun n : ℕ => ((step^[n] (n, [])).2).reverse) :=
    Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const []))
        (hstep.comp Primrec.snd).to₂))
  have hinv : ∀ k m acc, m ≤ k →
      ((step^[k] (m, acc)).2).reverse = acc.reverse ++ natToBits m := by
    intro k
    induction k with
    | zero =>
      intro m acc hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [natToBits]
    | succ k ih =>
      intro m acc hm
      rw [Function.iterate_succ_apply]
      cases m with
      | zero =>
        change ((step^[k] (0, acc)).2).reverse = acc.reverse ++ natToBits 0
        exact ih 0 acc (Nat.zero_le k)
      | succ m' =>
        have hstep_eq : step (m' + 1, acc) =
            ((m' + 1) / 2, decide ((m' + 1) % 2 = 1) :: acc) := by
          simp only [step, Nat.div2_val, bodd_eq_decide_mod_two]
        rw [hstep_eq, ih ((m' + 1) / 2) (decide ((m' + 1) % 2 = 1) :: acc) (by omega)]
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        have hbits : natToBits (m' + 1) =
            decide ((m' + 1) % 2 = 1) :: natToBits ((m' + 1) / 2) := by
          rw [natToBits]
          simp
        rw [hbits]
  refine hiter.of_eq fun n => ?_
  simpa using hinv n n [] le_rfl

theorem computable_of_prefix_machine (s : InfSequence) (M : ComputableBitMachine)
    (hM : ∀ n : ℕ, seqPrefix s n ∈ M.eval (natToBits n)) : Computable s := by
  have h1 : Partrec (fun n : ℕ => M.eval (natToBits (n + 1))) :=
    M.eval_partrec.comp (primrec_natToBits.to_comp.comp Computable.succ)
  have h2 : Partrec₂ (fun (n : ℕ) (w : List Bool) => (w[n]? : Part Bool)) :=
    (Computable.ofOption (Computable.list_getElem?.comp Computable.snd Computable.fst)).to₂
  refine (h1.bind h2).of_eq_tot fun n => ?_
  rw [Part.mem_bind_iff]
  refine ⟨seqPrefix s (n + 1), hM (n + 1), ?_⟩
  simp [seqPrefix]

theorem computableMLRandom_no_prefix_machine {s : InfSequence} (hs : ComputableMLRandom s)
    (M : ComputableBitMachine) : ¬ ∀ n : ℕ, seqPrefix s n ∈ M.eval (natToBits n) :=
  fun hM => computable_not_computableMLRandom s (computable_of_prefix_machine s M hM) hs

noncomputable def piPrefixMachine : ComputableBitMachine where
  eval p := Part.some (seqPrefix piBinarySeq (bitsToNat p))
  eval_partrec := piBinaryPrefix_computable.comp primrec_bitsToNat.to_comp

theorem piBinarySeq_K_plain_le_of_bitSimulates (U : ComputableBitMachine) (c : ℕ)
    (hsim : BitSimulates U piPrefixMachine c) (n : ℕ) :
    Producible U (seqPrefix piBinarySeq n) ∧
    K_plain U (seqPrefix piBinarySeq n) ≤ Nat.log 2 n + 1 + c := by
  have hmem : seqPrefix piBinarySeq n ∈ piPrefixMachine.eval (natToBits n) := by
    simp only [piPrefixMachine, bitsToNat_natToBits, Part.mem_some_iff]
  obtain ⟨q, hq, hqlen⟩ := hsim (natToBits n) (seqPrefix piBinarySeq n) hmem
  refine ⟨⟨q, hq⟩, ?_⟩
  have hle : K_plain U (seqPrefix piBinarySeq n) ≤ q.length := K_plain_le_of_eval U hq
  have hbits := natToBits_length_le n
  omega

theorem piBinarySeq_K_plain_log_bound (U : ComputableBitMachine)
    (hU : IsUniversalBitMachine U) :
    ∃ c : ℕ, ∀ n : ℕ,
      Producible U (seqPrefix piBinarySeq n) ∧
      K_plain U (seqPrefix piBinarySeq n) ≤ Nat.log 2 n + 1 + c := by
  obtain ⟨c, hsim⟩ := hU piPrefixMachine
  exact ⟨c, fun n => piBinarySeq_K_plain_le_of_bitSimulates U c hsim n⟩

theorem pi_algorithmic_randomness_duality :
    (∃ s : InfSequence, ComputableMLRandom s) ∧
    (∃ U : ComputableBitMachine, IsUniversalBitMachine U) ∧
    ¬ ComputableMLRandom piBinarySeq ∧
    Computable piBinarySeq ∧
    (∀ U : ComputableBitMachine, IsUniversalBitMachine U →
      (∀ n : ℕ, ∃ w : List Bool, w.length = n ∧ Producible U w ∧ n ≤ K_plain U w) ∧
      ∃ c : ℕ, ∀ n : ℕ,
        Producible U (seqPrefix piBinarySeq n) ∧
        K_plain U (seqPrefix piBinarySeq n) ≤ Nat.log 2 n + 1 + c) :=
  ⟨exists_computableMLRandom, exists_universalBitMachine, piBinarySeq_not_computableMLRandom,
    piBinarySeq_computable, fun U hU =>
      ⟨exists_incompressible_string U hU, piBinarySeq_K_plain_log_bound U hU⟩⟩

assert_no_sorry tableMakersDilemma_defeat_zeroRun
assert_no_sorry tableMakersDilemma_defeat_maxDigitRun
assert_no_sorry tableMakersDilemma_defeat
assert_no_sorry tableMakersDilemma_defeat_nat
assert_no_sorry ratBaseDigit_eq_baseDigit_of_approx
assert_no_sorry totalBaseDigit_eq_baseDigit
assert_no_sorry polynomial_lookahead_digit_decidability
assert_no_sorry computablePi_toReal
assert_no_sorry piBinarySeq_computable
assert_no_sorry piBinaryPrefix_computable
assert_no_sorry exists_computableMLRandom
assert_no_sorry computable_not_computableMLRandom
assert_no_sorry piBinarySeq_fails_piMLTest
assert_no_sorry piBinarySeq_not_computableMLRandom
assert_no_sorry piBinarySeq_not_MLRandom
assert_no_sorry K_plain_spec
assert_no_sorry K_plain_le_of_eval
assert_no_sorry K_plain_le_of_bitSimulates
assert_no_sorry producible_of_isUniversal
assert_no_sorry universalBitMachine_isUniversal
assert_no_sorry exists_universalBitMachine
assert_no_sorry exists_incompressible_string
assert_no_sorry bitsToNat_natToBits
assert_no_sorry natToBits_length_le
assert_no_sorry computable_of_prefix_machine
assert_no_sorry computableMLRandom_no_prefix_machine
assert_no_sorry piBinarySeq_K_plain_le_of_bitSimulates
assert_no_sorry piBinarySeq_K_plain_log_bound
assert_no_sorry pi_algorithmic_randomness_duality

assert_pure_kernel tableMakersDilemma_defeat_zeroRun
assert_pure_kernel tableMakersDilemma_defeat_maxDigitRun
assert_pure_kernel tableMakersDilemma_defeat
assert_pure_kernel tableMakersDilemma_defeat_nat
assert_pure_kernel ratBaseDigit_eq_baseDigit_of_approx
assert_pure_kernel totalBaseDigit_eq_baseDigit
assert_pure_kernel polynomial_lookahead_digit_decidability
assert_pure_kernel computablePi_toReal
assert_pure_kernel piBinarySeq_computable
assert_pure_kernel piBinaryPrefix_computable
assert_pure_kernel exists_computableMLRandom
assert_pure_kernel computable_not_computableMLRandom
assert_pure_kernel piBinarySeq_fails_piMLTest
assert_pure_kernel piBinarySeq_not_computableMLRandom
assert_pure_kernel piBinarySeq_not_MLRandom
assert_pure_kernel K_plain_spec
assert_pure_kernel K_plain_le_of_eval
assert_pure_kernel K_plain_le_of_bitSimulates
assert_pure_kernel producible_of_isUniversal
assert_pure_kernel universalBitMachine_isUniversal
assert_pure_kernel exists_universalBitMachine
assert_pure_kernel exists_incompressible_string
assert_pure_kernel bitsToNat_natToBits
assert_pure_kernel natToBits_length_le
assert_pure_kernel computable_of_prefix_machine
assert_pure_kernel computableMLRandom_no_prefix_machine
assert_pure_kernel piBinarySeq_K_plain_le_of_bitSimulates
assert_pure_kernel piBinarySeq_K_plain_log_bound
assert_pure_kernel pi_algorithmic_randomness_duality

end PhysProof.NumberTheory.Pi
