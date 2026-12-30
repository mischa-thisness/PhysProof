import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Extremal 5D Black Hole Counting — For one extremal 5D black hole, the log of the string state count over A/(4G₅) tends to 1 for large N (Strominger–Vafa hep-th/9601029). Counting formula and charge relations are put in, not derived. -/

noncomputable section

open Finset Filter Topology MeasureTheory Matrix
open scoped BigOperators

namespace PhysProof.QuantumGravity.Extremal5DBlackHoleCounting

def modeSeries (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if k ∣ n then 2 else 0

def modeSeriesInt (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.map (Nat.castRingHom ℤ) (modeSeries k)

def modeFactor (k : ℕ) (q : ℝ) : ℝ :=
  (1 + q ^ k) / (1 - q ^ k)

def truncatedProduct (m N : ℕ) : PowerSeries ℕ :=
  ∏ k ∈ Finset.Icc 1 N, (modeSeries k) ^ m

def coloredOverpartitionCount (m n : ℕ) : ℕ :=
  PowerSeries.coeff n (truncatedProduct m n)

def stateCount (Q n : ℕ) : ℕ :=
  coloredOverpartitionCount (4 * Q) n

def normalizedColoredEntropy (m n : ℕ) : ℝ :=
  Real.log (coloredOverpartitionCount m n : ℝ) / Real.sqrt (n : ℝ)

def normalizedStateEntropy (Q n : ℕ) : ℝ :=
  Real.log (stateCount Q n : ℝ) / Real.sqrt (n : ℝ)

def bosonicModeSeries (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun n => if k ∣ n then 1 else 0

def bosonicModeSeriesInt (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.map (Nat.castRingHom ℤ) (bosonicModeSeries k)

def bosonicTruncatedProduct (m N : ℕ) : PowerSeries ℕ :=
  ∏ k ∈ Finset.Icc 1 N, (bosonicModeSeries k) ^ m

def bosonicStateCount (Q n : ℕ) : ℕ :=
  PowerSeries.coeff n (bosonicTruncatedProduct (4 * Q) n)

def normalizedBosonicEntropy (Q n : ℕ) : ℝ :=
  Real.log (bosonicStateCount Q n : ℝ) / Real.sqrt (n : ℝ)

private theorem coeff_X_pow_mul_of_lt {R : Type*} [Semiring R] (p : PowerSeries R)
    {n k : ℕ} (hnk : n < k) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries R) ^ k * p) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have hne : x.1 ≠ k := by omega
  rw [PowerSeries.coeff_X_pow, ite_eq_right hne, zero_mul]

private theorem coeff_modeSeries_zero (k : ℕ) :
    PowerSeries.coeff 0 (modeSeries k) = 1 := by
  simp only [modeSeries, PowerSeries.coeff_mk, ite_true]

private theorem coeff_modeSeries_of_lt {k j : ℕ} (hj0 : 1 ≤ j) (hjk : j < k) :
    PowerSeries.coeff j (modeSeries k) = 0 := by
  have hne : j ≠ 0 := by omega
  have hndvd : ¬ k ∣ j := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  simp only [modeSeries, PowerSeries.coeff_mk, ite_eq_right hne, ite_eq_right hndvd]

private theorem coeff_mul_of_unit_tail {A B : PowerSeries ℕ} {n : ℕ}
    (h0 : PowerSeries.coeff 0 A = 1)
    (htail : ∀ j, 1 ≤ j → j ≤ n → PowerSeries.coeff j A = 0) :
    PowerSeries.coeff n (A * B) = PowerSeries.coeff n B := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
  · rw [h0, one_mul]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi1 : 1 ≤ i := by
      by_contra h
      have hi0 : i = 0 := by omega
      subst hi0
      have hj : j = n := by omega
      subst hj
      exact hne rfl
    have hin : i ≤ n := by omega
    rw [htail i hi1 hin, zero_mul]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr (zero_add n))).elim

private theorem coeff_pow_unit_tail {A : PowerSeries ℕ} {n : ℕ}
    (h0 : PowerSeries.coeff 0 A = 1)
    (htail : ∀ j, 1 ≤ j → j ≤ n → PowerSeries.coeff j A = 0) (m : ℕ) :
    PowerSeries.coeff 0 (A ^ m) = 1 ∧
      ∀ j, 1 ≤ j → j ≤ n → PowerSeries.coeff j (A ^ m) = 0 := by
  induction m with
  | zero =>
    refine ⟨by rw [pow_zero, PowerSeries.coeff_one, ite_eq_left rfl], fun j hj _ => ?_⟩
    rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega)]
  | succ m ih =>
    rw [pow_succ']
    refine ⟨?_, fun j hj hjn => ?_⟩
    · rw [coeff_mul_of_unit_tail h0 (fun i hi h0' => by omega), ih.1]
    · rw [coeff_mul_of_unit_tail h0 (fun i hi hij => htail i hi (le_trans hij hjn))]
      exact ih.2 j hj hjn

private theorem coeff_pow_ge_one_of_coeff_zero {A : PowerSeries ℕ}
    (h0 : PowerSeries.coeff 0 A = 1) (m : ℕ) :
    PowerSeries.coeff 0 (A ^ m) = 1 :=
  (coeff_pow_unit_tail (n := 0) h0 (fun j hj h0' => by omega) m).1

private theorem coeff_prod_modeSeries_zero (s : Finset ℕ) (m : ℕ) :
    PowerSeries.coeff 0 (∏ k ∈ s, (modeSeries k) ^ m) = 1 := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one, ite_eq_left rfl]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_pow_ge_one_of_coeff_zero (coeff_modeSeries_zero a) m, ih,
      one_mul]

private theorem coeff_truncatedProduct_zero (m N : ℕ) :
    PowerSeries.coeff 0 (truncatedProduct m N) = 1 :=
  coeff_prod_modeSeries_zero (Finset.Icc 1 N) m

private theorem coeff_le_coeff_mul_of_coeff_zero_pos (A B : PowerSeries ℕ)
    (h0 : 1 ≤ PowerSeries.coeff 0 A) (n : ℕ) :
    PowerSeries.coeff n B ≤ PowerSeries.coeff n (A * B) := by
  rw [PowerSeries.coeff_mul]
  have hmem : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
  calc PowerSeries.coeff n B
      ≤ PowerSeries.coeff 0 A * PowerSeries.coeff n B :=
        Nat.le_mul_of_pos_left _ h0
    _ ≤ ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B :=
        Finset.single_le_sum (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B)
          (fun _ _ => Nat.zero_le _) hmem

private theorem coeff_truncatedProduct_mono_N (m n : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    PowerSeries.coeff n (truncatedProduct m N₁) ≤ PowerSeries.coeff n (truncatedProduct m N₂) := by
  induction h with
  | refl => exact le_refl _
  | @step N hN ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    unfold truncatedProduct
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    refine le_trans ih (coeff_le_coeff_mul_of_coeff_zero_pos _ _ ?_ n)
    rw [coeff_pow_ge_one_of_coeff_zero (coeff_modeSeries_zero (N + 1)) m]

theorem modeSeries_mul_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 - PowerSeries.X ^ k) * modeSeriesInt k = 1 + PowerSeries.X ^ k := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  unfold modeSeriesInt
  by_cases hlt : n < k
  · rw [coeff_X_pow_mul_of_lt _ hlt, sub_zero, PowerSeries.coeff_map]
    by_cases hn0 : n = 0
    · subst hn0
      have h0k : (0 : ℕ) ≠ k := by omega
      simp only [modeSeries, PowerSeries.coeff_mk, ite_true, ite_eq_right h0k, add_zero, map_one]
    · have hndvd : ¬ k ∣ n := fun h => by
        have := Nat.le_of_dvd (by omega) h
        omega
      have hnk : n ≠ k := by omega
      simp only [modeSeries, PowerSeries.coeff_mk, ite_eq_right hn0, ite_eq_right hndvd, ite_eq_right hnk,
        add_zero, map_zero]
  · have hge : k ≤ n := Nat.le_of_not_lt hlt
    obtain ⟨d, rfl⟩ : ∃ d, n = d + k := ⟨n - k, by omega⟩
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_map, PowerSeries.coeff_map]
    have hdk_ne : d + k ≠ 0 := by omega
    by_cases hd0 : d = 0
    · subst hd0
      have hk0 : k ≠ 0 := by omega
      have h1 : (if k = 0 then (1 : ℕ) else if k ∣ k then 2 else 0) = 2 := by
        rw [ite_eq_right hk0, ite_eq_left (dvd_refl k)]
      have h2 : (if k = 0 then (1 : ℤ) else 0) = 0 := ite_eq_right hk0
      simp only [zero_add, modeSeries, PowerSeries.coeff_mk, ite_true, map_one]
      rw [h1, h2]
      norm_num
    · have hdk_ne_k : d + k ≠ k := by omega
      have hdvd_iff : k ∣ d + k ↔ k ∣ d := Nat.dvd_add_self_right
      simp only [modeSeries, PowerSeries.coeff_mk, ite_eq_right hdk_ne, ite_eq_right hd0, ite_eq_right hdk_ne_k,
        add_zero, hdvd_iff]
      split_ifs <;> simp

theorem truncatedProduct_mul_denom (m N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ m) *
      PowerSeries.map (Nat.castRingHom ℤ) (truncatedProduct m N) =
    ∏ k ∈ Finset.Icc 1 N, (1 + PowerSeries.X ^ k : PowerSeries ℤ) ^ m := by
  unfold truncatedProduct
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [map_pow, ← mul_pow]
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  change ((1 - PowerSeries.X ^ k) * modeSeriesInt k) ^ m = _
  rw [modeSeries_mul_one_sub_X_pow k hk1]

theorem truncatedProduct_coeff_stabilizes (m n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n (truncatedProduct m N) = coloredOverpartitionCount m n := by
  unfold coloredOverpartitionCount
  induction hN with
  | refl => rfl
  | @step N hN ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    unfold truncatedProduct
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have htail := coeff_pow_unit_tail (coeff_modeSeries_zero (N + 1))
      (fun j hj1 hjn => coeff_modeSeries_of_lt hj1 (lt_of_le_of_lt hjn (Nat.lt_succ_of_le hN))) m
    rw [coeff_mul_of_unit_tail htail.1 htail.2]
    exact ih

theorem stateCount_eq_coeff_truncatedProduct (Q n N : ℕ) (hN : n ≤ N) :
    stateCount Q n = PowerSeries.coeff n (truncatedProduct (4 * Q) N) :=
  (truncatedProduct_coeff_stabilizes (4 * Q) n N hN).symm

theorem modeFactor_mul_one_sub (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    modeFactor k q * (1 - q ^ k) = 1 + q ^ k := by
  unfold modeFactor
  have hqk : q ^ k < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hne : 1 - q ^ k ≠ 0 := by linarith
  exact div_mul_cancel₀ (1 + q ^ k) hne

private theorem cauchy_mul_hasSum_of_norm {f g : ℕ → ℝ} {a b : ℝ}
    (hf_norm : Summable fun n => ‖f n‖) (hg_norm : Summable fun n => ‖g n‖)
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n => ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) (a * b) := by
  have hsum : Summable fun n => ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 :=
    summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf.summable hg_norm hg.summable
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  rw [hf.tsum_eq, hg.tsum_eq] at htsum
  have hhas := hsum.hasSum
  rwa [← htsum] at hhas

private theorem powerSeries_mul_hasSum {A B : PowerSeries ℕ} {q a b : ℝ} (hq0 : 0 ≤ q)
    (hA : HasSum (fun n => ((PowerSeries.coeff n A : ℕ) : ℝ) * q ^ n) a)
    (hB : HasSum (fun n => ((PowerSeries.coeff n B : ℕ) : ℝ) * q ^ n) b) :
    HasSum (fun n => ((PowerSeries.coeff n (A * B) : ℕ) : ℝ) * q ^ n) (a * b) := by
  have hAnorm : Summable fun n => ‖((PowerSeries.coeff n A : ℕ) : ℝ) * q ^ n‖ := by
    refine hA.summable.congr fun n => ?_
    exact (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n))).symm
  have hBnorm : Summable fun n => ‖((PowerSeries.coeff n B : ℕ) : ℝ) * q ^ n‖ := by
    refine hB.summable.congr fun n => ?_
    exact (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n))).symm
  have hhas := cauchy_mul_hasSum_of_norm hAnorm hBnorm hA hB
  refine hhas.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [Nat.cast_mul, ← hp, pow_add]
  ring

private theorem powerSeries_pow_hasSum {A : PowerSeries ℕ} {q a : ℝ} (hq0 : 0 ≤ q)
    (hA : HasSum (fun n => ((PowerSeries.coeff n A : ℕ) : ℝ) * q ^ n) a) (m : ℕ) :
    HasSum (fun n => ((PowerSeries.coeff n (A ^ m) : ℕ) : ℝ) * q ^ n) (a ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    refine h1.congr_fun fun n => ?_
    rw [PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ m ih =>
    rw [pow_succ', pow_succ']
    exact powerSeries_mul_hasSum hq0 hA ih

theorem modeSeries_hasSum_real (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (modeSeries k) : ℕ) : ℝ) * q ^ n)
      (modeFactor k q) := by
  have hk0 : k ≠ 0 := by omega
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0 hq1 hk0
  have hinj : Function.Injective (fun r : ℕ => r * k) := mul_left_injective₀ hk0
  have hsupp : ∀ n ∉ Set.range (fun r : ℕ => r * k),
      ((PowerSeries.coeff n (modeSeries k) : ℕ) : ℝ) * q ^ n = 0 := by
    intro n hn
    have hne0 : n ≠ 0 := by
      intro h0; subst h0; exact hn ⟨0, zero_mul k⟩
    have hndvd : ¬ k ∣ n := by
      rintro ⟨r, rfl⟩
      exact hn ⟨r, mul_comm r k⟩
    simp only [modeSeries, PowerSeries.coeff_mk, ite_eq_right hne0, ite_eq_right hndvd, Nat.cast_zero, zero_mul]
  rw [← hinj.hasSum_iff hsupp]
  rw [← hasSum_nat_add_iff' 1]
  rw [Finset.sum_range_one]
  dsimp only [Function.comp_apply]
  have h0 : ((PowerSeries.coeff (0 * k) (modeSeries k) : ℕ) : ℝ) * q ^ (0 * k) = 1 := by
    simp only [zero_mul, modeSeries, PowerSeries.coeff_mk, ite_true, Nat.cast_one, pow_zero, mul_one]
  rw [h0]
  have hgeom := (hasSum_geometric_of_lt_one hqk0 hqk1).mul_left (2 * q ^ k)
  have hval : 2 * q ^ k * (1 - q ^ k)⁻¹ = modeFactor k q - 1 := by
    unfold modeFactor
    have hne : 1 - q ^ k ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hgeom
  refine hgeom.congr_fun fun r => ?_
  have hne : (r + 1) * k ≠ 0 := by positivity
  have hdvd : k ∣ (r + 1) * k := dvd_mul_left k (r + 1)
  change ((PowerSeries.coeff ((r + 1) * k) (modeSeries k) : ℕ) : ℝ) * q ^ ((r + 1) * k) =
    2 * q ^ k * (q ^ k) ^ r
  unfold modeSeries
  rw [PowerSeries.coeff_mk, ite_eq_right hne, ite_eq_left hdvd, Nat.cast_ofNat, add_mul, one_mul, pow_add,
    pow_mul]
  ring

theorem truncatedProduct_hasSum (m N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (truncatedProduct m N) : ℕ) : ℝ) * q ^ n)
      (∏ k ∈ Finset.Icc 1 N, modeFactor k q ^ m) := by
  unfold truncatedProduct
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.prod_empty]
    have h1 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    refine h1.congr_fun fun n => ?_
    rw [PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have hk := powerSeries_pow_hasSum hq0
      (modeSeries_hasSum_real (N + 1) (by omega) q hq0 hq1) m
    exact powerSeries_mul_hasSum hq0 hk ih

private theorem hasSum_odd_inv_sq :
    HasSum (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  have heven : HasSum (fun j : ℕ => (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have h := hasSum_zeta_two.mul_left ((1 : ℝ) / 4)
    have hval : (1 : ℝ) / 4 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rw [hval] at h
    refine h.congr_fun fun j => ?_
    push_cast
    ring
  have hodd_sum : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
    hasSum_zeta_two.summable.comp_injective (fun a b hab => by omega)
  have hcomb : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      (Real.pi ^ 2 / 24 + ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
    heven.even_add_odd hodd_sum.hasSum
  have heq : Real.pi ^ 2 / 24 + ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 =
      Real.pi ^ 2 / 6 := hcomb.unique hasSum_zeta_two
  have hval : ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by linarith
  rw [← hval]
  exact hodd_sum.hasSum

private theorem sum_exp_neg_le_inv (y : ℝ) (hy : 0 < y) (n : ℕ) :
    y * (∑ k ∈ Finset.Icc 1 n, (Real.exp (-y)) ^ k) ≤ 1 := by
  have hr0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have hr1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun k : ℕ => Real.exp (-y) * (Real.exp (-y)) ^ k)
      (Real.exp (-y) * (1 - Real.exp (-y))⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-y))
  have hle_tsum : ∑ k ∈ Finset.Icc 1 n, (Real.exp (-y)) ^ k ≤
      Real.exp (-y) * (1 - Real.exp (-y))⁻¹ := by
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (Real.exp (-y)) ^ k =
        ∑ k ∈ Finset.range n, Real.exp (-y) * (Real.exp (-y)) ^ k := by
      clear hgeom
      induction n with
      | zero => simp
      | succ m ihm =>
        have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Finset.sum_range_succ,
          ihm, pow_succ', add_comm]
    rw [hsum_eq]
    exact sum_le_hasSum (Finset.range n) (fun k _ => mul_nonneg hr0 (pow_nonneg hr0 k)) hgeom
  have hexp_le : y ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
  have hpos_sub : 0 < 1 - Real.exp (-y) := by linarith
  have hstep : y * (Real.exp (-y) * (1 - Real.exp (-y))⁻¹) ≤ 1 := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp y := Real.exp_pos y
    have hden : 0 < Real.exp y - 1 := by linarith
    have heq : y * ((Real.exp y)⁻¹ * (1 - (Real.exp y)⁻¹)⁻¹) = y / (Real.exp y - 1) := by
      have h1 : (Real.exp y)⁻¹ ≠ 0 := inv_ne_zero hexp_pos.ne'
      have h2 : Real.exp y - 1 ≠ 0 := hden.ne'
      have h3 : 1 - (Real.exp y)⁻¹ = (Real.exp y - 1) * (Real.exp y)⁻¹ := by
        field_simp
      rw [h3, mul_inv, inv_inv]
      field_simp
    rw [heq, div_le_one hden]
    exact hexp_le
  exact le_trans (mul_le_mul_of_nonneg_left hle_tsum hy.le) hstep

private theorem prod_modeFactor_le_exp (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, modeFactor k (Real.exp (-β)) ≤ Real.exp (Real.pi ^ 2 / (4 * β)) := by
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      HasSum (fun j : ℕ =>
        (2 : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ)) * (Real.exp (-β) ^ k) ^ (2 * j + 1))
        (Real.log (modeFactor k (Real.exp (-β)))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hq0 : 0 < Real.exp (-β) ^ k := pow_pos (Real.exp_pos _) k
    have hq1 : Real.exp (-β) ^ k < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
    have habs : |Real.exp (-β) ^ k| < 1 := by rwa [abs_of_pos hq0]
    have hlog : Real.log (modeFactor k (Real.exp (-β))) =
        Real.log (1 + Real.exp (-β) ^ k) - Real.log (1 - Real.exp (-β) ^ k) := by
      unfold modeFactor
      exact Real.log_div (by linarith) (by linarith)
    rw [hlog]
    refine (Real.hasSum_log_sub_log_of_abs_lt_one habs).congr_fun fun j => ?_
    push_cast
    ring
  have hsum_all := hasSum_sum hterm
  have hdom : HasSum (fun j : ℕ => (2 / β) * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2))
      (Real.pi ^ 2 / (4 * β)) := by
    have h := hasSum_odd_inv_sq.mul_left (2 / β)
    have hval : 2 / β * (Real.pi ^ 2 / 8) = Real.pi ^ 2 / (4 * β) := by ring
    rwa [hval] at h
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, Real.log (modeFactor k (Real.exp (-β))) ≤
      Real.pi ^ 2 / (4 * β) := by
    refine hasSum_le (fun j => ?_) hsum_all hdom
    have hc : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy : 0 < ((2 * j + 1 : ℕ) : ℝ) * β := mul_pos hc hβ
    have hrew : ∑ k ∈ Finset.Icc 1 n,
        (2 : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ)) * (Real.exp (-β) ^ k) ^ (2 * j + 1) =
        (2 : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * β))) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hrew]
    have hbound := sum_exp_neg_le_inv (((2 * j + 1 : ℕ) : ℝ) * β) hy n
    have hle : ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * β))) ^ k ≤
        1 / (((2 * j + 1 : ℕ) : ℝ) * β) := by
      rw [le_div_iff₀ hy, mul_comm]
      exact hbound
    calc (2 : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * β))) ^ k
        ≤ (2 : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ)) * (1 / (((2 * j + 1 : ℕ) : ℝ) * β)) := by
          exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 / β) * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
          field_simp
  have hprod_eq : ∏ k ∈ Finset.Icc 1 n, modeFactor k (Real.exp (-β)) =
      Real.exp (∑ k ∈ Finset.Icc 1 n, Real.log (modeFactor k (Real.exp (-β)))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hqk1 : Real.exp (-β) ^ k < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
    have hmf_pos : 0 < modeFactor k (Real.exp (-β)) := by
      unfold modeFactor
      exact div_pos (by positivity) (by linarith)
    exact (Real.exp_log hmf_pos).symm
  rw [hprod_eq]
  exact Real.exp_le_exp.mpr hsum_le

private theorem coloredOverpartitionCount_le_exp_of_beta (m n : ℕ) (β : ℝ) (hβ : 0 < β) :
    (coloredOverpartitionCount m n : ℝ) ≤
      Real.exp ((m : ℝ) * (Real.pi ^ 2 / (4 * β)) + β * (n : ℝ)) := by
  have hq0 : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hq1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hhas := truncatedProduct_hasSum m n (Real.exp (-β)) hq0 hq1
  have hterm_le : (coloredOverpartitionCount m n : ℝ) * (Real.exp (-β)) ^ n ≤
      ∏ k ∈ Finset.Icc 1 n, modeFactor k (Real.exp (-β)) ^ m := by
    unfold coloredOverpartitionCount
    have h1 := hhas.summable.le_tsum n
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 j))
    rwa [hhas.tsum_eq] at h1
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 n, modeFactor k (Real.exp (-β)) := by
    refine Finset.prod_nonneg fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hqk1 : Real.exp (-β) ^ k < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    unfold modeFactor
    exact (div_pos (by positivity) (by linarith)).le
  have hprod_le : ∏ k ∈ Finset.Icc 1 n, modeFactor k (Real.exp (-β)) ^ m ≤
      Real.exp ((m : ℝ) * (Real.pi ^ 2 / (4 * β))) := by
    rw [Finset.prod_pow, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hprod_nn (prod_modeFactor_le_exp β hβ n) m
  have hcombined : (coloredOverpartitionCount m n : ℝ) * Real.exp (-(β * (n : ℝ))) ≤
      Real.exp ((m : ℝ) * (Real.pi ^ 2 / (4 * β))) := by
    have hpow : (Real.exp (-β)) ^ n = Real.exp (-(β * (n : ℝ))) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [← hpow]
    exact le_trans hterm_le hprod_le
  calc (coloredOverpartitionCount m n : ℝ)
      = ((coloredOverpartitionCount m n : ℝ) * Real.exp (-(β * (n : ℝ)))) *
          Real.exp (β * (n : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp ((m : ℝ) * (Real.pi ^ 2 / (4 * β))) * Real.exp (β * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcombined (Real.exp_pos _).le
    _ = Real.exp ((m : ℝ) * (Real.pi ^ 2 / (4 * β)) + β * (n : ℝ)) :=
        (Real.exp_add _ _).symm

theorem coloredOverpartitionCount_le_exp (m n : ℕ) :
    (coloredOverpartitionCount m n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt ((m * n : ℕ) : ℝ)) := by
  by_cases hm : m = 0
  · subst hm
    simp only [zero_mul, Nat.cast_zero, Real.sqrt_zero, mul_zero, Real.exp_zero]
    unfold coloredOverpartitionCount truncatedProduct
    simp only [pow_zero, Finset.prod_const_one, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  · by_cases hn : n = 0
    · subst hn
      simp only [mul_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero, Real.exp_zero]
      unfold coloredOverpartitionCount
      rw [coeff_truncatedProduct_zero, Nat.cast_one]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      set β : ℝ := Real.pi * Real.sqrt ((m : ℝ) / (4 * (n : ℝ)))
      have hβ : 0 < β := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
      have h := coloredOverpartitionCount_le_exp_of_beta m n β hβ
      have harg : (m : ℝ) * (Real.pi ^ 2 / (4 * β)) + β * (n : ℝ) =
          Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) := by
        have hsqrt_mn : Real.sqrt ((m * n : ℕ) : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ) := by
          rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le]
        have hβ_eq : β = Real.pi * Real.sqrt (m : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
          dsimp only [β]
          rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4]
          ring
        rw [hsqrt_mn, hβ_eq]
        have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hm_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        have hn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp
        nlinarith [hm_sq, hn_sq]
      rwa [harg] at h

theorem stateCount_le_exp (Q n : ℕ) :
    (stateCount Q n : ℝ) ≤ Real.exp (2 * Real.pi * Real.sqrt ((Q * n : ℕ) : ℝ)) := by
  unfold stateCount
  have h := coloredOverpartitionCount_le_exp (4 * Q) n
  have harg : Real.pi * Real.sqrt ((4 * Q * n : ℕ) : ℝ) =
      2 * Real.pi * Real.sqrt ((Q * n : ℕ) : ℝ) := by
    rw [show (4 * Q * n : ℕ) = 4 * (Q * n) by ring, Nat.cast_mul, Nat.cast_ofNat,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    ring
  rwa [harg] at h

theorem stateCount_generating_function (Q : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => (stateCount Q n : ℝ) * q ^ n) ∧
    Tendsto (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, modeFactor k q ^ (4 * Q)) atTop
      (𝓝 (∑' n : ℕ, (stateCount Q n : ℝ) * q ^ n)) := by
  by_cases hq_zero : q = 0
  · subst hq_zero
    have hsum : HasSum (fun n : ℕ => (stateCount Q n : ℝ) * (0 : ℝ) ^ n) 1 := by
      have h1 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
      refine h1.congr_fun fun n => ?_
      cases n with
      | zero =>
        simp only [ite_true, pow_zero, mul_one, stateCount, coloredOverpartitionCount,
          coeff_truncatedProduct_zero, Nat.cast_one]
      | succ n =>
        simp only [Nat.succ_ne_zero, ite_false, zero_pow (Nat.succ_ne_zero n), mul_zero]
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq]
    have hprod : ∀ N : ℕ, ∏ k ∈ Finset.Icc 1 N, modeFactor k 0 ^ (4 * Q) = 1 := by
      intro N
      refine Finset.prod_eq_one fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      unfold modeFactor
      rw [zero_pow (by omega : k ≠ 0)]
      norm_num
    simp_rw [hprod]
    exact tendsto_const_nhds
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
    have hlog_pos : 0 < -Real.log q := by
      linarith [Real.log_neg hq_pos hq1]
    have hsummable : Summable (fun n : ℕ => (stateCount Q n : ℝ) * q ^ n) := by
      have hratio_pos : 0 < Real.exp (Real.log q / 2) := Real.exp_pos _
      have hratio_lt : Real.exp (Real.log q / 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [Real.log_neg hq_pos hq1])
      have hgeom : Summable (fun n : ℕ => (Real.exp (Real.log q / 2)) ^ n) :=
        summable_geometric_of_lt_one hratio_pos.le hratio_lt
      refine Summable.of_norm_bounded_eventually_nat hgeom ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ((4 * Real.pi * Real.sqrt (Q : ℝ) / (-Real.log q)) ^ 2) + 1)] with n hn
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n))]
      have hbound := stateCount_le_exp Q n
      have hqn : q ^ n = Real.exp ((n : ℝ) * Real.log q) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]
        ring_nf
      rw [hqn, ← Real.exp_natCast_mul]
      calc (stateCount Q n : ℝ) * Real.exp ((n : ℝ) * Real.log q)
          ≤ Real.exp (2 * Real.pi * Real.sqrt ((Q * n : ℕ) : ℝ)) *
              Real.exp ((n : ℝ) * Real.log q) :=
            mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
        _ = Real.exp (2 * Real.pi * Real.sqrt ((Q * n : ℕ) : ℝ) + (n : ℝ) * Real.log q) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp ((n : ℝ) * (Real.log q / 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hn_real : (4 * Real.pi * Real.sqrt (Q : ℝ) / (-Real.log q)) ^ 2 ≤ (n : ℝ) := by
              have h1 : (Nat.ceil ((4 * Real.pi * Real.sqrt (Q : ℝ) / (-Real.log q)) ^ 2) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (by omega : Nat.ceil ((4 * Real.pi * Real.sqrt (Q : ℝ) / (-Real.log q)) ^ 2) ≤ n)
              exact le_trans (Nat.le_ceil _) h1
            have hsqrt_le : 4 * Real.pi * Real.sqrt (Q : ℝ) / (-Real.log q) ≤ Real.sqrt (n : ℝ) := by
              have hnn : 0 ≤ 4 * Real.pi * Real.sqrt (Q : ℝ) / (-Real.log q) := by positivity
              rw [← Real.sqrt_sq hnn]
              exact Real.sqrt_le_sqrt hn_real
            have hmul : 4 * Real.pi * Real.sqrt (Q : ℝ) ≤ Real.sqrt (n : ℝ) * (-Real.log q) := by
              rwa [div_le_iff₀ hlog_pos] at hsqrt_le
            have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg n)
            have hqmul : Real.sqrt ((Q * n : ℕ) : ℝ) = Real.sqrt (Q : ℝ) * Real.sqrt (n : ℝ) := by
              rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg Q)]
            rw [hqmul]
            nlinarith [Real.sqrt_nonneg (n : ℝ), hsqn, hmul]
    refine ⟨hsummable, ?_⟩
    have hprod_eq : ∀ N : ℕ, ∏ k ∈ Finset.Icc 1 N, modeFactor k q ^ (4 * Q) =
        ∑' n : ℕ, ((PowerSeries.coeff n (truncatedProduct (4 * Q) N) : ℕ) : ℝ) * q ^ n := fun N =>
      (truncatedProduct_hasSum (4 * Q) N q hq0 hq1).tsum_eq.symm
    simp_rw [hprod_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (stateCount Q n : ℝ) * q ^ n)
      (h := fun _ : ℕ => ∑' n : ℕ, (stateCount Q n : ℝ) * q ^ n)
      ((hsummable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
      tendsto_const_nhds (fun N => ?_) (fun N => ?_)
    · have hhasN := truncatedProduct_hasSum (4 * Q) N q hq0 hq1
      have hsum_eq : ∑ n ∈ Finset.range (N + 1), (stateCount Q n : ℝ) * q ^ n =
          ∑ n ∈ Finset.range (N + 1),
            ((PowerSeries.coeff n (truncatedProduct (4 * Q) N) : ℕ) : ℝ) * q ^ n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        rw [stateCount_eq_coeff_truncatedProduct Q n N (by omega)]
      dsimp only
      rw [hsum_eq, hhasN.tsum_eq]
      exact sum_le_hasSum (Finset.range (N + 1))
        (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n)) hhasN
    · have hhasN := truncatedProduct_hasSum (4 * Q) N q hq0 hq1
      refine hasSum_le (fun n => ?_) hhasN.summable.hasSum hsummable.hasSum
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 n)
      by_cases hle : N ≤ n
      · exact_mod_cast coeff_truncatedProduct_mono_N (4 * Q) n hle
      · rw [← stateCount_eq_coeff_truncatedProduct Q n N (by omega)]

private theorem coeff_modeSeries_one_pos (j : ℕ) :
    1 ≤ PowerSeries.coeff j (modeSeries 1) := by
  by_cases hj : j = 0
  · subst hj; rw [coeff_modeSeries_zero]
  · simp only [modeSeries, PowerSeries.coeff_mk, ite_eq_right hj, one_dvd, ite_true]
    omega

theorem coloredOverpartitionCount_pos (m n : ℕ) (hm : 1 ≤ m) :
    0 < coloredOverpartitionCount m n := by
  by_cases hn : n = 0
  · subst hn
    unfold coloredOverpartitionCount
    rw [coeff_truncatedProduct_zero]
    omega
  · have hn1 : 1 ≤ n := by omega
    unfold coloredOverpartitionCount
    have hfactor : truncatedProduct m n =
        modeSeries 1 * ((modeSeries 1) ^ (m - 1) * ∏ k ∈ Finset.Icc 2 n, (modeSeries k) ^ m) := by
      unfold truncatedProduct
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      have hpow : (modeSeries 1) ^ m = modeSeries 1 * (modeSeries 1) ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq]
        rw [pow_succ']
      rw [hpow, mul_assoc]
    rw [hfactor]
    have hR0 : PowerSeries.coeff 0
        ((modeSeries 1) ^ (m - 1) * ∏ k ∈ Finset.Icc 2 n, (modeSeries k) ^ m) = 1 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      rw [coeff_pow_ge_one_of_coeff_zero (coeff_modeSeries_zero 1) (m - 1),
        coeff_prod_modeSeries_zero (Finset.Icc 2 n) m, one_mul]
    rw [PowerSeries.coeff_mul]
    have hmem : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (add_zero n)
    have hge : 1 ≤ PowerSeries.coeff n (modeSeries 1) *
        PowerSeries.coeff 0 ((modeSeries 1) ^ (m - 1) * ∏ k ∈ Finset.Icc 2 n, (modeSeries k) ^ m) := by
      rw [hR0, mul_one]
      exact coeff_modeSeries_one_pos n
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans hge
      (Finset.single_le_sum (f := fun p : ℕ × ℕ =>
        PowerSeries.coeff p.1 (modeSeries 1) *
          PowerSeries.coeff p.2 ((modeSeries 1) ^ (m - 1) * ∏ k ∈ Finset.Icc 2 n, (modeSeries k) ^ m))
        (fun _ _ => Nat.zero_le _) hmem))

theorem stateCount_pos (Q n : ℕ) (hQ : 1 ≤ Q) :
    0 < stateCount Q n :=
  coloredOverpartitionCount_pos (4 * Q) n (by omega)

theorem coloredOverpartitionCount_mono (m : ℕ) (hm : 1 ≤ m) {a b : ℕ} (hab : a ≤ b) :
    coloredOverpartitionCount m a ≤ coloredOverpartitionCount m b := by
  by_cases heq : a = b
  · subst heq; exact le_refl _
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hb1 : 1 ≤ b := by omega
    rw [← truncatedProduct_coeff_stabilizes m a b hab,
      ← truncatedProduct_coeff_stabilizes m b b (le_refl b)]
    set R : PowerSeries ℕ := (modeSeries 1) ^ (m - 1) * ∏ k ∈ Finset.Icc 2 b, (modeSeries k) ^ m
    have hfactor : truncatedProduct m b = modeSeries 1 * R := by
      unfold truncatedProduct
      have hIcc : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      have hpow : (modeSeries 1) ^ m = modeSeries 1 * (modeSeries 1) ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq]
        rw [pow_succ']
      rw [hpow, mul_assoc]
    rw [hfactor]
    have hcoeff : ∀ j : ℕ, PowerSeries.coeff j (modeSeries 1 * R) =
        PowerSeries.coeff j R + 2 * ∑ i ∈ Finset.range j, PowerSeries.coeff i R := by
      intro j
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => PowerSeries.coeff x (modeSeries 1) * PowerSeries.coeff y R)]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, coeff_modeSeries_zero, one_mul]
      have hsum : ∑ k ∈ Finset.range j,
          PowerSeries.coeff (k + 1) (modeSeries 1) * PowerSeries.coeff (j - (k + 1)) R =
          2 * ∑ i ∈ Finset.range j, PowerSeries.coeff i R := by
        rw [Finset.mul_sum]
        have h1 : ∑ k ∈ Finset.range j,
            PowerSeries.coeff (k + 1) (modeSeries 1) * PowerSeries.coeff (j - (k + 1)) R =
            ∑ k ∈ Finset.range j, 2 * PowerSeries.coeff (j - 1 - k) R := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          simp only [modeSeries, PowerSeries.coeff_mk, ite_eq_right hk1, one_dvd, ite_true]
          rw [Nat.sub_sub, add_comm 1 k]
        rw [h1]
        have hrev := Finset.sum_range_reflect (fun i => 2 * PowerSeries.coeff i R) j
        exact hrev
      rw [hsum, add_comm]
    rw [hcoeff a, hcoeff b]
    have hsub : Finset.range (a + 1) ⊆ Finset.range b :=
      Finset.range_mono (by omega)
    have hle_sum : ∑ i ∈ Finset.range (a + 1), PowerSeries.coeff i R ≤
        ∑ i ∈ Finset.range b, PowerSeries.coeff i R :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_range_succ] at hle_sum
    omega

private def modeMean (k : ℕ) (q : ℝ) : ℝ :=
  2 * (k : ℝ) * q ^ k / (1 - q ^ (2 * k))

private def modeVar (k : ℕ) (q : ℝ) : ℝ :=
  2 * (k : ℝ) ^ 2 * q ^ k * (1 + q ^ (2 * k)) / (1 - q ^ (2 * k)) ^ 2

private def truncMass (K : ℕ) (q : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 K, modeFactor k q

private def truncMean (K : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, modeMean k q

private def truncVar (K : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, modeVar k q

private def logTruncMass (K : ℕ) (β : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, Real.log (modeFactor k (Real.exp (-β)))

private theorem modeSeries_first_moment (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * (((PowerSeries.coeff n (modeSeries k) : ℕ) : ℝ) * q ^ n))
      (modeMean k q * modeFactor k q) := by
  have hk0 : k ≠ 0 := by omega
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0 hq1 hk0
  have hnorm : ‖q ^ k‖ < 1 := by rwa [Real.norm_of_nonneg hqk0]
  have hinj : Function.Injective (fun r : ℕ => r * k) := mul_left_injective₀ hk0
  have hsupp : ∀ n ∉ Set.range (fun r : ℕ => r * k),
      (n : ℝ) * (((PowerSeries.coeff n (modeSeries k) : ℕ) : ℝ) * q ^ n) = 0 := by
    intro n hn
    have hne0 : n ≠ 0 := by intro h0; subst h0; exact hn ⟨0, zero_mul k⟩
    have hndvd : ¬ k ∣ n := by rintro ⟨r, rfl⟩; exact hn ⟨r, mul_comm r k⟩
    simp only [modeSeries, PowerSeries.coeff_mk]
    rw [ite_eq_right hne0, ite_eq_right hndvd]
    simp
  rw [← hinj.hasSum_iff hsupp]
  have hbase := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (2 * (k : ℝ))
  have hval : 2 * (k : ℝ) * (q ^ k / (1 - q ^ k) ^ 2) = modeMean k q * modeFactor k q := by
    unfold modeMean modeFactor
    have h1 : 1 - q ^ k ≠ 0 := by linarith
    have h2 : 1 + q ^ k ≠ 0 := by positivity
    have h3 : 1 - q ^ (2 * k) = (1 - q ^ k) * (1 + q ^ k) := by
      rw [mul_comm 2 k, pow_mul]; ring
    rw [h3]
    field_simp
  rw [hval] at hbase
  refine hbase.congr_fun fun r => ?_
  change ((r * k : ℕ) : ℝ) * (((PowerSeries.coeff (r * k) (modeSeries k) : ℕ) : ℝ) * q ^ (r * k)) =
    2 * (k : ℝ) * ((r : ℝ) * (q ^ k) ^ r)
  cases r with
  | zero => simp
  | succ r =>
    have hne : (r + 1) * k ≠ 0 := by positivity
    have hdvd : k ∣ (r + 1) * k := dvd_mul_left k (r + 1)
    simp only [modeSeries, PowerSeries.coeff_mk]
    rw [ite_eq_right hne, ite_eq_left hdvd]
    push_cast
    rw [mul_comm (r + 1) k, pow_mul]
    ring

private theorem modeSeries_second_moment (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) - modeMean k q) ^ 2 *
        (((PowerSeries.coeff n (modeSeries k) : ℕ) : ℝ) * q ^ n))
      (modeVar k q * modeFactor k q) := by
  have hk0 : k ≠ 0 := by omega
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0 hq1 hk0
  have hnorm : ‖q ^ k‖ < 1 := by rwa [Real.norm_of_nonneg hqk0]
  have hinj : Function.Injective (fun r : ℕ => r * k) := mul_left_injective₀ hk0
  have hraw2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 *
      (((PowerSeries.coeff n (modeSeries k) : ℕ) : ℝ) * q ^ n))
      (2 * (k : ℝ) ^ 2 * (q ^ k * (1 + q ^ k) / (1 - q ^ k) ^ 3)) := by
    have hsupp : ∀ n ∉ Set.range (fun r : ℕ => r * k),
        (n : ℝ) ^ 2 * (((PowerSeries.coeff n (modeSeries k) : ℕ) : ℝ) * q ^ n) = 0 := by
      intro n hn
      have hne0 : n ≠ 0 := by intro h0; subst h0; exact hn ⟨0, zero_mul k⟩
      have hndvd : ¬ k ∣ n := by rintro ⟨r, rfl⟩; exact hn ⟨r, mul_comm r k⟩
      simp only [modeSeries, PowerSeries.coeff_mk]
      rw [ite_eq_right hne0, ite_eq_right hndvd]
      simp
    rw [← hinj.hasSum_iff hsupp]
    have hbase := (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).mul_left (2 * (k : ℝ) ^ 2)
    refine hbase.congr_fun fun r => ?_
    change ((r * k : ℕ) : ℝ) ^ 2 *
        (((PowerSeries.coeff (r * k) (modeSeries k) : ℕ) : ℝ) * q ^ (r * k)) =
      2 * (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 * (q ^ k) ^ r)
    cases r with
    | zero => simp
    | succ r =>
      have hne : (r + 1) * k ≠ 0 := by positivity
      have hdvd : k ∣ (r + 1) * k := dvd_mul_left k (r + 1)
      simp only [modeSeries, PowerSeries.coeff_mk]
      rw [ite_eq_right hne, ite_eq_left hdvd]
      push_cast
      rw [mul_comm (r + 1) k, pow_mul]
      ring
  have h0 := (modeSeries_hasSum_real k hk q hq0 hq1).mul_left (modeMean k q ^ 2)
  have h1 := (modeSeries_first_moment k hk q hq0 hq1).mul_left (-(2 * modeMean k q))
  have hcomb := (hraw2.add h1).add h0
  have hval : 2 * (k : ℝ) ^ 2 * (q ^ k * (1 + q ^ k) / (1 - q ^ k) ^ 3) +
      -(2 * modeMean k q) * (modeMean k q * modeFactor k q) +
      modeMean k q ^ 2 * modeFactor k q = modeVar k q * modeFactor k q := by
    unfold modeVar modeMean modeFactor
    have h1ne : 1 - q ^ k ≠ 0 := by linarith
    have h2ne : 1 + q ^ k ≠ 0 := by positivity
    have h3 : 1 - q ^ (2 * k) = (1 - q ^ k) * (1 + q ^ k) := by
      rw [mul_comm 2 k, pow_mul]; ring
    have h4 : q ^ (2 * k) = (q ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    rw [h3, h4]
    field_simp
    ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun n => ?_
  ring

private theorem cauchy_moments_mul {A B : PowerSeries ℕ} {q wA wB μA μB vA vB : ℝ}
    (hq0 : 0 ≤ q)
    (hA0 : HasSum (fun n : ℕ => ((PowerSeries.coeff n A : ℕ) : ℝ) * q ^ n) wA)
    (hA1 : HasSum (fun n : ℕ => (n : ℝ) * (((PowerSeries.coeff n A : ℕ) : ℝ) * q ^ n)) (μA * wA))
    (hA2 : HasSum (fun n : ℕ => ((n : ℝ) - μA) ^ 2 * (((PowerSeries.coeff n A : ℕ) : ℝ) * q ^ n))
      (vA * wA))
    (hB0 : HasSum (fun n : ℕ => ((PowerSeries.coeff n B : ℕ) : ℝ) * q ^ n) wB)
    (hB1 : HasSum (fun n : ℕ => (n : ℝ) * (((PowerSeries.coeff n B : ℕ) : ℝ) * q ^ n)) (μB * wB))
    (hB2 : HasSum (fun n : ℕ => ((n : ℝ) - μB) ^ 2 * (((PowerSeries.coeff n B : ℕ) : ℝ) * q ^ n))
      (vB * wB)) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (A * B) : ℕ) : ℝ) * q ^ n) (wA * wB) ∧
    HasSum (fun n : ℕ => (n : ℝ) * (((PowerSeries.coeff n (A * B) : ℕ) : ℝ) * q ^ n))
      ((μA + μB) * (wA * wB)) ∧
    HasSum (fun n : ℕ => ((n : ℝ) - (μA + μB)) ^ 2 *
        (((PowerSeries.coeff n (A * B) : ℕ) : ℝ) * q ^ n))
      ((vA + vB) * (wA * wB)) := by
  let f : ℕ → ℝ := fun n => ((PowerSeries.coeff n A : ℕ) : ℝ) * q ^ n
  let g : ℕ → ℝ := fun n => ((PowerSeries.coeff n B : ℕ) : ℝ) * q ^ n
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n)
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n)
  have hfg_conv : ∀ n : ℕ, ((PowerSeries.coeff n (A * B) : ℕ) : ℝ) * q ^ n =
      ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 := by
    intro n
    rw [PowerSeries.coeff_mul, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    dsimp only [f, g]
    rw [Nat.cast_mul, ← hp, pow_add]
    ring
  have hf0_norm : Summable fun n : ℕ => ‖f n‖ :=
    hA0.summable.congr fun n => (Real.norm_of_nonneg (hf_nn n)).symm
  have hg0_norm : Summable fun n : ℕ => ‖g n‖ :=
    hB0.summable.congr fun n => (Real.norm_of_nonneg (hg_nn n)).symm
  have hf1_norm : Summable fun n : ℕ => ‖(n : ℝ) * f n‖ :=
    hA1.summable.congr fun n =>
      (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hf_nn n))).symm
  have hg1_norm : Summable fun n : ℕ => ‖(n : ℝ) * g n‖ :=
    hB1.summable.congr fun n =>
      (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hg_nn n))).symm
  have hf2_norm : Summable fun n : ℕ => ‖((n : ℝ) - μA) ^ 2 * f n‖ :=
    hA2.summable.congr fun n =>
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nn n))).symm
  have hg2_norm : Summable fun n : ℕ => ‖((n : ℝ) - μB) ^ 2 * g n‖ :=
    hB2.summable.congr fun n =>
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn n))).symm
  have hf1c : HasSum (fun n : ℕ => ((n : ℝ) - μA) * f n) 0 := by
    have h := hA1.sub (hA0.mul_left μA)
    rw [sub_self] at h
    exact h.congr_fun fun n => by dsimp only [f]; ring
  have hg1c : HasSum (fun n : ℕ => ((n : ℝ) - μB) * g n) 0 := by
    have h := hB1.sub (hB0.mul_left μB)
    rw [sub_self] at h
    exact h.congr_fun fun n => by dsimp only [g]; ring
  have hf1c_norm : Summable fun n : ℕ => ‖((n : ℝ) - μA) * f n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hA0.summable.add hA2.summable)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn n)]
    have hle : |(n : ℝ) - μA| ≤ 1 + ((n : ℝ) - μA) ^ 2 := by
      have := sq_nonneg (|(n : ℝ) - μA| - 1)
      rw [sub_sq, sq_abs] at this
      nlinarith
    have hfn := hf_nn n
    dsimp only [f] at hfn ⊢
    nlinarith [hfn]
  have hg1c_norm : Summable fun n : ℕ => ‖((n : ℝ) - μB) * g n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hB0.summable.add hB2.summable)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn n)]
    have hle : |(n : ℝ) - μB| ≤ 1 + ((n : ℝ) - μB) ^ 2 := by
      have := sq_nonneg (|(n : ℝ) - μB| - 1)
      rw [sub_sq, sq_abs] at this
      nlinarith
    have hgn := hg_nn n
    dsimp only [g] at hgn ⊢
    nlinarith [hgn]
  refine ⟨powerSeries_mul_hasSum hq0 hA0 hB0, ?_, ?_⟩
  · have h1 := (cauchy_mul_hasSum_of_norm hf1_norm hg0_norm hA1 hB0).add
      (cauchy_mul_hasSum_of_norm hf0_norm hg1_norm hA0 hB1)
    have hval : μA * wA * wB + wA * (μB * wB) = (μA + μB) * (wA * wB) := by ring
    rw [hval] at h1
    refine h1.congr_fun fun n => ?_
    rw [hfg_conv n, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, Nat.cast_add]
    dsimp only [f, g]
    ring
  · have h2a := cauchy_mul_hasSum_of_norm hf2_norm hg0_norm hA2 hB0
    have h2b := (cauchy_mul_hasSum_of_norm hf1c_norm hg1c_norm hf1c hg1c).mul_left 2
    have h2c := cauchy_mul_hasSum_of_norm hf0_norm hg2_norm hA0 hB2
    have h2 := (h2a.add h2b).add h2c
    have hval : vA * wA * wB + 2 * (0 * 0) + wA * (vB * wB) = (vA + vB) * (wA * wB) := by ring
    rw [hval] at h2
    refine h2.congr_fun fun n => ?_
    rw [hfg_conv n, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, Nat.cast_add]
    dsimp only [f, g]
    ring

private theorem truncatedProduct_one_moments (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (truncatedProduct 1 K) : ℕ) : ℝ) * q ^ n)
      (truncMass K q) ∧
    HasSum (fun n : ℕ => (n : ℝ) *
        (((PowerSeries.coeff n (truncatedProduct 1 K) : ℕ) : ℝ) * q ^ n))
      (truncMean K q * truncMass K q) ∧
    HasSum (fun n : ℕ => ((n : ℝ) - truncMean K q) ^ 2 *
        (((PowerSeries.coeff n (truncatedProduct 1 K) : ℕ) : ℝ) * q ^ n))
      (truncVar K q * truncMass K q) := by
  induction K with
  | zero =>
    have hT0 : truncatedProduct 1 0 = 1 := by
      unfold truncatedProduct
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.prod_empty]
    have hM0 : truncMass 0 q = 1 := by
      unfold truncMass
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.prod_empty]
    have hμ0 : truncMean 0 q = 0 := by
      unfold truncMean
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty]
    have hv0 : truncVar 0 q = 0 := by
      unfold truncVar
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty]
    rw [hT0, hM0, hμ0, hv0, zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n => ?_
      rw [PowerSeries.coeff_one]; split_ifs with h <;> [subst h; skip] <;> simp
    · refine (hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun n => ?_
      rw [PowerSeries.coeff_one]; split_ifs with h <;> [subst h; skip] <;> simp
    · refine (hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun n => ?_
      rw [PowerSeries.coeff_one]; split_ifs with h <;> [subst h; skip] <;> simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp only [Finset.mem_Icc]; omega
    have hT : truncatedProduct 1 (K + 1) = modeSeries (K + 1) * truncatedProduct 1 K := by
      unfold truncatedProduct
      rw [hIcc, Finset.prod_insert hnotmem, pow_one]
    have hM : truncMass (K + 1) q = modeFactor (K + 1) q * truncMass K q := by
      unfold truncMass; rw [hIcc, Finset.prod_insert hnotmem]
    have hμ : truncMean (K + 1) q = modeMean (K + 1) q + truncMean K q := by
      unfold truncMean; rw [hIcc, Finset.sum_insert hnotmem]
    have hv : truncVar (K + 1) q = modeVar (K + 1) q + truncVar K q := by
      unfold truncVar; rw [hIcc, Finset.sum_insert hnotmem]
    rw [hT, hM, hμ, hv]
    exact cauchy_moments_mul hq0
      (modeSeries_hasSum_real (K + 1) (by omega) q hq0 hq1)
      (modeSeries_first_moment (K + 1) (by omega) q hq0 hq1)
      (modeSeries_second_moment (K + 1) (by omega) q hq0 hq1)
      ih.1 ih.2.1 ih.2.2

private theorem two_mul_le_exp_sub_exp_neg (t : ℝ) (ht : 0 ≤ t) :
    2 * t ≤ Real.exp t - Real.exp (-t) := by
  have hmono : MonotoneOn (fun x : ℝ => Real.exp x - Real.exp (-x) - 2 * x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · exact ((Real.differentiable_exp.sub (Real.differentiable_exp.comp differentiable_neg)).sub
        (differentiable_id.const_mul 2)).differentiableOn
    · intro x _
      have hd : HasDerivAt (fun y : ℝ => Real.exp y - Real.exp (-y) - 2 * y)
          (Real.exp x + Real.exp (-x) - 2) x := by
        have h1 := Real.hasDerivAt_exp x
        have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
          (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        have h3 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x :=
          (hasDerivAt_id x).const_mul 2
        convert (h1.sub h2).sub h3 using 1
        ring
      rw [hd.deriv]
      have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
      have hexp1 : Real.exp (x / 2) ^ 2 = Real.exp x := by
        rw [sq, ← Real.exp_add]; ring_nf
      have hexp2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have hexp3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [hsq, hexp1, hexp2, hexp3]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_refl (0 : ℝ)
  have hle := hmono h0 ht ht
  simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at hle
  linarith

private theorem modeVar_mul_sq_le_four (k : ℕ) (hk : 1 ≤ k) (β : ℝ) (hβ : 0 < β) :
    β ^ 2 * modeVar k (Real.exp (-β)) ≤ 4 := by
  unfold modeVar
  set y : ℝ := (k : ℝ) * β
  have hy : 0 < y := mul_pos (Nat.cast_pos.mpr hk) hβ
  have hq1 : Real.exp (-β) ^ k = Real.exp (-y) := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp only [y]; ring
  have hq2 : Real.exp (-β) ^ (2 * k) = Real.exp (-(2 * y)) := by
    rw [← Real.exp_natCast_mul]; push_cast; congr 1; dsimp only [y]; ring
  rw [hq1, hq2]
  have hsinh : y ≤ Real.exp (y / 2) - Real.exp (-(y / 2)) := by
    have h := two_mul_le_exp_sub_exp_neg (y / 2) (by linarith)
    linarith
  have hsum_pos : Real.exp (y / 2) ≤ Real.exp (y / 2) + Real.exp (-(y / 2)) := by
    linarith [Real.exp_pos (-(y / 2))]
  have hdiff : y * Real.exp (y / 2) ≤ Real.exp y - Real.exp (-y) := by
    have hfac : Real.exp y - Real.exp (-y) =
        (Real.exp (y / 2) - Real.exp (-(y / 2))) * (Real.exp (y / 2) + Real.exp (-(y / 2))) := by
      have e1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (-(y / 2)) * Real.exp (-(y / 2)) = Real.exp (-y) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [e1, e2]
    rw [hfac]
    exact mul_le_mul hsinh hsum_pos (Real.exp_pos _).le (by linarith [hsinh])
  have hdiff_sq : y ^ 2 * Real.exp y ≤ (Real.exp y - Real.exp (-y)) ^ 2 := by
    have h1 := mul_self_le_mul_self (mul_nonneg hy.le (Real.exp_pos _).le) hdiff
    have e1 : (y * Real.exp (y / 2)) * (y * Real.exp (y / 2)) = y ^ 2 * Real.exp y := by
      have e2 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [e2]
    rw [← sq] at h1
    linarith
  have hden_ge : y ^ 2 * Real.exp (-y) ≤ (1 - Real.exp (-(2 * y))) ^ 2 := by
    have hmul : Real.exp (-(2 * y)) * (Real.exp y - Real.exp (-y)) ^ 2 =
        (1 - Real.exp (-(2 * y))) ^ 2 := by
      have h1 : Real.exp (-y) * (Real.exp y - Real.exp (-y)) = 1 - Real.exp (-(2 * y)) := by
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        congr 2; ring
      have h2 : Real.exp (-y) ^ 2 = Real.exp (-(2 * y)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [← h1, mul_pow, h2]
    have h3 : Real.exp (-(2 * y)) * (y ^ 2 * Real.exp y) = y ^ 2 * Real.exp (-y) := by
      have h4 : Real.exp (-(2 * y)) * Real.exp y = Real.exp (-y) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [h4]
    rw [← hmul, ← h3]
    exact mul_le_mul_of_nonneg_left hdiff_sq (Real.exp_pos _).le
  have hden_pos : 0 < (1 - Real.exp (-(2 * y))) ^ 2 :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hy) (Real.exp_pos _)) hden_ge
  have hexp_le1 : Real.exp (-(2 * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnum_eq : β ^ 2 * (2 * (k : ℝ) ^ 2 * Real.exp (-y) * (1 + Real.exp (-(2 * y)))) =
      2 * (y ^ 2 * Real.exp (-y)) * (1 + Real.exp (-(2 * y))) := by
    dsimp only [y]; ring
  rw [mul_div_assoc', hnum_eq, div_le_iff₀ hden_pos]
  have hnn : 0 ≤ y ^ 2 * Real.exp (-y) := mul_nonneg (sq_nonneg y) (Real.exp_pos _).le
  have hprod : 2 * (y ^ 2 * Real.exp (-y)) * (1 + Real.exp (-(2 * y))) ≤
      4 * (y ^ 2 * Real.exp (-y)) := by
    nlinarith [hexp_le1, hnn]
  linarith [hden_ge, hprod]

private theorem truncVar_mul_sq_le (K : ℕ) (β : ℝ) (hβ : 0 < β) :
    β ^ 2 * truncVar K (Real.exp (-β)) ≤ 4 * (K : ℝ) := by
  unfold truncVar
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.Icc 1 K, β ^ 2 * modeVar k (Real.exp (-β))
      ≤ ∑ _k ∈ Finset.Icc 1 K, (4 : ℝ) :=
        Finset.sum_le_sum fun k hk => modeVar_mul_sq_le_four k (Finset.mem_Icc.mp hk).1 β hβ
    _ = 4 * (K : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

private theorem modeMean_hasSum (k : ℕ) (hk : 1 ≤ k) (β : ℝ) (hβ : 0 < β) :
    HasSum (fun j : ℕ => 2 * (k : ℝ) * (Real.exp (-β) ^ k) ^ (2 * j + 1))
      (modeMean k (Real.exp (-β))) := by
  unfold modeMean
  have hq0 : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hq1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu0 : 0 ≤ Real.exp (-β) ^ (2 * k) := pow_nonneg hq0 (2 * k)
  have hu1 : Real.exp (-β) ^ (2 * k) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hgeom := (hasSum_geometric_of_lt_one hu0 hu1).mul_left (2 * (k : ℝ) * Real.exp (-β) ^ k)
  have hval : 2 * (k : ℝ) * Real.exp (-β) ^ k * (1 - Real.exp (-β) ^ (2 * k))⁻¹ =
      2 * (k : ℝ) * Real.exp (-β) ^ k / (1 - Real.exp (-β) ^ (2 * k)) := by
    rw [div_eq_mul_inv]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun j => ?_
  have hpow : (Real.exp (-β) ^ k) ^ (2 * j + 1) =
      Real.exp (-β) ^ k * (Real.exp (-β) ^ (2 * k)) ^ j := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow]
  ring

private theorem sum_k_mul_exp_neg_le (y : ℝ) (hy : 0 < y) (K : ℕ) :
    y ^ 2 * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (Real.exp (-y)) ^ k) ≤ 1 := by
  have hr0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have hr1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnorm : ‖Real.exp (-y)‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hhas := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hle : ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (Real.exp (-y)) ^ k ≤
      Real.exp (-y) / (1 - Real.exp (-y)) ^ 2 :=
    sum_le_hasSum (Finset.Icc 1 K)
      (fun k _ => mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr0 k)) hhas
  have hsinh : y ≤ Real.exp (y / 2) - Real.exp (-(y / 2)) := by
    have h := two_mul_le_exp_sub_exp_neg (y / 2) (by linarith)
    linarith
  have hsq : y ^ 2 ≤ (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 := by
    have := mul_self_le_mul_self hy.le hsinh
    rwa [← sq, ← sq] at this
  have hden_eq : (1 - Real.exp (-y)) ^ 2 =
      Real.exp (-y) * (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 := by
    have h1 : Real.exp (-(y / 2)) * (Real.exp (y / 2) - Real.exp (-(y / 2))) = 1 - Real.exp (-y) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      congr 2; ring
    have h2 : Real.exp (-(y / 2)) ^ 2 = Real.exp (-y) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [← h1, mul_pow, h2]
  have hden_pos : 0 < (1 - Real.exp (-y)) ^ 2 := sq_pos_of_pos (by linarith)
  have hstep : y ^ 2 * (Real.exp (-y) / (1 - Real.exp (-y)) ^ 2) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hden_pos, hden_eq]
    nlinarith [hsq, Real.exp_pos (-y)]
  exact le_trans (mul_le_mul_of_nonneg_left hle (sq_nonneg y)) hstep

private theorem truncMean_mul_sq_le (K : ℕ) (β : ℝ) (hβ : 0 < β) :
    β ^ 2 * truncMean K (Real.exp (-β)) ≤ Real.pi ^ 2 / 4 := by
  have hsum_all : HasSum
      (fun j : ℕ => ∑ k ∈ Finset.Icc 1 K, 2 * (k : ℝ) * (Real.exp (-β) ^ k) ^ (2 * j + 1))
      (truncMean K (Real.exp (-β))) :=
    hasSum_sum fun k hk => modeMean_hasSum k (Finset.mem_Icc.mp hk).1 β hβ
  have hdom : HasSum (fun j : ℕ => (2 / β ^ 2) * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2))
      (Real.pi ^ 2 / (4 * β ^ 2)) := by
    have h := hasSum_odd_inv_sq.mul_left (2 / β ^ 2)
    have hval : 2 / β ^ 2 * (Real.pi ^ 2 / 8) = Real.pi ^ 2 / (4 * β ^ 2) := by ring
    rwa [hval] at h
  have hle : truncMean K (Real.exp (-β)) ≤ Real.pi ^ 2 / (4 * β ^ 2) := by
    refine hasSum_le (fun j => ?_) hsum_all hdom
    have hc : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy : 0 < ((2 * j + 1 : ℕ) : ℝ) * β := mul_pos hc hβ
    have hrew : ∑ k ∈ Finset.Icc 1 K, 2 * (k : ℝ) * (Real.exp (-β) ^ k) ^ (2 * j + 1) =
        2 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * β))) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc]
      congr 2
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hrew]
    have hbound := sum_k_mul_exp_neg_le (((2 * j + 1 : ℕ) : ℝ) * β) hy K
    have h1 : ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * β))) ^ k ≤
        1 / (((2 * j + 1 : ℕ) : ℝ) * β) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hy), mul_comm]
      exact hbound
    calc 2 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * β))) ^ k
        ≤ 2 * (1 / (((2 * j + 1 : ℕ) : ℝ) * β) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (2 / β ^ 2) * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
          field_simp
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg β)
  have hrhs : β ^ 2 * (Real.pi ^ 2 / (4 * β ^ 2)) = Real.pi ^ 2 / 4 := by
    have hβne : β ≠ 0 := hβ.ne'
    field_simp
  linarith

private theorem sum_geom_finite (r : ℝ) (K : ℕ) :
    (1 - r) * (∑ k ∈ Finset.Icc 1 K, r ^ k) = r * (1 - r ^ K) := by
  induction K with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, mul_zero, pow_zero,
      sub_self]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih, pow_succ]
    ring

private theorem sum_k_mul_geom_finite (r : ℝ) (K : ℕ) :
    (1 - r) ^ 2 * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * r ^ k) =
      r * (1 - r ^ K) - (K : ℝ) * r ^ (K + 1) * (1 - r) := by
  induction K with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, mul_zero, pow_zero,
      sub_self, Nat.cast_zero, zero_mul]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih]
    push_cast
    rw [pow_succ r (K + 1), pow_succ r K]
    ring

private theorem logTruncMass_lower_bound (J : ℕ) (M β : ℝ)
    (hM : 1 ≤ M) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) *
        (∑ j ∈ Finset.range J, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) ≤
      β * logTruncMass (Nat.floor (M / β)) β := by
  set K : ℕ := Nat.floor (M / β)
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      HasSum (fun j : ℕ =>
        (2 : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ)) * (Real.exp (-β) ^ k) ^ (2 * j + 1))
        (Real.log (modeFactor k (Real.exp (-β)))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hq0 : 0 < Real.exp (-β) ^ k := pow_pos (Real.exp_pos _) k
    have hq1 : Real.exp (-β) ^ k < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
    have habs : |Real.exp (-β) ^ k| < 1 := by rwa [abs_of_pos hq0]
    have hlog : Real.log (modeFactor k (Real.exp (-β))) =
        Real.log (1 + Real.exp (-β) ^ k) - Real.log (1 - Real.exp (-β) ^ k) := by
      unfold modeFactor
      exact Real.log_div (by linarith) (by linarith)
    rw [hlog]
    refine (Real.hasSum_log_sub_log_of_abs_lt_one habs).congr_fun fun j => ?_
    push_cast
    ring
  have hsum_all := hasSum_sum hterm
  have htrunc : ∑ j ∈ Finset.range J,
      ∑ k ∈ Finset.Icc 1 K,
        (2 : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ)) * (Real.exp (-β) ^ k) ^ (2 * j + 1) ≤
      logTruncMass K β :=
    sum_le_hasSum (Finset.range J) (fun j _ => Finset.sum_nonneg fun k _ => by positivity) hsum_all
  have hK_ge : M - 1 ≤ (K : ℝ) * β := by
    have hlt : M / β < (K : ℝ) + 1 := Nat.lt_floor_add_one (M / β)
    have hmul : M < ((K : ℝ) + 1) * β := (div_lt_iff₀ hβ0).mp hlt
    nlinarith
  have hmul_le := mul_le_mul_of_nonneg_left htrunc hβ0.le
  rw [Finset.mul_sum] at hmul_le ⊢
  refine le_trans ?_ hmul_le
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  set c : ℝ := ((2 * j + 1 : ℕ) : ℝ)
  have hc1 : 1 ≤ c := by dsimp only [c]; exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
  have hc_pos : 0 < c := by linarith
  have hcJ : c ≤ ((2 * J + 1 : ℕ) : ℝ) := by
    dsimp only [c]; exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * J + 1)
  set r : ℝ := Real.exp (-(c * β))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hrew : β * ∑ k ∈ Finset.Icc 1 K,
      (2 : ℝ) * (1 / c) * (Real.exp (-β) ^ k) ^ (2 * j + 1) =
      (2 / c) * (β * ∑ k ∈ Finset.Icc 1 K, r ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (Real.exp (-β) ^ k) ^ (2 * j + 1) = r ^ k := by
      dsimp only [r, c]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1; ring
    rw [hpow]
    ring
  rw [hrew]
  have h1sub_pos : 0 < 1 - r := by linarith
  have h1sub_le : 1 - r ≤ c * β := by
    have := Real.add_one_le_exp (-(c * β))
    dsimp only [r]; linarith
  have hsum_eq : ∑ k ∈ Finset.Icc 1 K, r ^ k = r * (1 - r ^ K) / (1 - r) := by
    rw [eq_div_iff h1sub_pos.ne', mul_comm]
    exact sum_geom_finite r K
  have hrK_le : r ^ K ≤ Real.exp (-(M - 1)) := by
    dsimp only [r]
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have : M - 1 ≤ c * ((K : ℝ) * β) := by nlinarith
    linarith
  have hr_ge : Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) ≤ r := by
    dsimp only [r]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hmain : Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) * (1 - Real.exp (-(M - 1))) / c ≤
      β * ∑ k ∈ Finset.Icc 1 K, r ^ k := by
    rw [hsum_eq, mul_div_assoc']
    have hnum : Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) * (1 - Real.exp (-(M - 1))) ≤
        r * (1 - r ^ K) :=
      mul_le_mul hr_ge (by linarith) (by linarith [Real.exp_le_one_iff.mpr (by linarith : -(M - 1) ≤ 0)])
        hr_pos.le
    rw [div_le_div_iff₀ hc_pos h1sub_pos]
    calc Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) * (1 - Real.exp (-(M - 1))) * (1 - r)
        ≤ r * (1 - r ^ K) * (c * β) :=
          mul_le_mul hnum h1sub_le h1sub_pos.le
            (mul_nonneg hr_pos.le (by linarith [pow_le_one₀ hr_pos.le hr_lt1.le (n := K)]))
      _ = β * (r * (1 - r ^ K)) * c := by ring
  calc (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) * (2 / c ^ 2)
      = (2 / c) * (Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) * (1 - Real.exp (-(M - 1))) / c) := by
        ring
    _ ≤ (2 / c) * (β * ∑ k ∈ Finset.Icc 1 K, r ^ k) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)

private theorem truncMean_lower_bound (J : ℕ) (M β : ℝ)
    (hM : 1 ≤ M) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) *
        (∑ j ∈ Finset.range J, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) -
        4 * (J : ℝ) * M * Real.exp (-M) ≤
      β ^ 2 * truncMean (Nat.floor (M / β)) (Real.exp (-β)) := by
  set K : ℕ := Nat.floor (M / β)
  have hsum_all : HasSum
      (fun j : ℕ => ∑ k ∈ Finset.Icc 1 K, 2 * (k : ℝ) * (Real.exp (-β) ^ k) ^ (2 * j + 1))
      (truncMean K (Real.exp (-β))) :=
    hasSum_sum fun k hk => modeMean_hasSum k (Finset.mem_Icc.mp hk).1 β hβ0
  have htrunc : ∑ j ∈ Finset.range J,
      ∑ k ∈ Finset.Icc 1 K, 2 * (k : ℝ) * (Real.exp (-β) ^ k) ^ (2 * j + 1) ≤
      truncMean K (Real.exp (-β)) :=
    sum_le_hasSum (Finset.range J) (fun j _ => Finset.sum_nonneg fun k _ => by positivity) hsum_all
  have hK_le : (K : ℝ) * β ≤ M := by
    have h1 : (K : ℝ) ≤ M / β := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hβ0).mp h1
  have hK_succ_ge : M ≤ ((K : ℝ) + 1) * β := by
    have hlt : M / β < (K : ℝ) + 1 := Nat.lt_floor_add_one (M / β)
    exact ((div_lt_iff₀ hβ0).mp hlt).le
  have hK_ge : M - 1 ≤ (K : ℝ) * β := by nlinarith
  have hmul_le := mul_le_mul_of_nonneg_left htrunc (sq_nonneg β)
  have hsub_sum : (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) *
      (∑ j ∈ Finset.range J, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) -
      4 * (J : ℝ) * M * Real.exp (-M) =
      ∑ j ∈ Finset.range J,
        ((1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) *
          ((2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) - 4 * M * Real.exp (-M)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsub_sum]
  rw [Finset.mul_sum] at hmul_le
  refine le_trans ?_ hmul_le
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  set c : ℝ := ((2 * j + 1 : ℕ) : ℝ)
  have hc1 : 1 ≤ c := by dsimp only [c]; exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
  have hc_pos : 0 < c := by linarith
  have hcJ : c ≤ ((2 * J + 1 : ℕ) : ℝ) := by
    dsimp only [c]; exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * J + 1)
  set r : ℝ := Real.exp (-(c * β))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1sub_pos : 0 < 1 - r := by linarith
  have hrew : β ^ 2 * ∑ k ∈ Finset.Icc 1 K, 2 * (k : ℝ) * (Real.exp (-β) ^ k) ^ (2 * j + 1) =
      2 * (β ^ 2 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * r ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (Real.exp (-β) ^ k) ^ (2 * j + 1) = r ^ k := by
      dsimp only [r, c]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1; ring
    rw [hpow]; ring
  rw [hrew]
  have hsum_eq : ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * r ^ k =
      r * (1 - r ^ K) / (1 - r) ^ 2 - (K : ℝ) * r ^ (K + 1) / (1 - r) := by
    have hfin := sum_k_mul_geom_finite r K
    have hne : (1 - r) ^ 2 ≠ 0 := (sq_pos_of_pos h1sub_pos).ne'
    have hne1 : 1 - r ≠ 0 := h1sub_pos.ne'
    rw [eq_sub_iff_add_eq]
    field_simp
    linarith
  have h1sub_le : 1 - r ≤ c * β := by
    have := Real.add_one_le_exp (-(c * β))
    dsimp only [r]; linarith
  have hrK_le : r ^ K ≤ Real.exp (-(M - 1)) := by
    dsimp only [r]
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have : M - 1 ≤ c * ((K : ℝ) * β) := by nlinarith
    linarith
  have hrK1_le : r ^ (K + 1) ≤ Real.exp (-M) := by
    dsimp only [r]
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have : M ≤ c * (((K : ℝ) + 1) * β) := by nlinarith
    linarith
  have hr_ge : Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) ≤ r := by
    dsimp only [r]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hterm1 : (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) / c ^ 2 ≤
      β ^ 2 * (r * (1 - r ^ K) / (1 - r) ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hc_pos) (sq_pos_of_pos h1sub_pos)]
    have hnum : (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) ≤
        (1 - r ^ K) * r :=
      mul_le_mul (by linarith) hr_ge (Real.exp_pos _).le
        (by linarith [pow_le_one₀ hr_pos.le hr_lt1.le (n := K)])
    have hsq_le : (1 - r) ^ 2 ≤ (c * β) ^ 2 := by
      have := mul_self_le_mul_self h1sub_pos.le h1sub_le
      rwa [← sq, ← sq] at this
    calc (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) * (1 - r) ^ 2
        ≤ (1 - r ^ K) * r * (c * β) ^ 2 :=
          mul_le_mul hnum hsq_le (sq_nonneg _)
            (mul_nonneg (by linarith [pow_le_one₀ hr_pos.le hr_lt1.le (n := K)]) hr_pos.le)
      _ = β ^ 2 * (r * (1 - r ^ K)) * c ^ 2 := by ring
  have hterm2 : β ^ 2 * ((K : ℝ) * r ^ (K + 1) / (1 - r)) ≤ 2 * M * Real.exp (-M) := by
    have h1sub_ge : c * β / (1 + c * β) ≤ 1 - r := by
      have hexp : 1 + c * β ≤ Real.exp (c * β) := by linarith [Real.add_one_le_exp (c * β)]
      have hinv : r ≤ (1 + c * β)⁻¹ := by
        dsimp only [r]
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) hexp
      have hpos : 0 < 1 + c * β := by positivity
      have heq : 1 - (1 + c * β)⁻¹ = c * β / (1 + c * β) := by field_simp; ring
      linarith
    have hβ_div : β / (1 - r) ≤ 2 := by
      rw [div_le_iff₀ h1sub_pos]
      have hstep : β ≤ 2 * (c * β / (1 + c * β)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + c * β)]
        have h1 : 1 ≤ c := hc1
        have h2 : c * β ≤ c := by nlinarith
        nlinarith
      exact le_trans hstep (mul_le_mul_of_nonneg_left h1sub_ge (by norm_num))
    calc β ^ 2 * ((K : ℝ) * r ^ (K + 1) / (1 - r))
        = ((K : ℝ) * β) * (β / (1 - r)) * r ^ (K + 1) := by ring
      _ ≤ M * 2 * Real.exp (-M) := by
          have h12 : ((K : ℝ) * β) * (β / (1 - r)) ≤ M * 2 :=
            mul_le_mul hK_le hβ_div (div_nonneg hβ0.le h1sub_pos.le) (by linarith)
          exact mul_le_mul h12 hrK1_le (pow_nonneg hr_pos.le _) (by positivity)
      _ = 2 * M * Real.exp (-M) := by ring
  have hlhs_eq : (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) *
      ((2 : ℝ) / c ^ 2) =
      2 * ((1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) / c ^ 2) := by
    ring
  change (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) *
      ((2 : ℝ) / c ^ 2) - 4 * M * Real.exp (-M) ≤ _
  rw [hlhs_eq, hsum_eq, mul_sub, mul_sub]
  linarith [hterm1, hterm2]

private theorem overpartition_chebyshev_lower_bound (K n : ℕ) (β R : ℝ)
    (hβ : 0 < β) (hR : 0 < R)
    (hvar : 4 * truncVar K (Real.exp (-β)) ≤ R ^ 2)
    (hhi : truncMean K (Real.exp (-β)) + R ≤ (n : ℝ)) :
    (3 / 4 : ℝ) * Real.exp (logTruncMass K β + β * (truncMean K (Real.exp (-β)) - R)) ≤
      ((n + 1 : ℕ) : ℝ) * (coloredOverpartitionCount 1 n : ℝ) := by
  set q : ℝ := Real.exp (-β)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set μ : ℝ := truncMean K q
  set v : ℝ := truncVar K q
  set W : ℝ := truncMass K q
  have hW_eq : W = Real.exp (logTruncMass K β) := by
    dsimp only [W, q]
    unfold truncMass logTruncMass
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hqk1 : Real.exp (-β) ^ k < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    have hmf_pos : 0 < modeFactor k (Real.exp (-β)) := by
      unfold modeFactor
      exact div_pos (by positivity) (by linarith)
    exact (Real.exp_log hmf_pos).symm
  have hW_pos : 0 < W := by rw [hW_eq]; exact Real.exp_pos _
  have hmoms := truncatedProduct_one_moments K q hq0 hq1
  let w : ℕ → ℝ := fun j => ((PowerSeries.coeff j (truncatedProduct 1 K) : ℕ) : ℝ) * q ^ j
  have hw_nn : ∀ j, 0 ≤ w j := fun j => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 j)
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun j => |(j : ℝ) - μ| ≤ R)
  have hfin_has : HasSum (fun j : ℕ => if j ∈ S then w j else 0) (∑ j ∈ S, w j) := by
    have h1 : HasSum (fun j : ℕ => if j ∈ S then w j else 0)
        (∑ j ∈ S, if j ∈ S then w j else 0) :=
      hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right hj
    rwa [Finset.sum_congr rfl fun j hj => ite_eq_left hj] at h1
  have hquad_has : HasSum (fun j : ℕ => (1 / R ^ 2) * (((j : ℝ) - μ) ^ 2 * w j))
      ((1 / R ^ 2) * (v * W)) :=
    hmoms.2.2.mul_left (1 / R ^ 2)
  have hcheb : W ≤ (∑ j ∈ S, w j) + (1 / R ^ 2) * (v * W) := by
    refine hasSum_le (fun j => ?_) hmoms.1 (hfin_has.add hquad_has)
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
      have : 0 ≤ (1 / R ^ 2) * (((j : ℝ) - μ) ^ 2 * w j) := by
        exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hw_nn j))
      linarith
    · rw [ite_eq_right hj, zero_add]
      have hgt : R < |(j : ℝ) - μ| := by
        by_contra hle
        push Not at hle
        have hjn : j ≤ n := by
          have h1 : (j : ℝ) - μ ≤ R := (abs_le.mp hle).2
          have h2 : (j : ℝ) ≤ (n : ℝ) := by linarith
          exact_mod_cast h2
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
      have hsq : R ^ 2 ≤ ((j : ℝ) - μ) ^ 2 := by
        have h1 := mul_self_le_mul_self hR.le hgt.le
        rwa [← sq, ← sq, sq_abs] at h1
      have h1 : 1 ≤ (1 / R ^ 2) * ((j : ℝ) - μ) ^ 2 := by
        rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hR)]
        exact hsq
      calc w j = 1 * w j := (one_mul _).symm
        _ ≤ ((1 / R ^ 2) * ((j : ℝ) - μ) ^ 2) * w j :=
          mul_le_mul_of_nonneg_right h1 (hw_nn j)
        _ = (1 / R ^ 2) * (((j : ℝ) - μ) ^ 2 * w j) := by ring
  have hv_le : (1 / R ^ 2) * (v * W) ≤ (1 / 4 : ℝ) * W := by
    have hvR : v / R ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hR) (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc (1 / R ^ 2) * (v * W) = (v / R ^ 2) * W := by ring
      _ ≤ (1 / 4 : ℝ) * W := mul_le_mul_of_nonneg_right hvR hW_pos.le
  have hS_ge : (3 / 4 : ℝ) * W ≤ ∑ j ∈ S, w j := by linarith
  have hS_le : ∑ j ∈ S, w j ≤
      ((n + 1 : ℕ) : ℝ) * ((coloredOverpartitionCount 1 n : ℝ) * Real.exp (-(β * (μ - R)))) := by
    have hterm_le : ∀ j ∈ S,
        w j ≤ (coloredOverpartitionCount 1 n : ℝ) * Real.exp (-(β * (μ - R))) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hj_le_n : j ≤ n := by omega
      have hcoeff_le : PowerSeries.coeff j (truncatedProduct 1 K) ≤
          coloredOverpartitionCount 1 n := by
        have h1 : PowerSeries.coeff j (truncatedProduct 1 K) ≤ coloredOverpartitionCount 1 j := by
          by_cases hKj : K ≤ j
          · exact coeff_truncatedProduct_mono_N 1 j hKj
          · rw [truncatedProduct_coeff_stabilizes 1 j K (by omega)]
        exact le_trans h1 (coloredOverpartitionCount_mono 1 (le_refl 1) hj_le_n)
      have hj_ge : μ - R ≤ (j : ℝ) := by linarith [(abs_le.mp hj.2).1]
      have hpow_le : q ^ j ≤ Real.exp (-(β * (μ - R))) := by
        dsimp only [q]
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      exact mul_le_mul (by exact_mod_cast hcoeff_le) hpow_le (pow_nonneg hq0 j) (Nat.cast_nonneg _)
    have hcard : (S.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    calc ∑ j ∈ S, w j
        ≤ ∑ _j ∈ S, ((coloredOverpartitionCount 1 n : ℝ) * Real.exp (-(β * (μ - R)))) :=
          Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * ((coloredOverpartitionCount 1 n : ℝ) * Real.exp (-(β * (μ - R)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 : ℕ) : ℝ) *
            ((coloredOverpartitionCount 1 n : ℝ) * Real.exp (-(β * (μ - R)))) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have hcombined : (3 / 4 : ℝ) * Real.exp (logTruncMass K β) ≤
      ((n + 1 : ℕ) : ℝ) * (coloredOverpartitionCount 1 n : ℝ) * Real.exp (-(β * (μ - R))) := by
    rw [← hW_eq]
    linarith [hS_ge, hS_le]
  calc (3 / 4 : ℝ) * Real.exp (logTruncMass K β + β * (μ - R))
      = ((3 / 4 : ℝ) * Real.exp (logTruncMass K β)) * Real.exp (β * (μ - R)) := by
        rw [Real.exp_add]; ring
    _ ≤ (((n + 1 : ℕ) : ℝ) * (coloredOverpartitionCount 1 n : ℝ) * Real.exp (-(β * (μ - R)))) *
          Real.exp (β * (μ - R)) :=
        mul_le_mul_of_nonneg_right hcombined (Real.exp_pos _).le
    _ = ((n + 1 : ℕ) : ℝ) * (coloredOverpartitionCount 1 n : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem overpartition_normalized_tendsto :
    Tendsto (fun n : ℕ => normalizedColoredEntropy 1 n) atTop (𝓝 Real.pi) := by
  have htendsto_fourth : Tendsto (fun n : ℕ => (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη_exists : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ Real.pi - ε / 3 < Real.pi * Real.sqrt (1 - η) := by
    have hcont : ContinuousAt (fun x : ℝ => Real.pi * Real.sqrt (1 - x)) 0 := by fun_prop
    have h0 : Real.pi * Real.sqrt (1 - 0) = Real.pi := by norm_num
    have hmem : Set.Ioi (Real.pi - ε / 3) ∈ 𝓝 (Real.pi * Real.sqrt (1 - 0)) := by
      rw [h0]; exact Ioi_mem_nhds (by linarith)
    have hev := hcont.preimage_mem_nhds hmem
    rw [Metric.mem_nhds_iff] at hev
    obtain ⟨δ, hδ, hsub⟩ := hev
    refine ⟨min (δ / 2) (1 / 2), by positivity, by linarith [min_le_right (δ / 2) (1 / 2)], ?_⟩
    have hdist : dist (min (δ / 2) (1 / 2)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith [min_le_left (δ / 2) (1 / 2)]
    exact hsub hdist
  obtain ⟨η, hη0, hη1, hη_pi⟩ := hη_exists
  set sη : ℝ := Real.sqrt (1 - η)
  have hsη_pos : 0 < sη := Real.sqrt_pos.mpr (by linarith)
  have hgap : 0 < Real.pi * sη - (Real.pi - ε / 3) := by linarith
  set δ : ℝ := (Real.pi * sη - (Real.pi - ε / 3)) * Real.pi / (16 * sη)
  have hδ : 0 < δ := by positivity
  have hodd_lim : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 4)) := by
    have h := (hasSum_odd_inv_sq.mul_left 2).tendsto_sum_nat
    have hval : 2 * (Real.pi ^ 2 / 8) = Real.pi ^ 2 / 4 := by ring
    rw [hval] at h
    refine h.congr fun J => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, Real.pi ^ 2 / 4 - δ <
      ∑ j ∈ Finset.range J, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
    have hev := hodd_lim.eventually (Ioi_mem_nhds (by linarith : Real.pi ^ 2 / 4 - δ < Real.pi ^ 2 / 4))
    exact hev.exists
  set S_J : ℝ := ∑ j ∈ Finset.range J, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2
  have hSJ_nn : 0 ≤ S_J := Finset.sum_nonneg fun j _ => by positivity
  have hSJ_le : S_J ≤ Real.pi ^ 2 / 4 := by
    have h := hasSum_odd_inv_sq.mul_left 2
    have hval : 2 * (Real.pi ^ 2 / 8) = Real.pi ^ 2 / 4 := by ring
    rw [hval] at h
    have h1 := sum_le_hasSum (Finset.range J) (fun j _ => by positivity) h
    convert h1 using 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hM_exists : ∃ M : ℝ, 2 ≤ M ∧ Real.exp (-(M - 1)) * (Real.pi ^ 2 / 4) < δ ∧
      4 * (J : ℝ) * M * Real.exp (-M) < δ := by
    have h1 : Tendsto (fun M : ℝ => Real.exp (-(M - 1)) * (Real.pi ^ 2 / 4)) atTop (𝓝 0) := by
      have ha : Tendsto (fun M : ℝ => -(M - 1)) atTop atBot := by
        have h : Tendsto (fun M : ℝ => M - 1) atTop atTop := by
          simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
        exact tendsto_neg_atTop_atBot.comp h
      simpa using (Real.tendsto_exp_atBot.comp ha).mul_const (Real.pi ^ 2 / 4)
    have h2 : Tendsto (fun M : ℝ => 4 * (J : ℝ) * M * Real.exp (-M)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun M : ℝ => M * Real.exp (-M)) atTop (𝓝 0) := by
        have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simpa using this
      have hmul := hsub.const_mul (4 * (J : ℝ))
      simpa [mul_assoc] using hmul
    have hev := ((eventually_ge_atTop (2 : ℝ)).and
      (h1.eventually (Iio_mem_nhds hδ))).and (h2.eventually (Iio_mem_nhds hδ))
    obtain ⟨M, ⟨hM2, hM1⟩, hM3⟩ := hev.exists
    exact ⟨M, hM2, hM1, hM3⟩
  obtain ⟨M, hM2, hM_exp1, hM_exp2⟩ := hM_exists
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  set cη : ℝ := Real.pi / (2 * sη)
  have hcη : 0 < cη := by positivity
  have hβ_tendsto : Tendsto (fun n : ℕ => cη / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul cη
    simpa [div_eq_mul_inv] using h
  have hev_β1 : ∀ᶠ n : ℕ in atTop, cη / Real.sqrt (n : ℝ) ≤ 1 :=
    hβ_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev_expβ : ∀ᶠ n : ℕ in atTop,
      (1 - Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * (cη / Real.sqrt (n : ℝ))))) *
        (Real.pi ^ 2 / 4) < δ := by
    have hlim : Tendsto (fun n : ℕ =>
        (1 - Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * (cη / Real.sqrt (n : ℝ))))) *
          (Real.pi ^ 2 / 4)) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ =>
          -(((2 * J + 1 : ℕ) : ℝ) * (cη / Real.sqrt (n : ℝ)))) atTop (𝓝 0) := by
        simpa using (hβ_tendsto.const_mul (((2 * J + 1 : ℕ) : ℝ))).neg
      have hexp := (Real.continuous_exp.tendsto 0).comp harg
      rw [Real.exp_zero] at hexp
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).mul_const (Real.pi ^ 2 / 4))
    exact hlim.eventually (Iio_mem_nhds hδ)
  have hev_R : ∀ᶠ n : ℕ in atTop,
      (4 * Real.sqrt (M / cη) / cη) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ ≤ η := by
    have hlim := htendsto_fourth.const_mul (4 * Real.sqrt (M / cη) / cη)
    rw [mul_zero] at hlim
    exact hlim.eventually (Iic_mem_nhds hη0)
  have hev_err1 : ∀ᶠ n : ℕ in atTop,
      (4 * Real.sqrt (M / cη)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ < ε / 3 := by
    have hlim := htendsto_fourth.const_mul (4 * Real.sqrt (M / cη))
    rw [mul_zero] at hlim
    exact hlim.eventually (Iio_mem_nhds (by linarith))
  have hev_err2 : ∀ᶠ n : ℕ in atTop,
      (4 * Real.sqrt (Real.sqrt 4)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ < ε / 3 := by
    have hlim := htendsto_fourth.const_mul (4 * Real.sqrt (Real.sqrt 4))
    rw [mul_zero] at hlim
    exact hlim.eventually (Iio_mem_nhds (by linarith))
  have hev_all := ((((((eventually_ge_atTop 2).and hev_β1).and hev_expβ).and hev_R).and
    hev_err1).and hev_err2)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨⟨⟨⟨⟨hn2, hβ1⟩, hexpβ⟩, hR_inv⟩, herr1⟩, herr2⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hssn_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsn_pos
  rw [Real.dist_eq, abs_lt]
  have hupper : normalizedColoredEntropy 1 n ≤ Real.pi := by
    unfold normalizedColoredEntropy
    rw [div_le_iff₀ hsn_pos]
    have hpos : (0 : ℝ) < (coloredOverpartitionCount 1 n : ℝ) :=
      Nat.cast_pos.mpr (coloredOverpartitionCount_pos 1 n (le_refl 1))
    have hle := coloredOverpartitionCount_le_exp 1 n
    have hlog : Real.log (coloredOverpartitionCount 1 n : ℝ) ≤
        Real.pi * Real.sqrt ((1 * n : ℕ) : ℝ) := by
      rw [← Real.log_exp (Real.pi * Real.sqrt ((1 * n : ℕ) : ℝ))]
      exact Real.log_le_log hpos hle
    simpa only [one_mul] using hlog
  refine ⟨?_, by linarith⟩
  set β : ℝ := cη / Real.sqrt (n : ℝ)
  have hβ0 : 0 < β := div_pos hcη hsn_pos
  set K : ℕ := Nat.floor (M / β)
  have hK_le_real : (K : ℝ) ≤ M / β := Nat.floor_le (by positivity)
  have hMβ_ge1 : 1 ≤ M / β := by
    rw [one_le_div hβ0]; linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt : M / β < 1 := by
        have := Nat.lt_floor_add_one (M / β)
        simp only [K, h0, Nat.cast_zero, zero_add] at this
        exact this
      linarith)
    exact_mod_cast this
  set R : ℝ := 4 * Real.sqrt (K : ℝ) / β
  have hR_pos : 0 < R := by positivity
  have hvar : 4 * truncVar K (Real.exp (-β)) ≤ R ^ 2 := by
    have h1 := truncVar_mul_sq_le K β hβ0
    have hRsq : R ^ 2 = 16 * (K : ℝ) / β ^ 2 := by
      dsimp only [R]
      rw [div_pow, mul_pow, Real.sq_sqrt hK_pos.le]
      ring
    rw [hRsq, le_div_iff₀ (sq_pos_of_pos hβ0)]
    linarith
  have hμ_le : truncMean K (Real.exp (-β)) ≤ (1 - η) * (n : ℝ) := by
    have h1 := truncMean_mul_sq_le K β hβ0
    have hβsq : Real.pi ^ 2 / (4 * β ^ 2) = (1 - η) * (n : ℝ) := by
      dsimp only [β, cη, sη]
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
      have hsη_ne : Real.sqrt (1 - η) ≠ 0 := hsη_pos.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsq1 : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt (by linarith)
      have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp
      nlinarith [hsq1, hsq2]
    have h2 : truncMean K (Real.exp (-β)) ≤ Real.pi ^ 2 / (4 * β ^ 2) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hβ0))]
      linarith
    linarith
  have hsqrtK_le : Real.sqrt (K : ℝ) ≤ Real.sqrt (M / cη) * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h1 : (K : ℝ) ≤ (M / cη) * Real.sqrt (n : ℝ) := by
      have heq : M / β = (M / cη) * Real.sqrt (n : ℝ) := by
        dsimp only [β]; field_simp
      linarith
    calc Real.sqrt (K : ℝ)
        ≤ Real.sqrt ((M / cη) * Real.sqrt (n : ℝ)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (M / cη) * Real.sqrt (Real.sqrt (n : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
  have hR_le_ηn : R ≤ η * (n : ℝ) := by
    have hsq_ssn : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) =
        Real.sqrt (n : ℝ) := Real.mul_self_sqrt hsn_pos.le
    have hsq_sn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have h1 : R ≤ (4 * Real.sqrt (M / cη) / cη) * Real.sqrt (Real.sqrt (n : ℝ)) *
        Real.sqrt (n : ℝ) := by
      dsimp only [R, β]
      rw [div_div_eq_mul_div]
      have hmul := mul_le_mul_of_nonneg_left hsqrtK_le (by norm_num : (0 : ℝ) ≤ 4)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hsn_pos.le
      have hdiv := div_le_div_of_nonneg_right hmul2 hcη.le
      calc 4 * Real.sqrt (K : ℝ) * Real.sqrt (n : ℝ) / cη
          ≤ 4 * (Real.sqrt (M / cη) * Real.sqrt (Real.sqrt (n : ℝ))) * Real.sqrt (n : ℝ) / cη :=
            hdiv
        _ = (4 * Real.sqrt (M / cη) / cη) * Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
            ring
    have h2 : (4 * Real.sqrt (M / cη) / cη) * Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
        ((4 * Real.sqrt (M / cη) / cη) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹) * (n : ℝ) := by
      have hcore : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
          (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ * (n : ℝ) := by
        rw [eq_inv_mul_iff_mul_eq₀ hssn_pos.ne', ← mul_assoc, hsq_ssn, hsq_sn]
      calc (4 * Real.sqrt (M / cη) / cη) * Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)
          = (4 * Real.sqrt (M / cη) / cη) *
              (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) := by ring
        _ = (4 * Real.sqrt (M / cη) / cη) *
              ((Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ * (n : ℝ)) := by rw [hcore]
        _ = ((4 * Real.sqrt (M / cη) / cη) *
              (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹) * (n : ℝ) := by ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hR_inv hn_pos.le)
  have hcheb := overpartition_chebyshev_lower_bound K n β R hβ0 hR_pos hvar (by linarith)
  have hlog_cheb : logTruncMass K β + β * (truncMean K (Real.exp (-β)) - R) -
      Real.log ((4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (coloredOverpartitionCount 1 n : ℝ) := by
    have hpos_lhs : 0 < (3 / 4 : ℝ) *
        Real.exp (logTruncMass K β + β * (truncMean K (Real.exp (-β)) - R)) := by positivity
    have hpos_rhs : 0 < ((n + 1 : ℕ) : ℝ) * (coloredOverpartitionCount 1 n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega))
        (Nat.cast_pos.mpr (coloredOverpartitionCount_pos 1 n (le_refl 1)))
    have hlog := Real.log_le_log hpos_lhs hcheb
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (Nat.cast_pos.mpr (by omega)).ne'
        (Nat.cast_pos.mpr (coloredOverpartitionCount_pos 1 n (le_refl 1))).ne'] at hlog
    have hlog43 : Real.log ((4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        -Real.log (3 / 4 : ℝ) + Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega)).ne',
        ← Real.log_inv (3 / 4 : ℝ)]
      norm_num
    linarith
  have hW_lb := logTruncMass_lower_bound J M β hM1 hβ0 hβ1
  have hμ_lb := truncMean_lower_bound J M β hM1 hβ0 hβ1
  have hprod_lb : Real.pi ^ 2 / 4 - 3 * δ ≤
      (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) * S_J := by
    have he1_nn : 0 ≤ 1 - Real.exp (-(M - 1)) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -(M - 1) ≤ 0)]
    have he2_le : Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hstep1 : S_J - Real.exp (-(M - 1)) * (Real.pi ^ 2 / 4) ≤
        (1 - Real.exp (-(M - 1))) * S_J := by
      nlinarith [Real.exp_pos (-(M - 1)), hSJ_le]
    have hstep2 : (1 - Real.exp (-(M - 1))) * S_J -
        (1 - Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β))) * (Real.pi ^ 2 / 4) ≤
        (1 - Real.exp (-(M - 1))) * Real.exp (-(((2 * J + 1 : ℕ) : ℝ) * β)) * S_J := by
      have h1 : (1 - Real.exp (-(M - 1))) * S_J ≤ Real.pi ^ 2 / 4 := by
        nlinarith [Real.exp_pos (-(M - 1)), hSJ_nn, hSJ_le]
      nlinarith [he2_le]
    linarith [hJ, hM_exp1, hexpβ, hstep1, hstep2]
  have hlead_sum : Real.pi ^ 2 / 2 - 7 * δ ≤
      β * logTruncMass K β + β ^ 2 * truncMean K (Real.exp (-β)) := by
    linarith [hW_lb, hμ_lb, hprod_lb, hM_exp2]
  have hlead_div : Real.pi - ε / 3 ≤
      (logTruncMass K β + β * truncMean K (Real.exp (-β))) / Real.sqrt (n : ℝ) := by
    have heq : (logTruncMass K β + β * truncMean K (Real.exp (-β))) / Real.sqrt (n : ℝ) =
        (2 * sη / Real.pi) * (β * logTruncMass K β + β ^ 2 * truncMean K (Real.exp (-β))) := by
      dsimp only [β, cη]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsη_ne : sη ≠ 0 := hsη_pos.ne'
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
      field_simp
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hlead_sum (by positivity : 0 ≤ 2 * sη / Real.pi)
    have h2 : (2 * sη / Real.pi) * (Real.pi ^ 2 / 2 - 7 * δ) =
        Real.pi * sη - 14 * sη * δ / Real.pi := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    have h3 : 14 * sη * δ / Real.pi < Real.pi * sη - (Real.pi - ε / 3) := by
      dsimp only [δ]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsη_ne : sη ≠ 0 := hsη_pos.ne'
      have heq3 : 14 * sη * ((Real.pi * sη - (Real.pi - ε / 3)) * Real.pi / (16 * sη)) / Real.pi =
          (14 / 16 : ℝ) * (Real.pi * sη - (Real.pi - ε / 3)) := by
        field_simp
      rw [heq3]
      linarith [hgap]
    linarith
  have hβR_div : β * R / Real.sqrt (n : ℝ) < ε / 3 := by
    have heq : β * R / Real.sqrt (n : ℝ) = 4 * Real.sqrt (K : ℝ) / Real.sqrt (n : ℝ) := by
      dsimp only [R]
      have hβ_ne : β ≠ 0 := hβ0.ne'
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
      field_simp
    rw [heq]
    have hsq_ssn : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) =
        Real.sqrt (n : ℝ) := Real.mul_self_sqrt hsn_pos.le
    have hstep : 4 * Real.sqrt (K : ℝ) / Real.sqrt (n : ℝ) ≤
        (4 * Real.sqrt (M / cη)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by
      have h1 : 4 * Real.sqrt (K : ℝ) / Real.sqrt (n : ℝ) ≤
          4 * (Real.sqrt (M / cη) * Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtK_le (by norm_num)) hsn_pos.le
      have h2 : 4 * (Real.sqrt (M / cη) * Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) =
          (4 * Real.sqrt (M / cη)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by
        have hcore : Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) =
            (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by
          rw [div_eq_iff hsn_pos.ne', eq_inv_mul_iff_mul_eq₀ hssn_pos.ne', hsq_ssn]
        calc 4 * (Real.sqrt (M / cη) * Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ)
            = (4 * Real.sqrt (M / cη)) *
                (Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)) := by ring
          _ = (4 * Real.sqrt (M / cη)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by rw [hcore]
      linarith
    linarith
  have hlog_div : Real.log ((4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) < ε / 3 := by
    have hx_le : (4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      push_cast; linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
    have hx_pos : 0 < (4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log ((4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
        4 * Real.sqrt (Real.sqrt (4 * (n : ℝ))) := by
      have h1 := Real.log_le_log hx_pos hx_le
      have h4n_pos : 0 < 4 * (n : ℝ) := by positivity
      have h4th : Real.sqrt (Real.sqrt (4 * (n : ℝ))) ^ 4 = 4 * (n : ℝ) := by
        calc Real.sqrt (Real.sqrt (4 * (n : ℝ))) ^ 4
            = (Real.sqrt (Real.sqrt (4 * (n : ℝ))) ^ 2) ^ 2 := by ring
          _ = Real.sqrt (4 * (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = 4 * (n : ℝ) := Real.sq_sqrt h4n_pos.le
      have hlog4 : Real.log (4 * (n : ℝ)) = 4 * Real.log (Real.sqrt (Real.sqrt (4 * (n : ℝ)))) := by
        conv_lhs => rw [← h4th]
        rw [Real.log_pow]; norm_num
      have hlin := Real.log_le_sub_one_of_pos
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h4n_pos))
      linarith
    have hsplit : Real.sqrt (Real.sqrt (4 * (n : ℝ))) =
        Real.sqrt (Real.sqrt 4) * Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (Real.sqrt_nonneg 4)]
    have hsq_ssn : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) =
        Real.sqrt (n : ℝ) := Real.mul_self_sqrt hsn_pos.le
    have hstep : Real.log ((4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) ≤
        (4 * Real.sqrt (Real.sqrt 4)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by
      have h1 := div_le_div_of_nonneg_right hlog_le hsn_pos.le
      rw [hsplit] at h1
      have h2 : 4 * (Real.sqrt (Real.sqrt 4) * Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) =
          (4 * Real.sqrt (Real.sqrt 4)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by
        have hcore : Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) =
            (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by
          rw [div_eq_iff hsn_pos.ne', eq_inv_mul_iff_mul_eq₀ hssn_pos.ne', hsq_ssn]
        calc 4 * (Real.sqrt (Real.sqrt 4) * Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ)
            = (4 * Real.sqrt (Real.sqrt 4)) *
                (Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)) := by ring
          _ = (4 * Real.sqrt (Real.sqrt 4)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by rw [hcore]
      linarith
    linarith
  have hnorm_ge : (logTruncMass K β + β * truncMean K (Real.exp (-β))) / Real.sqrt (n : ℝ) -
      β * R / Real.sqrt (n : ℝ) -
      Real.log ((4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) ≤
      normalizedColoredEntropy 1 n := by
    unfold normalizedColoredEntropy
    have hdiv := div_le_div_of_nonneg_right hlog_cheb hsn_pos.le
    have hrew : (logTruncMass K β + β * (truncMean K (Real.exp (-β)) - R) -
        Real.log ((4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ))) / Real.sqrt (n : ℝ) =
        (logTruncMass K β + β * truncMean K (Real.exp (-β))) / Real.sqrt (n : ℝ) -
        β * R / Real.sqrt (n : ℝ) -
        Real.log ((4 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) := by
      ring
    linarith
  linarith

private theorem coloredOverpartitionCount_mul_le (m₁ m₂ n₁ n₂ : ℕ) :
    coloredOverpartitionCount m₁ n₁ * coloredOverpartitionCount m₂ n₂ ≤
      coloredOverpartitionCount (m₁ + m₂) (n₁ + n₂) := by
  set N : ℕ := n₁ + n₂
  rw [← truncatedProduct_coeff_stabilizes (m₁ + m₂) (n₁ + n₂) N (le_refl N),
    ← truncatedProduct_coeff_stabilizes m₁ n₁ N (by omega),
    ← truncatedProduct_coeff_stabilizes m₂ n₂ N (by omega)]
  have hprod : truncatedProduct (m₁ + m₂) N = truncatedProduct m₁ N * truncatedProduct m₂ N := by
    unfold truncatedProduct
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => pow_add _ m₁ m₂
  rw [hprod, PowerSeries.coeff_mul]
  have hmem : (n₁, n₂) ∈ Finset.antidiagonal (n₁ + n₂) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ =>
      PowerSeries.coeff p.1 (truncatedProduct m₁ N) *
        PowerSeries.coeff p.2 (truncatedProduct m₂ N))
    (fun _ _ => Nat.zero_le _) hmem

private theorem coloredOverpartitionCount_pow_le (m k : ℕ) :
    coloredOverpartitionCount 1 k ^ m ≤ coloredOverpartitionCount m (m * k) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_mul]
    unfold coloredOverpartitionCount
    rw [coeff_truncatedProduct_zero]
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (Nat.mul_le_mul_right _ ih) (coloredOverpartitionCount_mul_le m 1 (m * k) k)

theorem normalizedColoredEntropy_tendsto (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => normalizedColoredEntropy m n) atTop
      (𝓝 (Real.pi * Real.sqrt (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hdiv_tendsto : Tendsto (fun n : ℕ => n / m) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * m, fun n hn => ?_⟩
    exact (Nat.le_div_iff_mul_le hm).mpr hn
  have hratio_tendsto : Tendsto (fun n : ℕ => Real.sqrt ((n / m : ℕ) : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 ((Real.sqrt (m : ℝ))⁻¹)) := by
    have hinner : Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((m : ℝ)⁻¹)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ => (m : ℝ)⁻¹ - (n : ℝ)⁻¹)
        (h := fun _ : ℕ => (m : ℝ)⁻¹) ?_ tendsto_const_nhds ?_ ?_
      · simpa using (tendsto_const_nhds (x := (m : ℝ)⁻¹)).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hnat : n < m * (n / m + 1) := by
          have h1 := Nat.div_add_mod n m
          have h2 := Nat.mod_lt n hm
          nlinarith
        have hreal : (n : ℝ) < (m : ℝ) * (((n / m : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        have hrew : ((n / m : ℕ) : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ =
            (((n / m : ℕ) : ℝ) + 1) / (n : ℝ) := by
          rw [← one_div, ← add_div]
        rw [sub_le_iff_le_add, hrew, le_div_iff₀ hn_pos, inv_mul_eq_div, div_le_iff₀ hm_pos]
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hnat : m * (n / m) ≤ n := Nat.mul_div_le n m
        have hreal : (m : ℝ) * ((n / m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        rw [div_le_iff₀ hn_pos, inv_mul_eq_div, le_div_iff₀ hm_pos]
        linarith
    have hsqrt := (Real.continuous_sqrt.tendsto (m : ℝ)⁻¹).comp hinner
    rw [Real.sqrt_inv] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    exact Real.sqrt_div (Nat.cast_nonneg _) _
  have hlower_lim : Tendsto
      (fun n : ℕ => (m : ℝ) * normalizedColoredEntropy 1 (n / m) *
        (Real.sqrt ((n / m : ℕ) : ℝ) / Real.sqrt (n : ℝ)))
      atTop (𝓝 (Real.pi * Real.sqrt (m : ℝ))) := by
    have h1 := ((overpartition_normalized_tendsto.comp hdiv_tendsto).const_mul (m : ℝ)).mul
      hratio_tendsto
    have hval : (m : ℝ) * Real.pi * (Real.sqrt (m : ℝ))⁻¹ = Real.pi * Real.sqrt (m : ℝ) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have hcore : (m : ℝ) * (Real.sqrt (m : ℝ))⁻¹ = Real.sqrt (m : ℝ) := by
        rw [mul_inv_eq_iff_eq_mul₀ hsm_pos.ne', hsq]
      calc (m : ℝ) * Real.pi * (Real.sqrt (m : ℝ))⁻¹
          = Real.pi * ((m : ℝ) * (Real.sqrt (m : ℝ))⁻¹) := by ring
        _ = Real.pi * Real.sqrt (m : ℝ) := by rw [hcore]
    rwa [hval] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hn)
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hq_pos : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by linarith)
    have hsq_pos : 0 < Real.sqrt ((n / m : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq_pos)
    have hcount_le : coloredOverpartitionCount 1 (n / m) ^ m ≤ coloredOverpartitionCount m n :=
      le_trans (coloredOverpartitionCount_pow_le m (n / m))
        (coloredOverpartitionCount_mono m hm (Nat.mul_div_le n m))
    have hlog_le : (m : ℝ) * Real.log (coloredOverpartitionCount 1 (n / m) : ℝ) ≤
        Real.log (coloredOverpartitionCount m n : ℝ) := by
      have hpos1 : (0 : ℝ) < (coloredOverpartitionCount 1 (n / m) : ℝ) ^ m :=
        pow_pos (Nat.cast_pos.mpr (coloredOverpartitionCount_pos 1 (n / m) (le_refl 1))) m
      have hcast : ((coloredOverpartitionCount 1 (n / m) : ℝ) ^ m) ≤
          (coloredOverpartitionCount m n : ℝ) := by exact_mod_cast hcount_le
      have hlog := Real.log_le_log hpos1 hcast
      rwa [Real.log_pow] at hlog
    unfold normalizedColoredEntropy
    have hsimp : (m : ℝ) * (Real.log (coloredOverpartitionCount 1 (n / m) : ℝ) /
        Real.sqrt ((n / m : ℕ) : ℝ)) * (Real.sqrt ((n / m : ℕ) : ℝ) / Real.sqrt (n : ℝ)) =
        (m : ℝ) * Real.log (coloredOverpartitionCount 1 (n / m) : ℝ) / Real.sqrt (n : ℝ) := by
      have hne : Real.sqrt ((n / m : ℕ) : ℝ) ≠ 0 := hsq_pos.ne'
      field_simp
    rw [hsimp]
    exact div_le_div_of_nonneg_right hlog_le hsn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    unfold normalizedColoredEntropy
    rw [div_le_iff₀ hsn_pos]
    have hpos : (0 : ℝ) < (coloredOverpartitionCount m n : ℝ) :=
      Nat.cast_pos.mpr (coloredOverpartitionCount_pos m n hm)
    have hlog : Real.log (coloredOverpartitionCount m n : ℝ) ≤
        Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) := by
      rw [← Real.log_exp (Real.pi * Real.sqrt ((m * n : ℕ) : ℝ))]
      exact Real.log_le_log hpos (coloredOverpartitionCount_le_exp m n)
    have hrhs : Real.pi * Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ) =
        Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le, mul_assoc]
    linarith

theorem normalizedStateEntropy_tendsto (Q : ℕ) (hQ : 1 ≤ Q) :
    Tendsto (fun n : ℕ => normalizedStateEntropy Q n) atTop
      (𝓝 (2 * Real.pi * Real.sqrt (Q : ℝ))) := by
  have h := normalizedColoredEntropy_tendsto (4 * Q) (by omega)
  have hlim : Real.pi * Real.sqrt ((4 * Q : ℕ) : ℝ) = 2 * Real.pi * Real.sqrt (Q : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    ring
  rw [hlim] at h
  exact h

theorem stateCount_asymptotic_sandwich (Q : ℕ) (hQ : 1 ≤ Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Real.exp ((2 * Real.pi * Real.sqrt (Q : ℝ) - ε) * Real.sqrt (n : ℝ)) ≤
        (stateCount Q n : ℝ) ∧
      (stateCount Q n : ℝ) ≤
        Real.exp ((2 * Real.pi * Real.sqrt (Q : ℝ) + ε) * Real.sqrt (n : ℝ)) := by
  have ht := normalizedStateEntropy_tendsto Q hQ
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N₁, hN₁⟩ := ht ε hε
  refine ⟨max N₁ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hdist := hN₁ n (le_trans (le_max_left N₁ 1) hn)
  rw [Real.dist_eq, abs_lt] at hdist
  have hpos : (0 : ℝ) < (stateCount Q n : ℝ) := Nat.cast_pos.mpr (stateCount_pos Q n hQ)
  constructor
  · have h1 : (2 * Real.pi * Real.sqrt (Q : ℝ) - ε) * Real.sqrt (n : ℝ) ≤
        Real.log (stateCount Q n : ℝ) := by
      have hlo : 2 * Real.pi * Real.sqrt (Q : ℝ) - ε ≤ normalizedStateEntropy Q n := by
        linarith [hdist.1]
      unfold normalizedStateEntropy at hlo
      rwa [le_div_iff₀ hsn_pos] at hlo
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr h1
  · have hle := stateCount_le_exp Q n
    have hmul : 2 * Real.pi * Real.sqrt ((Q * n : ℕ) : ℝ) =
        2 * Real.pi * Real.sqrt (Q : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg Q), ← mul_assoc]
    refine le_trans hle (Real.exp_le_exp.mpr ?_)
    rw [hmul]
    nlinarith [hsn_pos, hε]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FiveDimExtremalMetricParams where
  r1 : ℝ
  r5 : ℝ
  rN : ℝ
  hr1 : 0 < r1
  hr5 : 0 < r5
  hrN : 0 < rN

def harmonicFn (r0 r : ℝ) : ℝ :=
  1 + r0 ^ 2 / r ^ 2

def threeChargeHarmonicProd (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  harmonicFn p.r1 r * harmonicFn p.r5 r * harmonicFn p.rN r

def threeChargeMetric5D (p : FiveDimExtremalMetricParams) (r χ θ : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let H := threeChargeHarmonicProd p r
  let arealSq := H ^ ((1 : ℝ) / 3) * r ^ 2
  Matrix.diagonal ![-(H ^ (-(2 : ℝ) / 3)), H ^ ((1 : ℝ) / 3),
    arealSq, arealSq * Real.sin χ ^ 2, arealSq * Real.sin χ ^ 2 * Real.sin θ ^ 2]

def threeChargeInducedS3Metric (p : FiveDimExtremalMetricParams) (r χ θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    threeChargeMetric5D p r χ θ ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩

def threeChargeS3VolumeElement (p : FiveDimExtremalMetricParams) (r χ θ : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (threeChargeInducedS3Metric p r χ θ))

def threeChargeSphereArea (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  ∫ χ in (0 : ℝ)..Real.pi,
    ∫ θ in (0 : ℝ)..Real.pi,
      ∫ _φ in (0 : ℝ)..(2 * Real.pi),
        threeChargeS3VolumeElement p r χ θ

def unitThreeSphereVolume : ℝ :=
  ∫ χ in (0 : ℝ)..Real.pi,
    ∫ θ in (0 : ℝ)..Real.pi,
      ∫ _φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin χ ^ 2 * Real.sin θ

def horizonArea (p : FiveDimExtremalMetricParams) : ℝ :=
  unitThreeSphereVolume * (p.r1 * p.r5 * p.rN)

theorem unitThreeSphereVolume_eq :
    unitThreeSphereVolume = 2 * Real.pi ^ 2 := by
  unfold unitThreeSphereVolume
  simp_rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h1 : ∀ χ : ℝ,
      ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.pi * (Real.sin χ ^ 2 * Real.sin θ) =
        4 * Real.pi * Real.sin χ ^ 2 := by
    intro χ
    have hpull : (fun θ : ℝ => 2 * Real.pi * (Real.sin χ ^ 2 * Real.sin θ)) =
        fun θ : ℝ => (2 * Real.pi * Real.sin χ ^ 2) * Real.sin θ := by
      ext θ; ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq,
    Real.sin_zero, Real.sin_pi]
  ring

theorem volume_ball_fin4_deriv_eq_unitThreeSphereVolume (R : ℝ) (hR : 0 < R) :
    HasDerivAt
      (fun r : ℝ => (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r)).toReal)
      (unitThreeSphereVolume * R ^ 3) R := by
  have hformula : ∀ r : ℝ, 0 ≤ r →
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r)).toReal =
        (Real.pi ^ 2 / 2) * r ^ 4 := by
    intro r hr
    rw [EuclideanSpace.volume_ball, Fintype.card_fin]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
    simp only [Nat.cast_ofNat]
    have hgam : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
      have harg : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
      rw [harg, Real.Gamma_nat_eq_factorial]
      norm_num
    have hsq4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
    have hnn : 0 ≤ Real.sqrt Real.pi ^ 4 / Real.Gamma ((4 : ℝ) / 2 + 1) := by
      rw [hgam, hsq4]; positivity
    rw [ENNReal.toReal_ofReal hnn, hgam, hsq4]
    ring
  have hderiv : HasDerivAt (fun r : ℝ => (Real.pi ^ 2 / 2) * r ^ 4)
      (unitThreeSphereVolume * R ^ 3) R := by
    have hpow := (hasDerivAt_pow 4 R).const_mul (Real.pi ^ 2 / 2)
    have hval : Real.pi ^ 2 / 2 * (((4 : ℕ) : ℝ) * R ^ (4 - 1)) = unitThreeSphereVolume * R ^ 3 := by
      rw [unitThreeSphereVolume_eq]
      norm_num
      ring
    rwa [hval] at hpow
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hR] with r hr
  exact hformula r hr.le

private theorem threeChargeHarmonicProd_pos (p : FiveDimExtremalMetricParams)
    (r : ℝ) (hr : 0 < r) :
    0 < threeChargeHarmonicProd p r := by
  unfold threeChargeHarmonicProd harmonicFn
  have h1 : 0 < 1 + p.r1 ^ 2 / r ^ 2 := by positivity
  have h5 : 0 < 1 + p.r5 ^ 2 / r ^ 2 := by positivity
  have hN : 0 < 1 + p.rN ^ 2 / r ^ 2 := by positivity
  exact mul_pos (mul_pos h1 h5) hN

private theorem threeChargeHarmonicProd_mul_r6 (p : FiveDimExtremalMetricParams)
    (r : ℝ) (hr : 0 < r) :
    threeChargeHarmonicProd p r * r ^ 6 =
      (r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2) := by
  unfold threeChargeHarmonicProd harmonicFn
  have hrne : r ≠ 0 := hr.ne'
  field_simp

private theorem threeChargeInducedS3Metric_eq_diagonal (p : FiveDimExtremalMetricParams)
    (r χ θ : ℝ) :
    let arealSq := threeChargeHarmonicProd p r ^ ((1 : ℝ) / 3) * r ^ 2
    threeChargeInducedS3Metric p r χ θ =
      Matrix.diagonal ![arealSq, arealSq * Real.sin χ ^ 2,
        arealSq * Real.sin χ ^ 2 * Real.sin θ ^ 2] := by
  intro arealSq
  ext i j
  unfold threeChargeInducedS3Metric threeChargeMetric5D
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, arealSq]

theorem threeChargeS3VolumeElement_eq (p : FiveDimExtremalMetricParams)
    (r χ θ : ℝ) (hr : 0 < r) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    threeChargeS3VolumeElement p r χ θ =
      Real.sqrt ((r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2)) *
        (Real.sin χ ^ 2 * Real.sin θ) := by
  unfold threeChargeS3VolumeElement
  rw [threeChargeInducedS3Metric_eq_diagonal, Matrix.det_diagonal]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  set H := threeChargeHarmonicProd p r
  have hH_pos : 0 < H := threeChargeHarmonicProd_pos p r hr
  have hareal_cube : (H ^ ((1 : ℝ) / 3) * r ^ 2) ^ 3 =
      (r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2) := by
    rw [mul_pow, ← Real.rpow_natCast (H ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hH_pos.le]
    norm_num
    rw [← pow_mul]
    norm_num
    exact threeChargeHarmonicProd_mul_r6 p r hr
  have hdet : H ^ ((1 : ℝ) / 3) * r ^ 2 * (H ^ ((1 : ℝ) / 3) * r ^ 2 * Real.sin χ ^ 2) *
      (H ^ ((1 : ℝ) / 3) * r ^ 2 * Real.sin χ ^ 2 * Real.sin θ ^ 2) =
      (r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2) *
        (Real.sin χ ^ 2 * Real.sin θ) ^ 2 := by
    calc H ^ ((1 : ℝ) / 3) * r ^ 2 * (H ^ ((1 : ℝ) / 3) * r ^ 2 * Real.sin χ ^ 2) *
          (H ^ ((1 : ℝ) / 3) * r ^ 2 * Real.sin χ ^ 2 * Real.sin θ ^ 2)
        = (H ^ ((1 : ℝ) / 3) * r ^ 2) ^ 3 * (Real.sin χ ^ 2 * Real.sin θ) ^ 2 := by ring
      _ = _ := by rw [hareal_cube]
  rw [hdet, Real.sqrt_mul (by positivity)]
  have hsin_nn : 0 ≤ Real.sin χ ^ 2 * Real.sin θ :=
    mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hθ)
  rw [Real.sqrt_sq hsin_nn]

theorem threeChargeSphereArea_eq (p : FiveDimExtremalMetricParams) (r : ℝ) (hr : 0 < r) :
    threeChargeSphereArea p r =
      2 * Real.pi ^ 2 *
        Real.sqrt ((r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2)) := by
  unfold threeChargeSphereArea
  have hstep1 : ∀ χ ∈ Set.uIcc (0 : ℝ) Real.pi,
      (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi),
        threeChargeS3VolumeElement p r χ θ) =
      Real.sqrt ((r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2)) *
        (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi),
          Real.sin χ ^ 2 * Real.sin θ) := by
    intro χ _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun _ _ => ?_
    exact threeChargeS3VolumeElement_eq p r χ θ hr hθ
  rw [intervalIntegral.integral_congr hstep1, intervalIntegral.integral_const_mul]
  change Real.sqrt _ * unitThreeSphereVolume = _
  rw [unitThreeSphereVolume_eq, mul_comm]

theorem threeChargeSphereArea_tendsto_horizonArea (p : FiveDimExtremalMetricParams) :
    Tendsto (threeChargeSphereArea p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (horizonArea p)) := by
  have hcont : Continuous fun r : ℝ =>
      2 * Real.pi ^ 2 *
        Real.sqrt ((r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2)) := by
    fun_prop
  have hval : 2 * Real.pi ^ 2 *
      Real.sqrt (((0 : ℝ) ^ 2 + p.r1 ^ 2) * ((0 : ℝ) ^ 2 + p.r5 ^ 2) * ((0 : ℝ) ^ 2 + p.rN ^ 2)) =
      horizonArea p := by
    unfold horizonArea
    rw [unitThreeSphereVolume_eq]
    have hsq : ((0 : ℝ) ^ 2 + p.r1 ^ 2) * ((0 : ℝ) ^ 2 + p.r5 ^ 2) * ((0 : ℝ) ^ 2 + p.rN ^ 2) =
        (p.r1 * p.r5 * p.rN) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (mul_pos (mul_pos p.hr1 p.hr5) p.hrN).le]
  have hlim : Tendsto (fun r : ℝ =>
      2 * Real.pi ^ 2 *
        Real.sqrt ((r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (horizonArea p)) := by
    rw [← hval]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (threeChargeSphereArea_eq p r hr).symm

theorem equalCharge_reduces_to_stromingerVafa_RN
    (r0 r ρ χ θ : ℝ) (hr0 : 0 < r0) (hr : 0 < r) (hρ : 0 < ρ)
    (hρ_sq : ρ ^ 2 = r ^ 2 + r0 ^ 2) :
    let p : FiveDimExtremalMetricParams := ⟨r0, r0, r0, hr0, hr0, hr0⟩
    threeChargeMetric5D p r χ θ 0 0 = -((1 - (r0 / ρ) ^ 2) ^ 2) ∧
    threeChargeMetric5D p r χ θ 1 1 * (ρ / r) ^ 2 * (1 - (r0 / ρ) ^ 2) ^ 2 = 1 ∧
    threeChargeMetric5D p r χ θ 2 2 = ρ ^ 2 ∧
    threeChargeMetric5D p r χ θ 3 3 = ρ ^ 2 * Real.sin χ ^ 2 ∧
    threeChargeMetric5D p r χ θ 4 4 = ρ ^ 2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 ∧
    horizonArea p = 2 * Real.pi ^ 2 * r0 ^ 3 := by
  intro p
  have hrne : r ≠ 0 := hr.ne'
  have hρne : ρ ≠ 0 := hρ.ne'
  have hH_eq : threeChargeHarmonicProd p r = (ρ / r) ^ 6 := by
    unfold threeChargeHarmonicProd harmonicFn
    dsimp only [p]
    have h1 : 1 + r0 ^ 2 / r ^ 2 = (ρ / r) ^ 2 := by
      field_simp
      linarith [hρ_sq]
    rw [h1]
    ring
  have hH_third : threeChargeHarmonicProd p r ^ ((1 : ℝ) / 3) = (ρ / r) ^ 2 := by
    rw [hH_eq, ← Real.rpow_natCast (ρ / r) 6, ← Real.rpow_mul (div_pos hρ hr).le]
    norm_num
  have hH_neg23 : threeChargeHarmonicProd p r ^ (-(2 : ℝ) / 3) = (r / ρ) ^ 4 := by
    rw [hH_eq, ← Real.rpow_natCast (ρ / r) 6, ← Real.rpow_mul (div_pos hρ hr).le]
    have harg : ((6 : ℕ) : ℝ) * (-(2 : ℝ) / 3) = -((4 : ℕ) : ℝ) := by norm_num
    rw [harg, Real.rpow_neg (div_pos hρ hr).le, Real.rpow_natCast, ← inv_pow, inv_div]
  have hone_sub : 1 - (r0 / ρ) ^ 2 = (r / ρ) ^ 2 := by
    field_simp
    linarith [hρ_sq]
  have hareal : threeChargeHarmonicProd p r ^ ((1 : ℝ) / 3) * r ^ 2 = ρ ^ 2 := by
    rw [hH_third]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold threeChargeMetric5D
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [hH_neg23, hone_sub]
    ring
  · unfold threeChargeMetric5D
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hH_third, hone_sub]
    field_simp
  · unfold threeChargeMetric5D
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_two]
    exact hareal
  · unfold threeChargeMetric5D
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val]
    rw [hareal]
  · unfold threeChargeMetric5D
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val]
    rw [hareal]
  · unfold horizonArea
    rw [unitThreeSphereVolume_eq]
    dsimp only [p]
    ring

theorem horizonArea_div_fourG5_eq_twoPi_sqrt
    (p : FiveDimExtremalMetricParams)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (Q1 Q5 N : ℕ)
    (h_string_D1 : p.r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : p.r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : p.rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    horizonArea p / (4 * G5) = 2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) := by
  have hprod_sq : (p.r1 * p.r5 * p.rN) ^ 2 =
      (4 * G5 / Real.pi) ^ 2 * ((Q1 * Q5 * N : ℕ) : ℝ) := by
    have hmul : (p.r1 * p.r5 * p.rN) ^ 2 = p.r1 ^ 2 * p.r5 ^ 2 * p.rN ^ 2 := by ring
    rw [hmul, h_string_D1, h_string_D5, h_string_KK]
    have hgne : g_s ≠ 0 := hg.ne'
    have hαne : alphaPrime ≠ 0 := hα.ne'
    have hRne : R_circle ≠ 0 := hR.ne'
    have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
  have hprod : p.r1 * p.r5 * p.rN =
      (4 * G5 / Real.pi) * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) := by
    have hnn : 0 ≤ p.r1 * p.r5 * p.rN := (mul_pos (mul_pos p.hr1 p.hr5) p.hrN).le
    rw [← Real.sqrt_sq hnn, hprod_sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_pos (mul_pos (by norm_num) hG5) Real.pi_pos).le]
  unfold horizonArea
  rw [unitThreeSphereVolume_eq, hprod]
  have hG5ne : G5 ≠ 0 := hG5.ne'
  have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem stromingerVafa_RN_horizonArea_div_fourG5
    (r0 G5 : ℝ) (hr0 : 0 < r0) (hG5 : 0 < G5) (Q_H Q_F : ℕ)
    (h_sv_string_radius :
      r0 ^ 6 = 8 * G5 ^ 2 * (Q_H : ℝ) * (Q_F : ℝ) ^ 2 / Real.pi ^ 2) :
    horizonArea ⟨r0, r0, r0, hr0, hr0, hr0⟩ / (4 * G5) =
      2 * Real.pi * Real.sqrt ((Q_H : ℝ) * (Q_F : ℝ) ^ 2 / 2) := by
  have hr3_sq : (r0 ^ 3) ^ 2 =
      (4 * G5 / Real.pi) ^ 2 * ((Q_H : ℝ) * (Q_F : ℝ) ^ 2 / 2) := by
    have h6 : (r0 ^ 3) ^ 2 = r0 ^ 6 := by ring
    rw [h6, h_sv_string_radius]
    have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hr3 : r0 ^ 3 = (4 * G5 / Real.pi) * Real.sqrt ((Q_H : ℝ) * (Q_F : ℝ) ^ 2 / 2) := by
    have hnn : 0 ≤ r0 ^ 3 := pow_nonneg hr0.le 3
    rw [← Real.sqrt_sq hnn, hr3_sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_pos (mul_pos (by norm_num) hG5) Real.pi_pos).le]
  unfold horizonArea
  rw [unitThreeSphereVolume_eq]
  have hcube : r0 * r0 * r0 = r0 ^ 3 := by ring
  rw [hcube, hr3]
  have hG5ne : G5 ≠ 0 := hG5.ne'
  have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

def entropyToBekensteinHawkingRatio (Q1 Q5 N : ℕ)
    (p : FiveDimExtremalMetricParams) (G5 : ℝ) : ℝ :=
  Real.log (stateCount (Q1 * Q5) N : ℝ) / (horizonArea p / (4 * G5))

theorem microstate_matches_5D_horizonArea_div_fourG5
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    Tendsto (fun N : ℕ => entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5) atTop (𝓝 1) := by
  have hQ_pos : 1 ≤ Q1 * Q5 := Nat.mul_pos hQ1 hQ5
  have hbase := normalizedStateEntropy_tendsto (Q1 * Q5) hQ_pos
  have hden_pos : 0 < 2 * Real.pi * Real.sqrt ((Q1 * Q5 : ℕ) : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ_pos))
  have hdiv := hbase.div_const (2 * Real.pi * Real.sqrt ((Q1 * Q5 : ℕ) : ℝ))
  rw [div_self hden_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have harea := horizonArea_div_fourG5_eq_twoPi_sqrt (p N) G5 g_s alphaPrime R_circle
    hG5 hg hα hR Q1 Q5 N (h_string_D1 N hN) (h_string_D5 N hN) (h_string_KK N hN)
  unfold entropyToBekensteinHawkingRatio normalizedStateEntropy
  rw [harea, show ((Q1 * Q5 * N : ℕ) : ℝ) = ((Q1 * Q5 : ℕ) : ℝ) * (N : ℝ) by push_cast; ring,
    Real.sqrt_mul (Nat.cast_nonneg (Q1 * Q5))]
  ring

private theorem truncatedProduct_one_succ (N : ℕ) :
    truncatedProduct 1 (N + 1) = modeSeries (N + 1) * truncatedProduct 1 N := by
  unfold truncatedProduct
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), pow_one]

private theorem truncatedProduct_pow_eq (m N : ℕ) :
    truncatedProduct m N = (truncatedProduct 1 N) ^ m := by
  unfold truncatedProduct
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [pow_one]

theorem overpartition_small_values :
    coloredOverpartitionCount 1 0 = 1 ∧
    coloredOverpartitionCount 1 1 = 2 ∧
    coloredOverpartitionCount 1 2 = 4 ∧
    coloredOverpartitionCount 1 3 = 8 ∧
    coloredOverpartitionCount 1 4 = 14 := by
  have hmul : ∀ (n : ℕ) (A B : PowerSeries ℕ),
      PowerSeries.coeff n (A * B) =
        ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i A * PowerSeries.coeff (n - i) B := by
    intro n A B
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => PowerSeries.coeff x A * PowerSeries.coeff y B)]
  have h0 : coloredOverpartitionCount 1 0 = 1 := coeff_truncatedProduct_zero 1 0
  have hT0 : ∀ n, PowerSeries.coeff n (truncatedProduct 1 0) = if n = 0 then 1 else 0 := by
    intro n
    unfold truncatedProduct
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.prod_empty, PowerSeries.coeff_one]
  have hT1 : ∀ n, PowerSeries.coeff n (truncatedProduct 1 1) = if n = 0 then 1 else 2 := by
    intro n
    rw [truncatedProduct_one_succ, hmul]
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, hT0 0, ite_eq_left rfl, mul_one]
      simp only [modeSeries, PowerSeries.coeff_mk, Nat.zero_add, one_dvd, ite_true]
    · intro i hi hne
      have hsub : n - i ≠ 0 := by
        rw [Finset.mem_range] at hi; omega
      rw [hT0 (n - i), ite_eq_right hsub, mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  have h1 : coloredOverpartitionCount 1 1 = 2 := by
    unfold coloredOverpartitionCount; rw [hT1 1]; decide
  have hT2 : ∀ n ≤ 4, PowerSeries.coeff n (truncatedProduct 1 2) =
      match n with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 6 | _ => 8 := by
    intro n hn
    rw [truncatedProduct_one_succ, hmul]
    interval_cases n <;>
      simp [Finset.sum_range_succ, modeSeries, PowerSeries.coeff_mk, hT1]
  have h2 : coloredOverpartitionCount 1 2 = 4 := by
    unfold coloredOverpartitionCount; exact hT2 2 (by omega)
  have hT3 : ∀ n ≤ 4, PowerSeries.coeff n (truncatedProduct 1 3) =
      match n with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 12 := by
    intro n hn
    rw [truncatedProduct_one_succ, hmul]
    interval_cases n <;>
      simp [Finset.sum_range_succ, modeSeries, PowerSeries.coeff_mk, hT2]
  have h3 : coloredOverpartitionCount 1 3 = 8 := by
    unfold coloredOverpartitionCount; exact hT3 3 (by omega)
  have h4 : coloredOverpartitionCount 1 4 = 14 := by
    unfold coloredOverpartitionCount
    rw [truncatedProduct_one_succ, hmul]
    simp [Finset.sum_range_succ, modeSeries, PowerSeries.coeff_mk, hT3]
  exact ⟨h0, h1, h2, h3, h4⟩

theorem stateCount_Q1_small_values :
    stateCount 1 0 = 1 ∧
    stateCount 1 1 = 8 ∧
    stateCount 1 2 = 40 ∧
    stateCount 1 3 = 160 := by
  have hmul : ∀ (n : ℕ) (A B : PowerSeries ℕ),
      PowerSeries.coeff n (A * B) =
        ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i A * PowerSeries.coeff (n - i) B := by
    intro n A B
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => PowerSeries.coeff x A * PowerSeries.coeff y B)]
  have hov := overpartition_small_values
  have hP1 : ∀ n ≤ 3, PowerSeries.coeff n (truncatedProduct 1 3) =
      match n with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 8 := by
    intro n hn
    rw [truncatedProduct_coeff_stabilizes 1 n 3 hn]
    interval_cases n
    · exact hov.1
    · exact hov.2.1
    · exact hov.2.2.1
    · exact hov.2.2.2.1
  have hP2 : ∀ n ≤ 3, PowerSeries.coeff n ((truncatedProduct 1 3) ^ 2) =
      match n with | 0 => 1 | 1 => 4 | 2 => 12 | _ => 32 := by
    intro n hn
    rw [sq, hmul]
    interval_cases n <;> simp [Finset.sum_range_succ, hP1]
  have hP4 : ∀ n ≤ 3, PowerSeries.coeff n (truncatedProduct 4 3) =
      match n with | 0 => 1 | 1 => 8 | 2 => 40 | _ => 160 := by
    intro n hn
    rw [truncatedProduct_pow_eq, show (4 : ℕ) = 2 + 2 by rfl, pow_add, hmul]
    interval_cases n <;> simp [Finset.sum_range_succ, hP2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stateCount_eq_coeff_truncatedProduct 1 0 3 (by omega)]; exact hP4 0 (by omega)
  · rw [stateCount_eq_coeff_truncatedProduct 1 1 3 (by omega)]; exact hP4 1 (by omega)
  · rw [stateCount_eq_coeff_truncatedProduct 1 2 3 (by omega)]; exact hP4 2 (by omega)
  · rw [stateCount_eq_coeff_truncatedProduct 1 3 3 (by omega)]; exact hP4 3 (by omega)

theorem witness_threeCharge_parametric_family
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle) :
    ∃ p : ℕ → FiveDimExtremalMetricParams,
      (∀ N : ℕ, 1 ≤ N →
        (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime) ∧
        (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ) ∧
        (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle) ∧
        horizonArea (p N) / (4 * G5) = 2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ)) ∧
      Tendsto (fun N : ℕ => entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5) atTop (𝓝 1) := by
  have h1_pos : 0 < 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime) := by
    have : (0 : ℝ) < (Q1 : ℝ) := Nat.cast_pos.mpr hQ1
    positivity
  have h5_pos : 0 < alphaPrime * g_s * (Q5 : ℝ) := by
    have : (0 : ℝ) < (Q5 : ℝ) := Nat.cast_pos.mpr hQ5
    positivity
  let p : ℕ → FiveDimExtremalMetricParams := fun N =>
    { r1 := Real.sqrt (4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
      r5 := Real.sqrt (alphaPrime * g_s * (Q5 : ℝ))
      rN := Real.sqrt (4 * G5 * (max N 1 : ℕ) / (Real.pi * R_circle))
      hr1 := Real.sqrt_pos.mpr h1_pos
      hr5 := Real.sqrt_pos.mpr h5_pos
      hrN := Real.sqrt_pos.mpr (by
        have : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity) }
  have hd1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime) := fun _ _ =>
    Real.sq_sqrt h1_pos.le
  have hd5 : ∀ N : ℕ, 1 ≤ N → (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ) := fun _ _ =>
    Real.sq_sqrt h5_pos.le
  have hkk : ∀ N : ℕ, 1 ≤ N → (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle) := by
    intro N hN
    have hmax : max N 1 = N := max_eq_left hN
    dsimp only [p]
    rw [hmax]
    exact Real.sq_sqrt (by positivity)
  refine ⟨p, fun N hN => ⟨hd1 N hN, hd5 N hN, hkk N hN, ?_⟩, ?_⟩
  · exact horizonArea_div_fourG5_eq_twoPi_sqrt (p N) G5 g_s alphaPrime R_circle
      hG5 hg hα hR Q1 Q5 N (hd1 N hN) (hd5 N hN) (hkk N hN)
  · exact microstate_matches_5D_horizonArea_div_fourG5 Q1 Q5 hQ1 hQ5 G5 g_s alphaPrime R_circle
      hG5 hg hα hR p hd1 hd5 hkk

theorem witness_threeCharge_concrete_point :
    ∃ p : FiveDimExtremalMetricParams,
      p.r1 ^ 2 = 4 * (1 : ℝ) * 3 * (2 : ℕ) / ((1 / 2 : ℝ) * Real.pi * 2) ∧
      p.r5 ^ 2 = (2 : ℝ) * (1 / 2) * (3 : ℕ) ∧
      p.rN ^ 2 = 4 * (1 : ℝ) * (6 : ℕ) / (Real.pi * 3) ∧
      horizonArea p / (4 * (1 : ℝ)) = 12 * Real.pi := by
  have h1_pos : 0 < 4 * (1 : ℝ) * 3 * (2 : ℕ) / ((1 / 2 : ℝ) * Real.pi * 2) := by positivity
  have h5_pos : 0 < (2 : ℝ) * (1 / 2) * (3 : ℕ) := by positivity
  have hN_pos : 0 < 4 * (1 : ℝ) * (6 : ℕ) / (Real.pi * 3) := by positivity
  let p : FiveDimExtremalMetricParams :=
    { r1 := Real.sqrt (4 * (1 : ℝ) * 3 * (2 : ℕ) / ((1 / 2 : ℝ) * Real.pi * 2))
      r5 := Real.sqrt ((2 : ℝ) * (1 / 2) * (3 : ℕ))
      rN := Real.sqrt (4 * (1 : ℝ) * (6 : ℕ) / (Real.pi * 3))
      hr1 := Real.sqrt_pos.mpr h1_pos
      hr5 := Real.sqrt_pos.mpr h5_pos
      hrN := Real.sqrt_pos.mpr hN_pos }
  have hd1 : p.r1 ^ 2 = 4 * (1 : ℝ) * 3 * (2 : ℕ) / ((1 / 2 : ℝ) * Real.pi * 2) :=
    Real.sq_sqrt h1_pos.le
  have hd5 : p.r5 ^ 2 = (2 : ℝ) * (1 / 2) * (3 : ℕ) := Real.sq_sqrt h5_pos.le
  have hkk : p.rN ^ 2 = 4 * (1 : ℝ) * (6 : ℕ) / (Real.pi * 3) := Real.sq_sqrt hN_pos.le
  refine ⟨p, hd1, hd5, hkk, ?_⟩
  have harea := horizonArea_div_fourG5_eq_twoPi_sqrt p 1 (1 / 2) 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 3 6 hd1 hd5 hkk
  rw [harea]
  have h36 : Real.sqrt ((2 * 3 * 6 : ℕ) : ℝ) = 6 := by
    rw [show ((2 * 3 * 6 : ℕ) : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h36]
  ring

theorem witness_stromingerVafa_RN_concrete_point :
    ∃ (r0 : ℝ) (hr0 : 0 < r0),
      r0 ^ 6 = 8 * (1 : ℝ) ^ 2 * (8 : ℕ) * ((2 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 ∧
      horizonArea ⟨r0, r0, r0, hr0, hr0, hr0⟩ / (4 * (1 : ℝ)) = 8 * Real.pi := by
  have hval_pos : 0 < 8 * (1 : ℝ) ^ 2 * (8 : ℕ) * ((2 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 := by positivity
  let r0 : ℝ := (8 * (1 : ℝ) ^ 2 * (8 : ℕ) * ((2 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2) ^ ((1 : ℝ) / 6)
  have hr0 : 0 < r0 := Real.rpow_pos_of_pos hval_pos _
  have hr0_pow : r0 ^ 6 = 8 * (1 : ℝ) ^ 2 * (8 : ℕ) * ((2 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 := by
    dsimp only [r0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hval_pos.le]
    norm_num
  refine ⟨r0, hr0, hr0_pow, ?_⟩
  have harea := stromingerVafa_RN_horizonArea_div_fourG5 r0 1 hr0 (by norm_num) 8 2 hr0_pow
  rw [harea]
  have h16 : Real.sqrt ((8 : ℕ) * ((2 : ℕ) : ℝ) ^ 2 / 2) = 4 := by
    rw [show ((8 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]
  ring

theorem negative_control_perturbed_D5_charge
    (p : FiveDimExtremalMetricParams)
    (G5 g_s alphaPrime R_circle lam : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (Q1 Q5 N : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5) (hN : 0 < N)
    (h_string_D1 : p.r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5_pert : p.r5 ^ 2 = lam * alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : p.rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    horizonArea p / (4 * G5) =
      2 * Real.pi * Real.sqrt lam * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) ∧
    horizonArea p / (4 * G5) ≠ 2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) := by
  have hprod_sq : (p.r1 * p.r5 * p.rN) ^ 2 =
      (4 * G5 / Real.pi) ^ 2 * (lam * ((Q1 * Q5 * N : ℕ) : ℝ)) := by
    have hmul : (p.r1 * p.r5 * p.rN) ^ 2 = p.r1 ^ 2 * p.r5 ^ 2 * p.rN ^ 2 := by ring
    rw [hmul, h_string_D1, h_string_D5_pert, h_string_KK]
    have hgne : g_s ≠ 0 := hg.ne'
    have hαne : alphaPrime ≠ 0 := hα.ne'
    have hRne : R_circle ≠ 0 := hR.ne'
    have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
  have hprod : p.r1 * p.r5 * p.rN =
      (4 * G5 / Real.pi) * (Real.sqrt lam * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ)) := by
    have hnn : 0 ≤ p.r1 * p.r5 * p.rN := (mul_pos (mul_pos p.hr1 p.hr5) p.hrN).le
    rw [← Real.sqrt_sq hnn, hprod_sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_pos (mul_pos (by norm_num) hG5) Real.pi_pos).le,
      Real.sqrt_mul hlam_pos.le]
  have heq : horizonArea p / (4 * G5) =
      2 * Real.pi * Real.sqrt lam * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) := by
    unfold horizonArea
    rw [unitThreeSphereVolume_eq, hprod]
    have hG5ne : G5 ≠ 0 := hG5.ne'
    have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hcontra
  have hQ_pos : (0 : ℝ) < Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hQ1 hQ5) hN))
  have hfac_ne : 2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) ≠ 0 := by positivity
  have hsqrt_eq : Real.sqrt lam = 1 := by
    have h1 : Real.sqrt lam * (2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ)) =
        1 * (2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ)) := by linarith
    exact mul_right_cancel₀ hfac_ne h1
  have hlam1 : lam = 1 := by
    have := congrArg (fun x : ℝ => x ^ 2) hsqrt_eq
    simpa [Real.sq_sqrt hlam_pos.le] using this
  exact hlam_ne hlam1

theorem negative_control_perturbed_D5_asymptotic_mismatch
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle lam : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5_pert : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = lam * alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    Tendsto (fun N : ℕ => Real.sqrt lam * entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5)
      atTop (𝓝 1) ∧
    ¬ Tendsto (fun N : ℕ => entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5)
      atTop (𝓝 1) := by
  have hQ_pos : 1 ≤ Q1 * Q5 := Nat.mul_pos hQ1 hQ5
  have hbase := normalizedStateEntropy_tendsto (Q1 * Q5) hQ_pos
  have hden_pos : 0 < 2 * Real.pi * Real.sqrt ((Q1 * Q5 : ℕ) : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ_pos))
  have hdiv := hbase.div_const (2 * Real.pi * Real.sqrt ((Q1 * Q5 : ℕ) : ℝ))
  rw [div_self hden_pos.ne'] at hdiv
  have hlim1 : Tendsto
      (fun N : ℕ => Real.sqrt lam * entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5)
      atTop (𝓝 1) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have harea := (negative_control_perturbed_D5_charge (p N) G5 g_s alphaPrime R_circle lam
      hG5 hg hα hR hlam_pos hlam_ne Q1 Q5 N hQ1 hQ5 hN
      (h_string_D1 N hN) (h_string_D5_pert N hN) (h_string_KK N hN)).1
    unfold entropyToBekensteinHawkingRatio normalizedStateEntropy
    rw [harea, show ((Q1 * Q5 * N : ℕ) : ℝ) = ((Q1 * Q5 : ℕ) : ℝ) * (N : ℝ) by push_cast; ring,
    Real.sqrt_mul (Nat.cast_nonneg (Q1 * Q5))]
    have hslam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
    field_simp
  refine ⟨hlim1, fun hcontra => ?_⟩
  have hmul := hcontra.const_mul (Real.sqrt lam)
  rw [mul_one] at hmul
  have heq : Real.sqrt lam = 1 := tendsto_nhds_unique hmul hlim1
  have hlam1 : lam = 1 := by
    have := congrArg (fun x : ℝ => x ^ 2) heq
    simpa [Real.sq_sqrt hlam_pos.le] using this
  exact hlam_ne hlam1

theorem bosonicModeSeries_mul_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 - PowerSeries.X ^ k) * bosonicModeSeriesInt k = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  unfold bosonicModeSeriesInt
  by_cases hlt : n < k
  · rw [coeff_X_pow_mul_of_lt _ hlt, sub_zero, PowerSeries.coeff_map]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [bosonicModeSeries, PowerSeries.coeff_mk, dvd_zero, ite_true, map_one]
    · have hndvd : ¬ k ∣ n := fun h => by
        have := Nat.le_of_dvd (by omega) h
        omega
      simp only [bosonicModeSeries, PowerSeries.coeff_mk, ite_eq_right hndvd, ite_eq_right hn0, map_zero]
  · have hge : k ≤ n := Nat.le_of_not_lt hlt
    obtain ⟨d, rfl⟩ : ∃ d, n = d + k := ⟨n - k, by omega⟩
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_map, PowerSeries.coeff_map]
    have hdk_ne : d + k ≠ 0 := by omega
    have hdvd_iff : k ∣ d + k ↔ k ∣ d := Nat.dvd_add_self_right
    simp only [bosonicModeSeries, PowerSeries.coeff_mk, ite_eq_right hdk_ne, hdvd_iff]
    split_ifs <;> simp

private def bosonicModeFactor (k : ℕ) (q : ℝ) : ℝ :=
  (1 - q ^ k)⁻¹

private theorem bosonicModeSeries_hasSum_real (k : ℕ) (hk : 1 ≤ k) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (bosonicModeSeries k) : ℕ) : ℝ) * q ^ n)
      (bosonicModeFactor k q) := by
  have hk0 : k ≠ 0 := by omega
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0 hq1 hk0
  have hinj : Function.Injective (fun r : ℕ => r * k) := mul_left_injective₀ hk0
  have hsupp : ∀ n ∉ Set.range (fun r : ℕ => r * k),
      ((PowerSeries.coeff n (bosonicModeSeries k) : ℕ) : ℝ) * q ^ n = 0 := by
    intro n hn
    have hndvd : ¬ k ∣ n := by
      rintro ⟨r, rfl⟩; exact hn ⟨r, mul_comm r k⟩
    simp only [bosonicModeSeries, PowerSeries.coeff_mk, ite_eq_right hndvd, Nat.cast_zero, zero_mul]
  rw [← hinj.hasSum_iff hsupp]
  unfold bosonicModeFactor
  refine (hasSum_geometric_of_lt_one hqk0 hqk1).congr_fun fun r => ?_
  dsimp only [Function.comp_apply]
  have hdvd : k ∣ r * k := dvd_mul_left k r
  simp only [bosonicModeSeries, PowerSeries.coeff_mk, ite_eq_left hdvd, Nat.cast_one, one_mul]
  rw [mul_comm, pow_mul]

private theorem bosonicTruncatedProduct_hasSum (m N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (bosonicTruncatedProduct m N) : ℕ) : ℝ) * q ^ n)
      (∏ k ∈ Finset.Icc 1 N, bosonicModeFactor k q ^ m) := by
  unfold bosonicTruncatedProduct
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.prod_empty]
    have h1 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    refine h1.congr_fun fun n => ?_
    rw [PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have hk := powerSeries_pow_hasSum hq0
      (bosonicModeSeries_hasSum_real (N + 1) (by omega) q hq0 hq1) m
    exact powerSeries_mul_hasSum hq0 hk ih

private theorem hasSum_pos_inv_sq :
    HasSum (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  rw [Finset.sum_range_one] at h
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    sub_zero] at h
  refine h.congr_fun fun j => ?_
  push_cast
  rfl

private theorem prod_bosonicModeFactor_le_exp (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, bosonicModeFactor k (Real.exp (-β)) ≤
      Real.exp (Real.pi ^ 2 / (6 * β)) := by
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      HasSum (fun j : ℕ =>
        (Real.exp (-β) ^ k) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        (Real.log (bosonicModeFactor k (Real.exp (-β)))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hq0 : 0 < Real.exp (-β) ^ k := pow_pos (Real.exp_pos _) k
    have hq1 : Real.exp (-β) ^ k < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
    have habs : |Real.exp (-β) ^ k| < 1 := by rwa [abs_of_pos hq0]
    have hlog : Real.log (bosonicModeFactor k (Real.exp (-β))) =
        -Real.log (1 - Real.exp (-β) ^ k) := by
      unfold bosonicModeFactor
      exact Real.log_inv _
    rw [hlog]
    refine (Real.hasSum_pow_div_log_of_abs_lt_one habs).congr_fun fun j => ?_
    push_cast
    rfl
  have hsum_all := hasSum_sum hterm
  have hdom : HasSum (fun j : ℕ => (1 / β) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2))
      (Real.pi ^ 2 / (6 * β)) := by
    have h := hasSum_pos_inv_sq.mul_left (1 / β)
    have hval : 1 / β * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / (6 * β) := by ring
    rwa [hval] at h
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, Real.log (bosonicModeFactor k (Real.exp (-β))) ≤
      Real.pi ^ 2 / (6 * β) := by
    refine hasSum_le (fun j => ?_) hsum_all hdom
    have hc : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy : 0 < ((j + 1 : ℕ) : ℝ) * β := mul_pos hc hβ
    have hrew : ∑ k ∈ Finset.Icc 1 n, (Real.exp (-β) ^ k) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) =
        (1 / ((j + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(((j + 1 : ℕ) : ℝ) * β))) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_div, inv_mul_eq_div]
      congr 1
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hrew]
    have hbound := sum_exp_neg_le_inv (((j + 1 : ℕ) : ℝ) * β) hy n
    have hle : ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(((j + 1 : ℕ) : ℝ) * β))) ^ k ≤
        1 / (((j + 1 : ℕ) : ℝ) * β) := by
      rw [le_div_iff₀ hy, mul_comm]
      exact hbound
    calc (1 / ((j + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(((j + 1 : ℕ) : ℝ) * β))) ^ k
        ≤ (1 / ((j + 1 : ℕ) : ℝ)) * (1 / (((j + 1 : ℕ) : ℝ) * β)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / β) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
          field_simp
  have hprod_eq : ∏ k ∈ Finset.Icc 1 n, bosonicModeFactor k (Real.exp (-β)) =
      Real.exp (∑ k ∈ Finset.Icc 1 n, Real.log (bosonicModeFactor k (Real.exp (-β)))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hqk1 : Real.exp (-β) ^ k < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
    have hmf_pos : 0 < bosonicModeFactor k (Real.exp (-β)) := by
      unfold bosonicModeFactor
      exact inv_pos.mpr (by linarith)
    exact (Real.exp_log hmf_pos).symm
  rw [hprod_eq]
  exact Real.exp_le_exp.mpr hsum_le

theorem negative_control_bosonic_only_upper_bound (Q n : ℕ) (hQ : 1 ≤ Q) (hn : 1 ≤ n) :
    (bosonicStateCount Q n : ℝ) ≤
      Real.exp (2 * Real.pi * Real.sqrt (2 * ((Q * n : ℕ) : ℝ) / 3)) ∧
    normalizedBosonicEntropy Q n ≤ 2 * Real.pi * Real.sqrt (2 * (Q : ℝ) / 3) ∧
    2 * Real.pi * Real.sqrt (2 * (Q : ℝ) / 3) < 2 * Real.pi * Real.sqrt (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set β : ℝ := Real.pi * Real.sqrt (2 * (Q : ℝ) / (3 * (n : ℝ)))
  have hβ : 0 < β := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  have hq0 : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hq1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hhas := bosonicTruncatedProduct_hasSum (4 * Q) n (Real.exp (-β)) hq0 hq1
  have hterm_le : (bosonicStateCount Q n : ℝ) * (Real.exp (-β)) ^ n ≤
      ∏ k ∈ Finset.Icc 1 n, bosonicModeFactor k (Real.exp (-β)) ^ (4 * Q) := by
    unfold bosonicStateCount
    have h1 := hhas.summable.le_tsum n
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 j))
    rwa [hhas.tsum_eq] at h1
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 n, bosonicModeFactor k (Real.exp (-β)) := by
    refine Finset.prod_nonneg fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hqk1 : Real.exp (-β) ^ k < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    unfold bosonicModeFactor
    exact (inv_pos.mpr (by linarith)).le
  have hprod_le : ∏ k ∈ Finset.Icc 1 n, bosonicModeFactor k (Real.exp (-β)) ^ (4 * Q) ≤
      Real.exp (((4 * Q : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * β))) := by
    rw [Finset.prod_pow, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hprod_nn (prod_bosonicModeFactor_le_exp β hβ n) (4 * Q)
  have hbound : (bosonicStateCount Q n : ℝ) ≤
      Real.exp (((4 * Q : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * β)) + β * (n : ℝ)) := by
    have hcombined : (bosonicStateCount Q n : ℝ) * Real.exp (-(β * (n : ℝ))) ≤
        Real.exp (((4 * Q : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * β))) := by
      have hpow : (Real.exp (-β)) ^ n = Real.exp (-(β * (n : ℝ))) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [← hpow]
      exact le_trans hterm_le hprod_le
    calc (bosonicStateCount Q n : ℝ)
        = ((bosonicStateCount Q n : ℝ) * Real.exp (-(β * (n : ℝ)))) *
            Real.exp (β * (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (((4 * Q : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * β))) * Real.exp (β * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcombined (Real.exp_pos _).le
      _ = Real.exp (((4 * Q : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * β)) + β * (n : ℝ)) :=
          (Real.exp_add _ _).symm
  have harg : ((4 * Q : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * β)) + β * (n : ℝ) =
      2 * Real.pi * Real.sqrt (2 * ((Q * n : ℕ) : ℝ) / 3) := by
    have hβ_eq : β = Real.pi * Real.sqrt (2 * (Q : ℝ) / 3) / Real.sqrt (n : ℝ) := by
      dsimp only [β]
      rw [show 2 * (Q : ℝ) / (3 * (n : ℝ)) = (2 * (Q : ℝ) / 3) / (n : ℝ) by ring,
        Real.sqrt_div (by positivity)]
      ring
    have hrhs_eq : Real.sqrt (2 * ((Q * n : ℕ) : ℝ) / 3) =
        Real.sqrt (2 * (Q : ℝ) / 3) * Real.sqrt (n : ℝ) := by
      rw [Nat.cast_mul, show 2 * ((Q : ℝ) * (n : ℝ)) / 3 = (2 * (Q : ℝ) / 3) * (n : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    rw [hβ_eq, hrhs_eq]
    have hsQ : Real.sqrt (2 * (Q : ℝ) / 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsqQ : Real.sqrt (2 * (Q : ℝ) / 3) ^ 2 = 2 * (Q : ℝ) / 3 := Real.sq_sqrt (by positivity)
    have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    push_cast
    field_simp
    nlinarith [hsqQ, hsqn, Real.sq_sqrt (show (0 : ℝ) ≤ (Q : ℝ) * 2 / 3 by positivity)]
  rw [harg] at hbound
  refine ⟨hbound, ?_, ?_⟩
  · unfold normalizedBosonicEntropy
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [div_le_iff₀ hsn_pos]
    have hlog_le : Real.log (bosonicStateCount Q n : ℝ) ≤
        2 * Real.pi * Real.sqrt (2 * ((Q * n : ℕ) : ℝ) / 3) := by
      by_cases hb0 : bosonicStateCount Q n = 0
      · rw [hb0, Nat.cast_zero, Real.log_zero]; positivity
      · have hb_pos : (0 : ℝ) < (bosonicStateCount Q n : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
        rw [← Real.log_exp (2 * Real.pi * Real.sqrt (2 * ((Q * n : ℕ) : ℝ) / 3))]
        exact Real.log_le_log hb_pos hbound
    have hrhs : 2 * Real.pi * Real.sqrt (2 * (Q : ℝ) / 3) * Real.sqrt (n : ℝ) =
        2 * Real.pi * Real.sqrt (2 * ((Q * n : ℕ) : ℝ) / 3) := by
      rw [Nat.cast_mul, show 2 * ((Q : ℝ) * (n : ℝ)) / 3 = (2 * (Q : ℝ) / 3) * (n : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
      ring
    linarith
  · refine mul_lt_mul_of_pos_left ?_ (mul_pos (by norm_num) Real.pi_pos)
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

assert_pure_kernel modeSeries
assert_pure_kernel truncatedProduct
assert_pure_kernel stateCount
assert_pure_kernel FiveDimExtremalMetricParams
assert_pure_kernel threeChargeMetric5D
assert_pure_kernel threeChargeSphereArea
assert_pure_kernel horizonArea
assert_pure_kernel modeSeries_mul_one_sub_X_pow
assert_pure_kernel truncatedProduct_mul_denom
assert_pure_kernel truncatedProduct_coeff_stabilizes
assert_pure_kernel stateCount_eq_coeff_truncatedProduct
assert_pure_kernel modeFactor_mul_one_sub
assert_pure_kernel modeSeries_hasSum_real
assert_pure_kernel truncatedProduct_hasSum
assert_pure_kernel coloredOverpartitionCount_le_exp
assert_pure_kernel stateCount_le_exp
assert_pure_kernel stateCount_generating_function
assert_pure_kernel coloredOverpartitionCount_pos
assert_pure_kernel stateCount_pos
assert_pure_kernel coloredOverpartitionCount_mono
assert_pure_kernel normalizedColoredEntropy_tendsto
assert_pure_kernel normalizedStateEntropy_tendsto
assert_pure_kernel stateCount_asymptotic_sandwich
assert_pure_kernel unitThreeSphereVolume_eq
assert_pure_kernel volume_ball_fin4_deriv_eq_unitThreeSphereVolume
assert_pure_kernel threeChargeS3VolumeElement_eq
assert_pure_kernel threeChargeSphereArea_eq
assert_pure_kernel threeChargeSphereArea_tendsto_horizonArea
assert_pure_kernel equalCharge_reduces_to_stromingerVafa_RN
assert_pure_kernel horizonArea_div_fourG5_eq_twoPi_sqrt
assert_pure_kernel stromingerVafa_RN_horizonArea_div_fourG5
assert_pure_kernel microstate_matches_5D_horizonArea_div_fourG5
assert_pure_kernel overpartition_small_values
assert_pure_kernel stateCount_Q1_small_values
assert_pure_kernel witness_threeCharge_parametric_family
assert_pure_kernel witness_threeCharge_concrete_point
assert_pure_kernel witness_stromingerVafa_RN_concrete_point
assert_pure_kernel negative_control_perturbed_D5_charge
assert_pure_kernel negative_control_perturbed_D5_asymptotic_mismatch
assert_pure_kernel bosonicModeSeries_mul_one_sub_X_pow
assert_pure_kernel negative_control_bosonic_only_upper_bound

assert_no_sorry modeSeries_mul_one_sub_X_pow
assert_no_sorry truncatedProduct_mul_denom
assert_no_sorry truncatedProduct_coeff_stabilizes
assert_no_sorry stateCount_eq_coeff_truncatedProduct
assert_no_sorry modeFactor_mul_one_sub
assert_no_sorry modeSeries_hasSum_real
assert_no_sorry truncatedProduct_hasSum
assert_no_sorry coloredOverpartitionCount_le_exp
assert_no_sorry stateCount_le_exp
assert_no_sorry stateCount_generating_function
assert_no_sorry coloredOverpartitionCount_pos
assert_no_sorry stateCount_pos
assert_no_sorry coloredOverpartitionCount_mono
assert_no_sorry normalizedColoredEntropy_tendsto
assert_no_sorry normalizedStateEntropy_tendsto
assert_no_sorry stateCount_asymptotic_sandwich
assert_no_sorry unitThreeSphereVolume_eq
assert_no_sorry volume_ball_fin4_deriv_eq_unitThreeSphereVolume
assert_no_sorry threeChargeS3VolumeElement_eq
assert_no_sorry threeChargeSphereArea_eq
assert_no_sorry threeChargeSphereArea_tendsto_horizonArea
assert_no_sorry equalCharge_reduces_to_stromingerVafa_RN
assert_no_sorry horizonArea_div_fourG5_eq_twoPi_sqrt
assert_no_sorry stromingerVafa_RN_horizonArea_div_fourG5
assert_no_sorry microstate_matches_5D_horizonArea_div_fourG5
assert_no_sorry overpartition_small_values
assert_no_sorry stateCount_Q1_small_values
assert_no_sorry witness_threeCharge_parametric_family
assert_no_sorry witness_threeCharge_concrete_point
assert_no_sorry witness_stromingerVafa_RN_concrete_point
assert_no_sorry negative_control_perturbed_D5_charge
assert_no_sorry negative_control_perturbed_D5_asymptotic_mismatch
assert_no_sorry bosonicModeSeries_mul_one_sub_X_pow
assert_no_sorry negative_control_bosonic_only_upper_bound

assert_statement_coupled stateCount_generating_function [stateCount, modeFactor]
assert_statement_coupled normalizedColoredEntropy_tendsto [normalizedColoredEntropy]
assert_statement_coupled normalizedStateEntropy_tendsto [normalizedStateEntropy]
assert_statement_coupled stateCount_asymptotic_sandwich [stateCount]
assert_statement_coupled threeChargeS3VolumeElement_eq [threeChargeS3VolumeElement]
assert_statement_coupled threeChargeSphereArea_eq [threeChargeSphereArea]
assert_statement_coupled threeChargeSphereArea_tendsto_horizonArea
  [threeChargeSphereArea, horizonArea]
assert_statement_coupled equalCharge_reduces_to_stromingerVafa_RN
  [threeChargeMetric5D, horizonArea]
assert_statement_coupled horizonArea_div_fourG5_eq_twoPi_sqrt
  [horizonArea, FiveDimExtremalMetricParams]
assert_statement_coupled stromingerVafa_RN_horizonArea_div_fourG5 [horizonArea]
assert_statement_coupled microstate_matches_5D_horizonArea_div_fourG5
  [entropyToBekensteinHawkingRatio, FiveDimExtremalMetricParams]
assert_statement_coupled negative_control_perturbed_D5_asymptotic_mismatch
  [entropyToBekensteinHawkingRatio, FiveDimExtremalMetricParams]
assert_statement_coupled negative_control_bosonic_only_upper_bound
  [bosonicStateCount, normalizedBosonicEntropy]

end PhysProof.QuantumGravity.Extremal5DBlackHoleCounting
