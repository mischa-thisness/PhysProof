import PhysProof.Foundations.Pregeometry.FullThreeLayerOscillatingSum4D
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Full 3-Layer Sum vs 2D Orders — At |cos(2β/√6)|=1, 3-layer sums outweigh 2D/d-product counts & sums; off resonance, r^n or 2^{-cn²} (c<1/4) bounds do not decide it (c>1/4 drops < 2D count). Other layers, true rate & continuum open. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.FullThreeLayerVsTwoDimBound

open PhysProof.Pregeometry
open PhysProof.Pregeometry.ThreeLayer
open PhysProof.Pregeometry.ThreeLayerOscillatingSum4D
open PhysProof.Pregeometry.FullThreeLayerOscillatingSum4D

open Classical in
def productOrdersFinset (d n : ℕ) : Finset (PartialOrder (Fin n)) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder (Fin n) | ThreeLayer.EmbedsInProduct d P}).toFinset

open Classical in
def minkowskiTwoOrdersFinset (n : ℕ) : Finset (PartialOrder (Fin n)) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder (Fin n) | ThreeLayer.EmbedsInMinkowskiTwo P}).toFinset

def productOscillatingSum4D (d n maxK : ℕ) (β : ℝ) : ℂ :=
  ∑ P ∈ productOrdersFinset d n,
    Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))

def minkowskiTwoOscillatingSum4D (n maxK : ℕ) (β : ℝ) : ℂ :=
  ∑ P ∈ minkowskiTwoOrdersFinset n,
    Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))

def productCountToFullSumRatio (d n maxK : ℕ) (β : ℝ) : ℝ :=
  (ThreeLayer.productOrderCount d n : ℝ) / ‖fullThreeLayerOscillatingSum4D n maxK β‖

def minkowskiTwoCountToFullSumRatio (n maxK : ℕ) (β : ℝ) : ℝ :=
  (ThreeLayer.minkowskiTwoOrderCount n : ℝ) / ‖fullThreeLayerOscillatingSum4D n maxK β‖

def productOscillatingToFullSumRatio (d n maxK : ℕ) (β : ℝ) : ℝ :=
  ‖productOscillatingSum4D d n maxK β‖ / ‖fullThreeLayerOscillatingSum4D n maxK β‖

def minkowskiTwoOscillatingToFullSumRatio (n maxK : ℕ) (β : ℝ) : ℝ :=
  ‖minkowskiTwoOscillatingSum4D n maxK β‖ / ‖fullThreeLayerOscillatingSum4D n maxK β‖

def productCountToExpThreeLayerRatio (d n : ℕ) (r : ℝ) : ℝ :=
  (ThreeLayer.productOrderCount d n : ℝ) / (r ^ n * (ThreeLayer.threeLayerCount n : ℝ))

def minkowskiTwoCountToExpThreeLayerRatio (n : ℕ) (r : ℝ) : ℝ :=
  (ThreeLayer.minkowskiTwoOrderCount n : ℝ) / (r ^ n * (ThreeLayer.threeLayerCount n : ℝ))

def productCountToQuadExpThreeLayerRatio (d n : ℕ) (c : ℝ) : ℝ :=
  (ThreeLayer.productOrderCount d n : ℝ) /
    ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ))

def minkowskiTwoCountToQuadExpThreeLayerRatio (n : ℕ) (c : ℝ) : ℝ :=
  (ThreeLayer.minkowskiTwoOrderCount n : ℝ) /
    ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ))

def quadExpThreeLayerToMinkowskiTwoRatio (n : ℕ) (c : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ)) /
    (ThreeLayer.minkowskiTwoOrderCount n : ℝ)

private theorem norm_exp_I_mul_beta_action {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (maxK : ℕ) (β : ℝ) :
    ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ = 1 := by
  have heq : Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ) =
      ((β * bdActionOfOrder P 4 maxK : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem exp_I_mul_beta_action_eq_one_of_abs_cos_eq_one {α : Type*} [Fintype α]
    [DecidableEq α] (P : PartialOrder α) (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ)) = 1 := by
  obtain ⟨k, hk⟩ := (abs_cos_half_bd4CouplingAngle_eq_one_iff β).mp hβ
  obtain ⟨M, hM⟩ := bdActionOfOrder_4d_eq_int_mul_bdCoeff4 P maxK
  rw [hM]
  have hreal : β * ((M : ℝ) * TwoLayerSuppression.bdCoeff4) =
      ((M * k : ℤ) : ℝ) * (2 * Real.pi) := by
    have h1 : β * ((M : ℝ) * TwoLayerSuppression.bdCoeff4) =
        (M : ℝ) * bd4CouplingAngle β := by
      unfold bd4CouplingAngle
      ring
    rw [h1, hk]
    push_cast
    ring
  have harg : Complex.I * (β : ℂ) * (((M : ℝ) * TwoLayerSuppression.bdCoeff4 : ℝ) : ℂ) =
      ((M * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      Complex.I * (β : ℂ) * (((M : ℝ) * TwoLayerSuppression.bdCoeff4 : ℝ) : ℂ)
        = ((β * ((M : ℝ) * TwoLayerSuppression.bdCoeff4) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
      _ = ((((M * k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hreal]
      _ = ((M * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I (M * k)

private theorem eventually_pow_le_two_pow_div_of_pos (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, n ^ d ≤ 2 ^ (n / m) := by
  have hq : Tendsto (fun n : ℕ => n / m) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (m * b)] with n hn
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hn)
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) (by norm_num)
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have h1 : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d / (2 : ℝ) ^ q < 1 / ((2 * m : ℕ) : ℝ) ^ d :=
    h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hq.eventually h1, eventually_ge_atTop m] with n hn hnm
  have h2 : n ≤ 2 * m * (n / m) := by
    have hmod : n % m < m := Nat.mod_lt n (by omega)
    have hdiv : 1 ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hnm)
    have hdm := Nat.div_add_mod n m
    nlinarith
  refine (Nat.pow_le_pow_left h2 d).trans ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  have h3 : (n / m) ^ d * (2 * m) ^ d < 1 * 2 ^ (n / m) := by exact_mod_cast hn
  rw [mul_pow, mul_comm ((2 * m) ^ d)]
  omega

private theorem sq_le_four_mul_sharp_prod (n : ℕ) :
    n ^ 2 ≤ 4 * (((n + 1) / 2) * ((n + 1 + 1) / 2)) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith

private theorem four_mul_sharp_exp_le (n : ℕ) :
    4 * (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) ≤ n ^ 2 + 6 * n + 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith

private theorem threeLayerCount_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < ThreeLayer.threeLayerCount n := by
  rw [← card_fullThreeLayerFinset]
  exact card_fullThreeLayerFinset_pos hn

private theorem two_pow_n_mul_rpow_le_six_sq_mul_threeLayerCount {n : ℕ} (hn : 23 ≤ n) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4) ≤
      6 * (n : ℝ) ^ 2 * (ThreeLayer.threeLayerCount n : ℝ) := by
  have hsqR : (n : ℝ) ^ 2 / 4 ≤ (((((n + 1) / 2) * ((n + 1 + 1) / 2) : ℕ)) : ℝ) := by
    have hsq : ((n ^ 2 : ℕ) : ℝ) ≤ ((4 * (((n + 1) / 2) * ((n + 1 + 1) / 2)) : ℕ) : ℝ) := by
      exact_mod_cast sq_le_four_mul_sharp_prod n
    push_cast at hsq ⊢
    linarith
  have hpow_le : (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4) ≤
      (2 : ℝ) ^ (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) := by
    rw [← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast (2 : ℝ) (n + ((n + 1) / 2) * ((n + 1 + 1) / 2))]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_add]
    linarith
  have htwoR : (2 : ℝ) ^ (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) ≤
      ((2 * (n + 1) * ((n + 1) / 2 + 1) : ℕ) : ℝ) * (ThreeLayer.threeLayerCount n : ℝ) := by
    exact_mod_cast (ThreeLayer.threeLayerCount_two_sided hn).2
  have hquad : ((2 * (n + 1) * ((n + 1) / 2 + 1) : ℕ) : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by
    have hnat : 2 * (n + 1) * ((n + 1) / 2 + 1) ≤ 6 * n ^ 2 := by
      have hh : (n + 1) / 2 + 1 ≤ n := by omega
      have h1 : n + 1 ≤ 2 * n := by omega
      nlinarith
    exact_mod_cast hnat
  exact hpow_le.trans (htwoR.trans (mul_le_mul_of_nonneg_right hquad (Nat.cast_nonneg _)))

theorem mem_productOrdersFinset {d n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ productOrdersFinset d n ↔ ThreeLayer.EmbedsInProduct d P := by
  unfold productOrdersFinset
  exact Set.Finite.mem_toFinset _

theorem card_productOrdersFinset (d n : ℕ) :
    (productOrdersFinset d n).card = ThreeLayer.productOrderCount d n := by
  have : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  unfold productOrdersFinset ThreeLayer.productOrderCount
  exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

theorem mem_minkowskiTwoOrdersFinset {n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ minkowskiTwoOrdersFinset n ↔ ThreeLayer.EmbedsInMinkowskiTwo P := by
  unfold minkowskiTwoOrdersFinset
  exact Set.Finite.mem_toFinset _

theorem card_minkowskiTwoOrdersFinset (n : ℕ) :
    (minkowskiTwoOrdersFinset n).card = ThreeLayer.minkowskiTwoOrderCount n := by
  have : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  unfold minkowskiTwoOrdersFinset ThreeLayer.minkowskiTwoOrderCount
  exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

theorem minkowskiTwoOrdersFinset_subset_productOrdersFinset (n : ℕ) :
    minkowskiTwoOrdersFinset n ⊆ productOrdersFinset 2 n := by
  intro P hP
  exact mem_productOrdersFinset.mpr
    (ThreeLayer.embedsInProduct_of_minkowskiTwo (mem_minkowskiTwoOrdersFinset.mp hP))

theorem minkowskiTwoOrderCount_pos (n : ℕ) :
    1 ≤ ThreeLayer.minkowskiTwoOrderCount n := by
  rw [← card_minkowskiTwoOrdersFinset]
  exact Finset.card_pos.mpr
    ⟨inferInstance, mem_minkowskiTwoOrdersFinset.mpr (ThreeLayer.finOrder_embedsInMinkowskiTwo n)⟩

theorem productOrderCount_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    1 ≤ ThreeLayer.productOrderCount d n := by
  rw [← card_productOrdersFinset]
  refine Finset.card_pos.mpr ⟨inferInstance, mem_productOrdersFinset.mpr ?_⟩
  refine ⟨fun x _ => (x : ℝ), fun x y => ?_⟩
  constructor
  · intro h _
    exact Nat.cast_le.mpr (Fin.le_def.mp h)
  · intro h
    exact Fin.le_def.mpr (Nat.cast_le.mp (h ⟨0, by omega⟩))

theorem norm_productOscillatingSum4D_le (d n maxK : ℕ) (β : ℝ) :
    ‖productOscillatingSum4D d n maxK β‖ ≤ (ThreeLayer.productOrderCount d n : ℝ) := by
  rw [← card_productOrdersFinset]
  unfold productOscillatingSum4D
  calc
    ‖∑ P ∈ productOrdersFinset d n,
        Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖
      ≤ ∑ P ∈ productOrdersFinset d n,
          ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ _P ∈ productOrdersFinset d n, (1 : ℝ) :=
        Finset.sum_congr rfl fun P _ => norm_exp_I_mul_beta_action P maxK β
    _ = ((productOrdersFinset d n).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem norm_minkowskiTwoOscillatingSum4D_le (n maxK : ℕ) (β : ℝ) :
    ‖minkowskiTwoOscillatingSum4D n maxK β‖ ≤ (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
  rw [← card_minkowskiTwoOrdersFinset]
  unfold minkowskiTwoOscillatingSum4D
  calc
    ‖∑ P ∈ minkowskiTwoOrdersFinset n,
        Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖
      ≤ ∑ P ∈ minkowskiTwoOrdersFinset n,
          ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ _P ∈ minkowskiTwoOrdersFinset n, (1 : ℝ) :=
        Finset.sum_congr rfl fun P _ => norm_exp_I_mul_beta_action P maxK β
    _ = ((minkowskiTwoOrdersFinset n).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem productOscillatingSum4D_eq_count_of_abs_cos_eq_one (d n maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    productOscillatingSum4D d n maxK β = (ThreeLayer.productOrderCount d n : ℂ) := by
  rw [← card_productOrdersFinset]
  unfold productOscillatingSum4D
  rw [Finset.sum_congr rfl fun P _ => exp_I_mul_beta_action_eq_one_of_abs_cos_eq_one P maxK hβ,
    Finset.sum_const, nsmul_eq_mul, mul_one]

theorem minkowskiTwoOscillatingSum4D_eq_count_of_abs_cos_eq_one (n maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    minkowskiTwoOscillatingSum4D n maxK β = (ThreeLayer.minkowskiTwoOrderCount n : ℂ) := by
  rw [← card_minkowskiTwoOrdersFinset]
  unfold minkowskiTwoOscillatingSum4D
  rw [Finset.sum_congr rfl fun P _ => exp_I_mul_beta_action_eq_one_of_abs_cos_eq_one P maxK hβ,
    Finset.sum_const, nsmul_eq_mul, mul_one]

theorem norm_fullThreeLayerOscillatingSum4D_eq_threeLayerCount_of_abs_cos_eq_one
    (n maxK : ℕ) {β : ℝ} (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    ‖fullThreeLayerOscillatingSum4D n maxK β‖ = (ThreeLayer.threeLayerCount n : ℝ) := by
  rw [fullThreeLayerOscillatingSum4D_eq_card_of_abs_cos_eq_one n maxK hβ,
    card_fullThreeLayerFinset, Complex.norm_natCast]

theorem norm_fullThreeLayerOscillatingSum4D_pos_of_abs_cos_eq_one
    {n : ℕ} (hn : 3 ≤ n) (maxK : ℕ) {β : ℝ} (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    0 < ‖fullThreeLayerOscillatingSum4D n maxK β‖ := by
  rw [norm_fullThreeLayerOscillatingSum4D_eq_threeLayerCount_of_abs_cos_eq_one n maxK hβ]
  exact Nat.cast_pos.mpr (threeLayerCount_pos hn)

theorem productCountToQuadExpThreeLayerRatio_tendsto_zero (d : ℕ) {c : ℝ}
    (hc : c < (1 : ℝ) / 4) :
    Tendsto (fun n : ℕ => productCountToQuadExpThreeLayerRatio d n c) atTop (𝓝 0) := by
  have hδ : 0 < (1 : ℝ) / 4 - c := by linarith
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / ((1 : ℝ) / 4 - c))
  have hm_posR : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm_gt
  have hm1 : 1 ≤ m := by
    have hm_pos : 0 < m := by exact_mod_cast hm_posR
    omega
  have hm_inv : 1 / (m : ℝ) ≤ (1 : ℝ) / 4 - c := by
    have h1 : 1 < ((1 : ℝ) / 4 - c) * (m : ℝ) := by
      have hmul := (div_lt_iff₀ hδ).mp hm_gt
      linarith
    exact (div_le_iff₀ hm_posR).mpr (by linarith)
  have hlim : Tendsto (fun n : ℕ => (6 : ℝ) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 (r := (2 : ℝ)) (by norm_num)).const_mul 6
  refine squeeze_zero'
    (Eventually.of_forall fun n => by unfold productCountToQuadExpThreeLayerRatio; positivity)
    ?_ hlim
  filter_upwards [eventually_pow_le_two_pow_div_of_pos d hm1, eventually_ge_atTop 23] with n hpow hn
  have hprod_nat : ThreeLayer.productOrderCount d n ≤ 2 ^ (n / m * n) := by
    rw [pow_mul]
    exact (ThreeLayer.productOrderCount_le d n).trans (Nat.pow_le_pow_left hpow n)
  have hexp_le : (((n / m * n : ℕ)) : ℝ) ≤ ((1 : ℝ) / 4 - c) * (n : ℝ) ^ 2 := by
    have hnat : n / m * n * m ≤ n ^ 2 := by
      calc
        n / m * n * m = (n / m * m) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n (Nat.div_mul_le_self n m)
        _ = n ^ 2 := by ring
    have hreal : (((n / m * n : ℕ)) : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    have hdiv : (((n / m * n : ℕ)) : ℝ) ≤ (n : ℝ) ^ 2 / (m : ℝ) :=
      (le_div_iff₀ hm_posR).mpr hreal
    have hstep : (n : ℝ) ^ 2 / (m : ℝ) = (1 / (m : ℝ)) * (n : ℝ) ^ 2 := by ring
    rw [hstep] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right hm_inv (sq_nonneg _))
  have hprod_rpow :
      (ThreeLayer.productOrderCount d n : ℝ) ≤ (2 : ℝ) ^ (((1 : ℝ) / 4 - c) * (n : ℝ) ^ 2) := by
    have hcast : (ThreeLayer.productOrderCount d n : ℝ) ≤ (2 : ℝ) ^ (n / m * n) := by
      exact_mod_cast hprod_nat
    rw [← Real.rpow_natCast (2 : ℝ) (n / m * n)] at hcast
    exact hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  have hrpow_pos : 0 < (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlow := mul_le_mul_of_nonneg_left
    (two_pow_n_mul_rpow_le_six_sq_mul_threeLayerCount hn) hrpow_pos.le
  have hlow' : (2 : ℝ) ^ n * (2 : ℝ) ^ (((1 : ℝ) / 4 - c) * (n : ℝ) ^ 2) ≤
      6 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ)) := by
    have hmerge : (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * ((2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4)) =
        (2 : ℝ) ^ n * (2 : ℝ) ^ (((1 : ℝ) / 4 - c) * (n : ℝ) ^ 2) := by
      have hexp : -(c * (n : ℝ) ^ 2) + (n : ℝ) ^ 2 / 4 = ((1 : ℝ) / 4 - c) * (n : ℝ) ^ 2 := by
        ring
      calc
        (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * ((2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4))
          = (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4)) := by
            ring
        _ = (2 : ℝ) ^ n * (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2) + (n : ℝ) ^ 2 / 4) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = (2 : ℝ) ^ n * (2 : ℝ) ^ (((1 : ℝ) / 4 - c) * (n : ℝ) ^ 2) := by rw [hexp]
    linarith [hlow, hmerge]
  have hcomb : (2 : ℝ) ^ n * (ThreeLayer.productOrderCount d n : ℝ) ≤
      6 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hprod_rpow (by positivity)).trans hlow'
  have hden_pos :
      0 < (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) :=
    mul_pos hrpow_pos (Nat.cast_pos.mpr (threeLayerCount_pos (by omega)))
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  unfold productCountToQuadExpThreeLayerRatio
  rw [mul_div_assoc', div_le_div_iff₀ hden_pos h2n_pos]
  linarith

theorem minkowskiTwoCountToQuadExpThreeLayerRatio_tendsto_zero {c : ℝ} (hc : c < (1 : ℝ) / 4) :
    Tendsto (fun n : ℕ => minkowskiTwoCountToQuadExpThreeLayerRatio n c) atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n => by unfold minkowskiTwoCountToQuadExpThreeLayerRatio; positivity)
    (fun n => ?_) (productCountToQuadExpThreeLayerRatio_tendsto_zero 2 hc)
  unfold minkowskiTwoCountToQuadExpThreeLayerRatio productCountToQuadExpThreeLayerRatio
  exact div_le_div_of_nonneg_right (by exact_mod_cast ThreeLayer.minkowskiTwoOrderCount_le n)
    (by positivity)

theorem productCountToExpThreeLayerRatio_tendsto_zero (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => productCountToExpThreeLayerRatio d n r) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun K : ℕ => ((1 : ℝ) / 2) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := (hhalf.eventually (ge_mem_nhds hr)).exists
  refine squeeze_zero'
    (Eventually.of_forall fun n => by
      unfold productCountToExpThreeLayerRatio
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hr.le n) (Nat.cast_nonneg _)))
    ?_ (productCountToQuadExpThreeLayerRatio_tendsto_zero d (c := (1 : ℝ) / 8) (by norm_num))
  filter_upwards [eventually_ge_atTop (max 3 (8 * K))] with n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn8K : 8 * K ≤ n := le_trans (le_max_right _ _) hn
  have hfac : (2 : ℝ) ^ (-((1 : ℝ) / 8 * (n : ℝ) ^ 2)) ≤ r ^ n := by
    have hKn : ((K * n : ℕ) : ℝ) ≤ (1 : ℝ) / 8 * (n : ℝ) ^ 2 := by
      have hnat : 8 * (K * n) ≤ n ^ 2 := by nlinarith
      have hreal : (8 : ℝ) * ((K * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    have hstep1 : (2 : ℝ) ^ (-((1 : ℝ) / 8 * (n : ℝ) ^ 2)) ≤
        (2 : ℝ) ^ (-(((K * n : ℕ)) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hstep2 : (2 : ℝ) ^ (-(((K * n : ℕ)) : ℝ)) = (((1 : ℝ) / 2) ^ K) ^ n := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
        ← one_div, ← one_div_pow, pow_mul]
    rw [hstep2] at hstep1
    exact hstep1.trans (pow_le_pow_left₀ (by positivity) hK n)
  have h3pos : (0 : ℝ) < (ThreeLayer.threeLayerCount n : ℝ) :=
    Nat.cast_pos.mpr (threeLayerCount_pos hn3)
  have hden_pos :
      0 < (2 : ℝ) ^ (-((1 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) h3pos
  unfold productCountToExpThreeLayerRatio productCountToQuadExpThreeLayerRatio
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos
    (mul_le_mul_of_nonneg_right hfac h3pos.le)

theorem minkowskiTwoCountToExpThreeLayerRatio_tendsto_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => minkowskiTwoCountToExpThreeLayerRatio n r) atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n => by
      unfold minkowskiTwoCountToExpThreeLayerRatio
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hr.le n) (Nat.cast_nonneg _)))
    (fun n => ?_) (productCountToExpThreeLayerRatio_tendsto_zero 2 hr)
  unfold minkowskiTwoCountToExpThreeLayerRatio productCountToExpThreeLayerRatio
  exact div_le_div_of_nonneg_right (by exact_mod_cast ThreeLayer.minkowskiTwoOrderCount_le n)
    (mul_nonneg (pow_nonneg hr.le n) (Nat.cast_nonneg _))

theorem minkowskiTwoOrderCount_div_thirtyNineFortieths_mul_threeLayerCount_tendsto_zero :
    Tendsto (fun n : ℕ => minkowskiTwoCountToExpThreeLayerRatio n ((39 : ℝ) / 40)) atTop (𝓝 0) :=
  minkowskiTwoCountToExpThreeLayerRatio_tendsto_zero (by norm_num)

theorem productCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one (d maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Tendsto (fun n : ℕ => productCountToFullSumRatio d n maxK β) atTop (𝓝 0) := by
  refine (productCountToExpThreeLayerRatio_tendsto_zero d (r := 1) (by norm_num)).congr fun n => ?_
  unfold productCountToExpThreeLayerRatio productCountToFullSumRatio
  rw [norm_fullThreeLayerOscillatingSum4D_eq_threeLayerCount_of_abs_cos_eq_one n maxK hβ,
    one_pow, one_mul]

theorem minkowskiTwoCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Tendsto (fun n : ℕ => minkowskiTwoCountToFullSumRatio n maxK β) atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n => by unfold minkowskiTwoCountToFullSumRatio; positivity)
    (fun n => ?_) (productCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one 2 maxK hβ)
  unfold minkowskiTwoCountToFullSumRatio productCountToFullSumRatio
  exact div_le_div_of_nonneg_right (by exact_mod_cast ThreeLayer.minkowskiTwoOrderCount_le n)
    (norm_nonneg _)

theorem productOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one (d maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Tendsto (fun n : ℕ => productOscillatingToFullSumRatio d n maxK β) atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n => by unfold productOscillatingToFullSumRatio; positivity)
    (fun n => ?_) (productCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one d maxK hβ)
  unfold productOscillatingToFullSumRatio productCountToFullSumRatio
  exact div_le_div_of_nonneg_right (norm_productOscillatingSum4D_le d n maxK β) (norm_nonneg _)

theorem minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Tendsto (fun n : ℕ => minkowskiTwoOscillatingToFullSumRatio n maxK β) atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n => by unfold minkowskiTwoOscillatingToFullSumRatio; positivity)
    (fun n => ?_) (minkowskiTwoCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one maxK hβ)
  unfold minkowskiTwoOscillatingToFullSumRatio minkowskiTwoCountToFullSumRatio
  exact div_le_div_of_nonneg_right (norm_minkowskiTwoOscillatingSum4D_le n maxK β) (norm_nonneg _)

theorem not_eventually_exp_mul_threeLayerCount_le_productOrderCount (d : ℕ) {r : ℝ} (hr : 0 < r)
    (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop,
      r ^ n * (ThreeLayer.threeLayerCount n : ℝ) ≤ C * (ThreeLayer.productOrderCount d n : ℝ) := by
  intro hdom
  have hlim : Tendsto (fun n : ℕ => C * productCountToExpThreeLayerRatio d n r) atTop (𝓝 0) := by
    simpa using (productCountToExpThreeLayerRatio_tendsto_zero d hr).const_mul C
  have hlt : ∀ᶠ n : ℕ in atTop, C * productCountToExpThreeLayerRatio d n r < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn3, hle, hlt1⟩ := ((eventually_ge_atTop 3).and (hdom.and hlt)).exists
  have hden : 0 < r ^ n * (ThreeLayer.threeLayerCount n : ℝ) :=
    mul_pos (pow_pos hr n) (Nat.cast_pos.mpr (threeLayerCount_pos hn3))
  have hge1 : 1 ≤ C * productCountToExpThreeLayerRatio d n r := by
    unfold productCountToExpThreeLayerRatio
    rw [← mul_div_assoc, le_div_iff₀ hden, one_mul]
    exact hle
  linarith

theorem not_eventually_exp_mul_threeLayerCount_le_minkowskiTwoOrderCount {r : ℝ} (hr : 0 < r)
    (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop,
      r ^ n * (ThreeLayer.threeLayerCount n : ℝ) ≤
        C * (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
  intro hdom
  have hlim : Tendsto (fun n : ℕ => C * minkowskiTwoCountToExpThreeLayerRatio n r) atTop (𝓝 0) := by
    simpa using (minkowskiTwoCountToExpThreeLayerRatio_tendsto_zero hr).const_mul C
  have hlt : ∀ᶠ n : ℕ in atTop, C * minkowskiTwoCountToExpThreeLayerRatio n r < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn3, hle, hlt1⟩ := ((eventually_ge_atTop 3).and (hdom.and hlt)).exists
  have hden : 0 < r ^ n * (ThreeLayer.threeLayerCount n : ℝ) :=
    mul_pos (pow_pos hr n) (Nat.cast_pos.mpr (threeLayerCount_pos hn3))
  have hge1 : 1 ≤ C * minkowskiTwoCountToExpThreeLayerRatio n r := by
    unfold minkowskiTwoCountToExpThreeLayerRatio
    rw [← mul_div_assoc, le_div_iff₀ hden, one_mul]
    exact hle
  linarith

theorem superexponential_necessary_against_productOrderCount {d : ℕ} {u : ℕ → ℝ} {C : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, 0 ≤ u n)
    (hdom : ∀ᶠ n : ℕ in atTop,
      u n * (ThreeLayer.threeLayerCount n : ℝ) ≤ C * (ThreeLayer.productOrderCount d n : ℝ))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => u n / r ^ n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => C * productCountToExpThreeLayerRatio d n r) atTop (𝓝 0) := by
    simpa using (productCountToExpThreeLayerRatio_tendsto_zero d hr).const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hu] with n hun
    exact div_nonneg hun (pow_nonneg hr.le n)
  · filter_upwards [hdom, eventually_ge_atTop 3] with n hle hn3
    have h3 : (0 : ℝ) < (ThreeLayer.threeLayerCount n : ℝ) :=
      Nat.cast_pos.mpr (threeLayerCount_pos hn3)
    have hrn : (0 : ℝ) < r ^ n := pow_pos hr n
    have hden : 0 < r ^ n * (ThreeLayer.threeLayerCount n : ℝ) := mul_pos hrn h3
    have hdiv := div_le_div_of_nonneg_right hle hden.le
    rw [mul_div_mul_right _ _ h3.ne'] at hdiv
    unfold productCountToExpThreeLayerRatio
    rwa [mul_div_assoc] at hdiv

theorem superexponential_necessary_against_minkowskiTwoOrderCount {u : ℕ → ℝ} {C : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, 0 ≤ u n)
    (hdom : ∀ᶠ n : ℕ in atTop,
      u n * (ThreeLayer.threeLayerCount n : ℝ) ≤ C * (ThreeLayer.minkowskiTwoOrderCount n : ℝ))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => u n / r ^ n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => C * minkowskiTwoCountToExpThreeLayerRatio n r) atTop (𝓝 0) := by
    simpa using (minkowskiTwoCountToExpThreeLayerRatio_tendsto_zero hr).const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hu] with n hun
    exact div_nonneg hun (pow_nonneg hr.le n)
  · filter_upwards [hdom, eventually_ge_atTop 3] with n hle hn3
    have h3 : (0 : ℝ) < (ThreeLayer.threeLayerCount n : ℝ) :=
      Nat.cast_pos.mpr (threeLayerCount_pos hn3)
    have hrn : (0 : ℝ) < r ^ n := pow_pos hr n
    have hden : 0 < r ^ n * (ThreeLayer.threeLayerCount n : ℝ) := mul_pos hrn h3
    have hdiv := div_le_div_of_nonneg_right hle hden.le
    rw [mul_div_mul_right _ _ h3.ne'] at hdiv
    unfold minkowskiTwoCountToExpThreeLayerRatio
    rwa [mul_div_assoc] at hdiv

theorem not_eventually_quadExp_mul_threeLayerCount_le_productOrderCount (d : ℕ) {c : ℝ}
    (hc : c < (1 : ℝ) / 4) (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        C * (ThreeLayer.productOrderCount d n : ℝ) := by
  intro hdom
  have hlim :
      Tendsto (fun n : ℕ => C * productCountToQuadExpThreeLayerRatio d n c) atTop (𝓝 0) := by
    simpa using (productCountToQuadExpThreeLayerRatio_tendsto_zero d hc).const_mul C
  have hlt : ∀ᶠ n : ℕ in atTop, C * productCountToQuadExpThreeLayerRatio d n c < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn3, hle, hlt1⟩ := ((eventually_ge_atTop 3).and (hdom.and hlt)).exists
  have hden : 0 < (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Nat.cast_pos.mpr (threeLayerCount_pos hn3))
  have hge1 : 1 ≤ C * productCountToQuadExpThreeLayerRatio d n c := by
    unfold productCountToQuadExpThreeLayerRatio
    rw [← mul_div_assoc, le_div_iff₀ hden, one_mul]
    exact hle
  linarith

theorem not_eventually_quadExp_mul_threeLayerCount_le_minkowskiTwoOrderCount {c : ℝ}
    (hc : c < (1 : ℝ) / 4) (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        C * (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
  intro hdom
  have hlim :
      Tendsto (fun n : ℕ => C * minkowskiTwoCountToQuadExpThreeLayerRatio n c) atTop (𝓝 0) := by
    simpa using (minkowskiTwoCountToQuadExpThreeLayerRatio_tendsto_zero hc).const_mul C
  have hlt : ∀ᶠ n : ℕ in atTop, C * minkowskiTwoCountToQuadExpThreeLayerRatio n c < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn3, hle, hlt1⟩ := ((eventually_ge_atTop 3).and (hdom.and hlt)).exists
  have hden : 0 < (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Nat.cast_pos.mpr (threeLayerCount_pos hn3))
  have hge1 : 1 ≤ C * minkowskiTwoCountToQuadExpThreeLayerRatio n c := by
    unfold minkowskiTwoCountToQuadExpThreeLayerRatio
    rw [← mul_div_assoc, le_div_iff₀ hden, one_mul]
    exact hle
  linarith

theorem quadExp_mul_threeLayerCount_tendsto_zero_of_quarter_lt {c : ℝ} (hc : (1 : ℝ) / 4 < c) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ))
      atTop (𝓝 0) := by
  have hδ : 0 < c - (1 : ℝ) / 4 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (c - (1 : ℝ) / 4))
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
  have h4le : 4 ≤ (c - (1 : ℝ) / 4) * (n : ℝ) := by
    have h1 : 4 < (c - (1 : ℝ) / 4) * (N : ℝ) := by
      have hmul := (div_lt_iff₀ hδ).mp hN
      linarith
    have h2 : (c - (1 : ℝ) / 4) * (N : ℝ) ≤ (c - (1 : ℝ) / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hNn hδ.le
    linarith
  have hup : (ThreeLayer.threeLayerCount n : ℝ) ≤
      (2 : ℝ) ^ (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) := by
    exact_mod_cast ThreeLayer.threeLayerCount_upper n
  have hexp_up : ((n + ((n + 1) / 2) * ((n + 1 + 1) / 2) : ℕ) : ℝ) ≤
      (n : ℝ) ^ 2 / 4 + 3 / 2 * (n : ℝ) + 1 / 4 := by
    have hnat : ((4 * (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) : ℕ) : ℝ) ≤
        ((n ^ 2 + 6 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast four_mul_sharp_exp_le n
    push_cast at hnat ⊢
    linarith
  have htot_exp : -(c * (n : ℝ) ^ 2) + ((n + ((n + 1) / 2) * ((n + 1 + 1) / 2) : ℕ) : ℝ) ≤
      -(n : ℝ) := by
    have h4n : 4 * (n : ℝ) ≤ (c - (1 : ℝ) / 4) * (n : ℝ) ^ 2 := by nlinarith
    linarith
  calc
    (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ)
      ≤ (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) *
          (2 : ℝ) ^ (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
    _ = (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2) +
          ((n + ((n + 1) / 2) * ((n + 1 + 1) / 2) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) htot_exp
    _ = ((1 : ℝ) / 2) ^ n := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
          ← one_div, ← one_div_pow]

theorem quadExpThreeLayerToMinkowskiTwoRatio_tendsto_zero_of_quarter_lt {c : ℝ}
    (hc : (1 : ℝ) / 4 < c) :
    Tendsto (fun n : ℕ => quadExpThreeLayerToMinkowskiTwoRatio n c) atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n => by unfold quadExpThreeLayerToMinkowskiTwoRatio; positivity)
    (fun n => ?_) (quadExp_mul_threeLayerCount_tendsto_zero_of_quarter_lt hc)
  unfold quadExpThreeLayerToMinkowskiTwoRatio
  have h1 : (1 : ℝ) ≤ (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
    exact_mod_cast minkowskiTwoOrderCount_pos n
  exact div_le_self (by positivity) h1

theorem witness_resonant_couplings_threeLayer_outweighs_minkowskiTwo :
    1 ≤ ThreeLayer.minkowskiTwoOrderCount 3 ∧
    ThreeLayer.threeLayerCount 3 = 6 ∧
    |Real.cos (bd4CouplingAngle 0 / 2)| = 1 ∧
    Real.pi * Real.sqrt 6 / 2 ≠ 0 ∧
    |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) / 2)| = 1 ∧
    (∀ n : ℕ, 3 ≤ n → 0 < ‖fullThreeLayerOscillatingSum4D n 3 (Real.pi * Real.sqrt 6 / 2)‖) ∧
    (∀ n : ℕ, 1 ≤ ‖minkowskiTwoOscillatingSum4D n 3 (Real.pi * Real.sqrt 6 / 2)‖) ∧
    Tendsto (fun n : ℕ => minkowskiTwoOscillatingToFullSumRatio n 3 0) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => minkowskiTwoOscillatingToFullSumRatio n 3 (Real.pi * Real.sqrt 6 / 2))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => productOscillatingToFullSumRatio 2 n 3 (Real.pi * Real.sqrt 6 / 2))
      atTop (𝓝 0) := by
  have hcos0 : |Real.cos (bd4CouplingAngle 0 / 2)| = 1 := by
    unfold bd4CouplingAngle
    rw [zero_mul, zero_div, Real.cos_zero, abs_one]
  have hw := witness_fullThreeLayer_oscillating_suppression_and_resonance
  have hβne : Real.pi * Real.sqrt 6 / 2 ≠ 0 := hw.2.2.2.2.2.2.2.1
  have hcos1 : |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) / 2)| = 1 :=
    hw.2.2.2.2.2.2.2.2.2.1
  refine ⟨minkowskiTwoOrderCount_pos 3, fullThreeLayerFinset_three_card.2, hcos0, hβne, hcos1,
    fun n hn => norm_fullThreeLayerOscillatingSum4D_pos_of_abs_cos_eq_one hn 3 hcos1,
    fun n => ?_,
    minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one 3 hcos0,
    minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one 3 hcos1,
    productOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one 2 3 hcos1⟩
  rw [minkowskiTwoOscillatingSum4D_eq_count_of_abs_cos_eq_one n 3 hcos1, Complex.norm_natCast]
  exact_mod_cast minkowskiTwoOrderCount_pos n

theorem witness_thirtyNineFortieths_and_quarter_threshold :
    Tendsto (fun n : ℕ => minkowskiTwoCountToExpThreeLayerRatio n ((39 : ℝ) / 40)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => productCountToExpThreeLayerRatio 2 n ((39 : ℝ) / 40)) atTop (𝓝 0) ∧
    (¬ ∀ᶠ n : ℕ in atTop,
      ((39 : ℝ) / 40) ^ n * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.minkowskiTwoOrderCount n : ℝ)) ∧
    Tendsto (fun n : ℕ => minkowskiTwoCountToQuadExpThreeLayerRatio n ((1 : ℝ) / 8)) atTop (𝓝 0) ∧
    (¬ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((1 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.minkowskiTwoOrderCount n : ℝ)) ∧
    (∀ n : ℕ, 0 < (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2))) ∧
    (∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.minkowskiTwoOrderCount n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.productOrderCount 2 n : ℝ)) ∧
    Tendsto (fun n : ℕ => quadExpThreeLayerToMinkowskiTwoRatio n ((3 : ℝ) / 8)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) / ((39 : ℝ) / 40) ^ n)
      atTop (𝓝 0) := by
  have hlt1 : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤ 1 :=
    (quadExp_mul_threeLayerCount_tendsto_zero_of_quarter_lt
      (c := (3 : ℝ) / 8) (by norm_num)).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hdom_m : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
    filter_upwards [hlt1] with n hn
    have h1 : (1 : ℝ) ≤ (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
      exact_mod_cast minkowskiTwoOrderCount_pos n
    linarith
  have hdom_p : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.productOrderCount 2 n : ℝ) := by
    filter_upwards [hlt1] with n hn
    have h1 : (1 : ℝ) ≤ (ThreeLayer.productOrderCount 2 n : ℝ) := by
      exact_mod_cast productOrderCount_pos (by norm_num : 1 ≤ 2) n
    linarith
  have hu_pos : ∀ n : ℕ, 0 < (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) :=
    fun n => Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨minkowskiTwoOrderCount_div_thirtyNineFortieths_mul_threeLayerCount_tendsto_zero,
    productCountToExpThreeLayerRatio_tendsto_zero 2 (by norm_num),
    not_eventually_exp_mul_threeLayerCount_le_minkowskiTwoOrderCount (by norm_num) 1,
    minkowskiTwoCountToQuadExpThreeLayerRatio_tendsto_zero (by norm_num),
    not_eventually_quadExp_mul_threeLayerCount_le_minkowskiTwoOrderCount (by norm_num) 1,
    hu_pos, hdom_m, hdom_p,
    quadExpThreeLayerToMinkowskiTwoRatio_tendsto_zero_of_quarter_lt (by norm_num),
    superexponential_necessary_against_minkowskiTwoOrderCount
      (Eventually.of_forall fun n => (hu_pos n).le) hdom_m (by norm_num)⟩

assert_no_sorry mem_productOrdersFinset
assert_no_sorry card_productOrdersFinset
assert_no_sorry mem_minkowskiTwoOrdersFinset
assert_no_sorry card_minkowskiTwoOrdersFinset
assert_no_sorry minkowskiTwoOrdersFinset_subset_productOrdersFinset
assert_no_sorry minkowskiTwoOrderCount_pos
assert_no_sorry productOrderCount_pos
assert_no_sorry norm_productOscillatingSum4D_le
assert_no_sorry norm_minkowskiTwoOscillatingSum4D_le
assert_no_sorry productOscillatingSum4D_eq_count_of_abs_cos_eq_one
assert_no_sorry minkowskiTwoOscillatingSum4D_eq_count_of_abs_cos_eq_one
assert_no_sorry norm_fullThreeLayerOscillatingSum4D_eq_threeLayerCount_of_abs_cos_eq_one
assert_no_sorry norm_fullThreeLayerOscillatingSum4D_pos_of_abs_cos_eq_one
assert_no_sorry productCountToQuadExpThreeLayerRatio_tendsto_zero
assert_no_sorry minkowskiTwoCountToQuadExpThreeLayerRatio_tendsto_zero
assert_no_sorry productCountToExpThreeLayerRatio_tendsto_zero
assert_no_sorry minkowskiTwoCountToExpThreeLayerRatio_tendsto_zero
assert_no_sorry minkowskiTwoOrderCount_div_thirtyNineFortieths_mul_threeLayerCount_tendsto_zero
assert_no_sorry productCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_no_sorry minkowskiTwoCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_no_sorry productOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_no_sorry minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_no_sorry not_eventually_exp_mul_threeLayerCount_le_productOrderCount
assert_no_sorry not_eventually_exp_mul_threeLayerCount_le_minkowskiTwoOrderCount
assert_no_sorry superexponential_necessary_against_productOrderCount
assert_no_sorry superexponential_necessary_against_minkowskiTwoOrderCount
assert_no_sorry not_eventually_quadExp_mul_threeLayerCount_le_productOrderCount
assert_no_sorry not_eventually_quadExp_mul_threeLayerCount_le_minkowskiTwoOrderCount
assert_no_sorry quadExp_mul_threeLayerCount_tendsto_zero_of_quarter_lt
assert_no_sorry quadExpThreeLayerToMinkowskiTwoRatio_tendsto_zero_of_quarter_lt
assert_no_sorry witness_resonant_couplings_threeLayer_outweighs_minkowskiTwo
assert_no_sorry witness_thirtyNineFortieths_and_quarter_threshold

assert_pure_kernel productOrdersFinset
assert_pure_kernel minkowskiTwoOrdersFinset
assert_pure_kernel productOscillatingSum4D
assert_pure_kernel minkowskiTwoOscillatingSum4D
assert_pure_kernel productCountToFullSumRatio
assert_pure_kernel minkowskiTwoCountToFullSumRatio
assert_pure_kernel productOscillatingToFullSumRatio
assert_pure_kernel minkowskiTwoOscillatingToFullSumRatio
assert_pure_kernel productCountToExpThreeLayerRatio
assert_pure_kernel minkowskiTwoCountToExpThreeLayerRatio
assert_pure_kernel productCountToQuadExpThreeLayerRatio
assert_pure_kernel minkowskiTwoCountToQuadExpThreeLayerRatio
assert_pure_kernel quadExpThreeLayerToMinkowskiTwoRatio
assert_pure_kernel mem_productOrdersFinset
assert_pure_kernel card_productOrdersFinset
assert_pure_kernel mem_minkowskiTwoOrdersFinset
assert_pure_kernel card_minkowskiTwoOrdersFinset
assert_pure_kernel minkowskiTwoOrdersFinset_subset_productOrdersFinset
assert_pure_kernel minkowskiTwoOrderCount_pos
assert_pure_kernel productOrderCount_pos
assert_pure_kernel norm_productOscillatingSum4D_le
assert_pure_kernel norm_minkowskiTwoOscillatingSum4D_le
assert_pure_kernel productOscillatingSum4D_eq_count_of_abs_cos_eq_one
assert_pure_kernel minkowskiTwoOscillatingSum4D_eq_count_of_abs_cos_eq_one
assert_pure_kernel norm_fullThreeLayerOscillatingSum4D_eq_threeLayerCount_of_abs_cos_eq_one
assert_pure_kernel norm_fullThreeLayerOscillatingSum4D_pos_of_abs_cos_eq_one
assert_pure_kernel productCountToQuadExpThreeLayerRatio_tendsto_zero
assert_pure_kernel minkowskiTwoCountToQuadExpThreeLayerRatio_tendsto_zero
assert_pure_kernel productCountToExpThreeLayerRatio_tendsto_zero
assert_pure_kernel minkowskiTwoCountToExpThreeLayerRatio_tendsto_zero
assert_pure_kernel minkowskiTwoOrderCount_div_thirtyNineFortieths_mul_threeLayerCount_tendsto_zero
assert_pure_kernel productCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_pure_kernel minkowskiTwoCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_pure_kernel productOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_pure_kernel minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
assert_pure_kernel not_eventually_exp_mul_threeLayerCount_le_productOrderCount
assert_pure_kernel not_eventually_exp_mul_threeLayerCount_le_minkowskiTwoOrderCount
assert_pure_kernel superexponential_necessary_against_productOrderCount
assert_pure_kernel superexponential_necessary_against_minkowskiTwoOrderCount
assert_pure_kernel not_eventually_quadExp_mul_threeLayerCount_le_productOrderCount
assert_pure_kernel not_eventually_quadExp_mul_threeLayerCount_le_minkowskiTwoOrderCount
assert_pure_kernel quadExp_mul_threeLayerCount_tendsto_zero_of_quarter_lt
assert_pure_kernel quadExpThreeLayerToMinkowskiTwoRatio_tendsto_zero_of_quarter_lt
assert_pure_kernel witness_resonant_couplings_threeLayer_outweighs_minkowskiTwo
assert_pure_kernel witness_thirtyNineFortieths_and_quarter_threshold

assert_statement_coupled mem_productOrdersFinset
  [productOrdersFinset, ThreeLayer.EmbedsInProduct]
assert_statement_coupled card_productOrdersFinset
  [productOrdersFinset, ThreeLayer.productOrderCount]
assert_statement_coupled mem_minkowskiTwoOrdersFinset
  [minkowskiTwoOrdersFinset, ThreeLayer.EmbedsInMinkowskiTwo]
assert_statement_coupled card_minkowskiTwoOrdersFinset
  [minkowskiTwoOrdersFinset, ThreeLayer.minkowskiTwoOrderCount]
assert_statement_coupled minkowskiTwoOrdersFinset_subset_productOrdersFinset
  [minkowskiTwoOrdersFinset, productOrdersFinset]
assert_statement_coupled minkowskiTwoOrderCount_pos
  [ThreeLayer.minkowskiTwoOrderCount]
assert_statement_coupled productOrderCount_pos
  [ThreeLayer.productOrderCount]
assert_statement_coupled norm_productOscillatingSum4D_le
  [productOscillatingSum4D, ThreeLayer.productOrderCount]
assert_statement_coupled norm_minkowskiTwoOscillatingSum4D_le
  [minkowskiTwoOscillatingSum4D, ThreeLayer.minkowskiTwoOrderCount]
assert_statement_coupled productOscillatingSum4D_eq_count_of_abs_cos_eq_one
  [productOscillatingSum4D, ThreeLayer.productOrderCount, bd4CouplingAngle]
assert_statement_coupled minkowskiTwoOscillatingSum4D_eq_count_of_abs_cos_eq_one
  [minkowskiTwoOscillatingSum4D, ThreeLayer.minkowskiTwoOrderCount, bd4CouplingAngle]
assert_statement_coupled norm_fullThreeLayerOscillatingSum4D_eq_threeLayerCount_of_abs_cos_eq_one
  [fullThreeLayerOscillatingSum4D, ThreeLayer.threeLayerCount, bd4CouplingAngle]
assert_statement_coupled norm_fullThreeLayerOscillatingSum4D_pos_of_abs_cos_eq_one
  [fullThreeLayerOscillatingSum4D, bd4CouplingAngle]
assert_statement_coupled productCountToQuadExpThreeLayerRatio_tendsto_zero
  [productCountToQuadExpThreeLayerRatio]
assert_statement_coupled minkowskiTwoCountToQuadExpThreeLayerRatio_tendsto_zero
  [minkowskiTwoCountToQuadExpThreeLayerRatio]
assert_statement_coupled productCountToExpThreeLayerRatio_tendsto_zero
  [productCountToExpThreeLayerRatio]
assert_statement_coupled minkowskiTwoCountToExpThreeLayerRatio_tendsto_zero
  [minkowskiTwoCountToExpThreeLayerRatio]
assert_statement_coupled
  minkowskiTwoOrderCount_div_thirtyNineFortieths_mul_threeLayerCount_tendsto_zero
  [minkowskiTwoCountToExpThreeLayerRatio]
assert_statement_coupled productCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
  [productCountToFullSumRatio, bd4CouplingAngle]
assert_statement_coupled minkowskiTwoCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
  [minkowskiTwoCountToFullSumRatio, bd4CouplingAngle]
assert_statement_coupled productOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
  [productOscillatingToFullSumRatio, bd4CouplingAngle]
assert_statement_coupled minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one
  [minkowskiTwoOscillatingToFullSumRatio, bd4CouplingAngle]
assert_statement_coupled not_eventually_exp_mul_threeLayerCount_le_productOrderCount
  [ThreeLayer.threeLayerCount, ThreeLayer.productOrderCount]
assert_statement_coupled not_eventually_exp_mul_threeLayerCount_le_minkowskiTwoOrderCount
  [ThreeLayer.threeLayerCount, ThreeLayer.minkowskiTwoOrderCount]
assert_statement_coupled superexponential_necessary_against_productOrderCount
  [ThreeLayer.threeLayerCount, ThreeLayer.productOrderCount]
assert_statement_coupled superexponential_necessary_against_minkowskiTwoOrderCount
  [ThreeLayer.threeLayerCount, ThreeLayer.minkowskiTwoOrderCount]
assert_statement_coupled not_eventually_quadExp_mul_threeLayerCount_le_productOrderCount
  [ThreeLayer.threeLayerCount, ThreeLayer.productOrderCount]
assert_statement_coupled not_eventually_quadExp_mul_threeLayerCount_le_minkowskiTwoOrderCount
  [ThreeLayer.threeLayerCount, ThreeLayer.minkowskiTwoOrderCount]
assert_statement_coupled quadExp_mul_threeLayerCount_tendsto_zero_of_quarter_lt
  [ThreeLayer.threeLayerCount]
assert_statement_coupled quadExpThreeLayerToMinkowskiTwoRatio_tendsto_zero_of_quarter_lt
  [quadExpThreeLayerToMinkowskiTwoRatio]
assert_statement_coupled witness_resonant_couplings_threeLayer_outweighs_minkowskiTwo
  [ThreeLayer.minkowskiTwoOrderCount, ThreeLayer.threeLayerCount, bd4CouplingAngle,
   fullThreeLayerOscillatingSum4D, minkowskiTwoOscillatingSum4D,
   minkowskiTwoOscillatingToFullSumRatio, productOscillatingToFullSumRatio]
assert_statement_coupled witness_thirtyNineFortieths_and_quarter_threshold
  [minkowskiTwoCountToExpThreeLayerRatio, productCountToExpThreeLayerRatio,
   ThreeLayer.threeLayerCount, ThreeLayer.minkowskiTwoOrderCount, ThreeLayer.productOrderCount,
   minkowskiTwoCountToQuadExpThreeLayerRatio, quadExpThreeLayerToMinkowskiTwoRatio]

end PhysProof.Pregeometry.FullThreeLayerVsTwoDimBound
