import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Benincasa-Dowker Coefficients in Four Dimensions — The general weights at dimension four are (1, -9, 16, -8) times 4/√6, vanish beyond the fourth layer, and give a kernel whose moments of order -1/2, 0 and 1/2 vanish. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Finset

noncomputable section

theorem gamma_ratio_four (j : ℕ) :
    Real.Gamma ((4 : ℝ) / 2 * ((j : ℝ) + 1) + 2) /
        (Real.Gamma ((4 : ℝ) / 2 + 2) * Real.Gamma ((j : ℝ) * ((4 : ℝ) / 2) + 1)) =
      (2 * (j : ℝ) + 1) * (2 * j + 2) * (2 * j + 3) / 6 := by
  have h1 : (4 : ℝ) / 2 * ((j : ℝ) + 1) + 2 = ((2 * j + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : (j : ℝ) * ((4 : ℝ) / 2) + 1 = ((2 * j : ℕ) : ℝ) + 1 := by push_cast; ring
  have h3 : (4 : ℝ) / 2 + 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
  rw [h1, h2, h3, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  have h4 : ((2 * j).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h5 : ((2 * j + 3).factorial : ℝ) =
      (2 * (j : ℝ) + 3) * ((2 * j + 2) * ((2 * j + 1) * ((2 * j).factorial : ℝ))) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h5, h6]
  field_simp

theorem glaserCoefficient_four_succ (n : ℕ) :
    glaserCoefficient 4 (n + 1) =
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) *
        ((2 * (j : ℝ) + 1) * (2 * j + 2) * (2 * j + 3) / 6) := by
  unfold glaserCoefficient
  rw [if_neg (Nat.succ_ne_zero n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := gamma_ratio_four j
  simp only [Nat.add_sub_cancel, Nat.cast_ofNat, show 4 % 2 = 0 from rfl, if_true]
  rw [h]

theorem glaserCoefficient_four_one : glaserCoefficient 4 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, glaserCoefficient_four_succ]
  norm_num [Finset.sum_range_succ]

theorem glaserCoefficient_four_two : glaserCoefficient 4 2 = -9 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, glaserCoefficient_four_succ]
  norm_num [Finset.sum_range_succ]

theorem glaserCoefficient_four_three : glaserCoefficient 4 3 = 16 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, glaserCoefficient_four_succ]
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem glaserCoefficient_four_four : glaserCoefficient 4 4 = -8 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, glaserCoefficient_four_succ]
  norm_num [Finset.sum_range_succ, Nat.choose]

def cubicWeight : ℕ → ℝ
  | 0 => 1
  | 1 => 11 / 3
  | 2 => 4
  | 3 => 4 / 3
  | _ => 0

theorem glaserCoefficient_four_eq_zero {i : ℕ} (hi : 5 ≤ i) : glaserCoefficient 4 i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = (m + 4) + 1 := ⟨i - 5, by omega⟩
  rw [glaserCoefficient_four_succ]
  have h := congrFun (fwdDiff_iter_sum_mul_pow_eq_zero (R := ℝ) (n := m + 4) cubicWeight) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  have hpoly : ∀ r : ℝ, ∑ k ∈ range (m + 4), cubicWeight k * r ^ k =
      (2 * r + 1) * (2 * r + 2) * (2 * r + 3) / 6 := by
    intro r
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [cubicWeight, zero_mul, Finset.sum_const_zero]
    ring
  simp only [hpoly, Pi.zero_apply] at h
  have hsign : ∀ j ∈ range (m + 4 + 1), (-1 : ℝ) ^ j * ((m + 4).choose j : ℝ) *
        ((2 * (j : ℝ) + 1) * (2 * j + 2) * (2 * j + 3) / 6) =
      (-1 : ℝ) ^ (m + 4) * (((-1 : ℤ) ^ (m + 4 - j) * ((m + 4).choose j : ℤ)) •
        ((2 * ((0 : ℝ) + j • (1 : ℝ)) + 1) * (2 * ((0 : ℝ) + j • (1 : ℝ)) + 2) *
          (2 * ((0 : ℝ) + j • (1 : ℝ)) + 3) / 6)) := by
    intro j hj
    have hj' : j ≤ m + 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hs : (-1 : ℝ) ^ (m + 4) * (-1 : ℝ) ^ (m + 4 - j) = (-1 : ℝ) ^ j := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hj'
      rw [hc, Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [zsmul_eq_mul, ← hs]
    push_cast
    simp only [nsmul_eq_mul, mul_one, zero_add]
    ring
  rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum, h, mul_zero]

theorem gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem causalDiamondVolumeCoeff_four : causalDiamondVolumeCoeff 4 = Real.pi / 6 := by
  unfold causalDiamondVolumeCoeff
  rw [if_neg (by norm_num)]
  have h1 : (((4 : ℕ) : ℝ) - 1) / 2 = 3 / 2 := by norm_num
  have h2 : (2 - ((4 : ℕ) : ℝ)) / 2 = -1 := by norm_num
  have h3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h4 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h1, h2, h3, gamma_three_halves, Real.rpow_neg_one]
  push_cast
  field_simp
  norm_num

theorem sqrt_coeff_four :
    (if causalDiamondVolumeCoeff 4 ≥ 0 then causalDiamondVolumeCoeff 4
      else -causalDiamondVolumeCoeff 4) ^ ((2 : ℝ) / ((4 : ℕ) : ℝ)) =
      Real.sqrt Real.pi / Real.sqrt 6 := by
  rw [causalDiamondVolumeCoeff_four, if_pos (by positivity),
    show (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_div Real.pi_pos.le]

theorem bdAlpha_four : bdAlpha 4 = -(4 / Real.sqrt 6) := by
  have h4 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [bdAlpha]
  rw [sqrt_coeff_four, show (((4 : ℕ) : ℝ) + 2) / ((4 : ℕ) : ℝ) = 3 / 2 by norm_num,
    gamma_three_halves, if_pos (by norm_num)]
  field_simp
  norm_num

theorem bdBeta_four : bdBeta 4 = 4 / Real.sqrt 6 := by
  have h4 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have g3 : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have g4 : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 2) = 6 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 2 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have g4' : Real.Gamma ((4 : ℕ) : ℝ) = 6 := by
    rw [show ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  simp only [bdBeta]
  rw [sqrt_coeff_four, if_pos (by norm_num), g3, g4, g4',
    show (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  field_simp
  norm_num

theorem bdElementCoefficient_four : bdElementCoefficient 4 = 4 / Real.sqrt 6 := by
  rw [bdElementCoefficient, if_neg (by norm_num), bdAlpha_four, neg_neg]

theorem bdCoefficient_four_values :
    bdCoefficient 4 0 = -(4 / Real.sqrt 6) ∧
      bdCoefficient 4 1 = 9 * (4 / Real.sqrt 6) ∧
      bdCoefficient 4 2 = -(16 * (4 / Real.sqrt 6)) ∧
      bdCoefficient 4 3 = 8 * (4 / Real.sqrt 6) ∧
      ∀ k, 4 ≤ k → bdCoefficient 4 k = 0 := by
  have h : ∀ k, bdCoefficient 4 k = -(4 / Real.sqrt 6 * glaserCoefficient 4 (k + 1)) := by
    intro k
    rw [bdCoefficient, if_neg (by norm_num), bdBeta_four]
  refine ⟨?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · rw [h, glaserCoefficient_four_one, mul_one]
  · rw [h, glaserCoefficient_four_two]; ring
  · rw [h, glaserCoefficient_four_three]; ring
  · rw [h, glaserCoefficient_four_four]; ring
  · rw [h, glaserCoefficient_four_eq_zero (by omega), mul_zero, neg_zero]

def layerPolynomial (ξ : ℝ) : ℝ := 1 - 9 * ξ + 8 * ξ ^ 2 - 4 / 3 * ξ ^ 3

def layerKernel (ξ : ℝ) : ℝ := layerPolynomial ξ * Real.exp (-ξ)

theorem layerKernel_eq_sum_bdCoefficient (ξ : ℝ) :
    4 / Real.sqrt 6 * layerKernel ξ =
      -∑ k ∈ range 4, bdCoefficient 4 k * (ξ ^ k / (k.factorial : ℝ) * Real.exp (-ξ)) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := bdCoefficient_four_values
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1, h2, h3]
  norm_num [Nat.factorial, layerKernel, layerPolynomial]
  ring

theorem integral_layerKernel_mul_rpow {s : ℝ} (hs : -1 < s) :
    ∫ ξ in Ioi (0 : ℝ), layerKernel ξ * ξ ^ s =
      -(s * (4 * s ^ 2 - 1) / 3) * Real.Gamma (s + 1) := by
  have hI : ∀ n : ℕ, IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s + n)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s + n) = Real.Gamma (s + n + 1) := by
    intro n
    have hp : 0 < s + n + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h1 := Real.GammaIntegral_convergent hp
    have h2 := Real.Gamma_eq_integral hp
    simp only [add_sub_cancel_right] at h1 h2
    exact ⟨h1, h2.symm⟩
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), layerKernel x * x ^ s =
      Real.exp (-x) * x ^ (s + (0 : ℕ)) - 9 * (Real.exp (-x) * x ^ (s + (1 : ℕ))) +
        8 * (Real.exp (-x) * x ^ (s + (2 : ℕ))) -
        4 / 3 * (Real.exp (-x) * x ^ (s + (3 : ℕ))) := by
    intro x hx
    simp only [Real.rpow_add_natCast (ne_of_gt hx), layerKernel, layerPolynomial]
    ring
  have i0 := (hI 0).1
  have i1 := (hI 1).1.const_mul 9
  have i2 := (hI 2).1.const_mul 8
  have i3 := (hI 3).1.const_mul (4 / 3)
  have i01 : Integrable (fun x : ℝ => Real.exp (-x) * x ^ (s + (0 : ℕ)) -
      9 * (Real.exp (-x) * x ^ (s + (1 : ℕ)))) (volume.restrict (Ioi 0)) := i0.sub i1
  have i012 : Integrable (fun x : ℝ => Real.exp (-x) * x ^ (s + (0 : ℕ)) -
      9 * (Real.exp (-x) * x ^ (s + (1 : ℕ))) + 8 * (Real.exp (-x) * x ^ (s + (2 : ℕ))))
      (volume.restrict (Ioi 0)) := i01.add i2
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub i012 i3,
    integral_add i01 i2, integral_sub i0 i1, integral_const_mul, integral_const_mul,
    integral_const_mul, (hI 0).2, (hI 1).2, (hI 2).2, (hI 3).2]
  have g1 : Real.Gamma (s + (1 : ℕ) + 1) = (s + 1) * Real.Gamma (s + 1) := by
    rw [Nat.cast_one, Real.Gamma_add_one (by linarith)]
  have g2 : Real.Gamma (s + (2 : ℕ) + 1) = (s + 2) * ((s + 1) * Real.Gamma (s + 1)) := by
    rw [show s + ((2 : ℕ) : ℝ) + 1 = (s + 1 + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]
    ring
  have g3 : Real.Gamma (s + (3 : ℕ) + 1) =
      (s + 3) * ((s + 2) * ((s + 1) * Real.Gamma (s + 1))) := by
    rw [show s + ((3 : ℕ) : ℝ) + 1 = (s + 1 + 1 + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one (by linarith)]
    ring
  rw [g1, g2, g3, Nat.cast_zero, add_zero]
  ring

theorem layerKernel_vanishing_moments :
    ∫ ξ in Ioi (0 : ℝ), layerKernel ξ * ξ ^ (-(1 / 2) : ℝ) = 0 ∧
      ∫ ξ in Ioi (0 : ℝ), layerKernel ξ * ξ ^ (0 : ℝ) = 0 ∧
      ∫ ξ in Ioi (0 : ℝ), layerKernel ξ * ξ ^ (1 / 2 : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [integral_layerKernel_mul_rpow (by norm_num)] <;> norm_num

theorem layerKernel_first_nonvanishing_moments :
    ∫ ξ in Ioi (0 : ℝ), layerKernel ξ * ξ ^ (1 : ℝ) = -1 ∧
      ∫ ξ in Ioi (0 : ℝ), layerKernel ξ * ξ ^ (3 / 2 : ℝ) = -(3 * Real.sqrt Real.pi) := by
  refine ⟨?_, ?_⟩
  · rw [integral_layerKernel_mul_rpow (by norm_num), Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one]
    norm_num
  · rw [integral_layerKernel_mul_rpow (by norm_num), Real.Gamma_add_one (by norm_num),
      gamma_three_halves]
    ring

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry glaserCoefficient_four_eq_zero
assert_pure_kernel glaserCoefficient_four_eq_zero
assert_no_sorry causalDiamondVolumeCoeff_four
assert_pure_kernel causalDiamondVolumeCoeff_four
assert_no_sorry bdCoefficient_four_values
assert_pure_kernel bdCoefficient_four_values
assert_no_sorry layerKernel_eq_sum_bdCoefficient
assert_pure_kernel layerKernel_eq_sum_bdCoefficient
assert_no_sorry layerKernel_vanishing_moments
assert_pure_kernel layerKernel_vanishing_moments
assert_no_sorry layerKernel_first_nonvanishing_moments
assert_pure_kernel layerKernel_first_nonvanishing_moments
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
