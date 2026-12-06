import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import PhysProof.Util.AssertPureKernel

/-! BCS Gap Ratio Enclosure — Kernel-checked enclosure [3.52, 3.54] of the specified weak-coupling BCS formula 2*pi*e^{-gamma_E}. -/

set_option linter.style.longLine false

namespace PhysProof

noncomputable def bcsGapRatio : ℝ :=
  2 * Real.pi * Real.exp (-Real.eulerMascheroniConstant)

theorem bcsGapRatio_mul_exp_eulerMascheroni :
    bcsGapRatio * Real.exp Real.eulerMascheroniConstant = 2 * Real.pi := by
  unfold bcsGapRatio
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem exp_eulerMascheroni_lower :
    (13 : ℝ) / 8 ≤ Real.exp Real.eulerMascheroniConstant := by
  have h1 : Real.exp (1 / 2) < Real.exp Real.eulerMascheroniConstant :=
    Real.exp_lt_exp.mpr Real.one_half_lt_eulerMascheroniConstant
  have h2 : (13 : ℝ) / 8 ≤ Real.exp (1 / 2) := by
    have hq := Real.quadratic_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num)
    nlinarith [hq]
  linarith

theorem exp_eulerMascheroni_upper :
    Real.exp Real.eulerMascheroniConstant < 2.7182818286 := by
  have h1 : Real.exp Real.eulerMascheroniConstant < Real.exp 1 :=
    Real.exp_lt_exp.mpr (by linarith [Real.eulerMascheroniConstant_lt_two_thirds])
  linarith [h1, Real.exp_one_lt_d9]

theorem exp_two_thirds_lt_two : Real.exp ((2 : ℝ) / 3) < 2 := by
  have hcube : Real.exp ((2 : ℝ) / 3) ^ 3 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hsq : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he2 : Real.exp (2 : ℝ) < 8 := by
    rw [hsq]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  by_contra h
  push Not at h
  have ha : (0 : ℝ) < Real.exp ((2 : ℝ) / 3) := Real.exp_pos _
  have hsq' : (4 : ℝ) ≤ Real.exp ((2 : ℝ) / 3) ^ 2 := by nlinarith [h]
  have hcube' : (8 : ℝ) ≤ Real.exp ((2 : ℝ) / 3) ^ 3 := by nlinarith [h, hsq']
  rw [hcube] at hcube'
  linarith

theorem exp_eulerMascheroni_upper_sharp :
    Real.exp Real.eulerMascheroniConstant < 2 := by
  have h1 : Real.exp Real.eulerMascheroniConstant < Real.exp ((2 : ℝ) / 3) :=
    Real.exp_lt_exp.mpr Real.eulerMascheroniConstant_lt_two_thirds
  linarith [exp_two_thirds_lt_two]

theorem bcsGapRatio_pos : 0 < bcsGapRatio := by
  unfold bcsGapRatio; positivity

theorem bcsGapRatio_mem_band :
    bcsGapRatio ∈ Set.Icc ((3 : ℝ)) ((252 : ℝ) / 65) := by
  have key := bcsGapRatio_mul_exp_eulerMascheroni
  have hElb := exp_eulerMascheroni_lower
  have hEub := exp_eulerMascheroni_upper_sharp
  have hEpos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hbpos := bcsGapRatio_pos
  have hπlb : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπub : Real.pi < 3.15 := Real.pi_lt_d2
  constructor
  ·
    nlinarith [key, mul_lt_mul_of_pos_left hEub hbpos, hπlb]
  ·
    nlinarith [key, mul_le_mul_of_nonneg_left hElb hbpos.le, hπub]

set_option maxRecDepth 4096 in
theorem bcs_harmonic_255_lower : (612043 : ℝ) / 100000 < (harmonic 255 : ℝ) := by
  norm_num [harmonic, Finset.sum_range_succ]

set_option maxRecDepth 4096 in
theorem bcs_harmonic_256_upper : (harmonic 256 : ℝ) < (612435 : ℝ) / 100000 := by
  norm_num [harmonic, Finset.sum_range_succ]

theorem bcs_eulerMascheroni_mem_interval :
    Real.eulerMascheroniConstant ∈ Set.Icc (5752 / 10000 : ℝ) (5792 / 10000) := by
  have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 255
  have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  have hlog : Real.log 256 = 8 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 8
    norm_num at h
    exact h
  norm_num only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', Nat.cast_ofNat,
    OfNat.ofNat_ne_zero, if_false] at hlo hhi
  rw [hlog] at hlo hhi
  constructor
  · linarith [bcs_harmonic_255_lower, Real.log_two_lt_d9]
  · linarith [bcs_harmonic_256_upper, Real.log_two_gt_d9]

theorem bcs_exp_eulerMascheroni_mem_interval :
    Real.exp Real.eulerMascheroniConstant ∈ Set.Icc (17774 / 10000 : ℝ) (17847 / 10000) := by
  have hlo := Real.sum_le_exp_of_nonneg (x := (5752 / 10000 : ℝ)) (by norm_num) 7
  have hhi := Real.exp_bound' (x := (5792 / 10000 : ℝ)) (by norm_num) (by norm_num)
    (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hlo hhi
  have hg := bcs_eulerMascheroni_mem_interval
  have hmonoLo := Real.exp_le_exp.mpr hg.1
  have hmonoHi := Real.exp_le_exp.mpr hg.2
  constructor <;> linarith

theorem bcsGapRatio_mem_precise_band :
    bcsGapRatio ∈ Set.Icc (352 / 100 : ℝ) (354 / 100) := by
  have hmul := bcsGapRatio_mul_exp_eulerMascheroni
  have he := bcs_exp_eulerMascheroni_mem_interval
  have hp := bcsGapRatio_pos
  constructor
  · nlinarith [Real.pi_gt_d6, mul_le_mul_of_nonneg_left he.2 hp.le]
  · nlinarith [Real.pi_lt_d6, mul_le_mul_of_nonneg_left he.1 hp.le]

assert_pure_kernel bcs_eulerMascheroni_mem_interval
assert_pure_kernel bcs_exp_eulerMascheroni_mem_interval
assert_pure_kernel bcsGapRatio_mem_precise_band

example : (352 / 100 : ℝ) ≤ 2 * Real.pi * Real.exp (-Real.eulerMascheroniConstant) :=
  bcsGapRatio_mem_precise_band.1

end PhysProof
