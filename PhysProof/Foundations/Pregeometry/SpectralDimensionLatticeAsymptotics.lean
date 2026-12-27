import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.DimensionalEmergence
import PhysProof.Foundations.Pregeometry.SpectralDimensionLatticeScaling
import PhysProof.Foundations.Pregeometry.SpectralDimensionLatticeWalk
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Util.AssertNoSorry

/-! Spectral dimension of a lattice walk — If every coordinate moves by ±1 at each step (not the nearest-neighbour walk), the return probability after 2t steps decays like (πt)^(-d/2) and the even-time spectral dimension tends to d. -/

open Filter Topology

namespace PhysProof.Pregeometry.LatticeWalk

noncomputable def centralRatio (t : ℕ) : ℝ := (t.centralBinom : ℝ) / 4 ^ t

theorem centralRatio_pos (t : ℕ) : 0 < centralRatio t := by
  have := t.centralBinom_pos
  unfold centralRatio
  positivity

theorem centralRatio_sq_mul (t : ℕ) :
    centralRatio t ^ 2 * (2 * t + 1) * Real.Wallis.W t = 1 := by
  have h : (t.centralBinom : ℝ) * ((t.factorial : ℝ) * t.factorial) = ((2 * t).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
    rw [show 2 * t - t = t by omega, mul_assoc] at this
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast this
  have hf : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  have hb : (t.centralBinom : ℝ) ≠ 0 := by exact_mod_cast t.centralBinom_ne_zero
  have ht : (2 * (t : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (2 : ℝ) ^ (4 * t) = (4 ^ t) ^ 2 := by
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  rw [Real.Wallis.W_eq_factorial_ratio, ← h, h4]
  unfold centralRatio
  field_simp

theorem tendsto_centralRatio_sq :
    Tendsto (fun t : ℕ => centralRatio t ^ 2 * (Real.pi * t)) atTop (𝓝 1) := by
  have h1 := (Stirling.tendsto_self_div_two_mul_self_add_one.const_mul Real.pi).div
    Real.Wallis.tendsto_W_nhds_pi_div_two Real.pi_div_two_pos.ne'
  have hc : Real.pi * (1 / 2) / (Real.pi / 2) = 1 := by
    have := Real.pi_ne_zero
    field_simp
  rw [hc] at h1
  refine h1.congr fun t => ?_
  have hW := (Real.Wallis.W_pos t).ne'
  have ht : (2 * (t : ℝ) + 1) ≠ 0 := by positivity
  have h := centralRatio_sq_mul t
  simp only [Pi.div_apply]
  rw [div_eq_iff hW]
  calc Real.pi * ((t : ℝ) / (2 * t + 1))
      = Real.pi * t / (2 * t + 1) * (centralRatio t ^ 2 * (2 * t + 1) * Real.Wallis.W t) := by
        rw [h]; ring
    _ = _ := by field_simp

theorem tendsto_centralRatio_mul_sqrt :
    Tendsto (fun t : ℕ => centralRatio t * √(Real.pi * t)) atTop (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp tendsto_centralRatio_sq
  rw [Real.sqrt_one] at h
  refine h.congr fun t => ?_
  rw [Function.comp_apply, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (centralRatio_pos t).le]

theorem tendsto_returnProbability_mul_rpow (d : ℕ) :
    Tendsto (fun t : ℕ => returnProbability d (2 * t) * (Real.pi * t) ^ ((d : ℝ) / 2)) atTop
      (𝓝 1) := by
  have h := tendsto_centralRatio_mul_sqrt.pow d
  rw [one_pow] at h
  refine h.congr fun t => ?_
  have hx : 0 ≤ Real.pi * t := by positivity
  rw [mul_pow, returnProbability_even, centralRatio, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hx]
  congr 2
  ring

theorem tendsto_logRatio (d : ℕ) :
    Tendsto (fun t : ℕ => -2 * Real.log (returnProbability d (2 * t)) / Real.log t) atTop
      (𝓝 d) := by
  have hpi : 0 < Real.pi ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos Real.pi_pos _
  refine LogRatio.tendsto_neg_two_mul_log_div_log hpi ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact_mod_cast ht
  · exact tendsto_abs_atTop_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  · have h := (tendsto_returnProbability_mul_rpow d).const_mul (Real.pi ^ (-((d : ℝ) / 2)))
    rw [mul_one] at h
    refine h.congr fun t => ?_
    rw [Real.mul_rpow Real.pi_pos.le (Nat.cast_nonneg t), Real.rpow_neg Real.pi_pos.le]
    have : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp

theorem spectralDimension_eq (d t : ℕ) :
    spectralDimension (fun s => returnProbability d (2 * s)) t =
      2 * t * (1 - ((2 * t + 1 : ℝ) / (2 * t + 2)) ^ d) := by
  have hP := (returnProbability_even_pos d t).ne'
  unfold spectralDimension
  rw [if_neg hP]
  simp only
  rw [returnProbability_even_succ, div_eq_iff hP]
  ring

theorem tendsto_step_ratio :
    Tendsto (fun t : ℕ => (2 * t + 1 : ℝ) / (2 * t + 2)) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℕ => 1 - 1 / 2 * (1 / ((t : ℝ) + 1))) atTop (𝓝 (1 - 1 / 2 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2)).const_sub 1
  rw [mul_zero, sub_zero] at h
  refine h.congr fun t => ?_
  have : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem tendsto_spectralDimension (d : ℕ) :
    Tendsto (spectralDimension fun s => returnProbability d (2 * s)) atTop (𝓝 d) := by
  have h1 : Tendsto (fun t : ℕ => (t : ℝ) / (t + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h2 : Tendsto (fun t : ℕ => ∑ i ∈ Finset.range d, ((2 * t + 1 : ℝ) / (2 * t + 2)) ^ i)
      atTop (𝓝 (∑ _i ∈ Finset.range d, (1 : ℝ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa using tendsto_step_ratio.pow i
  have h3 := h1.mul h2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul] at h3
  refine h3.congr fun t => ?_
  rw [spectralDimension_eq]
  have hg := geom_sum_mul ((2 * t + 1 : ℝ) / (2 * t + 2)) d
  have hr : (2 * t + 1 : ℝ) / (2 * t + 2) - 1 = -(1 / (2 * (t + 1))) := by
    have : (t : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (t : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hr] at hg
  rw [show (1 : ℝ) - ((2 * t + 1 : ℝ) / (2 * t + 2)) ^ d =
    -(((2 * t + 1 : ℝ) / (2 * t + 2)) ^ d - 1) by ring, ← hg]
  have : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem dimension_eq_of_returnProbability_eventuallyEq {d e : ℕ}
    (h : ∀ᶠ t in atTop, returnProbability d (2 * t) = returnProbability e (2 * t)) : d = e := by
  have h1 := tendsto_logRatio d
  have h2 : Tendsto (fun t : ℕ => -2 * Real.log (returnProbability d (2 * t)) / Real.log t)
      atTop (𝓝 e) := by
    refine (tendsto_logRatio e).congr' ?_
    filter_upwards [h] with t ht
    rw [ht]
  exact_mod_cast tendsto_nhds_unique h1 h2

assert_no_sorry tendsto_returnProbability_mul_rpow
assert_pure_kernel tendsto_returnProbability_mul_rpow
assert_no_sorry tendsto_logRatio
assert_pure_kernel tendsto_logRatio
assert_no_sorry spectralDimension_eq
assert_pure_kernel spectralDimension_eq
assert_no_sorry tendsto_spectralDimension
assert_pure_kernel tendsto_spectralDimension
assert_no_sorry dimension_eq_of_returnProbability_eventuallyEq
assert_pure_kernel dimension_eq_of_returnProbability_eventuallyEq

end PhysProof.Pregeometry.LatticeWalk
