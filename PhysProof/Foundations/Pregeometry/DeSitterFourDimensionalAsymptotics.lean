import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalExpectation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Util.AssertNoSorry

/-! 4D de Sitter Benincasa–Dowker Asymptotics — 1D Laplace engine for one flat-sliced tip mean. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal ENNReal
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.DeSitterFourDimensional

def ds4PointST (dir : Space3) (s t : ℝ) : Event4 :=
  (-(1 + s / (1 - s) + t / (1 - t)), ((t / (1 - t) - s / (1 - s)) • dir))

def ds4VolP (p : ℝ) : ℝ := (4 * Real.pi / 3) * (-Real.log (1 - p) - p)

def deSitterVolScale (q : ℝ) : ℝ := Real.sqrt (2 * (-Real.log (1 - q) - q))

section AsymptoticEngine

private def kernelAntideriv0 (u : ℝ) : ℝ :=
  (u - 7 / 3 * u ^ 3 + 2 / 3 * u ^ 5) * Real.exp (-u ^ 2)

private def kernelAntideriv1 (u : ℝ) : ℝ :=
  (1 / 2 * u ^ 2 - 2 * u ^ 4 + 2 / 3 * u ^ 6) * Real.exp (-u ^ 2)

private def kernelAntideriv2 (u : ℝ) : ℝ :=
  (1 / 3 * u ^ 3 - 5 / 3 * u ^ 5 + 2 / 3 * u ^ 7) * Real.exp (-u ^ 2)

private def kernelLogAntideriv1 (u : ℝ) : ℝ :=
  kernelAntideriv1 u * Real.log u - (1 / 12 + 1 / 3 * u ^ 2 - 1 / 3 * u ^ 4) * Real.exp (-u ^ 2)

private def kernelLogAntideriv2 (u : ℝ) : ℝ :=
  kernelAntideriv2 u * Real.log u - (-(1 / 6) * u - 1 / 3 * u ^ 5) * Real.exp (-u ^ 2)

private theorem hasDerivAt_exp_neg_sq (u : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (-(2 * u) * Real.exp (-u ^ 2)) u := by
  have h : HasDerivAt (fun x : ℝ => -x ^ 2) _ u := (hasDerivAt_pow 2 u).neg
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) _ u := h.exp
  convert h2 using 1
  norm_num; ring

private theorem hasDerivAt_kernelAntideriv0 (u : ℝ) :
    HasDerivAt kernelAntideriv0 (layerKernel (u ^ 2)) u := by
  have hp : HasDerivAt (fun x : ℝ => x - 7 / 3 * x ^ 3 + 2 / 3 * x ^ 5) _ u :=
    ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).const_mul (7 / 3 : ℝ))).add
      ((hasDerivAt_pow 5 u).const_mul (2 / 3 : ℝ))
  have h : HasDerivAt kernelAntideriv0 _ u := hp.mul (hasDerivAt_exp_neg_sq u)
  convert h using 1
  simp only [layerKernel, layerPolynomial]
  norm_num; ring

private theorem hasDerivAt_kernelAntideriv1 (u : ℝ) :
    HasDerivAt kernelAntideriv1 (u * layerKernel (u ^ 2)) u := by
  have hp : HasDerivAt (fun x : ℝ => 1 / 2 * x ^ 2 - 2 * x ^ 4 + 2 / 3 * x ^ 6) _ u :=
    (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).sub
      ((hasDerivAt_pow 4 u).const_mul (2 : ℝ))).add
      ((hasDerivAt_pow 6 u).const_mul (2 / 3 : ℝ))
  have h : HasDerivAt kernelAntideriv1 _ u := hp.mul (hasDerivAt_exp_neg_sq u)
  convert h using 1
  simp only [layerKernel, layerPolynomial]
  norm_num; ring

private theorem hasDerivAt_kernelAntideriv2 (u : ℝ) :
    HasDerivAt kernelAntideriv2 (u ^ 2 * layerKernel (u ^ 2)) u := by
  have hp : HasDerivAt (fun x : ℝ => 1 / 3 * x ^ 3 - 5 / 3 * x ^ 5 + 2 / 3 * x ^ 7) _ u :=
    (((hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ)).sub
      ((hasDerivAt_pow 5 u).const_mul (5 / 3 : ℝ))).add
      ((hasDerivAt_pow 7 u).const_mul (2 / 3 : ℝ))
  have h : HasDerivAt kernelAntideriv2 _ u := hp.mul (hasDerivAt_exp_neg_sq u)
  convert h using 1
  simp only [layerKernel, layerPolynomial]
  norm_num; ring

private theorem hasDerivAt_kernelLogAntideriv1 {u : ℝ} (hu : 0 < u) :
    HasDerivAt kernelLogAntideriv1 (u * Real.log u * layerKernel (u ^ 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ => kernelAntideriv1 x * Real.log x) _ u :=
    (hasDerivAt_kernelAntideriv1 u).mul (Real.hasDerivAt_log hu.ne')
  have hp : HasDerivAt (fun x : ℝ => 1 / 12 + 1 / 3 * x ^ 2 - 1 / 3 * x ^ 4) _ u :=
    ((hasDerivAt_const u (1 / 12 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul (1 / 3 : ℝ))).sub
      ((hasDerivAt_pow 4 u).const_mul (1 / 3 : ℝ))
  have h : HasDerivAt kernelLogAntideriv1 _ u := h1.sub (hp.mul (hasDerivAt_exp_neg_sq u))
  convert h using 1
  simp only [kernelAntideriv1]
  norm_num
  field_simp [hu.ne']
  ring

private theorem hasDerivAt_kernelLogAntideriv2 {u : ℝ} (hu : 0 < u) :
    HasDerivAt kernelLogAntideriv2
      (u ^ 2 * Real.log u * layerKernel (u ^ 2) + 1 / 6 * Real.exp (-u ^ 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ => kernelAntideriv2 x * Real.log x) _ u :=
    (hasDerivAt_kernelAntideriv2 u).mul (Real.hasDerivAt_log hu.ne')
  have hp : HasDerivAt (fun x : ℝ => -(1 / 6) * x - 1 / 3 * x ^ 5) _ u :=
    ((hasDerivAt_id u).const_mul (-(1 / 6) : ℝ)).sub
      ((hasDerivAt_pow 5 u).const_mul (1 / 3 : ℝ))
  have h : HasDerivAt kernelLogAntideriv2 _ u := h1.sub (hp.mul (hasDerivAt_exp_neg_sq u))
  convert h using 1
  simp only [kernelAntideriv2]
  norm_num
  field_simp [hu.ne']
  ring

private theorem exp_half_sq_ge_sum (u : ℝ) :
    1 + u ^ 2 / 2 + u ^ 4 / 8 + u ^ 6 / 48 + u ^ 8 / 384 ≤ Real.exp (u ^ 2 / 2) := by
  have h := Real.sum_le_exp_of_nonneg (x := u ^ 2 / 2) (by positivity) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, pow_one] at h
  linarith [show (u ^ 2 / 2) ^ 2 / 2 = u ^ 4 / 8 by ring,
    show (u ^ 2 / 2) ^ 3 / 6 = u ^ 6 / 48 by ring,
    show (u ^ 2 / 2) ^ 4 / 24 = u ^ 8 / 384 by ring]

private theorem exp_neg_sq_split (u : ℝ) :
    Real.exp (-u ^ 2) = Real.exp (-u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem pow_mul_exp_neg_half_sq_le (u : ℝ) (k : ℕ) (hk : k ≤ 8) :
    |u| ^ k * Real.exp (-(u ^ 2 / 2)) ≤ 384 := by
  have he := exp_half_sq_ge_sum u
  have hpos : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
  have hmul : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : |u| ^ k ≤ 1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 := by
    have ha : 0 ≤ |u| := abs_nonneg u
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    by_cases hle : |u| ≤ 1
    · have hp : |u| ^ k ≤ 1 := pow_le_one₀ ha hle
      have s2 : 0 ≤ u ^ 2 := sq_nonneg u
      have s4 : 0 ≤ u ^ 4 := by positivity
      have s6 : 0 ≤ u ^ 6 := by positivity
      have s8 : 0 ≤ u ^ 8 := by positivity
      linarith
    · push Not at hle
      have hp : |u| ^ k ≤ |u| ^ 8 := pow_le_pow_right₀ hle.le hk
      have h8 : |u| ^ 8 = u ^ 8 := by
        calc |u| ^ 8 = (|u| ^ 2) ^ 4 := by ring
          _ = (u ^ 2) ^ 4 := by rw [hsq]
          _ = u ^ 8 := by ring
      have s2 : 0 ≤ u ^ 2 := sq_nonneg u
      have s4 : 0 ≤ u ^ 4 := by positivity
      have s6 : 0 ≤ u ^ 6 := by positivity
      linarith
  have h2 : 1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 ≤ 384 * Real.exp (u ^ 2 / 2) := by
    have s2 : 0 ≤ u ^ 2 := sq_nonneg u
    have s4 : 0 ≤ u ^ 4 := by positivity
    have s6 : 0 ≤ u ^ 6 := by positivity
    have s8 : 0 ≤ u ^ 8 := by positivity
    linarith
  calc |u| ^ k * Real.exp (-(u ^ 2 / 2))
      ≤ (384 * Real.exp (u ^ 2 / 2)) * Real.exp (-(u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hpos.le
    _ = 384 := by rw [mul_assoc, hmul, mul_one]

private theorem abs_layerKernel_sq_le (u : ℝ) :
    |layerKernel (u ^ 2)| ≤ 64 * Real.exp (-u ^ 2 / 2) := by
  have he := exp_half_sq_ge_sum u
  have hpos1 : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
  have hmul : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have s2 : 0 ≤ u ^ 2 := sq_nonneg u
  have s4 : 0 ≤ u ^ 4 := by positivity
  have s6 : 0 ≤ u ^ 6 := by positivity
  have s8 : 0 ≤ u ^ 8 := by positivity
  have hpoly : |layerPolynomial (u ^ 2)| ≤ 64 * Real.exp (u ^ 2 / 2) := by
    rw [layerPolynomial, abs_le]
    have e1 : (u ^ 2) ^ 2 = u ^ 4 := by ring
    have e2 : (u ^ 2) ^ 3 = u ^ 6 := by ring
    rw [e1, e2]
    constructor <;> linarith
  rw [layerKernel, abs_mul, abs_of_pos hpos1, exp_neg_sq_split u]
  calc |layerPolynomial (u ^ 2)| * (Real.exp (-u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)))
      = (|layerPolynomial (u ^ 2)| * Real.exp (-(u ^ 2 / 2))) * Real.exp (-u ^ 2 / 2) := by ring
    _ ≤ (64 * Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2))) * Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly hpos2.le) (Real.exp_pos _).le
    _ = 64 * Real.exp (-u ^ 2 / 2) := by
        calc (64 * Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2))) * Real.exp (-u ^ 2 / 2)
            = 64 * (Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2))) * Real.exp (-u ^ 2 / 2) := by
              ring
          _ = 64 * Real.exp (-u ^ 2 / 2) := by rw [hmul, mul_one]

private theorem abs_layerKernel_nonneg_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |layerKernel ξ| ≤ 64 * Real.exp (-ξ / 2) := by
  have h := abs_layerKernel_sq_le (Real.sqrt ξ)
  rwa [Real.sq_sqrt hξ] at h

private theorem abs_mul_log_le {u : ℝ} (hu : 0 < u) : |u * Real.log u| ≤ 1 + u ^ 2 := by
  rw [abs_mul, abs_of_pos hu]
  by_cases h1 : 1 ≤ u
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hl : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
    have hmul : u * Real.log u ≤ u * (u - 1) := mul_le_mul_of_nonneg_left hl hu.le
    linarith
  · push Not at h1
    rw [abs_of_nonpos (Real.log_nonpos hu.le h1.le)]
    have hl : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hl
    have hm := mul_le_mul_of_nonneg_left hl hu.le
    rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at hm
    have s2 : 0 ≤ u ^ 2 := sq_nonneg u
    linarith

private theorem abs_kernelAntideriv0_le (u : ℝ) :
    |kernelAntideriv0 u| ≤ 2000 * Real.exp (-u ^ 2 / 2) := by
  have h1 := pow_mul_exp_neg_half_sq_le u 1 (by omega)
  have h3 := pow_mul_exp_neg_half_sq_le u 3 (by omega)
  have h5 := pow_mul_exp_neg_half_sq_le u 5 (by omega)
  have hp : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
  have hp2 : 0 < Real.exp (-u ^ 2 / 2) := Real.exp_pos _
  rw [kernelAntideriv0, abs_mul, abs_of_pos (Real.exp_pos _), exp_neg_sq_split u]
  have hab : |u - 7 / 3 * u ^ 3 + 2 / 3 * u ^ 5| ≤ |u| + 7 / 3 * |u| ^ 3 + 2 / 3 * |u| ^ 5 := by
    have t1 := abs_add_le (u - 7 / 3 * u ^ 3) (2 / 3 * u ^ 5)
    have t2 := abs_sub u (7 / 3 * u ^ 3)
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 7 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3)] at t1 t2
    linarith
  calc _ = (|u - 7 / 3 * u ^ 3 + 2 / 3 * u ^ 5| * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) := by ring
    _ ≤ ((|u| + 7 / 3 * |u| ^ 3 + 2 / 3 * |u| ^ 5) * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hp.le) hp2.le
    _ ≤ 2000 * Real.exp (-u ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hp2.le
        simp only [pow_one] at h1
        linarith

private theorem abs_kernelAntideriv1_le (u : ℝ) :
    |kernelAntideriv1 u| ≤ 2000 * Real.exp (-u ^ 2 / 2) := by
  have h2 := pow_mul_exp_neg_half_sq_le u 2 (by omega)
  have h4 := pow_mul_exp_neg_half_sq_le u 4 (by omega)
  have h6 := pow_mul_exp_neg_half_sq_le u 6 (by omega)
  have hp : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
  have hp2 : 0 < Real.exp (-u ^ 2 / 2) := Real.exp_pos _
  rw [kernelAntideriv1, abs_mul, abs_of_pos (Real.exp_pos _), exp_neg_sq_split u]
  have hab : |1 / 2 * u ^ 2 - 2 * u ^ 4 + 2 / 3 * u ^ 6| ≤
      1 / 2 * |u| ^ 2 + 2 * |u| ^ 4 + 2 / 3 * |u| ^ 6 := by
    have t1 := abs_add_le (1 / 2 * u ^ 2 - 2 * u ^ 4) (2 / 3 * u ^ 6)
    have t2 := abs_sub (1 / 2 * u ^ 2) (2 * u ^ 4)
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3)] at t1 t2
    linarith
  calc _ = (|1 / 2 * u ^ 2 - 2 * u ^ 4 + 2 / 3 * u ^ 6| * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) := by ring
    _ ≤ ((1 / 2 * |u| ^ 2 + 2 * |u| ^ 4 + 2 / 3 * |u| ^ 6) * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hp.le) hp2.le
    _ ≤ 2000 * Real.exp (-u ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hp2.le
        linarith

private theorem abs_kernelAntideriv2_le (u : ℝ) :
    |kernelAntideriv2 u| ≤ 2000 * Real.exp (-u ^ 2 / 2) := by
  have h3 := pow_mul_exp_neg_half_sq_le u 3 (by omega)
  have h5 := pow_mul_exp_neg_half_sq_le u 5 (by omega)
  have h7 := pow_mul_exp_neg_half_sq_le u 7 (by omega)
  have hp : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
  have hp2 : 0 < Real.exp (-u ^ 2 / 2) := Real.exp_pos _
  rw [kernelAntideriv2, abs_mul, abs_of_pos (Real.exp_pos _), exp_neg_sq_split u]
  have hab : |1 / 3 * u ^ 3 - 5 / 3 * u ^ 5 + 2 / 3 * u ^ 7| ≤
      1 / 3 * |u| ^ 3 + 5 / 3 * |u| ^ 5 + 2 / 3 * |u| ^ 7 := by
    have t1 := abs_add_le (1 / 3 * u ^ 3 - 5 / 3 * u ^ 5) (2 / 3 * u ^ 7)
    have t2 := abs_sub (1 / 3 * u ^ 3) (5 / 3 * u ^ 5)
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 5 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3)] at t1 t2
    linarith
  calc _ = (|1 / 3 * u ^ 3 - 5 / 3 * u ^ 5 + 2 / 3 * u ^ 7| * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) := by ring
    _ ≤ ((1 / 3 * |u| ^ 3 + 5 / 3 * |u| ^ 5 + 2 / 3 * |u| ^ 7) * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hp.le) hp2.le
    _ ≤ 2000 * Real.exp (-u ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hp2.le
        linarith

private theorem abs_kernelLogAntideriv1_le {u : ℝ} (hu : 0 < u) :
    |kernelLogAntideriv1 u| ≤ 4000 * Real.exp (-u ^ 2 / 2) := by
  have hlog := abs_mul_log_le hu
  have h0 := pow_mul_exp_neg_half_sq_le u 0 (by omega)
  have h1 := pow_mul_exp_neg_half_sq_le u 1 (by omega)
  have h2 := pow_mul_exp_neg_half_sq_le u 2 (by omega)
  have h3 := pow_mul_exp_neg_half_sq_le u 3 (by omega)
  have h4 := pow_mul_exp_neg_half_sq_le u 4 (by omega)
  have h5 := pow_mul_exp_neg_half_sq_le u 5 (by omega)
  have h7 := pow_mul_exp_neg_half_sq_le u 7 (by omega)
  have hp : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
  have hp2 : 0 < Real.exp (-u ^ 2 / 2) := Real.exp_pos _
  have heq : kernelLogAntideriv1 u =
      ((1 / 2 * u - 2 * u ^ 3 + 2 / 3 * u ^ 5) * (u * Real.log u) -
        (1 / 12 + 1 / 3 * u ^ 2 - 1 / 3 * u ^ 4)) * Real.exp (-u ^ 2) := by
    simp only [kernelLogAntideriv1, kernelAntideriv1]
    ring
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _), exp_neg_sq_split u]
  have hab1 : |1 / 2 * u - 2 * u ^ 3 + 2 / 3 * u ^ 5| ≤
      1 / 2 * |u| + 2 * |u| ^ 3 + 2 / 3 * |u| ^ 5 := by
    have t1 := abs_add_le (1 / 2 * u - 2 * u ^ 3) (2 / 3 * u ^ 5)
    have t2 := abs_sub (1 / 2 * u) (2 * u ^ 3)
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3)] at t1 t2
    linarith
  have hab2 : |1 / 12 + 1 / 3 * u ^ 2 - 1 / 3 * u ^ 4| ≤
      1 / 12 + 1 / 3 * |u| ^ 2 + 1 / 3 * |u| ^ 4 := by
    have t1 := abs_sub (1 / 12 + 1 / 3 * u ^ 2) (1 / 3 * u ^ 4)
    have t2 := abs_add_le (1 / 12 : ℝ) (1 / 3 * u ^ 2)
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 12),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3)] at t1 t2
    linarith
  have hab : |(1 / 2 * u - 2 * u ^ 3 + 2 / 3 * u ^ 5) * (u * Real.log u) -
      (1 / 12 + 1 / 3 * u ^ 2 - 1 / 3 * u ^ 4)| ≤
      1 / 12 + 1 / 2 * |u| + 1 / 3 * |u| ^ 2 + 5 / 2 * |u| ^ 3 +
        1 / 3 * |u| ^ 4 + 8 / 3 * |u| ^ 5 + 2 / 3 * |u| ^ 7 := by
    have t0 := abs_sub ((1 / 2 * u - 2 * u ^ 3 + 2 / 3 * u ^ 5) * (u * Real.log u))
      (1 / 12 + 1 / 3 * u ^ 2 - 1 / 3 * u ^ 4)
    rw [abs_mul] at t0
    have hprod : |1 / 2 * u - 2 * u ^ 3 + 2 / 3 * u ^ 5| * |u * Real.log u| ≤
        (1 / 2 * |u| + 2 * |u| ^ 3 + 2 / 3 * |u| ^ 5) * (1 + |u| ^ 2) := by
      have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      rw [hsq] at hlog
      exact mul_le_mul hab1 hlog (abs_nonneg _) (by positivity)
    linarith [show (1 / 2 * |u| + 2 * |u| ^ 3 + 2 / 3 * |u| ^ 5) * (1 + |u| ^ 2) =
      1 / 2 * |u| + 5 / 2 * |u| ^ 3 + 8 / 3 * |u| ^ 5 + 2 / 3 * |u| ^ 7 by ring]
  calc _ = (|(1 / 2 * u - 2 * u ^ 3 + 2 / 3 * u ^ 5) * (u * Real.log u) -
          (1 / 12 + 1 / 3 * u ^ 2 - 1 / 3 * u ^ 4)| * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) := by ring
    _ ≤ ((1 / 12 + 1 / 2 * |u| + 1 / 3 * |u| ^ 2 + 5 / 2 * |u| ^ 3 +
          1 / 3 * |u| ^ 4 + 8 / 3 * |u| ^ 5 + 2 / 3 * |u| ^ 7) * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hp.le) hp2.le
    _ ≤ 4000 * Real.exp (-u ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hp2.le
        simp only [pow_zero, one_mul, pow_one] at h0 h1
        linarith

private theorem abs_kernelLogAntideriv2_le {u : ℝ} (hu : 0 < u) :
    |kernelLogAntideriv2 u| ≤ 4000 * Real.exp (-u ^ 2 / 2) := by
  have hlog := abs_mul_log_le hu
  have h1 := pow_mul_exp_neg_half_sq_le u 1 (by omega)
  have h2 := pow_mul_exp_neg_half_sq_le u 2 (by omega)
  have h4 := pow_mul_exp_neg_half_sq_le u 4 (by omega)
  have h5 := pow_mul_exp_neg_half_sq_le u 5 (by omega)
  have h6 := pow_mul_exp_neg_half_sq_le u 6 (by omega)
  have h8 := pow_mul_exp_neg_half_sq_le u 8 (by omega)
  have hp : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
  have hp2 : 0 < Real.exp (-u ^ 2 / 2) := Real.exp_pos _
  have heq : kernelLogAntideriv2 u =
      ((1 / 3 * u ^ 2 - 5 / 3 * u ^ 4 + 2 / 3 * u ^ 6) * (u * Real.log u) +
        (1 / 6 * u + 1 / 3 * u ^ 5)) * Real.exp (-u ^ 2) := by
    simp only [kernelLogAntideriv2, kernelAntideriv2]
    ring
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _), exp_neg_sq_split u]
  have hab1 : |1 / 3 * u ^ 2 - 5 / 3 * u ^ 4 + 2 / 3 * u ^ 6| ≤
      1 / 3 * |u| ^ 2 + 5 / 3 * |u| ^ 4 + 2 / 3 * |u| ^ 6 := by
    have t1 := abs_add_le (1 / 3 * u ^ 2 - 5 / 3 * u ^ 4) (2 / 3 * u ^ 6)
    have t2 := abs_sub (1 / 3 * u ^ 2) (5 / 3 * u ^ 4)
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 5 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3)] at t1 t2
    linarith
  have hab2 : |1 / 6 * u + 1 / 3 * u ^ 5| ≤ 1 / 6 * |u| + 1 / 3 * |u| ^ 5 := by
    have t := abs_add_le (1 / 6 * u) (1 / 3 * u ^ 5)
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 6),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3)] at t
    exact t
  have hab : |(1 / 3 * u ^ 2 - 5 / 3 * u ^ 4 + 2 / 3 * u ^ 6) * (u * Real.log u) +
      (1 / 6 * u + 1 / 3 * u ^ 5)| ≤
      1 / 6 * |u| + 1 / 3 * |u| ^ 2 + 2 * |u| ^ 4 + 1 / 3 * |u| ^ 5 +
        7 / 3 * |u| ^ 6 + 2 / 3 * |u| ^ 8 := by
    have t0 := abs_add_le ((1 / 3 * u ^ 2 - 5 / 3 * u ^ 4 + 2 / 3 * u ^ 6) * (u * Real.log u))
      (1 / 6 * u + 1 / 3 * u ^ 5)
    rw [abs_mul] at t0
    have hprod : |1 / 3 * u ^ 2 - 5 / 3 * u ^ 4 + 2 / 3 * u ^ 6| * |u * Real.log u| ≤
        (1 / 3 * |u| ^ 2 + 5 / 3 * |u| ^ 4 + 2 / 3 * |u| ^ 6) * (1 + |u| ^ 2) := by
      have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      rw [hsq] at hlog
      exact mul_le_mul hab1 hlog (abs_nonneg _) (by positivity)
    linarith [show (1 / 3 * |u| ^ 2 + 5 / 3 * |u| ^ 4 + 2 / 3 * |u| ^ 6) * (1 + |u| ^ 2) =
      1 / 3 * |u| ^ 2 + 2 * |u| ^ 4 + 7 / 3 * |u| ^ 6 + 2 / 3 * |u| ^ 8 by ring]
  calc _ = (|(1 / 3 * u ^ 2 - 5 / 3 * u ^ 4 + 2 / 3 * u ^ 6) * (u * Real.log u) +
          (1 / 6 * u + 1 / 3 * u ^ 5)| * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) := by ring
    _ ≤ ((1 / 6 * |u| + 1 / 3 * |u| ^ 2 + 2 * |u| ^ 4 + 1 / 3 * |u| ^ 5 +
          7 / 3 * |u| ^ 6 + 2 / 3 * |u| ^ 8) * Real.exp (-(u ^ 2 / 2))) *
          Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hp.le) hp2.le
    _ ≤ 4000 * Real.exp (-u ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hp2.le
        simp only [pow_one] at h1
        linarith

private theorem continuous_layerKernel_sq : Continuous fun u : ℝ => layerKernel (u ^ 2) := by
  unfold layerKernel layerPolynomial
  fun_prop

private theorem integral_Ioo_layerKernel_sq (M : ℝ) (hM : 0 < M) :
    ∫ u in Ioo (0 : ℝ) M, layerKernel (u ^ 2) = kernelAntideriv0 M := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_kernelAntideriv0 u)
      (continuous_layerKernel_sq.intervalIntegrable 0 M)]
  simp [kernelAntideriv0]

private theorem integral_Ioo_mul_layerKernel_sq (M : ℝ) (hM : 0 < M) :
    ∫ u in Ioo (0 : ℝ) M, u * layerKernel (u ^ 2) = kernelAntideriv1 M := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_kernelAntideriv1 u)
      ((continuous_id.mul continuous_layerKernel_sq).intervalIntegrable 0 M)]
  simp [kernelAntideriv1]

private theorem integral_Ioo_sq_mul_layerKernel_sq (M : ℝ) (hM : 0 < M) :
    ∫ u in Ioo (0 : ℝ) M, u ^ 2 * layerKernel (u ^ 2) = kernelAntideriv2 M := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_kernelAntideriv2 u)
      (((continuous_pow 2).mul continuous_layerKernel_sq).intervalIntegrable 0 M)]
  simp [kernelAntideriv2]

private theorem tendsto_integral_Ioo_left {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hint : IntegrableOn f (Ioo (0 : ℝ) M)) :
    Tendsto (fun ε : ℝ => ∫ u in ε..M, f u) (𝓝[>] 0) (𝓝 (∫ u in Ioo (0 : ℝ) M, f u)) := by
  have h1 : Tendsto (fun ε : ℝ => ∫ u in Ioo (0 : ℝ) M, (Ioc ε M).indicator f u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioo (0 : ℝ) M, f u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun ε => hint.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun u =>
        norm_indicator_le_norm_self f u
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
      rw [indicator_of_mem (show u ∈ Ioc ε M from ⟨hε.2, hu.2.le⟩)]
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hM] with ε hε
  rw [intervalIntegral.integral_of_le hε.2.le, setIntegral_indicator measurableSet_Ioc]
  have heq : Ioo (0 : ℝ) M ∩ Ioc ε M = Ioo ε M := by
    ext u
    simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hε.1.trans h1, h2⟩, h1, h2.le⟩
  rw [heq, integral_Ioc_eq_integral_Ioo]

private theorem abs_layerKernel_sq_le_64 (u : ℝ) : |layerKernel (u ^ 2)| ≤ 64 :=
  (abs_layerKernel_sq_le u).trans (by
    have h1 : Real.exp (-u ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    linarith)

private def uLogKernel (u : ℝ) : ℝ := u * Real.log u * layerKernel (u ^ 2)

private def uSqLogKernel (u : ℝ) : ℝ := u ^ 2 * Real.log u * layerKernel (u ^ 2)

private def uLogInvKernel (u : ℝ) : ℝ := u * Real.log (1 / u) * layerKernel (u ^ 2)

private def uSqLogInvKernel (u : ℝ) : ℝ := u ^ 2 * Real.log (1 / u) * layerKernel (u ^ 2)

private def absLogFn (ξ : ℝ) : ℝ := |Real.log ξ|

private def w52ExpUnit (u : ℝ) : ℝ := u ^ 2 * Real.sqrt u * Real.exp (-u ^ 2 / 2)

private def w52ExpScaled (C_E β w : ℝ) : ℝ :=
  C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2))

private def wLogInvKernel (β w : ℝ) : ℝ := w * Real.log (1 / w) * layerKernel (β * w ^ 2)

private def wSqLogInvKernel (β w : ℝ) : ℝ := w ^ 2 * Real.log (1 / w) * layerKernel (β * w ^ 2)

private def twoMulPsi (x : ℝ) : ℝ := 2 * (-Real.log (1 - x) - x)

private def deSitterVolScaleDeriv (q : ℝ) : ℝ := q / ((1 - q) * deSitterVolScale q)

private def pwPoly (A₀ A₁ A₂ B₁ B₂ w : ℝ) : ℝ :=
  A₀ + A₁ * w + A₂ * w ^ 2 + (B₁ * w + B₂ * w ^ 2) * Real.log (1 / w)

private theorem integrableOn_Ioo_mul_log_layerKernel_sq (M : ℝ) (hM : 0 < M) :
    IntegrableOn uLogKernel (Ioo (0 : ℝ) M) := by
  unfold uLogKernel
  have hmeas : Measurable fun u : ℝ => u * Real.log u * layerKernel (u ^ 2) :=
    (measurable_id.mul Real.measurable_log).mul continuous_layerKernel_sq.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (64 * (1 + M ^ 2)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |u * Real.log u| ≤ 1 + M ^ 2 :=
    (abs_mul_log_le hu.1).trans (by nlinarith [hu.1, hu.2])
  have h2 := abs_layerKernel_sq_le_64 u
  calc |u * Real.log u| * |layerKernel (u ^ 2)|
      ≤ (1 + M ^ 2) * 64 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 64 * (1 + M ^ 2) := by ring

private theorem integrableOn_Ioo_sq_log_layerKernel_sq (M : ℝ) (hM : 0 < M) :
    IntegrableOn uSqLogKernel (Ioo (0 : ℝ) M) := by
  unfold uSqLogKernel
  have hmeas : Measurable fun u : ℝ => u ^ 2 * Real.log u * layerKernel (u ^ 2) :=
    ((measurable_id.pow_const 2).mul Real.measurable_log).mul continuous_layerKernel_sq.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (64 * M * (1 + M ^ 2)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu => ?_)
  have heq : u ^ 2 * Real.log u * layerKernel (u ^ 2) =
      u * (u * Real.log u) * layerKernel (u ^ 2) := by ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu.1]
  have h1 : |u * Real.log u| ≤ 1 + M ^ 2 :=
    (abs_mul_log_le hu.1).trans (by nlinarith [hu.1, hu.2])
  have h2 := abs_layerKernel_sq_le_64 u
  have h3 : u * |u * Real.log u| ≤ M * (1 + M ^ 2) :=
    mul_le_mul hu.2.le h1 (abs_nonneg _) hM.le
  calc u * |u * Real.log u| * |layerKernel (u ^ 2)|
      ≤ M * (1 + M ^ 2) * 64 := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    _ = 64 * M * (1 + M ^ 2) := by ring

private theorem tendsto_kernelLogAntideriv1_zero :
    Tendsto kernelLogAntideriv1 (𝓝[>] 0) (𝓝 (-(1 / 12 : ℝ))) := by
  have hmul : Tendsto (fun u : ℝ => u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hc1 : Tendsto (fun u : ℝ => (1 / 2 * u - 2 * u ^ 3 + 2 / 3 * u ^ 5) * Real.exp (-u ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℝ =>
        (1 / 2 * u - 2 * u ^ 3 + 2 / 3 * u ^ 5) * Real.exp (-u ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hc2 : Tendsto (fun u : ℝ => (1 / 12 + 1 / 3 * u ^ 2 - 1 / 3 * u ^ 4) * Real.exp (-u ^ 2))
      (𝓝[>] 0) (𝓝 (1 / 12)) := by
    have hcont : Continuous fun u : ℝ =>
        (1 / 12 + 1 / 3 * u ^ 2 - 1 / 3 * u ^ 4) * Real.exp (-u ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (hc1.mul hmul).sub hc2
  simp only [mul_zero, zero_sub] at h
  refine h.congr fun u => ?_
  simp only [kernelLogAntideriv1, kernelAntideriv1]
  ring

private theorem tendsto_kernelLogAntideriv2_zero :
    Tendsto kernelLogAntideriv2 (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun u : ℝ => u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hc1 : Tendsto (fun u : ℝ => (1 / 3 * u ^ 2 - 5 / 3 * u ^ 4 + 2 / 3 * u ^ 6) *
      Real.exp (-u ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℝ =>
        (1 / 3 * u ^ 2 - 5 / 3 * u ^ 4 + 2 / 3 * u ^ 6) * Real.exp (-u ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hc2 : Tendsto (fun u : ℝ => (-(1 / 6) * u - 1 / 3 * u ^ 5) * Real.exp (-u ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℝ =>
        (-(1 / 6) * u - 1 / 3 * u ^ 5) * Real.exp (-u ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (hc1.mul hmul).sub hc2
  simp only [mul_zero, sub_zero] at h
  refine h.congr fun u => ?_
  simp only [kernelLogAntideriv2, kernelAntideriv2]
  ring

private theorem integral_Ioo_mul_log_inv_layerKernel_sq (M : ℝ) (hM : 0 < M) :
    ∫ u in Ioo (0 : ℝ) M, uLogInvKernel u = -(1 / 12) - kernelLogAntideriv1 M := by
  unfold uLogInvKernel
  have hcongr : EqOn (fun u : ℝ => u * Real.log (1 / u) * layerKernel (u ^ 2))
      (fun u : ℝ => -(u * Real.log u * layerKernel (u ^ 2))) (Ioo 0 M) := by
    intro u _
    dsimp only
    rw [one_div, Real.log_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_neg]
  have hlim1 := tendsto_integral_Ioo_left hM (integrableOn_Ioo_mul_log_layerKernel_sq M hM)
  dsimp only [uLogKernel] at hlim1
  have hlim2 : Tendsto (fun ε : ℝ => kernelLogAntideriv1 M - kernelLogAntideriv1 ε)
      (𝓝[>] 0) (𝓝 (kernelLogAntideriv1 M - -(1 / 12))) :=
    tendsto_const_nhds.sub tendsto_kernelLogAntideriv1_zero
  have heq : (fun ε : ℝ => ∫ u in ε..M, u * Real.log u * layerKernel (u ^ 2)) =ᶠ[𝓝[>] 0]
      fun ε => kernelLogAntideriv1 M - kernelLogAntideriv1 ε := by
    filter_upwards [Ioo_mem_nhdsGT hM] with ε hε
    have hcont : ContinuousOn (fun u : ℝ => u * Real.log u * layerKernel (u ^ 2))
        (uIcc ε M) := by
      rw [uIcc_of_le hε.2.le]
      have hl : ContinuousOn Real.log (Icc ε M) :=
        Real.continuousOn_log.mono fun u hu => (hε.1.trans_le hu.1).ne'
      exact (continuousOn_id.mul hl).mul continuous_layerKernel_sq.continuousOn
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_)
      hcont.intervalIntegrable
    rw [uIcc_of_le hε.2.le] at hu
    exact hasDerivAt_kernelLogAntideriv1 (hε.1.trans_le hu.1)
  have hval := tendsto_nhds_unique (hlim1.congr' heq) hlim2
  linarith

private theorem integral_Ioo_sq_log_inv_layerKernel_sq (M : ℝ) (hM : 0 < M) :
    ∫ u in Ioo (0 : ℝ) M, uSqLogInvKernel u =
      Real.sqrt Real.pi / 12 - 1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) -
        kernelLogAntideriv2 M := by
  unfold uSqLogInvKernel
  have hcongr : EqOn (fun u : ℝ => u ^ 2 * Real.log (1 / u) * layerKernel (u ^ 2))
      (fun u : ℝ => -(u ^ 2 * Real.log u * layerKernel (u ^ 2))) (Ioo 0 M) := by
    intro u _
    dsimp only
    rw [one_div, Real.log_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_neg]
  have hint_exp : IntegrableOn (fun u : ℝ => 1 / 6 * Real.exp (-u ^ 2)) (Ioo (0 : ℝ) M) :=
    ((by fun_prop : Continuous fun u : ℝ =>
      1 / 6 * Real.exp (-u ^ 2)).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hlim1 := tendsto_integral_Ioo_left hM
    ((integrableOn_Ioo_sq_log_layerKernel_sq M hM).add hint_exp)
  have hlim2 : Tendsto (fun ε : ℝ => kernelLogAntideriv2 M - kernelLogAntideriv2 ε)
      (𝓝[>] 0) (𝓝 (kernelLogAntideriv2 M - 0)) :=
    tendsto_const_nhds.sub tendsto_kernelLogAntideriv2_zero
  have heq : (fun ε : ℝ => ∫ u in ε..M,
      (u ^ 2 * Real.log u * layerKernel (u ^ 2) + 1 / 6 * Real.exp (-u ^ 2))) =ᶠ[𝓝[>] 0]
      fun ε => kernelLogAntideriv2 M - kernelLogAntideriv2 ε := by
    filter_upwards [Ioo_mem_nhdsGT hM] with ε hε
    have hcont : ContinuousOn (fun u : ℝ =>
        u ^ 2 * Real.log u * layerKernel (u ^ 2) + 1 / 6 * Real.exp (-u ^ 2)) (uIcc ε M) := by
      rw [uIcc_of_le hε.2.le]
      have hl : ContinuousOn Real.log (Icc ε M) :=
        Real.continuousOn_log.mono fun u hu => (hε.1.trans_le hu.1).ne'
      exact (((continuousOn_id.pow 2).mul hl).mul continuous_layerKernel_sq.continuousOn).add
        (by fun_prop : Continuous fun u : ℝ => 1 / 6 * Real.exp (-u ^ 2)).continuousOn
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_)
      hcont.intervalIntegrable
    rw [uIcc_of_le hε.2.le] at hu
    exact hasDerivAt_kernelLogAntideriv2 (hε.1.trans_le hu.1)
  have hval := tendsto_nhds_unique (hlim1.congr' heq) hlim2
  simp only [Pi.add_apply] at hval
  rw [sub_zero, integral_add (integrableOn_Ioo_sq_log_layerKernel_sq M hM) hint_exp,
    integral_const_mul] at hval
  dsimp only [uSqLogKernel] at hval
  have hgauss_full : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
    have h := gaussMoment_zero
    simpa only [gaussMoment, pow_zero, one_mul] using h
  have hgauss_int : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2)) (Ioi (0 : ℝ)) := by
    have h := integrableOn_gaussWeight 0
    simpa only [pow_zero, one_mul] using h
  have hsplit : (∫ u in Ioo (0 : ℝ) M, Real.exp (-u ^ 2)) +
      (∫ u in Ioi M, Real.exp (-u ^ 2)) = ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← setIntegral_union
      (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hgauss_int.mono_set Ioc_subset_Ioi_self)
      (hgauss_int.mono_set (Ioi_subset_Ioi hM.le)),
      Ioc_union_Ioi_eq_Ioi hM.le]
  linarith

private theorem integrableOn_Ioi_exp_neg_half_sq :
    IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) (Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  congr 1
  ring

private theorem integrableOn_Ioi_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-b * u ^ 2)) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun u : ℝ => u ^ (n : ℝ) * Real.exp (-b * u ^ 2)) (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]

private theorem integrableOn_Ioo_abs_log {b : ℝ} (hb : 0 < b) :
    IntegrableOn absLogFn (Ioo (0 : ℝ) b) := by
  unfold absLogFn
  have hdom : IntegrableOn (fun ξ : ℝ => 2 / Real.sqrt ξ + ξ) (Ioc (0 : ℝ) b) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (I := 4 * Real.sqrt b + b ^ 2 / 2)
      (a := fun n : ℕ => b / ((n : ℝ) + 2)) (l := atTop) ?_ ?_ ?_
    · intro n
      have ha : 0 < b / ((n : ℝ) + 2) := by positivity
      have hcont : ContinuousOn (fun ξ : ℝ => 2 / Real.sqrt ξ + ξ)
          (Icc (b / ((n : ℝ) + 2)) b) :=
        (ContinuousOn.div (s := Icc (b / ((n : ℝ) + 2)) b) (f := fun _ : ℝ => (2 : ℝ))
          (g := Real.sqrt) continuousOn_const Real.continuous_sqrt.continuousOn
          (fun x hx => (Real.sqrt_pos.mpr (ha.trans_le hx.1)).ne')).add continuousOn_id
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    · refine Eventually.of_forall fun n => ?_
      have ha : 0 < b / ((n : ℝ) + 2) := by positivity
      have hle : b / ((n : ℝ) + 2) ≤ b := div_le_self hb.le (by linarith)
      have hder : ∀ x ∈ uIcc (b / ((n : ℝ) + 2)) b,
          HasDerivAt (fun t : ℝ => 4 * Real.sqrt t + t ^ 2 / 2) (2 / Real.sqrt x + x) x := by
        intro x hx
        rw [uIcc_of_le hle] at hx
        have hx0 : 0 < x := ha.trans_le hx.1
        have h1 : HasDerivAt (fun t : ℝ => 4 * Real.sqrt t + t ^ 2 / 2) _ x :=
          (((hasDerivAt_id x).sqrt hx0.ne').const_mul 4).add ((hasDerivAt_pow 2 x).div_const 2)
        convert h1 using 1
        have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
        norm_num
        field_simp [hsq]; ring
      have hcont : ContinuousOn (fun ξ : ℝ => 2 / Real.sqrt ξ + ξ)
          (uIcc (b / ((n : ℝ) + 2)) b) := by
        rw [uIcc_of_le hle]
        exact (ContinuousOn.div (s := Icc (b / ((n : ℝ) + 2)) b) (f := fun _ : ℝ => (2 : ℝ))
          (g := Real.sqrt) continuousOn_const Real.continuous_sqrt.continuousOn
          (fun x hx => (Real.sqrt_pos.mpr (ha.trans_le hx.1)).ne')).add continuousOn_id
      have heq : ∫ x in Ioc (b / ((n : ℝ) + 2)) b, ‖2 / Real.sqrt x + x‖ =
          ∫ x in (b / ((n : ℝ) + 2))..b, (2 / Real.sqrt x + x) := by
        rw [intervalIntegral.integral_of_le hle]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          have : 0 < x := ha.trans hx.1
          positivity)]
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
      have hnn : 0 ≤ 4 * Real.sqrt (b / ((n : ℝ) + 2)) + (b / ((n : ℝ) + 2)) ^ 2 / 2 := by
        positivity
      linarith
  have hm : Measurable fun ξ : ℝ => |Real.log ξ| := continuous_abs.measurable.comp Real.measurable_log
  refine Integrable.mono' (hdom.mono_set Ioo_subset_Ioc_self) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  by_cases h1 : 1 ≤ ξ
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : Real.log ξ ≤ ξ - 1 := Real.log_le_sub_one_of_pos hξ.1
    have h3 : 0 ≤ 2 / Real.sqrt ξ := by positivity
    linarith
  · push Not at h1
    rw [abs_of_nonpos (Real.log_nonpos hξ.1.le h1.le)]
    have hsq : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ.1
    have hl : Real.log (1 / Real.sqrt ξ) ≤ 1 / Real.sqrt ξ - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq)
    have hl2 : -Real.log ξ = 2 * Real.log (1 / Real.sqrt ξ) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hξ.1.le]; ring
    have : 0 < ξ := hξ.1
    linarith [show 2 * (1 / Real.sqrt ξ) = 2 / Real.sqrt ξ by ring]

private theorem integrableOn_Ici_pow_mul_exp_neg_half {n : ℕ} (hn : n ≤ 2) :
    IntegrableOn (fun ξ : ℝ => ξ ^ n * Real.exp (-ξ / 2)) (Ici (1 : ℝ)) := by
  have hbase : IntegrableOn (fun ξ : ℝ => 32 * Real.exp (-(1 / 4 : ℝ) * ξ)) (Ici (1 : ℝ)) :=
    ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 4)).mono_set
      (Ici_subset_Ioi.mpr zero_lt_one)).const_mul 32
  have hm : Measurable fun ξ : ℝ => ξ ^ n * Real.exp (-ξ / 2) := by fun_prop
  refine Integrable.mono' hbase hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun ξ hξ => ?_)
  have hξ1 : 1 ≤ ξ := hξ
  have hξ0 : 0 ≤ ξ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp := Real.sum_le_exp_of_nonneg (x := ξ / 4) (by positivity) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, pow_one] at hexp
  have hsq : (ξ / 4) ^ 2 / 2 = ξ ^ 2 / 32 := by ring
  have hpow : ξ ^ n ≤ ξ ^ 2 := pow_le_pow_right₀ hξ1 hn
  have hle : ξ ^ n ≤ 32 * Real.exp (ξ / 4) := by linarith
  have hsplit : Real.exp (-ξ / 2) = Real.exp (-(ξ / 4)) * Real.exp (-(1 / 4 : ℝ) * ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcan : Real.exp (ξ / 4) * Real.exp (-(ξ / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hsplit]
  calc ξ ^ n * (Real.exp (-(ξ / 4)) * Real.exp (-(1 / 4 : ℝ) * ξ))
      = (ξ ^ n * Real.exp (-(ξ / 4))) * Real.exp (-(1 / 4 : ℝ) * ξ) := by ring
    _ ≤ (32 * Real.exp (ξ / 4) * Real.exp (-(ξ / 4))) * Real.exp (-(1 / 4 : ℝ) * ξ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = 32 * Real.exp (-(1 / 4 : ℝ) * ξ) := by
        rw [mul_assoc 32, hcan, mul_one]

private theorem integral_Ioi_exp_neg_half_sq_le :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) ≤ 2 := by
  have hsub := integral_comp_mul_left_Ioi' (fun x : ℝ => Real.exp (-x ^ 2)) 0
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))
  rw [mul_zero, smul_eq_mul] at hsub
  have hg : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
    have h := gaussMoment_zero
    simpa only [gaussMoment, pow_zero, one_mul] using h
  have hc : (∫ u in Ioi (0 : ℝ), Real.exp (-((Real.sqrt (1 / 2) * u) ^ 2))) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  rw [hg, hc] at hsub
  have hmul : Real.sqrt (1 / 2) * Real.sqrt (2 * Real.pi) = Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring
  have hpi : Real.sqrt (2 * Real.pi) ≤ 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  have hsq : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hval : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
    have h2 : Real.sqrt (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi) / 2) = Real.sqrt Real.pi / 2 := by
      rw [← mul_div_assoc, hmul]
    exact mul_left_cancel₀ hsq (hsub.trans h2.symm)
  rw [hval]
  linarith [hpi]

private theorem integral_Ioi_exp_neg_sq_le (M : ℝ) (hM : 0 < M) :
    ∫ u in Ioi M, Real.exp (-u ^ 2) ≤ 2 * Real.exp (-M ^ 2 / 2) := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_exp_neg_half_sq
  have hdom : ∫ u in Ioi M, Real.exp (-u ^ 2) ≤
      Real.exp (-M ^ 2 / 2) * ∫ u in Ioi M, Real.exp (-u ^ 2 / 2) := by
    rw [← integral_const_mul]
    have hgauss : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2)) (Ioi M) := by
      have h := integrableOn_gaussWeight 0
      simp only [pow_zero, one_mul] at h
      exact h.mono_set (Ioi_subset_Ioi hM.le)
    refine setIntegral_mono_on hgauss ((hint.mono_set (Ioi_subset_Ioi hM.le)).const_mul _)
      measurableSet_Ioi fun u hu => ?_
    rw [exp_neg_sq_split u, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hMu : M < u := hu
    nlinarith
  have hsub : ∫ u in Ioi M, Real.exp (-u ^ 2 / 2) ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) :=
    setIntegral_mono_set hint (Eventually.of_forall fun u => (Real.exp_pos _).le)
      (ae_subset.mpr (by rw [sdiff_eq_empty.mpr (Ioi_subset_Ioi hM.le), measure_empty]))
  calc ∫ u in Ioi M, Real.exp (-u ^ 2)
      ≤ Real.exp (-M ^ 2 / 2) * ∫ u in Ioi M, Real.exp (-u ^ 2 / 2) := hdom
    _ ≤ Real.exp (-M ^ 2 / 2) * 2 :=
        mul_le_mul_of_nonneg_left (hsub.trans integral_Ioi_exp_neg_half_sq_le) (Real.exp_pos _).le
    _ = 2 * Real.exp (-M ^ 2 / 2) := by ring

private theorem integral_Ioi_cube_exp_neg_half_sq :
    ∫ u in Ioi (0 : ℝ), u ^ 3 * Real.exp (-u ^ 2 / 2) = 2 := by
  have hder : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(x ^ 2 + 2) * Real.exp (-x ^ 2 / 2))
        (u ^ 3 * Real.exp (-u ^ 2 / 2)) u := by
    intro u _
    have ha : HasDerivAt (fun x : ℝ => -(x ^ 2 + 2)) _ u :=
      ((hasDerivAt_pow 2 u).add (hasDerivAt_const u 2)).neg
    have hc : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) _ u := (hasDerivAt_pow 2 u).neg.div_const 2
    have hb : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2)) _ u := hc.exp
    have h : HasDerivAt (fun x : ℝ => -(x ^ 2 + 2) * Real.exp (-x ^ 2 / 2)) _ u := ha.mul hb
    convert h using 1
    norm_num; ring
  have hint3 : IntegrableOn (fun u : ℝ => u ^ 3 * Real.exp (-u ^ 2 / 2)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_Ioi_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 3).congr_fun
      (fun u _ => ?_) measurableSet_Ioi
    dsimp only; congr 2; ring
  have hlim : Tendsto (fun x : ℝ => -(x ^ 2 + 2) * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (2 * t + 2) * Real.exp (-t)) atTop (𝓝 0) := by
      have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2
      have b := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
      simpa [pow_one, add_mul, mul_assoc] using a.add b
    have hsq : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have h2 := (h1.comp hsq).neg
    rw [neg_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply]
    have : -(x ^ 2 / 2) = -x ^ 2 / 2 := by ring
    rw [this]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder hint3 hlim]
  norm_num

private theorem sq_mul_sqrt_le_one_add_cube {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 * Real.sqrt u ≤ 1 + u ^ 3 := by
  by_cases hle : u ≤ 1
  · have hs : Real.sqrt u ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle
    have h2 : u ^ 2 ≤ 1 := by nlinarith
    have hp : u ^ 2 * Real.sqrt u ≤ 1 := by
      calc u ^ 2 * Real.sqrt u ≤ 1 * 1 := mul_le_mul h2 hs (Real.sqrt_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith [pow_nonneg hu 3]
  · push Not at hle
    have hs : Real.sqrt u ≤ u := by
      have : u ≤ u ^ 2 := by nlinarith
      calc Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt this
        _ = u := Real.sqrt_sq hu
    have hp : u ^ 2 * Real.sqrt u ≤ u ^ 3 := by
      calc u ^ 2 * Real.sqrt u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_left hs (sq_nonneg u)
        _ = u ^ 3 := by ring
    linarith

private theorem integral_Ioi_w52_exp_le :
    ∫ u in Ioi (0 : ℝ), w52ExpUnit u ≤ 4 := by
  unfold w52ExpUnit
  have i0 : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_exp_neg_half_sq
  have i3 : IntegrableOn (fun u : ℝ => u ^ 3 * Real.exp (-u ^ 2 / 2)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_Ioi_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 3).congr_fun
      (fun u _ => ?_) measurableSet_Ioi
    dsimp only; congr 2; ring
  have h1 : IntegrableOn (fun u : ℝ => (1 + u ^ 3) * Real.exp (-u ^ 2 / 2)) (Ioi (0 : ℝ)) :=
    (i0.add i3).congr_fun (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have h0 : IntegrableOn (fun u : ℝ => u ^ 2 * Real.sqrt u * Real.exp (-u ^ 2 / 2))
      (Ioi (0 : ℝ)) := by
    refine Integrable.mono' h1 (by fun_prop : Continuous fun u : ℝ =>
      u ^ 2 * Real.sqrt u * Real.exp (-u ^ 2 / 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (sq_mul_sqrt_le_one_add_cube hu0.le) (Real.exp_pos _).le
  have hle : ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.sqrt u * Real.exp (-u ^ 2 / 2) ≤
      ∫ u in Ioi (0 : ℝ), (1 + u ^ 3) * Real.exp (-u ^ 2 / 2) :=
    setIntegral_mono_on h0 h1 measurableSet_Ioi fun u hu =>
      mul_le_mul_of_nonneg_right (sq_mul_sqrt_le_one_add_cube (le_of_lt hu)) (Real.exp_pos _).le
  have hsplit : ∫ u in Ioi (0 : ℝ), (1 + u ^ 3) * Real.exp (-u ^ 2 / 2) =
      (∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2)) +
        ∫ u in Ioi (0 : ℝ), u ^ 3 * Real.exp (-u ^ 2 / 2) := by
    rw [← integral_add i0 i3]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  linarith [integral_Ioi_exp_neg_half_sq_le, integral_Ioi_cube_exp_neg_half_sq]

private theorem integral_Ioo_w52_exp_scaled_le {C_E w₀ β : ℝ} (hCE : 0 ≤ C_E) (hβ : 0 < β) :
    ∫ w in Ioo (0 : ℝ) w₀, w52ExpScaled C_E β w ≤
      256 * C_E / β * Real.sqrt β⁻¹ * Real.sqrt (Real.sqrt β⁻¹) := by
  unfold w52ExpScaled
  rw [Real.sqrt_inv, Real.sqrt_inv]
  have hrhs_eq : 256 * C_E / β * (Real.sqrt β)⁻¹ * (Real.sqrt (Real.sqrt β))⁻¹ =
      256 * C_E / (β * Real.sqrt β * Real.sqrt (Real.sqrt β)) := by
    have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hssβ : 0 < Real.sqrt (Real.sqrt β) := Real.sqrt_pos.mpr hsβ
    field_simp [hβ.ne', hsβ.ne', hssβ.ne']
  rw [hrhs_eq]
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hssβ : 0 < Real.sqrt (Real.sqrt β) := Real.sqrt_pos.mpr hsβ
  have hint_full : IntegrableOn (fun w : ℝ =>
      C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2))) (Ioi (0 : ℝ)) := by
    have i0 := integrableOn_Ioi_pow_mul_exp_neg_mul_sq (by positivity : 0 < β / 2) 0
    have i3 := integrableOn_Ioi_pow_mul_exp_neg_mul_sq (by positivity : 0 < β / 2) 3
    have hg0 : IntegrableOn (fun w : ℝ =>
        64 * C_E * (w ^ 0 * Real.exp (-(β / 2) * w ^ 2) + w ^ 3 * Real.exp (-(β / 2) * w ^ 2)))
        (Ioi (0 : ℝ)) := (i0.add i3).const_mul (64 * C_E)
    have hg : IntegrableOn (fun w : ℝ =>
        64 * C_E * ((1 + w ^ 3) * Real.exp (-(β / 2) * w ^ 2))) (Ioi (0 : ℝ)) :=
      hg0.congr_fun (fun w _ => by dsimp only; ring) measurableSet_Ioi
    refine Integrable.mono' hg (by fun_prop : Continuous fun w : ℝ =>
      C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_)
    have hw0 : 0 < w := hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show -(β * w ^ 2) / 2 = -(β / 2) * w ^ 2 by ring]
    have hle := sq_mul_sqrt_le_one_add_cube hw0.le
    have hp : 0 ≤ 64 * C_E * Real.exp (-(β / 2) * w ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle hp
    linarith
  have hext : ∫ w in Ioo (0 : ℝ) w₀,
        C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2)) ≤
      ∫ w in Ioi (0 : ℝ),
        C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2)) :=
    setIntegral_mono_set hint_full (Eventually.of_forall fun w => by positivity)
      (ae_subset.mpr (by rw [sdiff_eq_empty.mpr Ioo_subset_Ioi_self, measure_empty]))
  have hchg : ∫ w in Ioi (0 : ℝ),
        C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2)) =
      (64 * C_E / (β * Real.sqrt β * Real.sqrt (Real.sqrt β))) *
        ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.sqrt u * Real.exp (-u ^ 2 / 2) := by
    have h := integral_comp_mul_left_Ioi'
      (fun u : ℝ => u ^ 2 * Real.sqrt u * Real.exp (-u ^ 2 / 2)) 0 hsβ
    rw [mul_zero, smul_eq_mul] at h
    have hcongr : ∀ w ∈ Ioi (0 : ℝ),
        C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2)) =
        (64 * C_E / (β * Real.sqrt β * Real.sqrt (Real.sqrt β))) *
          (Real.sqrt β * ((Real.sqrt β * w) ^ 2 * Real.sqrt (Real.sqrt β * w) *
            Real.exp (-((Real.sqrt β * w) ^ 2) / 2))) := by
      intro w _
      rw [mul_pow, Real.sq_sqrt hβ.le, Real.sqrt_mul hsβ.le]
      field_simp [hβ.ne', hsβ.ne', hssβ.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_const_mul, h]
  rw [hchg] at hext
  calc ∫ w in Ioo (0 : ℝ) w₀,
          C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2))
      ≤ (64 * C_E / (β * Real.sqrt β * Real.sqrt (Real.sqrt β))) * 4 :=
        hext.trans (mul_le_mul_of_nonneg_left (by simpa only [w52ExpUnit] using integral_Ioi_w52_exp_le) (by positivity))
    _ = 256 * C_E / (β * Real.sqrt β * Real.sqrt (Real.sqrt β)) := by ring

private theorem integral_Ioo_remainder_le {E : ℝ → ℝ} {C_E w₀ β : ℝ}
    (hCE : 0 ≤ C_E) (hβ : 0 < β)
    (hE : ∀ w ∈ Ioo (0 : ℝ) w₀, |E w| ≤ C_E * (w ^ 2 * Real.sqrt w)) :
    |∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2)| ≤
      256 * C_E / β * Real.sqrt β⁻¹ * Real.sqrt (Real.sqrt β⁻¹) := by
  have hdom_int : IntegrableOn (fun w : ℝ =>
      C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2))) (Ioo (0 : ℝ) w₀) :=
    ((by fun_prop : Continuous fun w : ℝ =>
      C_E * (w ^ 2 * Real.sqrt w) *
        (64 * Real.exp (-(β * w ^ 2) / 2))).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hnorm : |∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2)| ≤
      ∫ w in Ioo (0 : ℝ) w₀, C_E * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2)) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hdom_int ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hk := abs_layerKernel_nonneg_le (mul_nonneg hβ.le (sq_nonneg w))
    exact mul_le_mul (hE w hw) hk (abs_nonneg _) (by positivity)
  exact hnorm.trans (integral_Ioo_w52_exp_scaled_le hCE hβ)

def layerKernelLog (ξ : ℝ) : ℝ := layerKernel ξ * Real.log ξ

theorem integral_layerKernel_mul_log :
    ∫ ξ in Ioi (0 : ℝ), layerKernelLog ξ = 1 / 3 := by
  unfold layerKernelLog
  have hint_u : IntegrableOn (fun u : ℝ => u * Real.log u * layerKernel (u ^ 2)) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => 64 * ((1 + u ^ 2) * Real.exp (-u ^ 2 / 2)))
        (Ioi (0 : ℝ)) := by
      have i0 := integrableOn_Ioi_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 0
      have i2 := integrableOn_Ioi_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 2
      have h02 : IntegrableOn (fun u : ℝ =>
          64 * (u ^ 0 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) +
            u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2))) (Ioi (0 : ℝ)) := (i0.add i2).const_mul 64
      refine h02.congr_fun (fun u _ => ?_) measurableSet_Ioi
      dsimp only
      have : -(1 / 2 : ℝ) * u ^ 2 = -u ^ 2 / 2 := by ring
      rw [this]; ring
    have hm : Measurable fun u : ℝ => u * Real.log u * layerKernel (u ^ 2) :=
      (measurable_id.mul Real.measurable_log).mul continuous_layerKernel_sq.measurable
    refine Integrable.mono' hdom hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |u * Real.log u| * |layerKernel (u ^ 2)|
        ≤ (1 + u ^ 2) * (64 * Real.exp (-u ^ 2 / 2)) :=
          mul_le_mul (abs_mul_log_le hu) (abs_layerKernel_sq_le u) (abs_nonneg _) (by positivity)
      _ = 64 * ((1 + u ^ 2) * Real.exp (-u ^ 2 / 2)) := by ring
  have hlim_u : ∫ u in Ioi (0 : ℝ), u * Real.log u * layerKernel (u ^ 2) = 1 / 12 := by
    have h1 : Tendsto (fun M : ℝ => ∫ u in Ioo (0 : ℝ) M, u * Real.log u * layerKernel (u ^ 2))
        atTop (𝓝 (∫ u in Ioi (0 : ℝ), u * Real.log u * layerKernel (u ^ 2))) := by
      have ht : Tendsto (fun M : ℝ => ∫ u in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) M).indicator (fun u => u * Real.log u * layerKernel (u ^ 2)) u) atTop
          (𝓝 (∫ u in Ioi (0 : ℝ), u * Real.log u * layerKernel (u ^ 2))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun u => ‖u * Real.log u * layerKernel (u ^ 2)‖) ?_ ?_ hint_u.norm ?_
        · exact Eventually.of_forall fun M =>
            hint_u.aestronglyMeasurable.indicator measurableSet_Ioo
        · exact Eventually.of_forall fun M => Eventually.of_forall fun u =>
            norm_indicator_le_norm_self _ u
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop u] with M hM
          rw [indicator_of_mem (show u ∈ Ioo (0 : ℝ) M from ⟨hu, hM⟩)]
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M _
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    have h2 : Tendsto (fun M : ℝ => 1 / 12 + kernelLogAntideriv1 M) atTop (𝓝 (1 / 12)) := by
      have hzero : Tendsto kernelLogAntideriv1 atTop (𝓝 0) := by
        have hb : Tendsto (fun M : ℝ => 4000 * Real.exp (-M ^ 2 / 2)) atTop (𝓝 0) := by
          have hsq : Tendsto (fun M : ℝ => M ^ 2 / 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
          have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul 4000
          rw [mul_zero] at h
          refine h.congr fun M => ?_
          simp only [Function.comp_apply]
          congr 2; ring
        refine squeeze_zero_norm' ?_ hb
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        exact abs_kernelLogAntideriv1_le hM
      simpa using tendsto_const_nhds.add hzero
    have heq : (fun M : ℝ => ∫ u in Ioo (0 : ℝ) M, u * Real.log u * layerKernel (u ^ 2)) =ᶠ[atTop]
        fun M => 1 / 12 + kernelLogAntideriv1 M := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have h := integral_Ioo_mul_log_inv_layerKernel_sq M hM
      dsimp only [uLogInvKernel] at h
      have hc : ∫ u in Ioo (0 : ℝ) M, u * Real.log (1 / u) * layerKernel (u ^ 2) =
          -(∫ u in Ioo (0 : ℝ) M, u * Real.log u * layerKernel (u ^ 2)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
        rw [one_div, Real.log_inv]; ring
      linarith
    exact tendsto_nhds_unique h1 (h2.congr' heq.symm)
  have hchg : ∫ ξ in Ioi (0 : ℝ), layerKernel ξ * Real.log ξ =
      4 * ∫ u in Ioi (0 : ℝ), u * Real.log u * layerKernel (u ^ 2) := by
    have hlim : ∀ M : ℝ, 0 < M →
        ∫ ξ in Ioo (0 : ℝ) (M ^ 2), layerKernel ξ * Real.log ξ =
          4 * ∫ u in Ioo (0 : ℝ) M, u * Real.log u * layerKernel (u ^ 2) := by
      intro M hM
      have hint_xi : IntegrableOn (fun ξ : ℝ => layerKernel ξ * Real.log ξ)
          (Ioo (0 : ℝ) (M ^ 2)) := by
        have hm : Measurable fun ξ : ℝ => layerKernel ξ * Real.log ξ := by
          unfold layerKernel layerPolynomial; fun_prop
        have hlog_int : IntegrableOn (fun ξ : ℝ => 64 * |Real.log ξ|) (Ioo (0 : ℝ) (M ^ 2)) :=
          (integrableOn_Ioo_abs_log (sq_pos_of_pos hM)).const_mul 64
        refine Integrable.mono' hlog_int hm.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hk : |layerKernel ξ| ≤ 64 := (abs_layerKernel_nonneg_le hξ.1.le).trans (by
          have : Real.exp (-ξ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
          linarith)
        exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      have hL := tendsto_integral_Ioo_left (sq_pos_of_pos hM) hint_xi
      have hR := (tendsto_integral_Ioo_left hM
        (integrableOn_Ioo_mul_log_layerKernel_sq M hM)).const_mul 4
      have hsq0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact sq_pos_of_pos (show 0 < ε from hε)
      have heq : (fun ε : ℝ => ∫ ξ in ε ^ 2..M ^ 2, layerKernel ξ * Real.log ξ) =ᶠ[𝓝[>] 0]
          fun ε => 4 * ∫ u in ε..M, u * Real.log u * layerKernel (u ^ 2) := by
        filter_upwards [Ioo_mem_nhdsGT hM] with ε hε
        have hsub := intervalIntegral.integral_comp_mul_deriv'
          (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
          (g := fun ξ : ℝ => layerKernel ξ * Real.log ξ)
          (fun u _ => by convert hasDerivAt_pow 2 u using 1; norm_num)
          (by fun_prop : Continuous fun u : ℝ => 2 * u).continuousOn
          (by
            have hsub' : (fun u : ℝ => u ^ 2) '' uIcc ε M ⊆ Ioi (0 : ℝ) := by
              rintro _ ⟨u, hu, rfl⟩
              rw [uIcc_of_le hε.2.le] at hu
              exact sq_pos_of_pos (hε.1.trans_le hu.1)
            have hc : ContinuousOn (fun ξ : ℝ => layerKernel ξ * Real.log ξ) (Ioi (0 : ℝ)) := by
              have hk : Continuous layerKernel := by unfold layerKernel layerPolynomial; fun_prop
              exact hk.continuousOn.mul (Real.continuousOn_log.mono fun ξ hξ => (show 0 < ξ from hξ).ne')
            exact hc.mono hsub')
        rw [← hsub, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        simp only [Function.comp_apply]
        rw [Real.log_pow]
        push_cast
        ring
      exact tendsto_nhds_unique ((hL.comp hsq0).congr' heq) hR
    have hint_xi_full : IntegrableOn (fun ξ : ℝ => layerKernel ξ * Real.log ξ) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun ξ : ℝ => layerKernel ξ * Real.log ξ) (Ioo (0 : ℝ) 1) := by
        have hm : Measurable fun ξ : ℝ => layerKernel ξ * Real.log ξ := by
          unfold layerKernel layerPolynomial; fun_prop
        refine Integrable.mono' ((integrableOn_Ioo_abs_log zero_lt_one).const_mul 64)
          hm.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hk : |layerKernel ξ| ≤ 64 := (abs_layerKernel_nonneg_le hξ.1.le).trans (by
          have : Real.exp (-ξ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
          linarith)
        exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      have h2 : IntegrableOn (fun ξ : ℝ => layerKernel ξ * Real.log ξ) (Ici (1 : ℝ)) := by
        have hm : Measurable fun ξ : ℝ => layerKernel ξ * Real.log ξ := by
          unfold layerKernel layerPolynomial; fun_prop
        have hexp : IntegrableOn (fun ξ : ℝ => 64 * (ξ ^ 1 * Real.exp (-ξ / 2))) (Ici (1 : ℝ)) :=
          (integrableOn_Ici_pow_mul_exp_neg_half (n := 1) (by omega)).const_mul 64
        refine Integrable.mono' hexp hm.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun ξ hξ => ?_)
        have hξ1 : 1 ≤ ξ := hξ
        have hξ0 : 0 < ξ := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hξ1)]
        have hl : Real.log ξ ≤ ξ := by linarith [Real.log_le_sub_one_of_pos hξ0]
        have hk := abs_layerKernel_nonneg_le hξ0.le
        calc |layerKernel ξ| * Real.log ξ
            ≤ (64 * Real.exp (-ξ / 2)) * ξ := mul_le_mul hk hl (Real.log_nonneg hξ1) (by positivity)
          _ = 64 * (ξ ^ 1 * Real.exp (-ξ / 2)) := by ring
      have hunion : Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) = Ioi (0 : ℝ) := Ioo_union_Ici_eq_Ioi zero_lt_one
      rw [← hunion]
      exact h1.union h2
    have hL : Tendsto (fun M : ℝ => ∫ ξ in Ioo (0 : ℝ) (M ^ 2), layerKernel ξ * Real.log ξ) atTop
        (𝓝 (∫ ξ in Ioi (0 : ℝ), layerKernel ξ * Real.log ξ)) := by
      have ht : Tendsto (fun R : ℝ => ∫ ξ in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) R).indicator (fun ξ => layerKernel ξ * Real.log ξ) ξ) atTop
          (𝓝 (∫ ξ in Ioi (0 : ℝ), layerKernel ξ * Real.log ξ)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun ξ => ‖layerKernel ξ * Real.log ξ‖) ?_ ?_ hint_xi_full.norm ?_
        · exact Eventually.of_forall fun R =>
            hint_xi_full.aestronglyMeasurable.indicator measurableSet_Ioo
        · exact Eventually.of_forall fun R => Eventually.of_forall fun ξ =>
            norm_indicator_le_norm_self _ ξ
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ hξ => ?_)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop ξ] with R hR
          rw [indicator_of_mem (show ξ ∈ Ioo (0 : ℝ) R from ⟨hξ, hR⟩)]
      have hsq : Tendsto (fun M : ℝ => M ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      refine (ht.comp hsq).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M _
      simp only [Function.comp_apply, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hR : Tendsto (fun M : ℝ => 4 * ∫ u in Ioo (0 : ℝ) M, u * Real.log u * layerKernel (u ^ 2))
        atTop (𝓝 (4 * ∫ u in Ioi (0 : ℝ), u * Real.log u * layerKernel (u ^ 2))) := by
      have ht : Tendsto (fun M : ℝ => ∫ u in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) M).indicator (fun u => u * Real.log u * layerKernel (u ^ 2)) u) atTop
          (𝓝 (∫ u in Ioi (0 : ℝ), u * Real.log u * layerKernel (u ^ 2))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun u => ‖u * Real.log u * layerKernel (u ^ 2)‖) ?_ ?_ hint_u.norm ?_
        · exact Eventually.of_forall fun M =>
            hint_u.aestronglyMeasurable.indicator measurableSet_Ioo
        · exact Eventually.of_forall fun M => Eventually.of_forall fun u =>
            norm_indicator_le_norm_self _ u
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop u] with M hM
          rw [indicator_of_mem (show u ∈ Ioo (0 : ℝ) M from ⟨hu, hM⟩)]
      refine (ht.const_mul 4).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M _
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact (hlim M hM).symm
  rw [hchg, hlim_u]
  ring

def layerKernelSqrtLog (ξ : ℝ) : ℝ := layerKernel ξ * Real.sqrt ξ * Real.log ξ

theorem integral_layerKernel_mul_sqrt_mul_log :
    ∫ ξ in Ioi (0 : ℝ), layerKernelSqrtLog ξ = -(Real.sqrt Real.pi / 3) := by
  unfold layerKernelSqrtLog
  have hint_u : IntegrableOn (fun u : ℝ => u ^ 2 * Real.log u * layerKernel (u ^ 2))
      (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => 64 * ((u + u ^ 3) * Real.exp (-u ^ 2 / 2)))
        (Ioi (0 : ℝ)) := by
      have i1 := integrableOn_Ioi_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 1
      have i3 := integrableOn_Ioi_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 3
      have h13 : IntegrableOn (fun u : ℝ =>
          64 * (u ^ 1 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) +
            u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u ^ 2))) (Ioi (0 : ℝ)) := (i1.add i3).const_mul 64
      refine h13.congr_fun (fun u _ => ?_) measurableSet_Ioi
      dsimp only
      have : -(1 / 2 : ℝ) * u ^ 2 = -u ^ 2 / 2 := by ring
      rw [this]; ring
    have hm : Measurable fun u : ℝ => u ^ 2 * Real.log u * layerKernel (u ^ 2) :=
      ((measurable_id.pow_const 2).mul Real.measurable_log).mul continuous_layerKernel_sq.measurable
    refine Integrable.mono' hdom hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := hu
    have heq : u ^ 2 * Real.log u * layerKernel (u ^ 2) =
        u * (u * Real.log u) * layerKernel (u ^ 2) := by ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu0]
    calc u * |u * Real.log u| * |layerKernel (u ^ 2)|
        ≤ (u * (1 + u ^ 2)) * (64 * Real.exp (-u ^ 2 / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_mul_log_le hu0) hu0.le)
            (abs_layerKernel_sq_le u) (abs_nonneg _) (by positivity)
      _ = 64 * ((u + u ^ 3) * Real.exp (-u ^ 2 / 2)) := by ring
  have hlim_u : ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * layerKernel (u ^ 2) =
      -(Real.sqrt Real.pi / 12) := by
    have h1 : Tendsto (fun M : ℝ => ∫ u in Ioo (0 : ℝ) M, u ^ 2 * Real.log u * layerKernel (u ^ 2))
        atTop (𝓝 (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * layerKernel (u ^ 2))) := by
      have ht : Tendsto (fun M : ℝ => ∫ u in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) M).indicator (fun u => u ^ 2 * Real.log u * layerKernel (u ^ 2)) u) atTop
          (𝓝 (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * layerKernel (u ^ 2))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun u => ‖u ^ 2 * Real.log u * layerKernel (u ^ 2)‖) ?_ ?_ hint_u.norm ?_
        · exact Eventually.of_forall fun M =>
            hint_u.aestronglyMeasurable.indicator measurableSet_Ioo
        · exact Eventually.of_forall fun M => Eventually.of_forall fun u =>
            norm_indicator_le_norm_self _ u
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop u] with M hM
          rw [indicator_of_mem (show u ∈ Ioo (0 : ℝ) M from ⟨hu, hM⟩)]
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M _
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    have h2 : Tendsto (fun M : ℝ => -(Real.sqrt Real.pi / 12) +
        1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) + kernelLogAntideriv2 M) atTop
        (𝓝 (-(Real.sqrt Real.pi / 12))) := by
      have hexp : Tendsto (fun M : ℝ => Real.exp (-M ^ 2 / 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun M : ℝ => M ^ 2 / 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
        refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).congr fun M => ?_
        simp only [Function.comp_apply]; congr 1; ring
      have hz1 : Tendsto (fun M : ℝ => 1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using hexp.const_mul (1 / 3 : ℝ))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le))]
        linarith [integral_Ioi_exp_neg_sq_le M hM]
      have hz2 : Tendsto kernelLogAntideriv2 atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using hexp.const_mul (4000 : ℝ))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        exact abs_kernelLogAntideriv2_le hM
      simpa using (tendsto_const_nhds.add hz1).add hz2
    have heq : (fun M : ℝ => ∫ u in Ioo (0 : ℝ) M, u ^ 2 * Real.log u * layerKernel (u ^ 2))
        =ᶠ[atTop] fun M => -(Real.sqrt Real.pi / 12) +
          1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) + kernelLogAntideriv2 M := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have h := integral_Ioo_sq_log_inv_layerKernel_sq M hM
      dsimp only [uSqLogInvKernel] at h
      have hc : ∫ u in Ioo (0 : ℝ) M, u ^ 2 * Real.log (1 / u) * layerKernel (u ^ 2) =
          -(∫ u in Ioo (0 : ℝ) M, u ^ 2 * Real.log u * layerKernel (u ^ 2)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
        rw [one_div, Real.log_inv]; ring
      linarith
    exact tendsto_nhds_unique h1 (h2.congr' heq.symm)
  have hchg : ∫ ξ in Ioi (0 : ℝ), layerKernel ξ * Real.sqrt ξ * Real.log ξ =
      4 * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * layerKernel (u ^ 2) := by
    have hlim : ∀ M : ℝ, 0 < M →
        ∫ ξ in Ioo (0 : ℝ) (M ^ 2), layerKernel ξ * Real.sqrt ξ * Real.log ξ =
          4 * ∫ u in Ioo (0 : ℝ) M, u ^ 2 * Real.log u * layerKernel (u ^ 2) := by
      intro M hM
      have hint_xi : IntegrableOn (fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ)
          (Ioo (0 : ℝ) (M ^ 2)) := by
        have hm : Measurable fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ := by
          unfold layerKernel layerPolynomial; fun_prop
        refine Integrable.mono' ((integrableOn_Ioo_abs_log (sq_pos_of_pos hM)).const_mul
          (64 * M)) hm.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ξ)]
        have hk : |layerKernel ξ| ≤ 64 := (abs_layerKernel_nonneg_le hξ.1.le).trans (by
          have : Real.exp (-ξ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
          linarith)
        have hs : Real.sqrt ξ ≤ M := by
          calc Real.sqrt ξ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hξ.2.le
            _ = M := Real.sqrt_sq hM.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hk hs (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
      have hL := tendsto_integral_Ioo_left (sq_pos_of_pos hM) hint_xi
      have hR := (tendsto_integral_Ioo_left hM
        (integrableOn_Ioo_sq_log_layerKernel_sq M hM)).const_mul 4
      have hsq0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact sq_pos_of_pos (show 0 < ε from hε)
      have heq : (fun ε : ℝ => ∫ ξ in ε ^ 2..M ^ 2, layerKernel ξ * Real.sqrt ξ * Real.log ξ)
          =ᶠ[𝓝[>] 0] fun ε => 4 * ∫ u in ε..M, u ^ 2 * Real.log u * layerKernel (u ^ 2) := by
        filter_upwards [Ioo_mem_nhdsGT hM] with ε hε
        have hsub := intervalIntegral.integral_comp_mul_deriv'
          (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
          (g := fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ)
          (fun u _ => by convert hasDerivAt_pow 2 u using 1; norm_num)
          (by fun_prop : Continuous fun u : ℝ => 2 * u).continuousOn
          (by
            have hsub' : (fun u : ℝ => u ^ 2) '' uIcc ε M ⊆ Ioi (0 : ℝ) := by
              rintro _ ⟨u, hu, rfl⟩
              rw [uIcc_of_le hε.2.le] at hu
              exact sq_pos_of_pos (hε.1.trans_le hu.1)
            have hc : ContinuousOn (fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ)
                (Ioi (0 : ℝ)) := by
              have hk : Continuous layerKernel := by unfold layerKernel layerPolynomial; fun_prop
              exact (hk.continuousOn.mul Real.continuous_sqrt.continuousOn).mul
                (Real.continuousOn_log.mono fun ξ hξ => (show 0 < ξ from hξ).ne')
            exact hc.mono hsub')
        rw [← hsub, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hε.2.le] at hu
        have hu0 : 0 < u := hε.1.trans_le hu.1
        simp only [Function.comp_apply]
        rw [Real.sqrt_sq hu0.le, Real.log_pow]
        push_cast
        ring
      exact tendsto_nhds_unique ((hL.comp hsq0).congr' heq) hR
    have hint_xi_full : IntegrableOn (fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ)
        (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ)
          (Ioo (0 : ℝ) 1) := by
        have hm : Measurable fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ := by
          unfold layerKernel layerPolynomial; fun_prop
        refine Integrable.mono' ((integrableOn_Ioo_abs_log zero_lt_one).const_mul 64)
          hm.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ξ)]
        have hk : |layerKernel ξ| ≤ 64 := (abs_layerKernel_nonneg_le hξ.1.le).trans (by
          have : Real.exp (-ξ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
          linarith)
        have hs : Real.sqrt ξ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hξ.2.le
        have hprod : |layerKernel ξ| * Real.sqrt ξ ≤ 64 := by
          calc |layerKernel ξ| * Real.sqrt ξ ≤ 64 * 1 :=
                mul_le_mul hk hs (Real.sqrt_nonneg _) (by positivity)
            _ = 64 := mul_one 64
        exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      have h2 : IntegrableOn (fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ)
          (Ici (1 : ℝ)) := by
        have hm : Measurable fun ξ : ℝ => layerKernel ξ * Real.sqrt ξ * Real.log ξ := by
          unfold layerKernel layerPolynomial; fun_prop
        have hexp : IntegrableOn (fun ξ : ℝ => 64 * (ξ ^ 2 * Real.exp (-ξ / 2)))
            (Ici (1 : ℝ)) :=
          (integrableOn_Ici_pow_mul_exp_neg_half (n := 2) le_rfl).const_mul 64
        refine Integrable.mono' hexp hm.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun ξ hξ => ?_)
        have hξ1 : 1 ≤ ξ := hξ
        have hξ0 : 0 < ξ := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ξ),
          abs_of_nonneg (Real.log_nonneg hξ1)]
        have hl : Real.log ξ ≤ ξ := by linarith [Real.log_le_sub_one_of_pos hξ0]
        have hs : Real.sqrt ξ ≤ ξ := by
          have : ξ ≤ ξ ^ 2 := by nlinarith
          calc Real.sqrt ξ ≤ Real.sqrt (ξ ^ 2) := Real.sqrt_le_sqrt this
            _ = ξ := Real.sqrt_sq hξ0.le
        have hk := abs_layerKernel_nonneg_le hξ0.le
        have hprod : Real.sqrt ξ * Real.log ξ ≤ ξ ^ 2 := by
          calc Real.sqrt ξ * Real.log ξ ≤ ξ * ξ :=
                mul_le_mul hs hl (Real.log_nonneg hξ1) hξ0.le
            _ = ξ ^ 2 := by ring
        calc |layerKernel ξ| * Real.sqrt ξ * Real.log ξ
            = |layerKernel ξ| * (Real.sqrt ξ * Real.log ξ) := by ring
          _ ≤ (64 * Real.exp (-ξ / 2)) * ξ ^ 2 :=
              mul_le_mul hk hprod (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hξ1))
                (by positivity)
          _ = 64 * (ξ ^ 2 * Real.exp (-ξ / 2)) := by ring
      have hunion : Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) = Ioi (0 : ℝ) := Ioo_union_Ici_eq_Ioi zero_lt_one
      rw [← hunion]
      exact h1.union h2
    have hL : Tendsto (fun M : ℝ => ∫ ξ in Ioo (0 : ℝ) (M ^ 2),
        layerKernel ξ * Real.sqrt ξ * Real.log ξ) atTop
        (𝓝 (∫ ξ in Ioi (0 : ℝ), layerKernel ξ * Real.sqrt ξ * Real.log ξ)) := by
      have ht : Tendsto (fun R : ℝ => ∫ ξ in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) R).indicator (fun ξ => layerKernel ξ * Real.sqrt ξ * Real.log ξ) ξ) atTop
          (𝓝 (∫ ξ in Ioi (0 : ℝ), layerKernel ξ * Real.sqrt ξ * Real.log ξ)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun ξ => ‖layerKernel ξ * Real.sqrt ξ * Real.log ξ‖) ?_ ?_ hint_xi_full.norm ?_
        · exact Eventually.of_forall fun R =>
            hint_xi_full.aestronglyMeasurable.indicator measurableSet_Ioo
        · exact Eventually.of_forall fun R => Eventually.of_forall fun ξ =>
            norm_indicator_le_norm_self _ ξ
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ hξ => ?_)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop ξ] with R hR
          rw [indicator_of_mem (show ξ ∈ Ioo (0 : ℝ) R from ⟨hξ, hR⟩)]
      have hsq : Tendsto (fun M : ℝ => M ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      refine (ht.comp hsq).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M _
      simp only [Function.comp_apply, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hR : Tendsto (fun M : ℝ => 4 * ∫ u in Ioo (0 : ℝ) M,
        u ^ 2 * Real.log u * layerKernel (u ^ 2)) atTop
        (𝓝 (4 * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * layerKernel (u ^ 2))) := by
      have ht : Tendsto (fun M : ℝ => ∫ u in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) M).indicator (fun u => u ^ 2 * Real.log u * layerKernel (u ^ 2)) u) atTop
          (𝓝 (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * layerKernel (u ^ 2))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun u => ‖u ^ 2 * Real.log u * layerKernel (u ^ 2)‖) ?_ ?_ hint_u.norm ?_
        · exact Eventually.of_forall fun M =>
            hint_u.aestronglyMeasurable.indicator measurableSet_Ioo
        · exact Eventually.of_forall fun M => Eventually.of_forall fun u =>
            norm_indicator_le_norm_self _ u
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop u] with M hM
          rw [indicator_of_mem (show u ∈ Ioo (0 : ℝ) M from ⟨hu, hM⟩)]
      refine (ht.const_mul 4).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M _
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact (hlim M hM).symm
  rw [hchg, hlim_u]
  ring

private theorem integral_Ioo_scale {g : ℝ → ℝ} {w₀ β : ℝ} (hw₀ : 0 < w₀) (hβ : 0 < β) :
    ∫ w in Ioo (0 : ℝ) w₀, g (Real.sqrt β * w) =
      Real.sqrt β⁻¹ * ∫ u in Ioo (0 : ℝ) (Real.sqrt β * w₀), g u := by
  rw [Real.sqrt_inv]
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hw₀.le,
    ← intervalIntegral.integral_of_le (mul_pos hsβ hw₀).le,
    intervalIntegral.integral_comp_mul_left g hsβ.ne', mul_zero, smul_eq_mul]

private theorem integrableOn_Ioo_w_log_kernel {w₀ β : ℝ} (hw₀ : 0 < w₀) (hβ : 0 < β) :
    IntegrableOn (wLogInvKernel β) (Ioo (0 : ℝ) w₀) := by
  unfold wLogInvKernel
  have hm : Measurable fun w : ℝ => w * Real.log (1 / w) * layerKernel (β * w ^ 2) := by
    have hk : Continuous fun w : ℝ => layerKernel (β * w ^ 2) := by
      unfold layerKernel layerPolynomial; fun_prop
    exact (measurable_id.mul (Real.measurable_log.comp (measurable_const.div measurable_id))).mul
      hk.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable (64 * (1 + w₀ ^ 2)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun w hw => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |w * Real.log (1 / w)| ≤ 1 + w₀ ^ 2 := by
    rw [one_div, Real.log_inv, mul_neg, abs_neg]
    exact (abs_mul_log_le hw.1).trans (by nlinarith [hw.1, hw.2])
  have h2 : |layerKernel (β * w ^ 2)| ≤ 64 := by
    have hk := abs_layerKernel_nonneg_le (mul_nonneg hβ.le (sq_nonneg w))
    exact hk.trans (by
      have : Real.exp (-(β * w ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w])
      linarith)
  calc |w * Real.log (1 / w)| * |layerKernel (β * w ^ 2)|
      ≤ (1 + w₀ ^ 2) * 64 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 64 * (1 + w₀ ^ 2) := by ring

private theorem integrableOn_Ioo_wsq_log_kernel {w₀ β : ℝ} (hw₀ : 0 < w₀) (hβ : 0 < β) :
    IntegrableOn (wSqLogInvKernel β) (Ioo (0 : ℝ) w₀) := by
  unfold wSqLogInvKernel
  have hm : Measurable fun w : ℝ => w ^ 2 * Real.log (1 / w) * layerKernel (β * w ^ 2) := by
    have hk : Continuous fun w : ℝ => layerKernel (β * w ^ 2) := by
      unfold layerKernel layerPolynomial; fun_prop
    exact ((measurable_id.pow_const 2).mul
      (Real.measurable_log.comp (measurable_const.div measurable_id))).mul hk.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable (64 * w₀ * (1 + w₀ ^ 2)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun w hw => ?_)
  have heq : w ^ 2 * Real.log (1 / w) * layerKernel (β * w ^ 2) =
      w * (w * Real.log (1 / w)) * layerKernel (β * w ^ 2) := by ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw.1]
  have h1 : |w * Real.log (1 / w)| ≤ 1 + w₀ ^ 2 := by
    rw [one_div, Real.log_inv, mul_neg, abs_neg]
    exact (abs_mul_log_le hw.1).trans (by nlinarith [hw.1, hw.2])
  have h2 : |layerKernel (β * w ^ 2)| ≤ 64 := by
    have hk := abs_layerKernel_nonneg_le (mul_nonneg hβ.le (sq_nonneg w))
    exact hk.trans (by
      have : Real.exp (-(β * w ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w])
      linarith)
  have h3 := mul_le_mul hw.2.le h1 (abs_nonneg _) hw₀.le
  calc w * |w * Real.log (1 / w)| * |layerKernel (β * w ^ 2)|
      ≤ w₀ * (1 + w₀ ^ 2) * 64 := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    _ = 64 * w₀ * (1 + w₀ ^ 2) := by ring

private theorem scaled_basis_integrals {w₀ β : ℝ} (hw₀ : 0 < w₀) (hβ : 0 < β) :
    let M := Real.sqrt β * w₀
    (∫ w in Ioo (0 : ℝ) w₀, layerKernel (β * w ^ 2)) = Real.sqrt β⁻¹ * kernelAntideriv0 M ∧
    (∫ w in Ioo (0 : ℝ) w₀, w * layerKernel (β * w ^ 2)) = β⁻¹ * kernelAntideriv1 M ∧
    (∫ w in Ioo (0 : ℝ) w₀, w ^ 2 * layerKernel (β * w ^ 2)) =
      β⁻¹ * Real.sqrt β⁻¹ * kernelAntideriv2 M ∧
    (∫ w in Ioo (0 : ℝ) w₀, wLogInvKernel β w) =
      β⁻¹ * (Real.log β / 2 * kernelAntideriv1 M - 1 / 12 - kernelLogAntideriv1 M) ∧
    (∫ w in Ioo (0 : ℝ) w₀, wSqLogInvKernel β w) =
      β⁻¹ * Real.sqrt β⁻¹ * (Real.log β / 2 * kernelAntideriv2 M +
        Real.sqrt Real.pi / 12 - 1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) -
        kernelLogAntideriv2 M) := by
  intro M
  unfold wLogInvKernel wSqLogInvKernel
  rw [← Real.log_sqrt hβ.le, Real.sqrt_inv, ← mul_inv]
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hM : 0 < M := mul_pos hsβ hw₀
  have h0 : ∫ w in Ioo (0 : ℝ) w₀, layerKernel (β * w ^ 2) =
      (Real.sqrt β)⁻¹ * kernelAntideriv0 M := by
    have h := integral_Ioo_scale (g := fun u => layerKernel (u ^ 2)) hw₀ hβ
    rw [Real.sqrt_inv, integral_Ioo_layerKernel_sq M hM] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioo fun w _ => ?_
    rw [mul_pow, Real.sq_sqrt hβ.le]
  have h1 : ∫ w in Ioo (0 : ℝ) w₀, w * layerKernel (β * w ^ 2) = β⁻¹ * kernelAntideriv1 M := by
    have h := integral_Ioo_scale (g := fun u => u * layerKernel (u ^ 2)) hw₀ hβ
    rw [Real.sqrt_inv, integral_Ioo_mul_layerKernel_sq M hM] at h
    have hcongr : ∫ w in Ioo (0 : ℝ) w₀, w * layerKernel (β * w ^ 2) =
        (Real.sqrt β)⁻¹ * ∫ w in Ioo (0 : ℝ) w₀,
          (Real.sqrt β * w) * layerKernel ((Real.sqrt β * w) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun w _ => ?_
      rw [mul_pow, Real.sq_sqrt hβ.le]
      field_simp [hsβ.ne']
    rw [hcongr, h, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hβ.le]
  have h2 : ∫ w in Ioo (0 : ℝ) w₀, w ^ 2 * layerKernel (β * w ^ 2) =
      (β * Real.sqrt β)⁻¹ * kernelAntideriv2 M := by
    have h := integral_Ioo_scale (g := fun u => u ^ 2 * layerKernel (u ^ 2)) hw₀ hβ
    rw [Real.sqrt_inv, integral_Ioo_sq_mul_layerKernel_sq M hM] at h
    have hcongr : ∫ w in Ioo (0 : ℝ) w₀, w ^ 2 * layerKernel (β * w ^ 2) =
        β⁻¹ * ∫ w in Ioo (0 : ℝ) w₀,
          (Real.sqrt β * w) ^ 2 * layerKernel ((Real.sqrt β * w) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun w _ => ?_
      rw [mul_pow, Real.sq_sqrt hβ.le]
      field_simp [hβ.ne']
    rw [hcongr, h, ← mul_assoc, ← mul_inv]
  have hL1 : ∫ w in Ioo (0 : ℝ) w₀, w * Real.log (1 / w) * layerKernel (β * w ^ 2) =
      β⁻¹ * (Real.log (Real.sqrt β) * kernelAntideriv1 M - 1 / 12 - kernelLogAntideriv1 M) := by
    have hsplit : EqOn (fun w : ℝ => w * Real.log (1 / w) * layerKernel (β * w ^ 2))
        (fun w : ℝ => Real.log (Real.sqrt β) * (w * layerKernel (β * w ^ 2)) +
          (Real.sqrt β)⁻¹ * ((Real.sqrt β * w) * Real.log (1 / (Real.sqrt β * w)) *
            layerKernel ((Real.sqrt β * w) ^ 2))) (Ioo 0 w₀) := by
      intro w hw
      dsimp only
      rw [mul_pow, Real.sq_sqrt hβ.le, one_div, Real.log_inv, one_div, Real.log_inv,
        Real.log_mul hsβ.ne' hw.1.ne']
      field_simp [hsβ.ne']
      ring
    have hintA : IntegrableOn (fun w : ℝ =>
        Real.log (Real.sqrt β) * (w * layerKernel (β * w ^ 2))) (Ioo (0 : ℝ) w₀) := by
      have hc : Continuous fun w : ℝ => Real.log (Real.sqrt β) * (w * layerKernel (β * w ^ 2)) := by
        unfold layerKernel layerPolynomial; fun_prop
      exact (hc.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hintB : IntegrableOn (fun w : ℝ =>
        (Real.sqrt β)⁻¹ * ((Real.sqrt β * w) * Real.log (1 / (Real.sqrt β * w)) *
          layerKernel ((Real.sqrt β * w) ^ 2))) (Ioo (0 : ℝ) w₀) := by
      refine ((integrableOn_Ioo_w_log_kernel hw₀ hβ).sub hintA).congr_fun (fun w hw => ?_)
        measurableSet_Ioo
      simp only [Pi.sub_apply, wLogInvKernel]
      linarith [hsplit hw]
    have hsc := integral_Ioo_scale (g := uLogInvKernel) hw₀ hβ
    rw [Real.sqrt_inv, integral_Ioo_mul_log_inv_layerKernel_sq M hM] at hsc
    dsimp only [uLogInvKernel] at hsc
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add hintA hintB,
      integral_const_mul, integral_const_mul, h1, hsc, ← mul_assoc (Real.sqrt β)⁻¹, ← mul_inv,
      Real.mul_self_sqrt hβ.le]
    ring
  have hL2 : ∫ w in Ioo (0 : ℝ) w₀, w ^ 2 * Real.log (1 / w) * layerKernel (β * w ^ 2) =
      (β * Real.sqrt β)⁻¹ * (Real.log (Real.sqrt β) * kernelAntideriv2 M +
        Real.sqrt Real.pi / 12 - 1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) -
        kernelLogAntideriv2 M) := by
    have hsplit : EqOn (fun w : ℝ => w ^ 2 * Real.log (1 / w) * layerKernel (β * w ^ 2))
        (fun w : ℝ => Real.log (Real.sqrt β) * (w ^ 2 * layerKernel (β * w ^ 2)) +
          β⁻¹ * ((Real.sqrt β * w) ^ 2 * Real.log (1 / (Real.sqrt β * w)) *
            layerKernel ((Real.sqrt β * w) ^ 2))) (Ioo 0 w₀) := by
      intro w hw
      dsimp only
      rw [mul_pow, Real.sq_sqrt hβ.le, one_div, Real.log_inv, one_div, Real.log_inv,
        Real.log_mul hsβ.ne' hw.1.ne']
      field_simp [hβ.ne']
      ring
    have hintA : IntegrableOn (fun w : ℝ =>
        Real.log (Real.sqrt β) * (w ^ 2 * layerKernel (β * w ^ 2))) (Ioo (0 : ℝ) w₀) := by
      have hc : Continuous fun w : ℝ =>
          Real.log (Real.sqrt β) * (w ^ 2 * layerKernel (β * w ^ 2)) := by
        unfold layerKernel layerPolynomial; fun_prop
      exact (hc.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hintB : IntegrableOn (fun w : ℝ =>
        β⁻¹ * ((Real.sqrt β * w) ^ 2 * Real.log (1 / (Real.sqrt β * w)) *
          layerKernel ((Real.sqrt β * w) ^ 2))) (Ioo (0 : ℝ) w₀) := by
      refine ((integrableOn_Ioo_wsq_log_kernel hw₀ hβ).sub hintA).congr_fun (fun w hw => ?_)
        measurableSet_Ioo
      simp only [Pi.sub_apply, wSqLogInvKernel]
      linarith [hsplit hw]
    have hsc := integral_Ioo_scale (g := uSqLogInvKernel) hw₀ hβ
    rw [Real.sqrt_inv, integral_Ioo_sq_log_inv_layerKernel_sq M hM] at hsc
    dsimp only [uSqLogInvKernel] at hsc
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add hintA hintB,
      integral_const_mul, integral_const_mul, h2, hsc, ← mul_assoc β⁻¹, ← mul_inv]
    ring
  exact ⟨h0, h1, h2, hL1, hL2⟩

theorem asymptotic_w_bound {F : ℝ → ℝ} {w₀ A₀ A₁ A₂ B₁ B₂ C_E β : ℝ}
    (hw₀ : 0 < w₀) (hCE : 0 ≤ C_E) (hβ : 0 < β)
    (hFmeas : AEStronglyMeasurable F (volume.restrict (Ioo (0 : ℝ) w₀)))
    (hF : ∀ w ∈ Ioo (0 : ℝ) w₀,
      |F w - (A₀ + A₁ * w + A₂ * w ^ 2 + (B₁ * w + B₂ * w ^ 2) * Real.log (1 / w))| ≤
        C_E * (w ^ 2 * Real.sqrt w)) :
    |Real.sqrt β * (12 * β * (∫ w in Ioo (0 : ℝ) w₀, F w * layerKernel (β * w ^ 2)) + B₁) -
        Real.sqrt Real.pi * B₂| ≤
      48000 * (|A₀| * β + |A₁| * Real.sqrt β + |A₂| +
        |B₁| * (Real.sqrt β * (|Real.log β / 2| + 1)) +
        |B₂| * (|Real.log β / 2| + 2)) * Real.exp (-(β * w₀ ^ 2) / 2) +
      3072 * C_E * Real.sqrt (Real.sqrt β⁻¹) := by
  rw [← Real.log_sqrt hβ.le, Real.sqrt_inv, Real.sqrt_inv, ← div_eq_mul_inv]
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hssβ : 0 < Real.sqrt (Real.sqrt β) := Real.sqrt_pos.mpr hsβ
  let M : ℝ := Real.sqrt β * w₀
  have hM : 0 < M := mul_pos hsβ hw₀
  have hMsq : M ^ 2 = β * w₀ ^ 2 := by simp only [M]; rw [mul_pow, Real.sq_sqrt hβ.le]
  let P : ℝ → ℝ := fun w =>
    A₀ + A₁ * w + A₂ * w ^ 2 + (B₁ * w + B₂ * w ^ 2) * Real.log (1 / w)
  let E : ℝ → ℝ := fun w => F w - P w
  obtain ⟨hI0, hI1, hI2, hIL1, hIL2⟩ := scaled_basis_integrals hw₀ hβ
  dsimp only [wLogInvKernel, wSqLogInvKernel] at hIL1 hIL2
  rw [Real.sqrt_inv] at hI0
  rw [Real.sqrt_inv, ← mul_inv] at hI2
  rw [← Real.log_sqrt hβ.le] at hIL1
  rw [← Real.log_sqrt hβ.le, Real.sqrt_inv, ← mul_inv] at hIL2
  have hk_cont : Continuous fun w : ℝ => layerKernel (β * w ^ 2) := by
    unfold layerKernel layerPolynomial; fun_prop
  have hint0 : IntegrableOn (fun w : ℝ => A₀ * layerKernel (β * w ^ 2)) (Ioo (0 : ℝ) w₀) :=
    ((continuous_const.mul hk_cont).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint1 : IntegrableOn (fun w : ℝ => A₁ * (w * layerKernel (β * w ^ 2))) (Ioo (0 : ℝ) w₀) :=
    ((continuous_const.mul (continuous_id.mul hk_cont)).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun w : ℝ => A₂ * (w ^ 2 * layerKernel (β * w ^ 2)))
      (Ioo (0 : ℝ) w₀) :=
    ((continuous_const.mul ((continuous_pow 2).mul hk_cont)).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hintL1 := (integrableOn_Ioo_w_log_kernel hw₀ hβ).const_mul B₁
  have hintL2 := (integrableOn_Ioo_wsq_log_kernel hw₀ hβ).const_mul B₂
  dsimp only [wLogInvKernel] at hintL1
  dsimp only [wSqLogInvKernel] at hintL2
  have hPmeas : Measurable P := by
    unfold P
    exact (((measurable_const.add (measurable_const.mul measurable_id)).add
      (measurable_const.mul (measurable_id.pow_const 2))).add
      (((measurable_const.mul measurable_id).add
        (measurable_const.mul (measurable_id.pow_const 2))).mul
        (Real.measurable_log.comp (measurable_const.div measurable_id))))
  have hintE : IntegrableOn (fun w : ℝ => E w * layerKernel (β * w ^ 2)) (Ioo (0 : ℝ) w₀) := by
    refine Integrable.of_bound ((hFmeas.sub hPmeas.aestronglyMeasurable).mul
      hk_cont.aestronglyMeasurable) (C_E * (w₀ ^ 2 * Real.sqrt w₀) * 64) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |E w| ≤ C_E * (w₀ ^ 2 * Real.sqrt w₀) :=
      (hF w hw).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hw.1.le hw.2.le 2) (Real.sqrt_le_sqrt hw.2.le)
          (Real.sqrt_nonneg _) (sq_nonneg w₀)) hCE)
    have h2 : |layerKernel (β * w ^ 2)| ≤ 64 :=
      (abs_layerKernel_nonneg_le (mul_nonneg hβ.le (sq_nonneg w))).trans (by
        have : Real.exp (-(β * w ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w])
        linarith)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hFdecomp : ∫ w in Ioo (0 : ℝ) w₀, F w * layerKernel (β * w ^ 2) =
      (∫ w in Ioo (0 : ℝ) w₀, A₀ * layerKernel (β * w ^ 2)) +
      (∫ w in Ioo (0 : ℝ) w₀, A₁ * (w * layerKernel (β * w ^ 2))) +
      (∫ w in Ioo (0 : ℝ) w₀, A₂ * (w ^ 2 * layerKernel (β * w ^ 2))) +
      (∫ w in Ioo (0 : ℝ) w₀, B₁ * (w * Real.log (1 / w) * layerKernel (β * w ^ 2))) +
      (∫ w in Ioo (0 : ℝ) w₀, B₂ * (w ^ 2 * Real.log (1 / w) * layerKernel (β * w ^ 2))) +
      (∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2)) := by
    have hpt : EqOn (fun w : ℝ => F w * layerKernel (β * w ^ 2))
        (fun w : ℝ => A₀ * layerKernel (β * w ^ 2) + A₁ * (w * layerKernel (β * w ^ 2)) +
          A₂ * (w ^ 2 * layerKernel (β * w ^ 2)) +
          B₁ * (w * Real.log (1 / w) * layerKernel (β * w ^ 2)) +
          B₂ * (w ^ 2 * Real.log (1 / w) * layerKernel (β * w ^ 2)) +
          E w * layerKernel (β * w ^ 2)) (Ioo 0 w₀) := fun w _ => by simp only [E, P]; ring
    have hint01 : IntegrableOn (fun w : ℝ =>
        A₀ * layerKernel (β * w ^ 2) + A₁ * (w * layerKernel (β * w ^ 2))) (Ioo (0 : ℝ) w₀) :=
      hint0.add hint1
    have hint012 : IntegrableOn (fun w : ℝ =>
        A₀ * layerKernel (β * w ^ 2) + A₁ * (w * layerKernel (β * w ^ 2)) +
        A₂ * (w ^ 2 * layerKernel (β * w ^ 2))) (Ioo (0 : ℝ) w₀) := hint01.add hint2
    have hint012L1 : IntegrableOn (fun w : ℝ =>
        A₀ * layerKernel (β * w ^ 2) + A₁ * (w * layerKernel (β * w ^ 2)) +
        A₂ * (w ^ 2 * layerKernel (β * w ^ 2)) +
        B₁ * (w * Real.log (1 / w) * layerKernel (β * w ^ 2))) (Ioo (0 : ℝ) w₀) :=
      hint012.add hintL1
    have hint012L1L2 : IntegrableOn (fun w : ℝ =>
        A₀ * layerKernel (β * w ^ 2) + A₁ * (w * layerKernel (β * w ^ 2)) +
        A₂ * (w ^ 2 * layerKernel (β * w ^ 2)) +
        B₁ * (w * Real.log (1 / w) * layerKernel (β * w ^ 2)) +
        B₂ * (w ^ 2 * Real.log (1 / w) * layerKernel (β * w ^ 2))) (Ioo (0 : ℝ) w₀) :=
      hint012L1.add hintL2
    rw [setIntegral_congr_fun measurableSet_Ioo hpt,
      integral_add hint012L1L2 hintE, integral_add hint012L1 hintL2,
      integral_add hint012 hintL1, integral_add hint01 hint2, integral_add hint0 hint1]
  rw [hFdecomp, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, hI0, hI1, hI2, hIL1, hIL2]
  have halg : Real.sqrt β * (12 * β *
        (A₀ * ((Real.sqrt β)⁻¹ * kernelAntideriv0 M) +
          A₁ * (β⁻¹ * kernelAntideriv1 M) +
          A₂ * ((β * Real.sqrt β)⁻¹ * kernelAntideriv2 M) +
          B₁ * (β⁻¹ * (Real.log (Real.sqrt β) * kernelAntideriv1 M - 1 / 12 -
            kernelLogAntideriv1 M)) +
          B₂ * ((β * Real.sqrt β)⁻¹ * (Real.log (Real.sqrt β) * kernelAntideriv2 M +
            Real.sqrt Real.pi / 12 - 1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) -
            kernelLogAntideriv2 M)) +
          (∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2))) + B₁) -
        Real.sqrt Real.pi * B₂ =
      12 * β * A₀ * kernelAntideriv0 M +
      12 * Real.sqrt β * A₁ * kernelAntideriv1 M +
      12 * A₂ * kernelAntideriv2 M +
      12 * Real.sqrt β * B₁ * (Real.log (Real.sqrt β) * kernelAntideriv1 M -
        kernelLogAntideriv1 M) +
      12 * B₂ * (Real.log (Real.sqrt β) * kernelAntideriv2 M -
        1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) - kernelLogAntideriv2 M) +
      12 * (β * Real.sqrt β) * (∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2)) := by
    field_simp [hβ.ne', hsβ.ne']
    ring
  rw [halg]
  set E_exp := Real.exp (-(β * w₀ ^ 2) / 2)
  have hEexp_pos : 0 < E_exp := Real.exp_pos _
  have b0 : |kernelAntideriv0 M| ≤ 2000 * E_exp := by
    simpa only [E_exp, hMsq, neg_div] using abs_kernelAntideriv0_le M
  have b1 : |kernelAntideriv1 M| ≤ 2000 * E_exp := by
    simpa only [E_exp, hMsq, neg_div] using abs_kernelAntideriv1_le M
  have b2 : |kernelAntideriv2 M| ≤ 2000 * E_exp := by
    simpa only [E_exp, hMsq, neg_div] using abs_kernelAntideriv2_le M
  have bl1 : |kernelLogAntideriv1 M| ≤ 4000 * E_exp := by
    simpa only [E_exp, hMsq, neg_div] using abs_kernelLogAntideriv1_le hM
  have bl2 : |kernelLogAntideriv2 M| ≤ 4000 * E_exp := by
    simpa only [E_exp, hMsq, neg_div] using abs_kernelLogAntideriv2_le hM
  have bg : ∫ u in Ioi M, Real.exp (-u ^ 2) ≤ 2 * E_exp := by
    simpa only [E_exp, hMsq, neg_div] using integral_Ioi_exp_neg_sq_le M hM
  have bg0 : 0 ≤ ∫ u in Ioi M, Real.exp (-u ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  have bE := integral_Ioo_remainder_le hCE hβ hF
  rw [Real.sqrt_inv, Real.sqrt_inv] at bE
  have bE' : |∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2)| ≤
      256 * C_E / (β * Real.sqrt β * Real.sqrt (Real.sqrt β)) := by
    refine bE.trans (le_of_eq ?_)
    field_simp [hβ.ne', hsβ.ne', hssβ.ne']
  have ht0 : |12 * β * A₀ * kernelAntideriv0 M| ≤ 48000 * (|A₀| * β) * E_exp := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos hβ]
    have hm := mul_le_mul_of_nonneg_left b0 (by positivity : 0 ≤ 12 * β * |A₀|)
    linarith [mul_nonneg (mul_nonneg (abs_nonneg A₀) hβ.le) hEexp_pos.le]
  have ht1 : |12 * Real.sqrt β * A₁ * kernelAntideriv1 M| ≤
      48000 * (|A₁| * Real.sqrt β) * E_exp := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos hsβ]
    have hm := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 12 * Real.sqrt β * |A₁|)
    linarith [mul_nonneg (mul_nonneg (abs_nonneg A₁) hsβ.le) hEexp_pos.le]
  have ht2 : |12 * A₂ * kernelAntideriv2 M| ≤ 48000 * |A₂| * E_exp := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have hm := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 12 * |A₂|)
    linarith [mul_nonneg (abs_nonneg A₂) hEexp_pos.le]
  have ht3 : |12 * Real.sqrt β * B₁ * (Real.log (Real.sqrt β) * kernelAntideriv1 M -
        kernelLogAntideriv1 M)| ≤
      48000 * (|B₁| * (Real.sqrt β * (|Real.log (Real.sqrt β)| + 1))) * E_exp := by
    have hin : |Real.log (Real.sqrt β) * kernelAntideriv1 M - kernelLogAntideriv1 M| ≤
        4000 * (|Real.log (Real.sqrt β)| + 1) * E_exp := by
      have t := abs_sub (Real.log (Real.sqrt β) * kernelAntideriv1 M) (kernelLogAntideriv1 M)
      rw [abs_mul] at t
      have hm := mul_le_mul_of_nonneg_left b1 (abs_nonneg (Real.log (Real.sqrt β)))
      have hp : 0 ≤ |Real.log (Real.sqrt β)| * E_exp := mul_nonneg (abs_nonneg _) hEexp_pos.le
      linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos hsβ]
    have hm := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 12 * Real.sqrt β * |B₁|)
    linarith
  have ht4 : |12 * B₂ * (Real.log (Real.sqrt β) * kernelAntideriv2 M -
        1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) - kernelLogAntideriv2 M)| ≤
      48000 * (|B₂| * (|Real.log (Real.sqrt β)| + 2)) * E_exp := by
    have hin : |Real.log (Real.sqrt β) * kernelAntideriv2 M -
        1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) - kernelLogAntideriv2 M| ≤
        4000 * (|Real.log (Real.sqrt β)| + 2) * E_exp := by
      have t1 := abs_sub (Real.log (Real.sqrt β) * kernelAntideriv2 M -
        1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2))) (kernelLogAntideriv2 M)
      have t2 := abs_sub (Real.log (Real.sqrt β) * kernelAntideriv2 M)
        (1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_of_nonneg bg0] at t2
      have hm := mul_le_mul_of_nonneg_left b2 (abs_nonneg (Real.log (Real.sqrt β)))
      have hp : 0 ≤ |Real.log (Real.sqrt β)| * E_exp := mul_nonneg (abs_nonneg _) hEexp_pos.le
      linarith
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have hm := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 12 * |B₂|)
    linarith
  have ht5 : |12 * (β * Real.sqrt β) *
        (∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2))| ≤
      3072 * C_E / Real.sqrt (Real.sqrt β) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 12 * (β * Real.sqrt β))]
    calc 12 * (β * Real.sqrt β) * |∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2)|
        ≤ 12 * (β * Real.sqrt β) *
          (256 * C_E / (β * Real.sqrt β * Real.sqrt (Real.sqrt β))) :=
          mul_le_mul_of_nonneg_left bE' (by positivity)
      _ = 3072 * C_E / Real.sqrt (Real.sqrt β) := by
          field_simp [hβ.ne', hsβ.ne', hssβ.ne']
          ring
  have hsum := abs_add_le
    (12 * β * A₀ * kernelAntideriv0 M + 12 * Real.sqrt β * A₁ * kernelAntideriv1 M +
      12 * A₂ * kernelAntideriv2 M +
      12 * Real.sqrt β * B₁ * (Real.log (Real.sqrt β) * kernelAntideriv1 M -
        kernelLogAntideriv1 M) +
      12 * B₂ * (Real.log (Real.sqrt β) * kernelAntideriv2 M -
        1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) - kernelLogAntideriv2 M))
    (12 * (β * Real.sqrt β) * (∫ w in Ioo (0 : ℝ) w₀, E w * layerKernel (β * w ^ 2)))
  have hsum1 := abs_add_le
    (12 * β * A₀ * kernelAntideriv0 M + 12 * Real.sqrt β * A₁ * kernelAntideriv1 M +
      12 * A₂ * kernelAntideriv2 M +
      12 * Real.sqrt β * B₁ * (Real.log (Real.sqrt β) * kernelAntideriv1 M -
        kernelLogAntideriv1 M))
    (12 * B₂ * (Real.log (Real.sqrt β) * kernelAntideriv2 M -
      1 / 6 * (∫ u in Ioi M, Real.exp (-u ^ 2)) - kernelLogAntideriv2 M))
  have hsum2 := abs_add_le
    (12 * β * A₀ * kernelAntideriv0 M + 12 * Real.sqrt β * A₁ * kernelAntideriv1 M +
      12 * A₂ * kernelAntideriv2 M)
    (12 * Real.sqrt β * B₁ * (Real.log (Real.sqrt β) * kernelAntideriv1 M -
      kernelLogAntideriv1 M))
  have hsum3 := abs_add_le
    (12 * β * A₀ * kernelAntideriv0 M + 12 * Real.sqrt β * A₁ * kernelAntideriv1 M)
    (12 * A₂ * kernelAntideriv2 M)
  have hsum4 := abs_add_le
    (12 * β * A₀ * kernelAntideriv0 M) (12 * Real.sqrt β * A₁ * kernelAntideriv1 M)
  linarith

private theorem hasDerivAt_two_mul_psi {t : ℝ} (ht : t < 1) :
    HasDerivAt twoMulPsi (2 * t / (1 - t)) t := by
  unfold twoMulPsi
  have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    have h : HasDerivAt (fun x : ℝ => 1 - x) _ t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    convert h using 1; ring
  have hl : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
    have h : HasDerivAt (fun x : ℝ => Real.log (1 - x)) _ t := hsub.log h1t
    convert h using 1; ring
  have h : HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x)) _ t :=
    (hl.neg.sub (hasDerivAt_id t)).const_mul 2
  convert h using 1
  field_simp [h1t]; ring

private theorem two_mul_psi_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q ^ 2 ≤ 2 * (-Real.log (1 - q) - q) := by
  have hder : ∀ t ∈ Icc (0 : ℝ) q,
      HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x) - x ^ 2)
        (2 * t ^ 2 / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have h : HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x) - x ^ 2) _ t :=
      (hasDerivAt_two_mul_psi (ht.2.trans_lt hq1)).sub (hasDerivAt_pow 2 t)
    convert h using 1
    norm_num
    field_simp [h1t]; ring
  have hmono : MonotoneOn (fun x : ℝ => 2 * (-Real.log (1 - x) - x) - x ^ 2) (Icc 0 q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 q) ?_ ?_ ?_
    · have hl : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Icc 0 q) :=
        Real.continuousOn_log.comp (by fun_prop : ContinuousOn (fun x : ℝ => 1 - x) (Icc 0 q))
          fun x hx => ne_of_gt (by linarith [hx.2])
      exact ((hl.neg.sub continuousOn_id).const_mul 2).sub (continuousOn_id.pow 2)
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 q := interior_subset ht
      rw [(hder t ht').deriv]
      have : 0 < 1 - t := by linarith [ht'.2]
      positivity
  have hle := hmono ⟨le_rfl, hq0.le⟩ ⟨hq0.le, le_rfl⟩ hq0.le
  simp only [sub_zero, Real.log_one, neg_zero, mul_zero, zero_pow two_ne_zero] at hle
  linarith

private theorem deSitterVolScale_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q ≤ deSitterVolScale q := by
  rw [deSitterVolScale]
  calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq0.le).symm
    _ ≤ Real.sqrt (2 * (-Real.log (1 - q) - q)) := Real.sqrt_le_sqrt (two_mul_psi_pos hq0 hq1)

private theorem deSitterVolScale_le {q q₀ : ℝ} (hq0 : 0 < q) (hqq₀ : q ≤ q₀) (hq₀1 : q₀ < 1) :
    deSitterVolScale q ≤ q * Real.sqrt (1 - q₀)⁻¹ := by
  rw [Real.sqrt_inv, ← div_eq_mul_inv]
  have h1q₀ : 0 < 1 - q₀ := by linarith
  have hder : ∀ t ∈ Icc (0 : ℝ) q,
      HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x)) (2 * t / (1 - t)) t :=
    fun t ht => hasDerivAt_two_mul_psi ((ht.2.trans hqq₀).trans_lt hq₀1)
  have hcont : ContinuousOn (fun t : ℝ => 2 * t / (1 - t)) (uIcc 0 q) := by
    rw [uIcc_of_le hq0.le]
    exact ContinuousOn.div (f := fun t : ℝ => 2 * t) (g := fun t : ℝ => 1 - t)
      (by fun_prop) (by fun_prop) fun t ht => ne_of_gt (by linarith [ht.2])
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hder t (by rwa [uIcc_of_le hq0.le] at ht)) hcont.intervalIntegrable
  simp only [sub_zero, Real.log_one, neg_zero, mul_zero] at hint
  have hle : ∀ t ∈ Icc (0 : ℝ) q, 2 * t / (1 - t) ≤ 2 / (1 - q₀) * t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    calc 2 * t / (1 - t) ≤ 2 * t / (1 - q₀) :=
          div_le_div_of_nonneg_left (by positivity) h1q₀ (by linarith [ht.2])
      _ = 2 / (1 - q₀) * t := by ring
  have hup := intervalIntegral.integral_mono_on (μ := volume) hq0.le hcont.intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ => 2 / (1 - q₀) * t).intervalIntegrable 0 q) hle
  have heval : ∫ t in (0 : ℝ)..q, 2 / (1 - q₀) * t = q ^ 2 / (1 - q₀) := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hpsi : 2 * (-Real.log (1 - q) - q) ≤ q ^ 2 / (1 - q₀) := by linarith
  rw [deSitterVolScale]
  calc Real.sqrt (2 * (-Real.log (1 - q) - q))
      ≤ Real.sqrt (q ^ 2 / (1 - q₀)) := Real.sqrt_le_sqrt hpsi
    _ = Real.sqrt (q ^ 2) / Real.sqrt (1 - q₀) := Real.sqrt_div (sq_nonneg q) (1 - q₀)
    _ = q / Real.sqrt (1 - q₀) := by rw [Real.sqrt_sq hq0.le]

private theorem deSitterVolScale_mono {q₁ q₂ : ℝ} (hq1 : 0 ≤ q₁) (h12 : q₁ ≤ q₂) (hq2 : q₂ < 1) :
    deSitterVolScale q₁ ≤ deSitterVolScale q₂ := by
  refine Real.sqrt_le_sqrt ?_
  have hmono : MonotoneOn (fun x : ℝ => 2 * (-Real.log (1 - x) - x)) (Icc 0 q₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 q₂) ?_ ?_ ?_
    · have hl : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Icc 0 q₂) :=
        Real.continuousOn_log.comp (by fun_prop : ContinuousOn (fun x : ℝ => 1 - x) (Icc 0 q₂))
          fun x hx => ne_of_gt (by linarith [hx.2])
      exact (hl.neg.sub continuousOn_id).const_mul 2
    · intro t ht
      have ht' : t ∈ Icc 0 q₂ := interior_subset ht
      exact (hasDerivAt_two_mul_psi (ht'.2.trans_lt hq2)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 q₂ := interior_subset ht
      change 0 ≤ deriv twoMulPsi t
      rw [(hasDerivAt_two_mul_psi (ht'.2.trans_lt hq2)).deriv]
      have : 0 < 1 - t := by linarith [ht'.2]
      have : 0 ≤ t := ht'.1
      positivity
  exact hmono ⟨hq1, h12⟩ ⟨hq1.trans h12, le_rfl⟩ h12

private theorem hasDerivAt_deSitterVolScale {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt deSitterVolScale (deSitterVolScaleDeriv q) q := by
  unfold deSitterVolScaleDeriv
  have hpos : 0 < 2 * (-Real.log (1 - q) - q) :=
    lt_of_lt_of_le (sq_pos_of_pos hq0) (two_mul_psi_pos hq0 hq1)
  have h1q : 1 - q ≠ 0 := ne_of_gt (by linarith)
  have h : HasDerivAt deSitterVolScale _ q := (hasDerivAt_two_mul_psi hq1).sqrt hpos.ne'
  convert h using 1
  simp only [deSitterVolScale, twoMulPsi]
  have hwne : Real.sqrt (2 * (-Real.log (1 - q) - q)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [h1q, hwne]

private theorem deSitterVolScale_approx {q q₀ : ℝ} (hq0 : 0 < q) (hqq₀ : q ≤ q₀)
    (hq₀1 : q₀ < 1) :
    |deSitterVolScale q - (q + 1 / 3 * q ^ 2)| ≤ q ^ 3 / (2 * (1 - q₀)) := by
  have h1q₀ : 0 < 1 - q₀ := by linarith
  have hder : ∀ t ∈ Icc (0 : ℝ) q,
      HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x) - (x + 1 / 3 * x ^ 2) ^ 2)
        ((14 / 9 * t ^ 3 + 4 / 9 * t ^ 4) / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have hpoly : HasDerivAt (fun x : ℝ => (x + 1 / 3 * x ^ 2) ^ 2) _ t :=
      ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).const_mul (1 / 3 : ℝ))).pow 2
    have h : HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x) - (x + 1 / 3 * x ^ 2) ^ 2) _ t :=
      (hasDerivAt_two_mul_psi ((ht.2.trans hqq₀).trans_lt hq₀1)).sub hpoly
    convert h using 1
    norm_num
    field_simp [h1t]; ring
  have hcont : ContinuousOn (fun t : ℝ => (14 / 9 * t ^ 3 + 4 / 9 * t ^ 4) / (1 - t))
      (uIcc 0 q) := by
    rw [uIcc_of_le hq0.le]
    exact ContinuousOn.div (f := fun t : ℝ => 14 / 9 * t ^ 3 + 4 / 9 * t ^ 4)
      (g := fun t : ℝ => 1 - t) (by fun_prop) (by fun_prop)
      fun t ht => ne_of_gt (by linarith [ht.2])
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hder t (by rwa [uIcc_of_le hq0.le] at ht)) hcont.intervalIntegrable
  simp only [sub_zero, Real.log_one, neg_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hint
  have hlo : 0 ≤ 2 * (-Real.log (1 - q) - q) - (q + 1 / 3 * q ^ 2) ^ 2 := by
    rw [← hint]
    exact intervalIntegral.integral_nonneg hq0.le fun t ht => by
      have : 0 < 1 - t := by linarith [ht.2]
      have : 0 ≤ t := ht.1
      positivity
  have hhi : 2 * (-Real.log (1 - q) - q) - (q + 1 / 3 * q ^ 2) ^ 2 ≤ q ^ 4 / (1 - q₀) := by
    rw [← hint]
    have hle : ∀ t ∈ Icc (0 : ℝ) q,
        (14 / 9 * t ^ 3 + 4 / 9 * t ^ 4) / (1 - t) ≤ 4 / (1 - q₀) * t ^ 3 := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have h4 : t ^ 4 ≤ t ^ 3 := by
        calc t ^ 4 = t ^ 3 * t := by ring
          _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (pow_nonneg ht0 3)
          _ = t ^ 3 := mul_one _
      calc (14 / 9 * t ^ 3 + 4 / 9 * t ^ 4) / (1 - t)
          ≤ (4 * t ^ 3) / (1 - t) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg ht0 3]) (by linarith [ht.2])
        _ ≤ (4 * t ^ 3) / (1 - q₀) :=
            div_le_div_of_nonneg_left (by positivity) h1q₀ (by linarith [ht.2])
        _ = 4 / (1 - q₀) * t ^ 3 := by ring
    have hup := intervalIntegral.integral_mono_on (μ := volume) hq0.le hcont.intervalIntegrable
      ((by fun_prop : Continuous fun t : ℝ => 4 / (1 - q₀) * t ^ 3).intervalIntegrable 0 q) hle
    have heval : ∫ t in (0 : ℝ)..q, 4 / (1 - q₀) * t ^ 3 = q ^ 4 / (1 - q₀) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    linarith
  have hge := deSitterVolScale_ge hq0 (hqq₀.trans_lt hq₀1)
  have hsq : (deSitterVolScale q) ^ 2 = 2 * (-Real.log (1 - q) - q) :=
    Real.sq_sqrt ((sq_nonneg q).trans (two_mul_psi_pos hq0 (hqq₀.trans_lt hq₀1)))
  have hdiff : (deSitterVolScale q - (q + 1 / 3 * q ^ 2)) *
      (deSitterVolScale q + (q + 1 / 3 * q ^ 2)) =
      2 * (-Real.log (1 - q) - q) - (q + 1 / 3 * q ^ 2) ^ 2 := by rw [← hsq]; ring
  have hsum : 2 * q ≤ deSitterVolScale q + (q + 1 / 3 * q ^ 2) := by
    linarith [sq_nonneg q]
  have hnn : 0 ≤ deSitterVolScale q - (q + 1 / 3 * q ^ 2) := by
    by_contra hneg
    push Not at hneg
    have : (deSitterVolScale q - (q + 1 / 3 * q ^ 2)) *
        (deSitterVolScale q + (q + 1 / 3 * q ^ 2)) < 0 :=
      mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  rw [abs_of_nonneg hnn]
  have hmul : (deSitterVolScale q - (q + 1 / 3 * q ^ 2)) * (2 * q) ≤ q ^ 4 / (1 - q₀) :=
    (mul_le_mul_of_nonneg_left hsum hnn).trans (hdiff.le.trans hhi)
  rw [le_div_iff₀ (by positivity : 0 < 2 * (1 - q₀))]
  have hmul' := (le_div_iff₀ h1q₀).mp hmul
  have hdiv : (deSitterVolScale q - (q + 1 / 3 * q ^ 2)) * (2 * (1 - q₀)) * q ≤ q ^ 3 * q := by
    linarith [show q ^ 4 = q ^ 3 * q by ring,
      show (deSitterVolScale q - (q + 1 / 3 * q ^ 2)) * (2 * (1 - q₀)) * q =
        (deSitterVolScale q - (q + 1 / 3 * q ^ 2)) * (2 * q) * (1 - q₀) by ring]
  exact le_of_mul_le_mul_right hdiv hq0

private theorem deSitterVolScale_deriv_approx {q q₀ : ℝ} (hq0 : 0 < q) (hqq₀ : q ≤ q₀)
    (hq₀1 : q₀ < 1) :
    |deSitterVolScaleDeriv q - (1 + 2 / 3 * q + 7 / 12 * q ^ 2)| ≤
      20 * q ^ 3 / (1 - q₀) ^ 2 := by
  unfold deSitterVolScaleDeriv
  have h1q₀ : 0 < 1 - q₀ := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hge := deSitterVolScale_ge hq0 (hqq₀.trans_lt hq₀1)
  have hwpos : 0 < deSitterVolScale q := lt_of_lt_of_le hq0 hge
  have h3 : |2 * (-Real.log (1 - q) - q) - (q ^ 2 + 2 / 3 * q ^ 3 + 1 / 2 * q ^ 4)| ≤
      q ^ 5 / (1 - q₀) := by
    have hder : ∀ t ∈ Icc (0 : ℝ) q,
        HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x) -
            (x ^ 2 + 2 / 3 * x ^ 3 + 1 / 2 * x ^ 4)) (2 * t ^ 4 / (1 - t)) t := by
      intro t ht
      have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
      have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 + 2 / 3 * x ^ 3 + 1 / 2 * x ^ 4) _ t :=
        ((hasDerivAt_pow 2 t).add ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))).add
          ((hasDerivAt_pow 4 t).const_mul (1 / 2 : ℝ))
      have h : HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x) -
          (x ^ 2 + 2 / 3 * x ^ 3 + 1 / 2 * x ^ 4)) _ t :=
        (hasDerivAt_two_mul_psi ((ht.2.trans hqq₀).trans_lt hq₀1)).sub hpoly
      convert h using 1
      norm_num
      field_simp [h1t]; ring
    have hcont : ContinuousOn (fun t : ℝ => 2 * t ^ 4 / (1 - t)) (uIcc 0 q) := by
      rw [uIcc_of_le hq0.le]
      exact ContinuousOn.div (f := fun t : ℝ => 2 * t ^ 4) (g := fun t : ℝ => 1 - t)
        (by fun_prop) (by fun_prop) fun t ht => ne_of_gt (by linarith [ht.2])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hder t (by rwa [uIcc_of_le hq0.le] at ht)) hcont.intervalIntegrable
    simp only [sub_zero, Real.log_one, neg_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), add_zero] at hint
    rw [← hint, abs_of_nonneg (intervalIntegral.integral_nonneg hq0.le fun t ht => by
      have : 0 < 1 - t := by linarith [ht.2]
      have : 0 ≤ t := ht.1
      positivity)]
    have hle : ∀ t ∈ Icc (0 : ℝ) q, 2 * t ^ 4 / (1 - t) ≤ 5 / (1 - q₀) * t ^ 4 := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      calc 2 * t ^ 4 / (1 - t) ≤ (5 * t ^ 4) / (1 - t) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg ht0 4]) (by linarith [ht.2])
        _ ≤ (5 * t ^ 4) / (1 - q₀) :=
            div_le_div_of_nonneg_left (by positivity) h1q₀ (by linarith [ht.2])
        _ = 5 / (1 - q₀) * t ^ 4 := by ring
    have hup := intervalIntegral.integral_mono_on (μ := volume) hq0.le hcont.intervalIntegrable
      ((by fun_prop : Continuous fun t : ℝ => 5 / (1 - q₀) * t ^ 4).intervalIntegrable 0 q) hle
    have heval : ∫ t in (0 : ℝ)..q, 5 / (1 - q₀) * t ^ 4 = q ^ 5 / (1 - q₀) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    linarith
  have hsq : (deSitterVolScale q) ^ 2 = 2 * (-Real.log (1 - q) - q) :=
    Real.sq_sqrt ((sq_nonneg q).trans (two_mul_psi_pos hq0 (hqq₀.trans_lt hq₀1)))
  have hinv1 : 1 ≤ 1 / (1 - q₀) := by rw [le_div_iff₀ h1q₀]; linarith
  have hw3 : |deSitterVolScale q - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3)| ≤ q ^ 4 / (1 - q₀) := by
    have hq6 : q ^ 6 ≤ q ^ 5 := by
      calc q ^ 6 = q ^ 5 * q := by ring
        _ ≤ q ^ 5 * 1 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq0.le 5)
        _ = q ^ 5 := mul_one _
    have htail : |7 / 54 * q ^ 5 + 49 / 1296 * q ^ 6| ≤ q ^ 5 / (1 - q₀) := by
      rw [abs_of_nonneg (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hinv1 (pow_nonneg hq0.le 5)
      simp only [mul_one, mul_one_div] at hm
      linarith [pow_nonneg hq0.le 5]
    have hpoly : |(deSitterVolScale q) ^ 2 - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3) ^ 2| ≤
        2 * q ^ 5 / (1 - q₀) := by
      rw [hsq, show 2 * (-Real.log (1 - q) - q) - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3) ^ 2 =
        (2 * (-Real.log (1 - q) - q) - (q ^ 2 + 2 / 3 * q ^ 3 + 1 / 2 * q ^ 4)) -
          (7 / 54 * q ^ 5 + 49 / 1296 * q ^ 6) by ring]
      have h2q : q ^ 5 / (1 - q₀) + q ^ 5 / (1 - q₀) = 2 * q ^ 5 / (1 - q₀) := by ring
      exact (abs_sub _ _).trans (by linarith [h3, htail, h2q])
    have hsum : 2 * q ≤ deSitterVolScale q + (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3) := by
      have : 0 ≤ 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3 := by positivity
      linarith
    have hfac : |deSitterVolScale q - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3)| *
        (deSitterVolScale q + (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3)) =
        |(deSitterVolScale q) ^ 2 - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3) ^ 2| := by
      rw [← abs_of_pos (show 0 < deSitterVolScale q + (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3) by
        linarith), ← abs_mul]
      congr 1; ring
    have hmul : |deSitterVolScale q - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3)| * (2 * q) ≤
        2 * q ^ 5 / (1 - q₀) :=
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans (hfac.le.trans hpoly)
    rw [le_div_iff₀ h1q₀] at hmul ⊢
    have hdiv : |deSitterVolScale q - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3)| * (1 - q₀) * (2 * q) ≤
        q ^ 4 * (2 * q) := by
      linarith [show 2 * q ^ 5 = q ^ 4 * (2 * q) by ring,
        show |deSitterVolScale q - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3)| * (1 - q₀) * (2 * q) =
          |deSitterVolScale q - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3)| * (2 * q) * (1 - q₀) by ring]
    exact le_of_mul_le_mul_right hdiv (by positivity : 0 < 2 * q)
  have hnum_eq : q / ((1 - q) * deSitterVolScale q) - (1 + 2 / 3 * q + 7 / 12 * q ^ 2) =
      (q - (1 - q) * (1 + 2 / 3 * q + 7 / 12 * q ^ 2) * deSitterVolScale q) /
        ((1 - q) * deSitterVolScale q) := by field_simp [h1q.ne', hwpos.ne']
  rw [hnum_eq, abs_div, abs_of_pos (mul_pos h1q hwpos)]
  have hden : (1 - q₀) * q ≤ (1 - q) * deSitterVolScale q :=
    mul_le_mul (by linarith) hge hq0.le h1q.le
  have hnum_bound : |q - (1 - q) * (1 + 2 / 3 * q + 7 / 12 * q ^ 2) * deSitterVolScale q| ≤
      20 * q ^ 4 / (1 - q₀) := by
    rw [show q - (1 - q) * (1 + 2 / 3 * q + 7 / 12 * q ^ 2) * deSitterVolScale q =
        (73 / 108 * q ^ 4 + 91 / 432 * q ^ 5 + 49 / 432 * q ^ 6) -
        (1 - q) * (1 + 2 / 3 * q + 7 / 12 * q ^ 2) *
          (deSitterVolScale q - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3)) by ring]
    have hq5 : q ^ 5 ≤ q ^ 4 := by
      calc q ^ 5 = q ^ 4 * q := by ring
        _ ≤ q ^ 4 * 1 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq0.le 4)
        _ = q ^ 4 := mul_one _
    have hq6 : q ^ 6 ≤ q ^ 4 := by
      calc q ^ 6 = q ^ 5 * q := by ring
        _ ≤ q ^ 4 * 1 := mul_le_mul hq5 (by linarith) hq0.le (pow_nonneg hq0.le 4)
        _ = q ^ 4 := mul_one _
    have hA : |73 / 108 * q ^ 4 + 91 / 432 * q ^ 5 + 49 / 432 * q ^ 6| ≤ q ^ 4 / (1 - q₀) := by
      rw [abs_of_nonneg (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hinv1 (pow_nonneg hq0.le 4)
      simp only [mul_one, mul_one_div] at hm
      linarith [pow_nonneg hq0.le 4]
    have hfac_b : |(1 - q) * (1 + 2 / 3 * q + 7 / 12 * q ^ 2)| ≤ 3 := by
      rw [abs_of_nonneg (by positivity)]
      have hq2 : q ^ 2 ≤ 1 := by nlinarith
      have h1 : 1 + 2 / 3 * q + 7 / 12 * q ^ 2 ≤ 3 := by linarith
      calc (1 - q) * (1 + 2 / 3 * q + 7 / 12 * q ^ 2)
          ≤ 1 * 3 := mul_le_mul (by linarith) h1 (by positivity) zero_le_one
        _ = 3 := one_mul 3
    have hB : |(1 - q) * (1 + 2 / 3 * q + 7 / 12 * q ^ 2) *
        (deSitterVolScale q - (q + 1 / 3 * q ^ 2 + 7 / 36 * q ^ 3))| ≤
        3 * (q ^ 4 / (1 - q₀)) := by
      rw [abs_mul]
      exact mul_le_mul hfac_b hw3 (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (by
      have hp : 0 ≤ q ^ 4 / (1 - q₀) := by positivity
      linarith [show 3 * (q ^ 4 / (1 - q₀)) + q ^ 4 / (1 - q₀) = 4 * q ^ 4 / (1 - q₀) by ring,
        show 20 * q ^ 4 / (1 - q₀) = 20 * (q ^ 4 / (1 - q₀)) by ring,
        show 4 * q ^ 4 / (1 - q₀) = 4 * (q ^ 4 / (1 - q₀)) by ring])
  calc |q - (1 - q) * (1 + 2 / 3 * q + 7 / 12 * q ^ 2) * deSitterVolScale q| /
        ((1 - q) * deSitterVolScale q)
      ≤ (20 * q ^ 4 / (1 - q₀)) / ((1 - q₀) * q) :=
        div_le_div₀ (by positivity) hnum_bound (by positivity) hden
    _ = 20 * q ^ 3 / (1 - q₀) ^ 2 := by field_simp [h1q₀.ne', hq0.ne']

private theorem pullback_pointwise_diff {q q₀ a₀ a₁ a₂ b₁ b₂ : ℝ}
    (hq0 : 0 < q) (hqq₀ : q ≤ q₀) (hq₀1 : q₀ < 1) :
    let A₀ := a₀
    let A₁ := a₁ - 2 / 3 * a₀
    let B₁ := b₁
    let B₂ := b₂ - b₁
    let A₂ := a₂ - a₁ + 1 / 12 * a₀ + 1 / 3 * b₁
    |pwPoly A₀ A₁ A₂ B₁ B₂ (deSitterVolScale q) * deSitterVolScaleDeriv q -
        pwPoly a₀ a₁ a₂ b₁ b₂ q| ≤
      60 * (|A₀| + |A₁| + |A₂| + |B₁| + |B₂|) / (1 - q₀) ^ 3 * (q ^ 2 * Real.sqrt q) := by
  intro A₀ A₁ B₁ B₂ A₂
  unfold pwPoly deSitterVolScaleDeriv
  let w := deSitterVolScale q
  let wp := q / ((1 - q) * w)
  have div_le_div_of_inv_le : ∀ {x a b : ℝ}, 0 ≤ x → 1 / a ≤ 1 / b → x / a ≤ x / b :=
    fun hx h => by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h hx
  have le_div_of_one_le_inv : ∀ {x a : ℝ}, 0 ≤ x → 1 ≤ 1 / a → x ≤ x / a :=
    fun hx h => by simpa only [mul_one, mul_one_div] using mul_le_mul_of_nonneg_left h hx
  have h1q₀ : 0 < 1 - q₀ := by linarith
  have hq1 : q < 1 := hqq₀.trans_lt hq₀1
  have h1q : 0 < 1 - q := by linarith
  have hge : q ≤ w := deSitterVolScale_ge hq0 hq1
  have hwpos : 0 < w := lt_of_lt_of_le hq0 hge
  have hw1 : w * wp = q / (1 - q) := by simp only [wp]; field_simp [h1q.ne', hwpos.ne']
  have hdw := deSitterVolScale_approx hq0 hqq₀ hq₀1
  have hdwp := deSitterVolScale_deriv_approx hq0 hqq₀ hq₀1
  dsimp only [deSitterVolScaleDeriv] at hdwp
  have hqsq : q ^ 3 ≤ q ^ 2 * Real.sqrt q := by
    have hsq : q ≤ Real.sqrt q := by
      have : q ^ 2 ≤ q := by nlinarith
      calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq0.le).symm
        _ ≤ Real.sqrt q := Real.sqrt_le_sqrt this
    exact (show q ^ 3 = q ^ 2 * q by ring) ▸ mul_le_mul_of_nonneg_left hsq (sq_nonneg q)
  have hqlog : q ^ 3 * |Real.log (1 / q)| ≤ 2 * (q ^ 2 * Real.sqrt q) := by
    rw [one_div, Real.log_inv, abs_neg, abs_of_nonpos (Real.log_nonpos hq0.le hq1.le)]
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hl2 : Real.log (1 / Real.sqrt q) ≤ 1 / Real.sqrt q - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq_pos)
    have hl3 : -Real.log q = 2 * Real.log (1 / Real.sqrt q) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hq0.le]; ring
    have hmul : q * (-Real.log q) ≤ 2 * Real.sqrt q := by
      have h1 : q * (1 / Real.sqrt q) = Real.sqrt q := by
        field_simp [hsq_pos.ne']; exact (Real.sq_sqrt hq0.le).symm
      have h2 := mul_le_mul_of_nonneg_left hl2 hq0.le
      have h3 : q * (1 / Real.sqrt q - 1) = Real.sqrt q - q := by rw [mul_sub, h1, mul_one]
      have h4 : q * (-Real.log q) = 2 * (q * Real.log (1 / Real.sqrt q)) := by rw [hl3]; ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hmul (sq_nonneg q)
    linarith [show q ^ 2 * (q * -Real.log q) = q ^ 3 * -Real.log q by ring]
  have hinv1 : 1 ≤ 1 / (1 - q₀) := by rw [le_div_iff₀ h1q₀]; linarith
  have hinv2 : 1 / (1 - q₀) ≤ 1 / (1 - q₀) ^ 2 := by
    rw [div_le_div_iff₀ h1q₀ (pow_pos h1q₀ 2)]; nlinarith
  have hinv3 : 1 / (1 - q₀) ^ 2 ≤ 1 / (1 - q₀) ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos h1q₀ 2) (pow_pos h1q₀ 3)]; nlinarith [sq_nonneg (1 - q₀)]
  have hinv13 : 1 / (1 - q₀) ≤ 1 / (1 - q₀) ^ 3 := hinv2.trans hinv3
  have hw_q : |w - q| ≤ q ^ 2 / (1 - q₀) := by
    rw [show w - q = (w - (q + 1 / 3 * q ^ 2)) + 1 / 3 * q ^ 2 by ring]
    have hq3le : q ^ 3 ≤ q ^ 2 := by
      calc q ^ 3 = q ^ 2 * q := by ring
        _ ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left hq1.le (sq_nonneg q)
        _ = q ^ 2 := mul_one _
    have h13 : |1 / 3 * q ^ 2| ≤ 1 / 3 * q ^ 2 / (1 - q₀) := by
      rw [abs_of_nonneg (by positivity)]
      exact le_div_of_one_le_inv (by positivity) hinv1
    have hhdw : q ^ 3 / (2 * (1 - q₀)) ≤ 1 / 2 * q ^ 2 / (1 - q₀) := by
      rw [show 1 / 2 * q ^ 2 / (1 - q₀) = q ^ 2 / (2 * (1 - q₀)) by field_simp [h1q₀.ne']]
      exact div_le_div_of_nonneg_right hq3le (by positivity)
    exact (abs_add_le _ _).trans (by
      have hp : 0 ≤ q ^ 2 / (1 - q₀) := by positivity
      linarith [show 1 / 3 * q ^ 2 / (1 - q₀) = 1 / 3 * (q ^ 2 / (1 - q₀)) by ring,
        show 1 / 2 * q ^ 2 / (1 - q₀) = 1 / 2 * (q ^ 2 / (1 - q₀)) by ring])
  have hT0 : |wp - (1 + 2 / 3 * q + 7 / 12 * q ^ 2)| ≤
      20 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
    have h1 : 20 * q ^ 3 / (1 - q₀) ^ 2 ≤ 20 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [hqsq]) (sq_nonneg _)
    exact (hdwp.trans h1).trans (div_le_div_of_inv_le (by positivity) hinv3)
  have hT1 : |w * wp - (q + q ^ 2)| ≤ (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
    rw [hw1, show q / (1 - q) - (q + q ^ 2) = q ^ 3 / (1 - q) by field_simp [h1q.ne']; ring,
      abs_of_nonneg (by positivity)]
    have h1 : q ^ 3 / (1 - q) ≤ (q ^ 2 * Real.sqrt q) / (1 - q₀) :=
      div_le_div₀ (by positivity) hqsq h1q₀ (by linarith)
    exact h1.trans (div_le_div_of_inv_le (by positivity) hinv13)
  have hT2_q3 : |w ^ 2 * wp - q ^ 2| ≤ 2 * q ^ 3 / (1 - q₀) ^ 3 := by
    have heq : w ^ 2 * wp - q ^ 2 = (w - q) * (q / (1 - q)) + q ^ 3 / (1 - q) := by
      calc w ^ 2 * wp - q ^ 2 = w * (w * wp) - q ^ 2 := by ring
        _ = w * (q / (1 - q)) - q ^ 2 := by rw [hw1]
        _ = (w - q) * (q / (1 - q)) + q ^ 3 / (1 - q) := by field_simp [h1q.ne']; ring
    rw [heq]
    have ha : |(w - q) * (q / (1 - q))| ≤ q ^ 3 / (1 - q₀) ^ 3 := by
      rw [abs_mul, abs_of_pos (div_pos hq0 h1q)]
      have h1 : |w - q| * (q / (1 - q)) ≤ q ^ 3 / (1 - q₀) ^ 2 := by
        calc |w - q| * (q / (1 - q))
            ≤ (q ^ 2 / (1 - q₀)) * (q / (1 - q₀)) :=
              mul_le_mul hw_q (div_le_div_of_nonneg_left hq0.le h1q₀ (by linarith))
                (by positivity) (by positivity)
          _ = q ^ 3 / (1 - q₀) ^ 2 := by field_simp [h1q₀.ne']
      exact h1.trans (div_le_div_of_inv_le (pow_nonneg hq0.le 3) hinv3)
    have hb : |q ^ 3 / (1 - q)| ≤ q ^ 3 / (1 - q₀) ^ 3 := by
      rw [abs_of_pos (div_pos (pow_pos hq0 3) h1q)]
      have h1 : q ^ 3 / (1 - q) ≤ q ^ 3 / (1 - q₀) :=
        div_le_div_of_nonneg_left (by positivity) h1q₀ (by linarith)
      exact h1.trans (div_le_div_of_inv_le (pow_nonneg hq0.le 3) hinv13)
    have h2q : q ^ 3 / (1 - q₀) ^ 3 + q ^ 3 / (1 - q₀) ^ 3 = 2 * q ^ 3 / (1 - q₀) ^ 3 := by ring
    exact (abs_add_le _ _).trans (by linarith [ha, hb, h2q])
  have hT2 : |w ^ 2 * wp - q ^ 2| ≤ 4 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 :=
    hT2_q3.trans (div_le_div_of_nonneg_right (by linarith [hqsq, pow_nonneg hq0.le 3])
      (pow_nonneg h1q₀.le 3))
  have hlog_diff : |Real.log (1 / w) - (Real.log (1 / q) - 1 / 3 * q)| ≤
      2 * q ^ 2 / (1 - q₀) ^ 2 := by
    rw [show Real.log (1 / w) - (Real.log (1 / q) - 1 / 3 * q) = -(Real.log (w / q) - 1 / 3 * q) by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div hwpos.ne' hq0.ne']; ring,
      abs_neg]
    have hdelta : |w / q - (1 + 1 / 3 * q)| ≤ q ^ 2 / (2 * (1 - q₀)) := by
      rw [show w / q - (1 + 1 / 3 * q) = (w - (q + 1 / 3 * q ^ 2)) / q by field_simp [hq0.ne'],
        abs_div, abs_of_pos hq0]
      calc |w - (q + 1 / 3 * q ^ 2)| / q ≤ (q ^ 3 / (2 * (1 - q₀))) / q :=
            div_le_div_of_nonneg_right hdw hq0.le
        _ = q ^ 2 / (2 * (1 - q₀)) := by field_simp [hq0.ne']
    have h1x : 0 ≤ w / q - 1 := sub_nonneg.mpr ((one_le_div hq0).mpr hge)
    have hlog_hi : Real.log (w / q) ≤ w / q - 1 := Real.log_le_sub_one_of_pos (div_pos hwpos hq0)
    have hlog_lo : (w / q - 1) - (w / q - 1) ^ 2 ≤ Real.log (w / q) := by
      have hr := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos hwpos hq0))
      rw [Real.log_inv] at hr
      have hpos_r : 0 < w / q := div_pos hwpos hq0
      have h2 : (w / q - 1) - (w / q - 1) ^ 2 ≤ 1 - (w / q)⁻¹ := by
        rw [show 1 - (w / q)⁻¹ = (w / q - 1) / (w / q) by field_simp [hpos_r.ne'], le_div_iff₀ hpos_r]
        nlinarith [sq_nonneg (w / q - 1)]
      linarith
    have hx_le : w / q - 1 ≤ q / (1 - q₀) := by
      rw [show w / q - 1 = (w - q) / q by field_simp [hq0.ne']]
      calc (w - q) / q ≤ |w - q| / q := div_le_div_of_nonneg_right (le_abs_self _) hq0.le
        _ ≤ (q ^ 2 / (1 - q₀)) / q := div_le_div_of_nonneg_right hw_q hq0.le
        _ = q / (1 - q₀) := by field_simp [hq0.ne']
    have hx_sq : (w / q - 1) ^ 2 ≤ q ^ 2 / (1 - q₀) ^ 2 := by
      have hm := mul_le_mul hx_le hx_le h1x (by positivity)
      have hsq' : (q / (1 - q₀)) * (q / (1 - q₀)) = q ^ 2 / (1 - q₀) ^ 2 := by
        field_simp [h1q₀.ne']
      linarith [show (w / q - 1) ^ 2 = (w / q - 1) * (w / q - 1) by ring]
    have hdelta2 : q ^ 2 / (2 * (1 - q₀)) ≤ q ^ 2 / (1 - q₀) ^ 2 := by
      have h1 : q ^ 2 / (2 * (1 - q₀)) ≤ q ^ 2 / (1 - q₀) :=
        div_le_div_of_nonneg_left (sq_nonneg q) h1q₀ (by linarith)
      exact h1.trans (div_le_div_of_inv_le (sq_nonneg q) hinv2)
    rw [abs_le] at hdelta ⊢
    constructor <;> linarith [show 2 * q ^ 2 / (1 - q₀) ^ 2 =
      q ^ 2 / (1 - q₀) ^ 2 + q ^ 2 / (1 - q₀) ^ 2 by ring,
      show 0 ≤ q ^ 2 / (1 - q₀) ^ 2 by positivity]
  have hL1 : |w * wp * Real.log (1 / w) - ((q + q ^ 2) * Real.log (1 / q) - 1 / 3 * q ^ 2)| ≤
      10 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
    rw [show w * wp * Real.log (1 / w) - ((q + q ^ 2) * Real.log (1 / q) - 1 / 3 * q ^ 2) =
        (w * wp - (q + q ^ 2)) * Real.log (1 / q) +
        w * wp * (Real.log (1 / w) - (Real.log (1 / q) - 1 / 3 * q)) -
        1 / 3 * q * (w * wp - q) by ring]
    have h1 : |(w * wp - (q + q ^ 2)) * Real.log (1 / q)| ≤
        2 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
      rw [hw1, show q / (1 - q) - (q + q ^ 2) = q ^ 3 / (1 - q) by field_simp [h1q.ne']; ring,
        abs_mul, abs_of_pos (div_pos (pow_pos hq0 3) h1q)]
      have h' : q ^ 3 / (1 - q) * |Real.log (1 / q)| ≤ 2 * (q ^ 2 * Real.sqrt q) / (1 - q₀) := by
        rw [show q ^ 3 / (1 - q) * |Real.log (1 / q)| = (q ^ 3 * |Real.log (1 / q)|) / (1 - q) by
          ring]
        exact div_le_div₀ (by positivity) hqlog h1q₀ (by linarith)
      exact h'.trans (div_le_div_of_inv_le (by positivity) hinv13)
    have h2 : |w * wp * (Real.log (1 / w) - (Real.log (1 / q) - 1 / 3 * q))| ≤
        2 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
      rw [hw1, abs_mul, abs_of_pos (div_pos hq0 h1q)]
      calc q / (1 - q) * |Real.log (1 / w) - (Real.log (1 / q) - 1 / 3 * q)|
          ≤ (q / (1 - q₀)) * (2 * q ^ 2 / (1 - q₀) ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_left hq0.le h1q₀ (by linarith)) hlog_diff
              (abs_nonneg _) (by positivity)
        _ = 2 * q ^ 3 / (1 - q₀) ^ 3 := by field_simp [h1q₀.ne']
        _ ≤ 2 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith [hqsq]) (pow_nonneg h1q₀.le 3)
    have h3 : |1 / 3 * q * (w * wp - q)| ≤ (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
      rw [hw1, show 1 / 3 * q * (q / (1 - q) - q) = 1 / 3 * q ^ 3 / (1 - q) by
        field_simp [h1q.ne']; ring, abs_of_nonneg (by positivity)]
      have h' : 1 / 3 * q ^ 3 / (1 - q) ≤ (q ^ 2 * Real.sqrt q) / (1 - q₀) :=
        div_le_div₀ (by positivity) (by linarith [hqsq, pow_nonneg hq0.le 3]) h1q₀ (by linarith)
      exact h'.trans (div_le_div_of_inv_le (by positivity) hinv13)
    have t1 := abs_sub ((w * wp - (q + q ^ 2)) * Real.log (1 / q) +
      w * wp * (Real.log (1 / w) - (Real.log (1 / q) - 1 / 3 * q))) (1 / 3 * q * (w * wp - q))
    have t2 := abs_add_le ((w * wp - (q + q ^ 2)) * Real.log (1 / q))
      (w * wp * (Real.log (1 / w) - (Real.log (1 / q) - 1 / 3 * q)))
    have hp : 0 ≤ (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by positivity
    linarith [show 2 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 =
      2 * ((q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) by ring,
      show 10 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 =
      10 * ((q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) by ring]
  have hL2 : |w ^ 2 * wp * Real.log (1 / w) - q ^ 2 * Real.log (1 / q)| ≤
      10 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
    rw [show w ^ 2 * wp * Real.log (1 / w) - q ^ 2 * Real.log (1 / q) =
        (w ^ 2 * wp - q ^ 2) * Real.log (1 / q) +
        w ^ 2 * wp * (Real.log (1 / w) - Real.log (1 / q)) by ring]
    have h1 : |(w ^ 2 * wp - q ^ 2) * Real.log (1 / q)| ≤
        4 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
      rw [abs_mul]
      calc |w ^ 2 * wp - q ^ 2| * |Real.log (1 / q)|
          ≤ (2 * q ^ 3 / (1 - q₀) ^ 3) * |Real.log (1 / q)| :=
            mul_le_mul_of_nonneg_right hT2_q3 (abs_nonneg _)
        _ = 2 * (q ^ 3 * |Real.log (1 / q)|) / (1 - q₀) ^ 3 := by ring
        _ ≤ 4 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith [hqlog]) (pow_nonneg h1q₀.le 3)
    have h2 : |w ^ 2 * wp * (Real.log (1 / w) - Real.log (1 / q))| ≤
        2 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by
      rw [abs_mul]
      have hld : |Real.log (1 / w) - Real.log (1 / q)| ≤ q / (1 - q₀) := by
        rw [show Real.log (1 / w) - Real.log (1 / q) = -Real.log (w / q) by
          rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div hwpos.ne' hq0.ne']; ring,
          abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hq0).mpr hge))]
        have hl := Real.log_le_sub_one_of_pos (div_pos hwpos hq0)
        rw [show w / q - 1 = (w - q) / q by field_simp [hq0.ne']] at hl
        exact hl.trans ((div_le_div_of_nonneg_right (le_abs_self _) hq0.le).trans
          ((div_le_div_of_nonneg_right hw_q hq0.le).trans (le_of_eq (by field_simp [hq0.ne']))))
      have hwwp : |w ^ 2 * wp| ≤ 2 * q ^ 2 / (1 - q₀) ^ 2 := by
        have hbd1 : w ≤ 2 * q / (1 - q₀) := by
          have hq2le : q ^ 2 ≤ q := by nlinarith
          have h1' : q ≤ q / (1 - q₀) := le_div_of_one_le_inv hq0.le hinv1
          have h2' : q ^ 2 / (1 - q₀) ≤ q / (1 - q₀) := div_le_div_of_nonneg_right hq2le h1q₀.le
          linarith [(abs_le.mp hw_q).2, show 2 * q / (1 - q₀) = q / (1 - q₀) + q / (1 - q₀) by ring]
        rw [show w ^ 2 * wp = w * (q / (1 - q)) by calc w ^ 2 * wp = w * (w * wp) := by ring
            _ = w * (q / (1 - q)) := by rw [hw1], abs_of_pos (mul_pos hwpos (div_pos hq0 h1q))]
        calc w * (q / (1 - q)) ≤ (2 * q / (1 - q₀)) * (q / (1 - q₀)) :=
              mul_le_mul hbd1 (div_le_div_of_nonneg_left hq0.le h1q₀ (by linarith))
                (by positivity) (by positivity)
          _ = 2 * q ^ 2 / (1 - q₀) ^ 2 := by field_simp [h1q₀.ne']
      calc |w ^ 2 * wp| * |Real.log (1 / w) - Real.log (1 / q)|
          ≤ (2 * q ^ 2 / (1 - q₀) ^ 2) * (q / (1 - q₀)) :=
            mul_le_mul hwwp hld (abs_nonneg _) (by positivity)
        _ = 2 * q ^ 3 / (1 - q₀) ^ 3 := by field_simp [h1q₀.ne']
        _ ≤ 2 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith [hqsq]) (pow_nonneg h1q₀.le 3)
    have hp : 0 ≤ (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 := by positivity
    exact (abs_add_le _ _).trans (by
      linarith [show 4 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 =
        4 * ((q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) by ring,
        show 2 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 =
        2 * ((q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) by ring,
        show 10 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3 =
        10 * ((q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) by ring])
  have hre : (A₀ + A₁ * w + A₂ * w ^ 2 + (B₁ * w + B₂ * w ^ 2) * Real.log (1 / w)) * wp -
      (a₀ + a₁ * q + a₂ * q ^ 2 + (b₁ * q + b₂ * q ^ 2) * Real.log (1 / q)) =
      A₀ * (wp - (1 + 2 / 3 * q + 7 / 12 * q ^ 2)) +
      A₁ * (w * wp - (q + q ^ 2)) +
      A₂ * (w ^ 2 * wp - q ^ 2) +
      B₁ * (w * wp * Real.log (1 / w) - ((q + q ^ 2) * Real.log (1 / q) - 1 / 3 * q ^ 2)) +
      B₂ * (w ^ 2 * wp * Real.log (1 / w) - q ^ 2 * Real.log (1 / q)) := by
    simp only [A₀, A₁, A₂, B₁, B₂]; ring
  rw [hre]
  have t1 := abs_add_le
    (A₀ * (wp - (1 + 2 / 3 * q + 7 / 12 * q ^ 2)) + A₁ * (w * wp - (q + q ^ 2)) +
      A₂ * (w ^ 2 * wp - q ^ 2) +
      B₁ * (w * wp * Real.log (1 / w) - ((q + q ^ 2) * Real.log (1 / q) - 1 / 3 * q ^ 2)))
    (B₂ * (w ^ 2 * wp * Real.log (1 / w) - q ^ 2 * Real.log (1 / q)))
  have t2 := abs_add_le
    (A₀ * (wp - (1 + 2 / 3 * q + 7 / 12 * q ^ 2)) + A₁ * (w * wp - (q + q ^ 2)) +
      A₂ * (w ^ 2 * wp - q ^ 2))
    (B₁ * (w * wp * Real.log (1 / w) - ((q + q ^ 2) * Real.log (1 / q) - 1 / 3 * q ^ 2)))
  have t3 := abs_add_le
    (A₀ * (wp - (1 + 2 / 3 * q + 7 / 12 * q ^ 2)) + A₁ * (w * wp - (q + q ^ 2)))
    (A₂ * (w ^ 2 * wp - q ^ 2))
  have t4 := abs_add_le
    (A₀ * (wp - (1 + 2 / 3 * q + 7 / 12 * q ^ 2))) (A₁ * (w * wp - (q + q ^ 2)))
  simp only [abs_mul] at t1 t2 t3 t4
  have m0 := mul_le_mul_of_nonneg_left hT0 (abs_nonneg A₀)
  have m1 := mul_le_mul_of_nonneg_left hT1 (abs_nonneg A₁)
  have m2 := mul_le_mul_of_nonneg_left hT2 (abs_nonneg A₂)
  have m3 := mul_le_mul_of_nonneg_left hL1 (abs_nonneg B₁)
  have m4 := mul_le_mul_of_nonneg_left hL2 (abs_nonneg B₂)
  set S := (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3
  have hS : 0 ≤ S := by positivity
  have hs0 : 0 ≤ |A₀| * S := mul_nonneg (abs_nonneg _) hS
  have hs1 : 0 ≤ |A₁| * S := mul_nonneg (abs_nonneg _) hS
  have hs2 : 0 ≤ |A₂| * S := mul_nonneg (abs_nonneg _) hS
  have hs3 : 0 ≤ |B₁| * S := mul_nonneg (abs_nonneg _) hS
  have hs4 : 0 ≤ |B₂| * S := mul_nonneg (abs_nonneg _) hS
  have heq_rhs : 60 * (|A₀| + |A₁| + |A₂| + |B₁| + |B₂|) / (1 - q₀) ^ 3 * (q ^ 2 * Real.sqrt q) =
      60 * |A₀| * S + 60 * |A₁| * S + 60 * |A₂| * S + 60 * |B₁| * S + 60 * |B₂| * S := by
    simp only [S]; ring
  rw [heq_rhs]
  linarith [show |A₀| * (20 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) = 20 * |A₀| * S by
      simp only [S]; ring,
    show |A₂| * (4 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) = 4 * |A₂| * S by
      simp only [S]; ring,
    show |B₁| * (10 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) = 10 * |B₁| * S by
      simp only [S]; ring,
    show |B₂| * (10 * (q ^ 2 * Real.sqrt q) / (1 - q₀) ^ 3) = 10 * |B₂| * S by
      simp only [S]; ring]

private theorem integral_comp_deSitterVolScale {g : ℝ → ℝ} {q₀ : ℝ}
    (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1)
    (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hL_int : IntegrableOn (fun q : ℝ => g (deSitterVolScale q) * deSitterVolScaleDeriv q)
      (Ioo (0 : ℝ) q₀))
    (hR_int : IntegrableOn g (Ioo (0 : ℝ) (deSitterVolScale q₀))) :
    ∫ q in Ioo (0 : ℝ) q₀, g (deSitterVolScale q) * deSitterVolScaleDeriv q =
      ∫ w in Ioo (0 : ℝ) (deSitterVolScale q₀), g w := by
  unfold deSitterVolScaleDeriv at hL_int ⊢
  have hw₀ : 0 < deSitterVolScale q₀ := lt_of_lt_of_le hq₀ (deSitterVolScale_ge hq₀ hq₀1)
  have hPhi0 : Tendsto deSitterVolScale (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt deSitterVolScale 0 := by
        have h1 : ContinuousAt (fun q : ℝ => 2 * (-Real.log (1 - q) - q)) 0 := by
          have hlog : ContinuousAt (fun q : ℝ => Real.log (1 - q)) 0 :=
            (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
          exact (hlog.neg.sub continuousAt_id).const_mul 2
        exact Real.continuous_sqrt.continuousAt.comp h1
      have h0 : deSitterVolScale 0 = 0 := by simp [deSitterVolScale]
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h0] at ht
    · filter_upwards [Ioo_mem_nhdsGT hq₀] with ε hε
      exact lt_of_lt_of_le hε.1 (deSitterVolScale_ge hε.1 (hε.2.trans hq₀1))
  have heq : (fun ε : ℝ => ∫ q in ε..q₀,
      g (deSitterVolScale q) * (q / ((1 - q) * deSitterVolScale q))) =ᶠ[𝓝[>] 0]
      fun ε => ∫ w in deSitterVolScale ε..deSitterVolScale q₀, g w := by
    filter_upwards [Ioo_mem_nhdsGT hq₀] with ε hε
    have hderiv : ∀ q ∈ uIcc ε q₀,
        HasDerivAt deSitterVolScale (q / ((1 - q) * deSitterVolScale q)) q := by
      intro q hq
      rw [uIcc_of_le hε.2.le] at hq
      exact hasDerivAt_deSitterVolScale (hε.1.trans_le hq.1) (hq.2.trans_lt hq₀1)
    have hcont_d : ContinuousOn (fun q : ℝ => q / ((1 - q) * deSitterVolScale q)) (uIcc ε q₀) := by
      rw [uIcc_of_le hε.2.le]
      have hcs : ContinuousOn deSitterVolScale (Icc ε q₀) := by
        have hl : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Icc ε q₀) :=
          Real.continuousOn_log.comp (by fun_prop : ContinuousOn (fun x : ℝ => 1 - x) (Icc ε q₀))
            fun x hx => ne_of_gt (by linarith [hx.2])
        exact Real.continuous_sqrt.comp_continuousOn ((hl.neg.sub continuousOn_id).const_mul 2)
      refine continuousOn_id.div ((continuousOn_const.sub continuousOn_id).mul hcs) fun q hq => ?_
      have h1q : 0 < 1 - q := by linarith [hq.2]
      have hwp : 0 < deSitterVolScale q :=
        lt_of_lt_of_le (hε.1.trans_le hq.1) (deSitterVolScale_ge (hε.1.trans_le hq.1)
          (hq.2.trans_lt hq₀1))
      exact (mul_pos h1q hwp).ne'
    have hsub_img : deSitterVolScale '' uIcc ε q₀ ⊆ Ioi (0 : ℝ) := by
      rintro _ ⟨q, hq, rfl⟩
      rw [uIcc_of_le hε.2.le] at hq
      exact lt_of_lt_of_le (hε.1.trans_le hq.1)
        (deSitterVolScale_ge (hε.1.trans_le hq.1) (hq.2.trans_lt hq₀1))
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (f := deSitterVolScale) (f' := fun q => q / ((1 - q) * deSitterVolScale q)) (g := g)
      hderiv hcont_d (hg_cont.mono hsub_img)
    simpa only [Function.comp_apply] using hsub
  exact tendsto_nhds_unique ((tendsto_integral_Ioo_left hq₀ hL_int).congr' heq)
    ((tendsto_integral_Ioo_left hw₀ hR_int).comp hPhi0)

private theorem measurable_deSitterVolScale : Measurable deSitterVolScale := by
  unfold deSitterVolScale; fun_prop

private theorem measurable_Pw (A₀ A₁ A₂ B₁ B₂ : ℝ) :
    Measurable (pwPoly A₀ A₁ A₂ B₁ B₂) := by
  unfold pwPoly; fun_prop

theorem asymptotic_q_bound {G : ℝ → ℝ} {q₀ a₀ a₁ a₂ b₁ b₂ C_E ρ : ℝ}
    (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) (hCE : 0 ≤ C_E) (hρ : 0 < ρ)
    (hGmeas : AEStronglyMeasurable G (volume.restrict (Ioo (0 : ℝ) q₀)))
    (hG : ∀ q ∈ Ioo (0 : ℝ) q₀,
      |G q - (a₀ + a₁ * q + a₂ * q ^ 2 + (b₁ * q + b₂ * q ^ 2) * Real.log (1 / q))| ≤
        C_E * (q ^ 2 * Real.sqrt q)) :
    let w₀ := deSitterVolScale q₀
    let A₀ := a₀
    let A₁ := a₁ - 2 / 3 * a₀
    let B₁ := b₁
    let B₂ := b₂ - b₁
    let A₂ := a₂ - a₁ + 1 / 12 * a₀ + 1 / 3 * b₁
    let C_pull := (C_E + 60 * (|A₀| + |A₁| + |A₂| + |B₁| + |B₂|) / (1 - q₀) ^ 3) / (1 - q₀)
    |4 * Real.sqrt (ρ / 6) *
        (ρ * (8 * Real.pi * ∫ q in Ioo (0 : ℝ) q₀,
          G q * layerKernel (ρ * ds4VolP q)) + b₁) -
        2 * (b₂ - b₁)| ≤
      2 * Real.sqrt Real.pi⁻¹ *
        (48000 * (|A₀| * (ρ * (2 * Real.pi / 3)) +
          |A₁| * Real.sqrt (ρ * (2 * Real.pi / 3)) + |A₂| +
          |B₁| * (Real.sqrt (ρ * (2 * Real.pi / 3)) *
            (|Real.log (ρ * (2 * Real.pi / 3)) / 2| + 1)) +
          |B₂| * (|Real.log (ρ * (2 * Real.pi / 3)) / 2| + 2)) *
          Real.exp (-(ρ * (2 * Real.pi / 3) * w₀ ^ 2) / 2) +
        3072 * C_pull * Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3))⁻¹)) := by
  intro w₀ A₀ A₁ B₁ B₂ A₂ C_pull
  set β := ρ * (2 * Real.pi / 3)
  have h1q₀ : 0 < 1 - q₀ := by linarith
  have hβ : 0 < β := by positivity
  rw [Real.sqrt_div hρ.le 6, ← mul_div_assoc, Real.sqrt_inv, ← div_eq_mul_inv,
    ← Real.log_sqrt hβ.le, Real.sqrt_inv, Real.sqrt_inv, ← div_eq_mul_inv]
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hssβ : 0 < Real.sqrt (Real.sqrt β) := Real.sqrt_pos.mpr hsβ
  have hw₀ : 0 < w₀ := lt_of_lt_of_le hq₀ (deSitterVolScale_ge hq₀ hq₀1)
  have hC_pull_nn : 0 ≤ C_pull := by positivity
  let P_w : ℝ → ℝ := fun w =>
    A₀ + A₁ * w + A₂ * w ^ 2 + (B₁ * w + B₂ * w ^ 2) * Real.log (1 / w)
  have hPw_bd : ∀ w ∈ Ioo (0 : ℝ) w₀, |P_w w| ≤
      |A₀| + |A₁| * w₀ + |A₂| * w₀ ^ 2 + (|B₁| + |B₂| * w₀) * (1 + w₀ ^ 2) := by
    intro w hw
    have hwl : |w * Real.log (1 / w)| ≤ 1 + w₀ ^ 2 := by
      rw [one_div, Real.log_inv, mul_neg, abs_neg]
      exact (abs_mul_log_le hw.1).trans (by nlinarith [hw.1, hw.2])
    rw [show P_w w = A₀ + A₁ * w + A₂ * w ^ 2 + (B₁ + B₂ * w) * (w * Real.log (1 / w)) by
      simp only [P_w]; ring]
    have t1 := abs_add_le (A₀ + A₁ * w + A₂ * w ^ 2) ((B₁ + B₂ * w) * (w * Real.log (1 / w)))
    have t2 := abs_add_le (A₀ + A₁ * w) (A₂ * w ^ 2)
    have t3 := abs_add_le A₀ (A₁ * w)
    have t4 := abs_add_le B₁ (B₂ * w)
    rw [abs_mul] at t1
    rw [abs_mul, abs_pow, abs_of_pos hw.1] at t2
    rw [abs_mul, abs_of_pos hw.1] at t3 t4
    have hb1 : |A₁| * w ≤ |A₁| * w₀ := mul_le_mul_of_nonneg_left hw.2.le (abs_nonneg _)
    have hb2 : |A₂| * w ^ 2 ≤ |A₂| * w₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2.le 2) (abs_nonneg _)
    have hb3 : |B₁ + B₂ * w| * |w * Real.log (1 / w)| ≤ (|B₁| + |B₂| * w₀) * (1 + w₀ ^ 2) :=
      mul_le_mul (t4.trans (by linarith [mul_le_mul_of_nonneg_left hw.2.le (abs_nonneg B₂)]))
        hwl (abs_nonneg _) (by positivity)
    linarith
  have hPw_cont : ContinuousOn (fun w : ℝ => P_w w * layerKernel (β * w ^ 2)) (Ioi (0 : ℝ)) := by
    have hl : ContinuousOn (fun w : ℝ => Real.log (1 / w)) (Ioi (0 : ℝ)) :=
      Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id fun w hw =>
        (show 0 < w from hw).ne') fun w hw => (div_pos one_pos hw).ne'
    have hP : ContinuousOn P_w (Ioi (0 : ℝ)) :=
      (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.pow 2))).add
        (((continuousOn_const.mul continuousOn_id).add
          (continuousOn_const.mul (continuousOn_id.pow 2))).mul hl))
    have hk : Continuous fun w : ℝ => layerKernel (β * w ^ 2) := by
      unfold layerKernel layerPolynomial; fun_prop
    exact hP.mul hk.continuousOn
  have hPw_meas : Measurable P_w := measurable_Pw A₀ A₁ A₂ B₁ B₂
  have hk_cont : Continuous fun w : ℝ => layerKernel (β * w ^ 2) := by
    unfold layerKernel layerPolynomial; fun_prop
  have hIntPR : IntegrableOn (fun w : ℝ => P_w w * layerKernel (β * w ^ 2)) (Ioo (0 : ℝ) w₀) := by
    have hm : Measurable fun w : ℝ => P_w w * layerKernel (β * w ^ 2) :=
      hPw_meas.mul hk_cont.measurable
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((|A₀| + |A₁| * w₀ + |A₂| * w₀ ^ 2 + (|B₁| + |B₂| * w₀) * (1 + w₀ ^ 2)) * 64) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hk : |layerKernel (β * w ^ 2)| ≤ 64 :=
      (abs_layerKernel_nonneg_le (mul_nonneg hβ.le (sq_nonneg w))).trans (by
        have : Real.exp (-(β * w ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w])
        linarith)
    exact mul_le_mul (hPw_bd w hw) hk (abs_nonneg _) (by positivity)
  have hIntPL : IntegrableOn (fun q : ℝ =>
      P_w (deSitterVolScale q) * layerKernel (β * (deSitterVolScale q) ^ 2) *
        (q / ((1 - q) * deSitterVolScale q))) (Ioo (0 : ℝ) q₀) := by
    have hm : Measurable fun q : ℝ =>
        P_w (deSitterVolScale q) * layerKernel (β * (deSitterVolScale q) ^ 2) *
          (q / ((1 - q) * deSitterVolScale q)) :=
      ((hPw_meas.comp measurable_deSitterVolScale).mul
        (hk_cont.measurable.comp measurable_deSitterVolScale)).mul
        (measurable_id.div ((measurable_const.sub measurable_id).mul measurable_deSitterVolScale))
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((|A₀| + |A₁| * w₀ + |A₂| * w₀ ^ 2 + (|B₁| + |B₂| * w₀) * (1 + w₀ ^ 2)) * 64 *
        (1 / (1 - q₀))) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun q hq => ?_)
    have hwpos : 0 < deSitterVolScale q :=
      lt_of_lt_of_le hq.1 (deSitterVolScale_ge hq.1 (hq.2.trans hq₀1))
    have hwlt : deSitterVolScale q < w₀ := by
      have h1 : 2 * (-Real.log (1 - q) - q) < 2 * (-Real.log (1 - q₀) - q₀) := by
        have hder : ∀ t ∈ Icc q q₀,
            HasDerivAt (fun x : ℝ => 2 * (-Real.log (1 - x) - x)) (2 * t / (1 - t)) t :=
          fun t ht => hasDerivAt_two_mul_psi (ht.2.trans_lt hq₀1)
        have hcont : ContinuousOn (fun t : ℝ => 2 * t / (1 - t)) (uIcc q q₀) := by
          rw [uIcc_of_le hq.2.le]
          exact ContinuousOn.div (f := fun t : ℝ => 2 * t) (g := fun t : ℝ => 1 - t)
            (by fun_prop) (by fun_prop) fun t ht => ne_of_gt (by linarith [ht.2])
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hder t (by rwa [uIcc_of_le hq.2.le] at ht)) hcont.intervalIntegrable
        have hpos_int : 0 < ∫ t in q..q₀, 2 * t / (1 - t) :=
          intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable
            (fun t ht => by
              have : 0 < t := hq.1.trans ht.1
              have : 0 < 1 - t := by linarith [ht.2]
              positivity) hq.2
        linarith
      exact Real.sqrt_lt_sqrt ((sq_nonneg q).trans (two_mul_psi_pos hq.1 (hq.2.trans hq₀1))) h1
    have hq0' : 0 < q := hq.1
    have h1q : 0 < 1 - q := by linarith [hq.2]
    have hqq' : 1 - q₀ < 1 - q := by linarith [hq.2]
    have hder : |q / ((1 - q) * deSitterVolScale q)| ≤ 1 / (1 - q₀) := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (mul_pos h1q hwpos) h1q₀]
      have hge := deSitterVolScale_ge hq.1 (hq.2.trans hq₀1)
      nlinarith
    have hk : |layerKernel (β * (deSitterVolScale q) ^ 2)| ≤ 64 :=
      (abs_layerKernel_nonneg_le (mul_nonneg hβ.le (sq_nonneg _))).trans (by
        have : Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (deSitterVolScale q)])
        linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hPw_bd _ ⟨hwpos, hwlt⟩) hk (abs_nonneg _) (by positivity))
      hder (abs_nonneg _) (by positivity)
  have hpull_eq := integral_comp_deSitterVolScale hq₀ hq₀1 hPw_cont hIntPL hIntPR
  dsimp only [deSitterVolScaleDeriv] at hpull_eq
  let R : ℝ → ℝ := fun q => G q - P_w (deSitterVolScale q) * (q / ((1 - q) * deSitterVolScale q))
  have hR_pt : ∀ q ∈ Ioo (0 : ℝ) q₀,
      |R q| ≤ C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
        (q / ((1 - q) * deSitterVolScale q)) := by
    intro q hq
    have hge := deSitterVolScale_ge hq.1 (hq.2.trans hq₀1)
    have hwpos : 0 < deSitterVolScale q := lt_of_lt_of_le hq.1 hge
    have h1q : 0 < 1 - q := by linarith [hq.2]
    have hpd := pullback_pointwise_diff (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      hq.1 hq.2.le hq₀1
    dsimp only [pwPoly, deSitterVolScaleDeriv] at hpd
    have hRq : |R q| ≤ (C_E + 60 * (|A₀| + |A₁| + |A₂| + |B₁| + |B₂|) / (1 - q₀) ^ 3) *
        (q ^ 2 * Real.sqrt q) := by
      have htri := abs_sub (G q - (a₀ + a₁ * q + a₂ * q ^ 2 +
          (b₁ * q + b₂ * q ^ 2) * Real.log (1 / q)))
        (P_w (deSitterVolScale q) * (q / ((1 - q) * deSitterVolScale q)) -
          (a₀ + a₁ * q + a₂ * q ^ 2 + (b₁ * q + b₂ * q ^ 2) * Real.log (1 / q)))
      rw [show R q = (G q - (a₀ + a₁ * q + a₂ * q ^ 2 +
          (b₁ * q + b₂ * q ^ 2) * Real.log (1 / q))) -
          (P_w (deSitterVolScale q) * (q / ((1 - q) * deSitterVolScale q)) -
          (a₀ + a₁ * q + a₂ * q ^ 2 + (b₁ * q + b₂ * q ^ 2) * Real.log (1 / q))) by
        simp only [R]; ring]
      linarith [hG q hq, hpd]
    have hwp_ge : 1 - q₀ ≤ q / ((1 - q) * deSitterVolScale q) := by
      have hle := deSitterVolScale_le hq.1 hq.2.le hq₀1
      rw [Real.sqrt_inv, ← div_eq_mul_inv] at hle
      have hs : 1 - q₀ ≤ Real.sqrt (1 - q₀) := by
        have : (1 - q₀) ^ 2 ≤ 1 - q₀ := by nlinarith
        calc 1 - q₀ = Real.sqrt ((1 - q₀) ^ 2) := (Real.sqrt_sq h1q₀.le).symm
          _ ≤ Real.sqrt (1 - q₀) := Real.sqrt_le_sqrt this
      rw [le_div_iff₀ (mul_pos h1q hwpos)]
      have hmul : (1 - q) * deSitterVolScale q ≤ q / Real.sqrt (1 - q₀) := by
        simpa only [one_mul] using mul_le_mul (by linarith [hq.1]) hle hwpos.le zero_le_one
      have h1 : (1 - q₀) * ((1 - q) * deSitterVolScale q) ≤
          Real.sqrt (1 - q₀) * (q / Real.sqrt (1 - q₀)) :=
        mul_le_mul hs hmul (by positivity) (Real.sqrt_nonneg _)
      rwa [mul_div_cancel₀ _ (Real.sqrt_pos.mpr h1q₀).ne'] at h1
    have hpow : q ^ 2 * Real.sqrt q ≤
        (deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q) :=
      mul_le_mul (pow_le_pow_left₀ hq.1.le hge 2) (Real.sqrt_le_sqrt hge)
        (Real.sqrt_nonneg _) (sq_nonneg _)
    have hcp : C_E + 60 * (|A₀| + |A₁| + |A₂| + |B₁| + |B₂|) / (1 - q₀) ^ 3 =
        C_pull * (1 - q₀) := by simp only [C_pull]; field_simp [h1q₀.ne']
    calc |R q| ≤ (C_pull * (1 - q₀)) *
          ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) :=
          hRq.trans (by rw [hcp]; exact mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) * (1 - q₀) := by ring
      _ ≤ C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
          (q / ((1 - q) * deSitterVolScale q)) :=
          mul_le_mul_of_nonneg_left hwp_ge (by positivity)
  have hMajL_int : IntegrableOn (fun q : ℝ =>
      C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
        (64 * Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2)) *
        (q / ((1 - q) * deSitterVolScale q))) (Ioo (0 : ℝ) q₀) := by
    have hm : Measurable fun q : ℝ =>
        C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
          (64 * Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2)) *
          (q / ((1 - q) * deSitterVolScale q)) :=
      (((measurable_const.mul ((measurable_deSitterVolScale.pow_const 2).mul
        (Real.continuous_sqrt.measurable.comp measurable_deSitterVolScale))).mul
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (((measurable_const.mul (measurable_deSitterVolScale.pow_const 2)).neg).div_const 2)))).mul
        (measurable_id.div ((measurable_const.sub measurable_id).mul measurable_deSitterVolScale)))
    refine Integrable.of_bound hm.aestronglyMeasurable
      (C_pull * (w₀ ^ 2 * Real.sqrt w₀) * 64 * (1 / (1 - q₀))) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun q hq => ?_)
    have hq0' : 0 < q := hq.1
    have hwpos : 0 < deSitterVolScale q :=
      lt_of_lt_of_le hq.1 (deSitterVolScale_ge hq.1 (hq.2.trans hq₀1))
    have hwle : deSitterVolScale q ≤ w₀ := deSitterVolScale_mono hq.1.le hq.2.le hq₀1
    have h1q : 0 < 1 - q := by linarith [hq.2]
    have hqq' : 1 - q₀ < 1 - q := by linarith [hq.2]
    have hder : q / ((1 - q) * deSitterVolScale q) ≤ 1 / (1 - q₀) := by
      rw [div_le_div_iff₀ (mul_pos h1q hwpos) h1q₀]
      have hge := deSitterVolScale_ge hq.1 (hq.2.trans hq₀1)
      nlinarith
    have hexp : 64 * Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2) ≤ 64 := by
      have : Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (deSitterVolScale q)])
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : (deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q) ≤
        w₀ ^ 2 * Real.sqrt w₀ :=
      mul_le_mul (pow_le_pow_left₀ hwpos.le hwle 2) (Real.sqrt_le_sqrt hwle)
        (Real.sqrt_nonneg _) (sq_nonneg w₀)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC_pull_nn) hexp
      (by positivity) (by positivity)) hder (by positivity) (by positivity)
  have hMajR_int : IntegrableOn (fun w : ℝ =>
      C_pull * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2))) (Ioo (0 : ℝ) w₀) :=
    ((by fun_prop : Continuous fun w : ℝ =>
      C_pull * (w ^ 2 * Real.sqrt w) *
        (64 * Real.exp (-(β * w ^ 2) / 2))).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hR_bound : |∫ q in Ioo (0 : ℝ) q₀, R q * layerKernel (β * (deSitterVolScale q) ^ 2)| ≤
      256 * C_pull / (β * Real.sqrt β * Real.sqrt (Real.sqrt β)) := by
    have hnorm : |∫ q in Ioo (0 : ℝ) q₀, R q * layerKernel (β * (deSitterVolScale q) ^ 2)| ≤
        ∫ q in Ioo (0 : ℝ) q₀,
          C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
            (64 * Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2)) *
            (q / ((1 - q) * deSitterVolScale q)) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hMajL_int ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun q hq => ?_)
      have hq0' : 0 < q := hq.1
      have h1q : 0 < 1 - q := by linarith [hq.2]
      have hwpos : 0 < deSitterVolScale q :=
        lt_of_lt_of_le hq.1 (deSitterVolScale_ge hq.1 (hq.2.trans hq₀1))
      rw [Real.norm_eq_abs, abs_mul]
      have hk := abs_layerKernel_nonneg_le (mul_nonneg hβ.le (sq_nonneg (deSitterVolScale q)))
      calc |R q| * |layerKernel (β * (deSitterVolScale q) ^ 2)|
          ≤ (C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
              (q / ((1 - q) * deSitterVolScale q))) *
              (64 * Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2)) :=
            mul_le_mul (hR_pt q hq) hk (abs_nonneg _) (by positivity)
        _ = C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
              (64 * Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2)) *
              (q / ((1 - q) * deSitterVolScale q)) := by ring
    have hmaj_eq := integral_comp_deSitterVolScale hq₀ hq₀1
      (by fun_prop : Continuous fun w : ℝ =>
        C_pull * (w ^ 2 * Real.sqrt w) * (64 * Real.exp (-(β * w ^ 2) / 2))).continuousOn
      hMajL_int hMajR_int
    dsimp only [deSitterVolScaleDeriv] at hmaj_eq
    rw [hmaj_eq] at hnorm
    have hsc := integral_Ioo_w52_exp_scaled_le (w₀ := w₀) hC_pull_nn hβ
    dsimp only [w52ExpScaled] at hsc
    rw [Real.sqrt_inv, Real.sqrt_inv] at hsc
    refine hnorm.trans (hsc.trans (le_of_eq ?_))
    field_simp [hβ.ne', hsβ.ne', hssβ.ne']
  have hIntR : IntegrableOn (fun q : ℝ => R q * layerKernel (β * (deSitterVolScale q) ^ 2))
      (Ioo (0 : ℝ) q₀) := by
    have hRmeas : AEStronglyMeasurable R (volume.restrict (Ioo (0 : ℝ) q₀)) :=
      hGmeas.sub ((hPw_meas.comp measurable_deSitterVolScale).mul
        (measurable_id.div ((measurable_const.sub measurable_id).mul
          measurable_deSitterVolScale))).aestronglyMeasurable
    refine Integrable.mono' hMajL_int
      (hRmeas.mul (hk_cont.measurable.comp measurable_deSitterVolScale).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun q hq => ?_)
    have hq0' : 0 < q := hq.1
    have h1q : 0 < 1 - q := by linarith [hq.2]
    have hwpos : 0 < deSitterVolScale q :=
      lt_of_lt_of_le hq.1 (deSitterVolScale_ge hq.1 (hq.2.trans hq₀1))
    rw [Real.norm_eq_abs, abs_mul]
    have hk' := abs_layerKernel_nonneg_le (mul_nonneg hβ.le (sq_nonneg (deSitterVolScale q)))
    calc |R q| * |layerKernel (β * (deSitterVolScale q) ^ 2)|
        ≤ (C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
            (q / ((1 - q) * deSitterVolScale q))) *
            (64 * Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2)) :=
          mul_le_mul (hR_pt q hq) hk' (abs_nonneg _) (by positivity)
      _ = C_pull * ((deSitterVolScale q) ^ 2 * Real.sqrt (deSitterVolScale q)) *
            (64 * Real.exp (-(β * (deSitterVolScale q) ^ 2) / 2)) *
            (q / ((1 - q) * deSitterVolScale q)) := by ring
  have hG_split : ∫ q in Ioo (0 : ℝ) q₀, G q * layerKernel (ρ * ds4VolP q) =
      (∫ w in Ioo (0 : ℝ) w₀, P_w w * layerKernel (β * w ^ 2)) +
      (∫ q in Ioo (0 : ℝ) q₀, R q * layerKernel (β * (deSitterVolScale q) ^ 2)) := by
    have hcongr : EqOn (fun q : ℝ => G q * layerKernel (ρ * ds4VolP q))
        (fun q : ℝ => P_w (deSitterVolScale q) * layerKernel (β * (deSitterVolScale q) ^ 2) *
            (q / ((1 - q) * deSitterVolScale q)) +
          R q * layerKernel (β * (deSitterVolScale q) ^ 2)) (Ioo 0 q₀) := by
      intro q hq
      dsimp only
      have hvol : ρ * ds4VolP q = β * (deSitterVolScale q) ^ 2 := by
        have hpos : 0 ≤ 2 * (-Real.log (1 - q) - q) :=
          (sq_nonneg q).trans (two_mul_psi_pos hq.1 (hq.2.trans hq₀1))
        rw [ds4VolP, deSitterVolScale, Real.sq_sqrt hpos]
        simp only [β]; ring
      rw [hvol]
      simp only [R]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_add hIntPL hIntR, hpull_eq]
  have hscale_fac : 4 * Real.sqrt ρ / Real.sqrt 6 = 2 / Real.sqrt Real.pi * Real.sqrt β := by
    have hsq : Real.sqrt β = Real.sqrt ρ * Real.sqrt (2 * Real.pi / 3) := by
      simp only [β]; exact Real.sqrt_mul hρ.le _
    rw [hsq]
    have h1 : Real.sqrt (2 * Real.pi / 3) * Real.sqrt 6 = 2 * Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi / 3),
        show 2 * Real.pi / 3 * 6 = 4 * Real.pi by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    have s1 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have s2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [div_eq_iff s1]
    calc 4 * Real.sqrt ρ
        = 2 / Real.sqrt Real.pi * Real.sqrt ρ * (2 * Real.sqrt Real.pi) := by field_simp [s2]; ring
      _ = 2 / Real.sqrt Real.pi * Real.sqrt ρ * (Real.sqrt (2 * Real.pi / 3) * Real.sqrt 6) := by
          rw [h1]
      _ = 2 / Real.sqrt Real.pi * (Real.sqrt ρ * Real.sqrt (2 * Real.pi / 3)) * Real.sqrt 6 := by
          ring
  rw [hG_split, hscale_fac]
  have hmain_eq : 2 / Real.sqrt Real.pi * Real.sqrt β *
        (ρ * (8 * Real.pi * ((∫ w in Ioo (0 : ℝ) w₀, P_w w * layerKernel (β * w ^ 2)) +
          ∫ q in Ioo (0 : ℝ) q₀, R q * layerKernel (β * (deSitterVolScale q) ^ 2))) + b₁) -
        2 * (b₂ - b₁) =
      (2 / Real.sqrt Real.pi) *
        ((Real.sqrt β * (12 * β * (∫ w in Ioo (0 : ℝ) w₀, P_w w * layerKernel (β * w ^ 2)) + B₁) -
            Real.sqrt Real.pi * B₂) +
          12 * (β * Real.sqrt β) *
            (∫ q in Ioo (0 : ℝ) q₀, R q * layerKernel (β * (deSitterVolScale q) ^ 2))) := by
    have s2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    simp only [β, B₁, B₂]
    field_simp [s2]
    ring
  rw [hmain_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hPbound := asymptotic_w_bound (F := P_w) (w₀ := w₀) (A₀ := A₀) (A₁ := A₁) (A₂ := A₂)
    (B₁ := B₁) (B₂ := B₂) (C_E := 0) (β := β) hw₀ le_rfl hβ hPw_meas.aestronglyMeasurable
    (fun w _ => by simp only [P_w, sub_self, abs_zero, zero_mul, le_refl])
  rw [← Real.log_sqrt hβ.le, Real.sqrt_inv, Real.sqrt_inv, ← div_eq_mul_inv] at hPbound
  simp only [mul_zero, zero_div, add_zero] at hPbound
  have hR_scaled : |12 * (β * Real.sqrt β) *
        (∫ q in Ioo (0 : ℝ) q₀, R q * layerKernel (β * (deSitterVolScale q) ^ 2))| ≤
      3072 * C_pull / Real.sqrt (Real.sqrt β) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 12 * (β * Real.sqrt β))]
    calc 12 * (β * Real.sqrt β) *
          |∫ q in Ioo (0 : ℝ) q₀, R q * layerKernel (β * (deSitterVolScale q) ^ 2)|
        ≤ 12 * (β * Real.sqrt β) *
          (256 * C_pull / (β * Real.sqrt β * Real.sqrt (Real.sqrt β))) :=
          mul_le_mul_of_nonneg_left hR_bound (by positivity)
      _ = 3072 * C_pull / Real.sqrt (Real.sqrt β) := by
          field_simp [hβ.ne', hsβ.ne', hssβ.ne']; ring
  exact (abs_add_le _ _).trans (add_le_add hPbound hR_scaled)

theorem ds4_master_bound {F : ℝ → ℝ} {p₀ pmax A₀ A₁ A₂ B₁ B₂ C ρ : ℝ}
    (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1) (hp₀max : p₀ ≤ pmax) (hpmax1 : pmax < 1)
    (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hFint : IntegrableOn F (Ioo (0 : ℝ) pmax))
    (hF : ∀ p ∈ Ioo (0 : ℝ) p₀,
      |F p - (A₀ + A₁ * p + A₂ * p ^ 2 + (B₁ * p + B₂ * p ^ 2) * Real.log p)| ≤
        C * (p ^ 2 * Real.sqrt p)) :
    let w₀ := deSitterVolScale p₀
    let a₀ := A₀ / (8 * Real.pi)
    let a₁ := A₁ / (8 * Real.pi)
    let a₂ := A₂ / (8 * Real.pi)
    let b₁ := -(B₁ / (8 * Real.pi))
    let b₂ := -(B₂ / (8 * Real.pi))
    let c₀ := a₀
    let c₁ := a₁ - 2 / 3 * a₀
    let d₁ := b₁
    let d₂ := b₂ - b₁
    let c₂ := a₂ - a₁ + 1 / 12 * a₀ + 1 / 3 * b₁
    let C_pull := (C / (8 * Real.pi) + 60 * (|c₀| + |c₁| + |c₂| + |d₁| + |d₂|) / (1 - p₀) ^ 3) /
      (1 - p₀)
    |4 * Real.sqrt (ρ / 6) *
        (ρ * (∫ p in Ioo (0 : ℝ) pmax, layerKernel (ρ * ds4VolP p) * F p) -
          B₁ / (8 * Real.pi)) -
        (B₁ - B₂) / (4 * Real.pi)| ≤
      2 * Real.sqrt Real.pi⁻¹ *
        (48000 * (|c₀| * (ρ * (2 * Real.pi / 3)) +
          |c₁| * Real.sqrt (ρ * (2 * Real.pi / 3)) + |c₂| +
          |d₁| * (Real.sqrt (ρ * (2 * Real.pi / 3)) *
            (|Real.log (ρ * (2 * Real.pi / 3)) / 2| + 1)) +
          |d₂| * (|Real.log (ρ * (2 * Real.pi / 3)) / 2| + 2)) *
          Real.exp (-(ρ * (2 * Real.pi / 3) * w₀ ^ 2) / 2) +
        3072 * C_pull * Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3))⁻¹)) +
      256 * ρ * Real.sqrt ρ * Real.exp (-(ρ * (2 * Real.pi / 3) * w₀ ^ 2) / 2) *
        ∫ p in Ico p₀ pmax, |F p| := by
  intro w₀ a₀ a₁ a₂ b₁ b₂ c₀ c₁ d₁ d₂ c₂ C_pull
  set β := ρ * (2 * Real.pi / 3)
  have h8pi : 0 < 8 * Real.pi := by positivity
  have hβ : 0 < β := by positivity
  rw [Real.sqrt_div hρ.le 6, ← mul_div_assoc, Real.sqrt_inv, ← div_eq_mul_inv,
    ← Real.log_sqrt hβ.le, Real.sqrt_inv, Real.sqrt_inv, ← div_eq_mul_inv]
  have hw₀ : 0 < w₀ := lt_of_lt_of_le hp₀ (deSitterVolScale_ge hp₀ hp₀1)
  have hk_bd : ∀ p ∈ Ioo (0 : ℝ) pmax, |layerKernel (ρ * ds4VolP p)| ≤ 64 := by
    intro p hp
    have hv : 0 ≤ ds4VolP p := by
      have h := two_mul_psi_pos hp.1 (hp.2.trans hpmax1)
      rw [ds4VolP]
      have hpsi : 0 ≤ -Real.log (1 - p) - p := by nlinarith [sq_nonneg p]
      positivity
    exact (abs_layerKernel_nonneg_le (mul_nonneg hρ.le hv)).trans (by
      have : Real.exp (-(ρ * ds4VolP p) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hρ.le hv])
      linarith)
  have hKF_int : IntegrableOn (fun p : ℝ => layerKernel (ρ * ds4VolP p) * F p)
      (Ioo (0 : ℝ) pmax) := by
    have hk_meas : Measurable fun p : ℝ => layerKernel (ρ * ds4VolP p) := by
      unfold ds4VolP layerKernel layerPolynomial; fun_prop
    refine Integrable.mono' (hFint.norm.const_mul 64)
      (hk_meas.aestronglyMeasurable.mul hFint.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hk_bd p hp) (abs_nonneg _)
  have hsplit : ∫ p in Ioo (0 : ℝ) pmax, layerKernel (ρ * ds4VolP p) * F p =
      (∫ p in Ioo (0 : ℝ) p₀, layerKernel (ρ * ds4VolP p) * F p) +
      (∫ p in Ico p₀ pmax, layerKernel (ρ * ds4VolP p) * F p) := by
    have hu : Ioo (0 : ℝ) p₀ ∪ Ico p₀ pmax = Ioo (0 : ℝ) pmax := Ioo_union_Ico_eq_Ioo hp₀ hp₀max
    rw [← hu]
    exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.2)
      measurableSet_Ico
      (hKF_int.mono_set (Ioo_subset_Ioo_right hp₀max))
      (hKF_int.mono_set (fun p (hp : p ∈ Ico p₀ pmax) => ⟨hp₀.trans_le hp.1, hp.2⟩))
  have hinner_eq : ∫ p in Ioo (0 : ℝ) p₀, layerKernel (ρ * ds4VolP p) * F p =
      8 * Real.pi * ∫ p in Ioo (0 : ℝ) p₀, (F p / (8 * Real.pi)) * layerKernel (ρ * ds4VolP p) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun p _ => ?_
    field_simp [h8pi.ne']
  have hG_hyp : ∀ p ∈ Ioo (0 : ℝ) p₀,
      |F p / (8 * Real.pi) - (a₀ + a₁ * p + a₂ * p ^ 2 +
        (b₁ * p + b₂ * p ^ 2) * Real.log (1 / p))| ≤ (C / (8 * Real.pi)) * (p ^ 2 * Real.sqrt p) := by
    intro p hp
    have heq : F p / (8 * Real.pi) - (a₀ + a₁ * p + a₂ * p ^ 2 +
        (b₁ * p + b₂ * p ^ 2) * Real.log (1 / p)) =
        (F p - (A₀ + A₁ * p + A₂ * p ^ 2 + (B₁ * p + B₂ * p ^ 2) * Real.log p)) /
          (8 * Real.pi) := by
      rw [one_div, Real.log_inv]
      simp only [a₀, a₁, a₂, b₁, b₂]
      field_simp [h8pi.ne']
      ring
    rw [heq, abs_div, abs_of_pos h8pi, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hF p hp) h8pi.le
  have hG_meas : AEStronglyMeasurable (fun p : ℝ => F p / (8 * Real.pi))
      (volume.restrict (Ioo (0 : ℝ) p₀)) :=
    ((hFint.mono_set (Ioo_subset_Ioo_right hp₀max)).div_const (8 * Real.pi)).aestronglyMeasurable
  have hmain := asymptotic_q_bound hp₀ hp₀1 (div_nonneg hC h8pi.le) hρ hG_meas hG_hyp
  dsimp only at hmain
  rw [Real.sqrt_div hρ.le 6, ← mul_div_assoc, Real.sqrt_inv, ← div_eq_mul_inv,
    ← Real.log_sqrt hβ.le, Real.sqrt_inv, Real.sqrt_inv, ← div_eq_mul_inv] at hmain
  have htail : |4 * Real.sqrt ρ / Real.sqrt 6 *
      (ρ * ∫ p in Ico p₀ pmax, layerKernel (ρ * ds4VolP p) * F p)| ≤
      256 * ρ * Real.sqrt ρ * Real.exp (-(β * w₀ ^ 2) / 2) * ∫ p in Ico p₀ pmax, |F p| := by
    have hvol_tail : ∀ p ∈ Ico p₀ pmax, β * w₀ ^ 2 ≤ ρ * ds4VolP p := by
      intro p hp
      have hmono := deSitterVolScale_mono hp₀.le hp.1 (hp.2.trans hpmax1)
      have hsq1 : w₀ ^ 2 = 2 * (-Real.log (1 - p₀) - p₀) :=
        Real.sq_sqrt ((sq_nonneg p₀).trans (two_mul_psi_pos hp₀ hp₀1))
      have hsq2 : (deSitterVolScale p) ^ 2 = 2 * (-Real.log (1 - p) - p) :=
        Real.sq_sqrt ((sq_nonneg p).trans (two_mul_psi_pos (hp₀.trans_le hp.1)
          (hp.2.trans hpmax1)))
      have hle : w₀ ^ 2 ≤ (deSitterVolScale p) ^ 2 := pow_le_pow_left₀ hw₀.le hmono 2
      have hpsi : 2 * (-Real.log (1 - p₀) - p₀) ≤ 2 * (-Real.log (1 - p) - p) := by linarith
      have h1 : ρ * ds4VolP p = β * (2 * (-Real.log (1 - p) - p)) := by
        simp only [ds4VolP, β]; ring
      rw [h1, hsq1]
      exact mul_le_mul_of_nonneg_left hpsi hβ.le
    have hint_norm : |∫ p in Ico p₀ pmax, layerKernel (ρ * ds4VolP p) * F p| ≤
        64 * Real.exp (-(β * w₀ ^ 2) / 2) * ∫ p in Ico p₀ pmax, |F p| := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le
        (((hFint.mono_set (fun p (hp : p ∈ Ico p₀ pmax) =>
          ⟨hp₀.trans_le hp.1, hp.2⟩)).norm).const_mul _) ?_
      refine (ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun p hp => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hvp := hvol_tail p hp
      have hk : |layerKernel (ρ * ds4VolP p)| ≤ 64 * Real.exp (-(β * w₀ ^ 2) / 2) :=
        (abs_layerKernel_nonneg_le ((mul_nonneg hβ.le (sq_nonneg w₀)).trans hvp)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
      exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    have h6 : (1 : ℝ) ≤ Real.sqrt 6 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hfac : 4 * Real.sqrt ρ / Real.sqrt 6 * ρ ≤ 4 * ρ * Real.sqrt ρ := by
      have hdiv : 4 * Real.sqrt ρ / Real.sqrt 6 ≤ 4 * Real.sqrt ρ :=
        div_le_self (by positivity) h6
      have hm := mul_le_mul_of_nonneg_right hdiv hρ.le
      linarith
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.sqrt ρ / Real.sqrt 6),
      abs_of_pos hρ]
    calc 4 * Real.sqrt ρ / Real.sqrt 6 * (ρ * |∫ p in Ico p₀ pmax, layerKernel (ρ * ds4VolP p) * F p|)
        = (4 * Real.sqrt ρ / Real.sqrt 6 * ρ) *
            |∫ p in Ico p₀ pmax, layerKernel (ρ * ds4VolP p) * F p| := by ring
      _ ≤ (4 * ρ * Real.sqrt ρ) *
            (64 * Real.exp (-(β * w₀ ^ 2) / 2) * ∫ p in Ico p₀ pmax, |F p|) :=
          mul_le_mul hfac hint_norm (abs_nonneg _) (by positivity)
      _ = 256 * ρ * Real.sqrt ρ * Real.exp (-(β * w₀ ^ 2) / 2) * ∫ p in Ico p₀ pmax, |F p| := by
          ring
  have hgoal_split : 4 * Real.sqrt ρ / Real.sqrt 6 *
        (ρ * (∫ p in Ioo (0 : ℝ) pmax, layerKernel (ρ * ds4VolP p) * F p) -
          B₁ / (8 * Real.pi)) - (B₁ - B₂) / (4 * Real.pi) =
      (4 * Real.sqrt ρ / Real.sqrt 6 *
        (ρ * (8 * Real.pi * ∫ p in Ioo (0 : ℝ) p₀, (F p / (8 * Real.pi)) * layerKernel (ρ * ds4VolP p)) +
          b₁) - 2 * (b₂ - b₁)) +
      4 * Real.sqrt ρ / Real.sqrt 6 *
        (ρ * ∫ p in Ico p₀ pmax, layerKernel (ρ * ds4VolP p) * F p) := by
    rw [hsplit, hinner_eq]
    simp only [b₁, b₂]
    field_simp [Real.pi_pos.ne']
    ring
  rw [hgoal_split]
  exact (abs_add_le _ _).trans (add_le_add hmain htail)

def ds4MasterOp (F : ℝ → ℝ) (pmax B₁ ρ : ℝ) : ℝ :=
  4 * Real.sqrt ρ / Real.sqrt 6 *
    (ρ * (∫ p in Ioo (0 : ℝ) pmax, layerKernel (ρ * ds4VolP p) * F p) - B₁ / (8 * Real.pi))

theorem ds4_master_tendsto {F : ℝ → ℝ} {p₀ pmax A₀ A₁ A₂ B₁ B₂ C : ℝ}
    (hp₀ : 0 < p₀) (hp₀max : p₀ ≤ pmax) (hpmax1 : pmax < 1) (hC : 0 ≤ C)
    (hFint : IntegrableOn F (Ioo (0 : ℝ) pmax))
    (hF : ∀ p ∈ Ioo (0 : ℝ) p₀,
      |F p - (A₀ + A₁ * p + A₂ * p ^ 2 + (B₁ * p + B₂ * p ^ 2) * Real.log p)| ≤
        C * (p ^ 2 * Real.sqrt p)) :
    Tendsto (ds4MasterOp F pmax B₁) atTop (𝓝 ((B₁ - B₂) / (4 * Real.pi))) := by
  unfold ds4MasterOp
  let w₀ := deSitterVolScale p₀
  let a₀ := A₀ / (8 * Real.pi)
  let a₁ := A₁ / (8 * Real.pi)
  let a₂ := A₂ / (8 * Real.pi)
  let b₁ := -(B₁ / (8 * Real.pi))
  let b₂ := -(B₂ / (8 * Real.pi))
  let c₀ := a₀
  let c₁ := a₁ - 2 / 3 * a₀
  let d₁ := b₁
  let d₂ := b₂ - b₁
  let c₂ := a₂ - a₁ + 1 / 12 * a₀ + 1 / 3 * b₁
  let C_pull := (C / (8 * Real.pi) + 60 * (|c₀| + |c₁| + |c₂| + |d₁| + |d₂|) / (1 - p₀) ^ 3) /
    (1 - p₀)
  let T_tail := ∫ p in Ico p₀ pmax, |F p|
  have hp₀1 : p₀ < 1 := hp₀max.trans_lt hpmax1
  have h1p₀ : 0 < 1 - p₀ := by linarith
  have hw₀ : 0 < w₀ := lt_of_lt_of_le hp₀ (deSitterVolScale_ge hp₀ hp₀1)
  have hC_pull : 0 ≤ C_pull := by positivity
  have hT_tail : 0 ≤ T_tail := setIntegral_nonneg measurableSet_Ico fun _ _ => abs_nonneg _
  have hc : 0 < w₀ ^ 2 / 2 := by positivity
  have hβ_top : Tendsto (fun ρ : ℝ => ρ * (2 * Real.pi / 3)) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  have h1 : Tendsto (fun β : ℝ => β * Real.exp (-(w₀ ^ 2 / 2) * β)) atTop (𝓝 0) := by
    have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)).div_const (w₀ ^ 2 / 2)
    rw [zero_div] at ht
    refine ht.congr fun β => ?_
    simp only [Function.comp_apply, id_eq, pow_one]
    have hmul : -(w₀ ^ 2 / 2 * β) = -(w₀ ^ 2 / 2) * β := by ring
    rw [hmul]
    field_simp [hc.ne']
  have h2 : Tendsto (fun β : ℝ => 3072 * C_pull / Real.sqrt (Real.sqrt β)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)
  have h3 : Tendsto (fun β : ℝ => β ^ 2 * Real.exp (-(w₀ ^ 2 / 2) * β)) atTop (𝓝 0) := by
    have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hc)).div_const ((w₀ ^ 2 / 2) ^ 2)
    rw [zero_div] at ht
    refine ht.congr fun β => ?_
    simp only [Function.comp_apply, id_eq]
    have hmul : -(w₀ ^ 2 / 2 * β) = -(w₀ ^ 2 / 2) * β := by ring
    rw [hmul]
    field_simp [hc.ne']
  have htot : Tendsto (fun ρ : ℝ =>
      (2 / Real.sqrt Real.pi) *
        (48000 * ((|c₀| + |c₁| + |c₂| + 2 * |d₁| + 3 * |d₂|) *
          ((ρ * (2 * Real.pi / 3)) * Real.exp (-(w₀ ^ 2 / 2) * (ρ * (2 * Real.pi / 3))))) +
        3072 * C_pull / Real.sqrt (Real.sqrt (ρ * (2 * Real.pi / 3)))) +
      256 * T_tail * ((ρ * (2 * Real.pi / 3)) ^ 2 *
        Real.exp (-(w₀ ^ 2 / 2) * (ρ * (2 * Real.pi / 3))))) atTop (𝓝 0) := by
    have ha := ((h1.comp hβ_top).const_mul (|c₀| + |c₁| + |c₂| + 2 * |d₁| + 3 * |d₂|)).const_mul 48000
    have hb := h2.comp hβ_top
    have hc' := (h3.comp hβ_top).const_mul (256 * T_tail)
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      ((ha.add hb).const_mul (2 / Real.sqrt Real.pi)).add hc'
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htot) ε hε
  refine ⟨max N (max 1 (3 / (2 * Real.pi))), fun ρ hρ => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
  have hρ0 : 0 < ρ := by linarith
  set β := ρ * (2 * Real.pi / 3)
  have hβ1 : 1 ≤ β := by
    have h1' : 3 / (2 * Real.pi) ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
    have hpi := Real.pi_pos
    have hm := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ 2 * Real.pi / 3)
    have hcancel : 3 / (2 * Real.pi) * (2 * Real.pi / 3) = 1 := by field_simp [hpi.ne']
    have hβeq : β = ρ * (2 * Real.pi / 3) := rfl
    linarith
  have hβ0 : 0 < β := by linarith
  have hsβ1 : 1 ≤ Real.sqrt β := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ1
  have hsβle : Real.sqrt β ≤ β := by
    have : β ≤ β ^ 2 := by nlinarith
    calc Real.sqrt β ≤ Real.sqrt (β ^ 2) := Real.sqrt_le_sqrt this
      _ = β := Real.sqrt_sq hβ0.le
  have hlog : |Real.log (Real.sqrt β)| ≤ Real.sqrt β := by
    rw [abs_of_nonneg (Real.log_nonneg hsβ1)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < Real.sqrt β by linarith)]
  have hprod : Real.sqrt β * (|Real.log (Real.sqrt β)| + 1) ≤ 2 * β := by
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
    nlinarith
  have hlog2 : |Real.log (Real.sqrt β)| + 2 ≤ 3 * β := by linarith
  have hb := ds4_master_bound hp₀ hp₀1 hp₀max hpmax1 hC hρ0 hFint hF
  dsimp only at hb
  rw [Real.sqrt_div hρ0.le 6, ← mul_div_assoc, Real.sqrt_inv, ← div_eq_mul_inv,
    ← Real.log_sqrt hβ0.le, Real.sqrt_inv, Real.sqrt_inv, ← div_eq_mul_inv] at hb
  have hb' : |4 * Real.sqrt ρ / Real.sqrt 6 *
        (ρ * (∫ p in Ioo (0 : ℝ) pmax, layerKernel (ρ * ds4VolP p) * F p) -
          B₁ / (8 * Real.pi)) - (B₁ - B₂) / (4 * Real.pi)| ≤
      (2 / Real.sqrt Real.pi) *
        (48000 * (|c₀| * β + |c₁| * Real.sqrt β + |c₂| +
          |d₁| * (Real.sqrt β * (|Real.log (Real.sqrt β)| + 1)) +
          |d₂| * (|Real.log (Real.sqrt β)| + 2)) * Real.exp (-(β * w₀ ^ 2) / 2) +
        3072 * C_pull / Real.sqrt (Real.sqrt β)) +
      256 * ρ * Real.sqrt ρ * Real.exp (-(β * w₀ ^ 2) / 2) * T_tail := hb
  have hNρ := hN ρ ((le_max_left _ _).trans hρ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNρ
  rw [Real.dist_eq]
  have hexp : -(β * w₀ ^ 2) / 2 = -(w₀ ^ 2 / 2) * β := by ring
  have hlin : |c₀| * β + |c₁| * Real.sqrt β + |c₂| +
      |d₁| * (Real.sqrt β * (|Real.log (Real.sqrt β)| + 1)) +
      |d₂| * (|Real.log (Real.sqrt β)| + 2) ≤
      (|c₀| + |c₁| + |c₂| + 2 * |d₁| + 3 * |d₂|) * β := by
    nlinarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg d₁, abs_nonneg d₂]
  have hstep1 : 48000 * (|c₀| * β + |c₁| * Real.sqrt β + |c₂| +
        |d₁| * (Real.sqrt β * (|Real.log (Real.sqrt β)| + 1)) +
        |d₂| * (|Real.log (Real.sqrt β)| + 2)) * Real.exp (-(β * w₀ ^ 2) / 2) ≤
      48000 * ((|c₀| + |c₁| + |c₂| + 2 * |d₁| + 3 * |d₂|) *
        (β * Real.exp (-(w₀ ^ 2 / 2) * β))) := by
    rw [hexp]
    have hm := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(w₀ ^ 2 / 2) * β)).le
    linarith
  have hstep2 : 256 * ρ * Real.sqrt ρ * Real.exp (-(β * w₀ ^ 2) / 2) * T_tail ≤
      256 * T_tail * (β ^ 2 * Real.exp (-(w₀ ^ 2 / 2) * β)) := by
    rw [hexp]
    have hρleβ : ρ ≤ β := by
      have : (1 : ℝ) ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
      calc ρ = ρ * 1 := (mul_one ρ).symm
        _ ≤ ρ * (2 * Real.pi / 3) := mul_le_mul_of_nonneg_left this hρ0.le
    have hsρle : Real.sqrt ρ ≤ ρ := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      calc Real.sqrt ρ ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt this
        _ = ρ := Real.sqrt_sq hρ0.le
    have hρprod : ρ * Real.sqrt ρ ≤ β ^ 2 := by
      have h1' : ρ * Real.sqrt ρ ≤ ρ * ρ := mul_le_mul_of_nonneg_left hsρle hρ0.le
      have h2' : ρ * ρ ≤ β * β := mul_le_mul hρleβ hρleβ hρ0.le hβ0.le
      linarith [show β * β = β ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_right hρprod (Real.exp_pos (-(w₀ ^ 2 / 2) * β)).le
    have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 256 * T_tail)
    linarith
  have hpart1 := mul_le_mul_of_nonneg_left
    (add_le_add hstep1 (le_refl (3072 * C_pull / Real.sqrt (Real.sqrt β))))
    (by positivity : 0 ≤ 2 / Real.sqrt Real.pi)
  exact (hb'.trans (add_le_add hpart1 hstep2)).trans_lt hNρ

end AsymptoticEngine

section TaylorAndRationalHelpers

private theorem nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hg0 : 0 ≤ g 0) (hd : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt g (g' x) x)
    (hnn : ∀ x ∈ Icc (0 : ℝ) a, 0 ≤ g' x) : ∀ x ∈ Icc (0 : ℝ) a, 0 ≤ g x := by
  have hm : MonotoneOn g (Icc 0 a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx))
  intro x hx
  exact hg0.trans (hm ⟨le_rfl, ha⟩ hx hx.1)

private theorem taylor1_bound {f f' : ℝ → ℝ} {a M : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt f (f' x) x)
    (hM : ∀ x ∈ Icc (0 : ℝ) a, |f' x| ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) a, |f x - f 0| ≤ M * x := by
  have hlo : ∀ x ∈ Icc (0 : ℝ) a, 0 ≤ M * x - (f x - f 0) :=
    nonneg_of_deriv_nonneg (g' := fun x => M - f' x) ha (by ring_nf; exact le_rfl)
      (fun x hx => by
        have h : HasDerivAt (fun t : ℝ => M * t - (f t - f 0)) _ x :=
          ((hasDerivAt_id x).const_mul M).sub ((h1 x hx).sub (hasDerivAt_const x (f 0)))
        convert h using 1; ring)
      (fun x hx => by linarith [(abs_le.mp (hM x hx)).2])
  have hhi : ∀ x ∈ Icc (0 : ℝ) a, 0 ≤ M * x + (f x - f 0) :=
    nonneg_of_deriv_nonneg (g' := fun x => M + f' x) ha (by ring_nf; exact le_rfl)
      (fun x hx => by
        have h : HasDerivAt (fun t : ℝ => M * t + (f t - f 0)) _ x :=
          ((hasDerivAt_id x).const_mul M).add ((h1 x hx).sub (hasDerivAt_const x (f 0)))
        convert h using 1; ring)
      (fun x hx => by linarith [(abs_le.mp (hM x hx)).1])
  intro x hx
  rw [abs_le]
  exact ⟨by linarith [hhi x hx], by linarith [hlo x hx]⟩

private theorem taylor2_bound {f f' f'' : ℝ → ℝ} {a M : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Icc (0 : ℝ) a, |f'' x| ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) a, |f x - (f 0 + f' 0 * x)| ≤ M / 2 * x ^ 2 := by
  have hd1 := taylor1_bound ha h2 hM
  have hlo : ∀ x ∈ Icc (0 : ℝ) a, 0 ≤ M / 2 * x ^ 2 - (f x - (f 0 + f' 0 * x)) :=
    nonneg_of_deriv_nonneg (g' := fun x => M * x - (f' x - f' 0)) ha (by ring_nf; exact le_rfl)
      (fun x hx => by
        have h : HasDerivAt (fun t : ℝ => M / 2 * t ^ 2 - (f t - (f 0 + f' 0 * t))) _ x :=
          ((hasDerivAt_pow 2 x).const_mul (M / 2)).sub
            ((h1 x hx).sub ((hasDerivAt_const x (f 0)).add ((hasDerivAt_id x).const_mul (f' 0))))
        convert h using 1; norm_num; ring)
      (fun x hx => by linarith [(abs_le.mp (hd1 x hx)).2])
  have hhi : ∀ x ∈ Icc (0 : ℝ) a, 0 ≤ M / 2 * x ^ 2 + (f x - (f 0 + f' 0 * x)) :=
    nonneg_of_deriv_nonneg (g' := fun x => M * x + (f' x - f' 0)) ha (by ring_nf; exact le_rfl)
      (fun x hx => by
        have h : HasDerivAt (fun t : ℝ => M / 2 * t ^ 2 + (f t - (f 0 + f' 0 * t))) _ x :=
          ((hasDerivAt_pow 2 x).const_mul (M / 2)).add
            ((h1 x hx).sub ((hasDerivAt_const x (f 0)).add ((hasDerivAt_id x).const_mul (f' 0))))
        convert h using 1; norm_num; ring)
      (fun x hx => by linarith [(abs_le.mp (hd1 x hx)).1])
  intro x hx
  rw [abs_le]
  exact ⟨by linarith [hhi x hx], by linarith [hlo x hx]⟩

private theorem taylor3_bound {f f' f'' f''' : ℝ → ℝ} {a M : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt f'' (f''' x) x)
    (hM : ∀ x ∈ Icc (0 : ℝ) a, |f''' x| ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) a,
      |f x - (f 0 + f' 0 * x + f'' 0 / 2 * x ^ 2)| ≤ M / 6 * x ^ 3 := by
  have hd2 := taylor2_bound ha h2 h3 hM
  have hlo : ∀ x ∈ Icc (0 : ℝ) a,
      0 ≤ M / 6 * x ^ 3 - (f x - (f 0 + f' 0 * x + f'' 0 / 2 * x ^ 2)) :=
    nonneg_of_deriv_nonneg (g' := fun x => M / 2 * x ^ 2 - (f' x - (f' 0 + f'' 0 * x)))
      ha (by ring_nf; exact le_rfl)
      (fun x hx => by
        have h : HasDerivAt (fun t : ℝ =>
            M / 6 * t ^ 3 - (f t - (f 0 + f' 0 * t + f'' 0 / 2 * t ^ 2))) _ x :=
          ((hasDerivAt_pow 3 x).const_mul (M / 6)).sub
            ((h1 x hx).sub (((hasDerivAt_const x (f 0)).add
              ((hasDerivAt_id x).const_mul (f' 0))).add
              ((hasDerivAt_pow 2 x).const_mul (f'' 0 / 2))))
        convert h using 1; norm_num; ring)
      (fun x hx => by linarith [(abs_le.mp (hd2 x hx)).2])
  have hhi : ∀ x ∈ Icc (0 : ℝ) a,
      0 ≤ M / 6 * x ^ 3 + (f x - (f 0 + f' 0 * x + f'' 0 / 2 * x ^ 2)) :=
    nonneg_of_deriv_nonneg (g' := fun x => M / 2 * x ^ 2 + (f' x - (f' 0 + f'' 0 * x)))
      ha (by ring_nf; exact le_rfl)
      (fun x hx => by
        have h : HasDerivAt (fun t : ℝ =>
            M / 6 * t ^ 3 + (f t - (f 0 + f' 0 * t + f'' 0 / 2 * t ^ 2))) _ x :=
          ((hasDerivAt_pow 3 x).const_mul (M / 6)).add
            ((h1 x hx).sub (((hasDerivAt_const x (f 0)).add
              ((hasDerivAt_id x).const_mul (f' 0))).add
              ((hasDerivAt_pow 2 x).const_mul (f'' 0 / 2))))
        convert h using 1; norm_num; ring)
      (fun x hx => by linarith [(abs_le.mp (hd2 x hx)).1])
  intro x hx
  rw [abs_le]
  exact ⟨by linarith [hhi x hx], by linarith [hlo x hx]⟩

private theorem p_cube_le_sq_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ 3 ≤ p ^ 2 * Real.sqrt p := by
  have hsq : p ≤ Real.sqrt p := by
    have : p ^ 2 ≤ p := by nlinarith
    calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp0.le).symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt this
  exact (show p ^ 3 = p ^ 2 * p by ring) ▸ mul_le_mul_of_nonneg_left hsq (sq_nonneg p)

private theorem p_mul_abs_log_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * |Real.log p| ≤ 1 := by
  rw [abs_of_nonpos (Real.log_nonpos hp0.le hp1.le)]
  have hl : Real.log p⁻¹ ≤ p⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
  rw [Real.log_inv] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp0.le
  rw [mul_sub, mul_inv_cancel₀ hp0.ne', mul_one] at hm
  linarith

private theorem p_cube_mul_abs_log_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ 3 * |Real.log p| ≤ 2 * (p ^ 2 * Real.sqrt p) := by
  rw [abs_of_nonpos (Real.log_nonpos hp0.le hp1.le)]
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hl2 : Real.log (1 / Real.sqrt p) ≤ 1 / Real.sqrt p - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq)
  have hl3 : -Real.log p = 2 * Real.log (1 / Real.sqrt p) := by
    rw [one_div, Real.log_inv, Real.log_sqrt hp0.le]; ring
  have hmul : p * (-Real.log p) ≤ 2 * Real.sqrt p := by
    have h1 : p * (1 / Real.sqrt p) = Real.sqrt p := by
      field_simp [hsq.ne']; exact (Real.sq_sqrt hp0.le).symm
    have h2 := mul_le_mul_of_nonneg_left hl2 hp0.le
    have h3 : p * (1 / Real.sqrt p - 1) = Real.sqrt p - p := by rw [mul_sub, h1, mul_one]
    have h4 : p * (-Real.log p) = 2 * (p * Real.log (1 / Real.sqrt p)) := by rw [hl3]; ring
    linarith
  have hm := mul_le_mul_of_nonneg_left hmul (sq_nonneg p)
  linarith [show p ^ 2 * (p * -Real.log p) = p ^ 3 * -Real.log p by ring]

private theorem inv_one_sub_pow_four_approx {p p₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hpp₀ : p ≤ p₀) (hp₀1 : p₀ < 1) :
    |(1 - p)⁻¹ ^ 4 - (1 + 4 * p + 10 * p ^ 2)| ≤ 111 / (1 - p₀) ^ 4 * p ^ 3 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1p₀ : 0 < 1 - p₀ := by linarith
  have heq : (1 - p)⁻¹ ^ 4 - (1 + 4 * p + 10 * p ^ 2) =
      (20 * p ^ 3 - 45 * p ^ 4 + 36 * p ^ 5 - 10 * p ^ 6) / (1 - p) ^ 4 := by
    field_simp [h1p.ne']; ring
  rw [heq, abs_div, abs_of_pos (pow_pos h1p 4)]
  have hp4 : p ^ 4 ≤ p ^ 3 := by
    calc p ^ 4 = p ^ 3 * p := by ring
      _ ≤ p ^ 3 * 1 := mul_le_mul_of_nonneg_left hp1.le (pow_nonneg hp0.le 3)
      _ = p ^ 3 := mul_one _
  have hp5 : p ^ 5 ≤ p ^ 3 := by
    calc p ^ 5 = p ^ 4 * p := by ring
      _ ≤ p ^ 3 * 1 := mul_le_mul hp4 hp1.le hp0.le (pow_nonneg hp0.le 3)
      _ = p ^ 3 := mul_one _
  have hp6 : p ^ 6 ≤ p ^ 3 := by
    calc p ^ 6 = p ^ 5 * p := by ring
      _ ≤ p ^ 3 * 1 := mul_le_mul hp5 hp1.le hp0.le (pow_nonneg hp0.le 3)
      _ = p ^ 3 := mul_one _
  have hnum : |20 * p ^ 3 - 45 * p ^ 4 + 36 * p ^ 5 - 10 * p ^ 6| ≤ 111 * p ^ 3 := by
    have t1 := abs_sub (20 * p ^ 3 - 45 * p ^ 4 + 36 * p ^ 5) (10 * p ^ 6)
    have t2 := abs_add_le (20 * p ^ 3 - 45 * p ^ 4) (36 * p ^ 5)
    have t3 := abs_sub (20 * p ^ 3) (45 * p ^ 4)
    rw [abs_of_nonneg (by positivity : 0 ≤ 10 * p ^ 6)] at t1
    rw [abs_of_nonneg (by positivity : 0 ≤ 36 * p ^ 5)] at t2
    rw [abs_of_nonneg (by positivity : 0 ≤ 20 * p ^ 3),
      abs_of_nonneg (by positivity : 0 ≤ 45 * p ^ 4)] at t3
    linarith
  calc |20 * p ^ 3 - 45 * p ^ 4 + 36 * p ^ 5 - 10 * p ^ 6| / (1 - p) ^ 4
      ≤ (111 * p ^ 3) / (1 - p₀) ^ 4 :=
        div_le_div₀ (by positivity) hnum (pow_pos h1p₀ 4)
          (pow_le_pow_left₀ h1p₀.le (by linarith) 4)
    _ = 111 / (1 - p₀) ^ 4 * p ^ 3 := by ring

private theorem inv_one_sub_mul_approx {c p p₀ : ℝ}
    (hc : 0 ≤ c) (hp0 : 0 < p) (hpp₀ : p ≤ p₀) (hcp : c * p < 1) (hcp₀ : c * p₀ < 1) :
    |(1 - c * p)⁻¹ - (1 + c * p + c ^ 2 * p ^ 2)| ≤ c ^ 3 / (1 - c * p₀) * p ^ 3 := by
  have h1 : 0 < 1 - c * p₀ := by linarith
  have h2 : 0 < 1 - c * p := sub_pos.mpr hcp
  have heq : (1 - c * p)⁻¹ - (1 + c * p + c ^ 2 * p ^ 2) = c ^ 3 * p ^ 3 / (1 - c * p) := by
    field_simp [h2.ne']; ring
  rw [heq, abs_of_nonneg (by positivity)]
  calc c ^ 3 * p ^ 3 / (1 - c * p)
      ≤ c ^ 3 * p ^ 3 / (1 - c * p₀) :=
        div_le_div_of_nonneg_left (by positivity) h1 (by nlinarith)
    _ = c ^ 3 / (1 - c * p₀) * p ^ 3 := by ring

private theorem log_one_sub_mul_approx {c p p₀ : ℝ}
    (hc : 0 ≤ c) (hp0 : 0 < p) (hpp₀ : p ≤ p₀) (hcp : c * p < 1) (hcp₀ : c * p₀ < 1) :
    |Real.log (1 - c * p) - (-(c * p) - c ^ 2 / 2 * p ^ 2)| ≤
      c ^ 3 / (3 * (1 - c * p₀) ^ 3) * p ^ 3 := by
  have h1 : 0 < 1 - c * p₀ := by linarith
  have hd1 : ∀ x ∈ Icc (0 : ℝ) p,
      HasDerivAt (fun t : ℝ => Real.log (1 - c * t)) (-c / (1 - c * x)) x := by
    intro x hx
    have hcx : 1 - c * x ≠ 0 := ne_of_gt (by nlinarith [hx.2, hcp])
    have hs : HasDerivAt (fun t : ℝ => 1 - c * t) (-c) x := by
      have h : HasDerivAt (fun t : ℝ => 1 - c * t) _ x :=
        (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul c)
      convert h using 1; ring
    exact hs.log hcx
  have hd2 : ∀ x ∈ Icc (0 : ℝ) p,
      HasDerivAt (fun t : ℝ => -c / (1 - c * t)) (-(c ^ 2) / (1 - c * x) ^ 2) x := by
    intro x hx
    have hcx : 1 - c * x ≠ 0 := ne_of_gt (by nlinarith [hx.2, hcp])
    have hs : HasDerivAt (fun t : ℝ => 1 - c * t) (-c) x := by
      have h : HasDerivAt (fun t : ℝ => 1 - c * t) _ x :=
        (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul c)
      convert h using 1; ring
    have h : HasDerivAt (fun t : ℝ => -c / (1 - c * t)) _ x :=
      (hasDerivAt_const x (-c)).div hs hcx
    convert h using 1; field_simp [hcx]; ring
  have hd3 : ∀ x ∈ Icc (0 : ℝ) p,
      HasDerivAt (fun t : ℝ => -(c ^ 2) / (1 - c * t) ^ 2)
        (-(2 * c ^ 3) / (1 - c * x) ^ 3) x := by
    intro x hx
    have hcx : 1 - c * x ≠ 0 := ne_of_gt (by nlinarith [hx.2, hcp])
    have hs : HasDerivAt (fun t : ℝ => (1 - c * t) ^ 2) (-(2 * c) * (1 - c * x)) x := by
      have h1' : HasDerivAt (fun t : ℝ => 1 - c * t) (-c) x := by
        have h : HasDerivAt (fun t : ℝ => 1 - c * t) _ x :=
          (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul c)
        convert h using 1; ring
      have h : HasDerivAt (fun t : ℝ => (1 - c * t) ^ 2) _ x := h1'.pow 2
      convert h using 1; norm_num; ring
    have h : HasDerivAt (fun t : ℝ => -(c ^ 2) / (1 - c * t) ^ 2) _ x :=
      (hasDerivAt_const x (-(c ^ 2))).div hs (pow_ne_zero 2 hcx)
    convert h using 1; field_simp [hcx]; ring
  have hM : ∀ x ∈ Icc (0 : ℝ) p,
      |-(2 * c ^ 3) / (1 - c * x) ^ 3| ≤ 2 * c ^ 3 / (1 - c * p₀) ^ 3 := by
    intro x hx
    have hcx : 0 < 1 - c * x := by nlinarith [hx.2, hcp]
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos h1 3)
      (pow_le_pow_left₀ h1.le (by nlinarith [hx.2, hpp₀]) 3)
  have ht := taylor3_bound hp0.le hd1 hd2 hd3 hM p ⟨hp0.le, le_rfl⟩
  simp only [mul_zero, sub_zero, Real.log_one, div_one, one_pow, zero_add] at ht
  have heq1 : Real.log (1 - c * p) - (-(c * p) - c ^ 2 / 2 * p ^ 2) =
      Real.log (1 - c * p) - (-c * p + -(c ^ 2) / 2 * p ^ 2) := by ring
  have heq2 : 2 * c ^ 3 / (1 - c * p₀) ^ 3 / 6 * p ^ 3 =
      c ^ 3 / (3 * (1 - c * p₀) ^ 3) * p ^ 3 := by field_simp [h1.ne']; ring
  rw [heq1, ← heq2]
  exact ht

private theorem mul_inv_one_sub_pow_four_approx {f : ℝ → ℝ}
    {p₀ u₀ u₁ u₂ v₁ v₂ C_f : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (hf : ∀ p ∈ Ioo (0 : ℝ) p₀,
      |f p - (u₀ + u₁ * p + u₂ * p ^ 2 + (v₁ * p + v₂ * p ^ 2) * Real.log p)| ≤
        C_f * (p ^ 2 * Real.sqrt p)) :
    ∀ p ∈ Ioo (0 : ℝ) p₀, p < 1 →
      |4 * Real.pi * (1 - p)⁻¹ ^ 4 * f p -
          (4 * Real.pi * u₀ + 4 * Real.pi * (u₁ + 4 * u₀) * p +
            4 * Real.pi * (u₂ + 4 * u₁ + 10 * u₀) * p ^ 2 +
            (4 * Real.pi * v₁ * p + 4 * Real.pi * (v₂ + 4 * v₁) * p ^ 2) * Real.log p)| ≤
        4 * Real.pi *
          (C_f + 250 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|)) / (1 - p₀) ^ 4 *
            (p ^ 2 * Real.sqrt p) := by
  intro p hp hp1
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1p₀ : 0 < 1 - p₀ := by linarith
  have hinv1 : 1 ≤ 1 / (1 - p₀) ^ 4 := by
    rw [one_le_div (pow_pos h1p₀ 4)]
    have hle1 : 1 - p₀ ≤ 1 := by linarith
    have hsq : (1 - p₀) ^ 2 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ (1 - p₀) ^ 2 := sq_nonneg (1 - p₀)
    nlinarith [show (1 - p₀) ^ 4 = ((1 - p₀) ^ 2) ^ 2 by ring]
  let P : ℝ := u₀ + u₁ * p + u₂ * p ^ 2 + (v₁ * p + v₂ * p ^ 2) * Real.log p
  let Q : ℝ := 1 + 4 * p + 10 * p ^ 2
  let R : ℝ := u₀ + (u₁ + 4 * u₀) * p + (u₂ + 4 * u₁ + 10 * u₀) * p ^ 2 +
    (v₁ * p + (v₂ + 4 * v₁) * p ^ 2) * Real.log p
  have hsplit : (1 - p)⁻¹ ^ 4 * f p - R =
      (1 - p)⁻¹ ^ 4 * (f p - P) + ((1 - p)⁻¹ ^ 4 - Q) * P + (Q * P - R) := by ring
  have h4pi : 4 * Real.pi * (1 - p)⁻¹ ^ 4 * f p -
      (4 * Real.pi * u₀ + 4 * Real.pi * (u₁ + 4 * u₀) * p +
        4 * Real.pi * (u₂ + 4 * u₁ + 10 * u₀) * p ^ 2 +
        (4 * Real.pi * v₁ * p + 4 * Real.pi * (v₂ + 4 * v₁) * p ^ 2) * Real.log p) =
      4 * Real.pi * ((1 - p)⁻¹ ^ 4 * f p - R) := by simp only [R]; ring
  have hrhs : 4 * Real.pi *
      (C_f + 250 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|)) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) =
      4 * Real.pi * ((C_f + 250 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|)) / (1 - p₀) ^ 4 *
        (p ^ 2 * Real.sqrt p)) := by ring
  rw [h4pi, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi), hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hsplit]
  have hq3 : p ^ 3 ≤ p ^ 2 * Real.sqrt p := p_cube_le_sq_sqrt hp0 hp1
  have hq4 : p ^ 4 ≤ p ^ 2 * Real.sqrt p := by
    have : p ^ 4 ≤ p ^ 3 := by
      calc p ^ 4 = p ^ 3 * p := by ring
        _ ≤ p ^ 3 * 1 := mul_le_mul_of_nonneg_left hp1.le (pow_nonneg hp0.le 3)
        _ = p ^ 3 := mul_one _
    exact this.trans hq3
  have hq3l : p ^ 3 * |Real.log p| ≤ 2 * (p ^ 2 * Real.sqrt p) := p_cube_mul_abs_log_le hp0 hp1
  have hq4l : p ^ 4 * |Real.log p| ≤ 2 * (p ^ 2 * Real.sqrt p) := by
    have : p ^ 4 * |Real.log p| ≤ p ^ 3 * |Real.log p| :=
      mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg hp0.le 3]) (abs_nonneg _)
    exact this.trans hq3l
  have h1 : |(1 - p)⁻¹ ^ 4 * (f p - P)| ≤ C_f / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) := by
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr h1p) 4)]
    have hi : (1 - p)⁻¹ ^ 4 ≤ 1 / (1 - p₀) ^ 4 := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (pow_pos h1p₀ 4) (pow_le_pow_left₀ h1p₀.le (by linarith [hp.2]) 4)
    calc (1 - p)⁻¹ ^ 4 * |f p - P|
        ≤ (1 / (1 - p₀) ^ 4) * (C_f * (p ^ 2 * Real.sqrt p)) :=
          mul_le_mul hi (hf p hp) (abs_nonneg _) (by positivity)
      _ = C_f / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) := by ring
  have hPbd : |P| ≤ |u₀| + |u₁| + |u₂| + |v₁| + |v₂| := by
    have hpl : p * |Real.log p| ≤ 1 := p_mul_abs_log_le_one hp0 hp1
    have hpl2 : p ^ 2 * |Real.log p| ≤ 1 := by
      have : p ^ 2 * |Real.log p| ≤ p * |Real.log p| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
      exact this.trans hpl
    have t1 := abs_add_le (u₀ + u₁ * p + u₂ * p ^ 2) ((v₁ * p + v₂ * p ^ 2) * Real.log p)
    have t2 := abs_add_le (u₀ + u₁ * p) (u₂ * p ^ 2)
    have t3 := abs_add_le u₀ (u₁ * p)
    have t4 : |(v₁ * p + v₂ * p ^ 2) * Real.log p| ≤ |v₁| + |v₂| := by
      rw [show (v₁ * p + v₂ * p ^ 2) * Real.log p =
        v₁ * (p * Real.log p) + v₂ * (p ^ 2 * Real.log p) by ring]
      have s := abs_add_le (v₁ * (p * Real.log p)) (v₂ * (p ^ 2 * Real.log p))
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp0, abs_pow, abs_of_pos hp0] at s
      have m1 : |v₁| * (p * |Real.log p|) ≤ |v₁| := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpl (abs_nonneg v₁)
      have m2 : |v₂| * (p ^ 2 * |Real.log p|) ≤ |v₂| := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpl2 (abs_nonneg v₂)
      linarith
    rw [abs_mul, abs_pow, abs_of_pos hp0] at t2
    rw [abs_mul, abs_of_pos hp0] at t3
    have m1 : |u₁| * p ≤ |u₁| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp1.le (abs_nonneg u₁)
    have m2 : |u₂| * p ^ 2 ≤ |u₂| := by
      have : p ^ 2 ≤ 1 := by nlinarith
      simpa only [mul_one] using mul_le_mul_of_nonneg_left this (abs_nonneg u₂)
    linarith
  have h2 : |((1 - p)⁻¹ ^ 4 - Q) * P| ≤
      111 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) := by
    rw [abs_mul]
    have hq4' := inv_one_sub_pow_four_approx hp0 hp1 hp.2.le hp₀1
    calc |(1 - p)⁻¹ ^ 4 - Q| * |P|
        ≤ (111 / (1 - p₀) ^ 4 * p ^ 3) * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) :=
          mul_le_mul hq4' hPbd (abs_nonneg _) (by positivity)
      _ = 111 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * p ^ 3 := by ring
      _ ≤ 111 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left hq3 (by positivity)
  have h3 : |Q * P - R| ≤
      100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) := by
    have hre : Q * P - R = (4 * u₂ + 10 * u₁) * p ^ 3 + 10 * u₂ * p ^ 4 +
        (4 * v₂ + 10 * v₁) * (p ^ 3 * Real.log p) + 10 * v₂ * (p ^ 4 * Real.log p) := by
      simp only [Q, P, R]; ring
    rw [hre]
    have t1 := abs_add_le ((4 * u₂ + 10 * u₁) * p ^ 3 + 10 * u₂ * p ^ 4 +
      (4 * v₂ + 10 * v₁) * (p ^ 3 * Real.log p)) (10 * v₂ * (p ^ 4 * Real.log p))
    have t2 := abs_add_le ((4 * u₂ + 10 * u₁) * p ^ 3 + 10 * u₂ * p ^ 4)
      ((4 * v₂ + 10 * v₁) * (p ^ 3 * Real.log p))
    have t3 := abs_add_le ((4 * u₂ + 10 * u₁) * p ^ 3) (10 * u₂ * p ^ 4)
    have s1 : |(4 * u₂ + 10 * u₁) * p ^ 3| ≤ (4 * |u₂| + 10 * |u₁|) * (p ^ 2 * Real.sqrt p) := by
      rw [abs_mul, abs_of_pos (pow_pos hp0 3)]
      have ta := abs_add_le (4 * u₂) (10 * u₁)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 10)] at ta
      exact mul_le_mul ta hq3 (pow_nonneg hp0.le 3) (by positivity)
    have s2 : |10 * u₂ * p ^ 4| ≤ 10 * |u₂| * (p ^ 2 * Real.sqrt p) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
        abs_of_pos (pow_pos hp0 4)]
      exact mul_le_mul_of_nonneg_left hq4 (by positivity)
    have s3 : |(4 * v₂ + 10 * v₁) * (p ^ 3 * Real.log p)| ≤
        (8 * |v₂| + 20 * |v₁|) * (p ^ 2 * Real.sqrt p) := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hp0 3)]
      have ta := abs_add_le (4 * v₂) (10 * v₁)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 10)] at ta
      calc |4 * v₂ + 10 * v₁| * (p ^ 3 * |Real.log p|)
          ≤ (4 * |v₂| + 10 * |v₁|) * (2 * (p ^ 2 * Real.sqrt p)) :=
            mul_le_mul ta hq3l (by positivity) (by positivity)
        _ = (8 * |v₂| + 20 * |v₁|) * (p ^ 2 * Real.sqrt p) := by ring
    have s4 : |10 * v₂ * (p ^ 4 * Real.log p)| ≤ 20 * |v₂| * (p ^ 2 * Real.sqrt p) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
        abs_of_pos (pow_pos hp0 4)]
      calc 10 * |v₂| * (p ^ 4 * |Real.log p|)
          ≤ 10 * |v₂| * (2 * (p ^ 2 * Real.sqrt p)) :=
            mul_le_mul_of_nonneg_left hq4l (by positivity)
        _ = 20 * |v₂| * (p ^ 2 * Real.sqrt p) := by ring
    have hsum : |((4 * u₂ + 10 * u₁) * p ^ 3 + 10 * u₂ * p ^ 4 +
        (4 * v₂ + 10 * v₁) * (p ^ 3 * Real.log p) + 10 * v₂ * (p ^ 4 * Real.log p))| ≤
        100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) * (p ^ 2 * Real.sqrt p) := by
      have hp2s : 0 ≤ p ^ 2 * Real.sqrt p := by positivity
      have h0 : 0 ≤ |u₀| * (p ^ 2 * Real.sqrt p) := mul_nonneg (abs_nonneg _) hp2s
      have h1' : 0 ≤ |u₁| * (p ^ 2 * Real.sqrt p) := mul_nonneg (abs_nonneg _) hp2s
      have h2' : 0 ≤ |u₂| * (p ^ 2 * Real.sqrt p) := mul_nonneg (abs_nonneg _) hp2s
      have h3' : 0 ≤ |v₁| * (p ^ 2 * Real.sqrt p) := mul_nonneg (abs_nonneg _) hp2s
      have h4' : 0 ≤ |v₂| * (p ^ 2 * Real.sqrt p) := mul_nonneg (abs_nonneg _) hp2s
      linarith
    exact hsum.trans (by
      have hxnn : 0 ≤ 100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) * (p ^ 2 * Real.sqrt p) := by
        positivity
      calc 100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) * (p ^ 2 * Real.sqrt p)
          = 100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) * (p ^ 2 * Real.sqrt p) * 1 :=
            (mul_one _).symm
        _ ≤ 100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) * (p ^ 2 * Real.sqrt p) *
              (1 / (1 - p₀) ^ 4) := mul_le_mul_of_nonneg_left hinv1 hxnn
        _ = 100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 *
              (p ^ 2 * Real.sqrt p) := by ring)
  have t1 := abs_add_le ((1 - p)⁻¹ ^ 4 * (f p - P) + ((1 - p)⁻¹ ^ 4 - Q) * P) (Q * P - R)
  have t2 := abs_add_le ((1 - p)⁻¹ ^ 4 * (f p - P)) (((1 - p)⁻¹ ^ 4 - Q) * P)
  have hS : 0 ≤ (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) := by
    positivity
  have hcomb : C_f / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) +
      111 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) +
      100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) ≤
      (C_f + 250 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|)) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) := by
    have heq : (C_f + 250 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|)) / (1 - p₀) ^ 4 *
        (p ^ 2 * Real.sqrt p) -
        (C_f / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) +
          111 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p) +
          100 * (|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p)) =
        39 * ((|u₀| + |u₁| + |u₂| + |v₁| + |v₂|) / (1 - p₀) ^ 4 * (p ^ 2 * Real.sqrt p)) := by
      ring
    linarith
  linarith

end TaylorAndRationalHelpers

def ds4RadialKernel (p t : ℝ) : ℝ := (t - p / t) ^ 2 / t

def ds4SquareProfile (S₀ : ℝ) (φ : Event4 → ℝ) (p : ℝ) : ℝ :=
  (1 - p)⁻¹ ^ 4 *
    ∫ dir : Sphere2,
      (∫ t in Ioo (p / S₀) S₀, ds4RadialKernel p t * φ (ds4PointST (dir : Space3) (p / t) t))
      ∂sphereMeasure

def ds4SquareMonomial0 (S₀ p : ℝ) : ℝ :=
  4 * Real.pi * (1 - p)⁻¹ ^ 4 * ∫ t in Ioo (p / S₀) S₀, ds4RadialKernel p t

def ds4SquareMonomial1 (S₀ p : ℝ) : ℝ :=
  4 * Real.pi * (1 - p)⁻¹ ^ 4 *
    ∫ t in Ioo (p / S₀) S₀,
      ds4RadialKernel p t * (-(p / t / (1 - p / t) + t / (1 - t)))

def ds4SquareMonomial2Diff (S₀ p : ℝ) : ℝ :=
  4 * Real.pi * (1 - p)⁻¹ ^ 4 *
    ∫ t in Ioo (p / S₀) S₀,
      ds4RadialKernel p t * (4 * (p / t / (1 - p / t)) * (t / (1 - t)))

def ds4SquareMonomial3 (S₀ p : ℝ) : ℝ :=
  4 * Real.pi * (1 - p)⁻¹ ^ 4 *
    ∫ t in Ioo (p / S₀) S₀,
      ds4RadialKernel p t * (t / (1 - t) - p / t / (1 - p / t)) ^ 2

def ds4SquareMonomial2 (S₀ p : ℝ) : ℝ :=
  4 * Real.pi * (1 - p)⁻¹ ^ 4 *
    ∫ t in Ioo (p / S₀) S₀,
      ds4RadialKernel p t * (-(p / t / (1 - p / t) + t / (1 - t))) ^ 2

section InnerSquareMonomials

private theorem p_div_S₀_bounds {S₀ p : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1)
    (hp0 : 0 < p) (hp : p < S₀ ^ 2 / 2) :
    p < p / S₀ ∧ p / S₀ < S₀ ∧ p / S₀ < 1 / 2 ∧ p < 1 / 2 := by
  have hpS : p / S₀ < S₀ / 2 := by
    rw [div_lt_iff₀ hS₀]; linarith [show S₀ / 2 * S₀ = S₀ ^ 2 / 2 by ring]
  have hlt1 : p < p / S₀ := by rw [lt_div_iff₀ hS₀]; nlinarith
  have hS2 : S₀ / 2 < 1 / 2 := by linarith
  have hS2' : S₀ / 2 < S₀ := by linarith
  exact ⟨hlt1, hpS.trans hS2', hpS.trans hS2, hlt1.trans (hpS.trans hS2)⟩

private theorem integral_Ioo_t {a b : ℝ} (hab : a < b) :
    ∫ t in Ioo a b, t = (b ^ 2 - a ^ 2) / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le, integral_id]

private theorem integral_Ioo_one_val {a b : ℝ} (hab : a < b) :
    ∫ _ in Ioo a b, (1 : ℝ) = b - a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

private def invFn (t : ℝ) : ℝ := 1 / t

private def invPowFn (n : ℕ) (t : ℝ) : ℝ := 1 / t ^ n

private def poleSumFn (p t : ℝ) : ℝ := 1 / (1 - t) + 1 / (t - p)

private def poleSqSumFn (p t : ℝ) : ℝ := 1 / (1 - t) ^ 2 + p / (t - p) ^ 2

private theorem integral_Ioo_inv_val {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ t in Ioo a b, invFn t = Real.log b - Real.log a := by
  unfold invFn
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => (1 : ℝ)) (g := id)
      continuousOn_const continuousOn_id fun t ht => (ha.trans_le ht.1).ne'
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hcont.intervalIntegrable
  rw [uIcc_of_le hab.le] at ht
  have h := Real.hasDerivAt_log (ha.trans_le ht.1).ne'
  rwa [← one_div] at h

private theorem integral_Ioo_inv_sq_val {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ t in Ioo a b, invPowFn 2 t = 1 / a - 1 / b := by
  unfold invPowFn
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t ^ 2)
      continuousOn_const (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (ha.trans_le ht.1).ne'
  have hder : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ => -(1 / x)) (1 / t ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    have h : HasDerivAt (fun x : ℝ => -(1 / x)) _ t :=
      ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0).neg
    convert h using 1; simp only [id_eq]; field_simp [ht0]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  ring

private theorem integral_Ioo_inv_cube_val {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ t in Ioo a b, invPowFn 3 t = (1 / a ^ 2 - 1 / b ^ 2) / 2 := by
  unfold invPowFn
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 3) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t ^ 3)
      continuousOn_const (continuousOn_id.pow 3) fun t ht => pow_ne_zero 3 (ha.trans_le ht.1).ne'
  have hder : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ => -(1 / (2 * x ^ 2))) (1 / t ^ 3) t := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    have h : HasDerivAt (fun x : ℝ => -(1 / (2 * x ^ 2))) _ t :=
      ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_pow 2 t).const_mul 2)
        (by positivity)).neg
    convert h using 1; norm_num; field_simp [ht0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  ring

private theorem integral_Ioo_pole_sum_val {S₀ p : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1)
    (hp0 : 0 < p) (hp : p < S₀ ^ 2 / 2) (hpS : p / S₀ < 1) :
    ∫ t in Ioo (p / S₀) S₀, poleSumFn p t =
      -Real.log p + 2 * Real.log (S₀ / (1 - S₀)) + 2 * Real.log (1 - p / S₀) := by
  unfold poleSumFn
  obtain ⟨hpa, hab, _, _⟩ := p_div_S₀_bounds hS₀ hS₀1 hp0 hp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hcont : ContinuousOn (fun t : ℝ => 1 / (1 - t) + 1 / (t - p)) (uIcc (p / S₀) S₀) := by
    rw [uIcc_of_le hab.le]
    exact (ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun _ : ℝ => (1 : ℝ))
      (g := fun t : ℝ => 1 - t) continuousOn_const (continuousOn_const.sub continuousOn_id)
      fun t ht => ne_of_gt (by linarith [ht.2])).add
      (ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun _ : ℝ => (1 : ℝ))
        (g := fun t : ℝ => t - p) continuousOn_const (continuousOn_id.sub continuousOn_const)
        fun t ht => ne_of_gt (by linarith [ht.1]))
  have hder : ∀ t ∈ uIcc (p / S₀) S₀,
      HasDerivAt (fun x : ℝ => Real.log (x - p) - Real.log (1 - x))
        (1 / (1 - t) + 1 / (t - p)) t := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have htp : t - p ≠ 0 := ne_of_gt (by linarith [ht.1])
    have d1 : HasDerivAt (fun x : ℝ => x - p) 1 t := by
      have h : HasDerivAt (fun x : ℝ => x - p) _ t :=
        (hasDerivAt_id t).sub (hasDerivAt_const t p)
      convert h using 1; ring
    have d2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have h : HasDerivAt (fun x : ℝ => 1 - x) _ t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      convert h using 1; ring
    have h : HasDerivAt (fun x : ℝ => Real.log (x - p) - Real.log (1 - x)) _ t :=
      (d1.log htp).sub (d2.log h1t)
    convert h using 1; field_simp [h1t, htp]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  have h1S : 0 < 1 - S₀ := by linarith
  have h1a : 0 < 1 - p / S₀ := sub_pos.mpr hpS
  have hSp : S₀ - p = S₀ * (1 - p / S₀) := by field_simp [hS₀.ne']
  have hap : p / S₀ - p = p * ((1 - S₀) / S₀) := by field_simp [hS₀.ne']
  rw [hSp, hap, Real.log_mul hS₀.ne' h1a.ne', Real.log_mul hp0.ne' (div_pos h1S hS₀).ne',
    Real.log_div h1S.ne' hS₀.ne', Real.log_div hS₀.ne' h1S.ne']
  ring

private theorem integral_Ioo_pole_sq_sum_val {S₀ p : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1)
    (hp0 : 0 < p) (hp : p < S₀ ^ 2 / 2) (hpS : p / S₀ < 1) :
    ∫ t in Ioo (p / S₀) S₀, poleSqSumFn p t =
      (1 + S₀) / (1 - S₀) - (1 + p / S₀) * (1 - p / S₀)⁻¹ := by
  unfold poleSqSumFn
  obtain ⟨hpa, hab, _, _⟩ := p_div_S₀_bounds hS₀ hS₀1 hp0 hp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hcont : ContinuousOn (fun t : ℝ => 1 / (1 - t) ^ 2 + p / (t - p) ^ 2)
      (uIcc (p / S₀) S₀) := by
    rw [uIcc_of_le hab.le]
    exact (ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun _ : ℝ => (1 : ℝ))
      (g := fun t : ℝ => (1 - t) ^ 2) continuousOn_const
      ((continuousOn_const.sub continuousOn_id).pow 2)
      fun t ht => pow_ne_zero 2 (ne_of_gt (by linarith [ht.2]))).add
      (ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun _ : ℝ => p)
        (g := fun t : ℝ => (t - p) ^ 2) continuousOn_const
        ((continuousOn_id.sub continuousOn_const).pow 2)
        fun t ht => pow_ne_zero 2 (ne_of_gt (by linarith [ht.1])))
  have hder : ∀ t ∈ uIcc (p / S₀) S₀,
      HasDerivAt (fun x : ℝ => 1 / (1 - x) - p / (x - p))
        (1 / (1 - t) ^ 2 + p / (t - p) ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have htp : t - p ≠ 0 := ne_of_gt (by linarith [ht.1])
    have d1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have h : HasDerivAt (fun x : ℝ => 1 - x) _ t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      convert h using 1; ring
    have d2 : HasDerivAt (fun x : ℝ => x - p) 1 t := by
      have h : HasDerivAt (fun x : ℝ => x - p) _ t :=
        (hasDerivAt_id t).sub (hasDerivAt_const t p)
      convert h using 1; ring
    have h : HasDerivAt (fun x : ℝ => 1 / (1 - x) - p / (x - p)) _ t :=
      ((hasDerivAt_const t (1 : ℝ)).div d1 h1t).sub ((hasDerivAt_const t p).div d2 htp)
    convert h using 1; field_simp [h1t, htp]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  have h1S : 1 - S₀ ≠ 0 := ne_of_gt (by linarith)
  have h1a : 1 - p / S₀ ≠ 0 := (sub_pos.mpr hpS).ne'
  have hSp : S₀ - p ≠ 0 := ne_of_gt (by linarith)
  have hap : p / S₀ - p ≠ 0 := ne_of_gt (by linarith)
  refine mul_right_cancel₀ h1a ?_
  field_simp [hS₀.ne', h1S, h1a, hSp, hap, hp0.ne']
  ring

private theorem integrableOn_Ioo_of_cont {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) : IntegrableOn f (Ioo a b) :=
  hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem integrableOn_Ioo_inv {a b : ℝ} (ha : 0 < a) :
    IntegrableOn invFn (Ioo a b) :=
  integrableOn_Ioo_of_cont <|
    ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => (1 : ℝ)) (g := id)
      continuousOn_const continuousOn_id fun _ ht => (ha.trans_le ht.1).ne'

private theorem integrableOn_Ioo_inv_pow {a b : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (invPowFn n) (Ioo a b) :=
  integrableOn_Ioo_of_cont <|
    ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t ^ n)
      continuousOn_const (continuousOn_id.pow n)
      fun _ ht => pow_ne_zero n (ha.trans_le ht.1).ne'

private theorem integrableOn_Ioo_pole_sum {a b p : ℝ} (hpa : p < a) (hb1 : b < 1) :
    IntegrableOn (poleSumFn p) (Ioo a b) :=
  integrableOn_Ioo_of_cont <|
    (ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => 1 - t)
      continuousOn_const (continuousOn_const.sub continuousOn_id)
      fun _ ht => ne_of_gt (by linarith [ht.2])).add
    (ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t - p)
      continuousOn_const (continuousOn_id.sub continuousOn_const)
      fun _ ht => ne_of_gt (by linarith [ht.1]))

private theorem integrableOn_Ioo_pole_sq_sum {a b p : ℝ} (hpa : p < a) (hb1 : b < 1) :
    IntegrableOn (poleSqSumFn p) (Ioo a b) :=
  integrableOn_Ioo_of_cont <|
    (ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => (1 - t) ^ 2)
      continuousOn_const ((continuousOn_const.sub continuousOn_id).pow 2)
      fun _ ht => pow_ne_zero 2 (ne_of_gt (by linarith [ht.2]))).add
    (ContinuousOn.div (s := Icc a b) (f := fun _ : ℝ => p) (g := fun t : ℝ => (t - p) ^ 2)
      continuousOn_const ((continuousOn_id.sub continuousOn_const).pow 2)
      fun _ ht => pow_ne_zero 2 (ne_of_gt (by linarith [ht.1])))

private theorem ds4SquareMonomial0_integral_eq {S₀ p : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1)
    (hp0 : 0 < p) (hp : p < S₀ ^ 2 / 2) :
    ∫ t in Ioo (p / S₀) S₀, ds4RadialKernel p t =
      S₀ ^ 2 - 4 * Real.log S₀ * p - p ^ 2 / S₀ ^ 2 + 2 * p * Real.log p := by
  obtain ⟨_, hab, _, _⟩ := p_div_S₀_bounds hS₀ hS₀1 hp0 hp
  have ha : 0 < p / S₀ := div_pos hp0 hS₀
  have hsplit : EqOn (ds4RadialKernel p)
      (fun t => t + (-(2 * p)) * invFn t + p ^ 2 * invPowFn 3 t) (Ioo (p / S₀) S₀) := by
    intro t ht
    have ht0 : t ≠ 0 := (ha.trans ht.1).ne'
    dsimp only [ds4RadialKernel, invFn, invPowFn]; field_simp [ht0]; ring
  have i1 : IntegrableOn (fun t : ℝ => t) (Ioo (p / S₀) S₀) :=
    integrableOn_Ioo_of_cont continuousOn_id
  have i2 : IntegrableOn (fun t : ℝ => -(2 * p) * invFn t) (Ioo (p / S₀) S₀) :=
    (integrableOn_Ioo_inv ha).const_mul _
  have i3 : IntegrableOn (fun t : ℝ => p ^ 2 * invPowFn 3 t) (Ioo (p / S₀) S₀) :=
    (integrableOn_Ioo_inv_pow ha 3).const_mul _
  have i12 : IntegrableOn (fun t : ℝ => t + -(2 * p) * invFn t) (Ioo (p / S₀) S₀) := i1.add i2
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit,
    integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_Ioo_t hab, integral_Ioo_inv_val ha hab, integral_Ioo_inv_cube_val ha hab,
    Real.log_div hp0.ne' hS₀.ne']
  field_simp [hS₀.ne', hp0.ne']
  ring

theorem ds4SquareMonomial0_approx {S₀ : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |ds4SquareMonomial0 S₀ p -
          (4 * Real.pi * S₀ ^ 2 +
            4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀) * p +
            4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2) * p ^ 2 +
            (8 * Real.pi * p + 32 * Real.pi * p ^ 2) * Real.log p)| ≤
        C * (p ^ 2 * Real.sqrt p) := by
  have hp₀ : 0 < S₀ ^ 2 / 2 := by positivity
  have hp₀1 : S₀ ^ 2 / 2 < 1 := by nlinarith
  have h1s : 0 < 1 - S₀ ^ 2 / 2 := by linarith
  have hm := mul_inv_one_sub_pow_four_approx
    (f := fun p => S₀ ^ 2 - 4 * Real.log S₀ * p - p ^ 2 / S₀ ^ 2 + 2 * p * Real.log p)
    (p₀ := S₀ ^ 2 / 2) (u₀ := S₀ ^ 2) (u₁ := -(4 * Real.log S₀)) (u₂ := -(1 / S₀ ^ 2))
    (v₁ := 2) (v₂ := 0) (C_f := 0) hp₀ hp₀1 (fun p _ => by
      have : S₀ ^ 2 - 4 * Real.log S₀ * p - p ^ 2 / S₀ ^ 2 + 2 * p * Real.log p -
          (S₀ ^ 2 + -(4 * Real.log S₀) * p + -(1 / S₀ ^ 2) * p ^ 2 +
            (2 * p + 0 * p ^ 2) * Real.log p) = 0 := by ring
      rw [this, abs_zero, zero_mul])
  refine ⟨4 * Real.pi * (250 * (S₀ ^ 2 + 4 * |Real.log S₀| + 1 / S₀ ^ 2 + 2)) /
      (1 - S₀ ^ 2 / 2) ^ 4, by positivity, fun p hp => ?_⟩
  have h1 := hm p hp (hp.2.trans hp₀1)
  have h0eq : ds4SquareMonomial0 S₀ p = 4 * Real.pi * (1 - p)⁻¹ ^ 4 *
      (S₀ ^ 2 - 4 * Real.log S₀ * p - p ^ 2 / S₀ ^ 2 + 2 * p * Real.log p) := by
    rw [ds4SquareMonomial0, ds4SquareMonomial0_integral_eq hS₀ hS₀1 hp.1 hp.2]
  rw [h0eq]
  have heq : 4 * Real.pi * S₀ ^ 2 + 4 * Real.pi * (-(4 * Real.log S₀) + 4 * S₀ ^ 2) * p +
      4 * Real.pi * (-(1 / S₀ ^ 2) + 4 * -(4 * Real.log S₀) + 10 * S₀ ^ 2) * p ^ 2 +
      (4 * Real.pi * 2 * p + 4 * Real.pi * (0 + 4 * 2) * p ^ 2) * Real.log p =
      4 * Real.pi * S₀ ^ 2 + 4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀) * p +
      4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2) * p ^ 2 +
      (8 * Real.pi * p + 32 * Real.pi * p ^ 2) * Real.log p := by ring
  rw [← heq]
  refine h1.trans (le_of_eq ?_)
  rw [abs_of_pos (sq_pos_of_pos hS₀), abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_neg, abs_of_pos (by positivity : 0 < 1 / S₀ ^ 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_zero]
  ring

theorem ds4SquareMonomial1_approx {S₀ : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1) :
    ∃ A₀ A₁ A₂ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |ds4SquareMonomial1 S₀ p - (A₀ + A₁ * p + A₂ * p ^ 2 + (8 * Real.pi * p ^ 2) * Real.log p)| ≤
        C * (p ^ 2 * Real.sqrt p) := by
  have hp₀ : 0 < S₀ ^ 2 / 2 := by positivity
  have hp₀1 : S₀ ^ 2 / 2 < 1 := by nlinarith
  have h1S : 0 < 1 - S₀ := by linarith
  have hc_lt : (1 / S₀) * (S₀ ^ 2 / 2) < 1 := by
    rw [show 1 / S₀ * (S₀ ^ 2 / 2) = S₀ / 2 by field_simp [hS₀.ne']]; linarith
  let L0 : ℝ := 2 * Real.log S₀ - 2 * Real.log (S₀ / (1 - S₀))
  let u₀ : ℝ := S₀ ^ 2 + 2 * S₀ + L0
  let u₁ : ℝ := -2 * S₀ - 2 / S₀ - 2 * L0 + 2 / S₀
  let u₂ : ℝ := -1 / S₀ ^ 2 + 2 / S₀ - 2 * Real.log S₀ - 2 * Real.log (S₀ / (1 - S₀)) -
    4 / S₀ + 1 / S₀ ^ 2
  let C_f : ℝ := 4 / S₀ ^ 3 + 2 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * 4
  have hinner : ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |(∫ t in Ioo (p / S₀) S₀,
          ds4RadialKernel p t * (-(p / t / (1 - p / t) + t / (1 - t)))) -
        (u₀ + u₁ * p + u₂ * p ^ 2 + (0 * p + 2 * p ^ 2) * Real.log p)| ≤
        C_f * (p ^ 2 * Real.sqrt p) := by
    intro p hp
    obtain ⟨hpa, hab, ha2, hp12⟩ := p_div_S₀_bounds hS₀ hS₀1 hp.1 hp.2
    have ha : 0 < p / S₀ := div_pos hp.1 hS₀
    have hp1 : p < 1 := by linarith
    have hpf : EqOn (fun t => ds4RadialKernel p t * (-(p / t / (1 - p / t) + t / (1 - t))))
        (fun t => t + (1 - p) * (1 : ℝ) + (1 - 2 * p - p ^ 2) * (1 / t) +
          (p * (1 - p)) * (1 / t ^ 2) + p ^ 2 * (1 / t ^ 3) +
          (-(1 - p) ^ 2) * (1 / (1 - t) + 1 / (t - p))) (Ioo (p / S₀) S₀) := by
      intro t ht
      have ht0 : t ≠ 0 := (ha.trans ht.1).ne'
      have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
      have htp : t - p ≠ 0 := ne_of_gt (by linarith [ht.1])
      have h1pt : 1 - p / t ≠ 0 := by
        rw [show 1 - p / t = (t - p) / t by field_simp [ht0]]
        exact div_ne_zero htp ht0
      dsimp only [ds4RadialKernel]
      field_simp [ht0, h1t, htp, h1pt]
      ring
    have i1 : IntegrableOn (fun t : ℝ => t) (Ioo (p / S₀) S₀) :=
      integrableOn_Ioo_of_cont continuousOn_id
    have i2 : IntegrableOn (fun _ : ℝ => (1 - p) * (1 : ℝ)) (Ioo (p / S₀) S₀) :=
      integrableOn_Ioo_of_cont continuousOn_const
    have i3 : IntegrableOn (fun t : ℝ => (1 - 2 * p - p ^ 2) * invFn t) (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_inv ha).const_mul _
    have i4 : IntegrableOn (fun t : ℝ => p * (1 - p) * invPowFn 2 t) (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_inv_pow ha 2).const_mul _
    have i5 : IntegrableOn (fun t : ℝ => p ^ 2 * invPowFn 3 t) (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_inv_pow ha 3).const_mul _
    have i6 : IntegrableOn (fun t : ℝ => -(1 - p) ^ 2 * poleSumFn p t)
        (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_pole_sum hpa hS₀1).const_mul _
    have i12 : IntegrableOn (fun t : ℝ => t + (1 - p) * 1) (Ioo (p / S₀) S₀) := i1.add i2
    have i123 : IntegrableOn (fun t : ℝ => t + (1 - p) * 1 + (1 - 2 * p - p ^ 2) * invFn t)
        (Ioo (p / S₀) S₀) := i12.add i3
    have i1234 : IntegrableOn (fun t : ℝ => t + (1 - p) * 1 + (1 - 2 * p - p ^ 2) * invFn t +
        p * (1 - p) * invPowFn 2 t) (Ioo (p / S₀) S₀) := i123.add i4
    have i12345 : IntegrableOn (fun t : ℝ => t + (1 - p) * 1 + (1 - 2 * p - p ^ 2) * invFn t +
        p * (1 - p) * invPowFn 2 t + p ^ 2 * invPowFn 3 t) (Ioo (p / S₀) S₀) := i1234.add i5
    have hpf' : EqOn (fun t => ds4RadialKernel p t * (-(p / t / (1 - p / t) + t / (1 - t))))
        (fun t => t + (1 - p) * (1 : ℝ) + (1 - 2 * p - p ^ 2) * invFn t +
          p * (1 - p) * invPowFn 2 t + p ^ 2 * invPowFn 3 t +
          -(1 - p) ^ 2 * poleSumFn p t) (Ioo (p / S₀) S₀) := hpf
    rw [setIntegral_congr_fun measurableSet_Ioo hpf',
      integral_add i12345 i6, integral_add i1234 i5, integral_add i123 i4,
      integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_Ioo_t hab, integral_Ioo_one_val hab,
      integral_Ioo_inv_val ha hab, integral_Ioo_inv_sq_val ha hab,
      integral_Ioo_inv_cube_val ha hab,
      integral_Ioo_pole_sum_val hS₀ hS₀1 hp.1 hp.2 (by linarith),
      Real.log_div hp.1.ne' hS₀.ne']
    have hcp1 : 1 / S₀ * p < 1 := by
      rw [show 1 / S₀ * p = p / S₀ by ring]; linarith
    have hlog := log_one_sub_mul_approx (c := 1 / S₀) (by positivity) hp.1 hp.2.le hcp1 hc_lt
    rw [show 1 / S₀ * p = p / S₀ by ring,
      show 1 / S₀ * (S₀ ^ 2 / 2) = S₀ / 2 by field_simp [hS₀.ne']] at hlog
    have hrem : (S₀ ^ 2 - (p / S₀) ^ 2) / 2 + (1 - p) * (S₀ - p / S₀) +
        (1 - 2 * p - p ^ 2) * (Real.log S₀ - (Real.log p - Real.log S₀)) +
        p * (1 - p) * (1 / (p / S₀) - 1 / S₀) +
        p ^ 2 * ((1 / (p / S₀) ^ 2 - 1 / S₀ ^ 2) / 2) +
        -(1 - p) ^ 2 * (-Real.log p + 2 * Real.log (S₀ / (1 - S₀)) + 2 * Real.log (1 - p / S₀)) -
        (u₀ + u₁ * p + u₂ * p ^ 2 + (0 * p + 2 * p ^ 2) * Real.log p) =
        -(2 * (1 - p) ^ 2) * (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)) +
        (2 / S₀ - 2 / S₀ ^ 2) * p ^ 3 + (1 / S₀ ^ 2) * p ^ 4 := by
      simp only [u₀, u₁, u₂, L0]
      field_simp [hS₀.ne', hp.1.ne']
      ring
    rw [hrem]
    have hq3 := p_cube_le_sq_sqrt hp.1 hp1
    have hq4 : p ^ 4 ≤ p ^ 3 := by
      calc p ^ 4 = p ^ 3 * p := by ring
        _ ≤ p ^ 3 * 1 := mul_le_mul_of_nonneg_left hp1.le (pow_nonneg hp.1.le 3)
        _ = p ^ 3 := mul_one _
    have h1p2 : |-(2 * (1 - p) ^ 2)| ≤ 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have : (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.1]
      linarith
    have ha1 : |-(2 * (1 - p) ^ 2) *
        (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2))| ≤
        2 * ((1 / S₀) ^ 3 / (3 * (1 - S₀ / 2) ^ 3) * p ^ 3) := by
      rw [abs_mul]
      exact mul_le_mul h1p2 hlog (abs_nonneg _) (by norm_num)
    have hS1 : 1 / S₀ ≤ 1 / S₀ ^ 3 := by
      rw [div_le_div_iff₀ hS₀ (pow_pos hS₀ 3)]; nlinarith [sq_nonneg S₀]
    have hS2 : 1 / S₀ ^ 2 ≤ 1 / S₀ ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hS₀ 2) (pow_pos hS₀ 3)]; nlinarith [sq_nonneg S₀]
    have ha2' : |(2 / S₀ - 2 / S₀ ^ 2) * p ^ 3 + 1 / S₀ ^ 2 * p ^ 4| ≤ 4 / S₀ ^ 3 * p ^ 3 := by
      have t := abs_add_le ((2 / S₀ - 2 / S₀ ^ 2) * p ^ 3) (1 / S₀ ^ 2 * p ^ 4)
      rw [abs_mul, abs_of_pos (pow_pos hp.1 3),
        abs_of_nonneg (by positivity : 0 ≤ 1 / S₀ ^ 2 * p ^ 4)] at t
      have hc1 : |2 / S₀ - 2 / S₀ ^ 2| ≤ 3 / S₀ ^ 3 := by
        have ts := abs_sub (2 / S₀) (2 / S₀ ^ 2)
        have p1 : 0 < 1 / S₀ := div_pos one_pos hS₀
        have p2 : 0 < 1 / S₀ ^ 2 := div_pos one_pos (pow_pos hS₀ 2)
        rw [abs_of_pos (by positivity : 0 < 2 / S₀),
          abs_of_pos (by positivity : 0 < 2 / S₀ ^ 2)] at ts
        have hlt : 2 / S₀ ≤ 2 / S₀ ^ 2 := by
          rw [div_le_div_iff₀ hS₀ (pow_pos hS₀ 2)]; nlinarith
        have h2a : 2 / S₀ - 2 / S₀ ^ 2 ≤ 0 := by linarith
        rw [abs_of_nonpos h2a]
        linarith [show 2 / S₀ = 2 * (1 / S₀) by ring,
          show 2 / S₀ ^ 2 = 2 * (1 / S₀ ^ 2) by ring,
          show 3 / S₀ ^ 3 = 3 * (1 / S₀ ^ 3) by ring]
      have m1 : |2 / S₀ - 2 / S₀ ^ 2| * p ^ 3 ≤ 3 / S₀ ^ 3 * p ^ 3 :=
        mul_le_mul_of_nonneg_right hc1 (pow_nonneg hp.1.le 3)
      have m2 : 1 / S₀ ^ 2 * p ^ 4 ≤ 1 / S₀ ^ 3 * p ^ 3 :=
        mul_le_mul hS2 hq4 (pow_nonneg hp.1.le 4) (by positivity)
      linarith [show 3 / S₀ ^ 3 * p ^ 3 + 1 / S₀ ^ 3 * p ^ 3 = 4 / S₀ ^ 3 * p ^ 3 by ring]
    have htri := abs_add_le
      (-(2 * (1 - p) ^ 2) * (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)))
      ((2 / S₀ - 2 / S₀ ^ 2) * p ^ 3 + 1 / S₀ ^ 2 * p ^ 4)
    have hregrp : -(2 * (1 - p) ^ 2) *
        (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)) +
        (2 / S₀ - 2 / S₀ ^ 2) * p ^ 3 + 1 / S₀ ^ 2 * p ^ 4 =
      -(2 * (1 - p) ^ 2) *
        (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)) +
        ((2 / S₀ - 2 / S₀ ^ 2) * p ^ 3 + 1 / S₀ ^ 2 * p ^ 4) := by ring
    rw [hregrp]
    have hp0 : 0 < p := hp.1
    have h12 : 0 < 1 - S₀ / 2 := by linarith
    have hcomb : 2 * ((1 / S₀) ^ 3 / (3 * (1 - S₀ / 2) ^ 3) * p ^ 3) + 4 / S₀ ^ 3 * p ^ 3 ≤
        C_f * p ^ 3 := by
      simp only [C_f]
      have h1' : (1 / S₀) ^ 3 / (3 * (1 - S₀ / 2) ^ 3) =
          1 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) := by field_simp [hS₀.ne', h12.ne']
      rw [h1']
      have hp' : 0 ≤ 1 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3 := by positivity
      linarith [show 2 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * 4 * p ^ 3 =
        8 * (1 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3) by ring,
        show 2 * (1 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3) =
        2 * (1 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3) by ring]
    have hCf_nn : 0 ≤ C_f := by simp only [C_f]; positivity
    exact (htri.trans (add_le_add ha1 ha2')).trans
      (hcomb.trans (mul_le_mul_of_nonneg_left hq3 hCf_nn))
  have h12 : 0 < 1 - S₀ / 2 := by linarith
  have hCf : 0 ≤ C_f := by simp only [C_f]; positivity
  have hm := mul_inv_one_sub_pow_four_approx hp₀ hp₀1 hinner
  refine ⟨4 * Real.pi * u₀, 4 * Real.pi * (u₁ + 4 * u₀),
    4 * Real.pi * (u₂ + 4 * u₁ + 10 * u₀),
    4 * Real.pi * (C_f + 250 * (|u₀| + |u₁| + |u₂| + |(0 : ℝ)| + |(2 : ℝ)|)) /
      (1 - S₀ ^ 2 / 2) ^ 4, by positivity, fun p hp => ?_⟩
  have h1 := hm p hp (hp.2.trans hp₀1)
  have heq : 4 * Real.pi * (0 : ℝ) * p + 4 * Real.pi * ((2 : ℝ) + 4 * 0) * p ^ 2 =
      8 * Real.pi * p ^ 2 := by ring
  simpa only [ds4SquareMonomial1, heq] using h1

theorem ds4SquareMonomial2Diff_approx {S₀ : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1) :
    ∃ A₀ A₁ A₂ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |ds4SquareMonomial2Diff S₀ p -
          (A₀ + A₁ * p + A₂ * p ^ 2 + (32 * Real.pi * p ^ 2) * Real.log p)| ≤
        C * (p ^ 2 * Real.sqrt p) := by
  have hp₀ : 0 < S₀ ^ 2 / 2 := by positivity
  have hp₀1 : S₀ ^ 2 / 2 < 1 := by nlinarith
  have hc_lt : (1 / S₀) * (S₀ ^ 2 / 2) < 1 := by
    rw [show 1 / S₀ * (S₀ ^ 2 / 2) = S₀ / 2 by field_simp [hS₀.ne']]; linarith
  let L0 : ℝ := 8 * Real.log (S₀ / (1 - S₀)) - 8 * Real.log S₀
  let u₀ : ℝ := 0
  let u₁ : ℝ := -8 * S₀ + L0
  let u₂ : ℝ := 8 / S₀ - 8 * Real.log S₀ - 8 * Real.log (S₀ / (1 - S₀)) - 8 / S₀
  let C_f : ℝ := 12 / S₀ ^ 2 + 8 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3)
  have hinner : ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |(∫ t in Ioo (p / S₀) S₀,
          ds4RadialKernel p t * (4 * (p / t / (1 - p / t)) * (t / (1 - t)))) -
        (u₀ + u₁ * p + u₂ * p ^ 2 + (0 * p + 8 * p ^ 2) * Real.log p)| ≤
        C_f * (p ^ 2 * Real.sqrt p) := by
    intro p hp
    obtain ⟨hpa, hab, ha2, hp12⟩ := p_div_S₀_bounds hS₀ hS₀1 hp.1 hp.2
    have ha : 0 < p / S₀ := div_pos hp.1 hS₀
    have hp1 : p < 1 := by linarith
    have hpf : EqOn (fun t => ds4RadialKernel p t * (4 * (p / t / (1 - p / t)) * (t / (1 - t))))
        (fun t => (-(4 * p)) * (1 : ℝ) + (-(4 * p * (1 + p))) * (1 / t) +
          (-(4 * p ^ 2)) * (1 / t ^ 2) + (4 * p * (1 - p)) * (1 / (1 - t) + 1 / (t - p)))
        (Ioo (p / S₀) S₀) := by
      intro t ht
      have ht0 : t ≠ 0 := (ha.trans ht.1).ne'
      have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
      have htp : t - p ≠ 0 := ne_of_gt (by linarith [ht.1])
      have h1pt : 1 - p / t ≠ 0 := by
        rw [show 1 - p / t = (t - p) / t by field_simp [ht0]]
        exact div_ne_zero htp ht0
      dsimp only [ds4RadialKernel]
      field_simp [ht0, h1t, htp, h1pt]
      ring
    have i1 : IntegrableOn (fun _ : ℝ => -(4 * p) * (1 : ℝ)) (Ioo (p / S₀) S₀) :=
      integrableOn_Ioo_of_cont continuousOn_const
    have i2 : IntegrableOn (fun t : ℝ => -(4 * p * (1 + p)) * invFn t) (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_inv ha).const_mul _
    have i3 : IntegrableOn (fun t : ℝ => -(4 * p ^ 2) * invPowFn 2 t) (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_inv_pow ha 2).const_mul _
    have i4 : IntegrableOn (fun t : ℝ => 4 * p * (1 - p) * poleSumFn p t)
        (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_pole_sum hpa hS₀1).const_mul _
    have i12 : IntegrableOn (fun t : ℝ => -(4 * p) * 1 + -(4 * p * (1 + p)) * invFn t)
        (Ioo (p / S₀) S₀) := i1.add i2
    have i123 : IntegrableOn (fun t : ℝ => -(4 * p) * 1 + -(4 * p * (1 + p)) * invFn t +
        -(4 * p ^ 2) * invPowFn 2 t) (Ioo (p / S₀) S₀) := i12.add i3
    have hpf' : EqOn (fun t => ds4RadialKernel p t * (4 * (p / t / (1 - p / t)) * (t / (1 - t))))
        (fun t => -(4 * p) * (1 : ℝ) + -(4 * p * (1 + p)) * invFn t +
          -(4 * p ^ 2) * invPowFn 2 t + 4 * p * (1 - p) * poleSumFn p t)
        (Ioo (p / S₀) S₀) := hpf
    rw [setIntegral_congr_fun measurableSet_Ioo hpf',
      integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioo_one_val hab, integral_Ioo_inv_val ha hab,
      integral_Ioo_inv_sq_val ha hab,
      integral_Ioo_pole_sum_val hS₀ hS₀1 hp.1 hp.2 (by linarith),
      Real.log_div hp.1.ne' hS₀.ne']
    have hcp1 : 1 / S₀ * p < 1 := by
      rw [show 1 / S₀ * p = p / S₀ by ring]; linarith
    have hlog := log_one_sub_mul_approx (c := 1 / S₀) (by positivity) hp.1 hp.2.le hcp1 hc_lt
    rw [show 1 / S₀ * p = p / S₀ by ring,
      show 1 / S₀ * (S₀ ^ 2 / 2) = S₀ / 2 by field_simp [hS₀.ne']] at hlog
    have hrem : -(4 * p) * (S₀ - p / S₀) +
        -(4 * p * (1 + p)) * (Real.log S₀ - (Real.log p - Real.log S₀)) +
        -(4 * p ^ 2) * (1 / (p / S₀) - 1 / S₀) +
        4 * p * (1 - p) * (-Real.log p + 2 * Real.log (S₀ / (1 - S₀)) + 2 * Real.log (1 - p / S₀)) -
        (u₀ + u₁ * p + u₂ * p ^ 2 + (0 * p + 8 * p ^ 2) * Real.log p) =
        8 * p * (1 - p) * (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)) +
        (8 / S₀ - 4 / S₀ ^ 2) * p ^ 3 + (4 / S₀ ^ 2) * p ^ 4 := by
      simp only [u₀, u₁, u₂, L0]
      field_simp [hS₀.ne', hp.1.ne']
      ring
    rw [hrem]
    have hq3 := p_cube_le_sq_sqrt hp.1 hp1
    have hq4 : p ^ 4 ≤ p ^ 3 := by
      calc p ^ 4 = p ^ 3 * p := by ring
        _ ≤ p ^ 3 * 1 := mul_le_mul_of_nonneg_left hp1.le (pow_nonneg hp.1.le 3)
        _ = p ^ 3 := mul_one _
    have hp0 : 0 < p := hp.1
    have h12 : 0 < 1 - S₀ / 2 := by linarith
    have h8p : |8 * p * (1 - p)| ≤ 8 := by
      have h1p0 : 0 < 1 - p := by linarith
      rw [abs_of_nonneg (by positivity)]
      have : p * (1 - p) ≤ 1 := by nlinarith [hp.1]
      linarith
    have ha1 : |8 * p * (1 - p) *
        (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2))| ≤
        8 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3 := by
      rw [abs_mul]
      calc |8 * p * (1 - p)| * |Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)|
          ≤ 8 * ((1 / S₀) ^ 3 / (3 * (1 - S₀ / 2) ^ 3) * p ^ 3) :=
            mul_le_mul h8p hlog (abs_nonneg _) (by norm_num)
        _ = 8 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3 := by
            field_simp [hS₀.ne', h12.ne']
    have hS1 : 1 / S₀ ≤ 1 / S₀ ^ 2 := by
      rw [div_le_div_iff₀ hS₀ (pow_pos hS₀ 2)]; nlinarith
    have ha2' : |(8 / S₀ - 4 / S₀ ^ 2) * p ^ 3 + 4 / S₀ ^ 2 * p ^ 4| ≤ 12 / S₀ ^ 2 * p ^ 3 := by
      have t1 := abs_add_le ((8 / S₀ - 4 / S₀ ^ 2) * p ^ 3) (4 / S₀ ^ 2 * p ^ 4)
      have t2 := abs_sub (8 / S₀) (4 / S₀ ^ 2)
      rw [abs_mul, abs_of_pos (pow_pos hp.1 3),
        abs_of_nonneg (by positivity : 0 ≤ 4 / S₀ ^ 2 * p ^ 4)] at t1
      rw [abs_of_pos (by positivity : 0 < 8 / S₀),
        abs_of_pos (by positivity : 0 < 4 / S₀ ^ 2)] at t2
      have h12 : 8 / S₀ + 4 / S₀ ^ 2 ≤ 12 / S₀ ^ 2 := by
        linarith [show 8 / S₀ = 8 * (1 / S₀) by ring, show 4 / S₀ ^ 2 = 4 * (1 / S₀ ^ 2) by ring,
          show 12 / S₀ ^ 2 = 12 * (1 / S₀ ^ 2) by ring]
      have m1 : |8 / S₀ - 4 / S₀ ^ 2| * p ^ 3 ≤ 12 / S₀ ^ 2 * p ^ 3 :=
        mul_le_mul_of_nonneg_right (t2.trans h12) (pow_nonneg hp.1.le 3)
      have hpos_all : 8 / S₀ - 4 / S₀ ^ 2 ≤ 8 / S₀ := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) (pow_pos hS₀ 2)]
      have hbound : |8 / S₀ - 4 / S₀ ^ 2| ≤ 8 / S₀ ^ 2 := by
        rw [abs_le]
        constructor <;> linarith [show 8 / S₀ = 8 * (1 / S₀) by ring,
          show 4 / S₀ ^ 2 = 4 * (1 / S₀ ^ 2) by ring,
          show 8 / S₀ ^ 2 = 8 * (1 / S₀ ^ 2) by ring, div_pos one_pos hS₀]
      have m1' : |8 / S₀ - 4 / S₀ ^ 2| * p ^ 3 ≤ 8 / S₀ ^ 2 * p ^ 3 :=
        mul_le_mul_of_nonneg_right hbound (pow_nonneg hp.1.le 3)
      have m2' : 4 / S₀ ^ 2 * p ^ 4 ≤ 4 / S₀ ^ 2 * p ^ 3 :=
        mul_le_mul_of_nonneg_left hq4 (by positivity)
      linarith [show 8 / S₀ ^ 2 * p ^ 3 + 4 / S₀ ^ 2 * p ^ 3 = 12 / S₀ ^ 2 * p ^ 3 by ring]
    rw [show 8 * p * (1 - p) * (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)) +
      (8 / S₀ - 4 / S₀ ^ 2) * p ^ 3 + 4 / S₀ ^ 2 * p ^ 4 =
      8 * p * (1 - p) * (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)) +
      ((8 / S₀ - 4 / S₀ ^ 2) * p ^ 3 + 4 / S₀ ^ 2 * p ^ 4) by ring]
    have htri := abs_add_le
      (8 * p * (1 - p) * (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)))
      ((8 / S₀ - 4 / S₀ ^ 2) * p ^ 3 + 4 / S₀ ^ 2 * p ^ 4)
    have hcomb : 8 / (3 * S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3 + 12 / S₀ ^ 2 * p ^ 3 =
        C_f * p ^ 3 := by simp only [C_f]; ring
    have hCf_nn : 0 ≤ C_f := by simp only [C_f]; positivity
    exact (htri.trans (add_le_add ha1 ha2')).trans
      (by rw [hcomb]; exact mul_le_mul_of_nonneg_left hq3 hCf_nn)
  have h12 : 0 < 1 - S₀ / 2 := by linarith
  have hCf : 0 ≤ C_f := by simp only [C_f]; positivity
  have hm := mul_inv_one_sub_pow_four_approx hp₀ hp₀1 hinner
  refine ⟨4 * Real.pi * u₀, 4 * Real.pi * (u₁ + 4 * u₀),
    4 * Real.pi * (u₂ + 4 * u₁ + 10 * u₀),
    4 * Real.pi * (C_f + 250 * (|u₀| + |u₁| + |u₂| + |(0 : ℝ)| + |(8 : ℝ)|)) /
      (1 - S₀ ^ 2 / 2) ^ 4, by positivity, fun p hp => ?_⟩
  have h1 := hm p hp (hp.2.trans hp₀1)
  have heq : 4 * Real.pi * (0 : ℝ) * p + 4 * Real.pi * ((8 : ℝ) + 4 * 0) * p ^ 2 =
      32 * Real.pi * p ^ 2 := by ring
  simpa only [ds4SquareMonomial2Diff, heq] using h1

theorem ds4SquareMonomial3_approx {S₀ : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1) :
    ∃ A₀ A₁ A₂ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |ds4SquareMonomial3 S₀ p -
          (A₀ + A₁ * p + A₂ * p ^ 2 + (-(24 * Real.pi) * p ^ 2) * Real.log p)| ≤
        C * (p ^ 2 * Real.sqrt p) := by
  have hp₀ : 0 < S₀ ^ 2 / 2 := by positivity
  have hp₀1 : S₀ ^ 2 / 2 < 1 := by nlinarith
  have hc_lt : (1 / S₀) * (S₀ ^ 2 / 2) < 1 := by
    rw [show 1 / S₀ * (S₀ ^ 2 / 2) = S₀ / 2 by field_simp [hS₀.ne']]; linarith
  let L0 : ℝ := 6 * Real.log S₀ - 6 * Real.log (S₀ / (1 - S₀))
  let R0 : ℝ := (1 + S₀) / (1 - S₀)
  let u₀ : ℝ := S₀ ^ 2 + 4 * S₀ + L0 + R0 - 1
  let u₁ : ℝ := 4 * S₀ - 4 / S₀ - 2 * R0 + 2 - 2 / S₀ + 6 / S₀
  let u₂ : ℝ := -1 / S₀ ^ 2 - 4 / S₀ + 6 * Real.log S₀ + 6 * Real.log (S₀ / (1 - S₀)) +
    R0 - 1 + 4 / S₀ - 2 / S₀ ^ 2 + 3 / S₀ ^ 2
  let C_f : ℝ := 15 / S₀ ^ 3 + 2 / (S₀ ^ 3 * (1 - S₀ / 2)) +
    2 / (S₀ ^ 3 * (1 - S₀ / 2) ^ 3)
  have hinner : ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |(∫ t in Ioo (p / S₀) S₀,
          ds4RadialKernel p t * (t / (1 - t) - p / t / (1 - p / t)) ^ 2) -
        (u₀ + u₁ * p + u₂ * p ^ 2 + (0 * p + (-6) * p ^ 2) * Real.log p)| ≤
        C_f * (p ^ 2 * Real.sqrt p) := by
    intro p hp
    obtain ⟨hpa, hab, ha2, hp12⟩ := p_div_S₀_bounds hS₀ hS₀1 hp.1 hp.2
    have ha : 0 < p / S₀ := div_pos hp.1 hS₀
    have hp1 : p < 1 := by linarith
    have hpf : EqOn (fun t => ds4RadialKernel p t * (t / (1 - t) - p / t / (1 - p / t)) ^ 2)
        (fun t => t + (2 * (1 + p)) * (1 : ℝ) + (3 * (1 + p ^ 2)) * (1 / t) +
          (2 * p * (1 + p)) * (1 / t ^ 2) + p ^ 2 * (1 / t ^ 3) +
          (1 - p) ^ 2 * (1 / (1 - t) ^ 2 + p / (t - p) ^ 2) +
          (-(3 * (1 - p ^ 2))) * (1 / (1 - t) + 1 / (t - p))) (Ioo (p / S₀) S₀) := by
      intro t ht
      have ht0 : t ≠ 0 := (ha.trans ht.1).ne'
      have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
      have htp : t - p ≠ 0 := ne_of_gt (by linarith [ht.1])
      have h1pt : 1 - p / t ≠ 0 := by
        rw [show 1 - p / t = (t - p) / t by field_simp [ht0]]
        exact div_ne_zero htp ht0
      dsimp only [ds4RadialKernel]
      field_simp [ht0, h1t, htp, h1pt]
      ring
    have i1 : IntegrableOn (fun t : ℝ => t) (Ioo (p / S₀) S₀) :=
      integrableOn_Ioo_of_cont continuousOn_id
    have i2 : IntegrableOn (fun _ : ℝ => 2 * (1 + p) * (1 : ℝ)) (Ioo (p / S₀) S₀) :=
      integrableOn_Ioo_of_cont continuousOn_const
    have i3 : IntegrableOn (fun t : ℝ => 3 * (1 + p ^ 2) * invFn t) (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_inv ha).const_mul _
    have i4 : IntegrableOn (fun t : ℝ => 2 * p * (1 + p) * invPowFn 2 t) (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_inv_pow ha 2).const_mul _
    have i5 : IntegrableOn (fun t : ℝ => p ^ 2 * invPowFn 3 t) (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_inv_pow ha 3).const_mul _
    have i6 : IntegrableOn (fun t : ℝ => (1 - p) ^ 2 * poleSqSumFn p t)
        (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_pole_sq_sum hpa hS₀1).const_mul _
    have i7 : IntegrableOn (fun t : ℝ => -(3 * (1 - p ^ 2)) * poleSumFn p t)
        (Ioo (p / S₀) S₀) :=
      (integrableOn_Ioo_pole_sum hpa hS₀1).const_mul _
    have i12 : IntegrableOn (fun t : ℝ => t + 2 * (1 + p) * 1) (Ioo (p / S₀) S₀) := i1.add i2
    have i123 : IntegrableOn (fun t : ℝ => t + 2 * (1 + p) * 1 + 3 * (1 + p ^ 2) * invFn t)
        (Ioo (p / S₀) S₀) := i12.add i3
    have i1234 : IntegrableOn (fun t : ℝ => t + 2 * (1 + p) * 1 + 3 * (1 + p ^ 2) * invFn t +
        2 * p * (1 + p) * invPowFn 2 t) (Ioo (p / S₀) S₀) := i123.add i4
    have i12345 : IntegrableOn (fun t : ℝ => t + 2 * (1 + p) * 1 + 3 * (1 + p ^ 2) * invFn t +
        2 * p * (1 + p) * invPowFn 2 t + p ^ 2 * invPowFn 3 t) (Ioo (p / S₀) S₀) := i1234.add i5
    have i123456 : IntegrableOn (fun t : ℝ => t + 2 * (1 + p) * 1 + 3 * (1 + p ^ 2) * invFn t +
        2 * p * (1 + p) * invPowFn 2 t + p ^ 2 * invPowFn 3 t +
        (1 - p) ^ 2 * poleSqSumFn p t) (Ioo (p / S₀) S₀) := i12345.add i6
    have hpf' : EqOn (fun t => ds4RadialKernel p t * (t / (1 - t) - p / t / (1 - p / t)) ^ 2)
        (fun t => t + (2 * (1 + p)) * (1 : ℝ) + (3 * (1 + p ^ 2)) * invFn t +
          (2 * p * (1 + p)) * invPowFn 2 t + p ^ 2 * invPowFn 3 t +
          (1 - p) ^ 2 * poleSqSumFn p t +
          (-(3 * (1 - p ^ 2))) * poleSumFn p t) (Ioo (p / S₀) S₀) := hpf
    rw [setIntegral_congr_fun measurableSet_Ioo hpf',
      integral_add i123456 i7, integral_add i12345 i6, integral_add i1234 i5,
      integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_Ioo_t hab, integral_Ioo_one_val hab,
      integral_Ioo_inv_val ha hab, integral_Ioo_inv_sq_val ha hab,
      integral_Ioo_inv_cube_val ha hab,
      integral_Ioo_pole_sq_sum_val hS₀ hS₀1 hp.1 hp.2 (by linarith),
      integral_Ioo_pole_sum_val hS₀ hS₀1 hp.1 hp.2 (by linarith),
      Real.log_div hp.1.ne' hS₀.ne']
    have hcp1 : 1 / S₀ * p < 1 := by
      rw [show 1 / S₀ * p = p / S₀ by ring]; linarith
    have hlog := log_one_sub_mul_approx (c := 1 / S₀) (by positivity) hp.1 hp.2.le hcp1 hc_lt
    have hinv := inv_one_sub_mul_approx (c := 1 / S₀) (by positivity) hp.1 hp.2.le hcp1 hc_lt
    rw [show 1 / S₀ * p = p / S₀ by ring,
      show 1 / S₀ * (S₀ ^ 2 / 2) = S₀ / 2 by field_simp [hS₀.ne']] at hlog hinv
    have hrem : (S₀ ^ 2 - (p / S₀) ^ 2) / 2 + 2 * (1 + p) * (S₀ - p / S₀) +
        3 * (1 + p ^ 2) * (Real.log S₀ - (Real.log p - Real.log S₀)) +
        2 * p * (1 + p) * (1 / (p / S₀) - 1 / S₀) +
        p ^ 2 * ((1 / (p / S₀) ^ 2 - 1 / S₀ ^ 2) / 2) +
        (1 - p) ^ 2 * ((1 + S₀) / (1 - S₀) - (1 + p / S₀) * (1 - p / S₀)⁻¹) +
        -(3 * (1 - p ^ 2)) * (-Real.log p + 2 * Real.log (S₀ / (1 - S₀)) +
          2 * Real.log (1 - p / S₀)) -
        (u₀ + u₁ * p + u₂ * p ^ 2 + (0 * p + -6 * p ^ 2) * Real.log p) =
        (-(1 - p) ^ 2 * (1 + p / S₀)) *
          ((1 - p / S₀)⁻¹ - (1 + p / S₀ + (1 / S₀) ^ 2 * p ^ 2)) +
        (-(6 * (1 - p ^ 2))) *
          (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)) +
        ((-(1 / S₀ ^ 3) + 4 / S₀ ^ 2 - 8 / S₀) * p ^ 3 +
          (2 / S₀ ^ 3 - 5 / S₀ ^ 2) * p ^ 4 - (1 / S₀ ^ 3) * p ^ 5) := by
      simp only [u₀, u₁, u₂, L0, R0]
      field_simp [hS₀.ne', hp.1.ne', ne_of_gt (by linarith : 0 < 1 - S₀)]
      ring
    rw [hrem]
    have hq3 := p_cube_le_sq_sqrt hp.1 hp1
    have hq4 : p ^ 4 ≤ p ^ 3 := by
      calc p ^ 4 = p ^ 3 * p := by ring
        _ ≤ p ^ 3 * 1 := mul_le_mul_of_nonneg_left hp1.le (pow_nonneg hp.1.le 3)
        _ = p ^ 3 := mul_one _
    have hq5 : p ^ 5 ≤ p ^ 3 := by
      calc p ^ 5 = p ^ 4 * p := by ring
        _ ≤ p ^ 3 * 1 := mul_le_mul hq4 hp1.le hp.1.le (pow_nonneg hp.1.le 3)
        _ = p ^ 3 := mul_one _
    have ha1 : |-(1 - p) ^ 2 * (1 + p / S₀) *
        ((1 - p / S₀)⁻¹ - (1 + p / S₀ + (1 / S₀) ^ 2 * p ^ 2))| ≤
        2 / (S₀ ^ 3 * (1 - S₀ / 2)) * p ^ 3 := by
      rw [abs_mul]
      have hf1 : |-(1 - p) ^ 2 * (1 + p / S₀)| ≤ 2 := by
        rw [show -(1 - p) ^ 2 * (1 + p / S₀) = -((1 - p) ^ 2 * (1 + p / S₀)) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
        have a1 : (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.1]
        have a2 : 1 + p / S₀ ≤ 2 := by linarith
        nlinarith [sq_nonneg (1 - p)]
      calc |-(1 - p) ^ 2 * (1 + p / S₀)| *
            |(1 - p / S₀)⁻¹ - (1 + p / S₀ + (1 / S₀) ^ 2 * p ^ 2)|
          ≤ 2 * ((1 / S₀) ^ 3 / (1 - S₀ / 2) * p ^ 3) :=
            mul_le_mul hf1 hinv (abs_nonneg _) (by norm_num)
        _ = 2 / (S₀ ^ 3 * (1 - S₀ / 2)) * p ^ 3 := by
            field_simp [hS₀.ne', ne_of_gt (by linarith : 0 < 1 - S₀ / 2)]
    have ha2 : |-(6 * (1 - p ^ 2)) *
        (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2))| ≤
        2 / (S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3 := by
      rw [abs_mul]
      have hf2 : |-(6 * (1 - p ^ 2))| ≤ 6 := by
        have : 0 < 1 - p ^ 2 := by nlinarith [hp.1]
        rw [abs_neg, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg p]
      calc |-(6 * (1 - p ^ 2))| *
            |Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)|
          ≤ 6 * ((1 / S₀) ^ 3 / (3 * (1 - S₀ / 2) ^ 3) * p ^ 3) :=
            mul_le_mul hf2 hlog (abs_nonneg _) (by norm_num)
        _ = 2 / (S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3 := by
            field_simp [hS₀.ne', ne_of_gt (by linarith : 0 < 1 - S₀ / 2)]; ring
    have hS1 : 1 / S₀ ≤ 1 / S₀ ^ 3 := by
      rw [div_le_div_iff₀ hS₀ (pow_pos hS₀ 3)]; nlinarith [sq_nonneg S₀]
    have hS2 : 1 / S₀ ^ 2 ≤ 1 / S₀ ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hS₀ 2) (pow_pos hS₀ 3)]; nlinarith [sq_nonneg S₀]
    have hp0 : 0 < p := hp.1
    have h12 : 0 < 1 - S₀ / 2 := by linarith
    have ha3 : |(-(1 / S₀ ^ 3) + 4 / S₀ ^ 2 - 8 / S₀) * p ^ 3 +
        (2 / S₀ ^ 3 - 5 / S₀ ^ 2) * p ^ 4 - 1 / S₀ ^ 3 * p ^ 5| ≤ 15 / S₀ ^ 3 * p ^ 3 := by
      have c1 : |-(1 / S₀ ^ 3) + 4 / S₀ ^ 2 - 8 / S₀| ≤ 9 / S₀ ^ 3 := by
        rw [abs_le]
        have p1 : 0 < 1 / S₀ := by positivity
        have p2 : 0 < 1 / S₀ ^ 2 := by positivity
        have p3 : 0 < 1 / S₀ ^ 3 := by positivity
        constructor <;> linarith [show 4 / S₀ ^ 2 = 4 * (1 / S₀ ^ 2) by ring,
          show 8 / S₀ = 8 * (1 / S₀) by ring, show 9 / S₀ ^ 3 = 9 * (1 / S₀ ^ 3) by ring]
      have c2' : |2 / S₀ ^ 3 - 5 / S₀ ^ 2| * p ^ 4 ≤ 5 / S₀ ^ 3 * p ^ 3 := by
        have b2 : |2 / S₀ ^ 3 - 5 / S₀ ^ 2| ≤ 5 / S₀ ^ 3 := by
          rw [abs_le]
          have p2 : 0 < 1 / S₀ ^ 2 := by positivity
          have p3 : 0 < 1 / S₀ ^ 3 := by positivity
          constructor <;> linarith [show 2 / S₀ ^ 3 = 2 * (1 / S₀ ^ 3) by ring,
            show 5 / S₀ ^ 2 = 5 * (1 / S₀ ^ 2) by ring, show 5 / S₀ ^ 3 = 5 * (1 / S₀ ^ 3) by ring]
        exact mul_le_mul b2 hq4 (pow_nonneg hp.1.le 4) (by positivity)
      have t1 := abs_sub ((-(1 / S₀ ^ 3) + 4 / S₀ ^ 2 - 8 / S₀) * p ^ 3 +
        (2 / S₀ ^ 3 - 5 / S₀ ^ 2) * p ^ 4) (1 / S₀ ^ 3 * p ^ 5)
      have t2 := abs_add_le ((-(1 / S₀ ^ 3) + 4 / S₀ ^ 2 - 8 / S₀) * p ^ 3)
        ((2 / S₀ ^ 3 - 5 / S₀ ^ 2) * p ^ 4)
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hp.1 3), abs_of_pos (pow_pos hp.1 4)] at t2
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 / S₀ ^ 3 * p ^ 5)] at t1
      have m1 := mul_le_mul_of_nonneg_right c1 (pow_nonneg hp.1.le 3)
      have m3 : 1 / S₀ ^ 3 * p ^ 5 ≤ 1 / S₀ ^ 3 * p ^ 3 :=
        mul_le_mul_of_nonneg_left hq5 (by positivity)
      linarith [show 9 / S₀ ^ 3 * p ^ 3 + 5 / S₀ ^ 3 * p ^ 3 + 1 / S₀ ^ 3 * p ^ 3 =
        15 / S₀ ^ 3 * p ^ 3 by ring]
    have t1 := abs_add_le
      (-(1 - p) ^ 2 * (1 + p / S₀) * ((1 - p / S₀)⁻¹ - (1 + p / S₀ + (1 / S₀) ^ 2 * p ^ 2)) +
        -(6 * (1 - p ^ 2)) * (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)))
      ((-(1 / S₀ ^ 3) + 4 / S₀ ^ 2 - 8 / S₀) * p ^ 3 +
        (2 / S₀ ^ 3 - 5 / S₀ ^ 2) * p ^ 4 - 1 / S₀ ^ 3 * p ^ 5)
    have t2 := abs_add_le
      (-(1 - p) ^ 2 * (1 + p / S₀) * ((1 - p / S₀)⁻¹ - (1 + p / S₀ + (1 / S₀) ^ 2 * p ^ 2)))
      (-(6 * (1 - p ^ 2)) * (Real.log (1 - p / S₀) - (-(p / S₀) - (1 / S₀) ^ 2 / 2 * p ^ 2)))
    have hcomb : 2 / (S₀ ^ 3 * (1 - S₀ / 2)) * p ^ 3 +
        2 / (S₀ ^ 3 * (1 - S₀ / 2) ^ 3) * p ^ 3 + 15 / S₀ ^ 3 * p ^ 3 = C_f * p ^ 3 := by
      simp only [C_f]; ring
    have hCf_nn : 0 ≤ C_f := by simp only [C_f]; positivity
    exact (t1.trans (add_le_add (t2.trans (add_le_add ha1 ha2)) ha3)).trans
      (by rw [hcomb]; exact mul_le_mul_of_nonneg_left hq3 hCf_nn)
  have h12 : 0 < 1 - S₀ / 2 := by linarith
  have hCf : 0 ≤ C_f := by simp only [C_f]; positivity
  have hm := mul_inv_one_sub_pow_four_approx hp₀ hp₀1 hinner
  refine ⟨4 * Real.pi * u₀, 4 * Real.pi * (u₁ + 4 * u₀),
    4 * Real.pi * (u₂ + 4 * u₁ + 10 * u₀),
    4 * Real.pi * (C_f + 250 * (|u₀| + |u₁| + |u₂| + |(0 : ℝ)| + |(-6 : ℝ)|)) /
      (1 - S₀ ^ 2 / 2) ^ 4, by positivity, fun p hp => ?_⟩
  have h1 := hm p hp (hp.2.trans hp₀1)
  have heq : 4 * Real.pi * (0 : ℝ) * p + 4 * Real.pi * ((-6 : ℝ) + 4 * 0) * p ^ 2 =
      -(24 * Real.pi) * p ^ 2 := by ring
  simpa only [ds4SquareMonomial3, heq] using h1

theorem ds4SquareMonomial2_approx {S₀ : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1) :
    ∃ A₀ A₁ A₂ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |ds4SquareMonomial2 S₀ p - (A₀ + A₁ * p + A₂ * p ^ 2 + (8 * Real.pi * p ^ 2) * Real.log p)| ≤
        C * (p ^ 2 * Real.sqrt p) := by
  obtain ⟨A₀, A₁, A₂, C₃, hC₃, h3⟩ := ds4SquareMonomial3_approx hS₀ hS₀1
  obtain ⟨B₀, B₁, B₂, C₂, hC₂, h2⟩ := ds4SquareMonomial2Diff_approx hS₀ hS₀1
  refine ⟨A₀ + B₀, A₁ + B₁, A₂ + B₂, C₃ + C₂, add_nonneg hC₃ hC₂, fun p hp => ?_⟩
  obtain ⟨hpa, hab, _, _⟩ := p_div_S₀_bounds hS₀ hS₀1 hp.1 hp.2
  have ha : 0 < p / S₀ := div_pos hp.1 hS₀
  have hsplit : ds4SquareMonomial2 S₀ p =
      ds4SquareMonomial3 S₀ p + ds4SquareMonomial2Diff S₀ p := by
    rw [ds4SquareMonomial2, ds4SquareMonomial3, ds4SquareMonomial2Diff, ← mul_add]
    congr 1
    have hcont1 : ContinuousOn (ds4RadialKernel p) (Icc (p / S₀) S₀) := by
      unfold ds4RadialKernel
      exact ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun t => (t - p / t) ^ 2) (g := id)
        ((continuousOn_id.sub (ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun _ => p)
          (g := id) continuousOn_const continuousOn_id
          fun t ht => (ha.trans_le ht.1).ne')).pow 2)
        continuousOn_id fun t ht => (ha.trans_le ht.1).ne'
    have hcont2 : ContinuousOn (fun t : ℝ => t / (1 - t)) (Icc (p / S₀) S₀) :=
      ContinuousOn.div (s := Icc (p / S₀) S₀) (f := id) (g := fun t : ℝ => 1 - t)
        continuousOn_id (continuousOn_const.sub continuousOn_id)
        fun t ht => ne_of_gt (by linarith [ht.2])
    have hcont3 : ContinuousOn (fun t : ℝ => p / t / (1 - p / t)) (Icc (p / S₀) S₀) :=
      ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun t => p / t) (g := fun t => 1 - p / t)
        (ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun _ => p) (g := id)
          continuousOn_const continuousOn_id fun t ht => (ha.trans_le ht.1).ne')
        (continuousOn_const.sub (ContinuousOn.div (s := Icc (p / S₀) S₀) (f := fun _ => p)
          (g := id) continuousOn_const continuousOn_id fun t ht => (ha.trans_le ht.1).ne'))
        fun t ht => by
          have ht0 : 0 < t := ha.trans_le ht.1
          have htp : 0 < t - p := by linarith [ht.1]
          rw [show 1 - p / t = (t - p) / t by field_simp [ht0.ne']]
          exact (div_pos htp ht0).ne'
    have iA : IntegrableOn (fun t : ℝ =>
        ds4RadialKernel p t * (t / (1 - t) - p / t / (1 - p / t)) ^ 2) (Ioo (p / S₀) S₀) :=
      integrableOn_Ioo_of_cont (hcont1.mul ((hcont2.sub hcont3).pow 2))
    have iB : IntegrableOn (fun t : ℝ =>
        ds4RadialKernel p t * (4 * (p / t / (1 - p / t)) * (t / (1 - t)))) (Ioo (p / S₀) S₀) :=
      integrableOn_Ioo_of_cont (hcont1.mul ((continuousOn_const.mul hcont3).mul hcont2))
    rw [← integral_add iA iB]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
  rw [hsplit, show ds4SquareMonomial3 S₀ p + ds4SquareMonomial2Diff S₀ p -
      (A₀ + B₀ + (A₁ + B₁) * p + (A₂ + B₂) * p ^ 2 + 8 * Real.pi * p ^ 2 * Real.log p) =
      (ds4SquareMonomial3 S₀ p - (A₀ + A₁ * p + A₂ * p ^ 2 + -(24 * Real.pi) * p ^ 2 * Real.log p)) +
      (ds4SquareMonomial2Diff S₀ p - (B₀ + B₁ * p + B₂ * p ^ 2 + 32 * Real.pi * p ^ 2 * Real.log p))
      by ring]
  exact (abs_add_le _ _).trans (by
    have := add_le_add (h3 p hp) (h2 p hp)
    linarith [show C₃ * (p ^ 2 * Real.sqrt p) + C₂ * (p ^ 2 * Real.sqrt p) =
      (C₃ + C₂) * (p ^ 2 * Real.sqrt p) by ring])

end InnerSquareMonomials

def ds4TaylorPoly2 (φ : Event4 → ℝ) (y : Event4) : ℝ :=
  φ (-1, 0) + fderiv ℝ φ (-1, 0) (y - (-1, 0)) +
    (1 / 2) * secondDerivative φ (-1, 0) (y - (-1, 0)) (y - (-1, 0))

def ds4TaylorRem3 (φ : Event4 → ℝ) (y : Event4) : ℝ :=
  φ y - ds4TaylorPoly2 φ y

section InnerSquareSmooth

private def divFun {X : Type*} (f g : X → ℝ) (x : X) : ℝ := f x / g x

private theorem continuousOn_div_real {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (h0 : ∀ x ∈ s, g x ≠ 0) : ContinuousOn (divFun f g) s :=
  (hf.mul (hg.inv₀ h0)).congr fun x _ => (div_eq_mul_inv (f x) (g x)).symm

private theorem continuousOn_prod_left {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set β} {F : α → β → γ}
    (hF : ContinuousOn (fun q : α × β => F q.1 q.2) (univ ×ˢ s)) (a : α) :
    ContinuousOn (F a) s :=
  hF.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
    fun _ hb => ⟨mem_univ a, hb⟩

private theorem continuousOn_prod_right {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set β} {F : α → β → γ}
    (hF : ContinuousOn (fun q : α × β => F q.1 q.2) (univ ×ˢ s)) {b : β} (hb : b ∈ s) :
    Continuous (fun a : α => F a b) :=
  continuousOn_univ.mp <|
    hF.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      fun a _ => ⟨mem_univ a, hb⟩

private def negSphere (dir : Sphere2) : Sphere2 :=
  ⟨-(dir : Space3), by simp [norm_neg]⟩

private def projSphere (x : Space3) : Sphere2 :=
  if hx : x = 0 then
    ⟨EuclideanSpace.single 0 1, by
      rw [mem_sphere_zero_iff_norm]
      simp⟩
  else
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private theorem projSphere_smul {r : ℝ} (hr : 0 < r) (dir : Sphere2) :
    projSphere (r • (dir : Space3)) = dir := by
  have hd : ‖(dir : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp dir.property
  have hnorm : ‖r • (dir : Space3)‖ = r := by
    rw [norm_smul, hd, mul_one, Real.norm_of_nonneg hr.le]
  have hne : r • (dir : Space3) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
  apply Subtype.ext
  simp only [projSphere, dite_eq_right, hne, not_false_eq_true, hnorm, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

private theorem integral_sphere_neg {f : Sphere2 → ℝ} (hf : Continuous f) :
    ∫ dir : Sphere2, f (negSphere dir) ∂sphereMeasure =
      ∫ dir : Sphere2, f dir ∂sphereMeasure := by
  let K : Set Space3 := {x : Space3 | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Space3) 1).of_isClosed_subset hK_closed
      fun x hx => mem_closedBall_zero_iff.mpr hx.2
  have hcont_proj : Continuous (fun x : K => projSphere x.val) := by
    have hval : Continuous (fun x : K => (projSphere x.val : Space3)) := by
      have heq : (fun x : K => (projSphere x.val : Space3)) =
          fun x : K => ‖x.val‖⁻¹ • x.val := by
        funext x
        have hx0 : x.val ≠ 0 := norm_ne_zero_iff.mp (by linarith [x.property.1])
        simp only [projSphere, dite_eq_right, hx0, not_false_eq_true]
      rw [heq]
      exact (continuous_subtypeVal.norm.inv₀ fun x =>
        ne_of_gt (by linarith [x.property.1])).smul continuous_subtypeVal
    exact hval.subtype_mk _
  have hcont_K : ContinuousOn (fun x : Space3 => f (projSphere x)) K :=
    continuousOn_iff_continuous_domRestrict.mpr (hf.comp hcont_proj)
  let g : Space3 → ℝ := K.indicator (fun x => f (projSphere x))
  have hg : Integrable g :=
    (hcont_K.integrableOn_compact hK_compact).integrable_indicator hK_closed.measurableSet
  have hgn : Integrable (fun x : Space3 => g (-x)) := hg.comp_neg
  have hrad : ∀ h_dir : Sphere2 → Sphere2,
      (∀ (r : ℝ) (dir : Sphere2), 0 < r →
        g (r • (h_dir dir : Space3)) = (Icc (1 / 2 : ℝ) 1).indicator (fun _ => f (h_dir dir)) r) →
      ∀ dir : Sphere2,
        ∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • (h_dir dir : Space3)) =
          (7 / 24 : ℝ) * f (h_dir dir) := by
    intro h_dir hEq dir
    have hcongr : EqOn (fun r : ℝ => r ^ 2 * g (r • (h_dir dir : Space3)))
        ((Icc (1 / 2 : ℝ) 1).indicator (fun r => r ^ 2 * f (h_dir dir))) (Ioi (0 : ℝ)) := by
      intro r hr
      dsimp only
      rw [hEq r dir hr]
      by_cases hmem : r ∈ Icc (1 / 2 : ℝ) 1
      · simp only [indicator_of_mem hmem]
      · simp only [indicator_of_notMem hmem, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Icc]
    have hinter : Ioi (0 : ℝ) ∩ Icc (1 / 2 : ℝ) 1 = Icc (1 / 2 : ℝ) 1 :=
      inter_eq_right.mpr fun r hr => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hr.1
    rw [hinter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  have hEq_id : ∀ (r : ℝ) (dir : Sphere2), 0 < r →
      g (r • (dir : Space3)) = (Icc (1 / 2 : ℝ) 1).indicator (fun _ => f dir) r := by
    intro r dir hr
    have hd : ‖(dir : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp dir.property
    have hn : ‖r • (dir : Space3)‖ = r := by
      rw [norm_smul, hd, mul_one, Real.norm_of_nonneg hr.le]
    have hm : r • (dir : Space3) ∈ K ↔ r ∈ Icc (1 / 2 : ℝ) 1 := by
      simp only [K, mem_ofPred_eq, mem_Icc, hn]
    by_cases hmem : r ∈ Icc (1 / 2 : ℝ) 1
    · rw [show g (r • (dir : Space3)) = f (projSphere (r • (dir : Space3))) from
        indicator_of_mem (hm.mpr hmem) _, projSphere_smul hr dir, indicator_of_mem hmem]
    · rw [show g (r • (dir : Space3)) = 0 from indicator_of_notMem (fun c => hmem (hm.mp c)) _,
        indicator_of_notMem hmem]
  have h1 : ∫ x : Space3, g x = (7 / 24 : ℝ) * ∫ dir : Sphere2, f dir ∂sphereMeasure := by
    rw [integral_polar hg, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun dir => hrad id hEq_id dir)
  have h2 : ∫ x : Space3, g (-x) =
      (7 / 24 : ℝ) * ∫ dir : Sphere2, f (negSphere dir) ∂sphereMeasure := by
    rw [integral_polar hgn, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun dir => ?_)
    have hsm : ∀ r : ℝ, -(r • (dir : Space3)) = r • (negSphere dir : Space3) := fun r => by
      simp only [negSphere, smul_neg]
    simp only [hsm]
    exact hrad negSphere (fun r d hr => hEq_id r (negSphere d) hr) dir
  have h3 : ∫ x : Space3, g (-x) = ∫ x : Space3, g x := integral_neg_eq_self g volume
  linarith

private theorem integral_sphere_linear (L : Space3 →L[ℝ] ℝ) :
    ∫ dir : Sphere2, L (dir : Space3) ∂sphereMeasure = 0 := by
  have hc : Continuous (fun dir : Sphere2 => L (dir : Space3)) :=
    L.continuous.comp continuous_subtypeVal
  have h := integral_sphere_neg hc
  have hneg : (fun dir : Sphere2 => L (negSphere dir : Space3)) =
      fun dir : Sphere2 => -(L (dir : Space3)) := by
    funext dir; simp only [negSphere, map_neg]
  rw [hneg, integral_neg] at h
  linarith

private def thirdDeriv (ψ : Event4 → ℝ) (y : Event4) :
    Event4 →L[ℝ] Event4 →L[ℝ] Event4 →L[ℝ] ℝ :=
  fderiv ℝ (secondDerivative ψ) y

private theorem continuous_thirdDeriv {ψ : Event4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (thirdDeriv ψ) := by
  have h1 := (contDiff_infty_iff_fderiv.mp hψ).2
  have h2 := (contDiff_infty_iff_fderiv.mp h1).2
  exact (contDiff_infty_iff_fderiv.mp h2).2.continuous

private theorem contDiff_ds4TaylorPoly2 {φ : Event4 → ℝ} :
    ContDiff ℝ ∞ (ds4TaylorPoly2 φ) := by
  unfold ds4TaylorPoly2
  have hsub : ContDiff ℝ ∞ (fun y : Event4 => y - (-1, 0)) := contDiff_id.sub contDiff_const
  have h1 : ContDiff ℝ ∞ (fun y : Event4 => fderiv ℝ φ (-1, 0) (y - (-1, 0))) :=
    (fderiv ℝ φ (-1, 0)).contDiff.comp hsub
  have h2 : ContDiff ℝ ∞ (fun y : Event4 =>
      secondDerivative φ (-1, 0) (y - (-1, 0)) (y - (-1, 0))) :=
    ((secondDerivative φ (-1, 0)).contDiff.comp hsub).clm_apply hsub
  exact (contDiff_const.add h1).add (contDiff_const.mul h2)

private theorem contDiff_ds4TaylorRem3 {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (ds4TaylorRem3 φ) :=
  hφ.sub contDiff_ds4TaylorPoly2

private theorem ds4TaylorRem3_at_tip (φ : Event4 → ℝ) :
    ds4TaylorRem3 φ (-1, 0) = 0 := by
  simp [ds4TaylorRem3, ds4TaylorPoly2]

private theorem hasFDerivAt_ds4TaylorPoly2 {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : Event4) :
    HasFDerivAt (ds4TaylorPoly2 φ)
      (fderiv ℝ φ (-1, 0) + secondDerivative φ (-1, 0) (y - (-1, 0))) y := by
  let x₀ : Event4 := (-1, 0)
  let L : Event4 →L[ℝ] ℝ := fderiv ℝ φ x₀
  let B : Event4 →L[ℝ] Event4 →L[ℝ] ℝ := secondDerivative φ x₀
  have hsymm : ∀ u v : Event4, B u v = B v u :=
    (hφ.contDiffAt (x := x₀)).isSymmSndFDerivAt (by simp)
  have hsub : HasFDerivAt (fun z : Event4 => z - x₀) (ContinuousLinearMap.id ℝ Event4) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀
  have h1 : HasFDerivAt (fun z : Event4 => L (z - x₀)) L y := by
    have h := L.hasFDerivAt.comp y hsub
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h
  have hB : HasFDerivAt (fun z : Event4 => B (z - x₀)) B y := by
    have h := B.hasFDerivAt.comp y hsub
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h
  have hquad : HasFDerivAt (fun z : Event4 => B (z - x₀) (z - x₀))
      ((2 : ℝ) • B (y - x₀)) y := by
    have hclm := hB.clm_apply hsub
    have heq : (B (y - x₀)).comp (ContinuousLinearMap.id ℝ Event4) + B.flip (y - x₀) =
        (2 : ℝ) • B (y - x₀) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [_root_.add_apply, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.flip_apply, _root_.smul_apply, smul_eq_mul, hsymm v]
      ring
    rwa [heq] at hclm
  have htot := ((hasFDerivAt_const (𝕜 := ℝ) (φ x₀) y).add h1).add (hquad.const_mul (1 / 2 : ℝ))
  have hder : (0 : Event4 →L[ℝ] ℝ) + L + (1 / 2 : ℝ) • ((2 : ℝ) • B (y - x₀)) =
      L + B (y - x₀) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change (0 : ℝ) + L v + 1 / 2 * (2 * B (y - x₀) v) = L v + B (y - x₀) v
    ring
  rw [hder] at htot
  exact htot

private theorem fderiv_ds4TaylorRem3_at_tip {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    fderiv ℝ (ds4TaylorRem3 φ) (-1, 0) = 0 := by
  let x₀ : Event4 := (-1, 0)
  have h1 : HasFDerivAt φ (fderiv ℝ φ x₀) x₀ :=
    ((contDiff_infty_iff_fderiv.mp hφ).1 x₀).hasFDerivAt
  have h2 := hasFDerivAt_ds4TaylorPoly2 hφ x₀
  simp only [x₀, sub_self, map_zero, add_zero] at h2
  change fderiv ℝ (φ - ds4TaylorPoly2 φ) x₀ = 0
  rw [(h1.sub h2).fderiv, sub_self]

private theorem secondDerivative_ds4TaylorRem3_at_tip {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    secondDerivative (ds4TaylorRem3 φ) (-1, 0) = 0 := by
  let x₀ : Event4 := (-1, 0)
  have hfd : fderiv ℝ (ds4TaylorRem3 φ) =
      fun y : Event4 => fderiv ℝ φ y -
        (fderiv ℝ φ x₀ + secondDerivative φ x₀ (y - x₀)) := by
    funext y
    have h1 : HasFDerivAt φ (fderiv ℝ φ y) y :=
      ((contDiff_infty_iff_fderiv.mp hφ).1 y).hasFDerivAt
    change fderiv ℝ (φ - ds4TaylorPoly2 φ) y = _
    exact (h1.sub (hasFDerivAt_ds4TaylorPoly2 hφ y)).fderiv
  have h1 : HasFDerivAt (fderiv ℝ φ) (secondDerivative φ x₀) x₀ :=
    ((contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hφ).2).1 x₀).hasFDerivAt
  have hsub : HasFDerivAt (fun z : Event4 => z - x₀)
      (ContinuousLinearMap.id ℝ Event4) x₀ :=
    (hasFDerivAt_id (𝕜 := ℝ) x₀).sub_const x₀
  have h2 : HasFDerivAt
      (fun y : Event4 => fderiv ℝ φ x₀ + secondDerivative φ x₀ (y - x₀))
      (secondDerivative φ x₀) x₀ := by
    have hb : HasFDerivAt (fun y : Event4 => secondDerivative φ x₀ (y - x₀))
        (secondDerivative φ x₀) x₀ := by
      have h := (secondDerivative φ x₀).hasFDerivAt.comp x₀ hsub
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h
    exact hb.const_add (fderiv ℝ φ x₀)
  unfold secondDerivative
  rw [hfd]
  change fderiv ℝ (fderiv ℝ φ - fun y => fderiv ℝ φ x₀ + secondDerivative φ x₀ (y - x₀)) x₀ = 0
  rw [(h1.sub h2).fderiv, sub_self]

private theorem hasDerivAt_ray (y a : Event4) (u : ℝ) :
    HasDerivAt (fun t : ℝ => y + t • a) a u := by
  have h1 : HasDerivAt (fun t : ℝ => y.1 + t * a.1) a.1 u := by
    have h : HasDerivAt (fun t : ℝ => y.1 + t * a.1) (0 + 1 * a.1) u :=
      (hasDerivAt_const u y.1).add ((hasDerivAt_id u).mul_const a.1)
    simpa only [zero_add, one_mul] using h
  have h2 : HasDerivAt (fun t : ℝ => y.2 + t • a.2) a.2 u := by
    have h := ((hasDerivAt_id u).smul_const a.2).const_add y.2
    simpa only [id_eq, one_smul] using h
  exact h1.prodMk h2

private theorem hasDerivAt_ray_val {ψ : Event4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (y a : Event4) (u : ℝ) :
    HasDerivAt (fun t : ℝ => ψ (y + t • a)) (fderiv ℝ ψ (y + u • a) a) u :=
  (((contDiff_infty_iff_fderiv.mp hψ).1 (y + u • a)).hasFDerivAt).comp_hasDerivAt u
    (hasDerivAt_ray y a u)

private theorem hasDerivAt_ray_fderiv {ψ : Event4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (y a b : Event4) (u : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ ψ (y + t • a) b)
      (secondDerivative ψ (y + u • a) a b) u := by
  have hf : HasFDerivAt (fderiv ℝ ψ) (secondDerivative ψ (y + u • a)) (y + u • a) :=
    ((contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hψ).2).1 (y + u • a)).hasFDerivAt
  have hclm := hf.clm_apply (hasFDerivAt_const (𝕜 := ℝ) b (y + u • a))
  have hc := hclm.comp_hasDerivAt u (hasDerivAt_ray y a u)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] using hc

private theorem hasDerivAt_ray_snd {ψ : Event4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (y a b c : Event4) (u : ℝ) :
    HasDerivAt (fun t : ℝ => secondDerivative ψ (y + t • a) b c)
      (thirdDeriv ψ (y + u • a) a b c) u := by
  have h2 := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hψ).2).2
  have hf : HasFDerivAt (secondDerivative ψ) (thirdDeriv ψ (y + u • a)) (y + u • a) :=
    ((contDiff_infty_iff_fderiv.mp h2).1 (y + u • a)).hasFDerivAt
  have hclm1 := hf.clm_apply (hasFDerivAt_const (𝕜 := ℝ) b (y + u • a))
  have hclm2 := hclm1.clm_apply (hasFDerivAt_const (𝕜 := ℝ) c (y + u • a))
  have hc := hclm2.comp_hasDerivAt u (hasDerivAt_ray y a u)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] using hc

private def rayPoint (dir : Space3) (u v : ℝ) : Event4 :=
  (-1, 0) + u • (-1, -dir) + v • (-1, dir)

private def ds4PointQT (p : ℝ) (dir : Space3) (t : ℝ) : Event4 :=
  ds4PointST dir (p / t) t

private theorem ds4PointST_swap (dir : Sphere2) (s t : ℝ) :
    ds4PointST (dir : Space3) s t = ds4PointST (negSphere dir : Space3) t s := by
  refine Prod.ext ?_ ?_
  · simp only [ds4PointST]; ring
  · simp only [ds4PointST, negSphere, smul_neg, ← neg_smul]; congr 1; ring

private theorem norm_null_vec (dir : Sphere2) :
    ‖((-1 : ℝ), (dir : Space3))‖ = 1 ∧ ‖((-1 : ℝ), -(dir : Space3))‖ = 1 := by
  have hd : ‖(dir : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp dir.property
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_one, hd, max_self]
  · rw [Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_one, norm_neg, hd, max_self]

private theorem continuousOn_ds4PointST {a b p : ℝ} (hp0 : 0 < p) (hpa : p < a) (hb1 : b < 1) :
    ContinuousOn (fun q : Sphere2 × ℝ => ds4PointQT p (q.1 : Space3) q.2)
      (univ ×ˢ Icc a b) := by
  unfold ds4PointQT
  have ha : 0 < a := hp0.trans hpa
  have hsnd : ContinuousOn (fun q : Sphere2 × ℝ => q.2) (univ ×ˢ Icc a b) :=
    continuous_snd.continuousOn
  have hpq : ContinuousOn (fun q : Sphere2 × ℝ => p / q.2) (univ ×ˢ Icc a b) :=
    continuousOn_div_real continuousOn_const hsnd fun _ hq => (ha.trans_le hq.2.1).ne'
  have hu : ContinuousOn (fun q : Sphere2 × ℝ => p / q.2 / (1 - p / q.2)) (univ ×ˢ Icc a b) :=
    continuousOn_div_real hpq (continuousOn_const.sub hpq) fun q hq => by
      have hq0 : 0 < q.2 := ha.trans_le hq.2.1
      have hqp : 0 < q.2 - p := by linarith [hq.2.1]
      rw [show 1 - p / q.2 = (q.2 - p) / q.2 by field_simp [hq0.ne']]
      exact (div_pos hqp hq0).ne'
  have hv : ContinuousOn (fun q : Sphere2 × ℝ => q.2 / (1 - q.2)) (univ ×ˢ Icc a b) :=
    continuousOn_div_real hsnd (continuousOn_const.sub hsnd)
      fun _ hq => ne_of_gt (by linarith [hq.2.2])
  unfold ds4PointST
  exact ((continuousOn_const.add hu).add hv).neg.prodMk
    ((hv.sub hu).smul (continuous_subtypeVal.comp continuous_fst).continuousOn)

private theorem continuous_sphere_setIntegral_Ioo {a b : ℝ}
    {F : Sphere2 → ℝ → ℝ} (hF : ContinuousOn (fun q : Sphere2 × ℝ => F q.1 q.2) (univ ×ˢ Icc a b)) :
    Continuous (fun dir : Sphere2 => ∫ t in Ioo a b, F dir t) := by
  have hK : IsCompact ((univ : Set Sphere2) ×ˢ Icc a b) := isCompact_univ.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  refine continuous_of_dominated (bound := fun _ : ℝ => max C 0) ?_ ?_ ?_ ?_
  · intro dir
    have hcont : ContinuousOn (F dir) (Icc a b) := continuousOn_prod_left hF dir
    exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).aestronglyMeasurable
  · intro dir
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hC (dir, t) ⟨mem_univ dir, Ioo_subset_Icc_self ht⟩).trans (le_max_left _ _)
  · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact continuousOn_prod_right hF (Ioo_subset_Icc_self ht)

theorem ds4SquareProfile_decomp {S₀ p : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1)
    (hp0 : 0 < p) (hp : p < S₀ ^ 2 / 2) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ds4SquareProfile S₀ φ p =
      φ (-1, 0) * ds4SquareMonomial0 S₀ p +
      fderiv ℝ φ (-1, 0) (1, 0) * ds4SquareMonomial1 S₀ p +
      (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) * ds4SquareMonomial2 S₀ p +
      (1 / 6) * (∑ i : Fin 3,
        secondDerivative φ (-1, 0) (0, EuclideanSpace.single i 1)
          (0, EuclideanSpace.single i 1)) * ds4SquareMonomial3 S₀ p +
      ds4SquareProfile S₀ (ds4TaylorRem3 φ) p := by
  obtain ⟨hpa, hab, _, _⟩ := p_div_S₀_bounds hS₀ hS₀1 hp0 hp
  have ha : 0 < p / S₀ := div_pos hp0 hS₀
  let K0 : ℝ → ℝ := ds4RadialKernel p
  let f1 : ℝ → ℝ := fun t => -(p / t / (1 - p / t) + t / (1 - t))
  let f2 : ℝ → ℝ := fun t => t / (1 - t) - p / t / (1 - p / t)
  have hK0 : ContinuousOn K0 (Icc (p / S₀) S₀) := by
    unfold K0 ds4RadialKernel
    exact continuousOn_div_real
      ((continuousOn_id.sub (continuousOn_div_real continuousOn_const continuousOn_id
        fun (t : ℝ) (ht : t ∈ Icc (p / S₀) S₀) => (ha.trans_le ht.1).ne')).pow 2)
      continuousOn_id fun (t : ℝ) (ht : t ∈ Icc (p / S₀) S₀) => (ha.trans_le ht.1).ne'
  have hu_c : ContinuousOn (fun t : ℝ => p / t / (1 - p / t)) (Icc (p / S₀) S₀) :=
    continuousOn_div_real
      (continuousOn_div_real continuousOn_const continuousOn_id
        fun (t : ℝ) (ht : t ∈ Icc (p / S₀) S₀) => (ha.trans_le ht.1).ne')
      (continuousOn_const.sub (continuousOn_div_real continuousOn_const continuousOn_id
        fun (t : ℝ) (ht : t ∈ Icc (p / S₀) S₀) => (ha.trans_le ht.1).ne'))
      fun (t : ℝ) (ht : t ∈ Icc (p / S₀) S₀) => by
        have ht0 : 0 < t := ha.trans_le ht.1
        have htp : 0 < t - p := by linarith [ht.1]
        rw [show 1 - p / t = (t - p) / t by field_simp [ht0.ne']]
        exact (div_pos htp ht0).ne'
  have hv_c : ContinuousOn (fun t : ℝ => t / (1 - t)) (Icc (p / S₀) S₀) :=
    continuousOn_div_real continuousOn_id (continuousOn_const.sub continuousOn_id)
      fun (_ : ℝ) (ht : _ ∈ Icc (p / S₀) S₀) => ne_of_gt (by linarith [ht.2])
  have hf1_c : ContinuousOn f1 (Icc (p / S₀) S₀) := (hu_c.add hv_c).neg
  have hf2_c : ContinuousOn f2 (Icc (p / S₀) S₀) := hv_c.sub hu_c
  have hsymm : ∀ u v : Event4,
      secondDerivative φ (-1, 0) u v = secondDerivative φ (-1, 0) v u :=
    (hφ.contDiffAt (x := (-1, 0))).isSymmSndFDerivAt (by simp)
  have hpt : ∀ (dir : Sphere2) (t : ℝ),
      ds4RadialKernel p t * φ (ds4PointST (dir : Space3) (p / t) t) =
        (φ (-1, 0) * K0 t +
          fderiv ℝ φ (-1, 0) (1, 0) * (K0 t * f1 t) +
          fderiv ℝ φ (-1, 0) (0, (dir : Space3)) * (K0 t * f2 t) +
          (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) * (K0 t * f1 t ^ 2) +
          secondDerivative φ (-1, 0) (1, 0) (0, (dir : Space3)) * (K0 t * (f1 t * f2 t)) +
          (1 / 2) * secondDerivative φ (-1, 0) (0, (dir : Space3)) (0, (dir : Space3)) *
            (K0 t * f2 t ^ 2)) +
        ds4RadialKernel p t * ds4TaylorRem3 φ (ds4PointST (dir : Space3) (p / t) t) := by
    intro dir t
    have hz : ds4PointST (dir : Space3) (p / t) t - (-1, 0) =
        f1 t • ((1, 0) : Event4) + f2 t • ((0, (dir : Space3)) : Event4) := by
      refine Prod.ext ?_ ?_
      · simp only [ds4PointST, f1, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          mul_one, mul_zero, add_zero]; ring
      · simp only [ds4PointST, f2, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, sub_zero,
          smul_zero, zero_add]
    have hpoly : ds4TaylorPoly2 φ (ds4PointST (dir : Space3) (p / t) t) =
        φ (-1, 0) +
        f1 t * fderiv ℝ φ (-1, 0) (1, 0) +
        f2 t * fderiv ℝ φ (-1, 0) (0, (dir : Space3)) +
        (1 / 2) * f1 t ^ 2 * secondDerivative φ (-1, 0) (1, 0) (1, 0) +
        f1 t * f2 t * secondDerivative φ (-1, 0) (1, 0) (0, (dir : Space3)) +
        (1 / 2) * f2 t ^ 2 *
          secondDerivative φ (-1, 0) (0, (dir : Space3)) (0, (dir : Space3)) := by
      unfold ds4TaylorPoly2
      rw [hz]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, hsymm (0, (dir : Space3)) (1, 0)]
      ring
    have hφeq : φ (ds4PointST (dir : Space3) (p / t) t) =
        ds4TaylorPoly2 φ (ds4PointST (dir : Space3) (p / t) t) +
          ds4TaylorRem3 φ (ds4PointST (dir : Space3) (p / t) t) := by
      simp only [ds4TaylorRem3]; ring
    rw [hφeq, hpoly]; simp only [K0]; ring
  have iK0 : IntegrableOn K0 (Ioo (p / S₀) S₀) := integrableOn_Ioo_of_cont hK0
  have iK1 : IntegrableOn (fun t => K0 t * f1 t) (Ioo (p / S₀) S₀) :=
    integrableOn_Ioo_of_cont (hK0.mul hf1_c)
  have iK2 : IntegrableOn (fun t => K0 t * f2 t) (Ioo (p / S₀) S₀) :=
    integrableOn_Ioo_of_cont (hK0.mul hf2_c)
  have iK11 : IntegrableOn (fun t => K0 t * f1 t ^ 2) (Ioo (p / S₀) S₀) :=
    integrableOn_Ioo_of_cont (hK0.mul (hf1_c.pow 2))
  have iK12 : IntegrableOn (fun t => K0 t * (f1 t * f2 t)) (Ioo (p / S₀) S₀) :=
    integrableOn_Ioo_of_cont (hK0.mul (hf1_c.mul hf2_c))
  have iK22 : IntegrableOn (fun t => K0 t * f2 t ^ 2) (Ioo (p / S₀) S₀) :=
    integrableOn_Ioo_of_cont (hK0.mul (hf2_c.pow 2))
  have hcont_rem : ContinuousOn (fun q : Sphere2 × ℝ =>
      ds4RadialKernel p q.2 * ds4TaylorRem3 φ (ds4PointST (q.1 : Space3) (p / q.2) q.2))
      (univ ×ˢ Icc (p / S₀) S₀) :=
    (hK0.comp continuous_snd.continuousOn
      fun (q : Sphere2 × ℝ) (hq : q ∈ (univ : Set Sphere2) ×ˢ Icc (p / S₀) S₀) => hq.2).mul
      ((contDiff_ds4TaylorRem3 hφ).continuous.comp_continuousOn
        (continuousOn_ds4PointST hp0 hpa hS₀1))
  have hdir_eq : ∀ dir : Sphere2,
      (∫ t in Ioo (p / S₀) S₀, ds4RadialKernel p t * φ (ds4PointST (dir : Space3) (p / t) t)) =
      (φ (-1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t) +
        fderiv ℝ φ (-1, 0) (1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t) +
        fderiv ℝ φ (-1, 0) (0, (dir : Space3)) * (∫ t in Ioo (p / S₀) S₀, K0 t * f2 t) +
        (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) *
          (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t ^ 2) +
        secondDerivative φ (-1, 0) (1, 0) (0, (dir : Space3)) *
          (∫ t in Ioo (p / S₀) S₀, K0 t * (f1 t * f2 t)) +
        (1 / 2) * secondDerivative φ (-1, 0) (0, (dir : Space3)) (0, (dir : Space3)) *
          (∫ t in Ioo (p / S₀) S₀, K0 t * f2 t ^ 2)) +
      (∫ t in Ioo (p / S₀) S₀,
        ds4RadialKernel p t * ds4TaylorRem3 φ (ds4PointST (dir : Space3) (p / t) t)) := by
    intro dir
    have iR : IntegrableOn (fun t =>
        ds4RadialKernel p t * ds4TaylorRem3 φ (ds4PointST (dir : Space3) (p / t) t))
        (Ioo (p / S₀) S₀) :=
      integrableOn_Ioo_of_cont <|
        continuousOn_prod_left (F := fun (d : Sphere2) (t : ℝ) =>
          ds4RadialKernel p t * ds4TaylorRem3 φ (ds4PointST (d : Space3) (p / t) t))
          hcont_rem dir
    have a0 := iK0.const_mul (φ (-1, 0))
    have a1 := iK1.const_mul (fderiv ℝ φ (-1, 0) (1, 0))
    have a2 := iK2.const_mul (fderiv ℝ φ (-1, 0) (0, (dir : Space3)))
    have a3 := iK11.const_mul ((1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0))
    have a4 := iK12.const_mul (secondDerivative φ (-1, 0) (1, 0) (0, (dir : Space3)))
    have a5 := iK22.const_mul
      ((1 / 2) * secondDerivative φ (-1, 0) (0, (dir : Space3)) (0, (dir : Space3)))
    have a01 : IntegrableOn (fun t => φ (-1, 0) * K0 t +
        fderiv ℝ φ (-1, 0) (1, 0) * (K0 t * f1 t)) (Ioo (p / S₀) S₀) := a0.add a1
    have a012 : IntegrableOn (fun t => φ (-1, 0) * K0 t +
        fderiv ℝ φ (-1, 0) (1, 0) * (K0 t * f1 t) +
        fderiv ℝ φ (-1, 0) (0, (dir : Space3)) * (K0 t * f2 t)) (Ioo (p / S₀) S₀) := a01.add a2
    have a0123 : IntegrableOn (fun t => φ (-1, 0) * K0 t +
        fderiv ℝ φ (-1, 0) (1, 0) * (K0 t * f1 t) +
        fderiv ℝ φ (-1, 0) (0, (dir : Space3)) * (K0 t * f2 t) +
        (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) * (K0 t * f1 t ^ 2))
        (Ioo (p / S₀) S₀) := a012.add a3
    have a01234 : IntegrableOn (fun t => φ (-1, 0) * K0 t +
        fderiv ℝ φ (-1, 0) (1, 0) * (K0 t * f1 t) +
        fderiv ℝ φ (-1, 0) (0, (dir : Space3)) * (K0 t * f2 t) +
        (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) * (K0 t * f1 t ^ 2) +
        secondDerivative φ (-1, 0) (1, 0) (0, (dir : Space3)) * (K0 t * (f1 t * f2 t)))
        (Ioo (p / S₀) S₀) := a0123.add a4
    have a012345 : IntegrableOn (fun t => φ (-1, 0) * K0 t +
        fderiv ℝ φ (-1, 0) (1, 0) * (K0 t * f1 t) +
        fderiv ℝ φ (-1, 0) (0, (dir : Space3)) * (K0 t * f2 t) +
        (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) * (K0 t * f1 t ^ 2) +
        secondDerivative φ (-1, 0) (1, 0) (0, (dir : Space3)) * (K0 t * (f1 t * f2 t)) +
        (1 / 2) * secondDerivative φ (-1, 0) (0, (dir : Space3)) (0, (dir : Space3)) *
          (K0 t * f2 t ^ 2)) (Ioo (p / S₀) S₀) := a01234.add a5
    simp only [hpt dir]
    rw [integral_add a012345 iR, integral_add a01234 a5, integral_add a0123 a4,
      integral_add a012 a3, integral_add a01 a2, integral_add a0 a1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
  let L1 : Space3 →L[ℝ] ℝ := (fderiv ℝ φ (-1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ Space3)
  let L2 : Space3 →L[ℝ] ℝ :=
    (secondDerivative φ (-1, 0) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ Space3)
  let B3 : Space3 →L[ℝ] Space3 →L[ℝ] ℝ := (secondDerivative φ (-1, 0)).bilinearComp
    (ContinuousLinearMap.inr ℝ ℝ Space3) (ContinuousLinearMap.inr ℝ ℝ Space3)
  have hI0 : Integrable (fun _ : Sphere2 => φ (-1, 0) * ∫ t in Ioo (p / S₀) S₀, K0 t)
      sphereMeasure := integrable_const _
  have hI1 : Integrable (fun _ : Sphere2 =>
      fderiv ℝ φ (-1, 0) (1, 0) * ∫ t in Ioo (p / S₀) S₀, K0 t * f1 t)
      sphereMeasure := integrable_const _
  have hI2 : Integrable (fun dir : Sphere2 =>
      L1 (dir : Space3) * ∫ t in Ioo (p / S₀) S₀, K0 t * f2 t) sphereMeasure :=
    integrable_sphere_of_continuous ((L1.continuous.comp continuous_subtypeVal).mul continuous_const)
  have hI3 : Integrable (fun _ : Sphere2 =>
      (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) *
        ∫ t in Ioo (p / S₀) S₀, K0 t * f1 t ^ 2) sphereMeasure := integrable_const _
  have hI4 : Integrable (fun dir : Sphere2 =>
      L2 (dir : Space3) * ∫ t in Ioo (p / S₀) S₀, K0 t * (f1 t * f2 t)) sphereMeasure :=
    integrable_sphere_of_continuous ((L2.continuous.comp continuous_subtypeVal).mul continuous_const)
  have hI5 : Integrable (fun dir : Sphere2 =>
      (1 / 2) * B3 (dir : Space3) (dir : Space3) *
        ∫ t in Ioo (p / S₀) S₀, K0 t * f2 t ^ 2) sphereMeasure :=
    integrable_sphere_of_continuous
      ((continuous_const.mul ((B3.continuous.comp continuous_subtypeVal).clm_apply
        continuous_subtypeVal)).mul continuous_const)
  have hIR : Integrable (fun dir : Sphere2 =>
      ∫ t in Ioo (p / S₀) S₀,
        ds4RadialKernel p t * ds4TaylorRem3 φ (ds4PointST (dir : Space3) (p / t) t))
      sphereMeasure :=
    integrable_sphere_of_continuous (continuous_sphere_setIntegral_Ioo hcont_rem)
  have hsphere : ∫ dir : Sphere2,
      (∫ t in Ioo (p / S₀) S₀, ds4RadialKernel p t * φ (ds4PointST (dir : Space3) (p / t) t))
      ∂sphereMeasure =
      4 * Real.pi * φ (-1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t) +
      4 * Real.pi * fderiv ℝ φ (-1, 0) (1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t) +
      4 * Real.pi * ((1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0)) *
        (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t ^ 2) +
      (4 * Real.pi / 6) * (∑ i : Fin 3,
        secondDerivative φ (-1, 0) (0, EuclideanSpace.single i 1)
          (0, EuclideanSpace.single i 1)) * (∫ t in Ioo (p / S₀) S₀, K0 t * f2 t ^ 2) +
      ∫ dir : Sphere2, (∫ t in Ioo (p / S₀) S₀,
        ds4RadialKernel p t * ds4TaylorRem3 φ (ds4PointST (dir : Space3) (p / t) t))
        ∂sphereMeasure := by
    simp only [hdir_eq]
    have hl1 : ∀ dir : Sphere2, fderiv ℝ φ (-1, 0) (0, (dir : Space3)) = L1 (dir : Space3) :=
      fun _ => rfl
    have hl2 : ∀ dir : Sphere2,
        secondDerivative φ (-1, 0) (1, 0) (0, (dir : Space3)) = L2 (dir : Space3) := fun _ => rfl
    have hb3 : ∀ dir : Sphere2,
        secondDerivative φ (-1, 0) (0, (dir : Space3)) (0, (dir : Space3)) =
          B3 (dir : Space3) (dir : Space3) := fun _ => rfl
    simp only [hl1, hl2, hb3]
    have hI01 : Integrable (fun _ : Sphere2 =>
        φ (-1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t) +
        fderiv ℝ φ (-1, 0) (1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t))
        sphereMeasure := hI0.add hI1
    have hI012 : Integrable (fun dir : Sphere2 =>
        φ (-1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t) +
        fderiv ℝ φ (-1, 0) (1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t) +
        L1 (dir : Space3) * (∫ t in Ioo (p / S₀) S₀, K0 t * f2 t))
        sphereMeasure := hI01.add hI2
    have hI0123 : Integrable (fun dir : Sphere2 =>
        φ (-1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t) +
        fderiv ℝ φ (-1, 0) (1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t) +
        L1 (dir : Space3) * (∫ t in Ioo (p / S₀) S₀, K0 t * f2 t) +
        (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) *
          (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t ^ 2))
        sphereMeasure := hI012.add hI3
    have hI01234 : Integrable (fun dir : Sphere2 =>
        φ (-1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t) +
        fderiv ℝ φ (-1, 0) (1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t) +
        L1 (dir : Space3) * (∫ t in Ioo (p / S₀) S₀, K0 t * f2 t) +
        (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) *
          (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t ^ 2) +
        L2 (dir : Space3) * (∫ t in Ioo (p / S₀) S₀, K0 t * (f1 t * f2 t)))
        sphereMeasure := hI0123.add hI4
    have hI012345 : Integrable (fun dir : Sphere2 =>
        φ (-1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t) +
        fderiv ℝ φ (-1, 0) (1, 0) * (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t) +
        L1 (dir : Space3) * (∫ t in Ioo (p / S₀) S₀, K0 t * f2 t) +
        (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0) *
          (∫ t in Ioo (p / S₀) S₀, K0 t * f1 t ^ 2) +
        L2 (dir : Space3) * (∫ t in Ioo (p / S₀) S₀, K0 t * (f1 t * f2 t)) +
        (1 / 2) * B3 (dir : Space3) (dir : Space3) *
          (∫ t in Ioo (p / S₀) S₀, K0 t * f2 t ^ 2))
        sphereMeasure := hI01234.add hI5
    rw [integral_add hI012345 hIR, integral_add hI01234 hI5, integral_add hI0123 hI4,
      integral_add hI012 hI3, integral_add hI01 hI2, integral_add hI0 hI1,
      integral_const, integral_const, integral_const, sphereMeasure_real_univ,
      integral_mul_const, integral_sphere_linear L1, zero_mul,
      integral_mul_const, integral_sphere_linear L2, zero_mul,
      integral_mul_const, integral_const_mul, integral_sphere_quadratic B3]
    simp only [smul_eq_mul, B3, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.inr_apply]
    ring
  unfold ds4SquareProfile ds4SquareMonomial0 ds4SquareMonomial1 ds4SquareMonomial2
    ds4SquareMonomial3
  rw [hsphere]
  simp only [K0, f1, f2]
  ring

private theorem ds4SquareProfile_fold {S₀ p : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1)
    (hp0 : 0 < p) (hp : p < S₀ ^ 2 / 2) {ψ : Event4 → ℝ} (hψ : Continuous ψ) :
    ∫ dir : Sphere2, (∫ t in Ioo (p / S₀) S₀,
      ds4RadialKernel p t * ψ (ds4PointQT p (dir : Space3) t)) ∂sphereMeasure =
    2 * ∫ dir : Sphere2, (∫ t in Ioo (Real.sqrt p) S₀,
      ds4RadialKernel p t * ψ (ds4PointQT p (dir : Space3) t)) ∂sphereMeasure := by
  unfold ds4PointQT
  obtain ⟨hpa, hab, _, _⟩ := p_div_S₀_bounds hS₀ hS₀1 hp0 hp
  have ha : 0 < p / S₀ := div_pos hp0 hS₀
  have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq_lt_S₀ : Real.sqrt p < S₀ := by
    rw [Real.sqrt_lt' hS₀]; linarith
  have ha_lt_sq : p / S₀ < Real.sqrt p := by
    rw [div_lt_iff₀ hS₀]
    calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0.le).symm
      _ < Real.sqrt p * S₀ := mul_lt_mul_of_pos_left hsq_lt_S₀ hsq_pos
  have hK_c : ContinuousOn (ds4RadialKernel p) (Icc (p / S₀) S₀) := by
    unfold ds4RadialKernel
    exact continuousOn_div_real
      ((continuousOn_id.sub (continuousOn_div_real continuousOn_const continuousOn_id
        fun (t : ℝ) (ht : t ∈ Icc (p / S₀) S₀) => (ha.trans_le ht.1).ne')).pow 2)
      continuousOn_id fun (t : ℝ) (ht : t ∈ Icc (p / S₀) S₀) => (ha.trans_le ht.1).ne'
  have hcont_full : ContinuousOn (fun q : Sphere2 × ℝ =>
      ds4RadialKernel p q.2 * ψ (ds4PointST (q.1 : Space3) (p / q.2) q.2))
      (univ ×ˢ Icc (p / S₀) S₀) :=
    (hK_c.comp continuous_snd.continuousOn
      fun (q : Sphere2 × ℝ) (hq : q ∈ (univ : Set Sphere2) ×ˢ Icc (p / S₀) S₀) => hq.2).mul
      (hψ.comp_continuousOn (continuousOn_ds4PointST hp0 hpa hS₀1))
  have hcont_hi : ContinuousOn (fun q : Sphere2 × ℝ =>
      ds4RadialKernel p q.2 * ψ (ds4PointST (q.1 : Space3) (p / q.2) q.2))
      (univ ×ˢ Icc (Real.sqrt p) S₀) :=
    hcont_full.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_left ha_lt_sq.le))
  have hsplit_dir : ∀ dir : Sphere2,
      (∫ t in Ioo (p / S₀) S₀, ds4RadialKernel p t * ψ (ds4PointST (dir : Space3) (p / t) t)) =
      (∫ t in Ioo (Real.sqrt p) S₀,
        ds4RadialKernel p t * ψ (ds4PointST (negSphere dir : Space3) (p / t) t)) +
      (∫ t in Ioo (Real.sqrt p) S₀,
        ds4RadialKernel p t * ψ (ds4PointST (dir : Space3) (p / t) t)) := by
    intro dir
    let g : ℝ → ℝ := fun t => ds4RadialKernel p t * ψ (ds4PointST (dir : Space3) (p / t) t)
    have hg_c : ContinuousOn g (Icc (p / S₀) S₀) :=
      continuousOn_prod_left (F := fun (d : Sphere2) (t : ℝ) =>
        ds4RadialKernel p t * ψ (ds4PointST (d : Space3) (p / t) t))
        hcont_full dir
    have hi1 : IntervalIntegrable g volume (p / S₀) (Real.sqrt p) :=
      (hg_c.mono (Icc_subset_Icc_right hsq_lt_S₀.le)).intervalIntegrable_of_Icc ha_lt_sq.le
    have hi2 : IntervalIntegrable g volume (Real.sqrt p) S₀ :=
      (hg_c.mono (Icc_subset_Icc_left ha_lt_sq.le)).intervalIntegrable_of_Icc hsq_lt_S₀.le
    have hsplit_int : ∫ t in Ioo (p / S₀) S₀, g t =
        (∫ t in (p / S₀)..Real.sqrt p, g t) + ∫ t in Real.sqrt p..S₀, g t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hsub : ∫ t in (p / S₀)..Real.sqrt p, g t =
        ∫ u in Real.sqrt p..S₀,
          ds4RadialKernel p u * ψ (ds4PointST (negSphere dir : Space3) (p / u) u) := by
      have hf_c : ContinuousOn (fun u : ℝ => p / u) (uIcc (Real.sqrt p) S₀) := by
        rw [uIcc_of_le hsq_lt_S₀.le]
        exact continuousOn_div_real continuousOn_const continuousOn_id
          fun u hu => (hsq_pos.trans_le hu.1).ne'
      have hf_d : ∀ u ∈ Ioo (min (Real.sqrt p) S₀) (max (Real.sqrt p) S₀),
          HasDerivAt (fun x : ℝ => p / x) (-p / u ^ 2) u := by
        intro u hu
        rw [min_eq_left hsq_lt_S₀.le] at hu
        have hu0 : u ≠ 0 := (hsq_pos.trans hu.1).ne'
        have h : HasDerivAt (fun x : ℝ => p / x) ((0 * u - p * 1) / u ^ 2) u :=
          (hasDerivAt_const u p).div (hasDerivAt_id u) hu0
        convert h using 1; ring
      have hf_np : ∀ u ∈ Ioo (min (Real.sqrt p) S₀) (max (Real.sqrt p) S₀),
          -p / u ^ 2 ≤ 0 := by
        intro u hu
        rw [min_eq_left hsq_lt_S₀.le] at hu
        have hu0 : 0 < u := hsq_pos.trans hu.1
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)
      have hcv := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (g := g) hf_c hf_d hf_np
      have hp_sq : p / Real.sqrt p = Real.sqrt p := by
        field_simp [hsq_pos.ne']; exact (Real.sq_sqrt hp0.le).symm
      rw [hp_sq] at hcv
      have hneg_eq : ∫ u in Real.sqrt p..S₀, -(g (p / u) * (-p / u ^ 2)) =
          ∫ t in (p / S₀)..Real.sqrt p, g t := by
        rw [intervalIntegral.integral_neg]
        change -(∫ u in Real.sqrt p..S₀, (g ∘ fun x => p / x) u * (-p / u ^ 2)) = _
        rw [hcv, intervalIntegral.integral_symm, neg_neg]
      rw [← hneg_eq]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hsq_lt_S₀.le] at hu
      have hu0 : u ≠ 0 := (hsq_pos.trans_le hu.1).ne'
      have hpu0 : p / u ≠ 0 := (div_pos hp0 (hsq_pos.trans_le hu.1)).ne'
      have hk : -(ds4RadialKernel p (p / u) * (-p / u ^ 2)) = ds4RadialKernel p u := by
        unfold ds4RadialKernel; field_simp [hu0, hpu0, hp0.ne']; ring
      have hpp : p / (p / u) = u := by field_simp [hp0.ne', hu0]
      have hppt : ds4PointST (dir : Space3) (p / (p / u)) (p / u) =
          ds4PointST (negSphere dir : Space3) (p / u) u := by
        rw [hpp, ds4PointST_swap]
      dsimp only [g]
      rw [hppt]
      calc -(ds4RadialKernel p (p / u) *
            ψ (ds4PointST (negSphere dir : Space3) (p / u) u) * (-p / u ^ 2))
          = -(ds4RadialKernel p (p / u) * (-p / u ^ 2)) *
              ψ (ds4PointST (negSphere dir : Space3) (p / u) u) := by ring
        _ = ds4RadialKernel p u * ψ (ds4PointST (negSphere dir : Space3) (p / u) u) := by rw [hk]
    rw [hsplit_int, hsub, intervalIntegral.integral_of_le hsq_lt_S₀.le,
      intervalIntegral.integral_of_le hsq_lt_S₀.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  let F : Sphere2 → ℝ := fun dir =>
    ∫ t in Ioo (Real.sqrt p) S₀, ds4RadialKernel p t * ψ (ds4PointST (dir : Space3) (p / t) t)
  have hF_c : Continuous F := continuous_sphere_setIntegral_Ioo hcont_hi
  have hF_int : Integrable F sphereMeasure := integrable_sphere_of_continuous hF_c
  have hFn_c : Continuous (fun dir : Sphere2 => F (negSphere dir)) :=
    hF_c.comp (Continuous.subtype_mk continuous_subtypeVal.neg _)
  have hFn_int : Integrable (fun dir : Sphere2 => F (negSphere dir)) sphereMeasure :=
    integrable_sphere_of_continuous hFn_c
  simp only [hsplit_dir]
  change ∫ dir : Sphere2, (F (negSphere dir) + F dir) ∂sphereMeasure =
    2 * ∫ dir : Sphere2, F dir ∂sphereMeasure
  rw [integral_add hFn_int hF_int, integral_sphere_neg hF_c]
  ring

theorem ds4SquareProfile_taylorRem3_approx {S₀ : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1)
    {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ A₀ A₁ A₂ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |ds4SquareProfile S₀ (ds4TaylorRem3 φ) p - (A₀ + A₁ * p + A₂ * p ^ 2)| ≤
        C * (p ^ 2 * Real.sqrt p) := by
  have hp₀ : 0 < S₀ ^ 2 / 2 := by positivity
  have hp₀1 : S₀ ^ 2 / 2 < 1 := by nlinarith
  have h1S : 0 < 1 - S₀ := by linarith
  let R₃ : Event4 → ℝ := ds4TaylorRem3 φ
  have hR₃ : ContDiff ℝ ∞ R₃ := contDiff_ds4TaylorRem3 hφ
  let U₀ : ℝ := S₀ / (1 - S₀)
  let K : ℝ := (1 - S₀)⁻¹
  have hU₀_nn : 0 ≤ U₀ := by positivity
  have hK1 : 1 ≤ K := by
    rw [show K = (1 - S₀)⁻¹ from rfl, one_le_inv₀ h1S]; linarith
  have hK_pos : 0 < K := by linarith
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have hcompact : IsCompact ((univ : Set Sphere2) ×ˢ (Icc (0 : ℝ) U₀ ×ˢ Icc (0 : ℝ) U₀)) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont_d3 : Continuous (fun q : Sphere2 × ℝ × ℝ =>
      ‖thirdDeriv R₃ (rayPoint (q.1 : Space3) q.2.1 q.2.2)‖) := by
    have hray_c : Continuous (fun q : Sphere2 × ℝ × ℝ =>
        rayPoint (q.1 : Space3) q.2.1 q.2.2) := by
      unfold rayPoint
      have h1 : Continuous (fun q : Sphere2 × ℝ × ℝ => ((-1 : ℝ), -(q.1 : Space3))) :=
        continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst).neg
      have h2 : Continuous (fun q : Sphere2 × ℝ × ℝ => ((-1 : ℝ), (q.1 : Space3))) :=
        continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)
      exact (continuous_const.add ((continuous_fst.comp continuous_snd).smul h1)).add
        ((continuous_snd.comp continuous_snd).smul h2)
    exact ((continuous_thirdDeriv hR₃).comp hray_c).norm
  obtain ⟨M0, hM0⟩ := hcompact.exists_bound_of_continuousOn hcont_d3.continuousOn
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hT3 : ∀ (dir : Sphere2) (u v : ℝ), u ∈ Icc 0 U₀ → v ∈ Icc 0 U₀ →
      ∀ (w₁ w₂ w₃ : Event4), ‖w₁‖ = 1 → ‖w₂‖ = 1 → ‖w₃‖ = 1 →
        |thirdDeriv R₃ (rayPoint (dir : Space3) u v) w₁ w₂ w₃| ≤ M := by
    intro dir u v hu hv w₁ w₂ w₃ hw₁ hw₂ hw₃
    have hb : ‖thirdDeriv R₃ (rayPoint (dir : Space3) u v)‖ ≤ M := by
      have h1 := hM0 (dir, u, v) ⟨mem_univ dir, hu, hv⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    calc |thirdDeriv R₃ (rayPoint (dir : Space3) u v) w₁ w₂ w₃|
        = ‖thirdDeriv R₃ (rayPoint (dir : Space3) u v) w₁ w₂ w₃‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖thirdDeriv R₃ (rayPoint (dir : Space3) u v) w₁ w₂‖ * ‖w₃‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖thirdDeriv R₃ (rayPoint (dir : Space3) u v) w₁‖ * ‖w₂‖) * ‖w₃‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ((‖thirdDeriv R₃ (rayPoint (dir : Space3) u v)‖ * ‖w₁‖) * ‖w₂‖) * ‖w₃‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖thirdDeriv R₃ (rayPoint (dir : Space3) u v)‖ := by rw [hw₁, hw₂, hw₃]; ring
      _ ≤ M := hb
  let g₀ : Sphere2 → ℝ → ℝ := fun dir t => R₃ (rayPoint (dir : Space3) 0 (t / (1 - t)))
  let g₁ : Sphere2 → ℝ → ℝ := fun dir t =>
    fderiv ℝ R₃ (rayPoint (dir : Space3) 0 (t / (1 - t))) (-1, -(dir : Space3))
  let g₂ : Sphere2 → ℝ → ℝ := fun dir t =>
    secondDerivative R₃ (rayPoint (dir : Space3) 0 (t / (1 - t)))
      (-1, -(dir : Space3)) (-1, -(dir : Space3))
  have hv_mem : ∀ {t : ℝ}, t ∈ Ioo 0 S₀ → t / (1 - t) ∈ Icc 0 U₀ := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    refine ⟨div_nonneg ht.1.le h1t.le, ?_⟩
    rw [show U₀ = S₀ / (1 - S₀) from rfl, div_le_div_iff₀ h1t h1S]
    nlinarith [ht.2]
  have hv_le : ∀ {t : ℝ}, t ∈ Ioo 0 S₀ → t / (1 - t) ≤ K * t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    rw [show K = (1 - S₀)⁻¹ from rfl, div_eq_mul_inv, mul_comm K t]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h1S (by linarith [ht.2])) ht.1.le
  have hg₀_bd : ∀ (dir : Sphere2) {t : ℝ}, t ∈ Ioo 0 S₀ →
      |g₀ dir t| ≤ M / 6 * (K * t) ^ 3 := by
    intro dir t ht
    have hnv := norm_null_vec dir
    let b : Event4 := (-1, (dir : Space3))
    have h0 : ∀ v : ℝ, rayPoint (dir : Space3) 0 v = (-1, 0) + v • b := fun v => by
      simp only [rayPoint, zero_smul, add_zero, b]
    have ht3 := taylor3_bound hU₀_nn
      (f := fun v => R₃ ((-1, 0) + v • b))
      (f' := fun v => fderiv ℝ R₃ ((-1, 0) + v • b) b)
      (f'' := fun v => secondDerivative R₃ ((-1, 0) + v • b) b b)
      (f''' := fun v => thirdDeriv R₃ ((-1, 0) + v • b) b b b)
      (M := M)
      (fun v _ => hasDerivAt_ray_val hR₃ (-1, 0) b v)
      (fun v _ => hasDerivAt_ray_fderiv hR₃ (-1, 0) b b v)
      (fun v _ => hasDerivAt_ray_snd hR₃ (-1, 0) b b b v)
      (fun v hv => by rw [← h0 v]; exact hT3 dir 0 v ⟨le_rfl, hU₀_nn⟩ hv b b b hnv.1 hnv.1 hnv.1)
      (t / (1 - t)) (hv_mem ht)
    have hzero3 : R₃ ((-1, 0) + (0 : ℝ) • b) +
        fderiv ℝ R₃ ((-1, 0) + (0 : ℝ) • b) b * (t / (1 - t)) +
        secondDerivative R₃ ((-1, 0) + (0 : ℝ) • b) b b / 2 * (t / (1 - t)) ^ 2 = 0 := by
      simp [R₃, ds4TaylorRem3_at_tip φ, fderiv_ds4TaylorRem3_at_tip hφ,
        secondDerivative_ds4TaylorRem3_at_tip hφ]
    rw [hzero3, sub_zero] at ht3
    rw [show g₀ dir t = R₃ ((-1, 0) + (t / (1 - t)) • b) by simp only [g₀, h0]]
    exact ht3.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hv_mem ht).1 (hv_le ht) 3) (by positivity))
  have hg₁_bd : ∀ (dir : Sphere2) {t : ℝ}, t ∈ Ioo 0 S₀ →
      |g₁ dir t| ≤ M / 2 * (K * t) ^ 2 := by
    intro dir t ht
    have hnv := norm_null_vec dir
    let a : Event4 := (-1, -(dir : Space3))
    let b : Event4 := (-1, (dir : Space3))
    have h0 : ∀ v : ℝ, rayPoint (dir : Space3) 0 v = (-1, 0) + v • b := fun v => by
      simp only [rayPoint, zero_smul, add_zero, b]
    have ht2 := taylor2_bound hU₀_nn
      (f := fun v => fderiv ℝ R₃ ((-1, 0) + v • b) a)
      (f' := fun v => secondDerivative R₃ ((-1, 0) + v • b) b a)
      (f'' := fun v => thirdDeriv R₃ ((-1, 0) + v • b) b b a)
      (M := M)
      (fun v _ => hasDerivAt_ray_fderiv hR₃ (-1, 0) b a v)
      (fun v _ => hasDerivAt_ray_snd hR₃ (-1, 0) b b a v)
      (fun v hv => by rw [← h0 v]; exact hT3 dir 0 v ⟨le_rfl, hU₀_nn⟩ hv b b a hnv.1 hnv.1 hnv.2)
      (t / (1 - t)) (hv_mem ht)
    have hzero2 : fderiv ℝ R₃ ((-1, 0) + (0 : ℝ) • b) a +
        secondDerivative R₃ ((-1, 0) + (0 : ℝ) • b) b a * (t / (1 - t)) = 0 := by
      simp [R₃, fderiv_ds4TaylorRem3_at_tip hφ, secondDerivative_ds4TaylorRem3_at_tip hφ]
    rw [hzero2, sub_zero] at ht2
    rw [show g₁ dir t = fderiv ℝ R₃ ((-1, 0) + (t / (1 - t)) • b) a by simp only [g₁, h0, a]]
    exact ht2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hv_mem ht).1 (hv_le ht) 2) (by positivity))
  have hg₂_bd : ∀ (dir : Sphere2) {t : ℝ}, t ∈ Ioo 0 S₀ →
      |g₂ dir t| ≤ M * (K * t) := by
    intro dir t ht
    have hnv := norm_null_vec dir
    let a : Event4 := (-1, -(dir : Space3))
    let b : Event4 := (-1, (dir : Space3))
    have h0 : ∀ v : ℝ, rayPoint (dir : Space3) 0 v = (-1, 0) + v • b := fun v => by
      simp only [rayPoint, zero_smul, add_zero, b]
    have ht1 := taylor1_bound hU₀_nn
      (f := fun v => secondDerivative R₃ ((-1, 0) + v • b) a a)
      (f' := fun v => thirdDeriv R₃ ((-1, 0) + v • b) b a a)
      (M := M)
      (fun v _ => hasDerivAt_ray_snd hR₃ (-1, 0) b a a v)
      (fun v hv => by rw [← h0 v]; exact hT3 dir 0 v ⟨le_rfl, hU₀_nn⟩ hv b a a hnv.1 hnv.2 hnv.2)
      (t / (1 - t)) (hv_mem ht)
    have hzero1 : secondDerivative R₃ ((-1, 0) + (0 : ℝ) • b) a a = 0 := by
      simp [R₃, secondDerivative_ds4TaylorRem3_at_tip hφ]
    rw [hzero1, sub_zero] at ht1
    rw [show g₂ dir t = secondDerivative R₃ ((-1, 0) + (t / (1 - t)) • b) a a by
      simp only [g₂, h0, a]]
    exact ht1.trans (mul_le_mul_of_nonneg_left (hv_le ht) hM_nn)
  let P₀ : Sphere2 → ℝ → ℝ := fun dir t => t * g₀ dir t
  let P₁ : Sphere2 → ℝ → ℝ := fun dir t => -(2 / t) * g₀ dir t + g₁ dir t
  let P₂ : Sphere2 → ℝ → ℝ := fun dir t =>
    (1 / t ^ 3) * g₀ dir t + (1 / t - 2 / t ^ 2) * g₁ dir t + (1 / (2 * t)) * g₂ dir t
  have hP₀_bd : ∀ (dir : Sphere2) {t : ℝ}, t ∈ Ioo 0 S₀ → |P₀ dir t| ≤ M * K ^ 3 * t ^ 4 := by
    intro dir t ht
    have ht0 : 0 < t := ht.1
    rw [show P₀ dir t = t * g₀ dir t from rfl, abs_mul, abs_of_pos ht0]
    calc t * |g₀ dir t| ≤ t * (M / 6 * (K * t) ^ 3) :=
          mul_le_mul_of_nonneg_left (hg₀_bd dir ht) ht0.le
      _ ≤ M * K ^ 3 * t ^ 4 := by
          have : 0 ≤ M * K ^ 3 * t ^ 4 := by positivity
          linarith [show t * (M / 6 * (K * t) ^ 3) = (1 / 6) * (M * K ^ 3 * t ^ 4) by ring]
  have hP₁_bd : ∀ (dir : Sphere2) {t : ℝ}, t ∈ Ioo 0 S₀ → |P₁ dir t| ≤ M * K ^ 3 * t ^ 2 := by
    intro dir t ht
    have ht0 : 0 < t := ht.1
    have htri := abs_add_le (-(2 / t) * g₀ dir t) (g₁ dir t)
    have h1 : |-(2 / t) * g₀ dir t| ≤ M / 3 * K ^ 3 * t ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) ht0)]
      calc 2 / t * |g₀ dir t| ≤ 2 / t * (M / 6 * (K * t) ^ 3) :=
            mul_le_mul_of_nonneg_left (hg₀_bd dir ht) (by positivity)
        _ = M / 3 * K ^ 3 * t ^ 2 := by field_simp [ht0.ne']; ring
    have h2 : |g₁ dir t| ≤ M / 2 * K ^ 3 * t ^ 2 := by
      calc |g₁ dir t| ≤ M / 2 * (K * t) ^ 2 := hg₁_bd dir ht
        _ = M / 2 * K ^ 2 * t ^ 2 := by ring
        _ ≤ M / 2 * K ^ 3 * t ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK3 (by positivity)) (sq_nonneg t)
    have hnn : 0 ≤ M * K ^ 3 * t ^ 2 := by positivity
    linarith [show M / 3 * K ^ 3 * t ^ 2 + M / 2 * K ^ 3 * t ^ 2 =
      (5 / 6) * (M * K ^ 3 * t ^ 2) by ring]
  have hP₂_bd : ∀ (dir : Sphere2) {t : ℝ}, t ∈ Ioo 0 S₀ → |P₂ dir t| ≤ 3 * M * K ^ 3 := by
    intro dir t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2.trans hS₀1
    have htri1 := abs_add_le ((1 / t ^ 3) * g₀ dir t + (1 / t - 2 / t ^ 2) * g₁ dir t)
      ((1 / (2 * t)) * g₂ dir t)
    have htri2 := abs_add_le ((1 / t ^ 3) * g₀ dir t) ((1 / t - 2 / t ^ 2) * g₁ dir t)
    have h1 : |(1 / t ^ 3) * g₀ dir t| ≤ M / 6 * K ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / t ^ 3)]
      calc 1 / t ^ 3 * |g₀ dir t| ≤ 1 / t ^ 3 * (M / 6 * (K * t) ^ 3) :=
            mul_le_mul_of_nonneg_left (hg₀_bd dir ht) (by positivity)
        _ = M / 6 * K ^ 3 := by field_simp [ht0.ne']
    have h2 : |(1 / t - 2 / t ^ 2) * g₁ dir t| ≤ 3 / 2 * M * K ^ 3 := by
      rw [abs_mul]
      have hsub : |1 / t - 2 / t ^ 2| ≤ 3 / t ^ 2 := by
        have ts := abs_sub (1 / t) (2 / t ^ 2)
        rw [abs_of_pos (by positivity : 0 < 1 / t),
          abs_of_pos (by positivity : 0 < 2 / t ^ 2)] at ts
        have hlt : 1 / t ≤ 1 / t ^ 2 := by
          rw [div_le_div_iff₀ ht0 (pow_pos ht0 2)]; nlinarith
        linarith [show 1 / t ^ 2 + 2 / t ^ 2 = 3 / t ^ 2 by ring]
      calc |1 / t - 2 / t ^ 2| * |g₁ dir t|
          ≤ (3 / t ^ 2) * (M / 2 * (K * t) ^ 2) :=
            mul_le_mul hsub (hg₁_bd dir ht) (abs_nonneg _) (by positivity)
        _ = 3 / 2 * M * K ^ 2 := by field_simp [ht0.ne']
        _ ≤ 3 / 2 * M * K ^ 3 := mul_le_mul_of_nonneg_left hK3 (by positivity)
    have h3 : |(1 / (2 * t)) * g₂ dir t| ≤ M / 2 * K ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * t))]
      calc 1 / (2 * t) * |g₂ dir t| ≤ 1 / (2 * t) * (M * (K * t)) :=
            mul_le_mul_of_nonneg_left (hg₂_bd dir ht) (by positivity)
        _ = M / 2 * K := by field_simp [ht0.ne']
        _ ≤ M / 2 * K ^ 3 := mul_le_mul_of_nonneg_left (hK2.trans hK3) (by positivity)
    have hnn : 0 ≤ M * K ^ 3 := by positivity
    linarith [show M / 6 * K ^ 3 + 3 / 2 * M * K ^ 3 + M / 2 * K ^ 3 =
      (13 / 6) * (M * K ^ 3) by ring]
  have hcont_g : ContinuousOn (fun q : Sphere2 × ℝ => g₀ q.1 q.2) (univ ×ˢ Ioo 0 S₀) ∧
      ContinuousOn (fun q : Sphere2 × ℝ => g₁ q.1 q.2) (univ ×ˢ Ioo 0 S₀) ∧
      ContinuousOn (fun q : Sphere2 × ℝ => g₂ q.1 q.2) (univ ×ˢ Ioo 0 S₀) := by
    have hv_c : ContinuousOn (fun q : Sphere2 × ℝ => q.2 / (1 - q.2)) (univ ×ˢ Ioo 0 S₀) :=
      continuousOn_div_real continuous_snd.continuousOn
        (continuousOn_const.sub continuous_snd.continuousOn)
        fun _ hq => ne_of_gt (by linarith [hq.2.2])
    have hpt_c : ContinuousOn (fun q : Sphere2 × ℝ =>
        rayPoint (q.1 : Space3) 0 (q.2 / (1 - q.2))) (univ ×ˢ Ioo 0 S₀) := by
      have hray0 : (fun q : Sphere2 × ℝ => rayPoint (q.1 : Space3) 0 (q.2 / (1 - q.2))) =
          fun q : Sphere2 × ℝ => (-1 - q.2 / (1 - q.2), (q.2 / (1 - q.2)) • (q.1 : Space3)) := by
        funext q
        refine Prod.ext ?_ ?_
        · simp only [rayPoint, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [rayPoint, Prod.snd_add, Prod.smul_snd, zero_smul, add_zero, zero_add]
      rw [hray0]
      exact (continuousOn_const.sub hv_c).prodMk
        (hv_c.smul (continuous_subtypeVal.comp continuous_fst).continuousOn)
    have ha_c : ContinuousOn (fun q : Sphere2 × ℝ => ((-1 : ℝ), -(q.1 : Space3)))
        (univ ×ˢ Ioo 0 S₀) :=
      continuousOn_const.prodMk (continuous_subtypeVal.comp continuous_fst).neg.continuousOn
    refine ⟨hR₃.continuous.comp_continuousOn hpt_c, ?_, ?_⟩
    · exact ((contDiff_infty_iff_fderiv.mp hR₃).2.continuous.comp_continuousOn hpt_c).clm_apply ha_c
    · exact (((contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hR₃).2).2.continuous
        |>.comp_continuousOn hpt_c).clm_apply ha_c).clm_apply ha_c
  have hP_int_all : ∀ dir : Sphere2,
      IntegrableOn (P₀ dir) (Ioo 0 S₀) ∧
      IntegrableOn (P₁ dir) (Ioo 0 S₀) ∧
      IntegrableOn (P₂ dir) (Ioo 0 S₀) := by
    intro dir
    have hg0d : ContinuousOn (g₀ dir) (Ioo 0 S₀) := continuousOn_prod_left hcont_g.1 dir
    have hg1d : ContinuousOn (g₁ dir) (Ioo 0 S₀) := continuousOn_prod_left hcont_g.2.1 dir
    have hg2d : ContinuousOn (g₂ dir) (Ioo 0 S₀) := continuousOn_prod_left hcont_g.2.2 dir
    have h0c : ContinuousOn (P₀ dir) (Ioo 0 S₀) := continuousOn_id.mul hg0d
    have h1c : ContinuousOn (P₁ dir) (Ioo 0 S₀) :=
      ((continuousOn_div_real continuousOn_const continuousOn_id
        fun (t : ℝ) (ht : t ∈ Ioo 0 S₀) => ht.1.ne').neg.mul hg0d).add hg1d
    have h2c : ContinuousOn (P₂ dir) (Ioo 0 S₀) :=
      (((continuousOn_div_real continuousOn_const (continuousOn_id.pow 3)
        fun (t : ℝ) (ht : t ∈ Ioo 0 S₀) => pow_ne_zero 3 ht.1.ne').mul hg0d).add
      (((continuousOn_div_real continuousOn_const continuousOn_id
          fun (t : ℝ) (ht : t ∈ Ioo 0 S₀) => ht.1.ne').sub
        (continuousOn_div_real continuousOn_const (continuousOn_id.pow 2)
          fun (t : ℝ) (ht : t ∈ Ioo 0 S₀) => pow_ne_zero 2 ht.1.ne')).mul hg1d)).add
      ((continuousOn_div_real continuousOn_const (continuousOn_const.mul continuousOn_id)
        fun (t : ℝ) (ht : t ∈ Ioo 0 S₀) => mul_ne_zero two_ne_zero ht.1.ne').mul hg2d)
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) S₀)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    refine ⟨Integrable.of_bound (h0c.aestronglyMeasurable measurableSet_Ioo) (M * K ^ 3) ?_,
      Integrable.of_bound (h1c.aestronglyMeasurable measurableSet_Ioo) (M * K ^ 3) ?_,
      Integrable.of_bound (h2c.aestronglyMeasurable measurableSet_Ioo) (3 * M * K ^ 3) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      have ht4 : t ^ 4 ≤ 1 := by
        have ht1 : t ≤ 1 := (ht.2.trans hS₀1).le
        have h2 : t ^ 2 ≤ 1 := by nlinarith [ht.1]
        nlinarith [sq_nonneg t, show t ^ 4 = (t ^ 2) ^ 2 by ring]
      exact (hP₀_bd dir ht).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ M * K ^ 3))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2.trans hS₀1]
      exact (hP₁_bd dir ht).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ M * K ^ 3))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]; exact hP₂_bd dir ht
  have hI_cont : Continuous (fun dir : Sphere2 => ∫ t in Ioo 0 S₀, P₀ dir t) ∧
      Continuous (fun dir : Sphere2 => ∫ t in Ioo 0 S₀, P₁ dir t) ∧
      Continuous (fun dir : Sphere2 => ∫ t in Ioo 0 S₀, P₂ dir t) := by
    refine ⟨continuous_of_dominated (bound := fun _ : ℝ => M * K ^ 3)
        (fun dir => (hP_int_all dir).1.aestronglyMeasurable) (fun dir => ?_)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_,
      continuous_of_dominated (bound := fun _ : ℝ => M * K ^ 3)
        (fun dir => (hP_int_all dir).2.1.aestronglyMeasurable) (fun dir => ?_)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_,
      continuous_of_dominated (bound := fun _ : ℝ => 3 * M * K ^ 3)
        (fun dir => (hP_int_all dir).2.2.aestronglyMeasurable) (fun dir => ?_)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      have ht4 : t ^ 4 ≤ 1 := by
        have h2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2.trans hS₀1]
        nlinarith [sq_nonneg t, show t ^ 4 = (t ^ 2) ^ 2 by ring]
      exact (hP₀_bd dir ht).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ M * K ^ 3))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact continuous_const.mul (continuousOn_prod_right hcont_g.1 ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2.trans hS₀1]
      exact (hP₁_bd dir ht).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ M * K ^ 3))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (continuous_const.mul (continuousOn_prod_right hcont_g.1 ht)).add
        (continuousOn_prod_right hcont_g.2.1 ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]; exact hP₂_bd dir ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ((continuous_const.mul (continuousOn_prod_right hcont_g.1 ht)).add
        (continuous_const.mul (continuousOn_prod_right hcont_g.2.1 ht))).add
        (continuous_const.mul (continuousOn_prod_right hcont_g.2.2 ht))
  let c₀ : ℝ := 2 * ∫ dir : Sphere2, (∫ t in Ioo 0 S₀, P₀ dir t) ∂sphereMeasure
  let c₁ : ℝ := 2 * ∫ dir : Sphere2, (∫ t in Ioo 0 S₀, P₁ dir t) ∂sphereMeasure
  let c₂ : ℝ := 2 * ∫ dir : Sphere2, (∫ t in Ioo 0 S₀, P₂ dir t) ∂sphereMeasure
  let u₀ : ℝ := c₀ / (4 * Real.pi)
  let u₁ : ℝ := c₁ / (4 * Real.pi)
  let u₂ : ℝ := c₂ / (4 * Real.pi)
  have hinner : ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |(∫ dir : Sphere2, (∫ t in Ioo (p / S₀) S₀,
          ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) ∂sphereMeasure) /
        (4 * Real.pi) - (u₀ + u₁ * p + u₂ * p ^ 2 + ((0 : ℝ) * p + 0 * p ^ 2) * Real.log p)| ≤
        (30 * M * K ^ 3) * (p ^ 2 * Real.sqrt p) := by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
    have hsq_lt_S₀ : Real.sqrt p < S₀ := by rw [Real.sqrt_lt' hS₀]; linarith [hp.2]
    have hpt_err : ∀ (dir : Sphere2) {t : ℝ}, t ∈ Ioo (Real.sqrt p) S₀ →
        |ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t) -
          (P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t)| ≤
          10 * M * K ^ 3 * (p ^ 3 / t ^ 2) := by
      intro dir t ht
      have ht0 : 0 < t := hsq_pos.trans ht.1
      have ht1 : t < 1 := ht.2.trans hS₀1
      have ht_mem : t ∈ Ioo 0 S₀ := ⟨ht0, ht.2⟩
      have hpt_lt_t : p / t < t := by
        rw [div_lt_iff₀ ht0]
        calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0.le).symm
          _ < t * t := mul_lt_mul ht.1 ht.1.le hsq_pos ht0.le
      have hpt_lt_S₀ : p / t < S₀ := hpt_lt_t.trans ht.2
      have hpt_pos : 0 < p / t := div_pos hp0 ht0
      have hpt_sq : p / t ^ 2 < 1 := by
        rw [div_lt_one (pow_pos ht0 2)]
        calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0.le).symm
          _ < t * t := mul_lt_mul ht.1 ht.1.le hsq_pos ht0.le
          _ = t ^ 2 := by ring
      have hpt_lt1 : p / t < 1 := hpt_lt_S₀.trans hS₀1
      have h1pt : 1 - S₀ < 1 - p / t := by linarith
      have h1pt0 : 0 < 1 - p / t := h1S.trans h1pt
      let u : ℝ := p / t / (1 - p / t)
      let v : ℝ := t / (1 - t)
      have hu_mem : u ∈ Icc 0 U₀ := hv_mem ⟨hpt_pos, hpt_lt_S₀⟩
      have hv_m : v ∈ Icc 0 U₀ := hv_mem ht_mem
      have hu_le : u ≤ K * (p / t) := hv_le ⟨hpt_pos, hpt_lt_S₀⟩
      have hinv1pt : (1 - p / t)⁻¹ ≤ K := inv_anti₀ h1S h1pt.le
      have hKpt_nn : 0 ≤ ds4RadialKernel p t := by
        unfold ds4RadialKernel; positivity
      have hKpt_le : ds4RadialKernel p t ≤ t := by
        unfold ds4RadialKernel
        rw [div_le_iff₀ ht0]
        have h1 : t - p / t ≤ t := by linarith
        have h2 : 0 ≤ t - p / t := by linarith
        nlinarith
      have hnv := norm_null_vec dir
      let a : Event4 := (-1, -(dir : Space3))
      let yv : Event4 := rayPoint (dir : Space3) 0 v
      have hray_u : ∀ x : ℝ, rayPoint (dir : Space3) x v = yv + x • a := fun x => by
        simp only [rayPoint, yv, a, zero_smul, add_zero]; abel
      have ht3_u := taylor3_bound hU₀_nn
        (f := fun x => R₃ (yv + x • a))
        (f' := fun x => fderiv ℝ R₃ (yv + x • a) a)
        (f'' := fun x => secondDerivative R₃ (yv + x • a) a a)
        (f''' := fun x => thirdDeriv R₃ (yv + x • a) a a a)
        (M := M)
        (fun x _ => hasDerivAt_ray_val hR₃ yv a x)
        (fun x _ => hasDerivAt_ray_fderiv hR₃ yv a a x)
        (fun x _ => hasDerivAt_ray_snd hR₃ yv a a a x)
        (fun x hx => by rw [← hray_u x]; exact hT3 dir x v hx hv_m a a a hnv.2 hnv.2 hnv.2)
        u hu_mem
      have hR3_eq : R₃ (ds4PointST (dir : Space3) (p / t) t) = R₃ (yv + u • a) := by
        rw [← hray_u u]
        congr 1
        refine Prod.ext ?_ ?_
        · simp only [ds4PointST, rayPoint, Prod.fst_add, Prod.smul_fst, smul_eq_mul, u, v]; ring
        · simp only [ds4PointST, rayPoint, Prod.snd_add, Prod.smul_snd, zero_add, smul_neg,
            sub_smul, u, v]
          abel
      have h0_u : R₃ (yv + (0 : ℝ) • a) = g₀ dir t := by simp only [zero_smul, add_zero, yv, g₀, v]
      have h1_u : fderiv ℝ R₃ (yv + (0 : ℝ) • a) a = g₁ dir t := by
        simp only [zero_smul, add_zero, yv, g₁, v, a]
      have h2_u : secondDerivative R₃ (yv + (0 : ℝ) • a) a a = g₂ dir t := by
        simp only [zero_smul, add_zero, yv, g₂, v, a]
      rw [← hR3_eq, h0_u, h1_u, h2_u] at ht3_u
      have hdecomp : ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t) -
          (P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t) =
          ds4RadialKernel p t * (R₃ (ds4PointST (dir : Space3) (p / t) t) -
            (g₀ dir t + g₁ dir t * u + g₂ dir t / 2 * u ^ 2)) +
          g₁ dir t * ((-(2 * p ^ 3 / t ^ 3) + p ^ 3 / t ^ 4 + p ^ 4 / t ^ 5) +
            ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹) +
          (g₂ dir t / 2) * ((-(2 * p ^ 3 / t ^ 3) + p ^ 4 / t ^ 5) +
            ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2) := by
        have htp : t - p ≠ 0 := ne_of_gt (by
          have : p < t * t := by
            calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0.le).symm
              _ < t * t := mul_lt_mul ht.1 ht.1.le hsq_pos ht0.le
          nlinarith [ht1])
        have h1pt_eq : 1 - p / t = (t - p) / t := by field_simp [ht0.ne']
        simp only [P₀, P₁, P₂, ds4RadialKernel, u, h1pt_eq]
        field_simp [ht0.ne', htp]
        ring
      rw [hdecomp]
      have he1 : |ds4RadialKernel p t * (R₃ (ds4PointST (dir : Space3) (p / t) t) -
          (g₀ dir t + g₁ dir t * u + g₂ dir t / 2 * u ^ 2))| ≤
          M / 6 * K ^ 3 * (p ^ 3 / t ^ 2) := by
        rw [abs_mul, abs_of_nonneg hKpt_nn]
        calc ds4RadialKernel p t * |R₃ (ds4PointST (dir : Space3) (p / t) t) -
              (g₀ dir t + g₁ dir t * u + g₂ dir t / 2 * u ^ 2)|
            ≤ t * (M / 6 * u ^ 3) := mul_le_mul hKpt_le ht3_u (abs_nonneg _) ht0.le
          _ ≤ t * (M / 6 * (K * (p / t)) ^ 3) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_mem.1 hu_le 3) (by positivity))
                ht0.le
          _ = M / 6 * K ^ 3 * (p ^ 3 / t ^ 2) := by field_simp [ht0.ne']
      have he2 : |g₁ dir t * ((-(2 * p ^ 3 / t ^ 3) + p ^ 3 / t ^ 4 + p ^ 4 / t ^ 5) +
          ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹)| ≤
          (5 / 2) * M * K ^ 3 * (p ^ 3 / t ^ 2) := by
        rw [abs_mul]
        have hf : |(-(2 * p ^ 3 / t ^ 3) + p ^ 3 / t ^ 4 + p ^ 4 / t ^ 5) +
            ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹| ≤
            (4 + K) * (p ^ 3 / t ^ 4) := by
          have s1 := abs_add_le (-(2 * p ^ 3 / t ^ 3) + p ^ 3 / t ^ 4 + p ^ 4 / t ^ 5)
            (ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹)
          have s2 := abs_add_le (-(2 * p ^ 3 / t ^ 3) + p ^ 3 / t ^ 4) (p ^ 4 / t ^ 5)
          have s3 := abs_add_le (-(2 * p ^ 3 / t ^ 3)) (p ^ 3 / t ^ 4)
          rw [abs_neg, abs_of_pos (by positivity : 0 < 2 * p ^ 3 / t ^ 3),
            abs_of_pos (by positivity : 0 < p ^ 3 / t ^ 4)] at s3
          rw [abs_of_pos (by positivity : 0 < p ^ 4 / t ^ 5)] at s2
          rw [abs_of_nonneg (by positivity :
            0 ≤ ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹)] at s1
          have b1 : 2 * p ^ 3 / t ^ 3 ≤ 2 * (p ^ 3 / t ^ 4) := by
            have : t ≤ 1 := ht1.le
            have : 2 * p ^ 3 / t ^ 3 = t * (2 * (p ^ 3 / t ^ 4)) := by field_simp [ht0.ne']
            rw [this]; simpa only [one_mul] using
              mul_le_mul_of_nonneg_right ht1.le (by positivity : 0 ≤ 2 * (p ^ 3 / t ^ 4))
          have b2 : p ^ 4 / t ^ 5 ≤ p ^ 3 / t ^ 4 := by
            have : p ^ 4 / t ^ 5 = (p / t) * (p ^ 3 / t ^ 4) := by field_simp [ht0.ne']
            rw [this]; simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hpt_lt1.le (by positivity : 0 ≤ p ^ 3 / t ^ 4)
          have b3 : ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹ ≤ K * (p ^ 3 / t ^ 4) := by
            calc ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹
                ≤ (t * (p / t) ^ 3) * K :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hKpt_le (by positivity))
                    hinv1pt (by positivity) (by positivity)
              _ = t ^ 2 * (K * (p ^ 3 / t ^ 4)) := by field_simp [ht0.ne']
              _ ≤ 1 * (K * (p ^ 3 / t ^ 4)) :=
                  mul_le_mul_of_nonneg_right (by nlinarith : t ^ 2 ≤ 1) (by positivity)
              _ = K * (p ^ 3 / t ^ 4) := one_mul _
          linarith
        calc |g₁ dir t| * |(-(2 * p ^ 3 / t ^ 3) + p ^ 3 / t ^ 4 + p ^ 4 / t ^ 5) +
              ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹|
            ≤ (M / 2 * (K * t) ^ 2) * ((4 + K) * (p ^ 3 / t ^ 4)) :=
              mul_le_mul (hg₁_bd dir ht_mem) hf (abs_nonneg _) (by positivity)
          _ = M / 2 * (4 * K ^ 2 + K ^ 3) * (p ^ 3 / t ^ 2) := by field_simp [ht0.ne']
          _ ≤ (5 / 2) * M * K ^ 3 * (p ^ 3 / t ^ 2) := by
              have h45 : 4 * K ^ 2 + K ^ 3 ≤ 5 * K ^ 3 := by linarith
              have := mul_le_mul_of_nonneg_left h45 (by positivity : 0 ≤ M / 2)
              have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ p ^ 3 / t ^ 2)
              linarith [show M / 2 * (5 * K ^ 3) * (p ^ 3 / t ^ 2) =
                (5 / 2) * M * K ^ 3 * (p ^ 3 / t ^ 2) by ring]
      have he3 : |(g₂ dir t / 2) * ((-(2 * p ^ 3 / t ^ 3) + p ^ 4 / t ^ 5) +
          ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2)| ≤
          (5 / 2) * M * K ^ 3 * (p ^ 3 / t ^ 2) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hf : |(-(2 * p ^ 3 / t ^ 3) + p ^ 4 / t ^ 5) +
            ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2| ≤
            (3 + 2 * K ^ 2) * (p ^ 3 / t ^ 3) := by
          have s1 := abs_add_le (-(2 * p ^ 3 / t ^ 3) + p ^ 4 / t ^ 5)
            (ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2)
          have s2 := abs_add_le (-(2 * p ^ 3 / t ^ 3)) (p ^ 4 / t ^ 5)
          rw [abs_neg, abs_of_pos (by positivity : 0 < 2 * p ^ 3 / t ^ 3),
            abs_of_pos (by positivity : 0 < p ^ 4 / t ^ 5)] at s2
          have h2pt : 0 ≤ 2 - p / t := by linarith
          rw [abs_of_nonneg (by positivity :
            0 ≤ ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2)] at s1
          have b1 : p ^ 4 / t ^ 5 ≤ p ^ 3 / t ^ 3 := by
            have : p ^ 4 / t ^ 5 = (p / t ^ 2) * (p ^ 3 / t ^ 3) := by field_simp [ht0.ne']
            rw [this]; simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hpt_sq.le (by positivity : 0 ≤ p ^ 3 / t ^ 3)
          have b2 : ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2 ≤
              2 * K ^ 2 * (p ^ 3 / t ^ 3) := by
            have h2le : 2 - p / t ≤ 2 := by linarith
            have hk2 : (1 - p / t)⁻¹ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hinv1pt 2
            calc ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2
                ≤ (t * (p / t) ^ 3 * 2) * K ^ 2 :=
                  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hKpt_le (by positivity))
                    h2le h2pt (by positivity)) hk2 (by positivity) (by positivity)
              _ = t * (2 * K ^ 2 * (p ^ 3 / t ^ 3)) := by field_simp [ht0.ne']
              _ ≤ 1 * (2 * K ^ 2 * (p ^ 3 / t ^ 3)) :=
                  mul_le_mul_of_nonneg_right ht1.le (by positivity)
              _ = 2 * K ^ 2 * (p ^ 3 / t ^ 3) := one_mul _
          linarith [show 2 * p ^ 3 / t ^ 3 + p ^ 3 / t ^ 3 + 2 * K ^ 2 * (p ^ 3 / t ^ 3) =
            (3 + 2 * K ^ 2) * (p ^ 3 / t ^ 3) by ring]
        calc |g₂ dir t| / 2 * |(-(2 * p ^ 3 / t ^ 3) + p ^ 4 / t ^ 5) +
              ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2|
            ≤ (M * (K * t) / 2) * ((3 + 2 * K ^ 2) * (p ^ 3 / t ^ 3)) :=
              mul_le_mul (div_le_div_of_nonneg_right (hg₂_bd dir ht_mem) (by norm_num))
                hf (abs_nonneg _) (by positivity)
          _ = M / 2 * (3 * K + 2 * K ^ 3) * (p ^ 3 / t ^ 2) := by field_simp [ht0.ne']
          _ ≤ (5 / 2) * M * K ^ 3 * (p ^ 3 / t ^ 2) := by
              have h35 : 3 * K + 2 * K ^ 3 ≤ 5 * K ^ 3 := by linarith [hK2.trans hK3]
              have := mul_le_mul_of_nonneg_left h35 (by positivity : 0 ≤ M / 2)
              have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ p ^ 3 / t ^ 2)
              linarith [show M / 2 * (5 * K ^ 3) * (p ^ 3 / t ^ 2) =
                (5 / 2) * M * K ^ 3 * (p ^ 3 / t ^ 2) by ring]
      have s1 := abs_add_le
        (ds4RadialKernel p t * (R₃ (ds4PointST (dir : Space3) (p / t) t) -
          (g₀ dir t + g₁ dir t * u + g₂ dir t / 2 * u ^ 2)) +
          g₁ dir t * ((-(2 * p ^ 3 / t ^ 3) + p ^ 3 / t ^ 4 + p ^ 4 / t ^ 5) +
            ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹))
        ((g₂ dir t / 2) * ((-(2 * p ^ 3 / t ^ 3) + p ^ 4 / t ^ 5) +
          ds4RadialKernel p t * (p / t) ^ 3 * (2 - p / t) * (1 - p / t)⁻¹ ^ 2))
      have s2 := abs_add_le
        (ds4RadialKernel p t * (R₃ (ds4PointST (dir : Space3) (p / t) t) -
          (g₀ dir t + g₁ dir t * u + g₂ dir t / 2 * u ^ 2)))
        (g₁ dir t * ((-(2 * p ^ 3 / t ^ 3) + p ^ 3 / t ^ 4 + p ^ 4 / t ^ 5) +
          ds4RadialKernel p t * (p / t) ^ 3 * (1 - p / t)⁻¹))
      have hnn : 0 ≤ M * K ^ 3 * (p ^ 3 / t ^ 2) := by positivity
      linarith [show M / 6 * K ^ 3 * (p ^ 3 / t ^ 2) + (5 / 2) * M * K ^ 3 * (p ^ 3 / t ^ 2) +
        (5 / 2) * M * K ^ 3 * (p ^ 3 / t ^ 2) = (31 / 6) * (M * K ^ 3 * (p ^ 3 / t ^ 2)) by ring]
    have hdir_bd : ∀ dir : Sphere2,
        |(∫ t in Ioo (Real.sqrt p) S₀,
            ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) -
          ((∫ t in Ioo 0 S₀, P₀ dir t) + p * (∫ t in Ioo 0 S₀, P₁ dir t) +
            p ^ 2 * (∫ t in Ioo 0 S₀, P₂ dir t))| ≤
          15 * M * K ^ 3 * (p ^ 2 * Real.sqrt p) := by
      intro dir
      have hsplit_P : ∀ (P : ℝ → ℝ), IntegrableOn P (Ioo 0 S₀) →
          ∫ t in Ioo (Real.sqrt p) S₀, P t =
            (∫ t in Ioo 0 S₀, P t) - ∫ t in Ioo 0 (Real.sqrt p), P t := by
        intro P hP
        have hun : Ioo (0 : ℝ) S₀ = Ioo 0 (Real.sqrt p) ∪ Ico (Real.sqrt p) S₀ := by
          ext t; simp only [mem_Ioo, mem_union, mem_Ico]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hlt : t < Real.sqrt p
            · exact Or.inl ⟨h1, hlt⟩
            · exact Or.inr ⟨not_lt.mp hlt, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hsq_lt_S₀⟩
            · exact ⟨hsq_pos.trans_le h1, h2⟩
        have hdisj : Disjoint (Ioo (0 : ℝ) (Real.sqrt p)) (Ico (Real.sqrt p) S₀) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
        have h1 : IntegrableOn P (Ioo 0 (Real.sqrt p)) :=
          hP.mono_set (Ioo_subset_Ioo_right hsq_lt_S₀.le)
        have h2 : IntegrableOn P (Ico (Real.sqrt p) S₀) :=
          hP.mono_set fun _ hx => ⟨hsq_pos.trans_le hx.1, hx.2⟩
        have hu := setIntegral_union hdisj measurableSet_Ico h1 h2
        rw [← hun, setIntegral_congr_set Ioo_ae_eq_Ico.symm] at hu
        linarith
      have hP0_hi : IntegrableOn (P₀ dir) (Ioo (Real.sqrt p) S₀) :=
        (hP_int_all dir).1.mono_set (Ioo_subset_Ioo_left hsq_pos.le)
      have hP1_hi : IntegrableOn (fun t => p * P₁ dir t) (Ioo (Real.sqrt p) S₀) :=
        ((hP_int_all dir).2.1.mono_set (Ioo_subset_Ioo_left hsq_pos.le)).const_mul p
      have hP2_hi : IntegrableOn (fun t => p ^ 2 * P₂ dir t) (Ioo (Real.sqrt p) S₀) :=
        ((hP_int_all dir).2.2.mono_set (Ioo_subset_Ioo_left hsq_pos.le)).const_mul (p ^ 2)
      have hL_hi : IntegrableOn (fun t =>
          ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) (Ioo (Real.sqrt p) S₀) := by
        have hK_c : ContinuousOn (ds4RadialKernel p) (Icc (Real.sqrt p) S₀) := by
          unfold ds4RadialKernel
          exact continuousOn_div_real
            ((continuousOn_id.sub (continuousOn_div_real continuousOn_const continuousOn_id
              fun (t : ℝ) (ht : t ∈ Icc (Real.sqrt p) S₀) => (hsq_pos.trans_le ht.1).ne')).pow 2)
            continuousOn_id fun (t : ℝ) (ht : t ∈ Icc (Real.sqrt p) S₀) =>
              (hsq_pos.trans_le ht.1).ne'
        have hpsq : p < Real.sqrt p := by
          calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0.le).symm
            _ < Real.sqrt p * 1 := mul_lt_mul_of_pos_left (hsq_lt_S₀.trans hS₀1) hsq_pos
            _ = Real.sqrt p := mul_one _
        exact integrableOn_Ioo_of_cont <| hK_c.mul <|
          hR₃.continuous.comp_continuousOn <|
            continuousOn_prod_left (F := fun (d : Sphere2) (t : ℝ) =>
              ds4PointST (d : Space3) (p / t) t) (continuousOn_ds4PointST hp0 hpsq hS₀1) dir
      have hP01_hi : IntegrableOn (fun t => P₀ dir t + p * P₁ dir t) (Ioo (Real.sqrt p) S₀) :=
        hP0_hi.add hP1_hi
      have hP012_hi : IntegrableOn (fun t => P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t)
          (Ioo (Real.sqrt p) S₀) := hP01_hi.add hP2_hi
      have hdiff_eq :
          (∫ t in Ioo (Real.sqrt p) S₀,
              ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) -
            ((∫ t in Ioo 0 S₀, P₀ dir t) + p * (∫ t in Ioo 0 S₀, P₁ dir t) +
              p ^ 2 * (∫ t in Ioo 0 S₀, P₂ dir t)) =
          (∫ t in Ioo (Real.sqrt p) S₀,
            (ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t) -
              (P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t))) -
          ((∫ t in Ioo 0 (Real.sqrt p), P₀ dir t) +
            p * (∫ t in Ioo 0 (Real.sqrt p), P₁ dir t) +
            p ^ 2 * (∫ t in Ioo 0 (Real.sqrt p), P₂ dir t)) := by
        rw [integral_sub hL_hi hP012_hi, integral_add hP01_hi hP2_hi, integral_add hP0_hi hP1_hi,
          integral_const_mul, integral_const_mul,
          hsplit_P (P₀ dir) (hP_int_all dir).1,
          hsplit_P (P₁ dir) (hP_int_all dir).2.1,
          hsplit_P (P₂ dir) (hP_int_all dir).2.2]
        ring
      rw [hdiff_eq]
      have hvol_sq : volume.real (Ioo (0 : ℝ) (Real.sqrt p)) = Real.sqrt p := by
        rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hsq_pos.le]
      have ht0 : |∫ t in Ioo 0 (Real.sqrt p), P₀ dir t| ≤ M * K ^ 3 * (p ^ 2 * Real.sqrt p) := by
        rw [← Real.norm_eq_abs]
        have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
          (s := Ioo (0 : ℝ) (Real.sqrt p)) (hs := measure_Ioo_lt_top)
          (C := M * K ^ 3 * p ^ 2) (f := P₀ dir) fun t ht => by
            rw [Real.norm_eq_abs]
            have ht4 : t ^ 4 ≤ p ^ 2 := by
              have h2 : t ^ 2 ≤ p := by
                calc t ^ 2 ≤ (Real.sqrt p) ^ 2 := pow_le_pow_left₀ ht.1.le ht.2.le 2
                  _ = p := Real.sq_sqrt hp0.le
              nlinarith [sq_nonneg t, show t ^ 4 = (t ^ 2) ^ 2 by ring]
            exact (hP₀_bd dir ⟨ht.1, ht.2.trans hsq_lt_S₀⟩).trans
              (mul_le_mul_of_nonneg_left ht4 (by positivity))
        rw [hvol_sq] at hb
        linarith
      have ht1 : |p * ∫ t in Ioo 0 (Real.sqrt p), P₁ dir t| ≤
          M * K ^ 3 * (p ^ 2 * Real.sqrt p) := by
        rw [abs_mul, abs_of_pos hp0, ← Real.norm_eq_abs]
        have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
          (s := Ioo (0 : ℝ) (Real.sqrt p)) (hs := measure_Ioo_lt_top)
          (C := M * K ^ 3 * p) (f := P₁ dir) fun t ht => by
            rw [Real.norm_eq_abs]
            have ht2 : t ^ 2 ≤ p := by
              calc t ^ 2 ≤ (Real.sqrt p) ^ 2 := pow_le_pow_left₀ ht.1.le ht.2.le 2
                _ = p := Real.sq_sqrt hp0.le
            exact (hP₁_bd dir ⟨ht.1, ht.2.trans hsq_lt_S₀⟩).trans
              (mul_le_mul_of_nonneg_left ht2 (by positivity))
        rw [hvol_sq] at hb
        have hm := mul_le_mul_of_nonneg_left hb hp0.le
        linarith [show p * (M * K ^ 3 * p * Real.sqrt p) =
          M * K ^ 3 * (p ^ 2 * Real.sqrt p) by ring]
      have ht2 : |p ^ 2 * ∫ t in Ioo 0 (Real.sqrt p), P₂ dir t| ≤
          3 * M * K ^ 3 * (p ^ 2 * Real.sqrt p) := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hp0), ← Real.norm_eq_abs]
        have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
          (s := Ioo (0 : ℝ) (Real.sqrt p)) (hs := measure_Ioo_lt_top)
          (C := 3 * M * K ^ 3) (f := P₂ dir) fun t ht => by
            rw [Real.norm_eq_abs]; exact hP₂_bd dir ⟨ht.1, ht.2.trans hsq_lt_S₀⟩
        rw [hvol_sq] at hb
        have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg p)
        linarith [show p ^ 2 * (3 * M * K ^ 3 * Real.sqrt p) =
          3 * M * K ^ 3 * (p ^ 2 * Real.sqrt p) by ring]
      have hdom : |∫ t in Ioo (Real.sqrt p) S₀,
          (ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t) -
            (P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t))| ≤
          10 * M * K ^ 3 * (p ^ 2 * Real.sqrt p) := by
        have hint_dom : IntegrableOn (fun t : ℝ => 10 * M * K ^ 3 * p ^ 3 * invPowFn 2 t)
            (Ioo (Real.sqrt p) S₀) :=
          (integrableOn_Ioo_inv_pow hsq_pos 2).const_mul _
        have hint_lhs : IntegrableOn (fun t =>
            |ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t) -
              (P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t)|) (Ioo (Real.sqrt p) S₀) :=
          (hL_hi.sub hP012_hi).norm
        calc |∫ t in Ioo (Real.sqrt p) S₀,
              (ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t) -
                (P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t))|
            ≤ ∫ t in Ioo (Real.sqrt p) S₀,
              |ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t) -
                (P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ t in Ioo (Real.sqrt p) S₀, 10 * M * K ^ 3 * p ^ 3 * invPowFn 2 t := by
              refine setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioo fun t ht => ?_
              rw [show 10 * M * K ^ 3 * p ^ 3 * invPowFn 2 t =
                10 * M * K ^ 3 * (p ^ 3 / t ^ 2) by dsimp only [invPowFn]; ring]
              exact hpt_err dir ht
          _ = 10 * M * K ^ 3 * p ^ 3 * (1 / Real.sqrt p - 1 / S₀) := by
              rw [integral_const_mul, integral_Ioo_inv_sq_val hsq_pos hsq_lt_S₀]
          _ ≤ 10 * M * K ^ 3 * p ^ 3 * (1 / Real.sqrt p) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [div_pos one_pos hS₀]
          _ = 10 * M * K ^ 3 * (p ^ 2 * Real.sqrt p) := by
              have hsq_eq : p ^ 3 * (1 / Real.sqrt p) = p ^ 2 * Real.sqrt p := by
                rw [one_div, mul_inv_eq_iff_eq_mul₀ hsq_pos.ne']
                calc p ^ 3 = p ^ 2 * p := by ring
                  _ = p ^ 2 * (Real.sqrt p * Real.sqrt p) := by rw [Real.mul_self_sqrt hp0.le]
                  _ = p ^ 2 * Real.sqrt p * Real.sqrt p := by ring
              rw [mul_assoc, hsq_eq]
      have s1 := abs_sub
        (∫ t in Ioo (Real.sqrt p) S₀,
          (ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t) -
            (P₀ dir t + p * P₁ dir t + p ^ 2 * P₂ dir t)))
        ((∫ t in Ioo 0 (Real.sqrt p), P₀ dir t) +
          p * (∫ t in Ioo 0 (Real.sqrt p), P₁ dir t) +
          p ^ 2 * (∫ t in Ioo 0 (Real.sqrt p), P₂ dir t))
      have s2 := abs_add_le
        ((∫ t in Ioo 0 (Real.sqrt p), P₀ dir t) + p * (∫ t in Ioo 0 (Real.sqrt p), P₁ dir t))
        (p ^ 2 * (∫ t in Ioo 0 (Real.sqrt p), P₂ dir t))
      have s3 := abs_add_le (∫ t in Ioo 0 (Real.sqrt p), P₀ dir t)
        (p * (∫ t in Ioo 0 (Real.sqrt p), P₁ dir t))
      linarith
    have hfold := ds4SquareProfile_fold hS₀ hS₀1 hp0 hp.2 hR₃.continuous
    dsimp only [ds4PointQT] at hfold
    rw [hfold]
    have h4pi : 0 < 4 * Real.pi := by positivity
    have hsub_sp :
        (2 * ∫ dir : Sphere2, (∫ t in Ioo (Real.sqrt p) S₀,
          ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) ∂sphereMeasure) /
          (4 * Real.pi) - (u₀ + u₁ * p + u₂ * p ^ 2 + ((0 : ℝ) * p + 0 * p ^ 2) * Real.log p) =
        2 / (4 * Real.pi) * ∫ dir : Sphere2,
          ((∫ t in Ioo (Real.sqrt p) S₀,
              ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) -
            ((∫ t in Ioo 0 S₀, P₀ dir t) + p * (∫ t in Ioo 0 S₀, P₁ dir t) +
              p ^ 2 * (∫ t in Ioo 0 S₀, P₂ dir t))) ∂sphereMeasure := by
      have hiL : Integrable (fun dir : Sphere2 =>
          ∫ t in Ioo (Real.sqrt p) S₀,
            ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) sphereMeasure := by
        have hK_c : ContinuousOn (ds4RadialKernel p) (Icc (Real.sqrt p) S₀) := by
          unfold ds4RadialKernel
          exact continuousOn_div_real
            ((continuousOn_id.sub (continuousOn_div_real continuousOn_const continuousOn_id
              fun (t : ℝ) (ht : t ∈ Icc (Real.sqrt p) S₀) => (hsq_pos.trans_le ht.1).ne')).pow 2)
            continuousOn_id fun (t : ℝ) (ht : t ∈ Icc (Real.sqrt p) S₀) =>
              (hsq_pos.trans_le ht.1).ne'
        have hpsq : p < Real.sqrt p := by
          calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0.le).symm
            _ < Real.sqrt p * 1 := mul_lt_mul_of_pos_left (hsq_lt_S₀.trans hS₀1) hsq_pos
            _ = Real.sqrt p := mul_one _
        exact integrable_sphere_of_continuous <|
          continuous_sphere_setIntegral_Ioo <|
            (hK_c.comp continuous_snd.continuousOn
              fun (q : Sphere2 × ℝ) (hq : q ∈ (univ : Set Sphere2) ×ˢ Icc (Real.sqrt p) S₀) =>
                hq.2).mul
              (hR₃.continuous.comp_continuousOn (continuousOn_ds4PointST hp0 hpsq hS₀1))
      have hi0 : Integrable (fun dir : Sphere2 => ∫ t in Ioo 0 S₀, P₀ dir t) sphereMeasure :=
        integrable_sphere_of_continuous hI_cont.1
      have hi1 : Integrable (fun dir : Sphere2 => p * ∫ t in Ioo 0 S₀, P₁ dir t) sphereMeasure :=
        (integrable_sphere_of_continuous hI_cont.2.1).const_mul p
      have hi2 : Integrable (fun dir : Sphere2 => p ^ 2 * ∫ t in Ioo 0 S₀, P₂ dir t)
          sphereMeasure :=
        (integrable_sphere_of_continuous hI_cont.2.2).const_mul (p ^ 2)
      have hi01 : Integrable (fun dir : Sphere2 =>
          (∫ t in Ioo 0 S₀, P₀ dir t) + p * (∫ t in Ioo 0 S₀, P₁ dir t)) sphereMeasure :=
        hi0.add hi1
      have hi012 : Integrable (fun dir : Sphere2 =>
          (∫ t in Ioo 0 S₀, P₀ dir t) + p * (∫ t in Ioo 0 S₀, P₁ dir t) +
          p ^ 2 * (∫ t in Ioo 0 S₀, P₂ dir t)) sphereMeasure := hi01.add hi2
      rw [integral_sub hiL hi012, integral_add hi01 hi2, integral_add hi0 hi1,
        integral_const_mul, integral_const_mul]
      simp only [u₀, u₁, u₂, c₀, c₁, c₂]
      ring
    rw [hsub_sp, abs_mul, abs_of_pos (by positivity : 0 < 2 / (4 * Real.pi))]
    have hsp_bd : |∫ dir : Sphere2,
        ((∫ t in Ioo (Real.sqrt p) S₀,
            ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) -
          ((∫ t in Ioo 0 S₀, P₀ dir t) + p * (∫ t in Ioo 0 S₀, P₁ dir t) +
            p ^ 2 * (∫ t in Ioo 0 S₀, P₂ dir t))) ∂sphereMeasure| ≤
        4 * Real.pi * (15 * M * K ^ 3 * (p ^ 2 * Real.sqrt p)) := by
      rw [← Real.norm_eq_abs]
      have hb := norm_integral_le_of_norm_le_const (μ := sphereMeasure)
        (C := 15 * M * K ^ 3 * (p ^ 2 * Real.sqrt p))
        (Eventually.of_forall fun dir => by rw [Real.norm_eq_abs]; exact hdir_bd dir)
      rw [sphereMeasure_real_univ] at hb
      linarith
    calc 2 / (4 * Real.pi) * |∫ dir : Sphere2,
          ((∫ t in Ioo (Real.sqrt p) S₀,
              ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) -
            ((∫ t in Ioo 0 S₀, P₀ dir t) + p * (∫ t in Ioo 0 S₀, P₁ dir t) +
              p ^ 2 * (∫ t in Ioo 0 S₀, P₂ dir t))) ∂sphereMeasure|
        ≤ 2 / (4 * Real.pi) * (4 * Real.pi * (15 * M * K ^ 3 * (p ^ 2 * Real.sqrt p))) :=
          mul_le_mul_of_nonneg_left hsp_bd (by positivity)
      _ = 30 * M * K ^ 3 * (p ^ 2 * Real.sqrt p) := by field_simp [Real.pi_ne_zero]; ring
  have hm := mul_inv_one_sub_pow_four_approx hp₀ hp₀1 hinner
  refine ⟨4 * Real.pi * u₀, 4 * Real.pi * (u₁ + 4 * u₀),
    4 * Real.pi * (u₂ + 4 * u₁ + 10 * u₀),
    4 * Real.pi * (30 * M * K ^ 3 + 250 * (|u₀| + |u₁| + |u₂| + |(0 : ℝ)| + |(0 : ℝ)|)) /
      (1 - S₀ ^ 2 / 2) ^ 4, by positivity, fun p hp => ?_⟩
  have h1 := hm p hp (hp.2.trans hp₀1)
  have heq_lhs : 4 * Real.pi * (1 - p)⁻¹ ^ 4 *
      ((∫ dir : Sphere2, (∫ t in Ioo (p / S₀) S₀,
        ds4RadialKernel p t * R₃ (ds4PointST (dir : Space3) (p / t) t)) ∂sphereMeasure) /
        (4 * Real.pi)) = ds4SquareProfile S₀ (ds4TaylorRem3 φ) p := by
    unfold ds4SquareProfile; simp only [R₃]; field_simp [Real.pi_ne_zero]
  have heq_log : (4 * Real.pi * (0 : ℝ) * p + 4 * Real.pi * ((0 : ℝ) + 4 * 0) * p ^ 2) *
      Real.log p = 0 := by ring
  rw [heq_lhs, heq_log, add_zero] at h1
  exact h1

theorem ds4SquareProfile_smooth_approx {S₀ : ℝ} (hS₀ : 0 < S₀) (hS₀1 : S₀ < 1)
    {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let box_val := waveOperator φ (-1, 0) - 2 * fderiv ℝ φ (-1, 0) (1, 0)
    ∃ A₀ A₁ A₂ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ioo (0 : ℝ) (S₀ ^ 2 / 2),
      |ds4SquareProfile S₀ φ p -
        (A₀ + A₁ * p + A₂ * p ^ 2 +
          (8 * Real.pi * φ (-1, 0) * p +
            (32 * Real.pi * φ (-1, 0) - 4 * Real.pi * box_val) * p ^ 2) * Real.log p)| ≤
        C * (p ^ 2 * Real.sqrt p) := by
  intro box_val
  obtain ⟨C₀, hC₀, h0⟩ := ds4SquareMonomial0_approx hS₀ hS₀1
  obtain ⟨b₁0, b₁1, b₁2, C₁, hC₁, h1⟩ := ds4SquareMonomial1_approx hS₀ hS₀1
  obtain ⟨b₂0, b₂1, b₂2, C₂, hC₂, h2⟩ := ds4SquareMonomial2_approx hS₀ hS₀1
  obtain ⟨b₃0, b₃1, b₃2, C₃, hC₃, h3⟩ := ds4SquareMonomial3_approx hS₀ hS₀1
  obtain ⟨bᵣ0, bᵣ1, bᵣ2, Cᵣ, hCᵣ, hᵣ⟩ := ds4SquareProfile_taylorRem3_approx hS₀ hS₀1 hφ
  let c0 : ℝ := φ (-1, 0)
  let c1 : ℝ := fderiv ℝ φ (-1, 0) (1, 0)
  let c2 : ℝ := (1 / 2) * secondDerivative φ (-1, 0) (1, 0) (1, 0)
  let c3 : ℝ := (1 / 6) * ∑ i : Fin 3,
    secondDerivative φ (-1, 0) (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)
  refine ⟨c0 * (4 * Real.pi * S₀ ^ 2) + c1 * b₁0 + c2 * b₂0 + c3 * b₃0 + bᵣ0,
    c0 * (4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀)) + c1 * b₁1 + c2 * b₂1 + c3 * b₃1 + bᵣ1,
    c0 * (4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2)) +
      c1 * b₁2 + c2 * b₂2 + c3 * b₃2 + bᵣ2,
    |c0| * C₀ + |c1| * C₁ + |c2| * C₂ + |c3| * C₃ + Cᵣ, by positivity, fun p hp => ?_⟩
  rw [ds4SquareProfile_decomp hS₀ hS₀1 hp.1 hp.2 hφ]
  have hsplit : c0 * ds4SquareMonomial0 S₀ p + c1 * ds4SquareMonomial1 S₀ p +
      c2 * ds4SquareMonomial2 S₀ p + c3 * ds4SquareMonomial3 S₀ p +
      ds4SquareProfile S₀ (ds4TaylorRem3 φ) p -
      (c0 * (4 * Real.pi * S₀ ^ 2) + c1 * b₁0 + c2 * b₂0 + c3 * b₃0 + bᵣ0 +
        (c0 * (4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀)) +
          c1 * b₁1 + c2 * b₂1 + c3 * b₃1 + bᵣ1) * p +
        (c0 * (4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2)) +
          c1 * b₁2 + c2 * b₂2 + c3 * b₃2 + bᵣ2) * p ^ 2 +
        (8 * Real.pi * φ (-1, 0) * p +
          (32 * Real.pi * φ (-1, 0) - 4 * Real.pi * box_val) * p ^ 2) * Real.log p) =
      c0 * (ds4SquareMonomial0 S₀ p - (4 * Real.pi * S₀ ^ 2 +
          4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀) * p +
          4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2) * p ^ 2 +
          (8 * Real.pi * p + 32 * Real.pi * p ^ 2) * Real.log p)) +
      c1 * (ds4SquareMonomial1 S₀ p - (b₁0 + b₁1 * p + b₁2 * p ^ 2 +
          (8 * Real.pi * p ^ 2) * Real.log p)) +
      c2 * (ds4SquareMonomial2 S₀ p - (b₂0 + b₂1 * p + b₂2 * p ^ 2 +
          (8 * Real.pi * p ^ 2) * Real.log p)) +
      c3 * (ds4SquareMonomial3 S₀ p - (b₃0 + b₃1 * p + b₃2 * p ^ 2 +
          (-(24 * Real.pi) * p ^ 2) * Real.log p)) +
      (ds4SquareProfile S₀ (ds4TaylorRem3 φ) p - (bᵣ0 + bᵣ1 * p + bᵣ2 * p ^ 2)) := by
    simp only [c0, c1, c2, c3, box_val, waveOperator]
    ring
  change |c0 * ds4SquareMonomial0 S₀ p + c1 * ds4SquareMonomial1 S₀ p +
      c2 * ds4SquareMonomial2 S₀ p + c3 * ds4SquareMonomial3 S₀ p +
      ds4SquareProfile S₀ (ds4TaylorRem3 φ) p - _| ≤ _
  rw [hsplit]
  have e0 := mul_le_mul_of_nonneg_left (h0 p hp) (abs_nonneg c0)
  have e1 := mul_le_mul_of_nonneg_left (h1 p hp) (abs_nonneg c1)
  have e2 := mul_le_mul_of_nonneg_left (h2 p hp) (abs_nonneg c2)
  have e3 := mul_le_mul_of_nonneg_left (h3 p hp) (abs_nonneg c3)
  have er := hᵣ p hp
  rw [← abs_mul] at e0 e1 e2 e3
  have t1 := abs_add_le
    (c0 * (ds4SquareMonomial0 S₀ p - (4 * Real.pi * S₀ ^ 2 +
        4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀) * p +
        4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2) * p ^ 2 +
        (8 * Real.pi * p + 32 * Real.pi * p ^ 2) * Real.log p)) +
      c1 * (ds4SquareMonomial1 S₀ p - (b₁0 + b₁1 * p + b₁2 * p ^ 2 +
        (8 * Real.pi * p ^ 2) * Real.log p)) +
      c2 * (ds4SquareMonomial2 S₀ p - (b₂0 + b₂1 * p + b₂2 * p ^ 2 +
        (8 * Real.pi * p ^ 2) * Real.log p)) +
      c3 * (ds4SquareMonomial3 S₀ p - (b₃0 + b₃1 * p + b₃2 * p ^ 2 +
        (-(24 * Real.pi) * p ^ 2) * Real.log p)))
    (ds4SquareProfile S₀ (ds4TaylorRem3 φ) p - (bᵣ0 + bᵣ1 * p + bᵣ2 * p ^ 2))
  have t2 := abs_add_le
    (c0 * (ds4SquareMonomial0 S₀ p - (4 * Real.pi * S₀ ^ 2 +
        4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀) * p +
        4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2) * p ^ 2 +
        (8 * Real.pi * p + 32 * Real.pi * p ^ 2) * Real.log p)) +
      c1 * (ds4SquareMonomial1 S₀ p - (b₁0 + b₁1 * p + b₁2 * p ^ 2 +
        (8 * Real.pi * p ^ 2) * Real.log p)) +
      c2 * (ds4SquareMonomial2 S₀ p - (b₂0 + b₂1 * p + b₂2 * p ^ 2 +
        (8 * Real.pi * p ^ 2) * Real.log p)))
    (c3 * (ds4SquareMonomial3 S₀ p - (b₃0 + b₃1 * p + b₃2 * p ^ 2 +
      (-(24 * Real.pi) * p ^ 2) * Real.log p)))
  have t3 := abs_add_le
    (c0 * (ds4SquareMonomial0 S₀ p - (4 * Real.pi * S₀ ^ 2 +
        4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀) * p +
        4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2) * p ^ 2 +
        (8 * Real.pi * p + 32 * Real.pi * p ^ 2) * Real.log p)) +
      c1 * (ds4SquareMonomial1 S₀ p - (b₁0 + b₁1 * p + b₁2 * p ^ 2 +
        (8 * Real.pi * p ^ 2) * Real.log p)))
    (c2 * (ds4SquareMonomial2 S₀ p - (b₂0 + b₂1 * p + b₂2 * p ^ 2 +
      (8 * Real.pi * p ^ 2) * Real.log p)))
  have t4 := abs_add_le
    (c0 * (ds4SquareMonomial0 S₀ p - (4 * Real.pi * S₀ ^ 2 +
        4 * Real.pi * (4 * S₀ ^ 2 - 4 * Real.log S₀) * p +
        4 * Real.pi * (10 * S₀ ^ 2 - 16 * Real.log S₀ - 1 / S₀ ^ 2) * p ^ 2 +
        (8 * Real.pi * p + 32 * Real.pi * p ^ 2) * Real.log p)))
    (c1 * (ds4SquareMonomial1 S₀ p - (b₁0 + b₁1 * p + b₁2 * p ^ 2 +
      (8 * Real.pi * p ^ 2) * Real.log p)))
  linarith [show (|c0| * C₀ + |c1| * C₁ + |c2| * C₂ + |c3| * C₃ + Cᵣ) * (p ^ 2 * Real.sqrt p) =
    |c0| * (C₀ * (p ^ 2 * Real.sqrt p)) + |c1| * (C₁ * (p ^ 2 * Real.sqrt p)) +
    |c2| * (C₂ * (p ^ 2 * Real.sqrt p)) + |c3| * (C₃ * (p ^ 2 * Real.sqrt p)) +
    Cᵣ * (p ^ 2 * Real.sqrt p) by ring]

end InnerSquareSmooth

assert_pure_kernel ds4PointST
assert_pure_kernel ds4VolP
assert_pure_kernel deSitterVolScale
assert_pure_kernel layerKernelLog
assert_pure_kernel layerKernelSqrtLog
assert_pure_kernel ds4MasterOp
assert_pure_kernel ds4RadialKernel
assert_pure_kernel ds4SquareProfile
assert_pure_kernel ds4SquareMonomial0
assert_pure_kernel ds4SquareMonomial1
assert_pure_kernel ds4SquareMonomial2Diff
assert_pure_kernel ds4SquareMonomial3
assert_pure_kernel ds4SquareMonomial2
assert_pure_kernel ds4TaylorPoly2
assert_pure_kernel ds4TaylorRem3

assert_no_sorry ds4SquareProfile_decomp
assert_pure_kernel ds4SquareProfile_decomp
assert_no_sorry ds4SquareProfile_taylorRem3_approx
assert_pure_kernel ds4SquareProfile_taylorRem3_approx
assert_no_sorry ds4SquareProfile_smooth_approx
assert_pure_kernel ds4SquareProfile_smooth_approx

assert_no_sorry integral_layerKernel_mul_log
assert_pure_kernel integral_layerKernel_mul_log
assert_no_sorry integral_layerKernel_mul_sqrt_mul_log
assert_pure_kernel integral_layerKernel_mul_sqrt_mul_log
assert_no_sorry asymptotic_w_bound
assert_pure_kernel asymptotic_w_bound
assert_no_sorry asymptotic_q_bound
assert_pure_kernel asymptotic_q_bound
assert_no_sorry ds4_master_bound
assert_pure_kernel ds4_master_bound
assert_no_sorry ds4_master_tendsto
assert_pure_kernel ds4_master_tendsto
assert_no_sorry ds4SquareMonomial0_approx
assert_pure_kernel ds4SquareMonomial0_approx
assert_no_sorry ds4SquareMonomial1_approx
assert_pure_kernel ds4SquareMonomial1_approx
assert_no_sorry ds4SquareMonomial2Diff_approx
assert_pure_kernel ds4SquareMonomial2Diff_approx
assert_no_sorry ds4SquareMonomial3_approx
assert_pure_kernel ds4SquareMonomial3_approx
assert_no_sorry ds4SquareMonomial2_approx
assert_pure_kernel ds4SquareMonomial2_approx

end PhysProof.Pregeometry.DeSitterFourDimensional
