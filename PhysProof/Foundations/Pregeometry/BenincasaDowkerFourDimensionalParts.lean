import PhysProof.Linter
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Integration by Parts for the Four-Dimensional Layer Kernel — Exact one-variable identities that move three derivatives from the layer kernel to the field, with the boundary value at the origin. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

def cubicKernel (ξ : ℝ) : ℝ := (1 - 9 * ξ + 8 * ξ ^ 2 - 4 / 3 * ξ ^ 3) * Real.exp (-ξ)

theorem continuous_cubicKernel : Continuous cubicKernel := by
  unfold cubicKernel
  fun_prop

theorem integral_total_derivative {H h : ℝ → ℝ} (hd : ∀ x, HasDerivAt H (h x) x)
    (hc : Continuous h) {R : ℝ} (hz : ∀ x, R < |x| → H x = 0) :
    ∫ x in Ioi (0 : ℝ), h x = -H 0 := by
  have he : deriv H = h := funext fun x => (hd x).deriv
  have h1 : ContDiff ℝ 1 H :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he ▸ hc⟩
  have h2 : HasCompactSupport H := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx => hz x ?_
    by_contra hcon
    exact hx (abs_le.mp (not_lt.mp hcon))
  rw [← he]
  exact h2.integral_Ioi_deriv_eq h1 0

theorem hasDerivAt_exp_sq (c x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(c * x ^ 2))) (-(2 * c * x) * Real.exp (-(c * x ^ 2))) x := by
  have h : HasDerivAt (fun x : ℝ => -(c * x ^ 2)) (-(c * ((2 : ℕ) * x ^ (2 - 1)))) x :=
    ((hasDerivAt_pow 2 x).const_mul c).neg
  convert h.exp using 1
  push_cast
  ring

theorem hasDerivAt_poly_exp {p : ℝ → ℝ} {p' x : ℝ} (c : ℝ) (hp : HasDerivAt p p' x) :
    HasDerivAt (fun x : ℝ => p x * Real.exp (-(c * x ^ 2)))
      ((p' - 2 * c * x * p x) * Real.exp (-(c * x ^ 2))) x := by
  have h := hp.mul (hasDerivAt_exp_sq c x)
  convert h using 1
  ring

theorem hasDerivAt_mono (k : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => k * x ^ n) (k * (n * x ^ (n - 1))) x :=
  (hasDerivAt_pow n x).const_mul k

theorem integral_three_parts (c : ℝ) {g0 g1 g2 g3 : ℝ → ℝ}
    (h0 : ∀ x, HasDerivAt g0 (g1 x) x) (h1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x, HasDerivAt g2 (g3 x) x) (h3 : Continuous g3) {R : ℝ}
    (z0 : ∀ x, R < |x| → g0 x = 0) (z1 : ∀ x, R < |x| → g1 x = 0)
    (z2 : ∀ x, R < |x| → g2 x = 0) :
    ∫ x in Ioi (0 : ℝ), (6 * cubicKernel (c * x ^ 2) * g0 x +
      x ^ 3 * Real.exp (-(c * x ^ 2)) * g3 x) = 0 := by
  have c0 : Continuous g0 := continuous_iff_continuousAt.mpr fun x => (h0 x).continuousAt
  have hk := continuous_cubicKernel
  have key := integral_total_derivative
    (H := fun x => (6 * x ^ 1 + -(14 * c) * x ^ 3 + 4 * c ^ 2 * x ^ 5) *
        Real.exp (-(c * x ^ 2)) * g0 x -
      (3 * x ^ 2 + -(2 * c) * x ^ 4) * Real.exp (-(c * x ^ 2)) * g1 x +
      (1 * x ^ 3) * Real.exp (-(c * x ^ 2)) * g2 x)
    (h := fun x => 6 * cubicKernel (c * x ^ 2) * g0 x +
      x ^ 3 * Real.exp (-(c * x ^ 2)) * g3 x) ?_ (by fun_prop) (R := R) ?_
  · rw [key]
    norm_num
  · intro x
    have e1 := (hasDerivAt_poly_exp c (((hasDerivAt_mono 6 1 x).add
      (hasDerivAt_mono (-(14 * c)) 3 x)).add (hasDerivAt_mono (4 * c ^ 2) 5 x))).mul (h0 x)
    have e2 := (hasDerivAt_poly_exp c ((hasDerivAt_mono 3 2 x).add
      (hasDerivAt_mono (-(2 * c)) 4 x))).mul (h1 x)
    have e3 := (hasDerivAt_poly_exp c (hasDerivAt_mono 1 3 x)).mul (h2 x)
    convert (e1.sub e2).add e3 using 1
    simp only [cubicKernel, Pi.add_apply]
    push_cast
    ring
  · intro x hx
    simp only [z0 x hx, z1 x hx, z2 x hx]
    ring

theorem integral_mixed_first (c : ℝ) {g0 g1 : ℝ → ℝ}
    (h0 : ∀ x, HasDerivAt g0 (g1 x) x) (h1 : Continuous g1) {R : ℝ}
    (z0 : ∀ x, R < |x| → g0 x = 0) :
    ∫ x in Ioi (0 : ℝ), (6 * x * cubicKernel (c * x ^ 2) * g0 x +
      x ^ 2 * (3 - 12 * (c * x ^ 2) + 4 * (c * x ^ 2) ^ 2) *
        Real.exp (-(c * x ^ 2)) * g1 x) = 0 := by
  have c0 : Continuous g0 := continuous_iff_continuousAt.mpr fun x => (h0 x).continuousAt
  have hk := continuous_cubicKernel
  have key := integral_total_derivative
    (H := fun x => (3 * x ^ 2 + -(12 * c) * x ^ 4 + 4 * c ^ 2 * x ^ 6) *
        Real.exp (-(c * x ^ 2)) * g0 x)
    (h := fun x => 6 * x * cubicKernel (c * x ^ 2) * g0 x +
      x ^ 2 * (3 - 12 * (c * x ^ 2) + 4 * (c * x ^ 2) ^ 2) *
        Real.exp (-(c * x ^ 2)) * g1 x) ?_ (by fun_prop) (R := R) ?_
  · rw [key]
    norm_num
  · intro x
    have e1 := (hasDerivAt_poly_exp c (((hasDerivAt_mono 3 2 x).add
      (hasDerivAt_mono (-(12 * c)) 4 x)).add (hasDerivAt_mono (4 * c ^ 2) 6 x))).mul (h0 x)
    convert e1 using 1
    simp only [cubicKernel, Pi.add_apply]
    push_cast
    ring
  · intro x hx
    simp only [z0 x hx]
    ring

theorem integral_mixed_second (c : ℝ) {g0 g1 g2 g3 : ℝ → ℝ}
    (h0 : ∀ x, HasDerivAt g0 (g1 x) x) (h1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x, HasDerivAt g2 (g3 x) x) (h3 : Continuous g3) {R : ℝ}
    (z0 : ∀ x, R < |x| → g0 x = 0) (z1 : ∀ x, R < |x| → g1 x = 0)
    (z2 : ∀ x, R < |x| → g2 x = 0) :
    ∫ x in Ioi (0 : ℝ), (2 * c * x * (3 - 12 * (c * x ^ 2) + 4 * (c * x ^ 2) ^ 2) *
        Real.exp (-(c * x ^ 2)) * g0 x -
      x * Real.exp (-(c * x ^ 2)) * (x * g3 x + 3 * g2 x)) = -g0 0 := by
  have c0 : Continuous g0 := continuous_iff_continuousAt.mpr fun x => (h0 x).continuousAt
  have c2 : Continuous g2 := continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt
  have key := integral_total_derivative
    (H := fun x => (1 * x ^ 0 + 4 * c * x ^ 2 + -(4 * c ^ 2) * x ^ 4) *
        Real.exp (-(c * x ^ 2)) * g0 x +
      (-1 * x ^ 1 + -(2 * c) * x ^ 3) * Real.exp (-(c * x ^ 2)) * g1 x -
      (1 * x ^ 2) * Real.exp (-(c * x ^ 2)) * g2 x)
    (h := fun x => 2 * c * x * (3 - 12 * (c * x ^ 2) + 4 * (c * x ^ 2) ^ 2) *
        Real.exp (-(c * x ^ 2)) * g0 x -
      x * Real.exp (-(c * x ^ 2)) * (x * g3 x + 3 * g2 x)) ?_ (by fun_prop) (R := R) ?_
  · rw [key]
    norm_num
  · intro x
    have e1 := (hasDerivAt_poly_exp c (((hasDerivAt_mono 1 0 x).add
      (hasDerivAt_mono (4 * c) 2 x)).add (hasDerivAt_mono (-(4 * c ^ 2)) 4 x))).mul (h0 x)
    have e2 := (hasDerivAt_poly_exp c ((hasDerivAt_mono (-1) 1 x).add
      (hasDerivAt_mono (-(2 * c)) 3 x))).mul (h1 x)
    have e3 := (hasDerivAt_poly_exp c (hasDerivAt_mono 1 2 x)).mul (h2 x)
    convert (e1.add e2).sub e3 using 1
    simp only [Pi.add_apply]
    push_cast
    ring
  · intro x hx
    simp only [z0 x hx, z1 x hx, z2 x hx]
    ring

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry integral_three_parts
assert_pure_kernel integral_three_parts
assert_no_sorry integral_mixed_first
assert_pure_kernel integral_mixed_first
assert_no_sorry integral_mixed_second
assert_pure_kernel integral_mixed_second
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
