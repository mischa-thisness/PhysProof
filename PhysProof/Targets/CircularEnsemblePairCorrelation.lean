import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Vandermonde

/-! Circular-Ensemble Pair Correlation — CUE (β = 2) kernel and the limit 1 − (sin πu/πu)² of its 2 × 2 determinant; that this is the pair correlation is proved in GaudinIntegration. Montgomery's conjecture on zeta zeros stays open. -/

namespace PhysProof.RiemannHypothesis.CircularEnsemble

open Finset Filter Topology

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

noncomputable def dysonWeight (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, ‖phase (θ j) - phase (θ i)‖ ^ 2

noncomputable def dysonKernel (N : ℕ) (x y : ℝ) : ℂ :=
  ∑ k ∈ range N, Complex.exp ((((k : ℝ) * (x - y) : ℝ) : ℂ) * Complex.I)

noncomputable def kernelMatrix (N : ℕ) {n : ℕ} (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => dysonKernel N (θ i) (θ j)

noncomputable def determinantalTwoPoint (N : ℕ) (x y : ℝ) : ℝ :=
  (kernelMatrix N ![x, y]).det.re

theorem phase_pow_mul_star (k : ℕ) (x y : ℝ) :
    phase x ^ k * star (phase y ^ k) =
      Complex.exp ((((k : ℝ) * (x - y) : ℝ) : ℂ) * Complex.I) := by
  have h : star (phase y) = Complex.exp (-((y : ℂ) * Complex.I)) := by
    rw [Complex.star_def, phase, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [star_pow, h, phase, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem kernelMatrix_eq_vandermonde (N : ℕ) (θ : Fin N → ℝ) :
    kernelMatrix N θ =
      Matrix.vandermonde (fun i => phase (θ i)) *
        (Matrix.vandermonde (fun i => phase (θ i))).conjTranspose := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [kernelMatrix, Matrix.of_apply, dysonKernel, Matrix.conjTranspose_apply,
    Matrix.vandermonde_apply]
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => (phase_pow_mul_star (k : ℕ) (θ i) (θ j)).symm

theorem dysonWeight_eq_det_kernelMatrix (N : ℕ) (θ : Fin N → ℝ) :
    (dysonWeight N θ : ℂ) = (kernelMatrix N θ).det := by
  have h : dysonWeight N θ =
      ‖∏ i, ∏ j ∈ Ioi i, (phase (θ j) - phase (θ i))‖ ^ 2 := by
    simp only [dysonWeight, norm_prod, Finset.prod_pow]
  rw [kernelMatrix_eq_vandermonde, Matrix.det_mul, Matrix.det_conjTranspose,
    Matrix.det_vandermonde, Complex.star_def, Complex.mul_conj', h, Complex.ofReal_pow]

theorem dysonKernel_self (N : ℕ) (x : ℝ) : dysonKernel N x x = N := by
  simp [dysonKernel]

theorem dysonKernel_conj (N : ℕ) (x y : ℝ) :
    (starRingEnd ℂ) (dysonKernel N x y) = dysonKernel N y x := by
  rw [dysonKernel, dysonKernel, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem norm_dysonKernel_le (N : ℕ) (x y : ℝ) : ‖dysonKernel N x y‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, le_refl]

theorem continuous_dysonKernel (N : ℕ) :
    Continuous fun p : ℝ × ℝ => dysonKernel N p.1 p.2 := by
  unfold dysonKernel
  fun_prop

theorem integral_exp_int (m : ℤ) :
    (∫ y in (0 : ℝ)..(2 * Real.pi), Complex.exp (((m : ℂ) * Complex.I) * (y : ℂ))) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hc : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have h1 : Complex.exp (((m : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I m]
      congr 1
      push_cast
      ring
    rw [if_neg hm, integral_exp_mul_complex hc, h1]
    simp

theorem dysonKernel_mul (N : ℕ) (x y z : ℝ) :
    dysonKernel N x y * dysonKernel N y z =
      ∑ k ∈ range N, ∑ l ∈ range N,
        Complex.exp ((((k : ℝ) * x - (l : ℝ) * z : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((l : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (y : ℂ)) := by
  rw [dysonKernel, dysonKernel, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem dysonKernel_reproducing (N : ℕ) (x z : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ y in (0 : ℝ)..(2 * Real.pi), dysonKernel N x y * dysonKernel N y z) =
      dysonKernel N x z := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h : (∫ y in (0 : ℝ)..(2 * Real.pi), dysonKernel N x y * dysonKernel N y z) =
      ∑ k ∈ range N, ∑ l ∈ range N,
        Complex.exp ((((k : ℝ) * x - (l : ℝ) * z : ℝ) : ℂ) * Complex.I) *
          (if (l : ℤ) - (k : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
    simp only [dysonKernel_mul]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_exp_int]
      · intro l _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h, dysonKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single k]
  · rw [if_pos (sub_self _), mul_comm (Complex.exp _), inv_mul_cancel_left₀ hpi]
    congr 1
    push_cast
    ring
  · intro l _ hl
    have hne : (l : ℤ) - (k : ℤ) ≠ 0 := by omega
    rw [if_neg hne, mul_zero]
  · intro hk'
    exact absurd hk hk'

theorem det_kernelMatrix_pair (N : ℕ) (x y : ℝ) :
    (kernelMatrix N ![x, y]).det =
      (((N : ℝ) ^ 2 - ‖dysonKernel N x y‖ ^ 2 : ℝ) : ℂ) := by
  have h : dysonKernel N x y * dysonKernel N y x = ((‖dysonKernel N x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← dysonKernel_conj N x y, Complex.mul_conj', Complex.ofReal_pow]
  rw [Matrix.det_fin_two]
  simp only [kernelMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, dysonKernel_self, dysonKernel_self]
  push_cast
  ring

theorem determinantalTwoPoint_eq (N : ℕ) (x y : ℝ) :
    determinantalTwoPoint N x y = (N : ℝ) ^ 2 - ‖dysonKernel N x y‖ ^ 2 := by
  rw [determinantalTwoPoint, det_kernelMatrix_pair, Complex.ofReal_re]

theorem determinantalTwoPoint_nonneg (N : ℕ) (x y : ℝ) : 0 ≤ determinantalTwoPoint N x y := by
  rw [determinantalTwoPoint_eq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_dysonKernel_le N x y) 2)

theorem determinantalTwoPoint_le (N : ℕ) (x y : ℝ) :
    determinantalTwoPoint N x y ≤ (N : ℝ) ^ 2 := by
  rw [determinantalTwoPoint_eq]
  exact sub_le_self _ (sq_nonneg _)

theorem determinantalTwoPoint_self (N : ℕ) (x : ℝ) : determinantalTwoPoint N x x = 0 := by
  rw [determinantalTwoPoint_eq, dysonKernel_self, Complex.norm_natCast, sub_self]

theorem norm_dysonKernel_mul_sin (N : ℕ) (x y : ℝ) :
    ‖dysonKernel N x y‖ * |Real.sin ((x - y) / 2)| = |Real.sin ((N : ℝ) * (x - y) / 2)| := by
  have hsum : dysonKernel N x y =
      ∑ k ∈ range N, Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) ^ k := by
    rw [dysonKernel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hgeom : dysonKernel N x y * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) =
      Complex.exp (Complex.I * (((N : ℝ) * (x - y) : ℝ) : ℂ)) - 1 := by
    rw [hsum, geom_sum_mul, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hnorm := congrArg norm hgeom
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_two] at hnorm
  linarith

theorem determinantalTwoPoint_eq_sin (N : ℕ) (x y : ℝ) (h : Real.sin ((x - y) / 2) ≠ 0) :
    determinantalTwoPoint N x y =
      (N : ℝ) ^ 2 - (Real.sin ((N : ℝ) * (x - y) / 2) / Real.sin ((x - y) / 2)) ^ 2 := by
  have hK : ‖dysonKernel N x y‖ =
      |Real.sin ((N : ℝ) * (x - y) / 2)| / |Real.sin ((x - y) / 2)| :=
    eq_div_of_mul_eq (abs_ne_zero.mpr h) (norm_dysonKernel_mul_sin N x y)
  rw [determinantalTwoPoint_eq, hK, ← abs_div, sq_abs]

theorem scaled_norm_mul_sinc (N : ℕ) (hN : N ≠ 0) (x u : ℝ) :
    (‖dysonKernel N (x + 2 * Real.pi * u / N) x‖ / N) ^ 2 *
        Real.sinc (Real.pi * u / N) ^ 2 = Real.sinc (Real.pi * u) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  by_cases hu : u = 0
  · subst hu
    have h0 : x + 2 * Real.pi * 0 / (N : ℝ) = x := by simp
    rw [h0, dysonKernel_self, Complex.norm_natCast, div_self hN']
    simp
  · have ha : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
    have haN : Real.pi * u / (N : ℝ) ≠ 0 := div_ne_zero ha hN'
    have h := norm_dysonKernel_mul_sin N (x + 2 * Real.pi * u / N) x
    have e1 : (x + 2 * Real.pi * u / (N : ℝ) - x) / 2 = Real.pi * u / N := by ring
    have e2 : (N : ℝ) * (x + 2 * Real.pi * u / (N : ℝ) - x) / 2 = Real.pi * u := by
      calc (N : ℝ) * (x + 2 * Real.pi * u / (N : ℝ) - x) / 2
          = (N : ℝ) * (N : ℝ)⁻¹ * (Real.pi * u) := by ring
        _ = Real.pi * u := by rw [mul_inv_cancel₀ hN', one_mul]
    rw [e1, e2] at h
    have h2 : ‖dysonKernel N (x + 2 * Real.pi * u / N) x‖ ^ 2 *
        Real.sin (Real.pi * u / N) ^ 2 = Real.sin (Real.pi * u) ^ 2 := by
      rw [← sq_abs (Real.sin (Real.pi * u / N)), ← sq_abs (Real.sin (Real.pi * u)), ← h, mul_pow]
    rw [Real.sinc_of_ne_zero ha, Real.sinc_of_ne_zero haN, div_pow (Real.sin (Real.pi * u)),
      ← h2]
    generalize ‖dysonKernel N (x + 2 * Real.pi * u / N) x‖ = K
    generalize Real.sin (Real.pi * u / N) = s
    have hpi := Real.pi_ne_zero
    field_simp

theorem tendsto_determinantalTwoPoint_sinc (x u : ℝ) :
    Tendsto (fun N : ℕ => determinantalTwoPoint N (x + 2 * Real.pi * u / N) x / (N : ℝ) ^ 2)
      atTop (𝓝 (1 - Real.sinc (Real.pi * u) ^ 2)) := by
  have hsinc : Tendsto (fun N : ℕ => Real.sinc (Real.pi * u / N) ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ => Real.pi * u / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Real.pi * u)
    have h1 := ((Real.continuous_sinc.tendsto 0).comp h0).pow 2
    rw [Real.sinc_zero, one_pow] at h1
    exact h1
  have hquot : Tendsto
      (fun N : ℕ => 1 - Real.sinc (Real.pi * u) ^ 2 / Real.sinc (Real.pi * u / N) ^ 2)
      atTop (𝓝 (1 - Real.sinc (Real.pi * u) ^ 2)) := by
    have h1 := (tendsto_const_nhds (x := Real.sinc (Real.pi * u) ^ 2)).div hsinc one_ne_zero
    rw [div_one] at h1
    exact h1.const_sub 1
  refine hquot.congr' ?_
  have hne : ∀ᶠ N : ℕ in atTop, Real.sinc (Real.pi * u / N) ^ 2 ≠ 0 :=
    hsinc.eventually_ne one_ne_zero
  filter_upwards [hne, eventually_ne_atTop 0] with N hs hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [determinantalTwoPoint_eq, sub_div, div_self (pow_ne_zero 2 hN'),
    ← div_pow ‖dysonKernel N (x + 2 * Real.pi * u / N) x‖,
    ← scaled_norm_mul_sinc N hN x u, mul_div_cancel_right₀ _ hs]

theorem circularEnsemble_pairCorrelation_limit (x u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun N : ℕ => determinantalTwoPoint N (x + 2 * Real.pi * u / N) x / (N : ℝ) ^ 2)
      atTop (𝓝 (1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2)) := by
  rw [← Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu)]
  exact tendsto_determinantalTwoPoint_sinc x u

theorem circularEnsemble_coincident_limit (x : ℝ) :
    Tendsto (fun N : ℕ => determinantalTwoPoint N x x / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  simp only [determinantalTwoPoint_self, zero_div]
  exact tendsto_const_nhds

theorem pairCorrelationLimit_mem_Ioc (u : ℝ) (hu : u ≠ 0) :
    1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  have ha : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
  have h : (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    exact sq_lt_sq.mpr (Real.abs_sin_lt_abs ha)
  exact ⟨sub_pos.mpr h, sub_le_self _ (sq_nonneg _)⟩

theorem pairCorrelationLimit_levelRepulsion :
    Tendsto (fun u : ℝ => 1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous fun u : ℝ => 1 - Real.sinc (Real.pi * u) ^ 2 :=
    continuous_const.sub ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)
  have h := hc.tendsto 0
  simp only [mul_zero, Real.sinc_zero, one_pow, sub_self] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu)]

assert_no_sorry dysonWeight_eq_det_kernelMatrix
assert_no_sorry dysonKernel_reproducing
assert_no_sorry determinantalTwoPoint_eq_sin
assert_no_sorry circularEnsemble_pairCorrelation_limit
assert_no_sorry circularEnsemble_coincident_limit
assert_no_sorry pairCorrelationLimit_mem_Ioc
assert_no_sorry pairCorrelationLimit_levelRepulsion
assert_pure_kernel dysonWeight_eq_det_kernelMatrix
assert_pure_kernel dysonKernel_reproducing
assert_pure_kernel determinantalTwoPoint_eq_sin
assert_pure_kernel circularEnsemble_pairCorrelation_limit
assert_pure_kernel circularEnsemble_coincident_limit
assert_pure_kernel pairCorrelationLimit_mem_Ioc
assert_pure_kernel pairCorrelationLimit_levelRepulsion

end PhysProof.RiemannHypothesis.CircularEnsemble
