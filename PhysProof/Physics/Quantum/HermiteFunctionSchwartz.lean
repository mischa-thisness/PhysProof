import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.Quantum.HarmonicOscillator
import PhysProof.Util.AssertPureKernel

/-! Hermite Function Schwartz — `HarmonicOscillator.lean` defines the Hermite functions `hermiteFunction n: ℝ → ℂ` by the ladder recursion. -/

open Polynomial SchwartzMap Filter Topology
open scoped ContDiff

namespace PhysProof.Quantum.HermiteFunctionSchwartz

open PhysProof

noncomputable def gaussianFun (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2))

theorem gaussianFun_pos (x : ℝ) : 0 < gaussianFun x := Real.exp_pos _

theorem tendsto_pow_mul_gaussianFun_cocompact (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * gaussianFun x) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) (by norm_num) (k : ℝ)
  refine h.congr fun x => ?_
  rw [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg (gaussianFun_pos x).le, gaussianFun]
  congr 2
  ring

theorem tendsto_poly_mul_gaussianFun_cocompact (q : ℝ[X]) :
    Tendsto (fun x : ℝ => q.eval x * gaussianFun x) (cocompact ℝ) (𝓝 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [add_mul] using hp.add hq
  | monomial n a =>
    simpa [mul_assoc] using (tendsto_pow_mul_gaussianFun_cocompact n).const_mul a

theorem exists_bound_poly_mul_gaussianFun (q : ℝ[X]) :
    ∃ C, ∀ x : ℝ, |q.eval x| * gaussianFun x ≤ C := by
  set f : ℝ → ℝ := fun x => q.eval x * gaussianFun x with hf
  have hcont : Continuous f := by
    unfold gaussianFun at hf
    rw [hf]
    fun_prop
  have hev : ∀ᶠ x in cocompact ℝ, f x ∈ Metric.closedBall (0 : ℝ) 1 :=
    tendsto_poly_mul_gaussianFun_cocompact q (Metric.closedBall_mem_nhds 0 one_pos)
  obtain ⟨t, ht, hsub⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨M, hM⟩ := ht.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 1, fun x => ?_⟩
  have habs : |q.eval x| * gaussianFun x = ‖f x‖ := by
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianFun_pos x)]
  rw [habs]
  by_cases hx : x ∈ t
  · exact (hM x hx).trans (le_max_left _ _)
  · have := hsub hx
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_right _ _)

theorem contDiff_gaussianFun : ContDiff ℝ ∞ gaussianFun := by
  unfold gaussianFun
  fun_prop

theorem iteratedDeriv_gaussianFun (n : ℕ) (x : ℝ) :
    iteratedDeriv n gaussianFun x =
      (-1 : ℝ) ^ n * aeval x (hermite n) * gaussianFun x := by
  rw [iteratedDeriv_eq_iterate]
  exact deriv_gaussian_eq_hermite_mul_gaussian n x

theorem gaussianFun_decay (k n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n gaussianFun x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_poly_mul_gaussianFun
    (X ^ k * (hermite n).map (algebraMap ℤ ℝ))
  refine ⟨C, fun x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_gaussianFun]
  have := hC x
  rw [eval_mul, eval_pow, eval_X, eval_map_algebraMap, abs_mul, abs_pow] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (gaussianFun_pos x)]
  linarith [this, show |x| ^ k * (|aeval x (hermite n)| * gaussianFun x) =
    |x| ^ k * |aeval x (hermite n)| * gaussianFun x by ring]

noncomputable def gaussianSchwartzReal : 𝓢(ℝ, ℝ) where
  toFun := gaussianFun
  smooth' := contDiff_gaussianFun
  decay' := gaussianFun_decay

noncomputable def gaussianSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM gaussianSchwartzReal

theorem gaussianSchwartzReal_apply (x : ℝ) :
    gaussianSchwartzReal x = Real.exp (-(x ^ 2 / 2)) := rfl

theorem gaussianSchwartz_apply (x : ℝ) :
    gaussianSchwartz x = ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := rfl

theorem hasTemperateGrowth_eval (p : ℝ[X]) :
    (fun x : ℝ => p.eval x).HasTemperateGrowth := by
  have h : (fun x : ℝ => p.eval x) =
      fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
    funext fun x => eval_eq_sum_range x
  rw [h]
  fun_prop

noncomputable def polyGaussianSchwartz (p : ℝ[X]) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => p.eval x) gaussianSchwartz

theorem polyGaussianSchwartz_apply (p : ℝ[X]) (x : ℝ) :
    polyGaussianSchwartz p x = ((p.eval x * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [polyGaussianSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_eval p),
    gaussianSchwartz_apply, Complex.real_smul, Complex.ofReal_mul]

noncomputable def hermiteFunctionPoly : ℕ → ℝ[X]
  | 0 => C (Real.pi ^ (-(1 : ℝ) / 4))
  | n + 1 => C (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ *
      (C 2 * (X * hermiteFunctionPoly n) - derivative (hermiteFunctionPoly n))

private lemma I_mul_neg_I_mul (z : ℂ) : Complex.I * (-Complex.I * z) = z := by
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem hasDerivAt_poly_mul_gaussianFun (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun y => p.eval y * gaussianFun y)
      ((derivative p).eval x * gaussianFun x - x * p.eval x * gaussianFun x) x := by
  have hG : HasDerivAt gaussianFun (-x * gaussianFun x) x := by
    unfold gaussianFun
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1
      push_cast
      ring
    convert h1.exp using 1
    ring
  convert (p.hasDerivAt x).mul hG using 1
  ring

theorem hermiteFunction_eq_hermiteFunctionPoly_mul_gaussian (n : ℕ) (x : ℝ) :
    hermiteFunction n x =
      (((hermiteFunctionPoly n).eval x * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero =>
    simp only [hermiteFunction, hermiteFunctionPoly, eval_C]
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring
  | succ n ih =>
    have hfun : hermiteFunction n =
        fun y => (((hermiteFunctionPoly n).eval y * gaussianFun y : ℝ) : ℂ) :=
      funext ih
    have hderiv : deriv (hermiteFunction n) x =
        ((((derivative (hermiteFunctionPoly n)).eval x * gaussianFun x -
          x * (hermiteFunctionPoly n).eval x * gaussianFun x : ℝ)) : ℂ) := by
      rw [hfun]
      exact (hasDerivAt_poly_mul_gaussianFun _ x).ofReal_comp.deriv
    have hsq : Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_mul (by norm_num) _
    rw [show hermiteFunction (n + 1) x =
      (↑(1 / Real.sqrt (↑(n + 1) : ℝ)) : ℂ) * creationOp (hermiteFunction n) x from rfl]
    unfold creationOp positionOp momentumOp
    rw [hderiv, ih x, I_mul_neg_I_mul]
    simp only [hermiteFunctionPoly, eval_mul, eval_C, eval_sub, eval_X, Complex.real_smul]
    rw [hsq]
    unfold gaussianFun
    push_cast
    ring

theorem hermiteFunctionPoly_natDegree_leadingCoeff (n : ℕ) :
    (hermiteFunctionPoly n).natDegree = n ∧ 0 < (hermiteFunctionPoly n).leadingCoeff := by
  induction n with
  | zero =>
    simp only [hermiteFunctionPoly, natDegree_C, leadingCoeff_C, true_and]
    positivity
  | succ n ih =>
    obtain ⟨hdeg, hlc⟩ := ih
    set P := hermiteFunctionPoly n with hPdef
    have hP : P ≠ 0 := fun h => by simp [h] at hlc
    have hc : (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ ≠ 0 := by positivity
    have hA_deg : (C (2 : ℝ) * (X * P)).natDegree = n + 1 := by
      rw [natDegree_C_mul two_ne_zero, natDegree_X_mul hP, hdeg]
    have hA_lc : (C (2 : ℝ) * (X * P)).leadingCoeff = 2 * P.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, one_mul]
    have hD : (derivative P).natDegree < (C (2 : ℝ) * (X * P)).natDegree := by
      rw [hA_deg]
      exact lt_of_le_of_lt ((natDegree_derivative_le P).trans (Nat.sub_le _ _)) (by omega)
    have hB_deg := natDegree_sub_eq_left_of_natDegree_lt hD
    have hB_lc := leadingCoeff_sub_of_degree_lt (degree_lt_degree hD)
    show (C (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ * (C 2 * (X * P) - derivative P)).natDegree
        = n + 1 ∧
      0 < (C (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ * (C 2 * (X * P) - derivative P)).leadingCoeff
    rw [natDegree_C_mul hc, hB_deg, hA_deg, leadingCoeff_mul, leadingCoeff_C, hB_lc, hA_lc]
    exact ⟨rfl, mul_pos (by positivity) (mul_pos two_pos hlc)⟩

theorem hermiteFunctionPoly_ne_zero (n : ℕ) : hermiteFunctionPoly n ≠ 0 := fun h => by
  have := (hermiteFunctionPoly_natDegree_leadingCoeff n).2
  simp [h] at this

theorem hermiteFunction_eq_poly_mul_gaussian (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree = n ∧ 0 < p.leadingCoeff ∧
      ∀ x : ℝ, hermiteFunction n x = ((p.eval x * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) :=
  ⟨hermiteFunctionPoly n, (hermiteFunctionPoly_natDegree_leadingCoeff n).1,
    (hermiteFunctionPoly_natDegree_leadingCoeff n).2,
    hermiteFunction_eq_hermiteFunctionPoly_mul_gaussian n⟩

theorem eq_hermiteFunctionPoly_of_forall (n : ℕ) {q : ℝ[X]}
    (hq : ∀ x : ℝ, hermiteFunction n x = ((q.eval x * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)) :
    q = hermiteFunctionPoly n := by
  apply Polynomial.funext
  intro r
  have h1 := hq r
  rw [hermiteFunction_eq_hermiteFunctionPoly_mul_gaussian] at h1
  have h2 := Complex.ofReal_injective h1
  exact (mul_right_cancel₀ (Real.exp_pos _).ne' h2).symm

theorem existsUnique_poly_mul_gaussian (n : ℕ) :
    ∃! p : ℝ[X], ∀ x : ℝ,
      hermiteFunction n x = ((p.eval x * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) :=
  ⟨hermiteFunctionPoly n, hermiteFunction_eq_hermiteFunctionPoly_mul_gaussian n,
    fun _ hq => eq_hermiteFunctionPoly_of_forall n hq⟩

noncomputable def hermiteSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) :=
  polyGaussianSchwartz (hermiteFunctionPoly n)

@[simp]
theorem coe_hermiteSchwartz (n : ℕ) : ⇑(hermiteSchwartz n) = hermiteFunction n := by
  funext x
  rw [hermiteSchwartz, polyGaussianSchwartz_apply,
    hermiteFunction_eq_hermiteFunctionPoly_mul_gaussian]

theorem hermiteSchwartz_orthonormal (m n : ℕ) :
    ∫ x : ℝ, starRingEnd ℂ (hermiteSchwartz m x) * hermiteSchwartz n x =
      if m = n then 1 else 0 := by
  simp only [coe_hermiteSchwartz]
  exact hermiteFunction_orthonormal m n

theorem hermiteFunction_memLp (n : ℕ) (p : ENNReal) (hp : p ≠ 0) :
    MeasureTheory.MemLp (hermiteFunction n) p MeasureTheory.volume := by
  rw [← coe_hermiteSchwartz]
  exact (hermiteSchwartz n).memLp p hp MeasureTheory.volume

theorem hermiteFunction_decay (n k m : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * ‖iteratedDeriv m (hermiteFunction n) x‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := (hermiteSchwartz n).decay k m
  refine ⟨C, fun x => ?_⟩
  have := hC x
  rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, coe_hermiteSchwartz, Real.norm_eq_abs] at this

theorem norm_hermiteFunction_le_seminorm (n : ℕ) (x : ℝ) :
    ‖hermiteFunction n x‖ ≤ SchwartzMap.seminorm ℝ 0 0 (hermiteSchwartz n) := by
  have := SchwartzMap.norm_le_seminorm ℝ (hermiteSchwartz n) x
  rwa [coe_hermiteSchwartz] at this

noncomputable def hermiteLp (n : ℕ) : HO_Hilbert :=
  (hermiteSchwartz n).toLp 2 MeasureTheory.volume

theorem coeFn_hermiteLp (n : ℕ) :
    (hermiteLp n : ℝ → ℂ) =ᵐ[MeasureTheory.volume] hermiteFunction n := by
  have := (hermiteSchwartz n).coeFn_toLp (p := 2) (by norm_num) MeasureTheory.volume
  rwa [coe_hermiteSchwartz] at this

theorem hermiteLp_orthonormal : Orthonormal ℂ hermiteLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [MeasureTheory.L2.inner_def, ← hermiteFunction_orthonormal m n]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [coeFn_hermiteLp m, coeFn_hermiteLp n] with x hxm hxn
  rw [RCLike.inner_apply, hxm, hxn, mul_comm]

theorem norm_hermiteLp (n : ℕ) : ‖hermiteLp n‖ = 1 :=
  hermiteLp_orthonormal.1 n

theorem linearIndependent_hermiteLp : LinearIndependent ℂ hermiteLp :=
  hermiteLp_orthonormal.linearIndependent

theorem hermiteFunctionPoly_eq_hermite (n : ℕ) :
    hermiteFunctionPoly n =
      C (Real.pi ^ (-(1 : ℝ) / 4) / Real.sqrt (n.factorial : ℝ)) *
        ((hermite n).map (algebraMap ℤ ℝ)).comp (C (Real.sqrt 2) * X) := by
  induction n with
  | zero => simp [hermiteFunctionPoly]
  | succ n ih =>
    set H := (hermite n).map (algebraMap ℤ ℝ) with hH
    set r : ℝ[X] := C (Real.sqrt 2) * X with hr
    set a := Real.pi ^ (-(1 : ℝ) / 4) with ha
    have hmap : (hermite (n + 1)).map (algebraMap ℤ ℝ) = X * H - derivative H := by
      rw [hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
        derivative_map]
    have hdr : derivative r = C (Real.sqrt 2) := by
      rw [hr, derivative_C_mul_X]
    have hfact : Real.sqrt ((n + 1).factorial : ℝ) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_mul (by norm_num) _
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have hsn : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
    have hsf : 0 < Real.sqrt (n.factorial : ℝ) := by positivity
    have e1 : (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ * 2 * (a / Real.sqrt (n.factorial : ℝ)) =
        a / Real.sqrt ((n + 1).factorial : ℝ) * Real.sqrt 2 := by
      rw [hsq, hfact]
      field_simp
      linear_combination (-a) * h2
    have e2 : (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ * (a / Real.sqrt (n.factorial : ℝ)) *
        Real.sqrt 2 = a / Real.sqrt ((n + 1).factorial : ℝ) := by
      rw [hsq, hfact]
      field_simp
    have E1 := congrArg C e1
    have E2 := congrArg C e2
    simp only [map_mul] at E1 E2
    rw [hermiteFunctionPoly, ih, hmap, sub_comp, mul_comp, X_comp, derivative_C_mul,
      derivative_comp, hdr]
    linear_combination (X * H.comp r) * E1 - (derivative H).comp r * E2

theorem hermiteFunction_eq_hermite_mul_gaussian (n : ℕ) (x : ℝ) :
    hermiteFunction n x =
      ((Real.pi ^ (-(1 : ℝ) / 4) / Real.sqrt (n.factorial : ℝ) *
        aeval (Real.sqrt 2 * x) (hermite n) * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [hermiteFunction_eq_hermiteFunctionPoly_mul_gaussian, hermiteFunctionPoly_eq_hermite,
    eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, eval_map_algebraMap]

theorem hermiteFunction_one_apply (x : ℝ) :
    hermiteFunction 1 x =
      ((Real.pi ^ (-(1 : ℝ) / 4) * Real.sqrt 2 * x * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [hermiteFunction_eq_hermite_mul_gaussian, hermite_one]
  simp only [Nat.factorial_one, Nat.cast_one, Real.sqrt_one, div_one, aeval_X]
  push_cast
  ring

theorem hermiteSchwartz_zero_apply_zero :
    hermiteSchwartz 0 0 = ((Real.pi ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) := by
  rw [coe_hermiteSchwartz]
  simp [hermiteFunction]

theorem inner_hermiteLp_zero_one : inner ℂ (hermiteLp 0) (hermiteLp 1) = 0 :=
  hermiteLp_orthonormal.inner_eq_zero (by decide)

theorem not_exists_schwartz_eq_poly {q : ℝ[X]} (hq : q ≠ 0) :
    ¬ ∃ f : 𝓢(ℝ, ℂ), ∀ x : ℝ, f x = ((q.eval x : ℝ) : ℂ) := by
  rintro ⟨f, hf⟩
  obtain ⟨C, -, hC⟩ := f.decay 1 0
  have hdeg : 0 < (X * q).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [natDegree_X_mul hq]; omega)
  obtain ⟨x, hx⟩ := ((Polynomial.abs_tendsto_atTop hdeg).eventually_gt_atTop C).exists
  have := hC x
  rw [norm_iteratedFDeriv_zero, hf, pow_one, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at this
  rw [eval_mul, eval_X, abs_mul] at hx
  linarith

theorem not_exists_schwartz_eq_hermiteFunctionPoly (n : ℕ) :
    ¬ ∃ f : 𝓢(ℝ, ℂ), ∀ x : ℝ, f x = (((hermiteFunctionPoly n).eval x : ℝ) : ℂ) :=
  not_exists_schwartz_eq_poly (hermiteFunctionPoly_ne_zero n)

theorem not_exists_schwartz_eq_exp_sq_div_two :
    ¬ ∃ f : 𝓢(ℝ, ℝ), ∀ x : ℝ, f x = Real.exp (x ^ 2 / 2) := by
  rintro ⟨f, hf⟩
  obtain ⟨C, hC0, hC⟩ := f.decay 1 0
  have h := hC (C + 1)
  rw [norm_iteratedFDeriv_zero, hf, pow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith)] at h
  have h1 : 1 ≤ Real.exp ((C + 1) ^ 2 / 2) := Real.one_le_exp (by positivity)
  nlinarith

theorem not_unique_of_single_point :
    ¬ ∀ q : ℝ[X], hermiteFunction 0 0 = ((q.eval 0 * Real.exp (-((0 : ℝ) ^ 2 / 2)) : ℝ) : ℂ) →
      q = hermiteFunctionPoly 0 := by
  intro h
  have h' := h (hermiteFunctionPoly 0 + X) (by
    rw [hermiteFunction_eq_hermiteFunctionPoly_mul_gaussian]
    simp)
  have hX : (X : ℝ[X]) = 0 := by
    simpa using congrArg (· - hermiteFunctionPoly 0) h'
  exact X_ne_zero hX

example : (hermiteFunctionPoly 3).natDegree = 3 :=
  (hermiteFunctionPoly_natDegree_leadingCoeff 3).1

example (x : ℝ) : hermiteSchwartz 2 x = hermiteFunction 2 x := by
  rw [coe_hermiteSchwartz]

example : ‖hermiteLp 5‖ = 1 := norm_hermiteLp 5

example : MeasureTheory.MemLp (hermiteFunction 4) ⊤ MeasureTheory.volume :=
  hermiteFunction_memLp 4 ⊤ ENNReal.top_ne_zero

assert_no_sorry gaussianSchwartzReal
assert_no_sorry hermiteSchwartz
assert_no_sorry hermiteFunction_eq_poly_mul_gaussian
assert_no_sorry hermiteLp_orthonormal

assert_pure_kernel gaussianFun
assert_pure_kernel gaussianFun_pos
assert_pure_kernel tendsto_pow_mul_gaussianFun_cocompact
assert_pure_kernel tendsto_poly_mul_gaussianFun_cocompact
assert_pure_kernel exists_bound_poly_mul_gaussianFun
assert_pure_kernel contDiff_gaussianFun
assert_pure_kernel iteratedDeriv_gaussianFun
assert_pure_kernel gaussianFun_decay
assert_pure_kernel gaussianSchwartzReal
assert_pure_kernel gaussianSchwartz
assert_pure_kernel gaussianSchwartzReal_apply
assert_pure_kernel gaussianSchwartz_apply
assert_pure_kernel hasTemperateGrowth_eval
assert_pure_kernel polyGaussianSchwartz
assert_pure_kernel polyGaussianSchwartz_apply
assert_pure_kernel hermiteFunctionPoly
assert_pure_kernel hasDerivAt_poly_mul_gaussianFun
assert_pure_kernel hermiteFunction_eq_hermiteFunctionPoly_mul_gaussian
assert_pure_kernel hermiteFunctionPoly_natDegree_leadingCoeff
assert_pure_kernel hermiteFunctionPoly_ne_zero
assert_pure_kernel hermiteFunction_eq_poly_mul_gaussian
assert_pure_kernel eq_hermiteFunctionPoly_of_forall
assert_pure_kernel existsUnique_poly_mul_gaussian
assert_pure_kernel hermiteSchwartz
assert_pure_kernel coe_hermiteSchwartz
assert_pure_kernel hermiteSchwartz_orthonormal
assert_pure_kernel hermiteFunction_memLp
assert_pure_kernel hermiteFunction_decay
assert_pure_kernel norm_hermiteFunction_le_seminorm
assert_pure_kernel hermiteLp
assert_pure_kernel coeFn_hermiteLp
assert_pure_kernel hermiteLp_orthonormal
assert_pure_kernel norm_hermiteLp
assert_pure_kernel linearIndependent_hermiteLp
assert_pure_kernel hermiteFunctionPoly_eq_hermite
assert_pure_kernel hermiteFunction_eq_hermite_mul_gaussian
assert_pure_kernel hermiteFunction_one_apply
assert_pure_kernel hermiteSchwartz_zero_apply_zero
assert_pure_kernel inner_hermiteLp_zero_one
assert_pure_kernel not_exists_schwartz_eq_poly
assert_pure_kernel not_exists_schwartz_eq_hermiteFunctionPoly
assert_pure_kernel not_exists_schwartz_eq_exp_sq_div_two
assert_pure_kernel not_unique_of_single_point

end PhysProof.Quantum.HermiteFunctionSchwartz
