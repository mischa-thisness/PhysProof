import PhysProof.Physics.Quantum.HarmonicOscillator
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Hermite completeness — The Hermite functions phi_n of HarmonicOscillator.lean (the ladder-built oscillator eigenfunctions) form a Hilbert basis of L2(R, C) for Lebesgue measure. -/

open MeasureTheory Complex

namespace PhysProof

theorem hermiteFunction_integrable_normSq (n : ℕ) :
    Integrable (fun x : ℝ => ‖hermiteFunction n x‖ ^ 2) := by
  have h := hermiteFunction_orthonormal n n
  simp only [ite_true] at h
  have hint : Integrable
      (fun x : ℝ => starRingEnd ℂ (hermiteFunction n x) * hermiteFunction n x) :=
    Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero)
  have h2 : Integrable (fun x : ℝ => ((‖hermiteFunction n x‖ ^ 2 : ℝ) : ℂ)) := by
    refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [Complex.conj_mul']
    push_cast; ring
  exact h2.re.congr (Filter.Eventually.of_forall fun x => by
    simp only [RCLike.re_to_complex, Complex.ofReal_re])

theorem hermiteFunction_memLp_two (n : ℕ) :
    MemLp (hermiteFunction n) 2 (volume : Measure ℝ) :=
  (memLp_two_iff_integrable_sq_norm
    (hermiteFunction_smooth n).continuous.aestronglyMeasurable).2
    (hermiteFunction_integrable_normSq n)

noncomputable def hermiteL2 (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (hermiteFunction_memLp_two n).toLp (hermiteFunction n)

theorem hermiteL2_coeFn (n : ℕ) :
    (hermiteL2 n : ℝ → ℂ) =ᵐ[volume] hermiteFunction n :=
  (hermiteFunction_memLp_two n).coeFn_toLp

theorem inner_hermiteL2 (m n : ℕ) :
    inner ℂ (hermiteL2 m) (hermiteL2 n) =
      ∫ x : ℝ, starRingEnd ℂ (hermiteFunction m x) * hermiteFunction n x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hermiteL2_coeFn m, hermiteL2_coeFn n] with x hm hn
  rw [hm, hn, RCLike.inner_apply, mul_comm]

theorem orthonormal_hermiteL2 : Orthonormal ℂ hermiteL2 := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_hermiteL2, hermiteFunction_orthonormal]

end PhysProof

namespace PhysProof.HermiteCompleteness

def mulX : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun ψ x := (x : ℂ) * ψ x
  map_add' ψ χ := by funext x; simp [mul_add]
  map_smul' c ψ := by funext x; simp; ring

theorem mulX_apply (ψ : ℝ → ℂ) (x : ℝ) : mulX ψ x = (x : ℂ) * ψ x := rfl

theorem hermiteFunction_zero_eq :
    hermiteFunction 0 = fun y : ℝ =>
      ((Real.pi ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (-((y : ℂ) ^ 2 / 2)) := rfl

theorem hasDerivAt_hermiteFunction_zero (x : ℝ) :
    HasDerivAt (hermiteFunction 0) (-(x : ℂ) * hermiteFunction 0 x) x := by
  have h2 : HasDerivAt (fun y : ℝ => -((y : ℂ) ^ 2 / 2))
      (-((2 : ℕ) * (x : ℂ) ^ (2 - 1) / 2)) x :=
    ((hasDerivAt_pow 2 (x : ℂ)).comp_ofReal.div_const 2).neg
  have h3 := h2.cexp.const_mul ((Real.pi ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)
  rw [hermiteFunction_zero_eq]
  convert h3 using 1
  push_cast
  ring

theorem hermiteFunction_one_eq (x : ℝ) :
    hermiteFunction 1 x = (Real.sqrt 2 : ℂ) * (x : ℂ) * hermiteFunction 0 x := by
  have hd : deriv (hermiteFunction 0) x = -(x : ℂ) * hermiteFunction 0 x :=
    (hasDerivAt_hermiteFunction_zero x).deriv
  show (↑(1 / Real.sqrt (↑(0 + 1 : ℕ) : ℝ)) : ℂ) * creationOp (hermiteFunction 0) x = _
  have h1 : (↑(1 / Real.sqrt (↑(0 + 1 : ℕ) : ℝ)) : ℂ) = 1 := by simp
  rw [h1, one_mul]
  unfold creationOp positionOp momentumOp
  rw [hd, Complex.real_smul]
  have hs2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ by push_cast; ring]
  rw [inv_mul_eq_iff_eq_mul₀ hs2ne]
  linear_combination (-(x : ℂ) * hermiteFunction 0 x) * Complex.I_sq -
    (x : ℂ) * hermiteFunction 0 x * hs2

theorem mulX_hermiteFunction_zero :
    mulX (hermiteFunction 0) = ((Real.sqrt 2 : ℂ)⁻¹) • hermiteFunction 1 := by
  funext x
  rw [mulX_apply, Pi.smul_apply, smul_eq_mul, hermiteFunction_one_eq]
  have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  field_simp

theorem mulX_hermiteFunction_succ (n : ℕ) :
    mulX (hermiteFunction (n + 1)) =
      ((Real.sqrt (↑(n + 1) : ℝ) / Real.sqrt 2 : ℝ) : ℂ) • hermiteFunction n +
      ((Real.sqrt (↑(n + 2) : ℝ) / Real.sqrt 2 : ℝ) : ℂ) • hermiteFunction (n + 2) := by
  funext x
  have h := hermiteFunction_three_term_succ n x
  rw [mulX_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  push_cast at h ⊢
  field_simp
  linear_combination -h

theorem mulX_mem_span_succ (k : ℕ) {ψ : ℝ → ℂ}
    (hψ : ψ ∈ Submodule.span ℂ (hermiteFunction '' Set.Iic k)) :
    mulX ψ ∈ Submodule.span ℂ (hermiteFunction '' Set.Iic (k + 1)) := by
  have key : Submodule.span ℂ (hermiteFunction '' Set.Iic k) ≤
      (Submodule.span ℂ (hermiteFunction '' Set.Iic (k + 1))).comap mulX := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [Set.mem_Iic] at hj
    rw [SetLike.mem_coe, Submodule.mem_comap]
    cases j with
    | zero =>
      rw [mulX_hermiteFunction_zero]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨1, by simp only [Set.mem_Iic]; omega, rfl⟩)
    | succ n =>
      rw [mulX_hermiteFunction_succ]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨n, by simp only [Set.mem_Iic]; omega, rfl⟩))
        (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨n + 2, by simp only [Set.mem_Iic]; omega, rfl⟩))
  exact key hψ

end PhysProof.HermiteCompleteness

namespace PhysProof

open HermiteCompleteness

theorem pow_mul_gaussian_mem_span (k : ℕ) :
    (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) ∈
      Submodule.span ℂ (hermiteFunction '' Set.Iic k) := by
  induction k with
  | zero =>
    have hne : ((Real.pi ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have : (fun x : ℝ => (x : ℂ) ^ 0 * Complex.exp (-((x : ℂ) ^ 2 / 2))) =
        ((((Real.pi ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))⁻¹) • hermiteFunction 0 := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, pow_zero, one_mul]
      show _ = _ * ((↑(Real.pi ^ (-(1 : ℝ) / 4)) : ℂ) * Complex.exp (-(↑x ^ 2 / 2)))
      field_simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_image_of_mem hermiteFunction (show (0 : ℕ) ∈ Set.Iic 0 from le_refl 0)))
  | succ k ih =>
    have : (fun x : ℝ => (x : ℂ) ^ (k + 1) * Complex.exp (-((x : ℂ) ^ 2 / 2))) =
        mulX (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
      funext x; rw [mulX_apply]; ring
    rw [this]
    exact mulX_mem_span_succ k ih

end PhysProof

namespace PhysProof.HermiteCompleteness

theorem norm_cexp_mul_I (t x : ℝ) : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _

theorem integrable_cexp_mul {g : ℝ → ℂ} (hg : Integrable g) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I) * g x) := by
  refine hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_cexp_mul_I, one_mul]

theorem charFun_withDensity_ofReal {u : ℝ → ℝ} (hu : AEMeasurable u) (t : ℝ) :
    charFun ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (u x))) t =
      ∫ x : ℝ, Complex.exp (t * x * Complex.I) * ((max (u x) 0 : ℝ) : ℂ) := by
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul₀ hu.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal', Complex.real_smul, mul_comm]

theorem ae_eq_zero_of_fourier_real {h : ℝ → ℝ} (hint : Integrable h)
    (hF : ∀ t : ℝ, ∫ x : ℝ, Complex.exp (t * x * Complex.I) * (h x : ℂ) = 0) :
    h =ᵐ[volume] 0 := by
  have hmeas : AEMeasurable h := hint.aemeasurable
  have hmeas' : AEMeasurable (fun x => -h x) := hmeas.neg
  have : IsFiniteMeasure ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (h x))) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  have : IsFiniteMeasure
      ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (-h x))) :=
    isFiniteMeasure_withDensity_ofReal hint.neg.hasFiniteIntegral
  have hpos : ∀ u : ℝ → ℝ, Integrable u → ∀ t : ℝ,
      Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I) * ((max (u x) 0 : ℝ) : ℂ)) := by
    intro u hu t
    refine integrable_cexp_mul ?_ t
    refine hu.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (Complex.measurable_ofReal.comp_aemeasurable
        (hu.aemeasurable.max aemeasurable_const)).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
  have hchar : charFun ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (h x))) =
      charFun ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (-h x))) := by
    funext t
    rw [charFun_withDensity_ofReal hmeas t, charFun_withDensity_ofReal hmeas' t,
      ← sub_eq_zero, ← integral_sub (hpos h hint t) (hpos (fun x => -h x) hint.neg t)]
    rw [← hF t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_sub, ← Complex.ofReal_sub]
    congr 2
    rcases le_total (h x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  have heq := Measure.ext_of_charFun hchar
  rw [withDensity_eq_iff_of_sigmaFinite hmeas.ennreal_ofReal hmeas'.ennreal_ofReal] at heq
  filter_upwards [heq] with x hx
  simp only [Pi.zero_apply]
  rcases le_total (h x) 0 with hle | hle
  · rw [ENNReal.ofReal_eq_zero.2 hle, eq_comm, ENNReal.ofReal_eq_zero] at hx
    linarith
  · rw [ENNReal.ofReal_eq_zero.2 (by linarith : -h x ≤ 0), ENNReal.ofReal_eq_zero] at hx
    linarith

theorem ae_eq_zero_of_fourier {g : ℝ → ℂ} (hint : Integrable g)
    (hF : ∀ t : ℝ, ∫ x : ℝ, Complex.exp (t * x * Complex.I) * g x = 0) :
    g =ᵐ[volume] 0 := by
  have hFc : ∀ t : ℝ,
      ∫ x : ℝ, Complex.exp (t * x * Complex.I) * starRingEnd ℂ (g x) = 0 := by
    intro t
    have h1 : (∫ x : ℝ, Complex.exp (t * x * Complex.I) * starRingEnd ℂ (g x)) =
        starRingEnd ℂ (∫ x : ℝ, Complex.exp ((-t : ℝ) * x * Complex.I) * g x) := by
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    rw [h1, hF (-t), map_zero]
  have hcint : ∀ t : ℝ,
      Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I) * starRingEnd ℂ (g x)) :=
    fun t => integrable_cexp_mul (hint.norm.mono'
      (Complex.continuous_conj.comp_aestronglyMeasurable hint.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by simp)) t
  have hre : (fun x => (g x).re) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_fourier_real hint.re fun t => ?_
    have : (fun x : ℝ => Complex.exp (t * x * Complex.I) * (((g x).re : ℝ) : ℂ)) =
        fun x : ℝ => (1 / 2 : ℂ) * (Complex.exp (t * x * Complex.I) * g x +
          Complex.exp (t * x * Complex.I) * starRingEnd ℂ (g x)) := by
      funext x; rw [Complex.re_eq_add_conj]; ring
    rw [this, integral_const_mul, integral_add (integrable_cexp_mul hint t) (hcint t),
      hF t, hFc t, add_zero, mul_zero]
  have him : (fun x => (g x).im) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_fourier_real hint.im fun t => ?_
    have : (fun x : ℝ => Complex.exp (t * x * Complex.I) * (((g x).im : ℝ) : ℂ)) =
        fun x : ℝ => (1 / (2 * Complex.I)) * (Complex.exp (t * x * Complex.I) * g x -
          Complex.exp (t * x * Complex.I) * starRingEnd ℂ (g x)) := by
      funext x; rw [Complex.im_eq_sub_conj]; ring
    rw [this, integral_const_mul, integral_sub (integrable_cexp_mul hint t) (hcint t),
      hF t, hFc t, sub_zero, mul_zero]
  filter_upwards [hre, him] with x h1 h2
  exact Complex.ext h1 h2

theorem fourier_eq_zero_of_moments {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume)
    (hexp : ∀ c : ℝ, Integrable (fun x : ℝ => Real.exp (c * |x|) * ‖g x‖))
    (hmom : ∀ k : ℕ, ∫ x : ℝ, (x : ℂ) ^ k * g x = 0) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (t * x * Complex.I) * g x = 0 := by
  have hsum : HasSum
      (fun k : ℕ => ∫ x : ℝ, ((t * Complex.I) ^ k / (k.factorial : ℂ)) * ((x : ℂ) ^ k * g x))
      (∫ x : ℝ, Complex.exp (t * x * Complex.I) * g x) := by
    refine hasSum_integral_of_dominated_convergence
      (fun k x => |t * x| ^ k / (k.factorial : ℝ) * ‖g x‖) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact aestronglyMeasurable_const.mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg)
    · refine Filter.Eventually.of_forall fun x => le_of_eq ?_
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast, mul_one]
      rw [abs_mul, mul_pow]
      ring
    · exact Filter.Eventually.of_forall fun x => (Real.summable_pow_div_factorial _).mul_right _
    · have : (fun x : ℝ => ∑' k : ℕ, |t * x| ^ k / (k.factorial : ℝ) * ‖g x‖) =
          fun x : ℝ => Real.exp (|t| * |x|) * ‖g x‖ := by
        funext x
        rw [tsum_mul_right, ← abs_mul, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [this]
      exact hexp |t|
    · refine Filter.Eventually.of_forall fun x => ?_
      have h := (NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * x * Complex.I)).mul_right (g x)
      rw [← Complex.exp_eq_exp_ℂ] at h
      convert h using 1
      funext k
      ring
  have h0 : (fun k : ℕ =>
      ∫ x : ℝ, ((t * Complex.I) ^ k / (k.factorial : ℂ)) * ((x : ℂ) ^ k * g x)) =
        fun _ => 0 := by
    funext k
    rw [integral_const_mul, hmom k, mul_zero]
  rw [h0] at hsum
  exact hsum.unique hasSum_zero

theorem cexp_neg_sq_half_eq (x : ℝ) :
    Complex.exp (-((x : ℂ) ^ 2 / 2)) = ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; push_cast; rfl

theorem integrable_exp_mul_norm_gaussian {f : ℝ → ℂ} (hf : MemLp f 2 volume) (c : ℝ) :
    Integrable (fun x : ℝ =>
      Real.exp (c * |x|) * ‖starRingEnd ℂ (f x) * Complex.exp (-((x : ℂ) ^ 2 / 2))‖) := by
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hgauss : Integrable (fun x : ℝ => Real.exp (2 * c ^ 2) * Real.exp (-(1 / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine ((hf2.add hgauss).div_const 2).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
    exact ((Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))).norm
  · simp only [Pi.add_apply, norm_mul, norm_norm, Complex.norm_conj]
    rw [cexp_neg_sq_half_eq, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    set a := ‖f x‖
    set b := Real.exp (c * |x|) * Real.exp (-(x ^ 2 / 2))
    have hb2 : b ^ 2 ≤ Real.exp (2 * c ^ 2) * Real.exp (-(1 / 2) * x ^ 2) := by
      simp only [b]
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have habs : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (2 * c - |x|), abs_nonneg x]
    have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
    calc Real.exp (c * |x|) * (a * Real.exp (-(x ^ 2 / 2))) = a * b := by simp only [b]; ring
      _ ≤ (a ^ 2 + b ^ 2) / 2 := hab
      _ ≤ (a ^ 2 + Real.exp (2 * c ^ 2) * Real.exp (-(1 / 2) * x ^ 2)) / 2 := by linarith
      _ = _ := rfl

theorem integral_conj_mul_hermite (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    Integrable (fun x : ℝ => starRingEnd ℂ (f x) * hermiteFunction n x) ∧
      ∫ x : ℝ, starRingEnd ℂ (f x) * hermiteFunction n x = inner ℂ f (hermiteL2 n) := by
  have hae : (fun x : ℝ => inner ℂ (f x) (hermiteL2 n x)) =ᵐ[volume]
      fun x : ℝ => starRingEnd ℂ (f x) * hermiteFunction n x := by
    filter_upwards [hermiteL2_coeFn n] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  refine ⟨(L2.integrable_inner f (hermiteL2 n)).congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← L2.inner_def]

theorem integral_conj_mul_span_eq_zero (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : ∀ n, inner ℂ (hermiteL2 n) f = 0) (k : ℕ) {ψ : ℝ → ℂ}
    (hψ : ψ ∈ Submodule.span ℂ (hermiteFunction '' Set.Iic k)) :
    Integrable (fun x : ℝ => starRingEnd ℂ (f x) * ψ x) ∧
      ∫ x : ℝ, starRingEnd ℂ (f x) * ψ x = 0 := by
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨n, -, rfl⟩ := hψ
    obtain ⟨hi, he⟩ := integral_conj_mul_hermite f n
    exact ⟨hi, by rw [he, inner_eq_zero_symm.1 (hf n)]⟩
  | zero => simp
  | add ψ χ _ _ h1 h2 =>
    have e : (fun x : ℝ => starRingEnd ℂ (f x) * (ψ + χ) x) =
        fun x => starRingEnd ℂ (f x) * ψ x + starRingEnd ℂ (f x) * χ x := by
      funext x; rw [Pi.add_apply, mul_add]
    rw [e]
    exact ⟨h1.1.add h2.1, by rw [integral_add h1.1 h2.1, h1.2, h2.2, add_zero]⟩
  | smul c ψ _ h =>
    have e : (fun x : ℝ => starRingEnd ℂ (f x) * (c • ψ) x) =
        fun x => c * (starRingEnd ℂ (f x) * ψ x) := by
      funext x; rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact ⟨h.1.const_mul c, by rw [integral_const_mul, h.2, mul_zero]⟩

end PhysProof.HermiteCompleteness

namespace PhysProof

open HermiteCompleteness

theorem eq_zero_of_forall_inner_hermite_eq_zero (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : ∀ n, inner ℂ (hermiteL2 n) f = 0) : f = 0 := by
  set g : ℝ → ℂ := fun x => starRingEnd ℂ (f x) * Complex.exp (-((x : ℂ) ^ 2 / 2)) with hg
  have hmom : ∀ k : ℕ, ∫ x : ℝ, (x : ℂ) ^ k * g x = 0 := by
    intro k
    rw [← (integral_conj_mul_span_eq_zero f hf k (pow_mul_gaussian_mem_span k)).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hg]; ring
  have hexp : ∀ c : ℝ, Integrable (fun x : ℝ => Real.exp (c * |x|) * ‖g x‖) :=
    integrable_exp_mul_norm_gaussian (Lp.memLp f)
  have hg_meas : AEStronglyMeasurable g volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hg_int : Integrable g := by
    refine (integrable_norm_iff hg_meas).1 ?_
    simpa using hexp 0
  have hg0 := ae_eq_zero_of_fourier hg_int (fourier_eq_zero_of_moments hg_meas hexp hmom)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hg0] with x hx
  simp only [hg, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, or_false,
    map_eq_zero] at hx
  simpa using hx

noncomputable def hermiteBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteL2 (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_forall_inner_hermite_eq_zero f fun n => ?_
    exact (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩))

theorem hermiteBasis_apply : ⇑hermiteBasis = hermiteL2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem hermiteBasis_repr_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    hermiteBasis.repr f n = inner ℂ (hermiteL2 n) f := by
  rw [HilbertBasis.repr_apply_apply, hermiteBasis_apply]

theorem hasSum_hermite_expansion (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => inner ℂ (hermiteL2 n) f • hermiteL2 n) f := by
  have h := hermiteBasis.hasSum_repr f
  simp only [hermiteBasis_repr_apply, hermiteBasis_apply] at h
  exact h

theorem hasSum_hermite_parseval (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => inner ℂ f (hermiteL2 n) * inner ℂ (hermiteL2 n) g) (inner ℂ f g) := by
  have h := hermiteBasis.hasSum_inner_mul_inner f g
  simp only [hermiteBasis_apply] at h
  exact h

theorem dense_span_hermiteL2 :
    (Submodule.span ℂ (Set.range hermiteL2)).topologicalClosure = ⊤ := by
  have h := hermiteBasis.dense_span
  rw [hermiteBasis_apply] at h
  exact h

end PhysProof

namespace PhysProof.HermiteControls

open HermiteCompleteness

theorem hermiteL2_zero_ne_zero : hermiteL2 0 ≠ 0 := by
  intro h
  have h1 := orthonormal_hermiteL2.1 0
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem tail_orthonormal : Orthonormal ℂ (fun n : ℕ => hermiteL2 (n + 1)) :=
  orthonormal_hermiteL2.comp _ (fun _ _ h => Nat.succ_injective h)

theorem tail_not_complete :
    ¬ ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (∀ n, inner ℂ (hermiteL2 (n + 1)) f = 0) → f = 0 := by
  intro H
  refine hermiteL2_zero_ne_zero (H (hermiteL2 0) fun n => ?_)
  rw [orthonormal_iff_ite.1 orthonormal_hermiteL2]
  simp

theorem tail_orthogonal_ne_bot :
    (Submodule.span ℂ (Set.range fun n : ℕ => hermiteL2 (n + 1)))ᗮ ≠ ⊥ := by
  intro h
  have hmem : hermiteL2 0 ∈
      (Submodule.span ℂ (Set.range fun n : ℕ => hermiteL2 (n + 1)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => inner ℂ u (hermiteL2 0) = 0)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨n, rfl⟩
      rw [orthonormal_iff_ite.1 orthonormal_hermiteL2]; simp
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
  rw [h, Submodule.mem_bot] at hmem
  exact hermiteL2_zero_ne_zero hmem

theorem fourier_uniqueness_fails_without_integrable :
    ¬ ∀ h : ℝ → ℝ,
      (∀ t : ℝ, ∫ x : ℝ, Complex.exp (t * x * Complex.I) * (h x : ℂ) = 0) →
        h =ᵐ[volume] 0 := by
  intro H
  have hF : ∀ t : ℝ,
      ∫ x : ℝ, Complex.exp (t * x * Complex.I) * (((fun _ : ℝ => (1 : ℝ)) x : ℝ) : ℂ) = 0 := by
    intro t
    refine integral_undef fun hi => ?_
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) := by
      refine hi.norm.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.ofReal_one, mul_one, norm_cexp_mul_I]
    rw [integrable_const_iff] at h1
    rcases h1 with h1 | h1
    · exact one_ne_zero h1
    · exact absurd (measure_lt_top (volume : Measure ℝ) Set.univ) (by simp)
  have h0 := H _ hF
  obtain ⟨x, hx⟩ := h0.exists
  exact one_ne_zero hx

example : (fun x : ℝ => (x : ℂ) ^ 1 * Complex.exp (-((x : ℂ) ^ 2 / 2))) ∈
    Submodule.span ℂ (hermiteFunction '' Set.Iic 1) :=
  pow_mul_gaussian_mem_span 1

example : (fun x : ℝ => (x : ℂ) ^ 2 * Complex.exp (-((x : ℂ) ^ 2 / 2))) ∈
    Submodule.span ℂ (hermiteFunction '' Set.Iic 2) :=
  pow_mul_gaussian_mem_span 2

example (x : ℝ) : hermiteFunction 1 x = (Real.sqrt 2 : ℂ) * (x : ℂ) * hermiteFunction 0 x :=
  hermiteFunction_one_eq x

example : hermiteBasis.repr (hermiteL2 3) 3 = 1 ∧ hermiteBasis.repr (hermiteL2 3) 2 = 0 := by
  rw [hermiteBasis_repr_apply, hermiteBasis_repr_apply,
    orthonormal_iff_ite.1 orthonormal_hermiteL2, orthonormal_iff_ite.1 orthonormal_hermiteL2]
  simp

example (n : ℕ) : hermiteBasis n = hermiteL2 n := by rw [hermiteBasis_apply]

end PhysProof.HermiteControls

namespace PhysProof
assert_no_sorry hermiteFunction_memLp_two
assert_no_sorry orthonormal_hermiteL2
assert_no_sorry pow_mul_gaussian_mem_span
assert_no_sorry eq_zero_of_forall_inner_hermite_eq_zero
assert_no_sorry hermiteBasis
assert_pure_kernel hermiteFunction_integrable_normSq
assert_pure_kernel hermiteFunction_memLp_two
assert_pure_kernel hermiteL2
assert_pure_kernel hermiteL2_coeFn
assert_pure_kernel inner_hermiteL2
assert_pure_kernel orthonormal_hermiteL2
assert_pure_kernel pow_mul_gaussian_mem_span
assert_pure_kernel eq_zero_of_forall_inner_hermite_eq_zero
assert_pure_kernel hermiteBasis
assert_pure_kernel hermiteBasis_apply
assert_pure_kernel hermiteBasis_repr_apply
assert_pure_kernel hasSum_hermite_expansion
assert_pure_kernel hasSum_hermite_parseval
assert_pure_kernel dense_span_hermiteL2
end PhysProof

namespace PhysProof.HermiteCompleteness
assert_pure_kernel mulX
assert_pure_kernel mulX_apply
assert_pure_kernel hermiteFunction_zero_eq
assert_pure_kernel norm_cexp_mul_I
assert_pure_kernel cexp_neg_sq_half_eq
assert_pure_kernel hasDerivAt_hermiteFunction_zero
assert_pure_kernel hermiteFunction_one_eq
assert_pure_kernel mulX_hermiteFunction_zero
assert_pure_kernel mulX_hermiteFunction_succ
assert_pure_kernel mulX_mem_span_succ
assert_pure_kernel integrable_cexp_mul
assert_pure_kernel charFun_withDensity_ofReal
assert_pure_kernel ae_eq_zero_of_fourier_real
assert_pure_kernel ae_eq_zero_of_fourier
assert_pure_kernel fourier_eq_zero_of_moments
assert_pure_kernel integrable_exp_mul_norm_gaussian
assert_pure_kernel integral_conj_mul_hermite
assert_pure_kernel integral_conj_mul_span_eq_zero
end PhysProof.HermiteCompleteness

namespace PhysProof.HermiteControls
assert_pure_kernel hermiteL2_zero_ne_zero
assert_pure_kernel tail_orthonormal
assert_pure_kernel tail_not_complete
assert_pure_kernel tail_orthogonal_ne_bot
assert_pure_kernel fourier_uniqueness_fails_without_integrable
end PhysProof.HermiteControls
