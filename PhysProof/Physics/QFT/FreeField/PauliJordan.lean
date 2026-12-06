import PhysProof.Physics.QFT.FreeField.ScalarMassShell
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import PhysProof.Util.AssertPureKernel

/-! The mass-shell distribution behind free-scalar locality — This module constructs the positive-frequency mass-shell functional and its imaginary part as continuous real-linear. -/

noncomputable section

open MeasureTheory FourierTransform
open scoped ComplexConjugate

namespace PhysProof.PauliJordan

abbrev Position := EuclideanSpace ℝ (Fin 4)
abbrev Momentum := EuclideanSpace ℝ (Fin 3)

def restrictionCLM (m : ℝ) (hm : 0 < m) :
    SchwartzSpace4 →L[ℝ] SchwartzMap Momentum ℂ :=
  ((SchwartzMap.compCLM ℂ (massShellEmbed_hasTemperateGrowth m hm)
      (massShellEmbed_polynomialBound m hm)).restrictScalars ℝ).comp
    (((fourierInvCLM ℂ (SchwartzMap Position ℂ)).restrictScalars ℝ).comp
      (SchwartzMap.postcompCLM Complex.ofRealCLM))

@[simp] theorem restrictionCLM_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    restrictionCLM m hm f = massShellRestrictionSchwartz m hm f := rfl

def positiveFrequency (m : ℝ) (hm : 0 < m) : SchwartzSpace4 →L[ℝ] ℂ :=
  ((SchwartzMap.integralCLM ℂ (massShellMeasure m hm)).restrictScalars ℝ).comp
    (restrictionCLM m hm)

def distribution (m : ℝ) (hm : 0 < m) : SchwartzSpace4 →L[ℝ] ℝ :=
  (2 : ℝ) • (Complex.imCLM.comp (positiveFrequency m hm))

theorem restriction_integrable (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Integrable (massShellRestrictionFn m hm f) (massShellMeasure m hm) := by
  have h := (massShellRestrictionSchwartz m hm f).integrable (μ := massShellMeasure m hm)
  have hfun : (⇑(massShellRestrictionSchwartz m hm f) : Momentum → ℂ) =
      massShellRestrictionFn m hm f := funext (massShellRestrictionSchwartz_eq m hm f)
  simpa only [hfun] using h

@[simp] theorem positiveFrequency_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    positiveFrequency m hm f =
      ∫ p, massShellRestrictionFn m hm f p ∂massShellMeasure m hm := by
  change (∫ p, massShellRestrictionSchwartz m hm f p ∂massShellMeasure m hm) = _
  simp only [massShellRestrictionSchwartz_eq]

@[simp] theorem distribution_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    distribution m hm f =
      2 * (∫ p, massShellRestrictionFn m hm f p ∂massShellMeasure m hm).im := by
  simp [distribution, positiveFrequency_apply]

theorem distribution_eq_integral_im (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    distribution m hm f =
      ∫ p, 2 * (massShellRestrictionFn m hm f p).im ∂massShellMeasure m hm := by
  rw [distribution_apply, integral_const_mul]
  congr 1
  exact (Complex.imCLM.integral_comp_comm (restriction_integrable m hm f)).symm

def lorentzPullback (Λ : RestrictedLorentzGroup) : SchwartzSpace4 →L[ℝ] SchwartzSpace4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (PoincareFourierAction.lorentzEuclidean Λ).symm

@[simp] theorem lorentzPullback_apply (Λ : RestrictedLorentzGroup)
    (f : SchwartzSpace4) (x : Position) :
    lorentzPullback Λ f x = f ((PoincareFourierAction.lorentzEuclidean Λ).symm x) := by
  simp [lorentzPullback]

theorem massShellEmbed_eq_shell (m : ℝ) (hm : 0 < m) :
    massShellEmbed m hm = MassShellLorentz.shell m := by
  funext p
  ext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem restriction_lorentzPullback (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (lorentzPullback Λ f) p =
      massShellRestrictionFn m hm f
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p) := by
  have hFourier (q : SchwartzSpace4) (z : Position) :
      fourierInv (toComplexSchwartz q) z = fourierInv (fun x => (q x : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  rw [hFourier, hFourier]
  have hfun : (fun x => (lorentzPullback Λ f x : ℂ)) =
      fun x => (f ((PoincareFourierAction.lorentzEuclidean Λ).symm (x - 0)) : ℂ) := by
    funext x
    simp
  rw [hfun, PoincareFourierAction.fourierInv_comp_inverse_affine
    (PoincareFourierAction.lorentzEuclidean Λ)
    (PoincareFourierAction.lorentzEuclidean_measurePreserving Λ)
    (0 : Position) (massShellEmbed m hm p) (fun x => (f x : ℂ))]
  simp only [inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul]
  apply congrArg (fourierInv (fun x : Position => (f x : ℂ)))
  rw [PoincareFourierAction.lorentzEuclidean_adjoint_apply, massShellEmbed_eq_shell]
  exact (MassShellLorentz.shell_shellMap m hm
    (MassShellLorentz.transposeLorentz Λ) p).symm

theorem positiveFrequency_lorentzPullback (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (f : SchwartzSpace4) :
    positiveFrequency m hm (lorentzPullback Λ f) = positiveFrequency m hm f := by
  simp only [positiveFrequency_apply, restriction_lorentzPullback]
  exact (MassShellLorentz.measurePreserving_shellMap m hm
    (MassShellLorentz.transposeLorentz Λ)).integral_comp
      (MassShellLorentz.shellHomeomorph m hm
        (MassShellLorentz.transposeLorentz Λ)).measurableEmbedding _

theorem distribution_lorentzPullback (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (f : SchwartzSpace4) :
    distribution m hm (lorentzPullback Λ f) = distribution m hm f := by
  change 2 * (positiveFrequency m hm (lorentzPullback Λ f)).im =
    2 * (positiveFrequency m hm f).im
  rw [positiveFrequency_lorentzPullback]

def reflect : SchwartzSpace4 →L[ℝ] SchwartzSpace4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ (E := Position)).toContinuousLinearEquiv

@[simp] theorem reflect_apply (f : SchwartzSpace4) (x : Position) :
    reflect f x = f (-x) := by
  simp [reflect]

@[simp] theorem reflect_reflect (f : SchwartzSpace4) : reflect (reflect f) = f := by
  ext x
  simp

theorem inverseFourier_neg_eq_conj (f : SchwartzSpace4) (ξ : Position) :
    fourierInv (toComplexSchwartz f) (-ξ) =
      starRingEnd ℂ (fourierInv (toComplexSchwartz f) ξ) := by
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine Eq.trans ?_ (integral_conj (𝕜 := ℂ))
  refine congrArg (fun F : Position → ℂ => ∫ x, F x) (funext fun x => ?_)
  have hx : toComplexSchwartz f x = ((f x : ℝ) : ℂ) := rfl
  simp only [inner_neg_right, smul_eq_mul, map_mul, ← Complex.exp_conj,
    hx, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

theorem restriction_reflect (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (reflect f) p =
      starRingEnd ℂ (massShellRestrictionFn m hm f p) := by
  have hfun : (⇑(toComplexSchwartz (reflect f)) : Position → ℂ) =
      (⇑(toComplexSchwartz f)) ∘ (LinearIsometryEquiv.neg ℝ (E := Position)) := by
    funext x
    change ((reflect f x : ℝ) : ℂ) = ((f (-x) : ℝ) : ℂ)
    rw [reflect_apply]
  unfold massShellRestrictionFn
  rw [SchwartzMap.fourierInv_coe, hfun, Real.fourierInv_comp_linearIsometry]
  simpa only [SchwartzMap.fourierInv_coe, LinearIsometryEquiv.coe_neg] using
    inverseFourier_neg_eq_conj f (massShellEmbed m hm p)

theorem positiveFrequency_reflect (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    positiveFrequency m hm (reflect f) = starRingEnd ℂ (positiveFrequency m hm f) := by
  simp only [positiveFrequency_apply, restriction_reflect]
  exact integral_conj

theorem distribution_reflect (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    distribution m hm (reflect f) = -distribution m hm f := by
  change 2 * (positiveFrequency m hm (reflect f)).im =
    -(2 * (positiveFrequency m hm f).im)
  rw [positiveFrequency_reflect]
  simp

theorem distribution_eq_zero_of_reflect_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hf : reflect f = f) : distribution m hm f = 0 := by
  have h := distribution_reflect m hm f
  rw [hf] at h
  linarith

def complexCorrelation (f g : SchwartzSpace4) : SchwartzMap Position ℂ :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
    (toComplexSchwartz (reflect f)) (toComplexSchwartz g)

def correlation (f g : SchwartzSpace4) : SchwartzSpace4 :=
  SchwartzMap.postcompCLM Complex.reCLM (complexCorrelation f g)

theorem correlation_integrable (f g : SchwartzSpace4) (z : Position) :
    Integrable (fun x => f (-x) * g (z - x)) := by
  let h : SchwartzSpace4 := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
    (reflect f) (SchwartzMap.compSubConstCLM ℝ z (reflect g))
  have hfun : (⇑h : Position → ℝ) = fun x => f (-x) * g (z - x) := by
    funext x
    simp [h, SchwartzMap.pairing_apply_apply, neg_sub]
  simpa only [hfun] using h.integrable (μ := volume)

theorem complexCorrelation_apply (f g : SchwartzSpace4) (z : Position) :
    complexCorrelation f g z = ((∫ x, f (-x) * g (z - x) : ℝ) : ℂ) := by
  rw [complexCorrelation, SchwartzMap.convolution_apply, convolution_def]
  calc
    _ = ∫ x, ((f (-x) * g (z - x) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with x
      change ((reflect f x : ℝ) : ℂ) * ((g (z - x) : ℝ) : ℂ) = _
      rw [reflect_apply, Complex.ofReal_mul]
    _ = _ := integral_complex_ofReal

@[simp] theorem correlation_apply (f g : SchwartzSpace4) (z : Position) :
    correlation f g z = ∫ x, f (-x) * g (z - x) := by
  change (complexCorrelation f g z).re = _
  rw [complexCorrelation_apply]
  rfl

theorem toComplex_correlation (f g : SchwartzSpace4) :
    toComplexSchwartz (correlation f g) = complexCorrelation f g := by
  ext z
  change ((correlation f g z : ℝ) : ℂ) = _
  rw [correlation_apply, complexCorrelation_apply]

theorem inverseFourier_convolution (f g : SchwartzMap Position ℂ) (ξ : Position) :
    fourierInv (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g) ξ =
      fourierInv f ξ * fourierInv g ξ := by
  change fourier (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g) (-ξ) = _
  rw [SchwartzMap.fourier_convolution]
  rfl

theorem restriction_correlation (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (correlation f g) p =
      starRingEnd ℂ (massShellRestrictionFn m hm f p) *
        massShellRestrictionFn m hm g p := by
  unfold massShellRestrictionFn
  rw [toComplex_correlation, complexCorrelation, inverseFourier_convolution]
  change massShellRestrictionFn m hm (reflect f) p * massShellRestrictionFn m hm g p = _
  rw [restriction_reflect]
  rfl

theorem correlation_ne_zero_support (f g : SchwartzSpace4) (z : Position)
    (hz : correlation f g z ≠ 0) :
    ∃ x : Position, f x ≠ 0 ∧ g (z + x) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hz
  rw [correlation_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change f (-x) * g (z - x) = 0
  by_cases hx : f (-x) = 0
  · rw [hx, zero_mul]
  · rw [show g (z - x) = 0 by simpa only [sub_eq_add_neg] using h (-x) hx, mul_zero]

theorem correlation_spacelike (f g : SchwartzSpace4)
    (hsep : ∀ x y : Position, f x ≠ 0 → g y ≠ 0 →
      lorentzInner (WithLp.ofLp x - WithLp.ofLp y)
        (WithLp.ofLp x - WithLp.ofLp y) > 0)
    (z : Position) (hz : correlation f g z ≠ 0) :
    lorentzInner (WithLp.ofLp z) (WithLp.ofLp z) > 0 := by
  obtain ⟨x, hx, hg⟩ := correlation_ne_zero_support f g z hz
  have h := hsep x (z + x) hx hg
  have heq : WithLp.ofLp x - WithLp.ofLp (z + x) = -WithLp.ofLp z := by
    ext i
    change x i - (z i + x i) = -z i
    ring
  rw [heq] at h
  simpa [lorentzInner, Matrix.mulVec_neg] using h

theorem restriction_product_integrable (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    Integrable (fun p => starRingEnd ℂ (massShellRestrictionFn m hm f p) *
      massShellRestrictionFn m hm g p) (massShellMeasure m hm) := by
  have h := L2.integrable_inner (𝕜 := ℂ)
    ((massShellRestrictionFn_memLp m hm f).toLp (massShellRestrictionFn m hm f))
    ((massShellRestrictionFn_memLp m hm g).toLp (massShellRestrictionFn m hm g))
  apply h.congr
  filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
    (massShellRestrictionFn_memLp m hm g).coeFn_toLp] with p hf hg
  rw [hf, hg]
  simp [RCLike.inner_apply, mul_comm]

theorem restriction_inner_eq_integral (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    @inner ℂ (OneParticleSpace m hm) _
      (massShellRestriction m hm f) (massShellRestriction m hm g) =
    ∫ p, starRingEnd ℂ (massShellRestrictionFn m hm f p) *
      massShellRestrictionFn m hm g p ∂massShellMeasure m hm := by
  change @inner ℂ (Lp ℂ 2 (massShellMeasure m hm)) _
    ((massShellRestrictionFn_memLp m hm f).toLp (massShellRestrictionFn m hm f))
    ((massShellRestrictionFn_memLp m hm g).toLp (massShellRestrictionFn m hm g)) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
    (massShellRestrictionFn_memLp m hm g).coeFn_toLp] with p hf hg
  rw [hf, hg]
  simp [RCLike.inner_apply, mul_comm]

theorem distribution_correlation (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    distribution m hm (correlation f g) =
      2 * (@inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm f) (massShellRestriction m hm g)).im := by
  rw [distribution_apply, restriction_inner_eq_integral]
  simp only [restriction_correlation]

theorem antisymmetric_inner_eq_integral (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    @inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm f) (massShellRestriction m hm g) -
      @inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm g) (massShellRestriction m hm f) =
    ∫ p, (starRingEnd ℂ (massShellRestrictionFn m hm f p) * massShellRestrictionFn m hm g p -
      starRingEnd ℂ (massShellRestrictionFn m hm g p) * massShellRestrictionFn m hm f p)
      ∂massShellMeasure m hm := by
  rw [restriction_inner_eq_integral, restriction_inner_eq_integral,
    integral_sub (restriction_product_integrable m hm f g)
      (restriction_product_integrable m hm g f)]

example (f : SchwartzSpace4) : distribution 1 one_pos (reflect f) =
    -distribution 1 one_pos f := distribution_reflect 1 one_pos f

example (f g : SchwartzSpace4) :
    Integrable (fun p => starRingEnd ℂ (massShellRestrictionFn 1 one_pos f p) *
      massShellRestrictionFn 1 one_pos g p) (massShellMeasure 1 one_pos) :=
  restriction_product_integrable 1 one_pos f g

example (f g : SchwartzSpace4) :
    distribution 1 one_pos (correlation f g) =
      2 * (@inner ℂ (OneParticleSpace 1 one_pos) _
        (massShellRestriction 1 one_pos f) (massShellRestriction 1 one_pos g)).im :=
  distribution_correlation 1 one_pos f g

assert_pure_kernel restrictionCLM
assert_pure_kernel positiveFrequency
assert_pure_kernel distribution
assert_pure_kernel restriction_integrable
assert_pure_kernel distribution_eq_integral_im
assert_pure_kernel restriction_lorentzPullback
assert_pure_kernel positiveFrequency_lorentzPullback
assert_pure_kernel distribution_lorentzPullback
assert_pure_kernel inverseFourier_neg_eq_conj
assert_pure_kernel restriction_reflect
assert_pure_kernel distribution_reflect
assert_pure_kernel complexCorrelation
assert_pure_kernel correlation
assert_pure_kernel correlation_integrable
assert_pure_kernel complexCorrelation_apply
assert_pure_kernel toComplex_correlation
assert_pure_kernel inverseFourier_convolution
assert_pure_kernel restriction_correlation
assert_pure_kernel correlation_ne_zero_support
assert_pure_kernel correlation_spacelike
assert_pure_kernel distribution_correlation
assert_pure_kernel restriction_product_integrable
assert_pure_kernel restriction_inner_eq_integral
assert_pure_kernel antisymmetric_inner_eq_integral

end PhysProof.PauliJordan
