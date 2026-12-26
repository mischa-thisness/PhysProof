import PhysProof.Analysis.ModularTheory.ModularCrossedProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Prod
import PhysProof.Util.AssertPureKernel

/-! Spectral Projections of the Shift Group — Spectral projections of the shift generator lie in the crossed product by any flow; the dual action translates them and moves the half-line projection. -/

namespace PhysProof.Analysis.ModularTheory.CrossedProductSpectralProjection

universe u

open MeasureTheory Filter Set SchwartzMap FourierTransform
open scoped ENNReal Topology ComplexConjugate InnerProductSpace FourierTransform

open PhysProof.Analysis.ModularTheory.ModularCrossedProduct

noncomputable section

section PlancherelOps

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def fourierCLM : L2R H →L[ℂ] L2R H :=
  (Lp.fourierTransformₗᵢ ℝ H).toLinearIsometry.toContinuousLinearMap

def fourierInvCLM : L2R H →L[ℂ] L2R H :=
  (Lp.fourierTransformₗᵢ ℝ H).symm.toLinearIsometry.toContinuousLinearMap
theorem fourierCLM_mul_inv : fourierCLM H * fourierInvCLM H = 1 :=
  ContinuousLinearMap.ext fun ξ => (Lp.fourierTransformₗᵢ ℝ H).apply_symm_apply ξ
theorem fourierInvCLM_mul : fourierInvCLM H * fourierCLM H = 1 :=
  ContinuousLinearMap.ext fun ξ => (Lp.fourierTransformₗᵢ ℝ H).symm_apply_apply ξ
theorem fourierCLM_star : star (fourierCLM H) = fourierInvCLM H := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  have h := (Lp.fourierTransformₗᵢ ℝ H).inner_map_map ((Lp.fourierTransformₗᵢ ℝ H).symm ξ) η
  rw [(Lp.fourierTransformₗᵢ ℝ H).apply_symm_apply] at h
  exact h.symm
theorem fourierInvCLM_star : star (fourierInvCLM H) = fourierCLM H := by
  rw [← fourierCLM_star, star_star]

private def schwartzTranslate (s : ℝ) : 𝓢(ℝ, H) →L[ℂ] 𝓢(ℝ, H) :=
  SchwartzMap.compCLM ℂ (g := fun t : ℝ => t - s) (by fun_prop)
    ⟨1, 1 + |s|, fun x => by
      rw [pow_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have htri := abs_sub_abs_le_abs_sub x s
      nlinarith [abs_nonneg s, abs_nonneg (x - s)]⟩

private theorem lambdaShift_toLp_schwartz (s : ℝ) (f : 𝓢(ℝ, H)) :
    lambdaShift H s (f.toLp 2) = (schwartzTranslate H s f).toLp 2 := Lp.ext <| by
  have hmp := (measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving
  filter_upwards [lambdaShift_coeFn H s (f.toLp 2),
    hmp.ae_eq_comp (f.coeFn_toLp two_ne_zero),
    (schwartzTranslate H s f).coeFn_toLp two_ne_zero] with t h1 h2 h3
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, h3]
  rfl

omit [CompleteSpace H] in
private theorem fourier_schwartzTranslate (s : ℝ) (f : 𝓢(ℝ, H)) (w : ℝ) :
    (𝓕 (schwartzTranslate H s f)) w =
      Complex.exp (Complex.I * ((-(2 * Real.pi * s) * w : ℝ) : ℂ)) • (𝓕 f) w := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  change ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • f (v - s) = _
  have hsub : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • f (v - s)) =
      ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪u + s, w⟫_ℝ) * Complex.I) • f u := by
    rw [← integral_sub_right_eq_self (fun u : ℝ =>
      Complex.exp (↑(-2 * Real.pi * ⟪u + s, w⟫_ℝ) * Complex.I) • f u) s]
    congr 1; funext u; rw [sub_add_cancel]
  rw [hsub]
  have hsplit : ∀ u : ℝ,
      Complex.exp (↑(-2 * Real.pi * ⟪u + s, w⟫_ℝ) * Complex.I) • f u =
        Complex.exp (Complex.I * ((-(2 * Real.pi * s) * w : ℝ) : ℂ)) •
          (Complex.exp (↑(-2 * Real.pi * ⟪u, w⟫_ℝ) * Complex.I) • f u) := fun u => by
    rw [smul_smul, ← Complex.exp_add]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_smul]

omit [CompleteSpace H] in
private theorem fourierInv_schwartzTranslate (c : ℝ) (f : 𝓢(ℝ, H)) (w : ℝ) :
    (𝓕⁻ (schwartzTranslate H c f)) w =
      Complex.exp (Complex.I * (((2 * Real.pi * c) * w : ℝ) : ℂ)) • (𝓕⁻ f) w := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq', Real.fourierInv_eq']
  change ∫ v : ℝ, Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • f (v - c) = _
  have hsub : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • f (v - c)) =
      ∫ u : ℝ, Complex.exp (↑(2 * Real.pi * ⟪u + c, w⟫_ℝ) * Complex.I) • f u := by
    rw [← integral_sub_right_eq_self (fun u : ℝ =>
      Complex.exp (↑(2 * Real.pi * ⟪u + c, w⟫_ℝ) * Complex.I) • f u) c]
    congr 1; funext u; rw [sub_add_cancel]
  rw [hsub]
  have hsplit : ∀ u : ℝ,
      Complex.exp (↑(2 * Real.pi * ⟪u + c, w⟫_ℝ) * Complex.I) • f u =
        Complex.exp (Complex.I * (((2 * Real.pi * c) * w : ℝ) : ℂ)) •
          (Complex.exp (↑(2 * Real.pi * ⟪u, w⟫_ℝ) * Complex.I) • f u) := fun u => by
    rw [smul_smul, ← Complex.exp_add]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_smul]
theorem fourierCLM_comp_lambdaShift (s : ℝ) :
    fourierCLM H * lambdaShift H s = dualPhase H (-(2 * Real.pi * s)) * fourierCLM H := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) ξ
    (isClosed_eq (fourierCLM H * lambdaShift H s).continuous
      (dualPhase H (-(2 * Real.pi * s)) * fourierCLM H).continuous) fun f => ?_
  change fourierCLM H (lambdaShift H s (f.toLp 2)) =
    dualPhase H (-(2 * Real.pi * s)) (fourierCLM H (f.toLp 2))
  rw [lambdaShift_toLp_schwartz]
  change 𝓕 ((schwartzTranslate H s f).toLp 2) =
    dualPhase H (-(2 * Real.pi * s)) (𝓕 (f.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 (schwartzTranslate H s f)).coeFn_toLp two_ne_zero,
    dualPhase_coeFn H (-(2 * Real.pi * s)) ((𝓕 f).toLp 2),
    (𝓕 f).coeFn_toLp two_ne_zero] with w h1 h2 h3
  rw [h1, h2, h3]
  exact fourier_schwartzTranslate H s f w
theorem fourierCLM_conj_lambdaShift (s : ℝ) :
    fourierCLM H * lambdaShift H s * fourierInvCLM H = dualPhase H (-(2 * Real.pi * s)) := by
  rw [fourierCLM_comp_lambdaShift, mul_assoc, fourierCLM_mul_inv, mul_one]
theorem fourierInvCLM_comp_lambdaShift (c : ℝ) :
    fourierInvCLM H * lambdaShift H c = dualPhase H (2 * Real.pi * c) * fourierInvCLM H := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) ξ
    (isClosed_eq (fourierInvCLM H * lambdaShift H c).continuous
      (dualPhase H (2 * Real.pi * c) * fourierInvCLM H).continuous) fun f => ?_
  change fourierInvCLM H (lambdaShift H c (f.toLp 2)) =
    dualPhase H (2 * Real.pi * c) (fourierInvCLM H (f.toLp 2))
  rw [lambdaShift_toLp_schwartz]
  change 𝓕⁻ ((schwartzTranslate H c f).toLp 2) =
    dualPhase H (2 * Real.pi * c) (𝓕⁻ (f.toLp 2))
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕⁻ (schwartzTranslate H c f)).coeFn_toLp two_ne_zero,
    dualPhase_coeFn H (2 * Real.pi * c) ((𝓕⁻ f).toLp 2),
    (𝓕⁻ f).coeFn_toLp two_ne_zero] with w h1 h2 h3
  rw [h1, h2, h3]
  exact fourierInv_schwartzTranslate H c f w
theorem fourierCLM_conj_dualPhase (c : ℝ) :
    fourierCLM H * dualPhase H (2 * Real.pi * c) * fourierInvCLM H = lambdaShift H c := by
  rw [mul_assoc, ← fourierInvCLM_comp_lambdaShift, ← mul_assoc, fourierCLM_mul_inv, one_mul]

private theorem memLp_mulSchwartz (φ : 𝓢(ℝ, ℂ)) (ξ : L2R H) :
    MemLp (fun x => φ x • ξ x) 2 (volume : Measure ℝ) :=
  (Lp.memLp ξ).of_le_mul (φ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ξ))
    (Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ φ x) (norm_nonneg _))

private def mulSchwartz (φ : 𝓢(ℝ, ℂ)) : L2R H →L[ℂ] L2R H :=
  let C : ℝ := SchwartzMap.seminorm ℂ 0 0 φ
  have hC : 0 ≤ C := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) φ
  LinearMap.mkContinuous
    { toFun := fun ξ => (memLp_mulSchwartz H φ ξ).toLp _
      map_add' := fun ξ η => Lp.ext <| by
        filter_upwards [(memLp_mulSchwartz H φ (ξ + η)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulSchwartz H φ ξ).toLp _) ((memLp_mulSchwartz H φ η).toLp _),
          (memLp_mulSchwartz H φ ξ).coeFn_toLp, (memLp_mulSchwartz H φ η).coeFn_toLp,
          Lp.coeFn_add ξ η] with x h1 h2 h3 h4 h5
        simp only [h1, h2, Pi.add_apply, h3, h4, h5, smul_add]
      map_smul' := fun a ξ => Lp.ext <| by
        filter_upwards [(memLp_mulSchwartz H φ (a • ξ)).coeFn_toLp,
          Lp.coeFn_smul a ((memLp_mulSchwartz H φ ξ).toLp _),
          (memLp_mulSchwartz H φ ξ).coeFn_toLp, Lp.coeFn_smul a ξ] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    C fun ξ => by
      change ‖(memLp_mulSchwartz H φ ξ).toLp _‖ ≤ C * ‖ξ‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hmono : eLpNorm (fun x => φ x • ξ x) 2 (volume : Measure ℝ) ≤
          ENNReal.ofReal C * eLpNorm ξ 2 (volume : Measure ℝ) := by
        rw [← Real.eNorm_eq_ofReal hC, ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae
          (φ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ξ))
          (Eventually.of_forall fun x => ?_)
        rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ φ x) (norm_nonneg _)
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ξ)) hmono
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htr

private theorem mulSchwartz_coeFn (φ : 𝓢(ℝ, ℂ)) (ξ : L2R H) :
    (mulSchwartz H φ ξ : ℝ → H) =ᵐ[volume] fun x => φ x • ξ x :=
  (memLp_mulSchwartz H φ ξ).coeFn_toLp

private theorem inner_mulSchwartz_eq (φ : 𝓢(ℝ, ℂ)) (η ξ : L2R H) :
    ⟪η, mulSchwartz H φ ξ⟫_ℂ =
      ∫ s : ℝ, (𝓕⁻ φ : 𝓢(ℝ, ℂ)) s * ⟪η, dualPhase H (-(2 * Real.pi * s)) ξ⟫_ℂ := by
  let ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ φ
  have hinv : ∀ x : ℝ, φ x = ∫ s : ℝ,
      Complex.exp (Complex.I * ((-(2 * Real.pi * s) * x : ℝ) : ℂ)) * ψ s := fun x => by
    have h1 := congrArg (fun g : 𝓢(ℝ, ℂ) => g x)
      (FourierTransform.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) φ)
    rw [← h1, SchwartzMap.fourier_coe, Real.fourier_eq']
    congr 1; funext s
    rw [smul_eq_mul]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  have hprod : Integrable (Function.uncurry fun x s : ℝ =>
      (Complex.exp (Complex.I * ((-(2 * Real.pi * s) * x : ℝ) : ℂ)) * ψ s) *
        ⟪η x, ξ x⟫_ℂ) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have h1 : Integrable (fun x : ℝ => ‖⟪η x, ξ x⟫_ℂ‖) (volume : Measure ℝ) :=
      (L2.integrable_inner η ξ).norm
    have h2 : Integrable (fun s : ℝ => ‖ψ s‖) (volume : Measure ℝ) := ψ.integrable.norm
    have hbase : Integrable (fun p : ℝ × ℝ => ‖⟪η p.1, ξ p.1⟫_ℂ‖ * ‖ψ p.2‖)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := h1.mul_prod h2
    refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hexp_c : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * ((-(2 * Real.pi * p.2) * p.1 : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_snd).neg.mul continuous_fst)))
      have hphi : AEStronglyMeasurable (fun p : ℝ × ℝ => ψ p.2)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        ψ.continuous.aestronglyMeasurable.comp_snd
      have hinn : AEStronglyMeasurable (fun p : ℝ × ℝ => ⟪η p.1, ξ p.1⟫_ℂ)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        (L2.integrable_inner η ξ).aestronglyMeasurable.comp_fst
      exact (hexp_c.aestronglyMeasurable.mul hphi).mul hinn
    · dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
  rw [L2.inner_def]
  have hL : (∫ x : ℝ, ⟪η x, mulSchwartz H φ ξ x⟫_ℂ) =
      ∫ x : ℝ, ∫ s : ℝ,
        (Complex.exp (Complex.I * ((-(2 * Real.pi * s) * x : ℝ) : ℂ)) * ψ s) *
          ⟪η x, ξ x⟫_ℂ := by
    refine integral_congr_ae <| (mulSchwartz_coeFn H φ ξ).mono fun x hx => ?_
    dsimp only at hx ⊢
    rw [hx, inner_smul_right, hinv x, ← integral_mul_const]
  rw [hL, integral_integral_swap hprod]
  congr 1; funext s
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae <| (dualPhase_coeFn H (-(2 * Real.pi * s)) ξ).mono fun x hx => ?_
  dsimp only at hx ⊢
  rw [hx, inner_smul_right]
  ring

private theorem mulSchwartz_comm_of_comm_dualPhase (Z : L2R H →L[ℂ] L2R H)
    (hZ : ∀ p : ℝ, dualPhase H p * Z = Z * dualPhase H p) (φ : 𝓢(ℝ, ℂ)) :
    mulSchwartz H φ * Z = Z * mulSchwartz H φ := by
  refine ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => ?_
  change ⟪η, mulSchwartz H φ (Z ξ)⟫_ℂ = ⟪η, Z (mulSchwartz H φ ξ)⟫_ℂ
  rw [inner_mulSchwartz_eq]
  have hstep : ∀ s : ℝ,
      ⟪η, dualPhase H (-(2 * Real.pi * s)) (Z ξ)⟫_ℂ =
        ⟪star Z η, dualPhase H (-(2 * Real.pi * s)) ξ⟫_ℂ := fun s => by
    have hcomm := congrArg (fun T : L2R H →L[ℂ] L2R H => T ξ) (hZ (-(2 * Real.pi * s)))
    change dualPhase H (-(2 * Real.pi * s)) (Z ξ) = Z (dualPhase H (-(2 * Real.pi * s)) ξ)
      at hcomm
    rw [hcomm, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simp_rw [hstep]
  rw [← inner_mulSchwartz_eq, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

private theorem l2_integrable_norm_sq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {μ : Measure ℝ} (u : Lp K 2 μ) :
    Integrable (fun x : ℝ => ‖u x‖ ^ 2) μ := by
  have h := Complex.reCLM.integrable_comp (L2.integrable_inner u u)
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm

private theorem l2_norm_sq_eq_integral {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {μ : Measure ℝ} (u : Lp K 2 μ) :
    ‖u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change Complex.reCLM (∫ x : ℝ, ⟪u x, u x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
  congr 1; funext x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm

theorem timeDomainProj_comm_of_comm_dualPhase (Z : L2R H →L[ℂ] L2R H)
    (hZ : ∀ p : ℝ, dualPhase H p * Z = Z * dualPhase H p)
    (E : Set ℝ) (hE : MeasurableSet E) :
    timeDomainProj H E hE * Z = Z * timeDomainProj H E hE := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change timeDomainProj H E hE (Z ξ) = Z (timeDomainProj H E hE ξ)
  let f₁ : ℝ → H := (Lp.aestronglyMeasurable ξ).mk ξ
  let f₂ : ℝ → H := (Lp.aestronglyMeasurable (Z ξ)).mk (Z ξ)
  have hf₁_ae : (ξ : ℝ → H) =ᵐ[volume] f₁ := (Lp.aestronglyMeasurable ξ).ae_eq_mk
  have hf₂_ae : (Z ξ : ℝ → H) =ᵐ[volume] f₂ := (Lp.aestronglyMeasurable (Z ξ)).ae_eq_mk
  have hf₁_sm : StronglyMeasurable f₁ := (Lp.aestronglyMeasurable ξ).stronglyMeasurable_mk
  have hf₂_sm : StronglyMeasurable f₂ := (Lp.aestronglyMeasurable (Z ξ)).stronglyMeasurable_mk
  have hadd : Measurable (fun x : ℝ => ‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2) :=
    (hf₁_sm.norm.measurable.pow_const 2).add (hf₂_sm.norm.measurable.pow_const 2)
  let w : ℝ → NNReal := fun x => Real.toNNReal (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2)
  have hw_coe : ∀ x : ℝ, (w x : ℝ) = ‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2 := fun x =>
    Real.coe_toNNReal _ (by positivity)
  have hw_meas : Measurable w := measurable_real_toNNReal.comp hadd
  let ν : Measure ℝ := (volume : Measure ℝ).withDensity (fun x => (w x : ℝ≥0∞))
  have hw_int : Integrable (fun x => (w x : ℝ)) (volume : Measure ℝ) := by
    refine ((l2_integrable_norm_sq ξ).add (l2_integrable_norm_sq (Z ξ))).congr ?_
    filter_upwards [hf₁_ae, hf₂_ae] with x h1x h2x
    rw [hw_coe x]; change ‖ξ x‖ ^ 2 + ‖(Z ξ) x‖ ^ 2 = ‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2
    rw [h1x, h2x]
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnn : (fun x => (w x : ℝ≥0∞)) = fun x => ENNReal.ofReal (w x : ℝ) := by
      funext x; exact (ENNReal.ofReal_eq_coe_nnreal (w x).val_nonneg).symm
    rw [hnn, ← ofReal_integral_eq_lintegral_ofReal hw_int
      (Eventually.of_forall fun x => (w x).val_nonneg)]
    exact ENNReal.ofReal_lt_top
  let gfun : ℝ → ℂ := E.indicator (fun _ => (1 : ℂ))
  have hg_mem : MemLp gfun 2 ν :=
    MemLp.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [gfun, hx])
  let gLp : Lp ℂ 2 ν := hg_mem.toLp gfun
  have hdiff_zero : ‖timeDomainProj H E hE (Z ξ) - Z (timeDomainProj H E hE ξ)‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    rw [zero_add]
    have hden_pos : 0 < 1 + ‖Z‖ := by linarith [norm_nonneg Z]
    let δ : ℝ := ε / (1 + ‖Z‖)
    have hδ : 0 < δ := div_pos hε hden_pos
    have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := ν)
      ENNReal.ofNat_ne_top
    obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp (hdense gLp) δ hδ
    have hφ_norm : ‖φ.toLp 2 ν - gLp‖ < δ := by
      simpa only [SchwartzMap.toLpCLM_apply, dist_eq_norm, norm_sub_rev] using hφ
    have hdist_sq : ∀ (ζ : L2R H) (hζ : ∀ᵐ x ∂volume, ‖ζ x‖ ^ 2 ≤ (w x : ℝ)),
        ‖mulSchwartz H φ ζ - timeDomainProj H E hE ζ‖ ≤ ‖φ.toLp 2 ν - gLp‖ := fun ζ hζ => by
      have hsq : ‖mulSchwartz H φ ζ - timeDomainProj H E hE ζ‖ ^ 2 ≤ ‖φ.toLp 2 ν - gLp‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
        have hν_eq : (∫ x : ℝ, ‖(φ.toLp 2 ν - gLp) x‖ ^ 2 ∂ν) =
            ∫ x : ℝ, (w x : ℝ) * ‖φ x - gfun x‖ ^ 2 ∂volume := by
          have hcongr : (fun x : ℝ => ‖(φ.toLp 2 ν - gLp) x‖ ^ 2) =ᵐ[ν]
              fun x => ‖φ x - gfun x‖ ^ 2 := by
            filter_upwards [Lp.coeFn_sub (φ.toLp 2 ν) gLp, φ.coeFn_toLp two_ne_zero ν,
              hg_mem.coeFn_toLp] with x h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
          rw [integral_congr_ae hcongr,
            integral_withDensity_eq_integral_smul hw_meas (fun x => ‖φ x - gfun x‖ ^ 2)]
          rfl
        rw [hν_eq]
        have hvol_eq : (∫ x : ℝ, ‖(mulSchwartz H φ ζ - timeDomainProj H E hE ζ) x‖ ^ 2 ∂volume) =
            ∫ x : ℝ, ‖ζ x‖ ^ 2 * ‖φ x - gfun x‖ ^ 2 ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (mulSchwartz H φ ζ) (timeDomainProj H E hE ζ),
            mulSchwartz_coeFn H φ ζ, timeDomainProj_coeFn H E hE ζ] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
          have hsub : φ x • ζ x - E.indicator (↑ζ) x = (φ x - gfun x) • ζ x := by
            by_cases hx : x ∈ E <;> simp [gfun, hx, sub_smul]
          rw [hsub, norm_smul, mul_pow, mul_comm]
        rw [hvol_eq]
        have hintL : Integrable (fun x : ℝ => ‖ζ x‖ ^ 2 * ‖φ x - gfun x‖ ^ 2) volume := by
          refine (l2_integrable_norm_sq (mulSchwartz H φ ζ - timeDomainProj H E hE ζ)).congr ?_
          filter_upwards [Lp.coeFn_sub (mulSchwartz H φ ζ) (timeDomainProj H E hE ζ),
            mulSchwartz_coeFn H φ ζ, timeDomainProj_coeFn H E hE ζ] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
          have hsub : φ x • ζ x - E.indicator (↑ζ) x = (φ x - gfun x) • ζ x := by
            by_cases hx : x ∈ E <;> simp [gfun, hx, sub_smul]
          rw [hsub, norm_smul, mul_pow, mul_comm]
        have hintR : Integrable (fun x : ℝ => (w x : ℝ) * ‖φ x - gfun x‖ ^ 2) volume := by
          have hintν : Integrable (fun x : ℝ => ‖φ x - gfun x‖ ^ 2) ν := by
            refine (l2_integrable_norm_sq (φ.toLp 2 ν - gLp)).congr ?_
            filter_upwards [Lp.coeFn_sub (φ.toLp 2 ν) gLp, φ.coeFn_toLp two_ne_zero ν,
              hg_mem.coeFn_toLp] with x h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
          exact (integrable_withDensity_iff_integrable_smul hw_meas).mp hintν
        refine integral_mono_ae hintL hintR ?_
        filter_upwards [hζ] with x hx
        exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have h1 : ‖mulSchwartz H φ ξ - timeDomainProj H E hE ξ‖ ≤ ‖φ.toLp 2 ν - gLp‖ :=
      hdist_sq ξ (hf₁_ae.mono fun x hx => by
        rw [hw_coe x, hx]; linarith [sq_nonneg ‖f₂ x‖])
    have h2 : ‖mulSchwartz H φ (Z ξ) - timeDomainProj H E hE (Z ξ)‖ ≤ ‖φ.toLp 2 ν - gLp‖ :=
      hdist_sq (Z ξ) (hf₂_ae.mono fun x hx => by
        rw [hw_coe x, hx]; linarith [sq_nonneg ‖f₁ x‖])
    have hcomm_φ : mulSchwartz H φ (Z ξ) = Z (mulSchwartz H φ ξ) :=
      congrArg (fun T : L2R H →L[ℂ] L2R H => T ξ) (mulSchwartz_comm_of_comm_dualPhase H Z hZ φ)
    have htri : ‖timeDomainProj H E hE (Z ξ) - Z (timeDomainProj H E hE ξ)‖ ≤
        ‖timeDomainProj H E hE (Z ξ) - mulSchwartz H φ (Z ξ)‖ +
          ‖Z (mulSchwartz H φ ξ - timeDomainProj H E hE ξ)‖ := by
      have heq : timeDomainProj H E hE (Z ξ) - Z (timeDomainProj H E hE ξ) =
          (timeDomainProj H E hE (Z ξ) - mulSchwartz H φ (Z ξ)) +
            Z (mulSchwartz H φ ξ - timeDomainProj H E hE ξ) := by
        rw [map_sub, ← hcomm_φ]; abel
      rw [heq]; exact norm_add_le _ _
    have hZle := Z.le_opNorm (mulSchwartz H φ ξ - timeDomainProj H E hE ξ)
    have hrev : ‖timeDomainProj H E hE (Z ξ) - mulSchwartz H φ (Z ξ)‖ =
        ‖mulSchwartz H φ (Z ξ) - timeDomainProj H E hE (Z ξ)‖ := norm_sub_rev _ _
    calc ‖timeDomainProj H E hE (Z ξ) - Z (timeDomainProj H E hE ξ)‖
        ≤ ‖φ.toLp 2 ν - gLp‖ + ‖Z‖ * ‖φ.toLp 2 ν - gLp‖ := by
          linarith [h1, h2, htri, hZle, hrev,
            mul_le_mul_of_nonneg_left h1 (norm_nonneg Z)]
      _ = (1 + ‖Z‖) * ‖φ.toLp 2 ν - gLp‖ := by ring
      _ ≤ (1 + ‖Z‖) * δ := mul_le_mul_of_nonneg_left hφ_norm.le hden_pos.le
      _ = ε := mul_div_cancel₀ ε hden_pos.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

def frequencyProj (E : Set ℝ) (hE : MeasurableSet E) : L2R H →L[ℂ] L2R H :=
  fourierInvCLM H * timeDomainProj H E hE * fourierCLM H

def nonnegFrequencyProj : L2R H →L[ℂ] L2R H :=
  frequencyProj H (Set.Ici (0 : ℝ)) measurableSet_Ici

theorem frequencyProj_isStarProjection (E : Set ℝ) (hE : MeasurableSet E) :
    IsStarProjection (frequencyProj H E hE) := by
  obtain ⟨hidem, hsa⟩ := timeDomainProj_isStarProjection H E hE
  refine ⟨?_, ?_⟩
  · unfold frequencyProj
    calc (fourierInvCLM H * timeDomainProj H E hE * fourierCLM H) *
          (fourierInvCLM H * timeDomainProj H E hE * fourierCLM H)
        = fourierInvCLM H * timeDomainProj H E hE * (fourierCLM H * fourierInvCLM H) *
            timeDomainProj H E hE * fourierCLM H := by simp only [mul_assoc]
      _ = fourierInvCLM H * (timeDomainProj H E hE * timeDomainProj H E hE) *
            fourierCLM H := by rw [fourierCLM_mul_inv, mul_one]; simp only [mul_assoc]
      _ = fourierInvCLM H * timeDomainProj H E hE * fourierCLM H := by rw [hidem]
  · unfold frequencyProj
    rw [IsSelfAdjoint, star_mul, star_mul, fourierCLM_star, fourierInvCLM_star, hsa, mul_assoc]

theorem nonnegFrequencyProj_isStarProjection : IsStarProjection (nonnegFrequencyProj H) :=
  frequencyProj_isStarProjection H (Set.Ici (0 : ℝ)) measurableSet_Ici

theorem frequencyProj_comm_lambdaShift (E : Set ℝ) (hE : MeasurableSet E) (s : ℝ) :
    frequencyProj H E hE * lambdaShift H s = lambdaShift H s * frequencyProj H E hE := by
  unfold frequencyProj
  have h1 : fourierCLM H * lambdaShift H s = dualPhase H (-(2 * Real.pi * s)) * fourierCLM H :=
    fourierCLM_comp_lambdaShift H s
  have h2 : fourierInvCLM H * dualPhase H (-(2 * Real.pi * s)) =
      lambdaShift H s * fourierInvCLM H := by
    have h := congrArg (fun T => fourierInvCLM H * T * fourierInvCLM H) h1
    simp only [← mul_assoc, fourierInvCLM_mul, one_mul] at h
    simpa only [mul_assoc, fourierCLM_mul_inv, mul_one] using h.symm
  calc (fourierInvCLM H * timeDomainProj H E hE * fourierCLM H) * lambdaShift H s
      = fourierInvCLM H * timeDomainProj H E hE * (fourierCLM H * lambdaShift H s) := by
          simp only [mul_assoc]
    _ = fourierInvCLM H * (timeDomainProj H E hE * dualPhase H (-(2 * Real.pi * s))) *
          fourierCLM H := by rw [h1]; simp only [mul_assoc]
    _ = (fourierInvCLM H * dualPhase H (-(2 * Real.pi * s))) *
          timeDomainProj H E hE * fourierCLM H := by
          rw [timeDomainProj_comm_dualPhase]; simp only [mul_assoc]
    _ = lambdaShift H s * (fourierInvCLM H * timeDomainProj H E hE * fourierCLM H) := by
          rw [h2]; simp only [mul_assoc]

theorem dualPhase_conj_frequencyProj (c : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    dualPhase H (2 * Real.pi * c) * frequencyProj H E hE * dualPhase H (-(2 * Real.pi * c)) =
      frequencyProj H ((fun q : ℝ => q - c) ⁻¹' E)
        (hE.preimage (continuous_id.sub continuous_const).measurable) := by
  have hL : dualPhase H (2 * Real.pi * c) * fourierInvCLM H =
      fourierInvCLM H * lambdaShift H c := (fourierInvCLM_comp_lambdaShift H c).symm
  have hR : fourierCLM H * dualPhase H (-(2 * Real.pi * c)) =
      lambdaShift H (-c) * fourierCLM H := by
    have h := fourierCLM_conj_dualPhase H (-c)
    have hneg : 2 * Real.pi * -c = -(2 * Real.pi * c) := by ring
    rw [hneg] at h
    have h' := congrArg (· * fourierCLM H) h
    simpa only [mul_assoc, fourierInvCLM_mul, mul_one] using h'
  unfold frequencyProj
  calc dualPhase H (2 * Real.pi * c) *
        (fourierInvCLM H * timeDomainProj H E hE * fourierCLM H) *
        dualPhase H (-(2 * Real.pi * c))
      = (dualPhase H (2 * Real.pi * c) * fourierInvCLM H) * timeDomainProj H E hE *
          (fourierCLM H * dualPhase H (-(2 * Real.pi * c))) := by simp only [mul_assoc]
    _ = fourierInvCLM H * (lambdaShift H c * timeDomainProj H E hE * lambdaShift H (-c)) *
          fourierCLM H := by rw [hL, hR]; simp only [mul_assoc]
    _ = fourierInvCLM H * timeDomainProj H ((fun q : ℝ => q - c) ⁻¹' E)
          (hE.preimage (continuous_id.sub continuous_const).measurable) * fourierCLM H := by
          rw [lambdaShift_conj_timeDomainProj]

theorem dualPhase_conj_nonnegFrequencyProj (c : ℝ) :
    dualPhase H (2 * Real.pi * c) * nonnegFrequencyProj H * dualPhase H (-(2 * Real.pi * c)) =
      frequencyProj H (Set.Ici c) measurableSet_Ici := by
  have hset : (fun q : ℝ => q - c) ⁻¹' Set.Ici (0 : ℝ) = Set.Ici c := by
    ext q; simp
  unfold nonnegFrequencyProj
  simpa only [hset] using dualPhase_conj_frequencyProj H c (Set.Ici (0 : ℝ)) measurableSet_Ici

private theorem timeDomainProj_Ici_ne_of_ne [Nontrivial H] {c : ℝ} (hc : c ≠ 0) :
    timeDomainProj H (Set.Ici c) measurableSet_Ici ≠
      timeDomainProj H (Set.Ici (0 : ℝ)) measurableSet_Ici := by
  intro heq
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let a : ℝ := min 0 c
  let b : ℝ := max 0 c
  have hab : a < b := by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · simp [a, b, min_eq_right hlt.le, max_eq_left hlt.le, hlt]
    · simp [a, b, min_eq_left hgt.le, max_eq_right hgt.le, hgt]
  have hI : (volume : Measure ℝ) (Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  let ξ : L2R H := indicatorConstLp 2 measurableSet_Ioo hI v₀
  have hξ_pos : 0 < ‖ξ‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    have hvol : 0 < (volume : Measure ℝ).real (Ioo a b) := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
      exact sub_pos.mpr hab
    positivity
  have hsub : timeDomainProj H (Set.Ici c) measurableSet_Ici ξ -
      timeDomainProj H (Set.Ici (0 : ℝ)) measurableSet_Ici ξ = 0 := by rw [heq, sub_self]
  have hzero : ξ = 0 := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (timeDomainProj H (Set.Ici c) measurableSet_Ici ξ)
        (timeDomainProj H (Set.Ici (0 : ℝ)) measurableSet_Ici ξ),
      timeDomainProj_coeFn H (Set.Ici c) measurableSet_Ici ξ,
      timeDomainProj_coeFn H (Set.Ici (0 : ℝ)) measurableSet_Ici ξ,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo) (hμs := hI) (c := v₀),
      Lp.coeFn_zero H 2 (volume : Measure ℝ)] with q h1 h2 h3 h4 h5
    rw [hsub] at h1
    rw [h5] at h1 ⊢
    dsimp only [Pi.sub_apply] at h1
    rw [h2, h3] at h1
    by_cases hq : q ∈ Ioo a b
    · rcases lt_or_gt_of_ne hc with hlt | hgt
      · have hq1 : q ∈ Set.Ici c := le_of_lt (by simpa [a, min_eq_right hlt.le] using hq.1)
        have hq2 : q ∉ Set.Ici (0 : ℝ) := not_le.mpr (by simpa [b, max_eq_left hlt.le] using hq.2)
        rw [Set.indicator_of_mem hq1, Set.indicator_of_notMem hq2, sub_zero] at h1
        exact h1.symm
      · have hq1 : q ∉ Set.Ici c := not_le.mpr (by simpa [b, max_eq_right hgt.le] using hq.2)
        have hq2 : q ∈ Set.Ici (0 : ℝ) := le_of_lt (by simpa [a, min_eq_left hgt.le] using hq.1)
        rw [Set.indicator_of_notMem hq1, Set.indicator_of_mem hq2, zero_sub] at h1
        exact neg_eq_zero.mp h1.symm
    · rw [h4, Set.indicator_of_notMem hq]; rfl
  exact hξ_pos.ne' (by rw [hzero, norm_zero])

theorem nonnegFrequencyProj_not_dual_invariant [Nontrivial H] {c : ℝ} (hc : c ≠ 0) :
    dualPhase H (2 * Real.pi * c) * nonnegFrequencyProj H * dualPhase H (-(2 * Real.pi * c)) ≠
      nonnegFrequencyProj H := by
  rw [dualPhase_conj_nonnegFrequencyProj]
  intro heq
  apply timeDomainProj_Ici_ne_of_ne H hc
  have h := congrArg (fun T => fourierCLM H * T * fourierInvCLM H) heq
  dsimp only [frequencyProj, nonnegFrequencyProj] at h
  simp only [← mul_assoc, fourierCLM_mul_inv, one_mul] at h
  simpa only [mul_assoc, fourierCLM_mul_inv, mul_one] using h

theorem nonnegFrequencyProj_nontrivial [Nontrivial H] :
    nonnegFrequencyProj H ≠ 0 ∧ nonnegFrequencyProj H ≠ 1 := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have h := nonnegFrequencyProj_not_dual_invariant H (c := 1) one_ne_zero
    rw [h0, mul_zero, zero_mul] at h
    exact h rfl
  · have h := nonnegFrequencyProj_not_dual_invariant H (c := 1) one_ne_zero
    rw [h1, mul_one, ← dualPhase_add, add_neg_cancel, dualPhase_zero] at h
    exact h rfl

end PlancherelOps

section CrossedProductMembership

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem frequencyProj_mem_crossedProduct (A : ImplementedFlow H)
    (E : Set ℝ) (hE : MeasurableSet E) :
    frequencyProj H E hE ∈ crossedProduct A := by
  rw [← VonNeumannAlgebra.commutant_commutant (crossedProduct A),
    VonNeumannAlgebra.mem_commutant_iff]
  intro Y hY
  let Z : L2R H →L[ℂ] L2R H := fourierCLM H * Y * fourierInvCLM H
  have hZ : ∀ p : ℝ, dualPhase H p * Z = Z * dualPhase H p := fun p => by
    let s : ℝ := -(p / (2 * Real.pi))
    have hps : -(2 * Real.pi * s) = p := by
      dsimp only [s]; field_simp [Real.pi_ne_zero]
    have hYlam : lambdaShift H s * Y = Y * lambdaShift H s :=
      (mem_crossedProduct_commutant_iff A).mp hY _ (Or.inr ⟨s, rfl⟩)
    have hconj := congrArg (fun T => fourierCLM H * T * fourierInvCLM H) hYlam
    have hL : fourierCLM H * (lambdaShift H s * Y) * fourierInvCLM H = dualPhase H p * Z := by
      calc fourierCLM H * (lambdaShift H s * Y) * fourierInvCLM H
          = (fourierCLM H * lambdaShift H s * fourierInvCLM H) *
              (fourierCLM H * Y * fourierInvCLM H) := by
              simp only [mul_assoc]
              rw [← mul_assoc (fourierInvCLM H) (fourierCLM H), fourierInvCLM_mul, one_mul]
        _ = dualPhase H p * Z := by rw [fourierCLM_conj_lambdaShift, hps]
    have hR : fourierCLM H * (Y * lambdaShift H s) * fourierInvCLM H = Z * dualPhase H p := by
      calc fourierCLM H * (Y * lambdaShift H s) * fourierInvCLM H
          = (fourierCLM H * Y * fourierInvCLM H) *
              (fourierCLM H * lambdaShift H s * fourierInvCLM H) := by
              simp only [mul_assoc]
              rw [← mul_assoc (fourierInvCLM H) (fourierCLM H), fourierInvCLM_mul, one_mul]
        _ = Z * dualPhase H p := by rw [fourierCLM_conj_lambdaShift, hps]
    rw [hL, hR] at hconj
    exact hconj
  have hcomm := congrArg (fun T => fourierInvCLM H * T * fourierCLM H)
    (timeDomainProj_comm_of_comm_dualPhase H Z hZ E hE)
  have hL : fourierInvCLM H * (timeDomainProj H E hE * Z) * fourierCLM H =
      frequencyProj H E hE * Y := by
    dsimp only [Z, frequencyProj]
    simp only [mul_assoc, fourierInvCLM_mul, mul_one]
  have hR : fourierInvCLM H * (Z * timeDomainProj H E hE) * fourierCLM H =
      Y * frequencyProj H E hE := by
    dsimp only [Z, frequencyProj]
    simp only [← mul_assoc, fourierInvCLM_mul, one_mul]
  rw [hL, hR] at hcomm
  exact hcomm.symm

theorem nonnegFrequencyProj_mem_crossedProduct (A : ImplementedFlow H) :
    nonnegFrequencyProj H ∈ crossedProduct A :=
  frequencyProj_mem_crossedProduct A (Set.Ici (0 : ℝ)) measurableSet_Ici

end CrossedProductMembership

assert_pure_kernel fourierCLM_conj_lambdaShift
assert_pure_kernel fourierCLM_conj_dualPhase
assert_pure_kernel timeDomainProj_comm_of_comm_dualPhase
assert_pure_kernel frequencyProj_isStarProjection
assert_pure_kernel frequencyProj_comm_lambdaShift
assert_pure_kernel dualPhase_conj_frequencyProj
assert_pure_kernel dualPhase_conj_nonnegFrequencyProj
assert_pure_kernel nonnegFrequencyProj_not_dual_invariant
assert_pure_kernel nonnegFrequencyProj_nontrivial
assert_pure_kernel frequencyProj_mem_crossedProduct
assert_pure_kernel nonnegFrequencyProj_mem_crossedProduct

end

end PhysProof.Analysis.ModularTheory.CrossedProductSpectralProjection
