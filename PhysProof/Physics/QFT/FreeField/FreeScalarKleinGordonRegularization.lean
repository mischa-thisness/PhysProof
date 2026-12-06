import PhysProof.Physics.QFT.FreeField.FreeScalarLocalRealKleinGordon
import PhysProof.Physics.QFT.FreeField.PauliJordanClassicalSolution
import PhysProof.Physics.QFT.FreeField.FockAntiunitaryTranslations

/-! Smooth regularization of the actual real Klein–Gordon functional — An arbitrary one-particle Hilbert vector is paired with translated real Schwartz smearings. -/

noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology Laplacian ContDiff

namespace PhysProof.FreeScalarKleinGordonRegularization
open PauliJordan FreeScalarLocalRealKleinGordon

def spacetime (z : ClassicalParameter) : MinkowskiSpace := Fin.cons z.1 (WithLp.ofLp z.2)

def regularizedCoefficient (m : ℝ) (hm : 0 < m) (v : OneParticleSpace m hm)
    (f : SchwartzSpace4) (z : ClassicalParameter) : ℝ :=
  realFunctional m hm v (poincareActTestFn (spacetime z, (1 : SL2C)) f)

def representative (m : ℝ) (hm : 0 < m) (v : OneParticleSpace m hm) : Momentum → ℂ :=
  @CoeFun.coe (Lp ℂ 2 (massShellMeasure m hm)) (fun _ => Momentum → ℂ) Lp.instCoeFun v

def amplitude (m : ℝ) (hm : 0 < m) (v : OneParticleSpace m hm)
    (f : SchwartzSpace4) (q : ClassicalParameter) : ℂ :=
  inner ℂ ((representative m hm v) q.2) (massShellRestrictionSchwartz m hm f q.2)

theorem stronglyMeasurable_amplitude (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) :
    StronglyMeasurable (amplitude m hm v f) :=
  ((Lp.stronglyMeasurable v).comp_measurable measurable_snd).inner (𝕜 := ℂ)
    ((massShellRestrictionSchwartz m hm f).continuous.stronglyMeasurable.comp_measurable
      measurable_snd)

def weightedRestriction (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    SchwartzMap Momentum ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun p => (onShellEnergy m hm p : ℂ) ^ n)
    (massShellRestrictionSchwartz m hm f)

theorem weightedRestriction_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (n : ℕ) (p : Momentum) :
    weightedRestriction m hm f n p =
      (onShellEnergy m hm p : ℂ) ^ n * massShellRestrictionSchwartz m hm f p := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    ((Complex.ofRealCLM.hasTemperateGrowth.comp
      (onShellEnergy_hasTemperateGrowth m hm)).pow n) _ p

theorem shell_moment_integrable (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (n : ℕ) :
    Integrable (fun p => onShellEnergy m hm p ^ n *
      ‖inner ℂ ((representative m hm v) p) (massShellRestrictionSchwartz m hm f p)‖)
      (massShellMeasure m hm) := by
  let g := weightedRestriction m hm f n
  have hi := (L2.integrable_inner (𝕜 := ℂ) v (g.toLp 2 (massShellMeasure m hm))).norm
  apply hi.congr
  filter_upwards [g.coeFn_toLp 2 (massShellMeasure m hm)] with p hp
  rw [hp]
  change ‖inner ℂ ((representative m hm v) p) (weightedRestriction m hm f n p)‖ = _
  rw [weightedRestriction_apply]
  change ‖inner ℂ (representative m hm v p)
    ((onShellEnergy m hm p : ℂ) ^ n • massShellRestrictionSchwartz m hm f p)‖ = _
  rw [inner_smul_right, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (onShellEnergy_pos m hm p)]

theorem amplitude_moment_integrable (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (n : ℕ) :
    Integrable (fun q => ‖q‖ ^ n * ‖amplitude m hm v f q‖)
      (classicalShellMeasure m hm) := by
  apply (integrable_map_measure
    ((continuous_norm.pow n).stronglyMeasurable.mul
      (stronglyMeasurable_amplitude m hm v f).norm).aestronglyMeasurable
    (continuous_classicalShell m hm).aemeasurable).2
  change Integrable (fun p => ‖classicalShell m hm p‖ ^ n *
    ‖inner ℂ (representative m hm v p) (massShellRestrictionSchwartz m hm f p)‖) _
  simp_rw [norm_classicalShell]
  exact shell_moment_integrable m hm v f n

def coefficientFourier (m : ℝ) (hm : 0 < m) (v : OneParticleSpace m hm)
    (f : SchwartzSpace4) : ClassicalParameter → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar (classicalShellMeasure m hm)
    classicalPairing.toLinearMap₁₂ (amplitude m hm v f)

theorem contDiff_coefficientFourier (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (coefficientFourier m hm v f) :=
  VectorFourier.contDiff_fourierIntegral classicalPairing
    (fun n _ => amplitude_moment_integrable m hm v f n)

theorem coefficientFourier_apply (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (z : ClassicalParameter) :
    coefficientFourier m hm v f z =
      ∫ p, Complex.exp (((2 * Real.pi *
        (onShellEnergy m hm p * z.1 + inner ℝ p z.2) : ℝ) : ℂ) * Complex.I) *
          inner ℂ (representative m hm v p) (massShellRestrictionSchwartz m hm f p)
            ∂massShellMeasure m hm := by
  unfold coefficientFourier VectorFourier.fourierIntegral classicalShellMeasure
  rw [integral_map (continuous_classicalShell m hm).aemeasurable]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, classicalPairing_apply,
      classicalShell, neg_neg, amplitude, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply]
  · exact (((Real.continuous_fourierChar.comp
      ((classicalPairing.flip z).continuous.neg))).stronglyMeasurable.smul
        (stronglyMeasurable_amplitude m hm v f)).aestronglyMeasurable

theorem spacetime_shell_inner (m : ℝ) (hm : 0 < m) (z : ClassicalParameter)
    (p : Momentum) :
    inner ℝ (WithLp.toLp 2 (spacetime z)) (massShellEmbed m hm p) =
      onShellEnergy m hm p * z.1 + inner ℝ p z.2 := by
  change (∑ i : Fin 4, massShellEmbed m hm p i * spacetime z i) = _
  rw [Fin.sum_univ_succ]
  change onShellEnergy m hm p * z.1 +
    ∑ i : Fin 3, p i * z.2 i = _
  congr 1
  change (∑ i : Fin 3, p i * z.2 i) = ∑ i : Fin 3, z.2 i * p i
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem translated_restriction_ae (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z : ClassicalParameter) :
    representative m hm (massShellRestriction m hm
      (poincareActTestFn (spacetime z, (1 : SL2C)) f)) =ᵐ[massShellMeasure m hm]
      fun p => Complex.exp (((2 * Real.pi *
        (onShellEnergy m hm p * z.1 + inner ℝ p z.2) : ℝ) : ℂ) * Complex.I) *
          massShellRestrictionSchwartz m hm f p := by
  filter_upwards [(massShellRestrictionFn_memLp m hm
    (poincareActTestFn (spacetime z, (1 : SL2C)) f)).coeFn_toLp] with p hp
  change representative m hm (massShellRestriction m hm
    (poincareActTestFn (spacetime z, (1 : SL2C)) f)) p = _ at hp
  rw [hp, massShellRestrictionSchwartz_eq]
  have hFourier (q : SchwartzSpace4) (x : Position) :
      fourierInv (toComplexSchwartz q) x = fourierInv (fun y => (q y : ℂ)) x :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) x
  unfold massShellRestrictionFn
  rw [hFourier, PoincareFourierAction.fourierInv_translation, hFourier,
    spacetime_shell_inner]

theorem coefficientFourier_eq_inner (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (z : ClassicalParameter) :
    coefficientFourier m hm v f z =
      inner ℂ v (massShellRestriction m hm
        (poincareActTestFn (spacetime z, (1 : SL2C)) f)) := by
  rw [coefficientFourier_apply]
  change _ = ∫ p, inner ℂ (representative m hm v p)
    (representative m hm (massShellRestriction m hm
      (poincareActTestFn (spacetime z, (1 : SL2C)) f)) p) ∂massShellMeasure m hm
  apply integral_congr_ae
  filter_upwards [translated_restriction_ae m hm f z] with p hp
  rw [hp]
  exact (inner_smul_right (representative m hm v p)
    (massShellRestrictionSchwartz m hm f p) _).symm

theorem regularizedCoefficient_eq_re (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (z : ClassicalParameter) :
    regularizedCoefficient m hm v f z = (coefficientFourier m hm v f z).re := by
  rw [coefficientFourier_eq_inner]
  rfl

theorem contDiff_regularizedCoefficient (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (regularizedCoefficient m hm v f) := by
  simp_rw [show regularizedCoefficient m hm v f =
    Complex.reCLM ∘ coefficientFourier m hm v f from
      funext (regularizedCoefficient_eq_re m hm v f)]
  exact Complex.reCLM.contDiff.comp (contDiff_coefficientFourier m hm v f)

theorem regularizedCoefficient_bound (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (z : ClassicalParameter) :
    |regularizedCoefficient m hm v f z| ≤ ‖v‖ * ‖massShellRestriction m hm f‖ := by
  rw [regularizedCoefficient, realFunctional_apply,
    ← FockAntiunitary.oneParticleTranslation_restriction]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
    (congrArg (fun r => ‖v‖ * r)
      ((FockAntiunitary.oneParticleTranslation m hm (spacetime z)).norm_map _)))

def coordinateDirection (μ : Fin 4) : ClassicalParameter :=
  Fin.cases (1, 0) (fun i => (0, EuclideanSpace.single i 1)) μ

theorem pairing_coordinateDirection (m : ℝ) (hm : 0 < m)
    (p : Momentum) (μ : Fin 4) :
    classicalPairing (classicalShell m hm p) (coordinateDirection μ) =
      -massShellEmbed m hm p μ := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [coordinateDirection, classicalPairing_apply, classicalShell, massShellEmbed]
  · have hi : inner ℝ p (EuclideanSpace.single i (1 : ℝ)) = p i := by
      simpa only [one_mul, conj_trivial] using EuclideanSpace.inner_single_right i (1 : ℝ) p
    simp only [coordinateDirection, Fin.cases_succ, classicalPairing_apply,
      classicalShell, mul_zero, zero_add, hi]
    rfl

theorem ae_shell (m : ℝ) (hm : 0 < m) :
    ∀ᵐ q ∂classicalShellMeasure m hm, q = classicalShell m hm q.2 := by
  apply (ae_map_iff (continuous_classicalShell m hm).aemeasurable
    (isClosed_eq continuous_id
      ((continuous_classicalShell m hm).comp continuous_snd)).measurableSet).2
  exact Eventually.of_forall fun p => rfl

set_option backward.isDefEq.respectTransparency false in
theorem coefficientFourier_first (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (z : ClassicalParameter) (μ : Fin 4) :
    iteratedFDeriv ℝ 1 (coefficientFourier m hm v f) z ![coordinateDirection μ] =
      -coefficientFourier m hm v (coordinateDeriv μ f) z := by
  unfold coefficientFourier
  rw [VectorFourier.iteratedFDeriv_fourierIntegral classicalPairing
    (N := ⊤) (fun n _ => amplitude_moment_integrable m hm v f n)
    (stronglyMeasurable_amplitude m hm v f).aestronglyMeasurable (by simp)]
  rw [Real.fourierIntegral_continuousMultilinearMap_apply'
    (VectorFourier.integrable_fourierPowSMulRight classicalPairing
      (amplitude_moment_integrable m hm v f 1)
      (stronglyMeasurable_amplitude m hm v f).aestronglyMeasurable)]
  unfold VectorFourier.fourierIntegral
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_shell m hm] with q hq
  rw [hq, ← smul_neg]
  congr 1
  simp only [VectorFourier.fourierPowSMulRight_apply, Fin.prod_univ_one,
    Matrix.cons_val_zero, pow_one]
  rw [pairing_coordinateDirection]
  simp only [amplitude, classicalShell,
    massShellRestrictionSchwartz_eq, restriction_coordinateDeriv,
    smul_eq_mul, Complex.real_smul, RCLike.inner_apply]
  push_cast
  ring

set_option backward.isDefEq.respectTransparency false in
theorem coefficientFourier_second (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (z : ClassicalParameter) (μ : Fin 4) :
    iteratedFDeriv ℝ 2 (coefficientFourier m hm v f) z
      ![coordinateDirection μ, coordinateDirection μ] =
      coefficientFourier m hm v (coordinateDeriv μ (coordinateDeriv μ f)) z := by
  unfold coefficientFourier
  rw [VectorFourier.iteratedFDeriv_fourierIntegral classicalPairing
    (N := ⊤) (fun n _ => amplitude_moment_integrable m hm v f n)
    (stronglyMeasurable_amplitude m hm v f).aestronglyMeasurable (by simp)]
  rw [Real.fourierIntegral_continuousMultilinearMap_apply'
    (VectorFourier.integrable_fourierPowSMulRight classicalPairing
      (amplitude_moment_integrable m hm v f 2)
      (stronglyMeasurable_amplitude m hm v f).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [ae_shell m hm] with q hq
  rw [hq]
  congr 1
  simp only [VectorFourier.fourierPowSMulRight_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pairing_coordinateDirection]
  simp only [amplitude, classicalShell, massShellRestrictionSchwartz_eq,
    restriction_coordinateDeriv_twice,
    smul_eq_mul, Complex.real_smul, RCLike.inner_apply]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem regularizedCoefficient_second (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (z : ClassicalParameter) (μ : Fin 4) :
    iteratedFDeriv ℝ 2 (regularizedCoefficient m hm v f) z
      ![coordinateDirection μ, coordinateDirection μ] =
      regularizedCoefficient m hm v (coordinateDeriv μ (coordinateDeriv μ f)) z := by
  have he : regularizedCoefficient m hm v f = Complex.reCLM ∘ coefficientFourier m hm v f :=
    funext (regularizedCoefficient_eq_re m hm v f)
  rw [he, ContinuousLinearMap.iteratedFDeriv_comp_left _
    (contDiff_coefficientFourier m hm v f).contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)]
  change (iteratedFDeriv ℝ 2 (coefficientFourier m hm v f) z _).re = _
  rw [coefficientFourier_second, regularizedCoefficient_eq_re]

set_option backward.isDefEq.respectTransparency false in
theorem deriv_deriv_regularizedCoefficient (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (t : ℝ) (x : Momentum) :
    deriv (deriv (fun s => regularizedCoefficient m hm v f (s, x))) t =
      regularizedCoefficient m hm v (coordinateDeriv 0 (coordinateDeriv 0 f)) (t, x) := by
  let S : ℝ →L[ℝ] ClassicalParameter := ContinuousLinearMap.inl ℝ ℝ Momentum
  let F : ClassicalParameter → ℝ := fun z => regularizedCoefficient m hm v f ((0, x) + z)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_regularizedCoefficient m hm v f).comp (contDiff_const.add contDiff_id)
  have he : (fun s => regularizedCoefficient m hm v f (s, x)) = F ∘ S := by
    funext s
    simp [F, S]
  have hd := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ) ℝ =>
    A (fun _ => 1))
      (S.iteratedFDeriv_comp_right hF t (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have hid : deriv (deriv (fun s => regularizedCoefficient m hm v f (s, x))) t =
      iteratedDeriv 2 (fun s => regularizedCoefficient m hm v f (s, x)) t := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hid, iteratedDeriv, he]
  refine hd.trans ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, F,
    iteratedFDeriv_comp_add_left, S, ContinuousLinearMap.inl_apply,
    Prod.mk_add_mk, add_zero, zero_add]
  have hv : (fun _ : Fin 2 => ((1 : ℝ), (0 : Momentum))) =
      ![coordinateDirection 0, coordinateDirection 0] := by
    funext j; fin_cases j <;> rfl
  rw [hv]
  exact regularizedCoefficient_second m hm v f (t, x) 0

theorem slice_second (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (t : ℝ) (x : Momentum) (i : Fin 3) :
    iteratedFDeriv ℝ 2 (fun y => regularizedCoefficient m hm v f (t, y)) x
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] =
      regularizedCoefficient m hm v (coordinateDeriv i.succ (coordinateDeriv i.succ f)) (t, x) := by
  let S : Momentum →L[ℝ] ClassicalParameter := ContinuousLinearMap.inr ℝ ℝ Momentum
  let F : ClassicalParameter → ℝ := fun z => regularizedCoefficient m hm v f ((t, 0) + z)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_regularizedCoefficient m hm v f).comp (contDiff_const.add contDiff_id)
  have hd := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Momentum) ℝ =>
    A ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)])
      (S.iteratedFDeriv_comp_right hF x (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def,
    S, F, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at hd
  rw [hd, iteratedFDeriv_comp_add_left]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hv : (fun j : Fin 2 =>
      ((0 : ℝ), ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] j)) =
      ![coordinateDirection i.succ, coordinateDirection i.succ] := by
    funext j; fin_cases j <;> rfl
  rw [hv]
  exact regularizedCoefficient_second m hm v f (t, x) i.succ

set_option backward.isDefEq.respectTransparency false in
theorem laplacian_regularizedCoefficient (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (t : ℝ) (x : Momentum) :
    Δ (fun y => regularizedCoefficient m hm v f (t, y)) x =
      ∑ i : Fin 3, regularizedCoefficient m hm v
        (coordinateDeriv i.succ (coordinateDeriv i.succ f)) (t, x) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y : Momentum => regularizedCoefficient m hm v f (t, y))
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
  simp only [EuclideanSpace.basisFun_apply, slice_second]

theorem regularizedCoefficient_kleinGordon_test (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (z : ClassicalParameter) :
    regularizedCoefficient m hm v (kleinGordon m f) z = 0 := by
  rw [regularizedCoefficient_eq_re, coefficientFourier_apply]
  simp only [massShellRestrictionSchwartz_eq, PauliJordan.restriction_kleinGordon,
    Pi.zero_apply, inner_zero_right, mul_zero, integral_zero, Complex.zero_re]

theorem regularizedCoefficient_kleinGordon (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) (t : ℝ) (x : Momentum) :
    deriv (deriv (fun s => regularizedCoefficient m hm v f (s, x))) t -
      Δ (fun y => regularizedCoefficient m hm v f (t, y)) x +
      (2 * Real.pi * m) ^ 2 * regularizedCoefficient m hm v f (t, x) = 0 := by
  rw [deriv_deriv_regularizedCoefficient, laplacian_regularizedCoefficient]
  have he : poincareActTestFn (spacetime (t, x), (1 : SL2C)) (kleinGordon m f) =
      poincareActTestFn (spacetime (t, x), (1 : SL2C)) (coordinateDeriv 0 (coordinateDeriv 0 f)) -
      ∑ i : Fin 3, poincareActTestFn (spacetime (t, x), (1 : SL2C))
        (coordinateDeriv i.succ (coordinateDeriv i.succ f)) +
      (2 * Real.pi * m) ^ 2 • poincareActTestFn (spacetime (t, x), (1 : SL2C)) f := by
    ext y
    simp only [poincareActTestFn_apply (spacetime (t, x), (1 : SL2C)), kleinGordon,
      ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, SchwartzMap.add_apply,
      SchwartzMap.sub_apply, SchwartzMap.sum_apply, SchwartzMap.smul_apply]
  have hz := regularizedCoefficient_kleinGordon_test m hm v f (t, x)
  unfold regularizedCoefficient at hz ⊢
  rw [he, map_add, map_sub, map_sum, map_smul] at hz
  exact hz

def erodedCylinder (T r : ℝ) : Set ClassicalParameter :=
  {z | |z.1| < T - r ∧ |z.2 0 - (T + 16)| < 1 / 4 - r ∧
    |z.2 1| < 1 / 4 - r ∧ |z.2 2| < 1 / 4 - r}

theorem translated_test_support {T r : ℝ} (f : SchwartzSpace4)
    (hf : tsupport f ⊆ Metric.closedBall 0 r) {z : ClassicalParameter}
    (hz : z ∈ erodedCylinder T r) :
    Function.support (poincareActTestFn (spacetime z, (1 : SL2C)) f) ⊆
      WithLp.ofLp ⁻¹' FreeScalarFiniteTubeGeometry.tube T := by
  intro y hy
  rw [Function.mem_support, poincareActTestFn_translation_apply] at hy
  let k : Position := WithLp.toLp 2 (WithLp.ofLp y - spacetime z)
  have hk : k ∈ tsupport f := subset_tsupport f hy
  have hn : ‖k‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf hk
  have hi (i : Fin 4) : |y i - spacetime z i| ≤ r :=
    (PiLp.norm_apply_le k i).trans hn
  have h0 := abs_le.mp (hi 0)
  have h1 := abs_le.mp (hi 1)
  have h2 := abs_le.mp (hi 2)
  have h3 := abs_le.mp (hi 3)
  change -r ≤ y 0 - z.1 ∧ y 0 - z.1 ≤ r at h0
  change -r ≤ y 1 - z.2 0 ∧ y 1 - z.2 0 ≤ r at h1
  change -r ≤ y 2 - z.2 1 ∧ y 2 - z.2 1 ≤ r at h2
  change -r ≤ y 3 - z.2 2 ∧ y 3 - z.2 2 ≤ r at h3
  have hz0 := abs_lt.mp hz.1
  have hz1 := abs_lt.mp hz.2.1
  have hz2 := abs_lt.mp hz.2.2.1
  have hz3 := abs_lt.mp hz.2.2.2
  change |y 0| < T ∧ |y 1 - (T + 16)| < 1 / 4 ∧ |y 2| < 1 / 4 ∧ |y 3| < 1 / 4
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem regularizedCoefficient_eq_zero_on_cylinder (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) {T r : ℝ}
    (hvan : ∀ g : SchwartzSpace4,
      Function.support g ⊆ WithLp.ofLp ⁻¹' FreeScalarFiniteTubeGeometry.tube T →
        realFunctional m hm v g = 0)
    (f : SchwartzSpace4) (hf : tsupport f ⊆ Metric.closedBall 0 r) :
    EqOn (regularizedCoefficient m hm v f) 0 (erodedCylinder T r) := by
  intro z hz
  exact hvan _ (translated_test_support f hf hz)

theorem closed_box_margin {T : ℝ} (hT : 8 ≤ T) {a : MinkowskiSpace}
    (ha : a ∈ closure FreeScalarSeparatedCovarianceNonzero.separatedBox) :
    |a 0| + ‖FreeScalarMassiveJointSupport.spatialPart
      (a - FreeScalarFiniteTubeGeometry.tubeCenter T)‖ ≤ T - 2 := by
  have hi (i : Fin 4) :
      |a i - FreeScalarSeparatedCovarianceNonzero.separatedCenter i| ≤ 3 / 2 := by
    have hs : FreeScalarSeparatedCovarianceNonzero.separatedBox ⊆
        {x : MinkowskiSpace |
          |x i - FreeScalarSeparatedCovarianceNonzero.separatedCenter i| ≤ 3 / 2} :=
      fun x hx => (hx i).le
    exact closure_minimal hs (isClosed_le (by fun_prop) continuous_const) ha
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  norm_num [FreeScalarSeparatedCovarianceNonzero.separatedCenter,
    Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
  have hb : |a 1 - (T + 16)| ≤ |a 1 - 24| + (T - 8) := by
    calc
      _ = |(a 1 - 24) + (8 - T)| := congrArg abs (by ring)
      _ ≤ |a 1 - 24| + |8 - T| := abs_add_le _ _
      _ = _ := by rw [abs_of_nonpos (show 8 - T ≤ 0 by linarith)]; ring
  have hn := FreeScalarFiniteTubeGeometry.spatial_norm_le_l1
    (a - FreeScalarFiniteTubeGeometry.tubeCenter T)
  change ‖FreeScalarMassiveJointSupport.spatialPart
    (a - FreeScalarFiniteTubeGeometry.tubeCenter T)‖ ≤
      |a 1 - (T + 16)| + |a 2 - 0| + |a 3 - 0| at hn
  simp only [sub_zero] at hn
  linarith

theorem target_tsupport_margin {T r : ℝ} (hT : 8 ≤ T) (hr : r < 1 / 4)
    (f : SchwartzSpace4)
    (hf : Function.support f ⊆
      WithLp.ofLp ⁻¹' FreeScalarSeparatedCovarianceNonzero.separatedBox) :
    ∀ y ∈ tsupport f, |y 0| + ‖FreeScalarMassiveJointSupport.spatialPart
      (WithLp.ofLp y - FreeScalarFiniteTubeGeometry.tubeCenter T)‖ < T - r := by
  intro y hy
  have hclosed : IsClosed (WithLp.ofLp ⁻¹'
      closure FreeScalarSeparatedCovarianceNonzero.separatedBox : Set Position) :=
    isClosed_closure.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ))
  have hs : Function.support f ⊆
      WithLp.ofLp ⁻¹' closure FreeScalarSeparatedCovarianceNonzero.separatedBox :=
    fun x hx => (subset_closure (hf hx) :
      WithLp.ofLp x ∈ closure FreeScalarSeparatedCovarianceNonzero.separatedBox)
  have hc : WithLp.ofLp y ∈ closure FreeScalarSeparatedCovarianceNonzero.separatedBox :=
    closure_minimal hs hclosed hy
  have hmarg := closed_box_margin hT hc
  change |y 0| + ‖FreeScalarMassiveJointSupport.spatialPart
    (WithLp.ofLp y - FreeScalarFiniteTubeGeometry.tubeCenter T)‖ ≤ T - 2 at hmarg
  linarith

theorem erodedCylinder_nonempty {T r : ℝ} (hT : 8 ≤ T) (hr : r < 1 / 4) :
    (erodedCylinder T r).Nonempty := by
  refine ⟨(0, WithLp.toLp 2 ![T + 16, 0, 0]), ?_⟩
  change |(0 : ℝ)| < T - r ∧ |(T + 16) - (T + 16)| < 1 / 4 - r ∧
    |(0 : ℝ)| < 1 / 4 - r ∧ |(0 : ℝ)| < 1 / 4 - r
  simp only [sub_self, abs_zero]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

@[simp] theorem spacetime_zero : spacetime 0 = 0 := by
  ext i
  fin_cases i <;> rfl

theorem regularizedCoefficient_zero_parameter (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (f : SchwartzSpace4) :
    regularizedCoefficient m hm v f 0 = realFunctional m hm v f := by
  unfold regularizedCoefficient
  rw [spacetime_zero]
  change realFunctional m hm v (poincareActTestFn 1 f) = _
  rw [poincareActTestFn_one]

theorem positive_mode_control (m : ℝ) (hm : 0 < m) :
    HasCompactSupport (modeTest m hm : Position → ℝ) ∧
    regularizedCoefficient m hm (modeVector m hm) (modeTest m hm) 0 = ‖modeVector m hm‖ ^ 2 ∧
    0 < regularizedCoefficient m hm (modeVector m hm) (modeTest m hm) 0 := by
  rw [regularizedCoefficient_zero_parameter]
  exact ⟨(mode_positive_control m hm).1, (mode_positive_control m hm).2.2.2⟩

theorem zero_vector_control (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    regularizedCoefficient m hm 0 f = 0 := by
  funext z
  simp only [regularizedCoefficient, zero_functional_control, ContinuousLinearMap.zero_apply,
    Pi.zero_apply]

theorem support_not_tsupport_control :
    ∃ f : SchwartzSpace4, HasCompactSupport (f : Position → ℝ) ∧
      Function.support f ⊆ Metric.ball 0 2 ∧ ¬tsupport f ⊆ Metric.ball 0 2 := by
  let b : ContDiffBump (0 : Position) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : SchwartzSpace4 := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨f, b.hasCompactSupport, ?_, ?_⟩
  · change Function.support b ⊆ Metric.ball 0 2
    rw [b.support_eq]
  · change ¬tsupport b ⊆ Metric.ball 0 2
    rw [b.tsupport_eq]
    intro h
    let y : Position := EuclideanSpace.single 0 2
    have hn : ‖y‖ = 2 := by simp [y]
    have hy : y ∈ Metric.closedBall 0 2 := by
      simp only [Metric.mem_closedBall, dist_zero_right, hn, le_refl]
    have hh := h hy
    rw [Metric.mem_ball, dist_zero_right, hn] at hh
    exact (lt_irrefl (2 : ℝ)) hh

example (v : OneParticleSpace 1 one_pos) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (regularizedCoefficient 1 one_pos v f) :=
  contDiff_regularizedCoefficient 1 one_pos v f

assert_pure_kernel spacetime
assert_pure_kernel regularizedCoefficient
assert_pure_kernel representative
assert_pure_kernel amplitude
assert_pure_kernel stronglyMeasurable_amplitude
assert_pure_kernel weightedRestriction
assert_pure_kernel weightedRestriction_apply
assert_pure_kernel shell_moment_integrable
assert_pure_kernel amplitude_moment_integrable
assert_pure_kernel coefficientFourier
assert_pure_kernel contDiff_coefficientFourier
assert_pure_kernel coefficientFourier_apply
assert_pure_kernel spacetime_shell_inner
assert_pure_kernel translated_restriction_ae
assert_pure_kernel coefficientFourier_eq_inner
assert_pure_kernel regularizedCoefficient_eq_re
assert_pure_kernel contDiff_regularizedCoefficient
assert_pure_kernel regularizedCoefficient_bound
assert_pure_kernel coordinateDirection
assert_pure_kernel pairing_coordinateDirection
assert_pure_kernel ae_shell
assert_pure_kernel coefficientFourier_first
assert_pure_kernel coefficientFourier_second
assert_pure_kernel regularizedCoefficient_second
assert_pure_kernel deriv_deriv_regularizedCoefficient
assert_pure_kernel slice_second
assert_pure_kernel laplacian_regularizedCoefficient
assert_pure_kernel regularizedCoefficient_kleinGordon_test
assert_pure_kernel regularizedCoefficient_kleinGordon
assert_pure_kernel erodedCylinder
assert_pure_kernel translated_test_support
assert_pure_kernel regularizedCoefficient_eq_zero_on_cylinder
assert_pure_kernel closed_box_margin
assert_pure_kernel target_tsupport_margin
assert_pure_kernel erodedCylinder_nonempty
assert_pure_kernel spacetime_zero
assert_pure_kernel regularizedCoefficient_zero_parameter
assert_pure_kernel positive_mode_control
assert_pure_kernel zero_vector_control
assert_pure_kernel support_not_tsupport_control
end PhysProof.FreeScalarKleinGordonRegularization
