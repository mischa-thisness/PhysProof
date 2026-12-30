import PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
import PhysProof.Physics.QFT.FreeField.PauliJordanWaveEquation
import PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Rindler Wedge Araki Relative Entropy — Unconditional coherent-state formula and shifts, kept strictly separate from the conditional general first law (which assumes S_rel = ΔK - ΔS via hrel). -/

namespace PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy

open Filter MeasureTheory Set Topology FourierTransform LineDeriv
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open scoped BigOperators ComplexConjugate NNReal

noncomputable section

open PauliJordan (Position Momentum)

private def poincBoost (σ : ℝ) : PoincareCover := (0, xBoost σ)

private def poincTrans (v : MinkowskiSpace) : PoincareCover := (v, 1)

private theorem poincBoost_mul (s t : ℝ) :
    poincBoost s * poincBoost t = poincBoost (s + t) := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
    simp [lorentzAction]
  · change xBoost s * xBoost t = xBoost (s + t)
    exact (xBoost_add s t).symm

private theorem poincBoost_zero : poincBoost 0 = 1 := by
  apply Prod.ext
  · rfl
  · exact xBoost_zero

private def vacS (m : ℝ) (hm : 0 < m) : ScalarFockSpace m hm :=
  vacuum (OneParticleSpace m hm)

private theorem vacS_norm (m : ℝ) (hm : 0 < m) : ‖vacS m hm‖ = 1 :=
  vacuum_norm _

private def expVecS (m : ℝ) (hm : 0 < m) (w : OneParticleSpace m hm) : ScalarFockSpace m hm :=
  expVec w

private theorem expVecS_zero (m : ℝ) (hm : 0 < m) :
    expVecS m hm 0 = vacS m hm :=
  expVec_zero

private theorem inner_expVecS (m : ℝ) (hm : 0 < m) (v w : OneParticleSpace m hm) :
    inner ℂ (expVecS m hm v) (expVecS m hm w) = Complex.exp (inner ℂ v w) :=
  inner_expVec v w

private theorem secondQuantization_expVecS (m : ℝ) (hm : 0 < m)
    (T : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm) (w : OneParticleSpace m hm) :
    secondQuantization (OneParticleSpace m hm) T (expVecS m hm w) = expVecS m hm (T w) :=
  secondQuantization_expVec T w

private def segalWeyl (m : ℝ) (hm : 0 < m) (f : OneParticleSpace m hm) (t : ℝ) :
    ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
  ((segalUnitaryGroup f).U t).toClm

private theorem segalWeyl_star (m : ℝ) (hm : 0 < m) (f : OneParticleSpace m hm) (t : ℝ) :
    star (segalWeyl m hm f t) = segalWeyl m hm f (-t) :=
  segalUnitaryGroup_star (h := OneParticleSpace m hm) f t

private theorem segalWeyl_add (m : ℝ) (hm : 0 < m) (f : OneParticleSpace m hm) (s t : ℝ)
    (Ψ : ScalarFockSpace m hm) :
    segalWeyl m hm f s (segalWeyl m hm f t Ψ) = segalWeyl m hm f (s + t) Ψ :=
  (segalUnitaryGroup_add f s t Ψ).symm

private theorem segalWeyl_zero (m : ℝ) (hm : 0 < m) (f : OneParticleSpace m hm)
    (Ψ : ScalarFockSpace m hm) :
    segalWeyl m hm f 0 Ψ = Ψ :=
  segalUnitaryGroup_zero f Ψ

private theorem segalWeyl_norm (m : ℝ) (hm : 0 < m) (f : OneParticleSpace m hm) (t : ℝ)
    (Ψ : ScalarFockSpace m hm) :
    ‖segalWeyl m hm f t Ψ‖ = ‖Ψ‖ :=
  segalUnitaryGroup_norm f t Ψ

private theorem segalWeyl_zero_smearing (m : ℝ) (hm : 0 < m) (t : ℝ)
    (Ψ : ScalarFockSpace m hm) :
    segalWeyl m hm 0 t Ψ = Ψ :=
  segalUnitaryGroup_zero_smearing t Ψ

private theorem segalWeyl_expVecS (m : ℝ) (hm : 0 < m)
    (f w : OneParticleSpace m hm) (t : ℝ) :
    segalWeyl m hm f t (expVecS m hm w) =
      Complex.exp ((-(t ^ 2 / 2 * ‖f‖ ^ 2) : ℝ) + Complex.I * (t : ℂ) * inner ℂ f w) •
        expVecS m hm (w + (Complex.I * (t : ℂ)) • f) :=
  segalUnitaryGroup_expVec f w t

private theorem generator_toFun_eq_of_group_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {G₁ G₂ : StronglyContUnitaryGroup H} (hG : G₁ = G₂) {x : H}
    (h1 : x ∈ G₁.generator.domain) (h2 : x ∈ G₂.generator.domain) :
    G₁.generator.toFun ⟨x, h1⟩ = G₂.generator.toFun ⟨x, h2⟩ := by
  subst hG; rfl

private def toLp1 (m : ℝ) (hm : 0 < m) (x : OneParticleSpace m hm) :
    Lp ℂ 2 (massShellMeasure m hm) := x

private theorem oneParticle_eq_zero_of_fn_zero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hzero : ∀ p : Momentum, massShellRestrictionFn m hm f p = 0) :
    massShellRestriction m hm f = 0 := by
  apply Lp.ext
  filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (massShellMeasure m hm)] with p hp h0p
  change ((massShellRestrictionFn_memLp m hm f).toLp _ : Lp ℂ 2 (massShellMeasure m hm)) p =
    (0 : Lp ℂ 2 (massShellMeasure m hm)) p
  rw [hp, hzero p, h0p]
  rfl

private theorem massShellMeasure_pos_of_isOpen_nonempty (m : ℝ) (hm : 0 < m)
    {U : Set Momentum} (hU : IsOpen U) (hUne : U.Nonempty) :
    0 < massShellMeasure m hm U := by
  have hpos_vol : 0 < volume U := hU.measure_pos volume hUne
  have hmeas : Measurable (fun p : Momentum => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
        (fun p => (mul_pos two_pos (onShellEnergy_pos m hm p)).ne')).measurable
  unfold massShellMeasure
  rw [MeasureTheory.withDensity_apply _ hU.measurableSet, pos_iff_ne_zero]
  intro hz
  have hae0 := (lintegral_eq_zero_iff hmeas).mp hz
  have hfalse : ∀ᵐ p ∂(volume.restrict U), False := by
    filter_upwards [hae0] with p hp
    have hpos : 0 < ENNReal.ofReal (1 / (2 * onShellEnergy m hm p)) :=
      ENNReal.ofReal_pos.mpr (one_div_pos.mpr (mul_pos two_pos (onShellEnergy_pos m hm p)))
    exact hpos.ne' hp
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
  exact hpos_vol.ne' hfalse

section BoostGeneratorSchwartz

private theorem coord_hasTemperateGrowth (μ : Fin 4) :
    (fun x : Position => x μ).HasTemperateGrowth :=
  (EuclideanSpace.proj μ).hasTemperateGrowth

def coordMul (μ : Fin 4) : SchwartzSpace4 →L[ℝ] SchwartzSpace4 :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Position => x μ)

theorem coordMul_apply (μ : Fin 4) (f : SchwartzSpace4) (x : Position) :
    coordMul μ f x = x μ * f x := by
  simp only [coordMul, SchwartzMap.smulLeftCLM_apply_apply (coord_hasTemperateGrowth μ),
    smul_eq_mul]

def boostDerivTestFn : SchwartzSpace4 →L[ℝ] SchwartzSpace4 :=
  (coordMul 1).comp (PauliJordan.coordinateDeriv 0) +
    (coordMul 0).comp (PauliJordan.coordinateDeriv 1)

theorem boostDerivTestFn_apply (f : SchwartzSpace4) (x : Position) :
    boostDerivTestFn f x =
      x 1 * PauliJordan.coordinateDeriv 0 f x + x 0 * PauliJordan.coordinateDeriv 1 f x := by
  change coordMul 1 (PauliJordan.coordinateDeriv 0 f) x +
      coordMul 0 (PauliJordan.coordinateDeriv 1 f) x = _
  rw [coordMul_apply, coordMul_apply]

private theorem fourierInv_fourierInv_schwartz (h : SchwartzMap Position ℂ) (x : Position) :
    fourierInv (fourierInv h) x = h (-x) := by
  have h1 : fourierInv (fourierInv h) x = fourier (fourierInv h) (-x) := by
    simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
      Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [inner_neg_right]
    have heq : (-2 * Real.pi * -inner ℝ y x) = 2 * Real.pi * inner ℝ y x := by ring
    rw [heq]
  rw [h1]
  exact congrFun (congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq h)) (-x)

private theorem fourier_neg_eq_fourierInv (h : SchwartzMap Position ℂ) (ξ : Position) :
    fourier (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := Position)).toContinuousLinearEquiv h) ξ =
      fourierInv h ξ := by
  have hfun : (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Position)).toContinuousLinearEquiv h) : Position → ℂ) =
      (⇑h) ∘ (LinearIsometryEquiv.neg ℝ (E := Position)) := by
    funext x; simp
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hfun,
    Real.fourier_comp_linearIsometry]
  simp only [Real.fourier_eq', Real.fourierInv_eq', LinearIsometryEquiv.coe_neg, inner_neg_right]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  have heq : (-2 * Real.pi * -inner ℝ v ξ) = 2 * Real.pi * inner ℝ v ξ := by ring
  rw [heq]

private theorem lineDeriv_fourierInv_eq (μ : Fin 4) (f : SchwartzSpace4) (ξ : Position) :
    fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ
        (EuclideanSpace.single μ (1 : ℝ)) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        fourierInv (toComplexSchwartz (coordMul μ f)) ξ := by
  let g : SchwartzMap Position ℂ := fourierInv (toComplexSchwartz f)
  let e : Position := EuclideanSpace.single μ (1 : ℝ)
  have hg_tg : (fun x : Position => inner ℝ x e).HasTemperateGrowth :=
    ((innerSL ℝ).flip e).hasTemperateGrowth
  let negEquiv : Position ≃L[ℝ] Position :=
    (LinearIsometryEquiv.neg ℝ (E := Position)).toContinuousLinearEquiv
  let hNeg : SchwartzMap Position ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negEquiv (toComplexSchwartz (coordMul μ f))
  have hinv_eq : fourierInv (∂_{e} g) = (2 * (Real.pi : ℂ) * Complex.I) • hNeg := by
    ext x
    rw [SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg_tg, smul_eq_mul]
    have hinner : inner ℝ x e = x μ := by
      simpa only [e, one_mul, conj_trivial] using EuclideanSpace.inner_single_right μ (1 : ℝ) x
    have hgg : fourierInv g x = toComplexSchwartz f (-x) :=
      fourierInv_fourierInv_schwartz (toComplexSchwartz f) x
    have hneg_val : hNeg x = ((coordMul μ f (-x) : ℝ) : ℂ) := rfl
    rw [hinner, hgg, hneg_val, coordMul_apply, Complex.real_smul]
    change -(2 * (Real.pi : ℂ) * Complex.I) * ((x μ : ℂ) * (f (-x) : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((((-x) μ * f (-x) : ℝ) : ℂ))
    simp only [PiLp.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hf_eq := congrArg (fun q : SchwartzMap Position ℂ => fourier q ξ) hinv_eq
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_smul, smul_apply,
    fourier_neg_eq_fourierInv] at hf_eq
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul] using hf_eq

private theorem fourierInv_coordMul_coordinateDeriv (μ ν : Fin 4) (hμν : μ ≠ ν)
    (f : SchwartzSpace4) (ξ : Position) :
    fourierInv (toComplexSchwartz (coordMul μ (PauliJordan.coordinateDeriv ν f))) ξ =
      -(ξ ν : ℂ) *
        fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ
          (EuclideanSpace.single μ (1 : ℝ)) := by
  let eμ : Position := EuclideanSpace.single μ (1 : ℝ)
  let eν : Position := EuclideanSpace.single ν (1 : ℝ)
  have hlin := lineDeriv_fourierInv_eq μ (PauliJordan.coordinateDeriv ν f) ξ
  have hfun : (fourierInv (toComplexSchwartz (PauliJordan.coordinateDeriv ν f)) : Position → ℂ) =
      fun ζ => (-(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ)) *
        fourierInv (toComplexSchwartz f) ζ := by
    funext ζ
    have hg : (fun x : Position => inner ℝ x eν).HasTemperateGrowth :=
      ((innerSL ℝ).flip eν).hasTemperateGrowth
    change fourierInv (toComplexSchwartz (∂_{eν} f)) ζ = _
    rw [PauliJordan.toComplex_lineDeriv, SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    have hinner : inner ℝ ζ eν = ζ ν := by
      simpa only [eν, one_mul, conj_trivial] using EuclideanSpace.inner_single_right ν (1 : ℝ) ζ
    rw [hinner, Complex.real_smul, ← mul_assoc]
  have hfd : fderiv ℝ
      (fourierInv (toComplexSchwartz (PauliJordan.coordinateDeriv ν f)) : Position → ℂ) ξ eμ =
      (-(2 * (Real.pi : ℂ) * Complex.I) * (ξ ν : ℂ)) *
        fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ eμ := by
    rw [hfun]
    have h1 : HasFDerivAt (fun ζ : Position => -(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ))
        ((-(2 * (Real.pi : ℂ) * Complex.I)) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj ν))) ξ :=
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj ν)).hasFDerivAt).const_mul _
    have h2 : HasFDerivAt (fourierInv (toComplexSchwartz f) : Position → ℂ)
        (fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ) ξ :=
      ((fourierInv (toComplexSchwartz f)).smooth'.differentiable (by simp) ξ).hasFDerivAt
    have hm := (h1.mul h2).fderiv
    have happ := congrArg (fun L : Position →L[ℝ] ℂ => L eμ) hm
    change fderiv ℝ (fun ζ : Position => -(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ) *
        fourierInv (toComplexSchwartz f) ζ) ξ eμ =
      (-(2 * (Real.pi : ℂ) * Complex.I) * (ξ ν : ℂ)) *
        fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ eμ +
      fourierInv (toComplexSchwartz f) ξ *
        ((-(2 * (Real.pi : ℂ) * Complex.I)) * ((eμ ν : ℝ) : ℂ)) at happ
    have heμ : eμ ν = 0 := by
      simp [eμ, hμν.symm]
    rw [heμ] at happ
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using happ
  rw [hfd] at hlin
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  apply mul_left_cancel₀ hc
  linear_combination -hlin

private theorem fourierInv_boostDerivTestFn (f : SchwartzSpace4) (ξ : Position) :
    fourierInv (toComplexSchwartz (boostDerivTestFn f)) ξ =
      -(fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ
          (WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0])) := by
  have htoC : toComplexSchwartz (boostDerivTestFn f) =
      toComplexSchwartz (coordMul 1 (PauliJordan.coordinateDeriv 0 f)) +
        toComplexSchwartz (coordMul 0 (PauliJordan.coordinateDeriv 1 f)) := by
    ext x
    change ((coordMul 1 (PauliJordan.coordinateDeriv 0 f) x +
      coordMul 0 (PauliJordan.coordinateDeriv 1 f) x : ℝ) : ℂ) = _
    rw [Complex.ofReal_add]
    rfl
  rw [htoC, FourierTransform.fourierInv_add, add_apply,
    fourierInv_coordMul_coordinateDeriv 1 0 (by decide) f ξ,
    fourierInv_coordMul_coordinateDeriv 0 1 (by decide) f ξ]
  have hv : (WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0] : Position) =
      ξ 1 • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        ξ 0 • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  ring

private theorem boostX_norm_bounds {σ : ℝ} (hσ : |σ| ≤ 1) (ξ : Position) :
    Real.exp (-1) * ‖ξ‖ ≤ ‖WithLp.toLp 2 (boostX σ (WithLp.ofLp ξ))‖ ∧
    ‖WithLp.toLp 2 (boostX σ (WithLp.ofLp ξ))‖ ≤ Real.exp 1 * ‖ξ‖ := by
  have he1 : Real.exp (-1) ≤ Real.exp σ := Real.exp_le_exp.mpr (abs_le.mp hσ).1
  have he2 : Real.exp σ ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hσ).2
  have hm1 : Real.exp (-1) ≤ Real.exp (-σ) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hσ).2])
  have hm2 : Real.exp (-σ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hσ).1])
  have he2_le1 : Real.exp (-1) ^ 2 ≤ 1 := by
    have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [Real.exp_pos (-1)]
  have h1_le_e2 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have h2sq : (boostX σ (WithLp.ofLp ξ) 0) ^ 2 + (boostX σ (WithLp.ofLp ξ) 1) ^ 2 =
      ((ξ 0 + ξ 1) ^ 2 * Real.exp σ ^ 2 + (ξ 0 - ξ 1) ^ 2 * Real.exp (-σ) ^ 2) / 2 := by
    simp only [boostX, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cosh_eq, Real.sinh_eq]
    ring
  have hbase : ((ξ 0 + ξ 1) ^ 2 + (ξ 0 - ξ 1) ^ 2) / 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by ring
  have hnorm_b : ‖WithLp.toLp 2 (boostX σ (WithLp.ofLp ξ))‖ ^ 2 =
      (boostX σ (WithLp.ofLp ξ) 0) ^ 2 + (boostX σ (WithLp.ofLp ξ) 1) ^ 2 +
        ξ 2 ^ 2 + ξ 3 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_four, boostX]
  have hnorm_x : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_four]
  have hlo : (Real.exp (-1) * ‖ξ‖) ^ 2 ≤ ‖WithLp.toLp 2 (boostX σ (WithLp.ofLp ξ))‖ ^ 2 := by
    rw [mul_pow, hnorm_b, hnorm_x, h2sq]
    have hp1 : Real.exp (-1) ^ 2 ≤ Real.exp σ ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le he1 2
    have hp2 : Real.exp (-1) ^ 2 ≤ Real.exp (-σ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hm1 2
    nlinarith [sq_nonneg (ξ 0 + ξ 1), sq_nonneg (ξ 0 - ξ 1),
      sq_nonneg (ξ 2), sq_nonneg (ξ 3), hbase]
  have hhi : ‖WithLp.toLp 2 (boostX σ (WithLp.ofLp ξ))‖ ^ 2 ≤ (Real.exp 1 * ‖ξ‖) ^ 2 := by
    rw [mul_pow, hnorm_b, hnorm_x, h2sq]
    have hp1 : Real.exp σ ^ 2 ≤ Real.exp 1 ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le he2 2
    have hp2 : Real.exp (-σ) ^ 2 ≤ Real.exp 1 ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hm2 2
    nlinarith [sq_nonneg (ξ 0 + ξ 1), sq_nonneg (ξ 0 - ξ 1),
      sq_nonneg (ξ 2), sq_nonneg (ξ 3), hbase]
  exact ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hlo,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hhi⟩

private def boostCurve (ξ : Position) (σ : ℝ) : Position :=
  WithLp.toLp 2 (boostX σ (WithLp.ofLp ξ))

private def boostCurveDeriv (ξ : Position) (σ : ℝ) : Position :=
  WithLp.toLp 2 ![ξ 0 * Real.sinh σ + ξ 1 * Real.cosh σ,
    ξ 1 * Real.sinh σ + ξ 0 * Real.cosh σ, 0, 0]

private theorem hasDerivAt_boostCurve (ξ : Position) (σ : ℝ) :
    HasDerivAt (boostCurve ξ) (boostCurveDeriv ξ σ) σ := by
  have hpi : HasDerivAt (fun s : ℝ => boostX s (WithLp.ofLp ξ))
      ![ξ 0 * Real.sinh σ + ξ 1 * Real.cosh σ,
        ξ 1 * Real.sinh σ + ξ 0 * Real.cosh σ, 0, 0] σ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun s : ℝ => Real.cosh s * ξ 0 + Real.sinh s * ξ 1)
        (ξ 0 * Real.sinh σ + ξ 1 * Real.cosh σ) σ
      exact (((Real.hasDerivAt_cosh σ).mul_const (ξ 0)).add
        ((Real.hasDerivAt_sinh σ).mul_const (ξ 1))).congr_deriv (by ring)
    · change HasDerivAt (fun s : ℝ => Real.sinh s * ξ 0 + Real.cosh s * ξ 1)
        (ξ 1 * Real.sinh σ + ξ 0 * Real.cosh σ) σ
      exact (((Real.hasDerivAt_sinh σ).mul_const (ξ 0)).add
        ((Real.hasDerivAt_cosh σ).mul_const (ξ 1))).congr_deriv (by ring)
    · exact hasDerivAt_const σ (ξ 2)
    · exact hasDerivAt_const σ (ξ 3)
  exact
    ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt).comp_hasDerivAt
    σ hpi

private theorem norm_boostCurveDeriv_le {σ : ℝ} (hσ : |σ| ≤ 1) (ξ : Position) :
    ‖boostCurveDeriv ξ σ‖ ≤ 2 * Real.exp 1 * ‖ξ‖ := by
  have hch : |Real.cosh σ| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.cosh_pos σ), Real.cosh_eq]
    have h1 : Real.exp σ ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hσ).2
    have h2 : Real.exp (-σ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hσ).1])
    linarith
  have hsh : |Real.sinh σ| ≤ Real.exp 1 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp σ ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hσ).2
    have h2 : Real.exp (-σ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hσ).1])
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos σ, Real.exp_pos (-σ)]
  have hsq : ‖boostCurveDeriv ξ σ‖ ^ 2 ≤ (2 * Real.exp 1 * ‖ξ‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [boostCurveDeriv, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hc2 : Real.cosh σ ^ 2 ≤ Real.exp 1 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hch 2
    have hs2 : Real.sinh σ ^ 2 ≤ Real.exp 1 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsh 2
    have ha : (ξ 0 * Real.sinh σ + ξ 1 * Real.cosh σ) ^ 2 ≤
        2 * (ξ 0 ^ 2 * Real.sinh σ ^ 2 + ξ 1 ^ 2 * Real.cosh σ ^ 2) := by
      nlinarith [sq_nonneg (ξ 0 * Real.sinh σ - ξ 1 * Real.cosh σ)]
    have hb : (ξ 1 * Real.sinh σ + ξ 0 * Real.cosh σ) ^ 2 ≤
        2 * (ξ 1 ^ 2 * Real.sinh σ ^ 2 + ξ 0 ^ 2 * Real.cosh σ ^ 2) := by
      nlinarith [sq_nonneg (ξ 1 * Real.sinh σ - ξ 0 * Real.cosh σ)]
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2), sq_nonneg (ξ 3),
      Real.exp_pos (1 : ℝ)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem massShellEmbed_lorentzShellMap_xBoost (m : ℝ) (hm : 0 < m)
    (σ : ℝ) (p : Momentum) :
    massShellEmbed m hm (lorentzShellMap m (sl2c_to_lorentz (xBoost σ)) p) =
      boostCurve (massShellEmbed m hm p) σ := by
  apply WithLp.ofLp_injective 2
  rw [embed_lorentzShellMap, WithLp.ofLp_toLp, sl2c_to_lorentz_xBoost_transpose,
    sl2c_to_lorentz_xBoost_val]
  ext i
  fin_cases i <;>
    simp [boostCurve, boostX, massShellEmbed, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem hasDerivAt_poincareOneParticle_xBoost (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    HasDerivAt
      (fun σ : ℝ => poincareOneParticle m hm (0, xBoost σ) (massShellRestriction m hm f))
      (-(massShellRestriction m hm (boostDerivTestFn f))) 0 := by
  let fhat : SchwartzMap Position ℂ := fourierInv (toComplexSchwartz f)
  let G : ℝ → Momentum → ℂ := fun σ p => fhat (boostCurve (massShellEmbed m hm p) σ)
  let G' : ℝ → Momentum → ℂ := fun σ p =>
    fderiv ℝ (fhat : Position → ℂ) (boostCurve (massShellEmbed m hm p) σ)
      (boostCurveDeriv (massShellEmbed m hm p) σ)
  have hG_deriv (p : Momentum) (σ : ℝ) : HasDerivAt (fun s => G s p) (G' σ p) σ := by
    have hf_d : HasFDerivAt (fhat : Position → ℂ)
        (fderiv ℝ (fhat : Position → ℂ) (boostCurve (massShellEmbed m hm p) σ))
        (boostCurve (massShellEmbed m hm p) σ) :=
      (fhat.smooth'.differentiable (by simp) _).hasFDerivAt
    exact hf_d.comp_hasDerivAt σ (hasDerivAt_boostCurve (massShellEmbed m hm p) σ)
  have hG'0 (p : Momentum) : G' 0 p = -massShellRestrictionFn m hm (boostDerivTestFn f) p := by
    dsimp only [G', boostCurve, boostCurveDeriv]
    have hb0 : WithLp.toLp 2 (boostX 0 (WithLp.ofLp (massShellEmbed m hm p))) =
        massShellEmbed m hm p := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [boostX]
    have hbd0 : (WithLp.toLp 2 ![(massShellEmbed m hm p) 0 * Real.sinh 0 +
          (massShellEmbed m hm p) 1 * Real.cosh 0,
        (massShellEmbed m hm p) 1 * Real.sinh 0 + (massShellEmbed m hm p) 0 * Real.cosh 0,
        0, 0] : Position) =
        WithLp.toLp 2 ![(massShellEmbed m hm p) 1, (massShellEmbed m hm p) 0, 0, 0] := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp
    rw [hb0, hbd0, massShellRestrictionFn, fourierInv_boostDerivTestFn, neg_neg]
  have hU_ae (σ : ℝ) :
      (toLp1 m hm (poincareOneParticle m hm (poincBoost σ) (massShellRestriction m hm f)) :
        Momentum → ℂ) =ᵐ[massShellMeasure m hm] G σ := by
    have hpoinc : poincareOneParticle m hm (poincBoost σ) (massShellRestriction m hm f) =
        lorentzPullback m hm (sl2c_to_lorentz (xBoost σ)) (massShellRestriction m hm f) := by
      unfold poincareOneParticle poincBoost
      simp [oneParticleTranslation_zero]
    rw [hpoinc]
    let φ := lorentzShellMap m (sl2c_to_lorentz (xBoost σ))
    have hφ := lorentzShellMap_measurePreserving m hm (sl2c_to_lorentz (xBoost σ))
    have h1 := Lp.coeFn_compMeasurePreserving
      (toLp1 m hm (massShellRestriction m hm f)) hφ
    have h2 := hφ.quasiMeasurePreserving.ae_eq_comp (massShellRestrictionFn_memLp m hm f).coeFn_toLp
    filter_upwards [h1, h2] with p hp1 hp2
    change (Lp.compMeasurePreserving φ hφ
      (toLp1 m hm (massShellRestriction m hm f))) p = G σ p
    rw [hp1]
    change (((massShellRestrictionFn_memLp m hm f).toLp (massShellRestrictionFn m hm f) :
      Lp ℂ 2 (massShellMeasure m hm)) ∘ φ) p = G σ p
    rw [hp2]
    change fhat (massShellEmbed m hm (φ p)) = fhat (boostCurve (massShellEmbed m hm p) σ)
    rw [massShellEmbed_lorentzShellMap_xBoost]
  obtain ⟨k, hk⟩ := (massShellMeasure_hasTemperateGrowth m hm).exists_integrable
  obtain ⟨C0, hC0⟩ := fhat.decay' 0 1
  obtain ⟨Ck, hCk⟩ := fhat.decay' (k + 1) 1
  let B0 : ℝ := max C0 0
  let Bk : ℝ := max Ck 0
  let M : ℝ := 2 * Real.exp 1 * ((m + 2) * (B0 + Real.exp 1 ^ (k + 1) * Bk)) * (2 : ℝ) ^ k
  have hG'_bound (σ : ℝ) (hσ : |σ| ≤ 1) (p : Momentum) :
      ‖G' σ p‖ ≤ M * (1 + ‖p‖) ^ (-(k : ℝ)) := by
    let ξ := massShellEmbed m hm p
    let y := boostCurve ξ σ
    have hderiv_norm : ‖fderiv ℝ (fhat : Position → ℂ) y‖ = ‖iteratedFDeriv ℝ 1 fhat.toFun y‖ :=
      (norm_iteratedFDeriv_one (f := (fhat : Position → ℂ)) (x := y)).symm
    have hfd0 : ‖fderiv ℝ (fhat : Position → ℂ) y‖ ≤ B0 := by
      have h := hC0 y
      simp only [pow_zero, one_mul] at h
      rw [← hderiv_norm] at h
      exact h.trans (le_max_left C0 0)
    have hfdk : ‖y‖ ^ (k + 1) * ‖fderiv ℝ (fhat : Position → ℂ) y‖ ≤ Bk := by
      have h := hCk y
      rw [← hderiv_norm] at h
      exact h.trans (le_max_left Ck 0)
    have hy_lo : Real.exp (-1) * ‖ξ‖ ≤ ‖y‖ := (boostX_norm_bounds hσ ξ).1
    have hξ_k1 : ‖ξ‖ ^ (k + 1) * ‖fderiv ℝ (fhat : Position → ℂ) y‖ ≤
        Real.exp 1 ^ (k + 1) * Bk := by
      have hmul : ‖ξ‖ ^ (k + 1) ≤ Real.exp 1 ^ (k + 1) * ‖y‖ ^ (k + 1) := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        have h1 : Real.exp 1 * (Real.exp (-1) * ‖ξ‖) = ‖ξ‖ := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        calc ‖ξ‖ = Real.exp 1 * (Real.exp (-1) * ‖ξ‖) := h1.symm
          _ ≤ Real.exp 1 * ‖y‖ := mul_le_mul_of_nonneg_left hy_lo (Real.exp_pos 1).le
      calc ‖ξ‖ ^ (k + 1) * ‖fderiv ℝ (fhat : Position → ℂ) y‖
          ≤ (Real.exp 1 ^ (k + 1) * ‖y‖ ^ (k + 1)) * ‖fderiv ℝ (fhat : Position → ℂ) y‖ :=
            mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
        _ = Real.exp 1 ^ (k + 1) * (‖y‖ ^ (k + 1) * ‖fderiv ℝ (fhat : Position → ℂ) y‖) := by ring
        _ ≤ Real.exp 1 ^ (k + 1) * Bk :=
            mul_le_mul_of_nonneg_left hfdk (by positivity)
    have hξ_ge : ‖p‖ ≤ ‖ξ‖ := massShellEmbed_norm_ge m hm p
    have hξ_le : ‖ξ‖ ≤ m + 2 * ‖p‖ := massShellEmbed_norm_le m hm p
    have h1p : (1 + ‖p‖) ^ k * ‖ξ‖ * ‖fderiv ℝ (fhat : Position → ℂ) y‖ ≤
        (m + 2) * (B0 + Real.exp 1 ^ (k + 1) * Bk) * (2 : ℝ) ^ k := by
      have h1pk : (1 + ‖p‖) ^ k ≤ 2 ^ k * (1 + ‖p‖ ^ k) := by
        rcases le_total 1 ‖p‖ with hle | hle
        · have h1 : 1 + ‖p‖ ≤ 2 * ‖p‖ := by linarith
          calc (1 + ‖p‖) ^ k ≤ (2 * ‖p‖) ^ k := pow_le_pow_left₀ (by positivity) h1 k
            _ = 2 ^ k * ‖p‖ ^ k := mul_pow 2 ‖p‖ k
            _ ≤ 2 ^ k * (1 + ‖p‖ ^ k) := by gcongr; linarith
        · have h1 : 1 + ‖p‖ ≤ 2 := by linarith
          calc (1 + ‖p‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) h1 k
            _ = 2 ^ k * 1 := (mul_one _).symm
            _ ≤ 2 ^ k * (1 + ‖p‖ ^ k) := by gcongr; linarith [pow_nonneg (norm_nonneg p) k]
      have hbound_inner : (1 + ‖p‖ ^ k) * ‖ξ‖ * ‖fderiv ℝ (fhat : Position → ℂ) y‖ ≤
          (m + 2) * (B0 + Real.exp 1 ^ (k + 1) * Bk) := by
        have hmono : (1 + ‖p‖ ^ k) * ‖ξ‖ ≤ (m + 2) * (1 + ‖ξ‖ ^ (k + 1)) := by
          have hp_le_ξ : ‖p‖ ^ k ≤ ‖ξ‖ ^ k := pow_le_pow_left₀ (norm_nonneg p) hξ_ge k
          have hmul1 : (1 + ‖p‖ ^ k) * ‖ξ‖ ≤ (1 + ‖ξ‖ ^ k) * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ξ)
          have hξ_le_pow : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ (k + 1) := by
            rcases le_total 1 ‖ξ‖ with h1 | h1
            · have hp : ‖ξ‖ ^ 1 ≤ ‖ξ‖ ^ (k + 1) :=
                pow_le_pow_right₀ h1 (Nat.succ_le_succ (Nat.zero_le k))
              rw [pow_one] at hp
              linarith
            · linarith [pow_nonneg (norm_nonneg ξ) (k + 1)]
          have hexp : (1 + ‖ξ‖ ^ k) * ‖ξ‖ = ‖ξ‖ + ‖ξ‖ ^ (k + 1) := by
            rw [add_mul, one_mul, pow_succ]
          have h2 : ‖ξ‖ + ‖ξ‖ ^ (k + 1) ≤ 2 * (1 + ‖ξ‖ ^ (k + 1)) := by linarith
          have hm2 : (2 : ℝ) ≤ m + 2 := by linarith [hm.le]
          calc (1 + ‖p‖ ^ k) * ‖ξ‖ ≤ (1 + ‖ξ‖ ^ k) * ‖ξ‖ := hmul1
            _ = ‖ξ‖ + ‖ξ‖ ^ (k + 1) := hexp
            _ ≤ 2 * (1 + ‖ξ‖ ^ (k + 1)) := h2
            _ ≤ (m + 2) * (1 + ‖ξ‖ ^ (k + 1)) := by
                gcongr
        calc (1 + ‖p‖ ^ k) * ‖ξ‖ * ‖fderiv ℝ (fhat : Position → ℂ) y‖
            ≤ ((m + 2) * (1 + ‖ξ‖ ^ (k + 1))) * ‖fderiv ℝ (fhat : Position → ℂ) y‖ :=
              mul_le_mul_of_nonneg_right hmono (norm_nonneg _)
          _ = (m + 2) * (‖fderiv ℝ (fhat : Position → ℂ) y‖ +
                ‖ξ‖ ^ (k + 1) * ‖fderiv ℝ (fhat : Position → ℂ) y‖) := by ring
          _ ≤ (m + 2) * (B0 + Real.exp 1 ^ (k + 1) * Bk) := by
              exact mul_le_mul_of_nonneg_left (add_le_add hfd0 hξ_k1) (by linarith [hm.le])
      calc (1 + ‖p‖) ^ k * ‖ξ‖ * ‖fderiv ℝ (fhat : Position → ℂ) y‖
          ≤ (2 ^ k * (1 + ‖p‖ ^ k)) * ‖ξ‖ * ‖fderiv ℝ (fhat : Position → ℂ) y‖ := by
            gcongr
        _ = 2 ^ k * ((1 + ‖p‖ ^ k) * ‖ξ‖ * ‖fderiv ℝ (fhat : Position → ℂ) y‖) := by ring
        _ ≤ 2 ^ k * ((m + 2) * (B0 + Real.exp 1 ^ (k + 1) * Bk)) := by
            exact mul_le_mul_of_nonneg_left hbound_inner (by positivity)
        _ = (m + 2) * (B0 + Real.exp 1 ^ (k + 1) * Bk) * (2 : ℝ) ^ k := by ring
    have hpos : (0 : ℝ) < (1 + ‖p‖) ^ k := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖G' σ p‖ * (1 + ‖p‖) ^ k
        ≤ (‖fderiv ℝ (fhat : Position → ℂ) y‖ * ‖boostCurveDeriv ξ σ‖) * (1 + ‖p‖) ^ k :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) hpos.le
      _ ≤ (‖fderiv ℝ (fhat : Position → ℂ) y‖ * (2 * Real.exp 1 * ‖ξ‖)) * (1 + ‖p‖) ^ k := by
          gcongr
          exact norm_boostCurveDeriv_le hσ ξ
      _ = 2 * Real.exp 1 * ((1 + ‖p‖) ^ k * ‖ξ‖ * ‖fderiv ℝ (fhat : Position → ℂ) y‖) := by ring
      _ ≤ 2 * Real.exp 1 * ((m + 2) * (B0 + Real.exp 1 ^ (k + 1) * Bk) * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h1p (by positivity)
      _ = M := by dsimp [M]; ring
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun σ : ℝ =>
      ∫ p : Momentum, ‖slope (fun s => G s p) 0 σ - G' 0 p‖ ^ 2 ∂(massShellMeasure m hm))
      (𝓝[≠] 0) (𝓝 0) := by
    have hdom_int : Integrable (fun p : Momentum => (2 * M) ^ 2 * (1 + ‖p‖) ^ (-(k : ℝ)))
        (massShellMeasure m hm) := hk.const_mul ((2 * M) ^ 2)
    have hG_cont (σ : ℝ) : Continuous (G σ) := by
      have hc (j : Fin 4) : Continuous (fun p : Momentum => (massShellEmbed m hm p) j) :=
        (PiLp.continuous_apply 2 (fun _ => ℝ) j).comp (massShellEmbed_continuous m hm)
      exact fhat.continuous.comp
        ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => by
          fin_cases i
          · exact (continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))
          · exact (continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))
          · exact hc 2
          · exact hc 3))
    have hG'0_cont : Continuous (G' 0) := by
      have hfun : G' 0 = fun p => -massShellRestrictionFn m hm (boostDerivTestFn f) p :=
        funext hG'0
      rw [hfun]
      exact (massShellRestrictionFn_continuous m hm (boostDerivTestFn f)).neg
    have h0 := tendsto_integral_filter_of_dominated_convergence
      (fun p : Momentum => (2 * M) ^ 2 * (1 + ‖p‖) ^ (-(k : ℝ)))
      (F := fun σ p => ‖slope (fun s => G s p) 0 σ - G' 0 p‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun σ => by
        have hcont : Continuous (fun p => slope (fun s => G s p) 0 σ - G' 0 p) := by
          have h1 : (fun p => slope (fun s => G s p) 0 σ - G' 0 p) =
              fun p => σ⁻¹ • (G σ p - G 0 p) - G' 0 p := by
            funext p; simp [slope_def_module]
          rw [h1]
          exact (((hG_cont σ).sub (hG_cont 0)).const_smul σ⁻¹).sub hG'0_cont
        exact (hcont.norm.pow 2).aestronglyMeasurable)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
          self_mem_nhdsWithin] with σ hσball hσne
        refine ae_of_all _ fun p => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hmv := (convex_ball (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s => G s p) (f' := fun s => G' s p)
          (C := M * (1 + ‖p‖) ^ (-(k : ℝ)))
          (fun s _ => (hG_deriv p s).hasDerivWithinAt)
          (fun s hs => hG'_bound s (by simpa [Real.dist_eq] using (Metric.mem_ball.mp hs).le) p)
          (Metric.mem_ball_self zero_lt_one) hσball
        have hne : ‖σ - 0‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hσne))
        have hsl : ‖slope (fun s => G s p) 0 σ‖ ≤ M * (1 + ‖p‖) ^ (-(k : ℝ)) := by
          rw [slope_def_module, norm_smul, norm_inv]
          calc ‖σ - 0‖⁻¹ * ‖G σ p - G 0 p‖
              ≤ ‖σ - 0‖⁻¹ * (M * (1 + ‖p‖) ^ (-(k : ℝ)) * ‖σ - 0‖) :=
                mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (norm_nonneg _))
            _ = M * (1 + ‖p‖) ^ (-(k : ℝ)) := by field_simp [hne]
        have h0le := hG'_bound 0 (by simp) p
        have htri : ‖slope (fun s => G s p) 0 σ - G' 0 p‖ ≤ 2 * M * (1 + ‖p‖) ^ (-(k : ℝ)) := by
          calc _ ≤ ‖slope (fun s => G s p) 0 σ‖ + ‖G' 0 p‖ := norm_sub_le _ _
            _ ≤ M * (1 + ‖p‖) ^ (-(k : ℝ)) + M * (1 + ‖p‖) ^ (-(k : ℝ)) := add_le_add hsl h0le
            _ = 2 * M * (1 + ‖p‖) ^ (-(k : ℝ)) := by ring
        have hrp_le1 : (1 + ‖p‖) ^ (-(k : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg p]))
        have hrp_sq : ((1 + ‖p‖) ^ (-(k : ℝ))) ^ 2 ≤ (1 + ‖p‖) ^ (-(k : ℝ)) := by
          rw [sq]
          exact mul_le_of_le_one_right (by positivity) hrp_le1
        calc ‖slope (fun s => G s p) 0 σ - G' 0 p‖ ^ 2
            ≤ (2 * M * (1 + ‖p‖) ^ (-(k : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = (2 * M) ^ 2 * ((1 + ‖p‖) ^ (-(k : ℝ))) ^ 2 := by ring
          _ ≤ (2 * M) ^ 2 * (1 + ‖p‖) ^ (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_left hrp_sq (sq_nonneg _))
      hdom_int
      (ae_of_all _ fun p => by
        have hd := hasDerivAt_iff_tendsto_slope.mp (hG_deriv p 0)
        simpa only [zero_pow (by decide : 2 ≠ 0)] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2)
    simpa only [integral_zero] using h0
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ _
  have hnorm_sq : ‖slope (fun s : ℝ =>
      poincareOneParticle m hm (poincBoost s) (massShellRestriction m hm f)) 0 σ -
      -(massShellRestriction m hm (boostDerivTestFn f))‖ ^ 2 =
      ∫ p : Momentum, ‖slope (fun s => G s p) 0 σ - G' 0 p‖ ^ 2 ∂(massShellMeasure m hm) := by
    let uσ : Lp ℂ 2 (massShellMeasure m hm) :=
      toLp1 m hm (poincareOneParticle m hm (poincBoost σ) (massShellRestriction m hm f))
    let u0 : Lp ℂ 2 (massShellMeasure m hm) :=
      toLp1 m hm (poincareOneParticle m hm (poincBoost 0) (massShellRestriction m hm f))
    let du : Lp ℂ 2 (massShellMeasure m hm) :=
      toLp1 m hm (massShellRestriction m hm (boostDerivTestFn f))
    let w : Lp ℂ 2 (massShellMeasure m hm) := (σ - 0)⁻¹ • (uσ - u0) - -du
    have hw_eq : ‖slope (fun s : ℝ =>
        poincareOneParticle m hm (poincBoost s) (massShellRestriction m hm f)) 0 σ -
        -(massShellRestriction m hm (boostDerivTestFn f))‖ = ‖w‖ := by
      rw [slope_def_module]
      rfl
    rw [hw_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (inner ℂ w w).re = _
    rw [MeasureTheory.L2.inner_def]
    refine (congrArg Complex.re (integral_congr_ae
      (g := fun p => ((‖slope (fun s => G s p) 0 σ - G' 0 p‖ ^ 2 : ℝ) : ℂ)) ?_)).trans ?_
    · filter_upwards [Lp.coeFn_sub ((σ - 0)⁻¹ • (uσ - u0)) (-du),
        Lp.coeFn_smul ((σ - 0)⁻¹ : ℝ) (uσ - u0),
        Lp.coeFn_sub uσ u0, Lp.coeFn_neg du,
        hU_ae σ, hU_ae 0,
        (massShellRestrictionFn_memLp m hm (boostDerivTestFn f)).coeFn_toLp]
        with p hsub1 hsmul hsub2 hneg hσp h0p hdp
      change inner ℂ (w p) (w p) = _
      change du p = massShellRestrictionFn m hm (boostDerivTestFn f) p at hdp
      dsimp only [w]
      rw [hsub1, Pi.sub_apply, hsmul, Pi.smul_apply, hsub2, Pi.sub_apply,
        hneg, Pi.neg_apply, hσp, h0p, hdp, ← hG'0 p, slope_def_module,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    · rw [integral_complex_ofReal, Complex.ofReal_re]
  dsimp only [Function.comp_def]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

end BoostGeneratorSchwartz

section CoherentBoostExpectation

def wedgeWeylUnitary (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
  segalWeyl m hm (massShellRestriction m hm f) 1

def wedgeWeylState (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) : ScalarFockSpace m hm :=
  wedgeWeylUnitary m hm f (vacuum (OneParticleSpace m hm))

def wedgeCoherentModularEnergy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) : ℝ :=
  -2 * Real.pi *
    (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm (boostDerivTestFn f))).im

theorem wedgeCoherentModularEnergy_eq_pauliJordan (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeCoherentModularEnergy m hm f =
      -Real.pi *
        PauliJordan.distribution m hm (PauliJordan.correlation f (boostDerivTestFn f)) := by
  rw [PauliJordan.distribution_correlation]
  unfold wedgeCoherentModularEnergy
  ring

theorem wedgeWeylUnitary_star_mul (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    star (wedgeWeylUnitary m hm f) * wedgeWeylUnitary m hm f = 1 := by
  ext Ψ
  unfold wedgeWeylUnitary
  rw [segalWeyl_star]
  change segalWeyl m hm (massShellRestriction m hm f) (-1)
      (segalWeyl m hm (massShellRestriction m hm f) 1 Ψ) = Ψ
  rw [segalWeyl_add, neg_add_cancel, segalWeyl_zero]

theorem wedgeWeylUnitary_mul_star (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeWeylUnitary m hm f * star (wedgeWeylUnitary m hm f) = 1 := by
  ext Ψ
  unfold wedgeWeylUnitary
  rw [segalWeyl_star]
  change segalWeyl m hm (massShellRestriction m hm f) 1
      (segalWeyl m hm (massShellRestriction m hm f) (-1) Ψ) = Ψ
  rw [segalWeyl_add, add_neg_cancel, segalWeyl_zero]

theorem wedgeWeylState_norm (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ‖wedgeWeylState m hm f‖ = 1 := by
  change ‖segalWeyl m hm (massShellRestriction m hm f) 1 (vacS m hm)‖ = 1
  rw [segalWeyl_norm, vacS_norm]

private theorem wedgeWeylState_eq_expVecS (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeWeylState m hm f =
      Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
        expVecS m hm (Complex.I • massShellRestriction m hm f) := by
  change segalWeyl m hm (massShellRestriction m hm f) 1 (vacS m hm) = _
  rw [← expVecS_zero m hm, segalWeyl_expVecS]
  simp only [one_pow, one_div, Complex.ofReal_one, mul_one, inner_zero_right, mul_zero, add_zero,
    zero_add]
  congr 2
  ring

theorem wedgeWeylState_eq_expVec (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeWeylState m hm f =
      Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
        expVec (Complex.I • massShellRestriction m hm f) :=
  wedgeWeylState_eq_expVecS m hm f

theorem wedgeWeylState_boost_characteristic (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ) :
    inner ℂ (wedgeWeylState m hm f)
        (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm (wedgeWeylState m hm f)) =
      Complex.exp
        (inner ℂ (massShellRestriction m hm f)
            (poincareOneParticle m hm (0, xBoost (-2 * Real.pi * t))
              (massShellRestriction m hm f)) -
          ((‖massShellRestriction m hm f‖ ^ 2 : ℝ) : ℂ)) := by
  rw [stoneGroupB_fockBoostPVM]
  change inner ℂ (wedgeWeylState m hm f)
      (poincare m hm (poincBoost (-2 * Real.pi * t)) (wedgeWeylState m hm f)) = _
  rw [wedgeWeylState_eq_expVecS m hm f, map_smul, inner_smul_left, inner_smul_right]
  change (starRingEnd ℂ) (Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ))) *
      (Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) *
        inner ℂ (expVecS m hm (Complex.I • massShellRestriction m hm f))
          (secondQuantization _ (poincareOneParticle m hm (poincBoost (-2 * Real.pi * t)))
            (expVecS m hm (Complex.I • massShellRestriction m hm f)))) = _
  rw [secondQuantization_expVecS, map_smul, inner_expVecS, inner_smul_left, inner_smul_right,
    Complex.conj_I, ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  have hIi : (-Complex.I) * (Complex.I * inner ℂ (massShellRestriction m hm f)
      (poincareOneParticle m hm (poincBoost (-2 * Real.pi * t)) (massShellRestriction m hm f))) =
      inner ℂ (massShellRestriction m hm f)
        (poincareOneParticle m hm (poincBoost (-2 * Real.pi * t))
          (massShellRestriction m hm f)) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [hIi]
  change ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ) : ℂ) +
      ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ) : ℂ) +
      inner ℂ (massShellRestriction m hm f)
        (poincareOneParticle m hm (0, xBoost (-2 * Real.pi * t))
          (massShellRestriction m hm f)) = _
  push_cast
  ring

theorem wedgeWeylState_mem_boostGenerator_domain (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ∃ hdom : wedgeWeylState m hm f ∈ (fockBoostGroup m hm).generator.domain,
      Integrable (fun s : ℝ => s)
        (BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) (wedgeWeylState m hm f)) ∧
      -(inner ℂ (wedgeWeylState m hm f)
          ((fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm f, hdom⟩)).re =
        wedgeCoherentModularEnergy m hm f := by
  let u : OneParticleSpace m hm := massShellRestriction m hm f
  let v : OneParticleSpace m hm := -(massShellRestriction m hm (boostDerivTestFn f))
  let U1 : ℝ → OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm :=
    fun σ => poincareOneParticle m hm (poincBoost σ)
  have hU1_mul (σ s : ℝ) (x : OneParticleSpace m hm) : U1 (σ + s) x = U1 σ (U1 s x) := by
    dsimp only [U1]
    rw [← poincBoost_mul, poincareOneParticle_mul]
    rfl
  have hU1_zero (x : OneParticleSpace m hm) : U1 0 x = x := by
    dsimp only [U1]
    rw [poincBoost_zero, poincareOneParticle_one]
    rfl
  have hU1_deriv (σ : ℝ) : HasDerivAt (fun s : ℝ => U1 s u) (U1 σ v) σ := by
    have h0 : HasDerivAt (fun s : ℝ => U1 s u) v 0 := hasDerivAt_poincareOneParticle_xBoost m hm f
    have hcomp : HasDerivAt (fun s : ℝ => U1 σ (U1 (s - σ) u)) (U1 σ v) σ := by
      have hlin : HasDerivAt (fun s : ℝ => s - σ) 1 σ := (hasDerivAt_id σ).sub_const σ
      have h0' : HasDerivAt (fun s : ℝ => U1 s u) v (σ - σ) := by
        simpa only [sub_self] using h0
      have h1 : HasDerivAt (fun s : ℝ => U1 (s - σ) u) v σ := by
        have hs := HasDerivAt.scomp (h := fun s : ℝ => s - σ) σ h0' hlin
        change HasDerivAt (fun s : ℝ => U1 (s - σ) u) ((1 : ℝ) • v) σ at hs
        rwa [one_smul] at hs
      exact ((U1 σ).toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ h1
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [← hU1_mul, add_sub_cancel]
  let α : ℝ → ℂ := fun σ => inner ℂ u (U1 σ u)
  let α' : ℝ → ℂ := fun σ => inner ℂ u (U1 σ v)
  have hα_deriv (σ : ℝ) : HasDerivAt α (α' σ) σ :=
    ((innerSL ℂ u).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ (hU1_deriv σ)
  have hα'_eq (σ : ℝ) : α' σ = inner ℂ (U1 (-σ) u) v := by
    dsimp only [α']
    rw [← (U1 (-σ)).inner_map_map u (U1 σ v), ← hU1_mul, neg_add_cancel, hU1_zero]
  have hα'_deriv0 : HasDerivAt α' (inner ℂ (-v) v) 0 := by
    have hfun : α' = fun σ => (starRingEnd ℂ) (inner ℂ v (U1 (-σ) u)) := by
      funext σ
      rw [hα'_eq σ, inner_conj_symm]
    rw [hfun]
    have hneg : HasDerivAt (fun s : ℝ => U1 (-s) u) (-v) 0 := by
      have h0' : HasDerivAt (fun s : ℝ => U1 s u) (U1 0 v) (-0) := by
        simpa only [neg_zero] using hU1_deriv 0
      have h1 := h0'.scomp 0 (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun s : ℝ => U1 (-s) u) ((-1 : ℝ) • U1 0 v) 0 at h1
      rwa [hU1_zero, neg_one_smul] at h1
    have hinner := ((innerSL ℂ v).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hneg
    have hconj := (Complex.conjCLE.hasFDerivAt).comp_hasDerivAt 0 hinner
    refine hconj.congr_deriv ?_
    change (starRingEnd ℂ) (inner ℂ v (-v)) = inner ℂ (-v) v
    exact inner_conj_symm (-v) v
  have hre_uv0 : (inner ℂ u v).re = 0 := by
    have hconst : HasDerivAt (fun σ : ℝ => (inner ℂ (U1 σ u) (U1 σ u)).re) 0 0 := by
      have heq : (fun σ : ℝ => (inner ℂ (U1 σ u) (U1 σ u)).re) = fun _ => ‖u‖ ^ 2 := by
        funext σ
        change RCLike.re (inner ℂ (U1 σ u) (U1 σ u)) = ‖u‖ ^ 2
        rw [inner_self_eq_norm_sq, (U1 σ).norm_map]
      rw [heq]
      exact hasDerivAt_const 0 (‖u‖ ^ 2)
    have hprod : HasDerivAt (fun σ : ℝ => (inner ℂ (U1 σ u) (U1 σ u)).re)
        (2 * (inner ℂ u v).re) 0 := by
      let : InnerProductSpace ℝ (OneParticleSpace m hm) := InnerProductSpace.complexToReal
      have h1 : HasDerivAt (fun σ : ℝ => inner ℝ (U1 σ u) (U1 σ u))
          (inner ℝ (U1 0 u) (U1 0 v) + inner ℝ (U1 0 v) (U1 0 u)) 0 :=
        (hU1_deriv 0).inner ℝ (hU1_deriv 0)
      refine h1.congr_deriv ?_
      change (inner ℂ (U1 0 u) (U1 0 v)).re + (inner ℂ (U1 0 v) (U1 0 u)).re = 2 * (inner ℂ u v).re
      rw [hU1_zero, hU1_zero]
      have hsym : (inner ℂ v u).re = (inner ℂ u v).re := inner_re_symm (𝕜 := ℂ) v u
      linarith
    linarith [hconst.unique hprod]
  let φ : ℝ → ℂ := fun t => Complex.exp (α (-2 * Real.pi * t) - ((‖u‖ ^ 2 : ℝ) : ℂ))
  let φ' : ℝ → ℂ := fun t => φ t * (((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * t))
  have hφ_eq (t : ℝ) :
      inner ℂ (wedgeWeylState m hm f)
          (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm (wedgeWeylState m hm f)) =
        φ t :=
    wedgeWeylState_boost_characteristic m hm f t
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 * Real.pi)
    have hαt : HasDerivAt (fun s : ℝ => α (-2 * Real.pi * s))
        (((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * t)) t := by
      have h := (hα_deriv (-2 * Real.pi * t)).scomp t hlin
      change HasDerivAt (fun s : ℝ => α (-2 * Real.pi * s))
        ((-2 * Real.pi) • α' (-2 * Real.pi * t)) t at h
      rwa [Complex.real_smul] at h
    exact (hαt.sub_const ((‖u‖ ^ 2 : ℝ) : ℂ)).cexp
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ, α]
    rw [mul_zero, hU1_zero, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    change Complex.exp (((‖u‖ : ℂ) ^ 2) - ((‖u‖ : ℂ) ^ 2)) = 1
    rw [sub_self, Complex.exp_zero]
  have hφ'0 : φ' 0 =
      ((2 * Real.pi : ℝ) : ℂ) * inner ℂ u (massShellRestriction m hm (boostDerivTestFn f)) := by
    dsimp only [φ', α', v]
    rw [hφ0, one_mul, mul_zero, hU1_zero, inner_neg_right]
    push_cast
    ring
  have hφ'0_re : (φ' 0).re = 0 := by
    dsimp only [φ', α']
    rw [hφ0, one_mul, mul_zero, hU1_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hre_uv0, mul_zero]
  have hφ'_deriv0 : DifferentiableAt ℝ (fun t : ℝ => (φ' t).re) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * Real.pi)
    have hα't : HasDerivAt (fun s : ℝ => α' (-2 * Real.pi * s))
        (((-2 * Real.pi : ℝ) : ℂ) * inner ℂ (-v) v) 0 := by
      have h0' : HasDerivAt α' (inner ℂ (-v) v) (-2 * Real.pi * 0) := by
        simpa only [mul_zero] using hα'_deriv0
      have h := h0'.scomp 0 hlin
      change HasDerivAt (fun s : ℝ => α' (-2 * Real.pi * s))
        ((-2 * Real.pi) • inner ℂ (-v) v) 0 at h
      rwa [Complex.real_smul] at h
    have hprod : DifferentiableAt ℝ φ' 0 :=
      (hφ_deriv 0).differentiableAt.mul (hα't.const_mul ((-2 * Real.pi : ℝ) : ℂ)).differentiableAt
    exact (Complex.reCLM.differentiableAt).comp 0 hprod
  let F : ℝ → ℝ := fun t => 2 - 2 * (φ t).re
  let G : ℝ → ℝ := fun t => -2 * (φ' t).re
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hG0 : G 0 = 0 := by simp [G, hφ'0_re]
  have hFG (t : ℝ) : HasDerivAt F (G t) t := by
    have hre : HasDerivAt (fun s : ℝ => (φ s).re) ((φ' t).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
    have h := (hasDerivAt_const t (2 : ℝ)).sub (hre.const_mul 2)
    refine h.congr_deriv ?_
    dsimp only [G]
    ring
  have hG_diff : HasDerivAt G (deriv G 0) 0 :=
    (hφ'_deriv0.const_mul (-2)).hasDerivAt
  have h2_lim : Tendsto (fun t : ℝ =>
      (2 - 2 * (inner ℂ (wedgeWeylState m hm f)
          (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm (wedgeWeylState m hm f))).re) /
        t ^ 2) (𝓝[≠] 0) (𝓝 (deriv G 0 / 2)) := by
    have ht : Tendsto (fun t : ℝ => F t / t ^ 2) (𝓝[≠] 0) (𝓝 (deriv G 0 / 2)) := by
      have hslope : Tendsto (fun c : ℝ => (G c / c) / 2) (𝓝[≠] 0) (𝓝 (deriv G 0 / 2)) := by
        have hs := hasDerivAt_iff_tendsto_slope.mp hG_diff
        have hs' : Tendsto (fun c : ℝ => G c / c) (𝓝[≠] 0) (𝓝 (deriv G 0)) := by
          refine hs.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with c _
          simp [slope_def_field, hG0]
        exact hs'.div_const 2
      rw [Metric.tendsto_nhdsWithin_nhds] at hslope ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := hslope ε hε
      refine ⟨δ, hδ, fun {t} htne htdist => ?_⟩
      have htab : |t| < δ := by simpa [Real.dist_eq] using htdist
      rcases lt_or_gt_of_ne htne with hneg | hpos
      · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
          (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s)
          hneg
          (fun s _ => (hFG s).continuousAt.continuousWithinAt)
          (fun s _ => hFG s)
          (fun s _ => (continuous_pow 2).continuousAt.continuousWithinAt)
          (fun s _ => (hasDerivAt_pow 2 s).congr_deriv (by norm_num))
        have hc_ne : c ≠ 0 := hc.2.ne
        have hcdist : dist c 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]
          have hab : -t < δ := by rwa [abs_of_neg hneg] at htab
          linarith [hc.1]
        have heq : F t / t ^ 2 = (G c / c) / 2 := by
          rw [hF0, zero_pow (by decide : 2 ≠ 0), zero_sub, zero_sub] at hrat
          have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
          rw [div_div, div_eq_div_iff ht2 (mul_ne_zero hc_ne two_ne_zero)]
          linarith
        rw [heq]
        exact hδ_spec hc_ne hcdist
      · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
          (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s)
          hpos
          (fun s _ => (hFG s).continuousAt.continuousWithinAt)
          (fun s _ => hFG s)
          (fun s _ => (continuous_pow 2).continuousAt.continuousWithinAt)
          (fun s _ => (hasDerivAt_pow 2 s).congr_deriv (by norm_num))
        have hc_ne : c ≠ 0 := hc.1.ne'
        have hcdist : dist c 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
          have hab : t < δ := by rwa [abs_of_pos hpos] at htab
          linarith [hc.2]
        have heq : F t / t ^ 2 = (G c / c) / 2 := by
          rw [hF0, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero] at hrat
          have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
          rw [div_div, div_eq_div_iff ht2 (mul_ne_zero hc_ne two_ne_zero)]
          linarith
        rw [heq]
        exact hδ_spec hc_ne hcdist
    refine ht.congr fun t => ?_
    rw [hφ_eq t]
  have hd_char : HasDerivAt (fun t : ℝ =>
      inner ℂ (wedgeWeylState m hm f)
        (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm (wedgeWeylState m hm f)))
      (φ' 0) 0 := by
    have hfun : (fun t : ℝ => inner ℂ (wedgeWeylState m hm f)
        (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm (wedgeWeylState m hm f))) = φ :=
      funext hφ_eq
    rw [hfun]
    exact hφ_deriv 0
  obtain ⟨hdomB, hintR, hgen_inner, hmom⟩ :=
    mem_generator_domain_and_moment_of_second_diff_tendsto
      (fockBoostPVM m hm) (wedgeWeylState_norm m hm f) h2_lim hd_char
  have hgroup : BorelPVM.stoneGroupB (fockBoostPVM m hm) = fockBoostGroup m hm :=
    stoneGroupB_fockBoostPVM m hm
  have hdom : wedgeWeylState m hm f ∈ (fockBoostGroup m hm).generator.domain := by
    rwa [← hgroup]
  refine ⟨hdom, hintR, ?_⟩
  have hre_gen : -(inner ℂ (wedgeWeylState m hm f)
      ((fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm f, hdom⟩)).re =
      -(∫ s : ℝ, s ∂(BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) (wedgeWeylState m hm f))) := by
    have heq_gen : (fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm f, hdom⟩ =
        (BorelPVM.stoneGroupB (fockBoostPVM m hm)).generator.toFun
          ⟨wedgeWeylState m hm f, hdomB⟩ :=
      generator_toFun_eq_of_group_eq hgroup.symm hdom hdomB
    rw [heq_gen, hgen_inner, Complex.ofReal_re]
  rw [hre_gen, hmom, hφ'0]
  unfold wedgeCoherentModularEnergy
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

end CoherentBoostExpectation

section WedgeArakiEntropyMain

def wedgeUnitaryRelativeData (m : ℝ) (hm : 0 < m)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huM : u ∈ wedgeVN m hm) (huL : star u * u = 1) (huR : u * star u = 1) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
  unitaryExcitationRelativeData (wedgeStandardModularData m hm) u huM huL huR

theorem wedge_unitary_arakiRelativeEntropy_eq_boost_energy (m : ℝ) (hm : 0 < m)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huM : u ∈ wedgeVN m hm) (huL : star u * u = 1) (huR : u * star u = 1)
    (hdom : u (vacuum (OneParticleSpace m hm)) ∈ (fockBoostGroup m hm).generator.domain) :
    0 ≤ -(inner ℂ (u (vacuum (OneParticleSpace m hm)))
        ((fockBoostGroup m hm).generator.toFun
          ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩)).re ∧
    arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u huM huL huR) =
      ENNReal.ofReal (-(inner ℂ (u (vacuum (OneParticleSpace m hm)))
        ((fockBoostGroup m hm).generator.toFun
          ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩)).re) ∧
    arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u huM huL huR) < ⊤ := by
  have hgroup : BorelPVM.stoneGroupB (fockBoostPVM m hm) = fockBoostGroup m hm :=
    stoneGroupB_fockBoostPVM m hm
  have hdomB : u (vacuum (OneParticleSpace m hm)) ∈
      (BorelPVM.stoneGroupB (fockBoostPVM m hm)).generator.domain := by
    rwa [hgroup]
  have hres := arakiRelativeEntropy_unitary_eq_neg_generator_inner
    (wedgeStandardModularData m hm) (fockBoostPVM m hm) rfl u huM huL huR hdomB
  have heq : (fockBoostGroup m hm).generator.toFun ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩ =
      (BorelPVM.stoneGroupB (fockBoostPVM m hm)).generator.toFun
        ⟨u (vacuum (OneParticleSpace m hm)), hdomB⟩ :=
    generator_toFun_eq_of_group_eq hgroup.symm hdom hdomB
  rw [heq]
  exact hres

theorem wedge_unitary_araki_unruh_temperature_bridge (m : ℝ) (hm : 0 < m)
    {ħ κ : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huM : u ∈ wedgeVN m hm) (huL : star u * u = 1) (huR : u * star u = 1)
    (hdom : u (vacuum (OneParticleSpace m hm)) ∈ (fockBoostGroup m hm).generator.domain) :
    let βU : ℝ := 2 * Real.pi / κ
    let K_boost : ℝ :=
      (-(inner ℂ (u (vacuum (OneParticleSpace m hm)))
        ((fockBoostGroup m hm).generator.toFun
          ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩)).re) / (2 * Real.pi)
    βU * PhysProof.ClausiusHorizon.unruhTemperature ħ κ = ħ ∧
    arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u huM huL huR) =
      ENNReal.ofReal (βU * (κ * K_boost)) ∧
    0 ≤ K_boost := by
  intro βU K_boost
  have hT : βU * PhysProof.ClausiusHorizon.unruhTemperature ħ κ = ħ :=
    (rindler_unruh_kms_temperature m hm hħ hκ huM huM).1
  obtain ⟨hnn, hval, _⟩ :=
    wedge_unitary_arakiRelativeEntropy_eq_boost_energy m hm u huM huL huR hdom
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have halg : βU * (κ * K_boost) =
      -(inner ℂ (u (vacuum (OneParticleSpace m hm)))
        ((fockBoostGroup m hm).generator.toFun
          ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩)).re := by
    dsimp only [βU, K_boost]
    field_simp [hκ.ne', hpi]
  refine ⟨hT, ?_, div_nonneg hnn (by positivity)⟩
  rw [halg]
  exact hval

theorem wedgeWeylUnitary_mem_wedgeVN (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    wedgeWeylUnitary m hm f ∈ wedgeVN m hm :=
  le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
    (WithLp.ofLp ⁻¹' rightRindlerWedge) f hfW 1)

def wedgeWeylRelativeData (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
  wedgeUnitaryRelativeData m hm (wedgeWeylUnitary m hm f)
    (wedgeWeylUnitary_mem_wedgeVN m hm f hfW)
    (wedgeWeylUnitary_star_mul m hm f)
    (wedgeWeylUnitary_mul_star m hm f)

def wedgeWeylPairRelativeData (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    (hgW : Function.support (g : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
  unitaryPairRelativeData (wedgeStandardModularData m hm)
    (wedgeWeylUnitary m hm f) (wedgeWeylUnitary m hm g)
    (wedgeWeylUnitary_mem_wedgeVN m hm f hfW)
    (wedgeWeylUnitary_star_mul m hm f) (wedgeWeylUnitary_mul_star m hm f)
    (wedgeWeylUnitary_mem_wedgeVN m hm g hgW)
    (wedgeWeylUnitary_star_mul m hm g) (wedgeWeylUnitary_mul_star m hm g)

private theorem massShellRestriction_eq_zero_of_xBoost_fixed (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4)
    (hfix : ∀ σ : ℝ, poincareOneParticle m hm (0, xBoost σ) (massShellRestriction m hm f) =
      massShellRestriction m hm f) :
    massShellRestriction m hm f = 0 := by
  have hfn_eq (σ : ℝ) :
      massShellRestrictionFn m hm f ∘ lorentzShellMap m (sl2c_to_lorentz (xBoost σ)) =
        massShellRestrictionFn m hm f := by
    have hpoinc : poincareOneParticle m hm (poincBoost σ) (massShellRestriction m hm f) =
        lorentzPullback m hm (sl2c_to_lorentz (xBoost σ)) (massShellRestriction m hm f) := by
      unfold poincareOneParticle poincBoost
      simp [oneParticleTranslation_zero]
    let φ := lorentzShellMap m (sl2c_to_lorentz (xBoost σ))
    have hφ := lorentzShellMap_measurePreserving m hm (sl2c_to_lorentz (xBoost σ))
    have hae : (massShellRestrictionFn m hm f ∘ φ) =ᵐ[massShellMeasure m hm]
        massShellRestrictionFn m hm f := by
      have h1 := Lp.coeFn_compMeasurePreserving
        (toLp1 m hm (massShellRestriction m hm f)) hφ
      have h2 := hφ.quasiMeasurePreserving.ae_eq_comp
        (massShellRestrictionFn_memLp m hm f).coeFn_toLp
      have h3 := (massShellRestrictionFn_memLp m hm f).coeFn_toLp
      have h4 := Lp.ext_iff.mp (hpoinc.symm.trans (hfix σ))
      filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
      change massShellRestrictionFn m hm f (φ p) = massShellRestrictionFn m hm f p
      change (Lp.compMeasurePreserving φ hφ
        (toLp1 m hm (massShellRestriction m hm f))) p =
        (toLp1 m hm (massShellRestriction m hm f)) (φ p) at hp1
      change (toLp1 m hm (massShellRestriction m hm f)) (φ p) =
        massShellRestrictionFn m hm f (φ p) at hp2
      change (toLp1 m hm (massShellRestriction m hm f)) p = massShellRestrictionFn m hm f p at hp3
      change (Lp.compMeasurePreserving φ hφ
        (toLp1 m hm (massShellRestriction m hm f))) p =
        (toLp1 m hm (massShellRestriction m hm f)) p at hp4
      rw [← hp2, ← hp1, hp4, hp3]
    have hcont1 : Continuous (massShellRestrictionFn m hm f ∘ φ) :=
      (massShellRestrictionFn_continuous m hm f).comp
        (MassShellLorentz.shellHomeomorph m hm
          (MassShellLorentz.transposeLorentz (sl2c_to_lorentz (xBoost σ)))).continuous
    have hcont2 : Continuous (massShellRestrictionFn m hm f) :=
      massShellRestrictionFn_continuous m hm f
    by_contra hne
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hne
    let U := {p : Momentum | (massShellRestrictionFn m hm f ∘ φ) p ≠
      massShellRestrictionFn m hm f p}
    have hUopen : IsOpen U := isOpen_ne_fun hcont1 hcont2
    have hUpos : 0 < massShellMeasure m hm U :=
      massShellMeasure_pos_of_isOpen_nonempty m hm hUopen ⟨p₀, hp₀⟩
    have hUzero : massShellMeasure m hm U = 0 := by
      change ∀ᵐ p ∂(massShellMeasure m hm),
        (massShellRestrictionFn m hm f ∘ φ) p = massShellRestrictionFn m hm f p at hae
      rw [ae_iff] at hae
      exact hae
    exact hUpos.ne' hUzero
  have hzero (p : Momentum) : massShellRestrictionFn m hm f p = 0 := by
    obtain ⟨C, hC⟩ := (massShellRestrictionSchwartz m hm f).decay' 1 0
    have hdecay (q : Momentum) : ‖q‖ * ‖massShellRestrictionFn m hm f q‖ ≤ C := by
      have h := hC q
      rw [pow_one, norm_iteratedFDeriv_zero] at h
      change ‖q‖ * ‖massShellRestrictionSchwartz m hm f q‖ ≤ C at h
      rwa [massShellRestrictionSchwartz_eq] at h
    have hsum_pos : 0 < onShellEnergy m hm p + p 0 := by
      have hp0 : |p 0| < onShellEnergy m hm p := by
        have h1 : |p 0| ^ 2 ≤ ‖p‖ ^ 2 := by
          have := PiLp.norm_apply_le (p := (2 : ENNReal)) p 0
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
        have h2 : ‖p‖ ^ 2 < onShellEnergy m hm p ^ 2 := by
          rw [onShellEnergy_sq]; linarith [sq_pos_of_pos hm]
        exact (sq_lt_sq₀ (abs_nonneg _) (onShellEnergy_pos m hm p).le).mp (h1.trans_lt h2)
      linarith [(abs_lt.mp hp0).1]
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let B : ℝ := max C 0
    let A : ℝ := max (2 * (B / ε + |onShellEnergy m hm p - p 0| + 1))
      (onShellEnergy m hm p + p 0)
    let σ : ℝ := Real.log (A / (onShellEnergy m hm p + p 0))
    let q := lorentzShellMap m (sl2c_to_lorentz (xBoost σ)) p
    have hfq : massShellRestrictionFn m hm f q = massShellRestrictionFn m hm f p :=
      congrFun (hfn_eq σ) p
    have hq0 : q 0 = Real.sinh σ * onShellEnergy m hm p + Real.cosh σ * p 0 := by
      have h1 := congrArg (fun v : Position => v 1) (massShellEmbed_lorentzShellMap_xBoost m hm σ p)
      simpa [massShellEmbed, boostCurve, boostX] using h1
    have hq0_eq : q 0 = (Real.exp σ * (onShellEnergy m hm p + p 0) -
        Real.exp (-σ) * (onShellEnergy m hm p - p 0)) / 2 := by
      rw [hq0, Real.sinh_eq, Real.cosh_eq]
      ring
    have hA_ge_sum : onShellEnergy m hm p + p 0 ≤ A := le_max_right _ _
    have hA_ge_tgt : 2 * (B / ε + |onShellEnergy m hm p - p 0| + 1) ≤ A := le_max_left _ _
    have harg_pos : 0 < A / (onShellEnergy m hm p + p 0) :=
      div_pos (lt_of_lt_of_le hsum_pos hA_ge_sum) hsum_pos
    have hexp_σ : Real.exp σ = A / (onShellEnergy m hm p + p 0) :=
      Real.exp_log harg_pos
    have hexp_prod : Real.exp σ * (onShellEnergy m hm p + p 0) = A := by
      rw [hexp_σ, div_mul_cancel₀ _ hsum_pos.ne']
    have hexp_ge1 : 1 ≤ Real.exp σ := by
      rw [hexp_σ, one_le_div hsum_pos]
      exact hA_ge_sum
    have hexp_neg_le1 : Real.exp (-σ) ≤ 1 := by
      rw [Real.exp_neg]
      exact inv_le_one_of_one_le₀ hexp_ge1
    have hq0_ge : B / ε + 1 ≤ q 0 := by
      rw [hq0_eq, hexp_prod]
      have hrem : Real.exp (-σ) * (onShellEnergy m hm p - p 0) ≤ |onShellEnergy m hm p - p 0| := by
        calc Real.exp (-σ) * (onShellEnergy m hm p - p 0)
            ≤ Real.exp (-σ) * |onShellEnergy m hm p - p 0| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
          _ ≤ 1 * |onShellEnergy m hm p - p 0| :=
              mul_le_mul_of_nonneg_right hexp_neg_le1 (abs_nonneg _)
          _ = |onShellEnergy m hm p - p 0| := one_mul _
      linarith [abs_nonneg (onShellEnergy m hm p - p 0)]
    have hnorm_q : B / ε + 1 ≤ ‖q‖ := by
      have hle : |q 0| ≤ ‖q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) q 0
      exact hq0_ge.trans ((le_abs_self (q 0)).trans hle)
    have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le (by positivity) hnorm_q
    have hbd : ‖massShellRestrictionFn m hm f p‖ ≤ B / ‖q‖ := by
      rw [← hfq, le_div_iff₀ hq_pos, mul_comm]
      exact (hdecay q).trans (le_max_left C 0)
    calc ‖massShellRestrictionFn m hm f p‖ ≤ B / ‖q‖ := hbd
      _ ≤ B / (B / ε + 1) := div_le_div_of_nonneg_left (le_max_right C 0) (by positivity) hnorm_q
      _ ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have : B = ε * (B / ε) := by field_simp [hε.ne']
          nlinarith [hε]
  exact oneParticle_eq_zero_of_fn_zero m hm f hzero

theorem wedge_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    (wedgeWeylState m hm f ∈ (fockBoostGroup m hm).generator.domain) ∧
    0 ≤ wedgeCoherentModularEnergy m hm f ∧
    arakiRelativeEntropy (wedgeWeylRelativeData m hm f hfW) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm f) ∧
    arakiRelativeEntropy (wedgeWeylRelativeData m hm f hfW) < ⊤ ∧
    (arakiRelativeEntropy (wedgeWeylRelativeData m hm f hfW) = 0 ↔
      massShellRestriction m hm f = 0) ∧
    (arakiRelativeEntropy (wedgeWeylRelativeData m hm f hfW) = 0 ↔
      wedgeWeylState m hm f = vacuum (OneParticleSpace m hm)) := by
  obtain ⟨hdom, _, hgen_eq⟩ := wedgeWeylState_mem_boostGenerator_domain m hm f
  obtain ⟨hnn, hval, hfin⟩ := wedge_unitary_arakiRelativeEntropy_eq_boost_energy m hm
    (wedgeWeylUnitary m hm f) (wedgeWeylUnitary_mem_wedgeVN m hm f hfW)
    (wedgeWeylUnitary_star_mul m hm f) (wedgeWeylUnitary_mul_star m hm f) hdom
  change 0 ≤ -(inner ℂ (wedgeWeylState m hm f)
    ((fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm f, hdom⟩)).re at hnn
  change arakiRelativeEntropy (wedgeWeylRelativeData m hm f hfW) =
    ENNReal.ofReal (-(inner ℂ (wedgeWeylState m hm f)
      ((fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm f, hdom⟩)).re) at hval
  change arakiRelativeEntropy (wedgeWeylRelativeData m hm f hfW) < ⊤ at hfin
  rw [hgen_eq] at hnn hval
  have hzero_iff_R : arakiRelativeEntropy (wedgeWeylRelativeData m hm f hfW) = 0 ↔
      massShellRestriction m hm f = 0 := by
    constructor
    · intro hz
      let S := wedgeWeylRelativeData m hm f hfW
      have h1_le : ENNReal.ofReal (arakiApprox S 1) ≤ 0 :=
        (le_iSup (fun M : ℕ => ENNReal.ofReal (arakiApprox S M)) 1).trans hz.le
      have h1_zero : arakiApprox S 1 = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm h1_le bot_le)) (arakiApprox_nonneg S 1)
      have happrox1 : arakiApprox S 1 =
          ∫ u : ℝ, min (1 : ℝ) (kleinFn u) ∂(BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm)
            (wedgeWeylState m hm f)) := by
        unfold arakiApprox
        have hD1 : S.D.calculus (arakiCutoff 1) =
            (wedgeStandardModularData m hm).D.calculus (arakiCutoff 1) :=
          unitaryExcitationRelativeData_D_calculus (wedgeStandardModularData m hm)
            (wedgeWeylUnitary m hm f) (wedgeWeylUnitary_mem_wedgeVN m hm f hfW)
            (wedgeWeylUnitary_star_mul m hm f) (wedgeWeylUnitary_mul_star m hm f)
            (arakiCutoff 1)
        change (inner ℂ (wedgeWeylState m hm f)
            (S.D.calculus (arakiCutoff 1) (wedgeWeylState m hm f))).re = _
        rw [hD1]
        change (inner ℂ (wedgeWeylState m hm f)
            (BorelPVM.offDiagOpB (fockBoostPVM m hm) (arakiCutoff 1)
              (arakiCutoff 1).continuous.measurable (arakiCutoff 1).norm_coe_le_norm
              (wedgeWeylState m hm f))).re = _
        rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagIntegralB_self]
        have hfun : (fun t : ℝ => (arakiCutoff 1 t : ℂ)) =
            fun t => ((min (1 : ℝ) (kleinFn t) : ℝ) : ℂ) := by
          funext t; simp [arakiCutoff_apply]
        rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
      rw [happrox1] at h1_zero
      let μ := BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) (wedgeWeylState m hm f)
      have hint1 : Integrable (fun u : ℝ => min (1 : ℝ) (kleinFn u)) μ := by
        refine (integrable_const (1 : ℝ)).mono'
          (continuous_const.min (by unfold kleinFn; fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun u => ?_)
        rw [Real.norm_of_nonneg (le_min zero_le_one (kleinFn_nonneg u))]
        exact min_le_left _ _
      have hae0 : (fun u : ℝ => min (1 : ℝ) (kleinFn u)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun u => le_min zero_le_one (kleinFn_nonneg u))
          hint1).mp h1_zero
      have hae_u0 : (fun u : ℝ => u) =ᵐ[μ] 0 := by
        filter_upwards [hae0] with u hu
        change min (1 : ℝ) (kleinFn u) = 0 at hu
        by_contra hne
        have hp : 0 < min (1 : ℝ) (kleinFn u) :=
          lt_min zero_lt_one (kleinFn_pos_of_ne_zero hne)
        exact hp.ne' hu
      have hchar1 (t : ℝ) :
          inner ℂ (wedgeWeylState m hm f)
            (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm
              (wedgeWeylState m hm f)) = 1 := by
        rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.offDiagOpB_inner,
          BorelPVM.offDiagIntegralB_self]
        have hcongr : (fun u : ℝ => PhysProof.expFun t u) =ᵐ[μ] fun _ => (1 : ℂ) := by
          filter_upwards [hae_u0] with u hu
          change u = 0 at hu
          simp [PhysProof.expFun, hu]
        rw [integral_congr_ae hcongr, integral_const, Complex.real_smul, mul_one, Measure.real,
          BorelPVM.scalarPVMMeasureB_univ, wedgeWeylState_norm, mul_one,
          ENNReal.toReal_ofReal zero_le_one, Complex.ofReal_one]
      have hU1_fix : ∀ σ : ℝ,
          poincareOneParticle m hm (0, xBoost σ) (massShellRestriction m hm f) =
            massShellRestriction m hm f := by
        intro σ
        have hch := hchar1 (-σ / (2 * Real.pi))
        rw [wedgeWeylState_boost_characteristic] at hch
        have hmul : -2 * Real.pi * (-σ / (2 * Real.pi)) = σ := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi]
        rw [hmul] at hch
        have hnorm_e := congrArg norm hch
        rw [Complex.norm_exp, norm_one] at hnorm_e
        change Real.exp (inner ℂ (massShellRestriction m hm f)
            (poincareOneParticle m hm (poincBoost σ) (massShellRestriction m hm f)) -
            ((‖massShellRestriction m hm f‖ ^ 2 : ℝ) : ℂ)).re = 1 at hnorm_e
        have hre_eq : (inner ℂ (massShellRestriction m hm f)
            (poincareOneParticle m hm (poincBoost σ) (massShellRestriction m hm f))).re =
            ‖massShellRestriction m hm f‖ ^ 2 := by
          have h0 : (inner ℂ (massShellRestriction m hm f)
              (poincareOneParticle m hm (poincBoost σ) (massShellRestriction m hm f)) -
              ((‖massShellRestriction m hm f‖ ^ 2 : ℝ) : ℂ)).re = 0 :=
            Real.exp_injective (by simpa [Real.exp_zero] using hnorm_e)
          simp only [Complex.sub_re, Complex.ofReal_re] at h0
          linarith
        have hdiff0 : ‖poincareOneParticle m hm (poincBoost σ) (massShellRestriction m hm f) -
            massShellRestriction m hm f‖ ^ 2 = 0 := by
          rw [norm_sub_sq (𝕜 := ℂ), (poincareOneParticle m hm (poincBoost σ)).norm_map,
            inner_re_symm (𝕜 := ℂ)]
          simp only [RCLike.re_to_complex, hre_eq]
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
      exact massShellRestriction_eq_zero_of_xBoost_fixed m hm f hU1_fix
    · intro hR0
      rw [hval]
      have h0 : wedgeCoherentModularEnergy m hm f = 0 := by
        unfold wedgeCoherentModularEnergy
        rw [hR0, inner_zero_left, Complex.zero_im, mul_zero]
      rw [h0, ENNReal.ofReal_zero]
  have hzero_iff_vac : arakiRelativeEntropy (wedgeWeylRelativeData m hm f hfW) = 0 ↔
      wedgeWeylState m hm f = vacuum (OneParticleSpace m hm) := by
    rw [hzero_iff_R]
    constructor
    · intro hR0
      change segalWeyl m hm (massShellRestriction m hm f) 1 (vacS m hm) = vacS m hm
      rw [hR0, segalWeyl_zero_smearing]
    · intro hvac
      by_contra hne
      have hinner : inner ℂ (vacS m hm) (wedgeWeylState m hm f) =
          Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) := by
        rw [wedgeWeylState_eq_expVecS, inner_smul_right, ← expVecS_zero m hm, inner_expVecS,
          inner_zero_left, Complex.exp_zero, mul_one]
      have hvac' : wedgeWeylState m hm f = vacS m hm := hvac
      rw [hvac', inner_self_eq_norm_sq_to_K, vacS_norm] at hinner
      have hre := congrArg Complex.re hinner
      simp only [← Complex.ofReal_exp, Complex.ofReal_re] at hre
      have h0 : -(‖massShellRestriction m hm f‖ ^ 2 / 2) = 0 :=
        Real.exp_injective (by simpa [Real.exp_zero] using hre.symm)
      have hn0 : ‖massShellRestriction m hm f‖ = 0 := by
        nlinarith [norm_nonneg (massShellRestriction m hm f)]
      exact hne (norm_eq_zero.mp hn0)
  exact ⟨hdom, hnn, hval, hfin, hzero_iff_R, hzero_iff_vac⟩

theorem wedge_coherent_pair_arakiRelativeEntropy (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    (hgW : Function.support (g : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f g hfW hgW) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm (f - g)) ∧
    arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f g hfW hgW) < ⊤ ∧
    arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f g hfW hgW) =
      arakiRelativeEntropy (wedgeWeylPairRelativeData m hm g f hgW hfW) ∧
    (arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f g hfW hgW) = 0 ↔
      massShellRestriction m hm f = massShellRestriction m hm g) := by
  have hsubW : Function.support ((f - g : SchwartzSpace4) : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    rw [Function.mem_support] at hx
    change f x - g x ≠ 0 at hx
    by_cases hfx : f x ≠ 0
    · exact hfW hfx
    · push Not at hfx
      have hgx : g x ≠ 0 := by intro h; exact hx (by simp [hfx, h])
      exact hgW hgx
  have hphase :
      (star (wedgeWeylUnitary m hm g) * wedgeWeylUnitary m hm f)
          (vacuum (OneParticleSpace m hm)) =
        Complex.exp (Complex.I * ((inner ℂ (massShellRestriction m hm g)
            (massShellRestriction m hm f)).im : ℂ)) •
          wedgeWeylState m hm (f - g) := by
    change (star (wedgeWeylUnitary m hm g)) (wedgeWeylState m hm f) = _
    rw [wedgeWeylState_eq_expVecS m hm f, map_smul]
    unfold wedgeWeylUnitary
    rw [segalWeyl_star, segalWeyl_expVecS, wedgeWeylState_eq_expVecS m hm (f - g),
      smul_smul, smul_smul, massShellRestriction_sub]
    have hvec : Complex.I • massShellRestriction m hm f +
        (Complex.I * ((-1 : ℝ) : ℂ)) • massShellRestriction m hm g =
        Complex.I • (massShellRestriction m hm f - massShellRestriction m hm g) := by
      rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
        neg_smul, smul_sub, sub_eq_add_neg]
    rw [hvec]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hnorm_sub : ‖massShellRestriction m hm f - massShellRestriction m hm g‖ ^ 2 =
        ‖massShellRestriction m hm f‖ ^ 2 + ‖massShellRestriction m hm g‖ ^ 2 -
          2 * (inner ℂ (massShellRestriction m hm g) (massShellRestriction m hm f)).re := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex]
      ring
    rw [hnorm_sub, inner_smul_right]
    have hdec := Complex.re_add_im
      (inner ℂ (massShellRestriction m hm g) (massShellRestriction m hm f))
    have hIi : Complex.I * ((-1 : ℝ) : ℂ) * (Complex.I *
        inner ℂ (massShellRestriction m hm g) (massShellRestriction m hm f)) =
        inner ℂ (massShellRestriction m hm g) (massShellRestriction m hm f) := by
      push_cast
      linear_combination -inner ℂ (massShellRestriction m hm g) (massShellRestriction m hm f) *
        Complex.I_sq
    rw [hIi]
    push_cast
    linear_combination -hdec
  have heq_sub : arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f g hfW hgW) =
      arakiRelativeEntropy (wedgeWeylRelativeData m hm (f - g) hsubW) := by
    have hpair := arakiRelativeEntropy_unitaryPair_eq (wedgeStandardModularData m hm)
      (wedgeWeylUnitary m hm f) (wedgeWeylUnitary m hm g)
      (wedgeWeylUnitary_mem_wedgeVN m hm f hfW)
      (wedgeWeylUnitary_star_mul m hm f) (wedgeWeylUnitary_mul_star m hm f)
      (wedgeWeylUnitary_mem_wedgeVN m hm g hgW)
      (wedgeWeylUnitary_star_mul m hm g) (wedgeWeylUnitary_mul_star m hm g)
    change arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f g hfW hgW) = _ at hpair
    rw [hpair]
    unfold arakiRelativeEntropy
    refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
    unfold arakiApprox
    rw [unitaryExcitationRelativeData_D_calculus]
    have hD2 : (wedgeWeylRelativeData m hm (f - g) hsubW).D.calculus (arakiCutoff M) =
        (wedgeStandardModularData m hm).D.calculus (arakiCutoff M) :=
      unitaryExcitationRelativeData_D_calculus (wedgeStandardModularData m hm)
        (wedgeWeylUnitary m hm (f - g)) (wedgeWeylUnitary_mem_wedgeVN m hm (f - g) hsubW)
        (wedgeWeylUnitary_star_mul m hm (f - g)) (wedgeWeylUnitary_mul_star m hm (f - g))
        (arakiCutoff M)
    change (inner ℂ ((star (wedgeWeylUnitary m hm g) * wedgeWeylUnitary m hm f) (vacS m hm))
        ((wedgeStandardModularData m hm).D.calculus (arakiCutoff M)
          ((star (wedgeWeylUnitary m hm g) * wedgeWeylUnitary m hm f) (vacS m hm)))).re =
      (inner ℂ (wedgeWeylState m hm (f - g))
        ((wedgeWeylRelativeData m hm (f - g) hsubW).D.calculus (arakiCutoff M)
          (wedgeWeylState m hm (f - g)))).re
    have hphase' : (star (wedgeWeylUnitary m hm g) * wedgeWeylUnitary m hm f) (vacS m hm) =
        Complex.exp (Complex.I * ((inner ℂ (massShellRestriction m hm g)
            (massShellRestriction m hm f)).im : ℂ)) •
          wedgeWeylState m hm (f - g) := hphase
    rw [hD2, hphase', map_smul, inner_smul_left, inner_smul_right]
    have hc : (starRingEnd ℂ) (Complex.exp (Complex.I *
        ((inner ℂ (massShellRestriction m hm g) (massShellRestriction m hm f)).im : ℂ))) *
        Complex.exp (Complex.I *
        ((inner ℂ (massShellRestriction m hm g) (massShellRestriction m hm f)).im : ℂ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      simp
    rw [← mul_assoc, hc, one_mul]
  obtain ⟨_, _, hval, hfin, hzero, _⟩ := wedge_coherent_arakiRelativeEntropy m hm (f - g) hsubW
  have hsym_sub : wedgeCoherentModularEnergy m hm (g - f) =
      wedgeCoherentModularEnergy m hm (f - g) := by
    have hneg : (g - f : SchwartzSpace4) = -(f - g) := (neg_sub f g).symm
    unfold wedgeCoherentModularEnergy
    rw [hneg, map_neg, massShellRestriction_neg, massShellRestriction_neg, inner_neg_left,
      inner_neg_right, neg_neg]
  have hsubW' : Function.support ((g - f : SchwartzSpace4) : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    apply hsubW
    rw [Function.mem_support] at hx ⊢
    change g x - f x ≠ 0 at hx
    change f x - g x ≠ 0
    intro h0
    exact hx (by linarith)
  have heq_rev : arakiRelativeEntropy (wedgeWeylPairRelativeData m hm g f hgW hfW) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm (g - f)) := by
    have h1 : arakiRelativeEntropy (wedgeWeylPairRelativeData m hm g f hgW hfW) =
        arakiRelativeEntropy (wedgeWeylRelativeData m hm (g - f) hsubW') := by
      have hpair := arakiRelativeEntropy_unitaryPair_eq (wedgeStandardModularData m hm)
        (wedgeWeylUnitary m hm g) (wedgeWeylUnitary m hm f)
        (wedgeWeylUnitary_mem_wedgeVN m hm g hgW)
        (wedgeWeylUnitary_star_mul m hm g) (wedgeWeylUnitary_mul_star m hm g)
        (wedgeWeylUnitary_mem_wedgeVN m hm f hfW)
        (wedgeWeylUnitary_star_mul m hm f) (wedgeWeylUnitary_mul_star m hm f)
      change arakiRelativeEntropy (wedgeWeylPairRelativeData m hm g f hgW hfW) = _ at hpair
      rw [hpair]
      unfold arakiRelativeEntropy
      refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
      unfold arakiApprox
      rw [unitaryExcitationRelativeData_D_calculus]
      have hphase' :
          (star (wedgeWeylUnitary m hm f) * wedgeWeylUnitary m hm g)
              (vacuum (OneParticleSpace m hm)) =
            Complex.exp (Complex.I * ((inner ℂ (massShellRestriction m hm f)
                (massShellRestriction m hm g)).im : ℂ)) •
              wedgeWeylState m hm (g - f) := by
        change (star (wedgeWeylUnitary m hm f)) (wedgeWeylState m hm g) = _
        rw [wedgeWeylState_eq_expVecS m hm g, map_smul]
        unfold wedgeWeylUnitary
        rw [segalWeyl_star, segalWeyl_expVecS, wedgeWeylState_eq_expVecS m hm (g - f),
          smul_smul, smul_smul, massShellRestriction_sub]
        have hvec : Complex.I • massShellRestriction m hm g +
            (Complex.I * ((-1 : ℝ) : ℂ)) • massShellRestriction m hm f =
            Complex.I • (massShellRestriction m hm g - massShellRestriction m hm f) := by
          rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_smul, smul_sub,
            sub_eq_add_neg]
        rw [hvec]
        congr 1
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hnorm_sub : ‖massShellRestriction m hm g - massShellRestriction m hm f‖ ^ 2 =
            ‖massShellRestriction m hm g‖ ^ 2 + ‖massShellRestriction m hm f‖ ^ 2 -
              2 * (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).re := by
          rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm (𝕜 := ℂ)]
          simp only [RCLike.re_to_complex]
          ring
        rw [hnorm_sub, inner_smul_right]
        have hdec := Complex.re_add_im
          (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g))
        have hIi : Complex.I * ((-1 : ℝ) : ℂ) * (Complex.I *
            inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)) =
            inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g) := by
          push_cast
          linear_combination -inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g) *
            Complex.I_sq
        rw [hIi]
        push_cast
        linear_combination -hdec
      have hD2 : (wedgeWeylRelativeData m hm (g - f) hsubW').D.calculus (arakiCutoff M) =
          (wedgeStandardModularData m hm).D.calculus (arakiCutoff M) :=
        unitaryExcitationRelativeData_D_calculus (wedgeStandardModularData m hm)
          (wedgeWeylUnitary m hm (g - f)) (wedgeWeylUnitary_mem_wedgeVN m hm (g - f) hsubW')
          (wedgeWeylUnitary_star_mul m hm (g - f)) (wedgeWeylUnitary_mul_star m hm (g - f))
          (arakiCutoff M)
      change (inner ℂ ((star (wedgeWeylUnitary m hm f) * wedgeWeylUnitary m hm g) (vacS m hm))
          ((wedgeStandardModularData m hm).D.calculus (arakiCutoff M)
            ((star (wedgeWeylUnitary m hm f) * wedgeWeylUnitary m hm g) (vacS m hm)))).re =
        (inner ℂ (wedgeWeylState m hm (g - f))
          ((wedgeWeylRelativeData m hm (g - f) hsubW').D.calculus (arakiCutoff M)
            (wedgeWeylState m hm (g - f)))).re
      have hphase'' : (star (wedgeWeylUnitary m hm f) * wedgeWeylUnitary m hm g) (vacS m hm) =
          Complex.exp (Complex.I * ((inner ℂ (massShellRestriction m hm f)
              (massShellRestriction m hm g)).im : ℂ)) •
            wedgeWeylState m hm (g - f) := hphase'
      rw [hD2, hphase'', map_smul, inner_smul_left, inner_smul_right]
      have hc : (starRingEnd ℂ) (Complex.exp (Complex.I *
          ((inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).im : ℂ))) *
          Complex.exp (Complex.I *
          ((inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).im : ℂ)) = 1 := by
        rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
        simp
      rw [← mul_assoc, hc, one_mul]
    rw [h1, (wedge_coherent_arakiRelativeEntropy m hm (g - f) hsubW').2.2.1]
  refine ⟨heq_sub.trans hval, heq_sub.symm ▸ hfin, ?_, ?_⟩
  · rw [heq_sub, hval, heq_rev, hsym_sub]
  · rw [heq_sub, hzero, massShellRestriction_sub, sub_eq_zero]

end WedgeArakiEntropyMain

section ShiftedWedgesAndMonotonicity

def shiftedRindlerWedge (v : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | |x 0 - v 0| < x 1 - v 1}

theorem shiftedRindlerWedge_zero : shiftedRindlerWedge 0 = rightRindlerWedge := by
  ext x; simp [shiftedRindlerWedge, rightRindlerWedge]

theorem shiftedRindlerWedge_eq_poincareAct (v : MinkowskiSpace) :
    shiftedRindlerWedge v = poincareActOnRegion (v, 1) rightRindlerWedge := by
  ext x
  constructor
  · intro hx
    refine ⟨x - v, hx, ?_⟩
    change (sl2c_to_lorentz (1 : SL2C)).val.mulVec (x - v) + v = x
    rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, sub_add_cancel]
  · rintro ⟨y, hy, rfl⟩
    change |((sl2c_to_lorentz (1 : SL2C)).val.mulVec y + v) 0 - v 0| <
      ((sl2c_to_lorentz (1 : SL2C)).val.mulVec y + v) 1 - v 1
    rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    simpa [rightRindlerWedge] using hy

theorem shiftedRindlerWedge_subset {v w : MinkowskiSpace}
    (hvw : |v 0 - w 0| ≤ v 1 - w 1) :
    shiftedRindlerWedge v ⊆ shiftedRindlerWedge w := by
  intro x hx
  have hx' : |x 0 - v 0| < x 1 - v 1 := hx
  have htri : |x 0 - w 0| ≤ |x 0 - v 0| + |v 0 - w 0| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x 0 - v 0) (v 0 - w 0)
  change |x 0 - w 0| < x 1 - w 1
  linarith

def shiftedWedgeVN (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (shiftedRindlerWedge v))

theorem shiftedWedgeVN_eq_conj (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    shiftedWedgeVN m hm v =
      conjVonNeumannAlgebra (poincareFockEquiv m hm (v, 1)) (wedgeVN m hm) := by
  let V := poincareFockEquiv m hm (poincTrans v)
  have hreg : (regionAlgebra m hm (shiftedRindlerWedge v) :
      Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      V.conjStarAlgEquiv '' (regionAlgebra m hm rightRindlerWedge :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    rw [shiftedRindlerWedge_eq_poincareAct]
    have hcov := FreeScalarLocalAlgebras.covariance m hm (poincTrans v)
      (WithLp.ofLp ⁻¹' rightRindlerWedge)
    rw [poincareRegion_preimage] at hcov
    exact (congrArg (fun S : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) =>
      (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))) hcov).symm
  have hcent (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :
      V.conjStarAlgEquiv '' Set.centralizer S = Set.centralizer (V.conjStarAlgEquiv '' S) := by
    ext T
    constructor
    · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, ha b hb]
    · intro hT
      refine ⟨V.conjStarAlgEquiv.symm T, ?_, V.conjStarAlgEquiv.apply_symm_apply T⟩
      intro b hb
      have h1 := hT (V.conjStarAlgEquiv b) ⟨b, hb, rfl⟩
      have h2 := congrArg V.conjStarAlgEquiv.symm h1
      simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using h2
  ext A
  change A ∈
      Set.centralizer (Set.centralizer (regionAlgebra m hm (shiftedRindlerWedge v) : Set _)) ↔
    A ∈ V.conjStarAlgEquiv ''
      Set.centralizer (Set.centralizer (regionAlgebra m hm rightRindlerWedge : Set _))
  rw [hreg, ← hcent, ← hcent]

private theorem poincTrans_testFn_apply (v : MinkowskiSpace) (f : SchwartzSpace4) (x : Position) :
    poincareActTestFn (poincTrans v) f x = f (x - WithLp.toLp 2 v) := by
  rw [poincareActTestFn_eq_inverse]
  congr 1
  apply WithLp.ofLp_injective 2
  change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec (WithLp.ofLp x - v) = WithLp.ofLp x - v
  rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

private theorem poincTrans_comp (v w : MinkowskiSpace) (f : SchwartzSpace4) :
    poincareActTestFn (poincTrans v) (poincareActTestFn (poincTrans w) f) =
      poincareActTestFn (poincTrans (v + w)) f := by
  ext x
  rw [poincTrans_testFn_apply, poincTrans_testFn_apply, poincTrans_testFn_apply]
  congr 1
  apply WithLp.ofLp_injective 2
  change WithLp.ofLp x - v - w = WithLp.ofLp x - (v + w)
  abel

private theorem poincTrans_cancel (v : MinkowskiSpace) (f : SchwartzSpace4) :
    poincareActTestFn (poincTrans v) (poincareActTestFn (poincTrans (-v)) f) = f := by
  ext x
  rw [poincTrans_testFn_apply, poincTrans_testFn_apply]
  congr 1
  apply WithLp.ofLp_injective 2
  change WithLp.ofLp x - v - (-v) = WithLp.ofLp x
  abel

private theorem shift_back_support (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    Function.support (poincareActTestFn (poincTrans (-v)) f : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
  intro x hx
  rw [Function.mem_support, poincTrans_testFn_apply] at hx
  have hmem := hfWv hx
  have h0 : (x - WithLp.toLp 2 (-v)) 0 = x 0 + v 0 := by
    change x 0 - (-v 0) = x 0 + v 0; ring
  have h1 : (x - WithLp.toLp 2 (-v)) 1 = x 1 + v 1 := by
    change x 1 - (-v 1) = x 1 + v 1; ring
  change |(x - WithLp.toLp 2 (-v)) 0 - v 0| < (x - WithLp.toLp 2 (-v)) 1 - v 1 at hmem
  rw [h0, h1, add_sub_cancel_right, add_sub_cancel_right] at hmem
  exact hmem

private theorem poincare_shift_wedgeWeylState (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace)
    (f : SchwartzSpace4) :
    poincareFockEquiv m hm (poincTrans v)
        (wedgeWeylState m hm (poincareActTestFn (poincTrans (-v)) f)) =
      wedgeWeylState m hm f := by
  change poincare m hm (poincTrans v)
      (wedgeWeylState m hm (poincareActTestFn (poincTrans (-v)) f)) = wedgeWeylState m hm f
  rw [wedgeWeylState_eq_expVecS, wedgeWeylState_eq_expVecS, map_smul]
  change Complex.exp
      ((-(‖massShellRestriction m hm (poincareActTestFn (poincTrans (-v)) f)‖ ^ 2 / 2) : ℝ)) •
    secondQuantization (OneParticleSpace m hm) (poincareOneParticle m hm (poincTrans v))
      (expVecS m hm
        (Complex.I • massShellRestriction m hm (poincareActTestFn (poincTrans (-v)) f))) = _
  rw [secondQuantization_expVecS, map_smul, poincareOneParticle_restriction, poincTrans_cancel]
  have hnorm : ‖massShellRestriction m hm (poincareActTestFn (poincTrans (-v)) f)‖ =
      ‖massShellRestriction m hm f‖ := by
    rw [← poincareOneParticle_restriction, (poincareOneParticle m hm (poincTrans (-v))).norm_map]
  rw [hnorm]
  rfl

def shiftedWedgeWeylRelativeData (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
  let V := poincareFockEquiv m hm (poincTrans v)
  let S0 := conjRelativeData V
    (wedgeWeylRelativeData m hm (poincareActTestFn (poincTrans (-v)) f)
      (shift_back_support v f hfWv))
  { M := shiftedWedgeVN m hm v
    phi := vacuum (OneParticleSpace m hm)
    psi := wedgeWeylState m hm f
    norm_phi := vacuum_norm _
    norm_psi := wedgeWeylState_norm m hm f
    cyclic_phi := by
      have hphi : S0.phi = vacuum (OneParticleSpace m hm) := secondQuantization_vacuum _ _
      rw [shiftedWedgeVN_eq_conj, ← hphi]
      exact S0.cyclic_phi
    separating_phi := by
      have hphi : S0.phi = vacuum (OneParticleSpace m hm) := secondQuantization_vacuum _ _
      rw [shiftedWedgeVN_eq_conj, ← hphi]
      exact S0.separating_phi
    cyclic_psi := by
      have hpsi : S0.psi = wedgeWeylState m hm f := poincare_shift_wedgeWeylState m hm v f
      rw [shiftedWedgeVN_eq_conj, ← hpsi]
      exact S0.cyclic_psi
    separating_psi := by
      have hpsi : S0.psi = wedgeWeylState m hm f := poincare_shift_wedgeWeylState m hm v f
      rw [shiftedWedgeVN_eq_conj, ← hpsi]
      exact S0.separating_psi }

theorem arakiRelativeEntropy_shiftedWedge_eq_pullback (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) =
      arakiRelativeEntropy
        (wedgeWeylRelativeData m hm (poincareActTestFn (poincTrans (-v)) f)
          (shift_back_support v f hfWv)) := by
  let V := poincareFockEquiv m hm (poincTrans v)
  let S0 := conjRelativeData V
    (wedgeWeylRelativeData m hm (poincareActTestFn (poincTrans (-v)) f)
      (shift_back_support v f hfWv))
  have hpsi : S0.psi = wedgeWeylState m hm f := poincare_shift_wedgeWeylState m hm v f
  have heq : arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) =
      arakiRelativeEntropy S0 :=
    arakiRelativeEntropy_eq_of_same_data (shiftedWedgeVN_eq_conj m hm v)
      (secondQuantization_vacuum _ _).symm hpsi.symm
  rw [heq]
  exact arakiRelativeEntropy_conjRelativeData V _

private theorem boostDerivTestFn_shift (v : MinkowskiSpace) (f : SchwartzSpace4) :
    boostDerivTestFn (poincareActTestFn (poincTrans (-v)) f) =
      poincareActTestFn (poincTrans (-v))
        (boostDerivTestFn f - v 1 • PauliJordan.coordinateDeriv 0 f -
          v 0 • PauliJordan.coordinateDeriv 1 f) := by
  have hshift_fn (g : SchwartzSpace4) (x : Position) :
      poincareActTestFn (poincTrans (-v)) g x = g (x + WithLp.toLp 2 v) := by
    rw [poincTrans_testFn_apply]
    congr 1
    apply WithLp.ofLp_injective 2
    change WithLp.ofLp x - (-v) = WithLp.ofLp x + v
    abel
  have hderiv_shift (μ : Fin 4) (x : Position) :
      PauliJordan.coordinateDeriv μ (poincareActTestFn (poincTrans (-v)) f) x =
        PauliJordan.coordinateDeriv μ f (x + WithLp.toLp 2 v) := by
    simp only [PauliJordan.coordinateDeriv_apply]
    have hfun : (poincareActTestFn (poincTrans (-v)) f : Position → ℝ) =
        (⇑f) ∘ fun y : Position => y + WithLp.toLp 2 v := funext (hshift_fn f)
    rw [hfun]
    have h1 : HasFDerivAt (fun y : Position => y + WithLp.toLp 2 v)
        (ContinuousLinearMap.id ℝ Position) x :=
      (hasFDerivAt_id x).add_const (WithLp.toLp 2 v)
    have h2 : HasFDerivAt (⇑f : Position → ℝ) (fderiv ℝ (⇑f) (x + WithLp.toLp 2 v))
        (x + WithLp.toLp 2 v) :=
      (f.smooth'.differentiable (by simp) (x + WithLp.toLp 2 v)).hasFDerivAt
    have hd : HasFDerivAt ((⇑f : Position → ℝ) ∘ fun y : Position => y + WithLp.toLp 2 v)
        (fderiv ℝ (⇑f) (x + WithLp.toLp 2 v)) x := by
      simpa only [ContinuousLinearMap.comp_id] using h2.comp x h1
    rw [hd.fderiv]
  ext x
  rw [boostDerivTestFn_apply, hderiv_shift 0 x, hderiv_shift 1 x, hshift_fn]
  change x 1 * PauliJordan.coordinateDeriv 0 f (x + WithLp.toLp 2 v) +
      x 0 * PauliJordan.coordinateDeriv 1 f (x + WithLp.toLp 2 v) =
    (boostDerivTestFn f (x + WithLp.toLp 2 v) -
      v 1 * PauliJordan.coordinateDeriv 0 f (x + WithLp.toLp 2 v)) -
      v 0 * PauliJordan.coordinateDeriv 1 f (x + WithLp.toLp 2 v)
  rw [boostDerivTestFn_apply]
  have h0 : (x + WithLp.toLp 2 v) 0 = x 0 + v 0 := rfl
  have h1 : (x + WithLp.toLp 2 v) 1 = x 1 + v 1 := rfl
  rw [h0, h1]
  ring

def wedgeShiftEnergyFlux (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) (f : SchwartzSpace4) : ℝ :=
  4 * Real.pi ^ 2 *
    ∫ p : Momentum,
      (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2
      ∂(massShellMeasure m hm)

private theorem integrable_massShellEmbed_mul_norm_sq (m : ℝ) (hm : 0 < m) (μ : Fin 4)
    (f : SchwartzSpace4) :
    Integrable (fun p : Momentum =>
      massShellEmbed m hm p μ * ‖massShellRestrictionFn m hm f p‖ ^ 2)
      (massShellMeasure m hm) := by
  have hprod :=
    PauliJordan.restriction_product_integrable m hm f (PauliJordan.coordinateDeriv μ f)
  have hfun : (fun p : Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
        massShellRestrictionFn m hm (PauliJordan.coordinateDeriv μ f) p) =
      fun p => -(2 * (Real.pi : ℂ) * Complex.I) *
        (((massShellEmbed m hm p μ * ‖massShellRestrictionFn m hm f p‖ ^ 2 : ℝ) : ℂ)) := by
    funext p
    rw [PauliJordan.restriction_coordinateDeriv]
    have hconj : (starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
        massShellRestrictionFn m hm f p =
        ((‖massShellRestrictionFn m hm f p‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.conj_mul']
    push_cast
    linear_combination -(2 * (Real.pi : ℂ) * Complex.I * (massShellEmbed m hm p μ : ℂ)) * hconj
  rw [hfun] at hprod
  have hdiv := hprod.const_mul (-(2 * (Real.pi : ℂ) * Complex.I))⁻¹
  have hc : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
  have hsimp : (fun p : Momentum =>
      (-(2 * (Real.pi : ℂ) * Complex.I))⁻¹ * (-(2 * (Real.pi : ℂ) * Complex.I) *
        (((massShellEmbed m hm p μ * ‖massShellRestrictionFn m hm f p‖ ^ 2 : ℝ) : ℂ)))) =
      fun p => ((massShellEmbed m hm p μ * ‖massShellRestrictionFn m hm f p‖ ^ 2 : ℝ) : ℂ) := by
    funext p; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [hsimp] at hdiv
  have hre := Complex.reCLM.integrable_comp hdiv
  refine hre.congr (ae_of_all _ fun p => ?_)
  exact Complex.ofReal_re _

theorem wedgeCoherentModularEnergy_shift_formula (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    wedgeCoherentModularEnergy m hm (poincareActTestFn (-v, 1) f) =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f := by
  have hinner_coord (μ : Fin 4) :
      (inner ℂ (massShellRestriction m hm f)
          (massShellRestriction m hm (PauliJordan.coordinateDeriv μ f))).im =
        -2 * Real.pi *
          ∫ p : Momentum,
            massShellEmbed m hm p μ * ‖massShellRestrictionFn m hm f p‖ ^ 2
            ∂(massShellMeasure m hm) := by
    rw [PauliJordan.restriction_inner_eq_integral]
    have hfun : (fun p : Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
          massShellRestrictionFn m hm (PauliJordan.coordinateDeriv μ f) p) =
        fun p => -(2 * (Real.pi : ℂ) * Complex.I) *
          (((massShellEmbed m hm p μ * ‖massShellRestrictionFn m hm f p‖ ^ 2 : ℝ) : ℂ)) := by
      funext p
      rw [PauliJordan.restriction_coordinateDeriv]
      have hconj : (starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
          massShellRestrictionFn m hm f p =
          ((‖massShellRestrictionFn m hm f p‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.conj_mul']
      push_cast
      linear_combination -(2 * (Real.pi : ℂ) * Complex.I * (massShellEmbed m hm p μ : ℂ)) * hconj
    rw [hfun, integral_const_mul, integral_complex_ofReal]
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    rw [h2]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, mul_one]
    ring
  have hint_coord (μ : Fin 4) := integrable_massShellEmbed_mul_norm_sq m hm μ f
  change wedgeCoherentModularEnergy m hm (poincareActTestFn (poincTrans (-v)) f) = _
  unfold wedgeCoherentModularEnergy wedgeShiftEnergyFlux
  rw [boostDerivTestFn_shift, ← poincareOneParticle_restriction,
    ← poincareOneParticle_restriction, (poincareOneParticle m hm (poincTrans (-v))).inner_map_map,
    massShellRestriction_sub, massShellRestriction_sub,
    massShellRestriction_smul, massShellRestriction_smul,
    inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    Complex.sub_im, Complex.sub_im]
  have hre_im (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp
  rw [hre_im, hre_im, hinner_coord 0, hinner_coord 1]
  have hsum_int :
      ∫ p : Momentum,
          (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2
          ∂(massShellMeasure m hm) =
        v 1 * (∫ p : Momentum, massShellEmbed m hm p 0 * ‖massShellRestrictionFn m hm f p‖ ^ 2
            ∂(massShellMeasure m hm)) +
        v 0 * (∫ p : Momentum, massShellEmbed m hm p 1 * ‖massShellRestrictionFn m hm f p‖ ^ 2
            ∂(massShellMeasure m hm)) := by
    have hfun : (fun p : Momentum =>
        (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2) =
        fun p => v 1 * (massShellEmbed m hm p 0 * ‖massShellRestrictionFn m hm f p‖ ^ 2) +
          v 0 * (massShellEmbed m hm p 1 * ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
      funext p
      change (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2 =
        v 1 * (onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2) +
          v 0 * (p 0 * ‖massShellRestrictionFn m hm f p‖ ^ 2)
      ring
    rw [hfun, integral_add ((hint_coord 0).const_mul (v 1)) ((hint_coord 1).const_mul (v 0)),
      integral_const_mul, integral_const_mul]
  rw [hsum_int]
  ring

theorem shifted_wedge_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    0 ≤ wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f ∧
    arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f) ∧
    arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) < ⊤ := by
  rw [arakiRelativeEntropy_shiftedWedge_eq_pullback]
  obtain ⟨_, hnn, hval, hfin, _, _⟩ :=
    wedge_coherent_arakiRelativeEntropy m hm (poincareActTestFn (poincTrans (-v)) f)
      (shift_back_support v f hfWv)
  have hsh := wedgeCoherentModularEnergy_shift_formula m hm v f
  change wedgeCoherentModularEnergy m hm (poincareActTestFn (poincTrans (-v)) f) = _ at hsh
  rw [hsh] at hnn hval
  exact ⟨hnn, hval, hfin⟩

private theorem wedgeShiftEnergyFlux_nonneg (m : ℝ) (hm : 0 < m) {v : MinkowskiSpace}
    (hv : |v 0| ≤ v 1) (f : SchwartzSpace4) :
    0 ≤ wedgeShiftEnergyFlux m hm v f := by
  unfold wedgeShiftEnergyFlux
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro p
  have hp0 : |p 0| ≤ onShellEnergy m hm p := by
    have h1 : |p 0| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) p 0
    have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
      rw [onShellEnergy]
      simpa [Real.sqrt_sq (norm_nonneg p)] using
        Real.sqrt_le_sqrt (show ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 + m ^ 2 by linarith [sq_nonneg m])
    exact h1.trans h2
  have hcoef : 0 ≤ v 1 * onShellEnergy m hm p + v 0 * p 0 := by
    have hneg : -(v 0 * p 0) ≤ |v 0| * |p 0| := by rw [← abs_mul]; exact neg_le_abs _
    have hmul : |v 0| * |p 0| ≤ v 1 * onShellEnergy m hm p :=
      mul_le_mul hv hp0 (abs_nonneg _) (le_trans (abs_nonneg _) hv)
    linarith
  exact mul_nonneg hcoef (sq_nonneg _)

private theorem wedgeShiftEnergyFlux_pos (m : ℝ) (hm : 0 < m) {v : MinkowskiSpace}
    (hv : |v 0| ≤ v 1) (hv1 : 0 < v 1) {f : SchwartzSpace4}
    (hf : massShellRestriction m hm f ≠ 0) :
    0 < wedgeShiftEnergyFlux m hm v f := by
  unfold wedgeShiftEnergyFlux
  apply mul_pos (by positivity)
  have hcont : Continuous (fun p : Momentum =>
      (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2) :=
    (((continuous_const.mul (onShellEnergy_contDiff m hm).continuous).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul
      ((massShellRestrictionFn_continuous m hm f).norm.pow 2))
  have hcoef_pos (p : Momentum) : 0 < v 1 * onShellEnergy m hm p + v 0 * p 0 := by
    have hp0 : |p 0| < onShellEnergy m hm p := by
      have h1 : |p 0| ^ 2 ≤ ‖p‖ ^ 2 := by
        have := PiLp.norm_apply_le (p := (2 : ENNReal)) p 0
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 : ‖p‖ ^ 2 < onShellEnergy m hm p ^ 2 := by
        rw [onShellEnergy_sq]; linarith [sq_pos_of_pos hm]
      exact (sq_lt_sq₀ (abs_nonneg _) (onShellEnergy_pos m hm p).le).mp (h1.trans_lt h2)
    have hneg : -(v 0 * p 0) ≤ |v 0| * |p 0| := by rw [← abs_mul]; exact neg_le_abs _
    have hmul : |v 0| * |p 0| < v 1 * onShellEnergy m hm p := by
      rcases eq_or_lt_of_le (abs_nonneg (v 0)) with h0 | hpos
      · rw [← h0, zero_mul]
        exact mul_pos hv1 (onShellEnergy_pos m hm p)
      · exact (mul_lt_mul_of_pos_left hp0 hpos).trans_le
          (mul_le_mul_of_nonneg_right hv (onShellEnergy_pos m hm p).le)
    linarith
  have hnn : ∀ p : Momentum,
      0 ≤ (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2 :=
    fun p => mul_nonneg (hcoef_pos p).le (sq_nonneg _)
  have hint : Integrable (fun p : Momentum =>
      (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2)
      (massShellMeasure m hm) := by
    have ha := (integrable_massShellEmbed_mul_norm_sq m hm 0 f).const_mul (v 1)
    have hb := (integrable_massShellEmbed_mul_norm_sq m hm 1 f).const_mul (v 0)
    refine (ha.add hb).congr (ae_of_all _ fun p => ?_)
    change v 1 * (onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2) +
        v 0 * (p 0 * ‖massShellRestrictionFn m hm f p‖ ^ 2) =
      (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2
    ring
  have hne_pt : ∃ p₀ : Momentum, massShellRestrictionFn m hm f p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (oneParticle_eq_zero_of_fn_zero m hm f hall)
  obtain ⟨p₀, hp₀⟩ := hne_pt
  have hval_pos : 0 < (v 1 * onShellEnergy m hm p₀ + v 0 * p₀ 0) *
      ‖massShellRestrictionFn m hm f p₀‖ ^ 2 :=
    mul_pos (hcoef_pos p₀) (sq_pos_of_pos (norm_pos_iff.mpr hp₀))
  by_contra hle0
  push Not at hle0
  have heq0 : ∫ p : Momentum,
      (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2
      ∂(massShellMeasure m hm) = 0 :=
    le_antisymm hle0 (integral_nonneg hnn)
  have hae0 := (integral_eq_zero_iff_of_nonneg hnn hint).mp heq0
  let U : Set Momentum := {p | 0 < (v 1 * onShellEnergy m hm p + v 0 * p 0) *
    ‖massShellRestrictionFn m hm f p‖ ^ 2}
  have hUopen : IsOpen U := isOpen_lt continuous_const hcont
  have hUzero : massShellMeasure m hm U = 0 := by
    have hsub : U ⊆ {p | (v 1 * onShellEnergy m hm p + v 0 * p 0) *
        ‖massShellRestrictionFn m hm f p‖ ^ 2 ≠ 0} := fun p hp => hp.ne'
    change ∀ᵐ p ∂(massShellMeasure m hm),
      (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2 = 0 at hae0
    rw [ae_iff] at hae0
    exact measure_mono_null hsub hae0
  have hUpos : 0 < massShellMeasure m hm U :=
    massShellMeasure_pos_of_isOpen_nonempty m hm hUopen ⟨p₀, hval_pos⟩
  exact hUpos.ne' hUzero

private theorem wedgeShiftEnergyFlux_sub (m : ℝ) (hm : 0 < m)
    (v w : MinkowskiSpace) (f : SchwartzSpace4) :
    wedgeShiftEnergyFlux m hm v f - wedgeShiftEnergyFlux m hm w f =
      wedgeShiftEnergyFlux m hm (v - w) f := by
  have hint (u : MinkowskiSpace) :
      Integrable (fun p : Momentum =>
        (u 1 * onShellEnergy m hm p + u 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2)
        (massShellMeasure m hm) := by
    have ha := (integrable_massShellEmbed_mul_norm_sq m hm 0 f).const_mul (u 1)
    have hb := (integrable_massShellEmbed_mul_norm_sq m hm 1 f).const_mul (u 0)
    refine (ha.add hb).congr (ae_of_all _ fun p => ?_)
    change u 1 * (onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2) +
        u 0 * (p 0 * ‖massShellRestrictionFn m hm f p‖ ^ 2) =
      (u 1 * onShellEnergy m hm p + u 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2
    ring
  unfold wedgeShiftEnergyFlux
  rw [← mul_sub, ← integral_sub (hint v) (hint w)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2 -
      (w 1 * onShellEnergy m hm p + w 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2 =
    ((v 1 - w 1) * onShellEnergy m hm p + (v 0 - w 0) * p 0) *
      ‖massShellRestrictionFn m hm f p‖ ^ 2
  ring

theorem shifted_wedge_arakiRelativeEntropy_mono (m : ℝ) (hm : 0 < m)
    {v w : MinkowskiSpace} (hvw : |v 0 - w 0| ≤ v 1 - w 1)
    (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    let hfWw : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge w :=
      hfWv.trans (Set.preimage_mono (shiftedRindlerWedge_subset hvw))
    arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) ≤
      arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm w f hfWw) := by
  intro hfWw
  obtain ⟨_, hval_v, _⟩ := shifted_wedge_coherent_arakiRelativeEntropy m hm v f hfWv
  obtain ⟨_, hval_w, _⟩ := shifted_wedge_coherent_arakiRelativeEntropy m hm w f hfWw
  rw [hval_v, hval_w]
  apply ENNReal.ofReal_le_ofReal
  have hflux_diff := wedgeShiftEnergyFlux_sub m hm v w f
  have hnn : 0 ≤ wedgeShiftEnergyFlux m hm (v - w) f :=
    wedgeShiftEnergyFlux_nonneg m hm hvw f
  linarith

theorem shifted_wedge_arakiRelativeEntropy_strictMono (m : ℝ) (hm : 0 < m)
    {v w : MinkowskiSpace} (hvw : |v 0 - w 0| ≤ v 1 - w 1) (hstrict : 0 < v 1 - w 1)
    (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v)
    (hfne : massShellRestriction m hm f ≠ 0) :
    let hfWw : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge w :=
      hfWv.trans (Set.preimage_mono (shiftedRindlerWedge_subset hvw))
    arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) <
      arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm w f hfWw) := by
  intro hfWw
  obtain ⟨hnn_v, hval_v, _⟩ := shifted_wedge_coherent_arakiRelativeEntropy m hm v f hfWv
  obtain ⟨_, hval_w, _⟩ := shifted_wedge_coherent_arakiRelativeEntropy m hm w f hfWw
  rw [hval_v, hval_w]
  have hflux_diff := wedgeShiftEnergyFlux_sub m hm v w f
  have hpos : 0 < wedgeShiftEnergyFlux m hm (v - w) f :=
    wedgeShiftEnergyFlux_pos m hm hvw hstrict hfne
  have hlt : wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f <
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm w f := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hnn_v hlt)).mpr hlt

theorem spatial_shift_wedge_relative_entropy_strictMono (m : ℝ) (hm : 0 < m)
    {a b : ℝ} (hab : b < a) (f : SchwartzSpace4)
    (hfWa : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, a, 0, 0])
    (hfne : massShellRestriction m hm f ≠ 0) :
    let hfWb : Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, b, 0, 0] :=
      hfWa.trans (Set.preimage_mono (shiftedRindlerWedge_subset (by simp; linarith)))
    arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm ![0, a, 0, 0] f hfWa) <
      arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm ![0, b, 0, 0] f hfWb) :=
  shifted_wedge_arakiRelativeEntropy_strictMono m hm
    (v := ![0, a, 0, 0]) (w := ![0, b, 0, 0]) (by simp; linarith) (by simp; linarith) f hfWa hfne

theorem wedge_coherent_bekenstein_energy_bound (m : ℝ) (hm : 0 < m)
    {a : ℝ} (f : SchwartzSpace4)
    (hfWa : Function.support (f : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, a, 0, 0]) :
    4 * Real.pi ^ 2 * a *
      (∫ p : Momentum, onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2
        ∂(massShellMeasure m hm)) ≤
      wedgeCoherentModularEnergy m hm f := by
  obtain ⟨hnn, _, _⟩ := shifted_wedge_coherent_arakiRelativeEntropy m hm ![0, a, 0, 0] f hfWa
  have hflux : wedgeShiftEnergyFlux m hm ![0, a, 0, 0] f =
      4 * Real.pi ^ 2 * a *
        ∫ p : Momentum, onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2
          ∂(massShellMeasure m hm) := by
    unfold wedgeShiftEnergyFlux
    have hfun : (fun p : Momentum =>
        ((![0, a, 0, 0] : MinkowskiSpace) 1 * onShellEnergy m hm p +
          (![0, a, 0, 0] : MinkowskiSpace) 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2) =
        fun p => a * (onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
      funext p; simp [mul_assoc]
    rw [hfun, integral_const_mul]
    ring
  linarith

theorem null_shift_wedge_relative_entropy_derivatives (m : ℝ) (hm : 0 < m)
    {b : ℝ} (f : SchwartzSpace4)
    (hfWb : Function.support (f : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedRindlerWedge ![b, b, 0, 0]) :
    let E_null : ℝ := 4 * Real.pi ^ 2 *
      ∫ p : Momentum, (onShellEnergy m hm p + p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2
        ∂(massShellMeasure m hm)
    let D_null : ℝ → ℝ := fun s => wedgeCoherentModularEnergy m hm f - s * E_null
    (∀ s : ℝ, s ≤ b →
      ∃ hfs : Function.support (f : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' shiftedRindlerWedge ![s, s, 0, 0],
        arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm ![s, s, 0, 0] f hfs) =
          ENNReal.ofReal (D_null s) ∧
        0 ≤ D_null s) ∧
    (0 ≤ E_null ∧ (massShellRestriction m hm f ≠ 0 → 0 < E_null)) ∧
    (∀ s : ℝ, HasDerivAt D_null (-E_null) s) ∧
    (∀ s : ℝ, HasDerivAt (fun _ : ℝ => -E_null) 0 s) := by
  intro E_null D_null
  have hflux_s (s : ℝ) : wedgeShiftEnergyFlux m hm ![s, s, 0, 0] f = s * E_null := by
    unfold wedgeShiftEnergyFlux
    dsimp only [E_null]
    have hfun : (fun p : Momentum =>
        ((![s, s, 0, 0] : MinkowskiSpace) 1 * onShellEnergy m hm p +
          (![s, s, 0, 0] : MinkowskiSpace) 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2) =
        fun p => s * ((onShellEnergy m hm p + p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
      funext p; simp; ring
    rw [hfun, integral_const_mul]
    ring
  have hEnull_eq : E_null = wedgeShiftEnergyFlux m hm ![1, 1, 0, 0] f := by
    simpa only [one_mul] using (hflux_s 1).symm
  refine ⟨fun s hsb => ?_, ⟨?_, fun hfne => ?_⟩, fun s => ?_, fun s => hasDerivAt_const s (-E_null)⟩
  · have hsub : shiftedRindlerWedge ![b, b, 0, 0] ⊆ shiftedRindlerWedge ![s, s, 0, 0] :=
      shiftedRindlerWedge_subset (by
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [abs_of_nonneg (sub_nonneg.mpr hsb)])
    let hfs := hfWb.trans (Set.preimage_mono hsub)
    obtain ⟨hnn, hval, _⟩ := shifted_wedge_coherent_arakiRelativeEntropy m hm ![s, s, 0, 0] f hfs
    rw [hflux_s s] at hnn hval
    exact ⟨hfs, hval, hnn⟩
  · rw [hEnull_eq]
    exact wedgeShiftEnergyFlux_nonneg m hm (by simp) f
  · rw [hEnull_eq]
    exact wedgeShiftEnergyFlux_pos m hm (by simp) (by simp) hfne
  · dsimp only [D_null]
    have h := (hasDerivAt_const s (wedgeCoherentModularEnergy m hm f)).sub
      ((hasDerivAt_id s).mul_const E_null)
    refine h.congr_deriv ?_
    ring

end ShiftedWedgesAndMonotonicity

section WedgeFirstLaw

theorem wedge_coherent_first_law_and_second_variation (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    let hεW : ∀ ε : ℝ, Function.support ((ε • f : SchwartzSpace4) : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge := fun ε x hx => by
      have hfx : f x ≠ 0 := by
        intro h0
        exact hx (by change ε * f x = 0; rw [h0, mul_zero])
      exact hfW hfx
    let D : ℝ → ℝ := fun ε =>
      (arakiRelativeEntropy (wedgeWeylRelativeData m hm (ε • f) (hεW ε))).toReal
    (∀ ε : ℝ, D ε = ε ^ 2 * wedgeCoherentModularEnergy m hm f) ∧
    HasDerivAt D 0 0 ∧
    (∀ ε : ℝ, HasDerivAt D (2 * ε * wedgeCoherentModularEnergy m hm f) ε) ∧
    HasDerivAt (fun ε : ℝ => 2 * ε * wedgeCoherentModularEnergy m hm f)
      (2 * wedgeCoherentModularEnergy m hm f) 0 := by
  intro hεW D
  have hD_eq (ε : ℝ) : D ε = ε ^ 2 * wedgeCoherentModularEnergy m hm f := by
    obtain ⟨_, hnn_f, _, _, _, _⟩ := wedge_coherent_arakiRelativeEntropy m hm f hfW
    obtain ⟨_, _, hval, _, _, _⟩ := wedge_coherent_arakiRelativeEntropy m hm (ε • f) (hεW ε)
    have hscale : wedgeCoherentModularEnergy m hm (ε • f) =
        ε ^ 2 * wedgeCoherentModularEnergy m hm f := by
      unfold wedgeCoherentModularEnergy
      rw [map_smul, massShellRestriction_smul, massShellRestriction_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    dsimp only [D]
    rw [hval, hscale, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg ε) hnn_f)]
  have hD_fun : D = fun ε : ℝ => ε ^ 2 * wedgeCoherentModularEnergy m hm f := funext hD_eq
  have hd (ε : ℝ) : HasDerivAt D (2 * ε * wedgeCoherentModularEnergy m hm f) ε := by
    rw [hD_fun]
    have h := (hasDerivAt_pow 2 ε).mul_const (wedgeCoherentModularEnergy m hm f)
    refine h.congr_deriv ?_
    ring
  have hd0 : HasDerivAt D 0 0 := by
    simpa only [mul_zero, zero_mul] using hd 0
  have hd2 : HasDerivAt (fun ε : ℝ => 2 * ε * wedgeCoherentModularEnergy m hm f)
      (2 * wedgeCoherentModularEnergy m hm f) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (wedgeCoherentModularEnergy m hm f)
    refine h.congr_deriv ?_
    ring
  exact ⟨hD_eq, hd0, hd, hd2⟩

theorem wedge_general_first_law_of_relative_entropy (m : ℝ) (hm : 0 < m)
    {ħ κ : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ)
    (S : ℝ → RelativeCyclicSeparatingData (ScalarFockSpace m hm))
    (ΔK_boost ΔS_W : ℝ → ℝ) {K_boost' S_W' : ℝ}
    (hM : ∀ ε : ℝ, (S ε).M = wedgeVN m hm)
    (hphi : ∀ ε : ℝ, (S ε).phi = vacuum (OneParticleSpace m hm))
    (h0 : (S 0).psi = vacuum (OneParticleSpace m hm))
    (hfin : ∀ ε : ℝ, arakiRelativeEntropy (S ε) < ⊤)
    (hrel : ∀ ε : ℝ,
      (arakiRelativeEntropy (S ε)).toReal = 2 * Real.pi * ΔK_boost ε - ΔS_W ε)
    (hK : HasDerivAt ΔK_boost K_boost' 0)
    (hS : HasDerivAt ΔS_W S_W' 0) :
    let βU : ℝ := 2 * Real.pi / κ
    βU * PhysProof.ClausiusHorizon.unruhTemperature ħ κ = ħ ∧
    (∀ ε : ℝ, ΔS_W ε ≤ 2 * Real.pi * ΔK_boost ε) ∧
    (∀ ε : ℝ, ΔS_W ε = 2 * Real.pi * ΔK_boost ε ↔
      ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm, a ∈ wedgeVN m hm →
        inner ℂ (S ε).psi (a (S ε).psi) =
          inner ℂ (vacuum (OneParticleSpace m hm)) (a (vacuum (OneParticleSpace m hm)))) ∧
    S_W' = 2 * Real.pi * K_boost' ∧
    S_W' = βU * (κ * K_boost') := by
  intro βU
  have hT : βU * PhysProof.ClausiusHorizon.unruhTemperature ħ κ = ħ :=
    (rindler_unruh_kms_temperature m hm hħ hκ (one_mem _) (one_mem _)).1
  have hsame0 : ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm, a ∈ (S 0).M →
      inner ℂ (S 0).psi (a (S 0).psi) = inner ℂ (S 0).phi (a (S 0).phi) := by
    intro a _
    rw [h0, hphi 0]
  obtain ⟨hle, heq, hfl⟩ := modular_casini_bekenstein_and_first_law S
    (fun ε => 2 * Real.pi * ΔK_boost ε) ΔS_W hfin hrel hsame0
    (hK.const_mul (2 * Real.pi)) hS
  have heq' (ε : ℝ) : ΔS_W ε = 2 * Real.pi * ΔK_boost ε ↔
      ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm, a ∈ wedgeVN m hm →
        inner ℂ (S ε).psi (a (S ε).psi) =
          inner ℂ (vacuum (OneParticleSpace m hm)) (a (vacuum (OneParticleSpace m hm))) := by
    have h1 := heq ε
    rw [hM ε, hphi ε] at h1
    exact h1
  have hβ : βU * (κ * K_boost') = 2 * Real.pi * K_boost' := by
    dsimp only [βU]
    field_simp [hκ.ne']
  exact ⟨hT, hle, heq', hfl, hfl.trans hβ.symm⟩

end WedgeFirstLaw

section ConcreteWitnessesAndNegativeControls

theorem wedge_coherent_araki_nonzero_finite_witness :
    ∃ (f : SchwartzSpace4)
      (hfW1 : Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, 1, 0, 0])
      (hfW0 : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge),
      massShellRestriction 1 one_pos f ≠ 0 ∧
      0 < arakiRelativeEntropy (wedgeWeylRelativeData 1 one_pos f hfW0) ∧
      arakiRelativeEntropy (wedgeWeylRelativeData 1 one_pos f hfW0) < ⊤ ∧
      arakiRelativeEntropy (shiftedWedgeWeylRelativeData 1 one_pos ![0, 1, 0, 0] f hfW1) <
        arakiRelativeEntropy (wedgeWeylRelativeData 1 one_pos f hfW0) ∧
      0 < 2 * wedgeCoherentModularEnergy 1 one_pos f := by
  obtain ⟨f, g, hsf, -, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting 1 one_pos
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : Position)
  let R : ℝ := max Rf 0 + 2
  have hRpos : 0 < R := by dsimp [R]; positivity
  let shift : MinkowskiSpace := ![0, 3 * R, 0, 0]
  let f' : SchwartzSpace4 := poincareActTestFn (poincTrans shift) f
  have hfW1 : Function.support (f' : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, 1, 0, 0] := by
    intro x hx
    rw [Function.mem_support, poincTrans_testFn_apply] at hx
    have hball := hRf (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord (j : Fin 4) : |(x - WithLp.toLp 2 shift) j| ≤ R := by
      have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal)) (x - WithLp.toLp 2 shift) j).trans hball
      simpa only [Real.norm_eq_abs] using h1.trans (by dsimp [R]; linarith [le_max_left Rf 0])
    have h0 : |x 0| ≤ R := by
      have := hcoord 0
      change |x 0 - shift 0| ≤ R at this
      simpa [shift] using this
    have h1 : |x 1 - 3 * R| ≤ R := by
      have := hcoord 1
      change |x 1 - shift 1| ≤ R at this
      simpa [shift] using this
    change |x 0 - 0| < x 1 - 1
    have hR2 : 2 ≤ R := by dsimp [R]; linarith [le_max_right Rf 0]
    have hle := (abs_le.mp h1).1
    rw [sub_zero]
    linarith
  have hfW0 : Function.support (f' : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge := by
    rw [← shiftedRindlerWedge_zero]
    exact hfW1.trans (Set.preimage_mono (shiftedRindlerWedge_subset (by simp)))
  have hfne : massShellRestriction 1 one_pos f' ≠ 0 := by
    dsimp only [f']
    rw [← poincareOneParticle_restriction]
    intro h0
    have hf0 : massShellRestriction 1 one_pos f = 0 := by
      apply (poincareOneParticle 1 one_pos (poincTrans shift)).injective
      simpa only [map_zero] using h0
    rw [hf0, inner_zero_left, Complex.zero_im] at him
    exact lt_irrefl 0 him
  obtain ⟨_, hnn, hval, hfin, hzero, _⟩ := wedge_coherent_arakiRelativeEntropy 1 one_pos f' hfW0
  have hpos_E : 0 < arakiRelativeEntropy (wedgeWeylRelativeData 1 one_pos f' hfW0) := by
    rw [pos_iff_ne_zero]
    intro hz
    exact hfne (hzero.mp hz)
  have hpos_K : 0 < wedgeCoherentModularEnergy 1 one_pos f' := by
    by_contra hle
    push Not at hle
    have h0 : wedgeCoherentModularEnergy 1 one_pos f' = 0 := le_antisymm hle hnn
    rw [h0, ENNReal.ofReal_zero] at hval
    exact hpos_E.ne' hval
  have hstrict := spatial_shift_wedge_relative_entropy_strictMono 1 one_pos (a := 1) (b := 0)
    zero_lt_one f' hfW1 hfne
  dsimp only at hstrict
  have h0_eq : arakiRelativeEntropy
      (shiftedWedgeWeylRelativeData 1 one_pos ![0, 0, 0, 0] f'
        (hfW1.trans (Set.preimage_mono (shiftedRindlerWedge_subset (by simp))))) =
      arakiRelativeEntropy (wedgeWeylRelativeData 1 one_pos f' hfW0) := by
    have hM0 : (shiftedWedgeWeylRelativeData 1 one_pos ![0, 0, 0, 0] f'
        (hfW1.trans (Set.preimage_mono (shiftedRindlerWedge_subset (by simp))))).M =
        (wedgeWeylRelativeData 1 one_pos f' hfW0).M := by
      have h0v : (![0, 0, 0, 0] : MinkowskiSpace) = 0 := by
        ext i; fin_cases i <;> rfl
      change shiftedWedgeVN 1 one_pos ![0, 0, 0, 0] = wedgeVN 1 one_pos
      rw [h0v, shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
    exact arakiRelativeEntropy_eq_of_same_data hM0 rfl rfl
  rw [h0_eq] at hstrict
  exact ⟨f', hfW1, hfW0, hfne, hpos_E, hfin, hstrict, by linarith⟩

theorem left_wedge_excitation_zero_right_araki_neg_boost_energy :
    ∃ (g : SchwartzSpace4)
      (S_right : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos))
      (hdom : wedgeWeylState 1 one_pos g ∈ (fockBoostGroup 1 one_pos).generator.domain),
      Function.support (g : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge ∧
      wedgeWeylUnitary 1 one_pos g ∈ (wedgeVN 1 one_pos).commutant ∧
      S_right.M = wedgeVN 1 one_pos ∧
      S_right.phi = vacuum (OneParticleSpace 1 one_pos) ∧
      S_right.psi = wedgeWeylState 1 one_pos g ∧
      arakiRelativeEntropy S_right = 0 ∧
      -(inner ℂ (wedgeWeylState 1 one_pos g)
          ((fockBoostGroup 1 one_pos).generator.toFun
            ⟨wedgeWeylState 1 one_pos g, hdom⟩)).re < 0 := by
  obtain ⟨f, _, hfW0, _, _, _, _, hpos2K⟩ := wedge_coherent_araki_nonzero_finite_witness
  let g : SchwartzSpace4 := PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f)
  have hgL : Function.support (g : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge := by
    intro x hx
    rw [Function.mem_support, reflect_xRotPi_apply] at hx
    have hmem : WithLp.toLp 2 (wedgeReflection (WithLp.ofLp x)) ∈
        WithLp.ofLp ⁻¹' rightRindlerWedge := hfW0 hx
    change wedgeReflection (WithLp.ofLp x) ∈ rightRindlerWedge at hmem
    have hl := (wedgeReflection_mem_left_iff _).mpr hmem
    rwa [wedgeReflection_involutive] at hl
  have hWg_comm : wedgeWeylUnitary 1 one_pos g ∈ (wedgeVN 1 one_pos).commutant := by
    have hmemL : wedgeWeylUnitary 1 one_pos g ∈ leftWedgeVN 1 one_pos :=
      le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem 1 one_pos
        (WithLp.ofLp ⁻¹' leftRindlerWedge) g hgL 1)
    have hdual := bisognano_wichmann_wedge_haag_duality 1 one_pos
    exact Set.mem_of_mem_of_subset hmemL hdual.symm.subset
  let u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := wedgeWeylUnitary 1 one_pos g
  let uStar : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := star u
  have huL : uStar * u = 1 := wedgeWeylUnitary_star_mul 1 one_pos g
  have huR : u * uStar = 1 := wedgeWeylUnitary_mul_star 1 one_pos g
  let S_right : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos) :=
    { M := wedgeVN 1 one_pos
      phi := vacuum (OneParticleSpace 1 one_pos)
      psi := wedgeWeylState 1 one_pos g
      norm_phi := vacuum_norm _
      norm_psi := wedgeWeylState_norm 1 one_pos g
      cyclic_phi := wedge_vacuum_cyclic 1 one_pos
      separating_phi := wedge_vacuum_separating 1 one_pos
      cyclic_psi := by
        let U_equiv : ScalarFockSpace 1 one_pos ≃ₗᵢ[ℂ] ScalarFockSpace 1 one_pos :=
          { toFun := u
            invFun := uStar
            map_add' := map_add u
            map_smul' := map_smul u
            left_inv := fun x => by change (uStar * u) x = x; rw [huL]; rfl
            right_inv := fun x => by change (u * uStar) x = x; rw [huR]; rfl
            norm_map' := fun x => segalWeyl_norm 1 one_pos (massShellRestriction 1 one_pos g) 1 x }
        have hset : {h : ScalarFockSpace 1 one_pos |
            ∃ a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
              a ∈ wedgeVN 1 one_pos ∧ a (wedgeWeylState 1 one_pos g) = h} =
            U_equiv '' {h : ScalarFockSpace 1 one_pos |
              ∃ a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
                a ∈ wedgeVN 1 one_pos ∧ a (vacuum (OneParticleSpace 1 one_pos)) = h} := by
          ext h
          constructor
          · rintro ⟨a, ha, rfl⟩
            refine ⟨a (vacuum _), ⟨a, ha, rfl⟩, ?_⟩
            have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hWg_comm) a ha
            exact (congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
              T (vacuum _)) hcomm).symm
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            refine ⟨a, ha, ?_⟩
            have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hWg_comm) a ha
            exact congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
              T (vacuum _)) hcomm
        rw [hset]
        exact U_equiv.surjective.denseRange.dense_image U_equiv.continuous
          (wedge_vacuum_cyclic 1 one_pos)
      separating_psi := by
        intro a ha h0
        have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hWg_comm) a ha
        have h1 : u (a (vacuum (OneParticleSpace 1 one_pos))) = 0 := by
          have := (congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
            T (vacuum _)) hcomm).symm
          exact this.trans h0
        have h2 : a (vacuum (OneParticleSpace 1 one_pos)) = 0 := by
          have := congrArg uStar h1
          rw [map_zero] at this
          change (uStar * u) (a (vacuum _)) = 0 at this
          rwa [huL] at this
        exact wedge_vacuum_separating 1 one_pos a ha h2 }
  have haraki0 : arakiRelativeEntropy S_right = 0 := by
    rw [arakiRelativeEntropy_eq_zero_iff]
    intro a ha
    have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hWg_comm) a ha
    change inner ℂ (u (vacS 1 one_pos)) (a (u (vacS 1 one_pos))) =
      inner ℂ (vacS 1 one_pos) (a (vacS 1 one_pos))
    have ha_u : a (u (vacS 1 one_pos)) = u (a (vacS 1 one_pos)) :=
      congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
        T (vacS 1 one_pos)) hcomm
    rw [ha_u, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change inner ℂ (vacS 1 one_pos) ((uStar * u) (a (vacS 1 one_pos))) = _
    rw [huL]
    rfl
  obtain ⟨hdom, _, hgen_eq⟩ := wedgeWeylState_mem_boostGenerator_domain 1 one_pos g
  have hboost_refl : boostDerivTestFn g =
      PauliJordan.reflect
        (poincareActTestFn ((0, xRotPi) : PoincareCover) (boostDerivTestFn f)) := by
    let reflLin : Position ≃L[ℝ] Position :=
      { toFun := fun x => WithLp.toLp 2 (wedgeReflection (WithLp.ofLp x))
        invFun := fun x => WithLp.toLp 2 (wedgeReflection (WithLp.ofLp x))
        left_inv := fun x => WithLp.ofLp_injective 2 (wedgeReflection_involutive (WithLp.ofLp x))
        right_inv := fun x => WithLp.ofLp_injective 2 (wedgeReflection_involutive (WithLp.ofLp x))
        map_add' := fun x y => by
          apply WithLp.ofLp_injective 2
          ext i; fin_cases i <;> simp [wedgeReflection] <;> ring
        map_smul' := fun r x => by
          apply WithLp.ofLp_injective 2
          ext i; fin_cases i <;> simp [wedgeReflection]
        continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i
          · exact (PiLp.continuous_apply 2 _ 0).neg
          · exact (PiLp.continuous_apply 2 _ 1).neg
          · exact PiLp.continuous_apply 2 _ 2
          · exact PiLp.continuous_apply 2 _ 3)
        continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i
          · exact (PiLp.continuous_apply 2 _ 0).neg
          · exact (PiLp.continuous_apply 2 _ 1).neg
          · exact PiLp.continuous_apply 2 _ 2
          · exact PiLp.continuous_apply 2 _ 3) }
    have hg_fun : (g : Position → ℝ) = (⇑f) ∘ reflLin :=
      funext (reflect_xRotPi_apply f)
    have hderiv_g (μ : Fin 4) (hμ : μ = 0 ∨ μ = 1) (x : Position) :
        PauliJordan.coordinateDeriv μ g x =
          -(PauliJordan.coordinateDeriv μ f (reflLin x)) := by
      simp only [PauliJordan.coordinateDeriv_apply]
      rw [hg_fun]
      have h2 : HasFDerivAt (⇑f : Position → ℝ) (fderiv ℝ (⇑f) (reflLin x)) (reflLin x) :=
        (f.smooth'.differentiable (by simp) (reflLin x)).hasFDerivAt
      have hd : HasFDerivAt ((⇑f : Position → ℝ) ∘ reflLin)
          ((fderiv ℝ (⇑f) (reflLin x)).comp reflLin.toContinuousLinearMap) x :=
        h2.comp x reflLin.hasFDerivAt
      rw [hd.fderiv]
      change fderiv ℝ (⇑f) (reflLin x) (reflLin (EuclideanSpace.single μ (1 : ℝ))) = _
      have hvec :
          reflLin (EuclideanSpace.single μ (1 : ℝ)) = -(EuclideanSpace.single μ (1 : ℝ)) := by
        apply WithLp.ofLp_injective 2
        ext i
        rcases hμ with rfl | rfl <;> fin_cases i <;> simp [reflLin, wedgeReflection]
      rw [hvec, map_neg]
    ext x
    rw [boostDerivTestFn_apply, hderiv_g 0 (Or.inl rfl) x, hderiv_g 1 (Or.inr rfl) x,
      reflect_xRotPi_apply (boostDerivTestFn f) x, boostDerivTestFn_apply]
    change x 1 * -(PauliJordan.coordinateDeriv 0 f (reflLin x)) +
        x 0 * -(PauliJordan.coordinateDeriv 1 f (reflLin x)) =
      (reflLin x) 1 * PauliJordan.coordinateDeriv 0 f (reflLin x) +
        (reflLin x) 0 * PauliJordan.coordinateDeriv 1 f (reflLin x)
    have h0 : (reflLin x) 0 = -x 0 := rfl
    have h1 : (reflLin x) 1 = -x 1 := rfl
    rw [h0, h1]
    ring
  have hKg : wedgeCoherentModularEnergy 1 one_pos g = -wedgeCoherentModularEnergy 1 one_pos f := by
    unfold wedgeCoherentModularEnergy
    rw [hboost_refl, ← wedgeOneParticleConj_restriction 1 one_pos f,
      ← wedgeOneParticleConj_restriction 1 one_pos (boostDerivTestFn f),
      (wedgeOneParticleConj 1 one_pos).antiunitary, ← inner_conj_symm, Complex.conj_im]
    ring
  refine ⟨g, S_right, hdom, hgL, hWg_comm, rfl, rfl, rfl, haraki0, ?_⟩
  rw [hgen_eq, hKg]
  linarith

end ConcreteWitnessesAndNegativeControls

assert_pure_kernel coordMul
assert_pure_kernel boostDerivTestFn
assert_pure_kernel hasDerivAt_poincareOneParticle_xBoost
assert_pure_kernel wedgeWeylUnitary
assert_pure_kernel wedgeWeylState
assert_pure_kernel wedgeCoherentModularEnergy
assert_pure_kernel wedgeCoherentModularEnergy_eq_pauliJordan
assert_pure_kernel wedgeWeylState_boost_characteristic
assert_pure_kernel wedgeWeylState_mem_boostGenerator_domain
assert_pure_kernel wedgeUnitaryRelativeData
assert_pure_kernel wedge_unitary_arakiRelativeEntropy_eq_boost_energy
assert_pure_kernel wedge_unitary_araki_unruh_temperature_bridge
assert_pure_kernel wedgeWeylRelativeData
assert_pure_kernel wedgeWeylPairRelativeData
assert_pure_kernel wedge_coherent_arakiRelativeEntropy
assert_pure_kernel wedge_coherent_pair_arakiRelativeEntropy
assert_pure_kernel shiftedRindlerWedge
assert_pure_kernel shiftedWedgeVN
assert_pure_kernel shiftedWedgeWeylRelativeData
assert_pure_kernel wedgeShiftEnergyFlux
assert_pure_kernel wedgeCoherentModularEnergy_shift_formula
assert_pure_kernel shifted_wedge_coherent_arakiRelativeEntropy
assert_pure_kernel shifted_wedge_arakiRelativeEntropy_mono
assert_pure_kernel shifted_wedge_arakiRelativeEntropy_strictMono
assert_pure_kernel spatial_shift_wedge_relative_entropy_strictMono
assert_pure_kernel wedge_coherent_bekenstein_energy_bound
assert_pure_kernel null_shift_wedge_relative_entropy_derivatives
assert_pure_kernel wedge_coherent_first_law_and_second_variation
assert_pure_kernel wedge_general_first_law_of_relative_entropy
assert_pure_kernel wedge_coherent_araki_nonzero_finite_witness
assert_pure_kernel left_wedge_excitation_zero_right_araki_neg_boost_energy

assert_statement_coupled wedge_unitary_arakiRelativeEntropy_eq_boost_energy
  [arakiRelativeEntropy, wedgeUnitaryRelativeData, fockBoostGroup]
assert_statement_coupled wedge_unitary_araki_unruh_temperature_bridge
  [arakiRelativeEntropy, wedgeUnitaryRelativeData, fockBoostGroup,
    PhysProof.ClausiusHorizon.unruhTemperature]
assert_statement_coupled wedge_coherent_arakiRelativeEntropy
  [arakiRelativeEntropy, wedgeWeylRelativeData, wedgeCoherentModularEnergy, fockBoostGroup]
assert_statement_coupled wedge_coherent_pair_arakiRelativeEntropy
  [arakiRelativeEntropy, wedgeWeylPairRelativeData, wedgeCoherentModularEnergy]
assert_statement_coupled shifted_wedge_coherent_arakiRelativeEntropy
  [arakiRelativeEntropy, shiftedWedgeWeylRelativeData, wedgeCoherentModularEnergy,
    wedgeShiftEnergyFlux]
assert_statement_coupled shifted_wedge_arakiRelativeEntropy_strictMono
  [arakiRelativeEntropy, shiftedWedgeWeylRelativeData, shiftedRindlerWedge]
assert_statement_coupled spatial_shift_wedge_relative_entropy_strictMono
  [arakiRelativeEntropy, shiftedWedgeWeylRelativeData, shiftedRindlerWedge]
assert_statement_coupled wedge_coherent_bekenstein_energy_bound
  [wedgeCoherentModularEnergy, shiftedRindlerWedge, onShellEnergy]
assert_statement_coupled null_shift_wedge_relative_entropy_derivatives
  [arakiRelativeEntropy, shiftedWedgeWeylRelativeData, wedgeCoherentModularEnergy]
assert_statement_coupled wedge_coherent_first_law_and_second_variation
  [arakiRelativeEntropy, wedgeWeylRelativeData, wedgeCoherentModularEnergy]
assert_statement_coupled wedge_general_first_law_of_relative_entropy
  [arakiRelativeEntropy, wedgeVN, PhysProof.ClausiusHorizon.unruhTemperature]
assert_statement_coupled wedge_coherent_araki_nonzero_finite_witness
  [arakiRelativeEntropy, wedgeWeylRelativeData, shiftedWedgeWeylRelativeData,
    wedgeCoherentModularEnergy]
assert_statement_coupled left_wedge_excitation_zero_right_araki_neg_boost_energy
  [arakiRelativeEntropy, wedgeVN, fockBoostGroup, leftRindlerWedge]

end

end PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
