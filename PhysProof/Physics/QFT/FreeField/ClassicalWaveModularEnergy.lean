import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.PauliJordanLocalEnergy
import PhysProof.Physics.QFT.FreeField.PauliJordanCausalSupport
import PhysProof.Physics.Gravity.CurvedFieldConservation

/-! Classical Wave and Coherent Modular Energy — Free massive wave φ_f (M = 2πm) and scalarStressEnergy; wedgeCoherentModularEnergy = 2π ∫ x₁ T₀₀(0,x) for all Schwartz f (flat metric, free scalar, coherent Weyl states only). -/

noncomputable section

open MeasureTheory FourierTransform Matrix
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open scoped Topology ContDiff Laplacian BigOperators ComplexConjugate

namespace PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy

def spacetimePoint (t : ℝ) (x : PauliJordan.Momentum) : MinkowskiSpace :=
  Fin.cons t (WithLp.ofLp x)

theorem spacetimePoint_zero (t : ℝ) (x : PauliJordan.Momentum) :
    spacetimePoint t x 0 = t := rfl

theorem spacetimePoint_succ (t : ℝ) (x : PauliJordan.Momentum) (i : Fin 3) :
    spacetimePoint t x i.succ = x i := rfl

def canonicalWaveScale : ℝ :=
  1 / Real.sqrt (2 * Real.pi)

def classicalMassPotential (m : ℝ) (u : ℝ) : ℝ :=
  (2 * Real.pi * m) ^ 2 * u ^ 2 / 2

def classicalWaveFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : ℂ :=
  ∫ p : PauliJordan.Momentum,
    Complex.exp ((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p)
    ∂(massShellMeasure m hm)

def classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : ℝ :=
  canonicalWaveScale * (2 * (classicalWaveFourier m hm f x).im)

def classicalWaveStressEnergy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  CurvedFieldConservation.scalarStressEnergy
    (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
    (classicalWave m hm f) (classicalMassPotential m) x

def generalClassicalSolution (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) : ℝ :=
  (1 / (2 * Real.pi)) *
    (deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm φ₀ τ x) t +
      PauliJordan.classicalSolution m hm π₀ t x)

def pauliJordanWave (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz)
    (x : MinkowskiSpace) : ℝ :=
  PauliJordan.classicalSolution m hm h (x 0) (WithLp.toLp 2 (fun i : Fin 3 => x i.succ))

def massShellInverseEnergyMultiplier (m : ℝ) (hm : 0 < m) :
    SchwartzMap PauliJordan.Momentum ℂ →L[ℂ] SchwartzMap PauliJordan.Momentum ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun p : PauliJordan.Momentum =>
    ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ))

def classicalWaveSliceZero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  let F : SchwartzMap PauliJordan.Momentum ℂ := massShellRestrictionSchwartz m hm f
  let Fconj : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap F
  let Fneg : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := PauliJordan.Momentum)).toContinuousLinearEquiv F
  let phi0Hat : SchwartzMap PauliJordan.Momentum ℂ :=
    (-Complex.I * (canonicalWaveScale : ℂ)) •
      massShellInverseEnergyMultiplier m hm (Fconj - Fneg)
  SchwartzMap.postcompCLM Complex.reCLM
    (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) phi0Hat)

def classicalWaveTimeDerivSliceZero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  let F : SchwartzMap PauliJordan.Momentum ℂ := massShellRestrictionSchwartz m hm f
  let Fconj : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap F
  let Fneg : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := PauliJordan.Momentum)).toContinuousLinearEquiv F
  let pi0Hat : SchwartzMap PauliJordan.Momentum ℂ :=
    ((canonicalWaveScale * Real.pi : ℝ) : ℂ) • (Fconj + Fneg)
  SchwartzMap.postcompCLM Complex.reCLM
    (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) pi0Hat)

def classicalWaveSlice (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ) :
    PauliJordan.SpatialSchwartz :=
  classicalWaveSliceZero m hm
    (poincareActTestFn ((Pi.single (0 : Fin 4) (-t) : MinkowskiSpace), (1 : SL2C)) f)

def classicalWaveTimeDerivSlice (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ) :
    PauliJordan.SpatialSchwartz :=
  classicalWaveTimeDerivSliceZero m hm
    (poincareActTestFn ((Pi.single (0 : Fin 4) (-t) : MinkowskiSpace), (1 : SL2C)) f)

def classicalWaveDerivSlice (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ)
    (a : Fin 4) : PauliJordan.SpatialSchwartz :=
  Fin.cases (classicalWaveTimeDerivSlice m hm f t)
    (fun i => PauliJordan.spatialCoordinateDeriv i (classicalWaveSlice m hm f t)) a

def classicalWaveStressEnergySlice (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ)
    (a b : Fin 4) : PauliJordan.SpatialSchwartz :=
  let d := classicalWaveDerivSlice m hm f t
  let φ := classicalWaveSlice m hm f t
  let kin : PauliJordan.SpatialSchwartz :=
    (1 / 2 : ℝ) • ∑ c : Fin 4,
      CurvedNullToTensor.minkowskiMat (d := 4) c c •
        SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (d c) (d c)
  let pot : PauliJordan.SpatialSchwartz :=
    ((2 * Real.pi * m) ^ 2 / 2 : ℝ) •
      SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) φ φ
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (d a) (d b) -
    CurvedNullToTensor.minkowskiMat (d := 4) a b • (kin + pot)

section ClassicalWaveCore

private def waveIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) (p : PauliJordan.Momentum) : ℂ :=
  Complex.exp ((2 * Real.pi *
    inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
    starRingEnd ℂ (massShellRestrictionFn m hm f p)

private theorem waveIntegrand_integrable (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    Integrable (waveIntegrand m hm f x) (massShellMeasure m hm) := by
  have hconj : Integrable (fun p : PauliJordan.Momentum =>
      starRingEnd ℂ (massShellRestrictionFn m hm f p)) (massShellMeasure m hm) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (PauliJordan.restriction_integrable m hm f)
  have hphase : Continuous (fun p : PauliJordan.Momentum =>
      Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I)) := by
    have he := massShellEmbed_continuous m hm
    fun_prop
  exact hconj.bdd_mul hphase.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))

private theorem massShellRestrictionFn_poincareActTestFn (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (p : PauliJordan.Momentum) :
    massShellRestrictionFn m hm (poincareActTestFn g f) p =
      Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 g.1) (massShellEmbed m hm p) : ℝ) * Complex.I) *
        massShellRestrictionFn m hm f
          (FockAntiunitary.lorentzShellMap m (sl2c_to_lorentz g.2) p) := by
  have hFourier (q : SchwartzSpace4) (z : PauliJordan.Position) :
      fourierInv (toComplexSchwartz q) z = fourierInv (fun y => (q y : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  rw [hFourier, PoincareFourierAction.fourierInv_poincareActTestFn, hFourier,
    ← FockAntiunitary.embed_lorentzShellMap m hm (sl2c_to_lorentz g.2) p]

private theorem massShellRestrictionFn_translation (m : ℝ) (hm : 0 < m)
    (a : MinkowskiSpace) (f : SchwartzSpace4) (p : PauliJordan.Momentum) :
    massShellRestrictionFn m hm (poincareActTestFn (a, (1 : SL2C)) f) p =
      Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 a) (massShellEmbed m hm p) : ℝ) * Complex.I) *
        massShellRestrictionFn m hm f p := by
  have hFourier (q : SchwartzSpace4) (z : PauliJordan.Position) :
      fourierInv (toComplexSchwartz q) z = fourierInv (fun y => (q y : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  rw [hFourier, PoincareFourierAction.fourierInv_translation, hFourier]

private def waveShellMeasure (m : ℝ) (hm : 0 < m) : Measure PauliJordan.Position :=
  Measure.map (massShellEmbed m hm) (massShellMeasure m hm)

private def wavePairing : PauliJordan.Position →L[ℝ] PauliJordan.Position →L[ℝ] ℝ :=
  -(innerSL ℝ)

private def waveAmplitude (f : SchwartzSpace4) (q : PauliJordan.Position) : ℂ :=
  starRingEnd ℂ (fourierInv (toComplexSchwartz f) q)

private theorem continuous_waveAmplitude (f : SchwartzSpace4) :
    Continuous (waveAmplitude f) :=
  Complex.continuous_conj.comp (fourierInv (toComplexSchwartz f)).continuous

private theorem waveAmplitude_moment_integrable (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    Integrable (fun q : PauliJordan.Position => ‖q‖ ^ n * ‖waveAmplitude f q‖)
      (waveShellMeasure m hm) := by
  have htg : Function.HasTemperateGrowth (fun p : PauliJordan.Momentum =>
      ((m + 2 * onShellEnergy m hm p : ℝ) : ℂ) ^ n) :=
    (Complex.ofRealCLM.hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const m).add
        ((Function.HasTemperateGrowth.const (2 : ℝ)).mul
          (onShellEnergy_hasTemperateGrowth m hm)))).pow n
  let g : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ
      (fun p : PauliJordan.Momentum => ((m + 2 * onShellEnergy m hm p : ℝ) : ℂ) ^ n)
      (massShellRestrictionSchwartz m hm f)
  have hdom : Integrable (fun p : PauliJordan.Momentum =>
      (m + 2 * onShellEnergy m hm p) ^ n * ‖massShellRestrictionFn m hm f p‖)
      (massShellMeasure m hm) := by
    refine (g.integrable (μ := massShellMeasure m hm)).norm.congr
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [g]
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, massShellRestrictionSchwartz_eq]
    have hpos : 0 ≤ m + 2 * onShellEnergy m hm p := by
      have := onShellEnergy_pos m hm p
      linarith
    simp only [smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hpos]
  apply (integrable_map_measure
    ((continuous_norm.pow n).mul (continuous_waveAmplitude f).norm).aestronglyMeasurable
    (massShellEmbed_continuous m hm).aemeasurable).2
  refine hdom.mono'
    (((continuous_norm.pow n).mul (continuous_waveAmplitude f).norm).comp
      (massShellEmbed_continuous m hm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, waveAmplitude]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    Complex.norm_conj]
  change ‖massShellEmbed m hm p‖ ^ n * ‖massShellRestrictionFn m hm f p‖ ≤ _
  have hp_le : ‖p‖ ≤ onShellEnergy m hm p := by
    have hd := onShellEnergy_sq m hm p
    have he := onShellEnergy_pos m hm p
    nlinarith [sq_nonneg m, norm_nonneg p]
  have hle : ‖massShellEmbed m hm p‖ ≤ m + 2 * onShellEnergy m hm p :=
    (massShellEmbed_norm_le m hm p).trans (by linarith)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hle n) (norm_nonneg _)

private theorem wavePairing_apply (q z : PauliJordan.Position) :
    wavePairing q z = -inner ℝ q z := rfl

private theorem classicalWaveFourier_eq_vectorFourier (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWaveFourier m hm f x =
      VectorFourier.fourierIntegral Real.fourierChar (waveShellMeasure m hm)
        wavePairing.toLinearMap₁₂ (waveAmplitude f) (WithLp.toLp 2 x) := by
  unfold classicalWaveFourier VectorFourier.fourierIntegral waveShellMeasure
  rw [integral_map (massShellEmbed_continuous m hm).aemeasurable]
  · apply integral_congr_ae
    filter_upwards with p
    change Complex.exp ((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm f p) =
      Real.fourierChar (-(wavePairing (massShellEmbed m hm p) (WithLp.toLp 2 x))) •
        waveAmplitude f (massShellEmbed m hm p)
    rw [wavePairing_apply, neg_neg, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      real_inner_comm (massShellEmbed m hm p) (WithLp.toLp 2 x)]
    rfl
  · apply Continuous.aestronglyMeasurable
    exact (Real.continuous_fourierChar.comp
      ((wavePairing.flip (WithLp.toLp 2 x)).continuous.neg)).smul (continuous_waveAmplitude f)

private theorem classicalWaveFourier_add (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWaveFourier m hm (f + g) x =
      classicalWaveFourier m hm f x + classicalWaveFourier m hm g x := by
  change (∫ p : PauliJordan.Momentum, waveIntegrand m hm (f + g) x p ∂(massShellMeasure m hm)) =
    (∫ p : PauliJordan.Momentum, waveIntegrand m hm f x p ∂(massShellMeasure m hm)) +
      ∫ p : PauliJordan.Momentum, waveIntegrand m hm g x p ∂(massShellMeasure m hm)
  rw [← integral_add (waveIntegrand_integrable m hm f x) (waveIntegrand_integrable m hm g x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [waveIntegrand]
  rw [massShellRestrictionFn_add, Pi.add_apply, map_add, mul_add]

private theorem classicalWaveFourier_smul (m : ℝ) (hm : 0 < m) (r : ℝ)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWaveFourier m hm (r • f) x = (r : ℂ) * classicalWaveFourier m hm f x := by
  unfold classicalWaveFourier
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [massShellRestrictionFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

private theorem classicalWave_sub (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWave m hm (f - g) x = classicalWave m hm f x - classicalWave m hm g x := by
  have hfg : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hfg, classicalWave, classicalWaveFourier_add, classicalWaveFourier_smul,
    Complex.add_im, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.neg_im]
  unfold classicalWave
  ring

theorem classicalWave_add (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWave m hm (f + g) x = classicalWave m hm f x + classicalWave m hm g x := by
  unfold classicalWave
  rw [classicalWaveFourier_add, Complex.add_im]
  ring

theorem classicalWave_smul (m : ℝ) (hm : 0 < m) (r : ℝ) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWave m hm (r • f) x = r * classicalWave m hm f x := by
  unfold classicalWave
  rw [classicalWaveFourier_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  ring

theorem classicalWave_eq_neg_pauliJordan_translate (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWave m hm f x =
      -canonicalWaveScale *
        PauliJordan.distribution m hm (poincareActTestFn (-x, (1 : SL2C)) f) := by
  rw [classicalWave, PauliJordan.distribution_apply]
  have hconj : classicalWaveFourier m hm f x =
      starRingEnd ℂ (∫ p : PauliJordan.Momentum,
        massShellRestrictionFn m hm (poincareActTestFn (-x, (1 : SL2C)) f) p
        ∂(massShellMeasure m hm)) := by
    rw [← integral_conj]
    unfold classicalWaveFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [massShellRestrictionFn_translation m hm (-x) f p, map_mul, ← Complex.exp_conj]
    congr 2
    have hneg : WithLp.toLp 2 (-x) = -(WithLp.toLp 2 x) := rfl
    rw [hneg, inner_neg_left, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [hconj, Complex.conj_im]
  ring

theorem classicalWave_eq_integral_classicalSolution (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWave m hm f (spacetimePoint t x) =
      canonicalWaveScale *
        ∫ s : ℝ, PauliJordan.classicalSolution m hm (PauliJordan.spatialSlice f s) (t - s) x := by
  let K : ℝ × PauliJordan.Momentum → ℂ := fun z =>
    PauliJordan.timePhase m hm (t - z.1) z.2 *
      ((Real.fourierChar (inner ℝ x z.2) : ℂ) *
        PauliJordan.spatialInverseFourier (PauliJordan.spatialSlice f z.1) (-z.2))
  have hK_eq (s : ℝ) (p : PauliJordan.Momentum) :
      K (s, p) =
        Complex.exp ((2 * Real.pi *
          inner ℝ (WithLp.toLp 2 (spacetimePoint t x)) (massShellEmbed m hm p) : ℝ) * Complex.I) *
          starRingEnd ℂ (PauliJordan.oscillatorySlice m hm (PauliJordan.splitTest f) (s, p)) := by
    have hinner : inner ℝ (WithLp.toLp 2 (spacetimePoint t x)) (massShellEmbed m hm p) =
        t * onShellEnergy m hm p + inner ℝ x p := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      change onShellEnergy m hm p * t + p 0 * x 0 + p 1 * x 1 + p 2 * x 2 =
        t * onShellEnergy m hm p + (p 0 * x 0 + p 1 * x 1 + p 2 * x 2)
      ring
    dsimp only [K, PauliJordan.oscillatorySlice, PauliJordan.partialInverseFourier,
      PauliJordan.spatialSlice]
    rw [map_mul, PauliJordan.spatialInverseFourier_neg, hinner]
    simp only [PauliJordan.timePhase, Real.fourierChar_apply]
    rw [← Complex.exp_conj, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hK_int : Integrable K (volume.prod (massShellMeasure m hm)) := by
    have hosc : Integrable (fun z : ℝ × PauliJordan.Momentum =>
        starRingEnd ℂ (PauliJordan.oscillatorySlice m hm (PauliJordan.splitTest f) z))
        (volume.prod (massShellMeasure m hm)) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (PauliJordan.oscillatorySlice_integrable m hm (PauliJordan.splitTest f))
    have hphase : Continuous (fun z : ℝ × PauliJordan.Momentum =>
        Complex.exp ((2 * Real.pi *
          inner ℝ (WithLp.toLp 2 (spacetimePoint t x)) (massShellEmbed m hm z.2) : ℝ) *
          Complex.I)) := by
      have he : Continuous (fun z : ℝ × PauliJordan.Momentum => massShellEmbed m hm z.2) :=
        (massShellEmbed_continuous m hm).comp continuous_snd
      fun_prop
    refine (hosc.bdd_mul hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))).congr
      (Filter.Eventually.of_forall fun z => (hK_eq z.1 z.2).symm)
  have hcongr (s : ℝ) :
      (∫ p : PauliJordan.Momentum, K (s, p) ∂(massShellMeasure m hm)) =
        PauliJordan.classicalFourier m hm (PauliJordan.spatialSlice f s) (t - s, x) := by
    rw [PauliJordan.classicalFourier_apply]
  have hf_eq : classicalWaveFourier m hm f (spacetimePoint t x) =
      ∫ s : ℝ, PauliJordan.classicalFourier m hm (PauliJordan.spatialSlice f s) (t - s, x) := by
    calc
      classicalWaveFourier m hm f (spacetimePoint t x)
          = ∫ p : PauliJordan.Momentum, (∫ s : ℝ, K (s, p)) ∂(massShellMeasure m hm) := by
            unfold classicalWaveFourier
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
            dsimp only
            rw [PauliJordan.restriction_eq_integral_oscillatorySlice, ← integral_conj,
              ← integral_const_mul]
            exact integral_congr_ae (Filter.Eventually.of_forall fun s => (hK_eq s p).symm)
      _ = ∫ s : ℝ, ∫ p : PauliJordan.Momentum, K (s, p) ∂(massShellMeasure m hm) :=
            (integral_integral_swap (f := fun s p => K (s, p)) hK_int).symm
      _ = ∫ s : ℝ, PauliJordan.classicalFourier m hm (PauliJordan.spatialSlice f s) (t - s, x) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
            exact hcongr s
  have him := Complex.imCLM.integral_comp_comm hK_int.integral_prod_left
  change (∫ s : ℝ, (∫ p : PauliJordan.Momentum, K (s, p) ∂(massShellMeasure m hm)).im) =
    (∫ s : ℝ, ∫ p : PauliJordan.Momentum, K (s, p) ∂(massShellMeasure m hm)).im at him
  simp_rw [hcongr] at him
  unfold classicalWave PauliJordan.classicalSolution
  rw [hf_eq, ← him, ← integral_const_mul]

theorem contDiff_classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (classicalWave m hm f) := by
  have hF : ContDiff ℝ ∞ (classicalWaveFourier m hm f) := by
    have heq : classicalWaveFourier m hm f =
        (VectorFourier.fourierIntegral Real.fourierChar (waveShellMeasure m hm)
          wavePairing.toLinearMap₁₂ (waveAmplitude f)) ∘
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm := by
      funext x
      exact classicalWaveFourier_eq_vectorFourier m hm f x
    rw [heq]
    exact (VectorFourier.contDiff_fourierIntegral wavePairing
      (fun n _ => waveAmplitude_moment_integrable m hm f n)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff
  have hfun : classicalWave m hm f =
      ((canonicalWaveScale * 2 : ℝ) • Complex.imCLM) ∘ classicalWaveFourier m hm f := by
    funext x
    change canonicalWaveScale * (2 * (classicalWaveFourier m hm f x).im) =
      (canonicalWaveScale * 2) * (classicalWaveFourier m hm f x).im
    ring
  rw [hfun]
  exact (((canonicalWaveScale * 2 : ℝ) • Complex.imCLM).contDiff).comp hF

theorem pd_classicalWave (m : ℝ) (hm : 0 < m) (a : Fin 4) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    CoordinateCurvature.pd a (classicalWave m hm f) x =
      classicalWave m hm (PauliJordan.coordinateDeriv a f) x := by
  let line : ℝ → MinkowskiSpace := fun s => x + s • Pi.single a (1 : ℝ)
  let F : ℝ → PauliJordan.Momentum → ℂ := fun s => waveIntegrand m hm f (line s)
  let F' : ℝ → PauliJordan.Momentum → ℂ :=
    fun s => waveIntegrand m hm (PauliJordan.coordinateDeriv a f) (line s)
  have hinner_line (s : ℝ) (p : PauliJordan.Momentum) :
      inner ℝ (WithLp.toLp 2 (line s)) (massShellEmbed m hm p) =
        inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) + s * massShellEmbed m hm p a := by
    have hsplit : WithLp.toLp 2 (line s) =
        WithLp.toLp 2 x + s • EuclideanSpace.single a (1 : ℝ) := by
      ext i
      by_cases hi : i = a <;> simp [line, hi]
    rw [hsplit, inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    congr 2
    simpa only [one_mul, conj_trivial] using
      EuclideanSpace.inner_single_left a (1 : ℝ) (massShellEmbed m hm p)
  have hbound_int : Integrable (fun p : PauliJordan.Momentum =>
      ‖massShellRestrictionFn m hm (PauliJordan.coordinateDeriv a f) p‖)
      (massShellMeasure m hm) :=
    (PauliJordan.restriction_integrable m hm (PauliJordan.coordinateDeriv a f)).norm
  have hderiv_p (p : PauliJordan.Momentum) (s : ℝ) :
      HasDerivAt (fun r : ℝ => F r p) (F' s p) s := by
    have hlin : HasDerivAt (fun r : ℝ =>
        2 * Real.pi * (inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) +
          r * massShellEmbed m hm p a))
        (2 * Real.pi * massShellEmbed m hm p a) s := by
      have h1 := ((hasDerivAt_id' s).mul_const (massShellEmbed m hm p a)).const_add
        (inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p))
      exact (h1.const_mul (2 * Real.pi)).congr_deriv (by ring)
    have hexp := ((hlin.ofReal_comp.mul_const Complex.I).cexp).mul_const
      (starRingEnd ℂ (massShellRestrictionFn m hm f p))
    refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      dsimp only [F, waveIntegrand]
      rw [hinner_line r p])).congr_deriv ?_
    dsimp only [F', waveIntegrand]
    rw [hinner_line s p, PauliJordan.restriction_coordinateDeriv, map_mul, map_mul, map_neg,
      map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (massShellMeasure m hm) :=
    Filter.Eventually.of_forall fun s => (waveIntegrand_integrable m hm f (line s)).1
  have hF_int : Integrable (F 0) (massShellMeasure m hm) :=
    waveIntegrand_integrable m hm f (line 0)
  have hF'_meas : AEStronglyMeasurable (F' 0) (massShellMeasure m hm) :=
    (waveIntegrand_integrable m hm (PauliJordan.coordinateDeriv a f) (line 0)).1
  have hderivF : HasDerivAt (fun s : ℝ => classicalWaveFourier m hm f (line s))
      (classicalWaveFourier m hm (PauliJordan.coordinateDeriv a f) x) 0 := by
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := massShellMeasure m hm) (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Set.univ)
      (bound := fun p => ‖massShellRestrictionFn m hm (PauliJordan.coordinateDeriv a f) p‖)
      Filter.univ_mem hF_meas hF_int hF'_meas
      (Filter.Eventually.of_forall fun p s _ => by
        dsimp only [F', waveIntegrand]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj])
      hbound_int
      (Filter.Eventually.of_forall fun p s _ => hderiv_p p s)).2
    have hF0 : (fun s : ℝ => ∫ p : PauliJordan.Momentum, F s p ∂(massShellMeasure m hm)) =
        fun s : ℝ => classicalWaveFourier m hm f (line s) := rfl
    have hF'0 : (∫ p : PauliJordan.Momentum, F' 0 p ∂(massShellMeasure m hm)) =
        classicalWaveFourier m hm (PauliJordan.coordinateDeriv a f) x := by
      simp only [F', line, waveIntegrand, zero_smul, add_zero]
      rfl
    rw [hF0, hF'0] at h
    exact h
  have hderivW : HasDerivAt (fun s : ℝ => classicalWave m hm f (line s))
      (classicalWave m hm (PauliJordan.coordinateDeriv a f) x) 0 := by
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hderivF).const_mul
      (canonicalWaveScale * 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      unfold classicalWave
      change canonicalWaveScale * (2 * (classicalWaveFourier m hm f (line s)).im) =
        (canonicalWaveScale * 2) * (classicalWaveFourier m hm f (line s)).im
      ring)).congr_deriv ?_
    unfold classicalWave
    change (canonicalWaveScale * 2) *
      (classicalWaveFourier m hm (PauliJordan.coordinateDeriv a f) x).im = _
    ring
  have hpd_curve : HasDerivAt (fun s : ℝ => classicalWave m hm f (line s))
      (CoordinateCurvature.pd a (classicalWave m hm f) x) 0 := by
    have hline0 : line 0 = x := by simp [line]
    have hf : HasFDerivAt (classicalWave m hm f)
        (fderiv ℝ (classicalWave m hm f) x) (line 0) := by
      rw [hline0]
      exact ((contDiff_classicalWave m hm f).differentiable (by simp) x).hasFDerivAt
    have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single a (1 : ℝ))).const_add x
    rw [one_smul] at hline
    exact hf.comp_hasDerivAt (0 : ℝ) hline
  exact hpd_curve.unique hderivW

theorem classicalWave_kleinGordon (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    CoordinateCurvature.pd 0 (CoordinateCurvature.pd 0 (classicalWave m hm f)) x -
      (∑ i : Fin 3,
        CoordinateCurvature.pd i.succ (CoordinateCurvature.pd i.succ (classicalWave m hm f)) x) +
      (2 * Real.pi * m) ^ 2 * classicalWave m hm f x = 0 := by
  have hpd2 (a : Fin 4) :
      CoordinateCurvature.pd a (CoordinateCurvature.pd a (classicalWave m hm f)) x =
        classicalWave m hm (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv a f)) x := by
    have h1 : CoordinateCurvature.pd a (classicalWave m hm f) =
        classicalWave m hm (PauliJordan.coordinateDeriv a f) :=
      funext (pd_classicalWave m hm a f)
    rw [h1, pd_classicalWave]
  have hkg_zero : classicalWave m hm (PauliJordan.kleinGordon m f) x = 0 := by
    unfold classicalWave classicalWaveFourier
    rw [PauliJordan.restriction_kleinGordon]
    simp
  simp_rw [hpd2]
  rw [Fin.sum_univ_three]
  have hs0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have hs1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [hs0, hs1, hs2]
  have hdecomp : PauliJordan.kleinGordon m f =
      PauliJordan.coordinateDeriv 0 (PauliJordan.coordinateDeriv 0 f) -
        (PauliJordan.coordinateDeriv 1 (PauliJordan.coordinateDeriv 1 f) +
          PauliJordan.coordinateDeriv 2 (PauliJordan.coordinateDeriv 2 f) +
          PauliJordan.coordinateDeriv 3 (PauliJordan.coordinateDeriv 3 f)) +
        (2 * Real.pi * m) ^ 2 • f := by
    simp only [PauliJordan.kleinGordon, Fin.sum_univ_three, _root_.add_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
    rfl
  rw [hdecomp, classicalWave_add, classicalWave_sub, classicalWave_add, classicalWave_add,
    classicalWave_smul] at hkg_zero
  linarith

private theorem minkowskiMat_inv_four :
    (CurvedNullToTensor.minkowskiMat (d := 4))⁻¹ = CurvedNullToTensor.minkowskiMat :=
  Matrix.inv_eq_right_inv CurvedNullToTensor.minkowskiMat_mul_self

private theorem christoffel_minkowskiMat (a b c : Fin 4) (x : MinkowskiSpace) :
    CoordinateCurvature.christoffel
      (fun _ : MinkowskiSpace => CurvedNullToTensor.minkowskiMat (d := 4)) a b c x = 0 := by
  unfold CoordinateCurvature.christoffel
  simp [CoordinateCurvature.pd_const]

private theorem deriv_classicalMassPotential (m u : ℝ) :
    deriv (classicalMassPotential m) u = (2 * Real.pi * m) ^ 2 * u := by
  have h : HasDerivAt (classicalMassPotential m) ((2 * Real.pi * m) ^ 2 * u) u := by
    have hp := (((hasDerivAt_pow 2 u).const_mul ((2 * Real.pi * m) ^ 2)).div_const 2)
    refine hp.congr_deriv ?_
    push_cast
    ring
  exact h.deriv

theorem classicalWave_covariantDalembertian (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    CurvedFieldConservation.covariantDalembertian
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (classicalWave m hm f) x =
      deriv (classicalMassPotential m) (classicalWave m hm f x) := by
  rw [CurvedFieldConservation.covariantDalembertian, deriv_classicalMassPotential]
  simp_rw [minkowskiMat_inv_four, christoffel_minkowskiMat, zero_mul, Finset.sum_const_zero,
    sub_zero]
  simp only [Fin.sum_univ_four, CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
    CurvedNullToTensor.minkowskiDiag, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, add_zero,
    zero_add, one_mul, neg_one_mul]
  have hkg := classicalWave_kleinGordon m hm f x
  rw [Fin.sum_univ_three] at hkg
  have hs0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have hs1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [hs0, hs1, hs2] at hkg
  linarith

end ClassicalWaveCore

section WeylNormalization

theorem classicalWave_smearing_eq_pauliJordan_correlation (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    ∫ x : PauliJordan.Position, classicalWave m hm f (WithLp.ofLp x) * g x =
      canonicalWaveScale * PauliJordan.distribution m hm (PauliJordan.correlation f g) := by
  let H : PauliJordan.Position → PauliJordan.Momentum → ℂ := fun x p =>
    Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p) * (g x : ℂ)
  have hH_cont : Continuous (Function.uncurry H) := by
    have he : Continuous (fun z : PauliJordan.Position × PauliJordan.Momentum =>
        massShellEmbed m hm z.2) :=
      (massShellEmbed_continuous m hm).comp continuous_snd
    have hf : Continuous (fun z : PauliJordan.Position × PauliJordan.Momentum =>
        massShellRestrictionFn m hm f z.2) :=
      (massShellRestrictionFn_continuous m hm f).comp continuous_snd
    have hg : Continuous (fun z : PauliJordan.Position × PauliJordan.Momentum => g z.1) :=
      g.continuous.comp continuous_fst
    change Continuous (fun z : PauliJordan.Position × PauliJordan.Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ z.1 (massShellEmbed m hm z.2) : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm f z.2) * (g z.1 : ℂ))
    fun_prop
  have hH_int : Integrable (Function.uncurry H) (volume.prod (massShellMeasure m hm)) := by
    have hprod : Integrable (fun z : PauliJordan.Position × PauliJordan.Momentum =>
        ‖g z.1‖ * ‖massShellRestrictionFn m hm f z.2‖)
        (volume.prod (massShellMeasure m hm)) :=
      (g.integrable.norm).mul_prod (PauliJordan.restriction_integrable m hm f).norm
    refine hprod.mono' hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.uncurry, H]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
      Complex.norm_real, mul_comm]
  have hswap := integral_integral_swap hH_int
  have hlhs_p (p : PauliJordan.Momentum) :
      (∫ x : PauliJordan.Position, H x p) =
        starRingEnd ℂ (massShellRestrictionFn m hm f p) * massShellRestrictionFn m hm g p := by
    have hg_eq : massShellRestrictionFn m hm g p =
        ∫ x : PauliJordan.Position,
          Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed m hm p) : ℝ) * Complex.I) *
            (g x : ℂ) := by
      unfold massShellRestrictionFn
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      rfl
    rw [hg_eq, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [H]
    ring
  have hrhs_x (x : PauliJordan.Position) :
      (∫ p : PauliJordan.Momentum, H x p ∂(massShellMeasure m hm)) =
        classicalWaveFourier m hm f (WithLp.ofLp x) * (g x : ℂ) := by
    unfold classicalWaveFourier
    rw [← integral_mul_const]
  have hint_eq :
      (∫ x : PauliJordan.Position, classicalWaveFourier m hm f (WithLp.ofLp x) * (g x : ℂ)) =
        ∫ p : PauliJordan.Momentum,
          starRingEnd ℂ (massShellRestrictionFn m hm f p) * massShellRestrictionFn m hm g p
          ∂(massShellMeasure m hm) := by
    have h1 := hswap
    simp_rw [hrhs_x, hlhs_p] at h1
    exact h1
  have him := Complex.imCLM.integral_comp_comm hH_int.integral_prod_left
  change (∫ x : PauliJordan.Position,
      (∫ p : PauliJordan.Momentum, H x p ∂(massShellMeasure m hm)).im) =
    (∫ x : PauliJordan.Position,
      ∫ p : PauliJordan.Momentum, H x p ∂(massShellMeasure m hm)).im at him
  simp_rw [hrhs_x] at him
  rw [PauliJordan.distribution_correlation, PauliJordan.restriction_inner_eq_integral, ← hint_eq,
    ← him, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change canonicalWaveScale * (2 * (classicalWaveFourier m hm f (WithLp.ofLp x)).im) * g x =
    canonicalWaveScale * (2 * (classicalWaveFourier m hm f (WithLp.ofLp x) * (g x : ℂ)).im)
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  ring

theorem classicalWave_weyl_characteristic (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) (t : ℝ) :
    inner ℂ (wedgeWeylState m hm f)
        (((BoseFockSpace.segalUnitaryGroup (massShellRestriction m hm g)).U
          (canonicalWaveScale * t)).toClm (wedgeWeylState m hm f)) =
      Complex.exp
        ((-(canonicalWaveScale ^ 2 * t ^ 2 / 2 * ‖massShellRestriction m hm g‖ ^ 2) : ℝ) +
          Complex.I * (t : ℂ) *
            ((∫ x : PauliJordan.Position, classicalWave m hm f (WithLp.ofLp x) * g x : ℝ) : ℂ)) := by
  let u : OneParticleSpace m hm := massShellRestriction m hm f
  let v : OneParticleSpace m hm := massShellRestriction m hm g
  let s : ℝ := canonicalWaveScale * t
  rw [wedgeWeylState_eq_expVec, map_smul]
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ)) • CoherentStatesWeyl.expVec (Complex.I • u))
    (Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ)) •
      ((BoseFockSpace.segalUnitaryGroup v).U s).toClm
        (CoherentStatesWeyl.expVec (Complex.I • u))) = _
  rw [inner_smul_left, inner_smul_right, CoherentStatesWeyl.segalUnitaryGroup_expVec,
    inner_smul_right, CoherentStatesWeyl.inner_expVec]
  change (starRingEnd ℂ) (Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ))) *
      (Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ)) *
        (Complex.exp
            ((-(s ^ 2 / 2 * ‖v‖ ^ 2) : ℝ) +
              Complex.I * (s : ℂ) * inner ℂ v (Complex.I • u)) *
          Complex.exp
            (inner ℂ (Complex.I • u) (Complex.I • u + (Complex.I * (s : ℂ)) • v)))) = _
  rw [← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [inner_smul_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, Complex.conj_I, inner_self_eq_norm_sq_to_K]
  have hdiff : inner ℂ u v - inner ℂ v u = (2 : ℂ) * Complex.I * ((inner ℂ u v).im : ℂ) := by
    rw [← inner_conj_symm v u, Complex.sub_conj]
    push_cast
    ring
  have hsmear := classicalWave_smearing_eq_pauliJordan_correlation m hm f g
  rw [PauliJordan.distribution_correlation] at hsmear
  have hsmearC :
      ((∫ x : PauliJordan.Position, classicalWave m hm f (WithLp.ofLp x) * g x : ℝ) : ℂ) =
      (canonicalWaveScale : ℂ) * (2 * ((inner ℂ u v).im : ℂ)) := by
    exact_mod_cast hsmear
  rw [hsmearC]
  dsimp only [s]
  push_cast
  linear_combination (canonicalWaveScale : ℂ) * (t : ℂ) * hdiff -
    ((‖u‖ : ℂ) ^ 2 + (canonicalWaveScale : ℂ) * (t : ℂ) * (inner ℂ u v - inner ℂ v u)) *
      Complex.I_sq

theorem hasDerivAt_classicalWave_weyl_characteristic (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    HasDerivAt
      (fun t : ℝ =>
        inner ℂ (wedgeWeylState m hm f)
          (((BoseFockSpace.segalUnitaryGroup (massShellRestriction m hm g)).U
            (canonicalWaveScale * t)).toClm (wedgeWeylState m hm f)))
      (Complex.I *
        ((∫ x : PauliJordan.Position, classicalWave m hm f (WithLp.ofLp x) * g x : ℝ) : ℂ))
      0 := by
  simp_rw [classicalWave_weyl_characteristic]
  let I_fg : ℝ := ∫ x : PauliJordan.Position, classicalWave m hm f (WithLp.ofLp x) * g x
  have h1 : HasDerivAt (fun t : ℝ => -(canonicalWaveScale ^ 2 * t ^ 2 / 2 *
      ‖massShellRestriction m hm g‖ ^ 2)) 0 0 := by
    have hp :=
      ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul (canonicalWaveScale ^ 2)).div_const 2).mul_const
        (‖massShellRestriction m hm g‖ ^ 2)).neg
    refine hp.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (I_fg : ℂ))
      (Complex.I * (I_fg : ℂ)) 0 := by
    have hc := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).mul_const
      (I_fg : ℂ)
    refine hc.congr_deriv ?_
    simp
  have h3 := (h1.ofReal_comp.add h2).cexp
  refine h3.congr_deriv ?_
  dsimp only [I_fg]
  simp

theorem canonical_segal_commutator_eq_unit_pauliJordan (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    canonicalWaveScale ^ 2 *
        (2 * (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).im) =
      (1 / (2 * Real.pi)) * PauliJordan.distribution m hm (PauliJordan.correlation f g) := by
  rw [PauliJordan.distribution_correlation, canonicalWaveScale, div_pow, one_pow,
    Real.sq_sqrt (by positivity)]

end WeylNormalization

section PoincareAndCausalSupport

theorem classicalWave_poincareActTestFn (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn g f) x =
      classicalWave m hm f (((sl2c_to_lorentz g.2)⁻¹).val.mulVec (x - g.1)) := by
  let Λ : RestrictedLorentzGroup := sl2c_to_lorentz g.2
  let φ : PauliJordan.Momentum → PauliJordan.Momentum := FockAntiunitary.lorentzShellMap m Λ
  have hφ_mp : MeasurePreserving φ (massShellMeasure m hm) (massShellMeasure m hm) :=
    FockAntiunitary.lorentzShellMap_measurePreserving m hm Λ
  have hφ_emb : MeasurableEmbedding φ :=
    (MassShellLorentz.shellHomeomorph m hm
      (MassShellLorentz.transposeLorentz Λ)).measurableEmbedding
  have hf_eq : classicalWaveFourier m hm (poincareActTestFn g f) x =
      classicalWaveFourier m hm f ((Λ⁻¹).val.mulVec (x - g.1)) := by
    unfold classicalWaveFourier
    have hpoint (p : PauliJordan.Momentum) :
        Complex.exp ((2 * Real.pi *
          inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
          starRingEnd ℂ (massShellRestrictionFn m hm (poincareActTestFn g f) p) =
        Complex.exp ((2 * Real.pi *
          inner ℝ (WithLp.toLp 2 ((Λ⁻¹).val.mulVec (x - g.1)))
            (massShellEmbed m hm (φ p)) : ℝ) * Complex.I) *
          starRingEnd ℂ (massShellRestrictionFn m hm f (φ p)) := by
      rw [massShellRestrictionFn_poincareActTestFn, map_mul, ← Complex.exp_conj, ← mul_assoc,
        ← Complex.exp_add]
      congr 2
      have hinner :
          inner ℝ (WithLp.toLp 2 ((Λ⁻¹).val.mulVec (x - g.1))) (massShellEmbed m hm (φ p)) =
            inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) -
              inner ℝ (WithLp.toLp 2 g.1) (massShellEmbed m hm p) := by
        have h1 : massShellEmbed m hm (φ p) =
            (PoincareFourierAction.lorentzEuclidean Λ).toContinuousLinearMap.adjoint
              (massShellEmbed m hm p) := by
          rw [FockAntiunitary.embed_lorentzShellMap,
            PoincareFourierAction.lorentzEuclidean_adjoint_apply]
        have h2 : WithLp.toLp 2 ((Λ⁻¹).val.mulVec (x - g.1)) =
            (PoincareFourierAction.lorentzEuclidean Λ).symm
              (WithLp.toLp 2 x - WithLp.toLp 2 g.1) := rfl
        rw [h1, h2, ContinuousLinearMap.adjoint_inner_right]
        change inner ℝ (PoincareFourierAction.lorentzEuclidean Λ
          ((PoincareFourierAction.lorentzEuclidean Λ).symm
            (WithLp.toLp 2 x - WithLp.toLp 2 g.1))) (massShellEmbed m hm p) = _
        rw [(PoincareFourierAction.lorentzEuclidean Λ).apply_symm_apply, inner_sub_left]
      rw [hinner]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [hpoint]
    exact hφ_mp.integral_comp hφ_emb (fun q : PauliJordan.Momentum =>
      Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 ((Λ⁻¹).val.mulVec (x - g.1)))
          (massShellEmbed m hm q) : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm f q))
  unfold classicalWave
  rw [hf_eq]

theorem classicalWave_poincareActTestFn_inv (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn g⁻¹ f) x =
      classicalWave m hm f ((sl2c_to_lorentz g.2).val.mulVec x + g.1) := by
  rw [classicalWave_poincareActTestFn]
  congr 1
  have h1 : (sl2c_to_lorentz g⁻¹.2)⁻¹ = sl2c_to_lorentz g.2 := by
    have hg2 : g⁻¹.2 = g.2⁻¹ := rfl
    rw [hg2, map_inv, inv_inv]
  have h2 : g⁻¹.1 = -((sl2c_to_lorentz g.2)⁻¹).val.mulVec g.1 := by
    have hg1 : g⁻¹.1 = -lorentzAction (sl2c_to_lorentz g.2⁻¹) g.1 := rfl
    rw [hg1, map_inv]
    rfl
  rw [h1, h2, sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    ← RestrictedLorentzGroup.mul_val, mul_inv_cancel, RestrictedLorentzGroup.one_val,
    Matrix.one_mulVec]

theorem classicalWave_translate (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn (v, (1 : SL2C)) f) x =
      classicalWave m hm f (x - v) := by
  have h := classicalWave_poincareActTestFn m hm (v, (1 : SL2C)) f x
  simpa [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec] using h

theorem classicalWave_eq_zero_of_spacelike (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace)
    (hspace : ∀ y : PauliJordan.Position, f y ≠ 0 →
      lorentzInner (x - WithLp.ofLp y) (x - WithLp.ofLp y) > 0) :
    classicalWave m hm f x = 0 := by
  rw [classicalWave_eq_neg_pauliJordan_translate]
  suffices h : PauliJordan.distribution m hm (poincareActTestFn (-x, (1 : SL2C)) f) = 0 by
    rw [h, mul_zero]
  apply PauliJordan.distribution_eq_zero_of_spacelike
  intro z hz
  rw [poincareActTestFn_translation_apply] at hz
  let y : PauliJordan.Position :=
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ((WithLp.equiv 2 (Fin 4 → ℝ)) z - -x)
  have hy : f y ≠ 0 := hz
  have hrel : x - WithLp.ofLp y = -WithLp.ofLp z := by
    ext i
    change x i - (z i - -x i) = -z i
    ring
  have hs := hspace y hy
  rw [hrel] at hs
  simpa only [lorentzInner, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] using hs

end PoincareAndCausalSupport

section SchwartzSlicesAndCauchyData

theorem classicalWaveSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWaveSlice m hm f t x = classicalWave m hm f (spacetimePoint t x) := by
  sorry

theorem classicalWaveTimeDerivSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWaveTimeDerivSlice m hm f t x =
      CoordinateCurvature.pd 0 (classicalWave m hm f) (spacetimePoint t x) := by
  sorry

theorem classicalWaveDerivSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (a : Fin 4) (x : PauliJordan.Momentum) :
    classicalWaveDerivSlice m hm f t a x =
      CoordinateCurvature.pd a (classicalWave m hm f) (spacetimePoint t x) := by
  sorry

theorem classicalWave_locallyUniform_spatialDecay (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (R : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ), |t| ≤ R → ∀ (x : PauliJordan.Momentum),
        (1 + ‖x‖) ^ k * |classicalWave m hm f (spacetimePoint t x)| ≤ C := by
  sorry

theorem contDiff_generalClassicalSolution (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) :
    ContDiff ℝ ∞
      (fun z : PauliJordan.ClassicalParameter => generalClassicalSolution m hm φ₀ π₀ z.1 z.2) := by
  sorry

theorem generalClassicalSolution_zero (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (x : PauliJordan.Momentum) :
    generalClassicalSolution m hm φ₀ π₀ 0 x = φ₀ x := by
  sorry

theorem hasDerivAt_generalClassicalSolution_zero (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (x : PauliJordan.Momentum) :
    HasDerivAt (fun t : ℝ => generalClassicalSolution m hm φ₀ π₀ t x) (π₀ x) 0 := by
  sorry

theorem generalClassicalSolution_kleinGordon (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    deriv (deriv (fun s : ℝ => generalClassicalSolution m hm φ₀ π₀ s x)) t -
      Δ (fun y : PauliJordan.Momentum => generalClassicalSolution m hm φ₀ π₀ t y) x +
      (2 * Real.pi * m) ^ 2 * generalClassicalSolution m hm φ₀ π₀ t x = 0 := by
  sorry

theorem classicalWave_eq_generalClassicalSolution (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWave m hm f (spacetimePoint t x) =
      generalClassicalSolution m hm
        (classicalWaveSlice m hm f 0) (classicalWaveTimeDerivSlice m hm f 0) t x := by
  sorry

theorem generalClassicalSolution_zero_initialField (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    generalClassicalSolution m hm 0 ((2 * Real.pi) • h) t x =
      PauliJordan.classicalSolution m hm h t x := by
  sorry

theorem pauliJordanWave_localEnergy_eq_scalarStressEnergy (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    CurvedFieldConservation.scalarStressEnergy
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (pauliJordanWave m hm h) (classicalMassPotential m) (spacetimePoint t x) 0 0 =
      PauliJordan.localEnergy m hm h (t, x) := by
  sorry

theorem pauliJordanWave_localFlux_eq_neg_scalarStressEnergy (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) (i : Fin 3) :
    CurvedFieldConservation.scalarStressEnergy
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (pauliJordanWave m hm h) (classicalMassPotential m) (spacetimePoint t x) 0 i.succ =
      -PauliJordan.localFlux m hm h (t, x) i := by
  sorry

end SchwartzSlicesAndCauchyData

section StressEnergyTensor

private theorem minkowskiMat_isMetricOn :
    CoordinateCurvature.IsMetricOn
      (fun _ : MinkowskiSpace => CurvedNullToTensor.minkowskiMat (d := 4)) Set.univ where
  isOpen := isOpen_univ
  smooth _ _ := contDiffOn_const
  symm _ _ := by
    ext a b
    simp only [Matrix.transpose_apply, CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
      CurvedNullToTensor.minkowskiDiag]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  det_ne_zero _ _ := by
    have h := congrArg Matrix.det (CurvedNullToTensor.minkowskiMat_mul_self (d := 4))
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h

private theorem contDiff_classicalMassPotential (m : ℝ) :
    ContDiff ℝ ∞ (classicalMassPotential m) := by
  unfold classicalMassPotential
  exact (contDiff_const.mul (contDiff_id.pow 2)).div_const 2

theorem classicalWaveStressEnergy_symm (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    (classicalWaveStressEnergy m hm f x)ᵀ = classicalWaveStressEnergy m hm f x :=
  CurvedFieldConservation.scalarStressEnergy_symm minkowskiMat_isMetricOn
    (classicalWave m hm f) (classicalMassPotential m) (Set.mem_univ x)

theorem classicalWaveStressEnergy_smooth (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    CoordinateCurvature.Smooth Set.univ (classicalWaveStressEnergy m hm f) :=
  CurvedFieldConservation.scalarStressEnergy_smooth minkowskiMat_isMetricOn
    (contDiff_classicalWave m hm f).contDiffOn (contDiff_classicalMassPotential m)

theorem classicalWaveStressEnergy_conserved (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) (e : Fin 4) :
    CoordinateCurvature.divergence (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
      (classicalWaveStressEnergy m hm f) e x = 0 :=
  CurvedFieldConservation.scalarStressEnergy_conserved_on_shell minkowskiMat_isMetricOn
    (contDiff_classicalWave m hm f).contDiffOn (contDiff_classicalMassPotential m)
    (fun y _ => classicalWave_covariantDalembertian m hm f y) x (Set.mem_univ x) e

theorem classicalWaveStressEnergy_zero_zero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWaveStressEnergy m hm f x 0 0 =
      (CoordinateCurvature.pd 0 (classicalWave m hm f) x ^ 2 +
        (∑ i : Fin 3, CoordinateCurvature.pd i.succ (classicalWave m hm f) x ^ 2) +
        (2 * Real.pi * m) ^ 2 * classicalWave m hm f x ^ 2) / 2 := by
  unfold classicalWaveStressEnergy CurvedFieldConservation.scalarStressEnergy
    CurvedFieldConservation.scalarKinetic classicalMassPotential
  simp only [Matrix.of_apply]
  rw [minkowskiMat_inv_four, Fin.sum_univ_four, Fin.sum_univ_three]
  have hs0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have hs1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [hs0, hs1, hs2]
  simp only [Fin.sum_univ_four, CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
    CurvedNullToTensor.minkowskiDiag, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, add_zero,
    zero_add, one_mul, neg_one_mul]
  ring

theorem classicalWaveStressEnergy_zero_succ (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) (i : Fin 3) :
    classicalWaveStressEnergy m hm f x 0 i.succ =
      CoordinateCurvature.pd 0 (classicalWave m hm f) x *
        CoordinateCurvature.pd i.succ (classicalWave m hm f) x := by
  unfold classicalWaveStressEnergy CurvedFieldConservation.scalarStressEnergy
  have hne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp only [Matrix.of_apply, CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag,
    hne, ↓reduceIte, zero_mul, sub_zero]

theorem classicalWaveStressEnergy_zero_zero_nonneg (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    0 ≤ classicalWaveStressEnergy m hm f x 0 0 := by
  rw [classicalWaveStressEnergy_zero_zero]
  have hsum : 0 ≤ ∑ i : Fin 3, CoordinateCurvature.pd i.succ (classicalWave m hm f) x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

theorem abs_classicalWaveStressEnergy_zero_succ_le (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) (i : Fin 3) :
    |classicalWaveStressEnergy m hm f x 0 i.succ| ≤
      classicalWaveStressEnergy m hm f x 0 0 := by
  rw [classicalWaveStressEnergy_zero_zero, classicalWaveStressEnergy_zero_succ, abs_le]
  have hmass : 0 ≤ (2 * Real.pi * m) ^ 2 * classicalWave m hm f x ^ 2 := by positivity
  have hle : CoordinateCurvature.pd i.succ (classicalWave m hm f) x ^ 2 ≤
      ∑ j : Fin 3, CoordinateCurvature.pd j.succ (classicalWave m hm f) x ^ 2 :=
    Finset.single_le_sum
      (f := fun j : Fin 3 => CoordinateCurvature.pd j.succ (classicalWave m hm f) x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  constructor <;>
    nlinarith [sq_nonneg (CoordinateCurvature.pd 0 (classicalWave m hm f) x -
        CoordinateCurvature.pd i.succ (classicalWave m hm f) x),
      sq_nonneg (CoordinateCurvature.pd 0 (classicalWave m hm f) x +
        CoordinateCurvature.pd i.succ (classicalWave m hm f) x)]

theorem classicalWaveStressEnergy_null_contraction (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x k : MinkowskiSpace)
    (hk : k ⬝ᵥ (CurvedNullToTensor.minkowskiMat (d := 4) *ᵥ k) = 0) :
    k ⬝ᵥ (classicalWaveStressEnergy m hm f x *ᵥ k) =
      (∑ a : Fin 4, k a * CoordinateCurvature.pd a (classicalWave m hm f) x) ^ 2 := by
  let K : ℝ := CurvedFieldConservation.scalarKinetic
      (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (classicalWave m hm f) x +
    classicalMassPotential m (classicalWave m hm f x)
  have h1 : k ⬝ᵥ (classicalWaveStressEnergy m hm f x *ᵥ k) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        k a * (CoordinateCurvature.pd a (classicalWave m hm f) x *
            CoordinateCurvature.pd b (classicalWave m hm f) x -
          CurvedNullToTensor.minkowskiMat (d := 4) a b * K) * k b := by
    simp only [dotProduct, Matrix.mulVec, classicalWaveStressEnergy,
      CurvedFieldConservation.scalarStressEnergy, Matrix.of_apply, Finset.mul_sum, K]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2 : ∑ a : Fin 4, ∑ b : Fin 4,
      k a * (CurvedNullToTensor.minkowskiMat (d := 4) a b * K) * k b =
      (k ⬝ᵥ (CurvedNullToTensor.minkowskiMat (d := 4) *ᵥ k)) * K := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h3 : (∑ a : Fin 4, k a * CoordinateCurvature.pd a (classicalWave m hm f) x) ^ 2 =
      ∑ a : Fin 4, ∑ b : Fin 4,
        k a * (CoordinateCurvature.pd a (classicalWave m hm f) x *
          CoordinateCurvature.pd b (classicalWave m hm f) x) * k b := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, h3]
  have hsub :
      (∑ a : Fin 4, ∑ b : Fin 4,
        k a * (CoordinateCurvature.pd a (classicalWave m hm f) x *
            CoordinateCurvature.pd b (classicalWave m hm f) x -
          CurvedNullToTensor.minkowskiMat (d := 4) a b * K) * k b) =
      (∑ a : Fin 4, ∑ b : Fin 4,
        k a * (CoordinateCurvature.pd a (classicalWave m hm f) x *
          CoordinateCurvature.pd b (classicalWave m hm f) x) * k b) -
      (∑ a : Fin 4, ∑ b : Fin 4,
        k a * (CurvedNullToTensor.minkowskiMat (d := 4) a b * K) * k b) := by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, h2, hk, zero_mul, sub_zero]

theorem classicalWaveStressEnergySlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (a b : Fin 4) (x : PauliJordan.Momentum) :
    classicalWaveStressEnergySlice m hm f t a b x =
      classicalWaveStressEnergy m hm f (spacetimePoint t x) a b := by
  unfold classicalWaveStressEnergySlice classicalWaveStressEnergy
    CurvedFieldConservation.scalarStressEnergy CurvedFieldConservation.scalarKinetic
    classicalMassPotential
  simp only [sub_apply, smul_apply, add_apply,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
    sum_apply, classicalWaveDerivSlice_apply, classicalWaveSlice_apply,
    Matrix.of_apply, minkowskiMat_inv_four]
  have hkin :
      (∑ c : Fin 4, ∑ d : Fin 4,
        CurvedNullToTensor.minkowskiMat (d := 4) c d *
          (CoordinateCurvature.pd c (classicalWave m hm f) (spacetimePoint t x) *
            CoordinateCurvature.pd d (classicalWave m hm f) (spacetimePoint t x))) =
      ∑ c : Fin 4, CurvedNullToTensor.minkowskiMat (d := 4) c c *
        (CoordinateCurvature.pd c (classicalWave m hm f) (spacetimePoint t x) *
          CoordinateCurvature.pd c (classicalWave m hm f) (spacetimePoint t x)) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · intro d _ hdc
      simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag, Ne.symm hdc]
    · simp
  rw [hkin]
  ring

private theorem minkowskiMat_eq_minkowskiMetric :
    CurvedNullToTensor.minkowskiMat (d := 4) = minkowskiMetric := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag, minkowskiMetric]

private theorem pd_classicalWave_poincareActTestFn_inv (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (a : Fin 4) (x : MinkowskiSpace) :
    CoordinateCurvature.pd a (classicalWave m hm (poincareActTestFn g⁻¹ f)) x =
      ∑ c : Fin 4, (sl2c_to_lorentz g.2).val c a *
        CoordinateCurvature.pd c (classicalWave m hm f)
          ((sl2c_to_lorentz g.2).val.mulVec x + g.1) := by
  let Λ : Matrix (Fin 4) (Fin 4) ℝ := (sl2c_to_lorentz g.2).val
  let L : MinkowskiSpace →L[ℝ] MinkowskiSpace := Λ.mulVecLin.toContinuousLinearMap
  have hfun : classicalWave m hm (poincareActTestFn g⁻¹ f) =
      fun y : MinkowskiSpace => classicalWave m hm f (L y + g.1) := by
    funext y
    exact classicalWave_poincareActTestFn_inv m hm g f y
  have hφ_diff : HasFDerivAt (classicalWave m hm f)
      (fderiv ℝ (classicalWave m hm f) (L x + g.1)) (L x + g.1) :=
    ((contDiff_classicalWave m hm f).differentiable (by simp) (L x + g.1)).hasFDerivAt
  have haff : HasFDerivAt (fun y : MinkowskiSpace => L y + g.1) L x :=
    L.hasFDerivAt.add_const g.1
  have hcomp := hφ_diff.comp x haff
  rw [hfun, CoordinateCurvature.pd]
  change (fderiv ℝ (classicalWave m hm f ∘ fun y : MinkowskiSpace => L y + g.1) x)
      (Pi.single a (1 : ℝ)) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hvec : L (Pi.single a (1 : ℝ)) = ∑ c : Fin 4, Λ c a • Pi.single c (1 : ℝ) := by
    ext i
    simp [L, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private theorem quad_matrix_congr (Λ η : Matrix (Fin 4) (Fin 4) ℝ)
    (hη : Λ * η * Λ.transpose = η) (u : Fin 4 → ℝ) :
    (∑ c : Fin 4, ∑ d : Fin 4,
      η c d * ((∑ r : Fin 4, Λ r c * u r) * (∑ s : Fin 4, Λ s d * u s))) =
    ∑ r : Fin 4, ∑ s : Fin 4, η r s * (u r * u s) := by
  have h1 : ∀ c d : Fin 4,
      η c d * ((∑ r : Fin 4, Λ r c * u r) * (∑ s : Fin 4, Λ s d * u s)) =
      ∑ r : Fin 4, ∑ s : Fin 4, (Λ r c * η c d * Λ s d) * (u r * u s) := by
    intro c d
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  simp_rw [h1]
  trans (∑ r : Fin 4, ∑ s : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, Λ r c * η c d * Λ s d) * (u r * u s))
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    trans (∑ d : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4, ∑ s : Fin 4,
        (Λ r c * η c d * Λ s d) * (u r * u s))
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    trans (∑ c : Fin 4, ∑ s : Fin 4, ∑ d : Fin 4,
        (Λ r c * η c d * Λ s d) * (u r * u s))
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have h : (Λ * η * Λ.transpose) r s = η r s := by rw [hη]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    rw [h]

theorem classicalWaveStressEnergy_poincareActTestFn_inv (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWaveStressEnergy m hm (poincareActTestFn g⁻¹ f) x =
      (sl2c_to_lorentz g.2).val.transpose *
        classicalWaveStressEnergy m hm f ((sl2c_to_lorentz g.2).val.mulVec x + g.1) *
        (sl2c_to_lorentz g.2).val := by
  let Λ : Matrix (Fin 4) (Fin 4) ℝ := (sl2c_to_lorentz g.2).val
  let y : MinkowskiSpace := Λ.mulVec x + g.1
  have hη1 : Λ.transpose * CurvedNullToTensor.minkowskiMat (d := 4) * Λ =
      CurvedNullToTensor.minkowskiMat (d := 4) := by
    rw [minkowskiMat_eq_minkowskiMetric]
    exact (sl2c_to_lorentz g.2).property.1
  have hη2 : Λ * CurvedNullToTensor.minkowskiMat (d := 4) * Λ.transpose =
      CurvedNullToTensor.minkowskiMat (d := 4) := by
    rw [minkowskiMat_eq_minkowskiMetric]
    exact MassShellLorentz.lorentz_transpose_metric (sl2c_to_lorentz g.2)
  have hkin :
      CurvedFieldConservation.scalarKinetic
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (classicalWave m hm (poincareActTestFn g⁻¹ f)) x =
      CurvedFieldConservation.scalarKinetic
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (classicalWave m hm f) y := by
    unfold CurvedFieldConservation.scalarKinetic
    apply congrArg ((1 / 2 : ℝ) * ·)
    simp_rw [minkowskiMat_inv_four, pd_classicalWave_poincareActTestFn_inv]
    exact quad_matrix_congr Λ (CurvedNullToTensor.minkowskiMat (d := 4)) hη2
      (fun r => CoordinateCurvature.pd r (classicalWave m hm f) y)
  ext a b
  unfold classicalWaveStressEnergy CurvedFieldConservation.scalarStressEnergy
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    pd_classicalWave_poincareActTestFn_inv, hkin, classicalWave_poincareActTestFn_inv]
  let K : ℝ := CurvedFieldConservation.scalarKinetic
      (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (classicalWave m hm f) y +
    classicalMassPotential m (classicalWave m hm f y)
  have hηab : CurvedNullToTensor.minkowskiMat (d := 4) a b =
      ∑ s : Fin 4, ∑ r : Fin 4,
        Λ r a * CurvedNullToTensor.minkowskiMat (d := 4) r s * Λ s b := by
    have h : (Λ.transpose * CurvedNullToTensor.minkowskiMat (d := 4) * Λ) a b =
        CurvedNullToTensor.minkowskiMat (d := 4) a b := by rw [hη1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
    exact h.symm
  change (∑ r : Fin 4, Λ r a * CoordinateCurvature.pd r (classicalWave m hm f) y) *
      (∑ s : Fin 4, Λ s b * CoordinateCurvature.pd s (classicalWave m hm f) y) -
    CurvedNullToTensor.minkowskiMat (d := 4) a b * K =
    ∑ s : Fin 4, (∑ r : Fin 4, Λ r a *
      (CoordinateCurvature.pd r (classicalWave m hm f) y *
        CoordinateCurvature.pd s (classicalWave m hm f) y -
        CurvedNullToTensor.minkowskiMat (d := 4) r s * K)) * Λ s b
  rw [hηab, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem classicalWaveStressEnergy_eq_zero_of_rightRindlerWedge_support
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge)
    (x : PauliJordan.Momentum) (hx : x 0 ≤ 0) :
    classicalWaveStressEnergy m hm f (spacetimePoint 0 x) = 0 := by
  have hopen : IsOpen leftRindlerWedge := by
    have hcont : Continuous (fun z : MinkowskiSpace => |z 0| + z 1) :=
      (continuous_abs.comp (continuous_apply 0)).add (continuous_apply 1)
    have heq : leftRindlerWedge = {z : MinkowskiSpace | |z 0| + z 1 < 0} := by
      ext z
      change |z 0| < -z 1 ↔ |z 0| + z 1 < 0
      constructor <;> intro h <;> linarith
    rw [heq]
    exact isOpen_lt hcont continuous_const
  have hzero_left (z : MinkowskiSpace) (hz : z ∈ leftRindlerWedge) :
      classicalWave m hm f z = 0 := by
    apply classicalWave_eq_zero_of_spacelike
    intro y hy
    have hyW : WithLp.ofLp y ∈ rightRindlerWedge := hfW hy
    have hzL : |z 0| < -z 1 := hz
    have hyR : |y 0| < y 1 := hyW
    have habs : |z 0 - y 0| < y 1 - z 1 := by
      have htri : |z 0 - y 0| ≤ |z 0| + |y 0| := abs_sub (z 0) (y 0)
      linarith
    have hsq : (z 0 - y 0) ^ 2 < (z 1 - y 1) ^ 2 := by
      have h1 : |z 0 - y 0| ^ 2 < (y 1 - z 1) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg (z 0 - y 0)]) habs
      rw [sq_abs] at h1
      linarith
    unfold lorentzInner
    simp only [minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_four,
      ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, add_zero, zero_add, one_mul, neg_one_mul,
      Pi.sub_apply]
    nlinarith [sq_nonneg (z 2 - y 2), sq_nonneg (z 3 - y 3)]
  have hT_left (z : MinkowskiSpace) (hz : z ∈ leftRindlerWedge) :
      classicalWaveStressEnergy m hm f z = 0 := by
    have hev : classicalWave m hm f =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) hzero_left
    have hpd0 (c : Fin 4) : CoordinateCurvature.pd c (classicalWave m hm f) z = 0 := by
      rw [CoordinateCurvature.pd, hev.fderiv_eq]
      simp
    ext a b
    unfold classicalWaveStressEnergy CurvedFieldConservation.scalarStressEnergy
      CurvedFieldConservation.scalarKinetic classicalMassPotential
    simp [hpd0, hzero_left z hz]
  let seq : ℕ → MinkowskiSpace := fun n =>
    spacetimePoint 0 (x - ((1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  have hseq_mem (n : ℕ) : seq n ∈ leftRindlerWedge := by
    change |seq n 0| < -(seq n 1)
    have h0 : seq n 0 = 0 := rfl
    have h1 : seq n 1 = x 0 - 1 / ((n : ℝ) + 1) := by
      change (x - ((1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 = _
      simp
    rw [h0, h1, abs_zero]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 (spacetimePoint 0 x)) := by
    rw [tendsto_pi_nhds]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 0)
      exact tendsto_const_nhds
    · change Filter.Tendsto (fun n : ℕ =>
          x j - (1 / ((n : ℝ) + 1)) * (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) j))
          Filter.atTop (𝓝 (x j))
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (h0.mul_const _)
  ext a b
  have hcont : Continuous (fun z : MinkowskiSpace => classicalWaveStressEnergy m hm f z a b) :=
    ((classicalWaveStressEnergy_smooth m hm f a b).continuousOn).comp_continuous continuous_id
      (fun _ => Set.mem_univ _)
  have ht1 := (hcont.tendsto (spacetimePoint 0 x)).comp hseq_tend
  have ht0 : Filter.Tendsto (fun n : ℕ => classicalWaveStressEnergy m hm f (seq n) a b)
      Filter.atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => classicalWaveStressEnergy m hm f (seq n) a b) = fun _ => 0 := by
      funext n
      rw [hT_left (seq n) (hseq_mem n)]
      rfl
    rw [hfun]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht1 ht0

end StressEnergyTensor

section ModularEnergyIdentity

theorem integrable_boost_classicalWaveStressEnergy (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    Integrable (fun x : PauliJordan.Momentum =>
      x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) := by
  sorry

theorem classicalWave_totalEnergy_eq_massShell (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∫ x : PauliJordan.Momentum,
        classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      Real.pi * ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm f p‖ ^ 2 := by
  sorry

theorem classicalWave_totalEnergy_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      wedgeShiftEnergyFlux m hm ![0, 1, 0, 0] f := by
  sorry

theorem classicalWave_totalMomentum_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 1 =
      wedgeShiftEnergyFlux m hm ![1, 0, 0, 0] f := by
  sorry

theorem wedgeShiftEnergyFlux_eq_stressEnergy_integral (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    wedgeShiftEnergyFlux m hm v f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          (v 1 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 +
            v 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 1) := by
  sorry

theorem classicalWave_ne_zero_iff_restriction_ne_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    (∃ x : MinkowskiSpace, classicalWave m hm f x ≠ 0) ↔
      massShellRestriction m hm f ≠ 0 := by
  sorry

theorem wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeCoherentModularEnergy m hm f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 := by
  sorry

theorem wedgeCoherentModularEnergy_eq_halfspace_of_rightRindlerWedge_support
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge) :
    wedgeCoherentModularEnergy m hm f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum in {x : PauliJordan.Momentum | 0 < x 0},
          x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 := by
  sorry

end ModularEnergyIdentity

section Witnesses

private theorem origin_bump_restriction_ne_zero :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      f 0 = 1 ∧
      massShellRestrictionFn 1 one_pos f 0 ≠ 0 ∧
      massShellRestriction 1 one_pos f ≠ 0 := by
  let b : ContDiffBump (0 : PauliJordan.Position) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let f : SchwartzSpace4 := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hf0 : f 0 = 1 := b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall])
  have hf_nn (x : PauliJordan.Position) : 0 ≤ f x := b.nonneg' x
  have hre_pos : 0 < (massShellRestrictionFn 1 one_pos f 0).re := by
    have hre_eq : (massShellRestrictionFn 1 one_pos f 0).re =
        ∫ x : PauliJordan.Position, Real.cos (2 * Real.pi * x 0) * f x := by
      unfold massShellRestrictionFn
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      have hint : Integrable (fun x : PauliJordan.Position =>
          Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed 1 one_pos 0) : ℝ) * Complex.I) *
            (f x : ℂ)) :=
        (toComplexSchwartz f).integrable.bdd_mul
          (by fun_prop : Continuous fun x : PauliJordan.Position =>
            Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed 1 one_pos 0) : ℝ) *
              Complex.I)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ => by
            simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
      have hcomm := (Complex.reCLM.integral_comp_comm hint).symm
      refine hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      dsimp only
      have hinner : inner ℝ x (massShellEmbed 1 one_pos 0) = x 0 := by
        simp only [PiLp.inner_apply, Fin.sum_univ_four, massShellEmbed, WithLp.equiv_symm_apply,
          WithLp.equiv_apply, onShellEnergy_zero, PiLp.zero_apply, RCLike.inner_apply,
          conj_trivial, zero_mul, add_zero, one_mul]
      rw [hinner]
      change (Complex.exp (((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) * (f x : ℂ)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre_eq]
    have hcont : Continuous (fun x : PauliJordan.Position =>
        Real.cos (2 * Real.pi * x 0) * f x) :=
      (Real.continuous_cos.comp
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul f.continuous
    have hint : Integrable (fun x : PauliJordan.Position =>
        Real.cos (2 * Real.pi * x 0) * f x) :=
      f.integrable.bdd_mul
        (Real.continuous_cos.comp
          (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * x 0))
    have hnn : ∀ x : PauliJordan.Position, 0 ≤ Real.cos (2 * Real.pi * x 0) * f x := by
      intro x
      by_cases hx : f x = 0
      · rw [hx, mul_zero]
      · have hmem : x ∈ Function.support b := hx
        rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hmem
        have hx0 : |x 0| < 1 / 8 := by
          have := (PiLp.norm_apply_le (p := (2 : ENNReal)) x (0 : Fin 4)).trans_lt hmem
          simpa only [Real.norm_eq_abs] using this
        have hcos : 0 ≤ Real.cos (2 * Real.pi * x 0) := by
          apply Real.cos_nonneg_of_mem_Icc
          have hpi : 0 < Real.pi := Real.pi_pos
          have hb := abs_lt.mp hx0
          constructor <;> nlinarith
        exact mul_nonneg hcos (hf_nn x)
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : PauliJordan.Position))
      hcont hint hnn (by simp [hf0])
  have hfn_ne : massShellRestrictionFn 1 one_pos f 0 ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hres_ne : massShellRestriction 1 one_pos f ≠ 0 := by
    intro h0
    have hnorm : ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2
        ∂(massShellMeasure 1 one_pos) = 0 := by
      have hinner := PauliJordan.restriction_inner_eq_integral 1 one_pos f f
      rw [h0, inner_zero_left] at hinner
      have hre := congrArg Complex.re hinner.symm
      have heq : (fun p : PauliJordan.Momentum =>
          starRingEnd ℂ (massShellRestrictionFn 1 one_pos f p) *
            massShellRestrictionFn 1 one_pos f p) =
          fun p => ((‖massShellRestrictionFn 1 one_pos f p‖ ^ 2 : ℝ) : ℂ) := by
        funext p
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [heq, integral_complex_ofReal, Complex.ofReal_re, Complex.zero_re] at hre
      exact hre
    have hpos : 0 < ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2
        ∂(massShellMeasure 1 one_pos) := by
      have hint : Integrable (fun p : PauliJordan.Momentum =>
          ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2) (massShellMeasure 1 one_pos) := by
        have h := Complex.reCLM.integrable_comp
          (PauliJordan.restriction_product_integrable 1 one_pos f f)
        refine h.congr (Filter.Eventually.of_forall fun p => ?_)
        change (starRingEnd ℂ (massShellRestrictionFn 1 one_pos f p) *
          massShellRestrictionFn 1 one_pos f p).re = _
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : PauliJordan.Momentum))
        ((massShellRestrictionFn_continuous 1 one_pos f).norm.pow 2) hint
        (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfn_ne))
    linarith
  exact ⟨f, b.hasCompactSupport, hf0, hfn_ne, hres_ne⟩

theorem classicalWave_rightWedge_nonzero_witness :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      Function.support (f : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge ∧
      0 < wedgeCoherentModularEnergy 1 one_pos f ∧
      wedgeCoherentModularEnergy 1 one_pos f =
        2 * Real.pi *
          ∫ x : PauliJordan.Momentum,
            x 0 * classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 ∧
      (∀ x : MinkowskiSpace, ∀ e : Fin 4,
        CoordinateCurvature.divergence (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
          (classicalWaveStressEnergy 1 one_pos f) e x = 0) := by
  obtain ⟨f₀, hsf, -, -, hres_ne⟩ := origin_bump_restriction_ne_zero
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max Rf 0 + 2
  let shift : MinkowskiSpace := ![0, 3 * R, 0, 0]
  let gShift : PoincareCover := (shift, (1 : SL2C))
  let f : SchwartzSpace4 := poincareActTestFn gShift f₀
  have hcomp : HasCompactSupport (f : PauliJordan.Position → ℝ) := by
    have hfun : (f : PauliJordan.Position → ℝ) =
        fun x => f₀ (x - WithLp.toLp 2 shift) := by
      funext x
      exact poincareActTestFn_translation_apply shift f₀ x
    rw [hfun]
    exact hsf.comp_homeomorph (Homeomorph.subRight (WithLp.toLp 2 shift))
  have hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    rw [Function.mem_support] at hx
    change poincareActTestFn (shift, (1 : SL2C)) f₀ x ≠ 0 at hx
    rw [poincareActTestFn_translation_apply] at hx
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
    change |x 0| < x 1
    have hR2 : 2 ≤ R := by dsimp [R]; linarith [le_max_right Rf 0]
    linarith [(abs_le.mp h1).1]
  have hfne : massShellRestriction 1 one_pos f ≠ 0 := by
    dsimp only [f]
    rw [← FockAntiunitary.poincareOneParticle_restriction 1 one_pos gShift f₀]
    intro h0
    apply hres_ne
    apply (FockAntiunitary.poincareOneParticle 1 one_pos gShift).injective
    simpa only [map_zero] using h0
  obtain ⟨_, hnn, hval, -, hzero, _⟩ := wedge_coherent_arakiRelativeEntropy 1 one_pos f hfW
  have hpos_K : 0 < wedgeCoherentModularEnergy 1 one_pos f := by
    by_contra hle
    push Not at hle
    have h0 : wedgeCoherentModularEnergy 1 one_pos f = 0 := le_antisymm hle hnn
    rw [h0, ENNReal.ofReal_zero] at hval
    exact hfne (hzero.mp hval)
  exact ⟨f, hcomp, hfW, hpos_K,
    wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral 1 one_pos f,
    fun x e => classicalWaveStressEnergy_conserved 1 one_pos f x e⟩

theorem classicalWave_edgeCutting_witness :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      f 0 ≠ 0 ∧
      ¬ (Function.support (f : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support (f : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      (∃ x : PauliJordan.Momentum,
        0 < classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0) ∧
      wedgeCoherentModularEnergy 1 one_pos f =
        2 * Real.pi *
          ∫ x : PauliJordan.Momentum,
            x 0 * classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 := by
  obtain ⟨f, hcomp, hf0, hfn_ne, -⟩ := origin_bump_restriction_ne_zero
  have hf0_ne : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  have hnotR : ¬ (Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge) := by
    intro hsub
    have h0 : WithLp.ofLp (0 : PauliJordan.Position) ∈ rightRindlerWedge := hsub hf0_ne
    change |(0 : ℝ)| < 0 at h0
    simp at h0
  have hnotL : ¬ (Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' leftRindlerWedge) := by
    intro hsub
    have h0 : WithLp.ofLp (0 : PauliJordan.Position) ∈ leftRindlerWedge := hsub hf0_ne
    change |(0 : ℝ)| < -0 at h0
    simp at h0
  have hE_pos : 0 < ∫ x : PauliJordan.Momentum,
      classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 := by
    rw [classicalWave_totalEnergy_eq_massShell]
    apply mul_pos Real.pi_pos
    have hint : Integrable (fun p : PauliJordan.Momentum =>
        ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2) := by
      have h := (massShellRestrictionSchwartz 1 one_pos f).memLp 2 (by norm_num) volume
      have h2 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
      refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [massShellRestrictionSchwartz_eq]
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : PauliJordan.Momentum))
      ((massShellRestrictionFn_continuous 1 one_pos f).norm.pow 2) hint
      (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfn_ne))
  have hex_pos : ∃ x : PauliJordan.Momentum,
      0 < classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ x : PauliJordan.Momentum,
        classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      exact le_antisymm (hall x) (classicalWaveStressEnergy_zero_zero_nonneg 1 one_pos f _)
    linarith
  exact ⟨f, hcomp, hf0_ne, hnotR, hnotL, hex_pos,
    wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral 1 one_pos f⟩

theorem generalClassicalSolution_nonzero_initialField_witness :
    ∃ φ₀ : PauliJordan.SpatialSchwartz,
      HasCompactSupport (φ₀ : PauliJordan.Momentum → ℝ) ∧
      generalClassicalSolution 1 one_pos φ₀ 0 0 0 = 1 ∧
      deriv (fun t : ℝ => generalClassicalSolution 1 one_pos φ₀ 0 t 0) 0 = 0 := by
  let b : ContDiffBump (0 : PauliJordan.Momentum) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ₀ : PauliJordan.SpatialSchwartz := b.hasCompactSupport.toSchwartzMap b.contDiff
  have h0 : φ₀ 0 = 1 := b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall])
  refine ⟨φ₀, b.hasCompactSupport, ?_, ?_⟩
  · rw [generalClassicalSolution_zero, h0]
  · rw [(hasDerivAt_generalClassicalSolution_zero 1 one_pos φ₀ 0 0).deriv]
    rfl

theorem classicalWave_null_contraction_witness :
    ∃ f : SchwartzSpace4, ∃ x : MinkowskiSpace,
      let k : MinkowskiSpace := ![1, 1, 0, 0]
      k ⬝ᵥ (CurvedNullToTensor.minkowskiMat (d := 4) *ᵥ k) = 0 ∧
      0 < k ⬝ᵥ (classicalWaveStressEnergy 1 one_pos f x *ᵥ k) := by
  obtain ⟨f, -, -, hfn_ne, -⟩ := origin_bump_restriction_ne_zero
  let k : MinkowskiSpace := ![1, 1, 0, 0]
  have hk : k ⬝ᵥ (CurvedNullToTensor.minkowskiMat (d := 4) *ᵥ k) = 0 := by
    simp [k, dotProduct, Matrix.mulVec, CurvedNullToTensor.minkowskiMat,
      CurvedNullToTensor.minkowskiDiag, Fin.sum_univ_four]
  let g : SchwartzSpace4 := PauliJordan.coordinateDeriv 0 f + PauliJordan.coordinateDeriv 1 f
  have hg_fn0 : massShellRestrictionFn 1 one_pos g 0 ≠ 0 := by
    have hval : massShellRestrictionFn 1 one_pos g 0 =
        -(2 * (Real.pi : ℂ) * Complex.I) * massShellRestrictionFn 1 one_pos f 0 := by
      dsimp only [g]
      rw [massShellRestrictionFn_add, Pi.add_apply, PauliJordan.restriction_coordinateDeriv,
        PauliJordan.restriction_coordinateDeriv]
      have h0 : massShellEmbed 1 one_pos 0 0 = 1 := by
        simp [massShellEmbed, onShellEnergy_zero]
      have h1 : massShellEmbed 1 one_pos 0 1 = 0 := rfl
      rw [h0, h1]
      push_cast
      ring
    rw [hval]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)) hfn_ne
  have hg_res_ne : massShellRestriction 1 one_pos g ≠ 0 := by
    intro h0
    have hnorm : ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos g p‖ ^ 2
        ∂(massShellMeasure 1 one_pos) = 0 := by
      have hinner := PauliJordan.restriction_inner_eq_integral 1 one_pos g g
      rw [h0, inner_zero_left] at hinner
      have hre := congrArg Complex.re hinner.symm
      have heq : (fun p : PauliJordan.Momentum =>
          starRingEnd ℂ (massShellRestrictionFn 1 one_pos g p) *
            massShellRestrictionFn 1 one_pos g p) =
          fun p => ((‖massShellRestrictionFn 1 one_pos g p‖ ^ 2 : ℝ) : ℂ) := by
        funext p
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [heq, integral_complex_ofReal, Complex.ofReal_re, Complex.zero_re] at hre
      exact hre
    have hpos : 0 < ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos g p‖ ^ 2
        ∂(massShellMeasure 1 one_pos) := by
      have hint : Integrable (fun p : PauliJordan.Momentum =>
          ‖massShellRestrictionFn 1 one_pos g p‖ ^ 2) (massShellMeasure 1 one_pos) := by
        have h := Complex.reCLM.integrable_comp
          (PauliJordan.restriction_product_integrable 1 one_pos g g)
        refine h.congr (Filter.Eventually.of_forall fun p => ?_)
        change (starRingEnd ℂ (massShellRestrictionFn 1 one_pos g p) *
          massShellRestrictionFn 1 one_pos g p).re = _
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : PauliJordan.Momentum))
        ((massShellRestrictionFn_continuous 1 one_pos g).norm.pow 2) hint
        (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg_fn0))
    linarith
  obtain ⟨x, hx⟩ := (classicalWave_ne_zero_iff_restriction_ne_zero 1 one_pos g).mpr hg_res_ne
  refine ⟨f, x, hk, ?_⟩
  rw [classicalWaveStressEnergy_null_contraction 1 one_pos f x k hk]
  have hsum : (∑ a : Fin 4, k a * CoordinateCurvature.pd a (classicalWave 1 one_pos f) x) =
      classicalWave 1 one_pos g x := by
    simp only [k, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero,
      pd_classicalWave, g, classicalWave_add]
  rw [hsum]
  exact sq_pos_of_ne_zero hx

end Witnesses

assert_pure_kernel spacetimePoint
assert_pure_kernel canonicalWaveScale
assert_pure_kernel classicalMassPotential
assert_pure_kernel classicalWaveFourier
assert_pure_kernel classicalWave
assert_pure_kernel classicalWaveStressEnergy
assert_pure_kernel generalClassicalSolution
assert_pure_kernel pauliJordanWave
assert_pure_kernel massShellInverseEnergyMultiplier
assert_pure_kernel classicalWaveSliceZero
assert_pure_kernel classicalWaveTimeDerivSliceZero
assert_pure_kernel classicalWaveSlice
assert_pure_kernel classicalWaveTimeDerivSlice
assert_pure_kernel classicalWaveDerivSlice
assert_pure_kernel classicalWaveStressEnergySlice

end PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
