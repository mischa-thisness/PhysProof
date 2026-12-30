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
    (f g : SchwartzSpace4) (Ψ : ScalarFockSpace m hm)
    (hΨ : BoseFockSpace.hasFiniteParticles Ψ) :
    BoseFockSpace.segalField (canonicalWaveScale • massShellRestriction m hm f)
        (BoseFockSpace.segalField (canonicalWaveScale • massShellRestriction m hm g) Ψ) -
      BoseFockSpace.segalField (canonicalWaveScale • massShellRestriction m hm g)
        (BoseFockSpace.segalField (canonicalWaveScale • massShellRestriction m hm f) Ψ) =
      (Complex.I *
        (((1 / (2 * Real.pi)) *
          PauliJordan.distribution m hm (PauliJordan.correlation f g) : ℝ) : ℂ)) • Ψ := by
  let u : OneParticleSpace m hm := massShellRestriction m hm f
  let v : OneParticleSpace m hm := massShellRestriction m hm g
  change BoseFockSpace.segalField (canonicalWaveScale • u)
      (BoseFockSpace.segalField (canonicalWaveScale • v) Ψ) -
    BoseFockSpace.segalField (canonicalWaveScale • v)
      (BoseFockSpace.segalField (canonicalWaveScale • u) Ψ) = _
  rw [BoseFockSpace.segalField_commutator (canonicalWaveScale • u) (canonicalWaveScale • v) hΨ]
  congr 1
  rw [← Complex.coe_smul canonicalWaveScale u, ← Complex.coe_smul canonicalWaveScale v,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hdiff : inner ℂ u v - inner ℂ v u = (2 : ℂ) * Complex.I * ((inner ℂ u v).im : ℂ) := by
    rw [← inner_conj_symm v u, Complex.sub_conj]
    push_cast
    ring
  have hscale : (canonicalWaveScale : ℂ) ^ 2 = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    exact_mod_cast (by
      rw [canonicalWaveScale, div_pow, one_pow, Real.sq_sqrt (by positivity)] :
        canonicalWaveScale ^ 2 = 1 / (2 * Real.pi))
  rw [PauliJordan.distribution_correlation]
  push_cast at hscale ⊢
  linear_combination (canonicalWaveScale : ℂ) ^ 2 * hdiff +
    Complex.I * (2 * ((inner ℂ u v).im : ℂ)) * hscale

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

private def invTwoOmega (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum) : ℝ :=
  1 / (2 * onShellEnergy m hm p)

private def coordDivOmega (m : ℝ) (hm : 0 < m) (j : Fin 3) (p : PauliJordan.Momentum) : ℝ :=
  p j / onShellEnergy m hm p

private def massDivOmega (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum) : ℝ :=
  m / onShellEnergy m hm p

private theorem massShellInverseEnergy_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (fun p : PauliJordan.Momentum =>
      (invTwoOmega m hm p : ℂ)) := by
  have hreal : Function.HasTemperateGrowth (fun p : PauliJordan.Momentum =>
      invTwoOmega m hm p) := by
    have heq : (fun p : PauliJordan.Momentum => invTwoOmega m hm p) =
        fun p => (1 / (2 * m)) *
          ((fun x : PauliJordan.Momentum => (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) (m⁻¹ • p)) := by
      funext p
      dsimp only [invTwoOmega]
      have hω : onShellEnergy m hm p = m * Real.sqrt (1 + ‖m⁻¹ • p‖ ^ 2) := by
        simp only [onShellEnergy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
        rw [show ‖p‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + (m⁻¹ * ‖p‖) ^ 2) from by
          rw [mul_pow, inv_pow]; field_simp; ring]
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m ^ 2), Real.sqrt_sq hm.le]
      have hsqrt_pos : 0 < Real.sqrt (1 + ‖m⁻¹ • p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [hω, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      field_simp [hm.ne', hsqrt_pos.ne']
    rw [heq]
    have hcomp : Function.HasTemperateGrowth
        ((fun x : PauliJordan.Momentum => (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∘
          (fun p : PauliJordan.Momentum => m⁻¹ • p)) :=
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow PauliJordan.Momentum (-(1 / 2 : ℝ))).comp
        ((m⁻¹ • ContinuousLinearMap.id ℝ PauliJordan.Momentum).hasTemperateGrowth)
    exact (Function.HasTemperateGrowth.const (1 / (2 * m))).mul hcomp
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

private theorem massShellInverseEnergyMultiplier_apply (m : ℝ) (hm : 0 < m)
    (g : SchwartzMap PauliJordan.Momentum ℂ) (p : PauliJordan.Momentum) :
    massShellInverseEnergyMultiplier m hm g p =
      (invTwoOmega m hm p : ℂ) * g p := by
  change (SchwartzMap.smulLeftCLM ℂ (fun q : PauliJordan.Momentum => (invTwoOmega m hm q : ℂ)))
      g p = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (massShellInverseEnergy_hasTemperateGrowth m hm)]
  rfl

private theorem inner_spacetimePoint_massShellEmbed (m : ℝ) (hm : 0 < m)
    (t : ℝ) (x p : PauliJordan.Momentum) :
    inner ℝ (WithLp.toLp 2 (spacetimePoint t x)) (massShellEmbed m hm p) =
      t * onShellEnergy m hm p + inner ℝ x p := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  change onShellEnergy m hm p * t + p 0 * x 0 + p 1 * x 1 + p 2 * x 2 =
    t * onShellEnergy m hm p + (p 0 * x 0 + p 1 * x 1 + p 2 * x 2)
  ring

private theorem spacetimePoint_zero_sub_timeSingle (t : ℝ) (x : PauliJordan.Momentum) :
    spacetimePoint 0 x - (Pi.single (0 : Fin 4) (-t) : MinkowskiSpace) = spacetimePoint t x := by
  ext a
  fin_cases a <;> simp [spacetimePoint]

private theorem poincareActTestFn_timeZero (f : SchwartzSpace4) :
    poincareActTestFn ((Pi.single (0 : Fin 4) (-(0 : ℝ)) : MinkowskiSpace), (1 : SL2C)) f = f := by
  ext x
  rw [poincareActTestFn_timeTranslation_apply]
  simp

private def classicalWaveFconj (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap PauliJordan.Momentum ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
    (massShellRestrictionSchwartz m hm f)

private def classicalWaveFneg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap PauliJordan.Momentum ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := PauliJordan.Momentum)).toContinuousLinearEquiv
    (massShellRestrictionSchwartz m hm f)

private def classicalWavePhi0Hat (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap PauliJordan.Momentum ℂ :=
  (-Complex.I * (canonicalWaveScale : ℂ)) •
    massShellInverseEnergyMultiplier m hm
      (classicalWaveFconj m hm f - classicalWaveFneg m hm f)

private def classicalWavePi0Hat (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap PauliJordan.Momentum ℂ :=
  ((canonicalWaveScale * Real.pi : ℝ) : ℂ) •
    (classicalWaveFconj m hm f + classicalWaveFneg m hm f)

private theorem classicalWaveFconj_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) :
    classicalWaveFconj m hm f p = starRingEnd ℂ (massShellRestrictionFn m hm f p) := by
  change starRingEnd ℂ (massShellRestrictionSchwartz m hm f p) = _
  rw [massShellRestrictionSchwartz_eq]

private theorem classicalWaveFneg_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) :
    classicalWaveFneg m hm f p = massShellRestrictionFn m hm f (-p) := by
  change massShellRestrictionSchwartz m hm f (-p) = _
  rw [massShellRestrictionSchwartz_eq]

private theorem classicalWavePhi0Hat_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) :
    classicalWavePhi0Hat m hm f p =
      (-Complex.I * (canonicalWaveScale : ℂ)) *
        (invTwoOmega m hm p : ℂ) *
        (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
          massShellRestrictionFn m hm f (-p)) := by
  simp only [classicalWavePhi0Hat, smul_apply, smul_eq_mul,
    massShellInverseEnergyMultiplier_apply, sub_apply,
    classicalWaveFconj_apply, classicalWaveFneg_apply, mul_assoc]

private theorem classicalWavePi0Hat_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) :
    classicalWavePi0Hat m hm f p =
      ((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
        (starRingEnd ℂ (massShellRestrictionFn m hm f p) +
          massShellRestrictionFn m hm f (-p)) := by
  simp only [classicalWavePi0Hat, smul_apply, smul_eq_mul,
    add_apply, classicalWaveFconj_apply, classicalWaveFneg_apply]

private theorem classicalWavePhi0Hat_neg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) :
    classicalWavePhi0Hat m hm f (-p) = starRingEnd ℂ (classicalWavePhi0Hat m hm f p) := by
  have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
    simp [onShellEnergy]
  simp only [classicalWavePhi0Hat_apply, invTwoOmega, hω, neg_neg, map_mul, map_sub, map_neg,
    Complex.conj_I, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

private theorem classicalWavePi0Hat_neg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) :
    classicalWavePi0Hat m hm f (-p) = starRingEnd ℂ (classicalWavePi0Hat m hm f p) := by
  simp only [classicalWavePi0Hat_apply, neg_neg, map_mul, map_add, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private theorem fourierInv_eq_ofReal_re_of_hermitian
    (G : SchwartzMap PauliJordan.Momentum ℂ)
    (hG : ∀ p : PauliJordan.Momentum, G (-p) = starRingEnd ℂ (G p))
    (x : PauliJordan.Momentum) :
    ((fourierInv G x).re : ℂ) = fourierInv G x := by
  have hconj : starRingEnd ℂ (fourierInv G x) = fourierInv G x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp_rw [smul_eq_mul]
    rw [← integral_conj]
    calc
      ∫ p : PauliJordan.Momentum,
          starRingEnd ℂ (Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * G p)
        = ∫ p : PauliJordan.Momentum,
            Complex.exp ((2 * Real.pi * inner ℝ (-p) x : ℝ) * Complex.I) * G (-p) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          dsimp only
          simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
            hG p, inner_neg_left]
          congr 2
          push_cast
          ring
      _ = ∫ p : PauliJordan.Momentum,
            Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * G p :=
          integral_neg_eq_self
            (fun p : PauliJordan.Momentum =>
              Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * G p)
            volume
  have him : (fourierInv G x).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · exact him.symm

private theorem ofReal_postcomp_re_fourierInv
    (G : SchwartzMap PauliJordan.Momentum ℂ)
    (hG : ∀ p : PauliJordan.Momentum, G (-p) = starRingEnd ℂ (G p)) :
    SchwartzMap.postcompCLM Complex.ofRealCLM
        (SchwartzMap.postcompCLM Complex.reCLM
          (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) G)) =
      fourierInv G := by
  ext x
  exact fourierInv_eq_ofReal_re_of_hermitian G hG x

private theorem spatialInverseFourier_neg_of_hermitian
    (G : SchwartzMap PauliJordan.Momentum ℂ)
    (hG : ∀ p : PauliJordan.Momentum, G (-p) = starRingEnd ℂ (G p))
    (p : PauliJordan.Momentum) :
    PauliJordan.spatialInverseFourier
        (SchwartzMap.postcompCLM Complex.reCLM
          (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) G)) (-p) =
      G p := by
  change fourierInv
    (SchwartzMap.postcompCLM Complex.ofRealCLM
      (SchwartzMap.postcompCLM Complex.reCLM
        (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) G))) (-p) = G p
  rw [ofReal_postcomp_re_fourierInv G hG]
  have h1 : fourierInv (fourierInv G) (-p) = fourier (fourierInv G) p := by
    simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
      Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    simp only [inner_neg_right]
    congr 2
    push_cast
    ring
  rw [h1]
  exact congrFun (congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq G)) p

private theorem classicalWaveSliceZero_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    classicalWaveSliceZero m hm f =
      SchwartzMap.postcompCLM Complex.reCLM
        (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) (classicalWavePhi0Hat m hm f)) := rfl

private theorem classicalWaveTimeDerivSliceZero_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    classicalWaveTimeDerivSliceZero m hm f =
      SchwartzMap.postcompCLM Complex.reCLM
        (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) (classicalWavePi0Hat m hm f)) := rfl

private theorem classicalWaveSliceZero_apply (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : PauliJordan.Momentum) :
    classicalWaveSliceZero m hm f x = classicalWave m hm f (spacetimePoint 0 x) := by
  have hphi_eq : fourierInv (classicalWavePhi0Hat m hm f) x =
      ((classicalWave m hm f (spacetimePoint 0 x) : ℝ) : ℂ) := by
    have hsplit : classicalWavePhi0Hat m hm f =
        (-Complex.I * (canonicalWaveScale : ℂ)) •
            massShellInverseEnergyMultiplier m hm (classicalWaveFconj m hm f) -
          (-Complex.I * (canonicalWaveScale : ℂ)) •
            massShellInverseEnergyMultiplier m hm (classicalWaveFneg m hm f) := by
      ext p
      simp only [classicalWavePhi0Hat, sub_apply, smul_apply, map_sub, smul_sub]
    have hF1 : fourierInv
        ((-Complex.I * (canonicalWaveScale : ℂ)) •
          massShellInverseEnergyMultiplier m hm (classicalWaveFconj m hm f)) x =
        (-Complex.I * (canonicalWaveScale : ℂ)) *
          classicalWaveFourier m hm f (spacetimePoint 0 x) := by
      rw [FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul]
      refine congrArg (fun z => (-Complex.I * (canonicalWaveScale : ℂ)) * z) ?_
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
        classicalWaveFourier, PauliJordan.integral_massShell_eq_density]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [smul_eq_mul, massShellInverseEnergyMultiplier_apply, invTwoOmega,
        classicalWaveFconj_apply,
        inner_spacetimePoint_massShellEmbed, zero_mul, zero_add, real_inner_comm x p,
        Complex.real_smul]
      ring
    have hF2 : fourierInv
        ((-Complex.I * (canonicalWaveScale : ℂ)) •
          massShellInverseEnergyMultiplier m hm (classicalWaveFneg m hm f)) x =
        (-Complex.I * (canonicalWaveScale : ℂ)) *
          starRingEnd ℂ (classicalWaveFourier m hm f (spacetimePoint 0 x)) := by
      rw [FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul]
      refine congrArg (fun z => (-Complex.I * (canonicalWaveScale : ℂ)) * z) ?_
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
        classicalWaveFourier, PauliJordan.integral_massShell_eq_density, ← integral_conj]
      rw [← integral_neg_eq_self
        (fun p : PauliJordan.Momentum =>
          Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) •
            massShellInverseEnergyMultiplier m hm (classicalWaveFneg m hm f) p)
        volume]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
      rw [smul_eq_mul, massShellInverseEnergyMultiplier_apply, invTwoOmega,
        classicalWaveFneg_apply, hω, neg_neg,
        inner_spacetimePoint_massShellEmbed, zero_mul, zero_add, real_inner_comm p x,
        Complex.real_smul]
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_conj, inner_neg_left]
      have hexp : ((2 * Real.pi * -inner ℝ p x : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * -Complex.I := by push_cast; ring
      rw [hexp]
      ring
    rw [hsplit, FourierTransform.fourierInv_sub, sub_apply, hF1, hF2]
    set Z := classicalWaveFourier m hm f (spacetimePoint 0 x)
    have hZ : Z - starRingEnd ℂ Z = 2 * (Z.im : ℂ) * Complex.I := by
      rw [Complex.sub_conj]
      push_cast
      ring
    calc
      (-Complex.I * (canonicalWaveScale : ℂ)) * Z -
          (-Complex.I * (canonicalWaveScale : ℂ)) * starRingEnd ℂ Z
        = (-Complex.I * (canonicalWaveScale : ℂ)) * (Z - starRingEnd ℂ Z) := by ring
      _ = (-Complex.I * (canonicalWaveScale : ℂ)) * (2 * (Z.im : ℂ) * Complex.I) := by rw [hZ]
      _ = ((canonicalWaveScale * (2 * Z.im) : ℝ) : ℂ) := by
          push_cast
          calc
            (-Complex.I * (canonicalWaveScale : ℂ)) * (2 * (Z.im : ℂ) * Complex.I)
              = -(Complex.I ^ 2) * ((canonicalWaveScale : ℂ) * (2 * (Z.im : ℂ))) := by ring
            _ = (canonicalWaveScale : ℂ) * (2 * (Z.im : ℂ)) := by rw [Complex.I_sq]; ring
  rw [classicalWaveSliceZero_eq]
  change (fourierInv (classicalWavePhi0Hat m hm f) x).re = _
  rw [hphi_eq, Complex.ofReal_re]

private theorem classicalWaveTimeDerivSliceZero_apply (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : PauliJordan.Momentum) :
    classicalWaveTimeDerivSliceZero m hm f x =
      CoordinateCurvature.pd 0 (classicalWave m hm f) (spacetimePoint 0 x) := by
  set W : ℂ :=
    ∫ p : PauliJordan.Momentum,
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm f p)
  have hpi_eq : fourierInv (classicalWavePi0Hat m hm f) x =
      ((canonicalWaveScale * Real.pi * (2 * W.re) : ℝ) : ℂ) := by
    have hsplit : classicalWavePi0Hat m hm f =
        ((canonicalWaveScale * Real.pi : ℝ) : ℂ) • classicalWaveFconj m hm f +
          ((canonicalWaveScale * Real.pi : ℝ) : ℂ) • classicalWaveFneg m hm f := by
      ext p
      simp only [classicalWavePi0Hat, add_apply, smul_apply, smul_add]
    have hF1 : fourierInv (classicalWaveFconj m hm f) x = W := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [smul_eq_mul, classicalWaveFconj_apply]
    have hF2 : fourierInv (classicalWaveFneg m hm f) x = starRingEnd ℂ W := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
      rw [← integral_neg_eq_self
        (fun p : PauliJordan.Momentum =>
          Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) •
            classicalWaveFneg m hm f p)
        volume]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [smul_eq_mul, classicalWaveFneg_apply, neg_neg]
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_conj, inner_neg_left]
      congr 2
      push_cast
      ring
    rw [hsplit, FourierTransform.fourierInv_add, FourierTransform.fourierInv_smul,
      FourierTransform.fourierInv_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, hF1, hF2]
    have hW : W + starRingEnd ℂ W = 2 * (W.re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      ring
    calc
      ((canonicalWaveScale * Real.pi : ℝ) : ℂ) * W +
          ((canonicalWaveScale * Real.pi : ℝ) : ℂ) * starRingEnd ℂ W
        = ((canonicalWaveScale * Real.pi : ℝ) : ℂ) * (W + starRingEnd ℂ W) := by ring
      _ = ((canonicalWaveScale * Real.pi : ℝ) : ℂ) * (2 * (W.re : ℂ)) := by rw [hW]
      _ = ((canonicalWaveScale * Real.pi * (2 * W.re) : ℝ) : ℂ) := by push_cast; ring
  have hZ' : classicalWaveFourier m hm (PauliJordan.coordinateDeriv 0 f) (spacetimePoint 0 x) =
      ((Real.pi : ℂ) * Complex.I) * W := by
    rw [classicalWaveFourier, PauliJordan.integral_massShell_eq_density, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [PauliJordan.restriction_coordinateDeriv, inner_spacetimePoint_massShellEmbed,
      zero_mul, zero_add, real_inner_comm x p, Complex.real_smul]
    have h0 : massShellEmbed m hm p 0 = onShellEnergy m hm p := rfl
    rw [h0]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    push_cast
    field_simp [hω]
  rw [pd_classicalWave, classicalWave, hZ', classicalWaveTimeDerivSliceZero_eq]
  change (fourierInv (classicalWavePi0Hat m hm f) x).re = _
  rw [hpi_eq, Complex.ofReal_re]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one]
  ring

theorem classicalWaveSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWaveSlice m hm f t x = classicalWave m hm f (spacetimePoint t x) := by
  rw [classicalWaveSlice, classicalWaveSliceZero_apply, classicalWave_translate,
    spacetimePoint_zero_sub_timeSingle]

theorem classicalWaveTimeDerivSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWaveTimeDerivSlice m hm f t x =
      CoordinateCurvature.pd 0 (classicalWave m hm f) (spacetimePoint t x) := by
  rw [classicalWaveTimeDerivSlice, classicalWaveTimeDerivSliceZero_apply]
  let v : MinkowskiSpace := Pi.single (0 : Fin 4) (-t)
  have hfun : classicalWave m hm (poincareActTestFn (v, (1 : SL2C)) f) =
      fun y : MinkowskiSpace => classicalWave m hm f (y - v) := by
    funext y
    exact classicalWave_translate m hm v f y
  rw [CoordinateCurvature.pd, CoordinateCurvature.pd, hfun]
  have hsub : HasFDerivAt (fun y : MinkowskiSpace => y - v)
      (ContinuousLinearMap.id ℝ MinkowskiSpace) (spacetimePoint 0 x) := by
    simpa only [sub_zero, id_eq] using
      (hasFDerivAt_id (spacetimePoint 0 x)).fun_sub (hasFDerivAt_const v (spacetimePoint 0 x))
  have hd : HasFDerivAt (classicalWave m hm f ∘ fun y : MinkowskiSpace => y - v)
      ((fderiv ℝ (classicalWave m hm f) (spacetimePoint 0 x - v)).comp
        (ContinuousLinearMap.id ℝ MinkowskiSpace)) (spacetimePoint 0 x) :=
    ((contDiff_classicalWave m hm f).differentiable (by simp)
      (spacetimePoint 0 x - v)).hasFDerivAt.comp (spacetimePoint 0 x) hsub
  change (fderiv ℝ (classicalWave m hm f ∘ fun y : MinkowskiSpace => y - v) (spacetimePoint 0 x))
    (Pi.single 0 1) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [spacetimePoint_zero_sub_timeSingle]

theorem classicalWaveDerivSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (a : Fin 4) (x : PauliJordan.Momentum) :
    classicalWaveDerivSlice m hm f t a x =
      CoordinateCurvature.pd a (classicalWave m hm f) (spacetimePoint t x) := by
  refine Fin.cases ?_ ?_ a
  · exact classicalWaveTimeDerivSlice_apply m hm f t x
  · intro i
    change PauliJordan.spatialCoordinateDeriv i (classicalWaveSlice m hm f t) x =
      CoordinateCurvature.pd i.succ (classicalWave m hm f) (spacetimePoint t x)
    rw [PauliJordan.spatialCoordinateDeriv, LineDeriv.lineDerivOpCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, CoordinateCurvature.pd]
    have hfun : (classicalWaveSlice m hm f t : PauliJordan.Momentum → ℝ) =
        fun y : PauliJordan.Momentum => classicalWave m hm f (spacetimePoint t y) := by
      funext y
      exact classicalWaveSlice_apply m hm f t y
    rw [hfun]
    let L : PauliJordan.Momentum →L[ℝ] MinkowskiSpace :=
      { toFun := fun y => Fin.cons 0 (WithLp.ofLp y)
        map_add' := fun y z => by ext b; refine Fin.cases (by simp) (fun j => rfl) b
        map_smul' := fun r y => by ext b; refine Fin.cases (by simp) (fun j => rfl) b
        cont := by
          apply continuous_pi
          intro b
          refine Fin.cases continuous_const (fun j => ?_) b
          exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j }
    have hsp : (fun y : PauliJordan.Momentum => spacetimePoint t y) =
        fun y => spacetimePoint t 0 + L y := by
      funext y
      ext b
      refine Fin.cases (by simp [spacetimePoint, L]) (fun j => by simp [spacetimePoint, L]) b
    have hdiff : HasFDerivAt (fun y : PauliJordan.Momentum => spacetimePoint t y) L x := by
      rw [hsp]
      simpa only [zero_add] using (hasFDerivAt_const (spacetimePoint t 0) x).fun_add L.hasFDerivAt
    have hd : HasFDerivAt
        (fun y : PauliJordan.Momentum => classicalWave m hm f (spacetimePoint t y))
        ((fderiv ℝ (classicalWave m hm f) (spacetimePoint t x)).comp L) x :=
      ((contDiff_classicalWave m hm f).differentiable (by simp)
        (spacetimePoint t x)).hasFDerivAt.comp x hdiff
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    ext b
    refine Fin.cases (by simp [L]) (fun j => ?_) b
    simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Fin.cons_succ, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply, Fin.succ_inj]

private def classicalWaveSliceZeroCLM (m : ℝ) (hm : 0 < m) :
    SchwartzSpace4 →L[ℝ] PauliJordan.SpatialSchwartz :=
  let Cconj : SchwartzMap PauliJordan.Momentum ℂ →L[ℝ] SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
  let Cneg : SchwartzMap PauliJordan.Momentum ℂ →L[ℝ] SchwartzMap PauliJordan.Momentum ℂ :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ
        (E := PauliJordan.Momentum)).toContinuousLinearEquiv).restrictScalars ℝ
  let M : SchwartzMap PauliJordan.Momentum ℂ →L[ℝ] SchwartzMap PauliJordan.Momentum ℂ :=
    ((-Complex.I * (canonicalWaveScale : ℂ)) •
      massShellInverseEnergyMultiplier m hm).restrictScalars ℝ
  let FInv : SchwartzMap PauliJordan.Momentum ℂ →L[ℝ] SchwartzMap PauliJordan.Momentum ℂ :=
    (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ)).restrictScalars ℝ
  (SchwartzMap.postcompCLM Complex.reCLM).comp
    (FInv.comp (M.comp ((Cconj - Cneg).comp (PauliJordan.restrictionCLM m hm))))

private theorem classicalWaveSliceZeroCLM_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    classicalWaveSliceZeroCLM m hm f = classicalWaveSliceZero m hm f := rfl

private theorem seminorm_compSubConst_le (f : SchwartzSpace4) (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (j n : ℕ) (v : PauliJordan.Position) (hv : ‖v‖ ≤ R₀) :
    SchwartzMap.seminorm ℝ j n (SchwartzMap.compSubConstCLM ℝ v f) ≤
      (2 : ℝ) ^ j * (SchwartzMap.seminorm ℝ j n f + R₀ ^ j * SchwartzMap.seminorm ℝ 0 n f) := by
  have hnonneg : 0 ≤ (2 : ℝ) ^ j *
      (SchwartzMap.seminorm ℝ j n f + R₀ ^ j * SchwartzMap.seminorm ℝ 0 n f) := by
    positivity
  apply SchwartzMap.seminorm_le_bound ℝ j n _ hnonneg
  intro y
  have hderiv :
      iteratedFDeriv ℝ n (SchwartzMap.compSubConstCLM ℝ v f : PauliJordan.Position → ℝ) y =
        iteratedFDeriv ℝ n (f : PauliJordan.Position → ℝ) (y - v) :=
    iteratedFDeriv_comp_sub n v y
  rw [hderiv]
  have hy : ‖y‖ ≤ ‖y - v‖ + R₀ := by
    calc ‖y‖ = ‖(y - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖y - v‖ + R₀ := by linarith
  have hpow : ‖y‖ ^ j ≤ (2 : ℝ) ^ j * (‖y - v‖ ^ j + R₀ ^ j) := by
    have hmax : ‖y - v‖ + R₀ ≤ 2 * max ‖y - v‖ R₀ := by
      linarith [le_max_left ‖y - v‖ R₀, le_max_right ‖y - v‖ R₀]
    have hmp : (max ‖y - v‖ R₀) ^ j ≤ ‖y - v‖ ^ j + R₀ ^ j := by
      rcases le_total ‖y - v‖ R₀ with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (y - v)) j]
      · rw [max_eq_left h]; linarith [pow_nonneg hR₀ j]
    calc ‖y‖ ^ j ≤ (‖y - v‖ + R₀) ^ j := pow_le_pow_left₀ (norm_nonneg y) hy j
      _ ≤ (2 * max ‖y - v‖ R₀) ^ j := pow_le_pow_left₀ (by positivity) hmax j
      _ = (2 : ℝ) ^ j * (max ‖y - v‖ R₀) ^ j := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ j * (‖y - v‖ ^ j + R₀ ^ j) :=
          mul_le_mul_of_nonneg_left hmp (by positivity)
  have h1 := SchwartzMap.le_seminorm ℝ j n f (y - v)
  have h0 := SchwartzMap.le_seminorm ℝ 0 n f (y - v)
  simp only [pow_zero, one_mul] at h0
  calc ‖y‖ ^ j * ‖iteratedFDeriv ℝ n (f : PauliJordan.Position → ℝ) (y - v)‖
      ≤ ((2 : ℝ) ^ j * (‖y - v‖ ^ j + R₀ ^ j)) *
          ‖iteratedFDeriv ℝ n (f : PauliJordan.Position → ℝ) (y - v)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ j * (‖y - v‖ ^ j * ‖iteratedFDeriv ℝ n (f : PauliJordan.Position → ℝ) (y - v)‖ +
          R₀ ^ j * ‖iteratedFDeriv ℝ n (f : PauliJordan.Position → ℝ) (y - v)‖) := by ring
    _ ≤ (2 : ℝ) ^ j * (SchwartzMap.seminorm ℝ j n f + R₀ ^ j * SchwartzMap.seminorm ℝ 0 n f) := by
        gcongr

private theorem classicalWaveSlice_seminorm_uniform_bound (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (R : ℝ) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ R →
      SchwartzMap.seminorm ℝ j 0 (classicalWaveSlice m hm f t) ≤ B := by
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  let q : Seminorm ℝ SchwartzSpace4 :=
    (SchwartzMap.seminorm ℝ j 0).comp (classicalWaveSliceZeroCLM m hm).toLinearMap
  have hq : Continuous q :=
    ((schwartz_withSeminorms ℝ PauliJordan.Momentum ℝ).continuous_seminorm (j, 0)).comp
      (classicalWaveSliceZeroCLM m hm).continuous
  obtain ⟨s, C, -, hC⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ PauliJordan.Position ℝ) q hq
  let term : ℕ × ℕ → ℝ := fun p =>
    (2 : ℝ) ^ p.1 * (SchwartzMap.seminorm ℝ p.1 p.2 f + R₀ ^ p.1 * SchwartzMap.seminorm ℝ 0 p.2 f)
  let M : ℝ := ∑ p ∈ s, term p
  have hterm_nonneg (p : ℕ × ℕ) : 0 ≤ term p := by positivity
  have hM : 0 ≤ M := Finset.sum_nonneg fun p _ => hterm_nonneg p
  refine ⟨(C : ℝ) * M, mul_nonneg C.coe_nonneg hM, fun t ht => ?_⟩
  let v : PauliJordan.Position := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Pi.single (0 : Fin 4) (-t))
  have hshift : poincareActTestFn ((Pi.single (0 : Fin 4) (-t) : MinkowskiSpace), (1 : SL2C)) f =
      SchwartzMap.compSubConstCLM ℝ v f := by
    ext y
    rw [poincareActTestFn_timeTranslation_apply, SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg]
  have hv : ‖v‖ ≤ R₀ := by
    have hvn : ‖v‖ = |t| := by
      have hsq : ‖v‖ ^ 2 = |t| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [v]
      nlinarith [norm_nonneg v, abs_nonneg t]
    rw [hvn]
    exact ht.trans (le_max_left R 0)
  have hsup : s.sup (schwartzSeminormFamily ℝ PauliJordan.Position ℝ)
      (SchwartzMap.compSubConstCLM ℝ v f) ≤ M := by
    apply Seminorm.finset_sup_apply_le hM
    intro p hp
    exact (seminorm_compSubConst_le f R₀ hR₀ p.1 p.2 v hv).trans
      (Finset.single_le_sum (fun i _ => hterm_nonneg i) hp)
  have hb := hC (SchwartzMap.compSubConstCLM ℝ v f)
  change SchwartzMap.seminorm ℝ j 0
      (classicalWaveSliceZeroCLM m hm (SchwartzMap.compSubConstCLM ℝ v f)) ≤
    (C : ℝ) * s.sup (schwartzSeminormFamily ℝ PauliJordan.Position ℝ)
      (SchwartzMap.compSubConstCLM ℝ v f) at hb
  calc SchwartzMap.seminorm ℝ j 0 (classicalWaveSlice m hm f t)
      = SchwartzMap.seminorm ℝ j 0
          (classicalWaveSliceZeroCLM m hm (SchwartzMap.compSubConstCLM ℝ v f)) := by
        rw [classicalWaveSlice, hshift, classicalWaveSliceZeroCLM_apply]
    _ ≤ (C : ℝ) * s.sup (schwartzSeminormFamily ℝ PauliJordan.Position ℝ)
          (SchwartzMap.compSubConstCLM ℝ v f) := hb
    _ ≤ (C : ℝ) * M := mul_le_mul_of_nonneg_left hsup C.coe_nonneg

theorem classicalWave_locallyUniform_spatialDecay (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (R : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ), |t| ≤ R → ∀ (x : PauliJordan.Momentum),
        (1 + ‖x‖) ^ k * |classicalWave m hm f (spacetimePoint t x)| ≤ C := by
  obtain ⟨B₀, hB₀, h0⟩ := classicalWaveSlice_seminorm_uniform_bound m hm f R 0
  obtain ⟨Bk, hBk, hk⟩ := classicalWaveSlice_seminorm_uniform_bound m hm f R k
  refine ⟨(2 : ℝ) ^ k * (B₀ + Bk), by positivity, fun t ht x => ?_⟩
  rw [← classicalWaveSlice_apply m hm f t x]
  have hx0 : |classicalWaveSlice m hm f t x| ≤ B₀ := by
    have h := SchwartzMap.le_seminorm ℝ 0 0 (classicalWaveSlice m hm f t) x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (h0 t ht)
  have hxk : ‖x‖ ^ k * |classicalWaveSlice m hm f t x| ≤ Bk := by
    have h := SchwartzMap.le_seminorm ℝ k 0 (classicalWaveSlice m hm f t) x
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (hk t ht)
  have h1x : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total 1 ‖x‖ with hle | hle
    · have h1 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
      calc (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = (2 : ℝ) ^ k * ‖x‖ ^ k := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by gcongr; linarith
    · have h1 : 1 + ‖x‖ ≤ 2 := by linarith
      calc (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = (2 : ℝ) ^ k * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by gcongr; linarith [pow_nonneg (norm_nonneg x) k]
  calc (1 + ‖x‖) ^ k * |classicalWaveSlice m hm f t x|
      ≤ ((2 : ℝ) ^ k * (1 + ‖x‖ ^ k)) * |classicalWaveSlice m hm f t x| :=
        mul_le_mul_of_nonneg_right h1x (abs_nonneg _)
    _ = (2 : ℝ) ^ k * (|classicalWaveSlice m hm f t x| +
          ‖x‖ ^ k * |classicalWaveSlice m hm f t x|) := by ring
    _ ≤ (2 : ℝ) ^ k * (B₀ + Bk) := by gcongr

theorem contDiff_generalClassicalSolution (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) :
    ContDiff ℝ ∞
      (fun z : PauliJordan.ClassicalParameter => generalClassicalSolution m hm φ₀ π₀ z.1 z.2) := by
  have hfun : (fun z : PauliJordan.ClassicalParameter =>
      generalClassicalSolution m hm φ₀ π₀ z.1 z.2) =
      fun z => (1 / (2 * Real.pi)) *
        (PauliJordan.fieldJet m hm φ₀ PauliJordan.timeDirection z +
          PauliJordan.energyField m hm π₀ z) := by
    funext ⟨t, x⟩
    simp only [generalClassicalSolution, PauliJordan.energyField,
      (PauliJordan.hasDerivAt_energyField_time m hm φ₀ t x).deriv]
  rw [hfun]
  fun_prop

theorem generalClassicalSolution_zero (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (x : PauliJordan.Momentum) :
    generalClassicalSolution m hm φ₀ π₀ 0 x = φ₀ x := by
  rw [generalClassicalSolution, (PauliJordan.hasDerivAt_classicalSolution_zero m hm φ₀ x).deriv,
    PauliJordan.classicalSolution_zero, add_zero]
  field_simp [Real.pi_ne_zero]

private theorem deriv_classicalSolution_eq_timeVelocity (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm h τ x) t =
      PauliJordan.timeVelocity m hm t (PauliJordan.reflectedTranslation x h) := by
  have hfun : (fun τ : ℝ => PauliJordan.classicalSolution m hm h τ x) =
      fun τ => PauliJordan.timeKernel m hm τ (PauliJordan.reflectedTranslation x h) := by
    funext τ
    exact PauliJordan.classicalSolution_eq_timeKernel m hm h τ x
  rw [hfun]
  exact (PauliJordan.hasDerivAt_timeKernel m hm (PauliJordan.reflectedTranslation x h) t).deriv

theorem hasDerivAt_generalClassicalSolution_zero (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (x : PauliJordan.Momentum) :
    HasDerivAt (fun t : ℝ => generalClassicalSolution m hm φ₀ π₀ t x) (π₀ x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => deriv (fun τ => PauliJordan.classicalSolution m hm φ₀ τ x) t)
      0 0 := by
    have hfun : (fun t : ℝ => deriv (fun τ => PauliJordan.classicalSolution m hm φ₀ τ x) t) =
        fun t => PauliJordan.timeVelocity m hm t (PauliJordan.reflectedTranslation x φ₀) :=
      funext fun t => deriv_classicalSolution_eq_timeVelocity m hm φ₀ t x
    rw [hfun]
    simpa only [PauliJordan.timeKernel_zero, _root_.zero_apply] using
      PauliJordan.hasDerivAt_timeVelocity_spatialGenerator m hm
        (PauliJordan.reflectedTranslation x φ₀) 0
  have h2 := PauliJordan.hasDerivAt_classicalSolution_zero m hm π₀ x
  have hcomb : HasDerivAt (fun t : ℝ => generalClassicalSolution m hm φ₀ π₀ t x)
      ((1 / (2 * Real.pi)) * (0 + 2 * Real.pi * π₀ x)) 0 :=
    (h1.fun_add h2).const_mul (1 / (2 * Real.pi))
  refine hcomb.congr_deriv ?_
  rw [zero_add]
  field_simp [Real.pi_ne_zero]

private def classicalVelocityAmplitude (h : PauliJordan.SpatialSchwartz)
    (q : PauliJordan.ClassicalParameter) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (q.1 : ℂ) * PauliJordan.classicalAmplitude h q

private theorem continuous_classicalVelocityAmplitude (h : PauliJordan.SpatialSchwartz) :
    Continuous (classicalVelocityAmplitude h) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
    (PauliJordan.continuous_classicalAmplitude h)

private theorem classicalVelocityAmplitude_moment_integrable (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (n : ℕ) :
    Integrable (fun q => ‖q‖ ^ n * ‖classicalVelocityAmplitude h q‖)
      (PauliJordan.classicalShellMeasure m hm) := by
  have hdom := (PauliJordan.classicalAmplitude_moment_integrable m hm h (n + 1)).const_mul
    (2 * Real.pi)
  refine hdom.mono'
    ((continuous_norm.pow n).mul
      (continuous_classicalVelocityAmplitude h).norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have hnorm_v : ‖classicalVelocityAmplitude h q‖ =
      2 * Real.pi * ‖q.1‖ * ‖PauliJordan.classicalAmplitude h q‖ := by
    simp only [classicalVelocityAmplitude, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm_v, pow_succ]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc ‖q‖ ^ n * (2 * Real.pi * ‖q.1‖ * ‖PauliJordan.classicalAmplitude h q‖)
      = 2 * Real.pi * (‖q‖ ^ n * ‖q.1‖ * ‖PauliJordan.classicalAmplitude h q‖) := by ring
    _ ≤ 2 * Real.pi * (‖q‖ ^ n * ‖q‖ * ‖PauliJordan.classicalAmplitude h q‖) := by gcongr

private def classicalVelocityFourier (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) : PauliJordan.ClassicalParameter → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar (PauliJordan.classicalShellMeasure m hm)
    PauliJordan.classicalPairing.toLinearMap₁₂ (classicalVelocityAmplitude h)

private theorem contDiff_classicalVelocityFourier (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) :
    ContDiff ℝ ∞ (classicalVelocityFourier m hm h) :=
  VectorFourier.contDiff_fourierIntegral PauliJordan.classicalPairing
    (fun n _ => classicalVelocityAmplitude_moment_integrable m hm h n)

private theorem classicalVelocityFourier_apply (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    classicalVelocityFourier m hm h (t, x) =
      ∫ p : PauliJordan.Momentum,
        PauliJordan.timePhase m hm t p *
          PauliJordan.timeMultiplier m hm
            (PauliJordan.spatialInverseFourier (PauliJordan.reflectedTranslation x h)) p
        ∂(massShellMeasure m hm) := by
  unfold classicalVelocityFourier VectorFourier.fourierIntegral PauliJordan.classicalShellMeasure
  rw [integral_map (PauliJordan.continuous_classicalShell m hm).aemeasurable]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply,
      PauliJordan.classicalShell, classicalVelocityAmplitude,
      PauliJordan.classicalAmplitude, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, PauliJordan.timePhase, PauliJordan.timeMultiplier_apply,
      PauliJordan.spatialInverseFourier_reflectedTranslation]
    have hexp :
        Complex.exp ((2 * Real.pi * (onShellEnergy m hm p * t + inner ℝ p x) : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
            Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, real_inner_comm x p]
      congr 1
      push_cast
      ring
    change Complex.exp ((2 * Real.pi * - -(onShellEnergy m hm p * t + inner ℝ p x) : ℝ) *
        Complex.I) * _ = _
    rw [neg_neg, hexp]
    ring
  · apply Continuous.aestronglyMeasurable
    exact (Real.continuous_fourierChar.comp
      ((PauliJordan.classicalPairing.flip (t, x)).continuous.neg)).smul
        (continuous_classicalVelocityAmplitude h)

private theorem deriv_classicalSolution_eq_two_im_velocityFourier (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm h τ x) t =
      2 * (classicalVelocityFourier m hm h (t, x)).im := by
  rw [deriv_classicalSolution_eq_timeVelocity, classicalVelocityFourier_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem classicalVelocityFourier_spatial_second (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (z : PauliJordan.ClassicalParameter) (i : Fin 3) :
    iteratedFDeriv ℝ 2 (classicalVelocityFourier m hm h) z
      ![(0, EuclideanSpace.single i (1 : ℝ)), (0, EuclideanSpace.single i (1 : ℝ))] =
      classicalVelocityFourier m hm
        (PauliJordan.spatialCoordinateDeriv i (PauliJordan.spatialCoordinateDeriv i h)) z := by
  unfold classicalVelocityFourier
  rw [VectorFourier.iteratedFDeriv_fourierIntegral PauliJordan.classicalPairing
    (N := ⊤) (fun n _ => classicalVelocityAmplitude_moment_integrable m hm h n)
    (continuous_classicalVelocityAmplitude h).aestronglyMeasurable (by simp)]
  rw [Real.fourierIntegral_continuousMultilinearMap_apply'
    (VectorFourier.integrable_fourierPowSMulRight PauliJordan.classicalPairing
      (classicalVelocityAmplitude_moment_integrable m hm h 2)
      (continuous_classicalVelocityAmplitude h).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with q
  congr 1
  have hi : inner ℝ q.2 (EuclideanSpace.single i (1 : ℝ)) = q.2 i := by
    simpa only [one_mul, conj_trivial] using
      EuclideanSpace.inner_single_right i (1 : ℝ) q.2
  simp only [VectorFourier.fourierPowSMulRight_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, PauliJordan.classicalPairing_apply,
    mul_zero, zero_add, hi, classicalVelocityAmplitude, PauliJordan.classicalAmplitude,
    PauliJordan.spatialInverseFourier_coordinateDeriv, PiLp.neg_apply,
    Complex.ofReal_neg, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

private theorem classicalVelocityFourier_slice_second (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) (i : Fin 3) :
    iteratedFDeriv ℝ 2 (fun y => classicalVelocityFourier m hm h (t, y)) x
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] =
      classicalVelocityFourier m hm
        (PauliJordan.spatialCoordinateDeriv i (PauliJordan.spatialCoordinateDeriv i h)) (t, x) := by
  let S : PauliJordan.Momentum →L[ℝ] PauliJordan.ClassicalParameter :=
    ContinuousLinearMap.inr ℝ ℝ PauliJordan.Momentum
  let F : PauliJordan.ClassicalParameter → ℂ :=
    fun z => classicalVelocityFourier m hm h ((t, 0) + z)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_classicalVelocityFourier m hm h).comp (contDiff_const.add contDiff_id)
  have hd := congrArg
    (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => PauliJordan.Momentum) ℂ =>
      A ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)])
    (S.iteratedFDeriv_comp_right hF x (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def,
    S, F, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at hd
  rw [hd, iteratedFDeriv_comp_add_left]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hv : (fun j : Fin 2 =>
      ((0 : ℝ), ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] j)) =
      ![((0 : ℝ), EuclideanSpace.single i (1 : ℝ)),
        ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  exact classicalVelocityFourier_spatial_second m hm h (t, x) i

set_option backward.isDefEq.respectTransparency false in
private theorem laplacian_deriv_classicalSolution (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    Δ (fun y : PauliJordan.Momentum =>
        deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm h τ y) t) x =
      PauliJordan.timeVelocity m hm t
        (PauliJordan.reflectedTranslation x (PauliJordan.spatialLaplacian h)) := by
  have hfun : (fun y : PauliJordan.Momentum =>
      deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm h τ y) t) =
      fun y => 2 * (classicalVelocityFourier m hm h (t, y)).im :=
    funext fun y => deriv_classicalSolution_eq_two_im_velocityFourier m hm h t y
  rw [hfun]
  have hl := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y : PauliJordan.Momentum => 2 * (classicalVelocityFourier m hm h (t, y)).im)
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hl]
  have hs : ContDiff ℝ ∞ (fun y => classicalVelocityFourier m hm h (t, y)) :=
    (contDiff_classicalVelocityFourier m hm h).comp (contDiff_const.prodMk contDiff_id)
  have hd (i : Fin 3) :
      iteratedFDeriv ℝ 2 (fun y => 2 * (classicalVelocityFourier m hm h (t, y)).im) x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] =
      PauliJordan.timeVelocity m hm t
        (PauliJordan.reflectedTranslation x
          (PauliJordan.spatialCoordinateDeriv i (PauliJordan.spatialCoordinateDeriv i h))) := by
    change iteratedFDeriv ℝ 2 (((2 : ℝ) • Complex.imCLM) ∘
      (fun y => classicalVelocityFourier m hm h (t, y))) x _ = _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hs.contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)]
    change 2 * (iteratedFDeriv ℝ 2 (fun y => classicalVelocityFourier m hm h (t, y)) x _).im = _
    rw [classicalVelocityFourier_slice_second, classicalVelocityFourier_apply]
    rfl
  simp only [EuclideanSpace.basisFun_apply]
  simp_rw [hd]
  simp only [PauliJordan.spatialLaplacian_eq_sum, map_sum]

private theorem deriv_deriv_deriv_classicalSolution (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    deriv (deriv (fun s : ℝ =>
        deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm h τ x) s)) t =
      PauliJordan.timeVelocity m hm t
        (PauliJordan.reflectedTranslation x (PauliJordan.spatialGenerator m h)) := by
  have h1 : (fun s : ℝ => deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm h τ x) s) =
      fun s => PauliJordan.timeVelocity m hm s (PauliJordan.reflectedTranslation x h) :=
    funext fun s => deriv_classicalSolution_eq_timeVelocity m hm h s x
  have h2 : deriv (fun s : ℝ =>
      PauliJordan.timeVelocity m hm s (PauliJordan.reflectedTranslation x h)) =
      fun s => PauliJordan.timeKernel m hm s
        (PauliJordan.reflectedTranslation x (PauliJordan.spatialGenerator m h)) := by
    funext s
    rw [(PauliJordan.hasDerivAt_timeVelocity_spatialGenerator m hm
      (PauliJordan.reflectedTranslation x h) s).deriv,
      PauliJordan.spatialGenerator_reflectedTranslation]
  rw [h1, h2]
  exact (PauliJordan.hasDerivAt_timeKernel m hm
    (PauliJordan.reflectedTranslation x (PauliJordan.spatialGenerator m h)) t).deriv

set_option backward.isDefEq.respectTransparency false in
private theorem laplacian_const_mul_add (c : ℝ) {f g : PauliJordan.Momentum → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : PauliJordan.Momentum) :
    Δ (fun y : PauliJordan.Momentum => c * (f y + g y)) x = c * (Δ f x + Δ g x) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun y => c * (f y + g y)) (EuclideanSpace.basisFun (Fin 3) ℝ)) x,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      f (EuclideanSpace.basisFun (Fin 3) ℝ)) x,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      g (EuclideanSpace.basisFun (Fin 3) ℝ)) x,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hfun : (fun y : PauliJordan.Momentum => c * (f y + g y)) =
      (c • ContinuousLinearMap.id ℝ ℝ) ∘ (fun y => f y + g y) := by
    funext y; rfl
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_left _ (hf.add hg).contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)]
  change c * iteratedFDeriv ℝ 2 (f + g) x _ = _
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  rfl

private theorem deriv_deriv_const_mul_add (c : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    deriv (deriv (fun s : ℝ => c * (f s + g s))) t =
      c * (deriv (deriv f) t + deriv (deriv g) t) := by
  have hd1 : deriv (fun s : ℝ => c * (f s + g s)) =
      fun s => c * (deriv f s + deriv g s) := by
    funext s
    have h1 := (hf.differentiable (by simp) s).hasDerivAt
    have h2 := (hg.differentiable (by simp) s).hasDerivAt
    exact ((h1.fun_add h2).const_mul c).deriv
  rw [hd1]
  have h1' := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) t).hasDerivAt
  have h2' := ((contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp) t).hasDerivAt
  exact ((h1'.fun_add h2').const_mul c).deriv

theorem generalClassicalSolution_kleinGordon (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    deriv (deriv (fun s : ℝ => generalClassicalSolution m hm φ₀ π₀ s x)) t -
      Δ (fun y : PauliJordan.Momentum => generalClassicalSolution m hm φ₀ π₀ t y) x +
      (2 * Real.pi * m) ^ 2 * generalClassicalSolution m hm φ₀ π₀ t x = 0 := by
  have hgen (s : ℝ) (y : PauliJordan.Momentum) :
      generalClassicalSolution m hm φ₀ π₀ s y =
        (1 / (2 * Real.pi)) *
          (PauliJordan.fieldJet m hm φ₀ PauliJordan.timeDirection (s, y) +
            PauliJordan.energyField m hm π₀ (s, y)) := by
    rw [generalClassicalSolution, (PauliJordan.hasDerivAt_energyField_time m hm φ₀ s y).deriv]
    rfl
  have hf_t : ContDiff ℝ ∞ (fun s : ℝ =>
      PauliJordan.fieldJet m hm φ₀ PauliJordan.timeDirection (s, x)) :=
    (PauliJordan.contDiff_fieldJet m hm φ₀ PauliJordan.timeDirection).comp
      (contDiff_id.prodMk contDiff_const)
  have hg_t : ContDiff ℝ ∞ (fun s : ℝ => PauliJordan.energyField m hm π₀ (s, x)) :=
    (PauliJordan.contDiff_energyField m hm π₀).comp (contDiff_id.prodMk contDiff_const)
  have hf_x : ContDiff ℝ ∞ (fun y : PauliJordan.Momentum =>
      PauliJordan.fieldJet m hm φ₀ PauliJordan.timeDirection (t, y)) :=
    (PauliJordan.contDiff_fieldJet m hm φ₀ PauliJordan.timeDirection).comp
      (contDiff_const.prodMk contDiff_id)
  have hg_x : ContDiff ℝ ∞ (fun y : PauliJordan.Momentum =>
      PauliJordan.energyField m hm π₀ (t, y)) :=
    (PauliJordan.contDiff_energyField m hm π₀).comp (contDiff_const.prodMk contDiff_id)
  have hf_eq (s : ℝ) (y : PauliJordan.Momentum) :
      PauliJordan.fieldJet m hm φ₀ PauliJordan.timeDirection (s, y) =
        deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm φ₀ τ y) s :=
    (PauliJordan.hasDerivAt_energyField_time m hm φ₀ s y).deriv.symm
  simp_rw [hgen]
  rw [deriv_deriv_const_mul_add (1 / (2 * Real.pi)) hf_t hg_t t,
    laplacian_const_mul_add (1 / (2 * Real.pi)) hf_x hg_x x]
  simp_rw [hf_eq]
  have hkg1 :
      deriv (deriv (fun s => deriv (fun τ => PauliJordan.classicalSolution m hm φ₀ τ x) s)) t -
        Δ (fun y => deriv (fun τ => PauliJordan.classicalSolution m hm φ₀ τ y) t) x +
        (2 * Real.pi * m) ^ 2 *
          deriv (fun τ => PauliJordan.classicalSolution m hm φ₀ τ x) t = 0 := by
    rw [deriv_deriv_deriv_classicalSolution, laplacian_deriv_classicalSolution,
      deriv_classicalSolution_eq_timeVelocity]
    simp only [PauliJordan.spatialGenerator, _root_.sub_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
      smul_eq_mul]
    ring
  have hkg2 :
      deriv (deriv (fun s => PauliJordan.energyField m hm π₀ (s, x))) t -
        Δ (fun y => PauliJordan.energyField m hm π₀ (t, y)) x +
        (2 * Real.pi * m) ^ 2 * PauliJordan.energyField m hm π₀ (t, x) = 0 :=
    PauliJordan.classicalSolution_kleinGordon m hm π₀ t x
  linear_combination (1 / (2 * Real.pi)) * hkg1 + (1 / (2 * Real.pi)) * hkg2

theorem classicalWave_eq_generalClassicalSolution (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWave m hm f (spacetimePoint t x) =
      generalClassicalSolution m hm
        (classicalWaveSlice m hm f 0) (classicalWaveTimeDerivSlice m hm f 0) t x := by
  have hφ₀ : classicalWaveSlice m hm f 0 = classicalWaveSliceZero m hm f := by
    rw [classicalWaveSlice, poincareActTestFn_timeZero]
  have hπ₀ : classicalWaveTimeDerivSlice m hm f 0 = classicalWaveTimeDerivSliceZero m hm f := by
    rw [classicalWaveTimeDerivSlice, poincareActTestFn_timeZero]
  rw [generalClassicalSolution, hφ₀, hπ₀, deriv_classicalSolution_eq_two_im_velocityFourier,
    classicalVelocityFourier_apply, PauliJordan.classicalSolution,
    PauliJordan.classicalFourier_apply]
  have hp1 (p : PauliJordan.Momentum) :
      PauliJordan.spatialInverseFourier (classicalWaveSliceZero m hm f) (-p) =
        classicalWavePhi0Hat m hm f p := by
    rw [classicalWaveSliceZero_eq]
    exact spatialInverseFourier_neg_of_hermitian (classicalWavePhi0Hat m hm f)
      (classicalWavePhi0Hat_neg m hm f) p
  have hp2 (p : PauliJordan.Momentum) :
      PauliJordan.spatialInverseFourier (classicalWaveTimeDerivSliceZero m hm f) (-p) =
        classicalWavePi0Hat m hm f p := by
    rw [classicalWaveTimeDerivSliceZero_eq]
    exact spatialInverseFourier_neg_of_hermitian (classicalWavePi0Hat m hm f)
      (classicalWavePi0Hat_neg m hm f) p
  have hint1 : Integrable (fun p : PauliJordan.Momentum =>
      PauliJordan.timePhase m hm t p *
        PauliJordan.timeMultiplier m hm
          (PauliJordan.spatialInverseFourier
            (PauliJordan.reflectedTranslation x (classicalWaveSliceZero m hm f))) p)
      (massShellMeasure m hm) :=
    PauliJordan.timePhase_mul_integrable m hm t _
  have hint2 : Integrable (fun p : PauliJordan.Momentum =>
      PauliJordan.timePhase m hm t p *
        ((Real.fourierChar (inner ℝ x p) : ℂ) *
          PauliJordan.spatialInverseFourier (classicalWaveTimeDerivSliceZero m hm f) (-p)))
      (massShellMeasure m hm) := by
    have h := PauliJordan.timePhase_mul_integrable m hm t
      (PauliJordan.spatialInverseFourier
        (PauliJordan.reflectedTranslation x (classicalWaveTimeDerivSliceZero m hm f)))
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [PauliJordan.spatialInverseFourier_reflectedTranslation]
  have hsum :
      (∫ p : PauliJordan.Momentum,
          PauliJordan.timePhase m hm t p *
            PauliJordan.timeMultiplier m hm
              (PauliJordan.spatialInverseFourier
                (PauliJordan.reflectedTranslation x (classicalWaveSliceZero m hm f))) p
          ∂(massShellMeasure m hm)) +
        (∫ p : PauliJordan.Momentum,
          PauliJordan.timePhase m hm t p *
            ((Real.fourierChar (inner ℝ x p) : ℂ) *
              PauliJordan.spatialInverseFourier (classicalWaveTimeDerivSliceZero m hm f) (-p))
          ∂(massShellMeasure m hm)) =
      ((2 * canonicalWaveScale * Real.pi : ℝ) : ℂ) *
        classicalWaveFourier m hm f (spacetimePoint t x) := by
    rw [← integral_add hint1 hint2, classicalWaveFourier, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [PauliJordan.timeMultiplier_apply, PauliJordan.spatialInverseFourier_reflectedTranslation,
      hp1 p, hp2 p, classicalWavePhi0Hat_apply, invTwoOmega, classicalWavePi0Hat_apply,
      inner_spacetimePoint_massShellEmbed]
    have hexp :
        PauliJordan.timePhase m hm t p * (Real.fourierChar (inner ℝ x p) : ℂ) =
          Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ x p) : ℝ) *
            Complex.I) := by
      rw [PauliJordan.timePhase, Real.fourierChar_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    have hcancel :
        (2 * (Real.pi : ℂ) * Complex.I) * (onShellEnergy m hm p : ℂ) *
          (-Complex.I * (canonicalWaveScale : ℂ) *
            ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ)) =
        ((canonicalWaveScale * Real.pi : ℝ) : ℂ) := by
      push_cast
      calc
        (2 * (Real.pi : ℂ) * Complex.I) * (onShellEnergy m hm p : ℂ) *
            (-Complex.I * (canonicalWaveScale : ℂ) *
              (1 / (2 * (onShellEnergy m hm p : ℂ))))
          = -(Complex.I ^ 2) *
              ((2 * (onShellEnergy m hm p : ℂ)) / (2 * (onShellEnergy m hm p : ℂ))) *
              ((canonicalWaveScale : ℂ) * (Real.pi : ℂ)) := by ring
        _ = (canonicalWaveScale : ℂ) * (Real.pi : ℂ) := by
            rw [Complex.I_sq, div_self (mul_ne_zero two_ne_zero hω)]
            ring
    calc
      PauliJordan.timePhase m hm t p *
          (2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
            ((Real.fourierChar (inner ℝ x p) : ℂ) *
              (-Complex.I * (canonicalWaveScale : ℂ) *
                ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
                (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
                  massShellRestrictionFn m hm f (-p))))) +
        PauliJordan.timePhase m hm t p *
          ((Real.fourierChar (inner ℝ x p) : ℂ) *
            (((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
              (starRingEnd ℂ (massShellRestrictionFn m hm f p) +
                massShellRestrictionFn m hm f (-p))))
        = (PauliJordan.timePhase m hm t p * (Real.fourierChar (inner ℝ x p) : ℂ)) *
            (((2 * (Real.pi : ℂ) * Complex.I) * (onShellEnergy m hm p : ℂ) *
                (-Complex.I * (canonicalWaveScale : ℂ) *
                  ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ))) *
              (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
                massShellRestrictionFn m hm f (-p)) +
              ((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
              (starRingEnd ℂ (massShellRestrictionFn m hm f p) +
                massShellRestrictionFn m hm f (-p))) := by ring
      _ = Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ x p) : ℝ) * Complex.I) *
            (((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
              (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
                massShellRestrictionFn m hm f (-p)) +
              ((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
              (starRingEnd ℂ (massShellRestrictionFn m hm f p) +
                massShellRestrictionFn m hm f (-p))) := by rw [hexp, hcancel]
      _ = ((2 * canonicalWaveScale * Real.pi : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ x p) : ℝ) *
              Complex.I) * starRingEnd ℂ (massShellRestrictionFn m hm f p)) := by
          push_cast
          ring
  have him := congrArg Complex.im hsum
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at him
  rw [classicalWave]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    canonicalWaveScale * (2 * (classicalWaveFourier m hm f (spacetimePoint t x)).im)
      = (1 / (2 * Real.pi)) *
          (2 * (2 * canonicalWaveScale * Real.pi *
            (classicalWaveFourier m hm f (spacetimePoint t x)).im)) := by
        field_simp [hpi]
    _ = (1 / (2 * Real.pi)) *
          (2 * (∫ p, PauliJordan.timePhase m hm t p *
              PauliJordan.timeMultiplier m hm
                (PauliJordan.spatialInverseFourier
                  (PauliJordan.reflectedTranslation x (classicalWaveSliceZero m hm f))) p
              ∂(massShellMeasure m hm)).im +
            2 * (∫ p, PauliJordan.timePhase m hm t p *
              ((Real.fourierChar (inner ℝ x p) : ℂ) *
                PauliJordan.spatialInverseFourier
                  (classicalWaveTimeDerivSliceZero m hm f) (-p))
              ∂(massShellMeasure m hm)).im) := by
        rw [← him]
        ring

theorem generalClassicalSolution_zero_initialField (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    generalClassicalSolution m hm 0 ((2 * Real.pi) • h) t x =
      PauliJordan.classicalSolution m hm h t x := by
  have h0 : (fun τ : ℝ => PauliJordan.classicalSolution m hm 0 τ x) = fun _ => 0 := by
    funext τ
    rw [PauliJordan.classicalSolution_eq_timeKernel, map_zero, map_zero]
  have hsmul : PauliJordan.classicalSolution m hm ((2 * Real.pi) • h) t x =
      (2 * Real.pi) * PauliJordan.classicalSolution m hm h t x := by
    rw [PauliJordan.classicalSolution_eq_timeKernel, PauliJordan.classicalSolution_eq_timeKernel,
      map_smul, map_smul, smul_eq_mul]
  rw [generalClassicalSolution, h0, deriv_const, zero_add, hsmul]
  field_simp [Real.pi_ne_zero]

private def spacetimeToClassicalParam : MinkowskiSpace →L[ℝ] PauliJordan.ClassicalParameter :=
  { toFun := fun y => (y 0, WithLp.toLp 2 (fun i : Fin 3 => y i.succ))
    map_add' := fun y z => by
      apply Prod.ext
      · rfl
      · ext i; rfl
    map_smul' := fun r y => by
      apply Prod.ext
      · rfl
      · ext i; rfl
    cont := by
      refine (continuous_apply (0 : Fin 4)).prodMk ?_
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => continuous_apply i.succ) }

private theorem pd_pauliJordanWave_zero (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    CoordinateCurvature.pd 0 (pauliJordanWave m hm h) (spacetimePoint t x) =
      PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) := by
  have hcomp : pauliJordanWave m hm h =
      fun y => PauliJordan.energyField m hm h (spacetimeToClassicalParam y) := rfl
  have hev : spacetimeToClassicalParam (spacetimePoint t x) = (t, x) := by
    apply Prod.ext
    · rfl
    · ext i; rfl
  have hdir : spacetimeToClassicalParam (Pi.single (0 : Fin 4) (1 : ℝ)) =
      PauliJordan.timeDirection := by
    apply Prod.ext
    · simp [spacetimeToClassicalParam, PauliJordan.timeDirection]
    · ext i
      simp [spacetimeToClassicalParam, PauliJordan.timeDirection]
  rw [CoordinateCurvature.pd, hcomp]
  have hd : HasFDerivAt (fun y => PauliJordan.energyField m hm h (spacetimeToClassicalParam y))
      ((fderiv ℝ (PauliJordan.energyField m hm h)
        (spacetimeToClassicalParam (spacetimePoint t x))).comp spacetimeToClassicalParam)
      (spacetimePoint t x) :=
    ((PauliJordan.contDiff_energyField m hm h).differentiable (by simp)
      (spacetimeToClassicalParam (spacetimePoint t x))).hasFDerivAt.comp (spacetimePoint t x)
      spacetimeToClassicalParam.hasFDerivAt
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hev, hdir, PauliJordan.fieldJet]

private theorem pd_pauliJordanWave_succ (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) (i : Fin 3) :
    CoordinateCurvature.pd i.succ (pauliJordanWave m hm h) (spacetimePoint t x) =
      PauliJordan.fieldJet m hm h (PauliJordan.spaceDirection i) (t, x) := by
  have hcomp : pauliJordanWave m hm h =
      fun y => PauliJordan.energyField m hm h (spacetimeToClassicalParam y) := rfl
  have hev : spacetimeToClassicalParam (spacetimePoint t x) = (t, x) := by
    apply Prod.ext
    · rfl
    · ext j; rfl
  have hdir : spacetimeToClassicalParam (Pi.single i.succ (1 : ℝ)) =
      PauliJordan.spaceDirection i := by
    apply Prod.ext
    · simp [spacetimeToClassicalParam, PauliJordan.spaceDirection]
    · ext j
      simp [spacetimeToClassicalParam, PauliJordan.spaceDirection,
        EuclideanSpace.single, PiLp.single_apply, Pi.single_apply, Fin.succ_inj]
  rw [CoordinateCurvature.pd, hcomp]
  have hd : HasFDerivAt (fun y => PauliJordan.energyField m hm h (spacetimeToClassicalParam y))
      ((fderiv ℝ (PauliJordan.energyField m hm h)
        (spacetimeToClassicalParam (spacetimePoint t x))).comp spacetimeToClassicalParam)
      (spacetimePoint t x) :=
    ((PauliJordan.contDiff_energyField m hm h).differentiable (by simp)
      (spacetimeToClassicalParam (spacetimePoint t x))).hasFDerivAt.comp (spacetimePoint t x)
      spacetimeToClassicalParam.hasFDerivAt
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hev, hdir, PauliJordan.fieldJet]

theorem pauliJordanWave_localEnergy_eq_scalarStressEnergy (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    CurvedFieldConservation.scalarStressEnergy
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (pauliJordanWave m hm h) (classicalMassPotential m) (spacetimePoint t x) 0 0 =
      PauliJordan.localEnergy m hm h (t, x) := by
  have hinv : (CurvedNullToTensor.minkowskiMat (d := 4))⁻¹ =
      CurvedNullToTensor.minkowskiMat (d := 4) :=
    Matrix.inv_eq_right_inv CurvedNullToTensor.minkowskiMat_mul_self
  have hval : pauliJordanWave m hm h (spacetimePoint t x) =
      PauliJordan.energyField m hm h (t, x) := by
    simp only [pauliJordanWave, PauliJordan.energyField, spacetimePoint_zero]
    congr 1
  have h0 := pd_pauliJordanWave_zero m hm h t x
  have h1 : CoordinateCurvature.pd (1 : Fin 4) (pauliJordanWave m hm h) (spacetimePoint t x) =
      PauliJordan.fieldJet m hm h (PauliJordan.spaceDirection 0) (t, x) :=
    pd_pauliJordanWave_succ m hm h t x 0
  have h2 : CoordinateCurvature.pd (2 : Fin 4) (pauliJordanWave m hm h) (spacetimePoint t x) =
      PauliJordan.fieldJet m hm h (PauliJordan.spaceDirection 1) (t, x) :=
    pd_pauliJordanWave_succ m hm h t x 1
  have h3 : CoordinateCurvature.pd (3 : Fin 4) (pauliJordanWave m hm h) (spacetimePoint t x) =
      PauliJordan.fieldJet m hm h (PauliJordan.spaceDirection 2) (t, x) :=
    pd_pauliJordanWave_succ m hm h t x 2
  unfold CurvedFieldConservation.scalarStressEnergy CurvedFieldConservation.scalarKinetic
    classicalMassPotential PauliJordan.localEnergy
  dsimp only [Matrix.of_apply]
  rw [hinv, hval]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, h0, h1, h2, h3]
  simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]
  ring

theorem pauliJordanWave_localFlux_eq_neg_scalarStressEnergy (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) (i : Fin 3) :
    CurvedFieldConservation.scalarStressEnergy
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (pauliJordanWave m hm h) (classicalMassPotential m) (spacetimePoint t x) 0 i.succ =
      -PauliJordan.localFlux m hm h (t, x) i := by
  have hne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp only [CurvedFieldConservation.scalarStressEnergy, Matrix.of_apply,
    CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag,
    hne, ↓reduceIte, zero_mul, sub_zero, PauliJordan.localFlux_apply,
    pd_pauliJordanWave_zero, pd_pauliJordanWave_succ]
  ring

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

private theorem canonicalWaveScale_sq : canonicalWaveScale ^ 2 = 1 / (2 * Real.pi) := by
  rw [canonicalWaveScale, div_pow, one_pow, Real.sq_sqrt (by positivity)]

private theorem integral_massShell_real_eq_density (m : ℝ) (hm : 0 < m)
    (g : PauliJordan.Momentum → ℝ) :
    (∫ p : PauliJordan.Momentum, g p ∂(massShellMeasure m hm)) =
      ∫ p : PauliJordan.Momentum, invTwoOmega m hm p * g p := by
  unfold massShellMeasure invTwoOmega
  have hm_meas : Measurable (fun p : PauliJordan.Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    Measurable.ennreal_ofReal (measurable_const.div
      (measurable_const.mul (onShellEnergy_contDiff m hm).continuous.measurable))
  rw [integral_withDensity_eq_integral_toReal_smul hm_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  ext p
  rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le, smul_eq_mul]

private theorem re_integral_eq {g : PauliJordan.Momentum → ℂ} (hg : Integrable g) :
    (∫ p : PauliJordan.Momentum, g p).re = ∫ p : PauliJordan.Momentum, (g p).re :=
  (Complex.reCLM.integral_comp_comm hg).symm

private theorem im_integral_eq {g : PauliJordan.Momentum → ℂ} (hg : Integrable g) :
    (∫ p : PauliJordan.Momentum, g p).im = ∫ p : PauliJordan.Momentum, (g p).im :=
  (Complex.imCLM.integral_comp_comm hg).symm

private theorem integral_real_mul_of_fourierInv
    (g₁ g₂ : PauliJordan.SpatialSchwartz)
    (G₁ G₂ : SchwartzMap PauliJordan.Momentum ℂ)
    (h₁ : SchwartzMap.postcompCLM Complex.ofRealCLM g₁ = fourierInv G₁)
    (h₂ : SchwartzMap.postcompCLM Complex.ofRealCLM g₂ = fourierInv G₂) :
    ∫ x : PauliJordan.Momentum, g₁ x * g₂ x =
      (∫ p : PauliJordan.Momentum, starRingEnd ℂ (G₁ p) * G₂ p).re := by
  have hp := SchwartzMap.integral_inner_fourierInv_fourierInv G₁ G₂
  have hlhs : ∫ x : PauliJordan.Momentum, inner ℂ (fourierInv G₁ x) (fourierInv G₂ x) =
      ((∫ x : PauliJordan.Momentum, g₁ x * g₂ x : ℝ) : ℂ) := by
    rw [← h₁, ← h₂, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [RCLike.inner_apply]
    change (g₂ x : ℂ) * starRingEnd ℂ (g₁ x : ℂ) = ((g₁ x * g₂ x : ℝ) : ℂ)
    rw [Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  have hrhs : ∫ p : PauliJordan.Momentum, inner ℂ (G₁ p) (G₂ p) =
      ∫ p : PauliJordan.Momentum, starRingEnd ℂ (G₁ p) * G₂ p := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    simp [RCLike.inner_apply, mul_comm]
  have heq := congrArg Complex.re (hlhs.symm.trans (hp.trans hrhs))
  simpa only [Complex.ofReal_re] using heq

private theorem integral_real_sq_of_fourierInv
    (g : PauliJordan.SpatialSchwartz)
    (G : SchwartzMap PauliJordan.Momentum ℂ)
    (hG : SchwartzMap.postcompCLM Complex.ofRealCLM g = fourierInv G) :
    ∫ x : PauliJordan.Momentum, g x ^ 2 =
      ∫ p : PauliJordan.Momentum, ‖G p‖ ^ 2 := by
  have hp := SchwartzMap.integral_norm_sq_fourierInv G
  rw [← hp, ← hG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change g x ^ 2 = ‖(g x : ℂ)‖ ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem integrable_conj_mul_schwartz
    (A B : SchwartzMap PauliJordan.Momentum ℂ) :
    Integrable (fun p : PauliJordan.Momentum => starRingEnd ℂ (A p) * B p) := by
  let P : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap A) B
  have hfun : (P : PauliJordan.Momentum → ℂ) = fun p => starRingEnd ℂ (A p) * B p := by
    funext p
    rfl
  simpa only [hfun] using P.integrable (μ := volume)

private theorem integrable_norm_sq_schwartz
    (A : SchwartzMap PauliJordan.Momentum ℂ) :
    Integrable (fun p : PauliJordan.Momentum => ‖A p‖ ^ 2) := by
  have h := Complex.reCLM.integrable_comp (integrable_conj_mul_schwartz A A)
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  change (starRingEnd ℂ (A p) * A p).re = ‖A p‖ ^ 2
  rw [Complex.conj_mul']
  norm_cast

private theorem integrable_real_sq_schwartz
    (g : PauliJordan.SpatialSchwartz) :
    Integrable (fun x : PauliJordan.Momentum => g x ^ 2) := by
  let P : PauliJordan.SpatialSchwartz :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) g g
  have hfun : (P : PauliJordan.Momentum → ℝ) = fun x => g x ^ 2 := by
    funext x
    change g x * g x = g x ^ 2
    rw [sq]
  simpa only [hfun] using P.integrable (μ := volume)

private theorem integrable_coordZero_mul_sq_schwartz
    (g : PauliJordan.SpatialSchwartz) :
    Integrable (fun x : PauliJordan.Momentum => x 0 * g x ^ 2) := by
  have htg : Function.HasTemperateGrowth (fun x : PauliJordan.Momentum => x 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  let P : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : PauliJordan.Momentum => x 0)
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) g g)
  have hfun : (P : PauliJordan.Momentum → ℝ) = fun x => x 0 * g x ^ 2 := by
    funext x
    simp only [P, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', sq]
  simpa only [hfun] using P.integrable (μ := volume)

private theorem integral_coordZero_mul_sq_of_fourierInv
    (g : PauliJordan.SpatialSchwartz)
    (G : SchwartzMap PauliJordan.Momentum ℂ)
    (hG : SchwartzMap.postcompCLM Complex.ofRealCLM g = fourierInv G) :
    ∫ x : PauliJordan.Momentum, x 0 * g x ^ 2 =
      -(1 / (2 * Real.pi)) *
        ∫ p : PauliJordan.Momentum,
          (starRingEnd ℂ (G p) *
            fderiv ℝ (G : PauliJordan.Momentum → ℂ) p
              (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).im := by
  let e₀ : PauliJordan.Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let c₀ : ℂ := Complex.I / (2 * (Real.pi : ℂ))
  let H : SchwartzMap PauliJordan.Momentum ℂ :=
    c₀ • LineDeriv.lineDerivOpCLM ℝ (SchwartzMap PauliJordan.Momentum ℂ) e₀ G
  have htg : (fun x : PauliJordan.Momentum => inner ℝ x e₀).HasTemperateGrowth :=
    ((innerSL ℝ).flip e₀).hasTemperateGrowth
  have hH : ∀ x : PauliJordan.Momentum, fourierInv H x = ((x 0 * g x : ℝ) : ℂ) := by
    intro x
    change fourierInv (c₀ • LineDeriv.lineDerivOp e₀ G) x = _
    rw [FourierTransform.fourierInv_smul, SchwartzMap.fourierInv_lineDerivOp_eq,
      smul_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, smul_eq_mul]
    have hi : inner ℝ x e₀ = x 0 := by
      simpa only [e₀, one_mul, conj_trivial] using EuclideanSpace.inner_single_right 0 (1 : ℝ) x
    have hgx : fourierInv G x = (g x : ℂ) := by
      rw [← hG]; rfl
    rw [hi, hgx, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc : c₀ * -(2 * (Real.pi : ℂ) * Complex.I) = 1 := by
      dsimp only [c₀]
      field_simp [hpi]
      rw [Complex.I_sq]
      ring
    calc c₀ * (-(2 * (Real.pi : ℂ) * Complex.I) * ((x 0 : ℂ) * (g x : ℂ)))
        = (c₀ * -(2 * (Real.pi : ℂ) * Complex.I)) * ((x 0 : ℂ) * (g x : ℂ)) := by ring
      _ = ((x 0 * g x : ℝ) : ℂ) := by rw [hc, one_mul, Complex.ofReal_mul]
  have hp := SchwartzMap.integral_inner_fourierInv_fourierInv G H
  have hlhs : ∫ x : PauliJordan.Momentum, inner ℂ (fourierInv G x) (fourierInv H x) =
      ((∫ x : PauliJordan.Momentum, x 0 * g x ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hgx : fourierInv G x = (g x : ℂ) := by
      rw [← hG]; rfl
    rw [hgx, hH x, RCLike.inner_apply]
    rw [Complex.conj_ofReal]
    push_cast
    ring
  let DG : SchwartzMap PauliJordan.Momentum ℂ :=
    LineDeriv.lineDerivOpCLM ℝ (SchwartzMap PauliJordan.Momentum ℂ) e₀ G
  have hrhs : ∫ p : PauliJordan.Momentum, inner ℂ (G p) (H p) =
      c₀ * ∫ p : PauliJordan.Momentum, starRingEnd ℂ (G p) * DG p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    simp only [RCLike.inner_apply, H, DG, smul_apply, smul_eq_mul]
    ring
  have hre := congrArg Complex.re (hlhs.symm.trans (hp.trans hrhs))
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have hc0 : c₀ = ((0 : ℝ) : ℂ) + ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    dsimp only [c₀]
    push_cast
    ring
  have hre_mul : (c₀ * ∫ p : PauliJordan.Momentum, starRingEnd ℂ (G p) * DG p).re =
      -(1 / (2 * Real.pi)) * (∫ p : PauliJordan.Momentum, starRingEnd ℂ (G p) * DG p).im := by
    rw [hc0]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, sub_zero, add_zero, zero_add, mul_one]
    ring
  rw [hre_mul, im_integral_eq (integrable_conj_mul_schwartz G DG)]
  rfl

private def classicalWaveGradHat (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (j : Fin 3) :
    SchwartzMap PauliJordan.Momentum ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ
      (fun p : PauliJordan.Momentum => inner ℝ p (EuclideanSpace.single j (1 : ℝ)))
      (classicalWavePhi0Hat m hm f)

private def classicalWaveMassHat (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap PauliJordan.Momentum ℂ :=
  ((2 * Real.pi * m : ℝ) : ℂ) • classicalWavePhi0Hat m hm f

private theorem classicalWaveGradHat_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (j : Fin 3) (p : PauliJordan.Momentum) :
    classicalWaveGradHat m hm f j p =
      (((canonicalWaveScale * Real.pi * coordDivOmega m hm j p : ℝ) : ℂ)) *
        (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
          massShellRestrictionFn m hm f (-p)) := by
  have htg : (fun q : PauliJordan.Momentum =>
      inner ℝ q (EuclideanSpace.single j (1 : ℝ))).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single j (1 : ℝ))).hasTemperateGrowth
  have hi : inner ℝ p (EuclideanSpace.single j (1 : ℝ)) = p j := by
    simpa only [one_mul, conj_trivial] using EuclideanSpace.inner_single_right j (1 : ℝ) p
  simp only [classicalWaveGradHat, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply htg, hi, classicalWavePhi0Hat_apply,
    invTwoOmega, coordDivOmega, smul_eq_mul, Complex.real_smul]
  have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  push_cast
  calc
    2 * (Real.pi : ℂ) * Complex.I *
        ((p j : ℂ) *
          (-Complex.I * (canonicalWaveScale : ℂ) *
            (1 / (2 * (onShellEnergy m hm p : ℂ))) *
            (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
              massShellRestrictionFn m hm f (-p))))
      = -(Complex.I ^ 2) *
          ((canonicalWaveScale : ℂ) * (Real.pi : ℂ) *
            ((p j : ℂ) / (onShellEnergy m hm p : ℂ))) *
          (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
            massShellRestrictionFn m hm f (-p)) := by field_simp [hω]
    _ = (canonicalWaveScale : ℂ) * (Real.pi : ℂ) *
          ((p j : ℂ) / (onShellEnergy m hm p : ℂ)) *
          (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
            massShellRestrictionFn m hm f (-p)) := by rw [Complex.I_sq]; ring

private theorem classicalWaveMassHat_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) :
    classicalWaveMassHat m hm f p =
      (-Complex.I) *
        (((canonicalWaveScale * Real.pi * massDivOmega m hm p : ℝ) : ℂ)) *
        (starRingEnd ℂ (massShellRestrictionFn m hm f p) -
          massShellRestrictionFn m hm f (-p)) := by
  simp only [classicalWaveMassHat, smul_apply, smul_eq_mul,
    classicalWavePhi0Hat_apply, invTwoOmega, massDivOmega]
  have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  push_cast
  field_simp [hω]

private theorem ofReal_sliceZero_eq_fourierInv (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap.postcompCLM Complex.ofRealCLM (classicalWaveSlice m hm f 0) =
      fourierInv (classicalWavePhi0Hat m hm f) := by
  rw [classicalWaveSlice, poincareActTestFn_timeZero]
  exact ofReal_postcomp_re_fourierInv (classicalWavePhi0Hat m hm f)
    (classicalWavePhi0Hat_neg m hm f)

private theorem ofReal_timeDerivSliceZero_eq_fourierInv (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap.postcompCLM Complex.ofRealCLM (classicalWaveTimeDerivSlice m hm f 0) =
      fourierInv (classicalWavePi0Hat m hm f) := by
  rw [classicalWaveTimeDerivSlice, poincareActTestFn_timeZero]
  exact ofReal_postcomp_re_fourierInv (classicalWavePi0Hat m hm f)
    (classicalWavePi0Hat_neg m hm f)

private theorem ofReal_gradSliceZero_eq_fourierInv (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (j : Fin 3) :
    SchwartzMap.postcompCLM Complex.ofRealCLM
        (PauliJordan.spatialCoordinateDeriv j (classicalWaveSlice m hm f 0)) =
      fourierInv (classicalWaveGradHat m hm f j) := by
  rw [PauliJordan.spatialCoordinateDeriv, LineDeriv.lineDerivOpCLM_apply,
    PauliJordan.spatialComplex_lineDeriv, ofReal_sliceZero_eq_fourierInv,
    SchwartzMap.lineDerivOp_fourierInv_eq]
  rfl

private theorem ofReal_massSliceZero_eq_fourierInv (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap.postcompCLM Complex.ofRealCLM
        ((2 * Real.pi * m : ℝ) • classicalWaveSlice m hm f 0) =
      fourierInv (classicalWaveMassHat m hm f) := by
  have h1 : SchwartzMap.postcompCLM Complex.ofRealCLM
      ((2 * Real.pi * m : ℝ) • classicalWaveSlice m hm f 0) =
      ((2 * Real.pi * m : ℝ) : ℂ) •
        SchwartzMap.postcompCLM Complex.ofRealCLM (classicalWaveSlice m hm f 0) := by
    ext x
    change (((2 * Real.pi * m) * classicalWaveSlice m hm f 0 x : ℝ) : ℂ) =
      ((2 * Real.pi * m : ℝ) : ℂ) * (classicalWaveSlice m hm f 0 x : ℂ)
    rw [Complex.ofReal_mul]
  rw [h1, ofReal_sliceZero_eq_fourierInv, classicalWaveMassHat, FourierTransform.fourierInv_smul]

theorem integrable_boost_classicalWaveStressEnergy (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    Integrable (fun x : PauliJordan.Momentum =>
      x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) := by
  have htg : Function.HasTemperateGrowth (fun x : PauliJordan.Momentum => x 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  let S : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : PauliJordan.Momentum => x 0)
      (classicalWaveStressEnergySlice m hm f 0 0 0)
  have hfun : (S : PauliJordan.Momentum → ℝ) =
      fun x => x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 := by
    funext x
    simp only [S, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
      classicalWaveStressEnergySlice_apply]
  simpa only [hfun] using S.integrable (μ := volume)

theorem classicalWave_totalEnergy_eq_massShell (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∫ x : PauliJordan.Momentum,
        classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      Real.pi * ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm f p‖ ^ 2 := by
  let φ₀ := classicalWaveSlice m hm f 0
  let π₀ := classicalWaveTimeDerivSlice m hm f 0
  let dφ := fun j : Fin 3 => PauliJordan.spatialCoordinateDeriv j φ₀
  let mφ := (2 * Real.pi * m : ℝ) • φ₀
  have hpoint (x : PauliJordan.Momentum) :
      classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
        (1 / 2 : ℝ) * (π₀ x ^ 2 + ((dφ 0 x ^ 2 + dφ 1 x ^ 2 + dφ 2 x ^ 2) + mφ x ^ 2)) := by
    rw [classicalWaveStressEnergy_zero_zero, Fin.sum_univ_three]
    have h0 : CoordinateCurvature.pd 0 (classicalWave m hm f) (spacetimePoint 0 x) = π₀ x :=
      (classicalWaveTimeDerivSlice_apply m hm f 0 x).symm
    have h1 : CoordinateCurvature.pd (0 : Fin 3).succ (classicalWave m hm f) (spacetimePoint 0 x) =
        dφ 0 x :=
      (classicalWaveDerivSlice_apply m hm f 0 (0 : Fin 3).succ x).symm
    have h2 : CoordinateCurvature.pd (1 : Fin 3).succ (classicalWave m hm f) (spacetimePoint 0 x) =
        dφ 1 x :=
      (classicalWaveDerivSlice_apply m hm f 0 (1 : Fin 3).succ x).symm
    have h3 : CoordinateCurvature.pd (2 : Fin 3).succ (classicalWave m hm f) (spacetimePoint 0 x) =
        dφ 2 x :=
      (classicalWaveDerivSlice_apply m hm f 0 (2 : Fin 3).succ x).symm
    have hφ : classicalWave m hm f (spacetimePoint 0 x) = φ₀ x :=
      (classicalWaveSlice_apply m hm f 0 x).symm
    have hmφ : mφ x = (2 * Real.pi * m) * φ₀ x := rfl
    rw [h0, h1, h2, h3, hφ, hmφ]
    ring
  simp_rw [hpoint]
  have hi_pi0 : Integrable (fun x : PauliJordan.Momentum => π₀ x ^ 2) :=
    integrable_real_sq_schwartz π₀
  have hi_d0 : Integrable (fun x : PauliJordan.Momentum => dφ 0 x ^ 2) :=
    integrable_real_sq_schwartz (dφ 0)
  have hi_d1 : Integrable (fun x : PauliJordan.Momentum => dφ 1 x ^ 2) :=
    integrable_real_sq_schwartz (dφ 1)
  have hi_d2 : Integrable (fun x : PauliJordan.Momentum => dφ 2 x ^ 2) :=
    integrable_real_sq_schwartz (dφ 2)
  have hi_m0 : Integrable (fun x : PauliJordan.Momentum => mφ x ^ 2) :=
    integrable_real_sq_schwartz mφ
  have hi_d01 : Integrable (fun x : PauliJordan.Momentum => dφ 0 x ^ 2 + dφ 1 x ^ 2) :=
    hi_d0.add hi_d1
  have hi_d012 : Integrable (fun x : PauliJordan.Momentum =>
      dφ 0 x ^ 2 + dφ 1 x ^ 2 + dφ 2 x ^ 2) := hi_d01.add hi_d2
  have hi_rest : Integrable (fun x : PauliJordan.Momentum =>
      (dφ 0 x ^ 2 + dφ 1 x ^ 2 + dφ 2 x ^ 2) + mφ x ^ 2) := hi_d012.add hi_m0
  rw [integral_const_mul,
    integral_add hi_pi0 hi_rest, integral_add hi_d012 hi_m0,
    integral_add hi_d01 hi_d2, integral_add hi_d0 hi_d1,
    integral_real_sq_of_fourierInv π₀ _ (ofReal_timeDerivSliceZero_eq_fourierInv m hm f),
    integral_real_sq_of_fourierInv (dφ 0) _ (ofReal_gradSliceZero_eq_fourierInv m hm f 0),
    integral_real_sq_of_fourierInv (dφ 1) _ (ofReal_gradSliceZero_eq_fourierInv m hm f 1),
    integral_real_sq_of_fourierInv (dφ 2) _ (ofReal_gradSliceZero_eq_fourierInv m hm f 2),
    integral_real_sq_of_fourierInv mφ _ (ofReal_massSliceZero_eq_fourierInv m hm f)]
  have hi_pi := integrable_norm_sq_schwartz (classicalWavePi0Hat m hm f)
  have hi_g0 := integrable_norm_sq_schwartz (classicalWaveGradHat m hm f 0)
  have hi_g1 := integrable_norm_sq_schwartz (classicalWaveGradHat m hm f 1)
  have hi_g2 := integrable_norm_sq_schwartz (classicalWaveGradHat m hm f 2)
  have hi_m := integrable_norm_sq_schwartz (classicalWaveMassHat m hm f)
  have hi_g01 : Integrable (fun p : PauliJordan.Momentum =>
      ‖classicalWaveGradHat m hm f 0 p‖ ^ 2 + ‖classicalWaveGradHat m hm f 1 p‖ ^ 2) :=
    hi_g0.add hi_g1
  have hi_g012 : Integrable (fun p : PauliJordan.Momentum =>
      ‖classicalWaveGradHat m hm f 0 p‖ ^ 2 + ‖classicalWaveGradHat m hm f 1 p‖ ^ 2 +
        ‖classicalWaveGradHat m hm f 2 p‖ ^ 2) := hi_g01.add hi_g2
  have hi_g012m : Integrable (fun p : PauliJordan.Momentum =>
      ‖classicalWaveGradHat m hm f 0 p‖ ^ 2 + ‖classicalWaveGradHat m hm f 1 p‖ ^ 2 +
        ‖classicalWaveGradHat m hm f 2 p‖ ^ 2 + ‖classicalWaveMassHat m hm f p‖ ^ 2) :=
    hi_g012.add hi_m
  rw [← integral_add hi_g0 hi_g1, ← integral_add hi_g01 hi_g2,
    ← integral_add hi_g012 hi_m, ← integral_add hi_pi hi_g012m]
  have hcombine : (∫ p : PauliJordan.Momentum,
      ‖classicalWavePi0Hat m hm f p‖ ^ 2 +
        (‖classicalWaveGradHat m hm f 0 p‖ ^ 2 + ‖classicalWaveGradHat m hm f 1 p‖ ^ 2 +
          ‖classicalWaveGradHat m hm f 2 p‖ ^ 2 + ‖classicalWaveMassHat m hm f p‖ ^ 2)) =
      2 * (canonicalWaveScale * Real.pi) ^ 2 *
        ∫ p : PauliJordan.Momentum,
          (‖massShellRestrictionFn m hm f p‖ ^ 2 + ‖massShellRestrictionFn m hm f (-p)‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [classicalWavePi0Hat_apply, classicalWaveGradHat_apply, classicalWaveGradHat_apply,
      classicalWaveGradHat_apply, classicalWaveMassHat_apply]
    simp only [coordDivOmega, massDivOmega, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hdisp : (p 0 / onShellEnergy m hm p) ^ 2 + (p 1 / onShellEnergy m hm p) ^ 2 +
        (p 2 / onShellEnergy m hm p) ^ 2 + (m / onShellEnergy m hm p) ^ 2 = 1 := by
      have hωsq := onShellEnergy_sq m hm p
      have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Fin.sum_univ_three]
      have hω : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
      rw [hnorm] at hωsq
      field_simp [hω]
      linarith
    have hpar : ‖starRingEnd ℂ (massShellRestrictionFn m hm f p) +
          massShellRestrictionFn m hm f (-p)‖ ^ 2 +
        ‖starRingEnd ℂ (massShellRestrictionFn m hm f p) -
          massShellRestrictionFn m hm f (-p)‖ ^ 2 =
        2 * (‖massShellRestrictionFn m hm f p‖ ^ 2 + ‖massShellRestrictionFn m hm f (-p)‖ ^ 2) := by
      have h := parallelogram_law_with_norm (𝕜 := ℝ)
        (starRingEnd ℂ (massShellRestrictionFn m hm f p)) (massShellRestrictionFn m hm f (-p))
      have hst : ‖starRingEnd ℂ (massShellRestrictionFn m hm f p)‖ =
          ‖massShellRestrictionFn m hm f p‖ := Complex.norm_conj _
      rw [hst] at h
      linarith
    calc
      _ = (canonicalWaveScale * Real.pi) ^ 2 *
            (‖starRingEnd ℂ (massShellRestrictionFn m hm f p) +
              massShellRestrictionFn m hm f (-p)‖ ^ 2 +
              ((p 0 / onShellEnergy m hm p) ^ 2 + (p 1 / onShellEnergy m hm p) ^ 2 +
                (p 2 / onShellEnergy m hm p) ^ 2 + (m / onShellEnergy m hm p) ^ 2) *
              ‖starRingEnd ℂ (massShellRestrictionFn m hm f p) -
                massShellRestrictionFn m hm f (-p)‖ ^ 2) := by
          simp only [mul_pow, sq_abs]
          ring
      _ = (canonicalWaveScale * Real.pi) ^ 2 *
            (‖starRingEnd ℂ (massShellRestrictionFn m hm f p) +
              massShellRestrictionFn m hm f (-p)‖ ^ 2 +
              ‖starRingEnd ℂ (massShellRestrictionFn m hm f p) -
                massShellRestrictionFn m hm f (-p)‖ ^ 2) := by rw [hdisp, one_mul]
      _ = 2 * (canonicalWaveScale * Real.pi) ^ 2 *
            (‖massShellRestrictionFn m hm f p‖ ^ 2 + ‖massShellRestrictionFn m hm f (-p)‖ ^ 2) := by
          rw [hpar]; ring
  rw [hcombine]
  have hintF : Integrable (fun p : PauliJordan.Momentum =>
      ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
    have h := integrable_norm_sq_schwartz (massShellRestrictionSchwartz m hm f)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [massShellRestrictionSchwartz_eq]
  have hintFneg : Integrable (fun p : PauliJordan.Momentum =>
      ‖massShellRestrictionFn m hm f (-p)‖ ^ 2) := by
    have h := integrable_norm_sq_schwartz (classicalWaveFneg m hm f)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [classicalWaveFneg_apply]
  rw [integral_add hintF hintFneg,
    integral_neg_eq_self (fun p : PauliJordan.Momentum => ‖massShellRestrictionFn m hm f p‖ ^ 2)
      volume]
  have hc2 : canonicalWaveScale ^ 2 = 1 / (2 * Real.pi) := canonicalWaveScale_sq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    (1 / 2 : ℝ) * (2 * (canonicalWaveScale * Real.pi) ^ 2 *
        ((∫ p, ‖massShellRestrictionFn m hm f p‖ ^ 2) +
          ∫ p, ‖massShellRestrictionFn m hm f p‖ ^ 2))
      = 2 * canonicalWaveScale ^ 2 * Real.pi ^ 2 *
          ∫ p, ‖massShellRestrictionFn m hm f p‖ ^ 2 := by ring
    _ = Real.pi * ∫ p, ‖massShellRestrictionFn m hm f p‖ ^ 2 := by
        rw [hc2]
        field_simp [hpi]

theorem classicalWave_totalEnergy_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      wedgeShiftEnergyFlux m hm ![0, 1, 0, 0] f := by
  rw [classicalWave_totalEnergy_eq_massShell, wedgeShiftEnergyFlux,
    integral_massShell_real_eq_density]
  simp_rw [invTwoOmega]
  have hfun : (fun p : PauliJordan.Momentum =>
      (1 / (2 * onShellEnergy m hm p)) *
        ((![0, 1, 0, 0] (1 : Fin 4) * onShellEnergy m hm p + ![0, 1, 0, 0] (0 : Fin 4) * p 0) *
          ‖massShellRestrictionFn m hm f p‖ ^ 2)) =
      fun p => (1 / 2 : ℝ) * ‖massShellRestrictionFn m hm f p‖ ^ 2 := by
    funext p
    have hω : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    field_simp [hω]
  rw [hfun, integral_const_mul]
  ring

theorem classicalWave_totalMomentum_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 1 =
      wedgeShiftEnergyFlux m hm ![1, 0, 0, 0] f := by
  let π₀ := classicalWaveTimeDerivSlice m hm f 0
  let d₀φ := PauliJordan.spatialCoordinateDeriv 0 (classicalWaveSlice m hm f 0)
  have hpoint (x : PauliJordan.Momentum) :
      classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 1 = π₀ x * d₀φ x := by
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, classicalWaveStressEnergy_zero_succ]
    rw [← classicalWaveTimeDerivSlice_apply m hm f 0 x,
      ← classicalWaveDerivSlice_apply m hm f 0 (0 : Fin 3).succ x]
    rfl
  simp_rw [hpoint]
  rw [integral_real_mul_of_fourierInv π₀ d₀φ _ _
    (ofReal_timeDerivSliceZero_eq_fourierInv m hm f)
    (ofReal_gradSliceZero_eq_fourierInv m hm f 0),
    re_integral_eq
      (integrable_conj_mul_schwartz (classicalWavePi0Hat m hm f) (classicalWaveGradHat m hm f 0))]
  have hre_pt (p : PauliJordan.Momentum) :
      (starRingEnd ℂ (classicalWavePi0Hat m hm f p) * classicalWaveGradHat m hm f 0 p).re =
        (canonicalWaveScale * Real.pi) ^ 2 * (p 0 / onShellEnergy m hm p) *
          (‖massShellRestrictionFn m hm f p‖ ^ 2 - ‖massShellRestrictionFn m hm f (-p)‖ ^ 2) := by
    rw [classicalWavePi0Hat_apply, classicalWaveGradHat_apply, coordDivOmega]
    set a : ℂ := starRingEnd ℂ (massShellRestrictionFn m hm f p)
    set b : ℂ := massShellRestrictionFn m hm f (-p)
    have hmul :
        starRingEnd ℂ (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * (a + b)) *
          (((canonicalWaveScale * Real.pi * (p 0 / onShellEnergy m hm p) : ℝ) : ℂ) * (a - b)) =
        ((((canonicalWaveScale * Real.pi) ^ 2 * (p 0 / onShellEnergy m hm p) : ℝ) : ℂ)) *
          (starRingEnd ℂ (a + b) * (a - b)) := by
      rw [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hdiff : (starRingEnd ℂ (a + b) * (a - b)).re = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
      have hexp : starRingEnd ℂ (a + b) * (a - b) =
          (starRingEnd ℂ a * a - starRingEnd ℂ b * b) +
            (starRingEnd ℂ b * a - starRingEnd ℂ a * b) := by
        rw [map_add]; ring
      rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re,
        Complex.conj_mul', Complex.conj_mul']
      have hcross : (starRingEnd ℂ b * a).re = (starRingEnd ℂ a * b).re := by
        have hc := congrArg Complex.re (show starRingEnd ℂ (starRingEnd ℂ a * b) =
          starRingEnd ℂ b * a by rw [map_mul, Complex.conj_conj, mul_comm])
        simpa only [Complex.conj_re] using hc.symm
      rw [hcross, sub_self, add_zero]
      norm_cast
    rw [hdiff]
    have ha : ‖a‖ = ‖massShellRestrictionFn m hm f p‖ := Complex.norm_conj _
    rw [ha]
  change 2 * Real.pi *
      (∫ p : PauliJordan.Momentum,
        (starRingEnd ℂ (classicalWavePi0Hat m hm f p) * classicalWaveGradHat m hm f 0 p).re) = _
  simp_rw [hre_pt]
  have hint_fn (g : SchwartzMap PauliJordan.Momentum ℂ) :
      Integrable (fun p : PauliJordan.Momentum => (p 0 / onShellEnergy m hm p) * ‖g p‖ ^ 2) := by
    refine (integrable_norm_sq_schwartz g).bdd_mul (c := 1) ?_ ?_
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).div
        (onShellEnergy_contDiff m hm).continuous
        (fun p => (onShellEnergy_pos m hm p).ne')).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (onShellEnergy_pos m hm p),
        div_le_one (onShellEnergy_pos m hm p)]
      have hp0 : |p 0| ≤ ‖p‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 3)
      have hpω : ‖p‖ ≤ onShellEnergy m hm p := by
        have hd := onShellEnergy_sq m hm p
        have hω := onShellEnergy_pos m hm p
        nlinarith [sq_nonneg m, norm_nonneg p]
      exact hp0.trans hpω
  have hint1 : Integrable (fun p : PauliJordan.Momentum =>
      (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
    refine (hint_fn (massShellRestrictionSchwartz m hm f)).congr
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [massShellRestrictionSchwartz_eq]
  have hint2 : Integrable (fun p : PauliJordan.Momentum =>
      (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f (-p)‖ ^ 2) := by
    refine (hint_fn (classicalWaveFneg m hm f)).congr
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [classicalWaveFneg_apply]
  have hsplit : (∫ p : PauliJordan.Momentum,
      (p 0 / onShellEnergy m hm p) *
        (‖massShellRestrictionFn m hm f p‖ ^ 2 - ‖massShellRestrictionFn m hm f (-p)‖ ^ 2)) =
      (∫ p : PauliJordan.Momentum,
        (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f p‖ ^ 2) -
      (∫ p : PauliJordan.Momentum,
        (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f (-p)‖ ^ 2) := by
    simp_rw [mul_sub]
    exact integral_sub hint1 hint2
  have hneg : (∫ p : PauliJordan.Momentum,
      (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f (-p)‖ ^ 2) =
      -(∫ p : PauliJordan.Momentum,
        (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
    rw [← integral_neg, ← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
    simp only [PiLp.neg_apply, hω, neg_neg, neg_div, neg_mul]
  have hcomb : (∫ p : PauliJordan.Momentum,
      (canonicalWaveScale * Real.pi) ^ 2 * (p 0 / onShellEnergy m hm p) *
        (‖massShellRestrictionFn m hm f p‖ ^ 2 - ‖massShellRestrictionFn m hm f (-p)‖ ^ 2)) =
      (canonicalWaveScale * Real.pi) ^ 2 *
        (2 * ∫ p : PauliJordan.Momentum,
          (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
    have hrw : (fun p : PauliJordan.Momentum =>
        (canonicalWaveScale * Real.pi) ^ 2 * (p 0 / onShellEnergy m hm p) *
          (‖massShellRestrictionFn m hm f p‖ ^ 2 - ‖massShellRestrictionFn m hm f (-p)‖ ^ 2)) =
        fun p => (canonicalWaveScale * Real.pi) ^ 2 *
          ((p 0 / onShellEnergy m hm p) *
            (‖massShellRestrictionFn m hm f p‖ ^ 2 -
              ‖massShellRestrictionFn m hm f (-p)‖ ^ 2)) := by
      funext p; ring
    rw [hrw, integral_const_mul, hsplit, hneg]
    ring
  rw [show (∫ p : PauliJordan.Momentum,
      (canonicalWaveScale * Real.pi) ^ 2 * (p 0 / onShellEnergy m hm p) *
        (‖massShellRestrictionFn m hm f p‖ ^ 2 - ‖massShellRestrictionFn m hm f (-p)‖ ^ 2)) =
      (canonicalWaveScale * Real.pi) ^ 2 *
        (2 * ∫ p : PauliJordan.Momentum,
          (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f p‖ ^ 2) from hcomb]
  rw [wedgeShiftEnergyFlux, integral_massShell_real_eq_density]
  simp_rw [invTwoOmega]
  have hrhs_fn : (fun p : PauliJordan.Momentum =>
      (1 / (2 * onShellEnergy m hm p)) *
        ((![1, 0, 0, 0] (1 : Fin 4) * onShellEnergy m hm p + ![1, 0, 0, 0] (0 : Fin 4) * p 0) *
          ‖massShellRestrictionFn m hm f p‖ ^ 2)) =
      fun p => (1 / 2 : ℝ) * ((p 0 / onShellEnergy m hm p) *
        ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
    funext p
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
    ring
  rw [hrhs_fn, integral_const_mul]
  have hc2 : canonicalWaveScale ^ 2 = 1 / (2 * Real.pi) := canonicalWaveScale_sq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    2 * Real.pi * ((canonicalWaveScale * Real.pi) ^ 2 *
        (2 * ∫ p, (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f p‖ ^ 2))
      = 4 * canonicalWaveScale ^ 2 * Real.pi ^ 3 *
          ∫ p, (p 0 / onShellEnergy m hm p) * ‖massShellRestrictionFn m hm f p‖ ^ 2 := by ring
    _ = 4 * Real.pi ^ 2 *
          ((1 / 2 : ℝ) * ∫ p, (p 0 / onShellEnergy m hm p) *
            ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
        rw [hc2]
        field_simp [hpi]

theorem wedgeShiftEnergyFlux_eq_stressEnergy_integral (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    wedgeShiftEnergyFlux m hm v f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          (v 1 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 +
            v 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 1) := by
  have hi00 : Integrable (fun x : PauliJordan.Momentum =>
      classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) := by
    have h := (classicalWaveStressEnergySlice m hm f 0 0 0).integrable (μ := volume)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    exact classicalWaveStressEnergySlice_apply m hm f 0 0 0 x
  have hi01 : Integrable (fun x : PauliJordan.Momentum =>
      classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 1) := by
    have h := (classicalWaveStressEnergySlice m hm f 0 0 1).integrable (μ := volume)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    exact classicalWaveStressEnergySlice_apply m hm f 0 0 1 x
  have hint_en : Integrable (fun p : PauliJordan.Momentum =>
      onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2) (massShellMeasure m hm) := by
    have h := (PauliJordan.energy_norm_mul_integrable m hm
        (massShellRestrictionSchwartz m hm f)).bdd_mul
      (c := SchwartzMap.seminorm ℝ 0 0 (massShellRestrictionSchwartz m hm f))
      (massShellRestrictionSchwartz m hm f).continuous.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        have hb := SchwartzMap.le_seminorm ℝ 0 0 (massShellRestrictionSchwartz m hm f) p
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
          abs_norm] using hb)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [massShellRestrictionSchwartz_eq]
    ring
  have hint_p0 : Integrable (fun p : PauliJordan.Momentum =>
      p 0 * ‖massShellRestrictionFn m hm f p‖ ^ 2) (massShellMeasure m hm) := by
    refine hint_en.mono'
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).mul
        ((massShellRestrictionFn_continuous m hm f).norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg ‖massShellRestrictionFn m hm f p‖)]
    have hp0 : |p 0| ≤ ‖p‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 3)
    have hpω : ‖p‖ ≤ onShellEnergy m hm p := by
      have hd := onShellEnergy_sq m hm p
      have hω := onShellEnergy_pos m hm p
      nlinarith [sq_nonneg m, norm_nonneg p]
    exact mul_le_mul_of_nonneg_right (hp0.trans hpω) (sq_nonneg _)
  have hflux_lin : wedgeShiftEnergyFlux m hm v f =
      v 1 * wedgeShiftEnergyFlux m hm ![0, 1, 0, 0] f +
        v 0 * wedgeShiftEnergyFlux m hm ![1, 0, 0, 0] f := by
    simp only [wedgeShiftEnergyFlux, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero, zero_add]
    have hsplit : (∫ p : PauliJordan.Momentum,
        (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2
        ∂(massShellMeasure m hm)) =
        v 1 * (∫ p, onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2
          ∂(massShellMeasure m hm)) +
        v 0 * (∫ p, p 0 * ‖massShellRestrictionFn m hm f p‖ ^ 2 ∂(massShellMeasure m hm)) := by
      have hfun : (fun p : PauliJordan.Momentum =>
          (v 1 * onShellEnergy m hm p + v 0 * p 0) * ‖massShellRestrictionFn m hm f p‖ ^ 2) =
          fun p => v 1 * (onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖ ^ 2) +
            v 0 * (p 0 * ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
        funext p; ring
      rw [hfun, integral_add (hint_en.const_mul _) (hint_p0.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hsplit]
    ring
  rw [hflux_lin, ← classicalWave_totalEnergy_eq, ← classicalWave_totalMomentum_eq,
    integral_add (hi00.const_mul (v 1)) (hi01.const_mul (v 0)),
    integral_const_mul, integral_const_mul]
  ring

theorem classicalWave_ne_zero_iff_restriction_ne_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    (∃ x : MinkowskiSpace, classicalWave m hm f x ≠ 0) ↔
      massShellRestriction m hm f ≠ 0 := by
  constructor
  · intro ⟨x, hx⟩ h0
    apply hx
    have h0' : (massShellRestrictionFn_memLp m hm f).toLp (massShellRestrictionFn m hm f) =
        (0 : Lp ℂ 2 (massShellMeasure m hm)) := h0
    have hae : massShellRestrictionFn m hm f =ᵐ[massShellMeasure m hm] 0 := by
      filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (massShellMeasure m hm)] with p hp1 hp0
      have hEq : (((massShellRestrictionFn_memLp m hm f).toLp
          (massShellRestrictionFn m hm f) : Lp ℂ 2 (massShellMeasure m hm)) p) =
          ((0 : Lp ℂ 2 (massShellMeasure m hm)) p) :=
        congrFun
          (congrArg (fun u : Lp ℂ 2 (massShellMeasure m hm) => (u : PauliJordan.Momentum → ℂ)) h0')
          p
      exact hp1.symm.trans (hEq.trans hp0)
    have hF0 : classicalWaveFourier m hm f x = 0 := by
      rw [classicalWaveFourier]
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with p hp
      change Complex.exp _ * starRingEnd ℂ (massShellRestrictionFn m hm f p) = 0
      rw [hp, Pi.zero_apply, map_zero, mul_zero]
    rw [classicalWave, hF0, Complex.zero_im, mul_zero, mul_zero]
  · intro hne
    by_contra h
    push Not at h
    apply hne
    have hfun : classicalWave m hm f = fun _ => 0 := funext h
    have hT0 (x : PauliJordan.Momentum) :
        classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 = 0 := by
      rw [classicalWaveStressEnergy_zero_zero, hfun]
      have hpd (a : Fin 4) : CoordinateCurvature.pd a (fun _ : MinkowskiSpace => (0 : ℝ))
          (spacetimePoint 0 x) = 0 := by
        rw [CoordinateCurvature.pd, (hasFDerivAt_const (0 : ℝ) (spacetimePoint 0 x)).fderiv]
        rfl
      simp [hpd]
    have hE := classicalWave_totalEnergy_eq_massShell m hm f
    simp_rw [hT0] at hE
    rw [integral_zero] at hE
    have hint0 : ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm f p‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hE.symm with hpi | hi
      · exact (Real.pi_ne_zero hpi).elim
      · exact hi
    have hintF : Integrable (fun p : PauliJordan.Momentum =>
        ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
      refine (integrable_norm_sq_schwartz (massShellRestrictionSchwartz m hm f)).congr
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [massShellRestrictionSchwartz_eq]
    have hae : (fun p : PauliJordan.Momentum => ‖massShellRestrictionFn m hm f p‖ ^ 2) =ᵐ[volume]
        0 :=
      (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) hintF).mp hint0
    have heq := Measure.eq_of_ae_eq hae
      ((massShellRestrictionFn_continuous m hm f).norm.pow 2) continuous_const
    have hfn0 (p : PauliJordan.Momentum) : massShellRestrictionFn m hm f p = 0 := by
      have hp : ‖massShellRestrictionFn m hm f p‖ ^ 2 = 0 := by
        simpa only [Pi.zero_apply] using congrFun heq p
      have hnorm0 : ‖massShellRestrictionFn m hm f p‖ = 0 := by
        nlinarith [norm_nonneg (massShellRestrictionFn m hm f p)]
      exact norm_eq_zero.mp hnorm0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [PauliJordan.restriction_inner_eq_integral]
    simp only [hfn0, map_zero, mul_zero, integral_zero]

private theorem im_conj_mul_fderiv_real_mul
    (G h : SchwartzMap PauliJordan.Momentum ℂ)
    (c₀ : ℂ) (hc₀ : starRingEnd ℂ c₀ * c₀ = 1)
    (r : PauliJordan.Momentum → ℝ) (p : PauliJordan.Momentum)
    (hr : DifferentiableAt ℝ r p)
    (hEq : ∀ q : PauliJordan.Momentum, G q = c₀ * ((r q : ℝ) : ℂ) * h q) :
    (starRingEnd ℂ (G p) *
        fderiv ℝ (G : PauliJordan.Momentum → ℂ) p
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).im =
      r p ^ 2 *
        (starRingEnd ℂ (h p) *
          fderiv ℝ (h : PauliJordan.Momentum → ℂ) p
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).im := by
  let e₀ : PauliJordan.Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have h1 : HasFDerivAt (fun q : PauliJordan.Momentum => c₀ * ((r q : ℝ) : ℂ))
      (c₀ • (Complex.ofRealCLM.comp (fderiv ℝ r p))) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p hr.hasFDerivAt).const_mul c₀
  have h2 : HasFDerivAt (h : PauliJordan.Momentum → ℂ)
      (fderiv ℝ (h : PauliJordan.Momentum → ℂ) p) p :=
    (h.smooth'.differentiable (by simp) p).hasFDerivAt
  have hmul := h1.fun_mul h2
  have hGfun : (G : PauliJordan.Momentum → ℂ) = fun q => (c₀ * ((r q : ℝ) : ℂ)) * h q :=
    funext hEq
  have hfd : fderiv ℝ (G : PauliJordan.Momentum → ℂ) p e₀ =
      c₀ * ((r p : ℝ) : ℂ) * fderiv ℝ (h : PauliJordan.Momentum → ℂ) p e₀ +
        c₀ * ((fderiv ℝ r p e₀ : ℝ) : ℂ) * h p := by
    rw [hGfun, hmul.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  rw [hfd, hEq p]
  have hprod :
      starRingEnd ℂ (c₀ * ((r p : ℝ) : ℂ) * h p) *
          (c₀ * ((r p : ℝ) : ℂ) * fderiv ℝ (h : PauliJordan.Momentum → ℂ) p e₀ +
            c₀ * ((fderiv ℝ r p e₀ : ℝ) : ℂ) * h p) =
        (((r p ^ 2 : ℝ) : ℂ)) *
            (starRingEnd ℂ (h p) * fderiv ℝ (h : PauliJordan.Momentum → ℂ) p e₀) +
          (((r p * fderiv ℝ r p e₀ * ‖h p‖ ^ 2 : ℝ) : ℂ)) := by
    have hst : starRingEnd ℂ (h p) * h p = ((‖h p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; norm_cast
    simp only [map_mul, Complex.conj_ofReal]
    calc
      starRingEnd ℂ c₀ * ((r p : ℝ) : ℂ) * starRingEnd ℂ (h p) *
          (c₀ * ((r p : ℝ) : ℂ) * fderiv ℝ (h : PauliJordan.Momentum → ℂ) p e₀ +
            c₀ * ((fderiv ℝ r p e₀ : ℝ) : ℂ) * h p)
        = (starRingEnd ℂ c₀ * c₀) * (((r p : ℝ) : ℂ) ^ 2) *
            (starRingEnd ℂ (h p) * fderiv ℝ (h : PauliJordan.Momentum → ℂ) p e₀) +
          (starRingEnd ℂ c₀ * c₀) * (((r p : ℝ) : ℂ) * ((fderiv ℝ r p e₀ : ℝ) : ℂ)) *
            (starRingEnd ℂ (h p) * h p) := by ring
      _ = (((r p ^ 2 : ℝ) : ℂ)) *
            (starRingEnd ℂ (h p) * fderiv ℝ (h : PauliJordan.Momentum → ℂ) p e₀) +
          (((r p * fderiv ℝ r p e₀ * ‖h p‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hc₀, hst]
          push_cast
          ring
  rw [hprod, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private theorem fourierInv_coordMul_coordDeriv_local (μ ν : Fin 4) (hμν : μ ≠ ν)
    (f : SchwartzSpace4) (ξ : PauliJordan.Position) :
    fourierInv (toComplexSchwartz (coordMul μ (PauliJordan.coordinateDeriv ν f))) ξ =
      -(ξ ν : ℂ) *
        fderiv ℝ (fourierInv (toComplexSchwartz f) : PauliJordan.Position → ℂ) ξ
          (EuclideanSpace.single μ (1 : ℝ)) := by
  let g : SchwartzMap PauliJordan.Position ℂ := toComplexSchwartz f
  let eμ : PauliJordan.Position := EuclideanSpace.single μ (1 : ℝ)
  let eν : PauliJordan.Position := EuclideanSpace.single ν (1 : ℝ)
  have htgμ : (fun x : PauliJordan.Position => inner ℝ x eμ).HasTemperateGrowth :=
    ((innerSL ℝ).flip eμ).hasTemperateGrowth
  have htgν : (fun x : PauliJordan.Position => inner ℝ x eν).HasTemperateGrowth :=
    ((innerSL ℝ).flip eν).hasTemperateGrowth
  have hleft : toComplexSchwartz (coordMul μ (PauliJordan.coordinateDeriv ν f)) =
      SchwartzMap.smulLeftCLM ℂ (fun x : PauliJordan.Position => inner ℝ x eμ)
        (LineDeriv.lineDerivOp eν g) := by
    ext x
    have hi : inner ℝ x eμ = x μ := by
      simpa only [eμ, one_mul, conj_trivial] using EuclideanSpace.inner_single_right μ (1 : ℝ) x
    change ((coordMul μ (PauliJordan.coordinateDeriv ν f) x : ℝ) : ℂ) = _
    rw [coordMul_apply, SchwartzMap.smulLeftCLM_apply_apply htgμ, hi, Complex.real_smul,
      Complex.ofReal_mul]
    congr 1
    have h1 := congrFun (congrArg DFunLike.coe (PauliJordan.toComplex_lineDeriv eν f)) x
    exact h1
  have hline := congrFun (congrArg DFunLike.coe
    (SchwartzMap.lineDerivOp_fourierInv_eq (LineDeriv.lineDerivOp eν g) eμ)) ξ
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, FourierTransform.fourierInv_smul,
    smul_apply, smul_eq_mul, ← hleft] at hline
  have hfun : (fourierInv (LineDeriv.lineDerivOp eν g) : PauliJordan.Position → ℂ) =
      fun ζ => (-(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ)) * fourierInv g ζ := by
    funext ζ
    rw [SchwartzMap.fourierInv_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply htgν, smul_eq_mul, Complex.real_smul]
    have hi : inner ℝ ζ eν = ζ ν := by
      simpa only [eν, one_mul, conj_trivial] using EuclideanSpace.inner_single_right ν (1 : ℝ) ζ
    rw [hi]
    ring
  have hfd : fderiv ℝ (fourierInv (LineDeriv.lineDerivOp eν g) : PauliJordan.Position → ℂ) ξ eμ =
      (-(2 * (Real.pi : ℂ) * Complex.I) * (ξ ν : ℂ)) *
        fderiv ℝ (fourierInv g : PauliJordan.Position → ℂ) ξ eμ := by
    rw [hfun]
    have h1 : HasFDerivAt (fun ζ : PauliJordan.Position =>
          -(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ))
        ((-(2 * (Real.pi : ℂ) * Complex.I)) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj ν))) ξ :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj ν)).hasFDerivAt.const_mul _
    have h2 : HasFDerivAt (fourierInv g : PauliJordan.Position → ℂ)
        (fderiv ℝ (fourierInv g : PauliJordan.Position → ℂ) ξ) ξ :=
      ((fourierInv g).smooth'.differentiable (by simp) ξ).hasFDerivAt
    have happ := congrArg (fun L : PauliJordan.Position →L[ℝ] ℂ => L eμ) (h1.mul h2).fderiv
    change fderiv ℝ (fun ζ : PauliJordan.Position =>
        -(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ) * fourierInv g ζ) ξ eμ =
      (-(2 * (Real.pi : ℂ) * Complex.I) * (ξ ν : ℂ)) *
        fderiv ℝ (fourierInv g : PauliJordan.Position → ℂ) ξ eμ +
      fourierInv g ξ * ((-(2 * (Real.pi : ℂ) * Complex.I)) * ((eμ ν : ℝ) : ℂ)) at happ
    have heμ : eμ ν = 0 := by simp [eμ, hμν.symm]
    rw [heμ] at happ
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using happ
  rw [hfd] at hline
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  apply mul_left_cancel₀ hc
  linear_combination -hline

private theorem restriction_boostDerivTestFn_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : PauliJordan.Momentum) :
    massShellRestrictionFn m hm (boostDerivTestFn f) p =
      -((onShellEnergy m hm p : ℝ) : ℂ) *
        fderiv ℝ (massShellRestrictionSchwartz m hm f : PauliJordan.Momentum → ℂ) p
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  let ξ : PauliJordan.Position := massShellEmbed m hm p
  let e₀ : PauliJordan.Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have htoC : toComplexSchwartz (boostDerivTestFn f) =
      toComplexSchwartz (coordMul 1 (PauliJordan.coordinateDeriv 0 f)) +
        toComplexSchwartz (coordMul 0 (PauliJordan.coordinateDeriv 1 f)) := by
    ext x
    change ((coordMul 1 (PauliJordan.coordinateDeriv 0 f) x +
      coordMul 0 (PauliJordan.coordinateDeriv 1 f) x : ℝ) : ℂ) = _
    rw [Complex.ofReal_add]
    rfl
  have hboost : massShellRestrictionFn m hm (boostDerivTestFn f) p =
      -(fderiv ℝ (fourierInv (toComplexSchwartz f) : PauliJordan.Position → ℂ) ξ
          (WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0])) := by
    unfold massShellRestrictionFn
    rw [htoC, FourierTransform.fourierInv_add, add_apply,
      fourierInv_coordMul_coordDeriv_local 1 0 (by decide) f ξ,
      fourierInv_coordMul_coordDeriv_local 0 1 (by decide) f ξ]
    have hv : (WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0] : PauliJordan.Position) =
        ξ 1 • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
          ξ 0 • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    ring
  have hω_deriv : fderiv ℝ (onShellEnergy m hm) p e₀ = p 0 / onShellEnergy m hm p := by
    have hnorm : HasFDerivAt (fun q : PauliJordan.Momentum => ‖q‖ ^ 2 + m ^ 2)
        ((2 : ℕ) • innerSL ℝ p) p := by
      simpa only [add_zero] using
        (hasStrictFDerivAt_norm_sq p).hasFDerivAt.fun_add (hasFDerivAt_const (m ^ 2) p)
    have hsq := (Real.hasDerivAt_sqrt (by positivity : ‖p‖ ^ 2 + m ^ 2 ≠ 0)).comp_hasFDerivAt
      p hnorm
    have happ := congrArg (fun L : PauliJordan.Momentum →L[ℝ] ℝ => L e₀) hsq.fderiv
    change fderiv ℝ (onShellEnergy m hm) p e₀ =
      (1 / (2 * onShellEnergy m hm p)) * ((2 : ℕ) • inner ℝ p e₀) at happ
    have hi : inner ℝ p e₀ = p 0 := by
      simpa only [e₀, one_mul, conj_trivial] using EuclideanSpace.inner_single_right 0 (1 : ℝ) p
    rw [happ, hi, nsmul_eq_mul, Nat.cast_ofNat]
    have hω : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
    field_simp [hω]
  have hembed_deriv : fderiv ℝ (massShellEmbed m hm) p e₀ =
      (1 / onShellEnergy m hm p) • (WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0] : PauliJordan.Position) := by
    have hcoord (i : Fin 4) :
        (fderiv ℝ (massShellEmbed m hm) p e₀) i =
          ((1 / onShellEnergy m hm p) •
            (WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0] : PauliJordan.Position)) i := by
      have hd := ((EuclideanSpace.proj i).hasFDerivAt.comp p
        ((massShellEmbed_contDiff m hm).differentiable (by simp) p).hasFDerivAt).fderiv
      have happ := congrArg (fun L : PauliJordan.Momentum →L[ℝ] ℝ => L e₀) hd
      simp only [ContinuousLinearMap.comp_apply] at happ
      change (EuclideanSpace.proj i) (fderiv ℝ (massShellEmbed m hm) p e₀) = _
      rw [← happ]
      fin_cases i
      · change fderiv ℝ (onShellEnergy m hm) p e₀ = (1 / onShellEnergy m hm p) * (p 0)
        rw [hω_deriv]
        ring
      · change fderiv ℝ (EuclideanSpace.proj (0 : Fin 3)) p e₀ =
            (1 / onShellEnergy m hm p) * onShellEnergy m hm p
        rw [ContinuousLinearMap.fderiv]
        have hω : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
        change e₀ 0 = (1 / onShellEnergy m hm p) * onShellEnergy m hm p
        simp only [e₀, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
        field_simp [hω]
      · change fderiv ℝ (EuclideanSpace.proj (1 : Fin 3)) p e₀ =
            (1 / onShellEnergy m hm p) * 0
        rw [ContinuousLinearMap.fderiv]
        change e₀ 1 = (1 / onShellEnergy m hm p) * 0
        simp [e₀, EuclideanSpace.single]
      · change fderiv ℝ (EuclideanSpace.proj (2 : Fin 3)) p e₀ =
            (1 / onShellEnergy m hm p) * 0
        rw [ContinuousLinearMap.fderiv]
        change e₀ 2 = (1 / onShellEnergy m hm p) * 0
        simp [e₀, EuclideanSpace.single]
    ext i
    exact hcoord i
  have hchain : fderiv ℝ (massShellRestrictionSchwartz m hm f : PauliJordan.Momentum → ℂ) p e₀ =
      fderiv ℝ (fourierInv (toComplexSchwartz f) : PauliJordan.Position → ℂ) ξ
        (fderiv ℝ (massShellEmbed m hm) p e₀) := by
    have hfun : (massShellRestrictionSchwartz m hm f : PauliJordan.Momentum → ℂ) =
        (fourierInv (toComplexSchwartz f) : PauliJordan.Position → ℂ) ∘ massShellEmbed m hm := by
      funext q
      exact massShellRestrictionSchwartz_eq m hm f q
    rw [hfun]
    have h1 := ((fourierInv (toComplexSchwartz f)).smooth'.differentiable (by simp) ξ).hasFDerivAt
    have h2 := ((massShellEmbed_contDiff m hm).differentiable (by simp) p).hasFDerivAt
    exact congrArg (fun L : PauliJordan.Momentum →L[ℝ] ℂ => L e₀) (h1.comp p h2).fderiv
  rw [hboost, hchain, hembed_deriv, map_smul, Complex.real_smul]
  have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  push_cast
  field_simp [hω]

private theorem boost_stressEnergy_pointwise_im (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : PauliJordan.Momentum) :
    let e₀ : PauliJordan.Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let A : SchwartzMap PauliJordan.Momentum ℂ := classicalWaveFconj m hm f
    let B : SchwartzMap PauliJordan.Momentum ℂ := classicalWaveFneg m hm f
    (starRingEnd ℂ (classicalWavePi0Hat m hm f p) *
        fderiv ℝ (classicalWavePi0Hat m hm f : PauliJordan.Momentum → ℂ) p e₀).im +
      ((starRingEnd ℂ (classicalWaveGradHat m hm f 0 p) *
          fderiv ℝ (classicalWaveGradHat m hm f 0 : PauliJordan.Momentum → ℂ) p e₀).im +
        (starRingEnd ℂ (classicalWaveGradHat m hm f 1 p) *
          fderiv ℝ (classicalWaveGradHat m hm f 1 : PauliJordan.Momentum → ℂ) p e₀).im +
        (starRingEnd ℂ (classicalWaveGradHat m hm f 2 p) *
          fderiv ℝ (classicalWaveGradHat m hm f 2 : PauliJordan.Momentum → ℂ) p e₀).im +
        (starRingEnd ℂ (classicalWaveMassHat m hm f p) *
          fderiv ℝ (classicalWaveMassHat m hm f : PauliJordan.Momentum → ℂ) p e₀).im) =
    2 * (canonicalWaveScale * Real.pi) ^ 2 *
      ((starRingEnd ℂ (A p) * fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀).im +
        (starRingEnd ℂ (B p) * fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀).im) := by
  intro e₀ A B
  let hplus : SchwartzMap PauliJordan.Momentum ℂ := A + B
  let hminus : SchwartzMap PauliJordan.Momentum ℂ := A - B
  have hω_diff : DifferentiableAt ℝ (onShellEnergy m hm) p :=
    (onShellEnergy_contDiff m hm).differentiable (by simp) p
  have hω_ne : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
  have hc1 : starRingEnd ℂ (1 : ℂ) * (1 : ℂ) = 1 := by simp
  have hcI : starRingEnd ℂ (-Complex.I) * (-Complex.I) = 1 := by
    rw [map_neg, Complex.conj_I]; simp
  have hpi_im := im_conj_mul_fderiv_real_mul (classicalWavePi0Hat m hm f) hplus 1 hc1
    (fun _ => canonicalWaveScale * Real.pi) p (differentiableAt_const _) (fun q => by
      rw [classicalWavePi0Hat_apply, one_mul]
      simp only [hplus, add_apply, A, B, classicalWaveFconj_apply,
        classicalWaveFneg_apply])
  have hω_inv : DifferentiableAt ℝ
      (fun q : PauliJordan.Momentum => (onShellEnergy m hm q)⁻¹) p :=
    (differentiableAt_inv hω_ne).comp p hω_diff
  have hproj_diff (j : Fin 3) : DifferentiableAt ℝ (fun q : PauliJordan.Momentum => q j) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  have hg_diff (j : Fin 3) : DifferentiableAt ℝ
      (fun q : PauliJordan.Momentum =>
        canonicalWaveScale * Real.pi * (q j / onShellEnergy m hm q)) p := by
    simp_rw [div_eq_mul_inv]
    exact (differentiableAt_const _).fun_mul ((hproj_diff j).fun_mul hω_inv)
  have hm_diff : DifferentiableAt ℝ
      (fun q : PauliJordan.Momentum =>
        canonicalWaveScale * Real.pi * (m / onShellEnergy m hm q)) p := by
    simp_rw [div_eq_mul_inv]
    exact (differentiableAt_const _).fun_mul ((differentiableAt_const m).fun_mul hω_inv)
  have hg_im (j : Fin 3) := im_conj_mul_fderiv_real_mul (classicalWaveGradHat m hm f j) hminus
    1 hc1 (fun q => canonicalWaveScale * Real.pi * (q j / onShellEnergy m hm q)) p (hg_diff j)
    (fun q => by
      rw [classicalWaveGradHat_apply, coordDivOmega, one_mul]
      simp only [hminus, sub_apply, A, B, classicalWaveFconj_apply,
        classicalWaveFneg_apply])
  have hm_im := im_conj_mul_fderiv_real_mul (classicalWaveMassHat m hm f) hminus
    (-Complex.I) hcI (fun q => canonicalWaveScale * Real.pi * (m / onShellEnergy m hm q)) p
    hm_diff
    (fun q => by
      rw [classicalWaveMassHat_apply, massDivOmega]
      simp only [hminus, sub_apply, A, B, classicalWaveFconj_apply,
        classicalWaveFneg_apply])
  rw [hpi_im, hg_im 0, hg_im 1, hg_im 2, hm_im]
  have hdisp : (p 0 / onShellEnergy m hm p) ^ 2 + (p 1 / onShellEnergy m hm p) ^ 2 +
      (p 2 / onShellEnergy m hm p) ^ 2 + (m / onShellEnergy m hm p) ^ 2 = 1 := by
    have hωsq := onShellEnergy_sq m hm p
    have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three]
    rw [hnorm] at hωsq
    field_simp [hω_ne]
    linarith
  have hdA := (A.smooth'.differentiable (by simp) p).hasFDerivAt
  have hdB := (B.smooth'.differentiable (by simp) p).hasFDerivAt
  have hd_plus : fderiv ℝ (hplus : PauliJordan.Momentum → ℂ) p e₀ =
      fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀ +
        fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀ := by
    have h := congrArg (fun L : PauliJordan.Momentum →L[ℝ] ℂ => L e₀) (hdA.add hdB).fderiv
    exact h
  have hd_minus : fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀ =
      fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀ -
        fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀ := by
    have h := congrArg (fun L : PauliJordan.Momentum →L[ℝ] ℂ => L e₀) (hdA.sub hdB).fderiv
    exact h
  have hpar_im :
      (starRingEnd ℂ (hplus p) * fderiv ℝ (hplus : PauliJordan.Momentum → ℂ) p e₀).im +
        (starRingEnd ℂ (hminus p) * fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀).im =
      2 * ((starRingEnd ℂ (A p) * fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀).im +
        (starRingEnd ℂ (B p) * fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀).im) := by
    have halg :
        starRingEnd ℂ (hplus p) * fderiv ℝ (hplus : PauliJordan.Momentum → ℂ) p e₀ +
          starRingEnd ℂ (hminus p) * fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀ =
        2 * (starRingEnd ℂ (A p) * fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀ +
          starRingEnd ℂ (B p) * fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀) := by
      rw [hd_plus, hd_minus]
      change starRingEnd ℂ (A p + B p) * _ + starRingEnd ℂ (A p - B p) * _ = _
      rw [map_add, map_sub]
      ring
    have h := congrArg Complex.im halg
    simpa only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero] using h
  calc
    (canonicalWaveScale * Real.pi) ^ 2 *
        (starRingEnd ℂ (hplus p) * fderiv ℝ (hplus : PauliJordan.Momentum → ℂ) p e₀).im +
      ((canonicalWaveScale * Real.pi * (p 0 / onShellEnergy m hm p)) ^ 2 *
          (starRingEnd ℂ (hminus p) * fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀).im +
        (canonicalWaveScale * Real.pi * (p 1 / onShellEnergy m hm p)) ^ 2 *
          (starRingEnd ℂ (hminus p) * fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀).im +
        (canonicalWaveScale * Real.pi * (p 2 / onShellEnergy m hm p)) ^ 2 *
          (starRingEnd ℂ (hminus p) * fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀).im +
        (canonicalWaveScale * Real.pi * (m / onShellEnergy m hm p)) ^ 2 *
          (starRingEnd ℂ (hminus p) * fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀).im)
      = (canonicalWaveScale * Real.pi) ^ 2 *
          ((starRingEnd ℂ (hplus p) * fderiv ℝ (hplus : PauliJordan.Momentum → ℂ) p e₀).im +
            ((p 0 / onShellEnergy m hm p) ^ 2 + (p 1 / onShellEnergy m hm p) ^ 2 +
              (p 2 / onShellEnergy m hm p) ^ 2 + (m / onShellEnergy m hm p) ^ 2) *
            (starRingEnd ℂ (hminus p) *
              fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀).im) := by
        ring
    _ = (canonicalWaveScale * Real.pi) ^ 2 *
          ((starRingEnd ℂ (hplus p) * fderiv ℝ (hplus : PauliJordan.Momentum → ℂ) p e₀).im +
            (starRingEnd ℂ (hminus p) *
              fderiv ℝ (hminus : PauliJordan.Momentum → ℂ) p e₀).im) := by
        rw [hdisp, one_mul]
    _ = 2 * (canonicalWaveScale * Real.pi) ^ 2 *
          ((starRingEnd ℂ (A p) * fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀).im +
            (starRingEnd ℂ (B p) * fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀).im) := by
        rw [hpar_im]; ring

private theorem wedgeCoherentModularEnergy_eq_momentum_im (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    wedgeCoherentModularEnergy m hm f =
      Real.pi *
        ∫ p : PauliJordan.Momentum,
          (starRingEnd ℂ (massShellRestrictionSchwartz m hm f p) *
            fderiv ℝ (massShellRestrictionSchwartz m hm f : PauliJordan.Momentum → ℂ) p
              (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).im := by
  let e₀ : PauliJordan.Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let F : SchwartzMap PauliJordan.Momentum ℂ := massShellRestrictionSchwartz m hm f
  let DF : SchwartzMap PauliJordan.Momentum ℂ :=
    LineDeriv.lineDerivOpCLM ℝ (SchwartzMap PauliJordan.Momentum ℂ) e₀ F
  rw [wedgeCoherentModularEnergy, PauliJordan.restriction_inner_eq_integral,
    PauliJordan.integral_massShell_eq_density]
  have hfun : (fun p : PauliJordan.Momentum =>
      (1 / (2 * onShellEnergy m hm p) : ℝ) •
        (starRingEnd ℂ (massShellRestrictionFn m hm f p) *
          massShellRestrictionFn m hm (boostDerivTestFn f) p)) =
      fun p => (-(1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ (F p) * DF p) := by
    funext p
    rw [restriction_boostDerivTestFn_eq, Complex.real_smul]
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    have hF : massShellRestrictionFn m hm f p = F p :=
      (massShellRestrictionSchwartz_eq m hm f p).symm
    have hDF : fderiv ℝ (F : PauliJordan.Momentum → ℂ) p e₀ = DF p := rfl
    rw [hF, hDF]
    push_cast
    field_simp [hω]
  rw [hfun, integral_const_mul, Complex.mul_im]
  simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, add_zero]
  rw [im_integral_eq (integrable_conj_mul_schwartz F DF)]
  change -2 * Real.pi * (-(1 / 2) * ∫ p : PauliJordan.Momentum, (starRingEnd ℂ (F p) * DF p).im) =
    Real.pi * ∫ p : PauliJordan.Momentum, (starRingEnd ℂ (F p) * DF p).im
  ring

theorem wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeCoherentModularEnergy m hm f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 := by
  let e₀ : PauliJordan.Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let F : SchwartzMap PauliJordan.Momentum ℂ := massShellRestrictionSchwartz m hm f
  let DF : SchwartzMap PauliJordan.Momentum ℂ :=
    LineDeriv.lineDerivOpCLM ℝ (SchwartzMap PauliJordan.Momentum ℂ) e₀ F
  have hLHS : wedgeCoherentModularEnergy m hm f =
      Real.pi * ∫ p : PauliJordan.Momentum, (starRingEnd ℂ (F p) * DF p).im :=
    wedgeCoherentModularEnergy_eq_momentum_im m hm f
  let φ₀ := classicalWaveSlice m hm f 0
  let π₀ := classicalWaveTimeDerivSlice m hm f 0
  let dφ := fun j : Fin 3 => PauliJordan.spatialCoordinateDeriv j φ₀
  let mφ := (2 * Real.pi * m : ℝ) • φ₀
  have hpoint (x : PauliJordan.Momentum) :
      x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
        (1 / 2 : ℝ) * (x 0 * π₀ x ^ 2 +
          ((x 0 * dφ 0 x ^ 2 + x 0 * dφ 1 x ^ 2 + x 0 * dφ 2 x ^ 2) + x 0 * mφ x ^ 2)) := by
    rw [classicalWaveStressEnergy_zero_zero, Fin.sum_univ_three]
    have h0 : CoordinateCurvature.pd 0 (classicalWave m hm f) (spacetimePoint 0 x) = π₀ x :=
      (classicalWaveTimeDerivSlice_apply m hm f 0 x).symm
    have h1 : CoordinateCurvature.pd (0 : Fin 3).succ (classicalWave m hm f) (spacetimePoint 0 x) =
        dφ 0 x :=
      (classicalWaveDerivSlice_apply m hm f 0 (0 : Fin 3).succ x).symm
    have h2 : CoordinateCurvature.pd (1 : Fin 3).succ (classicalWave m hm f) (spacetimePoint 0 x) =
        dφ 1 x :=
      (classicalWaveDerivSlice_apply m hm f 0 (1 : Fin 3).succ x).symm
    have h3 : CoordinateCurvature.pd (2 : Fin 3).succ (classicalWave m hm f) (spacetimePoint 0 x) =
        dφ 2 x :=
      (classicalWaveDerivSlice_apply m hm f 0 (2 : Fin 3).succ x).symm
    have hφ : classicalWave m hm f (spacetimePoint 0 x) = φ₀ x :=
      (classicalWaveSlice_apply m hm f 0 x).symm
    have hmφ : mφ x = (2 * Real.pi * m) * φ₀ x := rfl
    rw [h0, h1, h2, h3, hφ, hmφ]
    ring
  have hRHS_split :
      ∫ x : PauliJordan.Momentum,
          x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
        -(1 / (4 * Real.pi)) *
          ∫ p : PauliJordan.Momentum,
            ((starRingEnd ℂ (classicalWavePi0Hat m hm f p) *
                fderiv ℝ (classicalWavePi0Hat m hm f : PauliJordan.Momentum → ℂ) p e₀).im +
              ((starRingEnd ℂ (classicalWaveGradHat m hm f 0 p) *
                  fderiv ℝ (classicalWaveGradHat m hm f 0 : PauliJordan.Momentum → ℂ) p e₀).im +
                (starRingEnd ℂ (classicalWaveGradHat m hm f 1 p) *
                  fderiv ℝ (classicalWaveGradHat m hm f 1 : PauliJordan.Momentum → ℂ) p e₀).im +
                (starRingEnd ℂ (classicalWaveGradHat m hm f 2 p) *
                  fderiv ℝ (classicalWaveGradHat m hm f 2 : PauliJordan.Momentum → ℂ) p e₀).im +
                (starRingEnd ℂ (classicalWaveMassHat m hm f p) *
                  fderiv ℝ (classicalWaveMassHat m hm f : PauliJordan.Momentum → ℂ) p e₀).im)) := by
    simp_rw [hpoint]
    have hx_pi : Integrable (fun x : PauliJordan.Momentum => x 0 * π₀ x ^ 2) :=
      integrable_coordZero_mul_sq_schwartz π₀
    have hx_d0 : Integrable (fun x : PauliJordan.Momentum => x 0 * dφ 0 x ^ 2) :=
      integrable_coordZero_mul_sq_schwartz (dφ 0)
    have hx_d1 : Integrable (fun x : PauliJordan.Momentum => x 0 * dφ 1 x ^ 2) :=
      integrable_coordZero_mul_sq_schwartz (dφ 1)
    have hx_d2 : Integrable (fun x : PauliJordan.Momentum => x 0 * dφ 2 x ^ 2) :=
      integrable_coordZero_mul_sq_schwartz (dφ 2)
    have hx_m : Integrable (fun x : PauliJordan.Momentum => x 0 * mφ x ^ 2) :=
      integrable_coordZero_mul_sq_schwartz mφ
    have hx_d01 : Integrable (fun x : PauliJordan.Momentum =>
        x 0 * dφ 0 x ^ 2 + x 0 * dφ 1 x ^ 2) := hx_d0.add hx_d1
    have hx_d012 : Integrable (fun x : PauliJordan.Momentum =>
        x 0 * dφ 0 x ^ 2 + x 0 * dφ 1 x ^ 2 + x 0 * dφ 2 x ^ 2) := hx_d01.add hx_d2
    have hx_rest : Integrable (fun x : PauliJordan.Momentum =>
        (x 0 * dφ 0 x ^ 2 + x 0 * dφ 1 x ^ 2 + x 0 * dφ 2 x ^ 2) + x 0 * mφ x ^ 2) :=
      hx_d012.add hx_m
    rw [integral_const_mul, integral_add hx_pi hx_rest, integral_add hx_d012 hx_m,
      integral_add hx_d01 hx_d2, integral_add hx_d0 hx_d1,
      integral_coordZero_mul_sq_of_fourierInv π₀ _ (ofReal_timeDerivSliceZero_eq_fourierInv m hm f),
      integral_coordZero_mul_sq_of_fourierInv (dφ 0) _
        (ofReal_gradSliceZero_eq_fourierInv m hm f 0),
      integral_coordZero_mul_sq_of_fourierInv (dφ 1) _
        (ofReal_gradSliceZero_eq_fourierInv m hm f 1),
      integral_coordZero_mul_sq_of_fourierInv (dφ 2) _
        (ofReal_gradSliceZero_eq_fourierInv m hm f 2),
      integral_coordZero_mul_sq_of_fourierInv mφ _ (ofReal_massSliceZero_eq_fourierInv m hm f)]
    have him_int (G : SchwartzMap PauliJordan.Momentum ℂ) :
        Integrable (fun p : PauliJordan.Momentum =>
          (starRingEnd ℂ (G p) * fderiv ℝ (G : PauliJordan.Momentum → ℂ) p e₀).im) :=
      Complex.imCLM.integrable_comp
        (integrable_conj_mul_schwartz G
          (LineDeriv.lineDerivOpCLM ℝ (SchwartzMap PauliJordan.Momentum ℂ) e₀ G))
    have hi_pi := him_int (classicalWavePi0Hat m hm f)
    have hi_g0 := him_int (classicalWaveGradHat m hm f 0)
    have hi_g1 := him_int (classicalWaveGradHat m hm f 1)
    have hi_g2 := him_int (classicalWaveGradHat m hm f 2)
    have hi_m := him_int (classicalWaveMassHat m hm f)
    have hi_g01 : Integrable (fun p : PauliJordan.Momentum =>
        (starRingEnd ℂ (classicalWaveGradHat m hm f 0 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 0 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveGradHat m hm f 1 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 1 : PauliJordan.Momentum → ℂ) p e₀).im) :=
      hi_g0.add hi_g1
    have hi_g012 : Integrable (fun p : PauliJordan.Momentum =>
        (starRingEnd ℂ (classicalWaveGradHat m hm f 0 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 0 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveGradHat m hm f 1 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 1 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveGradHat m hm f 2 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 2 : PauliJordan.Momentum → ℂ) p e₀).im) :=
      hi_g01.add hi_g2
    have hi_g012m : Integrable (fun p : PauliJordan.Momentum =>
        (starRingEnd ℂ (classicalWaveGradHat m hm f 0 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 0 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveGradHat m hm f 1 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 1 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveGradHat m hm f 2 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 2 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveMassHat m hm f p) *
            fderiv ℝ (classicalWaveMassHat m hm f : PauliJordan.Momentum → ℂ) p e₀).im) :=
      hi_g012.add hi_m
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add,
      ← integral_add hi_g0 hi_g1, ← integral_add hi_g01 hi_g2,
      ← integral_add hi_g012 hi_m, ← integral_add hi_pi hi_g012m]
    ring
  let A : SchwartzMap PauliJordan.Momentum ℂ := classicalWaveFconj m hm f
  let B : SchwartzMap PauliJordan.Momentum ℂ := classicalWaveFneg m hm f
  have hA_im (p : PauliJordan.Momentum) :
      (starRingEnd ℂ (A p) * fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀).im =
        -(starRingEnd ℂ (F p) * DF p).im := by
    have hd := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p
      (F.smooth'.differentiable (by simp) p).hasFDerivAt).fderiv
    have hfd : fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀ = starRingEnd ℂ (DF p) :=
      congrArg (fun L : PauliJordan.Momentum →L[ℝ] ℂ => L e₀) hd
    rw [hfd]
    change (starRingEnd ℂ (starRingEnd ℂ (F p)) * starRingEnd ℂ (DF p)).im = _
    rw [← map_mul, Complex.conj_im]
  have hB_im (p : PauliJordan.Momentum) :
      (starRingEnd ℂ (B p) * fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀).im =
        -(starRingEnd ℂ (F (-p)) * DF (-p)).im := by
    have hhd : HasFDerivAt (B : PauliJordan.Momentum → ℂ)
        ((fderiv ℝ (F : PauliJordan.Momentum → ℂ) (-p)).comp
          (-ContinuousLinearMap.id ℝ PauliJordan.Momentum)) p :=
      (F.smooth'.differentiable (by simp) (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg
    have hfd : fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀ = -(DF (-p)) := by
      rw [hhd.fderiv, ContinuousLinearMap.comp_apply, _root_.neg_apply,
        ContinuousLinearMap.id_apply, map_neg]
      rfl
    rw [hfd]
    change (starRingEnd ℂ (F (-p)) * -(DF (-p))).im = _
    rw [mul_neg, Complex.neg_im]
  have hintA : Integrable (fun p : PauliJordan.Momentum =>
      (starRingEnd ℂ (A p) * fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀).im) :=
    Complex.imCLM.integrable_comp
      (integrable_conj_mul_schwartz A
        (LineDeriv.lineDerivOpCLM ℝ (SchwartzMap PauliJordan.Momentum ℂ) e₀ A))
  have hintB : Integrable (fun p : PauliJordan.Momentum =>
      (starRingEnd ℂ (B p) * fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀).im) :=
    Complex.imCLM.integrable_comp
      (integrable_conj_mul_schwartz B
        (LineDeriv.lineDerivOpCLM ℝ (SchwartzMap PauliJordan.Momentum ℂ) e₀ B))
  rw [hLHS, hRHS_split]
  have hpoint_im (p : PauliJordan.Momentum) :
      (starRingEnd ℂ (classicalWavePi0Hat m hm f p) *
          fderiv ℝ (classicalWavePi0Hat m hm f : PauliJordan.Momentum → ℂ) p e₀).im +
        ((starRingEnd ℂ (classicalWaveGradHat m hm f 0 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 0 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveGradHat m hm f 1 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 1 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveGradHat m hm f 2 p) *
            fderiv ℝ (classicalWaveGradHat m hm f 2 : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (classicalWaveMassHat m hm f p) *
            fderiv ℝ (classicalWaveMassHat m hm f : PauliJordan.Momentum → ℂ) p e₀).im) =
      2 * (canonicalWaveScale * Real.pi) ^ 2 *
        ((starRingEnd ℂ (A p) * fderiv ℝ (A : PauliJordan.Momentum → ℂ) p e₀).im +
          (starRingEnd ℂ (B p) * fderiv ℝ (B : PauliJordan.Momentum → ℂ) p e₀).im) :=
    boost_stressEnergy_pointwise_im m hm f p
  simp_rw [hpoint_im]
  rw [integral_const_mul, integral_add hintA hintB]
  simp_rw [hA_im, hB_im]
  rw [integral_neg, integral_neg,
    integral_neg_eq_self (fun p : PauliJordan.Momentum => (starRingEnd ℂ (F p) * DF p).im) volume]
  have hc2 : canonicalWaveScale ^ 2 = 1 / (2 * Real.pi) := canonicalWaveScale_sq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    Real.pi * ∫ p, (starRingEnd ℂ (F p) * DF p).im
      = 2 * Real.pi * (-(1 / (4 * Real.pi)) * (2 * (canonicalWaveScale * Real.pi) ^ 2 *
          (-(∫ p, (starRingEnd ℂ (F p) * DF p).im) +
            -(∫ p, (starRingEnd ℂ (F p) * DF p).im)))) := by
        rw [mul_pow, hc2]
        field_simp [hpi]
        ring

theorem wedgeCoherentModularEnergy_eq_halfspace_of_rightRindlerWedge_support
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge) :
    wedgeCoherentModularEnergy m hm f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum in {x : PauliJordan.Momentum | 0 < x 0},
          x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 := by
  rw [wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral]
  congr 1
  let S : Set PauliJordan.Momentum := {x : PauliJordan.Momentum | 0 < x 0}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).measurableSet
  rw [← integral_indicator hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx]
  · simp only [Set.indicator_of_notMem hx]
    have hle : x 0 ≤ 0 := not_lt.mp hx
    rw [classicalWaveStressEnergy_eq_zero_of_rightRindlerWedge_support m hm f hfW x hle]
    simp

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
assert_pure_kernel spacetimePoint_zero
assert_pure_kernel spacetimePoint_succ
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
assert_pure_kernel classicalWave_add
assert_pure_kernel classicalWave_smul
assert_pure_kernel classicalWave_eq_neg_pauliJordan_translate
assert_pure_kernel classicalWave_eq_integral_classicalSolution
assert_pure_kernel contDiff_classicalWave
assert_pure_kernel pd_classicalWave
assert_pure_kernel classicalWave_kleinGordon
assert_pure_kernel classicalWave_covariantDalembertian
assert_pure_kernel classicalWave_smearing_eq_pauliJordan_correlation
assert_pure_kernel classicalWave_weyl_characteristic
assert_pure_kernel hasDerivAt_classicalWave_weyl_characteristic
assert_pure_kernel canonical_segal_commutator_eq_unit_pauliJordan
assert_pure_kernel classicalWave_poincareActTestFn
assert_pure_kernel classicalWave_poincareActTestFn_inv
assert_pure_kernel classicalWave_translate
assert_pure_kernel classicalWave_eq_zero_of_spacelike
assert_pure_kernel classicalWaveSlice_apply
assert_pure_kernel classicalWaveTimeDerivSlice_apply
assert_pure_kernel classicalWaveDerivSlice_apply
assert_pure_kernel classicalWave_locallyUniform_spatialDecay
assert_pure_kernel contDiff_generalClassicalSolution
assert_pure_kernel generalClassicalSolution_zero
assert_pure_kernel hasDerivAt_generalClassicalSolution_zero
assert_pure_kernel generalClassicalSolution_kleinGordon
assert_pure_kernel classicalWave_eq_generalClassicalSolution
assert_pure_kernel generalClassicalSolution_zero_initialField
assert_pure_kernel pauliJordanWave_localEnergy_eq_scalarStressEnergy
assert_pure_kernel pauliJordanWave_localFlux_eq_neg_scalarStressEnergy
assert_pure_kernel classicalWaveStressEnergy_symm
assert_pure_kernel classicalWaveStressEnergy_smooth
assert_pure_kernel classicalWaveStressEnergy_conserved
assert_pure_kernel classicalWaveStressEnergy_zero_zero
assert_pure_kernel classicalWaveStressEnergy_zero_succ
assert_pure_kernel classicalWaveStressEnergy_zero_zero_nonneg
assert_pure_kernel abs_classicalWaveStressEnergy_zero_succ_le
assert_pure_kernel classicalWaveStressEnergy_null_contraction
assert_pure_kernel classicalWaveStressEnergySlice_apply
assert_pure_kernel classicalWaveStressEnergy_poincareActTestFn_inv
assert_pure_kernel classicalWaveStressEnergy_eq_zero_of_rightRindlerWedge_support
assert_pure_kernel integrable_boost_classicalWaveStressEnergy
assert_pure_kernel classicalWave_totalEnergy_eq_massShell
assert_pure_kernel classicalWave_totalEnergy_eq
assert_pure_kernel classicalWave_totalMomentum_eq
assert_pure_kernel wedgeShiftEnergyFlux_eq_stressEnergy_integral
assert_pure_kernel classicalWave_ne_zero_iff_restriction_ne_zero
assert_pure_kernel wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral
assert_pure_kernel wedgeCoherentModularEnergy_eq_halfspace_of_rightRindlerWedge_support
assert_pure_kernel classicalWave_rightWedge_nonzero_witness
assert_pure_kernel classicalWave_edgeCutting_witness
assert_pure_kernel generalClassicalSolution_nonzero_initialField_witness
assert_pure_kernel classicalWave_null_contraction_witness

assert_statement_coupled classicalWave_eq_neg_pauliJordan_translate
  [classicalWave, PauliJordan.distribution, poincareActTestFn]
assert_statement_coupled classicalWave_eq_integral_classicalSolution
  [classicalWave, PauliJordan.classicalSolution, PauliJordan.spatialSlice]
assert_statement_coupled pd_classicalWave
  [CoordinateCurvature.pd, classicalWave, PauliJordan.coordinateDeriv]
assert_statement_coupled classicalWave_kleinGordon
  [CoordinateCurvature.pd, classicalWave]
assert_statement_coupled classicalWave_covariantDalembertian
  [CurvedFieldConservation.covariantDalembertian, CurvedNullToTensor.minkowskiMat, classicalWave]
assert_statement_coupled classicalWave_smearing_eq_pauliJordan_correlation
  [classicalWave, PauliJordan.distribution, PauliJordan.correlation]
assert_statement_coupled classicalWave_weyl_characteristic
  [wedgeWeylState, BoseFockSpace.segalUnitaryGroup, massShellRestriction, classicalWave]
assert_statement_coupled hasDerivAt_classicalWave_weyl_characteristic
  [wedgeWeylState, BoseFockSpace.segalUnitaryGroup, massShellRestriction, classicalWave]
assert_statement_coupled canonical_segal_commutator_eq_unit_pauliJordan
  [BoseFockSpace.segalField, BoseFockSpace.hasFiniteParticles, canonicalWaveScale,
    massShellRestriction, PauliJordan.distribution, PauliJordan.correlation]
assert_statement_coupled classicalWave_poincareActTestFn
  [classicalWave, poincareActTestFn, sl2c_to_lorentz]
assert_statement_coupled classicalWave_poincareActTestFn_inv
  [classicalWave, poincareActTestFn, sl2c_to_lorentz]
assert_statement_coupled classicalWave_translate
  [classicalWave, poincareActTestFn]
assert_statement_coupled classicalWave_eq_zero_of_spacelike
  [classicalWave, lorentzInner]
assert_statement_coupled classicalWave_locallyUniform_spatialDecay
  [classicalWave, spacetimePoint]
assert_statement_coupled generalClassicalSolution_kleinGordon
  [generalClassicalSolution]
assert_statement_coupled classicalWave_eq_generalClassicalSolution
  [classicalWave, generalClassicalSolution, classicalWaveSlice, classicalWaveTimeDerivSlice]
assert_statement_coupled generalClassicalSolution_zero_initialField
  [generalClassicalSolution, PauliJordan.classicalSolution]
assert_statement_coupled pauliJordanWave_localEnergy_eq_scalarStressEnergy
  [PauliJordan.localEnergy, CurvedFieldConservation.scalarStressEnergy,
    CurvedNullToTensor.minkowskiMat, pauliJordanWave]
assert_statement_coupled pauliJordanWave_localFlux_eq_neg_scalarStressEnergy
  [PauliJordan.localFlux, CurvedFieldConservation.scalarStressEnergy,
    CurvedNullToTensor.minkowskiMat, pauliJordanWave]
assert_statement_coupled classicalWaveStressEnergy_conserved
  [CoordinateCurvature.divergence, CurvedNullToTensor.minkowskiMat, classicalWaveStressEnergy]
assert_statement_coupled classicalWaveStressEnergy_null_contraction
  [CurvedNullToTensor.minkowskiMat, classicalWaveStressEnergy, CoordinateCurvature.pd]
assert_statement_coupled classicalWaveStressEnergy_poincareActTestFn_inv
  [classicalWaveStressEnergy, poincareActTestFn, sl2c_to_lorentz]
assert_statement_coupled classicalWaveStressEnergy_eq_zero_of_rightRindlerWedge_support
  [classicalWaveStressEnergy, rightRindlerWedge]
assert_statement_coupled classicalWave_totalEnergy_eq_massShell
  [classicalWaveStressEnergy, massShellRestrictionFn]
assert_statement_coupled classicalWave_totalEnergy_eq
  [classicalWaveStressEnergy, wedgeShiftEnergyFlux]
assert_statement_coupled classicalWave_totalMomentum_eq
  [classicalWaveStressEnergy, wedgeShiftEnergyFlux]
assert_statement_coupled wedgeShiftEnergyFlux_eq_stressEnergy_integral
  [wedgeShiftEnergyFlux, classicalWaveStressEnergy]
assert_statement_coupled classicalWave_ne_zero_iff_restriction_ne_zero
  [classicalWave, massShellRestriction]
assert_statement_coupled wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral
  [wedgeCoherentModularEnergy, classicalWaveStressEnergy]
assert_statement_coupled wedgeCoherentModularEnergy_eq_halfspace_of_rightRindlerWedge_support
  [wedgeCoherentModularEnergy, classicalWaveStressEnergy, rightRindlerWedge]
assert_statement_coupled classicalWave_rightWedge_nonzero_witness
  [rightRindlerWedge, classicalWaveStressEnergy, wedgeCoherentModularEnergy]
assert_statement_coupled classicalWave_edgeCutting_witness
  [classicalWaveStressEnergy, wedgeCoherentModularEnergy]
assert_statement_coupled generalClassicalSolution_nonzero_initialField_witness
  [generalClassicalSolution]
assert_statement_coupled classicalWave_null_contraction_witness
  [CurvedNullToTensor.minkowskiMat, classicalWaveStressEnergy]

end PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
