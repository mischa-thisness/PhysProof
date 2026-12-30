import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.QFT.FreeField.PauliJordan
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Util.AssertNoSorry

/-! Linearized Einstein Solutions for Coherent Waves — Harmonic-gauge 1/r admissible perturbations for massive free-scalar coherent waves and empty-case vacuum waves; first-order flat Minkowski background only. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.CurvedFieldConservation
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.PauliJordan
open scoped ContDiff ComplexConjugate

namespace PhysProof.LinearizedEinsteinExistence

def stdNullVec : Fin 4 → ℝ := ![1, 1, 0, 0]

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ := ![s, s, y 0, y 1]

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def poincareNullDir (g : PoincareCover) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def linRicciMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linRicci h b d x

def linEinsteinMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linEinstein h b d x

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AdmissiblePerturbation (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  smooth : Smooth Set.univ h
  symm : ∀ x, (h x)ᵀ = h x
  plane_deriv_decay : ∀ (g : PoincareCover) (s : ℝ),
    ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => h z a b) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3
  ricci_null_hyperplane_integrable : ∀ (g : PoincareCover),
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
        (poincareNullDir g) (poincareNullDir g))

def waveMomentum4 (m : ℝ) (hm : 0 < m) (p : Momentum) : Fin 4 → ℝ :=
  fun μ => 2 * Real.pi * massShellEmbed m hm p μ

def canonicalWaveScale : ℝ := 1 / Real.sqrt (2 * Real.pi)

def classicalWaveFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : ℂ :=
  ∫ p : Momentum,
    Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) *
      Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f p)
    ∂(massShellMeasure m hm)

def classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (x : MinkowskiSpace) : ℝ :=
  canonicalWaveScale * (2 * (classicalWaveFourier m hm f x).im)

def classicalMassPotential (m : ℝ) (u : ℝ) : ℝ :=
  (2 * Real.pi * m) ^ 2 * u ^ 2 / 2

def classicalWaveStressEnergy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  scalarStressEnergy (fun _ => minkowskiMat (d := 4)) (classicalWave m hm f)
    (classicalMassPotential m) x

def kernelMinus (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
      waveMomentum4 m hm p b * waveMomentum4 m hm q a) -
    (1 / 2 : ℝ) * minkowskiMat a b *
      (lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)

def kernelPlus (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
      waveMomentum4 m hm p b * waveMomentum4 m hm q a) +
    (1 / 2 : ℝ) * minkowskiMat a b *
      (-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)

def traceReversedMinus (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    16 * G * ∫ pq : Momentum × Momentum,
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
      (kernelMinus m hm pq.1 pq.2 a b /
        lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2))
      ∂((massShellMeasure m hm).prod (massShellMeasure m hm))

def traceReversedPlus (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    16 * G * ∫ pq : Momentum × Momentum,
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
      (kernelPlus m hm pq.1 pq.2 a b /
        lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2))
      ∂((massShellMeasure m hm).prod (massShellMeasure m hm))

def traceReversedSolution (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  traceReversedMinus m hm G f x + traceReversedPlus m hm G f x

def gravitySolution (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  traceReversed (traceReversedSolution m hm G f) x

def gwCenter : Momentum := EuclideanSpace.single (0 : Fin 3) (2 : ℝ)

def gwBump : ContDiffBump gwCenter where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def gwMomentum4 (k : Momentum) : Fin 4 → ℝ :=
  ![2 * Real.pi * ‖k‖, 2 * Real.pi * k 0, 2 * Real.pi * k 1, 2 * Real.pi * k 2]

def gwVecU (k : Momentum) : Fin 4 → ℝ :=
  ![0, k 1, -(k 0), 0]

def gwVecV (k : Momentum) : Fin 4 → ℝ :=
  ![0, k 0 * k 2, k 1 * k 2, -(k 0 ^ 2 + k 1 ^ 2)]

def gwPolarization (k : Momentum) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => gwVecU k a * gwVecV k b + gwVecV k a * gwVecU k b

def localizedVacuumGW (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    ∫ k : Momentum,
      gwBump k * Real.cos (∑ μ : Fin 4, x μ * gwMomentum4 k μ) * gwPolarization k a b

private theorem waveMomentum4_zero (m : ℝ) (hm : 0 < m) (p : Momentum) :
    waveMomentum4 m hm p 0 = 2 * Real.pi * onShellEnergy m hm p := rfl

private theorem waveMomentum4_succ (m : ℝ) (hm : 0 < m) (p : Momentum) (i : Fin 3) :
    waveMomentum4 m hm p i.succ = 2 * Real.pi * p i := rfl

private theorem lorentzInner_expand (u v : Fin 4 → ℝ) :
    lorentzInner u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_four]
  norm_num

private theorem momentum_norm_sq_expand (p : Momentum) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private theorem momentum_inner_expand (p q : Momentum) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private theorem momentum_sub_norm_sq_expand (p q : Momentum) :
    ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem waveMomentum4_lorentzInner_self (m : ℝ) (hm : 0 < m) (p : Momentum) :
    lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm p) = -((2 * Real.pi * m) ^ 2) := by
  rw [lorentzInner_expand]
  have h0 : waveMomentum4 m hm p 0 = 2 * Real.pi * onShellEnergy m hm p := rfl
  have h1 : waveMomentum4 m hm p 1 = 2 * Real.pi * p 0 := rfl
  have h2 : waveMomentum4 m hm p 2 = 2 * Real.pi * p 1 := rfl
  have h3 : waveMomentum4 m hm p 3 = 2 * Real.pi * p 2 := rfl
  have hsq := onShellEnergy_sq m hm p
  rw [momentum_norm_sq_expand] at hsq
  rw [h0, h1, h2, h3]
  linear_combination -((2 * Real.pi) ^ 2) * hsq

private theorem waveMomentum4_lorentzInner_eq (m : ℝ) (hm : 0 < m) (p q : Momentum) :
    lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) =
      (2 * Real.pi) ^ 2 * (-(onShellEnergy m hm p * onShellEnergy m hm q) + inner ℝ p q) := by
  rw [lorentzInner_expand, momentum_inner_expand]
  have hp0 : waveMomentum4 m hm p 0 = 2 * Real.pi * onShellEnergy m hm p := rfl
  have hp1 : waveMomentum4 m hm p 1 = 2 * Real.pi * p 0 := rfl
  have hp2 : waveMomentum4 m hm p 2 = 2 * Real.pi * p 1 := rfl
  have hp3 : waveMomentum4 m hm p 3 = 2 * Real.pi * p 2 := rfl
  have hq0 : waveMomentum4 m hm q 0 = 2 * Real.pi * onShellEnergy m hm q := rfl
  have hq1 : waveMomentum4 m hm q 1 = 2 * Real.pi * q 0 := rfl
  have hq2 : waveMomentum4 m hm q 2 = 2 * Real.pi * q 1 := rfl
  have hq3 : waveMomentum4 m hm q 3 = 2 * Real.pi * q 2 := rfl
  rw [hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3]
  ring

private theorem inner_add_mass_sq_le_energy_mul (m : ℝ) (hm : 0 < m) (p q : Momentum) :
    inner ℝ p q + m ^ 2 ≤ onShellEnergy m hm p * onShellEnergy m hm q := by
  have hcs : inner ℝ p q ≤ ‖p‖ * ‖q‖ := real_inner_le_norm p q
  have hωp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
  have hωq : 0 < onShellEnergy m hm q := onShellEnergy_pos m hm q
  have hp := onShellEnergy_sq m hm p
  have hq := onShellEnergy_sq m hm q
  have hsq : (‖p‖ * ‖q‖ + m ^ 2) ^ 2 ≤ (onShellEnergy m hm p * onShellEnergy m hm q) ^ 2 := by
    have hid : (onShellEnergy m hm p * onShellEnergy m hm q) ^ 2 - (‖p‖ * ‖q‖ + m ^ 2) ^ 2 =
        m ^ 2 * (‖p‖ - ‖q‖) ^ 2 := by
      have hmul : (onShellEnergy m hm p * onShellEnergy m hm q) ^ 2 =
          (‖p‖ ^ 2 + m ^ 2) * (‖q‖ ^ 2 + m ^ 2) := by
        rw [mul_pow, hp, hq]
      rw [hmul]; ring
    nlinarith [sq_nonneg (m * (‖p‖ - ‖q‖))]
  have hle : ‖p‖ * ‖q‖ + m ^ 2 ≤ onShellEnergy m hm p * onShellEnergy m hm q := by
    nlinarith [mul_pos hωp hωq, norm_nonneg p, norm_nonneg q, sq_nonneg m]
  linarith

theorem momentum_sum_lorentzInner_le (m : ℝ) (hm : 0 < m) (p q : Momentum) :
    lorentzInner (waveMomentum4 m hm p + waveMomentum4 m hm q)
      (waveMomentum4 m hm p + waveMomentum4 m hm q) ≤
      -(4 * (2 * Real.pi * m) ^ 2) := by
  have hlin : lorentzInner (waveMomentum4 m hm p + waveMomentum4 m hm q)
        (waveMomentum4 m hm p + waveMomentum4 m hm q) =
      lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm p) +
      lorentzInner (waveMomentum4 m hm q) (waveMomentum4 m hm q) +
      2 * lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) := by
    simp only [lorentzInner_expand, Pi.add_apply]; ring
  rw [hlin, waveMomentum4_lorentzInner_self, waveMomentum4_lorentzInner_self,
    waveMomentum4_lorentzInner_eq]
  have hbound := inner_add_mass_sq_le_energy_mul m hm p q
  have hpi : 0 ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  nlinarith

theorem momentum_diff_lorentzInner_ge (m : ℝ) (hm : 0 < m) (p q : Momentum) :
    (2 * Real.pi * m) ^ 2 * ‖p - q‖ ^ 2 ≤
      onShellEnergy m hm p * onShellEnergy m hm q *
        lorentzInner (waveMomentum4 m hm p - waveMomentum4 m hm q)
          (waveMomentum4 m hm p - waveMomentum4 m hm q) := by
  have hlin : lorentzInner (waveMomentum4 m hm p - waveMomentum4 m hm q)
        (waveMomentum4 m hm p - waveMomentum4 m hm q) =
      (2 * Real.pi) ^ 2 * (2 * (onShellEnergy m hm p * onShellEnergy m hm q -
        (inner ℝ p q + m ^ 2))) := by
    have hexp : lorentzInner (waveMomentum4 m hm p - waveMomentum4 m hm q)
          (waveMomentum4 m hm p - waveMomentum4 m hm q) =
        lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm p) +
        lorentzInner (waveMomentum4 m hm q) (waveMomentum4 m hm q) -
        2 * lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) := by
      simp only [lorentzInner_expand, Pi.sub_apply]; ring
    rw [hexp, waveMomentum4_lorentzInner_self, waveMomentum4_lorentzInner_self,
      waveMomentum4_lorentzInner_eq]
    ring
  rw [hlin]
  set E := onShellEnergy m hm p * onShellEnergy m hm q
  set B := inner ℝ p q + m ^ 2
  have hEB : B ≤ E := inner_add_mass_sq_le_energy_mul m hm p q
  have hcs2 : (inner ℝ p q) ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm p q
    have h2 : |inner ℝ p q| ^ 2 ≤ (‖p‖ * ‖q‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    exact h2
  have hsub : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * inner ℝ p q := by
    rw [momentum_sub_norm_sq_expand, momentum_norm_sq_expand, momentum_norm_sq_expand,
      momentum_inner_expand]
    ring
  have hEsq : E ^ 2 = (‖p‖ ^ 2 + m ^ 2) * (‖q‖ ^ 2 + m ^ 2) := by
    change (onShellEnergy m hm p * onShellEnergy m hm q) ^ 2 = _
    rw [mul_pow, onShellEnergy_sq, onShellEnergy_sq]
  have hdiff_sq : m ^ 2 * ‖p - q‖ ^ 2 ≤ E ^ 2 - B ^ 2 := by
    have hid : E ^ 2 - B ^ 2 - m ^ 2 * ‖p - q‖ ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 - (inner ℝ p q) ^ 2 := by
      rw [hEsq, hsub]
      change (‖p‖ ^ 2 + m ^ 2) * (‖q‖ ^ 2 + m ^ 2) - (inner ℝ p q + m ^ 2) ^ 2 -
        m ^ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * inner ℝ p q) = _
      ring
    linarith
  have hkey : E ^ 2 - B ^ 2 ≤ 2 * E * (E - B) := by
    have : 2 * E * (E - B) - (E ^ 2 - B ^ 2) = (E - B) ^ 2 := by ring
    nlinarith [sq_nonneg (E - B)]
  have hcore : m ^ 2 * ‖p - q‖ ^ 2 ≤ 2 * E * (E - B) := hdiff_sq.trans hkey
  have hpi : 0 ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  have hrhs : E * ((2 * Real.pi) ^ 2 * (2 * (E - B))) = (2 * Real.pi) ^ 2 * (2 * E * (E - B)) := by
    ring
  have hlhs : (2 * Real.pi * m) ^ 2 * ‖p - q‖ ^ 2 = (2 * Real.pi) ^ 2 * (m ^ 2 * ‖p - q‖ ^ 2) := by
    ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hcore hpi

theorem kernelMinus_conserved (m : ℝ) (hm : 0 < m) (p q : Momentum) (b : Fin 4) :
    ∑ a : Fin 4, minkowskiMat a a *
      (waveMomentum4 m hm p a - waveMomentum4 m hm q a) * kernelMinus m hm p q a b = 0 := by
  have hp := waveMomentum4_lorentzInner_self m hm p
  have hq := waveMomentum4_lorentzInner_self m hm q
  rw [lorentzInner_expand] at hp hq
  simp only [kernelMinus, Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
    lorentzInner_expand]
  fin_cases b
  · simp
    linear_combination (1 / 2) * waveMomentum4 m hm q 0 * hp -
      (1 / 2) * waveMomentum4 m hm p 0 * hq
  · simp
    linear_combination (1 / 2) * waveMomentum4 m hm q 1 * hp -
      (1 / 2) * waveMomentum4 m hm p 1 * hq
  · simp
    linear_combination (1 / 2) * waveMomentum4 m hm q 2 * hp -
      (1 / 2) * waveMomentum4 m hm p 2 * hq
  · simp
    linear_combination (1 / 2) * waveMomentum4 m hm q 3 * hp -
      (1 / 2) * waveMomentum4 m hm p 3 * hq

theorem kernelPlus_conserved (m : ℝ) (hm : 0 < m) (p q : Momentum) (b : Fin 4) :
    ∑ a : Fin 4, minkowskiMat a a *
      (waveMomentum4 m hm p a + waveMomentum4 m hm q a) * kernelPlus m hm p q a b = 0 := by
  have hp := waveMomentum4_lorentzInner_self m hm p
  have hq := waveMomentum4_lorentzInner_self m hm q
  rw [lorentzInner_expand] at hp hq
  simp only [kernelPlus, Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
    lorentzInner_expand]
  fin_cases b
  · simp
    linear_combination (1 / 2) * waveMomentum4 m hm q 0 * hp +
      (1 / 2) * waveMomentum4 m hm p 0 * hq
  · simp
    linear_combination (1 / 2) * waveMomentum4 m hm q 1 * hp +
      (1 / 2) * waveMomentum4 m hm p 1 * hq
  · simp
    linear_combination (1 / 2) * waveMomentum4 m hm q 2 * hp +
      (1 / 2) * waveMomentum4 m hm p 2 * hq
  · simp
    linear_combination (1 / 2) * waveMomentum4 m hm q 3 * hp +
      (1 / 2) * waveMomentum4 m hm p 3 * hq

private theorem norm_waveMomentum4_le (m : ℝ) (hm : 0 < m) (p : Momentum) :
    ‖waveMomentum4 m hm p‖ ≤ 2 * Real.pi * onShellEnergy m hm p := by
  have hωp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · rw [waveMomentum4_zero, Real.norm_of_nonneg (by positivity)]
  · rw [waveMomentum4_succ, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hle : |p i| ≤ ‖p‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p i
    have hω : ‖p‖ ≤ onShellEnergy m hm p := by
      have hsq := onShellEnergy_sq m hm p
      nlinarith [norm_nonneg p, sq_nonneg m]
    exact mul_le_mul_of_nonneg_left (hle.trans hω) (by positivity)

private theorem norm_waveMomentum4_apply_le (m : ℝ) (hm : 0 < m) (p : Momentum) (μ : Fin 4) :
    |waveMomentum4 m hm p μ| ≤ 2 * Real.pi * onShellEnergy m hm p := by
  have h := norm_le_pi_norm (waveMomentum4 m hm p) μ
  rw [Real.norm_eq_abs] at h
  exact h.trans (norm_waveMomentum4_le m hm p)

private theorem abs_lorentzInner_waveMomentum4_le (m : ℝ) (hm : 0 < m) (p q : Momentum) :
    |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q)| ≤
      4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
  rw [lorentzInner_expand]
  have hωp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
  have hωq : 0 < onShellEnergy m hm q := onShellEnergy_pos m hm q
  have hp := norm_waveMomentum4_apply_le m hm p
  have hq := norm_waveMomentum4_apply_le m hm q
  have hmul_eq : (2 * Real.pi * onShellEnergy m hm p) * (2 * Real.pi * onShellEnergy m hm q) =
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by ring
  have h0 : |-(waveMomentum4 m hm p 0 * waveMomentum4 m hm q 0)| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_neg, abs_mul, ← hmul_eq]
    exact mul_le_mul (hp 0) (hq 0) (abs_nonneg _) (by positivity)
  have h1 : |waveMomentum4 m hm p 1 * waveMomentum4 m hm q 1| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, ← hmul_eq]
    exact mul_le_mul (hp 1) (hq 1) (abs_nonneg _) (by positivity)
  have h2 : |waveMomentum4 m hm p 2 * waveMomentum4 m hm q 2| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, ← hmul_eq]
    exact mul_le_mul (hp 2) (hq 2) (abs_nonneg _) (by positivity)
  have h3 : |waveMomentum4 m hm p 3 * waveMomentum4 m hm q 3| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, ← hmul_eq]
    exact mul_le_mul (hp 3) (hq 3) (abs_nonneg _) (by positivity)
  have hneg : -waveMomentum4 m hm p 0 * waveMomentum4 m hm q 0 =
      -(waveMomentum4 m hm p 0 * waveMomentum4 m hm q 0) := by ring
  rw [hneg]
  have htri := abs_add_le
    (-(waveMomentum4 m hm p 0 * waveMomentum4 m hm q 0) +
      waveMomentum4 m hm p 1 * waveMomentum4 m hm q 1 +
      waveMomentum4 m hm p 2 * waveMomentum4 m hm q 2)
    (waveMomentum4 m hm p 3 * waveMomentum4 m hm q 3)
  have htri2 := abs_add_le
    (-(waveMomentum4 m hm p 0 * waveMomentum4 m hm q 0) +
      waveMomentum4 m hm p 1 * waveMomentum4 m hm q 1)
    (waveMomentum4 m hm p 2 * waveMomentum4 m hm q 2)
  have htri3 := abs_add_le
    (-(waveMomentum4 m hm p 0 * waveMomentum4 m hm q 0))
    (waveMomentum4 m hm p 1 * waveMomentum4 m hm q 1)
  linarith

private theorem abs_kernelMinus_le (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) :
    |kernelMinus m hm p q a b| ≤
      4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
  unfold kernelMinus
  have hωp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
  have hωq : 0 < onShellEnergy m hm q := onShellEnergy_pos m hm q
  have hp := norm_waveMomentum4_apply_le m hm p
  have hq := norm_waveMomentum4_apply_le m hm q
  have hη : |minkowskiMat (d := 4) a b| ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
  have hlin := abs_lorentzInner_waveMomentum4_le m hm p q
  have hm2 : (2 * Real.pi * m) ^ 2 ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    have h1 : m ≤ onShellEnergy m hm p := onShellEnergy_ge_mass m hm p
    have h2 : m ≤ onShellEnergy m hm q := onShellEnergy_ge_mass m hm q
    have h3 : m ^ 2 ≤ onShellEnergy m hm p * onShellEnergy m hm q := by nlinarith
    have h4 : (2 * Real.pi * m) ^ 2 = (2 * Real.pi) ^ 2 * m ^ 2 := by ring
    rw [h4]
    nlinarith [sq_nonneg (2 * Real.pi)]
  have hprod1 : |waveMomentum4 m hm p a * waveMomentum4 m hm q b| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul]
    have hle := mul_le_mul (hp a) (hq b) (abs_nonneg _) (by positivity)
    exact hle.trans_eq (by ring)
  have hprod2 : |waveMomentum4 m hm p b * waveMomentum4 m hm q a| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul]
    have hle := mul_le_mul (hp b) (hq a) (abs_nonneg _) (by positivity)
    exact hle.trans_eq (by ring)
  have h1 := abs_sub
    ((1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
      waveMomentum4 m hm p b * waveMomentum4 m hm q a))
    ((1 / 2 : ℝ) * minkowskiMat a b *
      (lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2))
  have h2 : |(1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
      waveMomentum4 m hm p b * waveMomentum4 m hm q a)| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_add_le (waveMomentum4 m hm p a * waveMomentum4 m hm q b)
      (waveMomentum4 m hm p b * waveMomentum4 m hm q a)]
  have h3 : |(1 / 2 : ℝ) * minkowskiMat a b *
      (lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)| ≤
      (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) +
        (2 * Real.pi * m) ^ 2| ≤
        5 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
      have htri := abs_add_le (lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q))
        ((2 * Real.pi * m) ^ 2)
      rw [abs_of_nonneg (sq_nonneg (2 * Real.pi * m))] at htri
      linarith
    have hmul := mul_le_mul hη hsum (abs_nonneg _) zero_le_one
    linarith
  have hpos : 0 ≤ (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    positivity
  linarith

private theorem abs_kernelPlus_le (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) :
    |kernelPlus m hm p q a b| ≤
      4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
  unfold kernelPlus
  have hωp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
  have hωq : 0 < onShellEnergy m hm q := onShellEnergy_pos m hm q
  have hp := norm_waveMomentum4_apply_le m hm p
  have hq := norm_waveMomentum4_apply_le m hm q
  have hη : |minkowskiMat (d := 4) a b| ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
  have hlin := abs_lorentzInner_waveMomentum4_le m hm p q
  have hm2 : (2 * Real.pi * m) ^ 2 ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    have h1 : m ≤ onShellEnergy m hm p := onShellEnergy_ge_mass m hm p
    have h2 : m ≤ onShellEnergy m hm q := onShellEnergy_ge_mass m hm q
    have h3 : m ^ 2 ≤ onShellEnergy m hm p * onShellEnergy m hm q := by nlinarith
    have h4 : (2 * Real.pi * m) ^ 2 = (2 * Real.pi) ^ 2 * m ^ 2 := by ring
    rw [h4]
    nlinarith [sq_nonneg (2 * Real.pi)]
  have hprod1 : |waveMomentum4 m hm p a * waveMomentum4 m hm q b| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul]
    have hle := mul_le_mul (hp a) (hq b) (abs_nonneg _) (by positivity)
    exact hle.trans_eq (by ring)
  have hprod2 : |waveMomentum4 m hm p b * waveMomentum4 m hm q a| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul]
    have hle := mul_le_mul (hp b) (hq a) (abs_nonneg _) (by positivity)
    exact hle.trans_eq (by ring)
  have h1 := abs_add_le
    ((1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
      waveMomentum4 m hm p b * waveMomentum4 m hm q a))
    ((1 / 2 : ℝ) * minkowskiMat a b *
      (-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2))
  have h2 : |(1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
      waveMomentum4 m hm p b * waveMomentum4 m hm q a)| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_add_le (waveMomentum4 m hm p a * waveMomentum4 m hm q b)
      (waveMomentum4 m hm p b * waveMomentum4 m hm q a)]
  have h3 : |(1 / 2 : ℝ) * minkowskiMat a b *
      (-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)| ≤
      (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) +
        (2 * Real.pi * m) ^ 2| ≤
        5 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
      have htri := abs_add_le (-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q))
        ((2 * Real.pi * m) ^ 2)
      rw [abs_neg, abs_of_nonneg (sq_nonneg (2 * Real.pi * m))] at htri
      linarith
    have hmul := mul_le_mul hη hsum (abs_nonneg _) zero_le_one
    linarith
  have hpos : 0 ≤ (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    positivity
  linarith

private theorem integrable_energy_pow_mul_restriction (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    Integrable (fun p : Momentum =>
      onShellEnergy m hm p ^ n * ‖massShellRestrictionFn m hm f p‖) volume := by
  have htg : Function.HasTemperateGrowth (fun p : Momentum => (onShellEnergy m hm p : ℂ) ^ n) :=
    (Complex.ofRealCLM.hasTemperateGrowth.comp (onShellEnergy_hasTemperateGrowth m hm)).pow n
  let g : SchwartzMap Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun p : Momentum => (onShellEnergy m hm p : ℂ) ^ n)
      (massShellRestrictionSchwartz m hm f)
  have hi := (g.integrable (μ := volume)).norm
  refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [g]
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (onShellEnergy_pos m hm p).le, massShellRestrictionSchwartz_eq]

private theorem integrable_energy_pow_mul_restriction_massShell (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    Integrable (fun p : Momentum =>
      onShellEnergy m hm p ^ n * ‖massShellRestrictionFn m hm f p‖) (massShellMeasure m hm) :=
  (integrable_energy_pow_mul_restriction m hm f n).of_measure_le_smul
    ENNReal.ofReal_ne_top (massShellMeasure_le_smul_volume m hm)

private theorem bdd_energy_pow_mul_restriction (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Momentum,
      onShellEnergy m hm p ^ n * ‖massShellRestrictionFn m hm f p‖ ≤ M := by
  have htg : Function.HasTemperateGrowth (fun p : Momentum => (onShellEnergy m hm p : ℂ) ^ n) :=
    (Complex.ofRealCLM.hasTemperateGrowth.comp (onShellEnergy_hasTemperateGrowth m hm)).pow n
  let g : SchwartzMap Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun p : Momentum => (onShellEnergy m hm p : ℂ) ^ n)
      (massShellRestrictionSchwartz m hm f)
  refine ⟨SchwartzMap.seminorm ℝ 0 0 g, apply_nonneg _ _, fun p => ?_⟩
  have h := SchwartzMap.le_seminorm ℝ 0 0 g p
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  dsimp only [g] at h
  rwa [SchwartzMap.smulLeftCLM_apply_apply htg, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (onShellEnergy_pos m hm p).le, massShellRestrictionSchwartz_eq] at h

private def invNormSq (u : Momentum) : ℝ := (‖u‖ ^ 2)⁻¹

private theorem integrable_inv_norm_sq_ball :
    Integrable (fun u : Momentum => if ‖u‖ < 1 then invNormSq u else (0 : ℝ)) volume := by
  have hball : IntegrableOn (fun u : Momentum => (‖u‖ ^ 2)⁻¹) (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (E := Momentum) (C := 1) (α := 2) (r := 1)
      (by simp) (by norm_num [finrank_euclideanSpace_fin]) ?_ ?_
    · filter_upwards with u
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), one_mul,
        Real.rpow_neg (norm_nonneg u), Real.rpow_two]
    · exact ((continuous_norm.pow 2).measurable.inv).aestronglyMeasurable
  have hmeas : MeasurableSet (Metric.ball (0 : Momentum) 1) := Metric.isOpen_ball.measurableSet
  have hind := (integrable_indicator_iff hmeas).2 hball
  refine hind.congr (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : ‖u‖ < 1
  · simp [Metric.mem_ball, dist_zero_right, hu, invNormSq]
  · simp [Metric.mem_ball, dist_zero_right, hu]

private theorem integrable_inv_sub_norm_sq_mul_prod (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n₁ n₂ : ℕ) :
    Integrable (fun pq : Momentum × Momentum =>
      invNormSq (pq.1 - pq.2) *
        ((onShellEnergy m hm pq.1 ^ n₁ * ‖massShellRestrictionFn m hm f pq.1‖) *
         (onShellEnergy m hm pq.2 ^ n₂ * ‖massShellRestrictionFn m hm f pq.2‖)))
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let g₁ : Momentum → ℝ := fun p => onShellEnergy m hm p ^ n₁ * ‖massShellRestrictionFn m hm f p‖
  let g₂ : Momentum → ℝ := fun q => onShellEnergy m hm q ^ n₂ * ‖massShellRestrictionFn m hm f q‖
  let K : Momentum → ℝ := fun u => if ‖u‖ < 1 then (‖u‖ ^ 2)⁻¹ else 0
  have hg₁_int : Integrable g₁ volume := integrable_energy_pow_mul_restriction m hm f n₁
  have hg₂_int : Integrable g₂ volume := integrable_energy_pow_mul_restriction m hm f n₂
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := bdd_energy_pow_mul_restriction m hm f n₁
  have hK_int : Integrable K volume := integrable_inv_norm_sq_ball
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
      ((continuous_norm.pow 2).measurable.inv) measurable_const
  have hK_nn : ∀ u, 0 ≤ K u := fun u => by
    dsimp only [K]; split_ifs <;> positivity
  have hinner_meas : Measurable (fun pq : Momentum × Momentum => K (pq.1 - pq.2) * (M₁ * g₂ pq.2)) := by
    have hg₂_cont : Continuous g₂ :=
      ((onShellEnergy_contDiff m hm).continuous.pow n₂).mul
        (massShellRestrictionFn_continuous m hm f).norm
    exact (hK_meas.comp (continuous_fst.sub continuous_snd).measurable).mul
      (measurable_const.mul (hg₂_cont.measurable.comp measurable_snd))
  have hinner_int : Integrable (fun pq : Momentum × Momentum => K (pq.1 - pq.2) * (M₁ * g₂ pq.2))
      (volume.prod volume) := by
    rw [integrable_prod_iff' hinner_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun q => ?_, ?_⟩
    · exact (hK_int.comp_sub_right q).mul_const (M₁ * g₂ q)
    · have heq : (fun q : Momentum => ∫ p : Momentum, ‖K (p - q) * (M₁ * g₂ q)‖) =
          fun q => (∫ u : Momentum, K u) * (M₁ * g₂ q) := by
        funext q
        have hpos : ∀ p, ‖K (p - q) * (M₁ * g₂ q)‖ = K (p - q) * (M₁ * g₂ q) := fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (hK_nn _) (mul_nonneg hM₁_nn
            (mul_nonneg (pow_nonneg (onShellEnergy_pos m hm q).le _) (norm_nonneg _))))]
        simp_rw [hpos]
        rw [integral_mul_const, integral_sub_right_eq_self K q]
      rw [heq]
      exact (hg₂_int.const_mul M₁).const_mul (∫ u : Momentum, K u)
  have houter_int : Integrable (fun pq : Momentum × Momentum => g₁ pq.1 * g₂ pq.2)
      (volume.prod volume) := hg₁_int.mul_prod hg₂_int
  have hvol_int : Integrable (fun pq : Momentum × Momentum =>
      (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
        (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2)) (volume.prod volume) := by
      have hg₁_cont : Continuous g₁ :=
        ((onShellEnergy_contDiff m hm).continuous.pow n₁).mul
          (massShellRestrictionFn_continuous m hm f).norm
      have hg₂_cont : Continuous g₂ :=
        ((onShellEnergy_contDiff m hm).continuous.pow n₂).mul
          (massShellRestrictionFn_continuous m hm f).norm
      exact ((((continuous_fst.sub continuous_snd).norm.pow 2).measurable.inv).mul
        ((hg₁_cont.measurable.comp measurable_fst).mul
          (hg₂_cont.measurable.comp measurable_snd))).aestronglyMeasurable
    refine (hinner_int.add houter_int).mono' hmeas (Filter.Eventually.of_forall fun pq => ?_)
    have hg₁_nn : 0 ≤ g₁ pq.1 := mul_nonneg (pow_nonneg (onShellEnergy_pos m hm pq.1).le _) (norm_nonneg _)
    have hg₂_nn : 0 ≤ g₂ pq.2 := mul_nonneg (pow_nonneg (onShellEnergy_pos m hm pq.2).le _) (norm_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg hg₁_nn hg₂_nn))]
    change (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2) ≤
      K (pq.1 - pq.2) * (M₁ * g₂ pq.2) + g₁ pq.1 * g₂ pq.2
    by_cases hlt : ‖pq.1 - pq.2‖ < 1
    · have hKeq : K (pq.1 - pq.2) = (‖pq.1 - pq.2‖ ^ 2)⁻¹ := by simp [K, hlt]
      have h1 : (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2) ≤
          K (pq.1 - pq.2) * (M₁ * g₂ pq.2) := by
        rw [hKeq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM₁ pq.1) hg₂_nn)
          (inv_nonneg.mpr (sq_nonneg _))
      linarith [mul_nonneg hg₁_nn hg₂_nn]
    · have hge : 1 ≤ ‖pq.1 - pq.2‖ := le_of_not_gt hlt
      have hinv : (‖pq.1 - pq.2‖ ^ 2)⁻¹ ≤ 1 := by
        have hsq : (1 : ℝ) ≤ ‖pq.1 - pq.2‖ ^ 2 := by nlinarith
        exact inv_le_one_of_one_le₀ hsq
      have h1 : (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2) ≤ g₁ pq.1 * g₂ pq.2 :=
        mul_le_of_le_one_left (mul_nonneg hg₁_nn hg₂_nn) hinv
      have h2 : 0 ≤ K (pq.1 - pq.2) * (M₁ * g₂ pq.2) :=
        mul_nonneg (hK_nn _) (mul_nonneg hM₁_nn hg₂_nn)
      linarith
  have hmeas_le : (massShellMeasure m hm).prod (massShellMeasure m hm) ≤
      (ENNReal.ofReal (1 / (2 * m)) * ENNReal.ofReal (1 / (2 * m))) •
        (volume.prod volume) := by
    have h1 := Measure.prod_mono (massShellMeasure_le_smul_volume m hm)
      (massShellMeasure_le_smul_volume m hm)
    simpa [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] using h1
  exact hvol_int.of_measure_le_smul (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    hmeas_le

private theorem hasFDerivAt_oscInt_term (K : Fin 4 → ℝ) (A : ℂ) (x : Fin 4 → ℝ) :
    HasFDerivAt
      (fun y : Fin 4 → ℝ => A * Complex.exp ((∑ μ : Fin 4, y μ * K μ : ℝ) * Complex.I))
      (∑ c : Fin 4,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
          (A * ((K c : ℂ) * Complex.I) *
            Complex.exp ((∑ μ : Fin 4, x μ * K μ : ℝ) * Complex.I))) x := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ∑ c : Fin 4, K c • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c)
  have hL : HasFDerivAt (fun y : Fin 4 → ℝ => ∑ μ : Fin 4, y μ * K μ) L x := by
    have hfun : (fun y : Fin 4 → ℝ => ∑ μ : Fin 4, y μ * K μ) = fun y => L y := by
      funext y
      simp only [L, Fin.sum_univ_four]
      simp [mul_comm]
    rw [hfun]
    exact L.hasFDerivAt
  have hC : HasFDerivAt (fun y : Fin 4 → ℝ => ((∑ μ : Fin 4, y μ * K μ : ℝ) : ℂ) * Complex.I)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
        Complex.ofRealCLM).comp L) x := by
    have h1 : HasFDerivAt (fun r : ℝ => (r : ℂ) * Complex.I)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp Complex.ofRealCLM)
        (∑ μ : Fin 4, x μ * K μ) := by
      have hlin : (fun r : ℝ => (r : ℂ) * Complex.I) =
          fun r => ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
            Complex.ofRealCLM) r := by
        funext r
        simp [ContinuousLinearMap.smulRight_apply]
      rw [hlin]
      exact ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
        Complex.ofRealCLM).hasFDerivAt
    exact h1.comp x hL
  have hcomp :=
    ((Complex.hasDerivAt_exp
      (((∑ μ : Fin 4, x μ * K μ : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp x hC
  have hmul := hcomp.const_mul A
  have hf_eq : A • ((ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ
          (Complex.exp (((∑ μ : Fin 4, x μ * K μ : ℝ) : ℂ) * Complex.I)))).comp
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
        Complex.ofRealCLM).comp L)) =
      ∑ c : Fin 4,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
          (A * ((K c : ℂ) * Complex.I) *
            Complex.exp ((∑ μ : Fin 4, x μ * K μ : ℝ) * Complex.I)) := by
    ext v
    simp only [L, Fin.sum_univ_four]
    simp [Complex.real_smul]
    ring
  rw [hf_eq] at hmul
  exact hmul

private theorem norm_oscInt_fderiv_le (K : Fin 4 → ℝ) (A : ℂ) (x : Fin 4 → ℝ) :
    ‖∑ c : Fin 4,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
        (A * ((K c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4, x μ * K μ : ℝ) * Complex.I))‖ ≤
      4 * ‖K‖ * ‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c : Fin 4,
      ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
          (A * ((K c : ℂ) * Complex.I) *
            Complex.exp ((∑ μ : Fin 4, x μ * K μ : ℝ) * Complex.I))‖ ≤
        ‖K‖ * ‖A‖ := fun c => by
    have hproj : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul, ContinuousLinearMap.proj_apply]
      exact norm_le_pi_norm v c
    have hsmul : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
        (A * ((K c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4, x μ * K μ : ℝ) * Complex.I))‖ ≤
        1 * ‖A * ((K c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4, x μ * K μ : ℝ) * Complex.I)‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right hproj (norm_nonneg _)
    rw [one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real] at hsmul
    exact hsmul.trans (by
      rw [mul_comm ‖K‖ ‖A‖]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm K c) (norm_nonneg A))
  calc ∑ c : Fin 4,
        ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
            (A * ((K c : ℂ) * Complex.I) *
              Complex.exp ((∑ μ : Fin 4, x μ * K μ : ℝ) * Complex.I))‖
      ≤ ∑ _c : Fin 4, ‖K‖ * ‖A‖ := Finset.sum_le_sum fun c _ => hterm c
    _ = 4 * ‖K‖ * ‖A‖ := by simp; ring

private theorem oscInt_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : α → Fin 4 → ℝ) (A : α → ℂ)
    (hK : AEStronglyMeasurable K μ) (hA : AEStronglyMeasurable A μ)
    (hA0 : Integrable (fun z => ‖A z‖) μ) (x : Fin 4 → ℝ) :
    Integrable (fun z => A z * Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I)) μ := by
  have hcont_phase : Continuous (fun v : Fin 4 → ℝ =>
      Complex.exp (((∑ i : Fin 4, x i * v i : ℝ) : ℂ) * Complex.I)) := by
    refine Complex.continuous_exp.comp ?_
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  refine hA0.mono' (hA.mul (hcont_phase.comp_aestronglyMeasurable hK))
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem norm_exp_ofReal_mul_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  set δ := θ₁ - θ₂
  have hfact : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
      Complex.exp ((θ₂ : ℂ) * Complex.I) * (Complex.exp ((δ : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; dsimp only [δ]; push_cast; ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |δ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
      sub_zero]
    have hcos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (δ / 2)
      have h2 := Real.sin_sq_add_cos_sq (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h1
      linarith
    have hsin : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
      have h1 := Real.sin_two_mul (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h1
      exact h1
    have htrig : (Real.cos δ - 1) * (Real.cos δ - 1) + Real.sin δ * Real.sin δ =
        4 * Real.sin (δ / 2) ^ 2 := by
      have h2 := Real.sin_sq_add_cos_sq (δ / 2)
      rw [hcos, hsin]
      linear_combination 4 * Real.sin (δ / 2) ^ 2 * h2
    rw [htrig]
    have hle : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
    have hsq' : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((δ : ℂ) * Complex.I) - 1), abs_nonneg δ]

private theorem hasFDerivAt_oscInt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : α → Fin 4 → ℝ) (A : α → ℂ)
    (hK : AEStronglyMeasurable K μ) (hA : AEStronglyMeasurable A μ)
    (hA0 : Integrable (fun z => ‖A z‖) μ)
    (hA1 : Integrable (fun z => ‖K z‖ * ‖A z‖) μ)
    (x : Fin 4 → ℝ) :
    HasFDerivAt
      (fun y : Fin 4 → ℝ =>
        ∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ)
      (∑ c : Fin 4,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
          (∫ z, A z * ((K z c : ℂ) * Complex.I) *
            Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ)) x := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℂ := ∑ c : Fin 4,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
      (∫ z, A z * ((K z c : ℂ) * Complex.I) *
        Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ)
  have hmeas_term : ∀ c : Fin 4,
      AEStronglyMeasurable (fun z => A z * ((K z c : ℂ) * Complex.I) *
        Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I)) μ := fun c => by
    have hKc : AEStronglyMeasurable (fun z => ((K z c : ℂ) * Complex.I)) μ :=
      ((Complex.continuous_ofReal.comp
        (continuous_apply (A := fun _ : Fin 4 => ℝ) c)).mul
        continuous_const).comp_aestronglyMeasurable hK
    have hcont_phase : Continuous (fun v : Fin 4 → ℝ =>
        Complex.exp (((∑ i : Fin 4, x i * v i : ℝ) : ℂ) * Complex.I)) := by
      refine Complex.continuous_exp.comp ?_
      refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    exact (hA.mul hKc).mul (hcont_phase.comp_aestronglyMeasurable hK)
  have hint_term : ∀ c : Fin 4,
      Integrable (fun z => A z * ((K z c : ℂ) * Complex.I) *
        Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I)) μ := fun c => by
    refine hA1.mono' (hmeas_term c) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, mul_comm ‖A z‖]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (K z) c) (norm_nonneg _)
  let g : (Fin 4 → ℝ) → α → ℂ := fun y z =>
    A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) -
      A z * Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) -
      ∑ c : Fin 4, ((y c - x c : ℝ) : ℂ) *
        (A z * ((K z c : ℂ) * Complex.I) *
          Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I))
  have hdiff_eq : ∀ y : Fin 4 → ℝ,
      (∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ) -
        (∫ z, A z * Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ) - L (y - x) =
        ∫ z, g y z ∂μ := fun y => by
    have hL_eval : L (y - x) = ∑ c : Fin 4, ((y c - x c : ℝ) : ℂ) *
        ∫ z, A z * ((K z c : ℂ) * Complex.I) *
          Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ := by
      dsimp only [L]
      simp [Fin.sum_univ_four, Complex.real_smul]
    have hL_int : L (y - x) = ∫ z, ∑ c : Fin 4, ((y c - x c : ℝ) : ℂ) *
        (A z * ((K z c : ℂ) * Complex.I) *
          Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I)) ∂μ := by
      rw [hL_eval, integral_finsetSum Finset.univ fun c _ => (hint_term c).const_mul _]
      refine Finset.sum_congr rfl fun c _ => (integral_const_mul _ _).symm
    have h1 := oscInt_integrable K A hK hA hA0 y
    have h2 := oscInt_integrable K A hK hA hA0 x
    have h12 : Integrable (fun z =>
        A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) -
        A z * Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I)) μ := h1.sub h2
    have h3 : Integrable (fun z => ∑ c : Fin 4, ((y c - x c : ℝ) : ℂ) *
        (A z * ((K z c : ℂ) * Complex.I) *
          Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I))) μ :=
      integrable_finsetSum Finset.univ fun c _ => (hint_term c).const_mul _
    rw [hL_int, ← integral_sub h1 h2, ← integral_sub h12 h3]
  have hg_meas : ∀ y : Fin 4 → ℝ, AEStronglyMeasurable (fun z => ‖y - x‖⁻¹ * ‖g y z‖) μ := fun y => by
    have h1 := (oscInt_integrable K A hK hA hA0 y).aestronglyMeasurable
    have h2 := (oscInt_integrable K A hK hA hA0 x).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun z => ∑ c : Fin 4, ((y c - x c : ℝ) : ℂ) *
        (A z * ((K z c : ℂ) * Complex.I) *
          Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I))) μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun c _ => (hmeas_term c).const_mul _
    exact ((h1.sub h2).sub h3).norm.const_mul _
  have hg_bound : ∀ y z, ‖‖y - x‖⁻¹ * ‖g y z‖‖ ≤ 8 * (‖K z‖ * ‖A z‖) := fun y z => by
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
    by_cases hyx : y = x
    · subst hyx
      simp only [sub_self, norm_zero, _root_.inv_zero, zero_mul]
      positivity
    · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have h1 : ‖A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) -
            A z * Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I)‖ ≤
          4 * ‖y - x‖ * (‖K z‖ * ‖A z‖) := by
        rw [← mul_sub, norm_mul]
        have hph : |(∑ i : Fin 4, y i * K z i) - ∑ i : Fin 4, x i * K z i| ≤
            4 * ‖y - x‖ * ‖K z‖ := by
          have hsub : (∑ i : Fin 4, y i * K z i) - ∑ i : Fin 4, x i * K z i =
              ∑ i : Fin 4, (y i - x i) * K z i := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hsub]
          calc |∑ i : Fin 4, (y i - x i) * K z i|
              ≤ ∑ i : Fin 4, |(y i - x i) * K z i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin 4, ‖y - x‖ * ‖K z‖ := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul]
                exact mul_le_mul (by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (y - x) i)
                  (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (K z) i)
                  (abs_nonneg _) (norm_nonneg _)
            _ = 4 * ‖y - x‖ * ‖K z‖ := by simp; ring
        have hle := mul_le_mul_of_nonneg_left
          ((norm_exp_ofReal_mul_I_sub_le _ _).trans hph) (norm_nonneg (A z))
        exact hle.trans_eq (by ring)
      have h2 : ‖∑ c : Fin 4, ((y c - x c : ℝ) : ℂ) *
            (A z * ((K z c : ℂ) * Complex.I) *
              Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I))‖ ≤
          4 * ‖y - x‖ * (‖K z‖ * ‖A z‖) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ c : Fin 4, ‖((y c - x c : ℝ) : ℂ) *
              (A z * ((K z c : ℂ) * Complex.I) *
                Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I))‖
            ≤ ∑ _c : Fin 4, ‖y - x‖ * (‖K z‖ * ‖A z‖) := by
              refine Finset.sum_le_sum fun c _ => ?_
              rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real]
              have hc1 : ‖y c - x c‖ ≤ ‖y - x‖ := by
                simpa [Pi.sub_apply] using norm_le_pi_norm (y - x) c
              have hc2 : ‖K z c‖ ≤ ‖K z‖ := norm_le_pi_norm (K z) c
              have hprod := mul_le_mul hc1
                (mul_le_mul_of_nonneg_left hc2 (norm_nonneg (A z)))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
              exact hprod.trans_eq (by ring)
          _ = 4 * ‖y - x‖ * (‖K z‖ * ‖A z‖) := by simp; ring
      have hg_le : ‖g y z‖ ≤ 8 * ‖y - x‖ * (‖K z‖ * ‖A z‖) := by
        dsimp only [g]
        calc ‖_ - _ - _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ 4 * ‖y - x‖ * (‖K z‖ * ‖A z‖) + 4 * ‖y - x‖ * (‖K z‖ * ‖A z‖) := add_le_add h1 h2
          _ = 8 * ‖y - x‖ * (‖K z‖ * ‖A z‖) := by ring
      have hmul := mul_le_mul_of_nonneg_left hg_le (inv_nonneg.mpr hpos.le)
      exact hmul.trans_eq (by field_simp [hpos.ne'])
  have hg_lim : ∀ z, Filter.Tendsto (fun y => ‖y - x‖⁻¹ * ‖g y z‖) (𝓝 x) (𝓝 0) := fun z => by
    have ht := hasFDerivAt_iff_tendsto.mp (hasFDerivAt_oscInt_term (K z) (A z) x)
    have hfun : (fun y : Fin 4 → ℝ => ‖y - x‖⁻¹ * ‖A z * Complex.exp ((∑ μ : Fin 4, y μ * K z μ : ℝ) * Complex.I) -
        A z * Complex.exp ((∑ μ : Fin 4, x μ * K z μ : ℝ) * Complex.I) -
        (∑ c : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
          (A z * ((K z c : ℂ) * Complex.I) *
            Complex.exp ((∑ μ : Fin 4, x μ * K z μ : ℝ) * Complex.I))) (y - x)‖) =
        fun y => ‖y - x‖⁻¹ * ‖g y z‖ := by
      funext y
      dsimp only [g]
      simp [Fin.sum_univ_four, Complex.real_smul]
    rwa [hfun] at ht
  have htendsto_int := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝 x) (F := fun y z => ‖y - x‖⁻¹ * ‖g y z‖) (f := fun _ => (0 : ℝ))
    (bound := fun z => 8 * (‖K z‖ * ‖A z‖))
    (Filter.Eventually.of_forall hg_meas)
    (Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall (hg_bound y))
    (hA1.const_mul 8)
    (Filter.Eventually.of_forall hg_lim)
  simp only [integral_zero] at htendsto_int
  rw [hasFDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htendsto_int
    (fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) (fun y => ?_)
  change ‖y - x‖⁻¹ * ‖(∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ) -
    (∫ z, A z * Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ) - L (y - x)‖ ≤ _
  rw [hdiff_eq y]
  calc ‖y - x‖⁻¹ * ‖∫ z, g y z ∂μ‖
      ≤ ‖y - x‖⁻¹ * ∫ z, ‖g y z‖ ∂μ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr (norm_nonneg _))
    _ = ∫ z, ‖y - x‖⁻¹ * ‖g y z‖ ∂μ := (integral_const_mul _ _).symm

private theorem contDiff_nat_oscInt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : α → Fin 4 → ℝ) (hK : AEStronglyMeasurable K μ) :
    ∀ (n : ℕ) (A : α → ℂ),
      AEStronglyMeasurable A μ →
      (∀ k : ℕ, Integrable (fun z => ‖K z‖ ^ k * ‖A z‖) μ) →
      ContDiff ℝ n (fun x : Fin 4 → ℝ =>
        ∫ z, A z * Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ) := by
  intro n
  induction n with
  | zero =>
    intro A hA hmom
    rw [Nat.cast_zero, contDiff_zero]
    have hA0 : Integrable (fun z => ‖A z‖) μ := by
      simpa only [pow_zero, one_mul] using hmom 0
    refine continuous_of_dominated (bound := fun z => ‖A z‖)
      (fun x => (oscInt_integrable K A hK hA hA0 x).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun z => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
      hA0 (Filter.Eventually.of_forall fun z => ?_)
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  | succ n ih =>
    intro A hA hmom
    have hA0 : Integrable (fun z => ‖A z‖) μ := by
      simpa only [pow_zero, one_mul] using hmom 0
    have hA1 : Integrable (fun z => ‖K z‖ * ‖A z‖) μ := by
      simpa only [pow_one] using hmom 1
    have hfd : ∀ x, HasFDerivAt
        (fun y : Fin 4 → ℝ =>
          ∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ)
        (∑ c : Fin 4,
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
            (∫ z, A z * ((K z c : ℂ) * Complex.I) *
              Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ)) x :=
      fun x => hasFDerivAt_oscInt K A hK hA hA0 hA1 x
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hfd x).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have hfderiv_eq : fderiv ℝ (fun y : Fin 4 → ℝ =>
        ∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ) =
        fun x => ∑ c : Fin 4,
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).smulRight
            (∫ z, A z * ((K z c : ℂ) * Complex.I) *
              Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ) := by
      funext x
      exact (hfd x).fderiv
    rw [hfderiv_eq]
    refine ContDiff.sum fun c _ => ?_
    let T : ℂ →L[ℝ] ((Fin 4 → ℝ) →L[ℝ] ℂ) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Fin 4 → ℝ) ℂ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c)
    refine T.contDiff.comp (ih (fun z => A z * ((K z c : ℂ) * Complex.I)) ?_ fun k => ?_)
    · exact hA.mul (((Complex.continuous_ofReal.comp
        (continuous_apply (A := fun _ : Fin 4 => ℝ) c)).mul
        continuous_const).comp_aestronglyMeasurable hK)
    · have hmeas : AEStronglyMeasurable
          (fun z => ‖K z‖ ^ k * ‖A z * ((K z c : ℂ) * Complex.I)‖) μ :=
        (hK.norm.pow k).mul ((hA.mul (((Complex.continuous_ofReal.comp
          (continuous_apply (A := fun _ : Fin 4 => ℝ) c)).mul
          continuous_const).comp_aestronglyMeasurable hK)).norm)
      refine (hmom (k + 1)).mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
        norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, pow_succ]
      calc ‖K z‖ ^ k * (‖A z‖ * ‖K z c‖)
          = ‖K z‖ ^ k * ‖K z c‖ * ‖A z‖ := by ring
        _ ≤ ‖K z‖ ^ k * ‖K z‖ * ‖A z‖ := by
            gcongr
            exact norm_le_pi_norm (K z) c

private theorem contDiff_oscInt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : α → Fin 4 → ℝ) (A : α → ℂ)
    (hK : AEStronglyMeasurable K μ) (hA : AEStronglyMeasurable A μ)
    (hmom : ∀ n : ℕ, Integrable (fun z => ‖K z‖ ^ n * ‖A z‖) μ) :
    ContDiff ℝ ∞ (fun x : Fin 4 → ℝ =>
      ∫ z, A z * Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ) :=
  contDiff_infty.2 fun n => contDiff_nat_oscInt K hK n A hA hmom

private theorem pd_oscInt_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : α → Fin 4 → ℝ) (A : α → ℂ)
    (hK : AEStronglyMeasurable K μ) (hA : AEStronglyMeasurable A μ)
    (hA0 : Integrable (fun z => ‖A z‖) μ)
    (hA1 : Integrable (fun z => ‖K z‖ * ‖A z‖) μ)
    (c : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun y : Fin 4 → ℝ =>
      (∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ).re) x =
      (∫ z, A z * ((K z c : ℂ) * Complex.I) *
        Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ).re := by
  have hfd : HasFDerivAt
      (fun y : Fin 4 → ℝ =>
        (∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ).re)
      (Complex.reCLM.comp (∑ d : Fin 4,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) d).smulRight
          (∫ z, A z * ((K z d : ℂ) * Complex.I) *
            Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ))) x :=
    Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt K A hK hA hA0 hA1 x)
  rw [pd, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Fin.sum_univ_four]
  fin_cases c <;> simp

private theorem pd_oscInt_im {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : α → Fin 4 → ℝ) (A : α → ℂ)
    (hK : AEStronglyMeasurable K μ) (hA : AEStronglyMeasurable A μ)
    (hA0 : Integrable (fun z => ‖A z‖) μ)
    (hA1 : Integrable (fun z => ‖K z‖ * ‖A z‖) μ)
    (c : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun y : Fin 4 → ℝ =>
      (∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ).im) x =
      (∫ z, A z * ((K z c : ℂ) * Complex.I) *
        Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ).im := by
  have hfd : HasFDerivAt
      (fun y : Fin 4 → ℝ =>
        (∫ z, A z * Complex.exp ((∑ i : Fin 4, y i * K z i : ℝ) * Complex.I) ∂μ).im)
      (Complex.imCLM.comp (∑ d : Fin 4,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) d).smulRight
          (∫ z, A z * ((K z d : ℂ) * Complex.I) *
            Complex.exp ((∑ i : Fin 4, x i * K z i : ℝ) * Complex.I) ∂μ))) x :=
    Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt K A hK hA hA0 hA1 x)
  rw [pd, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Fin.sum_univ_four]
  fin_cases c <;> simp

private theorem waveMomentum4_continuous (m : ℝ) (hm : 0 < m) :
    Continuous (waveMomentum4 m hm) := by
  refine continuous_pi fun μ => continuous_const.mul ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) μ).comp (massShellEmbed_continuous m hm)

private theorem classicalWaveFourier_eq_oscInt (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWaveFourier m hm f x =
      ∫ p : Momentum,
        (starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
          Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
        ∂(massShellMeasure m hm) := by
  unfold classicalWaveFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [mul_comm (Complex.exp _)]
  congr 2
  have hinner : 2 * Real.pi * inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) =
      ∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, waveMomentum4]
    change 2 * Real.pi * (massShellEmbed m hm p μ * x μ) = x μ * (2 * Real.pi * massShellEmbed m hm p μ)
    ring
  rw [hinner]

private theorem classicalWave_moment_integrable (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    Integrable (fun p : Momentum =>
      ‖waveMomentum4 m hm p‖ ^ n * ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f p)‖)
      (massShellMeasure m hm) := by
  have hmeas : AEStronglyMeasurable (fun p : Momentum =>
      ‖waveMomentum4 m hm p‖ ^ n * ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f p)‖)
      (massShellMeasure m hm) :=
    (((waveMomentum4_continuous m hm).norm.pow n).mul
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).norm).aestronglyMeasurable
  refine ((integrable_energy_pow_mul_restriction_massShell m hm f n).const_mul
      ((2 * Real.pi) ^ n)).mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    Complex.norm_conj]
  calc ‖waveMomentum4 m hm p‖ ^ n * ‖massShellRestrictionFn m hm f p‖
      ≤ (2 * Real.pi * onShellEnergy m hm p) ^ n * ‖massShellRestrictionFn m hm f p‖ := by
        gcongr
        exact norm_waveMomentum4_le m hm p
    _ = (2 * Real.pi) ^ n * (onShellEnergy m hm p ^ n * ‖massShellRestrictionFn m hm f p‖) := by
        rw [mul_pow]; ring

private theorem pd_classicalWave_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (c : Fin 4) (x : MinkowskiSpace) :
    pd c (classicalWave m hm f) x =
      canonicalWaveScale * (2 * (∫ p : Momentum,
        (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * (waveMomentum4 m hm p c : ℂ) *
          Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
        ∂(massShellMeasure m hm)).re) := by
  have hfun : classicalWave m hm f = fun y =>
      (canonicalWaveScale * 2) *
        (∫ p : Momentum,
          (starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
            Complex.exp ((∑ μ : Fin 4, y μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
          ∂(massShellMeasure m hm)).im := by
    funext y
    rw [classicalWave, classicalWaveFourier_eq_oscInt]
    ring
  have hK : AEStronglyMeasurable (waveMomentum4 m hm) (massShellMeasure m hm) :=
    (waveMomentum4_continuous m hm).aestronglyMeasurable
  have hA : AEStronglyMeasurable (fun p => (starRingEnd ℂ) (massShellRestrictionFn m hm f p))
      (massShellMeasure m hm) :=
    (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).aestronglyMeasurable
  have hA0 : Integrable (fun p => ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f p)‖)
      (massShellMeasure m hm) := by
    simpa only [pow_zero, one_mul] using classicalWave_moment_integrable m hm f 0
  have hA1 : Integrable (fun p => ‖waveMomentum4 m hm p‖ *
      ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f p)‖) (massShellMeasure m hm) := by
    simpa only [pow_one] using classicalWave_moment_integrable m hm f 1
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
      (∫ p : Momentum,
        (starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
          Complex.exp ((∑ μ : Fin 4, y μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
        ∂(massShellMeasure m hm)).im) x :=
    (Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt _ _ hK hA hA0 hA1 x)).differentiableAt
  rw [hfun, pd_const_mul _ hdiff, pd_oscInt_im _ _ hK hA hA0 hA1 c x]
  have hint_c : Integrable (fun p : Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * (waveMomentum4 m hm p c : ℂ) *
        Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I))
      (massShellMeasure m hm) := by
    refine hA1.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc : Continuous (fun p : Momentum => (waveMomentum4 m hm p c : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply c).comp (waveMomentum4_continuous m hm))
      have he : Continuous (fun p : Momentum =>
          Complex.exp (((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) : ℂ) * Complex.I)) := by
        refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
        exact continuous_finsetSum _ fun μ _ =>
          continuous_const.mul ((continuous_apply μ).comp (waveMomentum4_continuous m hm))
      exact (hA.mul hc.aestronglyMeasurable).mul he.aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        mul_comm ‖(starRingEnd ℂ) _‖]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (waveMomentum4 m hm p) c) (norm_nonneg _)
  have him_eq : (∫ p : Momentum,
      (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * ((waveMomentum4 m hm p c : ℂ) * Complex.I) *
        Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
      ∂(massShellMeasure m hm)).im =
      (∫ p : Momentum,
        (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * (waveMomentum4 m hm p c : ℂ) *
          Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
        ∂(massShellMeasure m hm)).re := by
    have hmulI : (fun p : Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * ((waveMomentum4 m hm p c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)) =
        fun p => Complex.I * ((starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
          (waveMomentum4 m hm p c : ℂ) *
          Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)) := by
      funext p; ring
    rw [hmulI, integral_const_mul, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [him_eq]
  ring

private theorem complex_re_mul_re_eq (z w : ℂ) :
    2 * z.re * (2 * w.re) = 2 * ((z * (starRingEnd ℂ) w).re + (z * w).re) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem complex_im_mul_im_eq (z w : ℂ) :
    2 * z.im * (2 * w.im) = 2 * ((z * (starRingEnd ℂ) w).re - (z * w).re) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem canonicalWaveScale_sq : canonicalWaveScale ^ 2 = 1 / (2 * Real.pi) := by
  unfold canonicalWaveScale
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]

private theorem prod_integral_re_swap (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    (∫ pq : Momentum × Momentum,
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b)
      ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) =
    (∫ pq : Momentum × Momentum,
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)).re * (waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a)
      ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) := by
  have hswap := Measure.measurePreserving_swap
    (μ := massShellMeasure m hm) (ν := massShellMeasure m hm)
  rw [← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [Function.comp_apply, Prod.swap_prod_mk]
  simp only [Prod.fst_swap, Prod.snd_swap]
  have hconj : ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
      massShellRestrictionFn m hm f pq.1 *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (waveMomentum4 m hm pq.2 μ - waveMomentum4 m hm pq.1 μ) : ℝ) *
        Complex.I)) =
      (starRingEnd ℂ) ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)) := by
    rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hsum : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.2 μ - waveMomentum4 m hm pq.1 μ)) =
        -(∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum]
    push_cast
    ring_nf
  rw [hconj, Complex.conj_re]
  ring

private theorem prod_integral_plus_re_swap (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    (∫ pq : Momentum × Momentum,
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b)
      ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) =
    (∫ pq : Momentum × Momentum,
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)).re * (waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a)
      ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) := by
  have hswap := Measure.measurePreserving_swap
    (μ := massShellMeasure m hm) (ν := massShellMeasure m hm)
  rw [← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [Function.comp_apply, Prod.swap_prod_mk]
  simp only [Prod.fst_swap, Prod.snd_swap]
  have hsum : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.2 μ + waveMomentum4 m hm pq.1 μ)) =
      ∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) :=
    Finset.sum_congr rfl fun μ _ => by ring
  rw [hsum]
  ring_nf

private theorem pd_classicalWave_mul_pd_classicalWave (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Fin 4 → ℝ) (a b : Fin 4) :
    pd a (classicalWave m hm f) x * pd b (classicalWave m hm f) x =
      (1 / Real.pi) *
        ((∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re *
            ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b +
              waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a))
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) +
        (∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re *
            ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b +
              waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a))
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm)))) := by
  let μm := massShellMeasure m hm
  let Za : Momentum → ℂ := fun p =>
    (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * (waveMomentum4 m hm p a : ℂ) *
      Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
  let Zb : Momentum → ℂ := fun q =>
    (starRingEnd ℂ) (massShellRestrictionFn m hm f q) * (waveMomentum4 m hm q b : ℂ) *
      Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm q μ : ℝ) * Complex.I)
  have hInt : ∀ c : Fin 4, Integrable (fun p : Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * (waveMomentum4 m hm p c : ℂ) *
        Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)) μm := fun c => by
    have hA1 : Integrable (fun p => ‖waveMomentum4 m hm p‖ *
        ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f p)‖) μm := by
      simpa only [pow_one] using classicalWave_moment_integrable m hm f 1
    refine hA1.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have h1 : Continuous (fun p : Momentum => (starRingEnd ℂ) (massShellRestrictionFn m hm f p)) :=
        Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)
      have h2 : Continuous (fun p : Momentum => (waveMomentum4 m hm p c : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply c).comp (waveMomentum4_continuous m hm))
      have h3 : Continuous (fun p : Momentum =>
          Complex.exp (((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) : ℂ) * Complex.I)) := by
        refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
        exact continuous_finsetSum _ fun μ _ =>
          continuous_const.mul ((continuous_apply μ).comp (waveMomentum4_continuous m hm))
      exact ((h1.mul h2).mul h3).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        mul_comm ‖(starRingEnd ℂ) _‖]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (waveMomentum4 m hm p) c) (norm_nonneg _)
  have hZa : Integrable Za μm := hInt a
  have hZb : Integrable Zb μm := hInt b
  have hZb_conj : Integrable (fun q => (starRingEnd ℂ) (Zb q)) μm :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hZb
  have hprod_minus : (∫ p, Za p ∂μm) * (starRingEnd ℂ) (∫ q, Zb q ∂μm) =
      ∫ pq : Momentum × Momentum, Za pq.1 * (starRingEnd ℂ) (Zb pq.2) ∂(μm.prod μm) := by
    rw [← integral_conj, ← MeasureTheory.integral_prod_mul]
  have hprod_plus : (∫ p, Za p ∂μm) * (∫ q, Zb q ∂μm) =
      ∫ pq : Momentum × Momentum, Za pq.1 * Zb pq.2 ∂(μm.prod μm) := by
    rw [← MeasureTheory.integral_prod_mul]
  have hre_minus : ((∫ p, Za p ∂μm) * (starRingEnd ℂ) (∫ q, Zb q ∂μm)).re =
      ∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b)
        ∂(μm.prod μm) := by
    rw [hprod_minus]
    change Complex.reCLM (∫ pq : Momentum × Momentum, Za pq.1 * (starRingEnd ℂ) (Zb pq.2) ∂(μm.prod μm)) = _
    rw [← Complex.reCLM.integral_comp_comm (hZa.mul_prod hZb_conj)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    change (Za pq.1 * (starRingEnd ℂ) (Zb pq.2)).re = _
    have hexp : Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ : ℝ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ : ℝ) *
          Complex.I)) =
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hsub : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ)) =
          (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ) -
            (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hsub]
      push_cast
      ring
    have heq : Za pq.1 * (starRingEnd ℂ) (Zb pq.2) =
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)) * ((waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b : ℝ) : ℂ) := by
      dsimp only [Za, Zb]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
      rw [← hexp]
      push_cast
      ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre_plus : ((∫ p, Za p ∂μm) * (∫ q, Zb q ∂μm)).re =
      ∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b)
        ∂(μm.prod μm) := by
    rw [hprod_plus]
    change Complex.reCLM (∫ pq : Momentum × Momentum, Za pq.1 * Zb pq.2 ∂(μm.prod μm)) = _
    rw [← Complex.reCLM.integral_comp_comm (hZa.mul_prod hZb)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    change (Za pq.1 * Zb pq.2).re = _
    have hexp : Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ : ℝ) * Complex.I) *
        Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ : ℝ) * Complex.I) =
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have hadd : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ)) =
          (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ) +
            (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hadd]
      push_cast
      ring
    have heq : Za pq.1 * Zb pq.2 =
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)) * ((waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b : ℝ) : ℂ) := by
      dsimp only [Za, Zb]
      rw [← hexp]
      push_cast
      ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsym_minus :
      (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b)
        ∂(μm.prod μm)) =
      (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re *
          ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b +
            waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a))
        ∂(μm.prod μm)) := by
    have h1 := prod_integral_re_swap m hm f x a b
    have hint1 : Integrable (fun pq : Momentum × Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b))
        (μm.prod μm) := by
      have hi := Complex.reCLM.integrable_comp (hZa.mul_prod hZb_conj)
      refine hi.congr (Filter.Eventually.of_forall fun pq => ?_)
      change (Za pq.1 * (starRingEnd ℂ) (Zb pq.2)).re = _
      have hexp : Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ : ℝ) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ : ℝ) *
            Complex.I)) =
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I) := by
        rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hsub : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ)) =
            (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ) -
              (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun μ _ => by ring
        rw [hsub]; push_cast; ring
      have heq : Za pq.1 * (starRingEnd ℂ) (Zb pq.2) =
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)) * ((waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b : ℝ) : ℂ) := by
        dsimp only [Za, Zb]
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
        rw [← hexp]; push_cast; ring
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hint2 : Integrable (fun pq : Momentum × Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * (waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a))
        (μm.prod μm) := by
      have hswap := Measure.measurePreserving_swap (μ := μm) (ν := μm)
      have hc := hswap.integrable_comp_of_integrable hint1
      refine hc.congr (Filter.Eventually.of_forall fun pq => ?_)
      dsimp only [Function.comp_apply]
      simp only [Prod.fst_swap, Prod.snd_swap]
      have hconj : ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          massShellRestrictionFn m hm f pq.1 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.2 μ - waveMomentum4 m hm pq.1 μ) : ℝ) *
            Complex.I)) =
          (starRingEnd ℂ) ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)) := by
        rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hsum : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.2 μ - waveMomentum4 m hm pq.1 μ)) =
            -(∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun μ _ => by ring
        rw [hsum]; push_cast; ring_nf
      rw [hconj, Complex.conj_re]; ring
    have hcomb : (fun pq : Momentum × Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re *
          ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b +
            waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a))) =
        fun pq => (1 / 2 : ℝ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b) +
           ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re * (waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a)) := by
      funext pq; ring
    rw [hcomb, integral_const_mul, integral_add hint1 hint2, ← h1]
    ring
  have hsym_plus :
      (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b)
        ∂(μm.prod μm)) =
      (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re *
          ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b +
            waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a))
        ∂(μm.prod μm)) := by
    have h1 := prod_integral_plus_re_swap m hm f x a b
    have hint1 : Integrable (fun pq : Momentum × Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b))
        (μm.prod μm) := by
      have hi := Complex.reCLM.integrable_comp (hZa.mul_prod hZb)
      refine hi.congr (Filter.Eventually.of_forall fun pq => ?_)
      change (Za pq.1 * Zb pq.2).re = _
      have hexp : Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ : ℝ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ : ℝ) * Complex.I) =
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1
        have hadd : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ)) =
            (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ) +
              (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun μ _ => by ring
        rw [hadd]; push_cast; ring
      have heq : Za pq.1 * Zb pq.2 =
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)) * ((waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b : ℝ) : ℂ) := by
        dsimp only [Za, Zb]; rw [← hexp]; push_cast; ring
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hint2 : Integrable (fun pq : Momentum × Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * (waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a))
        (μm.prod μm) := by
      have hswap := Measure.measurePreserving_swap (μ := μm) (ν := μm)
      have hc := hswap.integrable_comp_of_integrable hint1
      refine hc.congr (Filter.Eventually.of_forall fun pq => ?_)
      dsimp only [Function.comp_apply]
      simp only [Prod.fst_swap, Prod.snd_swap]
      have hsum : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.2 μ + waveMomentum4 m hm pq.1 μ)) =
          ∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) :=
        Finset.sum_congr rfl fun μ _ => by ring
      rw [hsum]; ring_nf
    have hcomb : (fun pq : Momentum × Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re *
          ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b +
            waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a))) =
        fun pq => (1 / 2 : ℝ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b) +
           ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re * (waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a)) := by
      funext pq; ring
    rw [hcomb, integral_const_mul, integral_add hint1 hint2, ← h1]
    ring
  rw [pd_classicalWave_eq, pd_classicalWave_eq]
  change canonicalWaveScale * (2 * (∫ p, Za p ∂μm).re) *
      (canonicalWaveScale * (2 * (∫ q, Zb q ∂μm).re)) = _
  have hmul : canonicalWaveScale * (2 * (∫ p, Za p ∂μm).re) *
        (canonicalWaveScale * (2 * (∫ q, Zb q ∂μm).re)) =
      canonicalWaveScale ^ 2 * (2 * (∫ p, Za p ∂μm).re * (2 * (∫ q, Zb q ∂μm).re)) := by ring
  rw [hmul, canonicalWaveScale_sq, complex_re_mul_re_eq, hre_minus, hre_plus,
    hsym_minus, hsym_plus]
  ring

private theorem classicalWave_sq_eq_double_integral (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Fin 4 → ℝ) :
    classicalWave m hm f x ^ 2 =
      (1 / Real.pi) *
        ((∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) -
        (∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm)))) := by
  let μm := massShellMeasure m hm
  let Z : Momentum → ℂ := fun p =>
    (starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
      Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
  have hZ : Integrable Z μm := by
    have hA0 : Integrable (fun p => ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f p)‖) μm := by
      simpa only [pow_zero, one_mul] using classicalWave_moment_integrable m hm f 0
    exact oscInt_integrable (waveMomentum4 m hm) _ (waveMomentum4_continuous m hm).aestronglyMeasurable
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).aestronglyMeasurable
      hA0 x
  have hZ_conj : Integrable (fun q => (starRingEnd ℂ) (Z q)) μm :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hZ
  have hre_minus : ((∫ p, Z p ∂μm) * (starRingEnd ℂ) (∫ q, Z q ∂μm)).re =
      ∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re
        ∂(μm.prod μm) := by
    rw [← integral_conj, ← MeasureTheory.integral_prod_mul]
    change Complex.reCLM (∫ pq : Momentum × Momentum, Z pq.1 * (starRingEnd ℂ) (Z pq.2) ∂(μm.prod μm)) = _
    rw [← Complex.reCLM.integral_comp_comm (hZ.mul_prod hZ_conj)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    change (Z pq.1 * (starRingEnd ℂ) (Z pq.2)).re = _
    have hexp : Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ : ℝ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ : ℝ) *
          Complex.I)) =
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hsub : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ)) =
          (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ) -
            (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hsub]; push_cast; ring
    have heq : Z pq.1 * (starRingEnd ℂ) (Z pq.2) =
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I) := by
      dsimp only [Z]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [← hexp]; ring
    rw [heq]
  have hre_plus : ((∫ p, Z p ∂μm) * (∫ q, Z q ∂μm)).re =
      ∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re
        ∂(μm.prod μm) := by
    rw [← MeasureTheory.integral_prod_mul]
    change Complex.reCLM (∫ pq : Momentum × Momentum, Z pq.1 * Z pq.2 ∂(μm.prod μm)) = _
    rw [← Complex.reCLM.integral_comp_comm (hZ.mul_prod hZ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    change (Z pq.1 * Z pq.2).re = _
    have hexp : Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ : ℝ) * Complex.I) *
        Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ : ℝ) * Complex.I) =
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      have hadd : (∑ μ : Fin 4, x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ)) =
          (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.1 μ) +
            (∑ μ : Fin 4, x μ * waveMomentum4 m hm pq.2 μ) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hadd]; push_cast; ring
    have heq : Z pq.1 * Z pq.2 =
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I) := by
      dsimp only [Z]; rw [← hexp]; ring
    rw [heq]
  rw [classicalWave, classicalWaveFourier_eq_oscInt]
  change (canonicalWaveScale * (2 * (∫ p, Z p ∂μm).im)) ^ 2 = _
  have hsq : (canonicalWaveScale * (2 * (∫ p, Z p ∂μm).im)) ^ 2 =
      canonicalWaveScale ^ 2 * (2 * (∫ p, Z p ∂μm).im * (2 * (∫ p, Z p ∂μm).im)) := by ring
  rw [hsq, canonicalWaveScale_sq, complex_im_mul_im_eq, hre_minus, hre_plus]
  ring

private theorem integrable_stress_kernel_term (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Fin 4 → ℝ) (W : Momentum → Momentum → ℝ)
    (hW_cont : Continuous (fun pq : Momentum × Momentum => W pq.1 pq.2))
    (C : ℝ) (_hC : 0 ≤ C)
    (hW_le : ∀ p q, |W p q| ≤ C * onShellEnergy m hm p * onShellEnergy m hm q) :
    Integrable (fun pq : Momentum × Momentum =>
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)).re * W pq.1 pq.2)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) ∧
    Integrable (fun pq : Momentum × Momentum =>
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)).re * W pq.1 pq.2)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let μm := massShellMeasure m hm
  have hdom : Integrable (fun pq : Momentum × Momentum =>
      C * ((onShellEnergy m hm pq.1 ^ 1 * ‖massShellRestrictionFn m hm f pq.1‖) *
           (onShellEnergy m hm pq.2 ^ 1 * ‖massShellRestrictionFn m hm f pq.2‖)))
      (μm.prod μm) :=
    ((integrable_energy_pow_mul_restriction_massShell m hm f 1).mul_prod
      (integrable_energy_pow_mul_restriction_massShell m hm f 1)).const_mul C
  have hF1 : Continuous (fun pq : Momentum × Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1)) :=
    (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_fst
  have hF2 : Continuous (fun pq : Momentum × Momentum =>
      massShellRestrictionFn m hm f pq.2) :=
    (massShellRestrictionFn_continuous m hm f).comp continuous_snd
  constructor
  · have hphase : Continuous (fun pq : Momentum × Momentum =>
        Complex.exp (((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) : ℂ) *
          Complex.I)) := by
      refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
      exact continuous_finsetSum _ fun μ _ => continuous_const.mul
        (((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst |>.sub
          (((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd))
    refine hdom.mono' (((Complex.continuous_re.comp ((hF1.mul hF2).mul hphase)).mul
      hW_cont).aestronglyMeasurable) (Filter.Eventually.of_forall fun pq => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hre : |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)).re| ≤
        ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmul := mul_le_mul hre (hW_le pq.1 pq.2) (abs_nonneg _) (by positivity)
    exact hmul.trans_eq (by rw [pow_one, pow_one]; ring)
  · have hphase : Continuous (fun pq : Momentum × Momentum =>
        Complex.exp (((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) : ℂ) *
          Complex.I)) := by
      refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
      exact continuous_finsetSum _ fun μ _ => continuous_const.mul
        (((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst |>.add
          (((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd))
    refine hdom.mono' (((Complex.continuous_re.comp
      ((hF1.mul (Complex.continuous_conj.comp hF2)).mul hphase)).mul hW_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun pq => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hre : |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
          Complex.I)).re| ≤
        ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmul := mul_le_mul hre (hW_le pq.1 pq.2) (abs_nonneg _) (by positivity)
    exact hmul.trans_eq (by rw [pow_one, pow_one]; ring)

theorem classicalWaveStressEnergy_eq_momentum_double_integral (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Fin 4 → ℝ) (a b : Fin 4) :
    classicalWaveStressEnergy m hm f x a b =
      (1 / Real.pi) *
        ((∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re * kernelMinus m hm pq.1 pq.2 a b
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) +
        (∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
              Complex.I)).re * kernelPlus m hm pq.1 pq.2 a b
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm)))) := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let Rminus : Momentum × Momentum → ℝ := fun pq =>
    ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      massShellRestrictionFn m hm f pq.2 *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
        Complex.I)).re
  let Rplus : Momentum × Momentum → ℝ := fun pq =>
    ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
        Complex.I)).re
  have hcont_sym : ∀ u v : Fin 4, Continuous (fun pq : Momentum × Momentum =>
      (1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 u * waveMomentum4 m hm pq.2 v +
        waveMomentum4 m hm pq.1 v * waveMomentum4 m hm pq.2 u)) := fun u v =>
    continuous_const.mul
      ((((continuous_apply u).comp (waveMomentum4_continuous m hm)).comp continuous_fst |>.mul
        (((continuous_apply v).comp (waveMomentum4_continuous m hm)).comp continuous_snd)).add
      (((continuous_apply v).comp (waveMomentum4_continuous m hm)).comp continuous_fst |>.mul
        (((continuous_apply u).comp (waveMomentum4_continuous m hm)).comp continuous_snd)))
  have hbound_sym : ∀ (u v : Fin 4) (p q : Momentum),
      |(1 / 2 : ℝ) * (waveMomentum4 m hm p u * waveMomentum4 m hm q v +
        waveMomentum4 m hm p v * waveMomentum4 m hm q u)| ≤
        (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := fun u v p q => by
    have hωp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
    have hωq : 0 < onShellEnergy m hm q := onShellEnergy_pos m hm q
    have hp := norm_waveMomentum4_apply_le m hm p
    have hq := norm_waveMomentum4_apply_le m hm q
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |waveMomentum4 m hm p u * waveMomentum4 m hm q v| ≤
        (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
      rw [abs_mul]
      exact (mul_le_mul (hp u) (hq v) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : |waveMomentum4 m hm p v * waveMomentum4 m hm q u| ≤
        (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
      rw [abs_mul]
      exact (mul_le_mul (hp v) (hq u) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith [abs_add_le (waveMomentum4 m hm p u * waveMomentum4 m hm q v)
      (waveMomentum4 m hm p v * waveMomentum4 m hm q u)]
  have hint_sym : ∀ u v : Fin 4,
      Integrable (fun pq => Rminus pq *
        ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 u * waveMomentum4 m hm pq.2 v +
          waveMomentum4 m hm pq.1 v * waveMomentum4 m hm pq.2 u))) μ2 ∧
      Integrable (fun pq => Rplus pq *
        ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 u * waveMomentum4 m hm pq.2 v +
          waveMomentum4 m hm pq.1 v * waveMomentum4 m hm pq.2 u))) μ2 := fun u v =>
    integrable_stress_kernel_term m hm f x _ (hcont_sym u v) ((2 * Real.pi) ^ 2)
      (sq_nonneg _) (hbound_sym u v)
  have hint_const : Integrable Rminus μ2 ∧ Integrable Rplus μ2 := by
    have h := integrable_stress_kernel_term m hm f x (fun _ _ => (1 : ℝ)) continuous_const
      (1 / m ^ 2) (by positivity) fun p q => by
        rw [abs_one]
        have hp : m ≤ onShellEnergy m hm p := onShellEnergy_ge_mass m hm p
        have hq : m ≤ onShellEnergy m hm q := onShellEnergy_ge_mass m hm q
        have hmq : m ^ 2 ≤ onShellEnergy m hm p * onShellEnergy m hm q := by nlinarith
        have hinv : 1 / m ^ 2 * (onShellEnergy m hm p * onShellEnergy m hm q) ≥ 1 := by
          rw [one_div, inv_mul_eq_div, ge_iff_le, one_le_div (by positivity)]
          exact hmq
        linarith
    simpa only [mul_one] using h
  have hkin : scalarKinetic (fun _ => minkowskiMat (d := 4)) (classicalWave m hm f) x =
      (1 / Real.pi) *
        ((∫ pq : Momentum × Momentum,
          Rminus pq * ((1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm pq.1)
            (waveMomentum4 m hm pq.2)) ∂μ2) +
         (∫ pq : Momentum × Momentum,
          Rplus pq * ((1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm pq.1)
            (waveMomentum4 m hm pq.2)) ∂μ2)) := by
    unfold scalarKinetic
    rw [minkowskiMat_inv_four]
    have hdiag : ∑ c : Fin 4, ∑ d : Fin 4,
          minkowskiMat (d := 4) c d * (pd c (classicalWave m hm f) x * pd d (classicalWave m hm f) x) =
        ∑ c : Fin 4, minkowskiMat (d := 4) c c *
          (pd c (classicalWave m hm f) x * pd c (classicalWave m hm f) x) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · intro d _ hdc; rw [minkowskiMat_offdiag (Ne.symm hdc), zero_mul]
      · simp
    rw [hdiag]
    simp_rw [pd_classicalWave_mul_pd_classicalWave]
    have hpull : (1 / 2 : ℝ) * ∑ c : Fin 4, minkowskiMat (d := 4) c c *
        ((1 / Real.pi) *
          ((∫ pq : Momentum × Momentum, Rminus pq *
              ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 c * waveMomentum4 m hm pq.2 c +
                waveMomentum4 m hm pq.1 c * waveMomentum4 m hm pq.2 c)) ∂μ2) +
           (∫ pq : Momentum × Momentum, Rplus pq *
              ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 c * waveMomentum4 m hm pq.2 c +
                waveMomentum4 m hm pq.1 c * waveMomentum4 m hm pq.2 c)) ∂μ2))) =
        (1 / Real.pi) *
          ((∑ c : Fin 4, ∫ pq : Momentum × Momentum,
              ((1 / 2 : ℝ) * minkowskiMat (d := 4) c c) * (Rminus pq *
                ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 c * waveMomentum4 m hm pq.2 c +
                  waveMomentum4 m hm pq.1 c * waveMomentum4 m hm pq.2 c))) ∂μ2) +
           (∑ c : Fin 4, ∫ pq : Momentum × Momentum,
              ((1 / 2 : ℝ) * minkowskiMat (d := 4) c c) * (Rplus pq *
                ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 c * waveMomentum4 m hm pq.2 c +
                  waveMomentum4 m hm pq.1 c * waveMomentum4 m hm pq.2 c))) ∂μ2)) := by
      simp_rw [integral_const_mul]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hpull, ← integral_finsetSum Finset.univ (fun c _ => (hint_sym c c).1.const_mul _),
      ← integral_finsetSum Finset.univ (fun c _ => (hint_sym c c).2.const_mul _)]
    congr 1
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
      simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
        lorentzInner_expand]
      norm_num; ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
      simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
        lorentzInner_expand]
      norm_num; ring
  have hpot : classicalMassPotential m (classicalWave m hm f x) =
      (1 / Real.pi) *
        ((∫ pq : Momentum × Momentum,
          Rminus pq * ((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2) ∂μ2) +
         (∫ pq : Momentum × Momentum,
          Rplus pq * (-((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2)) ∂μ2)) := by
    unfold classicalMassPotential
    rw [classicalWave_sq_eq_double_integral]
    have h1 : (∫ pq : Momentum × Momentum, Rminus pq * ((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2) ∂μ2) =
        (1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2 * ∫ pq : Momentum × Momentum, Rminus pq ∂μ2 := by
      rw [integral_mul_const]; ring
    have h2 : (∫ pq : Momentum × Momentum, Rplus pq * (-((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2)) ∂μ2) =
        -((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2) * ∫ pq : Momentum × Momentum, Rplus pq ∂μ2 := by
      rw [integral_mul_const]; ring
    rw [h1, h2]
    ring
  have hint_lin : Integrable (fun pq => Rminus pq *
        ((1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2))) μ2 ∧
      Integrable (fun pq => Rplus pq *
        ((1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2))) μ2 := by
    refine integrable_stress_kernel_term m hm f x
      (fun p q => (1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q))
      ?_ (2 * (2 * Real.pi) ^ 2) (by positivity) ?_
    · simp_rw [lorentzInner_expand]
      have hc : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum =>
          waveMomentum4 m hm pq.1 μ * waveMomentum4 m hm pq.2 μ) := fun μ =>
        (((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst).mul
          (((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd)
      have h0 : Continuous (fun pq : Momentum × Momentum =>
          -waveMomentum4 m hm pq.1 0 * waveMomentum4 m hm pq.2 0) :=
        ((((continuous_apply 0).comp (waveMomentum4_continuous m hm)).comp continuous_fst).neg).mul
          (((continuous_apply 0).comp (waveMomentum4_continuous m hm)).comp continuous_snd)
      exact continuous_const.mul (((h0.add (hc 1)).add (hc 2)).add (hc 3))
    · intro p q
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_lorentzInner_waveMomentum4_le m hm p q]
  unfold classicalWaveStressEnergy scalarStressEnergy
  simp only [Matrix.of_apply]
  rw [pd_classicalWave_mul_pd_classicalWave, hkin, hpot]
  have hcomb_m :
      (∫ pq, Rminus pq * ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b +
          waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a)) ∂μ2) -
      minkowskiMat (d := 4) a b *
        ((∫ pq, Rminus pq * ((1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm pq.1)
            (waveMomentum4 m hm pq.2)) ∂μ2) +
         (∫ pq, Rminus pq * ((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2) ∂μ2)) =
      ∫ pq, Rminus pq * kernelMinus m hm pq.1 pq.2 a b ∂μ2 := by
    have hsum_int : Integrable (fun pq =>
        minkowskiMat (d := 4) a b *
          (Rminus pq * ((1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm pq.1)
            (waveMomentum4 m hm pq.2)) +
          Rminus pq * ((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2))) μ2 :=
      (hint_lin.1.add (hint_const.1.mul_const _)).const_mul _
    rw [← integral_add hint_lin.1 (hint_const.1.mul_const _), ← integral_const_mul,
      ← integral_sub (hint_sym a b).1 hsum_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    unfold kernelMinus; ring
  have hcomb_p :
      (∫ pq, Rplus pq * ((1 / 2 : ℝ) * (waveMomentum4 m hm pq.1 a * waveMomentum4 m hm pq.2 b +
          waveMomentum4 m hm pq.1 b * waveMomentum4 m hm pq.2 a)) ∂μ2) -
      minkowskiMat (d := 4) a b *
        ((∫ pq, Rplus pq * ((1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm pq.1)
            (waveMomentum4 m hm pq.2)) ∂μ2) +
         (∫ pq, Rplus pq * (-((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2)) ∂μ2)) =
      ∫ pq, Rplus pq * kernelPlus m hm pq.1 pq.2 a b ∂μ2 := by
    have hsum_int : Integrable (fun pq =>
        minkowskiMat (d := 4) a b *
          (Rplus pq * ((1 / 2 : ℝ) * lorentzInner (waveMomentum4 m hm pq.1)
            (waveMomentum4 m hm pq.2)) +
          Rplus pq * (-((1 / 2 : ℝ) * (2 * Real.pi * m) ^ 2)))) μ2 :=
      (hint_lin.2.add (hint_const.2.mul_const _)).const_mul _
    rw [← integral_add hint_lin.2 (hint_const.2.mul_const _), ← integral_const_mul,
      ← integral_sub (hint_sym a b).2 hsum_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    unfold kernelPlus; ring
  rw [← hcomb_m, ← hcomb_p]
  ring

private def traceReversedMinusAmp (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (a b : Fin 4) (pq : Momentum × Momentum) : ℂ :=
  (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    massShellRestrictionFn m hm f pq.2 *
    ((kernelMinus m hm pq.1 pq.2 a b /
      lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)

private def traceReversedPlusAmp (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (a b : Fin 4) (pq : Momentum × Momentum) : ℂ :=
  (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
    ((kernelPlus m hm pq.1 pq.2 a b /
      lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)

private theorem traceReversedMinus_amp_moment_integrable (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (a b : Fin 4) (n : ℕ) :
    Integrable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ ^ n *
        ‖traceReversedMinusAmp m hm f a b pq‖)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let C : ℝ := 4 * (2 * Real.pi) ^ 2 / (2 * Real.pi * m) ^ 2 * (4 * Real.pi / m) ^ n
  have hC_nn : 0 ≤ C := by positivity
  have hmeas : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ ^ n *
        ‖traceReversedMinusAmp m hm f a b pq‖) μ2 := by
    have hk : Continuous (fun pq : Momentum × Momentum =>
        waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) :=
      ((waveMomentum4_continuous m hm).comp continuous_fst).sub
        ((waveMomentum4_continuous m hm).comp continuous_snd)
    have hK : Continuous (fun pq : Momentum × Momentum => kernelMinus m hm pq.1 pq.2 a b) := by
      unfold kernelMinus
      have hp : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.1 μ) :=
        fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst
      have hq : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.2 μ) :=
        fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd
      have hlin : Continuous (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
        simp_rw [lorentzInner_expand]
        exact (((((hp 0).neg.mul (hq 0)).add ((hp 1).mul (hq 1))).add
          ((hp 2).mul (hq 2))).add ((hp 3).mul (hq 3)))
      exact (continuous_const.mul (((hp a).mul (hq b)).add ((hp b).mul (hq a)))).sub
        (continuous_const.mul (hlin.add continuous_const))
    have hden : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_expand]
      have hc : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum =>
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ) := fun μ =>
        (continuous_apply μ).comp hk
      exact (((((hc 0).neg.mul (hc 0)).add ((hc 1).mul (hc 1))).add
        ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3)))
    have hF1 : Continuous (fun pq : Momentum × Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1)) :=
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_fst
    have hF2 : Continuous (fun pq : Momentum × Momentum =>
        massShellRestrictionFn m hm f pq.2) :=
      (massShellRestrictionFn_continuous m hm f).comp continuous_snd
    exact (((hk.norm.pow n).measurable).mul
      (((hF1.mul hF2).measurable.mul
        (Complex.continuous_ofReal.measurable.comp (hK.measurable.div hden.measurable))).norm)).aestronglyMeasurable
  have hdom : Integrable (fun pq : Momentum × Momentum =>
      C * ((‖pq.1 - pq.2‖ ^ 2)⁻¹ *
        ((onShellEnergy m hm pq.1 ^ (n + 2) * ‖massShellRestrictionFn m hm f pq.1‖) *
         (onShellEnergy m hm pq.2 ^ (n + 2) * ‖massShellRestrictionFn m hm f pq.2‖)))) μ2 :=
    (integrable_inv_sub_norm_sq_mul_prod m hm f (n + 2) (n + 2)).const_mul C
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [traceReversedMinusAmp]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_div]
  by_cases hpq : pq.1 = pq.2
  · have hωp : 0 < onShellEnergy m hm pq.1 := onShellEnergy_pos m hm pq.1
    have hωq : 0 < onShellEnergy m hm pq.2 := onShellEnergy_pos m hm pq.2
    rw [hpq]
    simp only [sub_self, lorentzInner_expand, Pi.zero_apply, neg_zero, mul_zero, add_zero,
      abs_zero, div_zero, mul_zero]
    positivity
  · have hnorm_pos : 0 < ‖pq.1 - pq.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
    have hωp : 0 < onShellEnergy m hm pq.1 := onShellEnergy_pos m hm pq.1
    have hωq : 0 < onShellEnergy m hm pq.2 := onShellEnergy_pos m hm pq.2
    have hden_ge := momentum_diff_lorentzInner_ge m hm pq.1 pq.2
    have hden_pos : 0 < lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) := by
      have hpos_lhs : 0 < (2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2 := by positivity
      exact pos_of_mul_pos_right (hpos_lhs.trans_le hden_ge) (mul_nonneg hωp.le hωq.le)
    have hinv_den : (|lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)|)⁻¹ ≤
        onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 /
          ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2) := by
      rw [abs_of_pos hden_pos, inv_eq_one_div, div_le_div_iff₀ hden_pos (by positivity), one_mul]
      linarith
    have hker := abs_kernelMinus_le m hm pq.1 pq.2 a b
    have hdiff_le : ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ ≤
        4 * Real.pi * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 / m) := by
      have h1 := (norm_sub_le (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)).trans
        (add_le_add (norm_waveMomentum4_le m hm pq.1) (norm_waveMomentum4_le m hm pq.2))
      have hm1 : m ≤ onShellEnergy m hm pq.1 := onShellEnergy_ge_mass m hm pq.1
      have hm2 : m ≤ onShellEnergy m hm pq.2 := onShellEnergy_ge_mass m hm pq.2
      have hadd : onShellEnergy m hm pq.1 + onShellEnergy m hm pq.2 ≤
          2 * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 / m) := by
        rw [← mul_div_assoc, le_div_iff₀ hm]
        nlinarith
      calc ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖
          ≤ 2 * Real.pi * onShellEnergy m hm pq.1 + 2 * Real.pi * onShellEnergy m hm pq.2 := h1
        _ = 2 * Real.pi * (onShellEnergy m hm pq.1 + onShellEnergy m hm pq.2) := by ring
        _ ≤ 2 * Real.pi * (2 * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 / m)) :=
            mul_le_mul_of_nonneg_left hadd (by positivity)
        _ = 4 * Real.pi * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 / m) := by ring
    have hdiff_le' : ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ ≤
        (4 * Real.pi / m) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
      convert hdiff_le using 1; ring
    have hdiff_pow : ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ ^ n ≤
        (4 * Real.pi / m) ^ n * (onShellEnergy m hm pq.1 ^ n * onShellEnergy m hm pq.2 ^ n) :=
      (pow_le_pow_left₀ (norm_nonneg _) hdiff_le' n).trans_eq (by rw [mul_pow, mul_pow])
    have hdiv_le : |kernelMinus m hm pq.1 pq.2 a b| /
        |lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)| ≤
        (4 * (2 * Real.pi) ^ 2 / (2 * Real.pi * m) ^ 2) * (‖pq.1 - pq.2‖ ^ 2)⁻¹ *
          (onShellEnergy m hm pq.1 ^ 2 * onShellEnergy m hm pq.2 ^ 2) := by
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul hker hinv_den (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
      exact hmul.trans_eq (by field_simp)
    have hfinal := mul_le_mul hdiff_pow
      (mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_nonneg (mul_nonneg (norm_nonneg (massShellRestrictionFn m hm f pq.1))
        (norm_nonneg (massShellRestrictionFn m hm f pq.2))) (div_nonneg (abs_nonneg _) (abs_nonneg _)))
      (mul_nonneg (pow_nonneg (by positivity) n) (mul_nonneg (pow_nonneg hωp.le n) (pow_nonneg hωq.le n)))
    exact hfinal.trans_eq (by dsimp only [C]; rw [pow_add, pow_add]; ring)

private theorem traceReversedPlus_amp_moment_integrable (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (a b : Fin 4) (n : ℕ) :
    Integrable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ ^ n *
        ‖traceReversedPlusAmp m hm f a b pq‖)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let C : ℝ := (4 * (2 * Real.pi) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) * (4 * Real.pi / m) ^ n
  have hmeas : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ ^ n *
        ‖traceReversedPlusAmp m hm f a b pq‖) μ2 := by
    have hk : Continuous (fun pq : Momentum × Momentum =>
        waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) :=
      ((waveMomentum4_continuous m hm).comp continuous_fst).add
        ((waveMomentum4_continuous m hm).comp continuous_snd)
    have hK : Continuous (fun pq : Momentum × Momentum => kernelPlus m hm pq.1 pq.2 a b) := by
      unfold kernelPlus
      have hp : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.1 μ) :=
        fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst
      have hq : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.2 μ) :=
        fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd
      have hlin : Continuous (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
        simp_rw [lorentzInner_expand]
        exact (((((hp 0).neg.mul (hq 0)).add ((hp 1).mul (hq 1))).add
          ((hp 2).mul (hq 2))).add ((hp 3).mul (hq 3)))
      exact (continuous_const.mul (((hp a).mul (hq b)).add ((hp b).mul (hq a)))).add
        (continuous_const.mul (hlin.neg.add continuous_const))
    have hden : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_expand]
      have hc : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum =>
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ) := fun μ =>
        (continuous_apply μ).comp hk
      exact (((((hc 0).neg.mul (hc 0)).add ((hc 1).mul (hc 1))).add
        ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3)))
    have hF1 : Continuous (fun pq : Momentum × Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1)) :=
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_fst
    have hF2 : Continuous (fun pq : Momentum × Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2)) :=
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_snd
    exact (((hk.norm.pow n).measurable).mul
      (((hF1.mul hF2).measurable.mul
        (Complex.continuous_ofReal.measurable.comp (hK.measurable.div hden.measurable))).norm)).aestronglyMeasurable
  have hdom : Integrable (fun pq : Momentum × Momentum =>
      C * ((onShellEnergy m hm pq.1 ^ (n + 1) * ‖massShellRestrictionFn m hm f pq.1‖) *
           (onShellEnergy m hm pq.2 ^ (n + 1) * ‖massShellRestrictionFn m hm f pq.2‖))) μ2 :=
    ((integrable_energy_pow_mul_restriction_massShell m hm f (n + 1)).mul_prod
      (integrable_energy_pow_mul_restriction_massShell m hm f (n + 1))).const_mul C
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [traceReversedPlusAmp]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_div]
  have hωp : 0 < onShellEnergy m hm pq.1 := onShellEnergy_pos m hm pq.1
  have hωq : 0 < onShellEnergy m hm pq.2 := onShellEnergy_pos m hm pq.2
  have hden_le := momentum_sum_lorentzInner_le m hm pq.1 pq.2
  have hden_abs : 4 * (2 * Real.pi * m) ^ 2 ≤
      |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)| := by
    rw [abs_of_neg (by linarith [show (0 : ℝ) < 4 * (2 * Real.pi * m) ^ 2 by positivity])]
    linarith
  have hsum_le : ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ ≤
      (4 * Real.pi / m) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
    have h1 := (norm_add_le (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)).trans
      (add_le_add (norm_waveMomentum4_le m hm pq.1) (norm_waveMomentum4_le m hm pq.2))
    have hm1 : m ≤ onShellEnergy m hm pq.1 := onShellEnergy_ge_mass m hm pq.1
    have hm2 : m ≤ onShellEnergy m hm pq.2 := onShellEnergy_ge_mass m hm pq.2
    have hadd : onShellEnergy m hm pq.1 + onShellEnergy m hm pq.2 ≤
        (2 / m) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]; nlinarith
    calc ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖
        ≤ 2 * Real.pi * (onShellEnergy m hm pq.1 + onShellEnergy m hm pq.2) := by linarith
      _ ≤ 2 * Real.pi * ((2 / m) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)) :=
          mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = (4 * Real.pi / m) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by ring
  have hsum_pow : ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ ^ n ≤
      (4 * Real.pi / m) ^ n * (onShellEnergy m hm pq.1 ^ n * onShellEnergy m hm pq.2 ^ n) :=
    (pow_le_pow_left₀ (norm_nonneg _) hsum_le n).trans_eq (by rw [mul_pow, mul_pow])
  have hdiv_le : |kernelPlus m hm pq.1 pq.2 a b| /
      |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)| ≤
      (4 * (2 * Real.pi) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
        (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
    have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
    calc |kernelPlus m hm pq.1 pq.2 a b| /
          |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)|
        ≤ (4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) /
            (4 * (2 * Real.pi * m) ^ 2) :=
          div_le_div₀ (by positivity) (abs_kernelPlus_le m hm pq.1 pq.2 a b) hpos hden_abs
      _ = _ := by ring
  have hfinal := mul_le_mul hsum_pow
    (mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (mul_nonneg (norm_nonneg (massShellRestrictionFn m hm f pq.1))
      (norm_nonneg (massShellRestrictionFn m hm f pq.2))) (div_nonneg (abs_nonneg _) (abs_nonneg _)))
    (mul_nonneg (pow_nonneg (by positivity) n) (mul_nonneg (pow_nonneg hωp.le n) (pow_nonneg hωq.le n)))
  exact hfinal.trans_eq (by dsimp only [C]; rw [pow_succ, pow_succ]; ring)

private theorem traceReversed_involutive (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    traceReversed (traceReversed h) x = h x := by
  have htr : metricTraceFlat (traceReversed h) x = -metricTraceFlat h x := by
    rw [metricTraceFlat_eq_diag]
    simp only [traceReversed, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
    rw [metricTraceFlat_eq_diag]
    simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
    norm_num
    ring
  ext a b
  simp only [traceReversed, htr, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem kernelMinus_symm (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) :
    kernelMinus m hm p q a b = kernelMinus m hm p q b a := by
  unfold kernelMinus
  have hη : minkowskiMat (d := 4) a b = minkowskiMat (d := 4) b a := by
    simp [minkowskiMat, minkowskiDiag_symm]
  rw [hη]
  ring

private theorem kernelPlus_symm (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) :
    kernelPlus m hm p q a b = kernelPlus m hm p q b a := by
  unfold kernelPlus
  have hη : minkowskiMat (d := 4) a b = minkowskiMat (d := 4) b a := by
    simp [minkowskiMat, minkowskiDiag_symm]
  rw [hη]
  ring

private theorem traceReversedMinus_apply_eq_oscInt (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (a b : Fin 4) (x : Fin 4 → ℝ) :
    traceReversedMinus m hm G f x a b =
      16 * G * (∫ pq : Momentum × Momentum,
        traceReversedMinusAmp m hm f a b pq *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))).re := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ2 :=
    (((waveMomentum4_continuous m hm).comp continuous_fst).sub
      ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
  have hA0 : Integrable (fun pq : Momentum × Momentum =>
      ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        ((kernelMinus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
    simpa only [pow_zero, one_mul, traceReversedMinusAmp] using
      traceReversedMinus_amp_moment_integrable m hm f a b 0
  have hA : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        ((kernelMinus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) μ2 := by
    have hk : Continuous (fun pq : Momentum × Momentum =>
        waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) :=
      ((waveMomentum4_continuous m hm).comp continuous_fst).sub
        ((waveMomentum4_continuous m hm).comp continuous_snd)
    have hker : Continuous (fun pq : Momentum × Momentum => kernelMinus m hm pq.1 pq.2 a b) := by
      unfold kernelMinus
      have hp : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.1 μ) :=
        fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst
      have hq : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.2 μ) :=
        fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd
      have hlin : Continuous (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
        simp_rw [lorentzInner_expand]
        exact (((((hp 0).neg.mul (hq 0)).add ((hp 1).mul (hq 1))).add
          ((hp 2).mul (hq 2))).add ((hp 3).mul (hq 3)))
      exact (continuous_const.mul (((hp a).mul (hq b)).add ((hp b).mul (hq a)))).sub
        (continuous_const.mul (hlin.add continuous_const))
    have hden : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_expand]
      have hc : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum =>
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ) := fun μ =>
        (continuous_apply μ).comp hk
      exact (((((hc 0).neg.mul (hc 0)).add ((hc 1).mul (hc 1))).add
        ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3)))
    have hF1 : Continuous (fun pq : Momentum × Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1)) :=
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_fst
    have hF2 : Continuous (fun pq : Momentum × Momentum =>
        massShellRestrictionFn m hm f pq.2) :=
      (massShellRestrictionFn_continuous m hm f).comp continuous_snd
    exact ((hF1.mul hF2).measurable.mul
      (Complex.continuous_ofReal.measurable.comp (hker.measurable.div hden.measurable))).aestronglyMeasurable
  have hint := oscInt_integrable _ _ hK hA hA0 x
  unfold traceReversedMinus traceReversedMinusAmp
  simp only [Matrix.of_apply]
  congr 1
  symm
  change Complex.reCLM (∫ pq : Momentum × Momentum, _ ∂μ2) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [Complex.reCLM_apply]
  have hmul : ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      massShellRestrictionFn m hm f pq.2 *
      ((kernelMinus m hm pq.1 pq.2 a b /
        lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I) =
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) *
      ((kernelMinus m hm pq.1 pq.2 a b /
        lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ) := by
    simp only [Pi.sub_apply]; ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem traceReversedPlus_apply_eq_oscInt (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (a b : Fin 4) (x : Fin 4 → ℝ) :
    traceReversedPlus m hm G f x a b =
      16 * G * (∫ pq : Momentum × Momentum,
        traceReversedPlusAmp m hm f a b pq *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))).re := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ2 :=
    (((waveMomentum4_continuous m hm).comp continuous_fst).add
      ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
  have hA0 : Integrable (fun pq : Momentum × Momentum =>
      ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        ((kernelPlus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
    simpa only [pow_zero, one_mul, traceReversedPlusAmp] using
      traceReversedPlus_amp_moment_integrable m hm f a b 0
  have hA : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        ((kernelPlus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) μ2 := by
    have hk : Continuous (fun pq : Momentum × Momentum =>
        waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) :=
      ((waveMomentum4_continuous m hm).comp continuous_fst).add
        ((waveMomentum4_continuous m hm).comp continuous_snd)
    have hker : Continuous (fun pq : Momentum × Momentum => kernelPlus m hm pq.1 pq.2 a b) := by
      unfold kernelPlus
      have hp : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.1 μ) :=
        fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst
      have hq : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.2 μ) :=
        fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd
      have hlin : Continuous (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
        simp_rw [lorentzInner_expand]
        exact (((((hp 0).neg.mul (hq 0)).add ((hp 1).mul (hq 1))).add
          ((hp 2).mul (hq 2))).add ((hp 3).mul (hq 3)))
      exact (continuous_const.mul (((hp a).mul (hq b)).add ((hp b).mul (hq a)))).add
        (continuous_const.mul (hlin.neg.add continuous_const))
    have hden : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_expand]
      have hc : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum =>
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ) := fun μ =>
        (continuous_apply μ).comp hk
      exact (((((hc 0).neg.mul (hc 0)).add ((hc 1).mul (hc 1))).add
        ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3)))
    have hF1 : Continuous (fun pq : Momentum × Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1)) :=
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_fst
    have hF2 : Continuous (fun pq : Momentum × Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2)) :=
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_snd
    exact ((hF1.mul hF2).measurable.mul
      (Complex.continuous_ofReal.measurable.comp (hker.measurable.div hden.measurable))).aestronglyMeasurable
  have hint := oscInt_integrable _ _ hK hA hA0 x
  unfold traceReversedPlus traceReversedPlusAmp
  simp only [Matrix.of_apply]
  congr 1
  symm
  change Complex.reCLM (∫ pq : Momentum × Momentum, _ ∂μ2) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [Complex.reCLM_apply]
  have hmul : ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
      ((kernelPlus m hm pq.1 pq.2 a b /
        lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I) =
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) *
      ((kernelPlus m hm pq.1 pq.2 a b /
        lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ) := by
    simp only [Pi.add_apply]; ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem traceReversedMinus_aestronglyMeasurable_amp (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (a b : Fin 4) :
    AEStronglyMeasurable (traceReversedMinusAmp m hm f a b)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  have hk : Continuous (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) :=
    ((waveMomentum4_continuous m hm).comp continuous_fst).sub
      ((waveMomentum4_continuous m hm).comp continuous_snd)
  have hker : Continuous (fun pq : Momentum × Momentum => kernelMinus m hm pq.1 pq.2 a b) := by
    unfold kernelMinus
    have hp : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.1 μ) :=
      fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst
    have hq : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.2 μ) :=
      fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd
    have hlin : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_expand]
      exact (((((hp 0).neg.mul (hq 0)).add ((hp 1).mul (hq 1))).add
        ((hp 2).mul (hq 2))).add ((hp 3).mul (hq 3)))
    exact (continuous_const.mul (((hp a).mul (hq b)).add ((hp b).mul (hq a)))).sub
      (continuous_const.mul (hlin.add continuous_const))
  have hden : Continuous (fun pq : Momentum × Momentum =>
      lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) := by
    simp_rw [lorentzInner_expand]
    have hc : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum =>
        (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ) := fun μ =>
      (continuous_apply μ).comp hk
    exact (((((hc 0).neg.mul (hc 0)).add ((hc 1).mul (hc 1))).add
      ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3)))
  have hF1 : Continuous (fun pq : Momentum × Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1)) :=
    (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_fst
  have hF2 : Continuous (fun pq : Momentum × Momentum =>
      massShellRestrictionFn m hm f pq.2) :=
    (massShellRestrictionFn_continuous m hm f).comp continuous_snd
  exact ((hF1.mul hF2).measurable.mul
    (Complex.continuous_ofReal.measurable.comp (hker.measurable.div hden.measurable))).aestronglyMeasurable

private theorem traceReversedPlus_aestronglyMeasurable_amp (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (a b : Fin 4) :
    AEStronglyMeasurable (traceReversedPlusAmp m hm f a b)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  have hk : Continuous (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) :=
    ((waveMomentum4_continuous m hm).comp continuous_fst).add
      ((waveMomentum4_continuous m hm).comp continuous_snd)
  have hker : Continuous (fun pq : Momentum × Momentum => kernelPlus m hm pq.1 pq.2 a b) := by
    unfold kernelPlus
    have hp : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.1 μ) :=
      fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_fst
    have hq : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum => waveMomentum4 m hm pq.2 μ) :=
      fun μ => ((continuous_apply μ).comp (waveMomentum4_continuous m hm)).comp continuous_snd
    have hlin : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_expand]
      exact (((((hp 0).neg.mul (hq 0)).add ((hp 1).mul (hq 1))).add
        ((hp 2).mul (hq 2))).add ((hp 3).mul (hq 3)))
    exact (continuous_const.mul (((hp a).mul (hq b)).add ((hp b).mul (hq a)))).add
      (continuous_const.mul (hlin.neg.add continuous_const))
  have hden : Continuous (fun pq : Momentum × Momentum =>
      lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)) := by
    simp_rw [lorentzInner_expand]
    have hc : ∀ μ : Fin 4, Continuous (fun pq : Momentum × Momentum =>
        (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ) := fun μ =>
      (continuous_apply μ).comp hk
    exact (((((hc 0).neg.mul (hc 0)).add ((hc 1).mul (hc 1))).add
      ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3)))
  have hF1 : Continuous (fun pq : Momentum × Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1)) :=
    (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_fst
  have hF2 : Continuous (fun pq : Momentum × Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2)) :=
    (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp continuous_snd
  exact ((hF1.mul hF2).measurable.mul
    (Complex.continuous_ofReal.measurable.comp (hker.measurable.div hden.measurable))).aestronglyMeasurable

private theorem traceReversedMinus_smooth (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    Smooth Set.univ (traceReversedMinus m hm G f) := by
  intro a b
  have hfun : (fun x => traceReversedMinus m hm G f x a b) =
      fun x => 16 * G * (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          ((kernelMinus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))).re := by
    funext x
    exact traceReversedMinus_apply_eq_oscInt m hm G f a b x
  rw [hfun]
  have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) :=
    (((waveMomentum4_continuous m hm).comp continuous_fst).sub
      ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
  exact (contDiff_const.mul (Complex.reCLM.contDiff.comp
    (contDiff_oscInt _ _ hK (traceReversedMinus_aestronglyMeasurable_amp m hm f a b)
      (traceReversedMinus_amp_moment_integrable m hm f a b)))).contDiffOn

private theorem traceReversedPlus_smooth (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    Smooth Set.univ (traceReversedPlus m hm G f) := by
  intro a b
  have hfun : (fun x => traceReversedPlus m hm G f x a b) =
      fun x => 16 * G * (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          ((kernelPlus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))).re := by
    funext x
    exact traceReversedPlus_apply_eq_oscInt m hm G f a b x
  rw [hfun]
  have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) :=
    (((waveMomentum4_continuous m hm).comp continuous_fst).add
      ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
  exact (contDiff_const.mul (Complex.reCLM.contDiff.comp
    (contDiff_oscInt _ _ hK (traceReversedPlus_aestronglyMeasurable_amp m hm f a b)
      (traceReversedPlus_amp_moment_integrable m hm f a b)))).contDiffOn

theorem gravitySolution_smooth_and_symm (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    Smooth Set.univ (gravitySolution m hm G f) ∧
      ∀ x, (gravitySolution m hm G f x)ᵀ = gravitySolution m hm G f x := by
  have hsol_smooth : Smooth Set.univ (traceReversedSolution m hm G f) := fun a b =>
    (traceReversedMinus_smooth m hm G f a b).add (traceReversedPlus_smooth m hm G f a b)
  constructor
  · intro a b
    have hfun : (fun x => gravitySolution m hm G f x a b) =
        fun x => traceReversedSolution m hm G f x a b -
          (1 / 2 * ∑ c : Fin 4, minkowskiMat (d := 4) c c *
            traceReversedSolution m hm G f x c c) * minkowskiMat (d := 4) a b := by
      funext x
      simp only [gravitySolution, traceReversed, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        metricTraceFlat_eq_diag]
    rw [hfun]
    exact (hsol_smooth a b).sub
      ((contDiffOn_const.mul (ContDiffOn.sum fun c _ =>
        contDiffOn_const.mul (hsol_smooth c c))).mul contDiffOn_const)
  · intro x
    ext a b
    simp only [Matrix.transpose_apply, gravitySolution, traceReversed, traceReversedSolution,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hη : minkowskiMat (d := 4) b a = minkowskiMat (d := 4) a b := by
      simp [minkowskiMat, minkowskiDiag_symm]
    have hm_sym : traceReversedMinus m hm G f x b a = traceReversedMinus m hm G f x a b := by
      unfold traceReversedMinus
      simp only [Matrix.of_apply]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
      dsimp only
      rw [kernelMinus_symm]
    have hp_sym : traceReversedPlus m hm G f x b a = traceReversedPlus m hm G f x a b := by
      unfold traceReversedPlus
      simp only [Matrix.of_apply]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
      dsimp only
      rw [kernelPlus_symm]
    rw [hη, hm_sym, hp_sym]

private theorem pd_traceReversedMinus (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (c a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun y => traceReversedMinus m hm G f y a b) x =
      16 * G * (∫ pq : Momentum × Momentum,
        traceReversedMinusAmp m hm f a b pq *
        (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))).re := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ2 :=
    (((waveMomentum4_continuous m hm).comp continuous_fst).sub
      ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
  have hA := traceReversedMinus_aestronglyMeasurable_amp m hm f a b
  have hA0 : Integrable (fun pq : Momentum × Momentum =>
      ‖traceReversedMinusAmp m hm f a b pq‖) μ2 := by
    simpa only [pow_zero, one_mul] using traceReversedMinus_amp_moment_integrable m hm f a b 0
  have hA1 : Integrable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ *
      ‖traceReversedMinusAmp m hm f a b pq‖) μ2 := by
    simpa only [pow_one] using traceReversedMinus_amp_moment_integrable m hm f a b 1
  have hfun : (fun y => traceReversedMinus m hm G f y a b) =
      fun y => (16 * G) * (∫ pq : Momentum × Momentum,
        traceReversedMinusAmp m hm f a b pq *
        Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re := funext (traceReversedMinus_apply_eq_oscInt m hm G f a b)
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
      (∫ pq : Momentum × Momentum,
        traceReversedMinusAmp m hm f a b pq *
        Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re) x :=
    (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt _ _ hK hA hA0 hA1 x)).differentiableAt
  rw [hfun, pd_const_mul _ hdiff, pd_oscInt_re _ _ hK hA hA0 hA1 c x]

private theorem pd_traceReversedPlus (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (c a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun y => traceReversedPlus m hm G f y a b) x =
      16 * G * (∫ pq : Momentum × Momentum,
        traceReversedPlusAmp m hm f a b pq *
        (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))).re := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ2 :=
    (((waveMomentum4_continuous m hm).comp continuous_fst).add
      ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
  have hA := traceReversedPlus_aestronglyMeasurable_amp m hm f a b
  have hA0 : Integrable (fun pq : Momentum × Momentum =>
      ‖traceReversedPlusAmp m hm f a b pq‖) μ2 := by
    simpa only [pow_zero, one_mul] using traceReversedPlus_amp_moment_integrable m hm f a b 0
  have hA1 : Integrable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ *
      ‖traceReversedPlusAmp m hm f a b pq‖) μ2 := by
    simpa only [pow_one] using traceReversedPlus_amp_moment_integrable m hm f a b 1
  have hfun : (fun y => traceReversedPlus m hm G f y a b) =
      fun y => (16 * G) * (∫ pq : Momentum × Momentum,
        traceReversedPlusAmp m hm f a b pq *
        Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re := funext (traceReversedPlus_apply_eq_oscInt m hm G f a b)
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
      (∫ pq : Momentum × Momentum,
        traceReversedPlusAmp m hm f a b pq *
        Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re) x :=
    (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt _ _ hK hA hA0 hA1 x)).differentiableAt
  rw [hfun, pd_const_mul _ hdiff, pd_oscInt_re _ _ hK hA hA0 hA1 c x]

private theorem pd2_traceReversedMinus (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (c d a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (pd d (fun y => traceReversedMinus m hm G f y a b)) x =
      16 * G * (∫ pq : Momentum × Momentum,
        traceReversedMinusAmp m hm f a b pq *
        (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) d : ℂ) * Complex.I) *
        (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))).re := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ2 :=
    (((waveMomentum4_continuous m hm).comp continuous_fst).sub
      ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
  let B : Momentum × Momentum → ℂ := fun pq =>
    traceReversedMinusAmp m hm f a b pq *
    (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) d : ℂ) * Complex.I)
  have hB : AEStronglyMeasurable B μ2 :=
    (traceReversedMinus_aestronglyMeasurable_amp m hm f a b).mul
      (((Complex.continuous_ofReal.comp (continuous_apply (A := fun _ : Fin 4 => ℝ) d)).mul
        continuous_const).comp_aestronglyMeasurable hK)
  have hB0 : Integrable (fun pq => ‖B pq‖) μ2 := by
    have h1 := traceReversedMinus_amp_moment_integrable m hm f a b 1
    rw [show (fun pq : Momentum × Momentum =>
        ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ ^ 1 * _) =
        fun pq => ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ * _ from by
          funext pq; rw [pow_one]] at h1
    refine h1.mono' hB.norm (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [B]
    have hKI : ‖(((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) d : ℂ) * Complex.I)‖ =
        ‖(waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) d‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, hKI, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ d) (norm_nonneg _)
  have hB1 : Integrable (fun pq => ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ * ‖B pq‖) μ2 := by
    have h2 := traceReversedMinus_amp_moment_integrable m hm f a b 2
    refine h2.mono' (hK.norm.mul hB.norm) (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [B]
    have hKI : ‖(((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) d : ℂ) * Complex.I)‖ =
        ‖(waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) d‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul, hKI, pow_two]
    have hle := norm_le_pi_norm (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) d
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
  have hfun : pd d (fun y => traceReversedMinus m hm G f y a b) =
      fun y => (16 * G) * (∫ pq : Momentum × Momentum,
        B pq * Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re := funext (pd_traceReversedMinus m hm G f d a b)
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
      (∫ pq : Momentum × Momentum,
        B pq * Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re) x :=
    (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt _ B hK hB hB0 hB1 x)).differentiableAt
  rw [hfun, pd_const_mul _ hdiff, pd_oscInt_re _ B hK hB hB0 hB1 c x]

private theorem pd2_traceReversedPlus (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (c d a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (pd d (fun y => traceReversedPlus m hm G f y a b)) x =
      16 * G * (∫ pq : Momentum × Momentum,
        traceReversedPlusAmp m hm f a b pq *
        (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) d : ℂ) * Complex.I) *
        (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))).re := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ2 :=
    (((waveMomentum4_continuous m hm).comp continuous_fst).add
      ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
  let B : Momentum × Momentum → ℂ := fun pq =>
    traceReversedPlusAmp m hm f a b pq *
    (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) d : ℂ) * Complex.I)
  have hB : AEStronglyMeasurable B μ2 :=
    (traceReversedPlus_aestronglyMeasurable_amp m hm f a b).mul
      (((Complex.continuous_ofReal.comp (continuous_apply (A := fun _ : Fin 4 => ℝ) d)).mul
        continuous_const).comp_aestronglyMeasurable hK)
  have hB0 : Integrable (fun pq => ‖B pq‖) μ2 := by
    have h1 := traceReversedPlus_amp_moment_integrable m hm f a b 1
    rw [show (fun pq : Momentum × Momentum =>
        ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ ^ 1 * _) =
        fun pq => ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ * _ from by
          funext pq; rw [pow_one]] at h1
    refine h1.mono' hB.norm (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [B]
    have hKI : ‖(((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) d : ℂ) * Complex.I)‖ =
        ‖(waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) d‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, hKI, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ d) (norm_nonneg _)
  have hB1 : Integrable (fun pq => ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ * ‖B pq‖) μ2 := by
    have h2 := traceReversedPlus_amp_moment_integrable m hm f a b 2
    refine h2.mono' (hK.norm.mul hB.norm) (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [B]
    have hKI : ‖(((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) d : ℂ) * Complex.I)‖ =
        ‖(waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) d‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul, hKI, pow_two]
    have hle := norm_le_pi_norm (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) d
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
  have hfun : pd d (fun y => traceReversedPlus m hm G f y a b) =
      fun y => (16 * G) * (∫ pq : Momentum × Momentum,
        B pq * Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re := funext (pd_traceReversedPlus m hm G f d a b)
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
      (∫ pq : Momentum × Momentum,
        B pq * Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re) x :=
    (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt _ B hK hB hB0 hB1 x)).differentiableAt
  rw [hfun, pd_const_mul _ hdiff, pd_oscInt_re _ B hK hB hB0 hB1 c x]

theorem gravitySolution_harmonic_gauge (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    lorenzDiv (gravitySolution m hm G f) μ x = 0 := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  rw [lorenzDiv_eq_diag]
  have hrev : ∀ y a, traceReversed (gravitySolution m hm G f) y a μ =
      traceReversedMinus m hm G f y a μ + traceReversedPlus m hm G f y a μ := fun y a => by
    unfold gravitySolution
    rw [traceReversed_involutive]
    rfl
  have hpd_split : ∀ a : Fin 4,
      pd a (fun y => traceReversed (gravitySolution m hm G f) y a μ) x =
        pd a (fun y => traceReversedMinus m hm G f y a μ) x +
          pd a (fun y => traceReversedPlus m hm G f y a μ) x := fun a => by
    have hfun : (fun y => traceReversed (gravitySolution m hm G f) y a μ) =
        fun y => traceReversedMinus m hm G f y a μ + traceReversedPlus m hm G f y a μ :=
      funext fun y => hrev y a
    rw [hfun, pd_add
      ((traceReversedMinus_smooth m hm G f a μ).differentiableOn (by simp) x (mem_univ x) |>.differentiableAt Filter.univ_mem)
      ((traceReversedPlus_smooth m hm G f a μ).differentiableOn (by simp) x (mem_univ x) |>.differentiableAt Filter.univ_mem)]
  simp_rw [hpd_split, mul_add, Finset.sum_add_distrib]
  have hminus0 : ∑ a : Fin 4, minkowskiMat (d := 4) a a *
      pd a (fun y => traceReversedMinus m hm G f y a μ) x = 0 := by
    simp_rw [pd_traceReversedMinus, traceReversedMinusAmp]
    have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
        waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ2 :=
      (((waveMomentum4_continuous m hm).comp continuous_fst).sub
        ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
    have hint : ∀ a : Fin 4, Integrable (fun pq : Momentum × Momentum =>
        (minkowskiMat (d := 4) a a : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I))) μ2 := by
      intro a
      have hA1 : Integrable (fun pq : Momentum × Momentum =>
          ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ *
          ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
        simpa only [pow_one, traceReversedMinusAmp] using
          traceReversedMinus_amp_moment_integrable m hm f a μ 1
      have hterm : Integrable (fun pq : Momentum × Momentum =>
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I)) μ2 := by
        refine hA1.mono' ?_ (Filter.Eventually.of_forall fun pq => ?_)
        · have hKa : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
              (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) a : ℂ) * Complex.I)) μ2 :=
            ((Complex.continuous_ofReal.comp (continuous_apply (A := fun _ : Fin 4 => ℝ) a)).mul
              continuous_const).comp_aestronglyMeasurable hK
          have hph : Continuous (fun v : Fin 4 → ℝ =>
              Complex.exp (((∑ ν : Fin 4, x ν * v ν : ℝ) : ℂ) * Complex.I)) := by
            refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
            exact continuous_finsetSum _ fun ν _ => continuous_const.mul (continuous_apply ν)
          exact ((traceReversedMinus_aestronglyMeasurable_amp m hm f a μ).mul hKa).mul
            (hph.comp_aestronglyMeasurable hK)
        · simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I,
            Complex.norm_real]
          rw [mul_comm _ ‖(waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) a‖]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ a) (by positivity)
      exact hterm.const_mul _
    have hpull : ∑ a : Fin 4, minkowskiMat (d := 4) a a *
        (16 * G * (∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I)
          ∂μ2).re) =
        16 * G * (∫ pq : Momentum × Momentum,
          ∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
            (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 *
              ((kernelMinus m hm pq.1 pq.2 a μ /
                lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                  (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
            (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4,
              x ν * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I))
          ∂μ2).re := by
      rw [integral_finsetSum Finset.univ (fun a _ => hint a), Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpull]
    have hzero_int : (fun pq : Momentum × Momentum =>
        ∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I))) =
        fun _ => 0 := by
      funext pq
      have hfac : (∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I))) =
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)⁻¹ *
            Complex.I *
            Complex.exp ((∑ ν : Fin 4,
              x ν * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I)) *
          ((∑ a : Fin 4, minkowskiMat (d := 4) a a *
            (waveMomentum4 m hm pq.1 a - waveMomentum4 m hm pq.2 a) *
            kernelMinus m hm pq.1 pq.2 a μ : ℝ) : ℂ) := by
        simp only [Pi.sub_apply]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac, kernelMinus_conserved m hm pq.1 pq.2 μ, Complex.ofReal_zero, mul_zero]
    rw [hzero_int, integral_zero, Complex.zero_re, mul_zero]
  have hplus0 : ∑ a : Fin 4, minkowskiMat (d := 4) a a *
      pd a (fun y => traceReversedPlus m hm G f y a μ) x = 0 := by
    simp_rw [pd_traceReversedPlus, traceReversedPlusAmp]
    have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
        waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ2 :=
      (((waveMomentum4_continuous m hm).comp continuous_fst).add
        ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
    have hint : ∀ a : Fin 4, Integrable (fun pq : Momentum × Momentum =>
        (minkowskiMat (d := 4) a a : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I))) μ2 := by
      intro a
      have hA1 : Integrable (fun pq : Momentum × Momentum =>
          ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ *
          ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
        simpa only [pow_one, traceReversedPlusAmp] using
          traceReversedPlus_amp_moment_integrable m hm f a μ 1
      have hterm : Integrable (fun pq : Momentum × Momentum =>
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I)) μ2 := by
        refine hA1.mono' ?_ (Filter.Eventually.of_forall fun pq => ?_)
        · have hKa : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
              (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) a : ℂ) * Complex.I)) μ2 :=
            ((Complex.continuous_ofReal.comp (continuous_apply (A := fun _ : Fin 4 => ℝ) a)).mul
              continuous_const).comp_aestronglyMeasurable hK
          have hph : Continuous (fun v : Fin 4 → ℝ =>
              Complex.exp (((∑ ν : Fin 4, x ν * v ν : ℝ) : ℂ) * Complex.I)) := by
            refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
            exact continuous_finsetSum _ fun ν _ => continuous_const.mul (continuous_apply ν)
          exact ((traceReversedPlus_aestronglyMeasurable_amp m hm f a μ).mul hKa).mul
            (hph.comp_aestronglyMeasurable hK)
        · simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I,
            Complex.norm_real]
          rw [mul_comm _ ‖(waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) a‖]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ a) (by positivity)
      exact hterm.const_mul _
    have hpull : ∑ a : Fin 4, minkowskiMat (d := 4) a a *
        (16 * G * (∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I)
          ∂μ2).re) =
        16 * G * (∫ pq : Momentum × Momentum,
          ∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
            (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
              ((kernelPlus m hm pq.1 pq.2 a μ /
                lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                  (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
            (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4,
              x ν * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I))
          ∂μ2).re := by
      rw [integral_finsetSum Finset.univ (fun a _ => hint a), Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpull]
    have hzero_int : (fun pq : Momentum × Momentum =>
        ∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I))) =
        fun _ => 0 := by
      funext pq
      have hfac : (∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a μ /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4,
            x ν * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I))) =
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)⁻¹ *
            Complex.I *
            Complex.exp ((∑ ν : Fin 4,
              x ν * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ν : ℝ) * Complex.I)) *
          ((∑ a : Fin 4, minkowskiMat (d := 4) a a *
            (waveMomentum4 m hm pq.1 a + waveMomentum4 m hm pq.2 a) *
            kernelPlus m hm pq.1 pq.2 a μ : ℝ) : ℂ) := by
        simp only [Pi.add_apply]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac, kernelPlus_conserved m hm pq.1 pq.2 μ, Complex.ofReal_zero, mul_zero]
    rw [hzero_int, integral_zero, Complex.zero_re, mul_zero]
  rw [hminus0, hplus0, add_zero]

private theorem ae_ne_prod_massShell (m : ℝ) (hm : 0 < m) :
    ∀ᵐ pq : Momentum × Momentum ∂((massShellMeasure m hm).prod (massShellMeasure m hm)),
      pq.1 ≠ pq.2 := by
  have hmeas_diag : MeasurableSet {pq : Momentum × Momentum | pq.1 = pq.2} :=
    isClosed_diagonal.measurableSet
  rw [ae_iff]
  have hset : {pq : Momentum × Momentum | ¬ pq.1 ≠ pq.2} =
      {pq : Momentum × Momentum | pq.1 = pq.2} := by
    ext pq; simp
  rw [hset, Measure.prod_apply hmeas_diag]
  have hzero : ∀ p : Momentum, massShellMeasure m hm {p} = 0 := by
    intro p
    have hle := massShellMeasure_le_smul_volume m hm {p}
    simp only [smul_apply, smul_eq_mul, measure_singleton, mul_zero] at hle
    exact le_antisymm hle bot_le
  simp [hzero]

theorem gravitySolution_linearized_einstein (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    linEinstein (gravitySolution m hm G f) a b x =
      8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  obtain ⟨hsmooth, hsymm⟩ := gravitySolution_smooth_and_symm m hm G f
  have hharm := gravitySolution_harmonic_gauge m hm G f
  have hpd_harm : ∀ c μ : Fin 4, pd c (lorenzDiv (gravitySolution m hm G f) μ) x = 0 :=
    fun c μ => by
      rw [pd_congr isOpen_univ (fun y _ => hharm y μ) (mem_univ x) c, pd_const]
  rw [linEinstein_eq_dalembertian_add_lorenz isOpen_univ hsmooth (fun y _ => hsymm y) (mem_univ x) a b]
  simp only [hpd_harm, add_zero, sub_zero, mul_zero, Finset.sum_const_zero]
  have hrev_fun : (fun y => traceReversed (gravitySolution m hm G f) y a b) =
      fun y => traceReversedMinus m hm G f y a b + traceReversedPlus m hm G f y a b := by
    funext y
    unfold gravitySolution
    rw [traceReversed_involutive]
    rfl
  have hbox_split : flatDalembertian (fun y => traceReversed (gravitySolution m hm G f) y a b) x =
      flatDalembertian (fun y => traceReversedMinus m hm G f y a b) x +
        flatDalembertian (fun y => traceReversedPlus m hm G f y a b) x := by
    rw [hrev_fun]
    unfold flatDalembertian
    have hpd2 : ∀ c : Fin 4,
        pd c (pd c (fun y => traceReversedMinus m hm G f y a b +
            traceReversedPlus m hm G f y a b)) x =
          pd c (pd c (fun y => traceReversedMinus m hm G f y a b)) x +
            pd c (pd c (fun y => traceReversedPlus m hm G f y a b)) x := fun c => by
      have h1 : pd c (fun y => traceReversedMinus m hm G f y a b +
          traceReversedPlus m hm G f y a b) =
          fun y => pd c (fun z => traceReversedMinus m hm G f z a b) y +
            pd c (fun z => traceReversedPlus m hm G f z a b) y := by
        funext y
        exact pd_add
          ((traceReversedMinus_smooth m hm G f a b).differentiableOn (by simp) y (mem_univ y) |>.differentiableAt Filter.univ_mem)
          ((traceReversedPlus_smooth m hm G f a b).differentiableOn (by simp) y (mem_univ y) |>.differentiableAt Filter.univ_mem) c
      rw [h1]
      exact pd_add
        (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (traceReversedMinus_smooth m hm G f a b) c) (mem_univ x))
        (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (traceReversedPlus_smooth m hm G f a b) c) (mem_univ x)) c
    simp_rw [hpd2, mul_add, Finset.sum_add_distrib]
  rw [hbox_split]
  have hbox_minus : flatDalembertian (fun y => traceReversedMinus m hm G f y a b) x =
      -(16 * G) * ∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * kernelMinus m hm pq.1 pq.2 a b ∂μ2 := by
    unfold flatDalembertian
    simp_rw [pd2_traceReversedMinus, traceReversedMinusAmp]
    have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
        waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ2 :=
      (((waveMomentum4_continuous m hm).comp continuous_fst).sub
        ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
    have hint : ∀ c : Fin 4, Integrable (fun pq : Momentum × Momentum =>
        (minkowskiMat (d := 4) c c : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))) μ2 := by
      intro c
      have hA2 := traceReversedMinus_amp_moment_integrable m hm f a b 2
      dsimp only [traceReversedMinusAmp] at hA2
      have hterm : Integrable (fun pq : Momentum × Momentum =>
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)) μ2 := by
        refine hA2.mono' ?_ (Filter.Eventually.of_forall fun pq => ?_)
        · have hKc : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
              (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I)) μ2 :=
            ((Complex.continuous_ofReal.comp (continuous_apply (A := fun _ : Fin 4 => ℝ) c)).mul
              continuous_const).comp_aestronglyMeasurable hK
          have hph : Continuous (fun v : Fin 4 → ℝ =>
              Complex.exp (((∑ μ : Fin 4, x μ * v μ : ℝ) : ℂ) * Complex.I)) := by
            refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
            exact continuous_finsetSum _ fun μ _ => continuous_const.mul (continuous_apply μ)
          exact (((traceReversedMinus_aestronglyMeasurable_amp m hm f a b).mul hKc).mul hKc).mul
            (hph.comp_aestronglyMeasurable hK)
        · have hKI : ‖(((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I)‖ =
              ‖(waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c‖ := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul, hKI, pow_two]
          have hle := norm_le_pi_norm (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) hle
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      exact hterm.const_mul _
    have hpull : ∑ c : Fin 4, minkowskiMat (d := 4) c c *
        (16 * G * (∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
          ∂μ2).re) =
        16 * G * (∫ pq : Momentum × Momentum,
          ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
            (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 *
              ((kernelMinus m hm pq.1 pq.2 a b /
                lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                  (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
            (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))
          ∂μ2).re := by
      rw [integral_finsetSum Finset.univ (fun c _ => hint c), Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpull]
    have hae : (fun pq : Momentum × Momentum =>
        ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))) =ᵐ[μ2]
        fun pq => -(((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) *
          (kernelMinus m hm pq.1 pq.2 a b : ℂ)) := by
      filter_upwards [ae_ne_prod_massShell m hm] with pq hpq
      have hden_ge := momentum_diff_lorentzInner_ge m hm pq.1 pq.2
      have hnorm_pos : 0 < ‖pq.1 - pq.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
      have hωp : 0 < onShellEnergy m hm pq.1 := onShellEnergy_pos m hm pq.1
      have hωq : 0 < onShellEnergy m hm pq.2 := onShellEnergy_pos m hm pq.2
      have hden_pos : 0 < lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) := by
        have hpos_lhs : 0 < (2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2 := by positivity
        exact pos_of_mul_pos_right (hpos_lhs.trans_le hden_ge) (mul_nonneg hωp.le hωq.le)
      have hden_ne : lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) ≠ 0 := hden_pos.ne'
      have hsum_sq : (∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I)) =
          -((lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ) := by
        simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
          lorentzInner_expand]
        push_cast
        linear_combination
          (-((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) 0 : ℂ) ^ 2 +
            ((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) 1 : ℂ) ^ 2 +
            ((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) 2 : ℂ) ^ 2 +
            ((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) 3 : ℂ) ^ 2) * Complex.I_sq
      have hfact : (∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))) =
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            ((kernelMinus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)) *
          (∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
            (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hfact, hsum_sq]
      simp only [Pi.sub_apply, Complex.ofReal_div]
      have hdenC : ((lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hden_ne
      field_simp [hdenC]
    rw [integral_congr_ae hae, integral_neg, Complex.neg_re]
    have hint_rhs : Integrable (fun pq : Momentum × Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) *
        (kernelMinus m hm pq.1 pq.2 a b : ℂ)) μ2 := by
      have hsum_int : Integrable (fun pq : Momentum × Momentum =>
          ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
            (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 *
              ((kernelMinus m hm pq.1 pq.2 a b /
                lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
                  (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
            (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            (((waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))) μ2 :=
        integrable_finsetSum Finset.univ fun c _ => hint c
      exact (hsum_int.congr hae).neg.congr (Filter.Eventually.of_forall fun pq => neg_neg _)
    change 16 * G * -(Complex.reCLM (∫ pq, _ ∂μ2)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_rhs]
    have hre_eq : (∫ pq : Momentum × Momentum,
        (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) *
        (kernelMinus m hm pq.1 pq.2 a b : ℂ)).re ∂μ2) =
        ∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
          kernelMinus m hm pq.1 pq.2 a b ∂μ2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp only [Complex.reCLM_apply]
    rw [hre_eq]
    ring
  have hbox_plus : flatDalembertian (fun y => traceReversedPlus m hm G f y a b) x =
      -(16 * G) * ∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) *
            Complex.I)).re * kernelPlus m hm pq.1 pq.2 a b ∂μ2 := by
    unfold flatDalembertian
    simp_rw [pd2_traceReversedPlus, traceReversedPlusAmp]
    have hK : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
        waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ2 :=
      (((waveMomentum4_continuous m hm).comp continuous_fst).add
        ((waveMomentum4_continuous m hm).comp continuous_snd)).aestronglyMeasurable
    have hint : ∀ c : Fin 4, Integrable (fun pq : Momentum × Momentum =>
        (minkowskiMat (d := 4) c c : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))) μ2 := by
      intro c
      have hA2 := traceReversedPlus_amp_moment_integrable m hm f a b 2
      dsimp only [traceReversedPlusAmp] at hA2
      have hterm : Integrable (fun pq : Momentum × Momentum =>
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)) μ2 := by
        refine hA2.mono' ?_ (Filter.Eventually.of_forall fun pq => ?_)
        · have hKc : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
              (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I)) μ2 :=
            ((Complex.continuous_ofReal.comp (continuous_apply (A := fun _ : Fin 4 => ℝ) c)).mul
              continuous_const).comp_aestronglyMeasurable hK
          have hph : Continuous (fun v : Fin 4 → ℝ =>
              Complex.exp (((∑ μ : Fin 4, x μ * v μ : ℝ) : ℂ) * Complex.I)) := by
            refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
            exact continuous_finsetSum _ fun μ _ => continuous_const.mul (continuous_apply μ)
          exact (((traceReversedPlus_aestronglyMeasurable_amp m hm f a b).mul hKc).mul hKc).mul
            (hph.comp_aestronglyMeasurable hK)
        · have hKI : ‖(((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I)‖ =
              ‖(waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c‖ := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul, hKI, pow_two]
          have hle := norm_le_pi_norm (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) hle
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      exact hterm.const_mul _
    have hpull : ∑ c : Fin 4, minkowskiMat (d := 4) c c *
        (16 * G * (∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
          ∂μ2).re) =
        16 * G * (∫ pq : Momentum × Momentum,
          ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
            (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
              ((kernelPlus m hm pq.1 pq.2 a b /
                lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                  (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
            (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))
          ∂μ2).re := by
      rw [integral_finsetSum Finset.univ (fun c _ => hint c), Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpull]
    have hae : (fun pq : Momentum × Momentum =>
        ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))) =ᵐ[μ2]
        fun pq => -(((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) *
          (kernelPlus m hm pq.1 pq.2 a b : ℂ)) := by
      refine Filter.Eventually.of_forall fun pq => ?_
      dsimp only
      have hden_le := momentum_sum_lorentzInner_le m hm pq.1 pq.2
      have hden_ne : lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ≠ 0 := by
        linarith [show (0 : ℝ) < 4 * (2 * Real.pi * m) ^ 2 by positivity]
      have hsum_sq : (∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I)) =
          -((lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ) := by
        simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
          lorentzInner_expand]
        push_cast
        linear_combination
          (-((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) 0 : ℂ) ^ 2 +
            ((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) 1 : ℂ) ^ 2 +
            ((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) 2 : ℂ) ^ 2 +
            ((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) 3 : ℂ) ^ 2) * Complex.I_sq
      have hfact : (∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
          (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))) =
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            ((kernelPlus m hm pq.1 pq.2 a b /
              lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)) *
          (∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
            (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hfact, hsum_sq]
      simp only [Pi.add_apply, Complex.ofReal_div]
      have hdenC : ((lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hden_ne
      field_simp [hdenC]
    rw [integral_congr_ae hae, integral_neg, Complex.neg_re]
    have hint_rhs : Integrable (fun pq : Momentum × Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) *
        (kernelPlus m hm pq.1 pq.2 a b : ℂ)) μ2 := by
      have hsum_int : Integrable (fun pq : Momentum × Momentum =>
          ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
            (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
              ((kernelPlus m hm pq.1 pq.2 a b /
                lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                  (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
            (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            (((waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) c : ℂ) * Complex.I) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I))) μ2 :=
        integrable_finsetSum Finset.univ fun c _ => hint c
      exact (hsum_int.congr hae).neg.congr (Filter.Eventually.of_forall fun pq => neg_neg _)
    change 16 * G * -(Complex.reCLM (∫ pq, _ ∂μ2)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_rhs]
    have hre_eq : (∫ pq : Momentum × Momentum,
        (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) *
        (kernelPlus m hm pq.1 pq.2 a b : ℂ)).re ∂μ2) =
        ∫ pq : Momentum × Momentum,
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
          kernelPlus m hm pq.1 pq.2 a b ∂μ2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp only [Complex.reCLM_apply]
    rw [hre_eq]
    ring
  rw [hbox_minus, hbox_plus, classicalWaveStressEnergy_eq_momentum_double_integral]
  dsimp only [μ2]
  have halg : ∀ A B : ℝ, -(1 / 2 : ℝ) * (-(16 * G) * A + -(16 * G) * B) =
      8 * Real.pi * G * ((1 / Real.pi) * (A + B)) := fun A B => by
    field_simp [Real.pi_ne_zero]
    ring
  exact halg _ _

private theorem minkowskiMat_eq_minkowskiMetric :
    minkowskiMat (d := 4) = minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiMat, minkowskiDiag, minkowskiMetric]

private theorem lorentz_transpose_mul_minkowskiMat_mul (Λ : RestrictedLorentzGroup) :
    Λ.valᵀ * minkowskiMat * Λ.val = minkowskiMat := by
  rw [minkowskiMat_eq_minkowskiMetric]
  exact Λ.property.1

private theorem lorentz_mul_minkowskiMat_mul_transpose (Λ : RestrictedLorentzGroup) :
    Λ.val * minkowskiMat * Λ.valᵀ = minkowskiMat := by
  rw [minkowskiMat_eq_minkowskiMetric]
  exact MassShellLorentz.lorentz_transpose_metric Λ

private theorem lorentz_mul_inv (Λ : RestrictedLorentzGroup) :
    Λ.val * (Λ⁻¹).val = 1 := by
  rw [← RestrictedLorentzGroup.mul_val, mul_inv_cancel, RestrictedLorentzGroup.one_val]

private theorem lorentz_inv_mul (Λ : RestrictedLorentzGroup) :
    (Λ⁻¹).val * Λ.val = 1 := by
  rw [← RestrictedLorentzGroup.mul_val, inv_mul_cancel, RestrictedLorentzGroup.one_val]

private theorem lorentz_inv_transpose_mul_transpose (Λ : RestrictedLorentzGroup) :
    (Λ⁻¹).valᵀ * Λ.valᵀ = 1 := by
  rw [← Matrix.transpose_mul, lorentz_mul_inv, Matrix.transpose_one]

private theorem lorentz_transpose_mul_inv_transpose (Λ : RestrictedLorentzGroup) :
    Λ.valᵀ * (Λ⁻¹).valᵀ = 1 := by
  rw [← Matrix.transpose_mul, lorentz_inv_mul, Matrix.transpose_one]

private theorem dotProduct_mulVec_transpose (A : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 4 → ℝ) :
    dotProduct u (Aᵀ *ᵥ v) = dotProduct (A *ᵥ u) v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem lorentzInner_transpose_lorentz (Λ : RestrictedLorentzGroup)
    (u v : Fin 4 → ℝ) :
    lorentzInner (Λ.valᵀ *ᵥ u) (Λ.valᵀ *ᵥ v) = lorentzInner u v := by
  unfold lorentzInner
  rw [dotProduct_comm, dotProduct_comm (minkowskiMetric *ᵥ u) v]
  exact MassShellLorentz.preserves_metric_pair (MassShellLorentz.transposeLorentz Λ) v u

private theorem mat_conj_apply (A M B : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    (A * M * B) a b = ∑ r : Fin 4, ∑ s : Fin 4, A a r * M r s * B s b := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem massShellMeasure_eq_lorentz (m : ℝ) (hm : 0 < m) :
    massShellMeasure m hm = MassShellLorentz.measure m := rfl

private theorem massShellEmbed_shellMap (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p : Momentum) :
    massShellEmbed m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p) =
      WithLp.toLp 2 (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) := by
  rw [PauliJordan.massShellEmbed_eq_shell, MassShellLorentz.shell_shellMap m hm]
  rfl

private theorem waveMomentum4_shellMap (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p : Momentum) :
    waveMomentum4 m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p) =
      Λ.valᵀ *ᵥ waveMomentum4 m hm p := by
  ext μ
  unfold waveMomentum4
  rw [massShellEmbed_shellMap m hm Λ p]
  change 2 * Real.pi * (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) μ =
    (Λ.valᵀ *ᵥ fun ν => 2 * Real.pi * massShellEmbed m hm p ν) μ
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => by ring

private theorem massShellRestrictionFn_poincareInv_shellMap (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (poincareActTestFn g⁻¹ f)
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz (sl2c_to_lorentz g.2)) p) =
      Complex.exp (((-(∑ μ : Fin 4, g.1 μ * waveMomentum4 m hm p μ) : ℝ) : ℂ) * Complex.I) *
        massShellRestrictionFn m hm f p := by
  let Λ := sl2c_to_lorentz g.2
  let p' := MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p
  have hF (q : SchwartzSpace4) (z : EuclideanSpace ℝ (Fin 4)) :
      FourierTransform.fourierInv (toComplexSchwartz q) z =
        FourierTransform.fourierInv (fun y => (q y : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  have hginv1 : (g⁻¹).1 = -((Λ⁻¹).val *ᵥ g.1) := by
    change -lorentzAction (sl2c_to_lorentz g.2⁻¹) g.1 = -((Λ⁻¹).val *ᵥ g.1)
    rw [map_inv]
    rfl
  have hginv2 : sl2c_to_lorentz (g⁻¹).2 = Λ⁻¹ := by
    change sl2c_to_lorentz g.2⁻¹ = Λ⁻¹
    exact map_inv sl2c_to_lorentz g.2
  have harg : WithLp.toLp 2
      ((sl2c_to_lorentz (g⁻¹).2).valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p')) =
      massShellEmbed m hm p := by
    rw [hginv2, massShellEmbed_shellMap m hm Λ p, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, lorentz_inv_transpose_mul_transpose Λ, Matrix.one_mulVec,
      WithLp.toLp_ofLp]
  have hphase : 2 * Real.pi * inner ℝ (WithLp.toLp 2 (g⁻¹).1) (massShellEmbed m hm p') =
      -(∑ μ : Fin 4, g.1 μ * waveMomentum4 m hm p μ) := by
    rw [hginv1, massShellEmbed_shellMap m hm Λ p]
    have hinner : inner ℝ (WithLp.toLp 2 (-((Λ⁻¹).val *ᵥ g.1)))
        (WithLp.toLp 2 (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p))) =
        -dotProduct ((Λ⁻¹).val *ᵥ g.1) (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) μ * (-((Λ⁻¹).val *ᵥ g.1) μ) =
        -(((Λ⁻¹).val *ᵥ g.1) μ * (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) μ)
      ring
    rw [hinner, dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, lorentz_mul_inv Λ,
      Matrix.one_mulVec]
    have hdot_eq : dotProduct g.1 (WithLp.ofLp (massShellEmbed m hm p)) =
        ∑ μ : Fin 4, g.1 μ * massShellEmbed m hm p μ := rfl
    rw [hdot_eq, mul_neg, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun μ _ => ?_)
    unfold waveMomentum4
    ring
  unfold massShellRestrictionFn
  rw [hF (poincareActTestFn g⁻¹ f) (massShellEmbed m hm p'),
    hF f (massShellEmbed m hm p),
    PoincareFourierAction.fourierInv_poincareActTestFn g⁻¹ f (massShellEmbed m hm p')]
  exact congrArg₂ (· * ·)
    (congrArg Complex.exp (congrArg (· * Complex.I) (congrArg Complex.ofReal hphase)))
    (congrArg (FourierTransform.fourierInv (fun y => (f y : ℂ))) harg)

private theorem kernelMinus_shellMap (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p q : Momentum) (a b : Fin 4) :
    kernelMinus m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p)
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) q) a b =
      (Λ.valᵀ * Matrix.of (kernelMinus m hm p q) * Λ.val) a b := by
  have houter (u v : Fin 4 → ℝ) :
      (Λ.valᵀ *ᵥ u) a * (Λ.valᵀ *ᵥ v) b =
        ∑ r : Fin 4, ∑ s : Fin 4, Λ.valᵀ a r * (u r * v s) * Λ.val s b := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  have houter' (u v : Fin 4 → ℝ) :
      (Λ.valᵀ *ᵥ u) b * (Λ.valᵀ *ᵥ v) a =
        ∑ r : Fin 4, ∑ s : Fin 4, Λ.valᵀ a r * (u s * v r) * Λ.val s b := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  have hmink : minkowskiMat a b =
      ∑ r : Fin 4, ∑ s : Fin 4, Λ.valᵀ a r * minkowskiMat r s * Λ.val s b := by
    have h := congrFun (congrFun (lorentz_transpose_mul_minkowskiMat_mul Λ) a) b
    rw [← h, mat_conj_apply]
  rw [mat_conj_apply]
  unfold kernelMinus
  rw [waveMomentum4_shellMap m hm Λ p, waveMomentum4_shellMap m hm Λ q,
    lorentzInner_transpose_lorentz Λ, houter, houter', hmink]
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, mul_sub, mul_add, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  · congr 1
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem kernelPlus_shellMap (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p q : Momentum) (a b : Fin 4) :
    kernelPlus m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p)
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) q) a b =
      (Λ.valᵀ * Matrix.of (kernelPlus m hm p q) * Λ.val) a b := by
  have houter (u v : Fin 4 → ℝ) :
      (Λ.valᵀ *ᵥ u) a * (Λ.valᵀ *ᵥ v) b =
        ∑ r : Fin 4, ∑ s : Fin 4, Λ.valᵀ a r * (u r * v s) * Λ.val s b := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  have houter' (u v : Fin 4 → ℝ) :
      (Λ.valᵀ *ᵥ u) b * (Λ.valᵀ *ᵥ v) a =
        ∑ r : Fin 4, ∑ s : Fin 4, Λ.valᵀ a r * (u s * v r) * Λ.val s b := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  have hmink : minkowskiMat a b =
      ∑ r : Fin 4, ∑ s : Fin 4, Λ.valᵀ a r * minkowskiMat r s * Λ.val s b := by
    have h := congrFun (congrFun (lorentz_transpose_mul_minkowskiMat_mul Λ) a) b
    rw [← h, mat_conj_apply]
  rw [mat_conj_apply]
  unfold kernelPlus
  rw [waveMomentum4_shellMap m hm Λ p, waveMomentum4_shellMap m hm Λ q,
    lorentzInner_transpose_lorentz Λ, houter, houter', hmink]
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  · congr 1
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem traceReversed_lorentz_conj (Λ : RestrictedLorentzGroup)
    (h h' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ)
    (heq : Λ.valᵀ * h y * Λ.val = h' x) :
    Λ.valᵀ * traceReversed h y * Λ.val = traceReversed h' x := by
  have htr : metricTraceFlat h y = metricTraceFlat h' x := by
    have h1 (M : Matrix (Fin 4) (Fin 4) ℝ) :
        (∑ a : Fin 4, ∑ b : Fin 4, minkowskiMat a b * M a b) = (minkowskiMat * M).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; rfl
      · rw [minkowskiMat_offdiag hab, zero_mul, zero_mul]
    unfold metricTraceFlat
    rw [h1 (h y), h1 (h' x), ← heq]
    have hcyc : (minkowskiMat * (Λ.valᵀ * h y * Λ.val)).trace =
        ((Λ.val * minkowskiMat * Λ.valᵀ) * h y).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
        Matrix.mul_assoc Λ.val minkowskiMat Λ.valᵀ]
    rw [hcyc, lorentz_mul_minkowskiMat_mul_transpose Λ]
  unfold traceReversed
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, heq,
    lorentz_transpose_mul_minkowskiMat_mul Λ, htr]

private def minusKernelDiv (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) : ℝ :=
  kernelMinus m hm p q a b /
    lorentzInner (waveMomentum4 m hm p - waveMomentum4 m hm q)
      (waveMomentum4 m hm p - waveMomentum4 m hm q)

private def plusKernelDiv (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) : ℝ :=
  kernelPlus m hm p q a b /
    lorentzInner (waveMomentum4 m hm p + waveMomentum4 m hm q)
      (waveMomentum4 m hm p + waveMomentum4 m hm q)

private def minusRealIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) (pq : Momentum × Momentum) : ℝ :=
  ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    massShellRestrictionFn m hm f pq.2 *
    Complex.exp ((∑ μ : Fin 4,
      x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
  minusKernelDiv m hm pq.1 pq.2 a b

private def plusRealIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) (pq : Momentum × Momentum) : ℝ :=
  ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
    Complex.exp ((∑ μ : Fin 4,
      x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
  plusKernelDiv m hm pq.1 pq.2 a b

private def radialSingWeight (k : ℕ) (u : Momentum) : ℝ :=
  ((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ k)⁻¹

private def invOneAddSq (y : ℝ) : ℝ :=
  ((1 + y) ^ 2)⁻¹

private theorem integrableOn_Ioi_invOneAddSq :
    IntegrableOn invOneAddSq (Ioi (0 : ℝ)) volume := by
  have h : Integrable (fun y : ℝ => (1 + ‖y‖) ^ (-(2 : ℝ))) volume :=
    integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < (2 : ℝ))
  refine h.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  have h1y : 0 ≤ 1 + y := by linarith
  simp only [invOneAddSq, Real.norm_eq_abs, abs_of_pos hy0]
  rw [Real.rpow_neg h1y, Real.rpow_two]

private theorem integrable_radialSingWeight (k : ℕ) (hk : k ≤ 2) :
    Integrable (radialSingWeight k) volume := by
  let g : ℝ → ℝ := fun r => ((1 + r) ^ 4)⁻¹ * (r ^ k)⁻¹
  change Integrable (fun u : Momentum => g ‖u‖) volume
  rw [integrable_fun_norm_addHaar (μ := (volume : Measure Momentum))]
  have hdim : Module.finrank ℝ Momentum = 3 := by simp
  rw [hdim]
  refine integrableOn_Ioi_invOneAddSq.mono' ?_ ?_
  · exact ((continuousOn_pow 2).mul
      (((continuousOn_const.add continuousOn_id).pow 4).inv₀
        (fun y hy => pow_ne_zero 4 (by change 1 + y ≠ 0; linarith [Set.mem_Ioi.mp hy])) |>.mul
        ((continuousOn_pow k).inv₀
          (fun y hy => pow_ne_zero k (Set.mem_Ioi.mp hy).ne')))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have h1y : 0 < 1 + y := by linarith
    have hsub : (3 : ℕ) - 1 = 2 := rfl
    simp only [g, invOneAddSq, smul_eq_mul, hsub, Real.norm_eq_abs]
    rw [abs_of_pos (mul_pos (pow_pos hy0 2) (mul_pos (inv_pos.mpr (pow_pos h1y 4)) (inv_pos.mpr (pow_pos hy0 k))))]
    have hpow : y ^ 2 * (y ^ k)⁻¹ ≤ (1 + y) ^ 2 := by
      interval_cases k
      · simp; nlinarith
      · have : y ^ 2 * (y ^ 1)⁻¹ = y := by field_simp
        rw [this]; nlinarith
      · have : y ^ 2 * (y ^ 2)⁻¹ = 1 := by field_simp
        rw [this]; nlinarith
    calc y ^ 2 * (((1 + y) ^ 4)⁻¹ * (y ^ k)⁻¹)
        = (y ^ 2 * (y ^ k)⁻¹) * ((1 + y) ^ 4)⁻¹ := by ring
      _ ≤ (1 + y) ^ 2 * ((1 + y) ^ 4)⁻¹ := by gcongr
      _ = ((1 + y) ^ 2)⁻¹ := by field_simp

private theorem schwartz_poly_decay (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Momentum,
      (1 + ‖p‖) ^ N * ‖massShellRestrictionFn m hm f p‖ ≤ C := by
  let g := massShellRestrictionSchwartz m hm f
  have hdecay : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ p : Momentum,
      ‖p‖ ^ j * ‖massShellRestrictionFn m hm f p‖ ≤ Cj := by
    intro j
    obtain ⟨Cj, hCj⟩ := g.decay' j 0
    refine ⟨max Cj 0, le_max_right _ _, fun p => ?_⟩
    have h := hCj p
    rw [norm_iteratedFDeriv_zero] at h
    change ‖p‖ ^ j * ‖massShellRestrictionSchwartz m hm f p‖ ≤ Cj at h
    rw [massShellRestrictionSchwartz_eq] at h
    exact h.trans (le_max_left _ _)
  choose Cfun hCnn hCbound using hdecay
  refine ⟨∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * Cfun j, ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hCnn j)
  · intro p
    rw [add_comm 1 ‖p‖, add_pow, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [one_pow, mul_one]
    calc ‖p‖ ^ j * (Nat.choose N j : ℝ) * ‖massShellRestrictionFn m hm f p‖
        = (Nat.choose N j : ℝ) * (‖p‖ ^ j * ‖massShellRestrictionFn m hm f p‖) := by ring
      _ ≤ (Nat.choose N j : ℝ) * Cfun j := by gcongr; exact hCbound j p

private theorem waveMomentum4_abs_le (m : ℝ) (hm : 0 < m) (p : Momentum) (μ : Fin 4) :
    |waveMomentum4 m hm p μ| ≤ 2 * Real.pi * (m + 1) * (1 + ‖p‖) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hembed : |massShellEmbed m hm p μ| ≤ m + ‖p‖ := by
    fin_cases μ
    · change |onShellEnergy m hm p| ≤ m + ‖p‖
      rw [abs_of_pos (onShellEnergy_pos m hm p)]
      have hsq : onShellEnergy m hm p ^ 2 ≤ (m + ‖p‖) ^ 2 := by
        rw [onShellEnergy_sq]
        nlinarith [norm_nonneg p, hm.le]
      nlinarith [onShellEnergy_pos m hm p, norm_nonneg p]
    · change |p 0| ≤ m + ‖p‖
      have hle : |p 0| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 3)
      linarith
    · change |p 1| ≤ m + ‖p‖
      have hle : |p 1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (1 : Fin 3)
      linarith
    · change |p 2| ≤ m + ‖p‖
      have hle : |p 2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (2 : Fin 3)
      linarith
  have hmp : m + ‖p‖ ≤ (m + 1) * (1 + ‖p‖) := by
    nlinarith [norm_nonneg p, hm.le]
  unfold waveMomentum4
  rw [abs_mul, abs_of_pos hpi]
  calc 2 * Real.pi * |massShellEmbed m hm p μ|
      ≤ 2 * Real.pi * ((m + 1) * (1 + ‖p‖)) :=
        mul_le_mul_of_nonneg_left (hembed.trans hmp) hpi.le
    _ = 2 * Real.pi * (m + 1) * (1 + ‖p‖) := by ring

private theorem lorentzInner_waveMomentum4_abs_le (m : ℝ) (hm : 0 < m) (p q : Momentum) :
    |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q)| ≤
      4 * (2 * Real.pi * (m + 1)) ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
  set B := 2 * Real.pi * (m + 1)
  have hB : 0 ≤ B := by positivity
  have hp : ∀ μ, |waveMomentum4 m hm p μ| ≤ B * (1 + ‖p‖) := waveMomentum4_abs_le m hm p
  have hq : ∀ μ, |waveMomentum4 m hm q μ| ≤ B * (1 + ‖q‖) := waveMomentum4_abs_le m hm q
  unfold lorentzInner
  have hsum : dotProduct (minkowskiMetric *ᵥ waveMomentum4 m hm p) (waveMomentum4 m hm q) =
      ∑ μ : Fin 4, (if μ = 0 then (-1 : ℝ) else 1) *
        (waveMomentum4 m hm p μ * waveMomentum4 m hm q μ) := by
    simp only [dotProduct, Matrix.mulVec, minkowskiMetric, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ]
    · simp only [↓reduceIte]; ring
    · intro ν _ hν; simp [Ne.symm hν]
    · simp
  rw [hsum]
  calc |∑ μ : Fin 4, (if μ = 0 then (-1 : ℝ) else 1) *
          (waveMomentum4 m hm p μ * waveMomentum4 m hm q μ)|
      ≤ ∑ μ : Fin 4, |(if μ = 0 then (-1 : ℝ) else 1) *
          (waveMomentum4 m hm p μ * waveMomentum4 m hm q μ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _μ : Fin 4, B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
        refine Finset.sum_le_sum fun μ _ => ?_
        rw [abs_mul, abs_mul]
        have hsgn : |(if μ = 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
        rw [hsgn, one_mul]
        calc |waveMomentum4 m hm p μ| * |waveMomentum4 m hm q μ|
            ≤ (B * (1 + ‖p‖)) * (B * (1 + ‖q‖)) :=
              mul_le_mul (hp μ) (hq μ) (abs_nonneg _) (by positivity)
          _ = B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by ring
    _ = 4 * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by simp; ring

private theorem kernelMinus_abs_le (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) :
    |kernelMinus m hm p q a b| ≤
      24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
  set B := 2 * Real.pi * (m + 1)
  have hB : 0 ≤ B := by positivity
  have hp : ∀ μ, |waveMomentum4 m hm p μ| ≤ B * (1 + ‖p‖) := waveMomentum4_abs_le m hm p
  have hq : ∀ μ, |waveMomentum4 m hm q μ| ≤ B * (1 + ‖q‖) := waveMomentum4_abs_le m hm q
  have hmink : |minkowskiMat (d := 4) a b| ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
  have hlin := lorentzInner_waveMomentum4_abs_le m hm p q
  have hm2 : (2 * Real.pi * m) ^ 2 ≤ B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
    have h0 : 0 ≤ 2 * Real.pi * m := by positivity
    have h1 : 2 * Real.pi * m ≤ B := by
      change 2 * Real.pi * m ≤ 2 * Real.pi * (m + 1)
      nlinarith [Real.pi_pos]
    have h2 : (2 * Real.pi * m) ^ 2 ≤ B ^ 2 := by nlinarith
    have h3 : 1 ≤ (1 + ‖p‖) * (1 + ‖q‖) := by nlinarith [norm_nonneg p, norm_nonneg q]
    nlinarith [sq_nonneg B]
  unfold kernelMinus
  have h1 : |(1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
      waveMomentum4 m hm p b * waveMomentum4 m hm q a)| ≤ B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
    have hadd : |waveMomentum4 m hm p a * waveMomentum4 m hm q b +
        waveMomentum4 m hm p b * waveMomentum4 m hm q a| ≤
        |waveMomentum4 m hm p a| * |waveMomentum4 m hm q b| +
        |waveMomentum4 m hm p b| * |waveMomentum4 m hm q a| := by
      calc |waveMomentum4 m hm p a * waveMomentum4 m hm q b +
            waveMomentum4 m hm p b * waveMomentum4 m hm q a|
          ≤ |waveMomentum4 m hm p a * waveMomentum4 m hm q b| +
            |waveMomentum4 m hm p b * waveMomentum4 m hm q a| := abs_add_le _ _
        _ = |waveMomentum4 m hm p a| * |waveMomentum4 m hm q b| +
            |waveMomentum4 m hm p b| * |waveMomentum4 m hm q a| := by rw [abs_mul, abs_mul]
    calc |(1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
            waveMomentum4 m hm p b * waveMomentum4 m hm q a)|
        ≤ (1 / 2 : ℝ) * (|waveMomentum4 m hm p a| * |waveMomentum4 m hm q b| +
            |waveMomentum4 m hm p b| * |waveMomentum4 m hm q a|) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          gcongr
      _ ≤ (1 / 2 : ℝ) * ((B * (1 + ‖p‖)) * (B * (1 + ‖q‖)) +
            (B * (1 + ‖p‖)) * (B * (1 + ‖q‖))) := by
          gcongr
          · exact hp a
          · exact hq b
          · exact hp b
          · exact hq a
      _ = B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by ring
  have h2 : |(1 / 2 : ℝ) * minkowskiMat a b *
      (lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)| ≤
      (5 / 2 : ℝ) * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2| ≤
        5 * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
      calc |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2|
          ≤ |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q)| + |(2 * Real.pi * m) ^ 2| :=
            abs_add_le _ _
        _ = |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q)| + (2 * Real.pi * m) ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg (2 * Real.pi * m))]
        _ ≤ 5 * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by linarith
    calc (1 / 2 : ℝ) * |minkowskiMat (d := 4) a b| *
          |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2|
        ≤ (1 / 2 : ℝ) * 1 * (5 * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖)) := by gcongr
      _ = (5 / 2 : ℝ) * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by ring
  calc |kernelMinus m hm p q a b|
      ≤ |(1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
            waveMomentum4 m hm p b * waveMomentum4 m hm q a)| +
        |(1 / 2 : ℝ) * minkowskiMat a b *
            (lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)| :=
        abs_sub _ _
    _ ≤ (7 / 2 : ℝ) * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by linarith
    _ ≤ 24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
        have hB2 : B ^ 2 = 4 * (Real.pi * (m + 1)) ^ 2 := by simp only [B]; ring
        rw [hB2]
        nlinarith [sq_nonneg (Real.pi * (m + 1)), norm_nonneg p, norm_nonneg q]

private theorem kernelPlus_abs_le (m : ℝ) (hm : 0 < m) (p q : Momentum) (a b : Fin 4) :
    |kernelPlus m hm p q a b| ≤
      24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
  set B := 2 * Real.pi * (m + 1)
  have hB : 0 ≤ B := by positivity
  have hp : ∀ μ, |waveMomentum4 m hm p μ| ≤ B * (1 + ‖p‖) := waveMomentum4_abs_le m hm p
  have hq : ∀ μ, |waveMomentum4 m hm q μ| ≤ B * (1 + ‖q‖) := waveMomentum4_abs_le m hm q
  have hmink : |minkowskiMat (d := 4) a b| ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
  have hlin := lorentzInner_waveMomentum4_abs_le m hm p q
  have hm2 : (2 * Real.pi * m) ^ 2 ≤ B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
    have h0 : 0 ≤ 2 * Real.pi * m := by positivity
    have h1 : 2 * Real.pi * m ≤ B := by
      change 2 * Real.pi * m ≤ 2 * Real.pi * (m + 1)
      nlinarith [Real.pi_pos]
    have h2 : (2 * Real.pi * m) ^ 2 ≤ B ^ 2 := by nlinarith
    have h3 : 1 ≤ (1 + ‖p‖) * (1 + ‖q‖) := by nlinarith [norm_nonneg p, norm_nonneg q]
    nlinarith [sq_nonneg B]
  unfold kernelPlus
  have h1 : |(1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
      waveMomentum4 m hm p b * waveMomentum4 m hm q a)| ≤ B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
    have hadd : |waveMomentum4 m hm p a * waveMomentum4 m hm q b +
        waveMomentum4 m hm p b * waveMomentum4 m hm q a| ≤
        |waveMomentum4 m hm p a| * |waveMomentum4 m hm q b| +
        |waveMomentum4 m hm p b| * |waveMomentum4 m hm q a| := by
      calc |waveMomentum4 m hm p a * waveMomentum4 m hm q b +
            waveMomentum4 m hm p b * waveMomentum4 m hm q a|
          ≤ |waveMomentum4 m hm p a * waveMomentum4 m hm q b| +
            |waveMomentum4 m hm p b * waveMomentum4 m hm q a| := abs_add_le _ _
        _ = |waveMomentum4 m hm p a| * |waveMomentum4 m hm q b| +
            |waveMomentum4 m hm p b| * |waveMomentum4 m hm q a| := by rw [abs_mul, abs_mul]
    calc |(1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
            waveMomentum4 m hm p b * waveMomentum4 m hm q a)|
        ≤ (1 / 2 : ℝ) * (|waveMomentum4 m hm p a| * |waveMomentum4 m hm q b| +
            |waveMomentum4 m hm p b| * |waveMomentum4 m hm q a|) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          gcongr
      _ ≤ (1 / 2 : ℝ) * ((B * (1 + ‖p‖)) * (B * (1 + ‖q‖)) +
            (B * (1 + ‖p‖)) * (B * (1 + ‖q‖))) := by
          gcongr
          · exact hp a
          · exact hq b
          · exact hp b
          · exact hq a
      _ = B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by ring
  have h2 : |(1 / 2 : ℝ) * minkowskiMat a b *
      (-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)| ≤
      (5 / 2 : ℝ) * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2| ≤
        5 * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
      calc |-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2|
          ≤ |-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q)| + |(2 * Real.pi * m) ^ 2| :=
            abs_add_le _ _
        _ = |lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q)| + (2 * Real.pi * m) ^ 2 := by
            rw [abs_neg, abs_of_nonneg (sq_nonneg (2 * Real.pi * m))]
        _ ≤ 5 * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by linarith
    calc (1 / 2 : ℝ) * |minkowskiMat (d := 4) a b| *
          |-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2|
        ≤ (1 / 2 : ℝ) * 1 * (5 * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖)) := by gcongr
      _ = (5 / 2 : ℝ) * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by ring
  calc |kernelPlus m hm p q a b|
      ≤ |(1 / 2 : ℝ) * (waveMomentum4 m hm p a * waveMomentum4 m hm q b +
            waveMomentum4 m hm p b * waveMomentum4 m hm q a)| +
        |(1 / 2 : ℝ) * minkowskiMat a b *
            (-lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)| :=
        abs_add_le _ _
    _ ≤ (7 / 2 : ℝ) * B ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by linarith
    _ ≤ 24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖p‖) * (1 + ‖q‖) := by
        have hB2 : B ^ 2 = 4 * (Real.pi * (m + 1)) ^ 2 := by simp only [B]; ring
        rw [hB2]
        nlinarith [sq_nonneg (Real.pi * (m + 1)), norm_nonneg p, norm_nonneg q]

private theorem massShellMeasure_prod_le_smul_volume (m : ℝ) (hm : 0 < m) :
    (massShellMeasure m hm).prod (massShellMeasure m hm) ≤
      (ENNReal.ofReal (1 / (2 * m)) * ENNReal.ofReal (1 / (2 * m))) •
        ((volume : Measure Momentum).prod (volume : Measure Momentum)) := by
  have hle := massShellMeasure_le_smul_volume m hm
  calc (massShellMeasure m hm).prod (massShellMeasure m hm)
      ≤ (ENNReal.ofReal (1 / (2 * m)) • (volume : Measure Momentum)).prod
          (ENNReal.ofReal (1 / (2 * m)) • (volume : Measure Momentum)) :=
        Measure.prod_mono hle hle
    _ = (ENNReal.ofReal (1 / (2 * m)) * ENNReal.ofReal (1 / (2 * m))) •
          ((volume : Measure Momentum).prod (volume : Measure Momentum)) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

private theorem integrable_massShellProd_of_volume {E : Type*} [NormedAddCommGroup E]
    (m : ℝ) (hm : 0 < m) {F : Momentum × Momentum → E}
    (hF : Integrable F ((volume : Measure Momentum).prod (volume : Measure Momentum))) :
    Integrable F ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  refine (hF.smul_measure ?_).mono_measure (massShellMeasure_prod_le_smul_volume m hm)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem peetre_ineq (q u : Momentum) :
    1 + ‖u‖ ≤ (1 + ‖q‖) * (1 + ‖q + u‖) := by
  have htri : ‖u‖ ≤ ‖q + u‖ + ‖q‖ := by
    have heq : ‖u‖ = ‖(q + u) - q‖ := by simp
    rw [heq]
    exact norm_sub_le (q + u) q
  nlinarith [norm_nonneg q, norm_nonneg (q + u)]

private theorem onShellEnergy_le_add (m : ℝ) (hm : 0 < m) (p : Momentum) :
    onShellEnergy m hm p ≤ (m + 1) * (1 + ‖p‖) := by
  have hsq : onShellEnergy m hm p ^ 2 ≤ ((m + 1) * (1 + ‖p‖)) ^ 2 := by
    rw [onShellEnergy_sq]
    nlinarith [norm_nonneg p, hm.le]
  have hpos : 0 ≤ (m + 1) * (1 + ‖p‖) := by positivity
  nlinarith [onShellEnergy_pos m hm p]

private theorem integrable_plusRealIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    Integrable (plusRealIntegrand m hm f x a b)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  apply integrable_massShellProd_of_volume m hm
  obtain ⟨C, hC0, hC⟩ := schwartz_poly_decay m hm f 5
  have hmeas : AEStronglyMeasurable (plusRealIntegrand m hm f x a b)
      ((volume : Measure Momentum).prod (volume : Measure Momentum)) := by
    have hcont_k : ∀ μ : Fin 4, Continuous (fun p : Momentum => waveMomentum4 m hm p μ) := fun μ =>
      continuous_const.mul ((EuclideanSpace.proj μ).continuous.comp (massShellEmbed_continuous m hm))
    have hcont_f : Continuous (massShellRestrictionFn m hm f) :=
      massShellRestrictionFn_continuous m hm f
    have hcont_den : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)) := by
      unfold lorentzInner dotProduct Matrix.mulVec
      refine continuous_finsetSum Finset.univ fun μ _ => ?_
      refine Continuous.mul ?_ ((hcont_k μ).comp continuous_fst |>.add ((hcont_k μ).comp continuous_snd))
      exact continuous_finsetSum Finset.univ fun ν _ =>
        continuous_const.mul ((hcont_k ν).comp continuous_fst |>.add ((hcont_k ν).comp continuous_snd))
    have hne : ∀ pq : Momentum × Momentum,
        lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) ≠ 0 := by
      intro pq
      have hle := momentum_sum_lorentzInner_le m hm pq.1 pq.2
      have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
      linarith
    have hcont_lin : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
      have heq : (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) =
          fun pq => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm pq.1 ν) *
            waveMomentum4 m hm pq.2 μ := rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ fun μ _ =>
        (continuous_finsetSum Finset.univ fun ν _ =>
          continuous_const.mul ((hcont_k ν).comp continuous_fst)).mul
          ((hcont_k μ).comp continuous_snd)
    have hcont_num : Continuous (fun pq : Momentum × Momentum =>
        kernelPlus m hm pq.1 pq.2 a b) := by
      unfold kernelPlus
      exact (continuous_const.mul ((((hcont_k a).comp continuous_fst).mul ((hcont_k b).comp continuous_snd)).add
        (((hcont_k b).comp continuous_fst).mul ((hcont_k a).comp continuous_snd)))).add
        (continuous_const.mul (hcont_lin.neg.add continuous_const))
    have hcont_c : Continuous (fun pq : Momentum × Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) := by
      refine ((Complex.continuous_conj.comp (hcont_f.comp continuous_fst)).mul
        (Complex.continuous_conj.comp (hcont_f.comp continuous_snd))).mul ?_
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun μ _ =>
          continuous_const.mul (((hcont_k μ).comp continuous_fst).add
            ((hcont_k μ).comp continuous_snd)))).mul continuous_const)
    have hcont : Continuous (plusRealIntegrand m hm f x a b) := by
      unfold plusRealIntegrand plusKernelDiv
      exact (Complex.continuous_re.comp hcont_c).mul (hcont_num.div hcont_den hne)
    exact hcont.aestronglyMeasurable
  have hrad' : Integrable (fun p : Momentum => ((1 + ‖p‖) ^ 4)⁻¹) volume :=
    (integrable_radialSingWeight 0 (by omega)).congr
      (Filter.Eventually.of_forall fun p => by simp [radialSingWeight])
  set K := C ^ 2 * (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2))
  refine ((hrad'.mul_prod hrad').const_mul K).mono' hmeas ?_
  filter_upwards with pq
  have hre : |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re| ≤
      ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
    calc |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re|
        ≤ ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            RCLike.norm_conj, RCLike.norm_conj]
  have hden : 4 * (2 * Real.pi * m) ^ 2 ≤
      |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
        (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)| := by
    have hle := momentum_sum_lorentzInner_le m hm pq.1 pq.2
    have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
    rw [abs_of_neg (by linarith)]
    linarith
  have hdiv : |plusKernelDiv m hm pq.1 pq.2 a b| ≤
      (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
        (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by
    unfold plusKernelDiv
    rw [abs_div]
    calc |kernelPlus m hm pq.1 pq.2 a b| /
          |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)|
        ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖pq.1‖) * (1 + ‖pq.2‖)) /
            (4 * (2 * Real.pi * m) ^ 2) :=
          div_le_div₀ (by positivity) (kernelPlus_abs_le m hm pq.1 pq.2 a b)
            (by positivity) hden
      _ = (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
            (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by ring
  have hf1 : (1 + ‖pq.1‖) * ‖massShellRestrictionFn m hm f pq.1‖ ≤ C * ((1 + ‖pq.1‖) ^ 4)⁻¹ := by
    have hp1 : 0 < (1 + ‖pq.1‖) ^ 4 := by positivity
    rw [le_mul_inv_iff₀ hp1]
    have h5 := hC pq.1
    linarith [show (1 + ‖pq.1‖) * ‖massShellRestrictionFn m hm f pq.1‖ * (1 + ‖pq.1‖) ^ 4 =
      (1 + ‖pq.1‖) ^ 5 * ‖massShellRestrictionFn m hm f pq.1‖ by ring]
  have hf2 : (1 + ‖pq.2‖) * ‖massShellRestrictionFn m hm f pq.2‖ ≤ C * ((1 + ‖pq.2‖) ^ 4)⁻¹ := by
    have hp2 : 0 < (1 + ‖pq.2‖) ^ 4 := by positivity
    rw [le_mul_inv_iff₀ hp2]
    have h5 := hC pq.2
    linarith [show (1 + ‖pq.2‖) * ‖massShellRestrictionFn m hm f pq.2‖ * (1 + ‖pq.2‖) ^ 4 =
      (1 + ‖pq.2‖) ^ 5 * ‖massShellRestrictionFn m hm f pq.2‖ by ring]
  rw [Real.norm_eq_abs]
  unfold plusRealIntegrand
  rw [abs_mul]
  calc |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re| *
        |plusKernelDiv m hm pq.1 pq.2 a b|
      ≤ (‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖) *
        ((24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
          (1 + ‖pq.1‖) * (1 + ‖pq.2‖)) :=
        mul_le_mul hre hdiv (abs_nonneg _) (by positivity)
    _ = (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
          (((1 + ‖pq.1‖) * ‖massShellRestrictionFn m hm f pq.1‖) *
           ((1 + ‖pq.2‖) * ‖massShellRestrictionFn m hm f pq.2‖)) := by ring
    _ ≤ (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
          ((C * ((1 + ‖pq.1‖) ^ 4)⁻¹) * (C * ((1 + ‖pq.2‖) ^ 4)⁻¹)) := by gcongr
    _ = K * (((1 + ‖pq.1‖) ^ 4)⁻¹ * ((1 + ‖pq.2‖) ^ 4)⁻¹) := by simp only [K]; ring

private def shiftShearEquiv : (Momentum × Momentum) ≃L[ℝ] (Momentum × Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun uq => (uq.2 + uq.1, uq.2)
      invFun := fun pq => (pq.1 - pq.2, pq.2)
      left_inv := fun uq => by ext <;> simp
      right_inv := fun pq => by ext <;> simp
      map_add' := fun a b => by ext <;> simp [add_left_comm, add_comm]
      map_smul' := fun r a => by ext <;> simp [smul_add] }

private theorem measurePreserving_shiftShear :
    MeasurePreserving shiftShearEquiv
      ((volume : Measure Momentum).prod (volume : Measure Momentum))
      ((volume : Measure Momentum).prod (volume : Measure Momentum)) := by
  refine ⟨shiftShearEquiv.continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply shiftShearEquiv.continuous.measurable hs,
    Measure.prod_apply_symm (shiftShearEquiv.continuous.measurable hs),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun q => ?_
  have hpre : (fun u : Momentum => (u, q)) ⁻¹' (shiftShearEquiv ⁻¹' s) =
      (fun u : Momentum => q + u) ⁻¹' ((fun p : Momentum => (p, q)) ⁻¹' s) := rfl
  rw [hpre]
  exact measure_preimage_add volume q ((fun p : Momentum => (p, q)) ⁻¹' s)

private theorem integrable_minusRealIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    Integrable (minusRealIntegrand m hm f x a b)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  apply integrable_massShellProd_of_volume m hm
  rw [← measurePreserving_shiftShear.integrable_comp_emb
    shiftShearEquiv.toHomeomorph.measurableEmbedding]
  obtain ⟨C1, hC10, hC1⟩ := schwartz_poly_decay m hm f 6
  obtain ⟨C2, hC20, hC2⟩ := schwartz_poly_decay m hm f 12
  have hmeas_orig : Measurable (minusRealIntegrand m hm f x a b) := by
    have hcont_k : ∀ μ : Fin 4, Continuous (fun p : Momentum => waveMomentum4 m hm p μ) := fun μ =>
      continuous_const.mul ((EuclideanSpace.proj μ).continuous.comp (massShellEmbed_continuous m hm))
    have hcont_f : Continuous (massShellRestrictionFn m hm f) :=
      massShellRestrictionFn_continuous m hm f
    have hcont_lin : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
      have heq : (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) =
          fun pq => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm pq.1 ν) *
            waveMomentum4 m hm pq.2 μ := rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ fun μ _ =>
        (continuous_finsetSum Finset.univ fun ν _ =>
          continuous_const.mul ((hcont_k ν).comp continuous_fst)).mul
          ((hcont_k μ).comp continuous_snd)
    have hcont_num : Continuous (fun pq : Momentum × Momentum => kernelMinus m hm pq.1 pq.2 a b) := by
      unfold kernelMinus
      exact (continuous_const.mul ((((hcont_k a).comp continuous_fst).mul ((hcont_k b).comp continuous_snd)).add
        (((hcont_k b).comp continuous_fst).mul ((hcont_k a).comp continuous_snd)))).sub
        (continuous_const.mul (hcont_lin.add continuous_const))
    have hcont_den : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) := by
      have heq : (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) =
          fun pq => ∑ μ : Fin 4,
            (∑ ν : Fin 4, minkowskiMetric μ ν * (waveMomentum4 m hm pq.1 ν - waveMomentum4 m hm pq.2 ν)) *
              (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) := rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ fun μ _ =>
        (continuous_finsetSum Finset.univ fun ν _ =>
          continuous_const.mul (((hcont_k ν).comp continuous_fst).sub ((hcont_k ν).comp continuous_snd))).mul
          (((hcont_k μ).comp continuous_fst).sub ((hcont_k μ).comp continuous_snd))
    have hcont_c : Continuous (fun pq : Momentum × Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)) := by
      refine ((Complex.continuous_conj.comp (hcont_f.comp continuous_fst)).mul
        (hcont_f.comp continuous_snd)).mul ?_
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun μ _ =>
          continuous_const.mul (((hcont_k μ).comp continuous_fst).sub
            ((hcont_k μ).comp continuous_snd)))).mul continuous_const)
    unfold minusRealIntegrand minusKernelDiv
    exact (Complex.continuous_re.comp hcont_c).measurable.mul
      (hcont_num.measurable.div hcont_den.measurable)
  have hmeas : AEStronglyMeasurable (minusRealIntegrand m hm f x a b ∘ shiftShearEquiv)
      ((volume : Measure Momentum).prod (volume : Measure Momentum)) :=
    (hmeas_orig.comp shiftShearEquiv.continuous.measurable).aestronglyMeasurable
  have hrad_u : Integrable (radialSingWeight 2) volume :=
    integrable_radialSingWeight 2 (le_refl 2)
  have hrad_q : Integrable (radialSingWeight 0) volume :=
    integrable_radialSingWeight 0 (by omega)
  set K := C1 * C2 * (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2)
  refine ((hrad_u.mul_prod hrad_q).const_mul K).mono' hmeas ?_
  have hae_u : ∀ᵐ uq : Momentum × Momentum ∂((volume : Measure Momentum).prod (volume : Measure Momentum)),
      uq.1 ≠ 0 := by
    have hnull : (volume : Measure Momentum) {0} = 0 := measure_singleton 0
    have hprod_null : ((volume : Measure Momentum).prod (volume : Measure Momentum))
        ({0} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hnull, zero_mul]
    rw [ae_iff]
    refine measure_mono_null (fun uq huq => ?_) hprod_null
    exact ⟨by simpa using huq, Set.mem_univ _⟩
  filter_upwards [hae_u] with uq hu
  rcases uq with ⟨u, q⟩
  change ‖minusRealIntegrand m hm f x a b (q + u, q)‖ ≤
    K * (radialSingWeight 2 u * radialSingWeight 0 q)
  simp only [radialSingWeight, pow_zero, inv_one, mul_one]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hdiff_norm : ‖(q + u) - q‖ = ‖u‖ := by simp
  have hD_ge := momentum_diff_lorentzInner_ge m hm (q + u) q
  rw [hdiff_norm] at hD_ge
  have hω_pos : 0 < onShellEnergy m hm (q + u) * onShellEnergy m hm q :=
    mul_pos (onShellEnergy_pos m hm _) (onShellEnergy_pos m hm _)
  have hD_pos : 0 < lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
      (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q) := by
    have hpos : 0 < (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 := by positivity
    nlinarith
  have hre : |((starRingEnd ℂ) (massShellRestrictionFn m hm f (q + u)) *
      massShellRestrictionFn m hm f q *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (waveMomentum4 m hm (q + u) μ - waveMomentum4 m hm q μ) : ℝ) * Complex.I)).re| ≤
      ‖massShellRestrictionFn m hm f (q + u)‖ * ‖massShellRestrictionFn m hm f q‖ := by
    calc |((starRingEnd ℂ) (massShellRestrictionFn m hm f (q + u)) *
            massShellRestrictionFn m hm f q *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm (q + u) μ - waveMomentum4 m hm q μ) : ℝ) * Complex.I)).re|
        ≤ ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f (q + u)) *
            massShellRestrictionFn m hm f q *
            Complex.exp ((∑ μ : Fin 4,
              x μ * (waveMomentum4 m hm (q + u) μ - waveMomentum4 m hm q μ) : ℝ) * Complex.I)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖massShellRestrictionFn m hm f (q + u)‖ * ‖massShellRestrictionFn m hm f q‖ := by
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_conj]
  have hD_inv : (lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
      (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q))⁻¹ ≤
      (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹ := by
    have hω_le : onShellEnergy m hm (q + u) * onShellEnergy m hm q ≤
        (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) := by
      calc onShellEnergy m hm (q + u) * onShellEnergy m hm q
          ≤ ((m + 1) * (1 + ‖q + u‖)) * ((m + 1) * (1 + ‖q‖)) :=
            mul_le_mul (onShellEnergy_le_add m hm _) (onShellEnergy_le_add m hm _)
              (onShellEnergy_pos m hm _).le (by positivity)
        _ = (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) := by ring
    have h1 : (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 ≤
        (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) *
          lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
            (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q) :=
      hD_ge.trans (mul_le_mul_of_nonneg_right hω_le hD_pos.le)
    rw [inv_eq_one_div, div_le_iff₀ hD_pos]
    have h2 : 0 < (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 := by positivity
    calc (1 : ℝ) = ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2) * ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2)⁻¹ := by
          field_simp
      _ ≤ ((m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) *
            lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
              (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)) *
            ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2)⁻¹ := by gcongr
      _ = (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹ *
            lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
              (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q) := by
          field_simp
  have hdiv : |minusKernelDiv m hm (q + u) q a b| ≤
      (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
        (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹ := by
    unfold minusKernelDiv
    rw [abs_div, abs_of_pos hD_pos, div_eq_mul_inv]
    calc |kernelMinus m hm (q + u) q a b| *
          (lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
            (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q))⁻¹
        ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖)) *
          ((m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹) :=
          mul_le_mul (kernelMinus_abs_le m hm (q + u) q a b) hD_inv (by positivity) (by positivity)
      _ = (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
          (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹ := by ring
  have hpeetre4 : (1 + ‖u‖) ^ 4 ≤ (1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4 := by
    calc (1 + ‖u‖) ^ 4 ≤ ((1 + ‖q‖) * (1 + ‖q + u‖)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (peetre_ineq q u) 4
      _ = (1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4 := mul_pow _ _ 4
  have hf_qu : (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ ≤
      C1 * (1 + ‖q‖) ^ 4 * ((1 + ‖u‖) ^ 4)⁻¹ := by
    have hu4 : 0 < (1 + ‖u‖) ^ 4 := by positivity
    rw [le_mul_inv_iff₀ hu4]
    calc (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ * (1 + ‖u‖) ^ 4
        ≤ (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ *
            ((1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4) := by gcongr
      _ = (1 + ‖q‖) ^ 4 * ((1 + ‖q + u‖) ^ 6 * ‖massShellRestrictionFn m hm f (q + u)‖) := by ring
      _ ≤ (1 + ‖q‖) ^ 4 * C1 := by gcongr; exact hC1 (q + u)
      _ = C1 * (1 + ‖q‖) ^ 4 := by ring
  have hf_q : (1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖ ≤ C2 * ((1 + ‖q‖) ^ 4)⁻¹ := by
    have hq4 : 0 < (1 + ‖q‖) ^ 4 := by positivity
    rw [le_mul_inv_iff₀ hq4]
    have h12 := hC2 q
    have h10 : (1 + ‖q‖) ^ 10 ≤ (1 + ‖q‖) ^ 12 := by
      have hge : 1 ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
      exact pow_le_pow_right₀ hge (by omega)
    calc (1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖ * (1 + ‖q‖) ^ 4
        = (1 + ‖q‖) ^ 10 * ‖massShellRestrictionFn m hm f q‖ := by ring
      _ ≤ (1 + ‖q‖) ^ 12 * ‖massShellRestrictionFn m hm f q‖ := by gcongr
      _ ≤ C2 := h12
  rw [Real.norm_eq_abs]
  unfold minusRealIntegrand
  rw [abs_mul]
  calc |((starRingEnd ℂ) (massShellRestrictionFn m hm f (q + u)) *
          massShellRestrictionFn m hm f q *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (waveMomentum4 m hm (q + u) μ - waveMomentum4 m hm q μ) : ℝ) * Complex.I)).re| *
        |minusKernelDiv m hm (q + u) q a b|
      ≤ (‖massShellRestrictionFn m hm f (q + u)‖ * ‖massShellRestrictionFn m hm f q‖) *
        ((24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
          (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹) :=
        mul_le_mul hre hdiv (abs_nonneg _) (by positivity)
    _ = (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * (‖u‖ ^ 2)⁻¹ *
          ((1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖) *
          ((1 + ‖q‖) ^ 2 * ‖massShellRestrictionFn m hm f q‖) := by ring
    _ ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * (‖u‖ ^ 2)⁻¹ *
          (C1 * (1 + ‖q‖) ^ 4 * ((1 + ‖u‖) ^ 4)⁻¹) *
          ((1 + ‖q‖) ^ 2 * ‖massShellRestrictionFn m hm f q‖) := by gcongr
    _ = (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * C1 *
          (((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ 2)⁻¹) *
          ((1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖) := by ring
    _ ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * C1 *
          (((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ 2)⁻¹) *
          (C2 * ((1 + ‖q‖) ^ 4)⁻¹) := by gcongr
    _ = K * ((((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ 2)⁻¹) * ((1 + ‖q‖) ^ 4)⁻¹) := by simp only [K]; ring

private theorem traceReversedMinus_apply (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    traceReversedMinus m hm G f x a b =
      16 * G * ∫ pq : Momentum × Momentum, minusRealIntegrand m hm f x a b pq
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := rfl

private theorem traceReversedPlus_apply (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    traceReversedPlus m hm G f x a b =
      16 * G * ∫ pq : Momentum × Momentum, plusRealIntegrand m hm f x a b pq
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := rfl

private theorem minusRealIntegrand_shellMap_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (g : PoincareCover) (x : Fin 4 → ℝ) (a b : Fin 4) (p q : Momentum) :
    let Λ := sl2c_to_lorentz g.2
    let ΛT := MassShellLorentz.transposeLorentz Λ
    ∑ r : Fin 4, ∑ s : Fin 4,
        Λ.valᵀ a r * minusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s (p, q) * Λ.val s b =
      minusRealIntegrand m hm (poincareActTestFn g⁻¹ f) x a b
        (MassShellLorentz.shellMap m ΛT p, MassShellLorentz.shellMap m ΛT q) := by
  intro Λ ΛT
  have hkernel_sum : ∑ r : Fin 4, ∑ s : Fin 4,
      Λ.valᵀ a r * kernelMinus m hm p q r s * Λ.val s b =
      (Λ.valᵀ * Matrix.of (kernelMinus m hm p q) * Λ.val) a b :=
    (mat_conj_apply Λ.valᵀ (Matrix.of (kernelMinus m hm p q)) Λ.val a b).symm
  have hlhs : ∑ r : Fin 4, ∑ s : Fin 4,
      Λ.valᵀ a r * minusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s (p, q) * Λ.val s b =
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f p) * massShellRestrictionFn m hm f q *
        Complex.exp ((∑ μi : Fin 4,
          (lorentzAction Λ x + g.1) μi * (waveMomentum4 m hm p μi - waveMomentum4 m hm q μi) : ℝ) *
            Complex.I)).re *
      ((Λ.valᵀ * Matrix.of (kernelMinus m hm p q) * Λ.val) a b /
        lorentzInner (waveMomentum4 m hm p - waveMomentum4 m hm q)
          (waveMomentum4 m hm p - waveMomentum4 m hm q)) := by
    unfold minusRealIntegrand minusKernelDiv
    rw [← hkernel_sum]
    simp only [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hlhs]
  unfold minusRealIntegrand minusKernelDiv
  rw [massShellRestrictionFn_poincareInv_shellMap m hm g f p,
    massShellRestrictionFn_poincareInv_shellMap m hm g f q,
    kernelMinus_shellMap m hm Λ p q a b,
    waveMomentum4_shellMap m hm Λ p, waveMomentum4_shellMap m hm Λ q]
  have hsub_mv : Λ.valᵀ *ᵥ waveMomentum4 m hm p - Λ.valᵀ *ᵥ waveMomentum4 m hm q =
      Λ.valᵀ *ᵥ (waveMomentum4 m hm p - waveMomentum4 m hm q) :=
    (Matrix.mulVec_sub Λ.valᵀ _ _).symm
  rw [hsub_mv, lorentzInner_transpose_lorentz Λ]
  refine congrArg (· * _) (congrArg Complex.re ?_)
  have hexp_conj : (starRingEnd ℂ)
      (Complex.exp (((-(∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm p μi) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm p μi : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  have hdot : ∑ μi : Fin 4, x μi * ((Λ.valᵀ *ᵥ (waveMomentum4 m hm p - waveMomentum4 m hm q)) μi) =
      ∑ μi : Fin 4, (lorentzAction Λ x) μi * (waveMomentum4 m hm p μi - waveMomentum4 m hm q μi) :=
    dotProduct_mulVec_transpose Λ.val x (waveMomentum4 m hm p - waveMomentum4 m hm q)
  rw [map_mul, hexp_conj]
  have hsum_eq :
      (∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm p μi) +
      (-(∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm q μi)) +
      (∑ μi : Fin 4, (lorentzAction Λ x) μi * (waveMomentum4 m hm p μi - waveMomentum4 m hm q μi)) =
      ∑ μi : Fin 4, (lorentzAction Λ x + g.1) μi * (waveMomentum4 m hm p μi - waveMomentum4 m hm q μi) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μi _ => ?_
    simp only [Pi.add_apply]
    ring
  have hphase_eq :
      Complex.exp (((∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm p μi : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm q μi) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((∑ μi : Fin 4, x μi *
        ((Λ.valᵀ *ᵥ waveMomentum4 m hm p) μi - (Λ.valᵀ *ᵥ waveMomentum4 m hm q) μi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((∑ μi : Fin 4, (lorentzAction Λ x + g.1) μi *
        (waveMomentum4 m hm p μi - waveMomentum4 m hm q μi) : ℝ) : ℂ) * Complex.I) := by
    have hdot' : ∑ μi : Fin 4, x μi *
        ((Λ.valᵀ *ᵥ waveMomentum4 m hm p) μi - (Λ.valᵀ *ᵥ waveMomentum4 m hm q) μi) =
        ∑ μi : Fin 4, (lorentzAction Λ x) μi * (waveMomentum4 m hm p μi - waveMomentum4 m hm q μi) := by
      rw [← hdot]
      refine Finset.sum_congr rfl fun μi _ => ?_
      rw [← hsub_mv]
      rfl
    rw [hdot', ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg Complex.exp ?_
    rw [← hsum_eq]
    push_cast
    ring
  rw [← hphase_eq]
  ring

private theorem traceReversedMinus_poincare_covariant (m : ℝ) (hm : 0 < m)
    (G : ℝ) (f : SchwartzSpace4) (g : PoincareCover) (x : Fin 4 → ℝ) :
    (sl2c_to_lorentz g.2).valᵀ *
        traceReversedMinus m hm G f (lorentzAction (sl2c_to_lorentz g.2) x + g.1) *
        (sl2c_to_lorentz g.2).val =
      traceReversedMinus m hm G (poincareActTestFn g⁻¹ f) x := by
  let Λ := sl2c_to_lorentz g.2
  let ΛT := MassShellLorentz.transposeLorentz Λ
  have hmp : MeasurePreserving (Prod.map (MassShellLorentz.shellMap m ΛT)
      (MassShellLorentz.shellMap m ΛT))
      ((massShellMeasure m hm).prod (massShellMeasure m hm))
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
    rw [massShellMeasure_eq_lorentz m hm]
    exact (MassShellLorentz.measurePreserving_shellMap m hm ΛT).prod
      (MassShellLorentz.measurePreserving_shellMap m hm ΛT)
  have hemb : MeasurableEmbedding (Prod.map (MassShellLorentz.shellMap m ΛT)
      (MassShellLorentz.shellMap m ΛT)) :=
    ((MassShellLorentz.shellHomeomorph m hm ΛT).prodCongr
      (MassShellLorentz.shellHomeomorph m hm ΛT)).measurableEmbedding
  ext a b
  rw [mat_conj_apply, traceReversedMinus_apply]
  have hmat : ∑ r : Fin 4, ∑ s : Fin 4,
      Λ.valᵀ a r * traceReversedMinus m hm G f (lorentzAction Λ x + g.1) r s * Λ.val s b =
      16 * G * ∑ r : Fin 4, ∑ s : Fin 4,
        Λ.valᵀ a r * (∫ pq, minusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) * Λ.val s b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [traceReversedMinus_apply]
    ring
  rw [hmat]
  congr 1
  have h1 : ∀ r : Fin 4,
      ∑ s : Fin 4, Λ.valᵀ a r *
        (∫ pq, minusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) * Λ.val s b =
      ∫ pq, ∑ s : Fin 4, Λ.valᵀ a r *
        minusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq * Λ.val s b
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := fun r => by
    have hpull (s : Fin 4) :
        Λ.valᵀ a r * (∫ pq, minusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) * Λ.val s b =
        ∫ pq, Λ.valᵀ a r * minusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq * Λ.val s b
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
      rw [← integral_const_mul, ← integral_mul_const]
    simp_rw [hpull]
    exact (integral_finsetSum Finset.univ fun s _ =>
      ((integrable_minusRealIntegrand m hm f _ r s).const_mul _).mul_const _).symm
  simp_rw [h1]
  rw [← integral_finsetSum Finset.univ fun r _ =>
    integrable_finsetSum Finset.univ fun s _ =>
      ((integrable_minusRealIntegrand m hm f _ r s).const_mul _).mul_const _]
  rw [← hmp.integral_comp hemb (minusRealIntegrand m hm (poincareActTestFn g⁻¹ f) x a b)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  rcases pq with ⟨p, q⟩
  exact minusRealIntegrand_shellMap_eq m hm f g x a b p q

private theorem plusRealIntegrand_shellMap_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (g : PoincareCover) (x : Fin 4 → ℝ) (a b : Fin 4) (p q : Momentum) :
    let Λ := sl2c_to_lorentz g.2
    let ΛT := MassShellLorentz.transposeLorentz Λ
    ∑ r : Fin 4, ∑ s : Fin 4,
        Λ.valᵀ a r * plusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s (p, q) * Λ.val s b =
      plusRealIntegrand m hm (poincareActTestFn g⁻¹ f) x a b
        (MassShellLorentz.shellMap m ΛT p, MassShellLorentz.shellMap m ΛT q) := by
  intro Λ ΛT
  have hkernel_sum : ∑ r : Fin 4, ∑ s : Fin 4,
      Λ.valᵀ a r * kernelPlus m hm p q r s * Λ.val s b =
      (Λ.valᵀ * Matrix.of (kernelPlus m hm p q) * Λ.val) a b :=
    (mat_conj_apply Λ.valᵀ (Matrix.of (kernelPlus m hm p q)) Λ.val a b).symm
  have hlhs : ∑ r : Fin 4, ∑ s : Fin 4,
      Λ.valᵀ a r * plusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s (p, q) * Λ.val s b =
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f q) *
        Complex.exp ((∑ μi : Fin 4,
          (lorentzAction Λ x + g.1) μi * (waveMomentum4 m hm p μi + waveMomentum4 m hm q μi) : ℝ) *
            Complex.I)).re *
      ((Λ.valᵀ * Matrix.of (kernelPlus m hm p q) * Λ.val) a b /
        lorentzInner (waveMomentum4 m hm p + waveMomentum4 m hm q)
          (waveMomentum4 m hm p + waveMomentum4 m hm q)) := by
    unfold plusRealIntegrand plusKernelDiv
    rw [← hkernel_sum]
    simp only [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hlhs]
  unfold plusRealIntegrand plusKernelDiv
  rw [massShellRestrictionFn_poincareInv_shellMap m hm g f p,
    massShellRestrictionFn_poincareInv_shellMap m hm g f q,
    kernelPlus_shellMap m hm Λ p q a b,
    waveMomentum4_shellMap m hm Λ p, waveMomentum4_shellMap m hm Λ q]
  have hadd_mv : Λ.valᵀ *ᵥ waveMomentum4 m hm p + Λ.valᵀ *ᵥ waveMomentum4 m hm q =
      Λ.valᵀ *ᵥ (waveMomentum4 m hm p + waveMomentum4 m hm q) :=
    (Matrix.mulVec_add Λ.valᵀ _ _).symm
  rw [hadd_mv, lorentzInner_transpose_lorentz Λ]
  refine congrArg (· * _) (congrArg Complex.re ?_)
  have hexp_conj (r : Momentum) : (starRingEnd ℂ)
      (Complex.exp (((-(∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm r μi) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm r μi : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  have hdot : ∑ μi : Fin 4, x μi * ((Λ.valᵀ *ᵥ (waveMomentum4 m hm p + waveMomentum4 m hm q)) μi) =
      ∑ μi : Fin 4, (lorentzAction Λ x) μi * (waveMomentum4 m hm p μi + waveMomentum4 m hm q μi) :=
    dotProduct_mulVec_transpose Λ.val x (waveMomentum4 m hm p + waveMomentum4 m hm q)
  rw [map_mul, map_mul, hexp_conj p, hexp_conj q]
  have hsum_eq :
      (∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm p μi) +
      (∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm q μi) +
      (∑ μi : Fin 4, (lorentzAction Λ x) μi * (waveMomentum4 m hm p μi + waveMomentum4 m hm q μi)) =
      ∑ μi : Fin 4, (lorentzAction Λ x + g.1) μi * (waveMomentum4 m hm p μi + waveMomentum4 m hm q μi) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μi _ => ?_
    simp only [Pi.add_apply]
    ring
  have hphase_eq :
      Complex.exp (((∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm p μi : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((∑ μi : Fin 4, g.1 μi * waveMomentum4 m hm q μi : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((∑ μi : Fin 4, x μi *
        ((Λ.valᵀ *ᵥ waveMomentum4 m hm p) μi + (Λ.valᵀ *ᵥ waveMomentum4 m hm q) μi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((∑ μi : Fin 4, (lorentzAction Λ x + g.1) μi *
        (waveMomentum4 m hm p μi + waveMomentum4 m hm q μi) : ℝ) : ℂ) * Complex.I) := by
    have hdot' : ∑ μi : Fin 4, x μi *
        ((Λ.valᵀ *ᵥ waveMomentum4 m hm p) μi + (Λ.valᵀ *ᵥ waveMomentum4 m hm q) μi) =
        ∑ μi : Fin 4, (lorentzAction Λ x) μi * (waveMomentum4 m hm p μi + waveMomentum4 m hm q μi) := by
      rw [← hdot]
      refine Finset.sum_congr rfl fun μi _ => ?_
      rw [← hadd_mv]
      rfl
    rw [hdot', ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg Complex.exp ?_
    rw [← hsum_eq]
    push_cast
    ring
  rw [← hphase_eq]
  ring

private theorem traceReversedPlus_poincare_covariant (m : ℝ) (hm : 0 < m)
    (G : ℝ) (f : SchwartzSpace4) (g : PoincareCover) (x : Fin 4 → ℝ) :
    (sl2c_to_lorentz g.2).valᵀ *
        traceReversedPlus m hm G f (lorentzAction (sl2c_to_lorentz g.2) x + g.1) *
        (sl2c_to_lorentz g.2).val =
      traceReversedPlus m hm G (poincareActTestFn g⁻¹ f) x := by
  let Λ := sl2c_to_lorentz g.2
  let ΛT := MassShellLorentz.transposeLorentz Λ
  have hmp : MeasurePreserving (Prod.map (MassShellLorentz.shellMap m ΛT)
      (MassShellLorentz.shellMap m ΛT))
      ((massShellMeasure m hm).prod (massShellMeasure m hm))
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
    rw [massShellMeasure_eq_lorentz m hm]
    exact (MassShellLorentz.measurePreserving_shellMap m hm ΛT).prod
      (MassShellLorentz.measurePreserving_shellMap m hm ΛT)
  have hemb : MeasurableEmbedding (Prod.map (MassShellLorentz.shellMap m ΛT)
      (MassShellLorentz.shellMap m ΛT)) :=
    ((MassShellLorentz.shellHomeomorph m hm ΛT).prodCongr
      (MassShellLorentz.shellHomeomorph m hm ΛT)).measurableEmbedding
  ext a b
  rw [mat_conj_apply, traceReversedPlus_apply]
  have hmat : ∑ r : Fin 4, ∑ s : Fin 4,
      Λ.valᵀ a r * traceReversedPlus m hm G f (lorentzAction Λ x + g.1) r s * Λ.val s b =
      16 * G * ∑ r : Fin 4, ∑ s : Fin 4,
        Λ.valᵀ a r * (∫ pq, plusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) * Λ.val s b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [traceReversedPlus_apply]
    ring
  rw [hmat]
  congr 1
  have h1 : ∀ r : Fin 4,
      ∑ s : Fin 4, Λ.valᵀ a r *
        (∫ pq, plusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) * Λ.val s b =
      ∫ pq, ∑ s : Fin 4, Λ.valᵀ a r *
        plusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq * Λ.val s b
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := fun r => by
    have hpull (s : Fin 4) :
        Λ.valᵀ a r * (∫ pq, plusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) * Λ.val s b =
        ∫ pq, Λ.valᵀ a r * plusRealIntegrand m hm f (lorentzAction Λ x + g.1) r s pq * Λ.val s b
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
      rw [← integral_const_mul, ← integral_mul_const]
    simp_rw [hpull]
    exact (integral_finsetSum Finset.univ fun s _ =>
      ((integrable_plusRealIntegrand m hm f _ r s).const_mul _).mul_const _).symm
  simp_rw [h1]
  rw [← integral_finsetSum Finset.univ fun r _ =>
    integrable_finsetSum Finset.univ fun s _ =>
      ((integrable_plusRealIntegrand m hm f _ r s).const_mul _).mul_const _]
  rw [← hmp.integral_comp hemb (plusRealIntegrand m hm (poincareActTestFn g⁻¹ f) x a b)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  rcases pq with ⟨p, q⟩
  exact plusRealIntegrand_shellMap_eq m hm f g x a b p q

private theorem pd_comp_affine {F : (Fin 4 → ℝ) → ℝ} (M : Matrix (Fin 4) (Fin 4) ℝ)
    (v x : Fin 4 → ℝ) (hF : DifferentiableAt ℝ F (M *ᵥ x + v)) (c : Fin 4) :
    pd c (fun z => F (M *ᵥ z + v)) x = ∑ α : Fin 4, M α c * pd α F (M *ᵥ x + v) := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := M.mulVecLin.toContinuousLinearMap
  have hL : HasFDerivAt (fun z : Fin 4 → ℝ => M *ᵥ z + v) L x :=
    L.hasFDerivAt.add_const v
  have hcomp : HasFDerivAt (fun z => F (M *ᵥ z + v)) ((fderiv ℝ F (M *ᵥ x + v)).comp L) x :=
    hF.hasFDerivAt.comp x hL
  have hvec : L (Pi.single c 1) = ∑ α : Fin 4, M α c • (Pi.single α (1 : ℝ) : Fin 4 → ℝ) := by
    ext i
    change (M *ᵥ (Pi.single c 1 : Fin 4 → ℝ)) i = _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro α _ hα; simp [hα.symm]
    · simp
  unfold pd
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hvec, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul]

private theorem pd_pd_comp_affine {F : (Fin 4 → ℝ) → ℝ} (M : Matrix (Fin 4) (Fin 4) ℝ)
    (v x : Fin 4 → ℝ) (hF : ContDiffOn ℝ ∞ F Set.univ) (c d : Fin 4) :
    pd c (pd d (fun z => F (M *ᵥ z + v))) x =
      ∑ α : Fin 4, ∑ β : Fin 4, M α c * M β d * pd α (pd β F) (M *ᵥ x + v) := by
  have h1 : ∀ z, pd d (fun w => F (M *ᵥ w + v)) z =
      ∑ β : Fin 4, M β d * pd β F (M *ᵥ z + v) := fun z =>
    pd_comp_affine M v z (differentiableAt_of_smoothOn isOpen_univ hF (Set.mem_univ _)) d
  have hdiff : ∀ β : Fin 4, DifferentiableAt ℝ (fun z => pd β F (M *ᵥ z + v)) x := fun β =>
    (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hF β) (Set.mem_univ _)).comp x
      ((M.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const v).differentiableAt)
  rw [pd_congr isOpen_univ (fun z _ => h1 z) (Set.mem_univ x) c,
    pd_sum Finset.univ fun β _ => (hdiff β).const_mul (M β d)]
  have hterm : ∀ β : Fin 4, pd c (fun z => M β d * pd β F (M *ᵥ z + v)) x =
      ∑ α : Fin 4, M α c * M β d * pd α (pd β F) (M *ᵥ x + v) := by
    intro β
    rw [pd_const_mul (M β d) (hdiff β) c,
      pd_comp_affine M v x
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hF β) (Set.mem_univ _)) c,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]

private theorem norm_stdEdgeParam_zero (y : Fin 2 → ℝ) :
    ‖stdEdgeParam 0 y‖ = ‖y‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro i
    fin_cases i
    · simp [stdEdgeParam]
    · simp [stdEdgeParam]
    · simpa [stdEdgeParam] using norm_le_pi_norm y 0
    · simpa [stdEdgeParam] using norm_le_pi_norm y 1
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    fin_cases i
    · simpa [stdEdgeParam] using norm_le_pi_norm (stdEdgeParam 0 y) 2
    · simpa [stdEdgeParam] using norm_le_pi_norm (stdEdgeParam 0 y) 3

private theorem classicalWaveFourier_poincare_covariant (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (g : PoincareCover) (x : MinkowskiSpace) :
    classicalWaveFourier m hm (poincareActTestFn g⁻¹ f) x =
      classicalWaveFourier m hm f (lorentzAction (sl2c_to_lorentz g.2) x + g.1) := by
  let Λ := sl2c_to_lorentz g.2
  let ΛT := MassShellLorentz.transposeLorentz Λ
  have hmp := MassShellLorentz.measurePreserving_shellMap m hm ΛT
  have hemb := (MassShellLorentz.shellHomeomorph m hm ΛT).measurableEmbedding
  unfold classicalWaveFourier
  rw [massShellMeasure_eq_lorentz m hm, ← hmp.integral_comp hemb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [massShellRestrictionFn_poincareInv_shellMap m hm g f p, map_mul]
  have hexp_conj : (starRingEnd ℂ)
      (Complex.exp (((-(∑ μ : Fin 4, g.1 μ * waveMomentum4 m hm p μ) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((∑ μ : Fin 4, g.1 μ * waveMomentum4 m hm p μ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hinner1 : 2 * Real.pi * inner ℝ (WithLp.toLp 2 x)
      (massShellEmbed m hm (MassShellLorentz.shellMap m ΛT p)) =
      ∑ μ : Fin 4, (lorentzAction Λ x) μ * waveMomentum4 m hm p μ := by
    rw [massShellEmbed_shellMap m hm Λ p, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hdot : ∑ μ : Fin 4, (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) μ * x μ =
        dotProduct x (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) := by
      unfold dotProduct
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
    rw [hdot, dotProduct_mulVec_transpose Λ.val x (WithLp.ofLp (massShellEmbed m hm p))]
    unfold lorentzAction waveMomentum4 dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hinner2 : 2 * Real.pi * inner ℝ (WithLp.toLp 2 (lorentzAction Λ x + g.1))
      (massShellEmbed m hm p) =
      ∑ μ : Fin 4, (lorentzAction Λ x + g.1) μ * waveMomentum4 m hm p μ := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    unfold waveMomentum4
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [hexp_conj, hinner1, hinner2, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hsum : (∑ μ : Fin 4, (lorentzAction Λ x) μ * waveMomentum4 m hm p μ) +
      (∑ μ : Fin 4, g.1 μ * waveMomentum4 m hm p μ) =
      ∑ μ : Fin 4, (lorentzAction Λ x + g.1) μ * waveMomentum4 m hm p μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [← hsum]
  push_cast
  ring

private theorem classicalWave_poincare_covariant (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (g : PoincareCover) (x : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn g⁻¹ f) x =
      classicalWave m hm f (lorentzAction (sl2c_to_lorentz g.2) x + g.1) := by
  unfold classicalWave
  rw [classicalWaveFourier_poincare_covariant m hm f g x]

private def classicalWaveFourierDeriv (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (c : Fin 4) (x : MinkowskiSpace) : ℂ :=
  ∫ p : Momentum,
    ((waveMomentum4 m hm p c : ℝ) : ℂ) * Complex.I *
      Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) *
        Complex.I) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f p)
    ∂(massShellMeasure m hm)

private theorem hasFDerivAt_phase_mul {α : Type*} (K : α → Fin 4 → ℝ) (g : α → ℂ)
    (a : α) (x : Fin 4 → ℝ) :
    HasFDerivAt
      (fun z : Fin 4 → ℝ =>
        Complex.exp ((∑ μ : Fin 4, z μ * K a μ : ℝ) * Complex.I) * g a)
      ((Complex.exp ((∑ μ : Fin 4, x μ * K a μ : ℝ) * Complex.I) * g a * Complex.I) •
        (Complex.ofRealCLM.comp
          (∑ μ : Fin 4, K a μ • (ContinuousLinearMap.proj μ : (Fin 4 → ℝ) →L[ℝ] ℝ)))) x := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ := ∑ μ : Fin 4, K a μ • (ContinuousLinearMap.proj μ : (Fin 4 → ℝ) →L[ℝ] ℝ)
  have hL_eq : ∀ z : Fin 4 → ℝ, (∑ μ : Fin 4, z μ * K a μ) = L z := fun z => by
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have h1 : HasFDerivAt (fun z : Fin 4 → ℝ => ((L z : ℝ) : ℂ) * Complex.I)
      (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp
        (Complex.ofRealCLM.comp L)) x := by
    have hmul : HasFDerivAt (fun w : ℂ => w * Complex.I)
        ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ) (L x : ℂ) := by
      have hfun : (fun w : ℂ => w * Complex.I) =
          ⇑((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ) :=
        funext fun w => by simp [mul_comm]
      rw [hfun]
      exact ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    exact hmul.comp x (Complex.ofRealCLM.hasFDerivAt.comp x L.hasFDerivAt)
  have hexp : HasFDerivAt (fun z : Fin 4 → ℝ => Complex.exp (((L z : ℝ) : ℂ) * Complex.I))
      ((Complex.exp (((L x : ℝ) : ℂ) * Complex.I)) •
        (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp
          (Complex.ofRealCLM.comp L))) x := by
    have hce := (Complex.hasDerivAt_exp (((L x : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
    have hc := hce.comp x h1
    have hclm : (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (((L x : ℝ) : ℂ) * Complex.I)))).comp
          (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp
            (Complex.ofRealCLM.comp L)) =
        (Complex.exp (((L x : ℝ) : ℂ) * Complex.I)) •
          (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp
            (Complex.ofRealCLM.comp L)) := by
      ext v
      simp [mul_comm]
    rw [← hclm]
    exact hc
  have hprod := hexp.mul_const (g a)
  have hfn : (fun z : Fin 4 → ℝ =>
      Complex.exp ((∑ μ : Fin 4, z μ * K a μ : ℝ) * Complex.I) * g a) =
      fun z => Complex.exp (((L z : ℝ) : ℂ) * Complex.I) * g a :=
    funext fun z => by rw [hL_eq z]
  have hder : (Complex.exp ((∑ μ : Fin 4, x μ * K a μ : ℝ) * Complex.I) * g a * Complex.I) •
      (Complex.ofRealCLM.comp L) =
      g a • ((Complex.exp (((L x : ℝ) : ℂ) * Complex.I)) •
        (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp
          (Complex.ofRealCLM.comp L))) := by
    rw [hL_eq x]
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  rw [hfn, hder]
  exact hprod

private theorem hasFDerivAt_classicalWaveFourier (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    HasFDerivAt (classicalWaveFourier m hm f)
      (∑ c : Fin 4,
        (ContinuousLinearMap.proj c : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
          (classicalWaveFourierDeriv m hm f c x)) x := by
  let K : Momentum → Fin 4 → ℝ := fun p => waveMomentum4 m hm p
  let G : Momentum → ℂ := fun p => (starRingEnd ℂ) (massShellRestrictionFn m hm f p)
  have hphase_eq (z : MinkowskiSpace) (p : Momentum) :
      2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) =
        ∑ μ : Fin 4, z μ * K p μ := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, K, waveMomentum4]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  let F : MinkowskiSpace → Momentum → ℂ := fun z p =>
    Complex.exp ((∑ μ : Fin 4, z μ * K p μ : ℝ) * Complex.I) * G p
  let F' : MinkowskiSpace → Momentum → (MinkowskiSpace →L[ℝ] ℂ) := fun z p =>
    (Complex.exp ((∑ μ : Fin 4, z μ * K p μ : ℝ) * Complex.I) * G p * Complex.I) •
      (Complex.ofRealCLM.comp
        (∑ μ : Fin 4, K p μ • (ContinuousLinearMap.proj μ : (Fin 4 → ℝ) →L[ℝ] ℝ)))
  let bound : Momentum → ℝ := fun p =>
    4 * (2 * Real.pi * (m + 1)) * (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖
  have hcont_k : ∀ μ : Fin 4, Continuous (fun p : Momentum => K p μ) := fun μ =>
    continuous_const.mul ((EuclideanSpace.proj μ).continuous.comp (massShellEmbed_continuous m hm))
  have hcont_G : Continuous G :=
    Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)
  have hF_meas : ∀ z : MinkowskiSpace, AEStronglyMeasurable (F z) (massShellMeasure m hm) := by
    intro z
    have hc : Continuous (F z) := by
      refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun μ _ =>
          continuous_const.mul (hcont_k μ))).mul continuous_const)).mul hcont_G
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable bound (massShellMeasure m hm) := by
    obtain ⟨C, hC0, hC⟩ := schwartz_poly_decay m hm f 5
    have hrad : Integrable (fun p : Momentum => ((1 + ‖p‖) ^ 4)⁻¹) volume :=
      (integrable_radialSingWeight 0 (by omega)).congr
        (Filter.Eventually.of_forall fun p => by simp [radialSingWeight])
    have hrad_m : Integrable (fun p : Momentum => ((1 + ‖p‖) ^ 4)⁻¹) (massShellMeasure m hm) :=
      (hrad.smul_measure ENNReal.ofReal_ne_top).mono_measure (massShellMeasure_le_smul_volume m hm)
    have hbm : AEStronglyMeasurable bound (massShellMeasure m hm) :=
      ((continuous_const.mul (continuous_const.add continuous_norm)).mul
        (massShellRestrictionFn_continuous m hm f).norm).aestronglyMeasurable
    refine (hrad_m.const_mul (4 * (2 * Real.pi * (m + 1)) * C)).mono' hbm ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp4 : 0 < (1 + ‖p‖) ^ 4 := by positivity
    have hf1 : (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖ ≤ C * ((1 + ‖p‖) ^ 4)⁻¹ := by
      rw [le_mul_inv_iff₀ hp4]
      linarith [hC p, show (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖ * (1 + ‖p‖) ^ 4 =
        (1 + ‖p‖) ^ 5 * ‖massShellRestrictionFn m hm f p‖ by ring]
    calc 4 * (2 * Real.pi * (m + 1)) * (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖
        = 4 * (2 * Real.pi * (m + 1)) * ((1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖) := by ring
      _ ≤ 4 * (2 * Real.pi * (m + 1)) * (C * ((1 + ‖p‖) ^ 4)⁻¹) := by gcongr
      _ = 4 * (2 * Real.pi * (m + 1)) * C * ((1 + ‖p‖) ^ 4)⁻¹ := by ring
  have hF_int : Integrable (F x) (massShellMeasure m hm) := by
    refine (PauliJordan.restriction_integrable m hm f).norm.mono' (hF_meas x) ?_
    filter_upwards with p
    simp only [F, G, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj, le_refl]
  have hF'_meas : AEStronglyMeasurable (F' x) (massShellMeasure m hm) := by
    have hc_scalar : Continuous (fun p : Momentum =>
        Complex.exp ((∑ μ : Fin 4, x μ * K p μ : ℝ) * Complex.I) * G p * Complex.I) :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun μ _ =>
          continuous_const.mul (hcont_k μ))).mul continuous_const)).mul hcont_G).mul continuous_const
    have hc_clm : Continuous (fun p : Momentum =>
        Complex.ofRealCLM.comp
          (∑ μ : Fin 4, K p μ • (ContinuousLinearMap.proj μ : (Fin 4 → ℝ) →L[ℝ] ℝ))) := by
      have h1 : Continuous (fun p : Momentum =>
          ∑ μ : Fin 4, K p μ • (ContinuousLinearMap.proj μ : (Fin 4 → ℝ) →L[ℝ] ℝ)) :=
        continuous_finsetSum Finset.univ fun μ _ => (hcont_k μ).smul continuous_const
      exact (ContinuousLinearMap.compL ℝ MinkowskiSpace ℝ ℂ Complex.ofRealCLM).continuous.comp h1
    exact (hc_scalar.smul hc_clm).aestronglyMeasurable
  have h_le : ∀ z p, ‖F' z p‖ ≤ bound p := by
    intro z p
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [F', smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_I, mul_one, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hsum_le : |∑ μ : Fin 4, K p μ * v μ| ≤
        4 * (2 * Real.pi * (m + 1)) * (1 + ‖p‖) * ‖v‖ := by
      calc |∑ μ : Fin 4, K p μ * v μ|
          ≤ ∑ μ : Fin 4, |K p μ * v μ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _μ : Fin 4, 2 * Real.pi * (m + 1) * (1 + ‖p‖) * ‖v‖ := by
            refine Finset.sum_le_sum fun μ _ => ?_
            rw [abs_mul]
            exact mul_le_mul (waveMomentum4_abs_le m hm p μ)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v μ) (abs_nonneg _) (by positivity)
        _ = 4 * (2 * Real.pi * (m + 1)) * (1 + ‖p‖) * ‖v‖ := by simp; ring
    calc ‖massShellRestrictionFn m hm f p‖ * |∑ μ : Fin 4, K p μ * v μ|
        ≤ ‖massShellRestrictionFn m hm f p‖ *
          (4 * (2 * Real.pi * (m + 1)) * (1 + ‖p‖) * ‖v‖) := by gcongr
      _ = bound p * ‖v‖ := by simp only [bound]; ring
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (Filter.Eventually.of_forall fun p z _ => h_le z p)
    hbound_int
    (Filter.Eventually.of_forall fun p z _ => hasFDerivAt_phase_mul K G p z)
  have hFeq : classicalWaveFourier m hm f = fun z => ∫ p, F z p ∂(massShellMeasure m hm) := by
    ext z
    unfold classicalWaveFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [F, G, hphase_eq]
  have hclm_eq : (∑ c : Fin 4,
      (ContinuousLinearMap.proj c : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
        (classicalWaveFourierDeriv m hm f c x)) =
      ∫ p, F' x p ∂(massShellMeasure m hm) := by
    ext v
    have hF'_int : Integrable (F' x) (massShellMeasure m hm) :=
      hbound_int.mono' hF'_meas (Filter.Eventually.of_forall fun p => h_le x p)
    rw [ContinuousLinearMap.integral_apply hF'_int v]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hterm_int : ∀ c : Fin 4,
        Integrable (fun p : Momentum =>
          v c • (((K p c : ℝ) : ℂ) * Complex.I *
            Complex.exp ((∑ μ : Fin 4, x μ * K p μ : ℝ) * Complex.I) * G p))
          (massShellMeasure m hm) := by
      intro c
      have hcont_c : Continuous (fun p : Momentum =>
          ((K p c : ℝ) : ℂ) * Complex.I *
            Complex.exp ((∑ μ : Fin 4, x μ * K p μ : ℝ) * Complex.I) * G p) :=
        (((Complex.continuous_ofReal.comp (hcont_k c)).mul continuous_const).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_finsetSum Finset.univ fun μ _ =>
              continuous_const.mul (hcont_k μ))).mul continuous_const))).mul hcont_G
      refine Integrable.smul (v c) (hbound_int.mono' hcont_c.aestronglyMeasurable ?_)
      filter_upwards with p
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_conj]
      have hkc := waveMomentum4_abs_le m hm p c
      calc |K p c| * ‖massShellRestrictionFn m hm f p‖
          ≤ (2 * Real.pi * (m + 1) * (1 + ‖p‖)) * ‖massShellRestrictionFn m hm f p‖ := by gcongr
        _ ≤ bound p := by
            simp only [bound]
            have hnn : 0 ≤ 2 * Real.pi * (m + 1) * (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖ := by
              positivity
            linarith
    have hsum_eq : ∑ c : Fin 4, v c • classicalWaveFourierDeriv m hm f c x =
        ∫ p, ∑ c : Fin 4, v c • (((K p c : ℝ) : ℂ) * Complex.I *
          Complex.exp ((∑ μ : Fin 4, x μ * K p μ : ℝ) * Complex.I) * G p)
          ∂(massShellMeasure m hm) := by
      rw [integral_finsetSum Finset.univ fun c _ => hterm_int c]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_smul]
      refine congrArg (v c • ·) ?_
      unfold classicalWaveFourierDeriv
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [hphase_eq x p]
    rw [hsum_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    simp only [F', smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hFeq, hclm_eq]
  exact hd

private theorem pd_classicalWave_eq_b (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (c : Fin 4) (x : MinkowskiSpace) :
    pd c (classicalWave m hm f) x =
      canonicalWaveScale * (2 * (classicalWaveFourierDeriv m hm f c x).im) := by
  have hfd := hasFDerivAt_classicalWaveFourier m hm f x
  have him : HasFDerivAt (fun z => (classicalWaveFourier m hm f z).im)
      (Complex.imCLM.comp
        (∑ μ : Fin 4,
          (ContinuousLinearMap.proj μ : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
            (classicalWaveFourierDeriv m hm f μ x))) x :=
    Complex.imCLM.hasFDerivAt.comp x hfd
  have hwave : HasFDerivAt (classicalWave m hm f)
      ((canonicalWaveScale * 2) •
        (Complex.imCLM.comp
          (∑ μ : Fin 4,
            (ContinuousLinearMap.proj μ : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
              (classicalWaveFourierDeriv m hm f μ x)))) x := by
    have heq : classicalWave m hm f = fun z => (canonicalWaveScale * 2) * (classicalWaveFourier m hm f z).im := by
      ext z; unfold classicalWave; ring
    rw [heq]
    exact him.const_mul (canonicalWaveScale * 2)
  unfold pd
  rw [hwave.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.imCLM_apply]
  ring

private theorem differentiableAt_classicalWave (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    DifferentiableAt ℝ (classicalWave m hm f) x := by
  have hfd := hasFDerivAt_classicalWaveFourier m hm f x
  have heq : classicalWave m hm f = fun z => (canonicalWaveScale * 2) * (classicalWaveFourier m hm f z).im := by
    ext z; unfold classicalWave; ring
  rw [heq]
  exact ((Complex.imCLM.hasFDerivAt.comp x hfd).const_mul (canonicalWaveScale * 2)).differentiableAt

private theorem quad_minkowskiMat_poincareNullDir (g : PoincareCover) :
    quad minkowskiMat (poincareNullDir g) (poincareNullDir g) = 0 := by
  unfold poincareNullDir lorentzAction
  rw [← quad_congr, lorentz_transpose_mul_minkowskiMat_mul]
  simp [quad, minkowskiMat, minkowskiDiag, stdNullVec, dotProduct, Matrix.mulVec, Fin.sum_univ_four]

private theorem quad_linRicci_gravitySolution_null (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) :
    quad (linRicciMatrix (gravitySolution m hm G f) (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
      8 * Real.pi * G *
        (pd 0 (classicalWave m hm (poincareActTestFn g⁻¹ f)) (stdEdgeParam s y) +
          pd 1 (classicalWave m hm (poincareActTestFn g⁻¹ f)) (stdEdgeParam s y)) ^ 2 := by
  set h := gravitySolution m hm G f
  set x := poincareEdgeParam g s y
  set k := poincareNullDir g
  have hnull : quad minkowskiMat k k = 0 := quad_minkowskiMat_poincareNullDir g
  have hric_eq : linRicciMatrix h x =
      (8 * Real.pi * G) • classicalWaveStressEnergy m hm f x +
        (linScalarCurvature h x / 2) • minkowskiMat := by
    ext a b
    simp only [linRicciMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have he := gravitySolution_linearized_einstein m hm G f x a b
    unfold linEinstein at he
    linarith
  have hquad1 : quad (linRicciMatrix h x) k k =
      8 * Real.pi * G * quad (classicalWaveStressEnergy m hm f x) k k := by
    rw [hric_eq]
    simp only [quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    change 8 * Real.pi * G * quad (classicalWaveStressEnergy m hm f x) k k +
      linScalarCurvature h x / 2 * quad minkowskiMat k k = _
    rw [hnull, mul_zero, add_zero]
    rfl
  have hquadT : quad (classicalWaveStressEnergy m hm f x) k k =
      (dotProduct k (fun a => pd a (classicalWave m hm f) x)) ^ 2 := by
    have hT_eq : classicalWaveStressEnergy m hm f x =
        Matrix.of (fun a b => pd a (classicalWave m hm f) x * pd b (classicalWave m hm f) x) -
        (scalarKinetic (fun _ => minkowskiMat (d := 4)) (classicalWave m hm f) x +
          classicalMassPotential m (classicalWave m hm f x)) • minkowskiMat := by
      ext a b
      simp only [classicalWaveStressEnergy, scalarStressEnergy, Matrix.of_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hT_eq]
    simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have hterm2 : (scalarKinetic (fun _ => minkowskiMat (d := 4)) (classicalWave m hm f) x +
        classicalMassPotential m (classicalWave m hm f x)) * quad minkowskiMat k k = 0 := by
      rw [hnull, mul_zero]
    change dotProduct k (Matrix.of (fun a b => pd a (classicalWave m hm f) x * pd b (classicalWave m hm f) x) *ᵥ k) -
      (scalarKinetic (fun _ => minkowskiMat (d := 4)) (classicalWave m hm f) x +
        classicalMassPotential m (classicalWave m hm f x)) * quad minkowskiMat k k = _
    rw [hterm2, sub_zero]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, sq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hpd_cov : pd 0 (classicalWave m hm (poincareActTestFn g⁻¹ f)) (stdEdgeParam s y) +
      pd 1 (classicalWave m hm (poincareActTestFn g⁻¹ f)) (stdEdgeParam s y) =
      dotProduct k (fun a => pd a (classicalWave m hm f) x) := by
    have hfun : classicalWave m hm (poincareActTestFn g⁻¹ f) =
        fun z => classicalWave m hm f ((sl2c_to_lorentz g.2).val *ᵥ z + g.1) :=
      funext fun z => classicalWave_poincare_covariant m hm f g z
    rw [hfun,
      pd_comp_affine (sl2c_to_lorentz g.2).val g.1 (stdEdgeParam s y)
        (differentiableAt_classicalWave m hm f _) 0,
      pd_comp_affine (sl2c_to_lorentz g.2).val g.1 (stdEdgeParam s y)
        (differentiableAt_classicalWave m hm f _) 1]
    simp only [k, poincareNullDir, lorentzAction, stdNullVec, dotProduct, Matrix.mulVec,
      Fin.sum_univ_four, x, poincareEdgeParam]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, mul_zero, add_zero]
    ring
  rw [hquad1, hquadT, hpd_cov]

private def momentumSplitEquiv : Momentum ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

private theorem measurePreserving_momentumSplitEquiv :
    MeasurePreserving momentumSplitEquiv (volume : Measure Momentum)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

private theorem momentumSplitEquiv_symm_apply (s : ℝ) (y : Fin 2 → ℝ) :
    momentumSplitEquiv.symm (s, y) = WithLp.toLp 2 ![s, y 0, y 1] := by
  ext i
  fin_cases i <;> rfl

private def lightConeProfile (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (k : Momentum) : ℂ :=
  if 0 < k 0 then
    (starRingEnd ℂ) (massShellRestrictionFn m hm f
      (WithLp.toLp 2 ![(k 0 ^ 2 - (k 1 ^ 2 + k 2 ^ 2 + m ^ 2)) / (2 * k 0), k 1, k 2]))
  else 0

private def lightConeMap (M2 : ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + M2) + t

private def lightConeDeriv (M2 : ℝ) (t : ℝ) : ℝ :=
  lightConeMap M2 t / Real.sqrt (t ^ 2 + M2)

private def lightConeInv (M2 : ℝ) (w : ℝ) : ℝ :=
  (w ^ 2 - M2) / (2 * w)

private theorem lightConeMap_pos {M2 : ℝ} (hM2 : 0 < M2) (t : ℝ) :
    0 < lightConeMap M2 t := by
  unfold lightConeMap
  have h1 : t ^ 2 < t ^ 2 + M2 := by linarith
  have h2 : |t| < Real.sqrt (t ^ 2 + M2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) h1
  linarith [neg_abs_le t]

private theorem lightConeMap_hasDerivAt {M2 : ℝ} (hM2 : 0 < M2) (t : ℝ) :
    HasDerivAt (lightConeMap M2) (lightConeDeriv M2 t) t := by
  have hpos : 0 < t ^ 2 + M2 := by positivity
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 + M2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const M2)
  have hsqrt := hsq.sqrt hpos.ne'
  have hsum : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + M2) + y)
      (2 * t / (2 * Real.sqrt (t ^ 2 + M2)) + 1) t :=
    hsqrt.add (hasDerivAt_id t)
  have hder : 2 * t / (2 * Real.sqrt (t ^ 2 + M2)) + 1 = lightConeDeriv M2 t := by
    unfold lightConeDeriv lightConeMap
    have hspos : 0 < Real.sqrt (t ^ 2 + M2) := Real.sqrt_pos.mpr hpos
    field_simp [hspos.ne']
    ring
  rw [← hder]
  exact hsum

private theorem lightConeMap_strictMono {M2 : ℝ} (hM2 : 0 < M2) :
    StrictMono (lightConeMap M2) :=
  strictMono_of_deriv_pos fun t => by
    rw [(lightConeMap_hasDerivAt hM2 t).deriv]
    exact div_pos (lightConeMap_pos hM2 t) (Real.sqrt_pos.mpr (by positivity))

private theorem lightConeMap_range {M2 : ℝ} (hM2 : 0 < M2) :
    lightConeMap M2 '' Set.univ = Ioi (0 : ℝ) := by
  ext w
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
  constructor
  · rintro ⟨t, rfl⟩
    exact lightConeMap_pos hM2 t
  · intro hw
    refine ⟨(w ^ 2 - M2) / (2 * w), ?_⟩
    unfold lightConeMap
    have hsq : ((w ^ 2 - M2) / (2 * w)) ^ 2 + M2 = ((w ^ 2 + M2) / (2 * w)) ^ 2 := by
      field_simp
      ring
    have hnonneg : 0 ≤ (w ^ 2 + M2) / (2 * w) := by positivity
    rw [hsq, Real.sqrt_sq hnonneg]
    field_simp
    ring

private theorem lightConeMap_inv_eq {M2 : ℝ} (hM2 : 0 < M2) (t : ℝ) :
    lightConeInv M2 (lightConeMap M2 t) = t := by
  have hu : 0 < Real.sqrt (t ^ 2 + M2) + t := lightConeMap_pos hM2 t
  unfold lightConeInv lightConeMap
  have hsq : Real.sqrt (t ^ 2 + M2) ^ 2 = t ^ 2 + M2 := Real.sq_sqrt (by positivity)
  have hnum : (Real.sqrt (t ^ 2 + M2) + t) ^ 2 - M2 = 2 * (Real.sqrt (t ^ 2 + M2) + t) * t := by
    nlinarith
  rw [hnum]
  field_simp [hu.ne']

private theorem lightConeMap_deriv_le_two {M2 : ℝ} (hM2 : 0 < M2) (t : ℝ) :
    lightConeDeriv M2 t ≤ 2 := by
  unfold lightConeDeriv lightConeMap
  have hspos : 0 < Real.sqrt (t ^ 2 + M2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hspos]
  have hle : t ≤ Real.sqrt (t ^ 2 + M2) := by
    calc t ≤ |t| := le_abs_self t
      _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ ≤ Real.sqrt (t ^ 2 + M2) := Real.sqrt_le_sqrt (by linarith)
  linarith

private theorem lightConeProfile_measurable (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Measurable (lightConeProfile m hm f) := by
  unfold lightConeProfile
  have hset : MeasurableSet {k : Momentum | 0 < k 0} :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
  refine Measurable.ite hset ?_ measurable_const
  refine Complex.continuous_conj.measurable.comp
    ((massShellRestrictionFn_continuous m hm f).measurable.comp ?_)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · dsimp only [Matrix.cons_val_zero]
    have h0 : Measurable (fun k : Momentum => k 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
    have h1 : Measurable (fun k : Momentum => k 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable
    have h2 : Measurable (fun k : Momentum => k 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
    exact ((h0.pow_const 2).sub (((h1.pow_const 2).add (h2.pow_const 2)).add measurable_const)).div
      (measurable_const.mul h0)
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable

private theorem lightConeProfile_integrable_and_memLp (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Integrable (lightConeProfile m hm f) volume ∧ MemLp (lightConeProfile m hm f) 2 volume := by
  have hmH := lightConeProfile_measurable m hm f
  have hsplit := measurePreserving_momentumSplitEquiv
  have hlin (r : ℕ) (hr : r = 1 ∨ r = 2) :
      ∫⁻ k : Momentum, ‖lightConeProfile m hm f k‖ₑ ^ r ≤
        2 * ∫⁻ p : Momentum, ‖massShellRestrictionFn m hm f p‖ₑ ^ r := by
    rw [← hsplit.symm.lintegral_comp_emb momentumSplitEquiv.symm.measurableEmbedding]
    rw [lintegral_prod_symm (fun a : ℝ × (Fin 2 → ℝ) =>
        ‖lightConeProfile m hm f (momentumSplitEquiv.symm a)‖ₑ ^ r)
      ((hmH.comp momentumSplitEquiv.symm.measurable).eNorm.pow_const r).aemeasurable]
    rw [← hsplit.symm.lintegral_comp_emb momentumSplitEquiv.symm.measurableEmbedding]
    rw [lintegral_prod_symm (fun a : ℝ × (Fin 2 → ℝ) =>
        ‖massShellRestrictionFn m hm f (momentumSplitEquiv.symm a)‖ₑ ^ r)
      (((massShellRestrictionFn_continuous m hm f).measurable.comp
        momentumSplitEquiv.symm.measurable).eNorm.pow_const r).aemeasurable,
      ← lintegral_const_mul' (2 : ENNReal) _ (by norm_num)]
    refine lintegral_mono fun pperp => ?_
    let M2 : ℝ := pperp 0 ^ 2 + pperp 1 ^ 2 + m ^ 2
    have hM2 : 0 < M2 := by positivity
    have hzero : ∫⁻ w in (Ioi (0 : ℝ))ᶜ,
        ‖lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp))‖ₑ ^ r = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi.compl fun w hw => ?_
      have hwnot : ¬ (0 < w) := hw
      have hval : lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp)) = 0 := by
        rw [momentumSplitEquiv_symm_apply]
        simp [lightConeProfile, hwnot]
      rcases hr with rfl | rfl <;> simp [hval]
    have hsplit_int : ∫⁻ w : ℝ, ‖lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp))‖ₑ ^ r =
        ∫⁻ w in Ioi (0 : ℝ), ‖lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp))‖ₑ ^ r := by
      rw [← lintegral_add_compl _ measurableSet_Ioi, hzero, add_zero]
    rw [hsplit_int, ← lightConeMap_range hM2,
      lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
        (fun t _ => (lightConeMap_hasDerivAt hM2 t).hasDerivWithinAt)
        (lightConeMap_strictMono hM2).injective.injOn,
      Measure.restrict_univ, ← lintegral_const_mul' (2 : ENNReal) _ (by norm_num)]
    refine lintegral_mono fun t => ?_
    have hder_pos : 0 < lightConeDeriv M2 t :=
      div_pos (lightConeMap_pos hM2 t) (Real.sqrt_pos.mpr (by positivity))
    have hder_le : ENNReal.ofReal |lightConeDeriv M2 t| ≤ 2 := by
      rw [abs_of_pos hder_pos]
      exact (ENNReal.ofReal_le_ofReal (lightConeMap_deriv_le_two hM2 t)).trans (by norm_num)
    have hpt : ‖lightConeProfile m hm f (momentumSplitEquiv.symm (lightConeMap M2 t, pperp))‖ₑ =
        ‖massShellRestrictionFn m hm f (momentumSplitEquiv.symm (t, pperp))‖ₑ := by
      rw [momentumSplitEquiv_symm_apply, momentumSplitEquiv_symm_apply]
      unfold lightConeProfile
      have hpos := lightConeMap_pos hM2 t
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hpos, ↓reduceIte]
      have hinv := lightConeMap_inv_eq hM2 t
      unfold lightConeInv at hinv
      change ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f
        (WithLp.toLp 2 ![(lightConeMap M2 t ^ 2 - M2) / (2 * lightConeMap M2 t), pperp 0, pperp 1]))‖ₑ = _
      rw [hinv, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      congr 1
      exact RCLike.nnNorm_conj _
    rw [hpt]
    gcongr
  have hS1 : Integrable (massShellRestrictionFn m hm f) volume := by
    have h := (massShellRestrictionSchwartz m hm f).integrable (μ := volume)
    have heq : (⇑(massShellRestrictionSchwartz m hm f) : Momentum → ℂ) =
        massShellRestrictionFn m hm f := funext (massShellRestrictionSchwartz_eq m hm f)
    simpa only [heq] using h
  have hS2 : MemLp (massShellRestrictionFn m hm f) 2 volume := by
    have h := (massShellRestrictionSchwartz m hm f).memLp 2 (by norm_num) volume
    have heq : (⇑(massShellRestrictionSchwartz m hm f) : Momentum → ℂ) =
        massShellRestrictionFn m hm f := funext (massShellRestrictionSchwartz_eq m hm f)
    simpa only [heq] using h
  constructor
  · refine ⟨hmH.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have h1 := hlin 1 (Or.inl rfl)
    simp only [pow_one] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (by norm_num) hS1.2)
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmH.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have h2 := hlin 2 (Or.inr rfl)
    have hfinS : ∫⁻ p : Momentum, ‖massShellRestrictionFn m hm f p‖ₑ ^ (2 : ℝ) < ⊤ := by
      have hlt : eLpNorm (massShellRestrictionFn m hm f) 2 volume < ⊤ :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mp hS2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (massShellRestrictionFn_continuous m hm f).aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      by_contra htop
      push Not at htop
      rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl _ hlt
    have hfin : ∫⁻ k : Momentum, ‖lightConeProfile m hm f k‖ₑ ^ (2 : ℝ) < ⊤ := by
      have hcast : ∀ (g : Momentum → ℂ),
          (∫⁻ p : Momentum, ‖g p‖ₑ ^ (2 : ℝ)) = ∫⁻ p : Momentum, ‖g p‖ₑ ^ (2 : ℕ) := fun g =>
        lintegral_congr fun p => ENNReal.rpow_natCast _ 2
      rw [hcast]
      rw [hcast] at hfinS
      exact h2.trans_lt (ENNReal.mul_lt_top (by norm_num) hfinS)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

private theorem continuous_fourierInv_of_integrable {H : Momentum → ℂ}
    (hH : Integrable H volume) :
    Continuous (FourierTransform.fourierInv H) := by
  have heq : FourierTransform.fourierInv H =
      VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ Momentum)) H := rfl
  rw [heq]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by
      have hc : Continuous (fun p : Momentum × Momentum => -inner ℝ p.1 p.2) :=
        continuous_inner.neg
      exact hc) hH

private theorem pd_null_classicalWave_eq_fourierInv (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (s : ℝ) (y : Fin 2 → ℝ) :
    pd 0 (classicalWave m hm f) (stdEdgeParam s y) +
      pd 1 (classicalWave m hm f) (stdEdgeParam s y) =
      canonicalWaveScale *
        (2 * (Real.pi * Complex.I *
          FourierTransform.fourierInv (lightConeProfile m hm f)
            (WithLp.toLp 2 ![s, y 0, y 1])).im) := by
  rw [pd_classicalWave_eq_b, pd_classicalWave_eq_b]
  have hint_c (c : Fin 4) : Integrable (fun p : Momentum =>
      ((waveMomentum4 m hm p c : ℝ) : ℂ) * Complex.I *
        Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (stdEdgeParam s y))
          (massShellEmbed m hm p) : ℝ) * Complex.I) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f p)) (massShellMeasure m hm) := by
    obtain ⟨C, hC0, hC⟩ := schwartz_poly_decay m hm f 5
    have hrad : Integrable (fun p : Momentum => ((1 + ‖p‖) ^ 4)⁻¹) (massShellMeasure m hm) := by
      have h0 : Integrable (fun p : Momentum => ((1 + ‖p‖) ^ 4)⁻¹) volume :=
        (integrable_radialSingWeight 0 (by omega)).congr
          (Filter.Eventually.of_forall fun p => by simp [radialSingWeight])
      exact (h0.smul_measure ENNReal.ofReal_ne_top).mono_measure (massShellMeasure_le_smul_volume m hm)
    have hcont_k : Continuous (fun p : Momentum => waveMomentum4 m hm p c) :=
      continuous_const.mul ((EuclideanSpace.proj c).continuous.comp (massShellEmbed_continuous m hm))
    have hcont : Continuous (fun p : Momentum =>
        ((waveMomentum4 m hm p c : ℝ) : ℂ) * Complex.I *
          Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (stdEdgeParam s y))
            (massShellEmbed m hm p) : ℝ) * Complex.I) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f p)) :=
      (((Complex.continuous_ofReal.comp hcont_k).mul continuous_const).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((innerSL ℝ (WithLp.toLp 2 (stdEdgeParam s y))).continuous.comp
            (massShellEmbed_continuous m hm)))).mul continuous_const))).mul
        (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f))
    refine (hrad.const_mul (2 * Real.pi * (m + 1) * C)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_conj]
    have hp4 : 0 < (1 + ‖p‖) ^ 4 := by positivity
    have hf1 : (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖ ≤ C * ((1 + ‖p‖) ^ 4)⁻¹ := by
      rw [le_mul_inv_iff₀ hp4]
      linarith [hC p, show (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖ * (1 + ‖p‖) ^ 4 =
        (1 + ‖p‖) ^ 5 * ‖massShellRestrictionFn m hm f p‖ by ring]
    calc |waveMomentum4 m hm p c| * ‖massShellRestrictionFn m hm f p‖
        ≤ (2 * Real.pi * (m + 1) * (1 + ‖p‖)) * ‖massShellRestrictionFn m hm f p‖ := by
          gcongr; exact waveMomentum4_abs_le m hm p c
      _ = 2 * Real.pi * (m + 1) * ((1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖) := by ring
      _ ≤ 2 * Real.pi * (m + 1) * (C * ((1 + ‖p‖) ^ 4)⁻¹) := by gcongr
      _ = 2 * Real.pi * (m + 1) * C * ((1 + ‖p‖) ^ 4)⁻¹ := by ring
  have hsum_im : canonicalWaveScale * (2 * (classicalWaveFourierDeriv m hm f 0 (stdEdgeParam s y)).im) +
      canonicalWaveScale * (2 * (classicalWaveFourierDeriv m hm f 1 (stdEdgeParam s y)).im) =
      canonicalWaveScale * (2 * (classicalWaveFourierDeriv m hm f 0 (stdEdgeParam s y) +
        classicalWaveFourierDeriv m hm f 1 (stdEdgeParam s y)).im) := by
    rw [Complex.add_im]; ring
  rw [hsum_im]
  congr 3
  unfold classicalWaveFourierDeriv
  rw [← integral_add (hint_c 0) (hint_c 1)]
  have hphase_std (p : Momentum) :
      2 * Real.pi * inner ℝ (WithLp.toLp 2 (stdEdgeParam s y)) (massShellEmbed m hm p) =
        2 * Real.pi * (s * (onShellEnergy m hm p + p 0) + y 0 * p 1 + y 1 * p 2) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_four, stdEdgeParam,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change 2 * Real.pi * (onShellEnergy m hm p * s + p 0 * s + p 1 * y 0 + p 2 * y 1) = _
    ring
  have hdens : Integrable (fun p : Momentum =>
      ((onShellEnergy m hm p + p 0) / onShellEnergy m hm p : ℝ) •
        (Complex.exp ((2 * Real.pi * (s * (onShellEnergy m hm p + p 0) + y 0 * p 1 + y 1 * p 2) : ℝ) *
          Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f p))) volume := by
    have hS1 : Integrable (massShellRestrictionFn m hm f) volume := by
      have h := (massShellRestrictionSchwartz m hm f).integrable (μ := volume)
      have heq : (⇑(massShellRestrictionSchwartz m hm f) : Momentum → ℂ) =
          massShellRestrictionFn m hm f := funext (massShellRestrictionSchwartz_eq m hm f)
      simpa only [heq] using h
    have hc : Continuous (fun p : Momentum =>
        ((onShellEnergy m hm p + p 0) / onShellEnergy m hm p : ℝ) •
          (Complex.exp ((2 * Real.pi * (s * (onShellEnergy m hm p + p 0) + y 0 * p 1 + y 1 * p 2) : ℝ) *
            Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f p))) := by
      have hω := (onShellEnergy_contDiff m hm).continuous
      have h0 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
      have h1 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      have h2 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
      refine ((hω.add h0).div hω fun p => (onShellEnergy_pos m hm p).ne').smul ?_
      refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)).mul
        (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f))
      exact continuous_const.mul (((continuous_const.mul (hω.add h0)).add
        (continuous_const.mul h1)).add (continuous_const.mul h2))
    refine (hS1.norm.const_mul 2).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      RCLike.norm_conj]
    have hωp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
    have hp0_abs : |p 0| ≤ onShellEnergy m hm p := by
      have h1 : |p 0| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 3)
      have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
        have hsq : ‖p‖ ^ 2 ≤ onShellEnergy m hm p ^ 2 := by rw [onShellEnergy_sq]; linarith [sq_nonneg m]
        nlinarith [norm_nonneg p]
      linarith
    have hfrac_nonneg : 0 ≤ (onShellEnergy m hm p + p 0) / onShellEnergy m hm p :=
      div_nonneg (by linarith [neg_abs_le (p 0)]) hωp.le
    have hfrac_le : (onShellEnergy m hm p + p 0) / onShellEnergy m hm p ≤ 2 := by
      rw [div_le_iff₀ hωp]
      linarith [le_abs_self (p 0)]
    rw [abs_of_nonneg hfrac_nonneg]
    exact mul_le_mul_of_nonneg_right hfrac_le (norm_nonneg _)
  have hlhs : ∫ p : Momentum,
      (((waveMomentum4 m hm p 0 : ℝ) : ℂ) * Complex.I *
          Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (stdEdgeParam s y))
            (massShellEmbed m hm p) : ℝ) * Complex.I) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f p) +
        ((waveMomentum4 m hm p 1 : ℝ) : ℂ) * Complex.I *
          Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (stdEdgeParam s y))
            (massShellEmbed m hm p) : ℝ) * Complex.I) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f p))
      ∂(massShellMeasure m hm) =
      (Real.pi : ℂ) * Complex.I *
        ∫ p : Momentum,
          ((onShellEnergy m hm p + p 0) / onShellEnergy m hm p : ℝ) •
            (Complex.exp ((2 * Real.pi * (s * (onShellEnergy m hm p + p 0) + y 0 * p 1 + y 1 * p 2) : ℝ) *
              Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f p)) := by
    unfold massShellMeasure
    have hρ_meas : Measurable (fun p : Momentum => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
      Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
        (onShellEnergy_contDiff m hm).continuous.measurable))
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le, hphase_std p]
    simp only [Complex.real_smul, waveMomentum4]
    have h0 : massShellEmbed m hm p 0 = onShellEnergy m hm p := rfl
    have h1 : massShellEmbed m hm p 1 = p 0 := rfl
    rw [h0, h1]
    have hω_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    push_cast
    field_simp [hω_ne]
  rw [hlhs]
  congr 1
  have hH_int := (lightConeProfile_integrable_and_memLp m hm f).1
  rw [Real.fourierInv_eq']
  have hinner_k (k : Momentum) :
      inner ℝ k (WithLp.toLp 2 ![s, y 0, y 1]) = s * k 0 + y 0 * k 1 + y 1 * k 2 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hrhs_int : Integrable (fun k : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ k (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
        lightConeProfile m hm f k) volume := by
    refine hH_int.norm.mono' ?_ ?_
    · have hc : Continuous (fun k : Momentum =>
          Complex.exp ((2 * Real.pi * inner ℝ k (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_inner.comp
            (continuous_id.prodMk continuous_const)))).mul continuous_const)
      exact hc.aestronglyMeasurable.smul hH_int.aestronglyMeasurable
    · filter_upwards with k
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit := measurePreserving_momentumSplitEquiv
  rw [← hsplit.symm.integral_comp momentumSplitEquiv.symm.measurableEmbedding,
    ← hsplit.symm.integral_comp momentumSplitEquiv.symm.measurableEmbedding]
  rw [integral_prod_symm (fun x : ℝ × (Fin 2 → ℝ) =>
        ((onShellEnergy m hm (momentumSplitEquiv.symm x) + (momentumSplitEquiv.symm x) 0) /
          onShellEnergy m hm (momentumSplitEquiv.symm x) : ℝ) •
          (Complex.exp ((2 * Real.pi * (s * (onShellEnergy m hm (momentumSplitEquiv.symm x) +
            (momentumSplitEquiv.symm x) 0) + y 0 * (momentumSplitEquiv.symm x) 1 +
            y 1 * (momentumSplitEquiv.symm x) 2) : ℝ) * Complex.I) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f (momentumSplitEquiv.symm x))))
      (hsplit.symm.integrable_comp_emb momentumSplitEquiv.symm.measurableEmbedding |>.mpr hdens),
    integral_prod_symm (fun x : ℝ × (Fin 2 → ℝ) =>
        Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm x)
          (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
          lightConeProfile m hm f (momentumSplitEquiv.symm x))
      (hsplit.symm.integrable_comp_emb momentumSplitEquiv.symm.measurableEmbedding |>.mpr hrhs_int)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pperp => ?_)
  dsimp only
  let M2 : ℝ := pperp 0 ^ 2 + pperp 1 ^ 2 + m ^ 2
  have hM2 : 0 < M2 := by positivity
  have hset_zero : ∫ w in (Ioi (0 : ℝ))ᶜ,
      Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
        (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
        lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    have hwnot : ¬ (0 < w) := hw
    rw [momentumSplitEquiv_symm_apply]
    simp [lightConeProfile, hwnot]
  have hcompl : ∫ w : ℝ,
      Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
        (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
        lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp)) =
      ∫ w in Ioi (0 : ℝ),
        Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
          (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
          lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp)) := by
    by_cases hint_w : Integrable (fun w : ℝ =>
        Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
          (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
          lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp))) volume
    · rw [← integral_add_compl measurableSet_Ioi hint_w, hset_zero, add_zero]
    · have hint_Ioi : ¬ IntegrableOn (fun w : ℝ =>
          Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
            (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
            lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp))) (Ioi (0 : ℝ)) volume := by
        intro hIoi
        apply hint_w
        have hIc : IntegrableOn (fun w : ℝ =>
            Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
              (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
              lightConeProfile m hm f (momentumSplitEquiv.symm (w, pperp))) (Ioi (0 : ℝ))ᶜ volume := by
          refine (integrableOn_zero (μ := volume) (s := (Ioi (0 : ℝ))ᶜ)).congr_fun
            (fun w hw => ?_) measurableSet_Ioi.compl
          have hwnot : ¬ (0 < w) := hw
          rw [momentumSplitEquiv_symm_apply]
          simp [lightConeProfile, hwnot]
        have hu := hIoi.union hIc
        simpa [Set.union_compl_self] using hu
      rw [integral_undef hint_w, integral_undef hint_Ioi]
  rw [hcompl, ← lightConeMap_range hM2,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ => (lightConeMap_hasDerivAt hM2 t).hasDerivWithinAt)
      (lightConeMap_strictMono hM2).injective.injOn,
    Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hω_eq : onShellEnergy m hm (momentumSplitEquiv.symm (t, pperp)) = Real.sqrt (t ^ 2 + M2) := by
    rw [momentumSplitEquiv_symm_apply]
    unfold onShellEnergy
    congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs, M2]
    ring
  have hder_pos : 0 < lightConeDeriv M2 t :=
    div_pos (lightConeMap_pos hM2 t) (Real.sqrt_pos.mpr (by positivity))
  rw [abs_of_pos hder_pos, hinner_k, hω_eq]
  simp only [momentumSplitEquiv_symm_apply, lightConeDeriv, lightConeMap, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpos := lightConeMap_pos hM2 t
  have hinv := lightConeMap_inv_eq hM2 t
  unfold lightConeInv at hinv
  unfold lightConeProfile
  change _ = ((Real.sqrt (t ^ 2 + M2) + t) / Real.sqrt (t ^ 2 + M2)) •
    (Complex.exp ((2 * Real.pi * (s * (Real.sqrt (t ^ 2 + M2) + t) + y 0 * pperp 0 + y 1 * pperp 1) : ℝ) *
      Complex.I) •
      (if 0 < lightConeMap M2 t then
        (starRingEnd ℂ) (massShellRestrictionFn m hm f
          (WithLp.toLp 2 ![(lightConeMap M2 t ^ 2 - M2) / (2 * lightConeMap M2 t), pperp 0, pperp 1]))
      else 0))
  rw [if_pos hpos, hinv, smul_eq_mul]

private theorem memLp_fourierInv_of_integrable_memLp {H : Momentum → ℂ}
    (hH1 : Integrable H volume) (hH2 : MemLp H 2 volume) :
    MemLp (FourierTransform.fourierInv H) 2 volume := by
  let g : Lp ℂ 2 (volume : Measure Momentum) :=
    (Lp.fourierTransformₗᵢ Momentum ℂ).symm (hH2.toLp H)
  have hpair : ∀ φ : SchwartzMap Momentum ℂ,
      ∫ ξ : Momentum, φ ξ * (g ξ - FourierTransform.fourierInv H ξ) = 0 := by
    intro φ
    let φbar : SchwartzMap Momentum ℂ :=
      SchwartzMap.postcompCLM (Complex.conjCLE.toContinuousLinearMap) φ
    have hunit : @inner ℂ (Lp ℂ 2 (volume : Measure Momentum)) _ (φbar.toLp 2 volume) g =
        @inner ℂ (Lp ℂ 2 (volume : Measure Momentum)) _
          ((FourierTransform.fourier φbar).toLp 2 volume) (hH2.toLp H) := by
      have h1 := (Lp.fourierTransformₗᵢ Momentum ℂ).inner_map_map (φbar.toLp 2 volume) g
      rw [LinearIsometryEquiv.apply_symm_apply] at h1
      rw [← h1]
      congr 1
      exact SchwartzMap.toLp_fourier_eq φbar
    have hlhs : @inner ℂ (Lp ℂ 2 (volume : Measure Momentum)) _ (φbar.toLp 2 volume) g =
        ∫ ξ : Momentum, φ ξ * g ξ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [φbar.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
      rw [hξ, RCLike.inner_apply, mul_comm]
      have hcc : (starRingEnd ℂ) (φbar ξ) = φ ξ := star_star (φ ξ)
      rw [hcc]
    have hconj_F (k : Momentum) :
        (starRingEnd ℂ) (FourierTransform.fourier φbar k) =
          FourierTransform.fourierInv φ k := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq', Real.fourierInv_eq']
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      have hcc : (starRingEnd ℂ) (φbar ξ) = φ ξ := star_star (φ ξ)
      rw [hcc]
      congr 2
      push_cast
      ring
    have hrhs : @inner ℂ (Lp ℂ 2 (volume : Measure Momentum)) _
        ((FourierTransform.fourier φbar).toLp 2 volume) (hH2.toLp H) =
        ∫ ξ : Momentum, φ ξ * FourierTransform.fourierInv H ξ := by
      rw [L2.inner_def]
      have h1 : (∫ k : Momentum,
          @inner ℂ ℂ _ (((FourierTransform.fourier φbar).toLp 2 volume : Momentum → ℂ) k)
            ((hH2.toLp H : Momentum → ℂ) k)) =
          ∫ k : Momentum, FourierTransform.fourierInv φ k * H k := by
        refine integral_congr_ae ?_
        filter_upwards [(FourierTransform.fourier φbar).coeFn_toLp (p := 2) (by norm_num) volume,
          hH2.coeFn_toLp] with k hk1 hk2
        rw [hk1, hk2, RCLike.inner_apply, mul_comm, hconj_F k]
      rw [h1]
      have hfub : Integrable (fun p : Momentum × Momentum =>
          Complex.exp ((2 * Real.pi * inner ℝ p.2 p.1 : ℝ) * Complex.I) * φ p.2 * H p.1)
          (volume.prod volume) := by
        have hφ1 : Integrable (fun ξ : Momentum => φ ξ) volume := φ.integrable
        refine (hH1.norm.mul_prod hφ1.norm).mono' ?_ ?_
        · have hc : Continuous (fun p : Momentum × Momentum =>
              Complex.exp ((2 * Real.pi * inner ℝ p.2 p.1 : ℝ) * Complex.I) * φ p.2) :=
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_inner.comp
                (continuous_snd.prodMk continuous_fst)))).mul continuous_const)).mul
              (φ.continuous.comp continuous_snd)
          exact hc.aestronglyMeasurable.mul (hH1.aestronglyMeasurable.comp_fst)
        · filter_upwards with p
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
      calc ∫ k : Momentum, FourierTransform.fourierInv φ k * H k
          = ∫ k : Momentum, ∫ ξ : Momentum,
              Complex.exp ((2 * Real.pi * inner ℝ ξ k : ℝ) * Complex.I) * φ ξ * H k := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
            dsimp only
            rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            simp only [smul_eq_mul]
        _ = ∫ ξ : Momentum, ∫ k : Momentum,
              Complex.exp ((2 * Real.pi * inner ℝ ξ k : ℝ) * Complex.I) * φ ξ * H k :=
            integral_integral_swap hfub
        _ = ∫ ξ : Momentum, φ ξ * FourierTransform.fourierInv H ξ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [Real.fourierInv_eq', ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
            dsimp only
            rw [real_inner_comm ξ k, smul_eq_mul]
            ring
    have hint1 : Integrable (fun ξ : Momentum => φ ξ * g ξ) volume := by
      have h := L2.integrable_inner (𝕜 := ℂ) (φbar.toLp 2 volume) g
      refine h.congr ?_
      filter_upwards [φbar.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
      rw [hξ, RCLike.inner_apply, mul_comm]
      have hcc : (starRingEnd ℂ) (φbar ξ) = φ ξ := star_star (φ ξ)
      rw [hcc]
    have hint2 : Integrable (fun ξ : Momentum => φ ξ * FourierTransform.fourierInv H ξ) volume := by
      have hcontF : Continuous (FourierTransform.fourierInv H) :=
        continuous_fourierInv_of_integrable hH1
      have hbdd : ∀ ξ : Momentum, ‖FourierTransform.fourierInv H ξ‖ ≤ ∫ k, ‖H k‖ := fun ξ => by
        rw [Real.fourierInv_eq']
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        dsimp only
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (φ.integrable.norm.mul_const (∫ k, ‖H k‖)).mono'
        (φ.continuous.aestronglyMeasurable.mul hcontF.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbdd ξ) (norm_nonneg _)
    have hsub : (fun ξ : Momentum => φ ξ * (g ξ - FourierTransform.fourierInv H ξ)) =
        fun ξ => φ ξ * g ξ - φ ξ * FourierTransform.fourierInv H ξ :=
      funext fun ξ => mul_sub _ _ _
    rw [hsub, integral_sub hint1 hint2, ← hlhs, ← hrhs, hunit, sub_self]
  let w : Momentum → ℂ := fun ξ => g ξ - FourierTransform.fourierInv H ξ
  have hw_loc : LocallyIntegrable w volume := by
    have hg_loc : LocallyIntegrable (fun ξ : Momentum => g ξ) volume :=
      (Lp.memLp g).locallyIntegrable (by norm_num)
    exact hg_loc.sub (continuous_fourierInv_of_integrable hH1).locallyIntegrable
  let bumps : ℕ → ContDiffBump (0 : Momentum) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hn]
      linarith⟩
  have hconv_zero : ∀ n x₀,
      MeasureTheory.convolution ((bumps n).normed volume) w
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x₀ = 0 := by
    intro n x₀
    let ψ : Momentum → ℂ := fun y => (((bumps n).normed volume (x₀ - y) : ℝ) : ℂ)
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      Complex.ofRealCLM.contDiff.comp
        ((bumps n).contDiff_normed.comp (contDiff_const.sub contDiff_id))
    have hψ_comp : HasCompactSupport ψ := by
      have h1 : HasCompactSupport (fun y : Momentum => (bumps n).normed volume (x₀ - y)) := by
        have hc := (bumps n).hasCompactSupport_normed (μ := volume)
        let hhomeo : Momentum ≃ₜ Momentum :=
          (Homeomorph.neg Momentum).trans (Homeomorph.addLeft x₀)
        have heq : (fun y : Momentum => (bumps n).normed volume (x₀ - y)) =
            ((bumps n).normed volume) ∘ hhomeo := by
          ext y
          simp [hhomeo, sub_eq_add_neg]
        rw [heq]
        exact hc.comp_homeomorph hhomeo
      exact h1.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    let φ : SchwartzMap Momentum ℂ := hψ_comp.toSchwartzMap hψ_smooth
    have hconv_eq : MeasureTheory.convolution ((bumps n).normed volume) w
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x₀ =
        ∫ y : Momentum, φ y * w y := by
      rw [convolution_eq_swap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, φ, HasCompactSupport.toSchwartzMap_toFun, ψ,
        Complex.real_smul]
    rw [hconv_eq]
    exact hpair φ
  have hae_tendsto := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bumps) (l := atTop) (K := 2)
    (by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [bumps, one_div] using h1)
    (Filter.Eventually.of_forall fun n => by
      simp only [bumps]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hn.ne']
      linarith)
    hw_loc
  have hae_eq : (⇑g : Momentum → ℂ) =ᵐ[volume] FourierTransform.fourierInv H := by
    filter_upwards [hae_tendsto] with x₀ hx₀
    simp_rw [hconv_zero] at hx₀
    have h0 : w x₀ = 0 := tendsto_nhds_unique hx₀ tendsto_const_nhds
    exact sub_eq_zero.mp h0
  exact (Lp.memLp g).ae_eq hae_eq

private def complexPhaseIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K : α → Fin 4 → ℝ) (g : α → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ∫ a, Complex.exp ((∑ μi : Fin 4, x μi * K a μi : ℝ) * Complex.I) * g a ∂μ

private theorem hasFDerivAt_complexPhaseIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K : α → Fin 4 → ℝ} {g : α → ℂ}
    (hK : ∀ μi : Fin 4, Measurable (fun a => K a μi))
    (hg : Integrable g μ)
    (hKg : Integrable (fun a => (∑ μi : Fin 4, |K a μi|) * ‖g a‖) μ)
    (x : Fin 4 → ℝ) :
    HasFDerivAt (complexPhaseIntegral μ K g)
      (∑ c : Fin 4,
        (ContinuousLinearMap.proj c : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
          (complexPhaseIntegral μ K (fun a => ((K a c : ℝ) : ℂ) * Complex.I * g a) x)) x := by
  let F : (Fin 4 → ℝ) → α → ℂ := fun z a =>
    Complex.exp ((∑ μi : Fin 4, z μi * K a μi : ℝ) * Complex.I) * g a
  let F' : (Fin 4 → ℝ) → α → ((Fin 4 → ℝ) →L[ℝ] ℂ) := fun z a =>
    (Complex.exp ((∑ μi : Fin 4, z μi * K a μi : ℝ) * Complex.I) * g a * Complex.I) •
      (Complex.ofRealCLM.comp
        (∑ μi : Fin 4, K a μi • (ContinuousLinearMap.proj μi : (Fin 4 → ℝ) →L[ℝ] ℝ)))
  let bound : α → ℝ := fun a => (∑ μi : Fin 4, |K a μi|) * ‖g a‖
  have hexp_meas : ∀ z : Fin 4 → ℝ, Measurable (fun a =>
      Complex.exp ((∑ μi : Fin 4, z μi * K a μi : ℝ) * Complex.I)) := fun z =>
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_sum Finset.univ fun μi _ => measurable_const.mul (hK μi))).mul
        measurable_const)
  have hF_meas : ∀ z : Fin 4 → ℝ, AEStronglyMeasurable (F z) μ := fun z =>
    (hexp_meas z).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hF_int : Integrable (F x) μ := by
    refine hg.norm.mono' (hF_meas x) ?_
    filter_upwards with a
    simp only [F, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    have hs : AEStronglyMeasurable (fun a =>
        Complex.exp ((∑ μi : Fin 4, x μi * K a μi : ℝ) * Complex.I) * g a * Complex.I) μ :=
      ((hexp_meas x).aestronglyMeasurable.mul hg.aestronglyMeasurable).mul
        aestronglyMeasurable_const
    have hclm1 : AEStronglyMeasurable (fun a =>
        ∑ μi : Fin 4, K a μi • (ContinuousLinearMap.proj μi : (Fin 4 → ℝ) →L[ℝ] ℝ)) μ :=
      (Finset.measurable_sum Finset.univ fun μi _ =>
        (continuous_id.smul (continuous_const : Continuous fun _ : ℝ =>
          (ContinuousLinearMap.proj μi : (Fin 4 → ℝ) →L[ℝ] ℝ))).measurable.comp (hK μi)).aestronglyMeasurable
    have hclm2 : AEStronglyMeasurable (fun a =>
        Complex.ofRealCLM.comp
          (∑ μi : Fin 4, K a μi • (ContinuousLinearMap.proj μi : (Fin 4 → ℝ) →L[ℝ] ℝ))) μ :=
      (ContinuousLinearMap.compL ℝ (Fin 4 → ℝ) ℝ ℂ Complex.ofRealCLM).continuous.comp_aestronglyMeasurable hclm1
    exact hs.smul hclm2
  have h_le : ∀ z a, ‖F' z a‖ ≤ bound a := by
    intro z a
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)) fun v => ?_
    simp only [F', smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsum_le : |∑ μi : Fin 4, K a μi * v μi| ≤ (∑ μi : Fin 4, |K a μi|) * ‖v‖ := by
      calc |∑ μi : Fin 4, K a μi * v μi|
          ≤ ∑ μi : Fin 4, |K a μi * v μi| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ μi : Fin 4, |K a μi| * ‖v‖ := by
            refine Finset.sum_le_sum fun μi _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v μi) (abs_nonneg _)
        _ = (∑ μi : Fin 4, |K a μi|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    calc ‖g a‖ * |∑ μi : Fin 4, K a μi * v μi|
        ≤ ‖g a‖ * ((∑ μi : Fin 4, |K a μi|) * ‖v‖) := by gcongr
      _ = bound a * ‖v‖ := by simp only [bound]; ring
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (Filter.Eventually.of_forall fun a z _ => h_le z a)
    hKg
    (Filter.Eventually.of_forall fun a z _ => hasFDerivAt_phase_mul K g a z)
  have hclm_eq : (∑ c : Fin 4,
      (ContinuousLinearMap.proj c : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
        (complexPhaseIntegral μ K (fun a => ((K a c : ℝ) : ℂ) * Complex.I * g a) x)) =
      ∫ a, F' x a ∂μ := by
    ext v
    have hF'_int : Integrable (F' x) μ :=
      hKg.mono' hF'_meas (Filter.Eventually.of_forall fun a => h_le x a)
    rw [ContinuousLinearMap.integral_apply hF'_int v]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hterm_int : ∀ c : Fin 4,
        Integrable (fun a => v c • (Complex.exp ((∑ μi : Fin 4, x μi * K a μi : ℝ) * Complex.I) *
          (((K a c : ℝ) : ℂ) * Complex.I * g a))) μ := by
      intro c
      have hm : AEStronglyMeasurable (fun a =>
          Complex.exp ((∑ μi : Fin 4, x μi * K a μi : ℝ) * Complex.I) *
            (((K a c : ℝ) : ℂ) * Complex.I * g a)) μ :=
        (hexp_meas x).aestronglyMeasurable.mul
          (((Complex.continuous_ofReal.measurable.comp (hK c)).aestronglyMeasurable.mul
            aestronglyMeasurable_const).mul hg.aestronglyMeasurable)
      refine Integrable.smul (v c) (hKg.mono' hm ?_)
      filter_upwards with a
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hle : |K a c| ≤ ∑ μi : Fin 4, |K a μi| :=
        Finset.single_le_sum (f := fun μi => |K a μi|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hsum_eq : ∑ c : Fin 4, v c • complexPhaseIntegral μ K (fun a => ((K a c : ℝ) : ℂ) * Complex.I * g a) x =
        ∫ a, ∑ c : Fin 4, v c • (Complex.exp ((∑ μi : Fin 4, x μi * K a μi : ℝ) * Complex.I) *
          (((K a c : ℝ) : ℂ) * Complex.I * g a)) ∂μ := by
      rw [integral_finsetSum Finset.univ fun c _ => hterm_int c]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_smul]
      rfl
    rw [hsum_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    simp only [F', smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hclm_eq]
  exact hd

private theorem pd_real_complexPhaseIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K : α → Fin 4 → ℝ} {g : α → ℂ}
    (hK : ∀ μi : Fin 4, Measurable (fun a => K a μi))
    (hg : Integrable g μ)
    (hKg : Integrable (fun a => (∑ μi : Fin 4, |K a μi|) * ‖g a‖) μ)
    (c : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun z => (complexPhaseIntegral μ K g z).re) x ∧
    pd c (fun z => (complexPhaseIntegral μ K g z).re) x =
      (complexPhaseIntegral μ K (fun a => ((K a c : ℝ) : ℂ) * Complex.I * g a) x).re := by
  have hfd : HasFDerivAt (fun z => (complexPhaseIntegral μ K g z).re)
      (Complex.reCLM.comp (∑ μi : Fin 4,
        (ContinuousLinearMap.proj μi : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
          (complexPhaseIntegral μ K (fun a => ((K a μi : ℝ) : ℂ) * Complex.I * g a) x))) x :=
    Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_complexPhaseIntegral hK hg hKg x)
  refine ⟨hfd.differentiableAt, ?_⟩
  unfold pd
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Complex.reCLM_apply]

private theorem pd_pd_real_complexPhaseIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K : α → Fin 4 → ℝ} {g : α → ℂ}
    (hK : ∀ μi : Fin 4, Measurable (fun a => K a μi))
    (hg : Integrable g μ)
    (hKg : Integrable (fun a => (∑ μi : Fin 4, |K a μi|) * ‖g a‖) μ)
    (hK2g : Integrable (fun a => (∑ μi : Fin 4, |K a μi|) ^ 2 * ‖g a‖) μ)
    (c d : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (pd d (fun z => (complexPhaseIntegral μ K g z).re)) x ∧
    pd c (pd d (fun z => (complexPhaseIntegral μ K g z).re)) x =
      (complexPhaseIntegral μ K (fun a =>
        ((K a c : ℝ) : ℂ) * Complex.I * (((K a d : ℝ) : ℂ) * Complex.I * g a)) x).re := by
  have hfun : pd d (fun z => (complexPhaseIntegral μ K g z).re) =
      fun z => (complexPhaseIntegral μ K (fun a => ((K a d : ℝ) : ℂ) * Complex.I * g a) z).re :=
    funext fun z => (pd_real_complexPhaseIntegral hK hg hKg d z).2
  have hg1 : Integrable (fun a => ((K a d : ℝ) : ℂ) * Complex.I * g a) μ := by
    have hm : AEStronglyMeasurable (fun a => ((K a d : ℝ) : ℂ) * Complex.I * g a) μ :=
      ((Complex.continuous_ofReal.measurable.comp (hK d)).aestronglyMeasurable.mul
        aestronglyMeasurable_const).mul hg.aestronglyMeasurable
    refine hKg.mono' hm ?_
    filter_upwards with a
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun μi => |K a μi|) (fun _ _ => abs_nonneg _) (Finset.mem_univ d))
      (norm_nonneg _)
  have hKg1 : Integrable (fun a => (∑ μi : Fin 4, |K a μi|) *
      ‖((K a d : ℝ) : ℂ) * Complex.I * g a‖) μ := by
    have hm : AEStronglyMeasurable (fun a => (∑ μi : Fin 4, |K a μi|) *
        ‖((K a d : ℝ) : ℂ) * Complex.I * g a‖) μ :=
      (Finset.measurable_sum Finset.univ fun μi _ => (hK μi).abs).aestronglyMeasurable.mul
        hg1.aestronglyMeasurable.norm
    refine hK2g.mono' hm ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)),
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hle : |K a d| ≤ ∑ μi : Fin 4, |K a μi| :=
      Finset.single_le_sum (f := fun μi => |K a μi|) (fun _ _ => abs_nonneg _) (Finset.mem_univ d)
    have hsum_nn : 0 ≤ ∑ μi : Fin 4, |K a μi| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc (∑ μi : Fin 4, |K a μi|) * (|K a d| * ‖g a‖)
        = ((∑ μi : Fin 4, |K a μi|) * |K a d|) * ‖g a‖ := by ring
      _ ≤ ((∑ μi : Fin 4, |K a μi|) * (∑ μi : Fin 4, |K a μi|)) * ‖g a‖ := by gcongr
      _ = (∑ μi : Fin 4, |K a μi|) ^ 2 * ‖g a‖ := by ring
  rw [hfun]
  exact pd_real_complexPhaseIntegral hK hg1 hKg1 c x

private def xSp (x : Fin 4 → ℝ) : Momentum := WithLp.toLp 2 ![x 1, x 2, x 3]

private theorem exists_coord_inner_eq_norm {x : Fin 4 → ℝ} (hx0 : x 0 = 0) :
    ∃ j : Fin 3, |inner ℝ (xSp x) (EuclideanSpace.single j (1 : ℝ))| = ‖x‖ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun i => |x i|)
    Finset.univ_nonempty
  have hnorm_eq : ‖x‖ = |x i₀| := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i
      simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm x i₀
  have hinner_j (j : Fin 3) : inner ℝ (xSp x) (EuclideanSpace.single j (1 : ℝ)) = x j.succ := by
    rw [EuclideanSpace.inner_single_right, one_mul]
    fin_cases j <;> simp [xSp]
  fin_cases i₀
  · dsimp only at hnorm_eq
    have h0eq : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    rw [h0eq] at hnorm_eq
    refine ⟨0, ?_⟩
    rw [hinner_j 0, hnorm_eq, hx0, abs_zero]
    have hle : |x 1| ≤ |x 0| := hi₀ 1 (Finset.mem_univ 1)
    rw [hx0, abs_zero] at hle
    exact le_antisymm hle (abs_nonneg _)
  · dsimp only at hnorm_eq; exact ⟨0, by rw [hinner_j 0, hnorm_eq]; rfl⟩
  · dsimp only at hnorm_eq; exact ⟨1, by rw [hinner_j 1, hnorm_eq]; rfl⟩
  · dsimp only at hnorm_eq; exact ⟨2, by rw [hinner_j 2, hnorm_eq]; rfl⟩

private def dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) (g : Momentum → F) (u : Momentum) : F :=
  fderiv ℝ g u v

private theorem dirDeriv_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Momentum} (hU : IsOpen U) (v : Momentum) {g : Momentum → F}
    (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (dirDeriv v g) U :=
  (ContinuousLinearMap.apply ℝ F v).contDiff.comp_contDiffOn
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hg).2

private theorem dirDeriv_iterate_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Momentum} (hU : IsOpen U) (v : Momentum) {g : Momentum → F}
    (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ContDiffOn ℝ ∞ ((dirDeriv v)^[n] g) U := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ']
    exact dirDeriv_contDiffOn hU v ih

private theorem dirDeriv_iterate_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) {g : Momentum → F} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ ((dirDeriv v)^[n] g) := by
  rw [← contDiffOn_univ] at hg ⊢
  exact dirDeriv_iterate_contDiffOn isOpen_univ v hg n

private theorem dirDeriv_congr_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Momentum} (hU : IsOpen U) (v : Momentum) {f g : Momentum → F}
    (h : ∀ w ∈ U, f w = g w) {u : Momentum} (hu : u ∈ U) :
    dirDeriv v f u = dirDeriv v g u := by
  have heq : f =ᶠ[𝓝 u] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hu) h
  unfold dirDeriv
  rw [heq.fderiv_eq]

private theorem dirDeriv_iterate_congr_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Momentum} (hU : IsOpen U) (v : Momentum) {f g : Momentum → F}
    (h : ∀ w ∈ U, f w = g w) (n : ℕ) {u : Momentum} (hu : u ∈ U) :
    (dirDeriv v)^[n] f u = (dirDeriv v)^[n] g u := by
  induction n generalizing u with
  | zero => exact h u hu
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact dirDeriv_congr_open hU v (fun w hw => ih hw) hu

private theorem dirDeriv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) (c : F) (u : Momentum) :
    dirDeriv v (fun _ => c) u = 0 := by
  unfold dirDeriv
  rw [fderiv_fun_const]
  rfl

private theorem dirDeriv_iterate_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) (c : F) {n : ℕ} (hn : 1 ≤ n) (u : Momentum) :
    (dirDeriv v)^[n] (fun _ => c) u = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k generalizing u with
  | zero => exact dirDeriv_const v c u
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (dirDeriv v)^[k + 1] (fun _ => c) = fun _ => (0 : F) := funext fun w => ih w
    rw [hfun]
    exact dirDeriv_const v 0 u

private theorem dirDeriv_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) {f g : Momentum → F} {u : Momentum}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    dirDeriv v (fun w => f w + g w) u = dirDeriv v f u + dirDeriv v g u := by
  have h : HasFDerivAt (fun w => f w + g w) (fderiv ℝ f u + fderiv ℝ g u) u :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  unfold dirDeriv
  rw [h.fderiv, add_apply]

private theorem dirDeriv_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) {f : Momentum → F} {u : Momentum} :
    dirDeriv v (fun w => -f w) u = -dirDeriv v f u := by
  unfold dirDeriv
  rw [fderiv_fun_neg]
  rfl

private theorem dirDeriv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) {f g : Momentum → F} {u : Momentum}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    dirDeriv v (fun w => f w - g w) u = dirDeriv v f u - dirDeriv v g u := by
  have h : HasFDerivAt (fun w => f w - g w) (fderiv ℝ f u - fderiv ℝ g u) u :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  unfold dirDeriv
  rw [h.fderiv, sub_apply]

private theorem dirDeriv_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) (c : ℝ) {f : Momentum → F} {u : Momentum} (hf : DifferentiableAt ℝ f u) :
    dirDeriv v (fun w => c • f w) u = c • dirDeriv v f u := by
  have h : HasFDerivAt (fun w => c • f w) (c • fderiv ℝ f u) u :=
    hf.hasFDerivAt.const_smul c
  unfold dirDeriv
  rw [h.fderiv, smul_apply]

private theorem dirDeriv_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) (s : Finset ι) {f : ι → Momentum → F} {u : Momentum}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) u) :
    dirDeriv v (fun w => ∑ i ∈ s, f i w) u = ∑ i ∈ s, dirDeriv v (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dirDeriv_const]
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    rw [dirDeriv_add v (hf a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem dirDeriv_mul {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (v : Momentum) {f g : Momentum → 𝕜} {u : Momentum}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    dirDeriv v (fun w => f w * g w) u = dirDeriv v f u * g u + f u * dirDeriv v g u := by
  have h : HasFDerivAt (fun w => f w * g w) (f u • fderiv ℝ g u + g u • fderiv ℝ f u) u :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold dirDeriv
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, add_comm, mul_comm]

private theorem dirDeriv_iterate_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Momentum} (hU : IsOpen U) (v : Momentum) {f g : Momentum → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) {u : Momentum} (hu : u ∈ U) :
    (dirDeriv v)^[n] (fun w => f w + g w) u = (dirDeriv v)^[n] f u + (dirDeriv v)^[n] g u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [dirDeriv_congr_open hU v (fun w hw => ih hw) hu]
    exact dirDeriv_add v
      (((dirDeriv_iterate_contDiffOn hU v hf n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu))
      (((dirDeriv_iterate_contDiffOn hU v hg n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu))

private theorem dirDeriv_iterate_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) (f : Momentum → F) (n : ℕ) (u : Momentum) :
    (dirDeriv v)^[n] (fun w => -f w) u = -(dirDeriv v)^[n] f u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (dirDeriv v)^[n] (fun w => -f w) = fun w => -(dirDeriv v)^[n] f w := funext ih
    rw [hfun, dirDeriv_neg]

private theorem dirDeriv_iterate_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Momentum} (hU : IsOpen U) (v : Momentum) {f g : Momentum → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) {u : Momentum} (hu : u ∈ U) :
    (dirDeriv v)^[n] (fun w => f w - g w) u = (dirDeriv v)^[n] f u - (dirDeriv v)^[n] g u := by
  have heq : (fun w => f w - g w) = fun w => f w + (-g w) := funext fun w => sub_eq_add_neg _ _
  rw [heq, dirDeriv_iterate_add hU v hf hg.neg n hu, dirDeriv_iterate_neg, sub_eq_add_neg]

private theorem dirDeriv_iterate_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Momentum} (hU : IsOpen U) (v : Momentum) (c : ℝ) {f : Momentum → F}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {u : Momentum} (hu : u ∈ U) :
    (dirDeriv v)^[n] (fun w => c • f w) u = c • (dirDeriv v)^[n] f u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [dirDeriv_congr_open hU v (fun w hw => ih hw) hu]
    exact dirDeriv_const_smul v c
      (((dirDeriv_iterate_contDiffOn hU v hf n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu))

private theorem dirDeriv_iterate_ofReal {U : Set Momentum} (hU : IsOpen U) (v : Momentum)
    {f : Momentum → ℝ} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {u : Momentum} (hu : u ∈ U) :
    (dirDeriv v)^[n] (fun w => (f w : ℂ)) u = (((dirDeriv v)^[n] f u : ℝ) : ℂ) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcongr : dirDeriv v ((dirDeriv v)^[n] (fun w => (f w : ℂ))) u =
        dirDeriv v (fun w => (((dirDeriv v)^[n] f w : ℝ) : ℂ)) u :=
      dirDeriv_congr_open hU v (fun w hw => ih hw) hu
    rw [hcongr]
    have hd : DifferentiableAt ℝ ((dirDeriv v)^[n] f) u :=
      ((dirDeriv_iterate_contDiffOn hU v hf n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
    have hcomp : HasFDerivAt (fun w => (((dirDeriv v)^[n] f w : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ ((dirDeriv v)^[n] f) u)) u :=
      Complex.ofRealCLM.hasFDerivAt.comp u hd.hasFDerivAt
    change fderiv ℝ (fun w => (((dirDeriv v)^[n] f w : ℝ) : ℂ)) u v = _
    rw [hcomp.fderiv]
    rfl

private theorem dirDeriv_iterate_conj {U : Set Momentum} (hU : IsOpen U) (v : Momentum)
    {f : Momentum → ℂ} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {u : Momentum} (hu : u ∈ U) :
    (dirDeriv v)^[n] (fun w => (starRingEnd ℂ) (f w)) u = (starRingEnd ℂ) ((dirDeriv v)^[n] f u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcongr : dirDeriv v ((dirDeriv v)^[n] (fun w => (starRingEnd ℂ) (f w))) u =
        dirDeriv v (fun w => (starRingEnd ℂ) ((dirDeriv v)^[n] f w)) u :=
      dirDeriv_congr_open hU v (fun w hw => ih hw) hu
    rw [hcongr]
    have hd : DifferentiableAt ℝ ((dirDeriv v)^[n] f) u :=
      ((dirDeriv_iterate_contDiffOn hU v hf n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
    have hcomp : HasFDerivAt (fun w => (starRingEnd ℂ) ((dirDeriv v)^[n] f w))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ ((dirDeriv v)^[n] f) u)) u :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp u hd.hasFDerivAt
    change fderiv ℝ (fun w => (starRingEnd ℂ) ((dirDeriv v)^[n] f w)) u v = _
    rw [hcomp.fderiv]
    rfl

private theorem dirDeriv_iterate_comp_add_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v q : Momentum) {f : Momentum → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (u : Momentum) :
    (dirDeriv v)^[n] (fun w => f (q + w)) u = (dirDeriv v)^[n] f (q + u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (dirDeriv v)^[n] (fun w => f (q + w)) = fun w => (dirDeriv v)^[n] f (q + w) := funext ih
    rw [hfun]
    have hd : DifferentiableAt ℝ ((dirDeriv v)^[n] f) (q + u) :=
      ((dirDeriv_iterate_contDiff v hf n).differentiable (by simp)) (q + u)
    have hcomp : HasFDerivAt (fun w => (dirDeriv v)^[n] f (q + w))
        ((fderiv ℝ ((dirDeriv v)^[n] f) (q + u)).comp (ContinuousLinearMap.id ℝ Momentum)) u :=
      hd.hasFDerivAt.comp u ((hasFDerivAt_id u).const_add q)
    change fderiv ℝ (fun w => (dirDeriv v)^[n] f (q + w)) u v = _
    rw [hcomp.fderiv]
    rfl

private theorem dirDeriv_iterate_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Momentum) (R : ℝ) {f : Momentum → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (u : Momentum) :
    (dirDeriv v)^[n] (fun w => f (R • w)) u = (R ^ n) • ((dirDeriv v)^[n] f (R • u)) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (dirDeriv v)^[n] (fun w => f (R • w)) =
        fun w => (R ^ n) • ((dirDeriv v)^[n] f (R • w)) := funext ih
    rw [hfun]
    have hd : DifferentiableAt ℝ ((dirDeriv v)^[n] f) (R • u) :=
      ((dirDeriv_iterate_contDiff v hf n).differentiable (by simp)) (R • u)
    have hcomp : HasFDerivAt (fun w => (dirDeriv v)^[n] f (R • w))
        ((fderiv ℝ ((dirDeriv v)^[n] f) (R • u)).comp (R • ContinuousLinearMap.id ℝ Momentum)) u :=
      hd.hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul R)
    rw [dirDeriv_const_smul v (R ^ n) hcomp.differentiableAt]
    change R ^ n • fderiv ℝ (fun w => (dirDeriv v)^[n] f (R • w)) u v = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_succ]
    rfl

private theorem dirDeriv_iterate_mul {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {U : Set Momentum} (hU : IsOpen U) (v : Momentum) {f g : Momentum → 𝕜}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) {u : Momentum} (hu : u ∈ U) :
    (dirDeriv v)^[n] (fun w => f w * g w) u =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (Nat.choose n ij.1 : ℝ) • ((dirDeriv v)^[ij.1] f u * (dirDeriv v)^[ij.2] g u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hcongr : ∀ w ∈ U, (dirDeriv v)^[n] (fun z => f z * g z) w =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) • ((dirDeriv v)^[k] f w * (dirDeriv v)^[n - k] g w) := fun w hw => by
      rw [ih hw]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun ij => (Nat.choose n ij.1 : ℝ) • ((dirDeriv v)^[ij.1] f w * (dirDeriv v)^[ij.2] g w)) n
    rw [dirDeriv_congr_open hU v hcongr hu]
    have hdiff_f (k : ℕ) : DifferentiableAt ℝ ((dirDeriv v)^[k] f) u :=
      ((dirDeriv_iterate_contDiffOn hU v hf k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
    have hdiff_g (k : ℕ) : DifferentiableAt ℝ ((dirDeriv v)^[k] g) u :=
      ((dirDeriv_iterate_contDiffOn hU v hg k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
    have hdiff_term : ∀ k ∈ Finset.range (n + 1),
        DifferentiableAt ℝ (fun w => (Nat.choose n k : ℝ) • ((dirDeriv v)^[k] f w * (dirDeriv v)^[n - k] g w)) u :=
      fun k _ => (((hdiff_f k).hasFDerivAt.mul (hdiff_g (n - k)).hasFDerivAt).const_smul (Nat.choose n k : ℝ)).differentiableAt
    rw [dirDeriv_sum v (Finset.range (n + 1)) hdiff_term]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        dirDeriv v (fun w => (Nat.choose n k : ℝ) • ((dirDeriv v)^[k] f w * (dirDeriv v)^[n - k] g w)) u =
        (Nat.choose n k : ℝ) • ((dirDeriv v)^[k + 1] f u * (dirDeriv v)^[n - k] g u) +
        (Nat.choose n k : ℝ) • ((dirDeriv v)^[k] f u * (dirDeriv v)^[n - k + 1] g u) := fun k _ => by
      have hm : DifferentiableAt ℝ (fun w => (dirDeriv v)^[k] f w * (dirDeriv v)^[n - k] g w) u :=
        ((hdiff_f k).hasFDerivAt.mul (hdiff_g (n - k)).hasFDerivAt).differentiableAt
      rw [dirDeriv_const_smul v (Nat.choose n k : ℝ) hm,
        dirDeriv_mul v (hdiff_f k) (hdiff_g (n - k)), smul_add]
      simp only [Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => (Nat.choose (n + 1) ij.1 : ℝ) • ((dirDeriv v)^[ij.1] f u * (dirDeriv v)^[ij.2] g u)) (n + 1)]
    let A : ℕ → 𝕜 := fun k => (dirDeriv v)^[k] f u
    let B : ℕ → 𝕜 := fun k => (dirDeriv v)^[k] g u
    change (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (A (k + 1) * B (n - k))) +
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (A k * B (n - k + 1))) =
      ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℝ) • (A k * B (n + 1 - k))
    rw [Finset.sum_range_succ' _ (n + 1)]
    have hsucc : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose (n + 1) (k + 1) : ℝ) • (A (k + 1) * B (n + 1 - (k + 1))) =
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) • (A (k + 1) * B (n - k))) +
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) • (A (k + 1) * B (n - k))) := by
      have h1 : ∀ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℝ) • (A (k + 1) * B (n + 1 - (k + 1))) =
          (Nat.choose n k : ℝ) • (A (k + 1) * B (n - k)) +
          (Nat.choose n (k + 1) : ℝ) • (A (k + 1) * B (n - k)) := fun k _ => by
        rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, Nat.succ_sub_succ_eq_sub]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
        Finset.sum_range_succ (fun k => (Nat.choose n (k + 1) : ℝ) • (A (k + 1) * B (n - k))) n,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_smul, add_zero]
    rw [hsucc, Finset.sum_range_succ' (fun k => (Nat.choose n k : ℝ) • (A k * B (n - k + 1))) n]
    have h2 : ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) • (A (k + 1) * B (n - (k + 1) + 1)) =
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) • (A (k + 1) * B (n - k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [show n - (k + 1) + 1 = n - k by omega]
    rw [h2]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_smul]
    abel

private theorem dirDeriv_iterate_eq_iteratedFDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : Momentum) {f : Momentum → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (u : Momentum) :
    (dirDeriv v)^[n] f u = iteratedFDeriv ℝ n f u (fun _ => v) := by
  induction n generalizing u with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) u :=
      (hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n))) u
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hfun : (dirDeriv v)^[n] f = fun y => iteratedFDeriv ℝ n f y (Fin.tail (fun _ : Fin (n + 1) => v)) :=
      funext fun y => ih y
    rw [hfun]
    rfl

private theorem norm_dirDeriv_iterate_le_iteratedFDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : Momentum} (hv : ‖v‖ ≤ 1) {f : Momentum → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (u : Momentum) :
    ‖(dirDeriv v)^[n] f u‖ ≤ ‖iteratedFDeriv ℝ n f u‖ := by
  rw [dirDeriv_iterate_eq_iteratedFDeriv v hf n u]
  calc ‖iteratedFDeriv ℝ n f u (fun _ => v)‖
      ≤ ‖iteratedFDeriv ℝ n f u‖ * ∏ _i : Fin n, ‖v‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ n f u‖ * ‖v‖ ^ n := by simp
    _ ≤ ‖iteratedFDeriv ℝ n f u‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg v) hv
    _ = ‖iteratedFDeriv ℝ n f u‖ := mul_one _

private theorem norm_integral_phase_mul_le_dirDeriv {h : Momentum → ℂ} (hh : ContDiff ℝ ∞ h)
    (xSp v : Momentum) (n : ℕ)
    (hint : ∀ k ≤ n, Integrable ((dirDeriv v)^[k] h) volume) :
    (2 * Real.pi * |inner ℝ xSp v|) ^ n *
      ‖∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ xSp u : ℝ) * Complex.I) * h u‖ ≤
      ∫ u : Momentum, ‖(dirDeriv v)^[n] h u‖ := by
  let E : Momentum → ℂ := fun u =>
    Complex.exp ((2 * Real.pi * inner ℝ xSp u : ℝ) * Complex.I)
  have hE_fderiv (u : Momentum) :
      HasFDerivAt E
        (((E u * Complex.I) • Complex.ofRealCLM).comp ((2 * Real.pi) • innerSL ℝ xSp)) u := by
    let L : Momentum →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ xSp
    have hL : ∀ w, 2 * Real.pi * inner ℝ xSp w = L w := fun w => by
      simp [L]
    have h1 : HasFDerivAt (fun w => ((L w : ℝ) : ℂ) * Complex.I)
        (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp
          (Complex.ofRealCLM.comp L)) u := by
      have hmul : HasFDerivAt (fun w : ℂ => w * Complex.I)
          ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ) (L u : ℂ) := by
        have hfun : (fun w : ℂ => w * Complex.I) =
            ⇑((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ) :=
          funext fun w => by simp [mul_comm]
        rw [hfun]
        exact ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
      exact hmul.comp u (Complex.ofRealCLM.hasFDerivAt.comp u L.hasFDerivAt)
    have hexp := ((Complex.hasDerivAt_exp (((L u : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp u h1
    have hfn : E = fun w => Complex.exp (((L w : ℝ) : ℂ) * Complex.I) := funext fun w => by
      simp only [E, hL]
    have hclm : (((E u * Complex.I) • Complex.ofRealCLM).comp ((2 * Real.pi) • innerSL ℝ xSp)) =
        (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (((L u : ℝ) : ℂ) * Complex.I)))).comp
          (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp (Complex.ofRealCLM.comp L)) := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, E, L, innerSL_apply_apply]
      ring
    rw [hclm, hfn]
    exact hexp
  have hE_dir (u : Momentum) :
      fderiv ℝ E u v = ((2 * Real.pi * inner ℝ xSp v : ℝ) : ℂ) * Complex.I * E u := by
    rw [(hE_fderiv u).fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (innerSL ℝ xSp).continuous)).mul continuous_const)
  have hstep : ∀ k, k < n →
      (2 * Real.pi * |inner ℝ xSp v|) *
        ‖∫ u : Momentum, E u * (dirDeriv v)^[k] h u‖ =
      ‖∫ u : Momentum, E u * (dirDeriv v)^[k + 1] h u‖ := by
    intro k hk
    let f : Momentum → ℂ := (dirDeriv v)^[k] h
    have hf_smooth : ContDiff ℝ ∞ f := dirDeriv_iterate_contDiff v hh k
    have hf0 : Integrable f volume := hint k hk.le
    have hf1 : Integrable (fun u => fderiv ℝ f u v) volume := by
      have h1 := hint (k + 1) hk
      rwa [Function.iterate_succ'] at h1
    have hmul_int {φ : Momentum → ℂ} (hφ : Integrable φ volume) :
        Integrable (fun u => φ u * E u) volume := by
      refine hφ.norm.mono' (hφ.aestronglyMeasurable.mul hE_cont.aestronglyMeasurable) ?_
      filter_upwards with u
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfg : Integrable (fun u => f u * E u) volume := hmul_int hf0
    have hf'g : Integrable (fun u => fderiv ℝ f u v * E u) volume := hmul_int hf1
    have hfg' : Integrable (fun u => f u * fderiv ℝ E u v) volume := by
      have heq : (fun u => f u * fderiv ℝ E u v) =
          fun u => (((2 * Real.pi * inner ℝ xSp v : ℝ) : ℂ) * Complex.I) * (f u * E u) :=
        funext fun u => by rw [hE_dir u]; ring
      rw [heq]
      exact hfg.const_mul _
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hf'g hfg' hfg
      (fun u _ => (hf_smooth.differentiable (by simp)) u)
      (fun u _ => (hE_fderiv u).differentiableAt)
    have hlhs : ∫ u, f u * fderiv ℝ E u v =
        (((2 * Real.pi * inner ℝ xSp v : ℝ) : ℂ) * Complex.I) * ∫ u, E u * f u := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [hE_dir u]; ring
    have hrhs : ∫ u, fderiv ℝ f u v * E u = ∫ u, E u * (dirDeriv v)^[k + 1] h u := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Function.iterate_succ_apply']
      exact mul_comm _ _
    rw [hlhs, hrhs] at hibp
    have hnorm := congrArg norm hibp
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), norm_neg] at hnorm
    exact hnorm
  have heq_pow : (2 * Real.pi * |inner ℝ xSp v|) ^ n *
      ‖∫ u : Momentum, E u * h u‖ = ‖∫ u : Momentum, E u * (dirDeriv v)^[n] h u‖ := by
    suffices ∀ m ≤ n, (2 * Real.pi * |inner ℝ xSp v|) ^ m *
        ‖∫ u : Momentum, E u * h u‖ = ‖∫ u : Momentum, E u * (dirDeriv v)^[m] h u‖ from
      this n le_rfl
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih (Nat.le_of_succ_le hm), hstep m hm]
  rw [heq_pow]
  calc ‖∫ u : Momentum, E u * (dirDeriv v)^[n] h u‖
      ≤ ∫ u : Momentum, ‖E u * (dirDeriv v)^[n] h u‖ := norm_integral_le_integral_norm _
    _ = ∫ u : Momentum, ‖(dirDeriv v)^[n] h u‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private def PolyDerivBound {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (N : ℕ) (F : Momentum → Momentum → 𝕜) : Prop :=
  (∀ q, ContDiff ℝ ∞ (F q)) ∧
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n ≤ N, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ q u : Momentum,
    ‖(dirDeriv v)^[n] (F q) u‖ ≤ C * (1 + ‖q‖) ^ k * (1 + ‖u‖) ^ k

private theorem polyDerivBound_mono {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {F : Momentum → Momentum → 𝕜} (hF : PolyDerivBound N₂ F) :
    PolyDerivBound N₁ F := by
  rcases hF with ⟨hs, k, C, hC, hb⟩
  exact ⟨hs, k, C, hC, fun n hn => hb n (hn.trans hN)⟩

private theorem polyDerivBound_const {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (N : ℕ) (c : 𝕜) : PolyDerivBound N (fun _ _ => c) := by
  refine ⟨fun _ => contDiff_const, 0, ‖c‖, norm_nonneg c, fun n _ v _ q u => ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [dirDeriv_iterate_const v c (Nat.succ_pos n) u, norm_zero]
    positivity

private theorem polyDerivBound_of_q_only {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (N : ℕ) {c : Momentum → 𝕜} (hc : ∃ k C, 0 ≤ C ∧ ∀ q : Momentum, ‖c q‖ ≤ C * (1 + ‖q‖) ^ k) :
    PolyDerivBound N (fun q _ => c q) := by
  rcases hc with ⟨k, C, hC, hb⟩
  refine ⟨fun _ => contDiff_const, k, C, hC, fun n _ v _ q u => ?_⟩
  cases n with
  | zero =>
    have h1 : (1 : ℝ) ≤ (1 + ‖u‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg u])
    calc ‖c q‖ ≤ C * (1 + ‖q‖) ^ k := hb q
      _ = C * (1 + ‖q‖) ^ k * 1 := (mul_one _).symm
      _ ≤ C * (1 + ‖q‖) ^ k * (1 + ‖u‖) ^ k := by gcongr
  | succ n =>
    rw [dirDeriv_iterate_const v (c q) (Nat.succ_pos n) u, norm_zero]
    positivity

private theorem polyDerivBound_of_hasTemperateGrowth {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] (N : ℕ) {h : Momentum → 𝕜} (hh : Function.HasTemperateGrowth h) :
    PolyDerivBound N (fun _ u => h u) := by
  obtain ⟨k, C, hC, hb⟩ := hh.norm_iteratedFDeriv_le_uniform N
  refine ⟨fun _ => hh.1, k, C, hC, fun n hn v hv q u => ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖q‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg q])
  calc ‖(dirDeriv v)^[n] h u‖
      ≤ ‖iteratedFDeriv ℝ n h u‖ := norm_dirDeriv_iterate_le_iteratedFDeriv hv hh.1 n u
    _ ≤ C * (1 + ‖u‖) ^ k := hb n hn u
    _ = C * 1 * (1 + ‖u‖) ^ k := by ring
    _ ≤ C * (1 + ‖q‖) ^ k * (1 + ‖u‖) ^ k := by gcongr

private theorem polyDerivBound_of_shift_hasTemperateGrowth {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] (N : ℕ) {h : Momentum → 𝕜} (hh : Function.HasTemperateGrowth h) :
    PolyDerivBound N (fun q u => h (q + u)) := by
  obtain ⟨k, C, hC, hb⟩ := hh.norm_iteratedFDeriv_le_uniform N
  refine ⟨fun q => hh.1.comp (contDiff_const.add contDiff_id), k, C, hC, fun n hn v hv q u => ?_⟩
  rw [dirDeriv_iterate_comp_add_left v q hh.1 n u]
  have htri : 1 + ‖q + u‖ ≤ (1 + ‖q‖) * (1 + ‖u‖) := by
    nlinarith [norm_add_le q u, norm_nonneg q, norm_nonneg u]
  calc ‖(dirDeriv v)^[n] h (q + u)‖
      ≤ ‖iteratedFDeriv ℝ n h (q + u)‖ := norm_dirDeriv_iterate_le_iteratedFDeriv hv hh.1 n (q + u)
    _ ≤ C * (1 + ‖q + u‖) ^ k := hb n hn (q + u)
    _ ≤ C * ((1 + ‖q‖) * (1 + ‖u‖)) ^ k := by gcongr
    _ = C * (1 + ‖q‖) ^ k * (1 + ‖u‖) ^ k := by rw [mul_pow]; ring

private theorem polyDerivBound_add {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    {N : ℕ} {F G : Momentum → Momentum → 𝕜}
    (hF : PolyDerivBound N F) (hG : PolyDerivBound N G) :
    PolyDerivBound N (fun q u => F q u + G q u) := by
  rcases hF with ⟨hFs, k1, C1, hC1, hb1⟩
  rcases hG with ⟨hGs, k2, C2, hC2, hb2⟩
  refine ⟨fun q => (hFs q).add (hGs q), max k1 k2, C1 + C2, by linarith, fun n hn v hv q u => ?_⟩
  rw [dirDeriv_iterate_add isOpen_univ v (hFs q).contDiffOn (hGs q).contDiffOn n (Set.mem_univ u)]
  have hq1 : (1 + ‖q‖) ^ k1 ≤ (1 + ‖q‖) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg q]) (le_max_left _ _)
  have hu1 : (1 + ‖u‖) ^ k1 ≤ (1 + ‖u‖) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg u]) (le_max_left _ _)
  have hq2 : (1 + ‖q‖) ^ k2 ≤ (1 + ‖q‖) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg q]) (le_max_right _ _)
  have hu2 : (1 + ‖u‖) ^ k2 ≤ (1 + ‖u‖) ^ max k1 k2 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg u]) (le_max_right _ _)
  calc ‖(dirDeriv v)^[n] (F q) u + (dirDeriv v)^[n] (G q) u‖
      ≤ ‖(dirDeriv v)^[n] (F q) u‖ + ‖(dirDeriv v)^[n] (G q) u‖ := norm_add_le _ _
    _ ≤ C1 * (1 + ‖q‖) ^ k1 * (1 + ‖u‖) ^ k1 + C2 * (1 + ‖q‖) ^ k2 * (1 + ‖u‖) ^ k2 :=
        add_le_add (hb1 n hn v hv q u) (hb2 n hn v hv q u)
    _ ≤ C1 * (1 + ‖q‖) ^ max k1 k2 * (1 + ‖u‖) ^ max k1 k2 +
        C2 * (1 + ‖q‖) ^ max k1 k2 * (1 + ‖u‖) ^ max k1 k2 := by gcongr
    _ = (C1 + C2) * (1 + ‖q‖) ^ max k1 k2 * (1 + ‖u‖) ^ max k1 k2 := by ring

private theorem polyDerivBound_neg {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    {N : ℕ} {F : Momentum → Momentum → 𝕜} (hF : PolyDerivBound N F) :
    PolyDerivBound N (fun q u => -F q u) := by
  rcases hF with ⟨hFs, k, C, hC, hb⟩
  refine ⟨fun q => (hFs q).neg, k, C, hC, fun n hn v hv q u => ?_⟩
  rw [dirDeriv_iterate_neg, norm_neg]
  exact hb n hn v hv q u

private theorem polyDerivBound_sub {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    {N : ℕ} {F G : Momentum → Momentum → 𝕜}
    (hF : PolyDerivBound N F) (hG : PolyDerivBound N G) :
    PolyDerivBound N (fun q u => F q u - G q u) := by
  have heq : (fun q u => F q u - G q u) = fun q u => F q u + (-G q u) := by
    ext q u; exact sub_eq_add_neg _ _
  rw [heq]
  exact polyDerivBound_add hF (polyDerivBound_neg hG)

private theorem polyDerivBound_mul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {N : ℕ} {F G : Momentum → Momentum → 𝕜}
    (hF : PolyDerivBound N F) (hG : PolyDerivBound N G) :
    PolyDerivBound N (fun q u => F q u * G q u) := by
  rcases hF with ⟨hFs, k1, C1, hC1, hb1⟩
  rcases hG with ⟨hGs, k2, C2, hC2, hb2⟩
  refine ⟨fun q => (hFs q).mul (hGs q), k1 + k2, (2 : ℝ) ^ N * C1 * C2, by positivity,
    fun n hn v hv q u => ?_⟩
  rw [dirDeriv_iterate_mul isOpen_univ v (hFs q).contDiffOn (hGs q).contDiffOn n (Set.mem_univ u)]
  have hsum_choose : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n ij.1 : ℝ) = (2 : ℝ) ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => (Nat.choose n ij.1 : ℝ)) n]
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n)
  calc ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) • ((dirDeriv v)^[ij.1] (F q) u * (dirDeriv v)^[ij.2] (G q) u)‖
      ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖(Nat.choose n ij.1 : ℝ) • ((dirDeriv v)^[ij.1] (F q) u * (dirDeriv v)^[ij.2] (G q) u)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) * (C1 * C2 * (1 + ‖q‖) ^ (k1 + k2) * (1 + ‖u‖) ^ (k1 + k2)) := by
        refine Finset.sum_le_sum fun ij hij => ?_
        have hij_sum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_mul]
        calc (Nat.choose n ij.1 : ℝ) * (‖(dirDeriv v)^[ij.1] (F q) u‖ * ‖(dirDeriv v)^[ij.2] (G q) u‖)
            ≤ (Nat.choose n ij.1 : ℝ) *
                ((C1 * (1 + ‖q‖) ^ k1 * (1 + ‖u‖) ^ k1) * (C2 * (1 + ‖q‖) ^ k2 * (1 + ‖u‖) ^ k2)) := by
              gcongr
              · exact hb1 ij.1 (by omega) v hv q u
              · exact hb2 ij.2 (by omega) v hv q u
          _ = (Nat.choose n ij.1 : ℝ) * (C1 * C2 * (1 + ‖q‖) ^ (k1 + k2) * (1 + ‖u‖) ^ (k1 + k2)) := by
              rw [pow_add, pow_add]; ring
    _ = (2 : ℝ) ^ n * C1 * C2 * (1 + ‖q‖) ^ (k1 + k2) * (1 + ‖u‖) ^ (k1 + k2) := by
        rw [← Finset.sum_mul, hsum_choose]; ring
    _ ≤ (2 : ℝ) ^ N * C1 * C2 * (1 + ‖q‖) ^ (k1 + k2) * (1 + ‖u‖) ^ (k1 + k2) := by
        have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hn
        gcongr

private theorem polyDerivBound_ofReal {N : ℕ} {F : Momentum → Momentum → ℝ}
    (hF : PolyDerivBound N F) :
    PolyDerivBound N (fun q u => (F q u : ℂ)) := by
  rcases hF with ⟨hFs, k, C, hC, hb⟩
  refine ⟨fun q => Complex.ofRealCLM.contDiff.comp (hFs q), k, C, hC, fun n hn v hv q u => ?_⟩
  rw [dirDeriv_iterate_ofReal isOpen_univ v (hFs q).contDiffOn n (Set.mem_univ u), Complex.norm_real]
  exact hb n hn v hv q u

private theorem polyDerivBound_sum {ι 𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    {N : ℕ} (s : Finset ι) {F : ι → Momentum → Momentum → 𝕜}
    (hF : ∀ i ∈ s, PolyDerivBound N (F i)) :
    PolyDerivBound N (fun q u => ∑ i ∈ s, F i q u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyDerivBound_const N (0 : 𝕜)
  | insert a s has ih =>
    have heq : (fun q u => ∑ i ∈ insert a s, F i q u) =
        fun q u => F a q u + ∑ i ∈ s, F i q u := by
      ext q u; exact Finset.sum_insert has
    rw [heq]
    exact polyDerivBound_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private def invOnShellEnergy (m : ℝ) (hm : 0 < m) (p : Momentum) : ℝ :=
  (onShellEnergy m hm p)⁻¹

private theorem invOnShellEnergy_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (invOnShellEnergy m hm) := by
  suffices heq : invOnShellEnergy m hm =
      fun p : Momentum => m⁻¹ * (1 + ‖m⁻¹ • p‖ ^ 2) ^ (-(1 : ℝ) / 2) by
    rw [heq]
    have htg : Function.HasTemperateGrowth (fun p : Momentum => (1 + ‖m⁻¹ • p‖ ^ 2) ^ (-(1 : ℝ) / 2)) :=
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow Momentum (-(1 : ℝ) / 2)).comp
        (m⁻¹ • ContinuousLinearMap.id ℝ Momentum).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const m⁻¹).mul htg
  ext p
  unfold invOnShellEnergy onShellEnergy
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  have hpos : 0 < ‖p‖ ^ 2 + m ^ 2 := by positivity
  have hinner : 1 + (m⁻¹ * ‖p‖) ^ 2 = (‖p‖ ^ 2 + m ^ 2) / m ^ 2 := by
    field_simp [hm.ne']
    ring
  rw [hinner, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_div hpos.le, Real.sqrt_sq hm.le, inv_div]
  field_simp [hm.ne']

private theorem waveMomentum4_hasTemperateGrowth (m : ℝ) (hm : 0 < m) (μ : Fin 4) :
    Function.HasTemperateGrowth (fun p : Momentum => waveMomentum4 m hm p μ) := by
  unfold waveMomentum4
  refine (Function.HasTemperateGrowth.const (2 * Real.pi)).mul ?_
  fin_cases μ
  · exact onShellEnergy_hasTemperateGrowth m hm
  · exact (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  · exact (EuclideanSpace.proj (1 : Fin 3)).hasTemperateGrowth
  · exact (EuclideanSpace.proj (2 : Fin 3)).hasTemperateGrowth

private theorem schwartz_dirDeriv_decay (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (N M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ p : Momentum,
      (1 + ‖p‖) ^ M * ‖(dirDeriv v)^[n] (massShellRestrictionFn m hm f) p‖ ≤ C := by
  let g := massShellRestrictionSchwartz m hm f
  have hfg : massShellRestrictionFn m hm f = ⇑g :=
    funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
  have hsingle : ∀ n : ℕ, ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ p : Momentum,
      (1 + ‖p‖) ^ M * ‖(dirDeriv v)^[n] (massShellRestrictionFn m hm f) p‖ ≤ Cn := by
    intro n
    have hpow : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ p : Momentum,
        ‖p‖ ^ j * ‖iteratedFDeriv ℝ n g p‖ ≤ Cj := fun j => by
      obtain ⟨Cj, hCj⟩ := g.decay' j n
      exact ⟨max Cj 0, le_max_right _ _, fun p => (hCj p).trans (le_max_left _ _)⟩
    choose Cj hCj0 hCj using hpow
    refine ⟨∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) * Cj j,
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hCj0 j), fun v hv p => ?_⟩
    rw [hfg]
    calc (1 + ‖p‖) ^ M * ‖(dirDeriv v)^[n] (⇑g) p‖
        ≤ (1 + ‖p‖) ^ M * ‖iteratedFDeriv ℝ n (⇑g) p‖ := by
          gcongr
          exact norm_dirDeriv_iterate_le_iteratedFDeriv hv g.smooth' n p
      _ = (∑ j ∈ Finset.range (M + 1), ‖p‖ ^ j * (Nat.choose M j : ℝ)) *
            ‖iteratedFDeriv ℝ n (⇑g) p‖ := by
          rw [add_comm 1 ‖p‖, add_pow]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by simp
      _ = ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) * (‖p‖ ^ j * ‖iteratedFDeriv ℝ n (⇑g) p‖) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) * Cj j := by
          refine Finset.sum_le_sum fun j _ => by gcongr; exact hCj j p
  choose Cn hCn0 hCn using hsingle
  refine ⟨∑ n ∈ Finset.range (N + 1), Cn n, Finset.sum_nonneg fun n _ => hCn0 n,
    fun n hn v hv p => ?_⟩
  exact (hCn n v hv p).trans (Finset.single_le_sum (fun j _ => hCn0 j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

private theorem massShellRestrictionFn_contDiff (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (massShellRestrictionFn m hm f) := by
  have heq : massShellRestrictionFn m hm f = ⇑(massShellRestrictionSchwartz m hm f) :=
    funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
  rw [heq]
  exact (massShellRestrictionSchwartz m hm f).smooth'

private def plusDenom (m : ℝ) (hm : 0 < m) (q p : Momentum) : ℝ :=
  lorentzInner (waveMomentum4 m hm p + waveMomentum4 m hm q)
    (waveMomentum4 m hm p + waveMomentum4 m hm q)

private def plusDenomInv (m : ℝ) (hm : 0 < m) (q p : Momentum) : ℝ :=
  (plusDenom m hm q p)⁻¹

private theorem plusDenom_polyDerivBound (m : ℝ) (hm : 0 < m) (N : ℕ) :
    PolyDerivBound N (plusDenom m hm) := by
  have hp (μ : Fin 4) : PolyDerivBound N (fun _ p => waveMomentum4 m hm p μ) :=
    polyDerivBound_of_hasTemperateGrowth N (waveMomentum4_hasTemperateGrowth m hm μ)
  have hq (μ : Fin 4) : PolyDerivBound N (fun q _ => waveMomentum4 m hm q μ) :=
    polyDerivBound_of_q_only N ⟨1, 2 * Real.pi * (m + 1), by positivity, fun q => by
      simpa [Real.norm_eq_abs, pow_one] using waveMomentum4_abs_le m hm q μ⟩
  have hsum (μ : Fin 4) : PolyDerivBound N (fun q p => waveMomentum4 m hm p μ + waveMomentum4 m hm q μ) :=
    polyDerivBound_add (hp μ) (hq μ)
  have heq : plusDenom m hm = fun q p =>
      ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * (waveMomentum4 m hm p ν + waveMomentum4 m hm q ν)) *
        (waveMomentum4 m hm p μ + waveMomentum4 m hm q μ) := by
    ext q p
    unfold plusDenom lorentzInner dotProduct Matrix.mulVec
    rfl
  rw [heq]
  refine polyDerivBound_sum Finset.univ fun μ _ => ?_
  refine polyDerivBound_mul ?_ (hsum μ)
  exact polyDerivBound_sum Finset.univ fun ν _ =>
    polyDerivBound_mul (polyDerivBound_const N (minkowskiMetric μ ν)) (hsum ν)

private theorem plusDenomInv_polyDerivBound (m : ℝ) (hm : 0 < m) (N : ℕ) :
    PolyDerivBound N (plusDenomInv m hm) := by
  have hD_ne (q p : Momentum) : plusDenom m hm q p ≠ 0 := by
    have hle := momentum_sum_lorentzInner_le m hm p q
    have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
    change plusDenom m hm q p ≤ -(4 * (2 * Real.pi * m) ^ 2) at hle
    linarith
  have hD_abs (q p : Momentum) : 4 * (2 * Real.pi * m) ^ 2 ≤ |plusDenom m hm q p| := by
    have hle := momentum_sum_lorentzInner_le m hm p q
    have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
    change plusDenom m hm q p ≤ -(4 * (2 * Real.pi * m) ^ 2) at hle
    rw [abs_of_neg (by linarith)]
    linarith
  have hsmooth (q : Momentum) : ContDiff ℝ ∞ (plusDenomInv m hm q) :=
    ((plusDenom_polyDerivBound m hm 0).1 q).inv (hD_ne q)
  refine ⟨hsmooth, ?_⟩
  induction N with
  | zero =>
    refine ⟨0, (4 * (2 * Real.pi * m) ^ 2)⁻¹, by positivity, fun n hn v _ q p => ?_⟩
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    simp only [Function.iterate_zero, id_eq, Real.norm_eq_abs, pow_zero, mul_one, plusDenomInv,
      abs_inv]
    exact inv_anti₀ (by positivity) (hD_abs q p)
  | succ N ih =>
    rcases ih with ⟨kp, Cp, hCp0, hbp⟩
    rcases (plusDenom_polyDerivBound m hm (N + 1)).2 with ⟨kD, CD, hCD0, hbD⟩
    set c0 : ℝ := 4 * (2 * Real.pi * m) ^ 2
    have hc0 : 0 < c0 := by positivity
    set Cnew : ℝ := max Cp (c0⁻¹ * (2 : ℝ) ^ (N + 1) * CD * Cp)
    refine ⟨kD + kp, Cnew, le_trans hCp0 (le_max_left _ _), fun n hn v hv q p => ?_⟩
    by_cases hleN : n ≤ N
    · have hq : (1 + ‖q‖) ^ kp ≤ (1 + ‖q‖) ^ (kD + kp) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg q]) (Nat.le_add_left kp kD)
      have hp : (1 + ‖p‖) ^ kp ≤ (1 + ‖p‖) ^ (kD + kp) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg p]) (Nat.le_add_left kp kD)
      calc ‖(dirDeriv v)^[n] (plusDenomInv m hm q) p‖
          ≤ Cp * (1 + ‖q‖) ^ kp * (1 + ‖p‖) ^ kp := hbp n hleN v hv q p
        _ ≤ Cnew * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp) := by
            gcongr
            exact le_max_left _ _
    · have hn_eq : n = N + 1 := by omega
      subst hn_eq
      have hprod_one : (fun w => plusDenom m hm q w * plusDenomInv m hm q w) = fun _ => (1 : ℝ) :=
        funext fun w => mul_inv_cancel₀ (hD_ne q w)
      have hzero : (dirDeriv v)^[N + 1] (fun w => plusDenom m hm q w * plusDenomInv m hm q w) p = 0 := by
        rw [hprod_one]
        exact dirDeriv_iterate_const v (1 : ℝ) (Nat.succ_pos N) p
      rw [dirDeriv_iterate_mul isOpen_univ v ((plusDenom_polyDerivBound m hm (N + 1)).1 q).contDiffOn
        (hsmooth q).contDiffOn (N + 1) (Set.mem_univ p)] at hzero
      have hmem : (0, N + 1) ∈ Finset.HasAntidiagonal.antidiagonal (N + 1) := by simp
      rw [← Finset.add_sum_erase _ _ hmem] at hzero
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Function.iterate_zero, id_eq] at hzero
      have hsolve : plusDenom m hm q p * (dirDeriv v)^[N + 1] (plusDenomInv m hm q) p =
          -∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
            (Nat.choose (N + 1) ij.1 : ℝ) •
              ((dirDeriv v)^[ij.1] (plusDenom m hm q) p *
                (dirDeriv v)^[ij.2] (plusDenomInv m hm q) p) := by linarith
      have hsum_choose : ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
          (Nat.choose (N + 1) ij.1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        calc ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1), (Nat.choose (N + 1) ij.1 : ℝ)
            ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (N + 1), (Nat.choose (N + 1) ij.1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ (N + 1) := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
                (fun ij => (Nat.choose (N + 1) ij.1 : ℝ)) (N + 1)]
              simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
                congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose (N + 1))
      have hmul_le : |plusDenom m hm q p| * |(dirDeriv v)^[N + 1] (plusDenomInv m hm q) p| ≤
          (2 : ℝ) ^ (N + 1) * CD * Cp * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp) := by
        rw [← abs_mul, hsolve, abs_neg]
        calc |∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                (Nat.choose (N + 1) ij.1 : ℝ) •
                  ((dirDeriv v)^[ij.1] (plusDenom m hm q) p *
                    (dirDeriv v)^[ij.2] (plusDenomInv m hm q) p)|
            ≤ ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                |(Nat.choose (N + 1) ij.1 : ℝ) •
                  ((dirDeriv v)^[ij.1] (plusDenom m hm q) p *
                    (dirDeriv v)^[ij.2] (plusDenomInv m hm q) p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                (Nat.choose (N + 1) ij.1 : ℝ) *
                  (CD * Cp * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp)) := by
              refine Finset.sum_le_sum fun ij hij => ?_
              have hij_mem : ij ∈ Finset.HasAntidiagonal.antidiagonal (N + 1) := Finset.mem_of_mem_erase hij
              have hij_ne : ij ≠ (0, N + 1) := Finset.ne_of_mem_erase hij
              have hij_sum : ij.1 + ij.2 = N + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij_mem
              have hij2_le : ij.2 ≤ N := by
                by_contra hgt
                have h2 : ij.2 = N + 1 := by omega
                have h1 : ij.1 = 0 := by omega
                exact hij_ne (Prod.ext h1 h2)
              rw [smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
              have h1 := hbD ij.1 (by omega) v hv q p
              have h2 := hbp ij.2 hij2_le v hv q p
              rw [Real.norm_eq_abs] at h1 h2
              calc (Nat.choose (N + 1) ij.1 : ℝ) *
                    (|(dirDeriv v)^[ij.1] (plusDenom m hm q) p| *
                      |(dirDeriv v)^[ij.2] (plusDenomInv m hm q) p|)
                  ≤ (Nat.choose (N + 1) ij.1 : ℝ) *
                      ((CD * (1 + ‖q‖) ^ kD * (1 + ‖p‖) ^ kD) *
                        (Cp * (1 + ‖q‖) ^ kp * (1 + ‖p‖) ^ kp)) := by gcongr
                _ = (Nat.choose (N + 1) ij.1 : ℝ) *
                      (CD * Cp * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp)) := by
                    rw [pow_add, pow_add]; ring
          _ = (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                (Nat.choose (N + 1) ij.1 : ℝ)) *
                (CD * Cp * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (2 : ℝ) ^ (N + 1) * (CD * Cp * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp)) := by
              gcongr
          _ = (2 : ℝ) ^ (N + 1) * CD * Cp * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp) := by ring
      rw [Real.norm_eq_abs]
      have hdiv : c0 * |(dirDeriv v)^[N + 1] (plusDenomInv m hm q) p| ≤
          (2 : ℝ) ^ (N + 1) * CD * Cp * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp) :=
        (mul_le_mul_of_nonneg_right (hD_abs q p) (abs_nonneg _)).trans hmul_le
      calc |(dirDeriv v)^[N + 1] (plusDenomInv m hm q) p|
          = c0⁻¹ * (c0 * |(dirDeriv v)^[N + 1] (plusDenomInv m hm q) p|) := by
            field_simp [hc0.ne']
        _ ≤ c0⁻¹ * ((2 : ℝ) ^ (N + 1) * CD * Cp * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp)) := by
            gcongr
        _ = (c0⁻¹ * (2 : ℝ) ^ (N + 1) * CD * Cp) * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp) := by
            ring
        _ ≤ Cnew * (1 + ‖q‖) ^ (kD + kp) * (1 + ‖p‖) ^ (kD + kp) := by
            gcongr
            exact le_max_right _ _

private theorem kernelPlus_polyDerivBound (m : ℝ) (hm : 0 < m) (a b : Fin 4) (N : ℕ) :
    PolyDerivBound N (fun q p => kernelPlus m hm p q a b) := by
  have hp (μ : Fin 4) : PolyDerivBound N (fun _ p => waveMomentum4 m hm p μ) :=
    polyDerivBound_of_hasTemperateGrowth N (waveMomentum4_hasTemperateGrowth m hm μ)
  have hq (μ : Fin 4) : PolyDerivBound N (fun q _ => waveMomentum4 m hm q μ) :=
    polyDerivBound_of_q_only N ⟨1, 2 * Real.pi * (m + 1), by positivity, fun q => by
      simpa [Real.norm_eq_abs, pow_one] using waveMomentum4_abs_le m hm q μ⟩
  have hlin : PolyDerivBound N (fun q p => lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q)) := by
    have heq : (fun q p => lorentzInner (waveMomentum4 m hm p) (waveMomentum4 m hm q)) =
        fun q p => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm p ν) *
          waveMomentum4 m hm q μ := by
      ext q p; unfold lorentzInner dotProduct Matrix.mulVec; rfl
    rw [heq]
    refine polyDerivBound_sum Finset.univ fun μ _ => ?_
    refine polyDerivBound_mul ?_ (hq μ)
    exact polyDerivBound_sum Finset.univ fun ν _ =>
      polyDerivBound_mul (polyDerivBound_const N (minkowskiMetric μ ν)) (hp ν)
  unfold kernelPlus
  refine polyDerivBound_add ?_ ?_
  · exact polyDerivBound_mul (polyDerivBound_const N (1 / 2 : ℝ))
      (polyDerivBound_add (polyDerivBound_mul (hp a) (hq b)) (polyDerivBound_mul (hp b) (hq a)))
  · exact polyDerivBound_mul
      (polyDerivBound_mul (polyDerivBound_const N (1 / 2 : ℝ))
        (polyDerivBound_const N (minkowskiMat (d := 4) a b)))
      (polyDerivBound_add (polyDerivBound_neg hlin) (polyDerivBound_const N ((2 * Real.pi * m) ^ 2)))

private theorem kernelMinus_shift_polyDerivBound (m : ℝ) (hm : 0 < m) (a b : Fin 4) (N : ℕ) :
    PolyDerivBound N (fun q u => kernelMinus m hm (q + u) q a b) := by
  have hp (μ : Fin 4) : PolyDerivBound N (fun q u => waveMomentum4 m hm (q + u) μ) :=
    polyDerivBound_of_shift_hasTemperateGrowth N (waveMomentum4_hasTemperateGrowth m hm μ)
  have hq (μ : Fin 4) : PolyDerivBound N (fun q _ => waveMomentum4 m hm q μ) :=
    polyDerivBound_of_q_only N ⟨1, 2 * Real.pi * (m + 1), by positivity, fun q => by
      simpa [Real.norm_eq_abs, pow_one] using waveMomentum4_abs_le m hm q μ⟩
  have hlin : PolyDerivBound N (fun q u => lorentzInner (waveMomentum4 m hm (q + u)) (waveMomentum4 m hm q)) := by
    have heq : (fun q u => lorentzInner (waveMomentum4 m hm (q + u)) (waveMomentum4 m hm q)) =
        fun q u => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm (q + u) ν) *
          waveMomentum4 m hm q μ := by
      ext q u; unfold lorentzInner dotProduct Matrix.mulVec; rfl
    rw [heq]
    refine polyDerivBound_sum Finset.univ fun μ _ => ?_
    refine polyDerivBound_mul ?_ (hq μ)
    exact polyDerivBound_sum Finset.univ fun ν _ =>
      polyDerivBound_mul (polyDerivBound_const N (minkowskiMetric μ ν)) (hp ν)
  unfold kernelMinus
  refine polyDerivBound_sub ?_ ?_
  · exact polyDerivBound_mul (polyDerivBound_const N (1 / 2 : ℝ))
      (polyDerivBound_add (polyDerivBound_mul (hp a) (hq b)) (polyDerivBound_mul (hp b) (hq a)))
  · exact polyDerivBound_mul
      (polyDerivBound_mul (polyDerivBound_const N (1 / 2 : ℝ))
        (polyDerivBound_const N (minkowskiMat (d := 4) a b)))
      (polyDerivBound_add hlin (polyDerivBound_const N ((2 * Real.pi * m) ^ 2)))

private def minusDenom (m : ℝ) (hm : 0 < m) (q u : Momentum) : ℝ :=
  lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
    (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)

private def minusDenomInv (m : ℝ) (hm : 0 < m) (q u : Momentum) : ℝ :=
  (minusDenom m hm q u)⁻¹

private theorem minusDenom_eq (m : ℝ) (hm : 0 < m) (q u : Momentum) :
    minusDenom m hm q u =
      (2 * Real.pi) ^ 2 * (‖u‖ ^ 2 - (onShellEnergy m hm (q + u) - onShellEnergy m hm q) ^ 2) := by
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h0 : (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q) 0 =
      2 * Real.pi * (onShellEnergy m hm (q + u) - onShellEnergy m hm q) := by
    change 2 * Real.pi * onShellEnergy m hm (q + u) - 2 * Real.pi * onShellEnergy m hm q = _
    ring
  have h1 : (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q) 1 = 2 * Real.pi * u 0 := by
    change 2 * Real.pi * (q 0 + u 0) - 2 * Real.pi * q 0 = _
    ring
  have h2 : (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q) 2 = 2 * Real.pi * u 1 := by
    change 2 * Real.pi * (q 1 + u 1) - 2 * Real.pi * q 1 = _
    ring
  have h3 : (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q) 3 = 2 * Real.pi * u 2 := by
    change 2 * Real.pi * (q 2 + u 2) - 2 * Real.pi * q 2 = _
    ring
  unfold minusDenom lorentzInner
  simp only [dotProduct, Matrix.mulVec, minkowskiMetric, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp (config := { decide := true }) only [Fin.isValue, ite_true, ite_false, mul_zero, zero_mul,
    add_zero, zero_add]
  rw [h0, h1, h2, h3, hnorm]
  ring

private theorem abs_onShellEnergy_sub_le (m : ℝ) (hm : 0 < m) (q u : Momentum) :
    |onShellEnergy m hm (q + u) - onShellEnergy m hm q| ≤ ‖u‖ := by
  have hpos : 0 < onShellEnergy m hm (q + u) + onShellEnergy m hm q :=
    add_pos (onShellEnergy_pos m hm _) (onShellEnergy_pos m hm _)
  have hnorm_le (p : Momentum) : ‖p‖ ≤ onShellEnergy m hm p := by
    have hsq : ‖p‖ ^ 2 ≤ onShellEnergy m hm p ^ 2 := by
      rw [onShellEnergy_sq]; linarith [sq_nonneg m]
    nlinarith [norm_nonneg p, onShellEnergy_pos m hm p]
  have hdiff : (onShellEnergy m hm (q + u) - onShellEnergy m hm q) *
      (onShellEnergy m hm (q + u) + onShellEnergy m hm q) =
      (‖q + u‖ - ‖q‖) * (‖q + u‖ + ‖q‖) := by
    have h1 := onShellEnergy_sq m hm (q + u)
    have h2 := onShellEnergy_sq m hm q
    nlinarith
  have habs := congrArg abs hdiff
  rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_nonneg (by positivity : 0 ≤ ‖q + u‖ + ‖q‖)] at habs
  have htri : |‖q + u‖ - ‖q‖| ≤ ‖u‖ := by
    simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (q + u) q
  have hsum_le : ‖q + u‖ + ‖q‖ ≤ onShellEnergy m hm (q + u) + onShellEnergy m hm q :=
    add_le_add (hnorm_le (q + u)) (hnorm_le q)
  have hmul_le : |onShellEnergy m hm (q + u) - onShellEnergy m hm q| *
      (onShellEnergy m hm (q + u) + onShellEnergy m hm q) ≤
      ‖u‖ * (onShellEnergy m hm (q + u) + onShellEnergy m hm q) := by
    rw [habs]
    exact mul_le_mul htri hsum_le (by positivity) (norm_nonneg u)
  nlinarith

private theorem abs_waveMomentum4_sub_le (m : ℝ) (hm : 0 < m) (q u : Momentum) (μ : Fin 4) :
    |waveMomentum4 m hm (q + u) μ - waveMomentum4 m hm q μ| ≤ 2 * Real.pi * ‖u‖ := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  fin_cases μ
  · change |2 * Real.pi * onShellEnergy m hm (q + u) - 2 * Real.pi * onShellEnergy m hm q| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hpi]
    exact mul_le_mul_of_nonneg_left (abs_onShellEnergy_sub_le m hm q u) hpi
  · change |2 * Real.pi * (q 0 + u 0) - 2 * Real.pi * q 0| ≤ _
    rw [show 2 * Real.pi * (q 0 + u 0) - 2 * Real.pi * q 0 = 2 * Real.pi * u 0 by ring,
      abs_mul, abs_of_nonneg hpi]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 3)) hpi
  · change |2 * Real.pi * (q 1 + u 1) - 2 * Real.pi * q 1| ≤ _
    rw [show 2 * Real.pi * (q 1 + u 1) - 2 * Real.pi * q 1 = 2 * Real.pi * u 1 by ring,
      abs_mul, abs_of_nonneg hpi]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (1 : Fin 3)) hpi
  · change |2 * Real.pi * (q 2 + u 2) - 2 * Real.pi * q 2| ≤ _
    rw [show 2 * Real.pi * (q 2 + u 2) - 2 * Real.pi * q 2 = 2 * Real.pi * u 2 by ring,
      abs_mul, abs_of_nonneg hpi]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (2 : Fin 3)) hpi

private theorem onShellEnergy_hasFDerivAt (m : ℝ) (hm : 0 < m) (p : Momentum) :
    HasFDerivAt (onShellEnergy m hm) ((invOnShellEnergy m hm p) • innerSL ℝ p) p := by
  have h := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.add_const (m ^ 2)).sqrt
    (by positivity : ‖p‖ ^ 2 + m ^ 2 ≠ 0)
  have hclm : (invOnShellEnergy m hm p) • innerSL ℝ p =
      (1 / (2 * Real.sqrt (‖p‖ ^ 2 + m ^ 2))) • ((2 : ℕ) • innerSL ℝ p) := by
    ext x
    simp only [invOnShellEnergy, onShellEnergy, smul_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  rw [hclm]
  exact h

private theorem abs_dirDeriv_onShellEnergy_le (m : ℝ) (hm : 0 < m) {v : Momentum} (hv : ‖v‖ ≤ 1)
    (p : Momentum) :
    |dirDeriv v (onShellEnergy m hm) p| ≤ 1 := by
  unfold dirDeriv
  rw [(onShellEnergy_hasFDerivAt m hm p).fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul,
    invOnShellEnergy, abs_mul, abs_inv, abs_of_pos (onShellEnergy_pos m hm p)]
  have hnorm_le : ‖p‖ ≤ onShellEnergy m hm p := by
    have hsq : ‖p‖ ^ 2 ≤ onShellEnergy m hm p ^ 2 := by
      rw [onShellEnergy_sq]; linarith [sq_nonneg m]
    nlinarith [norm_nonneg p, onShellEnergy_pos m hm p]
  have hinner : |inner ℝ p v| ≤ onShellEnergy m hm p := by
    calc |inner ℝ p v| ≤ ‖p‖ * ‖v‖ := abs_real_inner_le_norm p v
      _ ≤ ‖p‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg p)
      _ = ‖p‖ := mul_one _
      _ ≤ onShellEnergy m hm p := hnorm_le
  calc (onShellEnergy m hm p)⁻¹ * |inner ℝ p v|
      ≤ (onShellEnergy m hm p)⁻¹ * onShellEnergy m hm p :=
        mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (onShellEnergy_pos m hm p).le)
    _ = 1 := inv_mul_cancel₀ (onShellEnergy_pos m hm p).ne'

private theorem abs_dirDeriv_minusDenom_le (m : ℝ) (hm : 0 < m) {v : Momentum} (hv : ‖v‖ ≤ 1)
    (q u : Momentum) :
    |dirDeriv v (minusDenom m hm q) u| ≤ 16 * Real.pi ^ 2 * ‖u‖ := by
  have hfn : minusDenom m hm q =
      fun w => (2 * Real.pi) ^ 2 • (‖w‖ ^ 2 - (onShellEnergy m hm (q + w) - onShellEnergy m hm q) ^ 2) :=
    funext fun w => by rw [minusDenom_eq m hm q w, smul_eq_mul]
  rw [hfn]
  have hd_norm : HasFDerivAt (fun w : Momentum => ‖w‖ ^ 2) ((2 : ℕ) • innerSL ℝ u) u :=
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hd_sub : DifferentiableAt ℝ (fun w : Momentum => onShellEnergy m hm (q + w) - onShellEnergy m hm q) u :=
    ((((onShellEnergy_contDiff m hm).differentiable (by simp)) (q + u)).comp u
      ((hasFDerivAt_id u).const_add q).differentiableAt).fun_sub (differentiableAt_const _)
  have hd_sq : DifferentiableAt ℝ (fun w : Momentum => (onShellEnergy m hm (q + w) - onShellEnergy m hm q) ^ 2) u :=
    hd_sub.pow 2
  rw [dirDeriv_const_smul v ((2 * Real.pi) ^ 2) (hd_norm.differentiableAt.fun_sub hd_sq),
    dirDeriv_sub v hd_norm.differentiableAt hd_sq]
  have hterm1 : dirDeriv v (fun w : Momentum => ‖w‖ ^ 2) u = 2 * inner ℝ u v := by
    unfold dirDeriv
    rw [hd_norm.fderiv, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hterm2 : dirDeriv v (fun w : Momentum => (onShellEnergy m hm (q + w) - onShellEnergy m hm q) ^ 2) u =
      2 * (onShellEnergy m hm (q + u) - onShellEnergy m hm q) * dirDeriv v (onShellEnergy m hm) (q + u) := by
    have hsq_eq : (fun w : Momentum => (onShellEnergy m hm (q + w) - onShellEnergy m hm q) ^ 2) =
        fun w => (onShellEnergy m hm (q + w) - onShellEnergy m hm q) *
          (onShellEnergy m hm (q + w) - onShellEnergy m hm q) := funext fun w => sq _
    rw [hsq_eq, dirDeriv_mul v hd_sub hd_sub]
    have hd1 : dirDeriv v (fun w : Momentum => onShellEnergy m hm (q + w) - onShellEnergy m hm q) u =
        dirDeriv v (onShellEnergy m hm) (q + u) := by
      have hd_shift : DifferentiableAt ℝ (fun w : Momentum => onShellEnergy m hm (q + w)) u :=
        (((onShellEnergy_contDiff m hm).differentiable (by simp)) (q + u)).comp u
          ((hasFDerivAt_id u).const_add q).differentiableAt
      rw [dirDeriv_sub v hd_shift (differentiableAt_const _), dirDeriv_const, sub_zero]
      exact dirDeriv_iterate_comp_add_left v q ((onShellEnergy_contDiff m hm).of_le le_top) 1 u
    rw [hd1]
    ring
  rw [hterm1, hterm2, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 : |2 * inner ℝ u v| ≤ 2 * ‖u‖ := by
    rw [abs_mul, abs_of_pos two_pos]
    calc 2 * |inner ℝ u v| ≤ 2 * (‖u‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm u v
      _ ≤ 2 * (‖u‖ * 1) := by gcongr
      _ = 2 * ‖u‖ := by ring
  have h2 : |2 * (onShellEnergy m hm (q + u) - onShellEnergy m hm q) *
      dirDeriv v (onShellEnergy m hm) (q + u)| ≤ 2 * ‖u‖ := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    calc 2 * |onShellEnergy m hm (q + u) - onShellEnergy m hm q| *
          |dirDeriv v (onShellEnergy m hm) (q + u)|
        ≤ 2 * ‖u‖ * 1 := by
          gcongr
          · exact abs_onShellEnergy_sub_le m hm q u
          · exact abs_dirDeriv_onShellEnergy_le m hm hv (q + u)
      _ = 2 * ‖u‖ := by ring
  calc (2 * Real.pi) ^ 2 * |2 * inner ℝ u v -
          2 * (onShellEnergy m hm (q + u) - onShellEnergy m hm q) *
            dirDeriv v (onShellEnergy m hm) (q + u)|
      ≤ (2 * Real.pi) ^ 2 * (|2 * inner ℝ u v| +
          |2 * (onShellEnergy m hm (q + u) - onShellEnergy m hm q) *
            dirDeriv v (onShellEnergy m hm) (q + u)|) := by
        gcongr; exact abs_sub _ _
    _ ≤ (2 * Real.pi) ^ 2 * (2 * ‖u‖ + 2 * ‖u‖) := by gcongr
    _ = 16 * Real.pi ^ 2 * ‖u‖ := by ring

private theorem minusDenom_polyDerivBound (m : ℝ) (hm : 0 < m) (N : ℕ) :
    PolyDerivBound N (minusDenom m hm) := by
  have heq : minusDenom m hm = fun q u =>
      (2 * Real.pi) ^ 2 * (‖u‖ ^ 2 - (onShellEnergy m hm (q + u) - onShellEnergy m hm q) ^ 2) := by
    ext q u; exact minusDenom_eq m hm q u
  rw [heq]
  have hnorm : PolyDerivBound N (fun _ u : Momentum => ‖u‖ ^ 2) :=
    polyDerivBound_of_hasTemperateGrowth N (Function.hasTemperateGrowth_norm_sq Momentum)
  have hω1 : PolyDerivBound N (fun q u => onShellEnergy m hm (q + u)) :=
    polyDerivBound_of_shift_hasTemperateGrowth N (onShellEnergy_hasTemperateGrowth m hm)
  have hω2 : PolyDerivBound N (fun q _ => onShellEnergy m hm q) :=
    polyDerivBound_of_q_only N ⟨1, m + 1, by positivity, fun q => by
      rw [Real.norm_eq_abs, abs_of_pos (onShellEnergy_pos m hm q), pow_one]
      exact onShellEnergy_le_add m hm q⟩
  have hsub := polyDerivBound_sub hω1 hω2
  have hsq : PolyDerivBound N (fun q u => (onShellEnergy m hm (q + u) - onShellEnergy m hm q) ^ 2) := by
    have hs : (fun q u => (onShellEnergy m hm (q + u) - onShellEnergy m hm q) ^ 2) =
        fun q u => (onShellEnergy m hm (q + u) - onShellEnergy m hm q) *
          (onShellEnergy m hm (q + u) - onShellEnergy m hm q) := by
      ext q u; exact sq _
    rw [hs]
    exact polyDerivBound_mul hsub hsub
  exact polyDerivBound_mul (polyDerivBound_const N ((2 * Real.pi) ^ 2)) (polyDerivBound_sub hnorm hsq)

private theorem minusDenom_pos (m : ℝ) (hm : 0 < m) (q u : Momentum) (hu : u ≠ 0) :
    0 < minusDenom m hm q u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hD := momentum_diff_lorentzInner_ge m hm (q + u) q
  rw [show ‖(q + u) - q‖ = ‖u‖ by simp] at hD
  have hω_pos : 0 < onShellEnergy m hm (q + u) * onShellEnergy m hm q :=
    mul_pos (onShellEnergy_pos m hm _) (onShellEnergy_pos m hm _)
  have hpos : 0 < (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 := by positivity
  change (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 ≤
    onShellEnergy m hm (q + u) * onShellEnergy m hm q * minusDenom m hm q u at hD
  nlinarith

private def SingDerivBound {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (N k : ℕ) (A : Momentum → Momentum → 𝕜) : Prop :=
  (∀ q, ContDiffOn ℝ ∞ (A q) ({0}ᶜ : Set Momentum)) ∧
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n ≤ N, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ q u : Momentum, u ≠ 0 →
    ‖u‖ ^ (n + k) * ‖(dirDeriv v)^[n] (A q) u‖ ≤ C * (1 + ‖q‖) ^ d * (1 + ‖u‖) ^ d

private theorem minusDenomInv_singDerivBound (m : ℝ) (hm : 0 < m) (N : ℕ) :
    SingDerivBound N 2 (minusDenomInv m hm) := by
  have hsmooth (q : Momentum) : ContDiffOn ℝ ∞ (minusDenomInv m hm q) ({0}ᶜ : Set Momentum) :=
    ((minusDenom_polyDerivBound m hm 0).1 q).contDiffOn.inv fun u hu =>
      (minusDenom_pos m hm q u hu).ne'
  have hbase : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ q u : Momentum, u ≠ 0 →
      ‖u‖ ^ 2 * |minusDenomInv m hm q u| ≤ B0 * (1 + ‖q‖) ^ 2 * (1 + ‖u‖) ^ 2 := by
    refine ⟨(m + 1) ^ 2 / (2 * Real.pi * m) ^ 2, by positivity, fun q u hu => ?_⟩
    have hD_pos : 0 < minusDenom m hm q u := minusDenom_pos m hm q u hu
    have hD := momentum_diff_lorentzInner_ge m hm (q + u) q
    rw [show ‖(q + u) - q‖ = ‖u‖ by simp] at hD
    change (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 ≤
      onShellEnergy m hm (q + u) * onShellEnergy m hm q * minusDenom m hm q u at hD
    have hω_le : onShellEnergy m hm (q + u) * onShellEnergy m hm q ≤
        (m + 1) ^ 2 * (1 + ‖q‖) ^ 2 * (1 + ‖u‖) ^ 2 := by
      have htri : 1 + ‖q + u‖ ≤ (1 + ‖q‖) * (1 + ‖u‖) := by
        nlinarith [norm_add_le q u, norm_nonneg q, norm_nonneg u]
      have hu1 : 1 + ‖u‖ ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
      calc onShellEnergy m hm (q + u) * onShellEnergy m hm q
          ≤ ((m + 1) * (1 + ‖q + u‖)) * ((m + 1) * (1 + ‖q‖)) :=
            mul_le_mul (onShellEnergy_le_add m hm _) (onShellEnergy_le_add m hm _)
              (onShellEnergy_pos m hm _).le (by positivity)
        _ ≤ ((m + 1) * ((1 + ‖q‖) * (1 + ‖u‖))) * ((m + 1) * (1 + ‖q‖)) := by gcongr
        _ = (m + 1) ^ 2 * (1 + ‖q‖) ^ 2 * (1 + ‖u‖) := by ring
        _ ≤ (m + 1) ^ 2 * (1 + ‖q‖) ^ 2 * (1 + ‖u‖) ^ 2 := by gcongr
    have h1 : (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 ≤
        (m + 1) ^ 2 * (1 + ‖q‖) ^ 2 * (1 + ‖u‖) ^ 2 * minusDenom m hm q u :=
      hD.trans (mul_le_mul_of_nonneg_right hω_le hD_pos.le)
    unfold minusDenomInv
    rw [abs_inv, abs_of_pos hD_pos, mul_inv_le_iff₀ hD_pos]
    have hpm : 0 < (2 * Real.pi * m) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpm]
    linarith
  rcases hbase with ⟨B0, hB0, hbase⟩
  refine ⟨hsmooth, ?_⟩
  induction N with
  | zero =>
    refine ⟨2, B0, hB0, fun n hn v _ q u hu => ?_⟩
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    simpa [Real.norm_eq_abs] using hbase q u hu
  | succ N ih =>
    rcases ih with ⟨dp, Cp, hCp0, hbp⟩
    rcases (minusDenom_polyDerivBound m hm (N + 1)).2 with ⟨dD, CD, hCD0, hbD⟩
    set K1 : ℝ := max (16 * Real.pi ^ 2) CD
    have hK1 : 0 ≤ K1 := le_trans (by positivity) (le_max_left _ _)
    set d_new : ℕ := dp + dD + (N + 1) + 2
    set C_new : ℝ := max Cp (B0 * (2 : ℝ) ^ (N + 1) * K1 * Cp)
    refine ⟨d_new, C_new, le_trans hCp0 (le_max_left _ _), fun n hn v hv q u hu => ?_⟩
    by_cases hleN : n ≤ N
    · have hq : (1 + ‖q‖) ^ dp ≤ (1 + ‖q‖) ^ d_new :=
        pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
      have hu' : (1 + ‖u‖) ^ dp ≤ (1 + ‖u‖) ^ d_new :=
        pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      calc ‖u‖ ^ (n + 2) * ‖(dirDeriv v)^[n] (minusDenomInv m hm q) u‖
          ≤ Cp * (1 + ‖q‖) ^ dp * (1 + ‖u‖) ^ dp := hbp n hleN v hv q u hu
        _ ≤ C_new * (1 + ‖q‖) ^ d_new * (1 + ‖u‖) ^ d_new := by
            gcongr
            exact le_max_left _ _
    · have hn_eq : n = N + 1 := by omega
      subst hn_eq
      have hD_pos : 0 < minusDenom m hm q u := minusDenom_pos m hm q u hu
      have hprod_one : ∀ w ∈ ({0}ᶜ : Set Momentum),
          minusDenom m hm q w * minusDenomInv m hm q w = 1 := fun w hw =>
        mul_inv_cancel₀ (minusDenom_pos m hm q w hw).ne'
      have hzero : (dirDeriv v)^[N + 1] (fun w => minusDenom m hm q w * minusDenomInv m hm q w) u = 0 := by
        rw [dirDeriv_iterate_congr_open isOpen_compl_singleton v hprod_one (N + 1) hu]
        exact dirDeriv_iterate_const v (1 : ℝ) (Nat.succ_pos N) u
      rw [dirDeriv_iterate_mul isOpen_compl_singleton v
        ((minusDenom_polyDerivBound m hm (N + 1)).1 q).contDiffOn
        (hsmooth q) (N + 1) hu] at hzero
      have hmem : (0, N + 1) ∈ Finset.HasAntidiagonal.antidiagonal (N + 1) := by simp
      rw [← Finset.add_sum_erase _ _ hmem] at hzero
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Function.iterate_zero, id_eq] at hzero
      have hsolve : minusDenom m hm q u * (dirDeriv v)^[N + 1] (minusDenomInv m hm q) u =
          -∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
            (Nat.choose (N + 1) ij.1 : ℝ) •
              ((dirDeriv v)^[ij.1] (minusDenom m hm q) u *
                (dirDeriv v)^[ij.2] (minusDenomInv m hm q) u) := by linarith
      have hsum_choose : ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
          (Nat.choose (N + 1) ij.1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        calc ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1), (Nat.choose (N + 1) ij.1 : ℝ)
            ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (N + 1), (Nat.choose (N + 1) ij.1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ (N + 1) := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
                (fun ij => (Nat.choose (N + 1) ij.1 : ℝ)) (N + 1)]
              simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
                congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose (N + 1))
      have hmid : ‖u‖ ^ (N + 1) *
          (|minusDenom m hm q u| * |(dirDeriv v)^[N + 1] (minusDenomInv m hm q) u|) ≤
          (2 : ℝ) ^ (N + 1) * K1 * Cp * (1 + ‖q‖) ^ (dp + dD + (N + 1)) *
            (1 + ‖u‖) ^ (dp + dD + (N + 1)) := by
        rw [← abs_mul, hsolve, abs_neg]
        calc ‖u‖ ^ (N + 1) * |∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                (Nat.choose (N + 1) ij.1 : ℝ) •
                  ((dirDeriv v)^[ij.1] (minusDenom m hm q) u *
                    (dirDeriv v)^[ij.2] (minusDenomInv m hm q) u)|
            ≤ ‖u‖ ^ (N + 1) * ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                |(Nat.choose (N + 1) ij.1 : ℝ) •
                  ((dirDeriv v)^[ij.1] (minusDenom m hm q) u *
                    (dirDeriv v)^[ij.2] (minusDenomInv m hm q) u)| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                (Nat.choose (N + 1) ij.1 : ℝ) *
                  (‖u‖ ^ (N + 1) * |(dirDeriv v)^[ij.1] (minusDenom m hm q) u| *
                    |(dirDeriv v)^[ij.2] (minusDenomInv m hm q) u|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ij _ => ?_
              rw [smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul]; ring
          _ ≤ ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                (Nat.choose (N + 1) ij.1 : ℝ) *
                  (K1 * Cp * (1 + ‖q‖) ^ (dp + dD + (N + 1)) * (1 + ‖u‖) ^ (dp + dD + (N + 1))) := by
              refine Finset.sum_le_sum fun ij hij => ?_
              have hij_mem := Finset.mem_of_mem_erase hij
              have hij_ne := Finset.ne_of_mem_erase hij
              have hij_sum : ij.1 + ij.2 = N + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij_mem
              have hij1_pos : 1 ≤ ij.1 := by
                by_contra h0
                have h1 : ij.1 = 0 := by omega
                have h2 : ij.2 = N + 1 := by omega
                exact hij_ne (Prod.ext h1 h2)
              have hij2_le : ij.2 ≤ N := by omega
              have hinv_b := hbp ij.2 hij2_le v hv q u hu
              rw [Real.norm_eq_abs] at hinv_b
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              by_cases h1 : ij.1 = 1
              · have h2 : ij.2 = N := by omega
                have hd1 : |(dirDeriv v)^[ij.1] (minusDenom m hm q) u| ≤ 16 * Real.pi ^ 2 * ‖u‖ := by
                  rw [h1, Function.iterate_one]
                  exact abs_dirDeriv_minusDenom_le m hm hv q u
                have hq : (1 + ‖q‖) ^ dp ≤ (1 + ‖q‖) ^ (dp + dD + (N + 1)) :=
                  pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
                have hu' : (1 + ‖u‖) ^ dp ≤ (1 + ‖u‖) ^ (dp + dD + (N + 1)) :=
                  pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
                calc ‖u‖ ^ (N + 1) * |(dirDeriv v)^[ij.1] (minusDenom m hm q) u| *
                      |(dirDeriv v)^[ij.2] (minusDenomInv m hm q) u|
                    ≤ ‖u‖ ^ (N + 1) * (16 * Real.pi ^ 2 * ‖u‖) *
                      |(dirDeriv v)^[ij.2] (minusDenomInv m hm q) u| := by gcongr
                  _ = 16 * Real.pi ^ 2 *
                      (‖u‖ ^ (ij.2 + 2) * |(dirDeriv v)^[ij.2] (minusDenomInv m hm q) u|) := by
                      rw [h2]; ring
                  _ ≤ K1 * (Cp * (1 + ‖q‖) ^ dp * (1 + ‖u‖) ^ dp) := by
                      gcongr
                      exact le_max_left _ _
                  _ ≤ K1 * (Cp * (1 + ‖q‖) ^ (dp + dD + (N + 1)) * (1 + ‖u‖) ^ (dp + dD + (N + 1))) := by
                      gcongr
                  _ = K1 * Cp * (1 + ‖q‖) ^ (dp + dD + (N + 1)) * (1 + ‖u‖) ^ (dp + dD + (N + 1)) := by
                      ring
              · have hij1_ge2 : 2 ≤ ij.1 := by omega
                have hpow_split : ‖u‖ ^ (N + 1) = ‖u‖ ^ (ij.1 - 2) * ‖u‖ ^ (ij.2 + 2) := by
                  rw [← pow_add, show ij.1 - 2 + (ij.2 + 2) = N + 1 by omega]
                have hupow : ‖u‖ ^ (ij.1 - 2) ≤ (1 + ‖u‖) ^ (N + 1) := by
                  calc ‖u‖ ^ (ij.1 - 2) ≤ (1 + ‖u‖) ^ (ij.1 - 2) :=
                        pow_le_pow_left₀ (norm_nonneg u) (by linarith) _
                    _ ≤ (1 + ‖u‖) ^ (N + 1) :=
                        pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
                have hd_b := hbD ij.1 (by omega) v hv q u
                rw [Real.norm_eq_abs] at hd_b
                have hq : (1 + ‖q‖) ^ (dD + dp) ≤ (1 + ‖q‖) ^ (dp + dD + (N + 1)) :=
                  pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
                calc ‖u‖ ^ (N + 1) * |(dirDeriv v)^[ij.1] (minusDenom m hm q) u| *
                      |(dirDeriv v)^[ij.2] (minusDenomInv m hm q) u|
                    = ‖u‖ ^ (ij.1 - 2) * |(dirDeriv v)^[ij.1] (minusDenom m hm q) u| *
                        (‖u‖ ^ (ij.2 + 2) * |(dirDeriv v)^[ij.2] (minusDenomInv m hm q) u|) := by
                      rw [hpow_split]; ring
                  _ ≤ (1 + ‖u‖) ^ (N + 1) * (CD * (1 + ‖q‖) ^ dD * (1 + ‖u‖) ^ dD) *
                        (Cp * (1 + ‖q‖) ^ dp * (1 + ‖u‖) ^ dp) := by gcongr
                  _ = CD * Cp * (1 + ‖q‖) ^ (dD + dp) * (1 + ‖u‖) ^ (dp + dD + (N + 1)) := by
                      rw [pow_add, pow_add, pow_add]; ring
                  _ ≤ K1 * Cp * (1 + ‖q‖) ^ (dp + dD + (N + 1)) * (1 + ‖u‖) ^ (dp + dD + (N + 1)) := by
                      gcongr
                      exact le_max_right _ _
          _ = (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (N + 1)).erase (0, N + 1),
                (Nat.choose (N + 1) ij.1 : ℝ)) *
                (K1 * Cp * (1 + ‖q‖) ^ (dp + dD + (N + 1)) * (1 + ‖u‖) ^ (dp + dD + (N + 1))) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (2 : ℝ) ^ (N + 1) *
                (K1 * Cp * (1 + ‖q‖) ^ (dp + dD + (N + 1)) * (1 + ‖u‖) ^ (dp + dD + (N + 1))) := by
              gcongr
          _ = (2 : ℝ) ^ (N + 1) * K1 * Cp *
                (1 + ‖q‖) ^ (dp + dD + (N + 1)) * (1 + ‖u‖) ^ (dp + dD + (N + 1)) := by ring
      rw [Real.norm_eq_abs]
      have hcancel : |minusDenomInv m hm q u| * |minusDenom m hm q u| = 1 := by
        unfold minusDenomInv
        rw [abs_inv]
        exact inv_mul_cancel₀ (abs_pos.mpr hD_pos.ne').ne'
      calc ‖u‖ ^ (N + 1 + 2) * |(dirDeriv v)^[N + 1] (minusDenomInv m hm q) u|
          = (‖u‖ ^ 2 * |minusDenomInv m hm q u|) *
              (‖u‖ ^ (N + 1) * (|minusDenom m hm q u| * |(dirDeriv v)^[N + 1] (minusDenomInv m hm q) u|)) := by
            have heq1 : (‖u‖ ^ 2 * |minusDenomInv m hm q u|) *
                (‖u‖ ^ (N + 1) * (|minusDenom m hm q u| * |(dirDeriv v)^[N + 1] (minusDenomInv m hm q) u|)) =
                ‖u‖ ^ (N + 1 + 2) * ((|minusDenomInv m hm q u| * |minusDenom m hm q u|) *
                  |(dirDeriv v)^[N + 1] (minusDenomInv m hm q) u|) := by
              rw [pow_add]; ring
            rw [heq1, hcancel, one_mul]
        _ ≤ (B0 * (1 + ‖q‖) ^ 2 * (1 + ‖u‖) ^ 2) *
              ((2 : ℝ) ^ (N + 1) * K1 * Cp *
                (1 + ‖q‖) ^ (dp + dD + (N + 1)) * (1 + ‖u‖) ^ (dp + dD + (N + 1))) :=
            mul_le_mul (hbase q u hu) hmid (by positivity) (by positivity)
        _ = (B0 * (2 : ℝ) ^ (N + 1) * K1 * Cp) * (1 + ‖q‖) ^ d_new * (1 + ‖u‖) ^ d_new := by
            simp only [d_new, pow_add]; ring
        _ ≤ C_new * (1 + ‖q‖) ^ d_new * (1 + ‖u‖) ^ d_new := by
            gcongr
            exact le_max_right _ _

private theorem singDerivBound_ofReal {N k : ℕ} {A : Momentum → Momentum → ℝ}
    (hA : SingDerivBound N k A) :
    SingDerivBound N k (fun q u => (A q u : ℂ)) := by
  rcases hA with ⟨hAs, d, C, hC, hb⟩
  refine ⟨fun q => Complex.ofRealCLM.contDiff.comp_contDiffOn (hAs q), d, C, hC,
    fun n hn v hv q u hu => ?_⟩
  rw [dirDeriv_iterate_ofReal isOpen_compl_singleton v (hAs q) n hu, Complex.norm_real]
  exact hb n hn v hv q u hu

private theorem singDerivBound_mul_vanishing {N k : ℕ} {A φ : Momentum → Momentum → ℂ}
    (hA : SingDerivBound N (k + 1) A) (hφ : PolyDerivBound N φ)
    (hφ0 : ∃ C0, 0 ≤ C0 ∧ ∀ q u : Momentum, ‖φ q u‖ ≤ C0 * ‖u‖) :
    SingDerivBound N k (fun q u => φ q u * A q u) := by
  rcases hA with ⟨hAs, dA, CA, hCA, hbA⟩
  rcases hφ with ⟨hφs, dφ, Cφ, hCφ, hbφ⟩
  rcases hφ0 with ⟨C0, hC0, hb0⟩
  set K : ℝ := max C0 Cφ
  have hK : 0 ≤ K := le_trans hC0 (le_max_left _ _)
  refine ⟨fun q => (hφs q).contDiffOn.mul (hAs q), dA + dφ + N, (2 : ℝ) ^ N * K * CA, by positivity,
    fun n hn v hv q u hu => ?_⟩
  rw [dirDeriv_iterate_mul isOpen_compl_singleton v (hφs q).contDiffOn (hAs q) n hu]
  have hsum_choose : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n ij.1 : ℝ) = (2 : ℝ) ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => (Nat.choose n ij.1 : ℝ)) n]
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n)
  calc ‖u‖ ^ (n + k) * ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) • ((dirDeriv v)^[ij.1] (φ q) u * (dirDeriv v)^[ij.2] (A q) u)‖
      ≤ ‖u‖ ^ (n + k) * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖(Nat.choose n ij.1 : ℝ) • ((dirDeriv v)^[ij.1] (φ q) u * (dirDeriv v)^[ij.2] (A q) u)‖ := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) *
            (‖u‖ ^ (n + k) * ‖(dirDeriv v)^[ij.1] (φ q) u‖ * ‖(dirDeriv v)^[ij.2] (A q) u‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_mul]; ring
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) *
            (K * CA * (1 + ‖q‖) ^ (dA + dφ + N) * (1 + ‖u‖) ^ (dA + dφ + N)) := by
        refine Finset.sum_le_sum fun ij hij => ?_
        have hij_sum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        by_cases h0 : ij.1 = 0
        · have h2 : ij.2 = n := by omega
          have hq : (1 + ‖q‖) ^ dA ≤ (1 + ‖q‖) ^ (dA + dφ + N) :=
            pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
          have hu' : (1 + ‖u‖) ^ dA ≤ (1 + ‖u‖) ^ (dA + dφ + N) :=
            pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
          rw [h0, h2, Function.iterate_zero, id_eq]
          calc ‖u‖ ^ (n + k) * ‖φ q u‖ * ‖(dirDeriv v)^[n] (A q) u‖
              ≤ ‖u‖ ^ (n + k) * (C0 * ‖u‖) * ‖(dirDeriv v)^[n] (A q) u‖ := by
                gcongr; exact hb0 q u
            _ = C0 * (‖u‖ ^ (n + (k + 1)) * ‖(dirDeriv v)^[n] (A q) u‖) := by
                rw [show n + (k + 1) = n + k + 1 by omega, pow_succ]; ring
            _ ≤ K * (CA * (1 + ‖q‖) ^ dA * (1 + ‖u‖) ^ dA) :=
                mul_le_mul (le_max_left _ _) (hbA n hn v hv q u hu) (by positivity) hK
            _ ≤ K * (CA * (1 + ‖q‖) ^ (dA + dφ + N) * (1 + ‖u‖) ^ (dA + dφ + N)) := by gcongr
            _ = K * CA * (1 + ‖q‖) ^ (dA + dφ + N) * (1 + ‖u‖) ^ (dA + dφ + N) := by ring
        · have h1 : 1 ≤ ij.1 := by omega
          have hpow : ‖u‖ ^ (n + k) = ‖u‖ ^ (ij.1 - 1) * ‖u‖ ^ (ij.2 + (k + 1)) := by
            rw [← pow_add, show ij.1 - 1 + (ij.2 + (k + 1)) = n + k by omega]
          have hu_le : ‖u‖ ^ (ij.1 - 1) ≤ (1 + ‖u‖) ^ N := by
            calc ‖u‖ ^ (ij.1 - 1) ≤ (1 + ‖u‖) ^ (ij.1 - 1) :=
                  pow_le_pow_left₀ (norm_nonneg u) (by linarith) _
              _ ≤ (1 + ‖u‖) ^ N := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
          have hq : (1 + ‖q‖) ^ (dφ + dA) ≤ (1 + ‖q‖) ^ (dA + dφ + N) :=
            pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
          calc ‖u‖ ^ (n + k) * ‖(dirDeriv v)^[ij.1] (φ q) u‖ * ‖(dirDeriv v)^[ij.2] (A q) u‖
              = ‖u‖ ^ (ij.1 - 1) * ‖(dirDeriv v)^[ij.1] (φ q) u‖ *
                  (‖u‖ ^ (ij.2 + (k + 1)) * ‖(dirDeriv v)^[ij.2] (A q) u‖) := by
                rw [hpow]; ring
            _ ≤ (1 + ‖u‖) ^ N * (Cφ * (1 + ‖q‖) ^ dφ * (1 + ‖u‖) ^ dφ) *
                  (CA * (1 + ‖q‖) ^ dA * (1 + ‖u‖) ^ dA) :=
                mul_le_mul
                  (mul_le_mul hu_le (hbφ ij.1 (by omega) v hv q u) (norm_nonneg _) (by positivity))
                  (hbA ij.2 (by omega) v hv q u hu) (by positivity) (by positivity)
            _ = Cφ * CA * (1 + ‖q‖) ^ (dφ + dA) * (1 + ‖u‖) ^ (dA + dφ + N) := by
                rw [pow_add, pow_add, pow_add]; ring
            _ ≤ K * CA * (1 + ‖q‖) ^ (dA + dφ + N) * (1 + ‖u‖) ^ (dA + dφ + N) := by
                gcongr
                exact le_max_right _ _
    _ = (2 : ℝ) ^ n * K * CA * (1 + ‖q‖) ^ (dA + dφ + N) * (1 + ‖u‖) ^ (dA + dφ + N) := by
        rw [← Finset.sum_mul, hsum_choose]; ring
    _ ≤ (2 : ℝ) ^ N * K * CA * (1 + ‖q‖) ^ (dA + dφ + N) * (1 + ‖u‖) ^ (dA + dφ + N) := by
        have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hn
        gcongr

private theorem rapid_shifted_schwartz_bound (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    {N : ℕ} (M : ℕ) {H : Momentum → Momentum → ℂ} (hH : PolyDerivBound N H) :
    (∀ q, ContDiff ℝ ∞ (fun u => H q u *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + u)) * massShellRestrictionFn m hm f q)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ q u : Momentum,
      (1 + ‖q‖) ^ M * (1 + ‖u‖) ^ M *
        ‖(dirDeriv v)^[n] (fun w => H q w *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w)) * massShellRestrictionFn m hm f q) u‖ ≤ C := by
  rcases hH with ⟨hHs, dH, CH, hCH, hbH⟩
  obtain ⟨C1, hC1, hb1⟩ := schwartz_dirDeriv_decay m hm f N (dH + M)
  obtain ⟨C2, hC2, hb2⟩ := schwartz_poly_decay m hm f (2 * (dH + M))
  have hsmooth (q : Momentum) : ContDiff ℝ ∞ (fun u => H q u *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + u)) * massShellRestrictionFn m hm f q) :=
    ((hHs q).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      ((massShellRestrictionFn_contDiff m hm f).comp (contDiff_const.add contDiff_id)))).mul contDiff_const
  refine ⟨hsmooth, (2 : ℝ) ^ N * CH * C1 * C2, by positivity, fun n hn v hv q u => ?_⟩
  have hconst_mul : (fun w => H q w *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w)) * massShellRestrictionFn m hm f q) =
      fun w => (H q w * (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w))) *
        massShellRestrictionFn m hm f q := rfl
  have hsm_conj : ContDiff ℝ ∞ (fun w => (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w))) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      ((massShellRestrictionFn_contDiff m hm f).comp (contDiff_const.add contDiff_id))
  have hpull : (dirDeriv v)^[n] (fun w => H q w *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w)) * massShellRestrictionFn m hm f q) u =
      (dirDeriv v)^[n] (fun w => H q w * (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w))) u *
        massShellRestrictionFn m hm f q := by
    rw [dirDeriv_iterate_mul isOpen_univ v ((hHs q).mul hsm_conj).contDiffOn contDiff_const.contDiffOn
      n (Set.mem_univ u)]
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have h2 : 1 ≤ ij.2 := by
        by_contra h0
        have he2 : ij.2 = 0 := by omega
        have he1 : ij.1 = n := by omega
        exact hne (Prod.ext he1 he2)
      rw [dirDeriv_iterate_const v _ h2 u, mul_zero, smul_zero]
    · intro hnot
      exact False.elim (hnot (by simp))
  rw [hpull, norm_mul,
    dirDeriv_iterate_mul isOpen_univ v (hHs q).contDiffOn hsm_conj.contDiffOn n (Set.mem_univ u)]
  have hsum_choose : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n ij.1 : ℝ) = (2 : ℝ) ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => (Nat.choose n ij.1 : ℝ)) n]
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n)
  have hpeetre : (1 + ‖u‖) ^ (dH + M) ≤ (1 + ‖q‖) ^ (dH + M) * (1 + ‖q + u‖) ^ (dH + M) := by
    calc (1 + ‖u‖) ^ (dH + M) ≤ ((1 + ‖q‖) * (1 + ‖q + u‖)) ^ (dH + M) :=
          pow_le_pow_left₀ (by positivity) (peetre_ineq q u) _
      _ = (1 + ‖q‖) ^ (dH + M) * (1 + ‖q + u‖) ^ (dH + M) := mul_pow _ _ _
  calc (1 + ‖q‖) ^ M * (1 + ‖u‖) ^ M *
        (‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) •
            ((dirDeriv v)^[ij.1] (H q) u *
              (dirDeriv v)^[ij.2] (fun w => (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w))) u)‖ *
          ‖massShellRestrictionFn m hm f q‖)
      ≤ (1 + ‖q‖) ^ M * (1 + ‖u‖) ^ M *
        ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖(Nat.choose n ij.1 : ℝ) •
            ((dirDeriv v)^[ij.1] (H q) u *
              (dirDeriv v)^[ij.2] (fun w => (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w))) u)‖) *
          ‖massShellRestrictionFn m hm f q‖) := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) *
            ((1 + ‖q‖) ^ M * (1 + ‖u‖) ^ M * ‖(dirDeriv v)^[ij.1] (H q) u‖ *
              ‖(dirDeriv v)^[ij.2] (fun w => (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w))) u‖ *
              ‖massShellRestrictionFn m hm f q‖) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_mul]; ring
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n ij.1 : ℝ) * (CH * C1 * C2) := by
        refine Finset.sum_le_sum fun ij hij => ?_
        have hij_sum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hconj_eq : ‖(dirDeriv v)^[ij.2] (fun w => (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + w))) u‖ =
            ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) (q + u)‖ := by
          have hsm_shift : ContDiffOn ℝ ∞ (fun w : Momentum => massShellRestrictionFn m hm f (q + w)) Set.univ :=
            ((massShellRestrictionFn_contDiff m hm f).comp (contDiff_const.add contDiff_id)).contDiffOn
          rw [dirDeriv_iterate_conj isOpen_univ v hsm_shift ij.2 (Set.mem_univ u),
            RCLike.norm_conj,
            dirDeriv_iterate_comp_add_left v q (massShellRestrictionFn_contDiff m hm f) ij.2 u]
        rw [hconj_eq]
        calc (1 + ‖q‖) ^ M * (1 + ‖u‖) ^ M * ‖(dirDeriv v)^[ij.1] (H q) u‖ *
              ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) (q + u)‖ *
              ‖massShellRestrictionFn m hm f q‖
            ≤ (1 + ‖q‖) ^ M * (1 + ‖u‖) ^ M * (CH * (1 + ‖q‖) ^ dH * (1 + ‖u‖) ^ dH) *
              ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) (q + u)‖ *
              ‖massShellRestrictionFn m hm f q‖ := by
              gcongr; exact hbH ij.1 (by omega) v hv q u
          _ = CH * ((1 + ‖q‖) ^ (dH + M) * (1 + ‖u‖) ^ (dH + M) *
                ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) (q + u)‖ *
                ‖massShellRestrictionFn m hm f q‖) := by
              rw [pow_add, pow_add]; ring
          _ ≤ CH * ((1 + ‖q‖) ^ (dH + M) * ((1 + ‖q‖) ^ (dH + M) * (1 + ‖q + u‖) ^ (dH + M)) *
                ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) (q + u)‖ *
                ‖massShellRestrictionFn m hm f q‖) := by gcongr
          _ = CH * ((1 + ‖q + u‖) ^ (dH + M) *
                ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) (q + u)‖) *
                ((1 + ‖q‖) ^ (2 * (dH + M)) * ‖massShellRestrictionFn m hm f q‖) := by
              rw [two_mul, pow_add]; ring
          _ ≤ CH * C1 * C2 := by
              gcongr
              · exact hb1 ij.2 (by omega) v hv (q + u)
              · exact hb2 q
    _ = (2 : ℝ) ^ n * CH * C1 * C2 := by rw [← Finset.sum_mul, hsum_choose]; ring
    _ ≤ (2 : ℝ) ^ N * CH * C1 * C2 := by
        have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hn
        gcongr

private theorem singDerivBound_mul_rapid {N k : ℕ} {A W : Momentum → Momentum → ℂ}
    (hA : SingDerivBound N k A)
    (hWs : ∀ q, ContDiff ℝ ∞ (W q))
    (hWb : ∀ M : ℕ, ∃ CW : ℝ, 0 ≤ CW ∧ ∀ n ≤ N, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ q u : Momentum,
      (1 + ‖q‖) ^ M * (1 + ‖u‖) ^ M * ‖(dirDeriv v)^[n] (W q) u‖ ≤ CW) :
    (∀ q, ContDiffOn ℝ ∞ (fun u => A q u * W q u) ({0}ᶜ : Set Momentum)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ q u : Momentum, u ≠ 0 →
      ‖u‖ ^ (n + k) * ‖(dirDeriv v)^[n] (fun w => A q w * W q w) u‖ ≤
        (C * radialSingWeight 0 q) * radialSingWeight 0 u := by
  rcases hA with ⟨hAs, dA, CA, hCA, hbA⟩
  obtain ⟨CW, hCW, hbW⟩ := hWb (dA + N + 4)
  refine ⟨fun q => (hAs q).mul (hWs q).contDiffOn, (2 : ℝ) ^ N * CA * CW, by positivity,
    fun n hn v hv q u hu => ?_⟩
  rw [dirDeriv_iterate_mul isOpen_compl_singleton v (hAs q) (hWs q).contDiffOn n hu]
  have hsum_choose : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n ij.1 : ℝ) = (2 : ℝ) ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => (Nat.choose n ij.1 : ℝ)) n]
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n)
  have hq4 : 0 < (1 + ‖q‖) ^ 4 := by positivity
  have hu4 : 0 < (1 + ‖u‖) ^ 4 := by positivity
  simp only [radialSingWeight, pow_zero, inv_one, mul_one]
  rw [show (2 : ℝ) ^ N * CA * CW * ((1 + ‖q‖) ^ 4)⁻¹ * ((1 + ‖u‖) ^ 4)⁻¹ =
    ((2 : ℝ) ^ N * CA * CW) * (((1 + ‖q‖) ^ 4)⁻¹ * ((1 + ‖u‖) ^ 4)⁻¹) by ring,
    ← mul_inv, le_mul_inv_iff₀ (mul_pos hq4 hu4)]
  calc ‖u‖ ^ (n + k) * ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) • ((dirDeriv v)^[ij.1] (A q) u * (dirDeriv v)^[ij.2] (W q) u)‖ *
        ((1 + ‖q‖) ^ 4 * (1 + ‖u‖) ^ 4)
      ≤ ‖u‖ ^ (n + k) * (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖(Nat.choose n ij.1 : ℝ) • ((dirDeriv v)^[ij.1] (A q) u * (dirDeriv v)^[ij.2] (W q) u)‖) *
        ((1 + ‖q‖) ^ 4 * (1 + ‖u‖) ^ 4) := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose n ij.1 : ℝ) *
            ((1 + ‖q‖) ^ 4 * (1 + ‖u‖) ^ 4 *
              (‖u‖ ^ (n + k) * ‖(dirDeriv v)^[ij.1] (A q) u‖ * ‖(dirDeriv v)^[ij.2] (W q) u‖)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_mul]; ring
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n ij.1 : ℝ) * (CA * CW) := by
        refine Finset.sum_le_sum fun ij hij => ?_
        have hij_sum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hpow : ‖u‖ ^ (n + k) = ‖u‖ ^ ij.2 * ‖u‖ ^ (ij.1 + k) := by
          rw [← pow_add, show ij.2 + (ij.1 + k) = n + k by omega]
        have hu_le : ‖u‖ ^ ij.2 ≤ (1 + ‖u‖) ^ N := by
          calc ‖u‖ ^ ij.2 ≤ (1 + ‖u‖) ^ ij.2 := pow_le_pow_left₀ (norm_nonneg u) (by linarith) _
            _ ≤ (1 + ‖u‖) ^ N := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
        have hq_le : (1 + ‖q‖) ^ (dA + 4) ≤ (1 + ‖q‖) ^ (dA + N + 4) :=
          pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
        calc (1 + ‖q‖) ^ 4 * (1 + ‖u‖) ^ 4 *
              (‖u‖ ^ (n + k) * ‖(dirDeriv v)^[ij.1] (A q) u‖ * ‖(dirDeriv v)^[ij.2] (W q) u‖)
            = (1 + ‖q‖) ^ 4 * (1 + ‖u‖) ^ 4 * ‖u‖ ^ ij.2 *
                (‖u‖ ^ (ij.1 + k) * ‖(dirDeriv v)^[ij.1] (A q) u‖) *
                ‖(dirDeriv v)^[ij.2] (W q) u‖ := by
              rw [hpow]; ring
          _ ≤ (1 + ‖q‖) ^ 4 * (1 + ‖u‖) ^ 4 * (1 + ‖u‖) ^ N *
                (CA * (1 + ‖q‖) ^ dA * (1 + ‖u‖) ^ dA) *
                ‖(dirDeriv v)^[ij.2] (W q) u‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hu_le (by positivity))
                  (hbA ij.1 (by omega) v hv q u hu) (by positivity) (by positivity))
                (norm_nonneg _)
          _ = CA * ((1 + ‖q‖) ^ (dA + 4) * (1 + ‖u‖) ^ (dA + N + 4) * ‖(dirDeriv v)^[ij.2] (W q) u‖) := by
              rw [pow_add, pow_add, pow_add]; ring
          _ ≤ CA * ((1 + ‖q‖) ^ (dA + N + 4) * (1 + ‖u‖) ^ (dA + N + 4) * ‖(dirDeriv v)^[ij.2] (W q) u‖) := by
              gcongr
          _ ≤ CA * CW := by gcongr; exact hbW ij.2 (by omega) v hv q u
    _ = (2 : ℝ) ^ n * CA * CW := by rw [← Finset.sum_mul, hsum_choose]; ring
    _ ≤ (2 : ℝ) ^ N * CA * CW := by
        have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hn
        gcongr

private theorem oscillatory_singular_decay (s k : ℕ) (hsk : s + k = 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Momentum → ℂ) (M : ℝ),
      ContDiffOn ℝ ∞ F ({0}ᶜ : Set Momentum) →
      0 ≤ M →
      (∀ r ≤ s + 2, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ u : Momentum, u ≠ 0 →
        ‖u‖ ^ (r + k) * ‖(dirDeriv v)^[r] F u‖ ≤ M * radialSingWeight 0 u) →
      ∀ x : Fin 4 → ℝ, x 0 = 0 →
        (1 + ‖x‖) ^ (s + 1) *
          ‖∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) * F u‖ ≤
          K * M := by
  let χ : ContDiffBump (0 : Momentum) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ_bnd : ∃ B : ℝ, 1 ≤ B ∧ ∀ n ≤ s + 2, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ w : Momentum,
      |(dirDeriv v)^[n] (fun z : Momentum => (χ z : ℝ)) w| ≤ B := by
    have hcomp : HasCompactSupport (fun z : Momentum => (χ z : ℝ)) := χ.hasCompactSupport
    have hsm : ContDiff ℝ ∞ (fun z : Momentum => (χ z : ℝ)) := χ.contDiff
    have hsingle (n : ℕ) : ∃ Bn : ℝ, 0 ≤ Bn ∧ ∀ w : Momentum,
        ‖iteratedFDeriv ℝ n (fun z : Momentum => (χ z : ℝ)) w‖ ≤ Bn := by
      have hc : Continuous (fun w : Momentum => ‖iteratedFDeriv ℝ n (fun z : Momentum => (χ z : ℝ)) w‖) :=
        (hsm.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
      obtain ⟨w₀, hw₀⟩ := hc.exists_forall_ge_of_hasCompactSupport ((hcomp.iteratedFDeriv n).norm)
      exact ⟨‖iteratedFDeriv ℝ n (fun z : Momentum => (χ z : ℝ)) w₀‖, norm_nonneg _, hw₀⟩
    choose Bn hBn0 hBn using hsingle
    refine ⟨1 + ∑ n ∈ Finset.range (s + 3), Bn n,
      by linarith [Finset.sum_nonneg (s := Finset.range (s + 3)) fun n _ => hBn0 n], fun n hn v hv w => ?_⟩
    have h1 := norm_dirDeriv_iterate_le_iteratedFDeriv hv hsm n w
    rw [Real.norm_eq_abs] at h1
    have h2 : Bn n ≤ ∑ j ∈ Finset.range (s + 3), Bn j :=
      Finset.single_le_sum (fun j _ => hBn0 j) (Finset.mem_range.mpr (by omega))
    linarith [hBn n w]
  rcases hχ_bnd with ⟨B, hB1, hB⟩
  have hB0 : 0 ≤ B := by linarith
  let V3 : ℝ := (3 : ℝ) * (volume : Measure Momentum).real (Metric.ball 0 1)
  have hV3 : 0 ≤ V3 := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  let Irad : ℝ := ∫ u : Momentum, radialSingWeight k u
  have hIrad : 0 ≤ Irad := integral_nonneg fun u => by unfold radialSingWeight; positivity
  let K : ℝ := max ((2 : ℝ) ^ (s + 1) * Irad)
    ((2 : ℝ) ^ (s + 1) * (V3 + 2 * B * V3 / Real.pi ^ (s + 2)))
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), fun F M hFs hM hFb x hx0 => ?_⟩
  let E : Momentum → ℂ := fun u =>
    Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I)
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (innerSL ℝ (xSp x)).continuous)).mul continuous_const)
  have hF_meas : AEStronglyMeasurable F volume := by
    have hcont_on : ContinuousOn F ({0}ᶜ : Set Momentum) := hFs.continuousOn
    have hm : AEStronglyMeasurable F (volume.restrict ({0}ᶜ : Set Momentum)) :=
      hcont_on.aestronglyMeasurable isOpen_compl_singleton.measurableSet
    rwa [restrict_compl_singleton] at hm
  have hae_ne : ∀ᵐ u : Momentum ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simpa using (measure_singleton (0 : Momentum) : (volume : Measure Momentum) {0} = 0)
  have hF_bound0 : ∀ u : Momentum, u ≠ 0 → ‖F u‖ ≤ M * radialSingWeight k u := fun u hu => by
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have h0 := hFb 0 (Nat.zero_le _) 0 (by simp) u hu
    simp only [Function.iterate_zero, id_eq, zero_add] at h0
    unfold radialSingWeight at h0 ⊢
    simp only [pow_zero, inv_one, mul_one] at h0
    rw [show M * (((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ k)⁻¹) = (M * ((1 + ‖u‖) ^ 4)⁻¹) * (‖u‖ ^ k)⁻¹ by ring,
      le_mul_inv_iff₀ (pow_pos hu_pos k), mul_comm]
    exact h0
  have hF_int : Integrable F volume := by
    refine ((integrable_radialSingWeight k (by omega)).const_mul M).mono' hF_meas ?_
    filter_upwards [hae_ne] with u hu
    exact hF_bound0 u hu
  have hEF_int : Integrable (fun u => E u * F u) volume := by
    refine hF_int.norm.mono' (hE_cont.aestronglyMeasurable.mul hF_meas) ?_
    filter_upwards with u
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set R : ℝ := ‖x‖
  have hR0 : 0 ≤ R := norm_nonneg x
  by_cases hR1 : R ≤ 1
  · have h1R : (1 + R) ^ (s + 1) ≤ (2 : ℝ) ^ (s + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (s + 1)
    have hint_le : ‖∫ u : Momentum, E u * F u‖ ≤ M * Irad := by
      calc ‖∫ u : Momentum, E u * F u‖
          ≤ ∫ u : Momentum, ‖E u * F u‖ := norm_integral_le_integral_norm _
        _ = ∫ u : Momentum, ‖F u‖ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ ∫ u : Momentum, M * radialSingWeight k u := by
            refine integral_mono_ae hF_int.norm ((integrable_radialSingWeight k (by omega)).const_mul M) ?_
            filter_upwards [hae_ne] with u hu
            exact hF_bound0 u hu
        _ = M * Irad := integral_const_mul M _
    calc (1 + R) ^ (s + 1) * ‖∫ u : Momentum, E u * F u‖
        ≤ (2 : ℝ) ^ (s + 1) * (M * Irad) :=
          mul_le_mul h1R hint_le (norm_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ (s + 1) * Irad) * M := by ring
      _ ≤ K * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  · push Not at hR1
    have hRpos : 0 < R := lt_trans zero_lt_one hR1
    have h1R : (1 + R) ^ (s + 1) ≤ (2 : ℝ) ^ (s + 1) * R ^ (s + 1) := by
      calc (1 + R) ^ (s + 1) ≤ (2 * R) ^ (s + 1) :=
            pow_le_pow_left₀ (by linarith) (by linarith) (s + 1)
        _ = (2 : ℝ) ^ (s + 1) * R ^ (s + 1) := mul_pow 2 R (s + 1)
    obtain ⟨j, hj⟩ := exists_coord_inner_eq_norm hx0
    let v : Momentum := EuclideanSpace.single j (1 : ℝ)
    have hv_norm : ‖v‖ = 1 := by simp [v]
    have hv_le : ‖v‖ ≤ 1 := hv_norm.le
    let φ_R : Momentum → ℝ := fun u => χ (R • u)
    let ψ_R : Momentum → ℝ := fun u => 1 - χ (R • u)
    let F_in : Momentum → ℂ := fun u => (φ_R u : ℂ) * F u
    let F_out : Momentum → ℂ := fun u => (ψ_R u : ℂ) * F u
    have hφ_cont : Continuous φ_R := χ.continuous.comp ((continuous_const : Continuous fun _ : Momentum => R).smul continuous_id)
    have hψ_cont : Continuous ψ_R := continuous_const.sub hφ_cont
    have hEF_in_int : Integrable (fun u => E u * F_in u) volume := by
      refine hF_int.norm.mono'
        (hE_cont.aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable.mul hF_meas)) ?_
      filter_upwards with u
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have hEF_out_int : Integrable (fun u => E u * F_out u) volume := by
      refine hF_int.norm.mono'
        (hE_cont.aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable.mul hF_meas)) ?_
      filter_upwards with u
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [χ.nonneg (x := R • u)])
    have hsplit_int : ∫ u : Momentum, E u * F u =
        (∫ u : Momentum, E u * F_in u) + (∫ u : Momentum, E u * F_out u) := by
      rw [← integral_add hEF_in_int hEF_out_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [F_in, F_out, φ_R, ψ_R, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have h_inner_bound : R ^ (s + 1) * ‖∫ u : Momentum, E u * F_in u‖ ≤ V3 * M := by
      let gin : ℝ → ℝ := (Iio (1 / R)).indicator (fun r => (r ^ k)⁻¹)
      have hgin_int_1d : IntegrableOn (fun y : ℝ => y ^ 2 • gin y) (Ioi (0 : ℝ)) volume := by
        have h1 : IntegrableOn (fun y : ℝ => y ^ s) (Ioo 0 (1 / R)) volume :=
          (continuous_pow s).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
            Ioo_subset_Icc_self
        have h2 : IntegrableOn ((Ioo 0 (1 / R)).indicator (fun y : ℝ => y ^ s)) (Ioi (0 : ℝ)) volume :=
          ((integrable_indicator_iff measurableSet_Ioo).mpr h1).integrableOn
        refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioi
        have hy0 : 0 < y := Set.mem_Ioi.mp hy
        simp only [gin, smul_eq_mul]
        by_cases hyr : y < 1 / R
        · rw [Set.indicator_of_mem (show y ∈ Ioo 0 (1 / R) from ⟨hy0, hyr⟩),
            Set.indicator_of_mem (show y ∈ Iio (1 / R) from hyr)]
          rw [show (2 : ℕ) = s + k by omega, pow_add,
            mul_inv_cancel_right₀ (pow_ne_zero k hy0.ne')]
        · rw [Set.indicator_of_notMem (fun (h : y ∈ Ioo 0 (1 / R)) => hyr h.2),
            Set.indicator_of_notMem (show y ∉ Iio (1 / R) from hyr), mul_zero]
      have hgin_int : Integrable (fun u : Momentum => gin ‖u‖) volume := by
        rw [integrable_fun_norm_addHaar (μ := (volume : Measure Momentum))]
        have hdim : Module.finrank ℝ Momentum = 3 := by simp
        rw [hdim]
        exact hgin_int_1d
      have hgin_val : ∫ u : Momentum, gin ‖u‖ = V3 * ((1 / R) ^ (s + 1) / ((s : ℝ) + 1)) := by
        rw [integral_fun_norm_addHaar (μ := (volume : Measure Momentum))]
        have hdim : Module.finrank ℝ Momentum = 3 := by simp
        rw [hdim, show (3 : ℕ) - 1 = 2 from rfl, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
        change V3 * ∫ y in Ioi (0 : ℝ), y ^ 2 • gin y = _
        congr 1
        have hcongr : ∫ y in Ioi (0 : ℝ), y ^ 2 • gin y =
            ∫ y in Ioi (0 : ℝ), (Ioo 0 (1 / R)).indicator (fun t : ℝ => t ^ s) y := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
          have hy0 : 0 < y := Set.mem_Ioi.mp hy
          simp only [gin, smul_eq_mul]
          by_cases hyr : y < 1 / R
          · rw [Set.indicator_of_mem (show y ∈ Ioo 0 (1 / R) from ⟨hy0, hyr⟩),
              Set.indicator_of_mem (show y ∈ Iio (1 / R) from hyr)]
            rw [show (2 : ℕ) = s + k by omega, pow_add,
              mul_inv_cancel_right₀ (pow_ne_zero k hy0.ne')]
          · rw [Set.indicator_of_notMem (fun (h : y ∈ Ioo 0 (1 / R)) => hyr h.2),
              Set.indicator_of_notMem (show y ∉ Iio (1 / R) from hyr), mul_zero]
        rw [hcongr, setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (fun y (hy : y ∈ Ioo 0 (1 / R)) => hy.1), ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / R),
          integral_pow, zero_pow (Nat.succ_ne_zero s), sub_zero]
      have hdom : ‖∫ u : Momentum, E u * F_in u‖ ≤ M * ∫ u : Momentum, gin ‖u‖ := by
        calc ‖∫ u : Momentum, E u * F_in u‖
            ≤ ∫ u : Momentum, ‖E u * F_in u‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ u : Momentum, M * gin ‖u‖ := by
              refine integral_mono_ae hEF_in_int.norm (hgin_int.const_mul M) ?_
              filter_upwards [hae_ne] with u hu
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
              by_cases hur : ‖u‖ < 1 / R
              · simp only [gin, Set.indicator_of_mem (show ‖u‖ ∈ Iio (1 / R) from hur)]
                have hrad_le : radialSingWeight k u ≤ (‖u‖ ^ k)⁻¹ := by
                  unfold radialSingWeight
                  have h4 : ((1 + ‖u‖) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
                    (one_le_pow₀ (by linarith [norm_nonneg u]))
                  exact mul_le_of_le_one_left (by positivity) h4
                calc χ (R • u) * ‖F u‖ ≤ 1 * ‖F u‖ :=
                      mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
                  _ = ‖F u‖ := one_mul _
                  _ ≤ M * radialSingWeight k u := hF_bound0 u hu
                  _ ≤ M * (‖u‖ ^ k)⁻¹ := mul_le_mul_of_nonneg_left hrad_le hM
              · have hge : (1 : ℝ) ≤ dist (R • u) 0 := by
                  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
                  have h1 : 1 / R ≤ ‖u‖ := not_lt.mp hur
                  have h2 := mul_le_mul_of_nonneg_left h1 hRpos.le
                  rwa [mul_one_div_cancel hRpos.ne'] at h2
                have hzero : χ (R • u) = 0 := χ.zero_of_le_dist hge
                rw [hzero, zero_mul]
                have hgin_nn : 0 ≤ gin ‖u‖ := by
                  by_cases hmem : ‖u‖ ∈ Iio (1 / R)
                  · simp only [gin, Set.indicator_of_mem hmem]
                    positivity
                  · simp only [gin, Set.indicator_of_notMem hmem, le_refl]
                exact mul_nonneg hM hgin_nn
          _ = M * ∫ u : Momentum, gin ‖u‖ := integral_const_mul M _
      have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
      calc R ^ (s + 1) * ‖∫ u : Momentum, E u * F_in u‖
          ≤ R ^ (s + 1) * (M * (V3 * ((1 / R) ^ (s + 1) / ((s : ℝ) + 1)))) := by
            rw [← hgin_val]
            exact mul_le_mul_of_nonneg_left hdom (pow_nonneg hRpos.le _)
        _ = V3 * M * ((R * (1 / R)) ^ (s + 1) / ((s : ℝ) + 1)) := by
            rw [mul_pow]; ring
        _ = V3 * M * (1 / ((s : ℝ) + 1)) := by
            rw [mul_one_div_cancel hRpos.ne', one_pow]
        _ ≤ V3 * M * 1 := by
            gcongr
            exact div_le_one_of_le₀ hs1 (by positivity)
        _ = V3 * M := mul_one _
    have h_outer_bound : R ^ (s + 1) * ‖∫ u : Momentum, E u * F_out u‖ ≤
        (2 * B * V3 / Real.pi ^ (s + 2)) * M := by
      have hψ_smooth : ContDiff ℝ ∞ ψ_R :=
        contDiff_const.sub (χ.contDiff.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : Momentum => R).smul contDiff_id))
      have hF_out_zero_ball : ∀ w ∈ Metric.ball (0 : Momentum) (1 / (2 * R)), F_out w = 0 := by
        intro w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hmem : R • w ∈ Metric.closedBall (0 : Momentum) (1 / 2) := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
          have h1 := mul_le_mul_of_nonneg_left hw.le hRpos.le
          have h2 : R * (1 / (2 * R)) = 1 / 2 := by field_simp [hRpos.ne']
          linarith
        have h1 : χ (R • w) = 1 := χ.one_of_mem_closedBall hmem
        simp only [F_out, ψ_R, h1, sub_self, Complex.ofReal_zero, zero_mul]
      have hF_out_smooth : ContDiff ℝ ∞ F_out := by
        rw [contDiff_iff_contDiffAt]
        intro u
        by_cases hu : u = 0
        · subst hu
          have hev : F_out =ᶠ[𝓝 (0 : Momentum)] 0 :=
            Filter.eventuallyEq_of_mem
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < 1 / (2 * R))))
              hF_out_zero_ball
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · exact (Complex.ofRealCLM.contDiff.comp hψ_smooth).contDiffAt.mul
            (hFs.contDiffAt (isOpen_compl_singleton.mem_nhds hu))
      have hF_out_deriv : ∀ r ≤ s + 2, ∀ u : Momentum,
          (‖u‖ < 1 / (2 * R) → (dirDeriv v)^[r] F_out u = 0) ∧
          (1 / (2 * R) ≤ ‖u‖ →
            ‖(dirDeriv v)^[r] F_out u‖ ≤
              (2 : ℝ) ^ r * B * M * radialSingWeight 0 u * (‖u‖ ^ (r + k))⁻¹) := by
        intro r hr u
        constructor
        · intro hu_lt
          have hzero : ∀ w ∈ Metric.ball (0 : Momentum) (1 / (2 * R)), F_out w = (0 : ℂ) :=
            hF_out_zero_ball
          rw [dirDeriv_iterate_congr_open Metric.isOpen_ball v hzero r
            (by rwa [Metric.mem_ball, dist_zero_right])]
          cases r with
          | zero => rfl
          | succ r' => exact dirDeriv_iterate_const v (0 : ℂ) (Nat.succ_pos r') u
        · intro hu_ge
          have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu_ge
          have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
          have hF_out_eq : F_out = fun w => (ψ_R w : ℂ) * F w := rfl
          have hψc : ContDiffOn ℝ ∞ (fun w : Momentum => (ψ_R w : ℂ)) ({0}ᶜ : Set Momentum) :=
            (Complex.ofRealCLM.contDiff.comp hψ_smooth).contDiffOn
          rw [hF_out_eq, dirDeriv_iterate_mul isOpen_compl_singleton v hψc hFs r hu_ne]
          have hsum_choose : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r, (Nat.choose r ij.1 : ℝ) = (2 : ℝ) ^ r := by
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => (Nat.choose r ij.1 : ℝ)) r]
            simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
              congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose r)
          calc ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
                  (Nat.choose r ij.1 : ℝ) •
                    ((dirDeriv v)^[ij.1] (fun w => (ψ_R w : ℂ)) u * (dirDeriv v)^[ij.2] F u)‖
              ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
                  ‖(Nat.choose r ij.1 : ℝ) •
                    ((dirDeriv v)^[ij.1] (fun w => (ψ_R w : ℂ)) u * (dirDeriv v)^[ij.2] F u)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
                  (Nat.choose r ij.1 : ℝ) * (B * M * radialSingWeight 0 u * (‖u‖ ^ (r + k))⁻¹) := by
                refine Finset.sum_le_sum fun ij hij => ?_
                have hij_sum : ij.1 + ij.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_mul,
                  dirDeriv_iterate_ofReal isOpen_univ v hψ_smooth.contDiffOn ij.1 (Set.mem_univ u),
                  Complex.norm_real, Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                have hFb_j : ‖(dirDeriv v)^[ij.2] F u‖ ≤
                    M * radialSingWeight 0 u * (‖u‖ ^ (ij.2 + k))⁻¹ := by
                  rw [le_mul_inv_iff₀ (pow_pos hu_pos (ij.2 + k)), mul_comm]
                  exact hFb ij.2 (by omega) v hv_le u hu_ne
                by_cases h1 : ij.1 = 0
                · have h2 : ij.2 = r := by omega
                  rw [h1, h2, Function.iterate_zero, id_eq]
                  have hψ1 : |ψ_R u| ≤ 1 := by
                    rw [abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
                    linarith [χ.nonneg (x := R • u)]
                  rw [h2] at hFb_j
                  calc |ψ_R u| * ‖(dirDeriv v)^[r] F u‖
                      ≤ 1 * (M * radialSingWeight 0 u * (‖u‖ ^ (r + k))⁻¹) :=
                        mul_le_mul hψ1 hFb_j (norm_nonneg _) zero_le_one
                    _ ≤ B * (M * radialSingWeight 0 u * (‖u‖ ^ (r + k))⁻¹) :=
                        mul_le_mul_of_nonneg_right hB1 (by unfold radialSingWeight; positivity)
                    _ = B * M * radialSingWeight 0 u * (‖u‖ ^ (r + k))⁻¹ := by ring
                · have hij1_pos : 1 ≤ ij.1 := by omega
                  by_cases hu_big : 1 / R < ‖u‖
                  · have hopen : IsOpen {w : Momentum | 1 / R < ‖w‖} := isOpen_lt continuous_const continuous_norm
                    have hconst : ∀ w ∈ {w : Momentum | 1 / R < ‖w‖}, ψ_R w = (1 : ℝ) := fun w hw => by
                      have hw' : 1 / R < ‖w‖ := hw
                      have hge : (1 : ℝ) ≤ dist (R • w) 0 := by
                        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
                        have hmul := mul_le_mul_of_nonneg_left hw'.le hRpos.le
                        rwa [mul_one_div_cancel hRpos.ne'] at hmul
                      simp only [ψ_R, χ.zero_of_le_dist hge, sub_zero]
                    rw [dirDeriv_iterate_congr_open hopen v hconst ij.1 hu_big,
                      dirDeriv_iterate_const v (1 : ℝ) hij1_pos u, abs_zero, zero_mul]
                    unfold radialSingWeight
                    positivity
                  · push Not at hu_big
                    have hR_le : R ≤ ‖u‖⁻¹ := by
                      rw [le_inv_comm₀ hRpos hu_pos]
                      simpa [one_div] using hu_big
                    have hψ_eq : (dirDeriv v)^[ij.1] ψ_R u =
                        -(R ^ ij.1 * (dirDeriv v)^[ij.1] (fun z : Momentum => (χ z : ℝ)) (R • u)) := by
                      have hχ_R : ContDiffOn ℝ ∞ (fun w : Momentum => χ (R • w)) Set.univ :=
                        (χ.contDiff.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : Momentum => R).smul contDiff_id)).contDiffOn
                      have hsub : (dirDeriv v)^[ij.1] ψ_R u =
                          (dirDeriv v)^[ij.1] (fun _ : Momentum => (1 : ℝ)) u -
                            (dirDeriv v)^[ij.1] (fun w => χ (R • w)) u :=
                        dirDeriv_iterate_sub isOpen_univ v contDiff_const.contDiffOn
                          hχ_R ij.1 (Set.mem_univ u)
                      rw [hsub, dirDeriv_iterate_const v (1 : ℝ) hij1_pos u, zero_sub,
                        dirDeriv_iterate_comp_smul v R χ.contDiff ij.1 u, smul_eq_mul]
                    have hψ_abs : |(dirDeriv v)^[ij.1] ψ_R u| ≤ B * (‖u‖ ^ ij.1)⁻¹ := by
                      rw [hψ_eq, abs_neg, abs_mul, abs_of_pos (pow_pos hRpos ij.1)]
                      calc R ^ ij.1 * |(dirDeriv v)^[ij.1] (fun z : Momentum => (χ z : ℝ)) (R • u)|
                          ≤ (‖u‖⁻¹) ^ ij.1 * B :=
                            mul_le_mul (pow_le_pow_left₀ hRpos.le hR_le ij.1)
                              (hB ij.1 (by omega) v hv_le (R • u)) (abs_nonneg _) (by positivity)
                        _ = B * (‖u‖ ^ ij.1)⁻¹ := by rw [inv_pow]; ring
                    calc |(dirDeriv v)^[ij.1] ψ_R u| * ‖(dirDeriv v)^[ij.2] F u‖
                        ≤ (B * (‖u‖ ^ ij.1)⁻¹) * (M * radialSingWeight 0 u * (‖u‖ ^ (ij.2 + k))⁻¹) :=
                          mul_le_mul hψ_abs hFb_j (norm_nonneg _) (by positivity)
                      _ = B * M * radialSingWeight 0 u * (‖u‖ ^ (r + k))⁻¹ := by
                          rw [show r + k = ij.1 + (ij.2 + k) by omega, pow_add, mul_inv]; ring
            _ = (2 : ℝ) ^ r * B * M * radialSingWeight 0 u * (‖u‖ ^ (r + k))⁻¹ := by
                rw [← Finset.sum_mul, hsum_choose]; ring
      have hF_out_int_all : ∀ r ≤ s + 2, Integrable ((dirDeriv v)^[r] F_out) volume := by
        intro r hr
        have hcont : Continuous ((dirDeriv v)^[r] F_out) :=
          (dirDeriv_iterate_contDiff v hF_out_smooth r).continuous
        refine ((integrable_radialSingWeight 0 (by omega)).const_mul
          ((2 : ℝ) ^ r * B * M * (2 * R) ^ (r + k))).mono' hcont.aestronglyMeasurable ?_
        filter_upwards with u
        by_cases hlt : ‖u‖ < 1 / (2 * R)
        · rw [(hF_out_deriv r hr u).1 hlt, norm_zero]
          unfold radialSingWeight
          positivity
        · push Not at hlt
          have hinv_le : (‖u‖ ^ (r + k))⁻¹ ≤ (2 * R) ^ (r + k) := by
            have h1 : (2 * R)⁻¹ ≤ ‖u‖ := by simpa [one_div] using hlt
            have h2 : ‖u‖⁻¹ ≤ 2 * R := by
              rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) hlt) (by positivity)]
              exact h1
            rw [← inv_pow]
            exact pow_le_pow_left₀ (by positivity) h2 (r + k)
          calc ‖(dirDeriv v)^[r] F_out u‖
              ≤ (2 : ℝ) ^ r * B * M * radialSingWeight 0 u * (‖u‖ ^ (r + k))⁻¹ :=
                (hF_out_deriv r hr u).2 hlt
            _ ≤ (2 : ℝ) ^ r * B * M * radialSingWeight 0 u * (2 * R) ^ (r + k) := by
                gcongr
                unfold radialSingWeight
                positivity
            _ = (2 : ℝ) ^ r * B * M * (2 * R) ^ (r + k) * radialSingWeight 0 u := by ring
      have hibp := norm_integral_phase_mul_le_dirDeriv hF_out_smooth (xSp x) v (s + 2) hF_out_int_all
      rw [hj] at hibp
      let gout : ℝ → ℝ := (Ici (1 / (2 * R))).indicator (fun r => (r ^ 4)⁻¹)
      have hgout_int_1d : IntegrableOn (fun y : ℝ => y ^ 2 • gout y) (Ioi (0 : ℝ)) volume := by
        have h1 : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ici (1 / (2 * R))) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity : (0 : ℝ) < 1 / (2 * R))).congr_set_ae
            Ioi_ae_eq_Ici.symm
        have h2 : IntegrableOn ((Ici (1 / (2 * R))).indicator (fun y : ℝ => y ^ (-2 : ℝ))) (Ioi (0 : ℝ)) volume :=
          ((integrable_indicator_iff measurableSet_Ici).mpr h1).integrableOn
        refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioi
        have hy0 : 0 < y := Set.mem_Ioi.mp hy
        simp only [gout, smul_eq_mul]
        by_cases hyr : 1 / (2 * R) ≤ y
        · rw [Set.indicator_of_mem (show y ∈ Ici (1 / (2 * R)) from hyr),
            Set.indicator_of_mem (show y ∈ Ici (1 / (2 * R)) from hyr),
            Real.rpow_neg hy0.le, Real.rpow_two]
          field_simp [hy0.ne']
        · rw [Set.indicator_of_notMem (show y ∉ Ici (1 / (2 * R)) from hyr),
            Set.indicator_of_notMem (show y ∉ Ici (1 / (2 * R)) from hyr), mul_zero]
      have hgout_int : Integrable (fun u : Momentum => gout ‖u‖) volume := by
        rw [integrable_fun_norm_addHaar (μ := (volume : Measure Momentum))]
        have hdim : Module.finrank ℝ Momentum = 3 := by simp
        rw [hdim]
        exact hgout_int_1d
      have hgout_val : ∫ u : Momentum, gout ‖u‖ = V3 * (2 * R) := by
        rw [integral_fun_norm_addHaar (μ := (volume : Measure Momentum))]
        have hdim : Module.finrank ℝ Momentum = 3 := by simp
        rw [hdim, show (3 : ℕ) - 1 = 2 from rfl, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
        change V3 * ∫ y in Ioi (0 : ℝ), y ^ 2 • gout y = _
        congr 1
        have hcongr : ∫ y in Ioi (0 : ℝ), y ^ 2 • gout y =
            ∫ y in Ioi (0 : ℝ), (Ici (1 / (2 * R))).indicator (fun t : ℝ => t ^ (-2 : ℝ)) y := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
          have hy0 : 0 < y := Set.mem_Ioi.mp hy
          simp only [gout, smul_eq_mul]
          by_cases hyr : 1 / (2 * R) ≤ y
          · rw [Set.indicator_of_mem (show y ∈ Ici (1 / (2 * R)) from hyr),
              Set.indicator_of_mem (show y ∈ Ici (1 / (2 * R)) from hyr),
              Real.rpow_neg hy0.le, Real.rpow_two]
            field_simp [hy0.ne']
          · rw [Set.indicator_of_notMem (show y ∉ Ici (1 / (2 * R)) from hyr),
              Set.indicator_of_notMem (show y ∉ Ici (1 / (2 * R)) from hyr), mul_zero]
        have hsub : Ici (1 / (2 * R)) ⊆ Ioi (0 : ℝ) := fun y hy =>
          lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * R)) hy
        rw [hcongr, setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr hsub,
          integral_Ici_eq_integral_Ioi,
          integral_Ioi_rpow_of_lt (by norm_num) (by positivity : (0 : ℝ) < 1 / (2 * R))]
        norm_num
        rw [Real.rpow_neg_one]
        field_simp [hRpos.ne']
      have hL1_out : ∫ u : Momentum, ‖(dirDeriv v)^[s + 2] F_out u‖ ≤
          (2 : ℝ) ^ (s + 2) * B * M * (V3 * (2 * R)) := by
        rw [← hgout_val, ← integral_const_mul]
        refine integral_mono (hF_out_int_all (s + 2) le_rfl).norm (hgout_int.const_mul _) fun u => ?_
        by_cases hlt : ‖u‖ < 1 / (2 * R)
        · rw [(hF_out_deriv (s + 2) le_rfl u).1 hlt, norm_zero]
          exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
        · push Not at hlt
          simp only [gout, Set.indicator_of_mem (show ‖u‖ ∈ Ici (1 / (2 * R)) from hlt)]
          have hrad1 : radialSingWeight 0 u ≤ 1 := by
            unfold radialSingWeight
            simp only [pow_zero, inv_one, mul_one]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg u]))
          have hsk4 : s + 2 + k = 4 := by omega
          calc ‖(dirDeriv v)^[s + 2] F_out u‖
              ≤ (2 : ℝ) ^ (s + 2) * B * M * radialSingWeight 0 u * (‖u‖ ^ (s + 2 + k))⁻¹ :=
                (hF_out_deriv (s + 2) le_rfl u).2 hlt
            _ ≤ (2 : ℝ) ^ (s + 2) * B * M * 1 * (‖u‖ ^ 4)⁻¹ := by
                rw [hsk4]; gcongr
            _ = (2 : ℝ) ^ (s + 2) * B * M * (‖u‖ ^ 4)⁻¹ := by ring
      have hcomb := hibp.trans hL1_out
      have hpi_pos : 0 < (2 * Real.pi) ^ (s + 2) * R := by positivity
      have hlhs_eq : (2 * Real.pi * R) ^ (s + 2) * ‖∫ u : Momentum, E u * F_out u‖ =
          ((2 * Real.pi) ^ (s + 2) * R) * (R ^ (s + 1) * ‖∫ u : Momentum, E u * F_out u‖) := by
        rw [mul_pow, pow_succ]; ring
      have hrhs_eq : (2 : ℝ) ^ (s + 2) * B * M * (V3 * (2 * R)) =
          ((2 * Real.pi) ^ (s + 2) * R) * ((2 * B * V3 / Real.pi ^ (s + 2)) * M) := by
        have hpi_ne : Real.pi ^ (s + 2) ≠ 0 := pow_ne_zero _ Real.pi_pos.ne'
        rw [mul_pow]
        field_simp [hpi_ne]
      rw [hlhs_eq, hrhs_eq] at hcomb
      exact le_of_mul_le_mul_left hcomb hpi_pos
    have hR_comb : R ^ (s + 1) * ‖∫ u : Momentum, E u * F u‖ ≤
        (V3 + 2 * B * V3 / Real.pi ^ (s + 2)) * M := by
      rw [hsplit_int]
      calc R ^ (s + 1) * ‖(∫ u : Momentum, E u * F_in u) + (∫ u : Momentum, E u * F_out u)‖
          ≤ R ^ (s + 1) * (‖∫ u : Momentum, E u * F_in u‖ + ‖∫ u : Momentum, E u * F_out u‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hRpos.le _)
        _ = R ^ (s + 1) * ‖∫ u : Momentum, E u * F_in u‖ +
              R ^ (s + 1) * ‖∫ u : Momentum, E u * F_out u‖ := mul_add _ _ _
        _ ≤ V3 * M + (2 * B * V3 / Real.pi ^ (s + 2)) * M :=
            add_le_add h_inner_bound h_outer_bound
        _ = (V3 + 2 * B * V3 / Real.pi ^ (s + 2)) * M := by ring
    calc (1 + R) ^ (s + 1) * ‖∫ u : Momentum, E u * F u‖
        ≤ ((2 : ℝ) ^ (s + 1) * R ^ (s + 1)) * ‖∫ u : Momentum, E u * F u‖ :=
          mul_le_mul_of_nonneg_right h1R (norm_nonneg _)
      _ = (2 : ℝ) ^ (s + 1) * (R ^ (s + 1) * ‖∫ u : Momentum, E u * F u‖) := by ring
      _ ≤ (2 : ℝ) ^ (s + 1) * ((V3 + 2 * B * V3 / Real.pi ^ (s + 2)) * M) :=
          mul_le_mul_of_nonneg_left hR_comb (by positivity)
      _ = ((2 : ℝ) ^ (s + 1) * (V3 + 2 * B * V3 / Real.pi ^ (s + 2))) * M := by ring
      _ ≤ K * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM

private theorem traceReversedPlus_phase_eq (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (a b : Fin 4) (x : Fin 4 → ℝ) :
    traceReversedPlus m hm G f x a b =
      16 * G * (complexPhaseIntegral ((massShellMeasure m hm).prod (massShellMeasure m hm))
        (fun pq μ => waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ)
        (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) x).re := by
  rw [traceReversedPlus_apply]
  congr 1
  unfold complexPhaseIntegral
  have hint_c : Integrable (fun pq : Momentum × Momentum =>
      Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi + waveMomentum4 m hm pq.2 μi) : ℝ) *
        Complex.I) *
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)))
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
    apply integrable_massShellProd_of_volume m hm
    obtain ⟨C, hC0, hC⟩ := schwartz_poly_decay m hm f 5
    have hcont_k : ∀ μ : Fin 4, Continuous (fun p : Momentum => waveMomentum4 m hm p μ) := fun μ =>
      continuous_const.mul ((EuclideanSpace.proj μ).continuous.comp (massShellEmbed_continuous m hm))
    have hcont_f : Continuous (massShellRestrictionFn m hm f) := massShellRestrictionFn_continuous m hm f
    have hcont_pdiv : Continuous (fun pq : Momentum × Momentum => plusKernelDiv m hm pq.1 pq.2 a b) := by
      unfold plusKernelDiv
      have hcont_lin : Continuous (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
        have heq : (fun pq : Momentum × Momentum =>
            lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) =
            fun pq => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm pq.1 ν) *
              waveMomentum4 m hm pq.2 μ := rfl
        rw [heq]
        exact continuous_finsetSum Finset.univ fun μ _ =>
          (continuous_finsetSum Finset.univ fun ν _ =>
            continuous_const.mul ((hcont_k ν).comp continuous_fst)).mul
            ((hcont_k μ).comp continuous_snd)
      have hcont_num : Continuous (fun pq : Momentum × Momentum => kernelPlus m hm pq.1 pq.2 a b) := by
        unfold kernelPlus
        exact (continuous_const.mul ((((hcont_k a).comp continuous_fst).mul ((hcont_k b).comp continuous_snd)).add
          (((hcont_k b).comp continuous_fst).mul ((hcont_k a).comp continuous_snd)))).add
          (continuous_const.mul (hcont_lin.neg.add continuous_const))
      have hcont_den : Continuous (fun pq : Momentum × Momentum => plusDenom m hm pq.2 pq.1) := by
        have heq : (fun pq : Momentum × Momentum => plusDenom m hm pq.2 pq.1) =
            fun pq => ∑ μ : Fin 4,
              (∑ ν : Fin 4, minkowskiMetric μ ν * (waveMomentum4 m hm pq.1 ν + waveMomentum4 m hm pq.2 ν)) *
                (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) := rfl
        rw [heq]
        exact continuous_finsetSum Finset.univ fun μ _ =>
          (continuous_finsetSum Finset.univ fun ν _ =>
            continuous_const.mul (((hcont_k ν).comp continuous_fst).add ((hcont_k ν).comp continuous_snd))).mul
            (((hcont_k μ).comp continuous_fst).add ((hcont_k μ).comp continuous_snd))
      exact hcont_num.div hcont_den fun pq => by
        have hle := momentum_sum_lorentzInner_le m hm pq.1 pq.2
        have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
        change plusDenom m hm pq.2 pq.1 ≠ 0
        unfold plusDenom
        linarith
    have hcont : Continuous (fun pq : Momentum × Momentum =>
        Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi + waveMomentum4 m hm pq.2 μi) : ℝ) *
          Complex.I) *
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          (plusKernelDiv m hm pq.1 pq.2 a b : ℂ))) := by
      refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun μi _ =>
          continuous_const.mul (((hcont_k μi).comp continuous_fst).add
            ((hcont_k μi).comp continuous_snd)))).mul continuous_const)).mul ?_
      exact ((Complex.continuous_conj.comp (hcont_f.comp continuous_fst)).mul
        (Complex.continuous_conj.comp (hcont_f.comp continuous_snd))).mul
        (Complex.continuous_ofReal.comp hcont_pdiv)
    have hrad0 : Integrable (radialSingWeight 0) volume := integrable_radialSingWeight 0 (by omega)
    set K := C ^ 2 * (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2))
    refine ((hrad0.mul_prod hrad0).const_mul K).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with pq
    simp only [radialSingWeight, pow_zero, inv_one, mul_one]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      RCLike.norm_conj, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hden : 4 * (2 * Real.pi * m) ^ 2 ≤
        |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)| := by
      have hle := momentum_sum_lorentzInner_le m hm pq.1 pq.2
      have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
      rw [abs_of_neg (by linarith)]; linarith
    have hdiv : |plusKernelDiv m hm pq.1 pq.2 a b| ≤
        (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
          (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by
      unfold plusKernelDiv
      rw [abs_div]
      calc |kernelPlus m hm pq.1 pq.2 a b| /
            |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)|
          ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖pq.1‖) * (1 + ‖pq.2‖)) /
              (4 * (2 * Real.pi * m) ^ 2) :=
            div_le_div₀ (by positivity) (kernelPlus_abs_le m hm pq.1 pq.2 a b) (by positivity) hden
        _ = (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
              (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by ring
    have hf1 (p : Momentum) : (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖ ≤ C * ((1 + ‖p‖) ^ 4)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]
      linarith [hC p, show (1 + ‖p‖) * ‖massShellRestrictionFn m hm f p‖ * (1 + ‖p‖) ^ 4 =
        (1 + ‖p‖) ^ 5 * ‖massShellRestrictionFn m hm f p‖ by ring]
    calc ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ *
          |plusKernelDiv m hm pq.1 pq.2 a b|
        ≤ ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ *
          ((24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
            (1 + ‖pq.1‖) * (1 + ‖pq.2‖)) := by gcongr
      _ = (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
            (((1 + ‖pq.1‖) * ‖massShellRestrictionFn m hm f pq.1‖) *
             ((1 + ‖pq.2‖) * ‖massShellRestrictionFn m hm f pq.2‖)) := by ring
      _ ≤ (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
            ((C * ((1 + ‖pq.1‖) ^ 4)⁻¹) * (C * ((1 + ‖pq.2‖) ^ 4)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hf1 pq.1) (hf1 pq.2) (by positivity) (by positivity)) (by positivity)
      _ = K * (((1 + ‖pq.1‖) ^ 4)⁻¹ * ((1 + ‖pq.2‖) ^ 4)⁻¹) := by simp only [K]; ring
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only
  rw [Complex.reCLM_apply]
  unfold plusRealIntegrand
  have hre_mul (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by
    simp [Complex.mul_re]
  have hrearr : Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi + waveMomentum4 m hm pq.2 μi) : ℝ) *
      Complex.I) *
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) =
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi + waveMomentum4 m hm pq.2 μi) : ℝ) *
          Complex.I)) * (plusKernelDiv m hm pq.1 pq.2 a b : ℂ) := by ring
  rw [hrearr, hre_mul]

private theorem traceReversedMinus_phase_eq (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (a b : Fin 4) (x : Fin 4 → ℝ) :
    traceReversedMinus m hm G f x a b =
      16 * G * (complexPhaseIntegral ((massShellMeasure m hm).prod (massShellMeasure m hm))
        (fun pq μ => waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ)
        (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) x).re := by
  rw [traceReversedMinus_apply]
  congr 1
  unfold complexPhaseIntegral
  have hint_c : Integrable (fun pq : Momentum × Momentum =>
      Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi - waveMomentum4 m hm pq.2 μi) : ℝ) *
        Complex.I) *
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)))
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
    apply integrable_massShellProd_of_volume m hm
    rw [← measurePreserving_shiftShear.integrable_comp_emb
      shiftShearEquiv.toHomeomorph.measurableEmbedding]
    obtain ⟨C1, hC10, hC1⟩ := schwartz_poly_decay m hm f 6
    obtain ⟨C2, hC20, hC2⟩ := schwartz_poly_decay m hm f 12
    have hcont_k : ∀ μ : Fin 4, Continuous (fun p : Momentum => waveMomentum4 m hm p μ) := fun μ =>
      continuous_const.mul ((EuclideanSpace.proj μ).continuous.comp (massShellEmbed_continuous m hm))
    have hcont_f : Continuous (massShellRestrictionFn m hm f) := massShellRestrictionFn_continuous m hm f
    have hcont_lin : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
      have heq : (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) =
          fun pq => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm pq.1 ν) *
            waveMomentum4 m hm pq.2 μ := rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ fun μ _ =>
        (continuous_finsetSum Finset.univ fun ν _ =>
          continuous_const.mul ((hcont_k ν).comp continuous_fst)).mul
          ((hcont_k μ).comp continuous_snd)
    have hcont_num : Continuous (fun pq : Momentum × Momentum => kernelMinus m hm pq.1 pq.2 a b) := by
      unfold kernelMinus
      exact (continuous_const.mul ((((hcont_k a).comp continuous_fst).mul ((hcont_k b).comp continuous_snd)).add
        (((hcont_k b).comp continuous_fst).mul ((hcont_k a).comp continuous_snd)))).sub
        (continuous_const.mul (hcont_lin.add continuous_const))
    have hcont_den : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) := by
      have heq : (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) =
          fun pq => ∑ μ : Fin 4,
            (∑ ν : Fin 4, minkowskiMetric μ ν * (waveMomentum4 m hm pq.1 ν - waveMomentum4 m hm pq.2 ν)) *
              (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) := rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ fun μ _ =>
        (continuous_finsetSum Finset.univ fun ν _ =>
          continuous_const.mul (((hcont_k ν).comp continuous_fst).sub ((hcont_k ν).comp continuous_snd))).mul
          (((hcont_k μ).comp continuous_fst).sub ((hcont_k μ).comp continuous_snd))
    have hmeas_orig : Measurable (fun pq : Momentum × Momentum =>
        Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi - waveMomentum4 m hm pq.2 μi) : ℝ) *
          Complex.I) *
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) := by
      have hc1 : Continuous (fun pq : Momentum × Momentum =>
          Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi - waveMomentum4 m hm pq.2 μi) : ℝ) *
            Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_finsetSum Finset.univ fun μi _ =>
            continuous_const.mul (((hcont_k μi).comp continuous_fst).sub
              ((hcont_k μi).comp continuous_snd)))).mul continuous_const)
      have hc2 : Continuous (fun pq : Momentum × Momentum =>
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) * massShellRestrictionFn m hm f pq.2) :=
        (Complex.continuous_conj.comp (hcont_f.comp continuous_fst)).mul (hcont_f.comp continuous_snd)
      unfold minusKernelDiv
      exact hc1.measurable.mul (hc2.measurable.mul
        (Complex.continuous_ofReal.measurable.comp (hcont_num.measurable.div hcont_den.measurable)))
    have hrad_u : Integrable (radialSingWeight 2) volume := integrable_radialSingWeight 2 le_rfl
    have hrad_q : Integrable (radialSingWeight 0) volume := integrable_radialSingWeight 0 (by omega)
    set K := C1 * C2 * (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2)
    refine ((hrad_u.mul_prod hrad_q).const_mul K).mono'
      (hmeas_orig.comp shiftShearEquiv.continuous.measurable).aestronglyMeasurable ?_
    have hae_u : ∀ᵐ uq : Momentum × Momentum ∂((volume : Measure Momentum).prod (volume : Measure Momentum)),
        uq.1 ≠ 0 := by
      have hnull : (volume : Measure Momentum) {0} = 0 := measure_singleton 0
      have hprod_null : ((volume : Measure Momentum).prod (volume : Measure Momentum))
          ({0} ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, hnull, zero_mul]
      rw [ae_iff]
      refine measure_mono_null (fun uq huq => ?_) hprod_null
      exact ⟨by simpa using huq, Set.mem_univ _⟩
    filter_upwards [hae_u] with uq hu
    rcases uq with ⟨u, q⟩
    change ‖Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm (q + u) μi - waveMomentum4 m hm q μi) : ℝ) *
        Complex.I) *
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f (q + u)) * massShellRestrictionFn m hm f q *
          (minusKernelDiv m hm (q + u) q a b : ℂ))‖ ≤ K * (radialSingWeight 2 u * radialSingWeight 0 q)
    simp only [radialSingWeight, pow_zero, inv_one, mul_one]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hD_pos : 0 < minusDenom m hm q u := minusDenom_pos m hm q u hu
    have hD_ge := momentum_diff_lorentzInner_ge m hm (q + u) q
    rw [show ‖(q + u) - q‖ = ‖u‖ by simp] at hD_ge
    have hD_inv : (lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
        (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q))⁻¹ ≤
        (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹ := by
      have hω_le : onShellEnergy m hm (q + u) * onShellEnergy m hm q ≤
          (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) := by
        calc onShellEnergy m hm (q + u) * onShellEnergy m hm q
            ≤ ((m + 1) * (1 + ‖q + u‖)) * ((m + 1) * (1 + ‖q‖)) :=
              mul_le_mul (onShellEnergy_le_add m hm _) (onShellEnergy_le_add m hm _)
                (onShellEnergy_pos m hm _).le (by positivity)
          _ = (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) := by ring
      have h1 : (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 ≤
          (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * minusDenom m hm q u :=
        hD_ge.trans (mul_le_mul_of_nonneg_right hω_le hD_pos.le)
      change (minusDenom m hm q u)⁻¹ ≤ _
      rw [inv_eq_one_div, div_le_iff₀ hD_pos]
      have h2 : 0 < (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 := by
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        positivity
      calc (1 : ℝ) = ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2) * ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2)⁻¹ := by
            field_simp
        _ ≤ ((m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * minusDenom m hm q u) *
              ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2)⁻¹ := by gcongr
        _ = (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹ *
              minusDenom m hm q u := by field_simp
    have hdiv : |minusKernelDiv m hm (q + u) q a b| ≤
        (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
          (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹ := by
      unfold minusKernelDiv
      change |kernelMinus m hm (q + u) q a b / minusDenom m hm q u| ≤ _
      rw [abs_div, abs_of_pos hD_pos, div_eq_mul_inv]
      calc |kernelMinus m hm (q + u) q a b| *
            (lorentzInner (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q)
              (waveMomentum4 m hm (q + u) - waveMomentum4 m hm q))⁻¹
          ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖)) *
            ((m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹) :=
            mul_le_mul (kernelMinus_abs_le m hm (q + u) q a b) hD_inv (inv_nonneg.mpr hD_pos.le) (by positivity)
        _ = (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
            (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹ := by ring
    have hpeetre4 : (1 + ‖u‖) ^ 4 ≤ (1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4 := by
      calc (1 + ‖u‖) ^ 4 ≤ ((1 + ‖q‖) * (1 + ‖q + u‖)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (peetre_ineq q u) 4
        _ = (1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4 := mul_pow _ _ 4
    have hf_qu : (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ ≤
        C1 * (1 + ‖q‖) ^ 4 * ((1 + ‖u‖) ^ 4)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]
      calc (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ * (1 + ‖u‖) ^ 4
          ≤ (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ *
              ((1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4) := by gcongr
        _ = (1 + ‖q‖) ^ 4 * ((1 + ‖q + u‖) ^ 6 * ‖massShellRestrictionFn m hm f (q + u)‖) := by ring
        _ ≤ (1 + ‖q‖) ^ 4 * C1 := by gcongr; exact hC1 (q + u)
        _ = C1 * (1 + ‖q‖) ^ 4 := by ring
    have hf_q : (1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖ ≤ C2 * ((1 + ‖q‖) ^ 4)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]
      have h10 : (1 + ‖q‖) ^ 10 ≤ (1 + ‖q‖) ^ 12 :=
        pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
      calc (1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖ * (1 + ‖q‖) ^ 4
          = (1 + ‖q‖) ^ 10 * ‖massShellRestrictionFn m hm f q‖ := by ring
        _ ≤ (1 + ‖q‖) ^ 12 * ‖massShellRestrictionFn m hm f q‖ := by gcongr
        _ ≤ C2 := hC2 q
    calc ‖massShellRestrictionFn m hm f (q + u)‖ * ‖massShellRestrictionFn m hm f q‖ *
          |minusKernelDiv m hm (q + u) q a b|
        ≤ ‖massShellRestrictionFn m hm f (q + u)‖ * ‖massShellRestrictionFn m hm f q‖ *
          ((24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
            (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹) := by gcongr
      _ = (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * (‖u‖ ^ 2)⁻¹ *
            ((1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖) *
            ((1 + ‖q‖) ^ 2 * ‖massShellRestrictionFn m hm f q‖) := by ring
      _ ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * (‖u‖ ^ 2)⁻¹ *
            (C1 * (1 + ‖q‖) ^ 4 * ((1 + ‖u‖) ^ 4)⁻¹) *
            ((1 + ‖q‖) ^ 2 * ‖massShellRestrictionFn m hm f q‖) := by gcongr
      _ = (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * C1 *
            (((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ 2)⁻¹) *
            ((1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖) := by ring
      _ ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * C1 *
            (((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ 2)⁻¹) *
            (C2 * ((1 + ‖q‖) ^ 4)⁻¹) := by gcongr
      _ = K * ((((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ 2)⁻¹) * ((1 + ‖q‖) ^ 4)⁻¹) := by simp only [K]; ring
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only
  rw [Complex.reCLM_apply]
  unfold minusRealIntegrand
  have hre_mul (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by
    simp [Complex.mul_re]
  have hrearr : Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi - waveMomentum4 m hm pq.2 μi) : ℝ) *
      Complex.I) *
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) =
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi - waveMomentum4 m hm pq.2 μi) : ℝ) *
          Complex.I)) * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ) := by ring
  rw [hrearr, hre_mul]

private theorem traceReversedPlus_decay_of_poly (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (a b : Fin 4) {P : Momentum → Momentum → ℂ}
    (hP : PolyDerivBound 3 (fun q p => P p q))
    (hP_cont : Continuous (fun pq : Momentum × Momentum => P pq.1 pq.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 4 → ℝ, x 0 = 0 →
      (1 + ‖x‖) ^ 3 *
        ‖complexPhaseIntegral ((massShellMeasure m hm).prod (massShellMeasure m hm))
          (fun pq μ => waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ)
          (fun pq => P pq.1 pq.2 * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) x‖ ≤ C := by
  have h1 : PolyDerivBound 3 (fun q p =>
      ((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm p : ℂ) * P p q *
        (kernelPlus m hm p q a b : ℂ) * (plusDenomInv m hm q p : ℂ)) :=
    polyDerivBound_mul (polyDerivBound_mul (polyDerivBound_mul (polyDerivBound_mul
      (polyDerivBound_const 3 ((1 / 2 : ℝ) : ℂ))
      (polyDerivBound_ofReal (polyDerivBound_of_hasTemperateGrowth 3 (invOnShellEnergy_hasTemperateGrowth m hm))))
      hP)
      (polyDerivBound_ofReal (kernelPlus_polyDerivBound m hm a b 3)))
      (polyDerivBound_ofReal (plusDenomInv_polyDerivBound m hm 3))
  rcases h1 with ⟨hHs, dH, CH, hCH, hbH⟩
  obtain ⟨Cp, hCp, hbp⟩ := schwartz_dirDeriv_decay m hm f 3 (dH + 4)
  obtain ⟨Cq, hCq, hbq⟩ := schwartz_poly_decay m hm f (dH + 4)
  let Gp : Momentum → Momentum → ℂ := fun q p =>
    (((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm p : ℂ) * P p q *
      (kernelPlus m hm p q a b : ℂ) * (plusDenomInv m hm q p : ℂ)) *
    (starRingEnd ℂ) (massShellRestrictionFn m hm f p)
  have hGp_smooth (q : Momentum) : ContDiff ℝ ∞ (Gp q) :=
    (hHs q).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (massShellRestrictionFn_contDiff m hm f))
  let Kbase : ℝ := (2 : ℝ) ^ 3 * CH * Cp * Cq
  have hKbase : 0 ≤ Kbase := by positivity
  have hGp_bound : ∀ n ≤ 3, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ q p : Momentum,
      ‖(dirDeriv v)^[n] (Gp q) p‖ * ‖massShellRestrictionFn m hm f q‖ ≤
        Kbase * radialSingWeight 0 q * radialSingWeight 0 p := by
    intro n hn v hv q p
    change ‖(dirDeriv v)^[n] (fun w => (((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm w : ℂ) * P w q *
      (kernelPlus m hm w q a b : ℂ) * (plusDenomInv m hm q w : ℂ)) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f w)) p‖ *
      ‖massShellRestrictionFn m hm f q‖ ≤ _
    have hsm1 : ContDiffOn ℝ ∞ (fun w : Momentum =>
        ((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm w : ℂ) * P w q *
          (kernelPlus m hm w q a b : ℂ) * (plusDenomInv m hm q w : ℂ)) Set.univ := (hHs q).contDiffOn
    have hsm2 : ContDiffOn ℝ ∞ (fun w : Momentum =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f w)) Set.univ :=
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (massShellRestrictionFn_contDiff m hm f)).contDiffOn
    rw [dirDeriv_iterate_mul isOpen_univ v hsm1 hsm2 n (Set.mem_univ p)]
    have hsum_choose : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n ij.1 : ℝ) = (2 : ℝ) ^ n := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => (Nat.choose n ij.1 : ℝ)) n]
      simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n)
    simp only [radialSingWeight, pow_zero, inv_one, mul_one, Kbase]
    rw [show (2 : ℝ) ^ 3 * CH * Cp * Cq * ((1 + ‖q‖) ^ 4)⁻¹ * ((1 + ‖p‖) ^ 4)⁻¹ =
      ((2 : ℝ) ^ 3 * CH * Cp * Cq) * (((1 + ‖q‖) ^ 4)⁻¹ * ((1 + ‖p‖) ^ 4)⁻¹) by ring,
      ← mul_inv, le_mul_inv_iff₀ (mul_pos (by positivity) (by positivity))]
    calc ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            (Nat.choose n ij.1 : ℝ) •
              ((dirDeriv v)^[ij.1] (fun w => ((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm w : ℂ) * P w q *
                (kernelPlus m hm w q a b : ℂ) * (plusDenomInv m hm q w : ℂ)) p *
                (dirDeriv v)^[ij.2] (fun w => (starRingEnd ℂ) (massShellRestrictionFn m hm f w)) p)‖ *
          ‖massShellRestrictionFn m hm f q‖ * ((1 + ‖q‖) ^ 4 * (1 + ‖p‖) ^ 4)
        ≤ (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            ‖(Nat.choose n ij.1 : ℝ) •
              ((dirDeriv v)^[ij.1] (fun w => ((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm w : ℂ) * P w q *
                (kernelPlus m hm w q a b : ℂ) * (plusDenomInv m hm q w : ℂ)) p *
                (dirDeriv v)^[ij.2] (fun w => (starRingEnd ℂ) (massShellRestrictionFn m hm f w)) p)‖) *
          ‖massShellRestrictionFn m hm f q‖ * ((1 + ‖q‖) ^ 4 * (1 + ‖p‖) ^ 4) := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            (Nat.choose n ij.1 : ℝ) *
              (‖(dirDeriv v)^[ij.1] (fun w => ((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm w : ℂ) * P w q *
                (kernelPlus m hm w q a b : ℂ) * (plusDenomInv m hm q w : ℂ)) p‖ *
                ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) p‖ *
                ‖massShellRestrictionFn m hm f q‖ * ((1 + ‖q‖) ^ 4 * (1 + ‖p‖) ^ 4)) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_mul,
            dirDeriv_iterate_conj isOpen_univ v (massShellRestrictionFn_contDiff m hm f).contDiffOn
              ij.2 (Set.mem_univ p), RCLike.norm_conj]
          ring
      _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n ij.1 : ℝ) * (CH * Cp * Cq) := by
          refine Finset.sum_le_sum fun ij hij => ?_
          have hij_sum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc ‖(dirDeriv v)^[ij.1] (fun w => ((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm w : ℂ) * P w q *
                (kernelPlus m hm w q a b : ℂ) * (plusDenomInv m hm q w : ℂ)) p‖ *
                ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) p‖ *
                ‖massShellRestrictionFn m hm f q‖ * ((1 + ‖q‖) ^ 4 * (1 + ‖p‖) ^ 4)
              ≤ (CH * (1 + ‖q‖) ^ dH * (1 + ‖p‖) ^ dH) *
                ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) p‖ *
                ‖massShellRestrictionFn m hm f q‖ * ((1 + ‖q‖) ^ 4 * (1 + ‖p‖) ^ 4) := by
                gcongr; exact hbH ij.1 (by omega) v hv q p
            _ = CH * ((1 + ‖p‖) ^ (dH + 4) * ‖(dirDeriv v)^[ij.2] (massShellRestrictionFn m hm f) p‖) *
                ((1 + ‖q‖) ^ (dH + 4) * ‖massShellRestrictionFn m hm f q‖) := by
                rw [pow_add, pow_add]; ring
            _ ≤ CH * Cp * Cq := by
                gcongr
                · exact hbp ij.2 (by omega) v hv p
                · exact hbq q
      _ = (2 : ℝ) ^ n * CH * Cp * Cq := by rw [← Finset.sum_mul, hsum_choose]; ring
      _ ≤ (2 : ℝ) ^ 3 * CH * Cp * Cq := by
          have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hn
          gcongr
  let I0 : ℝ := ∫ p : Momentum, radialSingWeight 0 p
  have hI0 : 0 ≤ I0 := integral_nonneg fun p => by unfold radialSingWeight; positivity
  let Ctot : ℝ := 4 * (1 / (2 * m)) * (1 + ((2 * Real.pi) ^ 3)⁻¹) * Kbase * I0 * I0
  refine ⟨Ctot, by positivity, fun x hx0 => ?_⟩
  let H : Momentum × Momentum → ℂ := fun pq =>
    Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi + waveMomentum4 m hm pq.2 μi) : ℝ) *
      Complex.I) *
    (P pq.1 pq.2 * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
      (plusKernelDiv m hm pq.1 pq.2 a b : ℂ))
  have hphase_x0 (p q : Momentum) :
      ∑ μi : Fin 4, x μi * (waveMomentum4 m hm p μi + waveMomentum4 m hm q μi) =
        2 * Real.pi * inner ℝ (xSp x) p + 2 * Real.pi * inner ℝ (xSp x) q := by
    rw [Fin.sum_univ_four, hx0, zero_mul, zero_add, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, xSp, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change x 1 * (2 * Real.pi * p 0 + 2 * Real.pi * q 0) +
      x 2 * (2 * Real.pi * p 1 + 2 * Real.pi * q 1) +
      x 3 * (2 * Real.pi * p 2 + 2 * Real.pi * q 2) = _
    ring
  have hGp_eq (q p : Momentum) :
      (1 / (2 * onShellEnergy m hm p) : ℝ) • H (p, q) =
        Complex.exp ((2 * Real.pi * inner ℝ (xSp x) q : ℝ) * Complex.I) *
        (Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
          (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q))) := by
    simp only [H, Gp, hphase_x0 p q, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.real_smul,
      invOnShellEnergy, plusKernelDiv, plusDenomInv, plusDenom]
    rw [div_eq_mul_inv]
    push_cast
    ring
  have hcont_k : ∀ μ : Fin 4, Continuous (fun p : Momentum => waveMomentum4 m hm p μ) := fun μ =>
    continuous_const.mul ((EuclideanSpace.proj μ).continuous.comp (massShellEmbed_continuous m hm))
  have hcont_H : Continuous H := by
    have hcont_f : Continuous (massShellRestrictionFn m hm f) := massShellRestrictionFn_continuous m hm f
    have hcont_lin : Continuous (fun pq : Momentum × Momentum =>
        lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
      have heq : (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) =
          fun pq => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm pq.1 ν) *
            waveMomentum4 m hm pq.2 μ := rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ fun μ _ =>
        (continuous_finsetSum Finset.univ fun ν _ =>
          continuous_const.mul ((hcont_k ν).comp continuous_fst)).mul
          ((hcont_k μ).comp continuous_snd)
    have hcont_num : Continuous (fun pq : Momentum × Momentum => kernelPlus m hm pq.1 pq.2 a b) := by
      unfold kernelPlus
      exact (continuous_const.mul ((((hcont_k a).comp continuous_fst).mul ((hcont_k b).comp continuous_snd)).add
        (((hcont_k b).comp continuous_fst).mul ((hcont_k a).comp continuous_snd)))).add
        (continuous_const.mul (hcont_lin.neg.add continuous_const))
    have hcont_den : Continuous (fun pq : Momentum × Momentum => plusDenom m hm pq.2 pq.1) := by
      have heq : (fun pq : Momentum × Momentum => plusDenom m hm pq.2 pq.1) =
          fun pq => ∑ μ : Fin 4,
            (∑ ν : Fin 4, minkowskiMetric μ ν * (waveMomentum4 m hm pq.1 ν + waveMomentum4 m hm pq.2 ν)) *
              (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) := rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ fun μ _ =>
        (continuous_finsetSum Finset.univ fun ν _ =>
          continuous_const.mul (((hcont_k ν).comp continuous_fst).add ((hcont_k ν).comp continuous_snd))).mul
          (((hcont_k μ).comp continuous_fst).add ((hcont_k μ).comp continuous_snd))
    have hcont_pdiv : Continuous (fun pq : Momentum × Momentum => plusKernelDiv m hm pq.1 pq.2 a b) :=
      hcont_num.div hcont_den fun pq => by
        have hle := momentum_sum_lorentzInner_le m hm pq.1 pq.2
        have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
        linarith
    refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_finsetSum Finset.univ fun μi _ =>
        continuous_const.mul (((hcont_k μi).comp continuous_fst).add
          ((hcont_k μi).comp continuous_snd)))).mul continuous_const)).mul ?_
    exact ((hP_cont.mul (Complex.continuous_conj.comp (hcont_f.comp continuous_fst))).mul
      (Complex.continuous_conj.comp (hcont_f.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp hcont_pdiv)
  have hH_int : Integrable H ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
    have hrad0 : Integrable (radialSingWeight 0) volume := integrable_radialSingWeight 0 (by omega)
    have hρ_meas : Measurable (fun p : Momentum => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
      Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
        (onShellEnergy_contDiff m hm).continuous.measurable))
    have hH_vol : Integrable (fun pq : Momentum × Momentum =>
        (1 / (2 * onShellEnergy m hm pq.1) : ℝ) • H pq)
        ((volume : Measure Momentum).prod (volume : Measure Momentum)) := by
      have hc : Continuous (fun pq : Momentum × Momentum =>
          (1 / (2 * onShellEnergy m hm pq.1) : ℝ) • H pq) :=
        (continuous_const.div (continuous_const.mul ((onShellEnergy_contDiff m hm).continuous.comp continuous_fst))
          fun pq => (mul_pos two_pos (onShellEnergy_pos m hm pq.1)).ne').smul hcont_H
      refine ((hrad0.mul_prod hrad0).const_mul Kbase).mono' hc.aestronglyMeasurable ?_
      filter_upwards with pq
      rw [hGp_eq pq.2 pq.1, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, norm_mul, RCLike.norm_conj]
      have h0 := hGp_bound 0 (Nat.zero_le 3) 0 (by simp) pq.2 pq.1
      simp only [Function.iterate_zero, id_eq] at h0
      linarith
    have hH_le : ∀ pq : Momentum × Momentum,
        ‖H pq‖ ≤ (2 * (m + 1) * (1 + ‖pq.1‖)) * ‖(1 / (2 * onShellEnergy m hm pq.1) : ℝ) • H pq‖ := fun pq => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm pq.1)]
      have hω := onShellEnergy_le_add m hm pq.1
      have hωp := onShellEnergy_pos m hm pq.1
      calc ‖H pq‖ = (2 * onShellEnergy m hm pq.1) * (1 / (2 * onShellEnergy m hm pq.1) * ‖H pq‖) := by
            field_simp [hωp.ne']
        _ ≤ (2 * ((m + 1) * (1 + ‖pq.1‖))) * (1 / (2 * onShellEnergy m hm pq.1) * ‖H pq‖) := by gcongr
        _ = 2 * (m + 1) * (1 + ‖pq.1‖) * (1 / (2 * onShellEnergy m hm pq.1) * ‖H pq‖) := by ring
    have hH_vol_plain : Integrable H ((volume : Measure Momentum).prod (volume : Measure Momentum)) := by
      have h1 : Integrable (fun pq : Momentum × Momentum =>
          (1 / (2 * onShellEnergy m hm pq.1) : ℝ) * (1 + ‖pq.1‖) * ‖H pq‖)
          ((volume : Measure Momentum).prod (volume : Measure Momentum)) := by
        obtain ⟨Cp5, hCp5, hbp5⟩ := schwartz_poly_decay m hm f (dH + 5)
        have hc : Continuous (fun pq : Momentum × Momentum =>
            (1 / (2 * onShellEnergy m hm pq.1) : ℝ) * (1 + ‖pq.1‖) * ‖H pq‖) :=
          ((continuous_const.div (continuous_const.mul ((onShellEnergy_contDiff m hm).continuous.comp continuous_fst))
            fun pq => (mul_pos two_pos (onShellEnergy_pos m hm pq.1)).ne').mul
            (continuous_const.add (continuous_norm.comp continuous_fst))).mul hcont_H.norm
        refine ((hrad0.mul_prod hrad0).const_mul (CH * Cp5 * Cq)).mono' hc.aestronglyMeasurable ?_
        filter_upwards with pq
        have hnn_lhs : 0 ≤ (1 / (2 * onShellEnergy m hm pq.1)) * (1 + ‖pq.1‖) * ‖H pq‖ :=
          mul_nonneg (mul_nonneg (massShellDensity_pos m hm pq.1).le (by positivity)) (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn_lhs]
        have hnorm : (1 / (2 * onShellEnergy m hm pq.1)) * ‖H pq‖ =
            ‖Gp pq.2 pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
          have h := congrArg norm (hGp_eq pq.2 pq.1)
          have hlhs : ‖(1 / (2 * onShellEnergy m hm pq.1) : ℝ) • H pq‖ =
              (1 / (2 * onShellEnergy m hm pq.1)) * ‖H pq‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm pq.1)]
          have hrhs : ‖Complex.exp ((2 * Real.pi * inner ℝ (xSp x) pq.2 : ℝ) * Complex.I) *
              (Complex.exp ((2 * Real.pi * inner ℝ (xSp x) pq.1 : ℝ) * Complex.I) *
                (Gp pq.2 pq.1 * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2)))‖ =
              ‖Gp pq.2 pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
              norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, RCLike.norm_conj]
          exact hlhs.symm.trans (h.trans hrhs)
        rw [show (1 / (2 * onShellEnergy m hm pq.1)) * (1 + ‖pq.1‖) * ‖H pq‖ =
          (1 + ‖pq.1‖) * ((1 / (2 * onShellEnergy m hm pq.1)) * ‖H pq‖) by ring, hnorm]
        simp only [radialSingWeight, pow_zero, inv_one, mul_one]
        rw [show CH * Cp5 * Cq * (((1 + ‖pq.1‖) ^ 4)⁻¹ * ((1 + ‖pq.2‖) ^ 4)⁻¹) =
          (CH * Cp5 * Cq) * ((1 + ‖pq.1‖) ^ 4 * (1 + ‖pq.2‖) ^ 4)⁻¹ by rw [mul_inv],
          le_mul_inv_iff₀ (mul_pos (by positivity) (by positivity))]
        have hGp_n : ‖Gp pq.2 pq.1‖ ≤ (CH * (1 + ‖pq.2‖) ^ dH * (1 + ‖pq.1‖) ^ dH) *
            ‖massShellRestrictionFn m hm f pq.1‖ := by
          change ‖(((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm pq.1 : ℂ) * P pq.1 pq.2 *
            (kernelPlus m hm pq.1 pq.2 a b : ℂ) * (plusDenomInv m hm pq.2 pq.1 : ℂ)) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1)‖ ≤ _
          rw [norm_mul, RCLike.norm_conj]
          have h0 := hbH 0 (Nat.zero_le 3) 0 (by simp) pq.2 pq.1
          simp only [Function.iterate_zero, id_eq] at h0
          exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
        calc (1 + ‖pq.1‖) * (‖Gp pq.2 pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖) *
              ((1 + ‖pq.1‖) ^ 4 * (1 + ‖pq.2‖) ^ 4)
            ≤ (1 + ‖pq.1‖) * (((CH * (1 + ‖pq.2‖) ^ dH * (1 + ‖pq.1‖) ^ dH) *
                ‖massShellRestrictionFn m hm f pq.1‖) * ‖massShellRestrictionFn m hm f pq.2‖) *
              ((1 + ‖pq.1‖) ^ 4 * (1 + ‖pq.2‖) ^ 4) := by gcongr
          _ = CH * ((1 + ‖pq.1‖) ^ (dH + 5) * ‖massShellRestrictionFn m hm f pq.1‖) *
                ((1 + ‖pq.2‖) ^ (dH + 4) * ‖massShellRestrictionFn m hm f pq.2‖) := by
              rw [pow_add, pow_add]; ring
          _ ≤ CH * Cp5 * Cq := by
              gcongr
              · exact hbp5 pq.1
              · exact hbq pq.2
      refine (h1.const_mul (2 * (m + 1))).mono' hcont_H.aestronglyMeasurable ?_
      filter_upwards with pq
      have := hH_le pq
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm pq.1)] at this
      linarith [show 2 * (m + 1) * (1 / (2 * onShellEnergy m hm pq.1) * (1 + ‖pq.1‖) * ‖H pq‖) =
        2 * (m + 1) * (1 + ‖pq.1‖) * (1 / (2 * onShellEnergy m hm pq.1) * ‖H pq‖) by ring]
    exact integrable_massShellProd_of_volume m hm hH_vol_plain
  have hρ_meas : Measurable (fun p : Momentum => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
      (onShellEnergy_contDiff m hm).continuous.measurable))
  have hinner_eq (q : Momentum) :
      ∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm) =
        Complex.exp ((2 * Real.pi * inner ℝ (xSp x) q : ℝ) * Complex.I) *
          ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
            (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q)) := by
    unfold massShellMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le]
    exact hGp_eq q p
  have hfub : complexPhaseIntegral ((massShellMeasure m hm).prod (massShellMeasure m hm))
      (fun pq μ => waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ)
      (fun pq => P pq.1 pq.2 * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) x =
      ∫ q : Momentum, (1 / (2 * onShellEnergy m hm q) : ℝ) •
        (Complex.exp ((2 * Real.pi * inner ℝ (xSp x) q : ℝ) * Complex.I) *
          ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
            (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q))) := by
    change ∫ pq, H pq ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) = _
    rw [integral_prod_symm H hH_int]
    change ∫ q : Momentum, (∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm))
        ∂(volume.withDensity fun p => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, hinner_eq q]
  rw [hfub]
  obtain ⟨j, hj⟩ := exists_coord_inner_eq_norm hx0
  let v : Momentum := EuclideanSpace.single j (1 : ℝ)
  have hv_le : ‖v‖ ≤ 1 := by simp [v]
  have hinner_bound (q : Momentum) :
      (1 + ‖x‖) ^ 3 *
        ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
          (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q))‖ ≤
        4 * (1 + ((2 * Real.pi) ^ 3)⁻¹) * Kbase * I0 * radialSingWeight 0 q := by
    let hq : Momentum → ℂ := fun p => Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q)
    have hq_smooth : ContDiff ℝ ∞ hq := (hGp_smooth q).mul contDiff_const
    have hq_deriv (n : ℕ) (hn : n ≤ 3) (p : Momentum) :
        ‖(dirDeriv v)^[n] hq p‖ ≤ Kbase * radialSingWeight 0 q * radialSingWeight 0 p := by
      have hpull : (dirDeriv v)^[n] hq p =
          (dirDeriv v)^[n] (Gp q) p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q) := by
        rw [dirDeriv_iterate_mul isOpen_univ v (hGp_smooth q).contDiffOn contDiff_const.contDiffOn
          n (Set.mem_univ p), Finset.sum_eq_single (n, 0)]
        · simp
        · intro ij hij hne
          have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          have h2 : 1 ≤ ij.2 := by
            by_contra h0
            exact hne (Prod.ext (by omega) (by omega))
          rw [dirDeriv_iterate_const v _ h2 p, mul_zero, smul_zero]
        · intro hnot; exact False.elim (hnot (by simp))
      rw [hpull, norm_mul, RCLike.norm_conj]
      exact hGp_bound n hn v hv_le q p
    have hq_int (n : ℕ) (hn : n ≤ 3) : Integrable ((dirDeriv v)^[n] hq) volume := by
      refine ((integrable_radialSingWeight 0 (by omega)).const_mul (Kbase * radialSingWeight 0 q)).mono'
        (dirDeriv_iterate_contDiff v hq_smooth n).continuous.aestronglyMeasurable ?_
      filter_upwards with p
      exact hq_deriv n hn p
    have hb0 : ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖ ≤
        Kbase * I0 * radialSingWeight 0 q := by
      calc ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖
          ≤ ∫ p : Momentum, ‖Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ p : Momentum, ‖hq p‖ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ ∫ p : Momentum, (Kbase * radialSingWeight 0 q) * radialSingWeight 0 p :=
            integral_mono (hq_int 0 (Nat.zero_le 3)).norm
              ((integrable_radialSingWeight 0 (by omega)).const_mul _) (hq_deriv 0 (Nat.zero_le 3))
        _ = Kbase * I0 * radialSingWeight 0 q := by
            rw [integral_const_mul]; change (Kbase * radialSingWeight 0 q) * I0 = _; ring
    have hb3 : ‖x‖ ^ 3 * ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖ ≤
        ((2 * Real.pi) ^ 3)⁻¹ * (Kbase * I0 * radialSingWeight 0 q) := by
      have hibp := norm_integral_phase_mul_le_dirDeriv hq_smooth (xSp x) v 3 hq_int
      rw [hj, mul_pow] at hibp
      have hrhs : ∫ p : Momentum, ‖(dirDeriv v)^[3] hq p‖ ≤ Kbase * I0 * radialSingWeight 0 q := by
        calc ∫ p : Momentum, ‖(dirDeriv v)^[3] hq p‖
            ≤ ∫ p : Momentum, (Kbase * radialSingWeight 0 q) * radialSingWeight 0 p :=
              integral_mono (hq_int 3 le_rfl).norm
                ((integrable_radialSingWeight 0 (by omega)).const_mul _) (hq_deriv 3 le_rfl)
          _ = Kbase * I0 * radialSingWeight 0 q := by
              rw [integral_const_mul]; change (Kbase * radialSingWeight 0 q) * I0 = _; ring
      have hpi3 : 0 < (2 * Real.pi) ^ 3 := by positivity
      rw [inv_mul_eq_div, le_div_iff₀' hpi3]
      calc (2 * Real.pi) ^ 3 * (‖x‖ ^ 3 * ‖∫ p, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖)
          = (2 * Real.pi) ^ 3 * ‖x‖ ^ 3 * ‖∫ p, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖ := by ring
        _ ≤ ∫ p, ‖(dirDeriv v)^[3] hq p‖ := hibp
        _ ≤ Kbase * I0 * radialSingWeight 0 q := hrhs
    have hpoly : (1 + ‖x‖) ^ 3 ≤ 4 * (1 + ‖x‖ ^ 3) := by
      have hr : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith [sq_nonneg (‖x‖ - 1), mul_nonneg (sq_nonneg (‖x‖ - 1)) (by linarith : 0 ≤ ‖x‖ + 1)]
    calc (1 + ‖x‖) ^ 3 * ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖
        ≤ 4 * (1 + ‖x‖ ^ 3) * ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖ :=
          mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ = 4 * (‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖ +
            ‖x‖ ^ 3 * ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) * hq p‖) := by ring
      _ ≤ 4 * (Kbase * I0 * radialSingWeight 0 q +
            ((2 * Real.pi) ^ 3)⁻¹ * (Kbase * I0 * radialSingWeight 0 q)) := by gcongr
      _ = 4 * (1 + ((2 * Real.pi) ^ 3)⁻¹) * Kbase * I0 * radialSingWeight 0 q := by ring
  have houter_int : Integrable (fun q : Momentum =>
      ‖(1 / (2 * onShellEnergy m hm q) : ℝ) •
        (Complex.exp ((2 * Real.pi * inner ℝ (xSp x) q : ℝ) * Complex.I) *
          ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
            (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q)))‖) volume := by
    have hq_int0 : Integrable (fun q : Momentum => ∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm))
        (massShellMeasure m hm) := hH_int.integral_prod_right
    have hq_vol : Integrable (fun q : Momentum =>
        (1 / (2 * onShellEnergy m hm q) : ℝ) • ∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm)) volume := by
      change Integrable (fun q : Momentum => ∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm))
        (volume.withDensity fun p => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) at hq_int0
      rw [integrable_withDensity_iff_integrable_smul' hρ_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hq_int0
      refine hq_int0.congr (Filter.Eventually.of_forall fun q => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le]
    refine hq_vol.norm.congr (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [hinner_eq q]
  calc (1 + ‖x‖) ^ 3 * ‖∫ q : Momentum, (1 / (2 * onShellEnergy m hm q) : ℝ) •
          (Complex.exp ((2 * Real.pi * inner ℝ (xSp x) q : ℝ) * Complex.I) *
            ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
              (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q)))‖
      ≤ (1 + ‖x‖) ^ 3 * ∫ q : Momentum, ‖(1 / (2 * onShellEnergy m hm q) : ℝ) •
          (Complex.exp ((2 * Real.pi * inner ℝ (xSp x) q : ℝ) * Complex.I) *
            ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
              (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q)))‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ q : Momentum, (1 + ‖x‖) ^ 3 * ‖(1 / (2 * onShellEnergy m hm q) : ℝ) •
          (Complex.exp ((2 * Real.pi * inner ℝ (xSp x) q : ℝ) * Complex.I) *
            ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
              (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q)))‖ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ q : Momentum, (4 * (1 / (2 * m)) * (1 + ((2 * Real.pi) ^ 3)⁻¹) * Kbase * I0) *
          radialSingWeight 0 q := by
        refine integral_mono (houter_int.const_mul _) ((integrable_radialSingWeight 0 (by omega)).const_mul _) fun q => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm q), norm_mul,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        calc (1 + ‖x‖) ^ 3 * (1 / (2 * onShellEnergy m hm q) *
              ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
                (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q))‖)
            = (1 / (2 * onShellEnergy m hm q)) * ((1 + ‖x‖) ^ 3 *
              ‖∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) p : ℝ) * Complex.I) *
                (Gp q p * (starRingEnd ℂ) (massShellRestrictionFn m hm f q))‖) := by ring
          _ ≤ (1 / (2 * m)) * (4 * (1 + ((2 * Real.pi) ^ 3)⁻¹) * Kbase * I0 * radialSingWeight 0 q) :=
              mul_le_mul (massShellDensity_le m hm q) (hinner_bound q) (by positivity) (by positivity)
          _ = 4 * (1 / (2 * m)) * (1 + ((2 * Real.pi) ^ 3)⁻¹) * Kbase * I0 * radialSingWeight 0 q := by ring
    _ = Ctot := by rw [integral_const_mul]

private theorem traceReversedPlus_spatial_decay (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    (∀ a b x, DifferentiableAt ℝ (fun z => traceReversedPlus m hm G f z a b) x) ∧
    (∀ a b d x, DifferentiableAt ℝ (pd d (fun z => traceReversedPlus m hm G f z a b)) x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin 4 → ℝ), x 0 = 0 → ∀ a b c d : Fin 4,
      (1 + ‖x‖) * |traceReversedPlus m hm G f x a b| ≤ C ∧
      (1 + ‖x‖) ^ 2 * |pd c (fun z => traceReversedPlus m hm G f z a b) x| ≤ C ∧
      (1 + ‖x‖) ^ 3 * |pd c (pd d (fun z => traceReversedPlus m hm G f z a b)) x| ≤ C := by
  let μ := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let K : Momentum × Momentum → Fin 4 → ℝ := fun pq μi =>
    waveMomentum4 m hm pq.1 μi + waveMomentum4 m hm pq.2 μi
  have hcont_k : ∀ μi : Fin 4, Continuous (fun p : Momentum => waveMomentum4 m hm p μi) := fun μi =>
    continuous_const.mul ((EuclideanSpace.proj μi).continuous.comp (massShellEmbed_continuous m hm))
  have hK_meas : ∀ μi : Fin 4, Measurable (fun pq : Momentum × Momentum => K pq μi) := fun μi =>
    (((hcont_k μi).comp continuous_fst).add ((hcont_k μi).comp continuous_snd)).measurable
  have hg_all (a b : Fin 4) :
      let g : Momentum × Momentum → ℂ := fun pq =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)
      Integrable g μ ∧
      Integrable (fun pq => (∑ μi : Fin 4, |K pq μi|) * ‖g pq‖) μ ∧
      Integrable (fun pq => (∑ μi : Fin 4, |K pq μi|) ^ 2 * ‖g pq‖) μ := by
    intro g
    have hcont_g : Continuous g := by
      have hcont_f : Continuous (massShellRestrictionFn m hm f) := massShellRestrictionFn_continuous m hm f
      have hcont_lin : Continuous (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
        have heq : (fun pq : Momentum × Momentum =>
            lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) =
            fun pq => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm pq.1 ν) *
              waveMomentum4 m hm pq.2 μ := rfl
        rw [heq]
        exact continuous_finsetSum Finset.univ fun μ _ =>
          (continuous_finsetSum Finset.univ fun ν _ =>
            continuous_const.mul ((hcont_k ν).comp continuous_fst)).mul
            ((hcont_k μ).comp continuous_snd)
      have hcont_num : Continuous (fun pq : Momentum × Momentum => kernelPlus m hm pq.1 pq.2 a b) := by
        unfold kernelPlus
        exact (continuous_const.mul ((((hcont_k a).comp continuous_fst).mul ((hcont_k b).comp continuous_snd)).add
          (((hcont_k b).comp continuous_fst).mul ((hcont_k a).comp continuous_snd)))).add
          (continuous_const.mul (hcont_lin.neg.add continuous_const))
      have hcont_den : Continuous (fun pq : Momentum × Momentum => plusDenom m hm pq.2 pq.1) := by
        have heq : (fun pq : Momentum × Momentum => plusDenom m hm pq.2 pq.1) =
            fun pq => ∑ μ : Fin 4,
              (∑ ν : Fin 4, minkowskiMetric μ ν * (waveMomentum4 m hm pq.1 ν + waveMomentum4 m hm pq.2 ν)) *
                (waveMomentum4 m hm pq.1 μ + waveMomentum4 m hm pq.2 μ) := rfl
        rw [heq]
        exact continuous_finsetSum Finset.univ fun μ _ =>
          (continuous_finsetSum Finset.univ fun ν _ =>
            continuous_const.mul (((hcont_k ν).comp continuous_fst).add ((hcont_k ν).comp continuous_snd))).mul
            (((hcont_k μ).comp continuous_fst).add ((hcont_k μ).comp continuous_snd))
      have hcont_pdiv : Continuous (fun pq : Momentum × Momentum => plusKernelDiv m hm pq.1 pq.2 a b) :=
        hcont_num.div hcont_den fun pq => by
          have hle := momentum_sum_lorentzInner_le m hm pq.1 pq.2
          have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
          linarith
      exact ((Complex.continuous_conj.comp (hcont_f.comp continuous_fst)).mul
        (Complex.continuous_conj.comp (hcont_f.comp continuous_snd))).mul
        (Complex.continuous_ofReal.comp hcont_pdiv)
    have hK_le (pq : Momentum × Momentum) :
        ∑ μi : Fin 4, |K pq μi| ≤ 16 * Real.pi * (m + 1) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by
      calc ∑ μi : Fin 4, |K pq μi|
          ≤ ∑ _μi : Fin 4, 4 * Real.pi * (m + 1) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by
            refine Finset.sum_le_sum fun μi _ => ?_
            have h1 := waveMomentum4_abs_le m hm pq.1 μi
            have h2 := waveMomentum4_abs_le m hm pq.2 μi
            have h1p : 1 ≤ 1 + ‖pq.1‖ := by linarith [norm_nonneg pq.1]
            have h2p : 1 ≤ 1 + ‖pq.2‖ := by linarith [norm_nonneg pq.2]
            calc |waveMomentum4 m hm pq.1 μi + waveMomentum4 m hm pq.2 μi|
                ≤ |waveMomentum4 m hm pq.1 μi| + |waveMomentum4 m hm pq.2 μi| := abs_add_le _ _
              _ ≤ 2 * Real.pi * (m + 1) * (1 + ‖pq.1‖) + 2 * Real.pi * (m + 1) * (1 + ‖pq.2‖) :=
                  add_le_add h1 h2
              _ ≤ 2 * Real.pi * (m + 1) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) +
                  2 * Real.pi * (m + 1) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) :=
                  add_le_add
                    (le_mul_of_one_le_right (by positivity) h2p)
                    (by
                      calc 2 * Real.pi * (m + 1) * (1 + ‖pq.2‖)
                          = 2 * Real.pi * (m + 1) * 1 * (1 + ‖pq.2‖) := by ring
                        _ ≤ 2 * Real.pi * (m + 1) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by gcongr)
              _ = 4 * Real.pi * (m + 1) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by ring
        _ = 16 * Real.pi * (m + 1) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by simp; ring
    have hpow_int (r : ℕ) (hr : r ≤ 2) : Integrable (fun pq => (∑ μi : Fin 4, |K pq μi|) ^ r * ‖g pq‖) μ := by
      apply integrable_massShellProd_of_volume m hm
      obtain ⟨C, hC0, hC⟩ := schwartz_poly_decay m hm f 7
      have hrad0 : Integrable (radialSingWeight 0) volume := integrable_radialSingWeight 0 (by omega)
      have hcont_Ksum : Continuous (fun pq : Momentum × Momentum => ∑ μi : Fin 4, |K pq μi|) :=
        continuous_finsetSum Finset.univ fun μi _ =>
          (((hcont_k μi).comp continuous_fst).add ((hcont_k μi).comp continuous_snd)).abs
      set B : ℝ := (16 * Real.pi * (m + 1)) ^ r * (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) * C ^ 2
      refine ((hrad0.mul_prod hrad0).const_mul B).mono'
        ((hcont_Ksum.pow r).mul hcont_g.norm).aestronglyMeasurable ?_
      filter_upwards with pq
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) r) (norm_nonneg _))]
      simp only [radialSingWeight, pow_zero, inv_one, mul_one]
      have hdiv : |plusKernelDiv m hm pq.1 pq.2 a b| ≤
          (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by
        unfold plusKernelDiv
        rw [abs_div]
        have hden : 4 * (2 * Real.pi * m) ^ 2 ≤
            |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)| := by
          have hle := momentum_sum_lorentzInner_le m hm pq.1 pq.2
          have hpos : 0 < 4 * (2 * Real.pi * m) ^ 2 := by positivity
          rw [abs_of_neg (by linarith)]; linarith
        calc |kernelPlus m hm pq.1 pq.2 a b| /
              |lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
                (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)|
            ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖pq.1‖) * (1 + ‖pq.2‖)) / (4 * (2 * Real.pi * m) ^ 2) :=
              div_le_div₀ (by positivity) (kernelPlus_abs_le m hm pq.1 pq.2 a b) (by positivity) hden
          _ = (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖) := by ring
      have hgn : ‖g pq‖ = ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ *
          |plusKernelDiv m hm pq.1 pq.2 a b| := by
        simp only [g, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      have hpow_le (p : Momentum) : (1 + ‖p‖) ^ (r + 1) * ‖massShellRestrictionFn m hm f p‖ ≤ C * ((1 + ‖p‖) ^ 4)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity)]
        have hle7 : (1 + ‖p‖) ^ (r + 1 + 4) ≤ (1 + ‖p‖) ^ 7 :=
          pow_le_pow_right₀ (by linarith [norm_nonneg p]) (by omega)
        calc (1 + ‖p‖) ^ (r + 1) * ‖massShellRestrictionFn m hm f p‖ * (1 + ‖p‖) ^ 4
            = (1 + ‖p‖) ^ (r + 1 + 4) * ‖massShellRestrictionFn m hm f p‖ := by rw [pow_add]; ring
          _ ≤ (1 + ‖p‖) ^ 7 * ‖massShellRestrictionFn m hm f p‖ := by gcongr
          _ ≤ C := hC p
      have hKr : (∑ μi : Fin 4, |K pq μi|) ^ r ≤
          (16 * Real.pi * (m + 1)) ^ r * (1 + ‖pq.1‖) ^ r * (1 + ‖pq.2‖) ^ r := by
        calc (∑ μi : Fin 4, |K pq μi|) ^ r
            ≤ (16 * Real.pi * (m + 1) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖)) ^ r :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hK_le pq) r
          _ = (16 * Real.pi * (m + 1)) ^ r * (1 + ‖pq.1‖) ^ r * (1 + ‖pq.2‖) ^ r := by
              rw [mul_pow, mul_pow]
      rw [hgn]
      calc (∑ μi : Fin 4, |K pq μi|) ^ r *
            (‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ *
              |plusKernelDiv m hm pq.1 pq.2 a b|)
          ≤ ((16 * Real.pi * (m + 1)) ^ r * (1 + ‖pq.1‖) ^ r * (1 + ‖pq.2‖) ^ r) *
            (‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ *
              ((24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) * (1 + ‖pq.1‖) * (1 + ‖pq.2‖))) := by
            gcongr
        _ = (16 * Real.pi * (m + 1)) ^ r * (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
              (((1 + ‖pq.1‖) ^ (r + 1) * ‖massShellRestrictionFn m hm f pq.1‖) *
               ((1 + ‖pq.2‖) ^ (r + 1) * ‖massShellRestrictionFn m hm f pq.2‖)) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ (16 * Real.pi * (m + 1)) ^ r * (24 * (Real.pi * (m + 1)) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) *
              ((C * ((1 + ‖pq.1‖) ^ 4)⁻¹) * (C * ((1 + ‖pq.2‖) ^ 4)⁻¹)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hpow_le pq.1) (hpow_le pq.2) (by positivity) (by positivity)) (by positivity)
        _ = B * (((1 + ‖pq.1‖) ^ 4)⁻¹ * ((1 + ‖pq.2‖) ^ 4)⁻¹) := by simp only [B]; ring
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hpow_int 0 (by omega)
      refine h0.mono' hcont_g.aestronglyMeasurable ?_
      filter_upwards with pq
      simp
    · simpa only [pow_one] using hpow_int 1 (by omega)
    · exact hpow_int 2 le_rfl
  have hdiff1 : ∀ a b x, DifferentiableAt ℝ (fun z => traceReversedPlus m hm G f z a b) x := by
    intro a b x
    have hfun : (fun z => traceReversedPlus m hm G f z a b) =
        fun z => 16 * G * (complexPhaseIntegral μ K
          (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) z).re :=
      funext (traceReversedPlus_phase_eq m hm G f a b)
    rw [hfun]
    exact ((pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 0 x).1).const_mul (16 * G)
  have hpd1 (a b c : Fin 4) (x : Fin 4 → ℝ) :
      pd c (fun z => traceReversedPlus m hm G f z a b) x =
        16 * G * (complexPhaseIntegral μ K
          (fun pq => ((K pq c : ℝ) : ℂ) * Complex.I *
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
              (plusKernelDiv m hm pq.1 pq.2 a b : ℂ))) x).re := by
    have hfun : (fun z => traceReversedPlus m hm G f z a b) =
        fun z => 16 * G * (complexPhaseIntegral μ K
          (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) z).re :=
      funext (traceReversedPlus_phase_eq m hm G f a b)
    rw [hfun, pd_const_mul (16 * G) (pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 c x).1 c,
      (pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 c x).2]
  have hdiff2 : ∀ a b d x, DifferentiableAt ℝ (pd d (fun z => traceReversedPlus m hm G f z a b)) x := by
    intro a b d x
    have hfun : pd d (fun z => traceReversedPlus m hm G f z a b) =
        fun z => 16 * G * pd d (fun w => (complexPhaseIntegral μ K
          (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) w).re) z := funext fun z => by
      rw [hpd1 a b d z, (pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 d z).2]
    rw [hfun]
    exact ((pd_pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 (hg_all a b).2.2 0 d x).1).const_mul (16 * G)
  have hpd2 (a b c d : Fin 4) (x : Fin 4 → ℝ) :
      pd c (pd d (fun z => traceReversedPlus m hm G f z a b)) x =
        16 * G * (complexPhaseIntegral μ K
          (fun pq => ((K pq c : ℝ) : ℂ) * Complex.I * (((K pq d : ℝ) : ℂ) * Complex.I *
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
              (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)))) x).re := by
    have hfun : pd d (fun z => traceReversedPlus m hm G f z a b) =
        fun z => 16 * G * pd d (fun w => (complexPhaseIntegral μ K
          (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) w).re) z := funext fun z => by
      rw [hpd1 a b d z, (pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 d z).2]
    rw [hfun, pd_const_mul (16 * G)
      (pd_pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 (hg_all a b).2.2 c d x).1 c,
      (pd_pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 (hg_all a b).2.2 c d x).2]
  have hP1 (c : Fin 4) : PolyDerivBound 3 (fun q p => ((waveMomentum4 m hm p c + waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) :=
    polyDerivBound_mul
      (polyDerivBound_ofReal (polyDerivBound_add
        (polyDerivBound_of_hasTemperateGrowth 3 (waveMomentum4_hasTemperateGrowth m hm c))
        (polyDerivBound_of_q_only 3 ⟨1, 2 * Real.pi * (m + 1), by positivity, fun q => by
          simpa [Real.norm_eq_abs, pow_one] using waveMomentum4_abs_le m hm q c⟩)))
      (polyDerivBound_const 3 Complex.I)
  have hP1_cont (c : Fin 4) : Continuous (fun pq : Momentum × Momentum =>
      ((waveMomentum4 m hm pq.1 c + waveMomentum4 m hm pq.2 c : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (((hcont_k c).comp continuous_fst).add ((hcont_k c).comp continuous_snd))).mul
      continuous_const
  have hper (a b c d : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 4 → ℝ, x 0 = 0 →
      (1 + ‖x‖) * |traceReversedPlus m hm G f x a b| ≤ C ∧
      (1 + ‖x‖) ^ 2 * |pd c (fun z => traceReversedPlus m hm G f z a b) x| ≤ C ∧
      (1 + ‖x‖) ^ 3 * |pd c (pd d (fun z => traceReversedPlus m hm G f z a b)) x| ≤ C := by
    obtain ⟨C0, hC0, hb0⟩ := traceReversedPlus_decay_of_poly m hm f a b (P := fun _ _ => (1 : ℂ))
      (polyDerivBound_const 3 (1 : ℂ)) continuous_const
    obtain ⟨C1, hC1, hb1⟩ := traceReversedPlus_decay_of_poly m hm f a b
      (P := fun p q => ((waveMomentum4 m hm p c + waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I)
      (hP1 c) (hP1_cont c)
    obtain ⟨C2, hC2, hb2⟩ := traceReversedPlus_decay_of_poly m hm f a b
      (P := fun p q => (((waveMomentum4 m hm p c + waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) *
        (((waveMomentum4 m hm p d + waveMomentum4 m hm q d : ℝ) : ℂ) * Complex.I))
      (polyDerivBound_mul (hP1 c) (hP1 d)) ((hP1_cont c).mul (hP1_cont d))
    refine ⟨|16 * G| * (C0 + C1 + C2), by positivity, fun x hx0 => ?_⟩
    have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hpow1 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ h1x (by omega : 1 ≤ 3)
    have hpow2 : (1 + ‖x‖) ^ 2 ≤ (1 + ‖x‖) ^ 3 := pow_le_pow_right₀ h1x (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [traceReversedPlus_phase_eq, abs_mul]
      have harg : (fun pq : Momentum × Momentum =>
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)) =
          fun pq => (1 : ℂ) * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ) := by ext pq; ring
      rw [harg]
      calc (1 + ‖x‖) * (|16 * G| * |(complexPhaseIntegral _ _ _ x).re|)
          ≤ (1 + ‖x‖) ^ 3 * (|16 * G| * ‖complexPhaseIntegral _ _ _ x‖) := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = |16 * G| * ((1 + ‖x‖) ^ 3 * ‖complexPhaseIntegral _ _ _ x‖) := by ring
        _ ≤ |16 * G| * C0 := by gcongr; exact hb0 x hx0
        _ ≤ |16 * G| * (C0 + C1 + C2) := by gcongr; linarith
    · rw [hpd1, abs_mul]
      have harg : (fun pq : Momentum × Momentum =>
          ((K pq c : ℝ) : ℂ) * Complex.I *
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
              (plusKernelDiv m hm pq.1 pq.2 a b : ℂ))) =
          fun pq => (((waveMomentum4 m hm pq.1 c + waveMomentum4 m hm pq.2 c : ℝ) : ℂ) * Complex.I) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ) := by ext pq; simp only [K]; ring
      rw [harg]
      calc (1 + ‖x‖) ^ 2 * (|16 * G| * |(complexPhaseIntegral _ _ _ x).re|)
          ≤ (1 + ‖x‖) ^ 3 * (|16 * G| * ‖complexPhaseIntegral _ _ _ x‖) := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = |16 * G| * ((1 + ‖x‖) ^ 3 * ‖complexPhaseIntegral _ _ _ x‖) := by ring
        _ ≤ |16 * G| * C1 := by gcongr; exact hb1 x hx0
        _ ≤ |16 * G| * (C0 + C1 + C2) := by gcongr; linarith
    · rw [hpd2, abs_mul]
      have harg : (fun pq : Momentum × Momentum =>
          ((K pq c : ℝ) : ℂ) * Complex.I * (((K pq d : ℝ) : ℂ) * Complex.I *
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
              (plusKernelDiv m hm pq.1 pq.2 a b : ℂ)))) =
          fun pq => ((((waveMomentum4 m hm pq.1 c + waveMomentum4 m hm pq.2 c : ℝ) : ℂ) * Complex.I) *
            (((waveMomentum4 m hm pq.1 d + waveMomentum4 m hm pq.2 d : ℝ) : ℂ) * Complex.I)) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            (plusKernelDiv m hm pq.1 pq.2 a b : ℂ) := by ext pq; simp only [K]; ring
      rw [harg]
      calc (1 + ‖x‖) ^ 3 * (|16 * G| * |(complexPhaseIntegral _ _ _ x).re|)
          ≤ (1 + ‖x‖) ^ 3 * (|16 * G| * ‖complexPhaseIntegral _ _ _ x‖) := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = |16 * G| * ((1 + ‖x‖) ^ 3 * ‖complexPhaseIntegral _ _ _ x‖) := by ring
        _ ≤ |16 * G| * C2 := by gcongr; exact hb2 x hx0
        _ ≤ |16 * G| * (C0 + C1 + C2) := by gcongr; linarith
  choose Cf hCf0 hCf using hper
  refine ⟨hdiff1, hdiff2, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, Cf a b c d,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCf0 _ _ _ _,
    fun x hx0 a b c d => ?_⟩
  have hle : Cf a b c d ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a' b' c' d' := by
    have h1 : Cf a b c d ≤ ∑ d' : Fin 4, Cf a b c d' :=
      Finset.single_le_sum (fun _ _ => hCf0 _ _ _ _) (Finset.mem_univ d)
    have h2 : (∑ d' : Fin 4, Cf a b c d') ≤ ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a b c' d' :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hCf0 _ _ _ _) (Finset.mem_univ c)
    have h3 : (∑ c' : Fin 4, ∑ d' : Fin 4, Cf a b c' d') ≤
        ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a b' c' d' :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hCf0 _ _ _ _) (Finset.mem_univ b)
    have h4 : (∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a b' c' d') ≤
        ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a' b' c' d' :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCf0 _ _ _ _) (Finset.mem_univ a)
    linarith
  have h := hCf a b c d x hx0
  exact ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.trans hle⟩

private theorem traceReversedMinus_decay_of_sing (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (a b : Fin 4) (s k : ℕ) (hsk : s + k = 2)
    {P : Momentum → Momentum → ℂ}
    (hPA : SingDerivBound (s + 2) k (fun q u => P (q + u) q * (minusDenomInv m hm q u : ℂ)))
    (hP_int : ∀ x : Fin 4 → ℝ, Integrable (fun pq : Momentum × Momentum =>
      Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi - waveMomentum4 m hm pq.2 μi) : ℝ) *
        Complex.I) *
      (P pq.1 pq.2 * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)))
      ((massShellMeasure m hm).prod (massShellMeasure m hm))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 4 → ℝ, x 0 = 0 →
      (1 + ‖x‖) ^ (s + 1) *
        ‖complexPhaseIntegral ((massShellMeasure m hm).prod (massShellMeasure m hm))
          (fun pq μ => waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ)
          (fun pq => P pq.1 pq.2 * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) x‖ ≤ C := by
  have hH_poly : PolyDerivBound (s + 2) (fun q u =>
      ((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm (q + u) : ℂ) * (kernelMinus m hm (q + u) q a b : ℂ)) :=
    polyDerivBound_mul (polyDerivBound_mul
      (polyDerivBound_const (s + 2) ((1 / 2 : ℝ) : ℂ))
      (polyDerivBound_ofReal (polyDerivBound_of_shift_hasTemperateGrowth (s + 2) (invOnShellEnergy_hasTemperateGrowth m hm))))
      (polyDerivBound_ofReal (kernelMinus_shift_polyDerivBound m hm a b (s + 2)))
  let W : Momentum → Momentum → ℂ := fun q u =>
    (((1 / 2 : ℝ) : ℂ) * (invOnShellEnergy m hm (q + u) : ℂ) * (kernelMinus m hm (q + u) q a b : ℂ)) *
    (starRingEnd ℂ) (massShellRestrictionFn m hm f (q + u)) * massShellRestrictionFn m hm f q
  have hWs : ∀ q, ContDiff ℝ ∞ (W q) := (rapid_shifted_schwartz_bound m hm f 0 hH_poly).1
  have hWb : ∀ M : ℕ, ∃ CW : ℝ, 0 ≤ CW ∧ ∀ n ≤ s + 2, ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ q u : Momentum,
      (1 + ‖q‖) ^ M * (1 + ‖u‖) ^ M * ‖(dirDeriv v)^[n] (W q) u‖ ≤ CW := fun M =>
    (rapid_shifted_schwartz_bound m hm f M hH_poly).2
  obtain ⟨hFs, Csing, hCsing, hFb⟩ := singDerivBound_mul_rapid hPA hWs hWb
  obtain ⟨Kosc, hKosc, hosc⟩ := oscillatory_singular_decay s k hsk
  let I0 : ℝ := ∫ q : Momentum, radialSingWeight 0 q
  have hI0 : 0 ≤ I0 := integral_nonneg fun q => by unfold radialSingWeight; positivity
  let Ctot : ℝ := (1 / (2 * m)) * Kosc * Csing * I0
  refine ⟨Ctot, by positivity, fun x hx0 => ?_⟩
  let H : Momentum × Momentum → ℂ := fun pq =>
    Complex.exp ((∑ μi : Fin 4, x μi * (waveMomentum4 m hm pq.1 μi - waveMomentum4 m hm pq.2 μi) : ℝ) *
      Complex.I) *
    (P pq.1 pq.2 * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      massShellRestrictionFn m hm f pq.2 *
      (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))
  have hphase_x0 (q u : Momentum) :
      ∑ μi : Fin 4, x μi * (waveMomentum4 m hm (q + u) μi - waveMomentum4 m hm q μi) =
        2 * Real.pi * inner ℝ (xSp x) u := by
    rw [Fin.sum_univ_four, hx0, zero_mul, zero_add, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, xSp, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change x 1 * (2 * Real.pi * (q 0 + u 0) - 2 * Real.pi * q 0) +
      x 2 * (2 * Real.pi * (q 1 + u 1) - 2 * Real.pi * q 1) +
      x 3 * (2 * Real.pi * (q 2 + u 2) - 2 * Real.pi * q 2) = _
    ring
  have hF_eq (q u : Momentum) :
      (1 / (2 * onShellEnergy m hm (q + u)) : ℝ) • H (q + u, q) =
        Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
          ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u) := by
    simp only [H, W, hphase_x0 q u, Complex.real_smul, invOnShellEnergy, minusKernelDiv,
      minusDenomInv, minusDenom]
    rw [div_eq_mul_inv]
    push_cast
    ring
  have hρ_meas : Measurable (fun p : Momentum => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
      (onShellEnergy_contDiff m hm).continuous.measurable))
  have hinner_eq (q : Momentum) :
      ∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm) =
        ∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
          ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u) := by
    unfold massShellMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have htr : ∫ p : Momentum, (ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))).toReal • H (p, q) =
        ∫ p : Momentum, (1 / (2 * onShellEnergy m hm p) : ℝ) • H (p, q) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le]
    rw [htr, ← integral_add_left_eq_self (fun p : Momentum =>
      (1 / (2 * onShellEnergy m hm p) : ℝ) • H (p, q)) q]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact hF_eq q u
  have hfub : complexPhaseIntegral ((massShellMeasure m hm).prod (massShellMeasure m hm))
      (fun pq μ => waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ)
      (fun pq => P pq.1 pq.2 * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) x =
      ∫ q : Momentum, (1 / (2 * onShellEnergy m hm q) : ℝ) •
        ∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
          ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u) := by
    change ∫ pq, H pq ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) = _
    rw [integral_prod_symm H (hP_int x)]
    change ∫ q : Momentum, (∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm))
        ∂(volume.withDensity fun p => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, hinner_eq q]
  have houter_int : Integrable (fun q : Momentum =>
      ‖(1 / (2 * onShellEnergy m hm q) : ℝ) •
        ∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
          ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u)‖) volume := by
    have hq_int0 : Integrable (fun q : Momentum => ∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm))
        (massShellMeasure m hm) := (hP_int x).integral_prod_right
    have hq_vol : Integrable (fun q : Momentum =>
        (1 / (2 * onShellEnergy m hm q) : ℝ) • ∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm)) volume := by
      change Integrable (fun q : Momentum => ∫ p : Momentum, H (p, q) ∂(massShellMeasure m hm))
        (volume.withDensity fun p => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) at hq_int0
      rw [integrable_withDensity_iff_integrable_smul' hρ_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hq_int0
      refine hq_int0.congr (Filter.Eventually.of_forall fun q => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le]
    refine hq_vol.norm.congr (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [hinner_eq q]
  rw [hfub]
  calc (1 + ‖x‖) ^ (s + 1) * ‖∫ q : Momentum, (1 / (2 * onShellEnergy m hm q) : ℝ) •
          ∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
            ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u)‖
      ≤ (1 + ‖x‖) ^ (s + 1) * ∫ q : Momentum, ‖(1 / (2 * onShellEnergy m hm q) : ℝ) •
          ∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
            ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ q : Momentum, (1 + ‖x‖) ^ (s + 1) * ‖(1 / (2 * onShellEnergy m hm q) : ℝ) •
          ∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
            ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u)‖ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ q : Momentum, ((1 / (2 * m)) * Kosc * Csing) * radialSingWeight 0 q := by
        refine integral_mono (houter_int.const_mul _) ((integrable_radialSingWeight 0 (by omega)).const_mul _) fun q => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm q)]
        have hM_nn : 0 ≤ Csing * radialSingWeight 0 q := by
          unfold radialSingWeight; positivity
        have hosc_q := hosc (fun u => (P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u)
          (Csing * radialSingWeight 0 q) (hFs q) hM_nn (fun r hr v hv u hu => hFb r hr v hv q u hu) x hx0
        calc (1 + ‖x‖) ^ (s + 1) * (1 / (2 * onShellEnergy m hm q) *
              ‖∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
                ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u)‖)
            = (1 / (2 * onShellEnergy m hm q)) * ((1 + ‖x‖) ^ (s + 1) *
              ‖∫ u : Momentum, Complex.exp ((2 * Real.pi * inner ℝ (xSp x) u : ℝ) * Complex.I) *
                ((P (q + u) q * (minusDenomInv m hm q u : ℂ)) * W q u)‖) := by ring
          _ ≤ (1 / (2 * m)) * (Kosc * (Csing * radialSingWeight 0 q)) :=
              mul_le_mul (massShellDensity_le m hm q) hosc_q (by positivity) (by positivity)
          _ = ((1 / (2 * m)) * Kosc * Csing) * radialSingWeight 0 q := by ring
    _ = Ctot := by rw [integral_const_mul]

private theorem traceReversedMinus_spatial_decay (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    (∀ a b x, DifferentiableAt ℝ (fun z => traceReversedMinus m hm G f z a b) x) ∧
    (∀ a b d x, DifferentiableAt ℝ (pd d (fun z => traceReversedMinus m hm G f z a b)) x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin 4 → ℝ), x 0 = 0 → ∀ a b c d : Fin 4,
      (1 + ‖x‖) * |traceReversedMinus m hm G f x a b| ≤ C ∧
      (1 + ‖x‖) ^ 2 * |pd c (fun z => traceReversedMinus m hm G f z a b) x| ≤ C ∧
      (1 + ‖x‖) ^ 3 * |pd c (pd d (fun z => traceReversedMinus m hm G f z a b)) x| ≤ C := by
  let μ := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let K : Momentum × Momentum → Fin 4 → ℝ := fun pq μi =>
    waveMomentum4 m hm pq.1 μi - waveMomentum4 m hm pq.2 μi
  have hcont_k : ∀ μi : Fin 4, Continuous (fun p : Momentum => waveMomentum4 m hm p μi) := fun μi =>
    continuous_const.mul ((EuclideanSpace.proj μi).continuous.comp (massShellEmbed_continuous m hm))
  have hK_meas : ∀ μi : Fin 4, Measurable (fun pq : Momentum × Momentum => K pq μi) := fun μi =>
    (((hcont_k μi).comp continuous_fst).sub ((hcont_k μi).comp continuous_snd)).measurable
  have hg_all (a b : Fin 4) :
      let g : Momentum × Momentum → ℂ := fun pq =>
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)
      Integrable g μ ∧
      Integrable (fun pq => (∑ μi : Fin 4, |K pq μi|) * ‖g pq‖) μ ∧
      Integrable (fun pq => (∑ μi : Fin 4, |K pq μi|) ^ 2 * ‖g pq‖) μ := by
    intro g
    have hmeas_g : Measurable g := by
      have hcont_f : Continuous (massShellRestrictionFn m hm f) := massShellRestrictionFn_continuous m hm f
      have hcont_lin : Continuous (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) := by
        have heq : (fun pq : Momentum × Momentum =>
            lorentzInner (waveMomentum4 m hm pq.1) (waveMomentum4 m hm pq.2)) =
            fun pq => ∑ μ : Fin 4, (∑ ν : Fin 4, minkowskiMetric μ ν * waveMomentum4 m hm pq.1 ν) *
              waveMomentum4 m hm pq.2 μ := rfl
        rw [heq]
        exact continuous_finsetSum Finset.univ fun μ _ =>
          (continuous_finsetSum Finset.univ fun ν _ =>
            continuous_const.mul ((hcont_k ν).comp continuous_fst)).mul
            ((hcont_k μ).comp continuous_snd)
      have hcont_num : Continuous (fun pq : Momentum × Momentum => kernelMinus m hm pq.1 pq.2 a b) := by
        unfold kernelMinus
        exact (continuous_const.mul ((((hcont_k a).comp continuous_fst).mul ((hcont_k b).comp continuous_snd)).add
          (((hcont_k b).comp continuous_fst).mul ((hcont_k a).comp continuous_snd)))).sub
          (continuous_const.mul (hcont_lin.add continuous_const))
      have hcont_den : Continuous (fun pq : Momentum × Momentum =>
          lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) := by
        have heq : (fun pq : Momentum × Momentum =>
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)) =
            fun pq => ∑ μ : Fin 4,
              (∑ ν : Fin 4, minkowskiMetric μ ν * (waveMomentum4 m hm pq.1 ν - waveMomentum4 m hm pq.2 ν)) *
                (waveMomentum4 m hm pq.1 μ - waveMomentum4 m hm pq.2 μ) := rfl
        rw [heq]
        exact continuous_finsetSum Finset.univ fun μ _ =>
          (continuous_finsetSum Finset.univ fun ν _ =>
            continuous_const.mul (((hcont_k ν).comp continuous_fst).sub ((hcont_k ν).comp continuous_snd))).mul
            (((hcont_k μ).comp continuous_fst).sub ((hcont_k μ).comp continuous_snd))
      have hc2 : Continuous (fun pq : Momentum × Momentum =>
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) * massShellRestrictionFn m hm f pq.2) :=
        (Complex.continuous_conj.comp (hcont_f.comp continuous_fst)).mul (hcont_f.comp continuous_snd)
      dsimp only [g]
      unfold minusKernelDiv
      exact hc2.measurable.mul (Complex.continuous_ofReal.measurable.comp (hcont_num.measurable.div hcont_den.measurable))
    have hpow_int (r : ℕ) (hr : r ≤ 2) : Integrable (fun pq => (∑ μi : Fin 4, |K pq μi|) ^ r * ‖g pq‖) μ := by
      apply integrable_massShellProd_of_volume m hm
      rw [← measurePreserving_shiftShear.integrable_comp_emb
        shiftShearEquiv.toHomeomorph.measurableEmbedding]
      obtain ⟨C1, hC10, hC1⟩ := schwartz_poly_decay m hm f 6
      obtain ⟨C2, hC20, hC2⟩ := schwartz_poly_decay m hm f 12
      have hrad_u : Integrable (radialSingWeight (2 - r)) volume :=
        integrable_radialSingWeight (2 - r) (by omega)
      have hrad_q : Integrable (radialSingWeight 0) volume := integrable_radialSingWeight 0 (by omega)
      set B := (8 * Real.pi) ^ r * C1 * C2 *
        (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2)
      have hmeas_lhs : Measurable (fun pq : Momentum × Momentum => (∑ μi : Fin 4, |K pq μi|) ^ r * ‖g pq‖) :=
        ((Finset.measurable_sum Finset.univ fun μi _ => (hK_meas μi).abs).pow_const r).mul hmeas_g.norm
      refine ((hrad_u.mul_prod hrad_q).const_mul B).mono'
        (hmeas_lhs.comp shiftShearEquiv.continuous.measurable).aestronglyMeasurable ?_
      have hae_u : ∀ᵐ uq : Momentum × Momentum ∂((volume : Measure Momentum).prod (volume : Measure Momentum)),
          uq.1 ≠ 0 := by
        have hnull : (volume : Measure Momentum) {0} = 0 := measure_singleton 0
        have hprod_null : ((volume : Measure Momentum).prod (volume : Measure Momentum))
            ({0} ×ˢ Set.univ) = 0 := by rw [Measure.prod_prod, hnull, zero_mul]
        rw [ae_iff]
        refine measure_mono_null (fun uq huq => ?_) hprod_null
        exact ⟨by simpa using huq, Set.mem_univ _⟩
      filter_upwards [hae_u] with uq hu
      rcases uq with ⟨u, q⟩
      change ‖(∑ μi : Fin 4, |waveMomentum4 m hm (q + u) μi - waveMomentum4 m hm q μi|) ^ r * ‖g (q + u, q)‖‖ ≤
        B * (radialSingWeight (2 - r) u * radialSingWeight 0 q)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) r) (norm_nonneg _))]
      simp only [radialSingWeight, pow_zero, inv_one, mul_one]
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hK_sum : ∑ μi : Fin 4, |waveMomentum4 m hm (q + u) μi - waveMomentum4 m hm q μi| ≤ 8 * Real.pi * ‖u‖ := by
        calc ∑ μi : Fin 4, |waveMomentum4 m hm (q + u) μi - waveMomentum4 m hm q μi|
            ≤ ∑ _μi : Fin 4, 2 * Real.pi * ‖u‖ :=
              Finset.sum_le_sum fun μi _ => abs_waveMomentum4_sub_le m hm q u μi
          _ = 8 * Real.pi * ‖u‖ := by simp; ring
      have hKr : (∑ μi : Fin 4, |waveMomentum4 m hm (q + u) μi - waveMomentum4 m hm q μi|) ^ r ≤
          (8 * Real.pi) ^ r * ‖u‖ ^ r := by
        calc _ ≤ (8 * Real.pi * ‖u‖) ^ r :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hK_sum r
          _ = (8 * Real.pi) ^ r * ‖u‖ ^ r := mul_pow _ _ r
      have hD_pos : 0 < minusDenom m hm q u := minusDenom_pos m hm q u hu
      have hD_ge := momentum_diff_lorentzInner_ge m hm (q + u) q
      rw [show ‖(q + u) - q‖ = ‖u‖ by simp] at hD_ge
      have hD_inv : (minusDenom m hm q u)⁻¹ ≤
          (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹ := by
        have hω_le : onShellEnergy m hm (q + u) * onShellEnergy m hm q ≤
            (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) := by
          calc onShellEnergy m hm (q + u) * onShellEnergy m hm q
              ≤ ((m + 1) * (1 + ‖q + u‖)) * ((m + 1) * (1 + ‖q‖)) :=
                mul_le_mul (onShellEnergy_le_add m hm _) (onShellEnergy_le_add m hm _)
                  (onShellEnergy_pos m hm _).le (by positivity)
            _ = (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) := by ring
        have h1 : (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 ≤
            (m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * minusDenom m hm q u :=
          hD_ge.trans (mul_le_mul_of_nonneg_right hω_le hD_pos.le)
        rw [inv_eq_one_div, div_le_iff₀ hD_pos]
        have h2 : 0 < (2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2 := by positivity
        calc (1 : ℝ) = ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2) * ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2)⁻¹ := by field_simp
          _ ≤ ((m + 1) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * minusDenom m hm q u) *
                ((2 * Real.pi * m) ^ 2 * ‖u‖ ^ 2)⁻¹ := by gcongr
          _ = (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹ *
                minusDenom m hm q u := by field_simp
      have hdiv : |minusKernelDiv m hm (q + u) q a b| ≤
          (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
            (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹ := by
        unfold minusKernelDiv
        change |kernelMinus m hm (q + u) q a b / minusDenom m hm q u| ≤ _
        rw [abs_div, abs_of_pos hD_pos, div_eq_mul_inv]
        calc |kernelMinus m hm (q + u) q a b| * (minusDenom m hm q u)⁻¹
            ≤ (24 * (Real.pi * (m + 1)) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖)) *
              ((m + 1) ^ 2 / (2 * Real.pi * m) ^ 2 * (1 + ‖q + u‖) * (1 + ‖q‖) * (‖u‖ ^ 2)⁻¹) :=
              mul_le_mul (kernelMinus_abs_le m hm (q + u) q a b) hD_inv (inv_nonneg.mpr hD_pos.le) (by positivity)
          _ = (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
              (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹ := by ring
      have hgn : ‖g (q + u, q)‖ = ‖massShellRestrictionFn m hm f (q + u)‖ *
          ‖massShellRestrictionFn m hm f q‖ * |minusKernelDiv m hm (q + u) q a b| := by
        simp only [g, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      have hpeetre4 : (1 + ‖u‖) ^ 4 ≤ (1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4 := by
        calc (1 + ‖u‖) ^ 4 ≤ ((1 + ‖q‖) * (1 + ‖q + u‖)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (peetre_ineq q u) 4
          _ = (1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4 := mul_pow _ _ 4
      have hf_qu : (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ ≤
          C1 * (1 + ‖q‖) ^ 4 * ((1 + ‖u‖) ^ 4)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity)]
        calc (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ * (1 + ‖u‖) ^ 4
            ≤ (1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖ *
                ((1 + ‖q‖) ^ 4 * (1 + ‖q + u‖) ^ 4) := by gcongr
          _ = (1 + ‖q‖) ^ 4 * ((1 + ‖q + u‖) ^ 6 * ‖massShellRestrictionFn m hm f (q + u)‖) := by ring
          _ ≤ (1 + ‖q‖) ^ 4 * C1 := by gcongr; exact hC1 (q + u)
          _ = C1 * (1 + ‖q‖) ^ 4 := by ring
      have hf_q : (1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖ ≤ C2 * ((1 + ‖q‖) ^ 4)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity)]
        have h10 : (1 + ‖q‖) ^ 10 ≤ (1 + ‖q‖) ^ 12 :=
          pow_le_pow_right₀ (by linarith [norm_nonneg q]) (by omega)
        calc (1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖ * (1 + ‖q‖) ^ 4
            = (1 + ‖q‖) ^ 10 * ‖massShellRestrictionFn m hm f q‖ := by ring
          _ ≤ (1 + ‖q‖) ^ 12 * ‖massShellRestrictionFn m hm f q‖ := by gcongr
          _ ≤ C2 := hC2 q
      have hpow_u : ‖u‖ ^ r * (‖u‖ ^ 2)⁻¹ = (‖u‖ ^ (2 - r))⁻¹ := by
        have h2eq : ‖u‖ ^ 2 = ‖u‖ ^ (2 - r) * ‖u‖ ^ r := by
          rw [← pow_add, show (2 - r) + r = 2 by omega]
        rw [h2eq, mul_inv, mul_comm (‖u‖ ^ (2 - r))⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero r hu_pos.ne'), one_mul]
      rw [hgn]
      calc (∑ μi : Fin 4, |waveMomentum4 m hm (q + u) μi - waveMomentum4 m hm q μi|) ^ r *
            (‖massShellRestrictionFn m hm f (q + u)‖ * ‖massShellRestrictionFn m hm f q‖ *
              |minusKernelDiv m hm (q + u) q a b|)
          ≤ ((8 * Real.pi) ^ r * ‖u‖ ^ r) *
            (‖massShellRestrictionFn m hm f (q + u)‖ * ‖massShellRestrictionFn m hm f q‖ *
              ((24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
                (1 + ‖q + u‖) ^ 2 * (1 + ‖q‖) ^ 2 * (‖u‖ ^ 2)⁻¹)) := by gcongr
        _ = (8 * Real.pi) ^ r * (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
              (‖u‖ ^ r * (‖u‖ ^ 2)⁻¹) *
              ((1 + ‖q + u‖) ^ 2 * ‖massShellRestrictionFn m hm f (q + u)‖) *
              ((1 + ‖q‖) ^ 2 * ‖massShellRestrictionFn m hm f q‖) := by ring
        _ ≤ (8 * Real.pi) ^ r * (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) *
              (‖u‖ ^ (2 - r))⁻¹ *
              (C1 * (1 + ‖q‖) ^ 4 * ((1 + ‖u‖) ^ 4)⁻¹) *
              ((1 + ‖q‖) ^ 2 * ‖massShellRestrictionFn m hm f q‖) := by rw [hpow_u]; gcongr
        _ = (8 * Real.pi) ^ r * (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * C1 *
              (((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ (2 - r))⁻¹) *
              ((1 + ‖q‖) ^ 6 * ‖massShellRestrictionFn m hm f q‖) := by ring
        _ ≤ (8 * Real.pi) ^ r * (24 * (Real.pi * (m + 1)) ^ 2 * (m + 1) ^ 2 / (2 * Real.pi * m) ^ 2) * C1 *
              (((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ (2 - r))⁻¹) *
              (C2 * ((1 + ‖q‖) ^ 4)⁻¹) := by gcongr
        _ = B * ((((1 + ‖u‖) ^ 4)⁻¹ * (‖u‖ ^ (2 - r))⁻¹) * ((1 + ‖q‖) ^ 4)⁻¹) := by simp only [B]; ring
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hpow_int 0 (by omega)
      refine h0.mono' hmeas_g.aestronglyMeasurable ?_
      filter_upwards with pq
      simp
    · simpa only [pow_one] using hpow_int 1 (by omega)
    · exact hpow_int 2 le_rfl
  have hdiff1 : ∀ a b x, DifferentiableAt ℝ (fun z => traceReversedMinus m hm G f z a b) x := by
    intro a b x
    have hfun : (fun z => traceReversedMinus m hm G f z a b) =
        fun z => 16 * G * (complexPhaseIntegral μ K
          (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) z).re :=
      funext (traceReversedMinus_phase_eq m hm G f a b)
    rw [hfun]
    exact ((pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 0 x).1).const_mul (16 * G)
  have hpd1 (a b c : Fin 4) (x : Fin 4 → ℝ) :
      pd c (fun z => traceReversedMinus m hm G f z a b) x =
        16 * G * (complexPhaseIntegral μ K
          (fun pq => ((K pq c : ℝ) : ℂ) * Complex.I *
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 *
              (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) x).re := by
    have hfun : (fun z => traceReversedMinus m hm G f z a b) =
        fun z => 16 * G * (complexPhaseIntegral μ K
          (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) z).re :=
      funext (traceReversedMinus_phase_eq m hm G f a b)
    rw [hfun, pd_const_mul (16 * G) (pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 c x).1 c,
      (pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 c x).2]
  have hdiff2 : ∀ a b d x, DifferentiableAt ℝ (pd d (fun z => traceReversedMinus m hm G f z a b)) x := by
    intro a b d x
    have hfun : pd d (fun z => traceReversedMinus m hm G f z a b) =
        fun z => 16 * G * pd d (fun w => (complexPhaseIntegral μ K
          (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) w).re) z := funext fun z => by
      rw [hpd1 a b d z, (pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 d z).2]
    rw [hfun]
    exact ((pd_pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 (hg_all a b).2.2 0 d x).1).const_mul (16 * G)
  have hpd2 (a b c d : Fin 4) (x : Fin 4 → ℝ) :
      pd c (pd d (fun z => traceReversedMinus m hm G f z a b)) x =
        16 * G * (complexPhaseIntegral μ K
          (fun pq => ((K pq c : ℝ) : ℂ) * Complex.I * (((K pq d : ℝ) : ℂ) * Complex.I *
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 *
              (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)))) x).re := by
    have hfun : pd d (fun z => traceReversedMinus m hm G f z a b) =
        fun z => 16 * G * pd d (fun w => (complexPhaseIntegral μ K
          (fun pq => (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) w).re) z := funext fun z => by
      rw [hpd1 a b d z, (pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 d z).2]
    rw [hfun, pd_const_mul (16 * G)
      (pd_pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 (hg_all a b).2.2 c d x).1 c,
      (pd_pd_real_complexPhaseIntegral hK_meas (hg_all a b).1 (hg_all a b).2.1 (hg_all a b).2.2 c d x).2]
  have hφ_poly (c : Fin 4) (N : ℕ) :
      PolyDerivBound N (fun q u => ((waveMomentum4 m hm (q + u) c - waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) :=
    polyDerivBound_mul
      (polyDerivBound_ofReal (polyDerivBound_sub
        (polyDerivBound_of_shift_hasTemperateGrowth N (waveMomentum4_hasTemperateGrowth m hm c))
        (polyDerivBound_of_q_only N ⟨1, 2 * Real.pi * (m + 1), by positivity, fun q => by
          simpa [Real.norm_eq_abs, pow_one] using waveMomentum4_abs_le m hm q c⟩)))
      (polyDerivBound_const N Complex.I)
  have hφ_van (c : Fin 4) : ∃ C0, 0 ≤ C0 ∧ ∀ q u : Momentum,
      ‖((waveMomentum4 m hm (q + u) c - waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I‖ ≤ C0 * ‖u‖ :=
    ⟨2 * Real.pi, by positivity, fun q u => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      exact abs_waveMomentum4_sub_le m hm q u c⟩
  have hper (a b c d : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 4 → ℝ, x 0 = 0 →
      (1 + ‖x‖) * |traceReversedMinus m hm G f x a b| ≤ C ∧
      (1 + ‖x‖) ^ 2 * |pd c (fun z => traceReversedMinus m hm G f z a b) x| ≤ C ∧
      (1 + ‖x‖) ^ 3 * |pd c (pd d (fun z => traceReversedMinus m hm G f z a b)) x| ≤ C := by
    have hexp_meas (x : Fin 4 → ℝ) : Measurable (fun pq : Momentum × Momentum =>
        Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_sum Finset.univ fun μi _ => measurable_const.mul (hK_meas μi))).mul measurable_const)
    have hS0 : SingDerivBound 2 2 (fun q u => (1 : ℂ) * (minusDenomInv m hm q u : ℂ)) := by
      simpa only [one_mul] using singDerivBound_ofReal (minusDenomInv_singDerivBound m hm 2)
    have hS1 : SingDerivBound 3 1 (fun q u =>
        (((waveMomentum4 m hm (q + u) c - waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) *
          (minusDenomInv m hm q u : ℂ)) :=
      singDerivBound_mul_vanishing (singDerivBound_ofReal (minusDenomInv_singDerivBound m hm 3))
        (hφ_poly c 3) (hφ_van c)
    have hS2 : SingDerivBound 4 0 (fun q u =>
        ((((waveMomentum4 m hm (q + u) c - waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) *
          (((waveMomentum4 m hm (q + u) d - waveMomentum4 m hm q d : ℝ) : ℂ) * Complex.I)) *
          (minusDenomInv m hm q u : ℂ)) := by
      have h1 := singDerivBound_mul_vanishing
        (singDerivBound_ofReal (minusDenomInv_singDerivBound m hm 4))
        (hφ_poly d 4) (hφ_van d)
      have h2 := singDerivBound_mul_vanishing h1 (hφ_poly c 4) (hφ_van c)
      have heq : (fun q u =>
          ((((waveMomentum4 m hm (q + u) c - waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) *
            (((waveMomentum4 m hm (q + u) d - waveMomentum4 m hm q d : ℝ) : ℂ) * Complex.I)) *
            (minusDenomInv m hm q u : ℂ)) =
          fun q u =>
            (((waveMomentum4 m hm (q + u) c - waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) *
              ((((waveMomentum4 m hm (q + u) d - waveMomentum4 m hm q d : ℝ) : ℂ) * Complex.I) *
                (minusDenomInv m hm q u : ℂ)) := by ext q u; ring
      rw [heq]
      exact h2
    have hint0 (x : Fin 4 → ℝ) : Integrable (fun pq : Momentum × Momentum =>
        Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
          ((1 : ℂ) * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) μ := by
      refine (hg_all a b).1.norm.mono' ((hexp_meas x).aestronglyMeasurable.mul
        ((hg_all a b).1.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun pq => by ring))) ?_
      filter_upwards with pq
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
    have hint1 (x : Fin 4 → ℝ) : Integrable (fun pq : Momentum × Momentum =>
        Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
          ((((K pq c : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) μ := by
      have hm1 : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
          Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
            ((((K pq c : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) μ := by
        have h1 : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
            Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
              (((K pq c : ℝ) : ℂ) * Complex.I) *
              ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
                massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) μ :=
          ((hexp_meas x).aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.measurable.comp (hK_meas c)).aestronglyMeasurable.mul
              aestronglyMeasurable_const)).mul (hg_all a b).1.aestronglyMeasurable
        exact h1.congr (Filter.Eventually.of_forall fun pq => by ring)
      refine (hg_all a b).2.1.mono' hm1 ?_
      filter_upwards with pq
      have hrearr : Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
          ((((K pq c : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) =
          Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
          (((K pq c : ℝ) : ℂ) * Complex.I) *
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) := by ring
      rw [hrearr, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun μi => |K pq μi|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c))
        (norm_nonneg _)
    have hint2 (x : Fin 4 → ℝ) : Integrable (fun pq : Momentum × Momentum =>
        Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
          (((((K pq c : ℝ) : ℂ) * Complex.I) * (((K pq d : ℝ) : ℂ) * Complex.I)) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) μ := by
      have hm2 : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
          Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
            (((((K pq c : ℝ) : ℂ) * Complex.I) * (((K pq d : ℝ) : ℂ) * Complex.I)) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) μ := by
        have h1 : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
            Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
              ((((K pq c : ℝ) : ℂ) * Complex.I) * (((K pq d : ℝ) : ℂ) * Complex.I)) *
              ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
                massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) μ :=
          ((hexp_meas x).aestronglyMeasurable.mul
            (((Complex.continuous_ofReal.measurable.comp (hK_meas c)).aestronglyMeasurable.mul
              aestronglyMeasurable_const).mul
              ((Complex.continuous_ofReal.measurable.comp (hK_meas d)).aestronglyMeasurable.mul
                aestronglyMeasurable_const))).mul (hg_all a b).1.aestronglyMeasurable
        exact h1.congr (Filter.Eventually.of_forall fun pq => by ring)
      refine (hg_all a b).2.2.mono' hm2 ?_
      filter_upwards with pq
      have hrearr : Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
          (((((K pq c : ℝ) : ℂ) * Complex.I) * (((K pq d : ℝ) : ℂ) * Complex.I)) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) =
          Complex.exp ((∑ μi : Fin 4, x μi * K pq μi : ℝ) * Complex.I) *
          ((((K pq c : ℝ) : ℂ) * Complex.I) * (((K pq d : ℝ) : ℂ) * Complex.I)) *
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) := by ring
      rw [hrearr, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_I, mul_one, mul_one]
      have hlc : |K pq c| ≤ ∑ μi : Fin 4, |K pq μi| :=
        Finset.single_le_sum (f := fun μi => |K pq μi|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
      have hld : |K pq d| ≤ ∑ μi : Fin 4, |K pq μi| :=
        Finset.single_le_sum (f := fun μi => |K pq μi|) (fun _ _ => abs_nonneg _) (Finset.mem_univ d)
      calc |K pq c| * |K pq d| * ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)‖
          ≤ (∑ μi : Fin 4, |K pq μi|) * (∑ μi : Fin 4, |K pq μi|) *
              ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
                massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)‖ := by gcongr
        _ = (∑ μi : Fin 4, |K pq μi|) ^ 2 *
              ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
                massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)‖ := by ring
    obtain ⟨C0, hC0, hb0⟩ := traceReversedMinus_decay_of_sing m hm f a b 0 2 rfl
      (P := fun _ _ => (1 : ℂ)) hS0 hint0
    obtain ⟨C1, hC1, hb1⟩ := traceReversedMinus_decay_of_sing m hm f a b 1 1 rfl
      (P := fun p q => ((waveMomentum4 m hm p c - waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) hS1 hint1
    obtain ⟨C2, hC2, hb2⟩ := traceReversedMinus_decay_of_sing m hm f a b 2 0 rfl
      (P := fun p q => (((waveMomentum4 m hm p c - waveMomentum4 m hm q c : ℝ) : ℂ) * Complex.I) *
        (((waveMomentum4 m hm p d - waveMomentum4 m hm q d : ℝ) : ℂ) * Complex.I)) hS2 hint2
    refine ⟨|16 * G| * (C0 + C1 + C2), by positivity, fun x hx0 => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [traceReversedMinus_phase_eq, abs_mul]
      have harg : (fun pq : Momentum × Momentum =>
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)) =
          fun pq => (1 : ℂ) * (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ) := by ext pq; ring
      rw [harg]
      have h0 := hb0 x hx0
      simp only [zero_add, pow_one] at h0
      calc (1 + ‖x‖) * (|16 * G| * |(complexPhaseIntegral _ _ _ x).re|)
          ≤ (1 + ‖x‖) * (|16 * G| * ‖complexPhaseIntegral _ _ _ x‖) := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = |16 * G| * ((1 + ‖x‖) * ‖complexPhaseIntegral _ _ _ x‖) := by ring
        _ ≤ |16 * G| * C0 := by gcongr
        _ ≤ |16 * G| * (C0 + C1 + C2) := by gcongr; linarith
    · rw [hpd1, abs_mul]
      have harg : (fun pq : Momentum × Momentum =>
          ((K pq c : ℝ) : ℂ) * Complex.I *
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ))) =
          fun pq => (((waveMomentum4 m hm pq.1 c - waveMomentum4 m hm pq.2 c : ℝ) : ℂ) * Complex.I) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ) := by
        ext pq; simp only [K]; ring
      rw [harg]
      have h1 := hb1 x hx0
      calc (1 + ‖x‖) ^ 2 * (|16 * G| * |(complexPhaseIntegral _ _ _ x).re|)
          ≤ (1 + ‖x‖) ^ 2 * (|16 * G| * ‖complexPhaseIntegral _ _ _ x‖) := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = |16 * G| * ((1 + ‖x‖) ^ 2 * ‖complexPhaseIntegral _ _ _ x‖) := by ring
        _ ≤ |16 * G| * C1 := by gcongr
        _ ≤ |16 * G| * (C0 + C1 + C2) := by gcongr; linarith
    · rw [hpd2, abs_mul]
      have harg : (fun pq : Momentum × Momentum =>
          ((K pq c : ℝ) : ℂ) * Complex.I * (((K pq d : ℝ) : ℂ) * Complex.I *
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
              massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ)))) =
          fun pq => ((((waveMomentum4 m hm pq.1 c - waveMomentum4 m hm pq.2 c : ℝ) : ℂ) * Complex.I) *
            (((waveMomentum4 m hm pq.1 d - waveMomentum4 m hm pq.2 d : ℝ) : ℂ) * Complex.I)) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 * (minusKernelDiv m hm pq.1 pq.2 a b : ℂ) := by
        ext pq; simp only [K]; ring
      rw [harg]
      have h2 := hb2 x hx0
      calc (1 + ‖x‖) ^ 3 * (|16 * G| * |(complexPhaseIntegral _ _ _ x).re|)
          ≤ (1 + ‖x‖) ^ 3 * (|16 * G| * ‖complexPhaseIntegral _ _ _ x‖) := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = |16 * G| * ((1 + ‖x‖) ^ 3 * ‖complexPhaseIntegral _ _ _ x‖) := by ring
        _ ≤ |16 * G| * C2 := by gcongr
        _ ≤ |16 * G| * (C0 + C1 + C2) := by gcongr; linarith
  choose Cf hCf0 hCf using hper
  refine ⟨hdiff1, hdiff2, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, Cf a b c d,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCf0 _ _ _ _,
    fun x hx0 a b c d => ?_⟩
  have hle : Cf a b c d ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a' b' c' d' := by
    have h1 : Cf a b c d ≤ ∑ d' : Fin 4, Cf a b c d' :=
      Finset.single_le_sum (fun _ _ => hCf0 _ _ _ _) (Finset.mem_univ d)
    have h2 : (∑ d' : Fin 4, Cf a b c d') ≤ ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a b c' d' :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hCf0 _ _ _ _) (Finset.mem_univ c)
    have h3 : (∑ c' : Fin 4, ∑ d' : Fin 4, Cf a b c' d') ≤
        ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a b' c' d' :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hCf0 _ _ _ _) (Finset.mem_univ b)
    have h4 : (∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a b' c' d') ≤
        ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, Cf a' b' c' d' :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCf0 _ _ _ _) (Finset.mem_univ a)
    linarith
  have h := hCf a b c d x hx0
  exact ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.trans hle⟩

theorem gravitySolution_poincare_covariant (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (g : PoincareCover) (x : Fin 4 → ℝ) :
    (sl2c_to_lorentz g.2).valᵀ *
        gravitySolution m hm G f (lorentzAction (sl2c_to_lorentz g.2) x + g.1) *
        (sl2c_to_lorentz g.2).val =
      gravitySolution m hm G (poincareActTestFn g⁻¹ f) x := by
  refine traceReversed_lorentz_conj (sl2c_to_lorentz g.2)
    (traceReversedSolution m hm G f) (traceReversedSolution m hm G (poincareActTestFn g⁻¹ f))
    x (lorentzAction (sl2c_to_lorentz g.2) x + g.1) ?_
  unfold traceReversedSolution
  rw [Matrix.mul_add, Matrix.add_mul,
    traceReversedMinus_poincare_covariant m hm G f g x,
    traceReversedPlus_poincare_covariant m hm G f g x]

theorem gravitySolution_spatial_decay (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    ∃ C : ℝ, ∀ (x : Fin 4 → ℝ), x 0 = 0 → ∀ a b c d : Fin 4,
      |gravitySolution m hm G f x a b| ≤ C / (1 + ‖x‖) ∧
      |pd c (fun z => gravitySolution m hm G f z a b) x| ≤ C / (1 + ‖x‖) ^ 2 ∧
      |pd c (pd d (fun z => gravitySolution m hm G f z a b)) x| ≤ C / (1 + ‖x‖) ^ 3 := by
  obtain ⟨hM_d1, hM_d2, CM, hCM0, hM⟩ := traceReversedMinus_spatial_decay m hm G f
  obtain ⟨hP_d1, hP_d2, CP, hCP0, hP⟩ := traceReversedPlus_spatial_decay m hm G f
  let S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := fun z a b =>
    traceReversedSolution m hm G f z a b
  have hS_eq (z : Fin 4 → ℝ) (a b : Fin 4) :
      S z a b = traceReversedMinus m hm G f z a b + traceReversedPlus m hm G f z a b := rfl
  have hS_d1 (a b : Fin 4) (z : Fin 4 → ℝ) : DifferentiableAt ℝ (fun w => S w a b) z :=
    (hM_d1 a b z).add (hP_d1 a b z)
  have hS_pd1 (a b c : Fin 4) (z : Fin 4 → ℝ) :
      pd c (fun w => S w a b) z =
        pd c (fun w => traceReversedMinus m hm G f w a b) z +
        pd c (fun w => traceReversedPlus m hm G f w a b) z :=
    pd_add (hM_d1 a b z) (hP_d1 a b z) c
  have hS_d2 (a b d : Fin 4) (z : Fin 4 → ℝ) : DifferentiableAt ℝ (pd d (fun w => S w a b)) z := by
    have hfun : pd d (fun w => S w a b) = fun w =>
        pd d (fun u => traceReversedMinus m hm G f u a b) w +
        pd d (fun u => traceReversedPlus m hm G f u a b) w := funext (hS_pd1 a b d)
    rw [hfun]
    exact (hM_d2 a b d z).add (hP_d2 a b d z)
  have hS_pd2 (a b c d : Fin 4) (z : Fin 4 → ℝ) :
      pd c (pd d (fun w => S w a b)) z =
        pd c (pd d (fun w => traceReversedMinus m hm G f w a b)) z +
        pd c (pd d (fun w => traceReversedPlus m hm G f w a b)) z := by
    have hfun : pd d (fun w => S w a b) = fun w =>
        pd d (fun u => traceReversedMinus m hm G f u a b) w +
        pd d (fun u => traceReversedPlus m hm G f u a b) w := funext (hS_pd1 a b d)
    rw [hfun]
    exact pd_add (hM_d2 a b d z) (hP_d2 a b d z) c
  have hgrav_eq (a b : Fin 4) (z : Fin 4 → ℝ) :
      gravitySolution m hm G f z a b =
        S z a b - (1 / 2 * minkowskiMat (d := 4) a b) *
          ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * S z r s := by
    unfold gravitySolution traceReversed metricTraceFlat
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, S]
    ring
  have hgrav_pd1 (a b c : Fin 4) (z : Fin 4 → ℝ) :
      pd c (fun w => gravitySolution m hm G f w a b) z =
        pd c (fun w => S w a b) z - (1 / 2 * minkowskiMat (d := 4) a b) *
          ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * pd c (fun w => S w r s) z := by
    have hfun : (fun w => gravitySolution m hm G f w a b) = fun w =>
        S w a b - (1 / 2 * minkowskiMat (d := 4) a b) *
          ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * S w r s := funext (hgrav_eq a b)
    have hsum_d : DifferentiableAt ℝ (fun w => ∑ r : Fin 4, ∑ s : Fin 4,
        minkowskiMat (d := 4) r s * S w r s) z :=
      DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ =>
        (hS_d1 r s z).const_mul _
    have hpd_sum : pd c (fun w => ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * S w r s) z =
        ∑ r : Fin 4, pd c (fun w => ∑ s : Fin 4, minkowskiMat (d := 4) r s * S w r s) z :=
      pd_sum Finset.univ (fun r _ => DifferentiableAt.fun_sum fun s _ => (hS_d1 r s z).const_mul _) c
    rw [hfun, pd_sub (hS_d1 a b z) (hsum_d.const_mul _) c, pd_const_mul _ hsum_d c, hpd_sum]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpd_in : pd c (fun w => ∑ s : Fin 4, minkowskiMat (d := 4) r s * S w r s) z =
        ∑ s : Fin 4, pd c (fun w => minkowskiMat (d := 4) r s * S w r s) z :=
      pd_sum Finset.univ (fun s _ => (hS_d1 r s z).const_mul _) c
    rw [hpd_in]
    exact Finset.sum_congr rfl fun s _ => pd_const_mul _ (hS_d1 r s z) c
  have hgrav_pd2 (a b c d : Fin 4) (z : Fin 4 → ℝ) :
      pd c (pd d (fun w => gravitySolution m hm G f w a b)) z =
        pd c (pd d (fun w => S w a b)) z - (1 / 2 * minkowskiMat (d := 4) a b) *
          ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * pd c (pd d (fun w => S w r s)) z := by
    have hfun : pd d (fun w => gravitySolution m hm G f w a b) = fun w =>
        pd d (fun u => S u a b) w - (1 / 2 * minkowskiMat (d := 4) a b) *
          ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * pd d (fun u => S u r s) w :=
      funext (hgrav_pd1 a b d)
    have hsum_d : DifferentiableAt ℝ (fun w => ∑ r : Fin 4, ∑ s : Fin 4,
        minkowskiMat (d := 4) r s * pd d (fun u => S u r s) w) z :=
      DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ =>
        (hS_d2 r s d z).const_mul _
    have hpd_sum : pd c (fun w => ∑ r : Fin 4, ∑ s : Fin 4,
          minkowskiMat (d := 4) r s * pd d (fun u => S u r s) w) z =
        ∑ r : Fin 4, pd c (fun w => ∑ s : Fin 4,
          minkowskiMat (d := 4) r s * pd d (fun u => S u r s) w) z :=
      pd_sum Finset.univ (fun r _ => DifferentiableAt.fun_sum fun s _ => (hS_d2 r s d z).const_mul _) c
    rw [hfun, pd_sub (hS_d2 a b d z) (hsum_d.const_mul _) c, pd_const_mul _ hsum_d c, hpd_sum]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpd_in : pd c (fun w => ∑ s : Fin 4,
          minkowskiMat (d := 4) r s * pd d (fun u => S u r s) w) z =
        ∑ s : Fin 4, pd c (fun w => minkowskiMat (d := 4) r s * pd d (fun u => S u r s) w) z :=
      pd_sum Finset.univ (fun s _ => (hS_d2 r s d z).const_mul _) c
    rw [hpd_in]
    exact Finset.sum_congr rfl fun s _ => pd_const_mul _ (hS_d2 r s d z) c
  have hmink (i j : Fin 4) : |minkowskiMat (d := 4) i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [minkowskiMat, minkowskiDiag]
  have hcomb {A : Fin 4 → Fin 4 → ℝ} {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (a b : Fin 4) :
      |A a b - (1 / 2 * minkowskiMat (d := 4) a b) *
        ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * A r s| ≤ 9 * B := by
    have htr : |∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * A r s| ≤ 16 * B := by
      calc |∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * A r s|
          ≤ ∑ r : Fin 4, |∑ s : Fin 4, minkowskiMat (d := 4) r s * A r s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin 4, ∑ s : Fin 4, |minkowskiMat (d := 4) r s * A r s| :=
            Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin 4, ∑ _s : Fin 4, B := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
            rw [abs_mul]
            calc |minkowskiMat (d := 4) r s| * |A r s| ≤ 1 * B :=
                  mul_le_mul (hmink r s) (hA r s) (abs_nonneg _) zero_le_one
              _ = B := one_mul B
        _ = 16 * B := by simp; ring
    have hcoef : |1 / 2 * minkowskiMat (d := 4) a b| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hmink a b]
    calc |A a b - (1 / 2 * minkowskiMat (d := 4) a b) *
            ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * A r s|
        ≤ |A a b| + |(1 / 2 * minkowskiMat (d := 4) a b) *
            ∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * A r s| := abs_sub _ _
      _ = |A a b| + |1 / 2 * minkowskiMat (d := 4) a b| *
            |∑ r : Fin 4, ∑ s : Fin 4, minkowskiMat (d := 4) r s * A r s| := by rw [abs_mul]
      _ ≤ B + (1 / 2) * (16 * B) :=
            add_le_add (hA a b) (mul_le_mul hcoef htr (abs_nonneg _) (by norm_num))
      _ = 9 * B := by ring
  refine ⟨9 * (CM + CP), fun x hx0 a b c d => ?_⟩
  have h1x : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  refine ⟨?_, ?_, ?_⟩
  · rw [hgrav_eq, le_div_iff₀ h1x]
    have hS0 (i j : Fin 4) : |S x i j| ≤ (CM + CP) / (1 + ‖x‖) := by
      rw [le_div_iff₀ h1x, hS_eq]
      calc |traceReversedMinus m hm G f x i j + traceReversedPlus m hm G f x i j| * (1 + ‖x‖)
          ≤ (|traceReversedMinus m hm G f x i j| + |traceReversedPlus m hm G f x i j|) * (1 + ‖x‖) :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) h1x.le
        _ = (1 + ‖x‖) * |traceReversedMinus m hm G f x i j| +
            (1 + ‖x‖) * |traceReversedPlus m hm G f x i j| := by ring
        _ ≤ CM + CP := add_le_add (hM x hx0 i j c d).1 (hP x hx0 i j c d).1
    have hc0 := hcomb (by positivity) hS0 a b
    rw [show 9 * ((CM + CP) / (1 + ‖x‖)) = 9 * (CM + CP) / (1 + ‖x‖) by ring, le_div_iff₀ h1x] at hc0
    exact hc0
  · rw [hgrav_pd1, le_div_iff₀ (pow_pos h1x 2)]
    have hS1 (i j : Fin 4) : |pd c (fun w => S w i j) x| ≤ (CM + CP) / (1 + ‖x‖) ^ 2 := by
      rw [le_div_iff₀ (pow_pos h1x 2), hS_pd1]
      calc |pd c (fun w => traceReversedMinus m hm G f w i j) x +
            pd c (fun w => traceReversedPlus m hm G f w i j) x| * (1 + ‖x‖) ^ 2
          ≤ (|pd c (fun w => traceReversedMinus m hm G f w i j) x| +
            |pd c (fun w => traceReversedPlus m hm G f w i j) x|) * (1 + ‖x‖) ^ 2 :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg h1x.le 2)
        _ = (1 + ‖x‖) ^ 2 * |pd c (fun w => traceReversedMinus m hm G f w i j) x| +
            (1 + ‖x‖) ^ 2 * |pd c (fun w => traceReversedPlus m hm G f w i j) x| := by ring
        _ ≤ CM + CP := add_le_add (hM x hx0 i j c d).2.1 (hP x hx0 i j c d).2.1
    have hc1 := hcomb (by positivity) hS1 a b
    rw [show 9 * ((CM + CP) / (1 + ‖x‖) ^ 2) = 9 * (CM + CP) / (1 + ‖x‖) ^ 2 by ring,
      le_div_iff₀ (pow_pos h1x 2)] at hc1
    exact hc1
  · rw [hgrav_pd2, le_div_iff₀ (pow_pos h1x 3)]
    have hS2 (i j : Fin 4) : |pd c (pd d (fun w => S w i j)) x| ≤ (CM + CP) / (1 + ‖x‖) ^ 3 := by
      rw [le_div_iff₀ (pow_pos h1x 3), hS_pd2]
      calc |pd c (pd d (fun w => traceReversedMinus m hm G f w i j)) x +
            pd c (pd d (fun w => traceReversedPlus m hm G f w i j)) x| * (1 + ‖x‖) ^ 3
          ≤ (|pd c (pd d (fun w => traceReversedMinus m hm G f w i j)) x| +
            |pd c (pd d (fun w => traceReversedPlus m hm G f w i j)) x|) * (1 + ‖x‖) ^ 3 :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg h1x.le 3)
        _ = (1 + ‖x‖) ^ 3 * |pd c (pd d (fun w => traceReversedMinus m hm G f w i j)) x| +
            (1 + ‖x‖) ^ 3 * |pd c (pd d (fun w => traceReversedPlus m hm G f w i j)) x| := by ring
        _ ≤ CM + CP := add_le_add (hM x hx0 i j c d).2.2 (hP x hx0 i j c d).2.2
    have hc2 := hcomb (by positivity) hS2 a b
    rw [show 9 * ((CM + CP) / (1 + ‖x‖) ^ 3) = 9 * (CM + CP) / (1 + ‖x‖) ^ 3 by ring,
      le_div_iff₀ (pow_pos h1x 3)] at hc2
    exact hc2

theorem gravitySolution_admissible (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    AdmissiblePerturbation (gravitySolution m hm G f) := by
  refine ⟨(gravitySolution_smooth_and_symm m hm G f).1,
    (gravitySolution_smooth_and_symm m hm G f).2, ?_, ?_⟩
  · intro g s
    let t_s : PoincareCover := (stdEdgeParam s 0, (1 : SL2C))
    let g' : PoincareCover := g * t_s
    let Λ : RestrictedLorentzGroup := sl2c_to_lorentz g.2
    let M : Matrix (Fin 4) (Fin 4) ℝ := (Λ⁻¹).val
    let f' : SchwartzSpace4 := poincareActTestFn g'⁻¹ f
    let h := gravitySolution m hm G f
    let h' := gravitySolution m hm G f'
    have hg'2 : sl2c_to_lorentz g'.2 = Λ := by
      change sl2c_to_lorentz (g.2 * 1) = Λ
      rw [mul_one]
    have hg'1 : g'.1 = g.1 + lorentzAction Λ (stdEdgeParam s 0) := rfl
    have hedge : ∀ y : Fin 2 → ℝ,
        poincareEdgeParam g s y = lorentzAction Λ (stdEdgeParam 0 y) + g'.1 := by
      intro y
      have hstd : stdEdgeParam s y = stdEdgeParam s 0 + stdEdgeParam 0 y := by
        ext i; fin_cases i <;> simp [stdEdgeParam]
      unfold poincareEdgeParam lorentzAction
      rw [hstd, Matrix.mulVec_add, hg'1]
      change Λ.val *ᵥ stdEdgeParam s 0 + Λ.val *ᵥ stdEdgeParam 0 y + g.1 =
        Λ.val *ᵥ stdEdgeParam 0 y + (g.1 + Λ.val *ᵥ stdEdgeParam s 0)
      abel
    have hinv_cov : ∀ z : Fin 4 → ℝ,
        h z = Mᵀ * h' (M *ᵥ z + -(M *ᵥ g'.1)) * M := by
      intro z
      have hcov := gravitySolution_poincare_covariant m hm G f g' (M *ᵥ z + -(M *ᵥ g'.1))
      rw [hg'2] at hcov
      have harg : lorentzAction Λ (M *ᵥ z + -(M *ᵥ g'.1)) + g'.1 = z := by
        unfold lorentzAction
        rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          lorentz_mul_inv Λ, Matrix.one_mulVec, Matrix.one_mulVec]
        abel
      rw [harg] at hcov
      have hmul := congrArg (fun A => Mᵀ * A * M) hcov
      dsimp only [M, h, h'] at hmul ⊢
      have hleft : (Λ⁻¹).valᵀ * ((Λ.valᵀ * gravitySolution m hm G f z * Λ.val)) * (Λ⁻¹).val =
          gravitySolution m hm G f z := by
        calc (Λ⁻¹).valᵀ * (Λ.valᵀ * gravitySolution m hm G f z * Λ.val) * (Λ⁻¹).val
            = ((Λ⁻¹).valᵀ * Λ.valᵀ) * gravitySolution m hm G f z * (Λ.val * (Λ⁻¹).val) := by
              simp only [Matrix.mul_assoc]
          _ = gravitySolution m hm G f z := by
              rw [lorentz_inv_transpose_mul_transpose Λ, lorentz_mul_inv Λ,
                Matrix.one_mul, Matrix.mul_one]
      rw [hleft] at hmul
      exact hmul
    obtain ⟨C0, hC0⟩ := gravitySolution_spatial_decay m hm G f'
    let C1 : ℝ := max C0 0
    have hC1 : 0 ≤ C1 := le_max_right _ _
    let K : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, |M i j|
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hMle (i j : Fin 4) : |M i j| ≤ K := by
      have h1 : |M i j| ≤ ∑ j' : Fin 4, |M i j'| :=
        Finset.single_le_sum (fun j' _ => abs_nonneg (M i j')) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin 4, |M i j'|) ≤ K :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (M i' j'))
          (Finset.mem_univ i)
      exact h1.trans h2
    refine ⟨max (64 * K ^ 3 * C1) (256 * K ^ 4 * C1), fun y a b c d => ?_⟩
    have hsmooth' : Smooth Set.univ h' := (gravitySolution_smooth_and_symm m hm G f').1
    have hpoint : M *ᵥ poincareEdgeParam g s y + -(M *ᵥ g'.1) = stdEdgeParam 0 y := by
      rw [hedge y]
      unfold lorentzAction
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, lorentz_inv_mul Λ, Matrix.one_mulVec]
      abel
    have hcentry : ∀ z, h z a b =
        ∑ i : Fin 4, ∑ j : Fin 4,
          (M i a * M j b) * h' (M *ᵥ z + -(M *ᵥ g'.1)) i j := by
      intro z
      rw [hinv_cov z, mat_conj_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.transpose_apply]
      ring
    have hdiff_ij : ∀ i j z,
        DifferentiableAt ℝ (fun w => h' (M *ᵥ w + -(M *ᵥ g'.1)) i j) z := fun i j z =>
      (differentiableAt_of_smoothOn isOpen_univ (hsmooth' i j) (Set.mem_univ _)).comp z
        (M.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const _).differentiableAt
    have hpd1_eq : ∀ z, pd c (fun w => h w a b) z =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ α : Fin 4,
          (M i a * M j b * M α c) * pd α (fun w => h' w i j) (M *ᵥ z + -(M *ᵥ g'.1)) := by
      intro z
      rw [pd_congr isOpen_univ (fun w _ => hcentry w) (Set.mem_univ z) c,
        pd_sum Finset.univ fun i _ => DifferentiableAt.fun_sum fun j _ =>
          (hdiff_ij i j z).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_sum Finset.univ fun j _ => (hdiff_ij i j z).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pd_const_mul _ (hdiff_ij i j z) c,
        pd_comp_affine M (-(M *ᵥ g'.1)) z
          (differentiableAt_of_smoothOn isOpen_univ (hsmooth' i j) (Set.mem_univ _)) c,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    have hpd2_eq : pd c (pd d (fun w => h w a b)) (poincareEdgeParam g s y) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          (M i a * M j b * M α c * M β d) *
            pd α (pd β (fun w => h' w i j)) (stdEdgeParam 0 y) := by
      have hpd1_d : ∀ z, pd d (fun w => h w a b) z =
          ∑ i : Fin 4, ∑ j : Fin 4,
            (M i a * M j b) * pd d (fun w => h' (M *ᵥ w + -(M *ᵥ g'.1)) i j) z := by
        intro z
        rw [pd_congr isOpen_univ (fun w _ => hcentry w) (Set.mem_univ z) d,
          pd_sum Finset.univ fun i _ => DifferentiableAt.fun_sum fun j _ =>
            (hdiff_ij i j z).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pd_sum Finset.univ fun j _ => (hdiff_ij i j z).const_mul _]
        exact Finset.sum_congr rfl fun j _ => pd_const_mul _ (hdiff_ij i j z) d
      have hsmooth_comp (i j : Fin 4) :
          ContDiffOn ℝ ∞ (fun w => h' (M *ᵥ w + -(M *ᵥ g'.1)) i j) Set.univ :=
        (hsmooth' i j).comp
          (M.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const).contDiffOn
          (Set.mapsTo_univ _ _)
      have hdiff2 (i j : Fin 4) :
          DifferentiableAt ℝ (pd d (fun w => h' (M *ᵥ w + -(M *ᵥ g'.1)) i j))
            (poincareEdgeParam g s y) :=
        differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hsmooth_comp i j) d) (Set.mem_univ _)
      rw [pd_congr isOpen_univ (fun z _ => hpd1_d z) (Set.mem_univ _) c,
        pd_sum Finset.univ fun i _ => DifferentiableAt.fun_sum fun j _ => (hdiff2 i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_sum Finset.univ fun j _ => (hdiff2 i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pd_const_mul _ (hdiff2 i j) c,
        pd_pd_comp_affine M (-(M *ᵥ g'.1)) (poincareEdgeParam g s y) (hsmooth' i j) c d,
        hpoint, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    have hdec := hC0 (stdEdgeParam 0 y) (by simp [stdEdgeParam])
    rw [norm_stdEdgeParam_zero] at hdec
    constructor
    · rw [hpd1_eq, hpoint]
      calc |∑ i : Fin 4, ∑ j : Fin 4, ∑ α : Fin 4,
              (M i a * M j b * M α c) * pd α (fun w => h' w i j) (stdEdgeParam 0 y)|
          ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ α : Fin 4,
              |(M i a * M j b * M α c) * pd α (fun w => h' w i j) (stdEdgeParam 0 y)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, ∑ _α : Fin 4, K ^ 3 * (C1 / (1 + ‖y‖) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun α _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            have hbound1 : |pd α (fun w => h' w i j) (stdEdgeParam 0 y)| ≤ C1 / (1 + ‖y‖) ^ 2 :=
              (hdec i j α α).2.1.trans (div_le_div_of_nonneg_right (le_max_left C0 0) (by positivity))
            calc |M i a| * |M j b| * |M α c| * |pd α (fun w => h' w i j) (stdEdgeParam 0 y)|
                ≤ K * K * K * (C1 / (1 + ‖y‖) ^ 2) := by
                  gcongr
                  · exact hMle i a
                  · exact hMle j b
                  · exact hMle α c
              _ = K ^ 3 * (C1 / (1 + ‖y‖) ^ 2) := by ring
        _ = 64 * K ^ 3 * C1 / (1 + ‖y‖) ^ 2 := by simp; ring
        _ ≤ max (64 * K ^ 3 * C1) (256 * K ^ 4 * C1) / (1 + ‖y‖) ^ 2 :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [hpd2_eq]
      calc |∑ i : Fin 4, ∑ j : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              (M i a * M j b * M α c * M β d) *
                pd α (pd β (fun w => h' w i j)) (stdEdgeParam 0 y)|
          ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              |(M i a * M j b * M α c * M β d) *
                pd α (pd β (fun w => h' w i j)) (stdEdgeParam 0 y)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ =>
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, ∑ _α : Fin 4, ∑ _β : Fin 4,
              K ^ 4 * (C1 / (1 + ‖y‖) ^ 3) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul]
            have hbound2 : |pd α (pd β (fun w => h' w i j)) (stdEdgeParam 0 y)| ≤
                C1 / (1 + ‖y‖) ^ 3 :=
              (hdec i j α β).2.2.trans (div_le_div_of_nonneg_right (le_max_left C0 0) (by positivity))
            calc |M i a| * |M j b| * |M α c| * |M β d| *
                  |pd α (pd β (fun w => h' w i j)) (stdEdgeParam 0 y)|
                ≤ K * K * K * K * (C1 / (1 + ‖y‖) ^ 3) := by
                  gcongr
                  · exact hMle i a
                  · exact hMle j b
                  · exact hMle α c
                  · exact hMle β d
              _ = K ^ 4 * (C1 / (1 + ‖y‖) ^ 3) := by ring
        _ = 256 * K ^ 4 * C1 / (1 + ‖y‖) ^ 3 := by simp; ring
        _ ≤ max (64 * K ^ 3 * C1) (256 * K ^ 4 * C1) / (1 + ‖y‖) ^ 3 :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro g
    let f' := poincareActTestFn g⁻¹ f
    have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix (gravitySolution m hm G f) (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)) =
        fun z => 8 * Real.pi * G *
          (pd 0 (classicalWave m hm f') (stdEdgeParam z.1 z.2) +
            pd 1 (classicalWave m hm f') (stdEdgeParam z.1 z.2)) ^ 2 :=
      funext fun z => quad_linRicci_gravitySolution_null m hm G f g z.1 z.2
    rw [hfun]
    refine Integrable.const_mul ?_ (8 * Real.pi * G)
    have hH := lightConeProfile_integrable_and_memLp m hm f'
    have hF2 : MemLp (FourierTransform.fourierInv (lightConeProfile m hm f')) 2 volume :=
      memLp_fourierInv_of_integrable_memLp hH.1 hH.2
    have hsq : Integrable (fun k : Momentum =>
        ‖FourierTransform.fourierInv (lightConeProfile m hm f') k‖ ^ 2) volume :=
      hF2.integrable_norm_pow two_ne_zero
    have hsq_prod : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        ‖FourierTransform.fourierInv (lightConeProfile m hm f')
          (momentumSplitEquiv.symm z)‖ ^ 2) volume :=
      measurePreserving_momentumSplitEquiv.symm.integrable_comp_of_integrable hsq
    have hcont_F : Continuous (FourierTransform.fourierInv (lightConeProfile m hm f')) :=
      continuous_fourierInv_of_integrable hH.1
    have heq_f : (fun z : ℝ × (Fin 2 → ℝ) =>
        (pd 0 (classicalWave m hm f') (stdEdgeParam z.1 z.2) +
          pd 1 (classicalWave m hm f') (stdEdgeParam z.1 z.2)) ^ 2) =
        fun z => (canonicalWaveScale *
          (2 * (Real.pi * Complex.I *
            FourierTransform.fourierInv (lightConeProfile m hm f')
              (momentumSplitEquiv.symm z)).im)) ^ 2 := by
      ext z
      rw [pd_null_classicalWave_eq_fourierInv, momentumSplitEquiv_symm_apply]
    rw [heq_f]
    have hmeas_z : Measurable (fun z : ℝ × (Fin 2 → ℝ) =>
        (canonicalWaveScale *
          (2 * (Real.pi * Complex.I *
            FourierTransform.fourierInv (lightConeProfile m hm f')
              (momentumSplitEquiv.symm z)).im)) ^ 2) :=
      ((measurable_const.mul (measurable_const.mul
        (Complex.continuous_im.measurable.comp
          (measurable_const.mul (hcont_F.measurable.comp momentumSplitEquiv.symm.measurable))))).pow_const 2)
    refine (hsq_prod.const_mul ((canonicalWaveScale * 2 * Real.pi) ^ 2)).mono'
      hmeas_z.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have him_le : |(Real.pi * Complex.I *
        FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)).im| ≤
        Real.pi * ‖FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)‖ := by
      calc |(Real.pi * Complex.I *
              FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)).im|
          ≤ ‖(Real.pi : ℂ) * Complex.I *
              FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)‖ :=
            Complex.abs_im_le_norm _
        _ = Real.pi * ‖FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hcs_nonneg : 0 ≤ canonicalWaveScale := by
      unfold canonicalWaveScale; positivity
    have hbase : |canonicalWaveScale * (2 * (Real.pi * Complex.I *
        FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)).im)| ≤
        (canonicalWaveScale * 2 * Real.pi) *
          ‖FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hcs_nonneg, abs_of_pos two_pos]
      calc canonicalWaveScale * (2 * |(Real.pi * Complex.I *
              FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)).im|)
          ≤ canonicalWaveScale * (2 * (Real.pi *
              ‖FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)‖)) := by
            gcongr
        _ = (canonicalWaveScale * 2 * Real.pi) *
              ‖FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)‖ := by
            ring
    calc (canonicalWaveScale * (2 * (Real.pi * Complex.I *
            FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)).im)) ^ 2
        = |canonicalWaveScale * (2 * (Real.pi * Complex.I *
            FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)).im)| ^ 2 :=
          (sq_abs _).symm
      _ ≤ ((canonicalWaveScale * 2 * Real.pi) *
            ‖FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hbase 2
      _ = (canonicalWaveScale * 2 * Real.pi) ^ 2 *
            ‖FourierTransform.fourierInv (lightConeProfile m hm f') (momentumSplitEquiv.symm z)‖ ^ 2 :=
          mul_pow _ _ 2

theorem exists_admissible_linearized_einstein_solution (m : ℝ) (hm : 0 < m)
    (G : ℝ) (f : SchwartzSpace4) :
    ∃ h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      AdmissiblePerturbation h ∧
      (∀ x μ, lorenzDiv h μ x = 0) ∧
      (∀ x a b, linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) :=
  ⟨gravitySolution m hm G f,
    gravitySolution_admissible m hm G f,
    gravitySolution_harmonic_gauge m hm G f,
    gravitySolution_linearized_einstein m hm G f⟩

private def massShellDensityC (m : ℝ) (hm : 0 < m) (p : Momentum) : ℂ :=
  ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ)

private theorem integral_massShell_eq_volume (m : ℝ) (hm : 0 < m) (g : Momentum → ℂ) :
    (∫ p : Momentum, g p ∂(massShellMeasure m hm)) =
      ∫ p : Momentum, massShellDensityC m hm p * g p := by
  unfold massShellMeasure
  have hm_meas : Measurable (fun p : Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    Measurable.ennreal_ofReal (measurable_const.div
      (measurable_const.mul (onShellEnergy_contDiff m hm).continuous.measurable))
  rw [integral_withDensity_eq_integral_toReal_smul hm_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [massShellDensityC]
  rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le, Complex.real_smul]

private theorem fourierInv_zero_imp_eq_zero (g : Momentum → ℂ)
    (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (h0 : ∀ y : Momentum,
      ∫ p : Momentum,
        Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) * g p = 0) :
    ∀ p : Momentum, g p = 0 := by
  have hfinv : FourierTransform.fourierInv g = 0 := by
    funext y
    change FourierTransform.fourierInv g y = 0
    rw [Real.fourierInv_eq']
    simpa only [smul_eq_mul] using h0 y
  have hf : FourierTransform.fourier g = 0 := by
    funext y
    have h1 := Real.fourierInv_eq_fourier_neg g (-y)
    rw [neg_neg] at h1
    rw [← h1, hfinv]
    rfl
  have hf_int : Integrable (FourierTransform.fourier g) volume := by
    rw [hf]
    exact integrable_zero _ _ _
  have hinv := hg_cont.fourier_fourierInv_eq hg_int hf_int
  intro p
  have hp := congrFun hinv p
  rw [hfinv] at hp
  have hz : FourierTransform.fourier (0 : Momentum → ℂ) p = 0 := by
    rw [Real.fourier_eq]
    simp
  rw [hz] at hp
  exact hp.symm

private theorem linEinstein_zero (a b : Fin 4) (x : Fin 4 → ℝ) :
    linEinstein (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) a b x = 0 := by
  have hmc : ∀ e u v y, metricDerivComb (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) e u v y = 0 := by
    intro e u v y
    unfold metricDerivComb
    simp only [Matrix.zero_apply, pd_const, add_zero, sub_zero]
  have hlc : ∀ u v w, linChristoffel (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) u v w = fun _ => 0 := by
    intro u v w
    funext y
    unfold linChristoffel
    simp [hmc]
  have hlr : ∀ u v c d, linRiemann (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) u v c d x = 0 := by
    intro u v c d
    unfold linRiemann
    rw [hlc u d v, hlc u c v, pd_const, pd_const, sub_self]
  have hric : ∀ u v, linRicci (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) u v x = 0 := by
    intro u v
    unfold linRicci
    simp [hlr]
  unfold linEinstein linScalarCurvature
  simp [hric]

theorem gravitySolution_nonzero_of_onshell_nonzero (m : ℝ) (hm : 0 < m)
    (G : ℝ) (hG : 0 < G) (f : SchwartzSpace4) (hf : massShellRestrictionFn m hm f ≠ 0) :
    (∃ x, classicalWave m hm f x ≠ 0) ∧
    (∃ x, 0 < classicalWaveStressEnergy m hm f x 0 0) ∧
    (∃ x, 0 < linEinstein (gravitySolution m hm G f) 0 0 x) ∧
    (∃ x, gravitySolution m hm G f x ≠ 0) := by
  have hwave_ne : ∃ x, classicalWave m hm f x ≠ 0 := by
    by_contra hnone
    have hzero : ∀ x, classicalWave m hm f x = 0 := fun x => by
      by_contra hne
      exact hnone ⟨x, hne⟩
    let F : Momentum → ℂ := massShellRestrictionFn m hm f
    have hF_cont : Continuous F := massShellRestrictionFn_continuous m hm f
    have hF_int : Integrable F volume := (massShellRestrictionSchwartz m hm f).integrable
    have hF_conj_int : Integrable (fun p => (starRingEnd ℂ) (F p)) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hF_int
    have hF_neg_int : Integrable (fun p => F (-p)) volume := hF_int.comp_neg
    have hphase_eq : ∀ (y p : Momentum),
        ∑ μ : Fin 4, (Fin.cons (0 : ℝ) (WithLp.ofLp y) : Fin 4 → ℝ) μ * waveMomentum4 m hm p μ =
          2 * Real.pi * inner ℝ p y := by
      intro y p
      rw [Fin.sum_univ_four, momentum_inner_expand]
      change (0 : ℝ) * waveMomentum4 m hm p 0 + y 0 * (2 * Real.pi * p 0) +
        y 1 * (2 * Real.pi * p 1) + y 2 * (2 * Real.pi * p 2) = _
      ring
    have h1_eq : ∀ p : Momentum, (starRingEnd ℂ) (F p) = F (-p) := by
      let g₁ : Momentum → ℂ := fun p =>
        ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * ((starRingEnd ℂ) (F p) - F (-p))
      have hg₁_cont : Continuous g₁ := by
        refine (Complex.continuous_ofReal.comp
          (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
            fun p => ne_of_gt (mul_pos two_pos (onShellEnergy_pos m hm p)))).mul ?_
        exact (Complex.continuous_conj.comp hF_cont).sub (hF_cont.comp continuous_neg)
      have hg₁_int : Integrable g₁ volume := by
        refine (hF_conj_int.sub hF_neg_int).bdd_mul (c := 1 / (2 * m))
          (Complex.continuous_ofReal.comp
            (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
              fun p => ne_of_gt (mul_pos two_pos (onShellEnergy_pos m hm p)))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm p)]
        exact massShellDensity_le m hm p
      have hg₁_finv : ∀ y : Momentum,
          ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) * g₁ p = 0 := by
        intro y
        let x : Fin 4 → ℝ := Fin.cons 0 (WithLp.ofLp y)
        have hwx : classicalWave m hm f x = 0 := hzero x
        unfold classicalWave at hwx
        have hcs_ne : canonicalWaveScale ≠ 0 := by
          unfold canonicalWaveScale
          exact div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
        have him0 : (classicalWaveFourier m hm f x).im = 0 := by
          have h1 := (mul_eq_zero.mp hwx).resolve_left hcs_ne
          linarith
        have hI_eq : classicalWaveFourier m hm f x =
            ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
              (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * (starRingEnd ℂ) (F p)) := by
          rw [classicalWaveFourier_eq_oscInt, integral_massShell_eq_volume]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          dsimp only [x, F, massShellDensityC]
          rw [hphase_eq y p]; ring
        have hconj_I : (starRingEnd ℂ) (classicalWaveFourier m hm f x) =
            ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
              (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * F (-p)) := by
          rw [hI_eq, ← integral_conj, ← integral_neg_eq_self _ volume]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
            simp [onShellEnergy]
          simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
            RingHomCompTriple.comp_apply, RingHom.id_apply, hω, inner_neg_left]
          congr 2
          push_cast
          ring
        have hsub0 : classicalWaveFourier m hm f x -
            (starRingEnd ℂ) (classicalWaveFourier m hm f x) = 0 := by
          apply Complex.ext
          · simp
          · simp [him0]
        have hintA : Integrable (fun p : Momentum =>
            Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
              (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * (starRingEnd ℂ) (F p))) volume := by
          have h1 : Integrable (fun p : Momentum =>
              ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * (starRingEnd ℂ) (F p)) volume :=
            hF_conj_int.bdd_mul
              (Complex.continuous_ofReal.comp
                (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
                  fun p => ne_of_gt (mul_pos two_pos (onShellEnergy_pos m hm p)))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun p => by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm p)]
                exact massShellDensity_le m hm p)
          refine h1.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
          · exact (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                (continuous_const.mul (continuous_id.inner continuous_const))).mul
                continuous_const)).aestronglyMeasurable
          · rw [Complex.norm_exp_ofReal_mul_I]
        have hintB : Integrable (fun p : Momentum =>
            Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
              (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * F (-p))) volume := by
          have h1 : Integrable (fun p : Momentum =>
              ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * F (-p)) volume :=
            hF_neg_int.bdd_mul
              (Complex.continuous_ofReal.comp
                (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
                  fun p => ne_of_gt (mul_pos two_pos (onShellEnergy_pos m hm p)))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun p => by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm p)]
                exact massShellDensity_le m hm p)
          refine h1.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
          · exact (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                (continuous_const.mul (continuous_id.inner continuous_const))).mul
                continuous_const)).aestronglyMeasurable
          · rw [Complex.norm_exp_ofReal_mul_I]
        rw [hconj_I, hI_eq, ← integral_sub hintA hintB] at hsub0
        rw [← hsub0]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [g₁]; ring
      have hg₁_0 := fourierInv_zero_imp_eq_zero g₁ hg₁_cont hg₁_int hg₁_finv
      intro p
      have hp := hg₁_0 p
      dsimp only [g₁] at hp
      have hd_ne : ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (massShellDensity_pos m hm p).ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hd_ne)
    have h2_eq : ∀ p : Momentum, (starRingEnd ℂ) (F p) + F (-p) = 0 := by
      let g₂ : Momentum → ℂ := fun p => (Real.pi : ℂ) * ((starRingEnd ℂ) (F p) + F (-p))
      have hg₂_cont : Continuous g₂ :=
        continuous_const.mul ((Complex.continuous_conj.comp hF_cont).add (hF_cont.comp continuous_neg))
      have hg₂_int : Integrable g₂ volume := (hF_conj_int.add hF_neg_int).const_mul _
      have hg₂_finv : ∀ y : Momentum,
          ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) * g₂ p = 0 := by
        intro y
        let x : Fin 4 → ℝ := Fin.cons 0 (WithLp.ofLp y)
        have hpd0 : pd 0 (classicalWave m hm f) x = 0 := by
          have hf0 : classicalWave m hm f = fun _ => 0 := funext hzero
          rw [hf0, pd_const]
        rw [pd_classicalWave_eq] at hpd0
        have hcs_ne : canonicalWaveScale ≠ 0 := by
          unfold canonicalWaveScale
          exact div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
        have hre0 : (∫ p : Momentum,
            (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * (waveMomentum4 m hm p 0 : ℂ) *
              Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
            ∂(massShellMeasure m hm)).re = 0 := by
          have h1 := (mul_eq_zero.mp hpd0).resolve_left hcs_ne
          linarith
        have hI_eq : (∫ p : Momentum,
            (starRingEnd ℂ) (massShellRestrictionFn m hm f p) * (waveMomentum4 m hm p 0 : ℂ) *
              Complex.exp ((∑ μ : Fin 4, x μ * waveMomentum4 m hm p μ : ℝ) * Complex.I)
            ∂(massShellMeasure m hm)) =
            ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
              ((Real.pi : ℂ) * (starRingEnd ℂ) (F p)) := by
          rw [integral_massShell_eq_volume]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          dsimp only [x, F, massShellDensityC]
          rw [hphase_eq y p, waveMomentum4_zero]
          have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
          push_cast
          field_simp [hω]
        rw [hI_eq] at hre0
        let I₂ : ℂ := ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
          ((Real.pi : ℂ) * (starRingEnd ℂ) (F p))
        have hconj_I : (starRingEnd ℂ) I₂ =
            ∫ p : Momentum, Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
              ((Real.pi : ℂ) * F (-p)) := by
          dsimp only [I₂]
          rw [← integral_conj, ← integral_neg_eq_self _ volume]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
            RingHomCompTriple.comp_apply, RingHom.id_apply, inner_neg_left]
          congr 2
          push_cast
          ring
        have hadd0 : I₂ + (starRingEnd ℂ) I₂ = 0 := by
          apply Complex.ext
          · rw [Complex.add_re, Complex.conj_re, Complex.zero_re]
            dsimp only [I₂]
            rw [hre0]
            ring
          · simp
        have hintA : Integrable (fun p : Momentum =>
            Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
              ((Real.pi : ℂ) * (starRingEnd ℂ) (F p))) volume := by
          refine (hF_conj_int.const_mul (Real.pi : ℂ)).bdd_mul (c := 1) ?_
            (Filter.Eventually.of_forall fun p => by rw [Complex.norm_exp_ofReal_mul_I])
          exact (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul
              continuous_const)).aestronglyMeasurable
        have hintB : Integrable (fun p : Momentum =>
            Complex.exp ((2 * Real.pi * inner ℝ p y : ℝ) * Complex.I) *
              ((Real.pi : ℂ) * F (-p))) volume := by
          refine (hF_neg_int.const_mul (Real.pi : ℂ)).bdd_mul (c := 1) ?_
            (Filter.Eventually.of_forall fun p => by rw [Complex.norm_exp_ofReal_mul_I])
          exact (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul
              continuous_const)).aestronglyMeasurable
        rw [hconj_I] at hadd0
        dsimp only [I₂] at hadd0
        rw [← integral_add hintA hintB] at hadd0
        rw [← hadd0]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [g₂]; ring
      have hg₂_0 := fourierInv_zero_imp_eq_zero g₂ hg₂_cont hg₂_int hg₂_finv
      intro p
      have hp := hg₂_0 p
      dsimp only [g₂] at hp
      exact (mul_eq_zero.mp hp).resolve_left (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    apply hf
    funext p
    have h1 := h1_eq (-p)
    have h2 := h2_eq (-p)
    rw [neg_neg] at h1 h2
    have h2F : (2 : ℂ) * F p = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp h2F).resolve_left two_ne_zero
  obtain ⟨x, hx⟩ := hwave_ne
  have hT00 : 0 < classicalWaveStressEnergy m hm f x 0 0 := by
    unfold classicalWaveStressEnergy scalarStressEnergy scalarKinetic classicalMassPotential
    rw [minkowskiMat_inv_four]
    simp only [Matrix.of_apply, Fin.sum_univ_four, minkowskiMat, minkowskiDiag]
    norm_num
    have hphi2 : 0 < (2 * Real.pi * m) ^ 2 * classicalWave m hm f x ^ 2 := by
      exact mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_ne_zero hx)
    nlinarith [sq_nonneg (pd 0 (classicalWave m hm f) x),
      sq_nonneg (pd 1 (classicalWave m hm f) x),
      sq_nonneg (pd 2 (classicalWave m hm f) x),
      sq_nonneg (pd 3 (classicalWave m hm f) x)]
  have hG00 : 0 < linEinstein (gravitySolution m hm G f) 0 0 x := by
    rw [gravitySolution_linearized_einstein]
    have h8piG : 0 < 8 * Real.pi * G := by positivity
    exact mul_pos h8piG hT00
  have hh_ne : ∃ y, gravitySolution m hm G f y ≠ 0 := by
    by_contra hnone
    have hall0 : gravitySolution m hm G f = fun _ => 0 := funext fun y => by
      by_contra hne
      exact hnone ⟨y, hne⟩
    rw [hall0, linEinstein_zero] at hG00
    exact lt_irrefl 0 hG00
  exact ⟨⟨x, hx⟩, ⟨x, hT00⟩, ⟨x, hG00⟩, hh_ne⟩

theorem exists_nonzero_wave_admissible_einstein_solution (m : ℝ) (hm : 0 < m)
    (G : ℝ) (hG : 0 < G) :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x, classicalWave m hm f x ≠ 0) ∧
      (∃ x, 0 < classicalWaveStressEnergy m hm f x 0 0) ∧
      AdmissiblePerturbation h ∧
      (∀ x μ, lorenzDiv h μ x = 0) ∧
      (∀ x a b, linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) ∧
      (∃ x, 0 < linEinstein h 0 0 x) ∧
      (∃ x, h x ≠ 0) := by
  obtain ⟨f, hf_lp⟩ := massShellRestriction_nonzero m hm
  have hf_ne : f ≠ 0 := fun h0 => hf_lp (by rw [h0, massShellRestriction_zero])
  have hf_fn : massShellRestrictionFn m hm f ≠ 0 := by
    intro h0
    apply hf_lp
    have hmem := massShellRestrictionFn_memLp m hm f
    change hmem.toLp (massShellRestrictionFn m hm f) = 0
    apply MeasureTheory.Lp.ext
    exact (MeasureTheory.MemLp.coeFn_toLp hmem).trans
      ((Filter.EventuallyEq.of_eq h0).trans
        (MeasureTheory.Lp.coeFn_zero ℂ 2 (massShellMeasure m hm)).symm)
  obtain ⟨hw, hT, hG0, hh⟩ := gravitySolution_nonzero_of_onshell_nonzero m hm G hG f hf_fn
  exact ⟨f, gravitySolution m hm G f, hf_ne, hw, hT,
    gravitySolution_admissible m hm G f,
    gravitySolution_harmonic_gauge m hm G f,
    gravitySolution_linearized_einstein m hm G f,
    hG0, hh⟩

private theorem classicalWaveStressEnergy_zero (m : ℝ) (hm : 0 < m) (x : Fin 4 → ℝ)
    (a b : Fin 4) :
    classicalWaveStressEnergy m hm 0 x a b = 0 := by
  rw [classicalWaveStressEnergy_eq_momentum_double_integral, massShellRestrictionFn_zero]
  simp

private theorem gwCenter_norm : ‖gwCenter‖ = 2 := by
  have hsq : ‖gwCenter‖ ^ 2 = 2 ^ 2 := by
    rw [momentum_norm_sq_expand]
    simp [gwCenter]
  nlinarith [norm_nonneg gwCenter]

private theorem norm_ge_one_of_mem_closedBall_gwCenter {k : Momentum}
    (hk : k ∈ Metric.closedBall gwCenter 1) : 1 ≤ ‖k‖ := by
  have hd : ‖k - gwCenter‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hk
  have htri : ‖gwCenter‖ ≤ ‖k‖ + ‖k - gwCenter‖ := by
    calc ‖gwCenter‖ = ‖k - (k - gwCenter)‖ := by abel_nf
      _ ≤ ‖k‖ + ‖k - gwCenter‖ := norm_sub_le _ _
  rw [gwCenter_norm] at htri
  linarith

private theorem coord0_ge_one_of_mem_closedBall_gwCenter {k : Momentum}
    (hk : k ∈ Metric.closedBall gwCenter 1) : 1 ≤ k 0 := by
  have hd : ‖k - gwCenter‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hk
  have h0 : |k 0 - gwCenter 0| ≤ ‖k - gwCenter‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (k - gwCenter) 0
  have hgc : gwCenter 0 = 2 := by simp [gwCenter]
  rw [hgc] at h0
  linarith [(abs_le.mp (h0.trans hd)).1]

private theorem gwMomentum4_continuous : Continuous gwMomentum4 := by
  refine continuous_pi fun μ => ?_
  fin_cases μ
  · exact continuous_const.mul continuous_norm
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)

private theorem gwPolarization_continuous (a b : Fin 4) :
    Continuous (fun k : Momentum => gwPolarization k a b) := by
  have hc : ∀ i : Fin 3, Continuous (fun k : Momentum => k i) := fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hu : ∀ μ : Fin 4, Continuous (fun k : Momentum => gwVecU k μ) := fun μ => by
    fin_cases μ
    · exact continuous_const
    · exact hc 1
    · exact (hc 0).neg
    · exact continuous_const
  have hv : ∀ μ : Fin 4, Continuous (fun k : Momentum => gwVecV k μ) := fun μ => by
    fin_cases μ
    · exact continuous_const
    · exact (hc 0).mul (hc 2)
    · exact (hc 1).mul (hc 2)
    · exact (((hc 0).pow 2).add ((hc 1).pow 2)).neg
  unfold gwPolarization
  simp only [Matrix.of_apply]
  exact ((hu a).mul (hv b)).add ((hv a).mul (hu b))

private theorem gwPolarization_contDiff (a b : Fin 4) :
    ContDiff ℝ ∞ (fun k : Momentum => gwPolarization k a b) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun k : Momentum => k i) := fun i =>
    (EuclideanSpace.proj i : Momentum →L[ℝ] ℝ).contDiff
  have hu : ∀ μ : Fin 4, ContDiff ℝ ∞ (fun k : Momentum => gwVecU k μ) := fun μ => by
    fin_cases μ
    · exact contDiff_const
    · exact hc 1
    · exact (hc 0).neg
    · exact contDiff_const
  have hv : ∀ μ : Fin 4, ContDiff ℝ ∞ (fun k : Momentum => gwVecV k μ) := fun μ => by
    fin_cases μ
    · exact contDiff_const
    · exact (hc 0).mul (hc 2)
    · exact (hc 1).mul (hc 2)
    · exact (((hc 0).pow 2).add ((hc 1).pow 2)).neg
  unfold gwPolarization
  simp only [Matrix.of_apply]
  exact ((hu a).mul (hv b)).add ((hv a).mul (hu b))

private theorem gwPolarization_symm (k : Momentum) (a b : Fin 4) :
    gwPolarization k b a = gwPolarization k a b := by
  unfold gwPolarization
  simp only [Matrix.of_apply]
  ring

private theorem gwPolarization_zero_left (k : Momentum) (μ : Fin 4) :
    gwPolarization k 0 μ = 0 := by
  simp [gwPolarization, gwVecU, gwVecV]

private theorem gwPolarization_traceless (k : Momentum) :
    ∑ a : Fin 4, minkowskiMat (d := 4) a a * gwPolarization k a a = 0 := by
  simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
    gwPolarization, gwVecU, gwVecV]
  norm_num
  ring

private theorem gwPolarization_transverse (k : Momentum) (b : Fin 4) :
    ∑ a : Fin 4, minkowskiMat (d := 4) a a * gwMomentum4 k a * gwPolarization k a b = 0 := by
  fin_cases b
  · simp [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, gwMomentum4, gwPolarization,
      gwVecU, gwVecV]
  · simp [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, gwMomentum4, gwPolarization,
      gwVecU, gwVecV]
    ring
  · simp [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, gwMomentum4, gwPolarization,
      gwVecU, gwVecV]
    ring
  · simp [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, gwMomentum4, gwPolarization,
      gwVecU, gwVecV]
    ring

private theorem gwMomentum4_null (k : Momentum) :
    ∑ a : Fin 4, minkowskiMat (d := 4) a a * (gwMomentum4 k a) ^ 2 = 0 := by
  have hsq := momentum_norm_sq_expand k
  simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, gwMomentum4]
  norm_num
  linear_combination -((2 * Real.pi) ^ 2) * hsq

private theorem localizedVacuumGW_moment_integrable (a b : Fin 4) (n : ℕ) :
    Integrable (fun k : Momentum =>
      ‖gwMomentum4 k‖ ^ n * ‖((gwBump k * gwPolarization k a b : ℝ) : ℂ)‖) volume := by
  have hcont : Continuous (fun k : Momentum =>
      ‖gwMomentum4 k‖ ^ n * ‖((gwBump k * gwPolarization k a b : ℝ) : ℂ)‖) :=
    ((gwMomentum4_continuous.norm).pow n).mul
      ((Complex.continuous_ofReal.comp (gwBump.continuous.mul (gwPolarization_continuous a b))).norm)
  have hcs : HasCompactSupport (fun k : Momentum =>
      ‖gwMomentum4 k‖ ^ n * ‖((gwBump k * gwPolarization k a b : ℝ) : ℂ)‖) :=
    HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport fun k hk =>
      subset_closure fun h0 => hk (by simp [h0])
  exact hcont.integrable_of_hasCompactSupport hcs

private theorem localizedVacuumGW_apply_eq_oscInt (a b : Fin 4) (x : Fin 4 → ℝ) :
    localizedVacuumGW x a b =
      (∫ k : Momentum,
        ((gwBump k * gwPolarization k a b : ℝ) : ℂ) *
          Complex.exp ((∑ μ : Fin 4, x μ * gwMomentum4 k μ : ℝ) * Complex.I)).re := by
  have hA0 : Integrable (fun k : Momentum => ‖((gwBump k * gwPolarization k a b : ℝ) : ℂ)‖) volume := by
    simpa only [pow_zero, one_mul] using localizedVacuumGW_moment_integrable a b 0
  have hint := oscInt_integrable gwMomentum4
    (fun k => ((gwBump k * gwPolarization k a b : ℝ) : ℂ))
    gwMomentum4_continuous.aestronglyMeasurable
    (Complex.continuous_ofReal.comp (gwBump.continuous.mul (gwPolarization_continuous a b))).aestronglyMeasurable
    hA0 x
  unfold localizedVacuumGW
  simp only [Matrix.of_apply]
  symm
  change Complex.reCLM (∫ k : Momentum, _) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change (((gwBump k * gwPolarization k a b : ℝ) : ℂ) *
    Complex.exp ((∑ μ : Fin 4, x μ * gwMomentum4 k μ : ℝ) * Complex.I)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

private theorem localizedVacuumGW_smooth_and_symm :
    Smooth Set.univ localizedVacuumGW ∧
      ∀ x, (localizedVacuumGW x)ᵀ = localizedVacuumGW x := by
  constructor
  · intro a b
    have hfun : (fun x => localizedVacuumGW x a b) =
        fun x => (∫ k : Momentum,
          ((gwBump k * gwPolarization k a b : ℝ) : ℂ) *
            Complex.exp ((∑ μ : Fin 4, x μ * gwMomentum4 k μ : ℝ) * Complex.I)).re :=
      funext (localizedVacuumGW_apply_eq_oscInt a b)
    rw [hfun]
    exact (Complex.reCLM.contDiff.comp (contDiff_oscInt gwMomentum4
      (fun k => ((gwBump k * gwPolarization k a b : ℝ) : ℂ))
      gwMomentum4_continuous.aestronglyMeasurable
      (Complex.continuous_ofReal.comp (gwBump.continuous.mul (gwPolarization_continuous a b))).aestronglyMeasurable
      (localizedVacuumGW_moment_integrable a b))).contDiffOn
  · intro x
    ext a b
    unfold localizedVacuumGW
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    rw [gwPolarization_symm]

private theorem pd_localizedVacuumGW (c a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun y => localizedVacuumGW y a b) x =
      (∫ k : Momentum,
        ((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4, x μ * gwMomentum4 k μ : ℝ) * Complex.I)).re := by
  have hfun : (fun y => localizedVacuumGW y a b) =
      fun y => (∫ k : Momentum,
        ((gwBump k * gwPolarization k a b : ℝ) : ℂ) *
          Complex.exp ((∑ μ : Fin 4, y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re :=
    funext (localizedVacuumGW_apply_eq_oscInt a b)
  rw [hfun]
  exact pd_oscInt_re gwMomentum4 (fun k => ((gwBump k * gwPolarization k a b : ℝ) : ℂ))
    gwMomentum4_continuous.aestronglyMeasurable
    (Complex.continuous_ofReal.comp (gwBump.continuous.mul (gwPolarization_continuous a b))).aestronglyMeasurable
    (by simpa only [pow_zero, one_mul] using localizedVacuumGW_moment_integrable a b 0)
    (by simpa only [pow_one] using localizedVacuumGW_moment_integrable a b 1) c x

private theorem pd2_localizedVacuumGW (c d a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (pd d (fun y => localizedVacuumGW y a b)) x =
      (∫ k : Momentum,
        ((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k d : ℂ) * Complex.I) *
          ((gwMomentum4 k c : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4, x μ * gwMomentum4 k μ : ℝ) * Complex.I)).re := by
  let B : Momentum → ℂ := fun k =>
    ((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k d : ℂ) * Complex.I)
  have hB_cont : Continuous B :=
    (Complex.continuous_ofReal.comp (gwBump.continuous.mul (gwPolarization_continuous a b))).mul
      ((Complex.continuous_ofReal.comp
        ((continuous_apply (A := fun _ : Fin 4 => ℝ) d).comp gwMomentum4_continuous)).mul continuous_const)
  have hB_cs : HasCompactSupport B :=
    HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport fun k hk =>
      subset_closure fun h0 => hk (by simp [B, h0])
  have hB0 : Integrable (fun k => ‖B k‖) volume := hB_cont.norm.integrable_of_hasCompactSupport hB_cs.norm
  have hB1 : Integrable (fun k => ‖gwMomentum4 k‖ * ‖B k‖) volume :=
    (gwMomentum4_continuous.norm.mul hB_cont.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hB_cs.norm)
  have hfun : pd d (fun y => localizedVacuumGW y a b) =
      fun y => (∫ k : Momentum,
        B k * Complex.exp ((∑ μ : Fin 4, y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re :=
    funext (pd_localizedVacuumGW d a b)
  rw [hfun]
  exact pd_oscInt_re gwMomentum4 B gwMomentum4_continuous.aestronglyMeasurable
    hB_cont.aestronglyMeasurable hB0 hB1 c x

private theorem localizedVacuumGW_harmonic_and_einstein (x : Fin 4 → ℝ) :
    (∀ μ, lorenzDiv localizedVacuumGW μ x = 0) ∧
    (∀ a b, linRicci localizedVacuumGW a b x = 0) ∧
    (∀ a b, linEinstein localizedVacuumGW a b x = 0) := by
  have htr : ∀ y, metricTraceFlat localizedVacuumGW y = 0 := fun y => by
    rw [metricTraceFlat_eq_diag]
    have hint : ∀ a : Fin 4, Integrable (fun k : Momentum =>
        minkowskiMat (d := 4) a a *
          (gwBump k * Real.cos (∑ μ : Fin 4, y μ * gwMomentum4 k μ) * gwPolarization k a a)) volume := by
      intro a
      have hc : Continuous (fun k : Momentum =>
          minkowskiMat (d := 4) a a *
            (gwBump k * Real.cos (∑ μ : Fin 4, y μ * gwMomentum4 k μ) * gwPolarization k a a)) :=
        continuous_const.mul ((gwBump.continuous.mul (Real.continuous_cos.comp
          (continuous_finsetSum _ fun μ _ => continuous_const.mul
            ((continuous_apply (A := fun _ : Fin 4 => ℝ) μ).comp gwMomentum4_continuous)))).mul
          (gwPolarization_continuous a a))
      have hcs : HasCompactSupport (fun k : Momentum =>
          minkowskiMat (d := 4) a a *
            (gwBump k * Real.cos (∑ μ : Fin 4, y μ * gwMomentum4 k μ) * gwPolarization k a a)) :=
        HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport fun k hk =>
          subset_closure fun h0 => hk (by simp [h0])
      exact hc.integrable_of_hasCompactSupport hcs
    unfold localizedVacuumGW
    simp only [Matrix.of_apply]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun a _ => hint a]
    have hz : (fun k : Momentum => ∑ a : Fin 4,
        minkowskiMat (d := 4) a a *
          (gwBump k * Real.cos (∑ μ : Fin 4, y μ * gwMomentum4 k μ) * gwPolarization k a a)) =
        fun _ => 0 := by
      funext k
      have hfac : (∑ a : Fin 4, minkowskiMat (d := 4) a a *
            (gwBump k * Real.cos (∑ μ : Fin 4, y μ * gwMomentum4 k μ) * gwPolarization k a a)) =
          (gwBump k * Real.cos (∑ μ : Fin 4, y μ * gwMomentum4 k μ)) *
            ∑ a : Fin 4, minkowskiMat (d := 4) a a * gwPolarization k a a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac, gwPolarization_traceless, mul_zero]
    rw [hz, integral_zero]
  have hrev : ∀ y, traceReversed localizedVacuumGW y = localizedVacuumGW y := fun y => by
    simp [traceReversed, htr y]
  have hharm : ∀ y μ, lorenzDiv localizedVacuumGW μ y = 0 := by
    intro y μ
    rw [lorenzDiv_eq_diag]
    simp only [hrev]
    simp_rw [pd_localizedVacuumGW]
    have hint : ∀ a : Fin 4, Integrable (fun k : Momentum =>
        (minkowskiMat (d := 4) a a : ℂ) *
          (((gwBump k * gwPolarization k a μ : ℝ) : ℂ) * ((gwMomentum4 k a : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4, y ν * gwMomentum4 k ν : ℝ) * Complex.I))) volume := by
      intro a
      have hc : Continuous (fun k : Momentum =>
          (minkowskiMat (d := 4) a a : ℂ) *
            (((gwBump k * gwPolarization k a μ : ℝ) : ℂ) * ((gwMomentum4 k a : ℂ) * Complex.I) *
              Complex.exp ((∑ ν : Fin 4, y ν * gwMomentum4 k ν : ℝ) * Complex.I))) :=
        continuous_const.mul (((Complex.continuous_ofReal.comp
          (gwBump.continuous.mul (gwPolarization_continuous a μ))).mul
          ((Complex.continuous_ofReal.comp
            ((continuous_apply (A := fun _ : Fin 4 => ℝ) a).comp gwMomentum4_continuous)).mul
            continuous_const)).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_finsetSum _ fun ν _ => continuous_const.mul
              ((continuous_apply (A := fun _ : Fin 4 => ℝ) ν).comp gwMomentum4_continuous))).mul
            continuous_const)))
      have hcs : HasCompactSupport (fun k : Momentum =>
          (minkowskiMat (d := 4) a a : ℂ) *
            (((gwBump k * gwPolarization k a μ : ℝ) : ℂ) * ((gwMomentum4 k a : ℂ) * Complex.I) *
              Complex.exp ((∑ ν : Fin 4, y ν * gwMomentum4 k ν : ℝ) * Complex.I))) :=
        HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport fun k hk =>
          subset_closure fun h0 => hk (by simp [h0])
      exact hc.integrable_of_hasCompactSupport hcs
    have hpull : ∑ a : Fin 4, minkowskiMat (d := 4) a a *
        (∫ k : Momentum,
          ((gwBump k * gwPolarization k a μ : ℝ) : ℂ) * ((gwMomentum4 k a : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4, y ν * gwMomentum4 k ν : ℝ) * Complex.I)).re =
        (∫ k : Momentum, ∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
          (((gwBump k * gwPolarization k a μ : ℝ) : ℂ) * ((gwMomentum4 k a : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4, y ν * gwMomentum4 k ν : ℝ) * Complex.I))).re := by
      rw [integral_finsetSum Finset.univ fun a _ => hint a, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpull]
    have hz : (fun k : Momentum => ∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
        (((gwBump k * gwPolarization k a μ : ℝ) : ℂ) * ((gwMomentum4 k a : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4, y ν * gwMomentum4 k ν : ℝ) * Complex.I))) = fun _ => 0 := by
      funext k
      have hfac : (∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
          (((gwBump k * gwPolarization k a μ : ℝ) : ℂ) * ((gwMomentum4 k a : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4, y ν * gwMomentum4 k ν : ℝ) * Complex.I))) =
          ((gwBump k : ℂ) * Complex.I *
            Complex.exp ((∑ ν : Fin 4, y ν * gwMomentum4 k ν : ℝ) * Complex.I)) *
          ((∑ a : Fin 4, minkowskiMat (d := 4) a a * gwMomentum4 k a * gwPolarization k a μ : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac, gwPolarization_transverse, Complex.ofReal_zero, mul_zero]
    rw [hz, integral_zero, Complex.zero_re]
  have hbox : ∀ a b, flatDalembertian (fun y => localizedVacuumGW y a b) x = 0 := by
    intro a b
    unfold flatDalembertian
    simp_rw [pd2_localizedVacuumGW]
    have hint : ∀ c : Fin 4, Integrable (fun k : Momentum =>
        (minkowskiMat (d := 4) c c : ℂ) *
          (((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I) *
            ((gwMomentum4 k c : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I))) volume := by
      intro c
      have hc : Continuous (fun k : Momentum =>
          (minkowskiMat (d := 4) c c : ℂ) *
            (((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I) *
              ((gwMomentum4 k c : ℂ) * Complex.I) *
              Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I))) :=
        continuous_const.mul ((((Complex.continuous_ofReal.comp
          (gwBump.continuous.mul (gwPolarization_continuous a b))).mul
          ((Complex.continuous_ofReal.comp
            ((continuous_apply (A := fun _ : Fin 4 => ℝ) c).comp gwMomentum4_continuous)).mul
            continuous_const)).mul
          ((Complex.continuous_ofReal.comp
            ((continuous_apply (A := fun _ : Fin 4 => ℝ) c).comp gwMomentum4_continuous)).mul
            continuous_const)).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_finsetSum _ fun ν _ => continuous_const.mul
              ((continuous_apply (A := fun _ : Fin 4 => ℝ) ν).comp gwMomentum4_continuous))).mul
            continuous_const)))
      have hcs : HasCompactSupport (fun k : Momentum =>
          (minkowskiMat (d := 4) c c : ℂ) *
            (((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I) *
              ((gwMomentum4 k c : ℂ) * Complex.I) *
              Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I))) :=
        HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport fun k hk =>
          subset_closure fun h0 => hk (by simp [h0])
      exact hc.integrable_of_hasCompactSupport hcs
    have hpull : ∑ c : Fin 4, minkowskiMat (d := 4) c c *
        (∫ k : Momentum,
          ((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I) *
            ((gwMomentum4 k c : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I)).re =
        (∫ k : Momentum, ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
          (((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I) *
            ((gwMomentum4 k c : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I))).re := by
      rw [integral_finsetSum Finset.univ fun c _ => hint c, Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpull]
    have hz : (fun k : Momentum => ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
        (((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I) *
          ((gwMomentum4 k c : ℂ) * Complex.I) *
          Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I))) = fun _ => 0 := by
      funext k
      have hfac : (∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) *
          (((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I) *
            ((gwMomentum4 k c : ℂ) * Complex.I) *
            Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I))) =
          (-(((gwBump k * gwPolarization k a b : ℝ) : ℂ) *
            Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I))) *
          ((∑ c : Fin 4, minkowskiMat (d := 4) c c * (gwMomentum4 k c) ^ 2 : ℝ) : ℂ) := by
        set E := Complex.exp ((∑ ν : Fin 4, x ν * gwMomentum4 k ν : ℝ) * Complex.I)
        set A := ((gwBump k * gwPolarization k a b : ℝ) : ℂ)
        have hsum_cast : ((∑ c : Fin 4, minkowskiMat (d := 4) c c * (gwMomentum4 k c) ^ 2 : ℝ) : ℂ) =
            ∑ c : Fin 4, (minkowskiMat (d := 4) c c : ℂ) * (gwMomentum4 k c : ℂ) ^ 2 := by
          push_cast; rfl
        rw [hsum_cast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        linear_combination
          (minkowskiMat (d := 4) c c : ℂ) * A * (gwMomentum4 k c : ℂ) ^ 2 * E * Complex.I_sq
      rw [hfac, gwMomentum4_null, Complex.ofReal_zero, mul_zero]
    rw [hz, integral_zero, Complex.zero_re]
  obtain ⟨hsm, hsym⟩ := localizedVacuumGW_smooth_and_symm
  have hpd_harm : ∀ c μ : Fin 4, pd c (lorenzDiv localizedVacuumGW μ) x = 0 := fun c μ => by
    rw [pd_congr isOpen_univ (fun y _ => hharm y μ) (mem_univ x) c, pd_const]
  refine ⟨hharm x, fun a b => ?_, fun a b => ?_⟩
  · rw [linRicci_eq_dalembertian_add_lorenz isOpen_univ hsm (fun y _ => hsym y) (mem_univ x) a b,
      hbox a b, hpd_harm, hpd_harm]
    ring
  · rw [linEinstein_eq_dalembertian_add_lorenz isOpen_univ hsm (fun y _ => hsym y) (mem_univ x) a b]
    have hrev_f : (fun y => traceReversed localizedVacuumGW y a b) = fun y => localizedVacuumGW y a b :=
      funext fun y => by rw [hrev y]
    rw [hrev_f, hbox a b]
    simp [hpd_harm]

private theorem localizedVacuumGW_riemann_2030_ne_zero :
    linRiemann localizedVacuumGW 2 0 3 0 0 ≠ 0 := by
  obtain ⟨hsm, hsym⟩ := localizedVacuumGW_smooth_and_symm
  have hsp : ∀ y ∈ (Set.univ : Set (Fin 4 → ℝ)), ∀ μ : Fin 4, localizedVacuumGW y 0 μ = 0 := by
    intro y _ μ
    unfold localizedVacuumGW
    simp [gwPolarization_zero_left]
  have hd1 := hasDerivAt_riemann_perturbed isOpen_univ hsm (fun y _ => hsym y) (mem_univ 0) 2 0 3 0
  have hd2 := (hasDerivAt_tt_tidal_riemann isOpen_univ hsm (fun y _ => hsym y) hsp
    (mem_univ 0) (i := 2) (j := 3) (by decide)).1
  have heq : linRiemann localizedVacuumGW 2 0 3 0 0 =
      -(1 / 2) * pd 0 (pd 0 (fun y => localizedVacuumGW y 2 3)) 0 := hd1.unique hd2
  rw [heq, pd2_localizedVacuumGW]
  have hint_pos : 0 < ∫ k : Momentum,
      gwBump k * (2 * Real.pi * ‖k‖) ^ 2 * (k 0 * (k 0 ^ 2 + k 1 ^ 2)) := by
    have hcont : Continuous (fun k : Momentum =>
        gwBump k * (2 * Real.pi * ‖k‖) ^ 2 * (k 0 * (k 0 ^ 2 + k 1 ^ 2))) :=
      (gwBump.continuous.mul ((continuous_const.mul continuous_norm).pow 2)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).pow 2).add
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2)))
    have hcs : HasCompactSupport (fun k : Momentum =>
        gwBump k * (2 * Real.pi * ‖k‖) ^ 2 * (k 0 * (k 0 ^ 2 + k 1 ^ 2))) :=
      (gwBump.hasCompactSupport.mul_right).mul_right
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := gwCenter) hcs ?_ ?_
    · intro k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · have hk0 : 0 ≤ k 0 := by linarith [coord0_ge_one_of_mem_closedBall_gwCenter hk]
        exact mul_nonneg (mul_nonneg (gwBump.nonneg (x := k)) (sq_nonneg _))
          (mul_nonneg hk0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      · have h0 : gwBump k = 0 := by
          apply gwBump.zero_of_le_dist
          have hlt : 1 < dist k gwCenter := by
            simpa [Metric.mem_closedBall] using hk
          exact hlt.le
        simp [h0]
    · have hb : gwBump gwCenter = 1 :=
        gwBump.one_of_mem_closedBall (by simp [gwBump, Metric.mem_closedBall])
      have h0 : gwCenter 0 = 2 := by simp [gwCenter]
      have h1 : gwCenter 1 = 0 := by simp [gwCenter]
      rw [hb, gwCenter_norm, h0, h1]
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
  have hre_eq : (∫ k : Momentum,
      ((gwBump k * gwPolarization k 2 3 : ℝ) : ℂ) * ((gwMomentum4 k 0 : ℂ) * Complex.I) *
        ((gwMomentum4 k 0 : ℂ) * Complex.I) *
        Complex.exp ((∑ μ : Fin 4, (0 : Fin 4 → ℝ) μ * gwMomentum4 k μ : ℝ) * Complex.I)).re =
      -(∫ k : Momentum,
        gwBump k * (2 * Real.pi * ‖k‖) ^ 2 * (k 0 * (k 0 ^ 2 + k 1 ^ 2))) := by
    have hpt : (fun k : Momentum =>
        ((gwBump k * gwPolarization k 2 3 : ℝ) : ℂ) * ((gwMomentum4 k 0 : ℂ) * Complex.I) *
          ((gwMomentum4 k 0 : ℂ) * Complex.I) *
          Complex.exp ((∑ μ : Fin 4, (0 : Fin 4 → ℝ) μ * gwMomentum4 k μ : ℝ) * Complex.I)) =
        fun k => ((-(gwBump k * (2 * Real.pi * ‖k‖) ^ 2 * (k 0 * (k 0 ^ 2 + k 1 ^ 2))) : ℝ) : ℂ) := by
      funext k
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, gwMomentum4, gwPolarization, gwVecU, gwVecV, Matrix.of_apply]
      push_cast
      linear_combination
        (gwBump k : ℂ) * (k 0 : ℂ) * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
          (2 * (Real.pi : ℂ) * (‖k‖ : ℂ)) ^ 2 * Complex.I_sq
    rw [hpt]
    have hc : Continuous (fun k : Momentum =>
        -(gwBump k * (2 * Real.pi * ‖k‖) ^ 2 * (k 0 * (k 0 ^ 2 + k 1 ^ 2)))) :=
      ((gwBump.continuous.mul ((continuous_const.mul continuous_norm).pow 2)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).pow 2).add
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2)))).neg
    have hcs : HasCompactSupport (fun k : Momentum =>
        -(gwBump k * (2 * Real.pi * ‖k‖) ^ 2 * (k 0 * (k 0 ^ 2 + k 1 ^ 2)))) :=
      ((gwBump.hasCompactSupport.mul_right).mul_right).neg
    have hint : Integrable (fun k : Momentum =>
        ((-(gwBump k * (2 * Real.pi * ‖k‖) ^ 2 * (k 0 * (k 0 ^ 2 + k 1 ^ 2))) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (hc.integrable_of_hasCompactSupport hcs)
    change Complex.reCLM (∫ k : Momentum, _) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    simp only [Complex.reCLM_apply, Complex.ofReal_re, integral_neg]
  rw [hre_eq]
  linarith

private def gwPhase (u : Fin 4 → ℝ) (k : Momentum) : ℝ :=
  2 * Real.pi * (u 0 * ‖k‖ + u 1 * k 0 + u 2 * k 1 + u 3 * k 2)

private def gwGrad (u : Fin 4 → ℝ) (j : Fin 3) (k : Momentum) : ℝ :=
  2 * Real.pi * (u 0 * (k j / ‖k‖) + u j.succ)

private def gwGradNormSq (u : Fin 4 → ℝ) (k : Momentum) : ℝ :=
  ∑ j : Fin 3, (gwGrad u j k) ^ 2

private def gwVecField (u : Fin 4 → ℝ) (j : Fin 3) (k : Momentum) : ℝ :=
  gwGrad u j k / gwGradNormSq u k

private def gwIBPStep (F : (Fin 4 → ℝ) × Momentum → ℂ)
    (p : (Fin 4 → ℝ) × Momentum) : ℂ :=
  -(∑ j : Fin 3, fderiv ℝ (fun q => F (p.1, q) * (gwVecField p.1 j q : ℂ)) p.2
    (EuclideanSpace.single j (1 : ℝ)))

private theorem gwGradNormSq_pos_of_spacelike {u : Fin 4 → ℝ}
    (hu : 1 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 0 ^ 2) {k : Momentum} (hk : k ≠ 0) :
    0 < gwGradNormSq u k := by
  let uvec : Momentum := WithLp.toLp 2 ![u 1, u 2, u 3]
  have huvec_sq : ‖uvec‖ ^ 2 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    rw [momentum_norm_sq_expand]
    rfl
  have hgt : |u 0| < ‖uvec‖ := by
    have hsq : |u 0| ^ 2 < ‖uvec‖ ^ 2 := by rw [sq_abs, huvec_sq]; linarith
    nlinarith [abs_nonneg (u 0), norm_nonneg uvec]
  have hdiff_pos : 0 < ‖uvec + (u 0 / ‖k‖) • k‖ := by
    have hkn : ‖k‖ ≠ 0 := (norm_pos_iff.mpr hk).ne'
    have hnorm_smul : ‖(u 0 / ‖k‖) • k‖ = |u 0| := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.mpr hk),
        div_mul_cancel₀ _ hkn]
    have htri : ‖uvec‖ ≤ ‖uvec + (u 0 / ‖k‖) • k‖ + ‖(u 0 / ‖k‖) • k‖ := by
      calc ‖uvec‖ = ‖(uvec + (u 0 / ‖k‖) • k) - (u 0 / ‖k‖) • k‖ := by abel_nf
        _ ≤ ‖uvec + (u 0 / ‖k‖) • k‖ + ‖(u 0 / ‖k‖) • k‖ := norm_sub_le _ _
    linarith
  have hsq_eq : gwGradNormSq u k = (2 * Real.pi) ^ 2 * ‖uvec + (u 0 / ‖k‖) • k‖ ^ 2 := by
    unfold gwGradNormSq gwGrad
    rw [Fin.sum_univ_three, momentum_norm_sq_expand]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (2 * Real.pi * (u 0 * (k 0 / ‖k‖) + u 1)) ^ 2 +
        (2 * Real.pi * (u 0 * (k 1 / ‖k‖) + u 2)) ^ 2 +
        (2 * Real.pi * (u 0 * (k 2 / ‖k‖) + u 3)) ^ 2 =
      (2 * Real.pi) ^ 2 * ((u 1 + u 0 / ‖k‖ * k 0) ^ 2 +
        (u 2 + u 0 / ‖k‖ * k 1) ^ 2 + (u 3 + u 0 / ‖k‖ * k 2) ^ 2)
    ring
  rw [hsq_eq]
  exact mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos hdiff_pos)

private theorem fderiv_gwPhase_single (u : Fin 4 → ℝ) {k : Momentum} (hk : k ≠ 0) (j : Fin 3) :
    DifferentiableAt ℝ (gwPhase u) k ∧
      fderiv ℝ (gwPhase u) k (EuclideanSpace.single j (1 : ℝ)) = gwGrad u j k := by
  have hnorm_fd : HasFDerivAt (fun q : Momentum => ‖q‖)
      ((2 * ‖k‖)⁻¹ • ((2 * k 0) • (EuclideanSpace.proj (0 : Fin 3) : Momentum →L[ℝ] ℝ) +
        (2 * k 1) • (EuclideanSpace.proj (1 : Fin 3) : Momentum →L[ℝ] ℝ) +
        (2 * k 2) • (EuclideanSpace.proj (2 : Fin 3) : Momentum →L[ℝ] ℝ))) k := by
    have hp : ∀ i : Fin 3, HasFDerivAt (fun q : Momentum => q i ^ 2)
        ((2 * k i) • (EuclideanSpace.proj i : Momentum →L[ℝ] ℝ)) k := fun i => by
      have h1 := ((EuclideanSpace.proj i : Momentum →L[ℝ] ℝ).hasFDerivAt (x := k)).pow 2
      simpa [pow_one, mul_comm, smul_smul] using h1
    have hsq : HasFDerivAt (fun q : Momentum => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
        ((2 * k 0) • (EuclideanSpace.proj (0 : Fin 3) : Momentum →L[ℝ] ℝ) +
          (2 * k 1) • (EuclideanSpace.proj (1 : Fin 3) : Momentum →L[ℝ] ℝ) +
          (2 * k 2) • (EuclideanSpace.proj (2 : Fin 3) : Momentum →L[ℝ] ℝ)) k :=
      ((hp 0).add (hp 1)).add (hp 2)
    have hne : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 ≠ 0 := by
      rw [← momentum_norm_sq_expand]
      exact pow_ne_zero 2 (norm_pos_iff.mpr hk).ne'
    have hcomp := (Real.hasDerivAt_sqrt hne).comp_hasFDerivAt k hsq
    change HasFDerivAt (fun q : Momentum => Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) _ k at hcomp
    have hfun : (fun q : Momentum => Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) =
        fun q => ‖q‖ := by
      funext q
      rw [← momentum_norm_sq_expand, Real.sqrt_sq (norm_nonneg q)]
    rw [hfun] at hcomp
    have hval : Real.sqrt (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) = ‖k‖ := by
      rw [← momentum_norm_sq_expand, Real.sqrt_sq (norm_nonneg k)]
    rw [hval, one_div] at hcomp
    exact hcomp
  have hL : HasFDerivAt (gwPhase u)
      ((2 * Real.pi) • (u 0 • ((2 * ‖k‖)⁻¹ •
          ((2 * k 0) • (EuclideanSpace.proj (0 : Fin 3) : Momentum →L[ℝ] ℝ) +
           (2 * k 1) • (EuclideanSpace.proj (1 : Fin 3) : Momentum →L[ℝ] ℝ) +
           (2 * k 2) • (EuclideanSpace.proj (2 : Fin 3) : Momentum →L[ℝ] ℝ))) +
        u 1 • (EuclideanSpace.proj (0 : Fin 3) : Momentum →L[ℝ] ℝ) +
        u 2 • (EuclideanSpace.proj (1 : Fin 3) : Momentum →L[ℝ] ℝ) +
        u 3 • (EuclideanSpace.proj (2 : Fin 3) : Momentum →L[ℝ] ℝ))) k := by
    unfold gwPhase
    exact ((((hnorm_fd.const_mul (u 0)).add
      ((EuclideanSpace.proj (0 : Fin 3) : Momentum →L[ℝ] ℝ).hasFDerivAt.const_mul (u 1))).add
      ((EuclideanSpace.proj (1 : Fin 3) : Momentum →L[ℝ] ℝ).hasFDerivAt.const_mul (u 2))).add
      ((EuclideanSpace.proj (2 : Fin 3) : Momentum →L[ℝ] ℝ).hasFDerivAt.const_mul (u 3))).const_mul
      (2 * Real.pi)
  refine ⟨hL.differentiableAt, ?_⟩
  rw [hL.fderiv]
  unfold gwGrad
  have hkn : ‖k‖ ≠ 0 := (norm_pos_iff.mpr hk).ne'
  fin_cases j <;>
    (simp [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; field_simp [hkn])

private theorem gwIBPStep_smooth_and_supp
    (U : Set ((Fin 4 → ℝ) × Momentum))
    (hU_open : IsOpen U)
    (hU_sub : ∀ p ∈ U, p.2 ≠ 0 ∧ 0 < gwGradNormSq p.1 p.2)
    (F : (Fin 4 → ℝ) × Momentum → ℂ)
    (hF_smooth : ContDiffOn ℝ ∞ F U)
    (hF_supp : ∀ u k, k ∉ Metric.closedBall gwCenter 1 → F (u, k) = 0) :
    ContDiffOn ℝ ∞ (gwIBPStep F) U ∧
      (∀ u k, k ∉ Metric.closedBall gwCenter 1 → gwIBPStep F (u, k) = 0) := by
  have hV_smooth : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : (Fin 4 → ℝ) × Momentum => (gwVecField p.1 j p.2 : ℂ)) U := by
    intro j
    have hnorm : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => ‖p.2‖) U := by
      intro p hp
      exact ((contDiffAt_norm ℝ (hU_sub p hp).1).comp p contDiffAt_snd).contDiffWithinAt
    have hgrad : ∀ i : Fin 3, ContDiffOn ℝ ∞
        (fun p : (Fin 4 → ℝ) × Momentum => gwGrad p.1 i p.2) U := fun i => by
      unfold gwGrad
      have hu0 : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => p.1 0) U :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.comp
          contDiff_fst).contDiffOn
      have hui : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => p.1 i.succ) U :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).contDiff.comp
          contDiff_fst).contDiffOn
      have hki : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => p.2 i) U :=
        ((EuclideanSpace.proj i : Momentum →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
      exact contDiffOn_const.mul
        ((hu0.mul (hki.div hnorm fun p hp => (norm_pos_iff.mpr (hU_sub p hp).1).ne')).add hui)
    have hD : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => gwGradNormSq p.1 p.2) U := by
      unfold gwGradNormSq
      exact ContDiffOn.sum fun i _ => (hgrad i).pow 2
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hgrad j).div hD fun p hp => (hU_sub p hp).2.ne')
  constructor
  · unfold gwIBPStep
    refine (ContDiffOn.sum fun j _ => ?_).neg
    let G : (Fin 4 → ℝ) × Momentum → ℂ := fun p => F p * (gwVecField p.1 j p.2 : ℂ)
    have hG : ContDiffOn ℝ ∞ G U := hF_smooth.mul (hV_smooth j)
    have hfd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum =>
        fderiv ℝ G p (0, EuclideanSpace.single j (1 : ℝ))) U := by
      have h1 := (hG.fderivWithin hU_open.uniqueDiffOn (m := ∞) (by simp)).clm_apply
        (contDiffOn_const (c := ((0 : Fin 4 → ℝ), EuclideanSpace.single j (1 : ℝ))))
      refine h1.congr fun p hp => ?_
      rw [fderivWithin_of_isOpen hU_open hp]
    refine hfd.congr fun p hp => ?_
    have hG_diff : DifferentiableAt ℝ G p :=
      (hG.differentiableOn (by simp) p hp).differentiableAt (hU_open.mem_nhds hp)
    have hι : HasFDerivAt (fun q : Momentum => (p.1, q))
        ((0 : Momentum →L[ℝ] (Fin 4 → ℝ)).prod (ContinuousLinearMap.id ℝ Momentum)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := hG_diff.hasFDerivAt.comp p.2 hι
    change HasFDerivAt (fun q => F (p.1, q) * (gwVecField p.1 j q : ℂ)) _ p.2 at hcomp
    rw [hcomp.fderiv]
    simp
  · intro u k hk
    unfold gwIBPStep
    have hterm : ∀ j : Fin 3,
        fderiv ℝ (fun q => F (u, q) * (gwVecField u j q : ℂ)) k
          (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      intro j
      have hev : (fun q => F (u, q) * (gwVecField u j q : ℂ)) =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
        rw [hF_supp u q hq, zero_mul]
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    simp [hterm]

private theorem gwIBPStep_integral (u : Fin 4 → ℝ)
    (hu : 1 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 0 ^ 2)
    (r : ℝ) (hr : 0 < r)
    (U : Set ((Fin 4 → ℝ) × Momentum))
    (hU_open : IsOpen U)
    (hU_mem : ∀ k ∈ Metric.closedBall gwCenter 1, (u, k) ∈ U)
    (hU_sub : ∀ p ∈ U, p.2 ≠ 0 ∧ 0 < gwGradNormSq p.1 p.2)
    (F : (Fin 4 → ℝ) × Momentum → ℂ)
    (hF_smooth : ContDiffOn ℝ ∞ F U)
    (hF_supp : ∀ u' k, k ∉ Metric.closedBall gwCenter 1 → F (u', k) = 0) :
    (∫ k : Momentum, F (u, k) * Complex.exp ((r * gwPhase u k : ℝ) * Complex.I)) =
      ((r : ℂ) * Complex.I)⁻¹ *
        ∫ k : Momentum, gwIBPStep F (u, k) * Complex.exp ((r * gwPhase u k : ℝ) * Complex.I) := by
  have hV_smooth : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : (Fin 4 → ℝ) × Momentum => (gwVecField p.1 j p.2 : ℂ)) U := by
    intro j
    have hnorm : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => ‖p.2‖) U := by
      intro p hp
      exact ((contDiffAt_norm ℝ (hU_sub p hp).1).comp p contDiffAt_snd).contDiffWithinAt
    have hgrad : ∀ i : Fin 3, ContDiffOn ℝ ∞
        (fun p : (Fin 4 → ℝ) × Momentum => gwGrad p.1 i p.2) U := fun i => by
      unfold gwGrad
      have hu0 : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => p.1 0) U :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.comp
          contDiff_fst).contDiffOn
      have hui : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => p.1 i.succ) U :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).contDiff.comp
          contDiff_fst).contDiffOn
      have hki : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => p.2 i) U :=
        ((EuclideanSpace.proj i : Momentum →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
      exact contDiffOn_const.mul
        ((hu0.mul (hki.div hnorm fun p hp => (norm_pos_iff.mpr (hU_sub p hp).1).ne')).add hui)
    have hD : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum => gwGradNormSq p.1 p.2) U := by
      unfold gwGradNormSq
      exact ContDiffOn.sum fun i _ => (hgrad i).pow 2
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hgrad j).div hD fun p hp => (hU_sub p hp).2.ne')
  let expPh : Momentum → ℂ := fun k => Complex.exp ((r * gwPhase u k : ℝ) * Complex.I)
  have hexp_cont : Continuous expPh := by
    unfold expPh gwPhase
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul
          ((((continuous_const.mul continuous_norm).add
            (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).add
            (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).add
            (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))))).mul
        continuous_const)
  have hexp_fd : ∀ {k : Momentum} (hk : k ≠ 0) (j : Fin 3),
      DifferentiableAt ℝ expPh k ∧
        fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)) =
          ((r : ℂ) * Complex.I) * (gwGrad u j k : ℂ) * expPh k := by
    intro k hk j
    obtain ⟨hph_diff, hph_val⟩ := fderiv_gwPhase_single u hk j
    have h1 : HasFDerivAt (fun q : Momentum => ((r * gwPhase u q : ℝ) : ℂ) * Complex.I)
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
          Complex.ofRealCLM).comp (r • fderiv ℝ (gwPhase u) k)) k := by
      have hlin : HasFDerivAt (fun t : ℝ => (t : ℂ) * Complex.I)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp Complex.ofRealCLM)
          (r * gwPhase u k) := by
        have he : (fun t : ℝ => (t : ℂ) * Complex.I) =
            fun t => ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
              Complex.ofRealCLM) t := by
          funext t; simp [ContinuousLinearMap.smulRight_apply]
        rw [he]
        exact ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
          Complex.ofRealCLM).hasFDerivAt
      exact hlin.comp k (hph_diff.hasFDerivAt.const_mul r)
    have h2 := ((Complex.hasDerivAt_exp
      (((r * gwPhase u k : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp k h1
    change HasFDerivAt expPh _ k at h2
    refine ⟨h2.differentiableAt, ?_⟩
    rw [h2.fderiv]
    simp [Complex.real_smul, hph_val, expPh]
    ring
  have hibp_j : ∀ j : Fin 3,
      (∫ k : Momentum,
        (F (u, k) * (gwVecField u j k : ℂ)) * fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) =
      -(∫ k : Momentum,
        fderiv ℝ (fun q => F (u, q) * (gwVecField u j q : ℂ)) k (EuclideanSpace.single j (1 : ℝ)) *
          expPh k) := by
    intro j
    let f_j : Momentum → ℂ := fun k => F (u, k) * (gwVecField u j k : ℂ)
    have hf_supp_j : ∀ k, k ∉ Metric.closedBall gwCenter 1 → f_j k = 0 := fun k hk => by
      simp [f_j, hF_supp u k hk]
    have hf_tsupp : tsupport f_j ⊆ Metric.closedBall gwCenter 1 :=
      closure_minimal (fun k hk => by
        by_contra hnot
        exact hk (hf_supp_j k hnot)) Metric.isClosed_closedBall
    have hf_smooth_j : ContDiff ℝ ∞ f_j := by
      rw [contDiff_iff_contDiffAt]
      intro k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · have hG : ContDiffAt ℝ ∞ (fun p : (Fin 4 → ℝ) × Momentum =>
            F p * (gwVecField p.1 j p.2 : ℂ)) (u, k) :=
          (hF_smooth.mul (hV_smooth j)).contDiffAt (hU_open.mem_nhds (hU_mem k hk))
        exact hG.comp k (contDiffAt_const.prodMk contDiffAt_id)
      · have hev : f_j =ᶠ[𝓝 k] fun _ => 0 := by
          filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
          exact hf_supp_j q hq
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hf_cs : HasCompactSupport f_j :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall gwCenter 1)
        (fun k hk => by by_contra hnot; exact hk (hf_supp_j k hnot))
    have hf'_cont : Continuous (fun k => fderiv ℝ f_j k (EuclideanSpace.single j (1 : ℝ))) :=
      (hf_smooth_j.continuous_fderiv (by simp)).clm_apply continuous_const
    have hf'_cs : HasCompactSupport (fun k => fderiv ℝ f_j k (EuclideanSpace.single j (1 : ℝ))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall gwCenter 1) ?_
      intro k hk
      by_contra hnot
      apply hk
      have hev : f_j =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot] with q hq
        exact hf_supp_j q hq
      dsimp only
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    have hfg' : Integrable (fun k => f_j k * fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) volume := by
      have heq : (fun k => f_j k * fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) =
          fun k => f_j k * (((r : ℂ) * Complex.I) * (gwGrad u j k : ℂ) * expPh k) := by
        funext k
        by_cases hk : k ∈ Metric.closedBall gwCenter 1
        · have hk0 : k ≠ 0 := (hU_sub (u, k) (hU_mem k hk)).1
          rw [(hexp_fd hk0 j).2]
        · simp [hf_supp_j k hk]
      rw [heq]
      have hcont : Continuous (fun k => f_j k * (((r : ℂ) * Complex.I) * (gwGrad u j k : ℂ) * expPh k)) := by
        rw [continuous_iff_continuousAt]
        intro k
        by_cases hk : k ∈ Metric.closedBall gwCenter 1
        · have hk0 : k ≠ 0 := (hU_sub (u, k) (hU_mem k hk)).1
          have hg_at : ContinuousAt (fun q => gwGrad u j q) k := by
            unfold gwGrad
            exact continuousAt_const.mul ((continuousAt_const.mul
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.div
                continuous_norm.continuousAt (norm_pos_iff.mpr hk0).ne'))).add
              continuousAt_const)
          exact hf_smooth_j.continuous.continuousAt.mul
            ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hg_at)).mul
              hexp_cont.continuousAt)
        · have hev : (fun q => f_j q * (((r : ℂ) * Complex.I) * (gwGrad u j q : ℂ) * expPh q)) =ᶠ[𝓝 k]
              fun _ => 0 := by
            filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
            simp [hf_supp_j q hq]
          exact continuousAt_const.congr hev.symm
      exact hcont.integrable_of_hasCompactSupport (hf_cs.mul_right)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hf'_cont.mul hexp_cont |>.integrable_of_hasCompactSupport (hf'_cs.mul_right))
      hfg'
      (hf_smooth_j.continuous.mul hexp_cont |>.integrable_of_hasCompactSupport (hf_cs.mul_right))
      (fun k _ => hf_smooth_j.differentiable (by simp) k)
      (fun k hk => (hexp_fd (hU_sub (u, k) (hU_mem k (hf_tsupp hk))).1 j).1)
  have hterm_int : ∀ j : Fin 3, Integrable (fun k : Momentum =>
      fderiv ℝ (fun q => F (u, q) * (gwVecField u j q : ℂ)) k (EuclideanSpace.single j (1 : ℝ)) *
        expPh k) volume := by
    intro j
    let f_j : Momentum → ℂ := fun k => F (u, k) * (gwVecField u j k : ℂ)
    have hf_supp_j : ∀ k, k ∉ Metric.closedBall gwCenter 1 → f_j k = 0 := fun k hk => by
      simp [f_j, hF_supp u k hk]
    have hf_smooth_j : ContDiff ℝ ∞ f_j := by
      rw [contDiff_iff_contDiffAt]
      intro k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · exact ((hF_smooth.mul (hV_smooth j)).contDiffAt
          (hU_open.mem_nhds (hU_mem k hk))).comp k (contDiffAt_const.prodMk contDiffAt_id)
      · exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(Metric.closedBall gwCenter 1)ᶜ,
              (Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk,
              fun q hq => hf_supp_j q hq⟩)
    have hf'_cont : Continuous (fun k => fderiv ℝ f_j k (EuclideanSpace.single j (1 : ℝ))) :=
      (hf_smooth_j.continuous_fderiv (by simp)).clm_apply continuous_const
    have hf'_cs : HasCompactSupport (fun k => fderiv ℝ f_j k (EuclideanSpace.single j (1 : ℝ))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall gwCenter 1) ?_
      intro k hk
      by_contra hnot
      apply hk
      have hev : f_j =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot] with q hq
        exact hf_supp_j q hq
      dsimp only
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    exact (hf'_cont.mul hexp_cont).integrable_of_hasCompactSupport (hf'_cs.mul_right)
  have hterm_lhs_int : ∀ j : Fin 3, Integrable (fun k : Momentum =>
      (F (u, k) * (gwVecField u j k : ℂ)) * fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) volume := by
    intro j
    let f_j : Momentum → ℂ := fun k => F (u, k) * (gwVecField u j k : ℂ)
    have hf_supp_j : ∀ k, k ∉ Metric.closedBall gwCenter 1 → f_j k = 0 := fun k hk => by
      simp [f_j, hF_supp u k hk]
    have hf_smooth_j : ContDiff ℝ ∞ f_j := by
      rw [contDiff_iff_contDiffAt]
      intro k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · exact ((hF_smooth.mul (hV_smooth j)).contDiffAt
          (hU_open.mem_nhds (hU_mem k hk))).comp k (contDiffAt_const.prodMk contDiffAt_id)
      · exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(Metric.closedBall gwCenter 1)ᶜ,
              (Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk,
              fun q hq => hf_supp_j q hq⟩)
    have hf_cs : HasCompactSupport f_j :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall gwCenter 1)
        (fun k hk => by by_contra hnot; exact hk (hf_supp_j k hnot))
    have heq : (fun k => f_j k * fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) =
        fun k => f_j k * (((r : ℂ) * Complex.I) * (gwGrad u j k : ℂ) * expPh k) := by
      funext k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · rw [(hexp_fd (hU_sub (u, k) (hU_mem k hk)).1 j).2]
      · simp [hf_supp_j k hk]
    rw [heq]
    have hcont : Continuous (fun k => f_j k * (((r : ℂ) * Complex.I) * (gwGrad u j k : ℂ) * expPh k)) := by
      rw [continuous_iff_continuousAt]
      intro k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · have hk0 : k ≠ 0 := (hU_sub (u, k) (hU_mem k hk)).1
        have hg_at : ContinuousAt (fun q => gwGrad u j q) k := by
          unfold gwGrad
          exact continuousAt_const.mul ((continuousAt_const.mul
            (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.div
              continuous_norm.continuousAt (norm_pos_iff.mpr hk0).ne'))).add
            continuousAt_const)
        exact hf_smooth_j.continuous.continuousAt.mul
          ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hg_at)).mul
            hexp_cont.continuousAt)
      · have hev : (fun q => f_j q * (((r : ℂ) * Complex.I) * (gwGrad u j q : ℂ) * expPh q)) =ᶠ[𝓝 k]
            fun _ => 0 := by
          filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
          simp [hf_supp_j q hq]
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport (hf_cs.mul_right)
  have hpoint : ∀ k : Momentum,
      F (u, k) * expPh k =
        ((r : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin 3, (F (u, k) * (gwVecField u j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)) := by
    intro k
    by_cases hk : k ∈ Metric.closedBall gwCenter 1
    · have hk0 : k ≠ 0 := (hU_sub (u, k) (hU_mem k hk)).1
      have hD_pos : 0 < gwGradNormSq u k := gwGradNormSq_pos_of_spacelike hu hk0
      have hD_ne : (gwGradNormSq u k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
      have hrI_ne : ((r : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero
      have hsum_one : ∑ j : Fin 3, (gwVecField u j k : ℂ) * (gwGrad u j k : ℂ) = 1 := by
        unfold gwVecField
        have h1 : (∑ j : Fin 3, ((gwGrad u j k / gwGradNormSq u k : ℝ) : ℂ) * (gwGrad u j k : ℂ)) =
            ((∑ j : Fin 3, (gwGrad u j k) ^ 2 : ℝ) : ℂ) / (gwGradNormSq u k : ℂ) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        exact div_self hD_ne
      have hrew : (∑ j : Fin 3, (F (u, k) * (gwVecField u j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) =
          ((r : ℂ) * Complex.I) * (F (u, k) * expPh k) *
            ∑ j : Fin 3, (gwVecField u j k : ℂ) * (gwGrad u j k : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hexp_fd hk0 j).2]
        ring
      rw [hrew, hsum_one, mul_one, ← mul_assoc, inv_mul_cancel₀ hrI_ne, one_mul]
    · simp [hF_supp u k hk]
  calc (∫ k : Momentum, F (u, k) * expPh k)
      = ∫ k : Momentum, ((r : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin 3, (F (u, k) * (gwVecField u j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)) :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ((r : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin 3, ∫ k : Momentum, (F (u, k) * (gwVecField u j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hterm_lhs_int j]
    _ = ((r : ℂ) * Complex.I)⁻¹ *
          -(∑ j : Fin 3, ∫ k : Momentum,
            fderiv ℝ (fun q => F (u, q) * (gwVecField u j q : ℂ)) k
              (EuclideanSpace.single j (1 : ℝ)) * expPh k) := by
        simp_rw [hibp_j, Finset.sum_neg_distrib]
    _ = ((r : ℂ) * Complex.I)⁻¹ *
          ∫ k : Momentum, gwIBPStep F (u, k) * expPh k := by
        congr 1
        rw [← integral_finsetSum Finset.univ fun j _ => hterm_int j, ← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        unfold gwIBPStep
        simp only [neg_mul, Finset.sum_mul]

private theorem gw_oscInt_plane_decay (g : PoincareCover) (s : ℝ)
    (a : Momentum → ℂ) (ha_smooth : ContDiff ℝ ∞ a)
    (ha_supp : ∀ k, k ∉ Metric.closedBall gwCenter 1 → a k = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin 2 → ℝ,
      ‖∫ k : Momentum, a k *
        Complex.exp ((∑ μ : Fin 4, poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)‖ ≤
        C / (1 + ‖y‖) ^ 3 := by
  let Λ : RestrictedLorentzGroup := sl2c_to_lorentz g.2
  let x₀ : Fin 4 → ℝ := lorentzAction Λ (![s, s, 0, 0]) + g.1
  let b : Momentum → ℂ := fun k =>
    a k * Complex.exp ((∑ μ : Fin 4, x₀ μ * gwMomentum4 k μ : ℝ) * Complex.I)
  have hb_supp : ∀ k, k ∉ Metric.closedBall gwCenter 1 → b k = 0 := fun k hk => by
    simp [b, ha_supp k hk]
  have hb_smooth : ContDiff ℝ ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k ∈ Metric.closedBall gwCenter 1
    · have hk0 : k ≠ 0 := (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
        (norm_ge_one_of_mem_closedBall_gwCenter hk)))
      have hgm : ∀ μ : Fin 4, ContDiffAt ℝ ∞ (fun q => gwMomentum4 q μ) k := fun μ => by
        fin_cases μ
        · exact contDiffAt_const.mul (contDiffAt_norm ℝ hk0)
        · exact contDiffAt_const.mul (EuclideanSpace.proj (0 : Fin 3) : Momentum →L[ℝ] ℝ).contDiff.contDiffAt
        · exact contDiffAt_const.mul (EuclideanSpace.proj (1 : Fin 3) : Momentum →L[ℝ] ℝ).contDiff.contDiffAt
        · exact contDiffAt_const.mul (EuclideanSpace.proj (2 : Fin 3) : Momentum →L[ℝ] ℝ).contDiff.contDiffAt
      have hph : ContDiffAt ℝ ∞ (fun q => ∑ μ : Fin 4, x₀ μ * gwMomentum4 q μ) k :=
        ContDiffAt.sum fun μ _ => contDiffAt_const.mul (hgm μ)
      exact ha_smooth.contDiffAt.mul
        (Complex.contDiff_exp.contDiffAt.comp k
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp k hph).mul contDiffAt_const))
    · have hev : b =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
        exact hb_supp q hq
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let M : ℝ := 1 + ∑ μ : Fin 4, (|Λ.val μ 2| + |Λ.val μ 3|)
  let S : Set (Fin 4 → ℝ) :=
    {u : Fin 4 → ℝ | (∀ μ : Fin 4, |u μ| ≤ M) ∧ 1 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 0 ^ 2}
  let U : Set ((Fin 4 → ℝ) × Momentum) :=
    {p : (Fin 4 → ℝ) × Momentum | p.2 ≠ 0 ∧ 0 < gwGradNormSq p.1 p.2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : (Fin 4 → ℝ) × Momentum | p.2 ≠ 0} :=
      isOpen_ne.preimage continuous_snd
    have hD_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × Momentum => gwGradNormSq p.1 p.2)
        {p : (Fin 4 → ℝ) × Momentum | p.2 ≠ 0} := by
      unfold gwGradNormSq gwGrad
      refine continuousOn_finsetSum Finset.univ fun j _ => (ContinuousOn.pow ?_ 2)
      refine continuousOn_const.mul ?_
      refine ContinuousOn.add ?_ ((continuous_apply j.succ).comp continuous_fst).continuousOn
      refine ((continuous_apply 0).comp continuous_fst).continuousOn.mul ?_
      refine ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd).continuousOn.div
        (continuous_norm.comp continuous_snd).continuousOn ?_
      intro p hp
      exact (norm_pos_iff.mpr hp).ne'
    have h2 : IsOpen ({p : (Fin 4 → ℝ) × Momentum | p.2 ≠ 0} ∩
        (fun p : (Fin 4 → ℝ) × Momentum => gwGradNormSq p.1 p.2) ⁻¹' Set.Ioi 0) :=
      hD_cont.isOpen_inter_preimage h1 isOpen_Ioi
    exact h2
  have hU_sub : ∀ p ∈ U, p.2 ≠ 0 ∧ 0 < gwGradNormSq p.1 p.2 := fun _ hp => hp
  have hSU : S ×ˢ Metric.closedBall gwCenter 1 ⊆ U := by
    intro p hp
    have hk0 : p.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
      (norm_ge_one_of_mem_closedBall_gwCenter hp.2))
    exact ⟨hk0, gwGradNormSq_pos_of_spacelike hp.1.2 hk0⟩
  let F₀ : (Fin 4 → ℝ) × Momentum → ℂ := fun p => b p.2
  let F₁ := gwIBPStep F₀
  let F₂ := gwIBPStep F₁
  let F₃ := gwIBPStep F₂
  have hF₀_sm : ContDiffOn ℝ ∞ F₀ U := (hb_smooth.comp contDiff_snd).contDiffOn
  have hF₀_sp : ∀ u k, k ∉ Metric.closedBall gwCenter 1 → F₀ (u, k) = 0 := fun _ k hk => hb_supp k hk
  obtain ⟨hF₁_sm, hF₁_sp⟩ := gwIBPStep_smooth_and_supp U hU_open hU_sub F₀ hF₀_sm hF₀_sp
  obtain ⟨hF₂_sm, hF₂_sp⟩ := gwIBPStep_smooth_and_supp U hU_open hU_sub F₁ hF₁_sm hF₁_sp
  obtain ⟨hF₃_sm, hF₃_sp⟩ := gwIBPStep_smooth_and_supp U hU_open hU_sub F₂ hF₂_sm hF₂_sp
  have hS_comp : IsCompact S := by
    have hcube : IsCompact (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-M) M) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hS_sub : S ⊆ Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-M) M := by
      intro u hu μ _
      exact abs_le.mp (hu.1 μ)
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {u : Fin 4 → ℝ | ∀ μ : Fin 4, |u μ| ≤ M} := by
        have heq : {u : Fin 4 → ℝ | ∀ μ : Fin 4, |u μ| ≤ M} =
            ⋂ μ : Fin 4, {u : Fin 4 → ℝ | |u μ| ≤ M} := by ext u; simp
        rw [heq]
        exact isClosed_iInter fun μ => isClosed_le (continuous_apply μ).abs continuous_const
      have h2 : IsClosed {u : Fin 4 → ℝ | 1 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 0 ^ 2} :=
        isClosed_le continuous_const
          (((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
            ((continuous_apply 3).pow 2)).sub ((continuous_apply 0).pow 2))
      exact h1.inter h2
    exact hcube.of_isClosed_subset hS_closed hS_sub
  have hK_comp : IsCompact (S ×ˢ Metric.closedBall gwCenter 1) :=
    hS_comp.prod (isCompact_closedBall gwCenter 1)
  have hu_mem : ∀ y : Fin 2 → ℝ, y ≠ 0 →
      (Λ.val *ᵥ ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]) ∈ S := by
    intro y hy
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hy0 : |(1 / ‖y‖) * y 0| ≤ 1 := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hr), one_div_mul_eq_div, div_le_one hr]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 0
    have hy1 : |(1 / ‖y‖) * y 1| ≤ 1 := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hr), one_div_mul_eq_div, div_le_one hr]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 1
    constructor
    · intro μ
      have hmul : (Λ.val *ᵥ ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]) μ =
          Λ.val μ 2 * ((1 / ‖y‖) * y 0) + Λ.val μ 3 * ((1 / ‖y‖) * y 1) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hmul]
      have h1 : |Λ.val μ 2| * |(1 / ‖y‖) * y 0| ≤ |Λ.val μ 2| :=
        mul_le_of_le_one_right (abs_nonneg _) hy0
      have h2 : |Λ.val μ 3| * |(1 / ‖y‖) * y 1| ≤ |Λ.val μ 3| :=
        mul_le_of_le_one_right (abs_nonneg _) hy1
      have hsum : |Λ.val μ 2| + |Λ.val μ 3| ≤ ∑ ν : Fin 4, (|Λ.val ν 2| + |Λ.val ν 3|) :=
        Finset.single_le_sum (f := fun ν : Fin 4 => |Λ.val ν 2| + |Λ.val ν 3|)
          (fun ν _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ μ)
      calc |Λ.val μ 2 * ((1 / ‖y‖) * y 0) + Λ.val μ 3 * ((1 / ‖y‖) * y 1)|
          ≤ |Λ.val μ 2 * ((1 / ‖y‖) * y 0)| + |Λ.val μ 3 * ((1 / ‖y‖) * y 1)| := abs_add_le _ _
        _ = |Λ.val μ 2| * |(1 / ‖y‖) * y 0| + |Λ.val μ 3| * |(1 / ‖y‖) * y 1| := by
            rw [abs_mul (Λ.val μ 2), abs_mul (Λ.val μ 3)]
        _ ≤ |Λ.val μ 2| + |Λ.val μ 3| := add_le_add h1 h2
        _ ≤ ∑ ν : Fin 4, (|Λ.val ν 2| + |Λ.val ν 3|) := hsum
        _ ≤ M := by dsimp only [M]; linarith
    · have hpres := MassShellLorentz.preserves_metric_pair Λ
        ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]
        ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]
      have hexp : ∀ v : Fin 4 → ℝ, dotProduct v (minkowskiMetric *ᵥ v) =
          v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2 := fun v => by
        simp only [dotProduct, Matrix.mulVec, minkowskiMetric, Matrix.diagonal_apply,
          Fin.sum_univ_four]
        norm_num
        ring
      rw [hexp, hexp] at hpres
      have hnorm_sq : 1 ≤ ((1 / ‖y‖) * y 0) ^ 2 + ((1 / ‖y‖) * y 1) ^ 2 := by
        have hmax : ‖y‖ = |y 0| ∨ ‖y‖ = |y 1| := by
          have hpi : ‖y‖ = max ‖y 0‖ ‖y 1‖ := le_antisymm
            ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i => by
              fin_cases i
              · exact le_max_left _ _
              · exact le_max_right _ _)
            (max_le (norm_le_pi_norm y 0) (norm_le_pi_norm y 1))
          rcases max_choice ‖y 0‖ ‖y 1‖ with h | h
          · left; rw [hpi, h, Real.norm_eq_abs]
          · right; rw [hpi, h, Real.norm_eq_abs]
        rcases hmax with h | h
        · have h0 : ((1 / ‖y‖) * y 0) ^ 2 = 1 := by
            rw [mul_pow, _root_.one_div_pow, one_div_mul_eq_div, div_eq_one_iff_eq (pow_ne_zero 2 hr.ne'),
              h, sq_abs]
          nlinarith [sq_nonneg ((1 / ‖y‖) * y 1)]
        · have h1 : ((1 / ‖y‖) * y 1) ^ 2 = 1 := by
            rw [mul_pow, _root_.one_div_pow, one_div_mul_eq_div, div_eq_one_iff_eq (pow_ne_zero 2 hr.ne'),
              h, sq_abs]
          nlinarith [sq_nonneg ((1 / ‖y‖) * y 0)]
      have hrhs : (![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] : Fin 4 → ℝ) 1 ^ 2 +
          (![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] : Fin 4 → ℝ) 2 ^ 2 +
          (![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] : Fin 4 → ℝ) 3 ^ 2 -
          (![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] : Fin 4 → ℝ) 0 ^ 2 =
          ((1 / ‖y‖) * y 0) ^ 2 + ((1 / ‖y‖) * y 1) ^ 2 := by
        simp
      rw [hpres, hrhs]
      exact hnorm_sq
  have hK_ne : (S ×ˢ Metric.closedBall gwCenter 1).Nonempty := by
    have h10 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by
      have := congrFun h 0
      norm_num at this
    have hu0 := hu_mem ![1, 0] h10
    exact ⟨(_, gwCenter), hu0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne
    ((hF₃_sm.continuousOn.mono hSU).norm)
  let B : ℝ := ‖F₃ p₀‖
  have hB_nn : 0 ≤ B := norm_nonneg _
  let C₀ : ℝ := ∫ k : Momentum, ‖b k‖
  let C₁ : ℝ := B * volume.real (Metric.closedBall gwCenter 1)
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hB_nn ENNReal.toReal_nonneg
  refine ⟨8 * max C₀ C₁, by positivity, fun y => ?_⟩
  have hsplit_phase : ∀ k : Momentum,
      a k * Complex.exp ((∑ μ : Fin 4, poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I) =
        b k * Complex.exp ((∑ μ : Fin 4,
          (lorentzAction Λ (![0, 0, y 0, y 1])) μ * gwMomentum4 k μ : ℝ) * Complex.I) := by
    intro k
    dsimp only [b]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have hlin : poincareEdgeParam g s y = x₀ + lorentzAction Λ (![0, 0, y 0, y 1]) := by
      unfold poincareEdgeParam x₀ lorentzAction
      have hvec : stdEdgeParam s y = ![s, s, 0, 0] + ![0, 0, y 0, y 1] := by
        ext μ; fin_cases μ <;> simp [stdEdgeParam]
      rw [hvec, Matrix.mulVec_add]
      ext μ; simp [Λ]; ring
    rw [hlin]
    have hsum : (∑ μ : Fin 4, (x₀ + lorentzAction Λ ![0, 0, y 0, y 1]) μ * gwMomentum4 k μ) =
        (∑ μ : Fin 4, x₀ μ * gwMomentum4 k μ) +
          (∑ μ : Fin 4, lorentzAction Λ ![0, 0, y 0, y 1] μ * gwMomentum4 k μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => by simp only [Pi.add_apply]; ring
    rw [hsum]
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit_phase)]
  have hbound0 : ‖∫ k : Momentum, b k * Complex.exp ((∑ μ : Fin 4,
      (lorentzAction Λ (![0, 0, y 0, y 1])) μ * gwMomentum4 k μ : ℝ) * Complex.I)‖ ≤ C₀ := by
    calc ‖∫ k : Momentum, b k * Complex.exp ((∑ μ : Fin 4,
            (lorentzAction Λ (![0, 0, y 0, y 1])) μ * gwMomentum4 k μ : ℝ) * Complex.I)‖
        ≤ ∫ k : Momentum, ‖b k * Complex.exp ((∑ μ : Fin 4,
            (lorentzAction Λ (![0, 0, y 0, y 1])) μ * gwMomentum4 k μ : ℝ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = C₀ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hy : ‖y‖ ≤ 1
  · have hden : (1 + ‖y‖) ^ 3 ≤ 8 := by
      calc (1 + ‖y‖) ^ 3 ≤ (1 + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 := by norm_num
    have hden_pos : 0 < (1 + ‖y‖) ^ 3 := by positivity
    rw [le_div_iff₀ hden_pos]
    calc ‖∫ k : Momentum, b k * Complex.exp ((∑ μ : Fin 4,
            (lorentzAction Λ (![0, 0, y 0, y 1])) μ * gwMomentum4 k μ : ℝ) * Complex.I)‖ *
            (1 + ‖y‖) ^ 3
        ≤ C₀ * 8 := mul_le_mul hbound0 hden hden_pos.le hC₀_nn
      _ ≤ 8 * max C₀ C₁ := by linarith [le_max_left C₀ C₁]
  · have hy_gt : 1 < ‖y‖ := lt_of_not_ge hy
    have hr : 0 < ‖y‖ := zero_lt_one.trans hy_gt
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hr
    let u : Fin 4 → ℝ := Λ.val *ᵥ ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]
    have huS : u ∈ S := hu_mem y hy_ne
    have hphase_r : ∀ k : Momentum,
        ∑ μ : Fin 4, (lorentzAction Λ ![0, 0, y 0, y 1]) μ * gwMomentum4 k μ =
          ‖y‖ * gwPhase u k := by
      intro k
      have hvec : lorentzAction Λ ![0, 0, y 0, y 1] = ‖y‖ • u := by
        unfold lorentzAction u
        have hv : (![0, 0, y 0, y 1] : Fin 4 → ℝ) =
            ‖y‖ • ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] := by
          ext μ; fin_cases μ <;> simp [hr.ne']
        rw [hv, Matrix.mulVec_smul]
      rw [hvec, Fin.sum_univ_four]
      unfold gwPhase gwMomentum4
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have heq_r : (∫ k : Momentum, b k * Complex.exp ((∑ μ : Fin 4,
          (lorentzAction Λ (![0, 0, y 0, y 1])) μ * gwMomentum4 k μ : ℝ) * Complex.I)) =
        ∫ k : Momentum, F₀ (u, k) * Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I) :=
      integral_congr_ae (Filter.Eventually.of_forall fun k => by dsimp only [F₀]; rw [hphase_r k])
    rw [heq_r]
    have hstep1 := gwIBPStep_integral u huS.2 ‖y‖ hr U hU_open
      (fun k hk => hSU ⟨huS, hk⟩) hU_sub F₀ hF₀_sm hF₀_sp
    have hstep2 := gwIBPStep_integral u huS.2 ‖y‖ hr U hU_open
      (fun k hk => hSU ⟨huS, hk⟩) hU_sub F₁ hF₁_sm hF₁_sp
    have hstep3 := gwIBPStep_integral u huS.2 ‖y‖ hr U hU_open
      (fun k hk => hSU ⟨huS, hk⟩) hU_sub F₂ hF₂_sm hF₂_sp
    rw [hstep1, hstep2, hstep3]
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Complex.norm_I, mul_one]
    have hF3_bound : ‖∫ k : Momentum, F₃ (u, k) *
        Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)‖ ≤ C₁ := by
      have hset : (∫ k : Momentum, F₃ (u, k) *
            Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)) =
          ∫ k in Metric.closedBall gwCenter 1, F₃ (u, k) *
            Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I) := by
        rw [← MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        dsimp only
        by_cases hk : k ∈ Metric.closedBall gwCenter 1
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk, show F₃ (u, k) = 0 from hF₃_sp u k hk, zero_mul]
      rw [hset]
      calc ‖∫ k in Metric.closedBall gwCenter 1, F₃ (u, k) *
              Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)‖
          ≤ ∫ k in Metric.closedBall gwCenter 1, ‖F₃ (u, k) *
              Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _k in Metric.closedBall gwCenter 1, B := by
            refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_closedBall_lt_top.ne))
              Metric.isClosed_closedBall.measurableSet ?_
            · have hcont : ContinuousOn (fun k => ‖F₃ (u, k) *
                  Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)‖)
                  (Metric.closedBall gwCenter 1) := by
                have h1 : ContinuousOn (fun k => F₃ (u, k)) (Metric.closedBall gwCenter 1) :=
                  hF₃_sm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
                    (fun k hk => hSU ⟨huS, hk⟩)
                have h2 : Continuous (fun k =>
                    Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)) := by
                  unfold gwPhase
                  exact Complex.continuous_exp.comp
                    ((Complex.continuous_ofReal.comp
                      (continuous_const.mul (continuous_const.mul
                        ((((continuous_const.mul continuous_norm).add
                          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).add
                          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).add
                          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))))).mul
                      continuous_const)
                exact (h1.mul h2.continuousOn).norm
              exact hcont.integrableOn_compact (isCompact_closedBall gwCenter 1)
            · intro k hk
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hp₀_max ⟨huS, hk⟩
        _ = C₁ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hden_pos : 0 < (1 + ‖y‖) ^ 3 := by positivity
    have hden_le : (1 + ‖y‖) ^ 3 ≤ 8 * ‖y‖ ^ 3 := by
      calc (1 + ‖y‖) ^ 3 ≤ (2 * ‖y‖) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 * ‖y‖ ^ 3 := by ring
    have hr3_pos : 0 < ‖y‖ ^ 3 := pow_pos hr 3
    have hmul : ‖y‖⁻¹ * (‖y‖⁻¹ * (‖y‖⁻¹ * ‖∫ k : Momentum, F₃ (u, k) *
        Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)‖)) ≤ C₁ / ‖y‖ ^ 3 := by
      have h1 : ‖y‖⁻¹ * (‖y‖⁻¹ * (‖y‖⁻¹ * ‖∫ k : Momentum, F₃ (u, k) *
          Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)‖)) =
          ‖∫ k : Momentum, F₃ (u, k) *
            Complex.exp ((‖y‖ * gwPhase u k : ℝ) * Complex.I)‖ / ‖y‖ ^ 3 := by
        rw [div_eq_mul_inv, pow_three, mul_inv, mul_inv]
        ring
      rw [h1]
      exact div_le_div_of_nonneg_right hF3_bound hr3_pos.le
    refine hmul.trans ?_
    rw [div_le_div_iff₀ hr3_pos hden_pos]
    calc C₁ * (1 + ‖y‖) ^ 3
        ≤ C₁ * (8 * ‖y‖ ^ 3) := mul_le_mul_of_nonneg_left hden_le hC₁_nn
      _ = (8 * C₁) * ‖y‖ ^ 3 := by ring
      _ ≤ (8 * max C₀ C₁) * ‖y‖ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right C₀ C₁]) hr3_pos.le

theorem empty_case_localized_vacuum_gw_admissible (m : ℝ) (hm : 0 < m) (G : ℝ) :
    AdmissiblePerturbation localizedVacuumGW ∧
    (∀ x μ, lorenzDiv localizedVacuumGW μ x = 0) ∧
    (∀ x a b, linEinstein localizedVacuumGW a b x =
      8 * Real.pi * G * classicalWaveStressEnergy m hm 0 x a b) ∧
    (∀ x a b, linEinstein localizedVacuumGW a b x = 0) ∧
    linRiemann localizedVacuumGW 2 0 3 0 0 ≠ 0 := by
  obtain ⟨hsm, hsym⟩ := localizedVacuumGW_smooth_and_symm
  have hharm : ∀ x μ, lorenzDiv localizedVacuumGW μ x = 0 :=
    fun x => (localizedVacuumGW_harmonic_and_einstein x).1
  have hric : ∀ x a b, linRicci localizedVacuumGW a b x = 0 :=
    fun x => (localizedVacuumGW_harmonic_and_einstein x).2.1
  have hein : ∀ x a b, linEinstein localizedVacuumGW a b x = 0 :=
    fun x => (localizedVacuumGW_harmonic_and_einstein x).2.2
  have hadm : AdmissiblePerturbation localizedVacuumGW := by
    refine ⟨hsm, hsym, fun g s => ?_, fun g => ?_⟩
    · have hgm_sm : ∀ c : Fin 4, ∀ k ∈ Metric.closedBall gwCenter 1,
          ContDiffAt ℝ ∞ (fun q => (gwMomentum4 q c : ℂ) * Complex.I) k := by
        intro c k hk
        have hk0 : k ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
          (norm_ge_one_of_mem_closedBall_gwCenter hk))
        have hc : ContDiffAt ℝ ∞ (fun q => gwMomentum4 q c) k := by
          fin_cases c
          · exact contDiffAt_const.mul (contDiffAt_norm ℝ hk0)
          · exact contDiffAt_const.mul (EuclideanSpace.proj (0 : Fin 3) : Momentum →L[ℝ] ℝ).contDiff.contDiffAt
          · exact contDiffAt_const.mul (EuclideanSpace.proj (1 : Fin 3) : Momentum →L[ℝ] ℝ).contDiff.contDiffAt
          · exact contDiffAt_const.mul (EuclideanSpace.proj (2 : Fin 3) : Momentum →L[ℝ] ℝ).contDiff.contDiffAt
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k hc).mul contDiffAt_const
      have h1 : ∀ a b c : Fin 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin 2 → ℝ,
          |pd c (fun z => localizedVacuumGW z a b) (poincareEdgeParam g s y)| ≤
            C / (1 + ‖y‖) ^ 2 := by
        intro a b c
        let amp : Momentum → ℂ := fun k =>
          ((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k c : ℂ) * Complex.I)
        have hsupp : ∀ k, k ∉ Metric.closedBall gwCenter 1 → amp k = 0 := fun k hk => by
          have h0 : gwBump k = 0 := gwBump.zero_of_le_dist (by
            change (1 : ℝ) ≤ dist k gwCenter
            exact le_of_lt (by simpa [Metric.mem_closedBall] using hk))
          simp [amp, h0]
        have hsmooth : ContDiff ℝ ∞ amp := by
          rw [contDiff_iff_contDiffAt]
          intro k
          by_cases hk : k ∈ Metric.closedBall gwCenter 1
          · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k
              (gwBump.contDiff.contDiffAt.mul (gwPolarization_contDiff a b).contDiffAt)).mul
              (hgm_sm c k hk)
          · have hev : amp =ᶠ[𝓝 k] fun _ => 0 := by
              filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
              exact hsupp q hq
            exact contDiffAt_const.congr_of_eventuallyEq hev
        obtain ⟨C, hC_nn, hC⟩ := gw_oscInt_plane_decay g s amp hsmooth hsupp
        refine ⟨C, hC_nn, fun y => ?_⟩
        rw [pd_localizedVacuumGW]
        have hle := (Complex.abs_re_le_norm _).trans (hC y)
        refine hle.trans ?_
        have h1y : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
        have hpow : (1 + ‖y‖) ^ 2 ≤ (1 + ‖y‖) ^ 3 := by nlinarith
        exact div_le_div_of_nonneg_left hC_nn (by positivity) hpow
      have h2 : ∀ a b c d : Fin 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin 2 → ℝ,
          |pd c (pd d (fun z => localizedVacuumGW z a b)) (poincareEdgeParam g s y)| ≤
            C / (1 + ‖y‖) ^ 3 := by
        intro a b c d
        let amp : Momentum → ℂ := fun k =>
          ((gwBump k * gwPolarization k a b : ℝ) : ℂ) * ((gwMomentum4 k d : ℂ) * Complex.I) *
            ((gwMomentum4 k c : ℂ) * Complex.I)
        have hsupp : ∀ k, k ∉ Metric.closedBall gwCenter 1 → amp k = 0 := fun k hk => by
          have h0 : gwBump k = 0 := gwBump.zero_of_le_dist (by
            change (1 : ℝ) ≤ dist k gwCenter
            exact le_of_lt (by simpa [Metric.mem_closedBall] using hk))
          simp [amp, h0]
        have hsmooth : ContDiff ℝ ∞ amp := by
          rw [contDiff_iff_contDiffAt]
          intro k
          by_cases hk : k ∈ Metric.closedBall gwCenter 1
          · exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp k
              (gwBump.contDiff.contDiffAt.mul (gwPolarization_contDiff a b).contDiffAt)).mul
              (hgm_sm d k hk)).mul (hgm_sm c k hk)
          · have hev : amp =ᶠ[𝓝 k] fun _ => 0 := by
              filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
              exact hsupp q hq
            exact contDiffAt_const.congr_of_eventuallyEq hev
        obtain ⟨C, hC_nn, hC⟩ := gw_oscInt_plane_decay g s amp hsmooth hsupp
        refine ⟨C, hC_nn, fun y => ?_⟩
        rw [pd2_localizedVacuumGW]
        exact (Complex.abs_re_le_norm _).trans (hC y)
      choose C₁ hC₁_nn hC₁ using h1
      choose C₂ hC₂_nn hC₂ using h2
      let C : ℝ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (C₁ a b c + ∑ d : Fin 4, C₂ a b c d)
      refine ⟨C, fun y a b c d => ⟨?_, ?_⟩⟩
      · have hle : C₁ a b c ≤ C := by
          have h3 : C₁ a b c ≤ C₁ a b c + ∑ d' : Fin 4, C₂ a b c d' :=
            le_add_of_nonneg_right (Finset.sum_nonneg fun d' _ => hC₂_nn a b c d')
          have h2' : C₁ a b c + ∑ d' : Fin 4, C₂ a b c d' ≤
              ∑ c' : Fin 4, (C₁ a b c' + ∑ d' : Fin 4, C₂ a b c' d') :=
            Finset.single_le_sum (fun c' _ => add_nonneg (hC₁_nn a b c')
              (Finset.sum_nonneg fun d' _ => hC₂_nn a b c' d')) (Finset.mem_univ c)
          have h1' : (∑ c' : Fin 4, (C₁ a b c' + ∑ d' : Fin 4, C₂ a b c' d')) ≤
              ∑ b' : Fin 4, ∑ c' : Fin 4, (C₁ a b' c' + ∑ d' : Fin 4, C₂ a b' c' d') :=
            Finset.single_le_sum (fun b' _ => Finset.sum_nonneg fun c' _ =>
              add_nonneg (hC₁_nn a b' c') (Finset.sum_nonneg fun d' _ => hC₂_nn a b' c' d'))
              (Finset.mem_univ b)
          have h0' : (∑ b' : Fin 4, ∑ c' : Fin 4, (C₁ a b' c' + ∑ d' : Fin 4, C₂ a b' c' d')) ≤ C :=
            Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ =>
              Finset.sum_nonneg fun c' _ => add_nonneg (hC₁_nn a' b' c')
                (Finset.sum_nonneg fun d' _ => hC₂_nn a' b' c' d')) (Finset.mem_univ a)
          exact h3.trans (h2'.trans (h1'.trans h0'))
        exact (hC₁ a b c y).trans (div_le_div_of_nonneg_right hle (by positivity))
      · have hle : C₂ a b c d ≤ C := by
          have h4 : C₂ a b c d ≤ ∑ d' : Fin 4, C₂ a b c d' :=
            Finset.single_le_sum (fun d' _ => hC₂_nn a b c d') (Finset.mem_univ d)
          have h3 : (∑ d' : Fin 4, C₂ a b c d') ≤ C₁ a b c + ∑ d' : Fin 4, C₂ a b c d' :=
            le_add_of_nonneg_left (hC₁_nn a b c)
          have h2' : C₁ a b c + ∑ d' : Fin 4, C₂ a b c d' ≤
              ∑ c' : Fin 4, (C₁ a b c' + ∑ d' : Fin 4, C₂ a b c' d') :=
            Finset.single_le_sum (fun c' _ => add_nonneg (hC₁_nn a b c')
              (Finset.sum_nonneg fun d' _ => hC₂_nn a b c' d')) (Finset.mem_univ c)
          have h1' : (∑ c' : Fin 4, (C₁ a b c' + ∑ d' : Fin 4, C₂ a b c' d')) ≤
              ∑ b' : Fin 4, ∑ c' : Fin 4, (C₁ a b' c' + ∑ d' : Fin 4, C₂ a b' c' d') :=
            Finset.single_le_sum (fun b' _ => Finset.sum_nonneg fun c' _ =>
              add_nonneg (hC₁_nn a b' c') (Finset.sum_nonneg fun d' _ => hC₂_nn a b' c' d'))
              (Finset.mem_univ b)
          have h0' : (∑ b' : Fin 4, ∑ c' : Fin 4, (C₁ a b' c' + ∑ d' : Fin 4, C₂ a b' c' d')) ≤ C :=
            Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ =>
              Finset.sum_nonneg fun c' _ => add_nonneg (hC₁_nn a' b' c')
                (Finset.sum_nonneg fun d' _ => hC₂_nn a' b' c' d')) (Finset.mem_univ a)
          exact h4.trans (h3.trans (h2'.trans (h1'.trans h0')))
        exact (hC₂ a b c d y).trans (div_le_div_of_nonneg_right hle (by positivity))
    · have hz : (fun z : ℝ × (Fin 2 → ℝ) =>
          quad (linRicciMatrix localizedVacuumGW (poincareEdgeParam g z.1 z.2))
            (poincareNullDir g) (poincareNullDir g)) = fun _ => 0 := by
        funext z
        unfold quad linRicciMatrix
        simp [hric, dotProduct, Matrix.mulVec]
      rw [hz]
      exact integrable_zero _ _ _
  refine ⟨hadm, hharm, fun x a b => ?_, hein, localizedVacuumGW_riemann_2030_ne_zero⟩
  rw [hein x a b, classicalWaveStressEnergy_zero, mul_zero]

theorem empty_case_round4_ttPlaneWave_vacuum (m : ℝ) (hm : 0 < m) (G : ℝ)
    (A k : ℝ) (hA : A ≠ 0) (hk : k ≠ 0) :
    let h := ttPlaneWave (fun u => A * Real.cos (k * u)) (fun _ => 0)
    Smooth Set.univ h ∧
    (∀ x, (h x)ᵀ = h x) ∧
    (∀ x μ, lorenzDiv h μ x = 0) ∧
    (∀ x a b, linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm 0 x a b) ∧
    linRiemann h 1 0 1 0 0 ≠ 0 ∧
    ¬ AdmissiblePerturbation h := by
  intro h
  let fPlus : ℝ → ℝ := fun u => A * Real.cos (k * u)
  have hfP : ContDiff ℝ ∞ fPlus :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hfC : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hh : Smooth Set.univ h := smooth_ttPlaneWave hfP hfC
  have hsymm : ∀ x, (h x)ᵀ = h x := ttPlaneWave_symm fPlus (fun _ => 0)
  have hharm : ∀ x μ, lorenzDiv h μ x = 0 :=
    fun x => (ttPlaneWave_tt_and_harmonic hfP hfC x).2.2.2.2
  have hdf : ∀ u, deriv fPlus u = -(A * k * Real.sin (k * u)) := fun u => by
    have h1 : HasDerivAt (fun t => k * t) (k * 1) u := (hasDerivAt_id u).const_mul k
    have h2 := (h1.cos).const_mul A
    rw [h2.deriv]; ring
  have hddf : ∀ u, deriv (deriv fPlus) u = -(A * k ^ 2 * Real.cos (k * u)) := fun u => by
    have hfun : deriv fPlus = fun t => -(A * k * Real.sin (k * t)) := funext hdf
    rw [hfun]
    have h1 : HasDerivAt (fun t => k * t) (k * 1) u := (hasDerivAt_id u).const_mul k
    have h2 := ((h1.sin).const_mul (A * k)).fun_neg
    rw [h2.deriv]; ring
  have h11 : (fun y => h y 1 1) = fun y => fPlus (1 * y 0 - y 3) := by
    funext y
    simp [h, ttPlaneWave, plusPol, crossPol, fPlus]
  have hpd2_11 : ∀ x : Fin 4 → ℝ,
      pd 0 (pd 0 (fun y => h y 1 1)) x = -(A * k ^ 2 * Real.cos (k * (x 0 - x 3))) := fun x => by
    rw [h11, pd2_wavePhase 1 hfP 0 0 x]
    simp [hddf]
  have hein : ∀ x a b, linEinstein h a b x =
      8 * Real.pi * G * classicalWaveStressEnergy m hm 0 x a b := by
    intro x a b
    rw [classicalWaveStressEnergy_zero, mul_zero]
    have hd1 := hasDerivAt_einsteinMatrix_perturbed isOpen_univ hh (fun y _ => hsymm y)
      (mem_univ x) a b
    have hd2 := (ttPlaneWave_linearized_vacuum_einstein hfP hfC x a b).2
    exact hd1.unique hd2
  have hriem : linRiemann h 1 0 1 0 0 ≠ 0 := by
    have hsp : ∀ y ∈ (Set.univ : Set (Fin 4 → ℝ)), ∀ μ : Fin 4, h y 0 μ = 0 :=
      fun y _ => (ttPlaneWave_tt_and_harmonic hfP hfC y).1
    have hd1 := hasDerivAt_riemann_perturbed isOpen_univ hh (fun y _ => hsymm y)
      (mem_univ 0) 1 0 1 0
    have hd2 := (hasDerivAt_tt_tidal_riemann isOpen_univ hh (fun y _ => hsymm y) hsp
      (mem_univ 0) (i := 1) (j := 1) (by decide)).1
    have heq := hd1.unique hd2
    rw [heq, hpd2_11 0]
    simp only [Pi.zero_apply, sub_self, mul_zero, Real.cos_zero, mul_one]
    have hprod : -(1 / 2 : ℝ) * -(A * k ^ 2) = (1 / 2 : ℝ) * A * k ^ 2 := by ring
    rw [hprod]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA) (pow_ne_zero 2 hk)
  have hnot_adm : ¬ AdmissiblePerturbation h := by
    intro hadm
    obtain ⟨C, hC⟩ := hadm.plane_deriv_decay (1 : PoincareCover) 0
    have hAk2 : 0 < |A| * k ^ 2 := mul_pos (abs_pos.mpr hA) (sq_pos_of_ne_zero hk)
    let R : ℝ := max 0 (|C| / (|A| * k ^ 2))
    have hR_nn : 0 ≤ R := le_max_left _ _
    let y : Fin 2 → ℝ := ![R, 0]
    have hy_norm : ‖y‖ = R := by
      have h1 : ‖y‖ = max ‖y 0‖ ‖y 1‖ := le_antisymm
        ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i => by
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _)
        (max_le (norm_le_pi_norm y 0) (norm_le_pi_norm y 1))
      rw [h1]
      simp [y, Real.norm_eq_abs, abs_of_nonneg hR_nn, hR_nn]
    have hedge : poincareEdgeParam (1 : PoincareCover) 0 y = ![0, 0, R, 0] := by
      unfold poincareEdgeParam stdEdgeParam lorentzAction
      have h1 : (1 : PoincareCover).1 = 0 := rfl
      have h2 : sl2c_to_lorentz (1 : PoincareCover).2 = 1 := map_one sl2c_to_lorentz
      rw [h1, h2]
      ext μ
      fin_cases μ <;> simp [y]
    have hbd := (hC y 1 1 0 0).2
    rw [hedge, hpd2_11, hy_norm] at hbd
    simp only [Matrix.cons_val_zero, Matrix.cons_val, sub_self, mul_zero, Real.cos_zero,
      mul_one, abs_neg, abs_mul, abs_pow, sq_abs] at hbd
    have h1R : 1 + R ≤ (1 + R) ^ 3 := by nlinarith [sq_nonneg R, sq_nonneg (1 + R)]
    have hR_ge : |C| / (|A| * k ^ 2) ≤ R := le_max_right _ _
    have hC_lt : C < (|A| * k ^ 2) * (1 + R) ^ 3 := by
      have h1 : |C| ≤ (|A| * k ^ 2) * R := ((div_le_iff₀ hAk2).mp hR_ge).trans_eq (mul_comm _ _)
      have h2 : C ≤ |C| := le_abs_self C
      nlinarith
    have hbd' := (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + R) ^ 3)).mp hbd
    linarith
  exact ⟨hh, hsymm, hharm, hein, hriem, hnot_adm⟩

theorem nonzero_wave_admissible_einstein_solution_unit_witness :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x, classicalWave 1 one_pos f x ≠ 0) ∧
      (∃ x, 0 < classicalWaveStressEnergy 1 one_pos f x 0 0) ∧
      AdmissiblePerturbation h ∧
      (∀ x μ, lorenzDiv h μ x = 0) ∧
      (∀ x a b, linEinstein h a b x = 8 * Real.pi * classicalWaveStressEnergy 1 one_pos f x a b) ∧
      (∃ x, 0 < linEinstein h 0 0 x) ∧
      (∃ x, h x ≠ 0) := by
  obtain ⟨f, h, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_nonzero_wave_admissible_einstein_solution 1 one_pos 1 one_pos
  exact ⟨f, h, h1, h2, h3, h4, h5, fun x a b => by simpa only [mul_one] using h6 x a b, h7, h8⟩

theorem empty_case_localized_vacuum_gw_unit_witness :
    AdmissiblePerturbation localizedVacuumGW ∧
    (∀ x μ, lorenzDiv localizedVacuumGW μ x = 0) ∧
    (∀ x a b, linEinstein localizedVacuumGW a b x =
      8 * Real.pi * classicalWaveStressEnergy 1 one_pos 0 x a b) ∧
    linRiemann localizedVacuumGW 2 0 3 0 0 ≠ 0 := by
  obtain ⟨h1, h2, h3, -, h5⟩ := empty_case_localized_vacuum_gw_admissible 1 one_pos 1
  exact ⟨h1, h2, fun x a b => by simpa only [mul_one] using h3 x a b, h5⟩

theorem empty_case_round4_ttPlaneWave_unit_witness :
    let h := ttPlaneWave (fun u => Real.cos u) (fun _ => 0)
    Smooth Set.univ h ∧
    (∀ x μ, lorenzDiv h μ x = 0) ∧
    (∀ x a b, linEinstein h a b x = 8 * Real.pi * classicalWaveStressEnergy 1 one_pos 0 x a b) ∧
    linRiemann h 1 0 1 0 0 ≠ 0 ∧
    ¬ AdmissiblePerturbation h := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ :=
    empty_case_round4_ttPlaneWave_vacuum 1 one_pos 1 1 1 one_ne_zero one_ne_zero
  have heq : ttPlaneWave (fun u => 1 * Real.cos (1 * u)) (fun _ => 0) =
      ttPlaneWave (fun u => Real.cos u) (fun _ => 0) := by
    congr 1; funext u; simp
  rw [heq] at h1 h3 h4 h5 h6
  exact ⟨h1, h3, fun x a b => by simpa only [mul_one] using h4 x a b, h5, h6⟩

assert_pure_kernel AdmissiblePerturbation
assert_pure_kernel classicalWave
assert_pure_kernel classicalWaveStressEnergy
assert_pure_kernel gravitySolution
assert_pure_kernel localizedVacuumGW

assert_no_sorry momentum_sum_lorentzInner_le
assert_pure_kernel momentum_sum_lorentzInner_le
assert_statement_coupled momentum_sum_lorentzInner_le
  [lorentzInner, waveMomentum4]

assert_no_sorry momentum_diff_lorentzInner_ge
assert_pure_kernel momentum_diff_lorentzInner_ge
assert_statement_coupled momentum_diff_lorentzInner_ge
  [lorentzInner, onShellEnergy, waveMomentum4]

assert_no_sorry kernelMinus_conserved
assert_pure_kernel kernelMinus_conserved
assert_statement_coupled kernelMinus_conserved
  [minkowskiMat, waveMomentum4, kernelMinus]

assert_no_sorry kernelPlus_conserved
assert_pure_kernel kernelPlus_conserved
assert_statement_coupled kernelPlus_conserved
  [minkowskiMat, waveMomentum4, kernelPlus]

assert_no_sorry classicalWaveStressEnergy_eq_momentum_double_integral
assert_pure_kernel classicalWaveStressEnergy_eq_momentum_double_integral
assert_statement_coupled classicalWaveStressEnergy_eq_momentum_double_integral
  [classicalWaveStressEnergy, massShellRestrictionFn, massShellMeasure,
    waveMomentum4, kernelMinus, kernelPlus]

assert_no_sorry gravitySolution_smooth_and_symm
assert_pure_kernel gravitySolution_smooth_and_symm
assert_statement_coupled gravitySolution_smooth_and_symm
  [Smooth, gravitySolution]

assert_no_sorry gravitySolution_harmonic_gauge
assert_pure_kernel gravitySolution_harmonic_gauge
assert_statement_coupled gravitySolution_harmonic_gauge
  [lorenzDiv, gravitySolution]

assert_no_sorry gravitySolution_linearized_einstein
assert_pure_kernel gravitySolution_linearized_einstein
assert_statement_coupled gravitySolution_linearized_einstein
  [linEinstein, gravitySolution, classicalWaveStressEnergy]

assert_no_sorry gravitySolution_poincare_covariant
assert_pure_kernel gravitySolution_poincare_covariant
assert_statement_coupled gravitySolution_poincare_covariant
  [sl2c_to_lorentz, lorentzAction, poincareActTestFn, gravitySolution]

assert_no_sorry gravitySolution_spatial_decay
assert_pure_kernel gravitySolution_spatial_decay
assert_statement_coupled gravitySolution_spatial_decay
  [pd, gravitySolution]

assert_no_sorry gravitySolution_admissible
assert_pure_kernel gravitySolution_admissible
assert_statement_coupled gravitySolution_admissible
  [AdmissiblePerturbation, gravitySolution]

assert_no_sorry exists_admissible_linearized_einstein_solution
assert_pure_kernel exists_admissible_linearized_einstein_solution
assert_statement_coupled exists_admissible_linearized_einstein_solution
  [AdmissiblePerturbation, lorenzDiv, linEinstein, classicalWaveStressEnergy]

assert_no_sorry gravitySolution_nonzero_of_onshell_nonzero
assert_pure_kernel gravitySolution_nonzero_of_onshell_nonzero
assert_statement_coupled gravitySolution_nonzero_of_onshell_nonzero
  [massShellRestrictionFn, classicalWave, classicalWaveStressEnergy,
    linEinstein, gravitySolution]

assert_no_sorry exists_nonzero_wave_admissible_einstein_solution
assert_pure_kernel exists_nonzero_wave_admissible_einstein_solution
assert_statement_coupled exists_nonzero_wave_admissible_einstein_solution
  [classicalWave, classicalWaveStressEnergy, AdmissiblePerturbation,
    lorenzDiv, linEinstein]

assert_no_sorry empty_case_localized_vacuum_gw_admissible
assert_pure_kernel empty_case_localized_vacuum_gw_admissible
assert_statement_coupled empty_case_localized_vacuum_gw_admissible
  [AdmissiblePerturbation, localizedVacuumGW, lorenzDiv, linEinstein,
    classicalWaveStressEnergy, linRiemann]

assert_no_sorry empty_case_round4_ttPlaneWave_vacuum
assert_pure_kernel empty_case_round4_ttPlaneWave_vacuum
assert_statement_coupled empty_case_round4_ttPlaneWave_vacuum
  [ttPlaneWave, Smooth, lorenzDiv, linEinstein,
    classicalWaveStressEnergy, linRiemann, AdmissiblePerturbation]

assert_no_sorry nonzero_wave_admissible_einstein_solution_unit_witness
assert_pure_kernel nonzero_wave_admissible_einstein_solution_unit_witness
assert_statement_coupled nonzero_wave_admissible_einstein_solution_unit_witness
  [classicalWave, classicalWaveStressEnergy, AdmissiblePerturbation,
    lorenzDiv, linEinstein]

assert_no_sorry empty_case_localized_vacuum_gw_unit_witness
assert_pure_kernel empty_case_localized_vacuum_gw_unit_witness
assert_statement_coupled empty_case_localized_vacuum_gw_unit_witness
  [AdmissiblePerturbation, localizedVacuumGW, lorenzDiv, linEinstein,
    classicalWaveStressEnergy, linRiemann]

assert_no_sorry empty_case_round4_ttPlaneWave_unit_witness
assert_pure_kernel empty_case_round4_ttPlaneWave_unit_witness
assert_statement_coupled empty_case_round4_ttPlaneWave_unit_witness
  [ttPlaneWave, Smooth, lorenzDiv, linEinstein,
    classicalWaveStressEnergy, linRiemann, AdmissiblePerturbation]

end PhysProof.LinearizedEinsteinExistence
