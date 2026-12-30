import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.QFT.FreeField.PauliJordan
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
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

private theorem integrable_inv_norm_sq_ball :
    Integrable (fun u : Momentum => if ‖u‖ < 1 then (‖u‖ ^ 2)⁻¹ else (0 : ℝ)) volume := by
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
  · simp [Metric.mem_ball, dist_zero_right, hu]
  · simp [Metric.mem_ball, dist_zero_right, hu]

private theorem integrable_inv_sub_norm_sq_mul_prod (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n₁ n₂ : ℕ) :
    Integrable (fun pq : Momentum × Momentum =>
      (‖pq.1 - pq.2‖ ^ 2)⁻¹ *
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

private theorem traceReversedMinus_amp_moment_integrable (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (a b : Fin 4) (n : ℕ) :
    Integrable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ ^ n *
        ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          ((kernelMinus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let C : ℝ := 4 * (2 * Real.pi) ^ 2 / (2 * Real.pi * m) ^ 2 * (4 * Real.pi / m) ^ n
  have hC_nn : 0 ≤ C := by positivity
  have hmeas : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ ^ n *
        ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          ((kernelMinus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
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
        ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          ((kernelPlus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let C : ℝ := (4 * (2 * Real.pi) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)) * (4 * Real.pi / m) ^ n
  have hmeas : AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ ^ n *
        ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          ((kernelPlus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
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
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          ((kernelMinus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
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
    simpa only [pow_zero, one_mul] using traceReversedMinus_amp_moment_integrable m hm f a b 0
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
  unfold traceReversedMinus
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
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          ((kernelPlus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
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
    simpa only [pow_zero, one_mul] using traceReversedPlus_amp_moment_integrable m hm f a b 0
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
  unfold traceReversedPlus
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
    AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        ((kernelMinus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ))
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
    AEStronglyMeasurable (fun pq : Momentum × Momentum =>
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        ((kernelPlus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ))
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
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          ((kernelMinus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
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
      ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        ((kernelMinus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
    simpa only [pow_zero, one_mul] using traceReversedMinus_amp_moment_integrable m hm f a b 0
  have hA1 : Integrable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2‖ *
      ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        ((kernelMinus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
    simpa only [pow_one] using traceReversedMinus_amp_moment_integrable m hm f a b 1
  have hfun : (fun y => traceReversedMinus m hm G f y a b) =
      fun y => (16 * G) * (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          ((kernelMinus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
        Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re := funext (traceReversedMinus_apply_eq_oscInt m hm G f a b)
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
      (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          ((kernelMinus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
        Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re) x :=
    (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt _ _ hK hA hA0 hA1 x)).differentiableAt
  rw [hfun, pd_const_mul _ hdiff, pd_oscInt_re _ _ hK hA hA0 hA1 c x]

private theorem pd_traceReversedPlus (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (c a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun y => traceReversedPlus m hm G f y a b) x =
      16 * G * (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          ((kernelPlus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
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
      ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        ((kernelPlus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
    simpa only [pow_zero, one_mul] using traceReversedPlus_amp_moment_integrable m hm f a b 0
  have hA1 : Integrable (fun pq : Momentum × Momentum =>
      ‖waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2‖ *
      ‖(starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        ((kernelPlus m hm pq.1 pq.2 a b /
          lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
            (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)‖) μ2 := by
    simpa only [pow_one] using traceReversedPlus_amp_moment_integrable m hm f a b 1
  have hfun : (fun y => traceReversedPlus m hm G f y a b) =
      fun y => (16 * G) * (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          ((kernelPlus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
        Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re := funext (traceReversedPlus_apply_eq_oscInt m hm G f a b)
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
      (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          ((kernelPlus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
        Complex.exp ((∑ μ : Fin 4,
          y μ * (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) μ : ℝ) * Complex.I)
        ∂μ2).re) x :=
    (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_oscInt _ _ hK hA hA0 hA1 x)).differentiableAt
  rw [hfun, pd_const_mul _ hdiff, pd_oscInt_re _ _ hK hA hA0 hA1 c x]

private theorem pd2_traceReversedMinus (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (c d a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (pd d (fun y => traceReversedMinus m hm G f y a b)) x =
      16 * G * (∫ pq : Momentum × Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          ((kernelMinus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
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
    ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      massShellRestrictionFn m hm f pq.2 *
      ((kernelMinus m hm pq.1 pq.2 a b /
        lorentzInner (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 - waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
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
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          ((kernelPlus m hm pq.1 pq.2 a b /
            lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
              (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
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
    ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
      ((kernelPlus m hm pq.1 pq.2 a b /
        lorentzInner (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2)
          (waveMomentum4 m hm pq.1 + waveMomentum4 m hm pq.2) : ℝ) : ℂ)) *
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
    simp_rw [pd_traceReversedMinus]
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
        simpa only [pow_one] using traceReversedMinus_amp_moment_integrable m hm f a μ 1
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
    simp_rw [pd_traceReversedPlus]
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
        simpa only [pow_one] using traceReversedPlus_amp_moment_integrable m hm f a μ 1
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
    simp_rw [pd2_traceReversedMinus]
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
    simp_rw [pd2_traceReversedPlus]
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

theorem gravitySolution_poincare_covariant (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (g : PoincareCover) (x : Fin 4 → ℝ) :
    (sl2c_to_lorentz g.2).valᵀ *
        gravitySolution m hm G f (lorentzAction (sl2c_to_lorentz g.2) x + g.1) *
        (sl2c_to_lorentz g.2).val =
      gravitySolution m hm G (poincareActTestFn g⁻¹ f) x := by
  sorry

theorem gravitySolution_spatial_decay (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    ∃ C : ℝ, ∀ (x : Fin 4 → ℝ), x 0 = 0 → ∀ a b c d : Fin 4,
      |gravitySolution m hm G f x a b| ≤ C / (1 + ‖x‖) ∧
      |pd c (fun z => gravitySolution m hm G f z a b) x| ≤ C / (1 + ‖x‖) ^ 2 ∧
      |pd c (pd d (fun z => gravitySolution m hm G f z a b)) x| ≤ C / (1 + ‖x‖) ^ 3 := by
  sorry

theorem gravitySolution_admissible (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    AdmissiblePerturbation (gravitySolution m hm G f) := by
  sorry

theorem exists_admissible_linearized_einstein_solution (m : ℝ) (hm : 0 < m)
    (G : ℝ) (f : SchwartzSpace4) :
    ∃ h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      AdmissiblePerturbation h ∧
      (∀ x μ, lorenzDiv h μ x = 0) ∧
      (∀ x a b, linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) := by
  sorry

private theorem integral_massShell_eq_volume (m : ℝ) (hm : 0 < m) (g : Momentum → ℂ) :
    (∫ p : Momentum, g p ∂(massShellMeasure m hm)) =
      ∫ p : Momentum, ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * g p := by
  unfold massShellMeasure
  have hm_meas : Measurable (fun p : Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    Measurable.ennreal_ofReal (measurable_const.div
      (measurable_const.mul (onShellEnergy_contDiff m hm).continuous.measurable))
  rw [integral_withDensity_eq_integral_toReal_smul hm_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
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
          dsimp only [x, F]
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
          dsimp only [x, F]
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
  fin_cases b <;>
    (simp [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, gwMomentum4, gwPolarization,
      gwVecU, gwVecV]; try ring)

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

end PhysProof.LinearizedEinsteinExistence
