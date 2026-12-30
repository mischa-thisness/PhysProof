import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.QFT.FreeField.PauliJordan
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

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

theorem momentum_sum_lorentzInner_le (m : ℝ) (hm : 0 < m) (p q : Momentum) :
    lorentzInner (waveMomentum4 m hm p + waveMomentum4 m hm q)
      (waveMomentum4 m hm p + waveMomentum4 m hm q) ≤
      -(4 * (2 * Real.pi * m) ^ 2) := by
  sorry

theorem momentum_diff_lorentzInner_ge (m : ℝ) (hm : 0 < m) (p q : Momentum) :
    (2 * Real.pi * m) ^ 2 * ‖p - q‖ ^ 2 ≤
      onShellEnergy m hm p * onShellEnergy m hm q *
        lorentzInner (waveMomentum4 m hm p - waveMomentum4 m hm q)
          (waveMomentum4 m hm p - waveMomentum4 m hm q) := by
  sorry

theorem kernelMinus_conserved (m : ℝ) (hm : 0 < m) (p q : Momentum) (b : Fin 4) :
    ∑ a : Fin 4, minkowskiMat a a *
      (waveMomentum4 m hm p a - waveMomentum4 m hm q a) * kernelMinus m hm p q a b = 0 := by
  sorry

theorem kernelPlus_conserved (m : ℝ) (hm : 0 < m) (p q : Momentum) (b : Fin 4) :
    ∑ a : Fin 4, minkowskiMat a a *
      (waveMomentum4 m hm p a + waveMomentum4 m hm q a) * kernelPlus m hm p q a b = 0 := by
  sorry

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
  sorry

theorem gravitySolution_smooth_and_symm (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    Smooth Set.univ (gravitySolution m hm G f) ∧
      ∀ x, (gravitySolution m hm G f x)ᵀ = gravitySolution m hm G f x := by
  sorry

theorem gravitySolution_harmonic_gauge (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    lorenzDiv (gravitySolution m hm G f) μ x = 0 := by
  sorry

theorem gravitySolution_linearized_einstein (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    linEinstein (gravitySolution m hm G f) a b x =
      8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b := by
  sorry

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

theorem gravitySolution_nonzero_of_onshell_nonzero (m : ℝ) (hm : 0 < m)
    (G : ℝ) (hG : 0 < G) (f : SchwartzSpace4) (hf : massShellRestrictionFn m hm f ≠ 0) :
    (∃ x, classicalWave m hm f x ≠ 0) ∧
    (∃ x, 0 < classicalWaveStressEnergy m hm f x 0 0) ∧
    (∃ x, 0 < linEinstein (gravitySolution m hm G f) 0 0 x) ∧
    (∃ x, gravitySolution m hm G f x ≠ 0) := by
  sorry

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
  sorry

theorem empty_case_localized_vacuum_gw_admissible (m : ℝ) (hm : 0 < m) (G : ℝ) :
    AdmissiblePerturbation localizedVacuumGW ∧
    (∀ x μ, lorenzDiv localizedVacuumGW μ x = 0) ∧
    (∀ x a b, linEinstein localizedVacuumGW a b x =
      8 * Real.pi * G * classicalWaveStressEnergy m hm 0 x a b) ∧
    (∀ x a b, linEinstein localizedVacuumGW a b x = 0) ∧
    linRiemann localizedVacuumGW 2 0 3 0 0 ≠ 0 := by
  sorry

theorem empty_case_round4_ttPlaneWave_vacuum (m : ℝ) (hm : 0 < m) (G : ℝ)
    (A k : ℝ) (hA : A ≠ 0) (hk : k ≠ 0) :
    let h := ttPlaneWave (fun u => A * Real.cos (k * u)) (fun _ => 0)
    Smooth Set.univ h ∧
    (∀ x, (h x)ᵀ = h x) ∧
    (∀ x μ, lorenzDiv h μ x = 0) ∧
    (∀ x a b, linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm 0 x a b) ∧
    linRiemann h 1 0 1 0 0 ≠ 0 ∧
    ¬ AdmissiblePerturbation h := by
  sorry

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
  sorry

theorem empty_case_localized_vacuum_gw_unit_witness :
    AdmissiblePerturbation localizedVacuumGW ∧
    (∀ x μ, lorenzDiv localizedVacuumGW μ x = 0) ∧
    (∀ x a b, linEinstein localizedVacuumGW a b x =
      8 * Real.pi * classicalWaveStressEnergy 1 one_pos 0 x a b) ∧
    linRiemann localizedVacuumGW 2 0 3 0 0 ≠ 0 := by
  sorry

theorem empty_case_round4_ttPlaneWave_unit_witness :
    let h := ttPlaneWave (fun u => Real.cos u) (fun _ => 0)
    Smooth Set.univ h ∧
    (∀ x μ, lorenzDiv h μ x = 0) ∧
    (∀ x a b, linEinstein h a b x = 8 * Real.pi * classicalWaveStressEnergy 1 one_pos 0 x a b) ∧
    linRiemann h 1 0 1 0 0 ≠ 0 ∧
    ¬ AdmissiblePerturbation h := by
  sorry

assert_pure_kernel AdmissiblePerturbation
assert_pure_kernel classicalWave
assert_pure_kernel classicalWaveStressEnergy
assert_pure_kernel gravitySolution
assert_pure_kernel localizedVacuumGW

end PhysProof.LinearizedEinsteinExistence
