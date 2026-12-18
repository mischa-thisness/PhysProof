import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import PhysProof.Physics.Quantum.BuzekHillery
import PhysProof.Validation.QuantumCloningTest
import PhysProof.Util.AssertPureKernel

/-! Phase Covariant Cloning — `QuantumCloningTest.lean` cites the optimal phase-covariant `1→M` fidelity for odd `M`, `phaseCovariantFidelityOdd M = 1/2 + (M+1)/(4M)`. -/

set_option linter.style.longLine false

namespace PhysProof.Quantum.PhaseCovariantCloning

open Matrix

noncomputable def pcOutput (a b : ℂ) : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  ![![![0, a], ![a, b]], ![![a, b], ![b, 0]]]

noncomputable def wState : Fin 2 → Fin 2 → Fin 2 → ℂ := pcOutput 1 0

noncomputable def wBarState : Fin 2 → Fin 2 → Fin 2 → ℂ := pcOutput 0 1

noncomputable def marginal1 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (1 / 3 : ℂ) * ∑ q : Fin 2, ∑ r : Fin 2,
    pcOutput a b i q r * (starRingEnd ℂ) (pcOutput a b j q r)

noncomputable def marginal2 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (1 / 3 : ℂ) * ∑ p : Fin 2, ∑ r : Fin 2,
    pcOutput a b p i r * (starRingEnd ℂ) (pcOutput a b p j r)

noncomputable def marginal3 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (1 / 3 : ℂ) * ∑ p : Fin 2, ∑ q : Fin 2,
    pcOutput a b p q i * (starRingEnd ℂ) (pcOutput a b p q j)

noncomputable def qform (ρ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (starRingEnd ℂ) (![a, b] i) * ρ i j * ![a, b] j

example (a b : ℂ) : pcOutput a b 0 0 0 = 0 := by simp [pcOutput]
example (a b : ℂ) : pcOutput a b 1 0 0 = a := by simp [pcOutput]
example (a b : ℂ) : pcOutput a b 0 1 1 = b := by simp [pcOutput]
example (a b : ℂ) : pcOutput a b 1 1 1 = 0 := by simp [pcOutput]

theorem inputProjector_eq_vecMulVec (a b : ℂ) :
    BuzekHillery.inputProjector a b = Matrix.vecMulVec ![a, b] (star ![a, b]) := rfl

theorem pcOutput_eq_add (a b : ℂ) : pcOutput a b = a • wState + b • wBarState := by
  funext p q r
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [pcOutput, wState, wBarState]

theorem pcOutput_inner (a b a' b' : ℂ) :
    (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
      (starRingEnd ℂ) (pcOutput a b p q r) * pcOutput a' b' p q r) =
    3 * ((starRingEnd ℂ) a * a' + (starRingEnd ℂ) b * b') := by
  simp only [pcOutput, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero]
  ring

theorem wState_orthogonal_wBarState :
    (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
      (starRingEnd ℂ) (wState p q r) * wBarState p q r) = 0 := by
  rw [wState, wBarState, pcOutput_inner]; simp

theorem wState_norm :
    (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
      (starRingEnd ℂ) (wState p q r) * wState p q r) = 3 := by
  rw [wState, pcOutput_inner]; simp

theorem wBarState_norm :
    (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
      (starRingEnd ℂ) (wBarState p q r) * wBarState p q r) = 3 := by
  rw [wBarState, pcOutput_inner]; simp

theorem pcOutput_norm {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) :
    (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
      (starRingEnd ℂ) (pcOutput a b p q r) * pcOutput a b p q r) = 3 := by
  rw [pcOutput_inner]
  linear_combination (3 : ℂ) * BuzekHillery.unit_input_bridge h

theorem marginal1_eq_marginal2 (a b : ℂ) : marginal1 a b = marginal2 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [marginal1, marginal2, pcOutput, Fin.sum_univ_two]

theorem marginal1_eq_marginal3 (a b : ℂ) : marginal1 a b = marginal3 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [marginal1, marginal3, pcOutput, Fin.sum_univ_two]

theorem marginal1_apply (a b : ℂ) :
    marginal1 a b = !![(2 * (a * (starRingEnd ℂ) a) + b * (starRingEnd ℂ) b) / 3,
      (2 / 3) * (a * (starRingEnd ℂ) b);
      (2 / 3) * (b * (starRingEnd ℂ) a),
      (a * (starRingEnd ℂ) a + 2 * (b * (starRingEnd ℂ) b)) / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [marginal1, pcOutput, Fin.sum_univ_two] <;> ring

theorem marginal1_mixture (a b : ℂ) :
    marginal1 a b = (2 / 3 : ℂ) • BuzekHillery.inputProjector a b +
      (1 / 3 : ℂ) • Matrix.diagonal ![b * (starRingEnd ℂ) b, a * (starRingEnd ℂ) a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [marginal1, BuzekHillery.inputProjector, pcOutput, Fin.sum_univ_two,
      Matrix.diagonal] <;> ring

open scoped ComplexOrder in
theorem marginal1_posSemidef (a b : ℂ) : (marginal1 a b).PosSemidef := by
  rw [marginal1_mixture]
  refine Matrix.PosSemidef.add ?_ ?_
  · rw [inputProjector_eq_vecMulVec]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by rw [Complex.le_def]; norm_num)
  · refine Matrix.PosSemidef.smul ?_ (by rw [Complex.le_def]; norm_num)
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    fin_cases i
    · simp only [Complex.mul_conj]
      exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
    · simp only [Complex.mul_conj]
      exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

open scoped ComplexOrder in
theorem marginal1_isHermitian (a b : ℂ) : (marginal1 a b).IsHermitian :=
  (marginal1_posSemidef a b).isHermitian

theorem marginal1_trace {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) :
    (marginal1 a b).trace = 1 := by
  have hS := BuzekHillery.unit_input_bridge h
  simp only [Matrix.trace, Matrix.diag, marginal1, Matrix.of_apply, pcOutput,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero]
  linear_combination hS

theorem qform_marginal1 (a b : ℂ) :
    qform (marginal1 a b) a b =
      (2 / 3 : ℂ) * (a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b) ^ 2 +
      (2 / 3 : ℂ) * (a * (starRingEnd ℂ) a) * (b * (starRingEnd ℂ) b) := by
  simp only [qform, marginal1, Matrix.of_apply, pcOutput, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero]
  ring

theorem qform_marginal1_ofReal (a b : ℂ) :
    qform (marginal1 a b) a b =
      (((2 / 3) * (Complex.normSq a + Complex.normSq b) ^ 2 +
        (2 / 3) * Complex.normSq a * Complex.normSq b : ℝ) : ℂ) := by
  rw [qform_marginal1, Complex.mul_conj, Complex.mul_conj]
  push_cast
  ring

noncomputable def cloneFidelity (a b : ℂ) : ℝ := (qform (marginal1 a b) a b).re

theorem cloneFidelity_eq (a b : ℂ) :
    cloneFidelity a b = (2 / 3) * (Complex.normSq a + Complex.normSq b) ^ 2 +
        (2 / 3) * Complex.normSq a * Complex.normSq b := by
  rw [cloneFidelity, qform_marginal1_ofReal, Complex.ofReal_re]

theorem qform_marginal1_eq_ofReal (a b : ℂ) :
    qform (marginal1 a b) a b = (cloneFidelity a b : ℂ) := by
  rw [qform_marginal1_ofReal, cloneFidelity_eq]

theorem qform_marginal2 (a b : ℂ) :
    qform (marginal2 a b) a b = (cloneFidelity a b : ℂ) := by
  rw [← marginal1_eq_marginal2, qform_marginal1_eq_ofReal]

theorem qform_marginal3 (a b : ℂ) :
    qform (marginal3 a b) a b = (cloneFidelity a b : ℂ) := by
  rw [← marginal1_eq_marginal3, qform_marginal1_eq_ofReal]

theorem cloneFidelity_unit {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) :
    cloneFidelity a b = 2 / 3 + (2 / 3) * Complex.normSq a * Complex.normSq b := by
  rw [cloneFidelity_eq, h]; ring

theorem cloneFidelity_unit_latitude {a b : ℂ}
    (h : Complex.normSq a + Complex.normSq b = 1) :
    cloneFidelity a b = 2 / 3 + (1 - (Complex.normSq a - Complex.normSq b) ^ 2) / 6 := by
  rw [cloneFidelity_unit h]
  have hb : Complex.normSq b = 1 - Complex.normSq a := by linarith
  rw [hb]; ring

theorem cloneFidelity_equatorial {a b : ℂ} (ha : Complex.normSq a = 1 / 2)
    (hb : Complex.normSq b = 1 / 2) : cloneFidelity a b = 5 / 6 := by
  rw [cloneFidelity_eq, ha, hb]; norm_num

theorem clones_equatorial_fidelity {a b : ℂ} (ha : Complex.normSq a = 1 / 2)
    (hb : Complex.normSq b = 1 / 2) :
    qform (marginal1 a b) a b = 5 / 6 ∧ qform (marginal2 a b) a b = 5 / 6 ∧
      qform (marginal3 a b) a b = 5 / 6 := by
  rw [qform_marginal1_eq_ofReal, qform_marginal2, qform_marginal3,
    cloneFidelity_equatorial ha hb]
  norm_num

theorem cloneFidelity_eq_five_sixths_iff {a b : ℂ}
    (h : Complex.normSq a + Complex.normSq b = 1) :
    cloneFidelity a b = 5 / 6 ↔ Complex.normSq a = Complex.normSq b := by
  rw [cloneFidelity_unit_latitude h]
  constructor
  · intro hF
    have hz : (Complex.normSq a - Complex.normSq b) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
    linarith
  · intro hab
    rw [hab]; norm_num

theorem cloneFidelity_le_five_sixths {a b : ℂ}
    (h : Complex.normSq a + Complex.normSq b = 1) : cloneFidelity a b ≤ 5 / 6 := by
  rw [cloneFidelity_unit_latitude h]
  nlinarith [sq_nonneg (Complex.normSq a - Complex.normSq b)]

theorem two_thirds_le_cloneFidelity {a b : ℂ}
    (h : Complex.normSq a + Complex.normSq b = 1) : 2 / 3 ≤ cloneFidelity a b := by
  rw [cloneFidelity_unit h]
  have := mul_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)
  nlinarith

theorem cloneFidelity_north : cloneFidelity 1 0 = 2 / 3 := by
  rw [cloneFidelity_eq]; simp

theorem cloneFidelity_south : cloneFidelity 0 1 = 2 / 3 := by
  rw [cloneFidelity_eq]; simp

theorem cloneFidelity_eq_two_thirds_iff {a b : ℂ}
    (h : Complex.normSq a + Complex.normSq b = 1) :
    cloneFidelity a b = 2 / 3 ↔ a = 0 ∨ b = 0 := by
  rw [cloneFidelity_unit h, ← Complex.normSq_eq_zero, ← Complex.normSq_eq_zero]
  constructor
  · intro hF
    have : Complex.normSq a * Complex.normSq b = 0 := by linarith
    exact mul_eq_zero.mp this
  · rintro (ha | hb)
    · rw [ha]; ring
    · rw [hb]; ring

theorem not_forall_unit_cloneFidelity_eq_five_sixths :
    ¬ ∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 → cloneFidelity a b = 5 / 6 := by
  intro hall
  have := hall 1 0 (by simp)
  rw [cloneFidelity_north] at this
  norm_num at this

theorem not_forall_half_cloneFidelity_eq_five_sixths :
    ¬ ∀ a b : ℂ, Complex.normSq a = 1 / 2 → cloneFidelity a b = 5 / 6 := by
  intro hall
  have ha : Complex.normSq ((1 + Complex.I) / 2) = 1 / 2 := by
    simp [Complex.normSq_apply]; norm_num
  have := hall ((1 + Complex.I) / 2) 0 ha
  rw [cloneFidelity_eq, ha] at this
  norm_num at this

theorem pcOutput_phase_covariant (u a b : ℂ) (p q r : Fin 2) :
    ![1, u] p * ![1, u] q * ![1, u] r * pcOutput a b p q r =
      u * pcOutput a (u * b) p q r := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [pcOutput] <;> ring

theorem marginal1_phase_covariant {u : ℂ} (hu : Complex.normSq u = 1) (a b : ℂ) :
    marginal1 a (u * b) =
      Matrix.diagonal ![1, u] * marginal1 a b * Matrix.diagonal ![1, (starRingEnd ℂ) u] := by
  have hu' : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, hu]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [marginal1, pcOutput, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two] <;>
    first
      | ring1
      | linear_combination (b * (starRingEnd ℂ) b) * hu'
      | linear_combination (-(1 / 3) * (a * (starRingEnd ℂ) a)) * hu'

theorem cloneFidelity_phase_invariant {u : ℂ} (hu : Complex.normSq u = 1) (a b : ℂ) :
    cloneFidelity a (u * b) = cloneFidelity a b := by
  rw [cloneFidelity_eq, cloneFidelity_eq, Complex.normSq_mul, hu, one_mul]

noncomputable def blochA (θ : ℝ) : ℂ := (Real.cos (θ / 2) : ℂ)

noncomputable def blochB (θ φ : ℝ) : ℂ :=
  Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ)

theorem normSq_blochA (θ : ℝ) : Complex.normSq (blochA θ) = Real.cos (θ / 2) ^ 2 := by
  rw [blochA, Complex.normSq_ofReal]; ring

theorem normSq_blochB (θ φ : ℝ) :
    Complex.normSq (blochB θ φ) = Real.sin (θ / 2) ^ 2 := by
  rw [blochB, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  ring

theorem bloch_unit (θ φ : ℝ) :
    Complex.normSq (blochA θ) + Complex.normSq (blochB θ φ) = 1 := by
  rw [normSq_blochA, normSq_blochB, Real.cos_sq_add_sin_sq]

theorem cloneFidelity_bloch (θ φ : ℝ) :
    cloneFidelity (blochA θ) (blochB θ φ) = 2 / 3 + Real.sin θ ^ 2 / 6 := by
  rw [cloneFidelity_unit (bloch_unit θ φ), normSq_blochA, normSq_blochB]
  have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [h2]; ring

theorem cloneFidelity_bloch_latitude (θ φ : ℝ) :
    cloneFidelity (blochA θ) (blochB θ φ) = 2 / 3 + (1 - Real.cos θ ^ 2) / 6 := by
  rw [cloneFidelity_bloch, Real.sin_sq]

theorem cloneFidelity_equator_phase (φ : ℝ) :
    cloneFidelity (blochA (Real.pi / 2)) (blochB (Real.pi / 2) φ) = 5 / 6 := by
  rw [cloneFidelity_bloch, Real.sin_pi_div_two]; norm_num

theorem blochAverage :
    (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      cloneFidelity (blochA θ) (blochB θ φ) * Real.sin θ = 7 / 9 := by
  have hpt : ∀ θ φ : ℝ, cloneFidelity (blochA θ) (blochB θ φ) * Real.sin θ =
      (2 / 3) * Real.sin θ + (1 / 6) * Real.sin θ ^ 3 := by
    intro θ φ; rw [cloneFidelity_bloch]; ring
  simp_rw [hpt]
  have hinner : ∫ θ in (0 : ℝ)..Real.pi, ((2 / 3) * Real.sin θ + (1 / 6) * Real.sin θ ^ 3)
      = 14 / 9 := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sin, integral_sin_pow_three]
    · simp only [Real.cos_zero, Real.cos_pi]; norm_num
    · exact (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    · exact (continuous_const.mul (Real.continuous_sin.pow 3)).intervalIntegrable _ _
  rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

theorem latitudeAverage :
    (1 / 2) * ∫ c in (-1 : ℝ)..1, (2 / 3 + (1 - c ^ 2) / 6) = 7 / 9 := by
  have : ∀ c : ℝ, 2 / 3 + (1 - c ^ 2) / 6 = 5 / 6 - (1 / 6) * c ^ 2 := by intro c; ring
  simp_rw [this]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  · norm_num
  · exact intervalIntegrable_const
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _

theorem marginal1_eq_buzekHillery_cloneA {a b : ℂ} (ha : Complex.normSq a = 1 / 2)
    (hb : Complex.normSq b = 1 / 2) :
    marginal1 a b = BuzekHillery.cloneA a b := by
  have h : Complex.normSq a + Complex.normSq b = 1 := by rw [ha, hb]; norm_num
  have ha' : a * (starRingEnd ℂ) a = 1 / 2 := by rw [Complex.mul_conj, ha]; push_cast; ring
  have hb' : b * (starRingEnd ℂ) b = 1 / 2 := by rw [Complex.mul_conj, hb]; push_cast; ring
  rw [BuzekHillery.cloneA_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [marginal1, BuzekHillery.inputProjector, pcOutput, Fin.sum_univ_two] <;>
    first
      | ring1
      | linear_combination (1 / 3 : ℂ) * hb'
      | linear_combination (1 / 3 : ℂ) * ha'

theorem marginal1_eq_buzekHillery_cloneA_iff {a b : ℂ}
    (h : Complex.normSq a + Complex.normSq b = 1) :
    marginal1 a b = BuzekHillery.cloneA a b ↔ Complex.normSq a = Complex.normSq b := by
  constructor
  · intro hM
    have h11 := congrFun (congrFun hM 1) 1
    rw [BuzekHillery.cloneA_eq h] at h11
    simp [marginal1, BuzekHillery.inputProjector, pcOutput, Fin.sum_univ_two,
      Complex.mul_conj] at h11
    have hre := congrArg Complex.re h11
    simp at hre
    linarith
  · intro hab
    have ha : Complex.normSq a = 1 / 2 := by linarith
    have hb : Complex.normSq b = 1 / 2 := by linarith
    exact marginal1_eq_buzekHillery_cloneA ha hb

noncomputable def ghzOutput (a b : ℂ) : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  ![![![a, 0], ![0, 0]], ![![0, 0], ![0, b]]]

noncomputable def ghzMarginal1 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ∑ q : Fin 2, ∑ r : Fin 2,
    ghzOutput a b i q r * (starRingEnd ℂ) (ghzOutput a b j q r)

theorem qform_ghzMarginal1 (a b : ℂ) :
    qform (ghzMarginal1 a b) a b =
      (((Complex.normSq a) ^ 2 + (Complex.normSq b) ^ 2 : ℝ) : ℂ) := by
  simp only [qform, ghzMarginal1, Matrix.of_apply, ghzOutput, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero]
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj]
  ring

theorem ghz_equatorial {a b : ℂ} (ha : Complex.normSq a = 1 / 2)
    (hb : Complex.normSq b = 1 / 2) : qform (ghzMarginal1 a b) a b = 1 / 2 := by
  rw [qform_ghzMarginal1, ha, hb]; norm_num

theorem ghz_north : qform (ghzMarginal1 1 0) 1 0 = 1 := by
  rw [qform_ghzMarginal1]; simp

theorem equatorial_eq_phaseCovariantFidelityOdd {a b : ℂ} (ha : Complex.normSq a = 1 / 2)
    (hb : Complex.normSq b = 1 / 2) :
    cloneFidelity a b = ((phaseCovariantFidelityOdd 3 : ℚ) : ℝ) := by
  rw [cloneFidelity_equatorial ha hb, phaseCovariantFidelityOdd_three]; norm_num

theorem blochAverage_eq_wernerUniversalFidelity_three :
    (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      cloneFidelity (blochA θ) (blochB θ φ) * Real.sin θ =
      ((wernerUniversalFidelity 3 : ℚ) : ℝ) := by
  rw [blochAverage, wernerUniversalFidelity_three]; norm_num

theorem pole_lt_wernerUniversalFidelity_three :
    cloneFidelity 1 0 < ((wernerUniversalFidelity 3 : ℚ) : ℝ) := by
  rw [cloneFidelity_north, wernerUniversalFidelity_three]; norm_num

theorem not_universal_at_werner :
    ¬ ∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 →
      ((wernerUniversalFidelity 3 : ℚ) : ℝ) ≤ cloneFidelity a b := by
  intro h
  have := h 1 0 (by simp)
  linarith [pole_lt_wernerUniversalFidelity_three]

theorem equatorial_mem_sciarrino_interval {a b : ℂ} (ha : Complex.normSq a = 1 / 2)
    (hb : Complex.normSq b = 1 / 2) :
    cloneFidelity a b ∈ sciarrino_1to3_phase_covariant_cloning.interval := by
  rw [cloneFidelity_equatorial ha hb]
  simp only [Measurement.interval, sciarrino_1to3_phase_covariant_cloning, Set.mem_Icc]
  constructor <;> push_cast <;> norm_num

theorem equatorial_mem_sciarrino_band {a b : ℂ} (ha : Complex.normSq a = 1 / 2)
    (hb : Complex.normSq b = 1 / 2) :
    cloneFidelity a b ∈
      TestablePrediction.theoreticalBound (alpha := SciarrinoPhaseCovariantTest) := by
  rw [cloneFidelity_equatorial ha hb]
  change (5 / 6 : ℝ) ∈ Set.Icc (7 / 9) (86 / 100)
  constructor <;> norm_num

theorem phase_covariant_1to3_achievability_matches_derived :
    (∀ a b a' b' : ℂ, (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
      (starRingEnd ℂ) (pcOutput a b p q r) * pcOutput a' b' p q r) =
        3 * ((starRingEnd ℂ) a * a' + (starRingEnd ℂ) b * b')) ∧
    (∀ a b : ℂ, Complex.normSq a = 1 / 2 → Complex.normSq b = 1 / 2 →
      qform (marginal1 a b) a b = ((phaseCovariantFidelityOdd 3 : ℚ) : ℂ) ∧
      qform (marginal2 a b) a b = ((phaseCovariantFidelityOdd 3 : ℚ) : ℂ) ∧
      qform (marginal3 a b) a b = ((phaseCovariantFidelityOdd 3 : ℚ) : ℂ)) ∧
    ((phaseCovariantFidelityOdd 3 : ℚ) : ℝ) ∈ sciarrino_1to3_phase_covariant_cloning.interval ∧
    (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      cloneFidelity (blochA θ) (blochB θ φ) * Real.sin θ =
      ((wernerUniversalFidelity 3 : ℚ) : ℝ) ∧
    cloneFidelity 1 0 < ((wernerUniversalFidelity 3 : ℚ) : ℝ) := by
  refine ⟨pcOutput_inner, fun a b ha hb => ?_, ?_,
    blochAverage_eq_wernerUniversalFidelity_three, pole_lt_wernerUniversalFidelity_three⟩
  · obtain ⟨h1, h2, h3⟩ := clones_equatorial_fidelity ha hb
    rw [phaseCovariantFidelityOdd_three]
    push_cast
    exact ⟨h1, h2, h3⟩
  · rw [phaseCovariantFidelityOdd_three]
    simp only [Measurement.interval, sciarrino_1to3_phase_covariant_cloning, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

example : cloneFidelity ((1 + Complex.I) / 2) ((1 - Complex.I) / 2) = 5 / 6 := by
  apply cloneFidelity_equatorial
  · simp [Complex.normSq_apply]; norm_num
  · simp [Complex.normSq_apply]; norm_num

example (φ : ℝ) : cloneFidelity (blochA 0) (blochB 0 φ) = 2 / 3 := by
  rw [cloneFidelity_bloch]; simp

example (φ : ℝ) : cloneFidelity (blochA (Real.pi / 6)) (blochB (Real.pi / 6) φ) = 17 / 24 := by
  rw [cloneFidelity_bloch, Real.sin_pi_div_six]; norm_num

assert_pure_kernel inputProjector_eq_vecMulVec
assert_pure_kernel pcOutput_eq_add
assert_pure_kernel pcOutput_inner
assert_pure_kernel wState_orthogonal_wBarState
assert_pure_kernel wState_norm
assert_pure_kernel wBarState_norm
assert_pure_kernel pcOutput_norm
assert_pure_kernel marginal1_eq_marginal2
assert_pure_kernel marginal1_eq_marginal3
assert_pure_kernel marginal1_apply
assert_pure_kernel marginal1_mixture
assert_pure_kernel marginal1_posSemidef
assert_pure_kernel marginal1_isHermitian
assert_pure_kernel marginal1_trace
assert_pure_kernel qform_marginal1
assert_pure_kernel qform_marginal1_ofReal
assert_pure_kernel cloneFidelity_eq
assert_pure_kernel qform_marginal1_eq_ofReal
assert_pure_kernel qform_marginal2
assert_pure_kernel qform_marginal3
assert_pure_kernel cloneFidelity_unit
assert_pure_kernel cloneFidelity_unit_latitude
assert_pure_kernel cloneFidelity_equatorial
assert_pure_kernel clones_equatorial_fidelity
assert_pure_kernel cloneFidelity_eq_five_sixths_iff
assert_pure_kernel cloneFidelity_le_five_sixths
assert_pure_kernel two_thirds_le_cloneFidelity
assert_pure_kernel cloneFidelity_north
assert_pure_kernel cloneFidelity_south
assert_pure_kernel cloneFidelity_eq_two_thirds_iff
assert_pure_kernel not_forall_unit_cloneFidelity_eq_five_sixths
assert_pure_kernel not_forall_half_cloneFidelity_eq_five_sixths
assert_pure_kernel pcOutput_phase_covariant
assert_pure_kernel marginal1_phase_covariant
assert_pure_kernel cloneFidelity_phase_invariant
assert_pure_kernel normSq_blochA
assert_pure_kernel normSq_blochB
assert_pure_kernel bloch_unit
assert_pure_kernel cloneFidelity_bloch
assert_pure_kernel cloneFidelity_bloch_latitude
assert_pure_kernel cloneFidelity_equator_phase
assert_pure_kernel blochAverage
assert_pure_kernel latitudeAverage
assert_pure_kernel marginal1_eq_buzekHillery_cloneA
assert_pure_kernel marginal1_eq_buzekHillery_cloneA_iff
assert_pure_kernel qform_ghzMarginal1
assert_pure_kernel ghz_equatorial
assert_pure_kernel ghz_north
assert_pure_kernel equatorial_eq_phaseCovariantFidelityOdd
assert_pure_kernel blochAverage_eq_wernerUniversalFidelity_three
assert_pure_kernel pole_lt_wernerUniversalFidelity_three
assert_pure_kernel not_universal_at_werner
assert_pure_kernel equatorial_mem_sciarrino_interval
assert_pure_kernel equatorial_mem_sciarrino_band
assert_pure_kernel phase_covariant_1to3_achievability_matches_derived

end PhysProof.Quantum.PhaseCovariantCloning
