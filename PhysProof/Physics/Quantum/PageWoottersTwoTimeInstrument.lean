import PhysProof.Physics.Quantum.PageWoottersClockPOVM
import QuantumInfo.Finite.CPTPMap.Unbundled
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A two-time clock instrument — This is the finite-dimensional initial projection, product evolution and final projective readout in Moreva arXiv:1310.4691v1 Appendix Eqs. 7–13. -/

namespace PhysProof.Quantum.PageWoottersTwoTimeInstrument

noncomputable section
open Matrix Complex ComplexConjugate
open scoped BigOperators Kronecker ComplexOrder
open PageWoottersConditioning

abbrev D := Fin 2 × Fin 2
abbrev Op := Matrix D D ℂ

def initial (a : Fin 2) : Op := Matrix.diagonal fun x => if x.1 = a then 1 else 0

def finalDetector (z : D) : Op := Matrix.diagonal fun x => if x = z then 1 else 0

@[simp] lemma initial_adjoint (a : Fin 2) : (initial a)ᴴ = initial a := by
  ext x y
  by_cases h : x = y
  · subst y; simp [initial, Matrix.conjTranspose_apply]
  · simp [initial, Matrix.conjTranspose_apply, h, Ne.symm h]

@[simp] lemma final_adjoint (z : D) : (finalDetector z)ᴴ = finalDetector z := by
  ext x y
  by_cases h : x = y
  · subst y; simp [finalDetector, Matrix.conjTranspose_apply]
  · simp [finalDetector, Matrix.conjTranspose_apply, h, Ne.symm h]

@[simp] lemma initial_square (a : Fin 2) : initial a * initial a = initial a := by
  rw [initial, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> norm_num

@[simp] lemma final_square (z : D) : finalDetector z * finalDetector z = finalDetector z := by
  rw [finalDetector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> norm_num

lemma initial_complete : ∑ a : Fin 2, initial a = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    rcases x with ⟨i,j⟩
    fin_cases i <;> simp [initial, Fin.sum_univ_two]
  · simp [initial, Fin.sum_univ_two, h]

lemma final_complete : ∑ z : D, finalDetector z = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [Matrix.sum_apply, finalDetector]
  · simp [Matrix.sum_apply, finalDetector, h]

def evolution (φ δ : ℝ) : Op :=
  PageWoottersConditioning.rotation (φ + δ) ⊗ₖ PageWoottersConditioning.rotation φ

lemma evolution_unitary (φ δ : ℝ) : (evolution φ δ)ᴴ * evolution φ δ = 1 := by
  rw [evolution, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    (rotation_unitary (φ + δ)).1, (rotation_unitary φ).1, Matrix.one_kronecker_one]

def kraus (φ δ : ℝ) (az : Fin 2 × D) : Op :=
  finalDetector az.2 * evolution φ δ * initial az.1

lemma kraus_effect (φ δ : ℝ) (a : Fin 2) (z : D) :
    (kraus φ δ (a,z))ᴴ * kraus φ δ (a,z) =
      initial a * (evolution φ δ)ᴴ * finalDetector z * evolution φ δ * initial a := by
  simp only [kraus, Matrix.conjTranspose_mul, initial_adjoint, final_adjoint,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (finalDetector z) (finalDetector z), final_square]

theorem kraus_complete (φ δ : ℝ) :
    ∑ az : Fin 2 × D, (kraus φ δ az)ᴴ * kraus φ δ az = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [kraus_effect]
  have ha (a : Fin 2) :
      (∑ z : D, initial a * (evolution φ δ)ᴴ * finalDetector z *
        evolution φ δ * initial a) = initial a := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      final_complete, Matrix.mul_one]
    rw [Matrix.mul_assoc (initial a) (evolution φ δ)ᴴ,
      evolution_unitary, Matrix.mul_one, initial_square]
  simp_rw [ha]
  exact initial_complete

theorem branch_completelyPositive (φ δ : ℝ) (az : Fin 2 × D) :
    (MatrixMap.conj (kraus φ δ az)).IsCompletelyPositive :=
  MatrixMap.conj_isCompletelyPositive _

theorem instrument_tracePreserving (φ δ : ℝ) :
    (MatrixMap.of_kraus (kraus φ δ) (kraus φ δ)).IsTracePreserving :=
  MatrixMap.IsTracePreserving.of_kraus_isTracePreserving _ _ (kraus_complete φ δ)

def input : D → ℂ := fun x => singlet x.1 x.2

theorem input_normalized : ∑ x, normSq (input x) = 1 := by
  simpa only [input, Fintype.sum_prod_type, mass] using singlet_normalized

def inputDensity : Op := Matrix.vecMulVec input (star input)

lemma pure_branch_trace (K : Op) (v : D → ℂ) :
    (K * Matrix.vecMulVec v (star v) * Kᴴ).trace.re = ∑ x, normSq ((K *ᵥ v) x) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    Matrix.trace_vecMulVec]
  simp [dotProduct, Complex.mul_conj]

theorem inputDensity_valid : inputDensity.PosSemidef ∧ inputDensity.trace.re = 1 := by
  constructor
  · exact Matrix.PosSemidef.outer_self_conj input
  · have h := pure_branch_trace (1 : Op) input
    simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_mulVec, input_normalized, inputDensity] using h

theorem instrument_distribution (φ δ : ℝ) :
    (∀ az, 0 ≤ (kraus φ δ az * inputDensity * (kraus φ δ az)ᴴ).trace.re) ∧
    (∑ az, (kraus φ δ az * inputDensity * (kraus φ δ az)ᴴ).trace.re) = 1 := by
  constructor
  · intro az
    rw [inputDensity, pure_branch_trace]
    exact Finset.sum_nonneg fun _ _ => normSq_nonneg _
  · have h := congrArg Complex.re (instrument_tracePreserving φ δ inputDensity)
    simp only [MatrixMap.of_kraus, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum, Complex.re_sum] at h
    exact h.trans inputDensity_valid.2

def selected : D → ℂ := initial 0 *ᵥ input

lemma selected_formula (x : D) : selected x = if x = (0,1) then (r : ℂ) else 0 := by
  rcases x with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [selected, initial, Matrix.mulVec_diagonal, input, singlet]

theorem selection_equals_joint : selected = finalDetector (0,1) *ᵥ input := by
  ext x
  rcases x with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [selected_formula, finalDetector, Matrix.mulVec_diagonal, input, singlet]

theorem selection_success : ∑ x, normSq (selected x) = 1/2 := by
  simp [selected_formula, apply_ite, normSq_ofReal, ← sq, r_sq]

def evolved (φ δ : ℝ) : D → ℂ := evolution φ δ *ᵥ selected

lemma evolved_formula (φ δ : ℝ) (x : D) :
    evolved φ δ x = (r : ℂ) * clockKet (φ + δ) x.1 * systemKet φ x.2 := by
  simp [evolved, evolution, selected_formula, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, clockKet, systemKet, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

def joint (φ δ : ℝ) (z : D) : ℝ := normSq (evolved φ δ z)

theorem joint_is_instrument_probability (φ δ : ℝ) (z : D) :
    joint φ δ z = ∑ x, normSq ((kraus φ δ (0,z) *ᵥ input) x) := by
  simp only [kraus, ← Matrix.mulVec_mulVec]
  change normSq (evolved φ δ z) = ∑ x, normSq ((finalDetector z *ᵥ evolved φ δ) x)
  simp [finalDetector, Matrix.mulVec_diagonal, apply_ite]

theorem joint_is_density_update (φ δ : ℝ) (z : D) :
    (kraus φ δ (0,z) * inputDensity * (kraus φ δ (0,z))ᴴ).trace.re = joint φ δ z := by
  rw [inputDensity, pure_branch_trace, joint_is_instrument_probability]

lemma joint_formula (φ δ : ℝ) (b j : Fin 2) :
    joint φ δ (b,j) = (1/2) *
      (if b = 0 then Real.cos (φ + δ)^2 else Real.sin (φ + δ)^2) *
      (if j = 0 then Real.sin φ^2 else Real.cos φ^2) := by
  fin_cases b <;> fin_cases j <;>
    simp [joint, evolved_formula, clockKet_formula, systemKet_formula,
      normSq_mul, normSq_neg, normSq_ofReal, ← sq, r_sq,
      -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem joint_total (φ δ : ℝ) : ∑ z, joint φ δ z = 1/2 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, joint_formula]
  norm_num
  nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq (φ + δ),
    mul_nonneg (sq_nonneg (Real.sin φ)) (sq_nonneg (Real.sin (φ + δ)))]

lemma joint_continuous (δ : ℝ) (b j : Fin 2) : Continuous fun φ => joint φ δ (b,j) := by
  fin_cases b <;> fin_cases j <;> simp only [joint_formula] <;> norm_num <;> fun_prop

def clockMassAt (φ δ : ℝ) (b : Fin 2) : ℝ := ∑ j, joint φ δ (b,j)

lemma clockMassAt_formula (φ δ : ℝ) (b : Fin 2) :
    clockMassAt φ δ b = (1/2) *
      (if b = 0 then Real.cos (φ+δ)^2 else Real.sin (φ+δ)^2) := by
  simp only [clockMassAt, Fin.sum_univ_two, joint_formula]
  norm_num
  split_ifs
  · linear_combination (1/2) * Real.cos (φ+δ)^2 * Real.sin_sq_add_cos_sq φ
  · linear_combination (1/2) * Real.sin (φ+δ)^2 * Real.sin_sq_add_cos_sq φ

def phaseAverage (f : ℝ → ℝ) : ℝ := (∫ φ in 0..2*Real.pi, f φ) / (2*Real.pi)

lemma phaseAverage_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    phaseAverage (fun φ => f φ + g φ) = phaseAverage f + phaseAverage g := by
  simp [phaseAverage,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    add_div]

lemma phaseAverage_mul (c : ℝ) (f : ℝ → ℝ) :
    phaseAverage (fun φ => c * f φ) = c * phaseAverage f := by
  simp [phaseAverage, intervalIntegral.integral_const_mul, mul_div_assoc]

lemma average_cos_sq : phaseAverage (fun φ => Real.cos φ^2) = 1/2 := by
  simp [phaseAverage, integral_cos_sq]
  field_simp [Real.pi_ne_zero]

lemma average_cos_four : phaseAverage (fun φ => Real.cos φ^4) = 3/8 := by
  have h := integral_cos_pow (a := (0 : ℝ)) (b := 2*Real.pi) 2
  norm_num [integral_cos_sq] at h
  rw [phaseAverage, h]
  field_simp [Real.pi_ne_zero]
  ring

lemma average_sin_sq_cos_sq :
    phaseAverage (fun φ => Real.sin φ^2 * Real.cos φ^2) = 1/8 := by
  have h : Real.sin (4 * (2 * Real.pi)) = 0 := by
    rw [show 4 * (2 * Real.pi) = (8 : ℕ) * Real.pi by norm_num; ring]
    exact Real.sin_nat_mul_pi 8
  simp [phaseAverage, integral_sin_sq_mul_cos_sq, h]
  field_simp [Real.pi_ne_zero]

lemma average_sin_cos_cube :
    phaseAverage (fun φ => Real.sin φ * Real.cos φ^3) = 0 := by
  have h := integral_sin_pow_odd_mul_cos_pow
    (a := (0 : ℝ)) (b := 2*Real.pi) 0 3
  norm_num at h
  simp [phaseAverage, h]

theorem average_cos_shift_cos_sq (δ : ℝ) :
    phaseAverage (fun φ => Real.cos (φ+δ)^2 * Real.cos φ^2) =
      (1 + 2*Real.cos δ^2)/8 := by
  have pointwise (φ : ℝ) : Real.cos (φ+δ)^2 * Real.cos φ^2 =
      Real.cos δ^2 * Real.cos φ^4 +
      Real.sin δ^2 * (Real.sin φ^2 * Real.cos φ^2) +
      (-2*Real.cos δ*Real.sin δ) * (Real.sin φ * Real.cos φ^3) := by
    rw [Real.cos_add]
    ring
  simp_rw [pointwise]
  rw [phaseAverage_add _ _ (by fun_prop) (by fun_prop),
    phaseAverage_add _ _ (by fun_prop) (by fun_prop)]
  simp only [phaseAverage_mul, average_cos_four, average_sin_sq_cos_sq,
    average_sin_cos_cube, mul_zero, add_zero]
  nlinarith [Real.sin_sq_add_cos_sq δ]

theorem average_sin_shift_cos_sq (δ : ℝ) :
    phaseAverage (fun φ => Real.sin (φ+δ)^2 * Real.cos φ^2) =
      (1 + 2*Real.sin δ^2)/8 := by
  have hp (φ : ℝ) : Real.sin (φ+δ)^2 * Real.cos φ^2 =
      Real.cos φ^2 + (-1) * (Real.cos (φ+δ)^2 * Real.cos φ^2) := by
    nlinarith [Real.sin_sq_add_cos_sq (φ+δ)]
  simp_rw [hp]
  rw [phaseAverage_add _ _ (by fun_prop) (by fun_prop), phaseAverage_mul,
    average_cos_sq, average_cos_shift_cos_sq]
  nlinarith [Real.sin_sq_add_cos_sq δ]

def averagedJoint (δ : ℝ) (z : D) : ℝ := phaseAverage fun φ => joint φ δ z

def averagedClock (δ : ℝ) (b : Fin 2) : ℝ := ∑ j, averagedJoint δ (b,j)

def conditional (δ : ℝ) (b j : Fin 2) : ℝ :=
  averagedJoint δ (b,j) / averagedClock δ b

lemma averagedJoint_HV (δ : ℝ) : averagedJoint δ (0,1) =
    (1 + 2*Real.cos δ^2)/16 := by
  simp only [averagedJoint, joint_formula]
  norm_num
  conv_lhs => arg 1; ext φ; rw [mul_assoc]
  rw [phaseAverage_mul, average_cos_shift_cos_sq]
  ring

lemma averagedJoint_VV (δ : ℝ) : averagedJoint δ (1,1) =
    (1 + 2*Real.sin δ^2)/16 := by
  simp only [averagedJoint, joint_formula]
  norm_num
  conv_lhs => arg 1; ext φ; rw [mul_assoc]
  rw [phaseAverage_mul, average_sin_shift_cos_sq]
  ring

lemma phaseAverage_shift (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi)) (δ : ℝ) :
    phaseAverage (fun φ => f (φ+δ)) = phaseAverage f := by
  unfold phaseAverage
  rw [intervalIntegral.integral_comp_add_right]
  congr 1
  simpa [add_comm] using hf.intervalIntegral_add_eq δ 0

lemma average_shift_cos_sq (δ : ℝ) : phaseAverage (fun φ => Real.cos (φ+δ)^2) = 1/2 := by
  have hp : Function.Periodic (fun x : ℝ => Real.cos x^2) (2 * Real.pi) := by
    intro x
    change Real.cos (x + 2 * Real.pi)^2 = Real.cos x^2
    rw [Real.cos_add_two_pi]
  rw [phaseAverage_shift _ hp δ, average_cos_sq]

lemma average_shift_sin_sq (δ : ℝ) : phaseAverage (fun φ => Real.sin (φ+δ)^2) = 1/2 := by
  have hp : Function.Periodic (fun x : ℝ => Real.sin x^2) (2 * Real.pi) := by
    intro x
    change Real.sin (x + 2 * Real.pi)^2 = Real.sin x^2
    rw [Real.sin_add_two_pi]
  rw [phaseAverage_shift _ hp δ]
  simp [phaseAverage, integral_sin_sq]
  field_simp [Real.pi_ne_zero]

theorem averagedClock_eq (δ : ℝ) (b : Fin 2) : averagedClock δ b = 1/4 := by
  unfold averagedClock
  rw [Fin.sum_univ_two]
  unfold averagedJoint
  have hs : ∀ φ, joint φ δ (b,0) + joint φ δ (b,1) =
      (1/2) * (if b = 0 then Real.cos (φ+δ)^2 else Real.sin (φ+δ)^2) := by
    intro φ
    simp only [joint_formula]
    norm_num
    split_ifs
    · linear_combination (1/2) * Real.cos (φ+δ)^2 * Real.sin_sq_add_cos_sq φ
    · linear_combination (1/2) * Real.sin (φ+δ)^2 * Real.sin_sq_add_cos_sq φ
  rw [← phaseAverage_add _ _ (joint_continuous δ b _)
    (joint_continuous δ b _)]
  simp_rw [hs]
  fin_cases b <;> norm_num
  · rw [phaseAverage_mul, average_shift_cos_sq]; norm_num
  · rw [phaseAverage_mul, average_shift_sin_sq]; norm_num

theorem conditional_HV (δ : ℝ) : conditional δ 0 1 = (1+2*Real.cos δ^2)/4 := by
  rw [conditional, averagedJoint_HV, averagedClock_eq]
  ring

theorem conditional_VV (δ : ℝ) : conditional δ 1 1 = (1+2*Real.sin δ^2)/4 := by
  rw [conditional, averagedJoint_VV, averagedClock_eq]
  ring

theorem moreva_v1_eq11_disagrees_at_zero :
    phaseAverage (fun φ => Real.sin (φ+0)^2 * Real.cos φ^2) = 1/8 ∧
    phaseAverage (fun φ => Real.sin (φ+0)^2 * Real.cos φ^2) ≠
      (1+2*Real.cos (0:ℝ)^2)/8 := by
  rw [average_sin_shift_cos_sq]
  norm_num

theorem averagedJoint_nonneg (δ : ℝ) (z : D) : 0 ≤ averagedJoint δ z := by
  apply div_nonneg
  · apply intervalIntegral.integral_nonneg_of_forall (by positivity)
    intro φ
    exact normSq_nonneg _
  · positivity

theorem conditional_distribution (δ : ℝ) (b : Fin 2) :
    (∀ j, 0 ≤ conditional δ b j) ∧ (∑ j, conditional δ b j) = 1 := by
  constructor
  · intro j
    exact div_nonneg (averagedJoint_nonneg δ (b,j)) (by rw [averagedClock_eq]; norm_num)
  · simp only [conditional, ← Finset.sum_div]
    change averagedClock δ b / averagedClock δ b = 1
    rw [averagedClock_eq]
    norm_num

def twoPhaseJoint (z : D) : ℝ := (joint 0 0 z + joint (Real.pi/3) 0 z)/2

def twoPhaseConditional : ℝ := twoPhaseJoint (0,1) / (∑ j, twoPhaseJoint (0,j))

def averageConditionals : ℝ :=
  (joint 0 0 (0,1) / clockMassAt 0 0 0 +
    joint (Real.pi/3) 0 (0,1) / clockMassAt (Real.pi/3) 0 0)/2

theorem averaging_order_control :
    clockMassAt 0 0 0 = 1/2 ∧ clockMassAt (Real.pi/3) 0 0 = 1/8 ∧
    twoPhaseConditional = 17/20 ∧ averageConditionals = 5/8 := by
  have hs : Real.sin (Real.pi/3)^2 = 3/4 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi/3)
    rw [Real.cos_pi_div_three] at h
    nlinarith
  norm_num [clockMassAt_formula, twoPhaseConditional, twoPhaseJoint,
    averageConditionals, joint_formula, Real.cos_pi_div_three, hs, Fin.sum_univ_two,
    -Real.sin_pi_div_three]

theorem initial_measurement_changes_protocol (φ : ℝ) :
    PageWoottersConditioning.conditionalProb
      (evolve (PageWoottersConditioning.rotation φ)
        (PageWoottersConditioning.rotation φ) singlet) (clockKet 0) 1 = 1 ∧
    conditional 0 0 1 = 3/4 := by
  rw [singlet_stationary, PageWoottersConditioning.singlet_prob_V, conditional_HV]
  norm_num

assert_pure_kernel kraus_complete
assert_pure_kernel branch_completelyPositive
assert_pure_kernel instrument_tracePreserving
assert_pure_kernel input_normalized
assert_pure_kernel inputDensity_valid
assert_pure_kernel instrument_distribution
assert_pure_kernel joint_is_density_update
assert_pure_kernel selection_equals_joint
assert_pure_kernel selection_success
assert_pure_kernel joint_is_instrument_probability
assert_pure_kernel joint_total
assert_pure_kernel averagedClock_eq
assert_pure_kernel conditional_HV
assert_pure_kernel conditional_VV
assert_pure_kernel moreva_v1_eq11_disagrees_at_zero
assert_pure_kernel conditional_distribution
assert_pure_kernel averaging_order_control
assert_pure_kernel initial_measurement_changes_protocol

end
end PhysProof.Quantum.PageWoottersTwoTimeInstrument
