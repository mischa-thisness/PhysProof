import PhysProof.Geometry.FiberBundle.Curvature
import PhysProof.Geometry.FiberBundle.KillingForm
import PhysProof.Physics.Quantum.Pauli
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace
import PhysProof.Util.AssertPureKernel

/-! QCD colour factors from the Gell-Mann matrices — Derives the QCD colour factor T_F = 1/2 from the trace Gram table. -/

set_option linter.style.longLine false

namespace PhysProof.QFT.SU3ColorFactors

open Matrix PhysProof.GaugeLieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section Generic

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

def FierzRelation (T : ι → Matrix n n ℂ) (c d : ℂ) : Prop :=
  ∀ i j k l : n, ∑ a, T a i j * T a k l =
    c * ((1 : Matrix n n ℂ) i l * (1 : Matrix n n ℂ) k j) -
      d * ((1 : Matrix n n ℂ) i j * (1 : Matrix n n ℂ) k l)

theorem fierz_sandwich (T : ι → Matrix n n ℂ) (c d : ℂ) (hF : FierzRelation T c d)
    (X : Matrix n n ℂ) :
    ∑ a, T a * X * T a = c • (X.trace • (1 : Matrix n n ℂ)) - d • X := by
  ext i l
  have key : ∀ a, (T a * X * T a) i l = ∑ j, ∑ k, X j k * (T a i j * T a k l) := by
    intro a
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Matrix.sum_apply]
  simp_rw [key]
  have h2 : ∑ a, ∑ j, ∑ k, X j k * (T a i j * T a k l) =
      ∑ j, ∑ k, X j k * ∑ a, T a i j * T a k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [h2]
  unfold FierzRelation at hF
  simp_rw [hF]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp_rw [← Finset.sum_mul]
  split_ifs <;> ring

theorem fierz_casimir (T : ι → Matrix n n ℂ) (c d : ℂ) (hF : FierzRelation T c d) :
    ∑ a, T a * T a = (c * (Fintype.card n : ℂ) - d) • (1 : Matrix n n ℂ) := by
  have h := fierz_sandwich T c d hF 1
  simp only [Matrix.mul_one, Matrix.trace_one] at h
  rw [h, sub_smul, smul_smul]

theorem fierz_adjoint_casimir (T : ι → Matrix n n ℂ) (c d : ℂ) (hF : FierzRelation T c d)
    (X : Matrix n n ℂ) :
    ∑ a, ⁅T a, ⁅T a, X⁆⁆ =
      (2 * c * (Fintype.card n : ℂ)) • X - (2 * c * X.trace) • (1 : Matrix n n ℂ) := by
  have expand : ∀ a, ⁅T a, ⁅T a, X⁆⁆ =
      T a * T a * X + X * (T a * T a) - (2 : ℂ) • (T a * X * T a) := by
    intro a
    simp only [Ring.lie_def, two_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, fierz_casimir T c d hF, fierz_sandwich T c d hF X]
  ext i j
  simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> ring

end Generic

noncomputable def colorCoeffR (a : Fin 8) : ℝ :=
  if a = 7 then (2 * Real.sqrt 3)⁻¹ else 1 / 2

noncomputable def colorGen (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((colorCoeffR a : ℝ) : ℂ) • gellMannMatrix a

noncomputable def fierzWeight (a : Fin 8) : ℂ := if a = 7 then 1 / 12 else 1 / 4

theorem colorGen_of_ne_seven {a : Fin 8} (ha : a ≠ 7) :
    colorGen a = (1 / 2 : ℂ) • gellMannMatrix a := by
  simp [colorGen, colorCoeffR, ha]

theorem colorGen_seven :
    colorGen 7 = (((2 * Real.sqrt 3)⁻¹ : ℝ) : ℂ) • gellMannMatrix 7 := by
  simp [colorGen, colorCoeffR]

theorem colorCoeff_mul_self (a : Fin 8) :
    ((colorCoeffR a : ℝ) : ℂ) * ((colorCoeffR a : ℝ) : ℂ) = fierzWeight a := by
  rw [← Complex.ofReal_mul]
  unfold colorCoeffR fierzWeight
  split_ifs
  · rw [← mul_inv]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h12 : (2 * Real.sqrt 3) * (2 * Real.sqrt 3) = 12 := by nlinarith [h3]
    rw [h12]
    norm_num
  · norm_num

theorem colorGen_entry_mul (a : Fin 8) (i j k l : Fin 3) :
    colorGen a i j * colorGen a k l =
      fierzWeight a * (gellMannMatrix a i j * gellMannMatrix a k l) := by
  simp only [colorGen, Matrix.smul_apply, smul_eq_mul]
  rw [← colorCoeff_mul_self]
  ring

theorem colorGen_mul (a b : Fin 8) :
    colorGen a * colorGen b =
      (((colorCoeffR a : ℝ) : ℂ) * ((colorCoeffR b : ℝ) : ℂ)) •
        (gellMannMatrix a * gellMannMatrix b) := by
  simp only [colorGen, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm ((colorCoeffR b : ℝ) : ℂ)]

open Matrix in
theorem colorGen_isHermitian (a : Fin 8) : (colorGen a)ᴴ = colorGen a := by
  rw [colorGen, Matrix.conjTranspose_smul, gellMannMatrix_isHermitian, Complex.star_def,
    Complex.conj_ofReal]

theorem colorGen_traceless (a : Fin 8) : (colorGen a).trace = 0 := by
  rw [colorGen, Matrix.trace_smul, gellMannMatrix_traceless, smul_zero]

theorem gellMannMatrix_trace_gram (a b : Fin 8) :
    (gellMannMatrix a * gellMannMatrix b).trace =
      if a = b then (if a = 7 then 6 else 2) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [gellMannMatrix, Matrix.trace_fin_three] <;>
    norm_num

theorem su3_trace_normalization (a b : Fin 8) :
    (colorGen a * colorGen b).trace = if a = b then 1 / 2 else 0 := by
  rw [colorGen_mul, Matrix.trace_smul, gellMannMatrix_trace_gram, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    rw [colorCoeff_mul_self]
    unfold fierzWeight
    split_ifs <;> norm_num
  · simp [hab]

theorem gellMannMatrix_fierz (i j k l : Fin 3) :
    ∑ a, fierzWeight a * (gellMannMatrix a i j * gellMannMatrix a k l) =
      (1 / 2 : ℂ) * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i l * (1 : Matrix (Fin 3) (Fin 3) ℂ) k j) -
        (1 / 6 : ℂ) *
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j * (1 : Matrix (Fin 3) (Fin 3) ℂ) k l) := by
  rw [Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [gellMannMatrix, fierzWeight] <;> norm_num

theorem su3_fierz_identity : FierzRelation colorGen (1 / 2) (1 / 6) := by
  intro i j k l
  simp_rw [colorGen_entry_mul]
  exact gellMannMatrix_fierz i j k l

theorem su3_fundamental_casimir :
    ∑ a, colorGen a * colorGen a = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [fierz_casimir colorGen (1 / 2) (1 / 6) su3_fierz_identity]
  norm_num

theorem su3_adjoint_casimir_general (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a, ⁅colorGen a, ⁅colorGen a, X⁆⁆ =
      (3 : ℂ) • X - X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [fierz_adjoint_casimir colorGen (1 / 2) (1 / 6) su3_fierz_identity X]
  norm_num

theorem su3_adjoint_casimir (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X.trace = 0) :
    ∑ a, ⁅colorGen a, ⁅colorGen a, X⁆⁆ = (3 : ℂ) • X := by
  rw [su3_adjoint_casimir_general, hX, zero_smul, sub_zero]

theorem su3_fundamental_casimir_eq_formula :
    ∑ a, colorGen a * colorGen a =
      (((3 : ℂ) ^ 2 - 1) / (2 * 3)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [su3_fundamental_casimir]
  norm_num

theorem su3_color_factors :
    (∀ a b : Fin 8, (colorGen a * colorGen b).trace = if a = b then 1 / 2 else 0) ∧
    ∑ a, colorGen a * colorGen a = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ, X.trace = 0 →
      ∑ a, ⁅colorGen a, ⁅colorGen a, X⁆⁆ = (3 : ℂ) • X) :=
  ⟨su3_trace_normalization, su3_fundamental_casimir, su3_adjoint_casimir⟩

open PhysProof.Quantum.Pauli in
noncomputable def su2Gen : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (1 / 2 : ℂ) • σX
  | 1 => (1 / 2 : ℂ) • σY
  | 2 => (1 / 2 : ℂ) • σZ

open PhysProof.Quantum.Pauli in
theorem su2_fundamental_casimir :
    ∑ a, su2Gen a * su2Gen a = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Fin.sum_univ_three]
  simp only [su2Gen, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← smul_add, ← smul_add, casimir_spin_half, smul_smul]
  norm_num

open PhysProof.Quantum.Pauli in
theorem su2_fierz_identity : FierzRelation su2Gen (1 / 2) (1 / 4) := by
  intro i j k l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [su2Gen, σX, σY, σZ] <;> ring_nf <;> norm_num [Complex.I_sq]

open PhysProof.Quantum.Pauli in
theorem su2_trace_normalization (a b : Fin 3) :
    (su2Gen a * su2Gen b).trace = if a = b then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [su2Gen, σX, σY, σZ, Matrix.trace_fin_two, mul_mul_mul_comm _ Complex.I,
      Complex.I_mul_I] <;> norm_num

theorem su2_fundamental_casimir_of_fierz :
    ∑ a, su2Gen a * su2Gen a = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [fierz_casimir su2Gen (1 / 2) (1 / 4) su2_fierz_identity]
  norm_num

theorem su2_adjoint_casimir (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.trace = 0) :
    ∑ a, ⁅su2Gen a, ⁅su2Gen a, X⁆⁆ = (2 : ℂ) • X := by
  rw [fierz_adjoint_casimir su2Gen (1 / 2) (1 / 4) su2_fierz_identity X, hX]
  norm_num

theorem killingForm_e8_e8 (a b : Fin 8) :
    GaugeLieAlgebra.killingForm (e8 a) (e8 b) =
      ∑ k : Fin 8, ∑ m : Fin 8, gellMann k a m * gellMann m b k := by
  unfold GaugeLieAlgebra.killingForm
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [bracketSC, e8, Pi.single_apply]

theorem killingForm_e8_matrix (a b : Fin 8) :
    GaugeLieAlgebra.killingForm (e8 a) (e8 b) =
      if a = b then (if a = 7 then -9 else -3) else 0 := by
  rw [killingForm_e8_e8]
  fin_cases a <;> fin_cases b <;>
    simp [gellMann, gm3raw, Fin.sum_univ_eight] <;> norm_num

noncomputable def su3AntiHermitian (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-(Complex.I / 2)) • gellMannMatrix a

theorem su3AntiHermitian_bracket (b c : Fin 8) :
    ⁅su3AntiHermitian b, su3AntiHermitian c⁆ =
      ∑ a, (gellMann a b c : ℂ) • su3AntiHermitian a := by
  unfold su3AntiHermitian
  rw [smul_lie, lie_smul, gellMannMatrix_bracket_eq, smul_smul, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (Complex.I * (gellMann a b c : ℂ) / 2) * hI

theorem killingForm_eq_six_trace (a b : Fin 8) :
    ((GaugeLieAlgebra.killingForm (e8 a) (e8 b) : ℝ) : ℂ) =
      6 * (su3AntiHermitian a * su3AntiHermitian b).trace := by
  rw [killingForm_e8_matrix]
  unfold su3AntiHermitian
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, gellMannMatrix_trace_gram,
    smul_eq_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  by_cases hab : a = b
  · subst hab
    by_cases h7 : a = 7
    · simp only [h7, ite_true]
      push_cast
      linear_combination (-9 : ℂ) * hI
    · simp only [h7, ite_true, ite_false]
      push_cast
      linear_combination (-3 : ℂ) * hI
  · simp [hab]

theorem naive_rescaled_casimir_diag :
    (∑ a, ((1 / 2 : ℂ) • gellMannMatrix a) * ((1 / 2 : ℂ) • gellMannMatrix a)) 0 0 = 3 / 2 ∧
    (∑ a, ((1 / 2 : ℂ) • gellMannMatrix a) * ((1 / 2 : ℂ) • gellMannMatrix a)) 1 1 = 3 / 2 ∧
    (∑ a, ((1 / 2 : ℂ) • gellMannMatrix a) * ((1 / 2 : ℂ) • gellMannMatrix a)) 2 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_eight, gellMannMatrix, Matrix.sum_apply, Matrix.mul_apply,
      Fin.sum_univ_three] <;> norm_num

theorem naive_rescaled_casimir_not_scalar :
    ¬ ∃ c : ℂ, ∑ a, ((1 / 2 : ℂ) • gellMannMatrix a) * ((1 / 2 : ℂ) • gellMannMatrix a) =
      c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rintro ⟨c, hc⟩
  obtain ⟨h00, -, h22⟩ := naive_rescaled_casimir_diag
  rw [hc] at h00 h22
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h22
  rw [h00] at h22
  norm_num at h22

theorem su3_fierz_needs_singlet_term : ¬ FierzRelation colorGen (1 / 2) 0 := by
  intro h
  have h0 := h 0 0 0 0
  have hF := su3_fierz_identity 0 0 0 0
  rw [h0] at hF
  simp at hF
  norm_num at hF

theorem su3_adjoint_casimir_on_identity :
    ∑ a, ⁅colorGen a, ⁅colorGen a, (1 : Matrix (Fin 3) (Fin 3) ℂ)⁆⁆ = 0 := by
  simp [Ring.lie_def]

theorem su3_adjoint_casimir_needs_traceless :
    ¬ ∀ X : Matrix (Fin 3) (Fin 3) ℂ,
      ∑ a, ⁅colorGen a, ⁅colorGen a, X⁆⁆ = (3 : ℂ) • X := by
  intro h
  have h1 := h 1
  rw [su3_adjoint_casimir_on_identity] at h1
  have := congrFun (congrFun h1 0) 0
  simp at this

example : (4 / 3 : ℂ) = ((3 : ℂ) ^ 2 - 1) / (2 * 3) := by norm_num
example : (3 / 4 : ℂ) = ((2 : ℂ) ^ 2 - 1) / (2 * 2) := by norm_num

example : (colorGen 7 * colorGen 7).trace = 1 / 2 := by
  simpa using su3_trace_normalization 7 7

example : (colorGen 2 * colorGen 7).trace = 0 := by
  simpa using su3_trace_normalization 2 7

example : (su2Gen 1 * su2Gen 1).trace = 1 / 2 := by
  simpa using su2_trace_normalization 1 1

example : ∑ a, ⁅colorGen a, ⁅colorGen a, gellMannMatrix 0⁆⁆ = (3 : ℂ) • gellMannMatrix 0 :=
  su3_adjoint_casimir _ (gellMannMatrix_traceless 0)

example : ∑ a, ⁅colorGen a, ⁅colorGen a, colorGen 7⁆⁆ = (3 : ℂ) • colorGen 7 :=
  su3_adjoint_casimir _ (colorGen_traceless 7)

example : GaugeLieAlgebra.killingForm (e8 2) (e8 2) = -3 := by
  simpa using killingForm_e8_matrix 2 2
example : GaugeLieAlgebra.killingForm (e8 7) (e8 7) = -9 := by
  simpa using killingForm_e8_matrix 7 7
example : GaugeLieAlgebra.killingForm (e8 0) (e8 7) = 0 := by
  simpa using killingForm_e8_matrix 0 7

example : GaugeLieAlgebra.killingForm (e8 3) (e8 3) = -3 := by
  simpa using killingForm_e8_matrix 3 3

assert_pure_kernel fierz_sandwich
assert_pure_kernel fierz_casimir
assert_pure_kernel fierz_adjoint_casimir
assert_pure_kernel colorGen_of_ne_seven
assert_pure_kernel colorGen_seven
assert_pure_kernel colorCoeff_mul_self
assert_pure_kernel colorGen_entry_mul
assert_pure_kernel colorGen_mul
assert_pure_kernel colorGen_isHermitian
assert_pure_kernel colorGen_traceless
assert_pure_kernel gellMannMatrix_trace_gram
assert_pure_kernel su3_trace_normalization
assert_pure_kernel gellMannMatrix_fierz
assert_pure_kernel su3_fierz_identity
assert_pure_kernel su3_fundamental_casimir
assert_pure_kernel su3_adjoint_casimir_general
assert_pure_kernel su3_adjoint_casimir
assert_pure_kernel su3_fundamental_casimir_eq_formula
assert_pure_kernel su3_color_factors
assert_pure_kernel su2_fundamental_casimir
assert_pure_kernel su2_trace_normalization
assert_pure_kernel su2_fierz_identity
assert_pure_kernel su2_fundamental_casimir_of_fierz
assert_pure_kernel su2_adjoint_casimir
assert_pure_kernel killingForm_e8_e8
assert_pure_kernel killingForm_e8_matrix
assert_pure_kernel su3AntiHermitian_bracket
assert_pure_kernel killingForm_eq_six_trace
assert_pure_kernel naive_rescaled_casimir_diag
assert_pure_kernel naive_rescaled_casimir_not_scalar
assert_pure_kernel su3_fierz_needs_singlet_term
assert_pure_kernel su3_adjoint_casimir_on_identity
assert_pure_kernel su3_adjoint_casimir_needs_traceless

end PhysProof.QFT.SU3ColorFactors
