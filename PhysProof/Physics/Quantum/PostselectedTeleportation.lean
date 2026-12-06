import PhysProof.Physics.Quantum.ClassicalTeleportationBound
import Mathlib.Util.AssertNoSorry

/-! Postselected classical teleportation — Successful effects are positive, their sum is bounded above by the identity. -/

set_option linter.style.longLine false

namespace PhysProof.Quantum.PostselectedTeleportation
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise Kronecker
open UniversalCloning (QMatrix IsPureInput pauliInput pauliInput_pure)
open ClassicalTeleportation (trace_product_nonneg pauli_second_moment)

structure Instrument (ι : Type*) [Fintype ι] where
  effect : ι → QMatrix
  effect_pos : ∀ i, (effect i).PosSemidef
  failure_pos : (1 - ∑ i, effect i).PosSemidef
  prepared : ι → QMatrix
  prepared_state : ∀ i, IdentityChannel.IsState (prepared i)

def Instrument.map {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix) : QMatrix :=
  ∑ i, (C.effect i * P).trace • C.prepared i

def success {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix) : ℝ :=
  (C.map P).trace.re

def jointScore {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix) : ℝ :=
  (C.map P * P).trace.re

def conditionalScore {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix) : ℝ :=
  jointScore C P / success C P

def sixStateSuccess {ι : Type*} [Fintype ι] (C : Instrument ι) : ℝ :=
  (∑ s : Fin 6, success C (pauliInput s)) / 6

def sixStateJointScore {ι : Type*} [Fintype ι] (C : Instrument ι) : ℝ :=
  (∑ s : Fin 6, jointScore C (pauliInput s)) / 6

def pooledScore {ι : Type*} [Fintype ι] (C : Instrument ι) : ℝ :=
  sixStateJointScore C / sixStateSuccess C

def meanConditionalScore {ι : Type*} [Fintype ι] (C : Instrument ι) : ℝ :=
  (∑ s : Fin 6, conditionalScore C (pauliInput s)) / 6

theorem Instrument.map_trace {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix) :
    (C.map P).trace = ((∑ i, C.effect i) * P).trace := by
  simp only [Instrument.map, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    fun i => (C.prepared_state i).2, mul_one, Matrix.sum_mul]

theorem Instrument.map_pos {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix)
    (hP : P.PosSemidef) : (C.map P).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  exact PosSemidef.smul (C.prepared_state i).1 (trace_product_nonneg (C.effect_pos i) hP)

theorem success_nonneg {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix)
    (hP : P.PosSemidef) : 0 ≤ success C P := by
  exact ((C.map_pos P hP).trace_nonneg).1

theorem Instrument.map_trace_le {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix)
    (hP : P.PosSemidef) : (C.map P).trace.re ≤ P.trace.re := by
  have h := (trace_product_nonneg C.failure_pos hP).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
  simp only [Complex.zero_re] at h
  rw [C.map_trace]
  linarith

theorem success_le_one {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix)
    (hP : IdentityChannel.IsState P) : success C P ≤ 1 := by
  have h := C.map_trace_le P hP.1
  simpa only [success, hP.2, Complex.one_re] using h

def Instrument.choi {ι : Type*} [Fintype ι] (C : Instrument ι) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i, C.prepared i ⊗ₖ (C.effect i).transpose

theorem Instrument.choi_pos {ι : Type*} [Fintype ι] (C : Instrument ι) :
    C.choi.PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  exact (C.prepared_state i).1.PosSemidef_kronecker (C.effect_pos i).transpose

theorem Instrument.of_choi_map {ι : Type*} [Fintype ι]
    (C : Instrument ι) (P : QMatrix) :
    (MatrixMap.of_choi_matrix C.choi) P = C.map P := by
  ext a b
  simp only [MatrixMap.of_choi_matrix, Instrument.choi, Instrument.map,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.kronecker_apply, Matrix.transpose_apply,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def Instrument.complete {ι : Type*} [Fintype ι] (C : Instrument ι) :
    ClassicalTeleportation.Channel (Option ι) where
  effect o := match o with
    | none => 1 - ∑ i, C.effect i
    | some i => C.effect i
  effect_pos o := by cases o with
    | none => exact C.failure_pos
    | some i => exact C.effect_pos i
  effect_sum := by simp [Fintype.sum_option]
  prepared o := match o with
    | none => pauliInput 0
    | some i => C.prepared i
  prepared_state o := by cases o with
    | none => exact ⟨(pauliInput_pure 0).1, (pauliInput_pure 0).2.1⟩
    | some i => exact C.prepared_state i

theorem Instrument.complete_map {ι : Type*} [Fintype ι] (C : Instrument ι) (P : QMatrix) :
    C.complete.map P =
      ((1 - ∑ i, C.effect i) * P).trace • pauliInput 0 + C.map P := by
  simp [ClassicalTeleportation.Channel.map, Instrument.complete, Instrument.map,
    Fintype.sum_option]

theorem pauli_first_moment : ∑ s : Fin 6, pauliInput s = (3 : ℂ) • (1 : QMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliInput, Matrix.sum_apply, Matrix.smul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> ring

theorem sixStateSuccess_formula {ι : Type*} [Fintype ι] (C : Instrument ι) :
    sixStateSuccess C = (∑ i, (C.effect i).trace.re) / 2 := by
  unfold sixStateSuccess success
  simp_rw [C.map_trace]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, pauli_first_moment]
  simp [Matrix.trace_smul, Matrix.trace_sum, Complex.mul_re]
  ring

theorem sixStateJointScore_formula {ι : Type*} [Fintype ι] (C : Instrument ι) :
    sixStateJointScore C =
      (∑ i, ((C.effect i).trace.re + (C.effect i * C.prepared i).trace.re)) / 6 := by
  unfold sixStateJointScore jointScore Instrument.map
  simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.re_sum, pauli_second_moment, (C.prepared_state i).2]
  simp

theorem sixStateJointScore_le {ι : Type*} [Fintype ι] (C : Instrument ι) :
    sixStateJointScore C ≤ (2/3) * sixStateSuccess C := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    add_le_add_left (IdentityChannel.state_measurement_prob_le_trace
      (C.prepared_state i) (C.effect_pos i)) (C.effect i).trace.re)
  rw [sixStateJointScore_formula, sixStateSuccess_formula]
  simp only [Finset.sum_add_distrib] at h ⊢
  linarith

theorem pooledScore_le {ι : Type*} [Fintype ι] (C : Instrument ι)
    (hS : 0 < sixStateSuccess C) : pooledScore C ≤ 2/3 := by
  exact (div_le_iff₀ hS).2 (sixStateJointScore_le C)

theorem sixStateSuccess_eq_of_uniform {ι : Type*} [Fintype ι]
    (C : Instrument ι) (p : ℝ) (hp : ∀ s : Fin 6, success C (pauliInput s) = p) :
    sixStateSuccess C = p := by
  simp [sixStateSuccess, hp]

theorem meanConditionalScore_eq_pooled_of_uniform {ι : Type*} [Fintype ι]
    (C : Instrument ι) (p : ℝ) (hp : ∀ s : Fin 6, success C (pauliInput s) = p) :
    meanConditionalScore C = pooledScore C := by
  unfold meanConditionalScore conditionalScore pooledScore
  simp_rw [hp]
  rw [sixStateSuccess_eq_of_uniform C p hp]
  simp only [← Finset.sum_div, sixStateJointScore]
  ring

theorem meanConditionalScore_le_of_uniform {ι : Type*} [Fintype ι]
    (C : Instrument ι) (p : ℝ) (hp : 0 < p)
    (huniform : ∀ s : Fin 6, success C (pauliInput s) = p) :
    meanConditionalScore C ≤ 2/3 := by
  rw [meanConditionalScore_eq_pooled_of_uniform C p huniform]
  apply pooledScore_le
  rwa [sixStateSuccess_eq_of_uniform C p huniform]

def halfPauli : Instrument (Fin 6) where
  effect s := (1/6 : ℂ) • pauliInput s
  effect_pos s := PosSemidef.smul (pauliInput_pure s).1 (by
    norm_num [Complex.nonneg_iff])
  failure_pos := by
    rw [← Finset.smul_sum, pauli_first_moment, smul_smul]
    convert (Matrix.PosSemidef.one : (1 : QMatrix).PosSemidef).smul
      (show (0 : ℂ) ≤ 1/2 by norm_num [Complex.nonneg_iff]) using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  prepared := pauliInput
  prepared_state s := ⟨(pauliInput_pure s).1, (pauliInput_pure s).2.1⟩

theorem halfPauli_success (s : Fin 6) : success halfPauli (pauliInput s) = 1/2 := by
  fin_cases s <;>
    norm_num [success, Instrument.map, halfPauli, pauliInput, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im, Complex.I_mul_I]

theorem halfPauli_jointScore (s : Fin 6) : jointScore halfPauli (pauliInput s) = 1/3 := by
  fin_cases s <;>
    norm_num [jointScore, Instrument.map, halfPauli, pauliInput, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im, Complex.I_mul_I]

theorem halfPauli_sharp : sixStateSuccess halfPauli = 1/2 ∧ pooledScore halfPauli = 2/3 := by
  constructor
  · exact sixStateSuccess_eq_of_uniform halfPauli (1/2) halfPauli_success
  · norm_num [pooledScore, sixStateJointScore, sixStateSuccess,
      halfPauli_success, halfPauli_jointScore]

def neverSucceeds : Instrument Unit where
  effect _ := 0
  effect_pos _ := Matrix.PosSemidef.zero
  failure_pos := by simpa using (Matrix.PosSemidef.one : (1 : QMatrix).PosSemidef)
  prepared _ := pauliInput 0
  prepared_state _ := ⟨(pauliInput_pure 0).1, (pauliInput_pure 0).2.1⟩

theorem neverSucceeds_no_success : ¬ 0 < sixStateSuccess neverSucceeds := by
  norm_num [sixStateSuccess, success, Instrument.map, neverSucceeds]

def biasedHerald : Instrument (Fin 2) where
  effect i := if i = 0 then pauliInput 0 else (1/3 : ℂ) • pauliInput 1
  effect_pos i := by
    split_ifs
    · exact (pauliInput_pure 0).1
    · exact PosSemidef.smul (pauliInput_pure 1).1 (by norm_num [Complex.nonneg_iff])
  failure_pos := by
    convert (pauliInput_pure 1).1.smul
      (show (0 : ℂ) ≤ 2/3 by norm_num [Complex.nonneg_iff]) using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pauliInput, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  prepared _ := pauliInput 0
  prepared_state _ := ⟨(pauliInput_pure 0).1, (pauliInput_pure 0).2.1⟩

theorem biasedHerald_success_pos (s : Fin 6) : 0 < success biasedHerald (pauliInput s) := by
  fin_cases s <;>
    norm_num [success, Instrument.map, biasedHerald, pauliInput, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_two]

theorem biasedHerald_unequal_success :
    success biasedHerald (pauliInput 0) = 1 ∧
    success biasedHerald (pauliInput 1) = 1/3 := by
  norm_num [success, Instrument.map, biasedHerald, pauliInput, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_two]

theorem biasedHerald_scores :
    pooledScore biasedHerald = 7/12 ∧ meanConditionalScore biasedHerald = 1/2 := by
  norm_num [pooledScore, sixStateJointScore, sixStateSuccess, meanConditionalScore,
    conditionalScore, jointScore, success, Instrument.map, biasedHerald, pauliInput,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im, Complex.I_mul_I]

theorem scores_can_differ :
    ∃ C : Instrument (Fin 2), (∀ s : Fin 6, 0 < success C (pauliInput s)) ∧
      pooledScore C ≠ meanConditionalScore C := by
  refine ⟨biasedHerald, biasedHerald_success_pos, ?_⟩
  rw [biasedHerald_scores.1, biasedHerald_scores.2]
  norm_num

theorem lowered_ceiling_rejected : ¬ pooledScore halfPauli ≤ (66/100 : ℝ) := by
  rw [halfPauli_sharp.2]
  norm_num

example : (halfPauli.complete.toCPTP).map (pauliInput 0) =
    halfPauli.complete.map (pauliInput 0) := halfPauli.complete.toCPTP_map _

example : pooledScore halfPauli ≤ 2/3 := pooledScore_le halfPauli (by rw [halfPauli_sharp.1]; norm_num)

example : meanConditionalScore halfPauli ≤ 2/3 :=
  meanConditionalScore_le_of_uniform halfPauli (1/2) (by norm_num) halfPauli_success

assert_no_sorry pooledScore_le
assert_no_sorry meanConditionalScore_le_of_uniform
assert_no_sorry halfPauli_sharp
assert_no_sorry scores_can_differ
assert_pure_kernel Instrument.map_pos
assert_pure_kernel Instrument.map_trace_le
assert_pure_kernel success_nonneg
assert_pure_kernel success_le_one
assert_pure_kernel Instrument.choi_pos
assert_pure_kernel Instrument.of_choi_map
assert_pure_kernel Instrument.complete
assert_pure_kernel Instrument.complete_map
assert_pure_kernel sixStateJointScore_le
assert_pure_kernel pooledScore_le
assert_pure_kernel meanConditionalScore_le_of_uniform
assert_pure_kernel halfPauli_sharp
assert_pure_kernel neverSucceeds_no_success
assert_pure_kernel biasedHerald_success_pos
assert_pure_kernel biasedHerald_scores
assert_pure_kernel scores_can_differ
assert_pure_kernel lowered_ceiling_rejected

end
end PhysProof.Quantum.PostselectedTeleportation
