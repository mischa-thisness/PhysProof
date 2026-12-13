import PhysProof.Physics.Quantum.UniversalCloningBound
import PhysProof.Util.AssertPureKernel

/-! Sharp classical qubit teleportation benchmark — The arbitrary channel data are finite positive POVM effects summing to identity and positive trace-one prepared states. -/

set_option linter.style.longLine false
namespace PhysProof.Quantum.ClassicalTeleportation
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise Kronecker
open UniversalCloning (QMatrix IsPureInput pauliInput pauliInput_pure)

structure Channel (ι : Type*) [Fintype ι] where
  effect : ι → QMatrix
  effect_pos : ∀ i, (effect i).PosSemidef
  effect_sum : ∑ i, effect i = 1
  prepared : ι → QMatrix
  prepared_state : ∀ i, IdentityChannel.IsState (prepared i)

def Channel.map {ι : Type*} [Fintype ι] (C : Channel ι) (P : QMatrix) : QMatrix :=
  ∑ i, (C.effect i * P).trace • C.prepared i

set_option backward.isDefEq.respectTransparency false in
theorem trace_product_nonneg {A B : QMatrix}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (0 : ℂ) ≤ (A * B).trace := by
  letI := Matrix.IsHermitian.instContinuousFunctionalCalculus (n := Fin 2) (𝕜 := ℂ)
  letI := Matrix.instNonnegSpectrumClass (n := Fin 2) (𝕜 := ℂ)
  obtain ⟨X, hX⟩ : ∃ X : QMatrix, B = star X * X :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h := (hA.mul_mul_conjTranspose_same X).trace_nonneg
  rw [Matrix.trace_mul_cycle] at h
  rw [hX, Matrix.star_eq_conjTranspose]
  simpa only [Matrix.trace_mul_comm (Xᴴ * X) A] using h

theorem Channel.map_trace {ι : Type*} [Fintype ι] (C : Channel ι) (P : QMatrix) :
    (C.map P).trace = P.trace := by
  simp only [Channel.map, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    fun i => (C.prepared_state i).2, mul_one]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, C.effect_sum, Matrix.one_mul]

theorem Channel.map_state {ι : Type*} [Fintype ι] (C : Channel ι) (P : QMatrix)
    (hP : IdentityChannel.IsState P) : IdentityChannel.IsState (C.map P) := by
  refine ⟨?_, (C.map_trace P).trans hP.2⟩
  apply Matrix.posSemidef_sum
  intro i _
  exact PosSemidef.smul (C.prepared_state i).1 (trace_product_nonneg (C.effect_pos i) hP.1)

def Channel.choi {ι : Type*} [Fintype ι] (C : Channel ι) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i, C.prepared i ⊗ₖ (C.effect i).transpose

theorem Channel.choi_pos {ι : Type*} [Fintype ι] (C : Channel ι) :
    C.choi.PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  exact (C.prepared_state i).1.PosSemidef_kronecker (C.effect_pos i).transpose

theorem Channel.choi_traceLeft {ι : Type*} [Fintype ι] (C : Channel ι) :
    C.choi.traceLeft = 1 := by
  ext a b
  simp only [Channel.choi, Matrix.traceLeft, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ i, (C.prepared i).trace * C.effect i b a) = (1 : QMatrix) a b
  simp only [fun i => (C.prepared_state i).2, one_mul]
  have h := congrFun (congrFun C.effect_sum b) a
  simpa only [Matrix.sum_apply, Matrix.one_apply, eq_comm] using h

def Channel.toCPTP {ι : Type*} [Fintype ι] (C : Channel ι) : CPTPMap (Fin 2) (Fin 2) :=
  CPTPMap.CPTP_of_choi_PSD_Tr C.choi_pos C.choi_traceLeft

theorem Channel.toCPTP_map {ι : Type*} [Fintype ι] (C : Channel ι) (P : QMatrix) :
    C.toCPTP.map P = C.map P := by
  change (MatrixMap.of_choi_matrix C.choi) P = C.map P
  ext a b
  simp only [MatrixMap.of_choi_matrix, Channel.choi, Channel.map,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.kronecker_apply, Matrix.transpose_apply,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def fidelity {ι : Type*} [Fintype ι] (C : Channel ι) (P : QMatrix) : ℝ :=
  (C.map P * P).trace.re

def sixStateFidelity {ι : Type*} [Fintype ι] (C : Channel ι) : ℝ :=
  (∑ s : Fin 6, fidelity C (pauliInput s)) / 6

theorem pauli_second_moment (A B : QMatrix) :
    ∑ s : Fin 6, (A * pauliInput s).trace * (B * pauliInput s).trace =
      A.trace * B.trace + (A * B).trace := by
  apply Complex.ext <;>
    simp [pauliInput, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem sixStateFidelity_formula {ι : Type*} [Fintype ι] (C : Channel ι) :
    sixStateFidelity C =
      (∑ i, ((C.effect i).trace.re + (C.effect i * C.prepared i).trace.re)) / 6 := by
  unfold sixStateFidelity fidelity Channel.map
  simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.re_sum, pauli_second_moment, (C.prepared_state i).2]
  simp

theorem sixStateFidelity_le {ι : Type*} [Fintype ι] (C : Channel ι) :
    sixStateFidelity C ≤ 2/3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    add_le_add_left (IdentityChannel.state_measurement_prob_le_trace
      (C.prepared_state i) (C.effect_pos i)) (C.effect i).trace.re)
  have ht : ∑ i, (C.effect i).trace.re = 2 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, C.effect_sum]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [sixStateFidelity_formula]
  simp only [Finset.sum_add_distrib, ht] at h
  rw [Finset.sum_add_distrib, ht]
  linarith

theorem universal_fidelity_le {ι : Type*} [Fintype ι] (C : Channel ι) (F : ℝ)
    (hF : ∀ P : QMatrix, IsPureInput P → F ≤ fidelity C P) : F ≤ 2/3 := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => hF (pauliInput s) (pauliInput_pure s))
  have hb := sixStateFidelity_le C
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold sixStateFidelity at hb
  norm_num at hs
  linarith

theorem pauli_effect_sum : ∑ s : Fin 6, (1/3 : ℂ) • pauliInput s = (1 : QMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliInput, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_succ,
      Matrix.one_apply] <;> ring

def pauliChannel : Channel (Fin 6) where
  effect s := (1/3 : ℂ) • pauliInput s
  effect_pos s := PosSemidef.smul (pauliInput_pure s).1 (by
    change (0 : ℂ) ≤ 1/3
    norm_num [Complex.nonneg_iff])
  effect_sum := pauli_effect_sum
  prepared := pauliInput
  prepared_state s := ⟨(pauliInput_pure s).1, (pauliInput_pure s).2.1⟩

theorem pauliChannel_map (P : QMatrix) :
    pauliChannel.map P = (1/3 : ℂ) • (P + P.trace • (1 : QMatrix)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Channel.map, pauliChannel, pauliInput, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im] <;>
    constructor <;> ring

theorem pauliChannel_fidelity (P : QMatrix) (hP : IsPureInput P) :
    fidelity pauliChannel P = 2/3 := by
  unfold fidelity
  rw [pauliChannel_map, hP.2.1]
  norm_num [Matrix.smul_mul, Matrix.add_mul, hP.2.2, Matrix.trace_add,
    Matrix.trace_smul, hP.2.1, Complex.mul_re]

theorem pauliChannel_sixStateFidelity : sixStateFidelity pauliChannel = 2/3 := by
  unfold sixStateFidelity
  simp only [fun s => pauliChannel_fidelity (pauliInput s) (pauliInput_pure s)]
  norm_num

def fixedOutputChannel : Channel Unit where
  effect _ := 1
  effect_pos _ := Matrix.PosSemidef.one
  effect_sum := by simp
  prepared _ := pauliInput 0
  prepared_state _ := ⟨(pauliInput_pure 0).1, (pauliInput_pure 0).2.1⟩

theorem fixedOutputChannel_known_input : fidelity fixedOutputChannel (pauliInput 0) = 1 := by
  norm_num [fidelity, Channel.map, fixedOutputChannel, pauliInput, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem individual_input_can_exceed_ceiling :
    ∃ (C : Channel Unit) (P : QMatrix), IsPureInput P ∧ (2/3 : ℝ) < fidelity C P := by
  refine ⟨fixedOutputChannel, pauliInput 0, pauliInput_pure 0, ?_⟩
  rw [fixedOutputChannel_known_input]
  norm_num

theorem ceiling_below_two_thirds_rejected :
    ¬ fidelity pauliChannel (pauliInput 0) ≤ (66/100 : ℝ) := by
  rw [pauliChannel_fidelity _ (pauliInput_pure 0)]
  norm_num

theorem fidelity_eighty_percent_rejected {ι : Type*} [Fintype ι] (C : Channel ι) :
    ¬ (∀ P : QMatrix, IsPureInput P → (80/100 : ℝ) ≤ fidelity C P) := by
  intro h
  have hb := universal_fidelity_le C (80/100) h
  norm_num at hb

theorem classical_teleportation_optimal :
    (∀ (ι : Type) [Fintype ι] (C : Channel ι), sixStateFidelity C ≤ 2/3) ∧
    (∀ P : QMatrix, IsPureInput P → fidelity pauliChannel P = 2/3) :=
  ⟨fun _ _ C => sixStateFidelity_le C, pauliChannel_fidelity⟩

example : IdentityChannel.IsState (pauliChannel.map (pauliInput 0)) :=
  pauliChannel.map_state _ ⟨(pauliInput_pure 0).1, (pauliInput_pure 0).2.1⟩

example : sixStateFidelity pauliChannel = 2/3 := pauliChannel_sixStateFidelity

assert_pure_kernel individual_input_can_exceed_ceiling
assert_pure_kernel Channel.map_state
assert_pure_kernel Channel.toCPTP
assert_pure_kernel Channel.toCPTP_map
assert_pure_kernel classical_teleportation_optimal
assert_pure_kernel ceiling_below_two_thirds_rejected
assert_pure_kernel fidelity_eighty_percent_rejected
assert_pure_kernel sixStateFidelity_le
assert_pure_kernel universal_fidelity_le
assert_pure_kernel pauliChannel_fidelity
end
end PhysProof.Quantum.ClassicalTeleportation
