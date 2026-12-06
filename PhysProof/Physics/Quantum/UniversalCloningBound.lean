import QuantumInfo.Finite.CPTPMap.CPTP
import PhysProof.Physics.Quantum.IdentityChannelCapacity
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Universal qubit cloning: the five-sixths ceiling — The channel ranges over all completely positive trace-preserving maps from one qubit to two qubits. -/

namespace PhysProof.Quantum.UniversalCloning
noncomputable section
open Matrix
open scoped ComplexOrder Kronecker

abbrev Qubit := Fin 2
abbrev Pair := Qubit × Qubit
abbrev ChoiIndex := Pair × Qubit
abbrev Channel := CPTPMap Qubit Pair
abbrev QMatrix := Matrix Qubit Qubit ℂ

def IsPureInput (P : QMatrix) : Prop :=
  P.PosSemidef ∧ P.trace = 1 ∧ P * P = P

def fidelityA (C : Channel) (P : QMatrix) : ℝ :=
  ((C.map P) * (P ⊗ₖ (1 : QMatrix))).trace.re

def fidelityB (C : Channel) (P : QMatrix) : ℝ :=
  ((C.map P) * ((1 : QMatrix) ⊗ₖ P)).trace.re

def pauliVector : Fin 6 → Qubit → ℂ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -1], ![1, Complex.I], ![1, -Complex.I]]

def pauliWeight : Fin 6 → ℝ := ![1, 1, 1/2, 1/2, 1/2, 1/2]

def pauliInput : Fin 6 → QMatrix :=
  ![!![1, 0; 0, 0], !![0, 0; 0, 1],
    !![1/2, 1/2; 1/2, 1/2], !![1/2, -1/2; -1/2, 1/2],
    !![1/2, -Complex.I/2; Complex.I/2, 1/2],
    !![1/2, Complex.I/2; -Complex.I/2, 1/2]]

theorem pauliInput_outer (s : Fin 6) :
    pauliInput s = (pauliWeight s : ℂ) •
      vecMulVec (pauliVector s) (star (pauliVector s)) := by
  ext i j
  change pauliInput s i j =
    (pauliWeight s : ℂ) * (pauliVector s i * star (pauliVector s j))
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliInput, pauliWeight, pauliVector] <;> ring

theorem pauliInput_pure (s : Fin 6) : IsPureInput (pauliInput s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pauliInput_outer]
    apply PosSemidef.smul (PosSemidef.outer_self_conj _)
    change (0 : ℂ) ≤ (pauliWeight s : ℂ)
    exact_mod_cast (by fin_cases s <;> norm_num [pauliWeight] : (0 : ℝ) ≤ pauliWeight s)
  · fin_cases s <;>
      norm_num [pauliInput, pauliVector, pauliWeight, Matrix.trace, Fin.sum_univ_two,
        Matrix.diag, Matrix.vecMulVec, Complex.I_mul_I]
  · ext i j
    fin_cases s <;> fin_cases i <;> fin_cases j <;>
      norm_num [pauliInput, pauliVector, pauliWeight, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.vecMulVec, Complex.I_mul_I] <;>
      ring_nf <;> norm_num [Complex.I_sq]

def sixStateFidelity (C : Channel) : ℝ :=
  (∑ s : Fin 6, (fidelityA C (pauliInput s) + fidelityB C (pauliInput s))) / 12

def scoreOperator : Matrix ChoiIndex ChoiIndex ℂ :=
  (1/12 : ℂ) • ∑ s : Fin 6,
    ((pauliInput s ⊗ₖ (1 : QMatrix)) + ((1 : QMatrix) ⊗ₖ pauliInput s)) ⊗ₖ
      (pauliInput s).transpose

def certificateVector : Fin 6 → ChoiIndex → ℂ :=
  ![fun p => if p = ((0,0),0) then 1 else
      if p = ((0,1),1) ∨ p = ((1,0),1) then -1 else 0,
    fun p => if p = ((0,1),1) then 1 else if p = ((1,0),1) then -1 else 0,
    fun p => if p = ((1,1),1) then 1 else
      if p = ((0,1),0) ∨ p = ((1,0),0) then -1 else 0,
    fun p => if p = ((0,1),0) then 1 else if p = ((1,0),0) then -1 else 0,
    fun p => if p = ((0,0),1) then 1 else 0,
    fun p => if p = ((1,1),0) then 1 else 0]

def certificateWeight : Fin 6 → ℝ := ![1/12, 1/12, 1/12, 1/12, 1/4, 1/4]

set_option maxHeartbeats 1600000 in
theorem score_certificate :
    (5/12 : ℂ) • (1 : Matrix ChoiIndex ChoiIndex ℂ) - scoreOperator =
      ∑ k : Fin 6, (certificateWeight k : ℂ) •
        vecMulVec (certificateVector k) (star (certificateVector k)) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    apply Complex.ext <;>
    norm_num [scoreOperator, pauliInput, certificateVector, certificateWeight,
      Matrix.sum_apply, Fin.sum_univ_succ, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im]

theorem score_le :
    ((5/12 : ℂ) • (1 : Matrix ChoiIndex ChoiIndex ℂ) - scoreOperator).PosSemidef := by
  rw [score_certificate]
  apply Matrix.posSemidef_sum
  intro k _
  apply PosSemidef.smul (PosSemidef.outer_self_conj _)
  change (0 : ℂ) ≤ (certificateWeight k : ℂ)
  exact_mod_cast (by fin_cases k <;> norm_num [certificateWeight] :
    (0 : ℝ) ≤ certificateWeight k)

theorem choi_pairing (C : Channel) (P : QMatrix) (O : Matrix Pair Pair ℂ) :
    ((C.map P) * O).trace = (C.choi * (O ⊗ₖ P.transpose)).trace := by
  calc
    _ = ((MatrixMap.of_choi_matrix C.choi) P * O).trace := by
      rw [CPTPMap.choi, MatrixMap.choi_map_inv]
    _ = _ := by
      simp only [MatrixMap.of_choi_matrix, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.of_apply]
      ring

theorem sixStateFidelity_eq_choi (C : Channel) :
    sixStateFidelity C = (C.choi * scoreOperator).trace.re := by
  have hc : (C.choi * scoreOperator).trace = (1/12 : ℂ) *
      ∑ s : Fin 6, (((C.map (pauliInput s)) *
        (pauliInput s ⊗ₖ (1 : QMatrix))).trace +
        ((C.map (pauliInput s)) * ((1 : QMatrix) ⊗ₖ pauliInput s)).trace) := by
    simp only [scoreOperator, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [← choi_pairing, Matrix.mul_add, Matrix.trace_add]
  rw [hc]
  simp [sixStateFidelity, fidelityA, fidelityB, Complex.mul_re, Complex.re_sum,
    ← Finset.sum_add_distrib, div_eq_mul_inv, mul_comm]

theorem sixStateFidelity_le (C : Channel) : sixStateFidelity C ≤ 5/6 := by
  rw [sixStateFidelity_eq_choi]
  have h := IdentityChannel.trace_product_mono C.choi_PSD_of_CPTP score_le
  have ht : C.choi.trace = 2 := by simpa using C.Tr_of_choi_of_CPTP
  convert h using 1 <;>
    norm_num [CPTPMap.choi, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ht,
      smul_eq_mul, Complex.mul_re, C.Tr_of_choi_of_CPTP]

theorem universal_cloning_fidelity_le (C : Channel) (F : ℝ)
    (hF : ∀ P : QMatrix, IsPureInput P →
      F ≤ fidelityA C P ∧ F ≤ fidelityB C P) : F ≤ 5/6 := by
  have hs : ∑ s : Fin 6, (F + F) ≤
      ∑ s : Fin 6, (fidelityA C (pauliInput s) + fidelityB C (pauliInput s)) :=
    Finset.sum_le_sum fun s _ => add_le_add
      (hF _ (pauliInput_pure s)).1 (hF _ (pauliInput_pure s)).2
  have hb := sixStateFidelity_le C
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold sixStateFidelity at hb
  norm_num at hs
  linarith

def bhChoiVector : Fin 2 → ChoiIndex → ℂ :=
  ![fun p => if p = ((0,0),0) then 2 else
      if p = ((0,1),1) ∨ p = ((1,0),1) then 1 else 0,
    fun p => if p = ((1,1),1) then 2 else
      if p = ((0,1),0) ∨ p = ((1,0),0) then 1 else 0]

def bhChoi : Matrix ChoiIndex ChoiIndex ℂ :=
  (1/6 : ℂ) • ∑ m : Fin 2, vecMulVec (bhChoiVector m) (star (bhChoiVector m))

theorem bhChoi_pos : bhChoi.PosSemidef := by
  apply PosSemidef.smul
  · exact Matrix.posSemidef_sum _ fun m _ => PosSemidef.outer_self_conj _
  · norm_num [Complex.nonneg_iff]

theorem bhChoi_traceLeft : bhChoi.traceLeft = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bhChoi, bhChoiVector, Matrix.traceLeft, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, map_ofNat]

def bhChannel : Channel := CPTPMap.CPTP_of_choi_PSD_Tr bhChoi_pos bhChoi_traceLeft

theorem bhChannel_fidelityA_formula (P : QMatrix) :
    fidelityA bhChannel P =
      ((2/3 : ℂ) * (P*P).trace + (1/6 : ℂ) * P.trace^2).re := by
  change (((MatrixMap.of_choi_matrix bhChoi) P) *
    (P ⊗ₖ (1 : QMatrix))).trace.re = _
  congr 1
  norm_num [bhChoi, bhChoiVector, MatrixMap.of_choi_matrix,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, map_ofNat]
  ring

theorem bhChannel_fidelityB_formula (P : QMatrix) :
    fidelityB bhChannel P =
      ((2/3 : ℂ) * (P*P).trace + (1/6 : ℂ) * P.trace^2).re := by
  change (((MatrixMap.of_choi_matrix bhChoi) P) *
    ((1 : QMatrix) ⊗ₖ P)).trace.re = _
  congr 1
  norm_num [bhChoi, bhChoiVector, MatrixMap.of_choi_matrix,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, map_ofNat]
  ring

theorem bhChannel_fidelity (P : QMatrix) (hP : IsPureInput P) :
    fidelityA bhChannel P = 5/6 ∧ fidelityB bhChannel P = 5/6 := by
  rw [bhChannel_fidelityA_formula, bhChannel_fidelityB_formula, hP.2.2, hP.2.1]
  norm_num

theorem universal_cloning_optimal :
    (∀ (C : Channel) (F : ℝ),
      (∀ P : QMatrix, IsPureInput P → F ≤ fidelityA C P ∧ F ≤ fidelityB C P) →
      F ≤ 5/6) ∧
    ∃ C : Channel, ∀ P : QMatrix, IsPureInput P →
      fidelityA C P = 5/6 ∧ fidelityB C P = 5/6 :=
  ⟨universal_cloning_fidelity_le, bhChannel, bhChannel_fidelity⟩

example : IsPureInput (pauliInput 4) := pauliInput_pure 4
example : fidelityA bhChannel (pauliInput 4) = 5/6 :=
  (bhChannel_fidelity _ (pauliInput_pure 4)).1

assert_pure_kernel CPTPMap.choi_PSD_of_CPTP
assert_pure_kernel CPTPMap.Tr_of_choi_of_CPTP
assert_pure_kernel pauliInput_pure
assert_pure_kernel score_le
assert_pure_kernel choi_pairing
assert_pure_kernel sixStateFidelity_le
assert_pure_kernel universal_cloning_fidelity_le
assert_pure_kernel bhChannel
assert_pure_kernel bhChannel_fidelity
assert_pure_kernel universal_cloning_optimal

end
end PhysProof.Quantum.UniversalCloning
