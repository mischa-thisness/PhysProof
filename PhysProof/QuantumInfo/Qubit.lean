import PhysProof.QuantumInfo.Ket

/-! Single- and Two-Qubit Unitary Gates — Pauli X/Z, Hadamard H, Phase S, controlled gates, CNOT. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix

namespace Qubit

def X : 𝐔[Fin 2] :=
  ⟨!![0, 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]⟩

def Z : 𝐔[Fin 2] :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]⟩

def H : 𝐔[Fin 2] :=
  ⟨!![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹], by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]
    · rw [hs]; norm_num
    · rw [hs]; norm_num⟩

def S : 𝐔[Fin 2] :=
  ⟨!![1, 0; 0, Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        Complex.I_mul_I]⟩

def controllize {d : Type*} [Fintype d] [DecidableEq d] (U : 𝐔[d]) : 𝐔[Fin 2 × d] :=
  ⟨Matrix.of fun p q =>
      if p.1 = 0 ∧ q.1 = 0 then (if p.2 = q.2 then 1 else 0)
      else if p.1 = 1 ∧ q.1 = 1 then U.val p.2 q.2
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b
    · simp [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
        Fintype.sum_prod_type, eq_comm]
    · simp [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
        Fintype.sum_prod_type, eq_comm]
    · simp [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
        Fintype.sum_prod_type, eq_comm]
    · have hij := congrFun₂ hU i j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] using hij⟩

def CNOT : 𝐔[Fin 2 × Fin 2] := controllize X

theorem H_mul_X_eq_Z_mul_H : H * X = Z * H := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, X, Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem H_mul_Z_eq_X_mul_H : H * Z = X * H := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, X, Z, Matrix.mul_apply, Fin.sum_univ_two]

end Qubit
