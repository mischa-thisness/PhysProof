import PhysProof.Physics.Quantum.Pauli
import PhysProof.Physics.Quantum.TsirelsonBound
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Util.AssertNoSorry

/-! The concrete two-qubit CHSH operator from Pauli matrices — The four canonical Bell observables `A₀ = σZ⊗I`, `A₁ = σX⊗I`, `B₀ = I⊗σZ`. -/

open scoped Kronecker
open scoped Matrix
open scoped Matrix.Norms.L2Operator
open PhysProof.Quantum.Pauli

namespace PhysProof.Quantum.PauliCHSH

abbrev Op2 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

noncomputable def A0 : Op2 := σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
noncomputable def A1 : Op2 := σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
noncomputable def B0 : Op2 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σZ
noncomputable def B1 : Op2 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σX

theorem A0_sq : A0 * A0 = 1 := by
  unfold A0
  rw [← Matrix.mul_kronecker_mul, σZ_mul_σZ, mul_one, Matrix.one_kronecker_one]

theorem A1_sq : A1 * A1 = 1 := by
  unfold A1
  rw [← Matrix.mul_kronecker_mul, σX_mul_σX, mul_one, Matrix.one_kronecker_one]

theorem B0_sq : B0 * B0 = 1 := by
  unfold B0
  rw [← Matrix.mul_kronecker_mul, σZ_mul_σZ, mul_one, Matrix.one_kronecker_one]

theorem B1_sq : B1 * B1 = 1 := by
  unfold B1
  rw [← Matrix.mul_kronecker_mul, σX_mul_σX, mul_one, Matrix.one_kronecker_one]

theorem A0_B0_commute : Commute A0 B0 := by
  show A0 * B0 = B0 * A0
  unfold A0 B0
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one, one_mul]

theorem A0_B1_commute : Commute A0 B1 := by
  show A0 * B1 = B1 * A0
  unfold A0 B1
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one, one_mul]

theorem A1_B0_commute : Commute A1 B0 := by
  show A1 * B0 = B0 * A1
  unfold A1 B0
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one, one_mul]

theorem A1_B1_commute : Commute A1 B1 := by
  show A1 * B1 = B1 * A1
  unfold A1 B1
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one, one_mul]

theorem pauli_chsh_sq :
    (A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1)
        * (A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1)
      = 4 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) :=
  PhysProof.Tsirelson.chsh_operator_sq A0 A1 B0 B1
    A0_sq A1_sq B0_sq B1_sq
    A0_B0_commute A0_B1_commute A1_B0_commute A1_B1_commute

private theorem sub_kronecker {l m n p : Type*}
    (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.sub_apply, sub_mul]

private theorem kronecker_sub {l m n p : Type*}
    (C : Matrix l m ℂ) (A B : Matrix n p ℂ) :
    C ⊗ₖ (A - B) = C ⊗ₖ A - C ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.sub_apply, mul_sub]

theorem A0A1_commutator :
    A0 * A1 - A1 * A0 = (2 * Complex.I) • (σY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold A0 A1
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one]
  rw [← sub_kronecker, σZ_σX_commutator, Matrix.smul_kronecker]

theorem B0B1_commutator :
    B0 * B1 - B1 * B0 = (2 * Complex.I) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σY) := by
  unfold B0 B1
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one]
  rw [← kronecker_sub, σZ_σX_commutator, Matrix.kronecker_smul]

theorem chsh_obstruction :
    (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) = (-4 : ℂ) • (σY ⊗ₖ σY) := by
  rw [A0A1_commutator, B0B1_commutator, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  rw [show (2 * Complex.I) * (2 * Complex.I) = (-4 : ℂ) by
    rw [show (2 * Complex.I) * (2 * Complex.I) = 4 * Complex.I ^ 2 by ring, Complex.I_sq]; ring]

theorem pauli_chsh_sq_explicit :
    (A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1)
        * (A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1)
      = 4 + (4 : ℂ) • (σY ⊗ₖ σY) := by
  rw [pauli_chsh_sq, chsh_obstruction, neg_smul, sub_neg_eq_add]

theorem A0_isHermitian : A0.IsHermitian := by
  show A0ᴴ = A0
  unfold A0
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      show σZᴴ = σZ from σZ_isHermitian]

theorem A1_isHermitian : A1.IsHermitian := by
  show A1ᴴ = A1
  unfold A1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      show σXᴴ = σX from σX_isHermitian]

theorem B0_isHermitian : B0.IsHermitian := by
  show B0ᴴ = B0
  unfold B0
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      show σZᴴ = σZ from σZ_isHermitian]

theorem B1_isHermitian : B1.IsHermitian := by
  show B1ᴴ = B1
  unfold B1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      show σXᴴ = σX from σX_isHermitian]

theorem A0_isSelfAdjoint : IsSelfAdjoint A0 := A0_isHermitian.isSelfAdjoint
theorem A1_isSelfAdjoint : IsSelfAdjoint A1 := A1_isHermitian.isSelfAdjoint
theorem B0_isSelfAdjoint : IsSelfAdjoint B0 := B0_isHermitian.isSelfAdjoint
theorem B1_isSelfAdjoint : IsSelfAdjoint B1 := B1_isHermitian.isSelfAdjoint

noncomputable def chshOp : Op2 := A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1

theorem chsh_pauli_ceiling : ‖chshOp‖ ≤ 2 * Real.sqrt 2 :=
  PhysProof.Tsirelson.chsh_tsirelson_ceiling A0 A1 B0 B1
    A0_isSelfAdjoint A1_isSelfAdjoint B0_isSelfAdjoint B1_isSelfAdjoint
    A0_sq A1_sq B0_sq B1_sq
    A0_B0_commute A0_B1_commute A1_B0_commute A1_B1_commute

def chshMaxVec : (Fin 2 × Fin 2) → ℂ := fun p => if p.1 = p.2 then 0 else 1

theorem chshMaxVec_ne_zero : chshMaxVec ≠ 0 := fun h => by
  have := congrFun h (0, 1); simp [chshMaxVec] at this

theorem σYσY_mulVec_chshMaxVec : (σY ⊗ₖ σY) *ᵥ chshMaxVec = chshMaxVec := by
  funext p
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;>
    simp [chshMaxVec, σY, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem chshSq_mulVec_chshMaxVec :
    (chshOp * chshOp) *ᵥ chshMaxVec = (8 : ℂ) • chshMaxVec := by
  have hsq : chshOp * chshOp = (4 : Op2) + (4 : ℂ) • (σY ⊗ₖ σY) := by
    unfold chshOp; exact pauli_chsh_sq_explicit
  have h4 : (4 : Op2) = (4 : ℂ) • (1 : Op2) := by
    rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
  rw [hsq, Matrix.add_mulVec, h4, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, σYσY_mulVec_chshMaxVec, ← add_smul]
  norm_num

theorem chsh_pauli_saturation : 2 * Real.sqrt 2 ≤ ‖chshOp‖ := by
  have hvpos :
      0 < ‖(WithLp.toLp 2 chshMaxVec : EuclideanSpace ℂ (Fin 2 × Fin 2))‖ := by
    rw [norm_pos_iff]
    simpa [WithLp.toLp_eq_zero] using chshMaxVec_ne_zero
  have key := (chshOp * chshOp).l2_opNorm_mulVec (WithLp.toLp 2 chshMaxVec)
  simp only [chshSq_mulVec_chshMaxVec, WithLp.toLp_smul, map_smul, norm_smul, Complex.norm_ofNat,
    PiLp.coe_symm_continuousLinearEquiv] at key
  have h8 : (8 : ℝ) ≤ ‖chshOp * chshOp‖ := le_of_mul_le_mul_right key hvpos
  have hsub : ‖chshOp * chshOp‖ ≤ ‖chshOp‖ * ‖chshOp‖ := Matrix.l2_opNorm_mul chshOp chshOp
  have hnn : (0 : ℝ) ≤ ‖chshOp‖ := norm_nonneg _
  have h8sq : (8 : ℝ) ≤ ‖chshOp‖ ^ 2 := by nlinarith [le_trans h8 hsub]
  have hge : Real.sqrt 8 ≤ ‖chshOp‖ := by
    have := Real.sqrt_le_sqrt h8sq
    rwa [Real.sqrt_sq hnn] at this
  have h8eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rwa [h8eq] at hge

theorem chsh_pauli_norm : ‖chshOp‖ = 2 * Real.sqrt 2 :=
  le_antisymm chsh_pauli_ceiling chsh_pauli_saturation

assert_no_sorry A0_sq
assert_no_sorry A1_B1_commute
assert_no_sorry pauli_chsh_sq
assert_no_sorry A0A1_commutator
assert_no_sorry chsh_obstruction
assert_no_sorry pauli_chsh_sq_explicit
assert_no_sorry A0_isSelfAdjoint
assert_no_sorry B1_isSelfAdjoint
assert_no_sorry chsh_pauli_ceiling
assert_no_sorry σYσY_mulVec_chshMaxVec
assert_no_sorry chshSq_mulVec_chshMaxVec
assert_no_sorry chsh_pauli_saturation
assert_no_sorry chsh_pauli_norm

end PhysProof.Quantum.PauliCHSH
