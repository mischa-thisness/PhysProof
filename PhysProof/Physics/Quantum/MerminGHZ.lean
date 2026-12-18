import PhysProof.Physics.Quantum.Pauli
import PhysProof.Physics.Quantum.TsirelsonBound
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Util.AssertNoSorry

/-! Mermin-GHZ all-versus-nothing identity — The three-qubit Mermin observables XYY, YXY, YYX, XXX built from Pauli matrices via the Kronecker product. -/

open scoped Kronecker Matrix
open scoped Matrix.Norms.L2Operator
open PhysProof.Quantum.Pauli

namespace PhysProof.Quantum.MerminGHZ

abbrev Op3 := Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ

noncomputable def XYY : Op3 := σX ⊗ₖ σY ⊗ₖ σY
noncomputable def YXY : Op3 := σY ⊗ₖ σX ⊗ₖ σY
noncomputable def YYX : Op3 := σY ⊗ₖ σY ⊗ₖ σX
noncomputable def XXX : Op3 := σX ⊗ₖ σX ⊗ₖ σX

private theorem qXYY : σX * σY * σY = σX := by rw [mul_assoc, σY_mul_σY, mul_one]
private theorem qYYX : σY * σY * σX = σX := by rw [σY_mul_σY, one_mul]
private theorem qYXY : σY * σX * σY = (-1 : ℂ) • σX := by
  rw [σY_mul_σX, smul_mul_assoc, σZ_mul_σY, smul_smul, neg_mul_neg, Complex.I_mul_I]

theorem XYY_sq : XYY * XYY = 1 := by
  unfold XYY
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [σX_mul_σX, σY_mul_σY, Matrix.one_kronecker_one]

theorem mermin_all_versus_nothing : XYY * YXY * YYX = -XXX := by
  unfold XYY YXY YYX XXX
  simp only [← Matrix.mul_kronecker_mul, qXYY, qYXY, qYYX]
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, neg_one_smul]

theorem YXY_sq : YXY * YXY = 1 := by
  unfold YXY
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [σX_mul_σX, σY_mul_σY, Matrix.one_kronecker_one]

theorem YYX_sq : YYX * YYX = 1 := by
  unfold YYX
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [σX_mul_σX, σY_mul_σY, Matrix.one_kronecker_one]

theorem XXX_sq : XXX * XXX = 1 := by
  unfold XXX
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [σX_mul_σX, Matrix.one_kronecker_one]

theorem XYY_YXY_commute : Commute XYY YXY := by
  show XYY * YXY = YXY * XYY
  unfold XYY YXY
  simp only [← Matrix.mul_kronecker_mul, σX_mul_σY, σY_mul_σX, σY_mul_σY,
             Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  ring

theorem XYY_YYX_commute : Commute XYY YYX := by
  show XYY * YYX = YYX * XYY
  unfold XYY YYX
  simp only [← Matrix.mul_kronecker_mul, σX_mul_σY, σY_mul_σX, σY_mul_σY,
             Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  ring

theorem YXY_YYX_commute : Commute YXY YYX := by
  show YXY * YYX = YYX * YXY
  unfold YXY YYX
  simp only [← Matrix.mul_kronecker_mul, σX_mul_σY, σY_mul_σX, σY_mul_σY,
             Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  ring

theorem XYY_XXX_commute : Commute XYY XXX := by
  show XYY * XXX = XXX * XYY
  unfold XYY XXX
  simp only [← Matrix.mul_kronecker_mul, σX_mul_σX, σX_mul_σY, σY_mul_σX,
             Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  ring

theorem YXY_XXX_commute : Commute YXY XXX := by
  show YXY * XXX = XXX * YXY
  unfold YXY XXX
  simp only [← Matrix.mul_kronecker_mul, σX_mul_σX, σX_mul_σY, σY_mul_σX,
             Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  ring

theorem YYX_XXX_commute : Commute YYX XXX := by
  show YYX * XXX = XXX * YYX
  unfold YYX XXX
  simp only [← Matrix.mul_kronecker_mul, σX_mul_σX, σX_mul_σY, σY_mul_σX,
             Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  ring

theorem mermin_product_eq_neg_one : XYY * YXY * YYX * XXX = -1 := by
  rw [mermin_all_versus_nothing, neg_mul, XXX_sq]

def vKron {m n R : Type*} [Mul R] (a : m → R) (b : n → R) : m × n → R :=
  fun p => a p.1 * b p.2

@[simp] theorem vKron_apply {m n R : Type*} [Mul R] (a : m → R) (b : n → R) (i : m) (j : n) :
    vKron a b (i, j) = a i * b j := rfl

theorem kron_mulVec_vKron {l m p q R : Type*} [CommSemiring R] [Fintype m] [Fintype q]
    (A : Matrix l m R) (B : Matrix p q R) (a : m → R) (b : q → R) :
    (A ⊗ₖ B) *ᵥ vKron a b = vKron (A *ᵥ a) (B *ᵥ b) := by
  ext ⟨i, k⟩
  rw [vKron_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.kronecker_apply, vKron_apply]
  ring

assert_no_sorry XYY_sq
assert_no_sorry XXX_sq
assert_no_sorry XYY_YXY_commute
assert_no_sorry YXY_YYX_commute
assert_no_sorry XYY_XXX_commute
assert_no_sorry YYX_XXX_commute

@[simp] theorem smul_vKron_left {m n : Type*} (c : ℂ) (a : m → ℂ) (b : n → ℂ) :
    vKron (c • a) b = c • vKron a b := by
  funext p; simp only [vKron, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem smul_vKron_right {m n : Type*} (c : ℂ) (a : m → ℂ) (b : n → ℂ) :
    vKron a (c • b) = c • vKron a b := by
  funext p; simp only [vKron, Pi.smul_apply, smul_eq_mul]; ring

def e0 : Fin 2 → ℂ := ![1, 0]
def e1 : Fin 2 → ℂ := ![0, 1]

theorem σX_mulVec_e0 : σX *ᵥ e0 = e1 := by
  funext i; fin_cases i <;> simp [σX, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem σX_mulVec_e1 : σX *ᵥ e1 = e0 := by
  funext i; fin_cases i <;> simp [σX, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem σY_mulVec_e0 : σY *ᵥ e0 = Complex.I • e1 := by
  funext i; fin_cases i <;> simp [σY, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem σY_mulVec_e1 : σY *ᵥ e1 = (-Complex.I) • e0 := by
  funext i; fin_cases i <;> simp [σY, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem σZ_mulVec_e0 : σZ *ᵥ e0 = e0 := by
  funext i; fin_cases i <;> simp [σZ, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem σZ_mulVec_e1 : σZ *ᵥ e1 = (-1 : ℂ) • e1 := by
  funext i; fin_cases i <;> simp [σZ, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def ghzState : ((Fin 2 × Fin 2) × Fin 2) → ℂ :=
  vKron (vKron e0 e0) e0 - vKron (vKron e1 e1) e1

noncomputable def merminOp : Op3 := XYY + YXY + YYX - XXX

theorem XYY_mulVec_ghz : XYY *ᵥ ghzState = ghzState := by
  simp only [ghzState, XYY, Matrix.mulVec_sub, kron_mulVec_vKron,
    σX_mulVec_e0, σX_mulVec_e1, σY_mulVec_e0, σY_mulVec_e1,
    smul_vKron_left, smul_vKron_right, smul_smul, neg_mul_neg, Complex.I_mul_I]
  module

theorem YXY_mulVec_ghz : YXY *ᵥ ghzState = ghzState := by
  simp only [ghzState, YXY, Matrix.mulVec_sub, kron_mulVec_vKron,
    σX_mulVec_e0, σX_mulVec_e1, σY_mulVec_e0, σY_mulVec_e1,
    smul_vKron_left, smul_vKron_right, smul_smul, neg_mul_neg, Complex.I_mul_I]
  module

theorem YYX_mulVec_ghz : YYX *ᵥ ghzState = ghzState := by
  simp only [ghzState, YYX, Matrix.mulVec_sub, kron_mulVec_vKron,
    σX_mulVec_e0, σX_mulVec_e1, σY_mulVec_e0, σY_mulVec_e1,
    smul_vKron_left, smul_vKron_right, smul_smul, neg_mul_neg, Complex.I_mul_I]
  module

theorem XXX_mulVec_ghz : XXX *ᵥ ghzState = -ghzState := by
  simp only [ghzState, XXX, Matrix.mulVec_sub, kron_mulVec_vKron,
    σX_mulVec_e0, σX_mulVec_e1]
  module

theorem mermin_ghz_value : merminOp *ᵥ ghzState = (4 : ℂ) • ghzState := by
  simp only [merminOp, Matrix.add_mulVec, Matrix.sub_mulVec,
    XYY_mulVec_ghz, YXY_mulVec_ghz, YYX_mulVec_ghz, XXX_mulVec_ghz]
  module

theorem XYY_isHermitian : XYY.IsHermitian := by
  change XYYᴴ = XYY
  unfold XYY
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      show σXᴴ = σX from σX_isHermitian, show σYᴴ = σY from σY_isHermitian]

theorem YXY_isHermitian : YXY.IsHermitian := by
  change YXYᴴ = YXY
  unfold YXY
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      show σYᴴ = σY from σY_isHermitian, show σXᴴ = σX from σX_isHermitian]

theorem YYX_isHermitian : YYX.IsHermitian := by
  change YYXᴴ = YYX
  unfold YYX
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      show σYᴴ = σY from σY_isHermitian, show σXᴴ = σX from σX_isHermitian]

theorem XXX_isHermitian : XXX.IsHermitian := by
  change XXXᴴ = XXX
  unfold XXX
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      show σXᴴ = σX from σX_isHermitian]

theorem XYY_isSelfAdjoint : IsSelfAdjoint XYY := XYY_isHermitian.isSelfAdjoint
theorem YXY_isSelfAdjoint : IsSelfAdjoint YXY := YXY_isHermitian.isSelfAdjoint
theorem YYX_isSelfAdjoint : IsSelfAdjoint YYX := YYX_isHermitian.isSelfAdjoint
theorem XXX_isSelfAdjoint : IsSelfAdjoint XXX := XXX_isHermitian.isSelfAdjoint

theorem norm_merminOp_le_four : ‖merminOp‖ ≤ 4 := by
  have hXYY : ‖XYY‖ ≤ 1 :=
    PhysProof.Tsirelson.norm_selfAdjoint_involution_le_one XYY XYY_isSelfAdjoint XYY_sq
  have hYXY : ‖YXY‖ ≤ 1 :=
    PhysProof.Tsirelson.norm_selfAdjoint_involution_le_one YXY YXY_isSelfAdjoint YXY_sq
  have hYYX : ‖YYX‖ ≤ 1 :=
    PhysProof.Tsirelson.norm_selfAdjoint_involution_le_one YYX YYX_isSelfAdjoint YYX_sq
  have hXXX : ‖XXX‖ ≤ 1 :=
    PhysProof.Tsirelson.norm_selfAdjoint_involution_le_one XXX XXX_isSelfAdjoint XXX_sq
  have htri : ‖merminOp‖ ≤ ‖XYY‖ + ‖YXY‖ + ‖YYX‖ + ‖XXX‖ := by
    unfold merminOp
    have h1 : ‖XYY + YXY + YYX - XXX‖ ≤ ‖XYY + YXY + YYX‖ + ‖XXX‖ := norm_sub_le _ _
    have h2 : ‖XYY + YXY + YYX‖ ≤ ‖XYY + YXY‖ + ‖YYX‖ := norm_add_le _ _
    have h3 : ‖XYY + YXY‖ ≤ ‖XYY‖ + ‖YXY‖ := norm_add_le _ _
    linarith
  linarith

theorem four_le_norm_merminOp : (4 : ℝ) ≤ ‖merminOp‖ := by
  have hne : ghzState ≠ 0 := by
    intro h
    have hc := congrFun h ((0, 0), 0)
    simp [ghzState, vKron, e0, e1] at hc
  have hvpos :
      0 < ‖(WithLp.toLp 2 ghzState : EuclideanSpace ℂ ((Fin 2 × Fin 2) × Fin 2))‖ := by
    rw [norm_pos_iff]
    simpa [WithLp.toLp_eq_zero] using hne
  have key := merminOp.l2_opNorm_mulVec (WithLp.toLp 2 ghzState)
  simp only [mermin_ghz_value, WithLp.toLp_smul, map_smul, norm_smul, Complex.norm_ofNat,
    PiLp.coe_symm_continuousLinearEquiv] at key
  exact le_of_mul_le_mul_right key hvpos

theorem norm_merminOp_eq_four : ‖merminOp‖ = 4 :=
  le_antisymm norm_merminOp_le_four four_le_norm_merminOp

theorem mermin_lhv_le_two
    (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx₁ : x₁ = 1 ∨ x₁ = -1) (hx₂ : x₂ = 1 ∨ x₂ = -1) (hx₃ : x₃ = 1 ∨ x₃ = -1)
    (hy₁ : y₁ = 1 ∨ y₁ = -1) (hy₂ : y₂ = 1 ∨ y₂ = -1) (hy₃ : y₃ = 1 ∨ y₃ = -1) :
    x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ - x₁ * x₂ * x₃ ≤ 2 := by
  rcases hx₁ with h | h <;> rcases hx₂ with h' | h' <;> rcases hx₃ with h'' | h'' <;>
    rcases hy₁ with k | k <;> rcases hy₂ with k' | k' <;> rcases hy₃ with k'' | k'' <;>
    subst_vars <;> norm_num

theorem mermin_lhv_neg_two_le
    (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx₁ : x₁ = 1 ∨ x₁ = -1) (hx₂ : x₂ = 1 ∨ x₂ = -1) (hx₃ : x₃ = 1 ∨ x₃ = -1)
    (hy₁ : y₁ = 1 ∨ y₁ = -1) (hy₂ : y₂ = 1 ∨ y₂ = -1) (hy₃ : y₃ = 1 ∨ y₃ = -1) :
    -2 ≤ x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ - x₁ * x₂ * x₃ := by
  rcases hx₁ with h | h <;> rcases hx₂ with h' | h' <;> rcases hx₃ with h'' | h'' <;>
    rcases hy₁ with k | k <;> rcases hy₂ with k' | k' <;> rcases hy₃ with k'' | k'' <;>
    subst_vars <;> norm_num

theorem mermin_lhv_attains_two :
    ∃ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ,
      (x₁ = 1 ∨ x₁ = -1) ∧ (x₂ = 1 ∨ x₂ = -1) ∧ (x₃ = 1 ∨ x₃ = -1) ∧
      (y₁ = 1 ∨ y₁ = -1) ∧ (y₂ = 1 ∨ y₂ = -1) ∧ (y₃ = 1 ∨ y₃ = -1) ∧
      x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ - x₁ * x₂ * x₃ = 2 :=
  ⟨1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

def singletState : (Fin 2 × Fin 2) → ℂ := vKron e0 e1 - vKron e1 e0

theorem ZZ_mulVec_singlet : (σZ ⊗ₖ σZ) *ᵥ singletState = (-1 : ℂ) • singletState := by
  simp only [singletState, Matrix.mulVec_sub, kron_mulVec_vKron,
    σZ_mulVec_e0, σZ_mulVec_e1, smul_vKron_left, smul_vKron_right, smul_smul]
  module

def bellPhiPlus : (Fin 2 × Fin 2) → ℂ := vKron e0 e0 + vKron e1 e1
def bellPsiPlus : (Fin 2 × Fin 2) → ℂ := vKron e0 e1 + vKron e1 e0
def bellPhiMinus : (Fin 2 × Fin 2) → ℂ := vKron e0 e0 - vKron e1 e1

theorem sdc_correction_I :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellPhiPlus
      = bellPhiPlus := by
  simp only [bellPhiPlus, Matrix.mulVec_add, kron_mulVec_vKron, Matrix.one_mulVec]

theorem sdc_correction_X :
    (σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellPhiPlus = bellPsiPlus := by
  simp only [bellPhiPlus, bellPsiPlus, Matrix.mulVec_add, kron_mulVec_vKron,
    σX_mulVec_e0, σX_mulVec_e1, Matrix.one_mulVec]
  module

theorem sdc_correction_Z :
    (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellPhiPlus = bellPhiMinus := by
  simp only [bellPhiPlus, bellPhiMinus, Matrix.mulVec_add, kron_mulVec_vKron,
    σZ_mulVec_e0, σZ_mulVec_e1, Matrix.one_mulVec, smul_vKron_left]
  module

theorem sdc_correction_Y :
    (σY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellPhiPlus
      = (-Complex.I) • singletState := by
  simp only [bellPhiPlus, singletState, Matrix.mulVec_add, kron_mulVec_vKron,
    σY_mulVec_e0, σY_mulVec_e1, Matrix.one_mulVec, smul_vKron_left, smul_sub]
  module

theorem bell_basis_pairwise_orthogonal :
    (star bellPhiPlus) ⬝ᵥ bellPsiPlus = 0 ∧
    (star bellPhiPlus) ⬝ᵥ bellPhiMinus = 0 ∧
    (star bellPhiPlus) ⬝ᵥ singletState = 0 ∧
    (star bellPsiPlus) ⬝ᵥ bellPhiMinus = 0 ∧
    (star bellPsiPlus) ⬝ᵥ singletState = 0 ∧
    (star bellPhiMinus) ⬝ᵥ singletState = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bellPhiPlus, bellPsiPlus, bellPhiMinus, singletState, vKron, e0, e1,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

assert_no_sorry mermin_all_versus_nothing
assert_no_sorry mermin_product_eq_neg_one
assert_no_sorry kron_mulVec_vKron
assert_no_sorry mermin_ghz_value
assert_no_sorry XYY_isHermitian
assert_no_sorry XXX_isHermitian
assert_no_sorry norm_merminOp_le_four
assert_no_sorry four_le_norm_merminOp
assert_no_sorry norm_merminOp_eq_four
assert_no_sorry mermin_lhv_le_two
assert_no_sorry mermin_lhv_neg_two_le
assert_no_sorry mermin_lhv_attains_two
assert_no_sorry ZZ_mulVec_singlet
assert_no_sorry sdc_correction_I
assert_no_sorry sdc_correction_X
assert_no_sorry sdc_correction_Z
assert_no_sorry sdc_correction_Y
assert_no_sorry bell_basis_pairwise_orthogonal

end PhysProof.Quantum.MerminGHZ
