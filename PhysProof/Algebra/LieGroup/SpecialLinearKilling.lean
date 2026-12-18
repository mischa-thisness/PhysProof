import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Data.ZMod.Basic
import PhysProof.Algebra.LieGroup.MatrixLieGroup
import PhysProof.Algebra.LieGroup.PositiveAdjointMatrixLieAlgebra
import PhysProof.Util.AssertPureKernel

/-! The Killing forms of gl(n) and sl(n) — Establishes that for a finite index type `n` and a commutative ring `R`, the Killing form of the matrix Lie algebra `gl(n, R) = Matrix n n R`. -/

noncomputable section
namespace PhysProof.SpecialLinearKilling
open Matrix LieAlgebra LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

section GeneralLinear
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

omit [DecidableEq n] in
theorem stdBasis_repr_apply (X : Matrix n n R) (i j : n) :
    (Matrix.stdBasis R n n).repr X (i, j) = X i j := by
  simp [Matrix.stdBasis]

theorem trace_mulLeft_comp_mulRight (A B : Matrix n n R) :
    LinearMap.trace R (Matrix n n R) (LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) =
      A.trace * B.trace := by
  rw [LinearMap.trace_eq_matrix_trace R (Matrix.stdBasis R n n), Matrix.trace,
    Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply, stdBasis_repr_apply,
    Matrix.stdBasis_eq_single, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, ite_and]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, mul_ite]

theorem ad_comp_ad (X Y : Matrix n n R) :
    LieAlgebra.ad R (Matrix n n R) X ∘ₗ LieAlgebra.ad R (Matrix n n R) Y =
      LinearMap.mulLeft R (X * Y) ∘ₗ LinearMap.mulRight R 1
      - LinearMap.mulLeft R X ∘ₗ LinearMap.mulRight R Y
      - LinearMap.mulLeft R Y ∘ₗ LinearMap.mulRight R X
      + LinearMap.mulLeft R 1 ∘ₗ LinearMap.mulRight R (Y * X) := by
  refine LinearMap.ext fun Z => ?_
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_sub, sub_mul,
    mul_assoc, one_mul, mul_one]
  abel

theorem killingForm_matrix_apply (X Y : Matrix n n R) :
    killingForm R (Matrix n n R) X Y =
      2 * (Fintype.card n : R) * (X * Y).trace - 2 * X.trace * Y.trace := by
  rw [killingForm_apply_apply, ad_comp_ad]
  simp only [map_add, map_sub, trace_mulLeft_comp_mulRight, Matrix.trace_one,
    Matrix.trace_mul_comm Y X]
  ring

theorem killingForm_matrix_apply_one (Y : Matrix n n R) :
    killingForm R (Matrix n n R) Y 1 = 0 := by
  rw [killingForm_matrix_apply, Matrix.mul_one, Matrix.trace_one]
  ring

theorem not_isKilling_matrix [Nonempty n] [Nontrivial R] :
    ¬ IsKilling R (Matrix n n R) := by
  intro hK
  have h1 : (1 : Matrix n n R) ∈ LieIdeal.killingCompl R (Matrix n n R) ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro Y _
    exact killingForm_matrix_apply_one Y
  rw [hK.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at h1
  exact one_ne_zero h1

end GeneralLinear

section SpecialLinearIdeal
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem mem_sl_iff {R : Type*} [CommRing R] {X : Matrix n n R} :
    X ∈ sl n R ↔ X.trace = 0 := Iff.rfl

variable (n) in
def slIdeal (R : Type*) [CommRing R] : LieIdeal R (Matrix n n R) where
  toSubmodule := (sl n R).toSubmodule
  lie_mem {X Z} _ := LinearMap.mem_ker.2 (matrix_trace_commutator_zero n _ X Z)

theorem mem_slIdeal_iff {R : Type*} [CommRing R] {X : Matrix n n R} :
    X ∈ slIdeal n R ↔ X.trace = 0 := Iff.rfl

theorem slIdeal_toLieSubalgebra (R : Type*) [CommRing R] :
    (slIdeal n R).toLieSubalgebra = sl n R := rfl

variable (n) in
def slEquivIdeal (R : Type*) [CommRing R] : sl n R ≃ₗ⁅R⁆ slIdeal n R where
  toFun X := ⟨X.1, X.2⟩
  invFun X := ⟨X.1, X.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem killingForm_sl_apply {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (X Y : sl n R) :
    killingForm R (sl n R) X Y =
      2 * (Fintype.card n : R) * ((X : Matrix n n R) * (Y : Matrix n n R)).trace := by
  rw [← killingForm_of_equiv_apply (slEquivIdeal n R) X Y, LieIdeal.killingForm_eq]
  change killingForm R (Matrix n n R) X Y = _
  have hX : (X : Matrix n n R).trace = 0 := X.2
  have hY : (Y : Matrix n n R).trace = 0 := Y.2
  rw [killingForm_matrix_apply, hX, hY]
  ring

end SpecialLinearIdeal

section Nondegenerate
variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

theorem eq_zero_of_forall_trace_mul_eq_zero (hn : (Fintype.card n : K) ≠ 0)
    {X : Matrix n n K} (hX : X.trace = 0)
    (h : ∀ Y : Matrix n n K, Y.trace = 0 → (Y * X).trace = 0) : X = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag : ∀ k, X k k = X i i := by
      intro k
      have hk := h (single i i 1 - single k k 1) (by simp [Matrix.trace_sub])
      rw [sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul,
        one_smul, one_smul, sub_eq_zero] at hk
      exact hk.symm
    have htr : X.trace = (Fintype.card n : K) * X i i := by
      simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hX] at htr
    exact (mul_eq_zero.1 htr.symm).resolve_left hn
  · have hk := h (single j i 1) (Matrix.trace_single_eq_of_ne j i 1 (Ne.symm hij))
    rwa [Matrix.trace_single_mul, one_smul] at hk

theorem sl_eq_zero_of_card_le_one {R : Type*} [CommRing R] (hn : Fintype.card n ≤ 1)
    (X : sl n R) : X = 0 := by
  have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  apply Subtype.ext
  ext i j
  obtain rfl : i = j := Subsingleton.elim i j
  have hX : (X : Matrix n n R).trace = 0 := X.2
  rw [Matrix.trace, Fintype.sum_subsingleton _ i] at hX
  exact hX

theorem isKilling_sl_of_card_le_one (hn : Fintype.card n ≤ 1) : IsKilling K (sl n K) := by
  constructor
  rw [eq_bot_iff]
  intro X _
  rw [LieSubmodule.mem_bot]
  exact sl_eq_zero_of_card_le_one hn X

theorem isKilling_sl_of_two_mul_card_ne_zero (h : (2 * Fintype.card n : K) ≠ 0) :
    IsKilling K (sl n K) := by
  have hn : (Fintype.card n : K) ≠ 0 := right_ne_zero_of_mul h
  constructor
  rw [eq_bot_iff]
  intro X hX
  rw [LieIdeal.mem_killingCompl] at hX
  rw [LieSubmodule.mem_bot]
  apply Subtype.ext
  refine eq_zero_of_forall_trace_mul_eq_zero hn X.2 fun Y hY => ?_
  have hk := hX ⟨Y, hY⟩ (LieSubmodule.mem_top _)
  rw [killingForm_sl_apply] at hk
  exact (mul_eq_zero.1 hk).resolve_left h

theorem isKilling_sl_iff :
    IsKilling K (sl n K) ↔ Fintype.card n ≤ 1 ∨ (2 * Fintype.card n : K) ≠ 0 := by
  constructor
  · intro hK
    by_contra hcon
    push Not at hcon
    obtain ⟨hcard, h0⟩ := hcon
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hcard
    let E : sl n K := single i j hij 1
    have hE : E ∈ LieIdeal.killingCompl K (sl n K) ⊤ := by
      rw [LieIdeal.mem_killingCompl]
      intro Y _
      rw [killingForm_sl_apply, h0, zero_mul]
    rw [hK.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at hE
    have h1 := congrArg (fun A : sl n K => (A : Matrix n n K) i j) hE
    simp [E] at h1
  · rintro (h | h)
    · exact isKilling_sl_of_card_le_one h
    · exact isKilling_sl_of_two_mul_card_ne_zero h

instance instIsKillingSl [CharZero K] : IsKilling K (sl n K) := by
  by_cases h : Fintype.card n ≤ 1
  · exact isKilling_sl_of_card_le_one h
  · apply isKilling_sl_of_two_mul_card_ne_zero
    exact_mod_cast (by omega : 2 * Fintype.card n ≠ 0)

theorem isSemisimple_sl [CharZero K] : IsSemisimple K (sl n K) := inferInstance

theorem killingForm_sl_nondegenerate [CharZero K] : (killingForm K (sl n K)).Nondegenerate :=
  IsKilling.killingForm_nondegenerate K (sl n K)

end Nondegenerate

theorem not_isKilling_sl_two_zmod_two : ¬ IsKilling (ZMod 2) (sl (Fin 2) (ZMod 2)) := by
  rw [isKilling_sl_iff, Fintype.card_fin]
  decide

theorem not_isKilling_sl_three_zmod_three : ¬ IsKilling (ZMod 3) (sl (Fin 3) (ZMod 3)) := by
  rw [isKilling_sl_iff, Fintype.card_fin]
  decide

theorem isKilling_sl_two_zmod_three : IsKilling (ZMod 3) (sl (Fin 2) (ZMod 3)) := by
  rw [isKilling_sl_iff, Fintype.card_fin]
  decide

theorem trace_orthogonal_counterexample_zmod_two :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 0 ∧
      ∀ Y : Matrix (Fin 2) (Fin 2) (ZMod 2), Y.trace = 0 → (Y * 1).trace = 0 := by
  refine ⟨?_, one_ne_zero, fun Y hY => by rwa [Matrix.mul_one]⟩
  rw [Matrix.trace_one, Fintype.card_fin]
  decide

section TwoByTwo

def matH : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
def matE : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
def matF : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

theorem matH_eq_diagonal : matH = Matrix.diagonal ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem matH_mem : matH ∈ sl (Fin 2) ℚ := by
  rw [mem_sl_iff]; simp [matH, Matrix.trace, Fin.sum_univ_two]
theorem matE_mem : matE ∈ sl (Fin 2) ℚ := by
  rw [mem_sl_iff]; simp [matE, Matrix.trace, Fin.sum_univ_two]
theorem matF_mem : matF ∈ sl (Fin 2) ℚ := by
  rw [mem_sl_iff]; simp [matF, Matrix.trace, Fin.sum_univ_two]

theorem killingForm_sl_two_values :
    killingForm ℚ (sl (Fin 2) ℚ) ⟨matH, matH_mem⟩ ⟨matH, matH_mem⟩ = 8 ∧
      killingForm ℚ (sl (Fin 2) ℚ) ⟨matE, matE_mem⟩ ⟨matF, matF_mem⟩ = 4 ∧
      killingForm ℚ (sl (Fin 2) ℚ) ⟨matE, matE_mem⟩ ⟨matE, matE_mem⟩ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [killingForm_sl_apply]
      norm_num [matH, matE, matF, Matrix.trace, Fin.sum_univ_two]

theorem killingForm_gl_two_H_H_direct :
    killingForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) matH matH = 8 := by
  rw [matH_eq_diagonal, killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℚ (Matrix.stdBasis ℚ (Fin 2) (Fin 2)), Matrix.trace,
    Fintype.sum_prod_type]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, stdBasis_repr_apply,
    Matrix.stdBasis_eq_single, LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply_same,
    Fin.sum_univ_two]
  norm_num

theorem killingForm_matrix_apply_matH :
    2 * (Fintype.card (Fin 2) : ℚ) * (matH * matH).trace - 2 * matH.trace * matH.trace = 8 := by
  norm_num [matH, Matrix.trace, Fin.sum_univ_two]

theorem slTwo_isKilling :
    IsKilling ℝ PhysProof.PositiveAdjointMatrixLieAlgebra.slTwo ∧
      IsSemisimple ℝ PhysProof.PositiveAdjointMatrixLieAlgebra.slTwo :=
  ⟨inferInstance, inferInstance⟩

end TwoByTwo

section SpecialUnitaryTie

theorem su_killingForm_eq_killingForm_sl (N : ℕ)
    (X Y : PhysProof.SpecialUnitaryGroup.LieAlg N) :
    ((PhysProof.SpecialUnitaryGroup.killingForm N X Y : ℝ) : ℂ) =
      killingForm ℂ (sl (Fin N) ℂ) ⟨X.val, X.2.2⟩ ⟨Y.val, Y.2.2⟩ := by
  rw [killingForm_sl_apply]
  have hreal : (starRingEnd ℂ) (X.val * Y.val).trace = (X.val * Y.val).trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      X.2.1, Y.2.1, neg_mul_neg, Matrix.trace_mul_comm]
  have him : (X.val * Y.val).trace.im = 0 := Complex.conj_eq_iff_im.mp hreal
  unfold PhysProof.SpecialUnitaryGroup.killingForm
  apply Complex.ext <;> simp [Fintype.card_fin, him]

end SpecialUnitaryTie

example : IsKilling ℚ (sl (Fin 3) ℚ) := inferInstance
example : IsSemisimple ℂ (sl (Fin 4) ℂ) := inferInstance
example (X Y : sl (Fin 3) ℂ) :
    killingForm ℂ (sl (Fin 3) ℂ) X Y = 6 * ((X : Matrix (Fin 3) (Fin 3) ℂ) * Y).trace := by
  rw [killingForm_sl_apply, Fintype.card_fin]; norm_num
example : ¬ IsKilling ℚ (Matrix (Fin 3) (Fin 3) ℚ) := not_isKilling_matrix

assert_pure_kernel stdBasis_repr_apply
assert_pure_kernel trace_mulLeft_comp_mulRight
assert_pure_kernel ad_comp_ad
assert_pure_kernel killingForm_matrix_apply
assert_pure_kernel killingForm_matrix_apply_one
assert_pure_kernel not_isKilling_matrix
assert_pure_kernel mem_sl_iff
assert_pure_kernel slIdeal
assert_pure_kernel mem_slIdeal_iff
assert_pure_kernel slIdeal_toLieSubalgebra
assert_pure_kernel slEquivIdeal
assert_pure_kernel killingForm_sl_apply
assert_pure_kernel eq_zero_of_forall_trace_mul_eq_zero
assert_pure_kernel sl_eq_zero_of_card_le_one
assert_pure_kernel isKilling_sl_of_card_le_one
assert_pure_kernel isKilling_sl_of_two_mul_card_ne_zero
assert_pure_kernel isKilling_sl_iff
assert_pure_kernel instIsKillingSl
assert_pure_kernel isSemisimple_sl
assert_pure_kernel killingForm_sl_nondegenerate
assert_pure_kernel not_isKilling_sl_two_zmod_two
assert_pure_kernel not_isKilling_sl_three_zmod_three
assert_pure_kernel isKilling_sl_two_zmod_three
assert_pure_kernel trace_orthogonal_counterexample_zmod_two
assert_pure_kernel matH
assert_pure_kernel matE
assert_pure_kernel matF
assert_pure_kernel matH_eq_diagonal
assert_pure_kernel matH_mem
assert_pure_kernel matE_mem
assert_pure_kernel matF_mem
assert_pure_kernel killingForm_sl_two_values
assert_pure_kernel killingForm_gl_two_H_H_direct
assert_pure_kernel killingForm_matrix_apply_matH
assert_pure_kernel slTwo_isKilling
assert_pure_kernel su_killingForm_eq_killingForm_sl

end PhysProof.SpecialLinearKilling
