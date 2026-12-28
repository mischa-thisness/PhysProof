import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Finite Commutant Evolution — Matrices: assuming H∈A (hH) & O∈A', [O,H]=0, invariant; cex. -/

set_option linter.style.longLine false

namespace PhysProof.Foundations.Pregeometry.FiniteCommutantEvolution

open scoped Matrix

def commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

def commutant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) :=
  {O | ∀ A ∈ S, commutator O A = 0}

noncomputable def unitaryProp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  letI : IsTopologicalRing (Matrix ι ι ℂ) := Matrix.topologicalRing
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

noncomputable def heisenbergEvolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) (O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  unitaryProp H t * O * unitaryProp H (-t)

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def degBoundaryAlg : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  {M | ∃ B : Matrix (Fin 2) (Fin 2) ℂ, M = Matrix.kroneckerMap (· * ·) B 1}

def degHamiltonian : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) pauliZ 1

def degBulkOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) 1 pauliX

def noncommBoundaryOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) pauliX 1

def gs0 : Fin 2 × Fin 2 → ℂ := fun p => if p = (1, 0) then 1 else 0

def gs1 : Fin 2 × Fin 2 → ℂ := fun p => if p = (1, 1) then 1 else 0

private theorem unitaryProp_mul_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) :
    unitaryProp H t * unitaryProp H (-t) = 1 := by
  let _ : IsTopologicalRing (Matrix ι ι ℂ) := Matrix.topologicalRing
  unfold unitaryProp
  have hcomm : Commute ((Complex.I * (t : ℂ)) • H) ((Complex.I * ((-t : ℝ) : ℂ)) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm]
  have hsum : (Complex.I * (t : ℂ)) • H + (Complex.I * ((-t : ℝ) : ℂ)) • H = 0 := by
    rw [← add_smul]
    simp
  rw [hsum, NormedSpace.exp_zero]

private theorem unitaryProp_neg_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) :
    unitaryProp H (-t) * unitaryProp H t = 1 := by
  simpa using unitaryProp_mul_neg H (-t)

theorem unitaryProp_conjTranspose_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (unitaryProp H t)ᴴ = unitaryProp H (-t) := by
  let _ : IsTopologicalRing (Matrix ι ι ℂ) := Matrix.topologicalRing
  unfold unitaryProp
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp

theorem unitaryProp_unitary_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    unitaryProp H t * (unitaryProp H t)ᴴ = 1 ∧ (unitaryProp H t)ᴴ * unitaryProp H t = 1 := by
  rw [unitaryProp_conjTranspose_of_hermitian hH t]
  exact ⟨unitaryProp_mul_neg H t, unitaryProp_neg_mul H t⟩

theorem heisenbergEvolve_eq_conj_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (O : Matrix ι ι ℂ) :
    heisenbergEvolve H t O = unitaryProp H t * O * (unitaryProp H t)ᴴ := by
  rw [heisenbergEvolve, unitaryProp_conjTranspose_of_hermitian hH t]

theorem commutant_commutes_with_member {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A_bdy : Set (Matrix ι ι ℂ)} {H O : Matrix ι ι ℂ}
    (hH : H ∈ A_bdy) (hO : O ∈ commutant A_bdy) :
    commutator O H = 0 ∧ O * H = H * O := by
  have hcomm : commutator O H = 0 := hO H hH
  exact ⟨hcomm, sub_eq_zero.mp hcomm⟩

theorem commutant_commutes_with_member_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A_bdy : Set (Matrix ι ι ℂ)} {H O : Matrix ι ι ℂ}
    (hH : H ∈ A_bdy) (hO : O ∈ commutant A_bdy) (n : ℕ) :
    O * H ^ n = H ^ n * O := by
  have hcomm : Commute O H := (commutant_commutes_with_member hH hO).2
  exact (hcomm.pow_right n).eq

theorem commutant_heisenberg_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A_bdy : Set (Matrix ι ι ℂ)} {H O : Matrix ι ι ℂ}
    (hH : H ∈ A_bdy) (hO : O ∈ commutant A_bdy) (t : ℝ) :
    heisenbergEvolve H t O = O := by
  let _ : IsTopologicalRing (Matrix ι ι ℂ) := Matrix.topologicalRing
  have hcomm : Commute O H := (commutant_commutes_with_member hH hO).2
  have hcomm_t : Commute O ((Complex.I * (t : ℂ)) • H) := hcomm.smul_right _
  have hcomm_u : Commute O (unitaryProp H t) := hcomm_t.exp_right
  calc heisenbergEvolve H t O
      = (unitaryProp H t * O) * unitaryProp H (-t) := rfl
    _ = (O * unitaryProp H t) * unitaryProp H (-t) := by rw [hcomm_u.eq]
    _ = O * (unitaryProp H t * unitaryProp H (-t)) := by rw [Matrix.mul_assoc]
    _ = O * 1 := by rw [unitaryProp_mul_neg]
    _ = O := Matrix.mul_one O

theorem nondegenerate_eigenspace_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H O : Matrix ι ι ℂ} {E : ℂ} {ψ : ι → ℂ}
    (hcomm : commutator O H = 0)
    (heig : H *ᵥ ψ = E • ψ)
    (hndeg : ∀ φ : ι → ℂ, H *ᵥ φ = E • φ → ∃ c : ℂ, φ = c • ψ) :
    ∃ c : ℂ, O *ᵥ ψ = c • ψ := by
  have hOH : O * H = H * O := sub_eq_zero.mp hcomm
  have heigO : H *ᵥ (O *ᵥ ψ) = E • (O *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, ← hOH, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  exact hndeg (O *ᵥ ψ) heigO

private theorem degHamiltonian_eq_diagonal :
    degHamiltonian =
      Matrix.diagonal (fun p : Fin 2 × Fin 2 => if p.1 = 0 then (1 : ℂ) else -1) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [degHamiltonian, pauliZ, Matrix.kroneckerMap_apply]

theorem degenerate_model_commutant_invariant :
    degHamiltonian ∈ degBoundaryAlg ∧
      degBulkOp ∈ commutant degBoundaryAlg ∧
      degHamiltonian.IsHermitian ∧
      degBulkOp.IsHermitian ∧
      commutator degBulkOp degHamiltonian = 0 ∧
      ∀ t : ℝ, heisenbergEvolve degHamiltonian t degBulkOp = degBulkOp := by
  have hH : degHamiltonian ∈ degBoundaryAlg := ⟨pauliZ, rfl⟩
  have hO : degBulkOp ∈ commutant degBoundaryAlg := by
    rintro _ ⟨B, rfl⟩
    rw [commutator, sub_eq_zero]
    change Matrix.kroneckerMap (· * ·) 1 pauliX * Matrix.kroneckerMap (· * ·) B 1 =
      Matrix.kroneckerMap (· * ·) B 1 * Matrix.kroneckerMap (· * ·) 1 pauliX
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hH_herm : degHamiltonian.IsHermitian := by
    rw [Matrix.IsHermitian, degHamiltonian_eq_diagonal, Matrix.diagonal_conjTranspose]
    congr 1
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
  have hO_herm : degBulkOp.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [degBulkOp, pauliX, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  exact ⟨hH, hO, hH_herm, hO_herm, (commutant_commutes_with_member hH hO).1,
    fun t => commutant_heisenberg_invariant hH hO t⟩

theorem degenerate_ground_energy_lower_bound (φ : Fin 2 × Fin 2 → ℂ) :
    -(∑ p : Fin 2 × Fin 2, Complex.normSq (φ p)) ≤
      ∑ p : Fin 2 × Fin 2, (star (φ p) * (degHamiltonian *ᵥ φ) p).re := by
  rw [degHamiltonian_eq_diagonal, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Matrix.mulVec_diagonal]
  by_cases hi : p.1 = 0
  · simp only [hi, ↓reduceIte, one_mul, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    nlinarith
  · simp only [hi, ↓reduceIte, neg_mul, one_mul, mul_neg, Complex.neg_re,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    linarith

theorem degenerate_ground_space_not_scalar :
    degHamiltonian *ᵥ gs0 = (-1 : ℂ) • gs0 ∧
      degHamiltonian *ᵥ gs1 = (-1 : ℂ) • gs1 ∧
      gs0 ≠ gs1 ∧
      degBulkOp *ᵥ gs0 = gs1 ∧
      degBulkOp *ᵥ gs1 = gs0 ∧
      ¬ ∃ c : ℂ, degBulkOp *ᵥ gs0 = c • gs0 := by
  have hH0 : degHamiltonian *ᵥ gs0 = (-1 : ℂ) • gs0 := by
    rw [degHamiltonian_eq_diagonal]
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec_diagonal, gs0]
  have hH1 : degHamiltonian *ᵥ gs1 = (-1 : ℂ) • gs1 := by
    rw [degHamiltonian_eq_diagonal]
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec_diagonal, gs1]
  have hne : gs0 ≠ gs1 := by
    intro h
    have h0 := congrFun h (1, 0)
    simp [gs0, gs1] at h0
  have hO0 : degBulkOp *ᵥ gs0 = gs1 := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, degBulkOp, pauliX, gs0, gs1, Matrix.kroneckerMap_apply]
  have hO1 : degBulkOp *ᵥ gs1 = gs0 := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, degBulkOp, pauliX, gs0, gs1, Matrix.kroneckerMap_apply]
  refine ⟨hH0, hH1, hne, hO0, hO1, ?_⟩
  rintro ⟨c, hc⟩
  rw [hO0] at hc
  have h1 := congrFun hc (1, 1)
  simp [gs0, gs1] at h1

private theorem unitaryProp_degHamiltonian (t : ℝ) :
    unitaryProp degHamiltonian t =
      Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
        Complex.exp (if p.1 = 0 then Complex.I * (t : ℂ) else -(Complex.I * (t : ℂ)))) := by
  let _ : IsTopologicalRing (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := Matrix.topologicalRing
  unfold unitaryProp
  have hdiag : (Complex.I * (t : ℂ)) • degHamiltonian =
      Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
        if p.1 = 0 then Complex.I * (t : ℂ) else -(Complex.I * (t : ℂ))) := by
    rw [degHamiltonian_eq_diagonal]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp
  rw [hdiag, Matrix.exp_diagonal]
  congr 1
  ext p
  simp [Complex.exp_eq_exp_ℂ]

theorem dropped_commutant_breaks_invariance :
    noncommBoundaryOp ∉ commutant degBoundaryAlg ∧
      commutator noncommBoundaryOp degHamiltonian ≠ 0 ∧
      heisenbergEvolve degHamiltonian 1 noncommBoundaryOp ≠ noncommBoundaryOp := by
  have hcomm_ne : commutator noncommBoundaryOp degHamiltonian ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h (0, 0)) (1, 0)
    simp [commutator, noncommBoundaryOp, degHamiltonian, pauliX, pauliZ,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] at h01
    norm_num at h01
  have hnot : noncommBoundaryOp ∉ commutant degBoundaryAlg := by
    intro hmem
    exact hcomm_ne (hmem degHamiltonian ⟨pauliZ, rfl⟩)
  refine ⟨hnot, hcomm_ne, ?_⟩
  intro hev
  have h01 := congrFun (congrFun hev (0, 0)) (1, 0)
  rw [heisenbergEvolve, unitaryProp_degHamiltonian 1, unitaryProp_degHamiltonian (-1)] at h01
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_one, Complex.ofReal_neg,
    mul_one, mul_neg, neg_neg, ↓reduceIte, Fin.isValue, one_ne_zero] at h01
  have hO01 : noncommBoundaryOp (0, 0) (1, 0) = 1 := by
    simp [noncommBoundaryOp, pauliX, Matrix.kroneckerMap_apply]
  rw [hO01, mul_one, ← Complex.exp_add] at h01
  have hre := congrArg Complex.re h01
  have h2I : Complex.I + Complex.I = (2 : ℝ) * Complex.I := by push_cast; ring
  rw [h2I, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hcos_neg : Real.cos 2 < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])
  linarith

assert_no_sorry unitaryProp_conjTranspose_of_hermitian
assert_no_sorry unitaryProp_unitary_of_hermitian
assert_no_sorry heisenbergEvolve_eq_conj_of_hermitian
assert_no_sorry commutant_commutes_with_member
assert_no_sorry commutant_commutes_with_member_pow
assert_no_sorry commutant_heisenberg_invariant
assert_no_sorry nondegenerate_eigenspace_scalar
assert_no_sorry degenerate_model_commutant_invariant
assert_no_sorry degenerate_ground_energy_lower_bound
assert_no_sorry degenerate_ground_space_not_scalar
assert_no_sorry dropped_commutant_breaks_invariance

assert_pure_kernel unitaryProp_conjTranspose_of_hermitian
assert_pure_kernel unitaryProp_unitary_of_hermitian
assert_pure_kernel heisenbergEvolve_eq_conj_of_hermitian
assert_pure_kernel commutant_commutes_with_member
assert_pure_kernel commutant_commutes_with_member_pow
assert_pure_kernel commutant_heisenberg_invariant
assert_pure_kernel nondegenerate_eigenspace_scalar
assert_pure_kernel degenerate_model_commutant_invariant
assert_pure_kernel degenerate_ground_energy_lower_bound
assert_pure_kernel degenerate_ground_space_not_scalar
assert_pure_kernel dropped_commutant_breaks_invariance

assert_statement_coupled unitaryProp_conjTranspose_of_hermitian [unitaryProp]
assert_statement_coupled unitaryProp_unitary_of_hermitian [unitaryProp]
assert_statement_coupled heisenbergEvolve_eq_conj_of_hermitian [heisenbergEvolve, unitaryProp]
assert_statement_coupled commutant_commutes_with_member [commutant, commutator]
assert_statement_coupled commutant_commutes_with_member_pow [commutant]
assert_statement_coupled commutant_heisenberg_invariant [commutant, heisenbergEvolve]
assert_statement_coupled nondegenerate_eigenspace_scalar [commutator]
assert_statement_coupled degenerate_model_commutant_invariant
  [degHamiltonian, degBoundaryAlg, degBulkOp, commutant, commutator, heisenbergEvolve]
assert_statement_coupled degenerate_ground_energy_lower_bound [degHamiltonian]
assert_statement_coupled degenerate_ground_space_not_scalar
  [degHamiltonian, degBulkOp, gs0, gs1]
assert_statement_coupled dropped_commutant_breaks_invariance
  [noncommBoundaryOp, commutant, degBoundaryAlg, commutator, degHamiltonian, heisenbergEvolve]

end PhysProof.Foundations.Pregeometry.FiniteCommutantEvolution
