import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Type I_d Trivial Center — M_d(ℂ) center is ℂ·1; no nonzero disjoint central projections. -/

namespace PhysProof.Foundations.QuantumDarwinism.TypeIDTrivialCenter

open scoped Matrix

def IsCentral {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ X : Matrix (Fin d) (Fin d) ℂ, M * X = X * M

def IsProjection {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  P * P = P ∧ Pᴴ = P

def DiagonalSubalgebra (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {M | ∀ i j : Fin d, i ≠ j → M i j = 0}

def IsCentralIn {d : ℕ} (A : Set (Matrix (Fin d) (Fin d) ℂ))
    (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  M ∈ A ∧ ∀ X ∈ A, M * X = X * M

def projE0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

def projE1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

private def matUnit {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if a = i ∧ b = j then 1 else 0

private theorem mul_matUnit_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i j a b : Fin d) :
    (M * matUnit i j) a b = if b = j then M a i else 0 := by
  rw [Matrix.mul_apply]
  by_cases hbj : b = j
  · subst hbj
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [matUnit]
    · intro k _ hki
      simp [matUnit, hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hbj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    simp [matUnit, hbj]

private theorem matUnit_mul_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i j a b : Fin d) :
    (matUnit i j * M) a b = if a = i then M j b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [matUnit]
    · intro k _ hkj
      simp [matUnit, hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · simp only [hai, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    simp [matUnit, hai]

private theorem central_offdiag_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hC : IsCentral M) {i j : Fin d} (hij : i ≠ j) : M i j = 0 := by
  have h := congrFun (congrFun (hC (matUnit j j)) i) j
  rw [mul_matUnit_apply, matUnit_mul_apply] at h
  simpa [hij] using h

private theorem central_diag_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hC : IsCentral M) (i j : Fin d) : M i i = M j j := by
  have h := congrFun (congrFun (hC (matUnit i j)) i) j
  rw [mul_matUnit_apply, matUnit_mul_apply] at h
  simpa using h

theorem typeI_trivial_center {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    IsCentral M ↔ ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  constructor
  · intro hC
    cases d with
    | zero =>
      refine ⟨0, ?_⟩
      ext i
      exact Fin.elim0 i
    | succ k =>
      refine ⟨M 0 0, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [central_diag_eq hC i 0]
      · simp [hij, central_offdiag_zero hC hij]
  · rintro ⟨c, rfl⟩ X
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem typeI_center_scalar_unique {d : ℕ} (hd : 0 < d) {c₁ c₂ : ℂ}
    (h : c₁ • (1 : Matrix (Fin d) (Fin d) ℂ) = c₂ • 1) : c₁ = c₂ := by
  have h0 := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
  simpa [Matrix.one_apply] using h0

theorem typeI_central_idempotent_eq_zero_or_one {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hC : IsCentral P) (hP : P * P = P) : P = 0 ∨ P = 1 := by
  obtain ⟨c, rfl⟩ := (typeI_trivial_center P).mp hC
  by_cases hd : d = 0
  · subst hd
    left
    ext i
    exact Fin.elim0 i
  · have hpos : 0 < d := Nat.pos_of_ne_zero hd
    have hsq : (c * c) • (1 : Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
      simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] using hP
    have hc : c * c = c := typeI_center_scalar_unique hpos hsq
    have hfac : c * (c - 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hfac with rfl | h1
    · left
      simp
    · right
      rw [sub_eq_zero.mp h1, one_smul]

theorem typeI_central_idempotent_is_projection {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hC : IsCentral P) (hP : P * P = P) : (P = 0 ∨ P = 1) ∧ IsProjection P := by
  have h01 := typeI_central_idempotent_eq_zero_or_one hC hP
  refine ⟨h01, hP, ?_⟩
  rcases h01 with rfl | rfl
  · simp
  · simp

theorem typeI_no_disjoint_central_idempotents {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hCP : IsCentral P) (hP : P * P = P) (hPQ : P * Q = 0) : P = 0 ∨ Q = 0 := by
  rcases typeI_central_idempotent_eq_zero_or_one hCP hP with rfl | rfl
  · exact Or.inl rfl
  · right
    simpa using hPQ

theorem typeI_central_projections_dichotomy {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hCP : IsCentral P) (hCQ : IsCentral Q)
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : P * Q = 0) :
    (P = 0 ∧ (Q = 0 ∨ Q = 1)) ∨ (P = 1 ∧ Q = 0) := by
  rcases typeI_central_idempotent_eq_zero_or_one hCP hP with rfl | rfl
  · exact Or.inl ⟨rfl, typeI_central_idempotent_eq_zero_or_one hCQ hQ⟩
  · exact Or.inr ⟨rfl, by simpa using hPQ⟩

theorem typeI_fin2_central_scalar_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℂ) • 1
    IsCentral M ∧ M ≠ 0 ∧ M ≠ 1 ∧ M * M ≠ M := by
  refine ⟨(typeI_trivial_center _).mpr ⟨3, rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h0

private def swapFin2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem noncentral_disjoint_projections_exist :
    IsProjection projE0 ∧ IsProjection projE1 ∧ projE0 * projE1 = 0 ∧
      projE0 ≠ 0 ∧ projE1 ≠ 0 ∧ ¬ IsCentral projE0 ∧ ¬ IsCentral projE1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projE0, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projE0, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projE1, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projE1, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projE0, projE1, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [projE0] at h0
  · intro h
    have h1 := congrFun (congrFun h 1) 1
    simp [projE1] at h1
  · intro hC
    have h01 := congrFun (congrFun (hC swapFin2) 0) 1
    simp [projE0, swapFin2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro hC
    have h01 := congrFun (congrFun (hC swapFin2) 0) 1
    simp [projE1, swapFin2, Matrix.mul_apply, Fin.sum_univ_two] at h01

private theorem diagonal_mul_comm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ DiagonalSubalgebra d) (hB : B ∈ DiagonalSubalgebra d) : A * B = B * A := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · ring
    · intro k _ hki
      rw [hB i k hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
    · intro k _ hki
      rw [hA i k hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · trans (0 : ℂ)
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i = k
      · subst hik
        rw [hB i j hij, mul_zero]
      · rw [hA i k hik, zero_mul]
    · symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i = k
      · subst hik
        rw [hA i j hij, mul_zero]
      · rw [hB i k hik, zero_mul]

theorem diagonal_subalgebra_has_disjoint_central_projections :
    IsCentralIn (DiagonalSubalgebra 2) projE0 ∧
      IsCentralIn (DiagonalSubalgebra 2) projE1 ∧
      IsProjection projE0 ∧ IsProjection projE1 ∧
      projE0 * projE1 = 0 ∧ projE0 ≠ 0 ∧ projE1 ≠ 0 := by
  have hE0 : projE0 ∈ DiagonalSubalgebra 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [projE0]
  have hE1 : projE1 ∈ DiagonalSubalgebra 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [projE1]
  have hnc := noncentral_disjoint_projections_exist
  refine ⟨⟨hE0, fun X hX => diagonal_mul_comm hE0 hX⟩,
    ⟨hE1, fun X hX => diagonal_mul_comm hE1 hX⟩,
    hnc.1, hnc.2.1, hnc.2.2.1, hnc.2.2.2.1, hnc.2.2.2.2.1⟩

assert_no_sorry typeI_trivial_center
assert_no_sorry typeI_center_scalar_unique
assert_no_sorry typeI_central_idempotent_eq_zero_or_one
assert_no_sorry typeI_central_idempotent_is_projection
assert_no_sorry typeI_no_disjoint_central_idempotents
assert_no_sorry typeI_central_projections_dichotomy
assert_no_sorry typeI_fin2_central_scalar_witness
assert_no_sorry noncentral_disjoint_projections_exist
assert_no_sorry diagonal_subalgebra_has_disjoint_central_projections

assert_pure_kernel typeI_trivial_center
assert_pure_kernel typeI_center_scalar_unique
assert_pure_kernel typeI_central_idempotent_eq_zero_or_one
assert_pure_kernel typeI_central_idempotent_is_projection
assert_pure_kernel typeI_no_disjoint_central_idempotents
assert_pure_kernel typeI_central_projections_dichotomy
assert_pure_kernel typeI_fin2_central_scalar_witness
assert_pure_kernel noncentral_disjoint_projections_exist
assert_pure_kernel diagonal_subalgebra_has_disjoint_central_projections

assert_statement_coupled typeI_trivial_center [IsCentral]
assert_statement_coupled typeI_center_scalar_unique []
assert_statement_coupled typeI_central_idempotent_eq_zero_or_one [IsCentral]
assert_statement_coupled typeI_central_idempotent_is_projection [IsCentral, IsProjection]
assert_statement_coupled typeI_no_disjoint_central_idempotents [IsCentral]
assert_statement_coupled typeI_central_projections_dichotomy [IsCentral]
assert_statement_coupled typeI_fin2_central_scalar_witness [IsCentral]
assert_statement_coupled noncentral_disjoint_projections_exist
  [IsProjection, IsCentral, projE0, projE1]
assert_statement_coupled diagonal_subalgebra_has_disjoint_central_projections
  [IsCentralIn, DiagonalSubalgebra, IsProjection, projE0, projE1]

end PhysProof.Foundations.QuantumDarwinism.TypeIDTrivialCenter
