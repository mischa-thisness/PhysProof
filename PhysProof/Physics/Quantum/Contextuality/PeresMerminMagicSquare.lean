import PhysProof.Physics.Quantum.Pauli
import PhysProof.Util.AssertPureKernel
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Util.AssertNoSorry

/-! Peres-Mermin Magic Square — State-independent 2-qubit contextuality vs NCHV impossibility. -/

set_option linter.style.longLine false

open scoped Kronecker Matrix
open PhysProof.Quantum.Pauli

namespace PhysProof.Quantum.Contextuality.PeresMermin

abbrev Op2 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

private abbrev I2 : Matrix (Fin 2) (Fin 2) ℂ := 1

private theorem σX_mul_σZ : σX * σZ = (-Complex.I) • σY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ]

noncomputable def pmOp (r c : Fin 3) : Op2 :=
  match r.val, c.val with
  | 0, 0 => σX ⊗ₖ I2
  | 0, 1 => I2 ⊗ₖ σX
  | 0, _ => σX ⊗ₖ σX
  | 1, 0 => I2 ⊗ₖ σZ
  | 1, 1 => σZ ⊗ₖ I2
  | 1, _ => σZ ⊗ₖ σZ
  | _, 0 => σX ⊗ₖ σZ
  | _, 1 => σZ ⊗ₖ σX
  | _, _ => σY ⊗ₖ σY

theorem pmOp_isHermitian (r c : Fin 3) : (pmOp r c).IsHermitian := by
  fin_cases r <;> fin_cases c <;>
    change (pmOp _ _)ᴴ = pmOp _ _ <;>
    dsimp only [pmOp] <;>
    simp only [I2, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      show σXᴴ = σX from σX_isHermitian,
      show σYᴴ = σY from σY_isHermitian,
      show σZᴴ = σZ from σZ_isHermitian]

theorem pmOp_sq (r c : Fin 3) : pmOp r c * pmOp r c = 1 := by
  fin_cases r <;> fin_cases c <;>
    dsimp only [pmOp] <;>
    simp only [I2, ← Matrix.mul_kronecker_mul, σX_mul_σX, σY_mul_σY, σZ_mul_σZ, mul_one,
      Matrix.one_kronecker_one]

theorem pmOp_row_commute (r c₁ c₂ : Fin 3) : Commute (pmOp r c₁) (pmOp r c₂) := by
  change pmOp r c₁ * pmOp r c₂ = pmOp r c₂ * pmOp r c₁
  fin_cases r <;> fin_cases c₁ <;> fin_cases c₂ <;>
    dsimp only [pmOp] <;>
    simp only [I2, ← Matrix.mul_kronecker_mul, σX_mul_σX, σZ_mul_σZ,
      σX_mul_σY, σY_mul_σX, σY_mul_σZ, σZ_mul_σY, σZ_mul_σX, σX_mul_σZ,
      mul_one, one_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  all_goals congr 1; ring

theorem pmOp_col_commute (c r₁ r₂ : Fin 3) : Commute (pmOp r₁ c) (pmOp r₂ c) := by
  change pmOp r₁ c * pmOp r₂ c = pmOp r₂ c * pmOp r₁ c
  fin_cases c <;> fin_cases r₁ <;> fin_cases r₂ <;>
    dsimp only [pmOp] <;>
    simp only [I2, ← Matrix.mul_kronecker_mul, σX_mul_σX, σZ_mul_σZ,
      σX_mul_σY, σY_mul_σX, σY_mul_σZ, σZ_mul_σY, σZ_mul_σX, σX_mul_σZ,
      mul_one, one_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  all_goals congr 1; ring

theorem pmOp_row_prod (r : Fin 3) : pmOp r 0 * pmOp r 1 * pmOp r 2 = 1 := by
  fin_cases r
  · simp only [pmOp, Fin.val_zero, Fin.val_one, Fin.val_two, I2,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul, σX_mul_σX, Matrix.one_kronecker_one]
  · simp only [pmOp, Fin.val_zero, Fin.val_one, Fin.val_two, I2,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul, σZ_mul_σZ, Matrix.one_kronecker_one]
  · simp only [pmOp, Fin.val_zero, Fin.val_one, Fin.val_two,
      ← Matrix.mul_kronecker_mul, σX_mul_σZ, σZ_mul_σX,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_mul_assoc,
      σY_mul_σY, Matrix.one_kronecker_one]
    have hcoeff : Complex.I * (-Complex.I) = (1 : ℂ) := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hcoeff, one_smul]

theorem pmOp_col0_prod : pmOp 0 0 * pmOp 1 0 * pmOp 2 0 = 1 := by
  simp only [pmOp, Fin.val_zero, Fin.val_one, Fin.val_two, I2,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul, σX_mul_σX, σZ_mul_σZ,
    Matrix.one_kronecker_one]

theorem pmOp_col1_prod : pmOp 0 1 * pmOp 1 1 * pmOp 2 1 = 1 := by
  simp only [pmOp, Fin.val_zero, Fin.val_one, Fin.val_two, I2,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul, σX_mul_σX, σZ_mul_σZ,
    Matrix.one_kronecker_one]

theorem pmOp_col2_prod : pmOp 0 2 * pmOp 1 2 * pmOp 2 2 = -1 := by
  simp only [pmOp, Fin.val_zero, Fin.val_one, Fin.val_two,
    ← Matrix.mul_kronecker_mul, σX_mul_σZ,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_mul_assoc,
    σY_mul_σY, Matrix.one_kronecker_one]
  have hcoeff : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  rw [hcoeff, neg_one_smul]

theorem pmOp_cross_anticommute : pmOp 0 0 * pmOp 1 1 + pmOp 1 1 * pmOp 0 0 = 0 := by
  simp only [pmOp, Fin.val_zero, Fin.val_one, I2, ← Matrix.mul_kronecker_mul, mul_one,
    σX_mul_σZ, σZ_mul_σX, Matrix.smul_kronecker]
  rw [neg_smul, neg_add_cancel]

theorem pmOp_cross_not_commute : ¬ Commute (pmOp 0 0) (pmOp 1 1) := by
  intro hcomm
  have h1 : pmOp 0 0 * pmOp 1 1 = (-Complex.I) • (σY ⊗ₖ I2) := by
    simp only [pmOp, Fin.val_zero, Fin.val_one, I2, ← Matrix.mul_kronecker_mul, mul_one,
      σX_mul_σZ, Matrix.smul_kronecker]
  have h2 : pmOp 1 1 * pmOp 0 0 = Complex.I • (σY ⊗ₖ I2) := by
    simp only [pmOp, Fin.val_zero, Fin.val_one, I2, ← Matrix.mul_kronecker_mul, mul_one,
      σZ_mul_σX, Matrix.smul_kronecker]
  have heq : (-Complex.I) • (σY ⊗ₖ I2) = Complex.I • (σY ⊗ₖ I2) := by
    rw [← h1, ← h2]; exact hcomm
  have hentry := congrArg (fun M : Op2 => M (0, 0) (1, 0)) heq
  simp only [Matrix.smul_apply, Matrix.kronecker_apply, σY, I2, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, ite_true, mul_one, mul_neg, neg_mul, neg_neg,
    Complex.I_mul_I] at hentry
  norm_num at hentry

noncomputable def pmWitnessOp : Op2 :=
  (pmOp 0 0 * pmOp 0 1 * pmOp 0 2) +
  (pmOp 1 0 * pmOp 1 1 * pmOp 1 2) +
  (pmOp 2 0 * pmOp 2 1 * pmOp 2 2) +
  (pmOp 0 0 * pmOp 1 0 * pmOp 2 0) +
  (pmOp 0 1 * pmOp 1 1 * pmOp 2 1) -
  (pmOp 0 2 * pmOp 1 2 * pmOp 2 2)

theorem pmWitnessOp_eq_six : pmWitnessOp = (6 : ℂ) • (1 : Op2) := by
  unfold pmWitnessOp
  rw [pmOp_row_prod 0, pmOp_row_prod 1, pmOp_row_prod 2,
      pmOp_col0_prod, pmOp_col1_prod, pmOp_col2_prod]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

theorem pmWitness_state_independent_trace (ρ : Op2) (htr : Matrix.trace ρ = 1) :
    Matrix.trace (ρ * pmWitnessOp) = 6 := by
  rw [pmWitnessOp_eq_six, Matrix.mul_smul, mul_one, Matrix.trace_smul, htr, smul_eq_mul, mul_one]

theorem pmWitness_state_independent_ket (ψ : Fin 2 × Fin 2 → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    star ψ ⬝ᵥ (pmWitnessOp *ᵥ ψ) = 6 := by
  rw [pmWitnessOp_eq_six, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      hnorm, smul_eq_mul, mul_one]

noncomputable def maximallyMixed2 : Op2 := (1 / 4 : ℂ) • (1 : Op2)

theorem maximallyMixed2_isHermitian : maximallyMixed2.IsHermitian := by
  change maximallyMixed2ᴴ = maximallyMixed2
  unfold maximallyMixed2
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 1
  simp

theorem maximallyMixed2_trace_one : Matrix.trace maximallyMixed2 = 1 := by
  unfold maximallyMixed2
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
  norm_num

theorem maximallyMixed2_witness_eq_six :
    Matrix.trace (maximallyMixed2 * pmWitnessOp) = 6 :=
  pmWitness_state_independent_trace maximallyMixed2 maximallyMixed2_trace_one

def ket00 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0

theorem ket00_norm : star ket00 ⬝ᵥ ket00 = 1 := by
  simp [ket00, dotProduct]

theorem ket00_witness_eq_six : star ket00 ⬝ᵥ (pmWitnessOp *ᵥ ket00) = 6 :=
  pmWitness_state_independent_ket ket00 ket00_norm

def IsDichotomic (v : Fin 3 → Fin 3 → ℤ) : Prop :=
  ∀ r c, v r c = 1 ∨ v r c = -1

def rowProd (v : Fin 3 → Fin 3 → ℤ) (r : Fin 3) : ℤ :=
  v r 0 * v r 1 * v r 2

def colProd (v : Fin 3 → Fin 3 → ℤ) (c : Fin 3) : ℤ :=
  v 0 c * v 1 c * v 2 c

def SatisfiesPMConstraints (v : Fin 3 → Fin 3 → ℤ) : Prop :=
  rowProd v 0 = 1 ∧ rowProd v 1 = 1 ∧ rowProd v 2 = 1 ∧
  colProd v 0 = 1 ∧ colProd v 1 = 1 ∧ colProd v 2 = -1

def nchvScore (v : Fin 3 → Fin 3 → ℤ) : ℤ :=
  rowProd v 0 + rowProd v 1 + rowProd v 2 + colProd v 0 + colProd v 1 - colProd v 2

theorem rowProd_mul_eq_colProd_mul (v : Fin 3 → Fin 3 → ℤ) :
    rowProd v 0 * rowProd v 1 * rowProd v 2 = colProd v 0 * colProd v 1 * colProd v 2 := by
  unfold rowProd colProd
  ring

theorem no_deterministic_nchv (v : Fin 3 → Fin 3 → ℤ) : ¬ SatisfiesPMConstraints v := by
  intro ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
  have h := rowProd_mul_eq_colProd_mul v
  rw [hr0, hr1, hr2, hc0, hc1, hc2] at h
  norm_num at h

private theorem prod_dichotomic {a b c : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    a * b * c = 1 ∨ a * b * c = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega

theorem deterministic_nchv_score_le_four (v : Fin 3 → Fin 3 → ℤ) (hv : IsDichotomic v) :
    nchvScore v ≤ 4 := by
  have hr0 : rowProd v 0 = 1 ∨ rowProd v 0 = -1 :=
    prod_dichotomic (hv 0 0) (hv 0 1) (hv 0 2)
  have hr1 : rowProd v 1 = 1 ∨ rowProd v 1 = -1 :=
    prod_dichotomic (hv 1 0) (hv 1 1) (hv 1 2)
  have hr2 : rowProd v 2 = 1 ∨ rowProd v 2 = -1 :=
    prod_dichotomic (hv 2 0) (hv 2 1) (hv 2 2)
  have hc0 : colProd v 0 = 1 ∨ colProd v 0 = -1 :=
    prod_dichotomic (hv 0 0) (hv 1 0) (hv 2 0)
  have hc1 : colProd v 1 = 1 ∨ colProd v 1 = -1 :=
    prod_dichotomic (hv 0 1) (hv 1 1) (hv 2 1)
  have hc2 : colProd v 2 = 1 ∨ colProd v 2 = -1 :=
    prod_dichotomic (hv 0 2) (hv 1 2) (hv 2 2)
  have hmul := rowProd_mul_eq_colProd_mul v
  unfold nchvScore
  rcases hr0 with h0 | h0 <;> rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2 <;>
    rcases hc0 with k0 | k0 <;> rcases hc1 with k1 | k1 <;> rcases hc2 with k2 | k2 <;>
    simp only [h0, h1, h2, k0, k1, k2] at hmul ⊢ <;> omega

theorem probabilistic_nchv_score_le_four {Λ : Type*} [Fintype Λ]
    (p : Λ → ℝ) (hp_nonneg : ∀ l, 0 ≤ p l) (hp_sum : ∑ l, p l = 1)
    (v : Λ → Fin 3 → Fin 3 → ℤ) (hv : ∀ l, IsDichotomic (v l)) :
    ∑ l, p l * (nchvScore (v l) : ℝ) ≤ 4 := by
  calc ∑ l, p l * (nchvScore (v l) : ℝ)
      ≤ ∑ l, p l * (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        have hle : (nchvScore (v l) : ℝ) ≤ 4 := by
          exact_mod_cast deterministic_nchv_score_le_four (v l) (hv l)
        exact mul_le_mul_of_nonneg_left hle (hp_nonneg l)
    _ = (∑ l, p l) * 4 := (Finset.sum_mul Finset.univ p 4).symm
    _ = 4 := by rw [hp_sum, one_mul]

theorem quantum_beats_probabilistic_nchv {Λ : Type*} [Fintype Λ]
    (p : Λ → ℝ) (hp_nonneg : ∀ l, 0 ≤ p l) (hp_sum : ∑ l, p l = 1)
    (v : Λ → Fin 3 → Fin 3 → ℤ) (hv : ∀ l, IsDichotomic (v l))
    (ρ : Op2) (htr : Matrix.trace ρ = 1) :
    ∑ l, p l * (nchvScore (v l) : ℝ) + 2 ≤ (Matrix.trace (ρ * pmWitnessOp)).re := by
  have hcl := probabilistic_nchv_score_le_four p hp_nonneg hp_sum v hv
  have hqm := pmWitness_state_independent_trace ρ htr
  rw [hqm]
  norm_num
  linarith

theorem classical_five_contexts_satisfiable :
    ∃ v : Fin 3 → Fin 3 → ℤ,
      IsDichotomic v ∧
      rowProd v 0 = 1 ∧ rowProd v 1 = 1 ∧ rowProd v 2 = 1 ∧
      colProd v 0 = 1 ∧ colProd v 1 = 1 ∧ nchvScore v = 4 := by
  refine ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
  simp [rowProd, colProd, nchvScore]

theorem contextual_assignment_satisfies_all_six :
    ∃ (vRow vCol : Fin 3 → Fin 3 → ℤ),
      IsDichotomic vRow ∧ IsDichotomic vCol ∧
      (∀ r c, (r, c) ≠ (2, 2) → vRow r c = vCol r c) ∧
      rowProd vRow 0 = 1 ∧ rowProd vRow 1 = 1 ∧ rowProd vRow 2 = 1 ∧
      colProd vCol 0 = 1 ∧ colProd vCol 1 = 1 ∧ colProd vCol 2 = -1 := by
  refine ⟨fun _ _ => 1, fun r c => if r = 2 ∧ c = 2 then -1 else 1,
    fun _ _ => Or.inl rfl, ?_, ?_, ?_⟩
  · intro r c
    by_cases h : r = 2 ∧ c = 2 <;> simp [h]
  · intro r c hne
    have hnot : ¬ (r = 2 ∧ c = 2) := by
      intro ⟨hr, hc⟩
      exact hne (Prod.ext hr hc)
    simp [hnot]
  · simp [rowProd, colProd]

theorem dichotomic_hypothesis_necessary :
    ∃ v : Fin 3 → Fin 3 → ℤ, 4 < nchvScore v := by
  refine ⟨fun _ _ => 2, ?_⟩
  norm_num [nchvScore, rowProd, colProd]

end PhysProof.Quantum.Contextuality.PeresMermin

assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.pmOp_isHermitian
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.pmOp_sq
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.pmOp_row_commute
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.pmOp_col_commute
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.pmOp_row_prod
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.pmOp_col2_prod
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.pmWitnessOp_eq_six
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.no_deterministic_nchv
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.deterministic_nchv_score_le_four
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.probabilistic_nchv_score_le_four
assert_no_sorry PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_isHermitian
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_sq
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_row_commute
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_col_commute
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_row_prod
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_col0_prod
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_col1_prod
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_col2_prod
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_cross_anticommute
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmOp_cross_not_commute
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmWitnessOp_eq_six
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmWitness_state_independent_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.pmWitness_state_independent_ket
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.maximallyMixed2_witness_eq_six
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.ket00_witness_eq_six
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.no_deterministic_nchv
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.deterministic_nchv_score_le_four
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.probabilistic_nchv_score_le_four
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.quantum_beats_probabilistic_nchv
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.classical_five_contexts_satisfiable
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.contextual_assignment_satisfies_all_six
assert_pure_kernel PhysProof.Quantum.Contextuality.PeresMermin.dichotomic_hypothesis_necessary
