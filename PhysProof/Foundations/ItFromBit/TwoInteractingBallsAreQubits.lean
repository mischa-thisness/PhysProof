import PhysProof.Foundations.ItFromBit.SeparablePairs

/-! Two interacting balls are two qubits — Two 3-balls read by parts with local pure-state turns and interaction give two-qubit states or their partial transpose (closure); pairs only, unrestricted affine questions assumed. -/

namespace PhysProof.ItFromBit

open Finset Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Kronecker

section UnrestrictedQuestions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem question_of_affine_unit_interval (S : StateSpace V) (A : V →ᵃ[ℝ] ℝ)
    (h0 : ∀ ω : S.states, 0 ≤ A ω) (h1 : ∀ ω : S.states, A ω ≤ 1) :
    ∃ q : Question S, ∀ ω : S.states, q.yes ω = A ω := by
  sorry

theorem question_iff_affine_unit_interval (S : StateSpace V) (f : S.states → ℝ) :
    (∃ q : Question S, q.yes = f) ↔
      ∃ A : V →ᵃ[ℝ] ℝ, (∀ ω : S.states, 0 ≤ A ω) ∧ (∀ ω : S.states, A ω ≤ 1) ∧
        ∀ ω : S.states, f ω = A ω := by
  sorry

end UnrestrictedQuestions

section TwoQubitTables

noncomputable def pauli (o : Option (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  o.elim 1 ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

noncomputable def matrixTable (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Table (Fin 3) :=
  fun p => ((pauli p.1 ⊗ₖ pauli p.2) * M).trace.re

noncomputable def tableMatrix (w : Table (Fin 3)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • ∑ p : Option (Fin 3) × Option (Fin 3),
    (w p : ℂ) • (pauli p.1 ⊗ₖ pauli p.2)

def partialTransposeLeft (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => M (q.1, p.2) (p.1, q.2)

def partialTransposeRight (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => M (p.1, q.2) (q.1, p.2)

def flipSecondY (w : Table (Fin 3)) : Table (Fin 3) :=
  fun p => if p.2 = some (1 : Fin 3) then -w p else w p

noncomputable def twoQubitPair : ReadByParts (ball 3) (ball 3) (quantum (Fin 2 × Fin 2)) :=
  (quantumPair (Fin 2) (Fin 2)).parts ballIsQubit.symm ballIsQubit.symm

noncomputable def twoQubitTables : Set (Table (Fin 3)) :=
  matrixTable '' (quantum (Fin 2 × Fin 2)).states

noncomputable def partialTransposeTables : Set (Table (Fin 3)) :=
  matrixTable '' (partialTransposeRight '' (quantum (Fin 2 × Fin 2)).states)

theorem tableMatrix_isHermitian (w : Table (Fin 3)) : (tableMatrix w).IsHermitian := by
  sorry

theorem matrixTable_tableMatrix (w : Table (Fin 3)) : matrixTable (tableMatrix w) = w := by
  sorry

theorem tableMatrix_matrixTable {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M.IsHermitian) : tableMatrix (matrixTable M) = M := by
  sorry

theorem twoQubitPair_table_eq (ρ : (quantum (Fin 2 × Fin 2)).states) :
    twoQubitPair.table ρ = matrixTable (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  sorry

theorem range_twoQubitPair_table : Set.range twoQubitPair.table = twoQubitTables := by
  sorry

theorem isClosed_twoQubitTables : IsClosed twoQubitTables := by
  sorry

theorem matrixTable_partialTransposeRight (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    matrixTable (partialTransposeRight M) = flipSecondY (matrixTable M) := by
  sorry

theorem partialTransposeTables_eq_image_flipSecondY :
    partialTransposeTables = flipSecondY '' twoQubitTables := by
  sorry

theorem partialTransposeLeft_tables_eq :
    matrixTable '' (partialTransposeLeft '' (quantum (Fin 2 × Fin 2)).states) =
      partialTransposeTables := by
  sorry

theorem mem_twoQubitTables_iff (w : Table (Fin 3)) :
    w ∈ twoQubitTables ↔ tableMatrix w ∈ (quantum (Fin 2 × Fin 2)).states := by
  sorry

theorem mem_partialTransposeTables_iff (w : Table (Fin 3)) :
    w ∈ partialTransposeTables ↔
      partialTransposeRight (tableMatrix w) ∈ (quantum (Fin 2 × Fin 2)).states := by
  sorry

theorem twoQubitTables_ne_partialTransposeTables : twoQubitTables ≠ partialTransposeTables := by
  sorry

end TwoQubitTables

section UnitaryFlows

private theorem tableMatrix_add (w₁ w₂ : Table (Fin 3)) :
    tableMatrix (w₁ + w₂) = tableMatrix w₁ + tableMatrix w₂ := by
  simp only [tableMatrix, Pi.add_apply, Complex.ofReal_add, add_smul, sum_add_distrib, smul_add]

private theorem tableMatrix_smul (c : ℝ) (w : Table (Fin 3)) :
    tableMatrix (c • w) = (c : ℂ) • tableMatrix w := by
  simp only [tableMatrix, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, ← smul_sum,
    smul_comm ((1 / 4 : ℝ) : ℂ) (c : ℂ)]

private theorem matrixTable_add (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    matrixTable (A + B) = matrixTable A + matrixTable B := by
  funext p
  simp [matrixTable, Matrix.mul_add]

private theorem matrixTable_smul_real (c : ℝ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    matrixTable ((c : ℂ) • A) = c • matrixTable A := by
  funext p
  simp [matrixTable, trace_smul, Complex.mul_re]

noncomputable def unitaryGen (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => matrixTable (Complex.I • (H * tableMatrix w - tableMatrix w * H))
      map_add' := fun w₁ w₂ => by
        rw [tableMatrix_add, Matrix.mul_add, Matrix.add_mul]
        have h : H * tableMatrix w₁ + H * tableMatrix w₂ -
            (tableMatrix w₁ * H + tableMatrix w₂ * H) =
            (H * tableMatrix w₁ - tableMatrix w₁ * H) +
              (H * tableMatrix w₂ - tableMatrix w₂ * H) := by abel
        rw [h, smul_add, matrixTable_add]
      map_smul' := fun c w => by
        rw [tableMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
          smul_comm Complex.I (c : ℂ), matrixTable_smul_real]
        rfl }

theorem keeps_unitaryGen_or_partialTranspose {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hl : Algebra.adjoin ℝ (leftTurns (ChanceTables.generators K)) = ⊤)
    (hr : Algebra.adjoin ℝ (leftTurns (FourForm.swap ⁻¹' ChanceTables.generators K)) = ⊤)
    (hint : ∃ q ∈ ChanceTables.generators K, ∃ w x y : E 3,
      q (hat w) one (hat x) (hat y) ≠ 0 ∨ q one (hat w) (hat x) (hat y) ≠ 0) :
    (∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H)) ∨
    (∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps (flipSecondY '' K) (unitaryGen H)) := by
  sorry

theorem pureState_table_mem_of_keeps_unitaryGen {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H))
    (ψ : Fin 2 × Fin 2 → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    matrixTable (pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∈ K := by
  sorry

theorem twoQubitTables_subset_of_keeps_unitaryGen {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hconv : Convex ℝ K)
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H)) :
    twoQubitTables ⊆ K := by
  sorry

theorem pureQuestion_nonneg_of_keeps_unitaryGen {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H))
    {w : Table (Fin 3)} (hw : w ∈ K) (ψ : Fin 2 × Fin 2 → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    0 ≤ ((pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * tableMatrix w).trace.re := by
  sorry

theorem subset_twoQubitTables_of_keeps_unitaryGen {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H)) :
    K ⊆ twoQubitTables := by
  sorry

end UnitaryFlows

section MainTheorems

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}

theorem closure_table_eq_twoQubit_or_partialTranspose (R : ReadByParts (ball 3) (ball 3) P)
    (h₁ : R.TurnsFirst) (h₂ : R.TurnsSecond) (h : R.Interacts) :
    closure (Set.range R.table) = twoQubitTables ∨
      closure (Set.range R.table) = partialTransposeTables := by
  sorry

theorem range_table_and_sameStates_of_isClosed (R : ReadByParts (ball 3) (ball 3) P)
    (h₁ : R.TurnsFirst) (h₂ : R.TurnsSecond) (h : R.Interacts)
    (hcl : IsClosed (Set.range R.table)) :
    (Set.range R.table = twoQubitTables ∨ Set.range R.table = partialTransposeTables) ∧
      Nonempty (SameStates P (quantum (Fin 2 × Fin 2))) := by
  sorry

end MainTheorems

section Witnesses

def idSameStates {V : Type*} [AddCommGroup V] [Module ℝ V] (S : StateSpace V) : SameStates S S where
  toEquiv := Equiv.refl S.states
  map_mix _ _ _ _ _ _ _ := rfl

noncomputable def reflectYVec (x : E 3) : E 3 :=
  WithLp.toLp 2 fun i : Fin 3 => if i = 1 then -x i else x i

private theorem norm_reflectYVec (x : E 3) : ‖reflectYVec x‖ = ‖x‖ := by
  have h : ‖reflectYVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [norm_sq_three, reflectYVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

noncomputable def reflectY : SameStates (ball 3) (ball 3) where
  toFun ω := ⟨reflectYVec ω, mem_closedBall_zero_iff.2 (by
    rw [norm_reflectYVec]; exact ball_norm_le ω)⟩
  invFun ω := ⟨reflectYVec ω, mem_closedBall_zero_iff.2 (by
    rw [norm_reflectYVec]; exact ball_norm_le ω)⟩
  left_inv ω := Subtype.ext (by
    ext i
    fin_cases i <;> simp [reflectYVec])
  right_inv ω := Subtype.ext (by
    ext i
    fin_cases i <;> simp [reflectYVec])
  map_mix ω ω' a b ha hb hab := Subtype.ext (by
    ext i
    fin_cases i
    · simp [StateSpace.mix, reflectYVec]
    · simp [StateSpace.mix, reflectYVec]; ring
    · simp [StateSpace.mix, reflectYVec])

noncomputable def partialTransposedQubitPair :
    ReadByParts (ball 3) (ball 3) (quantum (Fin 2 × Fin 2)) :=
  twoQubitPair.parts (idSameStates (ball 3)) reflectY

theorem twoQubitPair_witness :
    twoQubitPair.TurnsFirst ∧ twoQubitPair.TurnsSecond ∧ twoQubitPair.Interacts ∧
      IsClosed (Set.range twoQubitPair.table) ∧
      closure (Set.range twoQubitPair.table) = twoQubitTables ∧
      closure (Set.range twoQubitPair.table) ≠ partialTransposeTables := by
  sorry

theorem partialTransposedQubitPair_witness :
    partialTransposedQubitPair.TurnsFirst ∧
      partialTransposedQubitPair.TurnsSecond ∧
      partialTransposedQubitPair.Interacts ∧
      IsClosed (Set.range partialTransposedQubitPair.table) ∧
      closure (Set.range partialTransposedQubitPair.table) = partialTransposeTables ∧
      closure (Set.range partialTransposedQubitPair.table) ≠ twoQubitTables := by
  sorry

theorem separablePair_three_noninteracting_counterexample :
    (separablePair 3).TurnsFirst ∧ (separablePair 3).TurnsSecond ∧
      ¬(separablePair 3).Interacts ∧
      closure (Set.range (separablePair 3).table) ≠ twoQubitTables ∧
      closure (Set.range (separablePair 3).table) ≠ partialTransposeTables := by
  sorry

end Witnesses

end PhysProof.ItFromBit
