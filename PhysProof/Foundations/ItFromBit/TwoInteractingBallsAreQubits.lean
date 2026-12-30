import PhysProof.Foundations.ItFromBit.SeparablePairs
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Two interacting balls are two qubits — Two 3-balls read by parts with local pure-state turns and interaction give two-qubit states or their partial transpose (closure); pairs only, unrestricted affine questions assumed. -/

namespace PhysProof.ItFromBit

open Finset Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Kronecker

section UnrestrictedQuestions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem question_of_affine_unit_interval (S : StateSpace V) (A : V →ᵃ[ℝ] ℝ)
    (h0 : ∀ ω : S.states, 0 ≤ A ω) (h1 : ∀ ω : S.states, A ω ≤ 1) :
    ∃ q : Question S, ∀ ω : S.states, q.yes ω = A ω := by
  refine ⟨⟨fun ω => A ω, h0, h1, fun ω ω' a b ha hb hab => ?_⟩, fun _ => rfl⟩
  have ha' : a = 1 - b := by linarith
  have h : (S.mix ω ω' a b ha hb hab : V) = AffineMap.lineMap (ω : V) (ω' : V) b := by
    simp only [StateSpace.mix, AffineMap.lineMap_apply_module, ha', add_comm]
  rw [h, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ha']
  simp only [smul_eq_mul]

theorem question_iff_affine_unit_interval (S : StateSpace V) (f : S.states → ℝ) :
    (∃ q : Question S, q.yes = f) ↔
      ∃ A : V →ᵃ[ℝ] ℝ, (∀ ω : S.states, 0 ≤ A ω) ∧ (∀ ω : S.states, A ω ≤ 1) ∧
        ∀ ω : S.states, f ω = A ω := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨A, hA⟩ := q.exists_affineMap
    exact ⟨A, fun ω => (hA ω) ▸ q.nonneg ω, fun ω => (hA ω) ▸ q.le_one ω, hA⟩
  · rintro ⟨A, h0, h1, hf⟩
    obtain ⟨q, hq⟩ := question_of_affine_unit_interval S A h0 h1
    exact ⟨q, funext fun ω => (hq ω).trans (hf ω).symm⟩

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

private theorem pauli_isHermitian (o : Option (Fin 3)) : (pauli o).IsHermitian := by
  rcases o with _ | i
  · exact isHermitian_one
  · fin_cases i <;>
      (ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [pauli])

private theorem pauli_mul_trace (a b : Option (Fin 3)) :
    (pauli a * pauli b).trace = if a = b then 2 else 0 := by
  rcases a with _ | i <;> rcases b with _ | j
  · simp [pauli]
  · fin_cases j <;> simp [pauli, trace_fin_two]
  · fin_cases i <;> simp [pauli, trace_fin_two]
  · fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> simp [pauli, trace_fin_two, one_add_one_eq_two])

private theorem pauli_kronecker_trace (p q : Option (Fin 3) × Option (Fin 3)) :
    ((pauli p.1 ⊗ₖ pauli p.2) * (pauli q.1 ⊗ₖ pauli q.2)).trace = if p = q then 4 else 0 := by
  rw [← mul_kronecker_mul, trace_kronecker, pauli_mul_trace, pauli_mul_trace]
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  by_cases h1 : a = c
  · subst h1
    by_cases h2 : b = d
    · subst h2
      simp only [ite_true]
      norm_num
    · simp [h2]
  · simp [h1]

private theorem pauli_transpose (o : Option (Fin 3)) :
    (pauli o)ᵀ = if o = some (1 : Fin 3) then -pauli o else pauli o := by
  rcases o with _ | i
  · simp [pauli]
  · fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli])

private theorem bloch_axis_eq (i : Fin 3) :
    bloch (axis i) = ((1 / 2 : ℝ) : ℂ) • (1 + pauli (some i)) := by
  fin_cases i <;>
    (ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [bloch, pauli])
  all_goals norm_num

private theorem bloch_trace_pauli_axis (i : Fin 3) (r : E 3) :
    (bloch (axis i) * bloch r).trace.re = (1 + r i) / 2 := by
  fin_cases i
  · simp [bloch, trace_fin_two]; ring
  · simp [bloch, trace_fin_two]; ring
  · simp [bloch, trace_fin_two]

theorem tableMatrix_isHermitian (w : Table (Fin 3)) : (tableMatrix w).IsHermitian := by
  rw [IsHermitian, tableMatrix, conjTranspose_smul, conjTranspose_sum]
  simp only [RCLike.star_def, Complex.conj_ofReal]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, conjTranspose_kronecker, (pauli_isHermitian p.1).eq,
    (pauli_isHermitian p.2).eq]
  simp

theorem matrixTable_tableMatrix (w : Table (Fin 3)) : matrixTable (tableMatrix w) = w := by
  funext p
  simp only [matrixTable, tableMatrix, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]
  have h : ∑ q : Option (Fin 3) × Option (Fin 3),
      (w q : ℂ) • ((pauli p.1 ⊗ₖ pauli p.2) * (pauli q.1 ⊗ₖ pauli q.2)).trace =
      (w p : ℂ) * 4 := by
    rw [sum_eq_single p]
    · rw [pauli_kronecker_trace, ite_eq_left rfl, smul_eq_mul]
    · intro q _ hqp
      rw [pauli_kronecker_trace, ite_eq_right (Ne.symm hqp), smul_zero]
    · intro hp
      exact absurd (mem_univ p) hp
  rw [h]
  have h1 : ((1 / 4 : ℝ) : ℂ) • ((w p : ℂ) * 4) = (w p : ℂ) := by
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [h1, Complex.ofReal_re]

private theorem real_smul_matrix {m n : Type*} (c : ℝ) (M : Matrix m n ℂ) :
    c • M = (c : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

theorem tableMatrix_matrixTable {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M.IsHermitian) : tableMatrix (matrixTable M) = M := by
  let W := selfAdjoint.submodule ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  let f : Table (Fin 3) →ₗ[ℝ] W :=
    { toFun := fun w => ⟨tableMatrix w, tableMatrix_isHermitian w⟩
      map_add' := fun w₁ w₂ => Subtype.ext (by
        simp only [tableMatrix, Pi.add_apply, Complex.ofReal_add, add_smul, sum_add_distrib,
          smul_add, Submodule.coe_add])
      map_smul' := fun c w => Subtype.ext (by
        change tableMatrix (c • w) = c • tableMatrix w
        rw [real_smul_matrix]
        simp only [tableMatrix, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
          ← smul_sum, smul_comm ((1 / 4 : ℝ) : ℂ) (c : ℂ)]) }
  have hinj : Function.Injective f := fun w₁ w₂ h => by
    have h1 : tableMatrix w₁ = tableMatrix w₂ := congrArg Subtype.val h
    have h2 := congrArg matrixTable h1
    rwa [matrixTable_tableMatrix, matrixTable_tableMatrix] at h2
  have hrank : Module.finrank ℝ (Table (Fin 3)) = Module.finrank ℝ W := by
    rw [Module.finrank_pi_fintype, finrank_hermitian]
    simp
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj
  obtain ⟨w, hw⟩ := hsurj ⟨M, hM⟩
  have hMw : tableMatrix w = M := congrArg Subtype.val hw
  rw [← hMw, matrixTable_tableMatrix]

private theorem pull_always_effect :
    (ballIsQubit.symm.pull (Question.always (ball 3))).effect = 1 := by
  have h : ballIsQubit.symm.pull (Question.always (ball 3)) =
      Question.always (quantum (Fin 2)) := by
    ext σ
    rfl
  rw [h, effect_always]

private theorem pull_axis_effect (i : Fin 3) :
    (ballIsQubit.symm.pull (axisQuestion i)).effect = ((1 / 2 : ℝ) : ℂ) • (1 + pauli (some i)) := by
  have hmem : bloch (axis i) ∈ (quantum (Fin 2)).states := bloch_mem (by simp)
  have hE : IsEffect (bloch (axis i)) := isEffect_of_state ⟨bloch (axis i), hmem⟩
  rw [← bloch_axis_eq i, ← effect_effectQuestion hE]
  congr 1
  ext σ
  simp only [SameStates.pull, axisQuestion, effectQuestion, ballIsQubit, SameStates.symm]
  change (1 + (direction (σ : Matrix (Fin 2) (Fin 2) ℂ)) i) / 2 =
    (bloch (axis i) * (σ : Matrix (Fin 2) (Fin 2) ℂ)).trace.re
  conv_rhs => rw [← bloch_direction σ.property]
  exact (bloch_trace_pauli_axis i (direction σ)).symm

private theorem pick_effect_trace (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : (quantum (Fin 2 × Fin 2)).states) (o : Option (Fin 3)) :
    ReadByParts.pick o (fun r => (((A ⊗ₖ (ballIsQubit.symm.pull r).effect) *
      (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).trace.re)) =
      (((A ⊗ₖ pauli o) * (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).trace.re) := by
  rcases o with _ | j
  · simp [ReadByParts.pick, pull_always_effect, pauli]
  · simp only [ReadByParts.pick, Option.elim, pull_axis_effect, pull_always_effect]
    have hM : (2 : ℂ) • (A ⊗ₖ (((1 / 2 : ℝ) : ℂ) • (1 + pauli (some j)))) - A ⊗ₖ 1 =
        A ⊗ₖ pauli (some j) := by
      rw [kronecker_smul, smul_smul, show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring,
        one_smul, kronecker_add, add_sub_cancel_left]
    rw [← hM, Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re]
    simp [Complex.mul_re]

theorem twoQubitPair_table_eq (ρ : (quantum (Fin 2 × Fin 2)).states) :
    twoQubitPair.table ρ = matrixTable (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  funext p
  rcases p with ⟨a, b⟩
  change ReadByParts.pick a (fun q => ReadByParts.pick b (fun r =>
    (((ballIsQubit.symm.pull q).effect ⊗ₖ (ballIsQubit.symm.pull r).effect) *
      (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).trace.re)) =
    ((pauli a ⊗ₖ pauli b) * (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).trace.re
  have h1 : ∀ q : Question (ball 3),
      ReadByParts.pick b (fun r => (((ballIsQubit.symm.pull q).effect ⊗ₖ
        (ballIsQubit.symm.pull r).effect) *
          (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).trace.re) =
      (((ballIsQubit.symm.pull q).effect ⊗ₖ pauli b) *
        (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).trace.re := fun q =>
    pick_effect_trace (ballIsQubit.symm.pull q).effect ρ b
  simp only [h1]
  rcases a with _ | i
  · simp [ReadByParts.pick, pull_always_effect, pauli]
  · simp only [ReadByParts.pick, Option.elim, pull_axis_effect, pull_always_effect]
    have hM : (2 : ℂ) • ((((1 / 2 : ℝ) : ℂ) • (1 + pauli (some i))) ⊗ₖ pauli b) -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli b = pauli (some i) ⊗ₖ pauli b := by
      rw [smul_kronecker, smul_smul, show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring,
        one_smul, add_kronecker, add_sub_cancel_left]
    rw [← hM, Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re]
    simp [Complex.mul_re]

theorem range_twoQubitPair_table : Set.range twoQubitPair.table = twoQubitTables := by
  ext w
  simp only [Set.mem_range, twoQubitTables, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, hρ, (twoQubitPair_table_eq ⟨ρ, hρ⟩).symm⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, hρ, twoQubitPair_table_eq ⟨ρ, hρ⟩⟩

theorem mem_twoQubitTables_iff (w : Table (Fin 3)) :
    w ∈ twoQubitTables ↔ tableMatrix w ∈ (quantum (Fin 2 × Fin 2)).states := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    rwa [tableMatrix_matrixTable hρ.1.1]
  · intro hw
    exact ⟨tableMatrix w, hw, matrixTable_tableMatrix w⟩

private theorem continuous_tableMatrix : Continuous tableMatrix := by
  unfold tableMatrix
  have hsum : Continuous fun w : Table (Fin 3) =>
      ∑ p : Option (Fin 3) × Option (Fin 3), (w p : ℂ) • (pauli p.1 ⊗ₖ pauli p.2) := by
    refine continuous_finsetSum _ fun p _ => ?_
    have hp : Continuous fun w : Table (Fin 3) => w p := continuous_apply p
    exact (Complex.continuous_ofReal.comp hp).smul continuous_const
  exact Continuous.const_smul hsum ((1 / 4 : ℝ) : ℂ)

private theorem isClosed_quantum_states {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    IsClosed (quantum n).states := by
  have heq : (quantum n).states =
      {ρ : Matrix n n ℂ | ρᴴ = ρ} ∩
        (⋂ x : n → ℂ, {ρ : Matrix n n ℂ | 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re}) ∩
        {ρ : Matrix n n ℂ | ρ.trace = 1} := by
    ext ρ
    simp only [quantum, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hP, htr⟩
      refine ⟨⟨hP.1.eq, fun x => ?_⟩, htr⟩
      exact (Complex.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 hP).2 x)).1
    · rintro ⟨⟨hH, hpos⟩, htr⟩
      refine ⟨posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun x => ?_⟩, htr⟩
      exact Complex.nonneg_iff.2 ⟨hpos x, (IsHermitian.im_star_dotProduct_mulVec_self hH x).symm⟩
  rw [heq]
  refine ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const (Complex.continuous_re.comp ?_))).inter
    (isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const)
  have h1 : Continuous fun ρ : Matrix n n ℂ => star x ⬝ᵥ ρ *ᵥ x := by
    simp only [dotProduct, mulVec]
    refine continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
    have hij : Continuous fun ρ : Matrix n n ℂ => ρ i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact hij.mul continuous_const
  exact h1

theorem isClosed_twoQubitTables : IsClosed twoQubitTables := by
  have heq : twoQubitTables = tableMatrix ⁻¹' (quantum (Fin 2 × Fin 2)).states := by
    ext w
    exact mem_twoQubitTables_iff w
  rw [heq]
  exact isClosed_quantum_states.preimage continuous_tableMatrix

private theorem trace_kronecker_partialTransposeRight (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((A ⊗ₖ B) * partialTransposeRight M).trace = ((A ⊗ₖ Bᵀ) * M).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, kroneckerMap_apply, partialTransposeRight,
    transpose_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]

theorem matrixTable_partialTransposeRight (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    matrixTable (partialTransposeRight M) = flipSecondY (matrixTable M) := by
  funext p
  rcases p with ⟨a, b⟩
  simp only [matrixTable, flipSecondY, trace_kronecker_partialTransposeRight, pauli_transpose]
  split_ifs with hb
  · have hneg : pauli a ⊗ₖ (-pauli b) = -(pauli a ⊗ₖ pauli b) := by
      rw [← neg_one_smul ℂ (pauli b), kronecker_smul, neg_one_smul]
    rw [hneg, Matrix.neg_mul, trace_neg, Complex.neg_re]
  · rfl

theorem partialTransposeTables_eq_image_flipSecondY :
    partialTransposeTables = flipSecondY '' twoQubitTables := by
  rw [partialTransposeTables, twoQubitTables, Set.image_image, Set.image_image]
  congr 1
  funext M
  exact matrixTable_partialTransposeRight M

private theorem posSemidef_transpose_iff (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Mᵀ.PosSemidef ↔ M.PosSemidef := by
  have fwd : ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, A.PosSemidef → Aᵀ.PosSemidef :=
    fun A hA => by
      rw [posSemidef_iff_dotProduct_mulVec] at hA ⊢
      refine ⟨?_, fun x => ?_⟩
      · ext i j
        simpa [conjTranspose_apply, transpose_apply] using
          (congrArg star (congrFun (congrFun hA.1.eq i) j)).symm
      · have h1 := hA.2 (star x)
        have heq : star x ⬝ᵥ Aᵀ *ᵥ x = star (star x) ⬝ᵥ A *ᵥ star x := by
          simp only [dotProduct, mulVec, transpose_apply, Pi.star_apply, star_star, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          ring
        rwa [heq]
  exact ⟨fun h => by simpa [transpose_transpose] using fwd Mᵀ h, fwd M⟩

theorem partialTransposeLeft_tables_eq :
    matrixTable '' (partialTransposeLeft '' (quantum (Fin 2 × Fin 2)).states) =
      partialTransposeTables := by
  have htr : transpose '' (quantum (Fin 2 × Fin 2)).states = (quantum (Fin 2 × Fin 2)).states := by
    ext M
    simp only [Set.mem_image]
    constructor
    · rintro ⟨N, hN, rfl⟩
      exact ⟨(posSemidef_transpose_iff N).2 hN.1, by rw [trace_transpose]; exact hN.2⟩
    · intro hM
      exact ⟨Mᵀ, ⟨(posSemidef_transpose_iff M).2 hM.1, by rw [trace_transpose]; exact hM.2⟩,
        transpose_transpose M⟩
  have hcomp : partialTransposeLeft '' (quantum (Fin 2 × Fin 2)).states =
      partialTransposeRight '' (quantum (Fin 2 × Fin 2)).states := by
    conv_rhs => rw [← htr]
    rw [Set.image_image]
    rfl
  rw [hcomp, partialTransposeTables]

private theorem flipSecondY_involutive (w : Table (Fin 3)) : flipSecondY (flipSecondY w) = w := by
  funext p
  simp only [flipSecondY]
  split_ifs <;> simp

private theorem partialTransposeRight_isHermitian {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M.IsHermitian) : (partialTransposeRight M).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simpa [conjTranspose_apply, partialTransposeRight] using
    congrFun (congrFun hM.eq (i, l)) (k, j)

theorem mem_partialTransposeTables_iff (w : Table (Fin 3)) :
    w ∈ partialTransposeTables ↔
      partialTransposeRight (tableMatrix w) ∈ (quantum (Fin 2 × Fin 2)).states := by
  rw [partialTransposeTables_eq_image_flipSecondY]
  have h1 : w ∈ flipSecondY '' twoQubitTables ↔ flipSecondY w ∈ twoQubitTables := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [flipSecondY_involutive]
    · intro hw
      exact ⟨flipSecondY w, hw, flipSecondY_involutive w⟩
  rw [h1, mem_twoQubitTables_iff]
  have h2 : tableMatrix (flipSecondY w) = partialTransposeRight (tableMatrix w) := by
    have h3 := matrixTable_partialTransposeRight (tableMatrix w)
    rw [matrixTable_tableMatrix] at h3
    have hH := partialTransposeRight_isHermitian (tableMatrix_isHermitian w)
    rw [← h3, tableMatrix_matrixTable hH]
  rw [h2]

theorem twoQubitTables_ne_partialTransposeTables : twoQubitTables ≠ partialTransposeTables := by
  intro heq
  let v : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • vecMulVec v (star v)
  have hρ : ρ ∈ (quantum (Fin 2 × Fin 2)).states := by
    refine ⟨?_, ?_⟩
    · rw [show ρ = (1 / 2 : ℝ) • vecMulVec v (star v) from (real_smul_matrix _ _).symm]
      exact (posSemidef_vecMulVec_self_star v).smul (by norm_num)
    · rw [trace_smul, trace_vecMulVec, dotProduct, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, v, Pi.star_apply, smul_eq_mul]
      norm_num
  have hw : matrixTable ρ ∈ twoQubitTables := ⟨ρ, hρ, rfl⟩
  rw [heq, mem_partialTransposeTables_iff, tableMatrix_matrixTable hρ.1.1] at hw
  let φ : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have hnn := (posSemidef_iff_dotProduct_mulVec.1 hw.1).2 φ
  have hval : star φ ⬝ᵥ partialTransposeRight ρ *ᵥ φ = (-1 : ℂ) := by
    simp only [dotProduct, mulVec, partialTransposeRight, ρ, Matrix.smul_apply, vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, φ, v, Pi.star_apply, smul_eq_mul]
    norm_num
  rw [hval] at hnn
  have hre := (Complex.nonneg_iff.1 hnn).1
  norm_num at hre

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

private noncomputable def cross3 (a b : E 3) : E 3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private theorem cross3_add_left (a b c : E 3) : cross3 (a + b) c = cross3 a c + cross3 b c := by
  ext i
  fin_cases i <;> (simp [cross3]; ring)

private theorem cross3_add_right (a b c : E 3) : cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext i
  fin_cases i <;> (simp [cross3]; ring)

private theorem cross3_smul_left (c : ℝ) (a b : E 3) : cross3 (c • a) b = c • cross3 a b := by
  ext i
  fin_cases i <;> (simp [cross3]; ring)

private theorem cross3_smul_right (c : ℝ) (a b : E 3) : cross3 a (c • b) = c • cross3 a b := by
  ext i
  fin_cases i <;> (simp [cross3]; ring)

private theorem cross3_self (a : E 3) : cross3 a a = 0 := by
  ext i
  fin_cases i <;> (simp [cross3]; ring)

private theorem inner_cross3_left (a b : E 3) : inner ℝ a (cross3 a b) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp [cross3]
  ring

private theorem inner_cross3_right (a b : E 3) : inner ℝ b (cross3 a b) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp [cross3]
  ring

private theorem inner_cross3_cyclic (u a x : E 3) :
    inner ℝ u (cross3 a x) = inner ℝ a (cross3 x u) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp [cross3]
  ring

private theorem inner_cross3_skew (a x y : E 3) :
    inner ℝ (cross3 a x) y = -inner ℝ x (cross3 a y) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp [cross3]
  ring

private theorem cross3_jacobi (a b x : E 3) :
    cross3 a (cross3 b x) - cross3 b (cross3 a x) = cross3 (cross3 a b) x := by
  ext i
  fin_cases i <;> (simp [cross3]; ring)

private theorem norm_sq_cross3 (a b : E 3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 := by
  simp only [norm_sq_three, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp [cross3]
  ring

private theorem cross3_eq_zero_of_unit {a b : E 3} (hb : ‖b‖ = 1) (h : cross3 a b = 0) :
    a = inner ℝ a b • b := by
  have h1 : ‖a - inner ℝ a b • b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hb,
      one_pow, mul_one]
    have h2 := norm_sq_cross3 a b
    rw [h, norm_zero, hb, one_pow, mul_one, zero_pow two_ne_zero] at h2
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1))

private noncomputable def crossMap (a : E 3) : Module.End ℝ (E 3) where
  toFun x := cross3 a x
  map_add' := cross3_add_right a
  map_smul' c x := cross3_smul_right c a x

private theorem crossMap_add (a b : E 3) : crossMap (a + b) = crossMap a + crossMap b :=
  LinearMap.ext fun x => cross3_add_left a b x

private theorem crossMap_smul (c : ℝ) (a : E 3) : crossMap (c • a) = c • crossMap a :=
  LinearMap.ext fun x => cross3_smul_left c a x

private theorem crossMap_zero : crossMap 0 = 0 :=
  LinearMap.ext fun x => by
    ext i
    fin_cases i <;> simp [crossMap, cross3]

private theorem crossMap_comm (a b : E 3) :
    crossMap a ∘ₗ crossMap b - crossMap b ∘ₗ crossMap a = crossMap (cross3 a b) :=
  LinearMap.ext fun x => cross3_jacobi a b x

private noncomputable def skewVec (A : Module.End ℝ (E 3)) : E 3 :=
  WithLp.toLp 2 ![inner ℝ (axis 2) (A (axis 1)), inner ℝ (axis 0) (A (axis 2)),
    inner ℝ (axis 1) (A (axis 0))]

private theorem cross3_triple (u v d : E 3) :
    cross3 (cross3 u v) d = inner ℝ u d • v - inner ℝ v d • u := by
  ext i
  fin_cases i <;>
    (simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial];
      simp [cross3]; ring)

private theorem skew_eq_crossMap (A : Module.End ℝ (E 3))
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) : A = crossMap (skewVec A) := by
  have hdiag : ∀ x, inner ℝ x (A x) = 0 := fun x => by
    linarith [hA x x, real_inner_comm (A x) x]
  have hba : ∀ j : Fin 3, A (axis j) = crossMap (skewVec A) (axis j) := fun j => by
    refine ext_inner_left ℝ fun u => ?_
    have hcomp : ∀ i : Fin 3,
        inner ℝ (A (axis j)) (axis i) = inner ℝ (crossMap (skewVec A) (axis j)) (axis i) := by
      intro i
      rw [real_inner_comm (axis i), real_inner_comm (axis i)]
      have h01 : inner ℝ (axis 0) (A (axis 1)) = -inner ℝ (axis 1) (A (axis 0)) := by
        rw [real_inner_comm (A (axis 1)), hA, real_inner_comm]
      have h12 : inner ℝ (axis 1) (A (axis 2)) = -inner ℝ (axis 2) (A (axis 1)) := by
        rw [real_inner_comm (A (axis 2)), hA, real_inner_comm]
      have h20 : inner ℝ (axis 2) (A (axis 0)) = -inner ℝ (axis 0) (A (axis 2)) := by
        rw [real_inner_comm (A (axis 0)), hA, real_inner_comm]
      fin_cases j <;> fin_cases i
      · simp [hdiag, crossMap, cross3, inner_axis]
      · simp [crossMap, cross3, skewVec, inner_axis]
      · simp [h20, crossMap, cross3, skewVec, inner_axis]
      · simp [h01, crossMap, cross3, skewVec, inner_axis]
      · simp [hdiag, crossMap, cross3, inner_axis]
      · simp [crossMap, cross3, skewVec, inner_axis]
      · simp [crossMap, cross3, skewVec, inner_axis]
      · simp [h12, crossMap, cross3, skewVec, inner_axis]
      · simp [hdiag, crossMap, cross3, inner_axis]
    rw [real_inner_comm (A (axis j)) u, real_inner_comm (crossMap (skewVec A) (axis j)) u]
    have e1 := sum_axis (innerSL ℝ (A (axis j))).toLinearMap u
    have e2 := sum_axis (innerSL ℝ (crossMap (skewVec A) (axis j))).toLinearMap u
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at e1 e2
    rw [← e1, ← e2]
    exact sum_congr rfl fun i _ => by rw [hcomp i]
  refine LinearMap.ext fun x => ?_
  rw [← sum_axis A x, ← sum_axis (crossMap (skewVec A)) x]
  exact sum_congr rfl fun j _ => by rw [hba j]

private theorem turnsLeft_zero : TurnsLeft (0 : FourForm (Fin 3)) 0 where
  one_left _ _ _ := rfl
  one_right _ _ _ := rfl
  one_one _ _ := by simp
  one_hat _ _ _ := rfl
  hat_one _ _ _ := rfl
  hat_hat _ _ _ _ := by simp

private theorem turnsLeft_add {h₁ h₂ : FourForm (Fin 3)} {A₁ A₂ : Module.End ℝ (E 3)}
    (hh₁ : TurnsLeft h₁ A₁) (hh₂ : TurnsLeft h₂ A₂) : TurnsLeft (h₁ + h₂) (A₁ + A₂) where
  one_left η ζ θ := by simp [hh₁.one_left, hh₂.one_left]
  one_right ξ η θ := by simp [hh₁.one_right, hh₂.one_right]
  one_one u x := by simp [hh₁.one_one, hh₂.one_one, inner_add_right]
  one_hat u x y := by simp [hh₁.one_hat, hh₂.one_hat]
  hat_one u v x := by simp [hh₁.hat_one, hh₂.hat_one]
  hat_hat u v x y := by simp [hh₁.hat_hat, hh₂.hat_hat, inner_add_right, add_mul]

private theorem turnsLeft_smul {h : FourForm (Fin 3)} {A : Module.End ℝ (E 3)}
    (hh : TurnsLeft h A) (c : ℝ) : TurnsLeft (c • h) (c • A) where
  one_left η ζ θ := by simp [hh.one_left]
  one_right ξ η θ := by simp [hh.one_right]
  one_one u x := by simp [hh.one_one, inner_smul_right]
  one_hat u x y := by simp [hh.one_hat]
  hat_one u v x := by simp [hh.hat_one]
  hat_hat u v x y := by simp [hh.hat_hat, inner_smul_right, mul_assoc]

private theorem turnsLeft_comm {h₁ h₂ s : FourForm (Fin 3)} {A₁ A₂ : Module.End ℝ (E 3)}
    (hh₁ : TurnsLeft h₁ A₁) (hh₂ : TurnsLeft h₂ A₂)
    (hs : ∀ ξ η ζ θ, s ξ η ζ θ = thenAt h₁ h₂ ξ η ζ θ - thenAt h₂ h₁ ξ η ζ θ) :
    TurnsLeft s (A₁ ∘ₗ A₂ - A₂ ∘ₗ A₁) := by
  have h11 : ∀ {p q : FourForm (Fin 3)} {B₁ B₂ : Module.End ℝ (E 3)},
      TurnsLeft p B₁ → TurnsLeft q B₂ → ∀ u x,
        thenAt p q (hat u) one (hat x) one = inner ℝ u (B₁ (B₂ x)) := by
    intro p q B₁ B₂ hp hq u x
    simp only [thenAt, hp.one_right, hp.one_hat, hp.one_one, hq.one_one, hq.hat_one, zero_mul,
      mul_zero, zero_add, add_zero, sum_const_zero]
    have e := sum_axis ((innerSL ℝ u).toLinearMap.comp B₁) (B₂ x)
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      smul_eq_mul] at e
    rw [← e]
    exact sum_congr rfl fun i _ => by rw [inner_axis, mul_comm]
  have hhh : ∀ {p q : FourForm (Fin 3)} {B₁ B₂ : Module.End ℝ (E 3)},
      TurnsLeft p B₁ → TurnsLeft q B₂ → ∀ u v x y,
        thenAt p q (hat u) (hat v) (hat x) (hat y) = inner ℝ u (B₁ (B₂ x)) * inner ℝ v y := by
    intro p q B₁ B₂ hp hq u v x y
    simp only [thenAt, hp.one_right, hp.hat_one, hp.hat_hat, hq.one_hat, hq.hat_hat, zero_mul,
      mul_zero, zero_add, add_zero, sum_const_zero]
    have e1 := sum_axis ((innerSL ℝ u).toLinearMap.comp B₁) (B₂ x)
    have e2 := sum_axis (innerSL ℝ v).toLinearMap y
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      smul_eq_mul] at e1 e2
    rw [← e1, ← e2, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [inner_axis, inner_axis]
      ring
  refine ⟨fun η ζ θ => ?_, fun ξ η θ => ?_, fun u x => ?_, fun u x y => ?_, fun u v x => ?_,
    fun u v x y => ?_⟩
  · simp [hs, thenAt, hh₁.one_left, hh₂.one_left]
  · simp [hs, thenAt, hh₁.one_right, hh₂.one_right]
  · rw [hs, h11 hh₁ hh₂, h11 hh₂ hh₁, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, inner_sub_right]
  · simp [hs, thenAt, hh₁.one_right, hh₁.one_hat, hh₂.one_right, hh₂.one_hat]
  · simp [hs, thenAt, hh₁.one_right, hh₁.hat_one, hh₂.one_right, hh₂.hat_one]
  · rw [hs, hhh hh₁ hh₂, hhh hh₂ hh₁, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, inner_sub_right, sub_mul]

private theorem crossMap_mem_leftTurns {G : Set (FourForm (Fin 3))} (hG : FlowAlgebra G)
    (hl : Algebra.adjoin ℝ (leftTurns G) = ⊤) (a : E 3) : crossMap a ∈ leftTurns G := by
  have hnonscalar : ∀ u : E 3, ‖u‖ = 1 → ∃ T : Module.End ℝ (E 3),
      ¬∃ c : ℝ, T u = c • u := fun u hu => by
    obtain ⟨w, hw0, huw⟩ := exists_orthogonal_one u
    refine ⟨((innerSL ℝ u).toLinearMap).smulRight w, fun ⟨c, hc⟩ => hw0 ?_⟩
    simp only [LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hu, one_pow, one_smul] at hc
    have h1 : inner ℝ w (c • u) = 0 := by
      rw [inner_smul_right, real_inner_comm, huw, mul_zero]
    rw [← hc] at h1
    exact inner_self_eq_zero.1 h1
  let scalarSub : Subalgebra ℝ (Module.End ℝ (E 3)) :=
    { carrier := {T | ∃ c : ℝ, T = c • 1}
      mul_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c * d, LinearMap.ext fun x => by simp [smul_smul, mul_comm]⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, by simp [add_smul]⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c => ⟨c, LinearMap.ext fun x => by
        simp [Module.algebraMap_end_apply]⟩ }
  have hGne : G.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hlt : leftTurns G = ∅ := by
      ext A
      simp [leftTurns, hem]
    have hle : Algebra.adjoin ℝ (leftTurns G) ≤ scalarSub :=
      Algebra.adjoin_le (by simp [hlt])
    obtain ⟨T, hT⟩ := hnonscalar (axis 0) (by simp)
    have hmem : T ∈ scalarSub := hle (hl ▸ Algebra.mem_top)
    rcases hmem with ⟨c, rfl⟩
    exact hT ⟨c, rfl⟩
  have h0G : (0 : FourForm (Fin 3)) ∈ G := by
    obtain ⟨q, hq⟩ := hGne
    simpa using hG.smul 0 q hq
  let W : Submodule ℝ (E 3) :=
    { carrier := {x : E 3 | crossMap x ∈ leftTurns G}
      zero_mem' := ⟨0, h0G, crossMap_zero.symm ▸ turnsLeft_zero⟩
      add_mem' := by
        rintro x y ⟨h₁, hh₁, ht₁⟩ ⟨h₂, hh₂, ht₂⟩
        exact ⟨h₁ + h₂, hG.add h₁ hh₁ h₂ hh₂, crossMap_add x y ▸ turnsLeft_add ht₁ ht₂⟩
      smul_mem' := by
        rintro c x ⟨h, hh, ht⟩
        exact ⟨c • h, hG.smul c h hh, crossMap_smul c x ▸ turnsLeft_smul ht c⟩ }
  have hcross : ∀ x ∈ W, ∀ y ∈ W, cross3 x y ∈ W := by
    rintro x ⟨h₁, hh₁, ht₁⟩ y ⟨h₂, hh₂, ht₂⟩
    obtain ⟨s, hs, he⟩ := hG.commutator h₁ hh₁ h₂ hh₂
    exact ⟨s, hs, crossMap_comm x y ▸ turnsLeft_comm ht₁ ht₂ he⟩
  have hskew_all : ∀ A ∈ leftTurns G, ∃ v ∈ W, A = crossMap v := by
    rintro A ⟨h, hh, ht⟩
    obtain ⟨h₂, hk⟩ := hG.chances h hh
    have hsk : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y) := fun x y => by
      rw [real_inner_comm y (A x), ← ht.one_one, hk.alt_left, ht.one_one]
    have e := skew_eq_crossMap A hsk
    exact ⟨skewVec A, ⟨h, hh, e ▸ ht⟩, e⟩
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hle : Algebra.adjoin ℝ (leftTurns G) ≤ scalarSub := Algebra.adjoin_le fun A hA => by
      obtain ⟨v, hv, rfl⟩ := hskew_all A hA
      rw [hbot, Submodule.mem_bot] at hv
      exact ⟨0, by rw [hv, crossMap_zero, zero_smul]⟩
    obtain ⟨T, hT⟩ := hnonscalar (axis 0) (by simp)
    have hmem : T ∈ scalarSub := hle (hl ▸ Algebra.mem_top)
    rcases hmem with ⟨c, rfl⟩
    exact hT ⟨c, rfl⟩
  obtain ⟨u0, hu0W, hu0ne⟩ := W.ne_bot_iff.1 hW_ne
  let u₁ : E 3 := ‖u0‖⁻¹ • u0
  have hu₁W : u₁ ∈ W := W.smul_mem _ hu0W
  have hu₁ : ‖u₁‖ = 1 := norm_smul_inv_norm hu0ne
  have hex_orth : ∃ v ∈ W, inner ℝ u₁ v = 0 ∧ v ≠ 0 := by
    by_contra hno
    push Not at hno
    have hcol : ∀ v ∈ W, v = inner ℝ u₁ v • u₁ := fun v hv => by
      have hv' : v - inner ℝ u₁ v • u₁ ∈ W := W.sub_mem hv (W.smul_mem _ hu₁W)
      have horth : inner ℝ u₁ (v - inner ℝ u₁ v • u₁) = 0 := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₁]; ring
      exact sub_eq_zero.1 (hno _ hv' horth)
    let S : Subalgebra ℝ (Module.End ℝ (E 3)) :=
      { carrier := {T | ∃ c : ℝ, T u₁ = c • u₁}
        mul_mem' := by
          rintro A B ⟨c, hc⟩ ⟨d, hd⟩
          exact ⟨d * c, by rw [mul_apply_eq_comp, hd, map_smul, hc, smul_smul]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro A B ⟨c, hc⟩ ⟨d, hd⟩
          exact ⟨c + d, by simp [hc, hd, add_smul]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun c => ⟨c, by simp [Module.algebraMap_end_apply]⟩ }
    have hle : Algebra.adjoin ℝ (leftTurns G) ≤ S := Algebra.adjoin_le fun A hA => by
      obtain ⟨v, hv, rfl⟩ := hskew_all A hA
      refine ⟨0, ?_⟩
      change cross3 v u₁ = 0 • u₁
      rw [hcol v hv, cross3_smul_left, cross3_self, smul_zero, zero_smul]
    obtain ⟨T, hT⟩ := hnonscalar u₁ hu₁
    exact hT (hle (hl ▸ Algebra.mem_top))
  obtain ⟨v0, hv0W, huv0, hv0ne⟩ := hex_orth
  let v₁ : E 3 := ‖v0‖⁻¹ • v0
  have hv₁W : v₁ ∈ W := W.smul_mem _ hv0W
  have hv₁ : ‖v₁‖ = 1 := norm_smul_inv_norm hv0ne
  have huv₁ : inner ℝ u₁ v₁ = 0 := by simp [v₁, inner_smul_right, huv0]
  let w₁ : E 3 := cross3 u₁ v₁
  have hw₁W : w₁ ∈ W := hcross u₁ hu₁W v₁ hv₁W
  have hw₁ : ‖w₁‖ = 1 := by
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      rw [norm_sq_cross3, hu₁, hv₁, huv₁]; norm_num
    nlinarith [norm_nonneg w₁]
  have huw₁ : inner ℝ u₁ w₁ = 0 := inner_cross3_left u₁ v₁
  have hvw₁ : inner ℝ v₁ w₁ = 0 := inner_cross3_right u₁ v₁
  have hspan : a = inner ℝ u₁ a • u₁ + inner ℝ v₁ a • v₁ + inner ℝ w₁ a • w₁ := by
    let d : E 3 := a - (inner ℝ u₁ a • u₁ + inner ℝ v₁ a • v₁ + inner ℝ w₁ a • w₁)
    have hdu : inner ℝ u₁ d = 0 := by
      simp only [d, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hu₁, huv₁, huw₁]; ring
    have hdv : inner ℝ v₁ d = 0 := by
      have hvu : inner ℝ v₁ u₁ = 0 := by rw [real_inner_comm, huv₁]
      simp only [d, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hv₁, hvu, hvw₁]; ring
    have hdw : inner ℝ w₁ d = 0 := by
      have hwu : inner ℝ w₁ u₁ = 0 := by rw [real_inner_comm, huw₁]
      have hwv : inner ℝ w₁ v₁ = 0 := by rw [real_inner_comm, hvw₁]
      simp only [d, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hw₁, hwu, hwv]; ring
    have hwd0 : cross3 w₁ d = 0 := by
      rw [show w₁ = cross3 u₁ v₁ from rfl, cross3_triple, hdu, hdv, zero_smul, zero_smul, sub_zero]
    have hd0 : d = 0 := by
      have hsq := norm_sq_cross3 w₁ d
      rw [hwd0, norm_zero, hw₁, hdw] at hsq
      have hnd : ‖d‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hnd)
    exact sub_eq_zero.1 hd0
  rw [hspan]
  exact W.add_mem (W.add_mem (W.smul_mem _ hu₁W) (W.smul_mem _ hv₁W)) (W.smul_mem _ hw₁W)

private theorem form_injective {X Y : Table (Fin 3) →L[ℝ] Table (Fin 3)}
    (h : form X = form Y) : X = Y := by
  ext w p
  have hev : ∀ ξ η : Row (Fin 3), ev ξ η (X w) = ev ξ η (Y w) := fun ξ η => by
    have h1 : ∀ ζ θ : Row (Fin 3), ev ξ η (X (tens ζ θ)) = ev ξ η (Y (tens ζ θ)) := fun ζ θ => by
      simpa [form_apply] using congrArg (fun f : FourForm (Fin 3) => f ξ η ζ θ) h
    conv_lhs => rw [table_eq w]
    conv_rhs => rw [table_eq w]
    simp only [map_add, map_sum, map_smul, h1]
  have hXY : X w = Y w := by
    rw [table_eq (X w), table_eq (Y w)]
    simp only [hev]
  exact congrFun hXY p

private theorem pauli_comm_eq (i j : Fin 3) :
    Complex.I • (pauli (some i) * pauli (some j) - pauli (some j) * pauli (some i)) =
      (-2 : ℂ) • ∑ k : Fin 3, ((cross3 (axis i) (axis j) k : ℝ) : ℂ) • pauli (some k) := by
  fin_cases i <;> fin_cases j <;>
    (ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [pauli, cross3, Fin.sum_univ_three] <;> norm_num)

private theorem pauli_anticomm_eq (i j : Fin 3) :
    pauli (some i) * pauli (some j) + pauli (some j) * pauli (some i) =
      if i = j then (2 : ℂ) • 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [pauli] <;> norm_num)

private theorem kronecker_comm_decomp (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 : ℂ) • ((A ⊗ₖ B) * (C ⊗ₖ D) - (C ⊗ₖ D) * (A ⊗ₖ B)) =
      (A * C - C * A) ⊗ₖ (B * D + D * B) + (A * C + C * A) ⊗ₖ (B * D - D * B) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply, smul_eq_mul]
  ring

private theorem tableMatrix_tens_basis (a b : Option (Fin 3)) :
    tableMatrix (tens (Pi.single a 1) (Pi.single b 1)) =
      ((1 / 4 : ℝ) : ℂ) • (pauli a ⊗ₖ pauli b) := by
  unfold tableMatrix
  congr 1
  rw [sum_eq_single (a, b)]
  · simp [tens]
  · rintro ⟨c, d⟩ _ hne
    have h0 : tens (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) (c, d) = 0 := by
      simp only [tens, LinearMap.mk₂_apply, Pi.single_apply]
      by_cases hc : c = a
      · subst hc
        have hd : d ≠ b := fun h => hne (by rw [h])
        simp [hd]
      · simp [hc]
    rw [h0, Complex.ofReal_zero, zero_smul]
  · intro h
    exact absurd (mem_univ _) h

private theorem unitaryGen_pauli_none_none : unitaryGen (pauli none ⊗ₖ pauli none) = 0 := by
  ext w p
  have h1 : pauli none ⊗ₖ pauli none = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    simp [pauli]
  simp [unitaryGen, h1, matrixTable]

private theorem ev_matrixTable_basis (a b : Option (Fin 3))
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ev (Pi.single a 1) (Pi.single b 1) (matrixTable M) = matrixTable M (a, b) := by
  rw [ev_apply, sum_eq_single (a, b)]
  · simp
  · rintro ⟨c, d⟩ _ hne
    by_cases hc : c = a
    · subst hc
      have hd : d ≠ b := fun h => hne (by rw [h])
      simp [hd]
    · simp [hc]
  · intro h
    exact absurd (mem_univ _) h

private theorem form_unitaryGen_basis (a b c d c' d' : Option (Fin 3)) :
    form (unitaryGen (pauli a ⊗ₖ pauli b)) (Pi.single c' 1) (Pi.single d' 1)
      (Pi.single c 1) (Pi.single d 1) =
      (((1 / 4 : ℝ) : ℂ) * Complex.I *
        ((pauli c' ⊗ₖ pauli d') *
          ((pauli a ⊗ₖ pauli b) * (pauli c ⊗ₖ pauli d) -
            (pauli c ⊗ₖ pauli d) * (pauli a ⊗ₖ pauli b))).trace).re := by
  rw [form_apply]
  change ev (Pi.single c' 1) (Pi.single d' 1)
    (matrixTable (Complex.I • ((pauli a ⊗ₖ pauli b) * tableMatrix (tens (Pi.single c 1)
      (Pi.single d 1)) - tableMatrix (tens (Pi.single c 1) (Pi.single d 1)) *
      (pauli a ⊗ₖ pauli b)))) = _
  rw [ev_matrixTable_basis, tableMatrix_tens_basis]
  simp only [matrixTable, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, trace_smul,
    smul_eq_mul]
  congr 2
  ring

private theorem one_eq_single : (one : Row (Fin 3)) = Pi.single none 1 := by
  ext o; rcases o with _ | k <;> simp [one]

private theorem hat_eq_sum_single (u : E 3) :
    hat u = ∑ a : Fin 3, u a • (Pi.single (some a) (1 : ℝ) : Row (Fin 3)) := by
  ext o
  rcases o with _ | k
  · simp [hat, Finset.sum_apply]
  · simp [hat, Finset.sum_apply, Pi.single_apply]

private theorem form_unitaryGen_left (i : Fin 3) :
    TurnsLeft (form (unitaryGen (pauli (some i) ⊗ₖ pauli none)))
      (crossMap ((-2 : ℝ) • axis i)) := by
  have hrow : ∀ (c' d' c d : Option (Fin 3)),
      form (unitaryGen (pauli (some i) ⊗ₖ pauli none)) (Pi.single c' 1) (Pi.single d' 1)
        (Pi.single c 1) (Pi.single d 1) =
        match c', c with
        | some a, some b =>
            (if d' = d then 1 else 0) * (-2 * cross3 (axis i) (axis b) a)
        | _, _ => 0 := by
    intro c' d' c d
    rw [form_unitaryGen_basis]
    have hcomm : (pauli (some i) ⊗ₖ pauli none) * (pauli c ⊗ₖ pauli d) -
        (pauli c ⊗ₖ pauli d) * (pauli (some i) ⊗ₖ pauli none) =
        (pauli (some i) * pauli c - pauli c * pauli (some i)) ⊗ₖ pauli d := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
      ext ⟨r1, r2⟩ ⟨s1, s2⟩
      simp only [Matrix.sub_apply, kroneckerMap_apply, show pauli none = 1 from rfl,
        Matrix.one_mul, Matrix.mul_one]
      ring
    rw [hcomm, ← mul_kronecker_mul, trace_kronecker, pauli_mul_trace d' d]
    rcases c with _ | b
    · simp [pauli]
    · rcases c' with _ | a
      · simp only [show pauli none = 1 from rfl, Matrix.one_mul, trace_sub,
          trace_mul_comm (pauli (some i)), sub_self, zero_mul, mul_zero, Complex.zero_re]
      · have hpc := congrArg (fun M => (pauli (some a) * M).trace) (pauli_comm_eq i b)
        simp only [Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, smul_eq_mul] at hpc
        have hsum : ∑ k : Fin 3, ((cross3 (axis i) (axis b) k : ℝ) : ℂ) *
            (pauli (some a) * pauli (some k)).trace =
            ((cross3 (axis i) (axis b) a : ℝ) : ℂ) * 2 := by
          rw [sum_eq_single a]
          · rw [pauli_mul_trace, ite_eq_left rfl]
          · intro k _ hka
            rw [pauli_mul_trace, ite_eq_right (by simpa using hka.symm), mul_zero]
          · intro ha
            exact absurd (mem_univ a) ha
        rw [hsum] at hpc
        have hre : ((1 / 4 : ℝ) : ℂ) * Complex.I *
            ((pauli (some a) * (pauli (some i) * pauli (some b) -
              pauli (some b) * pauli (some i))).trace * (if d' = d then (2 : ℂ) else 0)) =
            ((if d' = d then (1 : ℝ) else 0) * (-2 * cross3 (axis i) (axis b) a) : ℝ) := by
          have h1 : Complex.I * (pauli (some a) * (pauli (some i) * pauli (some b) -
              pauli (some b) * pauli (some i))).trace =
              (-2 : ℂ) * (((cross3 (axis i) (axis b) a : ℝ) : ℂ) * 2) := hpc
          by_cases hdd : d' = d
          · rw [ite_eq_left hdd, ite_eq_left hdd]
            calc ((1 / 4 : ℝ) : ℂ) * Complex.I *
                ((pauli (some a) * (pauli (some i) * pauli (some b) -
                  pauli (some b) * pauli (some i))).trace * 2)
                = ((1 / 4 : ℝ) : ℂ) * (Complex.I * (pauli (some a) *
                    (pauli (some i) * pauli (some b) - pauli (some b) * pauli (some i))).trace) *
                    2 := by ring
              _ = ((1 / 4 : ℝ) : ℂ) * ((-2 : ℂ) * (((cross3 (axis i) (axis b) a : ℝ) : ℂ) * 2)) *
                    2 := by rw [h1]
              _ = _ := by push_cast; ring
          · rw [ite_eq_right hdd, ite_eq_right hdd]
            simp
        rw [hre, Complex.ofReal_re]
  have hinner : ∀ u x : E 3,
      ∑ b : Fin 3, x b * ∑ a : Fin 3, u a * (-2 * cross3 (axis i) (axis b) a) =
        inner ℝ u (crossMap ((-2 : ℝ) • axis i) x) := fun u x => by
    simp only [crossMap, LinearMap.coe_mk, AddHom.coe_mk, cross3_smul_left, inner_smul_right,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    fin_cases i <;> (simp [cross3]; ring)
  have hexp : ∀ r : Row (Fin 3), r = ∑ o : Option (Fin 3), r o • Pi.single o 1 := fun r => by
    ext o; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun η ζ θ => ?_, fun ξ η θ => ?_, fun u x => ?_, fun u x y => ?_, fun u v x => ?_,
    fun u v x y => ?_⟩
  · rw [one_eq_single, hexp η, hexp ζ, hexp θ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      mul_zero, sum_const_zero]
  · rw [one_eq_single, hexp ξ, hexp η, hexp θ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow]
    refine sum_eq_zero fun c' _ => ?_
    rcases c' with _ | a <;> simp
  · rw [hat_eq_sum_single u, one_eq_single, hat_eq_sum_single x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      ite_true, one_mul]
    exact hinner u x
  · rw [hat_eq_sum_single u, one_eq_single, hat_eq_sum_single x, hat_eq_sum_single y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      reduceCtorEq, ite_false, zero_mul, mul_zero, sum_const_zero]
  · rw [hat_eq_sum_single u, hat_eq_sum_single v, hat_eq_sum_single x, one_eq_single]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      reduceCtorEq, ite_false, zero_mul, mul_zero, sum_const_zero]
  · rw [hat_eq_sum_single u, hat_eq_sum_single v, hat_eq_sum_single x, hat_eq_sum_single y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      Option.some.injEq]
    have hcol : ∀ b' b : Fin 3,
        ∑ a' : Fin 3, v a' * ∑ a : Fin 3, u a *
          ((if a' = b' then (1 : ℝ) else 0) * (-2 * cross3 (axis i) (axis b) a)) =
        v b' * ∑ a : Fin 3, u a * (-2 * cross3 (axis i) (axis b) a) := fun b' b => by
      rw [sum_eq_single b']
      · simp
      · intro a' _ ha'; simp [ha']
      · intro h; exact absurd (mem_univ b') h
    simp only [hcol]
    have hvy : inner ℝ v y = ∑ b' : Fin 3, y b' * v b' := by
      rw [PiLp.inner_apply]; exact sum_congr rfl fun b' _ => by simp
    rw [hvy, mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    rw [← hinner u x, sum_mul, mul_sum]
    exact sum_congr rfl fun b _ => by ring

private theorem form_unitaryGen_right (j : Fin 3) :
    TurnsLeft (form (unitaryGen (pauli none ⊗ₖ pauli (some j)))).swap
      (crossMap ((-2 : ℝ) • axis j)) := by
  have hrow : ∀ (c' d' c d : Option (Fin 3)),
      form (unitaryGen (pauli none ⊗ₖ pauli (some j))) (Pi.single c' 1) (Pi.single d' 1)
        (Pi.single c 1) (Pi.single d 1) =
        match d', d with
        | some a, some b =>
            (if c' = c then 1 else 0) * (-2 * cross3 (axis j) (axis b) a)
        | _, _ => 0 := by
    intro c' d' c d
    rw [form_unitaryGen_basis]
    have hcomm : (pauli none ⊗ₖ pauli (some j)) * (pauli c ⊗ₖ pauli d) -
        (pauli c ⊗ₖ pauli d) * (pauli none ⊗ₖ pauli (some j)) =
        pauli c ⊗ₖ (pauli (some j) * pauli d - pauli d * pauli (some j)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
      ext ⟨r1, r2⟩ ⟨s1, s2⟩
      simp only [Matrix.sub_apply, kroneckerMap_apply, show pauli none = 1 from rfl,
        Matrix.one_mul, Matrix.mul_one]
      ring
    rw [hcomm, ← mul_kronecker_mul, trace_kronecker, pauli_mul_trace c' c]
    rcases d with _ | b
    · simp [pauli]
    · rcases d' with _ | a
      · simp only [show pauli none = 1 from rfl, Matrix.one_mul, trace_sub,
          trace_mul_comm (pauli (some j)), sub_self, mul_zero, Complex.zero_re]
      · have hpc := congrArg (fun M => (pauli (some a) * M).trace) (pauli_comm_eq j b)
        simp only [Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, smul_eq_mul] at hpc
        have hsum : ∑ k : Fin 3, ((cross3 (axis j) (axis b) k : ℝ) : ℂ) *
            (pauli (some a) * pauli (some k)).trace =
            ((cross3 (axis j) (axis b) a : ℝ) : ℂ) * 2 := by
          rw [sum_eq_single a]
          · rw [pauli_mul_trace, ite_eq_left rfl]
          · intro k _ hka
            rw [pauli_mul_trace, ite_eq_right (by simpa using hka.symm), mul_zero]
          · intro ha
            exact absurd (mem_univ a) ha
        rw [hsum] at hpc
        have hre : ((1 / 4 : ℝ) : ℂ) * Complex.I *
            ((if c' = c then (2 : ℂ) else 0) *
              (pauli (some a) * (pauli (some j) * pauli (some b) -
                pauli (some b) * pauli (some j))).trace) =
            ((if c' = c then (1 : ℝ) else 0) * (-2 * cross3 (axis j) (axis b) a) : ℝ) := by
          have h1 : Complex.I * (pauli (some a) * (pauli (some j) * pauli (some b) -
              pauli (some b) * pauli (some j))).trace =
              (-2 : ℂ) * (((cross3 (axis j) (axis b) a : ℝ) : ℂ) * 2) := hpc
          by_cases hcc : c' = c
          · rw [ite_eq_left hcc, ite_eq_left hcc]
            calc ((1 / 4 : ℝ) : ℂ) * Complex.I *
                (2 * (pauli (some a) * (pauli (some j) * pauli (some b) -
                  pauli (some b) * pauli (some j))).trace)
                = ((1 / 4 : ℝ) : ℂ) * (Complex.I * (pauli (some a) *
                    (pauli (some j) * pauli (some b) - pauli (some b) * pauli (some j))).trace) *
                    2 := by ring
              _ = ((1 / 4 : ℝ) : ℂ) * ((-2 : ℂ) * (((cross3 (axis j) (axis b) a : ℝ) : ℂ) * 2)) *
                    2 := by rw [h1]
              _ = _ := by push_cast; ring
          · rw [ite_eq_right hcc, ite_eq_right hcc]
            simp
        rw [hre, Complex.ofReal_re]
  have hinner : ∀ u x : E 3,
      ∑ b : Fin 3, x b * ∑ a : Fin 3, u a * (-2 * cross3 (axis j) (axis b) a) =
        inner ℝ u (crossMap ((-2 : ℝ) • axis j) x) := fun u x => by
    simp only [crossMap, LinearMap.coe_mk, AddHom.coe_mk, cross3_smul_left, inner_smul_right,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    fin_cases j <;> (simp [cross3]; ring)
  have hexp : ∀ r : Row (Fin 3), r = ∑ o : Option (Fin 3), r o • Pi.single o 1 := fun r => by
    ext o; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun η ζ θ => ?_, fun ξ η θ => ?_, fun u x => ?_, fun u x y => ?_, fun u v x => ?_,
    fun u v x y => ?_⟩
  · change form (unitaryGen (pauli none ⊗ₖ pauli (some j))) η one θ ζ = 0
    rw [one_eq_single, hexp η, hexp θ, hexp ζ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      mul_zero, sum_const_zero]
  · change form (unitaryGen (pauli none ⊗ₖ pauli (some j))) η ξ θ one = 0
    rw [one_eq_single, hexp η, hexp ξ, hexp θ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow]
    refine sum_eq_zero fun c' _ => mul_eq_zero_of_right _ (sum_eq_zero fun d' _ => ?_)
    rcases d' with _ | a <;> simp
  · change form (unitaryGen (pauli none ⊗ₖ pauli (some j))) one (hat u) one (hat x) = _
    rw [one_eq_single, hat_eq_sum_single u, hat_eq_sum_single x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      ite_true, one_mul]
    exact hinner u x
  · change form (unitaryGen (pauli none ⊗ₖ pauli (some j))) one (hat u) (hat y) (hat x) = 0
    rw [one_eq_single, hat_eq_sum_single u, hat_eq_sum_single y, hat_eq_sum_single x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      reduceCtorEq, ite_false, zero_mul, mul_zero, sum_const_zero]
  · change form (unitaryGen (pauli none ⊗ₖ pauli (some j))) (hat v) (hat u) one (hat x) = 0
    rw [hat_eq_sum_single v, hat_eq_sum_single u, one_eq_single, hat_eq_sum_single x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      reduceCtorEq, ite_false, zero_mul, mul_zero, sum_const_zero]
  · change form (unitaryGen (pauli none ⊗ₖ pauli (some j))) (hat v) (hat u) (hat y) (hat x) = _
    rw [hat_eq_sum_single v, hat_eq_sum_single u, hat_eq_sum_single y, hat_eq_sum_single x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrow,
      Option.some.injEq]
    have hcol : ∀ b b' a : Fin 3,
        ∑ a' : Fin 3, v a' *
          ((if a' = b' then (1 : ℝ) else 0) * (-2 * cross3 (axis j) (axis b) a)) =
        v b' * (-2 * cross3 (axis j) (axis b) a) := fun b b' a => by
      rw [sum_eq_single b']
      · simp
      · intro a' _ ha'; simp [ha']
      · intro h; exact absurd (mem_univ b') h
    simp only [hcol]
    have hvy : inner ℝ v y = ∑ b' : Fin 3, y b' * v b' := by
      rw [PiLp.inner_apply]; exact sum_congr rfl fun b' _ => by simp
    rw [← hinner u x, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [hvy]
    conv_lhs => rw [mul_sum]
    conv_rhs => rw [mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    conv_lhs => rw [mul_sum, mul_sum]
    conv_rhs => rw [mul_sum, sum_mul]
    exact sum_congr rfl fun a _ => by ring

private theorem pauli_comm_trace (k : Fin 3) (x' x : Option (Fin 3)) :
    Complex.I * (pauli x' * (pauli (some k) * pauli x - pauli x * pauli (some k))).trace =
      x'.elim 0 fun a => x.elim 0 fun b => (-4 : ℂ) * (cross3 (axis k) (axis b) a : ℝ) := by
  rcases x with _ | b
  · rcases x' with _ | a <;> simp [pauli]
  · rcases x' with _ | a
    · simp [show pauli none = 1 from rfl, trace_sub, trace_mul_comm (pauli (some k))]
    · have hpc := congrArg (fun M => (pauli (some a) * M).trace) (pauli_comm_eq k b)
      simp only [Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, smul_eq_mul] at hpc
      have hsum : ∑ l : Fin 3, ((cross3 (axis k) (axis b) l : ℝ) : ℂ) *
          (pauli (some a) * pauli (some l)).trace =
          ((cross3 (axis k) (axis b) a : ℝ) : ℂ) * 2 := by
        rw [sum_eq_single a]
        · rw [pauli_mul_trace, ite_eq_left rfl]
        · intro l _ hla
          rw [pauli_mul_trace, ite_eq_right (by simpa using hla.symm), mul_zero]
        · intro ha
          exact absurd (mem_univ a) ha
      rw [hsum] at hpc
      calc Complex.I * (pauli (some a) * (pauli (some k) * pauli (some b) -
            pauli (some b) * pauli (some k))).trace
          = (-2 : ℂ) * (((cross3 (axis k) (axis b) a : ℝ) : ℂ) * 2) := hpc
        _ = (-4 : ℂ) * ((cross3 (axis k) (axis b) a : ℝ) : ℂ) := by ring

private theorem pauli_anticomm_trace (k : Fin 3) (x' x : Option (Fin 3)) :
    (pauli x' * (pauli (some k) * pauli x + pauli x * pauli (some k))).trace =
      x'.elim (x.elim 0 fun b => if b = k then 4 else 0)
        fun a => x.elim (if a = k then 4 else 0) fun _ => 0 := by
  rcases x with _ | b
  · rcases x' with _ | a
    · have ht : (pauli none * pauli (some k)).trace = 0 := pauli_mul_trace none (some k)
      have ht' : (pauli (some k)).trace = 0 := by simpa [show pauli none = 1 from rfl] using ht
      simp [show pauli none = 1 from rfl, trace_add, ht']
    · have heq : pauli (some k) * pauli none + pauli none * pauli (some k) =
          (2 : ℂ) • pauli (some k) := by
        simp only [show pauli none = 1 from rfl, Matrix.mul_one, Matrix.one_mul, two_smul]
      rw [heq, Matrix.mul_smul, trace_smul, smul_eq_mul, pauli_mul_trace]
      by_cases hak : a = k
      · subst hak
        simp only [ite_true, Option.elim]
        norm_num
      · simp [hak]
  · rw [pauli_anticomm_eq]
    by_cases hkb : k = b
    · subst hkb
      simp only [ite_true, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
      rcases x' with _ | a
      · simp only [show pauli none = 1 from rfl, trace_one, Fintype.card_fin, Nat.cast_ofNat,
          Option.elim, ite_true]
        norm_num
      · have ht : (pauli none * pauli (some a)).trace = 0 := pauli_mul_trace none (some a)
        have ht' : (pauli (some a)).trace = 0 := by simpa [show pauli none = 1 from rfl] using ht
        rw [ht', mul_zero]
        rfl
    · simp only [ite_eq_right hkb, Matrix.mul_zero, trace_zero]
      rcases x' with _ | a
      · simp [Ne.symm hkb]
      · rfl

private theorem form_unitaryGen_pair_basis (i j : Fin 3) (c' d' c d : Option (Fin 3)) :
    form (unitaryGen (pauli (some i) ⊗ₖ pauli (some j))) (Pi.single c' 1) (Pi.single d' 1)
      (Pi.single c 1) (Pi.single d 1) =
      c'.elim
        (d'.elim 0 fun b' => c.elim 0 fun a => d.elim 0 fun b =>
          if a = i then -2 * cross3 (axis j) (axis b) b' else 0)
        fun a' =>
          d'.elim
            (c.elim 0 fun a => d.elim 0 fun b =>
              if b = j then -2 * cross3 (axis i) (axis a) a' else 0)
            fun b' =>
              c.elim
                (d.elim 0 fun b => if a' = i then -2 * cross3 (axis j) (axis b) b' else 0)
                fun a =>
                  d.elim (if b' = j then -2 * cross3 (axis i) (axis a) a' else 0) fun _ => 0 := by
  rw [form_unitaryGen_basis]
  have hkd := kronecker_comm_decomp (pauli (some i)) (pauli (some j)) (pauli c) (pauli d)
  have hcomm : (pauli (some i) ⊗ₖ pauli (some j)) * (pauli c ⊗ₖ pauli d) -
      (pauli c ⊗ₖ pauli d) * (pauli (some i) ⊗ₖ pauli (some j)) =
      ((1 / 2 : ℝ) : ℂ) •
        ((pauli (some i) * pauli c - pauli c * pauli (some i)) ⊗ₖ
            (pauli (some j) * pauli d + pauli d * pauli (some j)) +
          (pauli (some i) * pauli c + pauli c * pauli (some i)) ⊗ₖ
            (pauli (some j) * pauli d - pauli d * pauli (some j))) := by
    rw [← hkd, smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by push_cast; ring, one_smul]
  rw [hcomm, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add, ← mul_kronecker_mul,
    ← mul_kronecker_mul, trace_kronecker, trace_kronecker]
  have hlhs : ((1 / 4 : ℝ) : ℂ) * Complex.I *
      (((1 / 2 : ℝ) : ℂ) •
        ((pauli c' * (pauli (some i) * pauli c - pauli c * pauli (some i))).trace *
            (pauli d' * (pauli (some j) * pauli d + pauli d * pauli (some j))).trace +
          (pauli c' * (pauli (some i) * pauli c + pauli c * pauli (some i))).trace *
            (pauli d' * (pauli (some j) * pauli d - pauli d * pauli (some j))).trace)) =
      ((1 / 8 : ℝ) : ℂ) *
        ((Complex.I * (pauli c' * (pauli (some i) * pauli c - pauli c * pauli (some i))).trace) *
            (pauli d' * (pauli (some j) * pauli d + pauli d * pauli (some j))).trace +
          (pauli c' * (pauli (some i) * pauli c + pauli c * pauli (some i))).trace *
            (Complex.I * (pauli d' * (pauli (some j) * pauli d -
              pauli d * pauli (some j))).trace)) := by
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [hlhs, pauli_comm_trace i c' c, pauli_anticomm_trace j d' d,
    pauli_anticomm_trace i c' c, pauli_comm_trace j d' d]
  have hc1 : ∀ x : ℝ, (((1 / 8 : ℝ) : ℂ) * ((-4 : ℂ) * (x : ℂ) * 4)).re = -2 * x := fun x => by
    have e : ((1 / 8 : ℝ) : ℂ) * ((-4 : ℂ) * (x : ℂ) * 4) = ((-2 * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.ofReal_re]
  have hc2 : ∀ x : ℝ, (((1 / 8 : ℝ) : ℂ) * (4 * ((-4 : ℂ) * (x : ℂ)))).re = -2 * x := fun x => by
    have e : ((1 / 8 : ℝ) : ℂ) * (4 * ((-4 : ℂ) * (x : ℂ))) = ((-2 * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.ofReal_re]
  have hcase1 : ∀ (P : Prop) [Decidable P] (x : ℝ),
      (((1 / 8 : ℝ) : ℂ) * ((-4 : ℂ) * (x : ℂ) * (if P then (4 : ℂ) else 0) + 0 * 0)).re =
        if P then -2 * x else 0 := fun P _ x => by
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left hP, mul_zero, add_zero, hc1]
    · rw [ite_eq_right hP, ite_eq_right hP]; simp
  have hcase2 : ∀ (P : Prop) [Decidable P] (x : ℝ),
      (((1 / 8 : ℝ) : ℂ) * (0 * 0 + (if P then (4 : ℂ) else 0) * ((-4 : ℂ) * (x : ℂ)))).re =
        if P then -2 * x else 0 := fun P _ x => by
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left hP, zero_mul, zero_add, hc2]
    · rw [ite_eq_right hP, ite_eq_right hP]; simp
  rcases c' with _ | a' <;> rcases d' with _ | b' <;> rcases c with _ | a <;>
    rcases d with _ | b <;> dsimp only [Option.elim]
  all_goals first | rw [hcase1] | rw [hcase2] | simp

private theorem form_unitaryGen_pair (i j : Fin 3) (ξ η ζ θ : Row (Fin 3)) :
    form (unitaryGen (pauli (some i) ⊗ₖ pauli (some j))) ξ η ζ θ =
      (-2 : ℝ) * (
        (η none * inner ℝ (axis j) (space θ) + inner ℝ (axis j) (space η) * θ none) *
          inner ℝ (space ξ) (cross3 (axis i) (space ζ)) +
        (ξ none * inner ℝ (axis i) (space ζ) + inner ℝ (axis i) (space ξ) * ζ none) *
          inner ℝ (space η) (cross3 (axis j) (space θ))) := by
  have hinner : ∀ (k : Fin 3) (u x : E 3),
      ∑ b : Fin 3, x b * ∑ a : Fin 3, u a * (-2 * cross3 (axis k) (axis b) a) =
        -2 * inner ℝ u (cross3 (axis k) x) := fun k u x => by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    fin_cases k <;> (simp [cross3]; ring)
  have h_snss : ∀ u x y : E 3,
      form (unitaryGen (pauli (some i) ⊗ₖ pauli (some j))) (hat u) one (hat x) (hat y) =
        -2 * inner ℝ (axis j) y * inner ℝ u (cross3 (axis i) x) := fun u x y => by
    rw [hat_eq_sum_single u, one_eq_single, hat_eq_sum_single x, hat_eq_sum_single y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      form_unitaryGen_pair_basis, Option.elim]
    rw [sum_eq_single j]
    · simp only [ite_true]
      rw [inner_axis, hinner i u x]
      ring
    · intro b _ hbj; simp [hbj]
    · intro h; exact absurd (mem_univ j) h
  have h_sssn : ∀ u v x : E 3,
      form (unitaryGen (pauli (some i) ⊗ₖ pauli (some j))) (hat u) (hat v) (hat x) one =
        -2 * inner ℝ (axis j) v * inner ℝ u (cross3 (axis i) x) := fun u v x => by
    rw [hat_eq_sum_single u, hat_eq_sum_single v, hat_eq_sum_single x, one_eq_single]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      form_unitaryGen_pair_basis, Option.elim]
    have hsum : ∀ a : Fin 3,
        ∑ b' : Fin 3, v b' * ∑ a' : Fin 3, u a' *
          (if b' = j then -2 * cross3 (axis i) (axis a) a' else 0) =
        v j * ∑ a' : Fin 3, u a' * (-2 * cross3 (axis i) (axis a) a') := fun a => by
      rw [sum_eq_single j]
      · simp
      · intro b' _ hbj; simp [hbj]
      · intro h; exact absurd (mem_univ j) h
    simp only [hsum]
    rw [inner_axis,
      show -2 * v j * inner ℝ u (cross3 (axis i) x) = v j * (-2 * inner ℝ u (cross3 (axis i) x)) by
        ring,
      ← hinner i u x, mul_sum]
    refine sum_congr rfl fun a _ => by ring
  have h_nsss : ∀ v x y : E 3,
      form (unitaryGen (pauli (some i) ⊗ₖ pauli (some j))) one (hat v) (hat x) (hat y) =
        -2 * inner ℝ (axis i) x * inner ℝ v (cross3 (axis j) y) := fun v x y => by
    rw [one_eq_single, hat_eq_sum_single v, hat_eq_sum_single x, hat_eq_sum_single y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      form_unitaryGen_pair_basis, Option.elim]
    have hsum : ∀ b : Fin 3,
        ∑ a : Fin 3, x a * ∑ b' : Fin 3, v b' *
          (if a = i then -2 * cross3 (axis j) (axis b) b' else 0) =
        x i * ∑ b' : Fin 3, v b' * (-2 * cross3 (axis j) (axis b) b') := fun b => by
      rw [sum_eq_single i]
      · simp
      · intro a _ hai; simp [hai]
      · intro h; exact absurd (mem_univ i) h
    simp only [hsum]
    rw [inner_axis,
      show -2 * x i * inner ℝ v (cross3 (axis j) y) = x i * (-2 * inner ℝ v (cross3 (axis j) y)) by
        ring,
      ← hinner j v y, mul_sum]
    refine sum_congr rfl fun b _ => by ring
  have h_ssns : ∀ u v y : E 3,
      form (unitaryGen (pauli (some i) ⊗ₖ pauli (some j))) (hat u) (hat v) one (hat y) =
        -2 * inner ℝ (axis i) u * inner ℝ v (cross3 (axis j) y) := fun u v y => by
    rw [hat_eq_sum_single u, hat_eq_sum_single v, one_eq_single, hat_eq_sum_single y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      form_unitaryGen_pair_basis, Option.elim]
    have hsum : ∀ b b' : Fin 3,
        ∑ a' : Fin 3, u a' * (if a' = i then -2 * cross3 (axis j) (axis b) b' else 0) =
          u i * (-2 * cross3 (axis j) (axis b) b') := fun b b' => by
      rw [sum_eq_single i]
      · simp
      · intro a' _ hai; simp [hai]
      · intro h; exact absurd (mem_univ i) h
    simp only [hsum]
    rw [inner_axis,
      show -2 * u i * inner ℝ v (cross3 (axis j) y) = u i * (-2 * inner ℝ v (cross3 (axis j) y)) by
        ring,
      ← hinner j v y, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    conv_lhs => rw [mul_sum]
    conv_rhs => rw [mul_sum, mul_sum]
    exact sum_congr rfl fun b' _ => by ring
  have hzero : ∀ (c' d' c d : Row (Fin 3)),
      (c' = one ∧ d' = one) ∨ (c = one ∧ d = one) ∨ (c' = one ∧ c = one) ∨
        (d' = one ∧ d = one) ∨ (c' = one ∧ d = one) ∨ (d' = one ∧ c = one) ∨
        (∃ u v x y : E 3, c' = hat u ∧ d' = hat v ∧ c = hat x ∧ d = hat y) →
      form (unitaryGen (pauli (some i) ⊗ₖ pauli (some j))) c' d' c d = 0 := by
    intro c' d' c d hcase
    have hexp : ∀ r : Row (Fin 3), r = ∑ o : Option (Fin 3), r o • Pi.single o 1 := fun r => by
      ext o; simp [Finset.sum_apply, Pi.single_apply]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨u, v, x, y, rfl, rfl, rfl, rfl⟩
    · rw [one_eq_single, hexp c, hexp d]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        form_unitaryGen_pair_basis]
      refine sum_eq_zero fun o₁ _ => mul_eq_zero_of_right _ (sum_eq_zero fun o₂ _ => ?_)
      rcases o₁ with _ | _ <;> rcases o₂ with _ | _ <;> simp
    · rw [one_eq_single, hexp c', hexp d']
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        form_unitaryGen_pair_basis]
      refine sum_eq_zero fun o₁ _ => mul_eq_zero_of_right _ (sum_eq_zero fun o₂ _ => ?_)
      rcases o₁ with _ | _ <;> rcases o₂ with _ | _ <;> simp
    · rw [one_eq_single, hexp d', hexp d]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        form_unitaryGen_pair_basis]
      refine sum_eq_zero fun o₁ _ => mul_eq_zero_of_right _ (sum_eq_zero fun o₂ _ => ?_)
      rcases o₁ with _ | _ <;> rcases o₂ with _ | _ <;> simp
    · rw [one_eq_single, hexp c', hexp c]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        form_unitaryGen_pair_basis]
      refine sum_eq_zero fun o₁ _ => mul_eq_zero_of_right _ (sum_eq_zero fun o₂ _ => ?_)
      rcases o₁ with _ | _ <;> rcases o₂ with _ | _ <;> simp
    · rw [one_eq_single, hexp d', hexp c]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        form_unitaryGen_pair_basis]
      refine sum_eq_zero fun o₁ _ => mul_eq_zero_of_right _ (sum_eq_zero fun o₂ _ => ?_)
      rcases o₁ with _ | _ <;> rcases o₂ with _ | _ <;> simp
    · rw [one_eq_single, hexp c', hexp d]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        form_unitaryGen_pair_basis]
      refine sum_eq_zero fun o₁ _ => mul_eq_zero_of_right _ (sum_eq_zero fun o₂ _ => ?_)
      rcases o₁ with _ | _ <;> rcases o₂ with _ | _ <;> simp
    · rw [hat_eq_sum_single u, hat_eq_sum_single v, hat_eq_sum_single x, hat_eq_sum_single y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        form_unitaryGen_pair_basis, Option.elim, mul_zero, sum_const_zero]
  conv_lhs => rw [row_eq ξ, row_eq η, row_eq ζ, row_eq θ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h_snss, h_sssn, h_nsss, h_ssns,
    hzero one one _ _ (Or.inl ⟨rfl, rfl⟩),
    hzero _ _ one one (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    hzero one _ one _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    hzero _ one _ one (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    hzero one _ _ one (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
    hzero _ one one _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))),
    hzero (hat (space ξ)) (hat (space η)) (hat (space ζ)) (hat (space θ))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨space ξ, space η, space ζ, space θ, rfl, rfl, rfl, rfl⟩))))))]
  ring

private theorem flowAlgebra_eq_of_blocks {G : Set (FourForm (Fin 3))} (hG : FlowAlgebra G)
    {q : FourForm (Fin 3)} (hq : q ∈ G) (i j : Fin 3) (s : ℝ)
    (hLrot : ∀ u x, q (hat u) one (hat x) one = 0)
    (hRrot : ∀ v y, q one (hat v) one (hat y) = 0)
    (hLcoup : ∀ u x y, q (hat u) one (hat x) (hat y) =
      inner ℝ (axis j) y * inner ℝ u (cross3 (axis i) x))
    (hRcoup : ∀ v x y, q one (hat v) (hat x) (hat y) =
      s * inner ℝ (axis i) x * inner ℝ v (cross3 (axis j) y))
    (ξ η ζ θ : Row (Fin 3)) :
    q ξ η ζ θ =
      (η none * inner ℝ (axis j) (space θ) + inner ℝ (axis j) (space η) * θ none) *
        inner ℝ (space ξ) (cross3 (axis i) (space ζ)) +
      s * (ξ none * inner ℝ (axis i) (space ζ) + inner ℝ (axis i) (space ξ) * ζ none) *
        inner ℝ (space η) (cross3 (axis j) (space θ)) := by
  obtain ⟨q₂, h⟩ := hG.chances q hq
  have a := h.total_zero (space ζ) (space θ)
  have b := h.right_all (space ξ) (space ζ) (space η)
  have b' := (h.right_all (space ξ) (space ζ) (space θ)).2.1
  have c := h.left_all (space η) (space ξ) (space θ)
  have c' := (h.left_all 0 (space ξ) (space η)).2.2.2.1
  have d := hG.split hq (space ξ) (space η) (space ζ) (space θ)
  conv_lhs => rw [row_eq ξ, row_eq η, row_eq ζ, row_eq θ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, a,
    b.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.2, c.2.1, c.2.2.2.1, c', c.2.2.2.2.2.2, d,
    hLrot, hRrot, hLcoup, hRcoup]
  ring

private noncomputable def flipSecondYCLM : Table (Fin 3) →L[ℝ] Table (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := flipSecondY
      map_add' := fun w₁ w₂ => by
        funext p; simp only [flipSecondY, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c w => by
        funext p; simp only [flipSecondY, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

private theorem flipSecondYCLM_mul_self : flipSecondYCLM * flipSecondYCLM = 1 := by
  ext w p
  exact congrFun (flipSecondY_involutive w) p

private theorem keeps_flipSecondY_image {K : Set (Table (Fin 3))}
    {X : Table (Fin 3) →L[ℝ] Table (Fin 3)} (hX : Keeps K X) :
    Keeps (flipSecondY '' K) (flipSecondYCLM * X * flipSecondYCLM) := by
  let _ : NormedAlgebra ℚ (Table (Fin 3) →L[ℝ] Table (Fin 3)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let u : (Table (Fin 3) →L[ℝ] Table (Fin 3))ˣ :=
    ⟨flipSecondYCLM, flipSecondYCLM, flipSecondYCLM_mul_self, flipSecondYCLM_mul_self⟩
  rintro t _ ⟨w, hw, rfl⟩
  have e : t • (flipSecondYCLM * X * flipSecondYCLM) = u * (t • X) * ↑u⁻¹ := by
    simp [u, mul_assoc]
  rw [e, exp_units_conj]
  refine ⟨exp (t • X) w, hX t w hw, ?_⟩
  symm
  change flipSecondY (exp (t • X) (flipSecondY (flipSecondY w))) = flipSecondY (exp (t • X) w)
  rw [flipSecondY_involutive]

private noncomputable def flipRowY (ζ : Row (Fin 3)) : Row (Fin 3) :=
  fun o => if o = some (1 : Fin 3) then -ζ o else ζ o

private theorem flipSecondY_tens (ζ θ : Row (Fin 3)) :
    flipSecondY (tens ζ θ) = tens ζ (flipRowY θ) := by
  funext p
  simp only [flipSecondY, flipRowY, tens, LinearMap.mk₂_apply]
  split_ifs <;> ring

private theorem ev_flipSecondY (ξ η : Row (Fin 3)) (w : Table (Fin 3)) :
    ev ξ η (flipSecondY w) = ev ξ (flipRowY η) w := by
  simp only [ev_apply, flipSecondY, flipRowY]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

private theorem form_smul (c : ℝ) (X : Table (Fin 3) →L[ℝ] Table (Fin 3))
    (ξ η ζ θ : Row (Fin 3)) :
    form (c • X) ξ η ζ θ = c * form X ξ η ζ θ := by
  simp [form_apply]

private theorem form_conj_flipSecondY (X : Table (Fin 3) →L[ℝ] Table (Fin 3))
    (ξ η ζ θ : Row (Fin 3)) :
    form (flipSecondYCLM * X * flipSecondYCLM) ξ η ζ θ =
      form X ξ (flipRowY η) ζ (flipRowY θ) := by
  simp only [form_apply]
  change ev ξ η (flipSecondY (X (flipSecondY (tens ζ θ)))) = _
  rw [ev_flipSecondY, flipSecondY_tens]

private theorem space_flipRowY (ζ : Row (Fin 3)) :
    space (flipRowY ζ) =
      WithLp.toLp 2 (fun i : Fin 3 => if i = 1 then -(space ζ i) else space ζ i) := by
  ext i
  fin_cases i <;> simp only [space_apply, flipRowY] <;> simp

private theorem cross3_flipY (j : Fin 3) (v y : E 3) :
    inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => if i = 1 then -v i else v i))
      (cross3 (axis j) (WithLp.toLp 2 (fun i : Fin 3 => if i = 1 then -y i else y i))) =
      -(if j = 1 then (-1 : ℝ) else 1) * inner ℝ v (cross3 (axis j) y) := by
  fin_cases j
  · simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp [cross3]; ring
  · simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp [cross3]
  · simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp [cross3]; ring

private theorem inner_axis_flipY (j : Fin 3) (v : E 3) :
    inner ℝ (axis j) (WithLp.toLp 2 (fun i : Fin 3 => if i = 1 then -v i else v i)) =
      (if j = 1 then (-1 : ℝ) else 1) * inner ℝ (axis j) v := by
  fin_cases j <;> simp [inner_axis]

private theorem exists_base_coupling {G : Set (FourForm (Fin 3))} (hG : FlowAlgebra G)
    (hl : Algebra.adjoin ℝ (leftTurns G) = ⊤)
    (hr : Algebra.adjoin ℝ (leftTurns (FourForm.swap ⁻¹' G)) = ⊤)
    (hint : ∃ q ∈ G, ∃ w x y : E 3,
      q (hat w) one (hat x) (hat y) ≠ 0 ∨ q one (hat w) (hat x) (hat y) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ q_base ∈ G,
      (∀ u x y, q_base (hat u) one (hat x) (hat y) =
        inner ℝ (axis 0) y * inner ℝ u (cross3 (axis 0) x)) ∧
      (∀ v x y, q_base one (hat v) (hat x) (hat y) =
        s * inner ℝ (axis 0) x * inner ℝ v (cross3 (axis 0) y)) := by
  have hfirst : ∃ q₀ ∈ G, ∃ u₀ x₀ y₀ : E 3, q₀ (hat u₀) one (hat x₀) (hat y₀) ≠ 0 := by
    obtain ⟨q₀, hq₀, w, x, y, hne⟩ := hint
    rcases hne with h1 | h2
    · exact ⟨q₀, hq₀, w, x, y, h1⟩
    · by_contra hno
      push Not at hno
      have h0 : ∀ u x' y', q₀.swap one (hat u) (hat y') (hat x') = 0 :=
        fun u x' y' => hno q₀ hq₀ u x' y'
      have := hG.swap.first_eq_zero (q := q₀.swap) (by simpa [swap_swap] using hq₀)
        (fun v x' y' => h0 v y' x') w y x
      exact h2 this
  obtain ⟨q₀, hq₀, u₀, x₀, y₀, h₀⟩ := hfirst
  have dirac : ∀ (g z : E 3), ∃ Z : Module.End ℝ (E 3),
      ∀ x, Z x = (inner ℝ g x : ℝ) • z := fun g z =>
    ⟨((innerSL ℝ g).toLinearMap).smulRight z, fun _ => rfl⟩
  let f : E 3 := axis 0
  have hf : ‖f‖ = 1 := by simp [f]
  obtain ⟨Z₁, hZ₁⟩ := dirac f y₀
  obtain ⟨r₁, hr₁, e₁, -⟩ := hG.swap.reaches_of_mem_adjoin (Z := Z₁)
    (by rw [hr]; exact Algebra.mem_top) q₀.swap (by simpa [swap_swap] using hq₀)
  let q₁ : FourForm (Fin 3) := r₁.swap
  have hq₁ : q₁ ∈ G := hr₁
  have e₁' : ∀ u x y, q₁ (hat u) one (hat x) (hat y) =
      inner ℝ f y * q₀ (hat u) one (hat x) (hat y₀) := fun u x y => by
    have := e₁ u y x
    simp only [hZ₁, FourForm.swap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  have hN : ∃ v x y, q₁ one (hat v) (hat x) (hat y) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hG.first_eq_zero hq₁ hcon u₀ x₀ f
    rw [e₁', real_inner_self_eq_norm_sq, hf] at this
    exact h₀ (by simpa using this)
  obtain ⟨v₁, x₁, y₁, h₁⟩ := hN
  let g : E 3 := axis 0
  have hg : ‖g‖ = 1 := by simp [g]
  obtain ⟨Z₂, hZ₂⟩ := dirac g x₁
  obtain ⟨q, hq, e₂, k₂⟩ := hG.reaches_of_mem_adjoin (Z := Z₂) (by rw [hl]; exact Algebra.mem_top)
    q₁ hq₁
  have hqN : ∀ v x y, q one (hat v) (hat x) (hat y) =
      inner ℝ g x * q₁ one (hat v) (hat x₁) (hat y) := fun v x y => by
    rw [e₂, hZ₂]; simp
  have hqM : ∀ u x y, q (hat u) one (hat x) (hat y) =
      inner ℝ f y * q (hat u) one (hat x) (hat f) := fun u x y => by
    have h0 := k₂ (y - (inner ℝ f y : ℝ) • f) (fun u x => by
      rw [e₁', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hf]; simp) u x
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at h0
    exact h0
  let m : E 3 := skewVec (FlowAlgebra.turnOf q f)
  let n : E 3 := skewVec (FlowAlgebra.turnOf q₁.swap x₁)
  have hm_eq : ∀ u x, q (hat u) one (hat x) (hat f) = inner ℝ u (cross3 m x) := fun u x => by
    have hsk : ∀ a b, inner ℝ (FlowAlgebra.turnOf q f a) b =
        -inner ℝ a (FlowAlgebra.turnOf q f b) := fun a b => by
      rw [real_inner_comm b, hG.alt_turnOf hq f b a, real_inner_comm]
    have e := skew_eq_crossMap (FlowAlgebra.turnOf q f) hsk
    rw [← FlowAlgebra.inner_turnOf, e]
    rfl
  have hn_eq : ∀ v y, q₁ one (hat v) (hat x₁) (hat y) = inner ℝ v (cross3 n y) := fun v y => by
    have hsk : ∀ a b, inner ℝ (FlowAlgebra.turnOf q₁.swap x₁ a) b =
        -inner ℝ a (FlowAlgebra.turnOf q₁.swap x₁ b) := fun a b => by
      rw [real_inner_comm b,
        hG.swap.alt_turnOf (by simpa [swap_swap] using hq₁) x₁ b a, real_inner_comm]
    have e := skew_eq_crossMap (FlowAlgebra.turnOf q₁.swap x₁) hsk
    have hsw : q₁ one (hat v) (hat x₁) (hat y) = q₁.swap (hat v) one (hat y) (hat x₁) := rfl
    rw [hsw, ← FlowAlgebra.inner_turnOf, e]
    rfl
  have hqM' : ∀ u x y, q (hat u) one (hat x) (hat y) =
      inner ℝ f y * inner ℝ u (cross3 m x) := fun u x y => by rw [hqM, hm_eq]
  have hqN' : ∀ v x y, q one (hat v) (hat x) (hat y) =
      inner ℝ g x * inner ℝ v (cross3 n y) := fun v x y => by rw [hqN, hn_eq]
  have hbal : ∀ x y : E 3,
      (‖y‖ ^ 2 - inner ℝ f y ^ 2) * ‖cross3 m x‖ ^ 2 =
        (‖x‖ ^ 2 - inner ℝ g x ^ 2) * ‖cross3 n y‖ ^ 2 := by
    intro x y
    have hb := hG.balance hq x y
    have s1 : ∀ y', ∑ i : Fin 3, q (hat (axis i)) one (hat x) (hat y') ^ 2 =
        inner ℝ f y' ^ 2 * ‖cross3 m x‖ ^ 2 := fun y' => by
      simp only [hqM', mul_pow, ← mul_sum, norm_sq_eq_sum]
      congr 1
      exact sum_congr rfl fun i _ => by rw [inner_axis, pow_two]
    have s2 : ∀ x', ∑ j : Fin 3, q one (hat (axis j)) (hat x') (hat y) ^ 2 =
        inner ℝ g x' ^ 2 * ‖cross3 n y‖ ^ 2 := fun x' => by
      simp only [hqN', mul_pow, ← mul_sum, norm_sq_eq_sum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [inner_axis, pow_two]
    have s3 : ∑ i : Fin 3, ∑ j : Fin 3, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 =
        ‖cross3 m x‖ ^ 2 := by
      rw [sum_comm]
      simp only [s1, ← sum_mul]
      have : ∑ j : Fin 3, inner ℝ f (axis j) ^ 2 = 1 := by
        simp [f, inner_axis]
      rw [this, one_mul]
    have s4 : ∑ j : Fin 3, ∑ i : Fin 3, q one (hat (axis j)) (hat (axis i)) (hat y) ^ 2 =
        ‖cross3 n y‖ ^ 2 := by
      rw [sum_comm]
      simp only [s2, ← sum_mul]
      have : ∑ i : Fin 3, inner ℝ g (axis i) ^ 2 = 1 := by
        simp [g, inner_axis]
      rw [this, one_mul]
    rw [s3, s4, s1 y, s2 x] at hb
    linarith
  have hnf0 : cross3 n f = 0 := by
    have h := hbal (axis 1) f
    have hfg1 : inner ℝ g (axis 1) = 0 := by simp [g, inner_axis]
    rw [real_inner_self_eq_norm_sq, hf, hfg1] at h
    have hax1 : ‖(axis (1 : Fin 3))‖ = 1 := by simp
    rw [hax1] at h
    have hsq : ‖cross3 n f‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
  have hmg0 : cross3 m g = 0 := by
    have h := hbal g (axis 1)
    have hff1 : inner ℝ f (axis 1) = 0 := by simp [f, inner_axis]
    rw [real_inner_self_eq_norm_sq, hg, hff1] at h
    have hax1 : ‖(axis (1 : Fin 3))‖ = 1 := by simp
    rw [hax1] at h
    have hsq : ‖cross3 m g‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
  set lam : ℝ := inner ℝ m g
  set mu : ℝ := inner ℝ n f
  have hm_eq_lam : m = lam • g := cross3_eq_zero_of_unit hg hmg0
  have hn_eq_mu : n = mu • f := cross3_eq_zero_of_unit hf hnf0
  have hmu_ne : mu ≠ 0 := fun h0 => by
    apply h₁
    have hc0 : cross3 0 y₁ = 0 := by ext i; fin_cases i <;> simp [cross3]
    rw [hn_eq, hn_eq_mu, h0, zero_smul, hc0]
    simp
  have hsq_eq : lam ^ 2 = mu ^ 2 := by
    have h := hbal (axis 1) (axis 1)
    have hff1 : inner ℝ f (axis 1) = 0 := by simp [f, inner_axis]
    have hax1 : ‖(axis (1 : Fin 3))‖ = 1 := by simp
    rw [hff1, hax1, hm_eq_lam, hn_eq_mu, cross3_smul_left, cross3_smul_left, norm_smul,
      norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      norm_sq_cross3, hg, hax1, hff1] at h
    linarith
  have hlam_ne : lam ≠ 0 := fun h0 => hmu_ne (by nlinarith)
  set s : ℝ := mu / lam
  have hs : s = 1 ∨ s = -1 := by
    have hs2 : s ^ 2 = 1 := by
      rw [show s = mu / lam from rfl, div_pow, ← hsq_eq, div_self (pow_ne_zero 2 hlam_ne)]
    exact sq_eq_one_iff.1 hs2
  refine ⟨s, hs, lam⁻¹ • q, hG.smul lam⁻¹ q hq, fun u x y => ?_, fun v x y => ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, hqM', hm_eq_lam, cross3_smul_left,
      inner_smul_right, f, g]
    field_simp
  · simp only [LinearMap.smul_apply, smul_eq_mul, hqN', hn_eq_mu, cross3_smul_left,
      inner_smul_right, f, g, s]
    field_simp

private theorem exists_pure_couplings {G : Set (FourForm (Fin 3))} (hG : FlowAlgebra G)
    (hl : Algebra.adjoin ℝ (leftTurns G) = ⊤)
    (hr : Algebra.adjoin ℝ (leftTurns (FourForm.swap ⁻¹' G)) = ⊤)
    (hint : ∃ q ∈ G, ∃ w x y : E 3,
      q (hat w) one (hat x) (hat y) ≠ 0 ∨ q one (hat w) (hat x) (hat y) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j : Fin 3, ∃ q ∈ G,
      (∀ u x, q (hat u) one (hat x) one = 0) ∧
      (∀ v y, q one (hat v) one (hat y) = 0) ∧
      (∀ u x y, q (hat u) one (hat x) (hat y) =
        inner ℝ (axis j) y * inner ℝ u (cross3 (axis i) x)) ∧
      (∀ v x y, q one (hat v) (hat x) (hat y) =
        s * inner ℝ (axis i) x * inner ℝ v (cross3 (axis j) y)) := by
  obtain ⟨s, hs, q_base, hqb, hqbM, hqbN⟩ := exists_base_coupling hG hl hr hint
  have hactL : ∀ (r : FourForm (Fin 3)), r ∈ G → ∀ (p₁ p₂ a : E 3),
      (∀ u x y, r (hat u) one (hat x) (hat y) = inner ℝ p₂ y * inner ℝ u (cross3 p₁ x)) →
      (∀ v x y, r one (hat v) (hat x) (hat y) = s * inner ℝ p₁ x * inner ℝ v (cross3 p₂ y)) →
      ∃ r' ∈ G,
        (∀ u x y, r' (hat u) one (hat x) (hat y) =
          inner ℝ p₂ y * inner ℝ u (cross3 (cross3 p₁ a) x)) ∧
        (∀ v x y, r' one (hat v) (hat x) (hat y) =
          s * inner ℝ (cross3 p₁ a) x * inner ℝ v (cross3 p₂ y)) := by
    intro r hrG p₁ p₂ a hrM hrN
    obtain ⟨hA, hhA, htA⟩ := crossMap_mem_leftTurns hG hl a
    obtain ⟨r', hr'G, he⟩ := hG.commutator r hrG hA hhA
    refine ⟨r', hr'G, fun u x y => ?_, fun v x y => ?_⟩
    · rw [he, FlowAlgebra.thenAt_turn_left r htA, FlowAlgebra.thenAt_turn_right r htA]
      change r (hat u) one (hat (cross3 a x)) (hat y) -
        ∑ k : Fin 3, inner ℝ u (cross3 a (axis k)) * r (hat (axis k)) one (hat x) (hat y) = _
      have hsum : ∑ k : Fin 3, inner ℝ u (cross3 a (axis k)) *
          r (hat (axis k)) one (hat x) (hat y) =
          -r (hat (cross3 a u)) one (hat x) (hat y) := by
        have e : ∀ k : Fin 3, inner ℝ u (cross3 a (axis k)) = -(cross3 a u) k := fun k => by
          rw [real_inner_comm (cross3 a (axis k)) u, inner_cross3_skew, ← inner_axis]
        simp only [e, neg_mul, sum_neg_distrib]
        rw [← FlowAlgebra.sum_first r one (hat x) (hat y) (cross3 a u)]
        congr 1
        exact sum_congr rfl fun k _ => mul_comm _ _
      rw [hsum, sub_neg_eq_add, hrM, hrM, inner_cross3_skew a u (cross3 p₁ x),
        ← mul_add, ← sub_eq_add_neg, ← inner_sub_right, cross3_jacobi]
    · rw [he, FlowAlgebra.thenAt_turn_left r htA]
      have h0 : thenAt hA r one (hat v) (hat x) (hat y) = 0 := by
        simp [thenAt, htA.one_left]
      rw [h0, sub_zero]
      change r one (hat v) (hat (cross3 a x)) (hat y) = _
      rw [hrN, inner_cross3_cyclic p₁ a x, inner_cross3_cyclic a x p₁,
        real_inner_comm (cross3 p₁ a) x]
  have hactR : ∀ (r : FourForm (Fin 3)), r ∈ G → ∀ (p₁ p₂ b : E 3),
      (∀ u x y, r (hat u) one (hat x) (hat y) = inner ℝ p₂ y * inner ℝ u (cross3 p₁ x)) →
      (∀ v x y, r one (hat v) (hat x) (hat y) = s * inner ℝ p₁ x * inner ℝ v (cross3 p₂ y)) →
      ∃ r' ∈ G,
        (∀ u x y, r' (hat u) one (hat x) (hat y) =
          inner ℝ (cross3 p₂ b) y * inner ℝ u (cross3 p₁ x)) ∧
        (∀ v x y, r' one (hat v) (hat x) (hat y) =
          s * inner ℝ p₁ x * inner ℝ v (cross3 (cross3 p₂ b) y)) := by
    intro r hrG p₁ p₂ b hrM hrN
    obtain ⟨hB, hhB, htB⟩ := crossMap_mem_leftTurns hG.swap hr b
    obtain ⟨r', hr'G, he⟩ := hG.swap.commutator r.swap (by simpa [swap_swap] using hrG) hB hhB
    refine ⟨r'.swap, hr'G, fun u x y => ?_, fun v x y => ?_⟩
    · change r' one (hat u) (hat y) (hat x) = _
      rw [he, FlowAlgebra.thenAt_turn_left r.swap htB]
      have h0 : thenAt hB r.swap one (hat u) (hat y) (hat x) = 0 := by
        simp [thenAt, htB.one_left]
      rw [h0, sub_zero]
      change r (hat u) one (hat x) (hat (cross3 b y)) = _
      rw [hrM, inner_cross3_cyclic p₂ b y, inner_cross3_cyclic b y p₂,
        real_inner_comm (cross3 p₂ b) y]
    · change r' (hat v) one (hat y) (hat x) = _
      rw [he, FlowAlgebra.thenAt_turn_left r.swap htB, FlowAlgebra.thenAt_turn_right r.swap htB]
      change r one (hat v) (hat x) (hat (cross3 b y)) -
        ∑ k : Fin 3, inner ℝ v (cross3 b (axis k)) * r one (hat (axis k)) (hat x) (hat y) = _
      have hsum : ∑ k : Fin 3, inner ℝ v (cross3 b (axis k)) *
          r one (hat (axis k)) (hat x) (hat y) =
          -r one (hat (cross3 b v)) (hat x) (hat y) := by
        have e : ∀ k : Fin 3, inner ℝ v (cross3 b (axis k)) = -(cross3 b v) k := fun k => by
          rw [real_inner_comm (cross3 b (axis k)) v, inner_cross3_skew, ← inner_axis]
        simp only [e, neg_mul, sum_neg_distrib]
        rw [← FlowAlgebra.sum_second r one (hat x) (hat y) (cross3 b v)]
        congr 1
        exact sum_congr rfl fun k _ => mul_comm _ _
      rw [hsum, sub_neg_eq_add, hrN, hrN, inner_cross3_skew b v (cross3 p₂ y),
        ← mul_add, ← sub_eq_add_neg, ← inner_sub_right, cross3_jacobi]
  have hstep1 : ∀ i : Fin 3, ∃ r ∈ G,
      (∀ u x y, r (hat u) one (hat x) (hat y) =
        inner ℝ (axis 0) y * inner ℝ u (cross3 (axis i) x)) ∧
      (∀ v x y, r one (hat v) (hat x) (hat y) =
        s * inner ℝ (axis i) x * inner ℝ v (cross3 (axis 0) y)) := by
    intro i
    fin_cases i
    · exact ⟨q_base, hqb, hqbM, hqbN⟩
    · obtain ⟨r, hrG, hrM, hrN⟩ := hactL q_base hqb (axis 0) (axis 0) (-(axis 2)) hqbM hqbN
      have hc : cross3 (axis 0) (-(axis 2)) = axis 1 := by
        ext k; fin_cases k <;> simp [cross3]
      rw [hc] at hrM hrN
      exact ⟨r, hrG, hrM, hrN⟩
    · obtain ⟨r, hrG, hrM, hrN⟩ := hactL q_base hqb (axis 0) (axis 0) (axis 1) hqbM hqbN
      have hc : cross3 (axis 0) (axis 1) = axis 2 := by
        ext k; fin_cases k <;> simp [cross3]
      rw [hc] at hrM hrN
      exact ⟨r, hrG, hrM, hrN⟩
  have hstep2 : ∀ i j : Fin 3, ∃ r ∈ G,
      (∀ u x y, r (hat u) one (hat x) (hat y) =
        inner ℝ (axis j) y * inner ℝ u (cross3 (axis i) x)) ∧
      (∀ v x y, r one (hat v) (hat x) (hat y) =
        s * inner ℝ (axis i) x * inner ℝ v (cross3 (axis j) y)) := by
    intro i j
    obtain ⟨r₀, hr₀G, hr₀M, hr₀N⟩ := hstep1 i
    fin_cases j
    · exact ⟨r₀, hr₀G, hr₀M, hr₀N⟩
    · obtain ⟨r, hrG, hrM, hrN⟩ := hactR r₀ hr₀G (axis i) (axis 0) (-(axis 2)) hr₀M hr₀N
      have hc : cross3 (axis 0) (-(axis 2)) = axis 1 := by
        ext k; fin_cases k <;> simp [cross3]
      rw [hc] at hrM hrN
      exact ⟨r, hrG, hrM, hrN⟩
    · obtain ⟨r, hrG, hrM, hrN⟩ := hactR r₀ hr₀G (axis i) (axis 0) (axis 1) hr₀M hr₀N
      have hc : cross3 (axis 0) (axis 1) = axis 2 := by
        ext k; fin_cases k <;> simp [cross3]
      rw [hc] at hrM hrN
      exact ⟨r, hrG, hrM, hrN⟩
  refine ⟨s, hs, fun i j => ?_⟩
  obtain ⟨r, hrG, hrM, hrN⟩ := hstep2 i j
  obtain ⟨r₂, hrk⟩ := hG.chances r hrG
  let Lmap : Module.End ℝ (E 3) :=
    { toFun := fun x => WithLp.toLp 2 fun k => r (hat (axis k)) one (hat x) one
      map_add' := fun x y => by ext k; simp
      map_smul' := fun c x => by ext k; simp }
  let Rmap : Module.End ℝ (E 3) :=
    { toFun := fun y => WithLp.toLp 2 fun k => r one (hat (axis k)) one (hat y)
      map_add' := fun x y => by ext k; simp
      map_smul' := fun c x => by ext k; simp }
  have hLsk : ∀ x y, inner ℝ (Lmap x) y = -inner ℝ x (Lmap y) := fun x y => by
    have h1 : ∀ u z, inner ℝ u (Lmap z) = r (hat u) one (hat z) one := fun u z => by
      rw [← FlowAlgebra.sum_first r one (hat z) one u, PiLp.inner_apply]
      exact sum_congr rfl fun k _ => by simp [Lmap]
    rw [real_inner_comm y (Lmap x), h1, h1, hrk.alt_left]
  have hRsk : ∀ x y, inner ℝ (Rmap x) y = -inner ℝ x (Rmap y) := fun x y => by
    have h1 : ∀ v z, inner ℝ v (Rmap z) = r one (hat v) one (hat z) := fun v z => by
      rw [← FlowAlgebra.sum_second r one one (hat z) v, PiLp.inner_apply]
      exact sum_congr rfl fun k _ => by simp [Rmap]
    rw [real_inner_comm y (Rmap x), h1, h1, hrk.alt_right]
  obtain ⟨hL, hhLG, htL⟩ := crossMap_mem_leftTurns hG hl (skewVec Lmap)
  obtain ⟨hR', hhR'G, htR'⟩ := crossMap_mem_leftTurns hG.swap hr (skewVec Rmap)
  let hR : FourForm (Fin 3) := hR'.swap
  have hhRG : hR ∈ G := hhR'G
  have hneg : ∀ p ∈ G, -p ∈ G := fun p hp => by
    rw [← neg_one_smul ℝ p]
    exact hG.smul (-1) p hp
  refine ⟨r + (-hL) + (-hR), hG.add _ (hG.add _ hrG _ (hneg _ hhLG)) _ (hneg _ hhRG),
    fun u x => ?_, fun v y => ?_, fun u x y => ?_, fun v x y => ?_⟩
  · have h1 : inner ℝ u (Lmap x) = r (hat u) one (hat x) one := by
      rw [← FlowAlgebra.sum_first r one (hat x) one u, PiLp.inner_apply]
      exact sum_congr rfl fun k _ => by simp [Lmap]
    have h2 : hL (hat u) one (hat x) one = r (hat u) one (hat x) one := by
      rw [htL.one_one, ← skew_eq_crossMap Lmap hLsk, h1]
    have h3 : hR (hat u) one (hat x) one = 0 := htR'.one_left (hat u) one (hat x)
    simp [h2, h3]
  · have h1 : inner ℝ v (Rmap y) = r one (hat v) one (hat y) := by
      rw [← FlowAlgebra.sum_second r one one (hat y) v, PiLp.inner_apply]
      exact sum_congr rfl fun k _ => by simp [Rmap]
    have h2 : hL one (hat v) one (hat y) = 0 := htL.one_left (hat v) one (hat y)
    have h3 : hR one (hat v) one (hat y) = r one (hat v) one (hat y) := by
      change hR' (hat v) one (hat y) one = _
      rw [htR'.one_one, ← skew_eq_crossMap Rmap hRsk, h1]
    simp [h2, h3]
  · have h2 : hL (hat u) one (hat x) (hat y) = 0 := htL.one_hat u x y
    have h3 : hR (hat u) one (hat x) (hat y) = 0 := htR'.one_left (hat u) (hat y) (hat x)
    simp [h2, h3, hrM]
  · have h2 : hL one (hat v) (hat x) (hat y) = 0 := htL.one_left (hat v) (hat x) (hat y)
    have h3 : hR one (hat v) (hat x) (hat y) = 0 := htR'.one_hat v y x
    simp [h2, h3, hrN]

private theorem keeps_unitaryGen_of_pauli {K' : Set (Table (Fin 3))} (hK'cl : IsClosed K')
    (hpauli : ∀ p : Option (Fin 3) × Option (Fin 3), Keeps K' (unitaryGen (pauli p.1 ⊗ₖ pauli p.2)))
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hH : H.IsHermitian) :
    Keeps K' (unitaryGen H) := by
  have hlin : ∀ (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      unitaryGen (A + B) = unitaryGen A + unitaryGen B := fun A B => by
    ext w p
    change matrixTable (Complex.I • ((A + B) * tableMatrix w - tableMatrix w * (A + B))) p =
      matrixTable (Complex.I • (A * tableMatrix w - tableMatrix w * A)) p +
        matrixTable (Complex.I • (B * tableMatrix w - tableMatrix w * B)) p
    rw [Matrix.add_mul, Matrix.mul_add]
    have hsub : A * tableMatrix w + B * tableMatrix w - (tableMatrix w * A + tableMatrix w * B) =
        (A * tableMatrix w - tableMatrix w * A) + (B * tableMatrix w - tableMatrix w * B) := by
      abel
    rw [hsub, smul_add, matrixTable_add]
    rfl
  have hsm : ∀ (c : ℝ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      unitaryGen ((c : ℂ) • A) = c • unitaryGen A := fun c A => by
    ext w p
    change matrixTable (Complex.I • (((c : ℂ) • A) * tableMatrix w -
        tableMatrix w * ((c : ℂ) • A))) p =
      c * matrixTable (Complex.I • (A * tableMatrix w - tableMatrix w * A)) p
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm Complex.I (c : ℂ),
      matrixTable_smul_real]
    rfl
  have hsum : ∀ (S : Finset (Option (Fin 3) × Option (Fin 3)))
      (f : Option (Fin 3) × Option (Fin 3) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      unitaryGen (∑ p ∈ S, f p) = ∑ p ∈ S, unitaryGen (f p) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty =>
      ext w p
      change matrixTable (Complex.I • (0 * tableMatrix w - tableMatrix w * 0)) p = 0
      simp [matrixTable]
    | insert a S ha ih =>
      rw [sum_insert ha, sum_insert ha, hlin, ih]
  have hKeepsSum : ∀ (S : Finset (Option (Fin 3) × Option (Fin 3)))
      (c : Option (Fin 3) × Option (Fin 3) → ℝ),
      Keeps K' (∑ p ∈ S, c p • unitaryGen (pauli p.1 ⊗ₖ pauli p.2)) := by
    intro S c
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro t w hw
      simpa using hw
    | insert a S ha ih =>
      rw [sum_insert ha]
      exact ((hpauli a).smul (c a)).add hK'cl ih
  have hH_eq : H = ((1 / 4 : ℝ) : ℂ) • ∑ p : Option (Fin 3) × Option (Fin 3),
      (matrixTable H p : ℂ) • (pauli p.1 ⊗ₖ pauli p.2) :=
    (tableMatrix_matrixTable hH).symm
  have hdecomp : unitaryGen H =
      (1 / 4 : ℝ) • ∑ p : Option (Fin 3) × Option (Fin 3),
        matrixTable H p • unitaryGen (pauli p.1 ⊗ₖ pauli p.2) := by
    conv_lhs => rw [hH_eq, hsm, hsum]
    simp only [hsm]
  rw [hdecomp]
  exact (hKeepsSum univ (matrixTable H)).smul (1 / 4)

theorem keeps_unitaryGen_or_partialTranspose {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hl : Algebra.adjoin ℝ (leftTurns (ChanceTables.generators K)) = ⊤)
    (hr : Algebra.adjoin ℝ (leftTurns (FourForm.swap ⁻¹' ChanceTables.generators K)) = ⊤)
    (hint : ∃ q ∈ ChanceTables.generators K, ∃ w x y : E 3,
      q (hat w) one (hat x) (hat y) ≠ 0 ∨ q one (hat w) (hat x) (hat y) ≠ 0) :
    (∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H)) ∨
    (∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
      Keeps (flipSecondY '' K) (unitaryGen H)) := by
  have hG := hK.flowAlgebra
  obtain ⟨s, hs, hcoup⟩ := exists_pure_couplings hG hl hr hint
  have hmem_keeps : ∀ {X : Table (Fin 3) →L[ℝ] Table (Fin 3)},
      form X ∈ ChanceTables.generators K → Keeps K X := by
    rintro X ⟨Y, hY, hXY⟩
    rwa [← form_injective hXY]
  have hturns_eq : ∀ {q₁ q₂ : FourForm (Fin 3)} {A : Module.End ℝ (E 3)},
      TurnsLeft q₁ A → TurnsLeft q₂ A → q₁ = q₂ := by
    intro q₁ q₂ A h₁ h₂
    refine LinearMap.ext fun ξ => LinearMap.ext fun η =>
      LinearMap.ext fun ζ => LinearMap.ext fun θ => ?_
    conv_lhs => rw [row_eq ξ, row_eq η, row_eq ζ, row_eq θ]
    conv_rhs => rw [row_eq ξ, row_eq η, row_eq ζ, row_eq θ]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h₁.one_left, h₁.one_right, h₁.one_one, h₁.one_hat, h₁.hat_one, h₁.hat_hat,
      h₂.one_left, h₂.one_right, h₂.one_one, h₂.one_hat, h₂.hat_one, h₂.hat_hat]
  have hleft_keeps : ∀ i : Fin 3, Keeps K (unitaryGen (pauli (some i) ⊗ₖ pauli none)) := by
    intro i
    obtain ⟨q, hqG, hqt⟩ := crossMap_mem_leftTurns hG hl ((-2 : ℝ) • axis i)
    refine hmem_keeps ?_
    rwa [hturns_eq (form_unitaryGen_left i) hqt]
  have hright_keeps : ∀ j : Fin 3, Keeps K (unitaryGen (pauli none ⊗ₖ pauli (some j))) := by
    intro j
    obtain ⟨q, hqG, hqt⟩ := crossMap_mem_leftTurns hG.swap hr ((-2 : ℝ) • axis j)
    refine hmem_keeps ?_
    have heq : (form (unitaryGen (pauli none ⊗ₖ pauli (some j)))).swap = q :=
      hturns_eq (form_unitaryGen_right j) hqt
    have heq2 : form (unitaryGen (pauli none ⊗ₖ pauli (some j))) = q.swap := by
      rw [← heq, swap_swap]
    rw [heq2]
    exact hqG
  rcases hs with rfl | rfl
  · left
    refine keeps_unitaryGen_of_pauli hK.closed fun p => ?_
    rcases p with ⟨_ | i, _ | j⟩
    · rw [unitaryGen_pauli_none_none]
      intro t w hw; simpa using hw
    · exact hright_keeps j
    · exact hleft_keeps i
    · obtain ⟨q, hqG, hLrot, hRrot, hLcoup, hRcoup⟩ := hcoup i j
      refine hmem_keeps ?_
      have heq : form (unitaryGen (pauli (some i) ⊗ₖ pauli (some j))) = (-2 : ℝ) • q := by
        refine LinearMap.ext fun ξ => LinearMap.ext fun η =>
          LinearMap.ext fun ζ => LinearMap.ext fun θ => ?_
        rw [form_unitaryGen_pair, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul,
          flowAlgebra_eq_of_blocks hG hqG i j 1 hLrot hRrot hLcoup hRcoup]
        ring
      rw [heq]
      exact hG.smul (-2) q hqG
  · right
    have hcl' : IsClosed (flipSecondY '' K) := by
      have heq : flipSecondY '' K = flipSecondYCLM ⁻¹' K := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          change flipSecondY (flipSecondY z) ∈ K
          rwa [flipSecondY_involutive]
        · intro hw
          exact ⟨flipSecondY w, hw, flipSecondY_involutive w⟩
      rw [heq]
      exact hK.closed.preimage flipSecondYCLM.continuous
    refine keeps_unitaryGen_of_pauli hcl' fun p => ?_
    rcases p with ⟨_ | i, _ | j⟩
    · rw [unitaryGen_pauli_none_none]
      intro t w hw; simpa using hw
    · have hconj : unitaryGen (pauli none ⊗ₖ pauli (some j)) =
          flipSecondYCLM * ((-(if j = 1 then (-1 : ℝ) else 1)) •
            unitaryGen (pauli none ⊗ₖ pauli (some j))) * flipSecondYCLM := by
        apply form_injective
        refine LinearMap.ext fun ξ => LinearMap.ext fun η =>
          LinearMap.ext fun ζ => LinearMap.ext fun θ => ?_
        have h1 := form_conj_flipSecondY ((-(if j = 1 then (-1 : ℝ) else 1)) •
          unitaryGen (pauli none ⊗ₖ pauli (some j))) ξ η ζ θ
        rw [h1]
        have h2 : ∀ (p q : Row (Fin 3)) (r s : Row (Fin 3)),
            form (unitaryGen (pauli none ⊗ₖ pauli (some j))) p q r s =
              dot p r * inner ℝ (space q) (crossMap ((-2 : ℝ) • axis j) (space s)) := by
          intro p q r s
          have ht := form_unitaryGen_right j
          rw [← FourForm.swap_apply]
          conv_lhs => rw [row_eq q, row_eq p, row_eq s, row_eq r]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            ht.one_left, ht.one_right, ht.one_one, ht.one_hat, ht.hat_one, ht.hat_hat,
            ReadByParts.dot_eq p r]
          ring
        rw [form_smul, h2, h2]
        simp only [crossMap, LinearMap.coe_mk, AddHom.coe_mk, cross3_smul_left, inner_smul_right,
          space_flipRowY, cross3_flipY]
        split_ifs <;> ring
      rw [hconj]
      exact keeps_flipSecondY_image ((hright_keeps j).smul _)
    · have hconj : unitaryGen (pauli (some i) ⊗ₖ pauli none) =
          flipSecondYCLM * unitaryGen (pauli (some i) ⊗ₖ pauli none) * flipSecondYCLM := by
        apply form_injective
        refine LinearMap.ext fun ξ => LinearMap.ext fun η =>
          LinearMap.ext fun ζ => LinearMap.ext fun θ => ?_
        rw [form_conj_flipSecondY]
        have h2 : ∀ (p q r s : Row (Fin 3)),
            form (unitaryGen (pauli (some i) ⊗ₖ pauli none)) p q r s =
              dot q s * inner ℝ (space p) (crossMap ((-2 : ℝ) • axis i) (space r)) := by
          intro p q r s
          have ht := form_unitaryGen_left i
          conv_lhs => rw [row_eq p, row_eq q, row_eq r, row_eq s]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            ht.one_left, ht.one_right, ht.one_one, ht.one_hat, ht.hat_one, ht.hat_hat,
            ReadByParts.dot_eq q s]
          ring
        rw [h2, h2]
        have hd : dot (flipRowY η) (flipRowY θ) = dot η θ := by
          simp only [dot, flipRowY]
          refine sum_congr rfl fun o _ => ?_
          split_ifs <;> ring
        rw [hd]
      rw [hconj]
      exact keeps_flipSecondY_image (hleft_keeps i)
    · obtain ⟨q, hqG, hLrot, hRrot, hLcoup, hRcoup⟩ := hcoup i j
      obtain ⟨X, hXK, hXq⟩ := hqG
      let sgn : ℝ := if j = 1 then -1 else 1
      have hconj : unitaryGen (pauli (some i) ⊗ₖ pauli (some j)) =
          flipSecondYCLM * ((-2 * sgn) • X) * flipSecondYCLM := by
        apply form_injective
        refine LinearMap.ext fun ξ => LinearMap.ext fun η =>
          LinearMap.ext fun ζ => LinearMap.ext fun θ => ?_
        rw [form_conj_flipSecondY, form_unitaryGen_pair, form_smul]
        rw [hXq, flowAlgebra_eq_of_blocks hG ⟨X, hXK, hXq⟩ i j (-1) hLrot hRrot hLcoup hRcoup]
        have hn1 : flipRowY η none = η none := by simp [flipRowY]
        have hn2 : flipRowY θ none = θ none := by simp [flipRowY]
        rw [hn1, hn2, space_flipRowY, space_flipRowY, inner_axis_flipY, inner_axis_flipY,
          cross3_flipY]
        simp only [sgn]
        split_ifs <;> ring
      rw [hconj]
      exact keeps_flipSecondY_image (hXK.smul _)

private theorem isHermitian_mul_conjTranspose {n : Type*} [Fintype n]
    (U : Matrix n n ℂ) {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (U * M * Uᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq,
    Matrix.mul_assoc]

private theorem exp_unitaryGen_involution {H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hH : IsInvolution H) {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hM : M.IsHermitian)
    (t : ℝ) :
    exp (t • unitaryGen H) (matrixTable M) = matrixTable (phase H t * M * (phase H t)ᴴ) := by
  let _ : NormedAlgebra ℚ (Table (Fin 3) →L[ℝ] Table (Fin 3)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let A : Table (Fin 3) := matrixTable M
  let B : Table (Fin 3) := matrixTable (Complex.I • (H * M - M * H))
  let C : Table (Fin 3) := matrixTable (H * M * H)
  let g : ℝ → Table (Fin 3) := fun s =>
    (Real.cos s ^ 2) • A + (Real.cos s * Real.sin s) • B + (Real.sin s ^ 2) • C
  have hg_eq : ∀ s : ℝ, g s = matrixTable (phase H s * M * (phase H s)ᴴ) := fun s => by
    have hpm : phase H s * M * (phase H s)ᴴ =
        ((Real.cos s ^ 2 : ℝ) : ℂ) • M +
          ((Real.cos s * Real.sin s : ℝ) : ℂ) • (Complex.I • (H * M - M * H)) +
          ((Real.sin s ^ 2 : ℝ) : ℂ) • (H * M * H) := by
      rw [phase_conjTranspose hH]
      simp only [phase, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, neg_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_neg, smul_sub, smul_smul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_mul]
      linear_combination -(Real.sin s : ℂ) ^ 2 * (H * M * H) p q * hI
    rw [hpm, matrixTable_add, matrixTable_add, matrixTable_smul_real, matrixTable_smul_real,
      matrixTable_smul_real]
  have hB_herm : (Complex.I • (H * M - M * H)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      hH.hermitian, hM.eq]
    ext p q
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, RCLike.star_def, Complex.conj_I]
    ring
  have hC_herm : (H * M * H).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hH.hermitian, hM.eq, Matrix.mul_assoc]
  have hUA : unitaryGen H A = B := by
    change matrixTable (Complex.I • (H * tableMatrix (matrixTable M) -
      tableMatrix (matrixTable M) * H)) = B
    rw [tableMatrix_matrixTable hM]
  have hUB : unitaryGen H B = (2 : ℝ) • C + (-2 : ℝ) • A := by
    change matrixTable (Complex.I • (H * tableMatrix (matrixTable (Complex.I • (H * M - M * H))) -
      tableMatrix (matrixTable (Complex.I • (H * M - M * H))) * H)) = _
    rw [tableMatrix_matrixTable hB_herm]
    have hcalc : Complex.I • (H * (Complex.I • (H * M - M * H)) -
        (Complex.I • (H * M - M * H)) * H) =
        ((2 : ℝ) : ℂ) • (H * M * H) + ((-2 : ℝ) : ℂ) • M := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.I_mul_I,
        Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc H H M, ← Matrix.mul_assoc H M H,
        Matrix.mul_assoc M H H, hH.square, Matrix.one_mul, Matrix.mul_one]
      ext p q
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast
      ring
    rw [hcalc, matrixTable_add, matrixTable_smul_real, matrixTable_smul_real]
  have hUC : unitaryGen H C = (-1 : ℝ) • B := by
    change matrixTable (Complex.I • (H * tableMatrix (matrixTable (H * M * H)) -
      tableMatrix (matrixTable (H * M * H)) * H)) = _
    rw [tableMatrix_matrixTable hC_herm]
    have hcalc : Complex.I • (H * (H * M * H) - (H * M * H) * H) =
        ((-1 : ℝ) : ℂ) • (Complex.I • (H * M - M * H)) := by
      have h1 : H * (H * M * H) = M * H := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hH.square, Matrix.one_mul]
      have h2 : H * M * H * H = H * M := by
        rw [Matrix.mul_assoc (H * M) H H, hH.square, Matrix.mul_one]
      rw [h1, h2]
      ext p q
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast
      ring
    rw [hcalc, matrixTable_smul_real]
  have hg : ∀ s : ℝ, HasDerivAt g (unitaryGen H (g s)) s := fun s => by
    have hc2 : HasDerivAt (fun r => Real.cos r ^ 2) (-2 * Real.cos s * Real.sin s) s :=
      ((Real.hasDerivAt_cos s).pow 2).congr_deriv (by ring)
    have hcs : HasDerivAt (fun r => Real.cos r * Real.sin r) (Real.cos s ^ 2 - Real.sin s ^ 2) s :=
      ((Real.hasDerivAt_cos s).mul (Real.hasDerivAt_sin s)).congr_deriv (by ring)
    have hs2 : HasDerivAt (fun r => Real.sin r ^ 2) (2 * Real.cos s * Real.sin s) s :=
      ((Real.hasDerivAt_sin s).pow 2).congr_deriv (by ring)
    have hd : HasDerivAt g
        ((-2 * Real.cos s * Real.sin s) • A + (Real.cos s ^ 2 - Real.sin s ^ 2) • B +
          (2 * Real.cos s * Real.sin s) • C) s :=
      ((hc2.smul_const A).add (hcs.smul_const B)).add (hs2.smul_const C)
    refine hd.congr_deriv ?_
    simp only [g, map_add, map_smul, hUA, hUB, hUC]
    module
  let f : ℝ → Table (Fin 3) := fun s => exp (s • -unitaryGen H) (g s)
  have hf : ∀ s : ℝ, HasDerivAt f 0 s := fun s => by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-unitaryGen H) s
    refine (HasDerivAt.clm_apply h1 (hg s)).congr_deriv ?_
    simp
  have hf0 : f t = f 0 := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  have h2 : exp (t • unitaryGen H) * exp (t • -unitaryGen H) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
  have h3 : exp (t • unitaryGen H) (f t) = g t := by
    simp only [f]
    rw [← mul_apply_eq_comp, h2]
    rfl
  rw [hf0] at h3
  have hg0 : g 0 = matrixTable M := by simp [g, A]
  rw [← hg_eq t, ← h3]
  simp [f, hg0]

private def IsPhaseProd (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ l : List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ × ℝ),
    (∀ p ∈ l, IsInvolution p.1) ∧ U = (l.map fun p => phase p.1 p.2).prod

private theorem isPhaseProd_one : IsPhaseProd 1 := ⟨[], by simp, by simp⟩

private theorem isPhaseProd_phase {H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hH : IsInvolution H) (t : ℝ) : IsPhaseProd (phase H t) :=
  ⟨[(H, t)], by simp [hH], by simp⟩

private theorem isPhaseProd_mul {U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : IsPhaseProd U) (hV : IsPhaseProd V) : IsPhaseProd (U * V) := by
  obtain ⟨l₁, hl₁, rfl⟩ := hU
  obtain ⟨l₂, hl₂, rfl⟩ := hV
  refine ⟨l₁ ++ l₂, fun p hp => ?_, by simp⟩
  rcases List.mem_append.1 hp with h | h
  · exact hl₁ p h
  · exact hl₂ p h

private theorem isPhaseProd_conjTranspose {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : IsPhaseProd U) : IsPhaseProd Uᴴ := by
  obtain ⟨l, hl, rfl⟩ := hU
  induction l with
  | nil => simpa using isPhaseProd_one
  | cons a t ih =>
    have ha : IsInvolution a.1 := hl a (by simp)
    have ht : ∀ p ∈ t, IsInvolution p.1 := fun p hp => hl p (by simp [hp])
    simp only [List.map_cons, List.prod_cons, conjTranspose_mul, phase_conjTranspose ha]
    exact isPhaseProd_mul (ih ht) (isPhaseProd_phase ha (-a.2))

private theorem keeps_phaseProd {K : Set (Table (Fin 3))}
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H))
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hUP : IsPhaseProd U)
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hM : M.IsHermitian)
    (hm : matrixTable M ∈ K) :
    matrixTable (U * M * Uᴴ) ∈ K := by
  obtain ⟨l, hl, rfl⟩ := hUP
  revert hl
  induction l generalizing M with
  | nil => intro _; simpa using hm
  | cons a t ih =>
    intro hl
    have ha : IsInvolution a.1 := hl a (by simp)
    have ht : ∀ p ∈ t, IsInvolution p.1 := fun p hp => hl p (by simp [hp])
    have hstep := ih hM hm ht
    set V := (t.map fun p => phase p.1 p.2).prod
    have hV_herm : (V * M * Vᴴ).IsHermitian := isHermitian_mul_conjTranspose V hM
    have h1 : matrixTable (phase a.1 a.2 * (V * M * Vᴴ) * (phase a.1 a.2)ᴴ) ∈ K := by
      rw [← exp_unitaryGen_involution ha hV_herm a.2]
      exact hU a.1 ha.hermitian a.2 _ hstep
    simpa [List.map_cons, List.prod_cons, conjTranspose_mul, Matrix.mul_assoc] using h1

private theorem pauli_isInvolution (i : Fin 3) : IsInvolution (pauli (some i)) := by
  refine ⟨(pauli_isHermitian (some i)).eq, ?_⟩
  fin_cases i <;>
    (ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [pauli])

private noncomputable def unitPhase (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I

private theorem unitPhase_add (s t : ℝ) : unitPhase (s + t) = unitPhase s * unitPhase t := by
  apply Complex.ext
  · simp only [unitPhase, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, Real.cos_add]
    ring
  · simp only [unitPhase, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re, Real.sin_add]
    ring

private theorem unitPhase_neg (t : ℝ) : unitPhase (-t) = star (unitPhase t) := by
  apply Complex.ext <;> simp [unitPhase]

private theorem unitPhase_mul_star (t : ℝ) : star (unitPhase t) * unitPhase t = 1 := by
  apply Complex.ext
  · simp only [unitPhase, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re]
    linarith [Real.sin_sq_add_cos_sq t]
  · simp only [unitPhase, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_im]
    ring

private theorem exists_unitPhase (z : ℂ) : ∃ t : ℝ, z = (‖z‖ : ℂ) * unitPhase t := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    set x : ℝ := z.re / ‖z‖
    set y : ℝ := z.im / ‖z‖
    have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq : x ^ 2 + y ^ 2 = 1 := by
      simp only [x, y, div_pow]
      rw [← add_div, hns, div_self (pow_ne_zero 2 hn.ne')]
    have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
    have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
    have hsin : Real.sin (Real.arccos x) = |y| := by
      rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hy : 0 ≤ y
    · refine ⟨Real.arccos x, ?_⟩
      apply Complex.ext
      · simp only [unitPhase, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, hcos, x, mul_zero, zero_mul,
          add_zero, sub_zero, zero_add, mul_one]
        field_simp [hn.ne']
      · simp only [unitPhase, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im, hsin, abs_of_nonneg hy, y,
          mul_zero, zero_mul, add_zero, sub_zero, zero_add, mul_one]
        field_simp [hn.ne']
    · refine ⟨-Real.arccos x, ?_⟩
      have habs : |y| = -y := abs_of_neg (lt_of_not_ge hy)
      apply Complex.ext
      · simp only [unitPhase, Real.cos_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, hcos, x,
          mul_zero, zero_mul, add_zero, sub_zero, zero_add, mul_one]
        field_simp [hn.ne']
      · simp only [unitPhase, Real.sin_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im, hsin, habs,
          neg_neg, y, mul_zero, zero_mul, add_zero, sub_zero, zero_add, mul_one]
        field_simp [hn.ne']

private theorem phase_zyz_entries (α β γ : ℝ) :
    phase (pauli (some 2)) α * phase (pauli (some 1)) β * phase (pauli (some 2)) γ =
      !![unitPhase (α + γ) * (Real.cos β : ℂ), unitPhase (α - γ) * (Real.sin β : ℂ);
        -star (unitPhase (α - γ)) * (Real.sin β : ℂ),
        star (unitPhase (α + γ)) * (Real.cos β : ℂ)] := by
  have hz : ∀ t : ℝ, phase (pauli (some 2)) t = !![unitPhase t, 0; 0, star (unitPhase t)] :=
    fun t => by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [phase, pauli, unitPhase]
  have hy : phase (pauli (some 1)) β =
      !![(Real.cos β : ℂ), (Real.sin β : ℂ); -(Real.sin β : ℂ), (Real.cos β : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [phase, pauli]
  rw [hz α, hy, hz γ]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul, add_zero,
      unitPhase_add]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
      sub_eq_add_neg, unitPhase_add, unitPhase_neg]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
      sub_eq_add_neg, unitPhase_add, star_mul, ← unitPhase_neg]
    ring
  · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul, zero_add,
      unitPhase_add, star_mul, ← unitPhase_neg]
    ring

private theorem unitary_two_eq_phase_zyz {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    ∃ (c : ℂ) (α β γ : ℝ), star c * c = 1 ∧
      U = c • (phase (pauli (some 2)) α * phase (pauli (some 1)) β * phase (pauli (some 2)) γ) := by
  have hdet : star U.det * U.det = 1 := by
    have h1 := congrArg Matrix.det hU
    rwa [det_mul, det_conjTranspose, det_one] at h1
  have hdn : ‖U.det‖ = 1 := by
    have hns : Complex.normSq U.det = 1 := Complex.ofReal_injective (by
      rw [Complex.normSq_eq_conj_mul_self]
      simpa [Complex.star_def, mul_comm] using hdet)
    rw [Complex.norm_def, hns, Real.sqrt_one]
  obtain ⟨δ, hδ⟩ := exists_unitPhase U.det
  rw [hdn, Complex.ofReal_one, one_mul] at hδ
  let c : ℂ := unitPhase (δ / 2)
  let S : Matrix (Fin 2) (Fin 2) ℂ := star c • U
  have hc : star c * c = 1 := unitPhase_mul_star (δ / 2)
  have hS_unit : Sᴴ * S = 1 := by
    simp only [S, conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hc, one_smul, hU]
  have hS_det : S.det = 1 := by
    rw [det_smul, Fintype.card_fin, hδ]
    simp only [c, ← unitPhase_neg, sq, ← unitPhase_add]
    have h0 : -(δ / 2) + -(δ / 2) + δ = 0 := by ring
    rw [h0]
    simp [unitPhase]
  have hS_adj : Sᴴ = adjugate S := by
    calc Sᴴ = Sᴴ * 1 := (Matrix.mul_one _).symm
      _ = Sᴴ * (S * adjugate S) := by rw [Matrix.mul_adjugate, hS_det, one_smul]
      _ = (Sᴴ * S) * adjugate S := (Matrix.mul_assoc _ _ _).symm
      _ = adjugate S := by rw [hS_unit, Matrix.one_mul]
  have h11 : S 1 1 = star (S 0 0) := by
    have h := congrFun (congrFun hS_adj 0) 0
    simpa [conjTranspose_apply, Matrix.adjugate_fin_two] using h.symm
  have h10 : S 1 0 = -star (S 0 1) := by
    have h := congrFun (congrFun hS_adj 1) 0
    simp only [conjTranspose_apply, Matrix.adjugate_fin_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] at h
    simpa using (congrArg Neg.neg h).symm
  have hnorm_sq : ‖S 0 0‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1 := by
    have h00 := congrFun (congrFun hS_unit 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply_eq,
      h10, star_neg, star_star, neg_mul, mul_neg, neg_neg] at h00
    have hre := congrArg Complex.re h00
    have hns0 : (star (S 0 0) * S 0 0).re = ‖S 0 0‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have hns1 : (S 0 1 * star (S 0 1)).re = ‖S 0 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [Complex.add_re, hns0, hns1, Complex.one_re] at hre
    exact hre
  have h00_le : ‖S 0 0‖ ≤ 1 := by nlinarith [norm_nonneg (S 0 0), sq_nonneg ‖S 0 1‖]
  let β : ℝ := Real.arccos ‖S 0 0‖
  have hcosβ : Real.cos β = ‖S 0 0‖ := Real.cos_arccos (by linarith [norm_nonneg (S 0 0)]) h00_le
  have hsinβ : Real.sin β = ‖S 0 1‖ := by
    rw [Real.sin_arccos, show 1 - ‖S 0 0‖ ^ 2 = ‖S 0 1‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨φ₁, hφ₁⟩ := exists_unitPhase (S 0 0)
  obtain ⟨φ₂, hφ₂⟩ := exists_unitPhase (S 0 1)
  refine ⟨c, (φ₁ + φ₂) / 2, β, (φ₁ - φ₂) / 2, hc, ?_⟩
  have hS_eq : S = phase (pauli (some 2)) ((φ₁ + φ₂) / 2) * phase (pauli (some 1)) β *
      phase (pauli (some 2)) ((φ₁ - φ₂) / 2) := by
    rw [phase_zyz_entries, show (φ₁ + φ₂) / 2 + (φ₁ - φ₂) / 2 = φ₁ by ring,
      show (φ₁ + φ₂) / 2 - (φ₁ - φ₂) / 2 = φ₂ by ring, hcosβ, hsinβ]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, of_apply, cons_val', cons_val_zero, cons_val_fin_one]
      conv_lhs => rw [hφ₁]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      conv_lhs => rw [hφ₂]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      conv_lhs => rw [h10, hφ₂]
      rw [star_mul, show star (‖S 0 1‖ : ℂ) = (‖S 0 1‖ : ℂ) from Complex.conj_ofReal _]
      ring
    · simp only [Fin.mk_one, of_apply, cons_val', cons_val_one, cons_val_fin_one]
      conv_lhs => rw [h11, hφ₁]
      rw [star_mul, show star (‖S 0 0‖ : ℂ) = (‖S 0 0‖ : ℂ) from Complex.conj_ofReal _]
  rw [← hS_eq]
  simp only [S, smul_smul, mul_comm c (star c), hc, one_smul]

private theorem isPhaseProd_kronecker_first {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    ∃ (c : ℂ) (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      star c * c = 1 ∧ IsPhaseProd P ∧ U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = c • P := by
  obtain ⟨c, α, β, γ, hc, hUeq⟩ := unitary_two_eq_phase_zyz hU
  have h1 : ∀ (H : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      phase H t ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        phase (H ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) t := fun H t => by
    simp only [phase, add_kronecker, smul_kronecker, one_kronecker_one]
  refine ⟨c, phase (pauli (some 2) ⊗ₖ 1) α * phase (pauli (some 1) ⊗ₖ 1) β *
      phase (pauli (some 2) ⊗ₖ 1) γ, hc,
    isPhaseProd_mul (isPhaseProd_mul (isPhaseProd_phase (pauli_isInvolution 2).first α)
      (isPhaseProd_phase (pauli_isInvolution 1).first β))
      (isPhaseProd_phase (pauli_isInvolution 2).first γ), ?_⟩
  rw [hUeq, smul_kronecker, ← h1, ← h1, ← h1, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one]

private theorem isPhaseProd_kronecker_second {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    ∃ (c : ℂ) (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      star c * c = 1 ∧ IsPhaseProd P ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U = c • P := by
  obtain ⟨c, α, β, γ, hc, hUeq⟩ := unitary_two_eq_phase_zyz hU
  have h1 : ∀ (H : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ phase H t =
        phase ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H) t := fun H t => by
    simp only [phase, kronecker_add, kronecker_smul, one_kronecker_one]
  refine ⟨c, phase (1 ⊗ₖ pauli (some 2)) α * phase (1 ⊗ₖ pauli (some 1)) β *
      phase (1 ⊗ₖ pauli (some 2)) γ, hc,
    isPhaseProd_mul (isPhaseProd_mul (isPhaseProd_phase (pauli_isInvolution 2).second α)
      (isPhaseProd_phase (pauli_isInvolution 1).second β))
      (isPhaseProd_phase (pauli_isInvolution 2).second γ), ?_⟩
  rw [hUeq, kronecker_smul, ← h1, ← h1, ← h1, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one]

private noncomputable def basisZeroZero : Fin 2 × Fin 2 → ℂ := Pi.single (0, 0) 1

private theorem basisZeroZero_norm : star basisZeroZero ⬝ᵥ basisZeroZero = 1 := by
  simp [basisZeroZero]

private theorem pureState_basisZeroZero_eq :
    (pureState basisZeroZero basisZeroZero_norm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      bloch (axis 2) ⊗ₖ bloch (axis 2) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (apply Complex.ext <;>
      simp [pureState, basisZeroZero, vecMulVec_apply, bloch, kroneckerMap_apply])

private theorem matrixTable_pureState_basisZeroZero :
    matrixTable (pureState basisZeroZero basisZeroZero_norm :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      tens (one + hat (axis 2)) (one + hat (axis 2)) := by
  rw [pureState_basisZeroZero_eq]
  funext ⟨a, b⟩
  simp only [matrixTable, ← mul_kronecker_mul, trace_kronecker, tens, LinearMap.mk₂_apply]
  have h1 : ∀ o : Option (Fin 3),
      (pauli o * bloch (axis 2)).trace = ((((one + hat (axis 2) : Row (Fin 3)) o : ℝ)) : ℂ) :=
    fun o => by
      rcases o with _ | i
      · simp [pauli, bloch, trace_fin_two, one, hat]
      · fin_cases i <;> (apply Complex.ext <;> simp [pauli, bloch, trace_fin_two, one, hat])
  rw [h1 a, h1 b, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem exists_svd_two (Ψ : Matrix (Fin 2) (Fin 2) ℂ) (hΨ : (Ψᴴ * Ψ).trace = 1) :
    ∃ (U₁ V : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ),
      U₁ᴴ * U₁ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧
      Ψ = U₁ * diagonal ![(a : ℂ), (b : ℂ)] * Vᴴ := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Ψᴴ * Ψ
  have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self Ψ
  let V : Matrix (Fin 2) (Fin 2) ℂ := (hB.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hVVh : V * Vᴴ = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
  have hVhV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hB.1.eigenvectorUnitary
  let d : Fin 2 → ℝ := hB.1.eigenvalues
  have hd_nn : ∀ j, 0 ≤ d j := hB.eigenvalues_nonneg
  have hd_sum : d 0 + d 1 = 1 := by
    have htr := hB.1.trace_eq_sum_eigenvalues
    have htr' : (1 : ℂ) = ∑ j : Fin 2, (d j : ℂ) := hΨ.symm.trans htr
    rw [Fin.sum_univ_two] at htr'
    exact Complex.ofReal_injective (by simpa using htr'.symm)
  let W : Matrix (Fin 2) (Fin 2) ℂ := Ψ * V
  have hWW : Wᴴ * W = diagonal (RCLike.ofReal ∘ d) := by
    have hspec := hB.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change (Ψ * V)ᴴ * (Ψ * V) = _
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Ψᴴ Ψ V, show Ψᴴ * Ψ = B from rfl,
      hspec]
    change Vᴴ * (V * diagonal (RCLike.ofReal ∘ d) * Vᴴ * V) = _
    rw [← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, hVhV,
      Matrix.one_mul, Matrix.mul_assoc, hVhV, Matrix.mul_one]
  let w0 : Fin 2 → ℂ := fun i => W i 0
  let w1 : Fin 2 → ℂ := fun i => W i 1
  have hw00 : star w0 ⬝ᵥ w0 = (d 0 : ℂ) := by
    simpa [dotProduct, Matrix.mul_apply, conjTranspose_apply, w0] using congrFun (congrFun hWW 0) 0
  have hw11 : star w1 ⬝ᵥ w1 = (d 1 : ℂ) := by
    simpa [dotProduct, Matrix.mul_apply, conjTranspose_apply, w1] using congrFun (congrFun hWW 1) 1
  have hw01 : star w0 ⬝ᵥ w1 = 0 := by
    simpa [dotProduct, Matrix.mul_apply, conjTranspose_apply, w0, w1] using
      congrFun (congrFun hWW 0) 1
  have hw10 : star w1 ⬝ᵥ w0 = 0 := by
    simpa [dotProduct, Matrix.mul_apply, conjTranspose_apply, w0, w1] using
      congrFun (congrFun hWW 1) 0
  have hzero : ∀ v : Fin 2 → ℂ, star v ⬝ᵥ v = 0 → v = 0 := fun v hv => by
    have hre := congrArg Complex.re hv
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.add_re,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.zero_re] at hre
    ext i
    fin_cases i <;> apply Complex.ext <;> simp <;>
      nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im]
  have horth : ∀ u : Fin 2 → ℂ, star u ⬝ᵥ u = 1 →
      ∃ v : Fin 2 → ℂ, star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧ star v ⬝ᵥ u = 0 := fun u hu => by
    refine ⟨![-star (u 1), star (u 0)], ?_, ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, cons_val_zero, cons_val_one,
        star_neg, star_star, neg_mul, mul_neg, neg_neg]
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at hu
      linear_combination hu
    · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, cons_val_zero, cons_val_one]
      ring
    · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, cons_val_zero, cons_val_one,
        star_neg, star_star]
      ring
  have hbuild : ∀ u0 u1 : Fin 2 → ℂ, star u0 ⬝ᵥ u0 = 1 → star u1 ⬝ᵥ u1 = 1 →
      star u0 ⬝ᵥ u1 = 0 → star u1 ⬝ᵥ u0 = 0 →
      w0 = (Real.sqrt (d 0) : ℂ) • u0 → w1 = (Real.sqrt (d 1) : ℂ) • u1 →
      ∃ U₁ : Matrix (Fin 2) (Fin 2) ℂ, U₁ᴴ * U₁ = 1 ∧
        W = U₁ * diagonal ![(Real.sqrt (d 0) : ℂ), (Real.sqrt (d 1) : ℂ)] := by
    intro u0 u1 hu0 hu1 hu01 hu10 hw0e hw1e
    let U₁ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if j = 0 then u0 i else u1 i
    refine ⟨U₁, ?_, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simpa [U₁, Matrix.mul_apply, conjTranspose_apply, dotProduct]
    · ext i j
      rw [Matrix.mul_diagonal]
      fin_cases j
      · simpa [Fin.zero_eta, U₁, w0, mul_comm] using congrFun hw0e i
      · simpa [Fin.mk_one, U₁, w1, mul_comm] using congrFun hw1e i
  have hexU1 : ∃ U₁ : Matrix (Fin 2) (Fin 2) ℂ, U₁ᴴ * U₁ = 1 ∧
      W = U₁ * diagonal ![(Real.sqrt (d 0) : ℂ), (Real.sqrt (d 1) : ℂ)] := by
    by_cases h0 : d 0 = 0
    · have h1 : d 1 = 1 := by linarith
      have hw0z : w0 = 0 := hzero w0 (by rw [hw00, h0, Complex.ofReal_zero])
      have hw1u : star w1 ⬝ᵥ w1 = 1 := by rw [hw11, h1, Complex.ofReal_one]
      obtain ⟨u0, hu0, h10, h01⟩ := horth w1 hw1u
      exact hbuild u0 w1 hu0 hw1u h01 h10 (by simp [hw0z, h0]) (by simp [h1])
    · by_cases h1 : d 1 = 0
      · have h0' : d 0 = 1 := by linarith
        have hw1z : w1 = 0 := hzero w1 (by rw [hw11, h1, Complex.ofReal_zero])
        have hw0u : star w0 ⬝ᵥ w0 = 1 := by rw [hw00, h0', Complex.ofReal_one]
        obtain ⟨u1, hu1, h01, h10⟩ := horth w0 hw0u
        exact hbuild w0 u1 hw0u hu1 h01 h10 (by simp [h0']) (by simp [hw1z, h1])
      · have hs0 : Real.sqrt (d 0) ≠ 0 :=
          (Real.sqrt_pos.2 (lt_of_le_of_ne (hd_nn 0) (Ne.symm h0))).ne'
        have hs1 : Real.sqrt (d 1) ≠ 0 :=
          (Real.sqrt_pos.2 (lt_of_le_of_ne (hd_nn 1) (Ne.symm h1))).ne'
        have hs0c : (Real.sqrt (d 0) : ℂ) ≠ 0 := by exact_mod_cast hs0
        have hs1c : (Real.sqrt (d 1) : ℂ) ≠ 0 := by exact_mod_cast hs1
        have hsq0 : (Real.sqrt (d 0) : ℂ) * (Real.sqrt (d 0) : ℂ) = (d 0 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_nn 0)]
        have hsq1 : (Real.sqrt (d 1) : ℂ) * (Real.sqrt (d 1) : ℂ) = (d 1 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_nn 1)]
        refine hbuild ((Real.sqrt (d 0) : ℂ)⁻¹ • w0) ((Real.sqrt (d 1) : ℂ)⁻¹ • w1) ?_ ?_ ?_ ?_
          (by rw [smul_smul, mul_inv_cancel₀ hs0c, one_smul])
          (by rw [smul_smul, mul_inv_cancel₀ hs1c, one_smul])
        · rw [star_smul, smul_dotProduct, dotProduct_smul, hw00, ← hsq0]
          simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          field_simp [hs0c]
        · rw [star_smul, smul_dotProduct, dotProduct_smul, hw11, ← hsq1]
          simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          field_simp [hs1c]
        · rw [star_smul, smul_dotProduct, dotProduct_smul, hw01, smul_zero, smul_zero]
        · rw [star_smul, smul_dotProduct, dotProduct_smul, hw10, smul_zero, smul_zero]
  obtain ⟨U₁, hU₁, hWU₁⟩ := hexU1
  refine ⟨U₁, V, Real.sqrt (d 0), Real.sqrt (d 1), hU₁, hVhV, hVVh, Real.sqrt_nonneg _,
    Real.sqrt_nonneg _, by rw [Real.sq_sqrt (hd_nn 0), Real.sq_sqrt (hd_nn 1), hd_sum], ?_⟩
  calc Ψ = Ψ * (V * Vᴴ) := by rw [hVVh, Matrix.mul_one]
    _ = W * Vᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [hWU₁]

private theorem phase_xy_mulVec_basisZeroZero (θ : ℝ) :
    phase (pauli (some 0) ⊗ₖ pauli (some 1)) (-θ) *ᵥ basisZeroZero =
      fun p : Fin 2 × Fin 2 =>
        if p = (0, 0) then (Real.cos θ : ℂ) else if p = (1, 1) then (Real.sin θ : ℂ) else 0 := by
  have h0 : (pauli (some 0) ⊗ₖ pauli (some 1)) *ᵥ basisZeroZero =
      fun p : Fin 2 × Fin 2 => if p = (1, 1) then Complex.I else 0 := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [pauli, basisZeroZero, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        kroneckerMap_apply]
  rw [phase, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, h0]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · simp [basisZeroZero]
  · simp [basisZeroZero]
  · simp [basisZeroZero]
  · simp only [Real.cos_neg, Complex.ofReal_cos, Real.sin_neg, Complex.ofReal_neg,
      Complex.ofReal_sin, neg_mul, Fin.isValue, neg_smul, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.neg_apply, ite_true, ite_false, Prod.mk.injEq, one_ne_zero, and_self,
      basisZeroZero, Pi.single_apply, mul_zero, zero_add]
    rw [mul_assoc, Complex.I_mul_I]
    ring

private theorem vecMulVec_smul_mulVec {n : Type*} [Fintype n] (c : ℂ) (hc : c * star c = 1)
    (U : Matrix n n ℂ) (x : n → ℂ) :
    vecMulVec ((c • U) *ᵥ x) (star ((c • U) *ᵥ x)) = U * vecMulVec x (star x) * Uᴴ := by
  ext p q
  simp only [vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, smul_mulVec, Pi.smul_apply,
    smul_eq_mul, star_mul, conjTranspose_apply]
  have h1 : (U *ᵥ x) p * star ((U *ᵥ x) q) =
      ∑ r, (∑ s, U p s * (x s * star (x r))) * star (U q r) := by
    simp only [mulVec, dotProduct, star_sum, star_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  calc (c * (U *ᵥ x) p) * (star ((U *ᵥ x) q) * star c)
      = (c * star c) * ((U *ᵥ x) p * star ((U *ᵥ x) q)) := by ring
    _ = (U *ᵥ x) p * star ((U *ᵥ x) q) := by rw [hc, one_mul]
    _ = _ := h1

private theorem exists_schmidt_phase_orbit (ψ : Fin 2 × Fin 2 → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsPhaseProd U ∧
      (pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
        U * (pureState basisZeroZero basisZeroZero_norm :
          Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * Uᴴ := by
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => ψ (i, j)
  have hΨtr : (Ψᴴ * Ψ).trace = 1 := by
    change (∑ j : Fin 2, ∑ i : Fin 2, star (ψ (i, j)) * ψ (i, j)) = 1
    rw [sum_comm]
    have h1 := hψ
    rw [dotProduct, Fintype.sum_prod_type] at h1
    exact h1
  obtain ⟨U₁, V, a, b, hU₁, hVhV, -, ha, hb, hab, hΨ⟩ := exists_svd_two Ψ hΨtr
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ := V.map star
  have hU₂ : U₂ᴴ * U₂ = 1 := by
    ext i j
    have h := congrArg star (congrFun (congrFun hVhV i) j)
    simp only [Matrix.mul_apply, conjTranspose_apply, U₂, Matrix.map_apply, star_star, star_sum,
      star_mul'] at h ⊢
    convert h using 1
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  obtain ⟨c₁, P₁, hc₁, hP₁, hU₁P⟩ := isPhaseProd_kronecker_first hU₁
  obtain ⟨c₂, P₂, hc₂, hP₂, hU₂P⟩ := isPhaseProd_kronecker_second hU₂
  let Hxy : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauli (some 0) ⊗ₖ pauli (some 1)
  have hHxy : IsInvolution Hxy :=
    ⟨by rw [conjTranspose_kronecker, (pauli_isInvolution 0).hermitian,
        (pauli_isInvolution 1).hermitian],
     by rw [← mul_kronecker_mul, (pauli_isInvolution 0).square, (pauli_isInvolution 1).square,
        one_kronecker_one]⟩
  let θ : ℝ := Real.arccos a
  have ha_le : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hcosθ : Real.cos θ = a := Real.cos_arccos (by linarith) ha_le
  have hsinθ : Real.sin θ = b := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := P₁ * P₂ * phase Hxy (-θ)
  have hUP : IsPhaseProd U :=
    isPhaseProd_mul (isPhaseProd_mul hP₁ hP₂) (isPhaseProd_phase hHxy (-θ))
  have hvec : ((c₁ * c₂) • U) *ᵥ basisZeroZero = ψ := by
    have hprod : (c₁ * c₂) • (P₁ * P₂) = U₁ ⊗ₖ U₂ := by
      calc (c₁ * c₂) • (P₁ * P₂) = (c₁ • P₁) * (c₂ • P₂) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (U₁ ⊗ₖ 1) * (1 ⊗ₖ U₂) := by rw [← hU₁P, ← hU₂P]
        _ = U₁ ⊗ₖ U₂ := by rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hφ : phase Hxy (-θ) *ᵥ basisZeroZero =
        fun p : Fin 2 × Fin 2 =>
          if p = (0, 0) then (a : ℂ) else if p = (1, 1) then (b : ℂ) else 0 := by
      simpa [Hxy, hcosθ, hsinθ] using phase_xy_mulVec_basisZeroZero θ
    dsimp only [U]
    rw [← Matrix.smul_mul, ← Matrix.mulVec_mulVec, hprod, hφ]
    ext ⟨i, j⟩
    have hΨij := congrFun (congrFun hΨ i) j
    simp only [Ψ, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
      Matrix.mul_apply, diagonal_apply, conjTranspose_apply, U₂, Matrix.map_apply] at hΨij ⊢
    rw [hΨij]
    simp
    ring
  have hcc : (c₁ * c₂) * star (c₁ * c₂) = 1 := by
    rw [star_mul]
    calc c₁ * c₂ * (star c₂ * star c₁) = (star c₁ * c₁) * (star c₂ * c₂) := by ring
      _ = 1 := by rw [hc₁, hc₂, mul_one]
  refine ⟨U, hUP, ?_⟩
  change vecMulVec ψ (star ψ) = U * vecMulVec basisZeroZero (star basisZeroZero) * Uᴴ
  rw [← hvec]
  exact vecMulVec_smul_mulVec (c₁ * c₂) hcc U basisZeroZero

theorem pureState_table_mem_of_keeps_unitaryGen {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H))
    (ψ : Fin 2 × Fin 2 → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    matrixTable (pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∈ K := by
  obtain ⟨U, hUP, hUeq⟩ := exists_schmidt_phase_orbit ψ hψ
  rw [hUeq]
  have h00 : matrixTable (pureState basisZeroZero basisZeroZero_norm :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∈ K := by
    rw [matrixTable_pureState_basisZeroZero]
    exact hK.product_mem (axis 2) (axis 2) (by simp) (by simp)
  exact keeps_phaseProd hU hUP (pureState basisZeroZero basisZeroZero_norm).property.1.1 h00

theorem twoQubitTables_subset_of_keeps_unitaryGen {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hconv : Convex ℝ K)
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H)) :
    twoQubitTables ⊆ K := by
  rintro w ⟨ρ, hρ, rfl⟩
  let u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (hρ.1.1.eigenvectorUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self hρ.1.1.eigenvectorUnitary
  let lam : Fin 2 × Fin 2 → ℝ := hρ.1.1.eigenvalues
  let v : (Fin 2 × Fin 2) → (Fin 2 × Fin 2 → ℂ) := fun k p => u p k
  have hv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by
    simpa [dotProduct, Matrix.mul_apply, conjTranspose_apply, v] using congrFun (congrFun hu k) k
  have hρ_sum : ρ = ∑ k : Fin 2 × Fin 2,
      (lam k : ℂ) • (pureState (v k) (hv k) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    have hspec := hρ.1.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    conv_lhs => rw [hspec]
    ext p q
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, diagonal_apply,
      Matrix.star_eq_conjTranspose, conjTranspose_apply, pureState, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, u, v, lam]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    exact sum_congr rfl fun k _ => by ring
  have hmt_sum : matrixTable ρ = ∑ k : Fin 2 × Fin 2,
      lam k • matrixTable (pureState (v k) (hv k) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [hρ_sum]
    funext p
    simp only [matrixTable, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, Complex.re_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun k _ => by simp [Complex.mul_re]
  rw [hmt_sum]
  have hlam_sum : ∑ k : Fin 2 × Fin 2, lam k = 1 := by
    have htr' : (1 : ℂ) = ∑ k : Fin 2 × Fin 2, (lam k : ℂ) :=
      hρ.2.symm.trans hρ.1.1.trace_eq_sum_eigenvalues
    exact Complex.ofReal_injective (by simpa using htr'.symm)
  exact hconv.sum_mem (fun k _ => hρ.1.eigenvalues_nonneg k) hlam_sum
    (fun k _ => pureState_table_mem_of_keeps_unitaryGen hK hU (v k) (hv k))

theorem pureQuestion_nonneg_of_keeps_unitaryGen {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H))
    {w : Table (Fin 3)} (hw : w ∈ K) (ψ : Fin 2 × Fin 2 → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    0 ≤ ((pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * tableMatrix w).trace.re := by
  obtain ⟨U, hUP, hUeq⟩ := exists_schmidt_phase_orbit ψ hψ
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Uᴴ * tableMatrix w * U
  have hw' : matrixTable M ∈ K := by
    have hw_eq : matrixTable (tableMatrix w) ∈ K := by rwa [matrixTable_tableMatrix]
    simpa [M] using keeps_phaseProd hU (isPhaseProd_conjTranspose hUP)
      (tableMatrix_isHermitian w) hw_eq
  have htr : ((pureState ψ hψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * tableMatrix w).trace =
      ((pureState basisZeroZero basisZeroZero_norm :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * M).trace := by
    rw [hUeq, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U]
    simp only [M, Matrix.mul_assoc]
  rw [htr, pureState_basisZeroZero_eq, bloch_axis_eq 2]
  have hprod : (1 + pauli (some 2)) ⊗ₖ (1 + pauli (some 2)) =
      (pauli none ⊗ₖ pauli none) + (pauli none ⊗ₖ pauli (some 2)) +
        (pauli (some 2) ⊗ₖ pauli none) + (pauli (some 2) ⊗ₖ pauli (some 2)) := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) = pauli none from rfl, add_kronecker, kronecker_add,
      kronecker_add]
    abel
  have hfact : ((((1 / 2 : ℝ) : ℂ) • (1 + pauli (some 2))) ⊗ₖ
      (((1 / 2 : ℝ) : ℂ) • (1 + pauli (some 2)))) * M =
      ((1 / 4 : ℝ) : ℂ) • (((pauli none ⊗ₖ pauli none) + (pauli none ⊗ₖ pauli (some 2)) +
        (pauli (some 2) ⊗ₖ pauli none) + (pauli (some 2) ⊗ₖ pauli (some 2))) * M) := by
    rw [smul_kronecker, kronecker_smul, smul_smul, show ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      ((1 / 4 : ℝ) : ℂ) by push_cast; ring, Matrix.smul_mul, hprod]
  rw [hfact, trace_smul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add,
    trace_add]
  have hsum : (((pauli none ⊗ₖ pauli none) * M).trace +
      ((pauli none ⊗ₖ pauli (some 2)) * M).trace +
      ((pauli (some 2) ⊗ₖ pauli none) * M).trace +
      ((pauli (some 2) ⊗ₖ pauli (some 2)) * M).trace).re =
      ev (one + hat (axis 2)) (one + hat (axis 2)) (matrixTable M) := by
    rw [Complex.add_re, Complex.add_re, Complex.add_re, ev_apply, Fintype.sum_prod_type]
    have hopt : ∀ f : Option (Fin 3) → ℝ,
        ∑ o : Option (Fin 3), f o = f none + f (some 0) + f (some 1) + f (some 2) := fun f => by
      rw [Fintype.sum_option, Fin.sum_univ_three]; ring
    simp only [hopt, matrixTable, one, hat, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Option.elim]
    simp [axis]
    ring
  have hre : (((1 / 4 : ℝ) : ℂ) •
      (((pauli none ⊗ₖ pauli none) * M).trace + ((pauli none ⊗ₖ pauli (some 2)) * M).trace +
        ((pauli (some 2) ⊗ₖ pauli none) * M).trace +
        ((pauli (some 2) ⊗ₖ pauli (some 2)) * M).trace)).re =
      (1 / 4 : ℝ) * ev (one + hat (axis 2)) (one + hat (axis 2)) (matrixTable M) := by
    rw [← hsum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  rw [hre]
  exact mul_nonneg (by norm_num) (hK.chance (matrixTable M) hw' (axis 2) (axis 2) (by simp)
    (by simp))

theorem subset_twoQubitTables_of_keeps_unitaryGen {K : Set (Table (Fin 3))} (hK : ChanceTables K)
    (hU : ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian → Keeps K (unitaryGen H)) :
    K ⊆ twoQubitTables := by
  intro w hw
  rw [mem_twoQubitTables_iff]
  refine ⟨?_, ?_⟩
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨tableMatrix_isHermitian w, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨r, ψ, -, hψ, rfl⟩ := exists_unit_scale x hx
      have h1 := pureQuestion_nonneg_of_keeps_unitaryGen hK hU hw ψ hψ
      rw [trace_mul_comm, pureState, trace_mul_vecMulVec] at h1
      have h2 : (star ψ ⬝ᵥ tableMatrix w *ᵥ ψ).im = 0 := by
        simpa using (tableMatrix_isHermitian w).im_star_dotProduct_mulVec_self ψ
      have h3 : 0 ≤ star ψ ⬝ᵥ tableMatrix w *ᵥ ψ := Complex.nonneg_iff.2 ⟨h1, h2.symm⟩
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
      exact smul_nonneg (star_mul_self_nonneg (r : ℂ)) h3
  · have htr : (tableMatrix w).trace = (w (none, none) : ℂ) := by
      simp only [tableMatrix, trace_smul, trace_sum]
      have h : ∑ p : Option (Fin 3) × Option (Fin 3),
          (w p : ℂ) • (pauli p.1 ⊗ₖ pauli p.2).trace = (w (none, none) : ℂ) * 4 := by
        rw [sum_eq_single (none, none)]
        · have h1 : (pauli none ⊗ₖ pauli none).trace = 4 := by
            have := pauli_kronecker_trace (none, none) (none, none)
            simp [pauli] at this ⊢
          rw [h1, smul_eq_mul]
        · intro p _ hp
          have h0 : (pauli p.1 ⊗ₖ pauli p.2).trace = 0 := by
            have := pauli_kronecker_trace (none, none) p
            simpa [pauli, Ne.symm hp] using this
          rw [h0, smul_zero]
        · intro h; exact absurd (mem_univ _) h
      rw [h, smul_eq_mul]
      push_cast
      ring
    have h1 : w (none, none) = 1 := by
      have ht := hK.total w hw
      rw [ev_apply, sum_eq_single (none, none)] at ht
      · simpa [one] using ht
      · rintro ⟨a, b⟩ _ hne
        rcases a with _ | _ <;> rcases b with _ | _
        · exact absurd rfl hne
        · simp [one]
        · simp [one]
        · simp [one]
      · intro h; exact absurd (mem_univ _) h
    rw [htr, h1, Complex.ofReal_one]

end UnitaryFlows

section MainTheorems

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}

private theorem table_mix (R : ReadByParts (ball 3) (ball 3) P) (ρ₁ ρ₂ : P.states)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    R.table (P.mix ρ₁ ρ₂ a b ha hb hab) = a • R.table ρ₁ + b • R.table ρ₂ := by
  funext p
  obtain ⟨c, s, hs⟩ := R.table_entry p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs, Question.yes_mix, mul_add,
    sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun i _ => by ring

private theorem chanceTables_flipSecondY {K : Set (Table (Fin 3))} (hK : ChanceTables K) :
    ChanceTables (flipSecondY '' K) := by
  have himg : flipSecondY '' K = flipSecondYCLM ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change flipSecondY (flipSecondY z) ∈ K
      rwa [flipSecondY_involutive]
    · intro hw
      exact ⟨flipSecondY w, hw, flipSecondY_involutive w⟩
  have href : ∀ x : E 3, flipRowY (one + hat x) =
      one + hat (WithLp.toLp 2 fun i : Fin 3 => if i = 1 then -x i else x i) :=
    fun x => by
      ext o
      rcases o with _ | i
      · simp [flipRowY, one, hat]
      · fin_cases i <;> simp [flipRowY, one, hat]
  have hnorm : ∀ x : E 3,
      ‖(WithLp.toLp 2 fun i : Fin 3 => if i = 1 then -x i else x i : E 3)‖ = ‖x‖ := fun x => by
    have hsq : ‖(WithLp.toLp 2 fun i : Fin 3 => if i = 1 then -x i else x i : E 3)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      simp [norm_sq_three]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  refine ⟨himg ▸ hK.closed.preimage flipSecondYCLM.continuous, ?_, ?_, ?_⟩
  · intro x y hx hy
    let y' : E 3 := WithLp.toLp 2 fun i : Fin 3 => if i = 1 then -y i else y i
    have hy' : ‖y'‖ ≤ 1 := by rwa [hnorm y]
    refine ⟨tens (one + hat x) (one + hat y'), hK.product_mem x y' hx hy', ?_⟩
    rw [flipSecondY_tens, href y']
    congr 1
    congr 1
    congr 1
    ext i
    fin_cases i <;> simp [y']
  · rintro _ ⟨w, hw, rfl⟩
    rw [ev_flipSecondY, show flipRowY (one : Row (Fin 3)) = one by
      ext o; rcases o with _ | i <;> simp [flipRowY, one]]
    exact hK.total w hw
  · rintro _ ⟨w, hw, rfl⟩ u v hu hv
    rw [ev_flipSecondY, href v]
    exact hK.chance w hw u _ hu (by rwa [hnorm v])

theorem closure_table_eq_twoQubit_or_partialTranspose (R : ReadByParts (ball 3) (ball 3) P)
    (h₁ : R.TurnsFirst) (h₂ : R.TurnsSecond) (h : R.Interacts) :
    closure (Set.range R.table) = twoQubitTables ∨
      closure (Set.range R.table) = partialTransposeTables := by
  have hconv_range : Convex ℝ (Set.range R.table) := by
    rintro _ ⟨ρ₁, rfl⟩ _ ⟨ρ₂, rfl⟩ a b ha hb hab
    exact ⟨P.mix ρ₁ ρ₂ a b ha hb hab, table_mix R ρ₁ ρ₂ a b ha hb hab⟩
  have hconv : Convex ℝ (closure (Set.range R.table)) := hconv_range.closure
  have hK : ChanceTables (closure (Set.range R.table)) := R.chanceTables
  rcases keeps_unitaryGen_or_partialTranspose hK (R.adjoin_first (by decide) h₁)
      (R.adjoin_second (by decide) h₂) (R.coupling_of_interacts h) with hU | hU
  · left
    exact Set.Subset.antisymm (subset_twoQubitTables_of_keeps_unitaryGen hK hU)
      (twoQubitTables_subset_of_keeps_unitaryGen hK hconv hU)
  · right
    have hK' : ChanceTables (flipSecondY '' closure (Set.range R.table)) :=
      chanceTables_flipSecondY hK
    have hconv' : Convex ℝ (flipSecondY '' closure (Set.range R.table)) :=
      hconv.linear_image flipSecondYCLM.toLinearMap
    have heq : flipSecondY '' closure (Set.range R.table) = twoQubitTables :=
      Set.Subset.antisymm (subset_twoQubitTables_of_keeps_unitaryGen hK' hU)
        (twoQubitTables_subset_of_keeps_unitaryGen hK' hconv' hU)
    have hinv : flipSecondY '' (flipSecondY '' closure (Set.range R.table)) =
        closure (Set.range R.table) := by
      ext w
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rwa [flipSecondY_involutive]
      · intro hw
        exact ⟨flipSecondY w, ⟨w, hw, rfl⟩, flipSecondY_involutive w⟩
    rw [← hinv, heq, partialTransposeTables_eq_image_flipSecondY]

theorem range_table_and_sameStates_of_isClosed (R : ReadByParts (ball 3) (ball 3) P)
    (h₁ : R.TurnsFirst) (h₂ : R.TurnsSecond) (h : R.Interacts)
    (hcl : IsClosed (Set.range R.table)) :
    (Set.range R.table = twoQubitTables ∨ Set.range R.table = partialTransposeTables) ∧
      Nonempty (SameStates P (quantum (Fin 2 × Fin 2))) := by
  have hcl_eq := closure_table_eq_twoQubit_or_partialTranspose R h₁ h₂ h
  rw [hcl.closure_eq] at hcl_eq
  refine ⟨hcl_eq, ?_⟩
  rcases hcl_eq with hq | hpt
  · have hmem : ∀ ρ : P.states, tableMatrix (R.table ρ) ∈ (quantum (Fin 2 × Fin 2)).states :=
      fun ρ => (mem_twoQubitTables_iff _).1 (hq ▸ ⟨ρ, rfl⟩)
    have hsurj : ∀ σ : (quantum (Fin 2 × Fin 2)).states,
        ∃ ρ : P.states, R.table ρ = matrixTable σ.val := fun σ => by
      change matrixTable σ.val ∈ Set.range R.table
      rw [hq]
      exact ⟨σ.val, σ.property, rfl⟩
    refine ⟨{
      toFun := fun ρ => ⟨tableMatrix (R.table ρ), hmem ρ⟩
      invFun := fun σ => (hsurj σ).choose
      left_inv := fun ρ => R.table_injective (by
        have hc := (hsurj ⟨tableMatrix (R.table ρ), hmem ρ⟩).choose_spec
        simpa [matrixTable_tableMatrix] using hc)
      right_inv := fun σ => Subtype.ext (by
        have hc := (hsurj σ).choose_spec
        simpa [hc] using tableMatrix_matrixTable σ.property.1.1)
      map_mix := fun ρ₁ ρ₂ a b ha hb hab => Subtype.ext (by
        change tableMatrix (R.table (P.mix ρ₁ ρ₂ a b ha hb hab)) =
          a • tableMatrix (R.table ρ₁) + b • tableMatrix (R.table ρ₂)
        rw [table_mix, tableMatrix_add, tableMatrix_smul, tableMatrix_smul, real_smul_matrix,
          real_smul_matrix])
    }⟩
  · have hmem : ∀ ρ : P.states,
        partialTransposeRight (tableMatrix (R.table ρ)) ∈ (quantum (Fin 2 × Fin 2)).states :=
      fun ρ => (mem_partialTransposeTables_iff _).1 (hpt ▸ ⟨ρ, rfl⟩)
    have hsurj : ∀ σ : (quantum (Fin 2 × Fin 2)).states,
        ∃ ρ : P.states, R.table ρ = flipSecondY (matrixTable σ.val) := fun σ => by
      change flipSecondY (matrixTable σ.val) ∈ Set.range R.table
      rw [hpt, partialTransposeTables_eq_image_flipSecondY]
      exact ⟨matrixTable σ.val, ⟨σ.val, σ.property, rfl⟩, rfl⟩
    have hpt_lin_add : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        partialTransposeRight (A + B) = partialTransposeRight A + partialTransposeRight B :=
      fun _ _ => rfl
    have hpt_lin_smul : ∀ (c : ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        partialTransposeRight (c • A) = c • partialTransposeRight A :=
      fun _ _ => rfl
    have hpt_inv : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        partialTransposeRight (partialTransposeRight M) = M := fun _ => rfl
    refine ⟨{
      toFun := fun ρ => ⟨partialTransposeRight (tableMatrix (R.table ρ)), hmem ρ⟩
      invFun := fun σ => (hsurj σ).choose
      left_inv := fun ρ => R.table_injective (by
        have hc := (hsurj ⟨partialTransposeRight (tableMatrix (R.table ρ)), hmem ρ⟩).choose_spec
        rw [hc, matrixTable_partialTransposeRight, matrixTable_tableMatrix, flipSecondY_involutive])
      right_inv := fun σ => Subtype.ext (by
        have hc := (hsurj σ).choose_spec
        change partialTransposeRight (tableMatrix (R.table (hsurj σ).choose)) = σ.val
        rw [hc]
        have h1 := matrixTable_partialTransposeRight (tableMatrix (matrixTable σ.val))
        rw [matrixTable_tableMatrix] at h1
        have h2 : tableMatrix (flipSecondY (matrixTable σ.val)) =
            partialTransposeRight (tableMatrix (matrixTable σ.val)) := by
          rw [← h1, tableMatrix_matrixTable (partialTransposeRight_isHermitian
            (tableMatrix_isHermitian _))]
        rw [h2, hpt_inv, tableMatrix_matrixTable σ.property.1.1])
      map_mix := fun ρ₁ ρ₂ a b ha hb hab => Subtype.ext (by
        change partialTransposeRight (tableMatrix (R.table (P.mix ρ₁ ρ₂ a b ha hb hab))) =
          a • partialTransposeRight (tableMatrix (R.table ρ₁)) +
            b • partialTransposeRight (tableMatrix (R.table ρ₂))
        rw [table_mix, tableMatrix_add, tableMatrix_smul, tableMatrix_smul, hpt_lin_add,
          hpt_lin_smul, hpt_lin_smul, real_smul_matrix, real_smul_matrix])
    }⟩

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
  have hcl : IsClosed (Set.range twoQubitPair.table) := by
    rw [range_twoQubitPair_table]
    exact isClosed_twoQubitTables
  have hceq : closure (Set.range twoQubitPair.table) = twoQubitTables := by
    rw [hcl.closure_eq, range_twoQubitPair_table]
  exact ⟨qubits_turnsFirst.parts _ _, qubits_turnsSecond.parts _ _, qubits_interact.parts _ _,
    hcl, hceq, hceq.symm ▸ twoQubitTables_ne_partialTransposeTables⟩

private theorem ev_smul_left (c : ℝ) (ξ η : Row (Fin 3)) (w : Table (Fin 3)) :
    ev (c • ξ) η w = c * ev ξ η w := by
  simp only [ev_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun p _ => by ring

private theorem ev_add_left (ξ₁ ξ₂ η : Row (Fin 3)) (w : Table (Fin 3)) :
    ev (ξ₁ + ξ₂) η w = ev ξ₁ η w + ev ξ₂ η w := by
  simp only [ev_apply, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

private theorem ev_smul_right (c : ℝ) (ξ η : Row (Fin 3)) (w : Table (Fin 3)) :
    ev ξ (c • η) w = c * ev ξ η w := by
  simp only [ev_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun p _ => by ring

private theorem ev_add_right (ξ η₁ η₂ : Row (Fin 3)) (w : Table (Fin 3)) :
    ev ξ (η₁ + η₂) w = ev ξ η₁ w + ev ξ η₂ w := by
  simp only [ev_apply, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

private theorem ev_neg_right (ξ η : Row (Fin 3)) (w : Table (Fin 3)) :
    ev ξ (-η) w = -ev ξ η w := by
  simp only [ev_apply, Pi.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem partialTransposedQubitPair_witness :
    partialTransposedQubitPair.TurnsFirst ∧
      partialTransposedQubitPair.TurnsSecond ∧
      partialTransposedQubitPair.Interacts ∧
      IsClosed (Set.range partialTransposedQubitPair.table) ∧
      closure (Set.range partialTransposedQubitPair.table) = partialTransposeTables ∧
      closure (Set.range partialTransposedQubitPair.table) ≠ twoQubitTables := by
  have htab : ∀ ρ : (quantum (Fin 2 × Fin 2)).states,
      partialTransposedQubitPair.table ρ = flipSecondY (twoQubitPair.table ρ) := by
    intro ρ
    have hall : reflectY.pull (Question.always (ball 3)) = Question.always (ball 3) :=
      Question.ext (funext fun _ => rfl)
    have hax0 : reflectY.pull (axisQuestion (0 : Fin 3)) = axisQuestion 0 :=
      Question.ext (funext fun ω => by simp [SameStates.pull, reflectY, reflectYVec, axisQuestion])
    have hax2 : reflectY.pull (axisQuestion (2 : Fin 3)) = axisQuestion 2 :=
      Question.ext (funext fun ω => by simp [SameStates.pull, reflectY, reflectYVec, axisQuestion])
    have hax1 : ∀ ω : (ball 3).states,
        (reflectY.pull (axisQuestion (1 : Fin 3))).yes ω =
          dot ((1 / 2 : ℝ) • (one + hat (-axis 1))) (stateRow ω) := fun ω => by
      have := ReadByParts.facing_row (-axis 1) (by simp) ω
      simpa [SameStates.pull, reflectY, reflectYVec, axisQuestion, ReadByParts.facing,
        inner_neg_left, inner_axis] using this
    have hax1_orig : ∀ ω : (ball 3).states,
        (axisQuestion (1 : Fin 3)).yes ω =
          dot ((1 / 2 : ℝ) • (one + hat (axis 1))) (stateRow ω) := fun ω => by
      have := ReadByParts.facing_row (axis 1) (by simp) ω
      simpa [axisQuestion, ReadByParts.facing, inner_axis] using this
    have hpick2 : ∀ (q : Question (ball 3)) (o : Option (Fin 3)),
        ReadByParts.pick o (fun r => (partialTransposedQubitPair.both q r).yes ρ) =
          (if o = some (1 : Fin 3) then -1 else 1) *
            ReadByParts.pick o (fun r => (twoQubitPair.both q r).yes ρ) := by
      intro q o
      have hid : (idSameStates (ball 3)).pull q = q := Question.ext (funext fun _ => rfl)
      rcases o with _ | j
      · simp [ReadByParts.pick, partialTransposedQubitPair, ReadByParts.parts, hid, hall]
      · fin_cases j
        · simp [ReadByParts.pick, partialTransposedQubitPair, ReadByParts.parts, hid, hall, hax0]
        · obtain ⟨ξ, hξ⟩ := exists_row q
          simp only [Fin.mk_one, ReadByParts.pick, Option.elim, partialTransposedQubitPair,
            ReadByParts.parts, hid, hall, ite_true]
          rw [twoQubitPair.both_eq hξ hax1, twoQubitPair.both_eq hξ ReadByParts.always_row,
            twoQubitPair.both_eq hξ hax1_orig, map_neg, ev_smul_right, ev_add_right, ev_neg_right,
            ev_smul_right, ev_add_right]
          ring
        · simp [ReadByParts.pick, partialTransposedQubitPair, ReadByParts.parts, hid, hall, hax2]
    funext ⟨a, b⟩
    simp only [ReadByParts.table, flipSecondY]
    simp only [hpick2]
    have hpick_const : ∀ (c : ℝ) (f : Question (ball 3) → ℝ),
        ReadByParts.pick a (fun q => c * f q) = c * ReadByParts.pick a f := fun c f => by
      rcases a with _ | i
      · rfl
      · simp only [ReadByParts.pick, Option.elim]; ring
    rw [hpick_const]
    split_ifs <;> ring
  have hrange : Set.range partialTransposedQubitPair.table = partialTransposeTables := by
    rw [partialTransposeTables_eq_image_flipSecondY, ← range_twoQubitPair_table]
    ext w
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨ρ, rfl⟩
      exact ⟨twoQubitPair.table ρ, ⟨ρ, rfl⟩, (htab ρ).symm⟩
    · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
      exact ⟨ρ, htab ρ⟩
  have hcl : IsClosed (Set.range partialTransposedQubitPair.table) := by
    rw [hrange, partialTransposeTables_eq_image_flipSecondY]
    have himg : flipSecondY '' twoQubitTables = flipSecondYCLM ⁻¹' twoQubitTables := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        change flipSecondY (flipSecondY z) ∈ twoQubitTables
        rwa [flipSecondY_involutive]
      · intro hw
        exact ⟨flipSecondY w, hw, flipSecondY_involutive w⟩
    rw [himg]
    exact isClosed_twoQubitTables.preimage flipSecondYCLM.continuous
  have hceq : closure (Set.range partialTransposedQubitPair.table) = partialTransposeTables := by
    rw [hcl.closure_eq, hrange]
  have hw := twoQubitPair_witness
  exact ⟨hw.1.parts _ _, hw.2.1.parts _ _, hw.2.2.1.parts _ _, hcl, hceq,
    hceq.symm ▸ twoQubitTables_ne_partialTransposeTables.symm⟩

theorem separablePair_three_noninteracting_counterexample :
    (separablePair 3).TurnsFirst ∧ (separablePair 3).TurnsSecond ∧
      ¬(separablePair 3).Interacts ∧
      closure (Set.range (separablePair 3).table) ≠ twoQubitTables ∧
      closure (Set.range (separablePair 3).table) ≠ partialTransposeTables := by
  have ht1 : (separablePair 3).TurnsFirst := separable_turnsFirst (by norm_num)
  have ht2 : (separablePair 3).TurnsSecond := separable_turnsSecond (by norm_num)
  have htab : ∀ ρ : (separable 3).states, (separablePair 3).table ρ = (ρ : Table (Fin 3)) := by
    intro ρ
    have hall : rowOf (Question.always (ball 3)) = one := rowOf_eq ReadByParts.always_row
    have hax : ∀ i : Fin 3, rowOf (axisQuestion i) = (1 / 2 : ℝ) • (one + hat (axis i)) :=
      fun i => rowOf_eq fun ω => by
        rw [← ReadByParts.facing_row (axis i) (by simp)]
        simp [axisQuestion, ReadByParts.facing, inner_axis]
    have hpick2 : ∀ (q : Question (ball 3)) (b : Option (Fin 3)),
        ReadByParts.pick b (fun r => ((separablePair 3).both q r).yes ρ) =
          ev (rowOf q) (Pi.single b 1) (ρ : Table (Fin 3)) := by
      intro q b
      rcases b with _ | j
      · simp [ReadByParts.pick, separablePair, separableBoth, hall, one_eq_single]
      · simp only [ReadByParts.pick, Option.elim, separablePair, separableBoth, hax, hall]
        have hhat : hat (axis j) = (Pi.single (some j) (1 : ℝ) : Row (Fin 3)) := by
          ext o; rcases o with _ | k
          · simp [hat]
          · simp [hat, Pi.single_apply]
        rw [← hhat, ev_smul_right, ev_add_right]
        ring
    funext ⟨a, b⟩
    simp only [ReadByParts.table, hpick2]
    rcases a with _ | i
    · simp only [ReadByParts.pick, Option.elim, hall, one_eq_single, ev_apply]
      rw [sum_eq_single (none, b)]
      · simp
      · rintro ⟨c, d⟩ _ hne
        by_cases hc : c = none
        · subst hc
          have hd : d ≠ b := fun h => hne (by rw [h])
          simp [hd]
        · simp [hc]
      · intro h; exact absurd (mem_univ _) h
    · simp only [ReadByParts.pick, Option.elim, hax, hall]
      have hhat : hat (axis i) = (Pi.single (some i) (1 : ℝ) : Row (Fin 3)) := by
        ext o; rcases o with _ | k
        · simp [hat]
        · simp [hat, Pi.single_apply]
      have hstep : 2 * ev ((1 / 2 : ℝ) • (one + hat (axis i))) (Pi.single b 1)
          (ρ : Table (Fin 3)) - ev one (Pi.single b 1) (ρ : Table (Fin 3)) =
          ev (Pi.single (some i) 1) (Pi.single b 1) (ρ : Table (Fin 3)) := by
        rw [← hhat, ev_smul_left, ev_add_left]
        ring
      rw [hstep, ev_apply, sum_eq_single (some i, b)]
      · simp
      · rintro ⟨c, d⟩ _ hne
        by_cases hc : c = some i
        · subst hc
          have hd : d ≠ b := fun h => hne (by rw [h])
          simp [hd]
        · simp [hc]
      · intro h; exact absurd (mem_univ _) h
  let L₁ : Table (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w (some 0, some 0) + w (some 1, some 1) + w (some 2, some 2)
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let L₂ : Table (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w (some 0, some 0) - w (some 1, some 1) + w (some 2, some 2)
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL1_ge : ∀ w ∈ closure (Set.range (separablePair 3).table), -1 ≤ L₁ w := by
    have hcl : IsClosed {w : Table (Fin 3) | -1 ≤ L₁ w} :=
      isClosed_le continuous_const L₁.continuous_of_finiteDimensional
    refine closure_minimal ?_ hcl
    rintro _ ⟨ρ, rfl⟩
    rw [htab ρ]
    refine separable_induction (p := fun w => -1 ≤ L₁ w) (convex_halfSpace_ge L₁.isLinear (-1))
      (fun ω τ => ?_) ρ
    have h1 : L₁ (tens (stateRow ω) (stateRow τ)) = inner ℝ (ω : E 3) (τ : E 3) := by
      simp [L₁, tens, stateRow, one, hat, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    rw [h1]
    have hcs := (abs_le.1 (abs_real_inner_le_norm (ω : E 3) (τ : E 3))).1
    have hmul : ‖(ω : E 3)‖ * ‖(τ : E 3)‖ ≤ 1 := by
      nlinarith [ball_norm_le ω, ball_norm_le τ, norm_nonneg (ω : E 3), norm_nonneg (τ : E 3)]
    linarith
  have hL2_ge : ∀ w ∈ closure (Set.range (separablePair 3).table), -1 ≤ L₂ w := by
    have hcl : IsClosed {w : Table (Fin 3) | -1 ≤ L₂ w} :=
      isClosed_le continuous_const L₂.continuous_of_finiteDimensional
    refine closure_minimal ?_ hcl
    rintro _ ⟨ρ, rfl⟩
    rw [htab ρ]
    refine separable_induction (p := fun w => -1 ≤ L₂ w) (convex_halfSpace_ge L₂.isLinear (-1))
      (fun ω τ => ?_) ρ
    have h1 : L₂ (tens (stateRow ω) (stateRow τ)) = inner ℝ (ω : E 3) (reflectYVec τ) := by
      simp [L₂, tens, stateRow, one, hat, reflectYVec, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    rw [h1]
    have hcs := (abs_le.1 (abs_real_inner_le_norm (ω : E 3) (reflectYVec τ))).1
    have hmul : ‖(ω : E 3)‖ * ‖reflectYVec τ‖ ≤ 1 := by
      rw [norm_reflectYVec]
      nlinarith [ball_norm_le ω, ball_norm_le τ, norm_nonneg (ω : E 3), norm_nonneg (τ : E 3)]
    linarith
  let v : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • vecMulVec v (star v)
  have hρ : ρ ∈ (quantum (Fin 2 × Fin 2)).states := by
    refine ⟨?_, ?_⟩
    · rw [show ρ = (1 / 2 : ℝ) • vecMulVec v (star v) from (real_smul_matrix _ _).symm]
      exact (posSemidef_vecMulVec_self_star v).smul (by norm_num)
    · rw [trace_smul, trace_vecMulVec, dotProduct, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, v, Pi.star_apply, smul_eq_mul]
      norm_num
  have hdiag : ∀ k : Fin 3, matrixTable ρ (some k, some k) = -1 := fun k => by
    fin_cases k <;> (
      simp only [matrixTable, ρ, pauli, trace, diag_apply, Matrix.mul_apply, Matrix.smul_apply,
        vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, v,
        Pi.star_apply, smul_eq_mul]
      norm_num)
  have hne1 : closure (Set.range (separablePair 3).table) ≠ twoQubitTables := by
    intro heq
    have hmem : matrixTable ρ ∈ closure (Set.range (separablePair 3).table) := by
      rw [heq]; exact ⟨ρ, hρ, rfl⟩
    have hge := hL1_ge _ hmem
    simp only [L₁, LinearMap.coe_mk, AddHom.coe_mk, hdiag] at hge
    norm_num at hge
  have hne2 : closure (Set.range (separablePair 3).table) ≠ partialTransposeTables := by
    intro heq
    have hmem : flipSecondY (matrixTable ρ) ∈ closure (Set.range (separablePair 3).table) := by
      rw [heq, partialTransposeTables_eq_image_flipSecondY]
      exact ⟨matrixTable ρ, ⟨ρ, hρ, rfl⟩, rfl⟩
    have hge := hL2_ge _ hmem
    simp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, flipSecondY, hdiag] at hge
    norm_num at hge
  refine ⟨ht1, ht2, fun hint => ?_, hne1, hne2⟩
  rcases closure_table_eq_twoQubit_or_partialTranspose (separablePair 3) ht1 ht2 hint with h | h
  · exact hne1 h
  · exact hne2 h

end Witnesses

assert_no_sorry question_of_affine_unit_interval
assert_pure_kernel question_of_affine_unit_interval
assert_statement_coupled question_of_affine_unit_interval [StateSpace, Question]

assert_no_sorry question_iff_affine_unit_interval
assert_pure_kernel question_iff_affine_unit_interval
assert_statement_coupled question_iff_affine_unit_interval [StateSpace, Question]

assert_no_sorry tableMatrix_isHermitian
assert_pure_kernel tableMatrix_isHermitian

assert_no_sorry matrixTable_tableMatrix
assert_pure_kernel matrixTable_tableMatrix

assert_no_sorry tableMatrix_matrixTable
assert_pure_kernel tableMatrix_matrixTable

assert_no_sorry twoQubitPair_table_eq
assert_pure_kernel twoQubitPair_table_eq

assert_no_sorry range_twoQubitPair_table
assert_pure_kernel range_twoQubitPair_table

assert_no_sorry mem_twoQubitTables_iff
assert_pure_kernel mem_twoQubitTables_iff

assert_no_sorry isClosed_twoQubitTables
assert_pure_kernel isClosed_twoQubitTables

assert_no_sorry matrixTable_partialTransposeRight
assert_pure_kernel matrixTable_partialTransposeRight

assert_no_sorry partialTransposeTables_eq_image_flipSecondY
assert_pure_kernel partialTransposeTables_eq_image_flipSecondY

assert_no_sorry partialTransposeLeft_tables_eq
assert_pure_kernel partialTransposeLeft_tables_eq

assert_no_sorry mem_partialTransposeTables_iff
assert_pure_kernel mem_partialTransposeTables_iff

assert_no_sorry twoQubitTables_ne_partialTransposeTables
assert_pure_kernel twoQubitTables_ne_partialTransposeTables

assert_no_sorry keeps_unitaryGen_or_partialTranspose
assert_pure_kernel keeps_unitaryGen_or_partialTranspose
assert_statement_coupled keeps_unitaryGen_or_partialTranspose
  [ChanceTables, leftTurns, FourForm.swap, Keeps, unitaryGen, flipSecondY]

assert_no_sorry pureState_table_mem_of_keeps_unitaryGen
assert_pure_kernel pureState_table_mem_of_keeps_unitaryGen
assert_statement_coupled pureState_table_mem_of_keeps_unitaryGen
  [ChanceTables, Keeps, unitaryGen, pureState, matrixTable]

assert_no_sorry twoQubitTables_subset_of_keeps_unitaryGen
assert_pure_kernel twoQubitTables_subset_of_keeps_unitaryGen
assert_statement_coupled twoQubitTables_subset_of_keeps_unitaryGen
  [ChanceTables, Keeps, unitaryGen, twoQubitTables]

assert_no_sorry pureQuestion_nonneg_of_keeps_unitaryGen
assert_pure_kernel pureQuestion_nonneg_of_keeps_unitaryGen
assert_statement_coupled pureQuestion_nonneg_of_keeps_unitaryGen
  [ChanceTables, Keeps, unitaryGen, pureState, tableMatrix]

assert_no_sorry subset_twoQubitTables_of_keeps_unitaryGen
assert_pure_kernel subset_twoQubitTables_of_keeps_unitaryGen
assert_statement_coupled subset_twoQubitTables_of_keeps_unitaryGen
  [ChanceTables, Keeps, unitaryGen, twoQubitTables]

assert_no_sorry closure_table_eq_twoQubit_or_partialTranspose
assert_pure_kernel closure_table_eq_twoQubit_or_partialTranspose
assert_statement_coupled closure_table_eq_twoQubit_or_partialTranspose
  [ReadByParts, ball, ReadByParts.TurnsFirst, ReadByParts.TurnsSecond, ReadByParts.Interacts,
    ReadByParts.table, twoQubitTables, partialTransposeTables]

assert_no_sorry range_table_and_sameStates_of_isClosed
assert_pure_kernel range_table_and_sameStates_of_isClosed
assert_statement_coupled range_table_and_sameStates_of_isClosed
  [ReadByParts, ball, ReadByParts.TurnsFirst, ReadByParts.TurnsSecond, ReadByParts.Interacts,
    ReadByParts.table, twoQubitTables, partialTransposeTables, SameStates, quantum]

assert_no_sorry twoQubitPair_witness
assert_pure_kernel twoQubitPair_witness
assert_statement_coupled twoQubitPair_witness
  [twoQubitPair, ReadByParts.TurnsFirst, ReadByParts.TurnsSecond, ReadByParts.Interacts,
    ReadByParts.table, twoQubitTables, partialTransposeTables]

assert_no_sorry partialTransposedQubitPair_witness
assert_pure_kernel partialTransposedQubitPair_witness
assert_statement_coupled partialTransposedQubitPair_witness
  [partialTransposedQubitPair, ReadByParts.TurnsFirst, ReadByParts.TurnsSecond,
    ReadByParts.Interacts, ReadByParts.table, partialTransposeTables, twoQubitTables]

assert_no_sorry separablePair_three_noninteracting_counterexample
assert_pure_kernel separablePair_three_noninteracting_counterexample
assert_statement_coupled separablePair_three_noninteracting_counterexample
  [separablePair, ReadByParts.TurnsFirst, ReadByParts.TurnsSecond, ReadByParts.Interacts,
    ReadByParts.table, twoQubitTables, partialTransposeTables]

end PhysProof.ItFromBit
