import PhysProof.Foundations.ItFromBit.ManyQubitsConnectedGraph
import Mathlib.Analysis.Matrix.Normed

/-! Many qubits from a level theory — Recursive 2^n-level MState equivalence from LevelTheory.pair assuming 3-ball at N=2, associativity, motion extension, closed states, affine questions; parts may be mirrored. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder MatrixOrder

section OperationalRules

def LevelTheory.PairAssoc {V : ℕ → Type*} [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) : Prop :=
  ∀ (A B C : ℕ) [NeZero A] [NeZero B] [NeZero C],
    ∃ e : SameStates (Θ.system ((A * B) * C)) (Θ.system (A * (B * C))),
      ∀ (qA : Question (Θ.system A)) (qB : Question (Θ.system B)) (qC : Question (Θ.system C))
        (ρ : (Θ.system ((A * B) * C)).states),
        ((Θ.pair A (B * C)).both qA ((Θ.pair B C).both qB qC)).yes (e.toEquiv ρ) =
          ((Θ.pair (A * B) C).both ((Θ.pair A B).both qA qB) qC).yes ρ

def LevelTheory.PairExtendsMotion {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) : Prop :=
  (∀ (M N : ℕ) [NeZero M] [NeZero N] (φ : Motion (Θ.system M)),
    ∃ Φ : Motion (Θ.system (M * N)), (Θ.pair M N).MovesFirst φ Φ) ∧
  (∀ (M N : ℕ) [NeZero M] [NeZero N] (ψ : Motion (Θ.system N)),
    ∃ Ψ : Motion (Θ.system (M * N)), (Θ.pair M N).MovesSecond ψ Ψ)

end OperationalRules

section RecursiveFactorization

private theorem levelTheory_questions_separate_aux {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M * 1 = N) {ρ ρ' : (Θ.system N).states}
    (h : ∀ q : Question (Θ.system N), q.yes ρ = q.yes ρ') : ρ = ρ' := by
  subst hMN
  exact (Θ.pair M 1).parts_suffice ρ ρ' fun q r => h ((Θ.pair M 1).both q r)

private theorem levelTheory_questions_separate {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) (N : ℕ) [NeZero N]
    {ρ ρ' : (Θ.system N).states} (h : ∀ q : Question (Θ.system N), q.yes ρ = q.yes ρ') :
    ρ = ρ' :=
  levelTheory_questions_separate_aux Θ (Nat.mul_one N) h

private theorem levelTheory_system_one_subsingleton {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) : Subsingleton (Θ.system 1).states := by
  have : FiniteDimensional ℝ (Θ.system 1).readings := Θ.finite 1
  have hcount : Module.finrank ℝ (Θ.system 1).readings = 1 := by
    have h1 := Θ.parameterCount.one
    rwa [Θ.levelCount_eq 1] at h1
  let oneVec : (Θ.system 1).readings :=
    ⟨(Question.always (Θ.system 1)).yes, Submodule.subset_span ⟨Question.always (Θ.system 1), rfl⟩⟩
  have hone_ne : oneVec ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := (Θ.system 1).nonempty
    have hv := congrFun (congrArg Subtype.val h0) ⟨x, hx⟩
    simp [oneVec, Question.always] at hv
  have hspan : Submodule.span ℝ ({oneVec} : Set (Θ.system 1).readings) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton hone_ne).trans hcount.symm)
  refine ⟨fun ρ ρ' => levelTheory_questions_separate Θ 1 fun q => ?_⟩
  let qVec : (Θ.system 1).readings := ⟨q.yes, Submodule.subset_span ⟨q, rfl⟩⟩
  have hmem : qVec ∈ Submodule.span ℝ ({oneVec} : Set (Θ.system 1).readings) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hq : ∀ τ : (Θ.system 1).states, q.yes τ = c := fun τ => by
    have hv := congrFun (congrArg Subtype.val hc) τ
    simpa [oneVec, qVec, Question.always] using hv.symm
  rw [hq ρ, hq ρ']

noncomputable def ReadByNParts.snoc {n : ℕ} {V U U' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup U'] [Module ℝ U']
    {S : StateSpace V} {P : StateSpace U} {P' : StateSpace U'}
    (R : ReadByNParts n S P) (Q : ReadByParts P S P') : ReadByNParts (n + 1) S P' where
  joint qs := Q.both (R.joint (fun i => qs i.castSucc)) (qs (Fin.last n))
  prod ωs := Q.prod (R.prod (fun i => ωs i.castSucc)) (ωs (Fin.last n))
  joint_prod qs ωs := by
    rw [Q.both_prod, R.joint_prod, Fin.prod_univ_castSucc]
  joint_always ρ := by
    have hall : R.joint (fun _ => Question.always S) = Question.always P :=
      Question.ext (funext R.joint_always)
    rw [hall]
    exact Q.both_always ρ
  part_given ρ i qs := by
    refine Fin.lastCases ?_ ?_ i
    · obtain ⟨c, τ, hτ⟩ := Q.right_given ρ (R.joint (fun k => qs k.castSucc))
      refine ⟨c, τ, fun q => ?_⟩
      have hinit : (fun k : Fin n => Function.update qs (Fin.last n) q k.castSucc) =
          fun k => qs k.castSucc :=
        funext fun k => Function.update_of_ne (Fin.castSucc_ne_last k) _ _
      rw [hinit, Function.update_self]
      exact hτ q
    · intro j
      obtain ⟨c₁, σ, hσ⟩ := Q.left_given ρ (qs (Fin.last n))
      obtain ⟨c₂, ω, hω⟩ := R.part_given σ j (fun k => qs k.castSucc)
      refine ⟨c₁ * c₂, ω, fun q => ?_⟩
      have hlast : Function.update qs j.castSucc q (Fin.last n) = qs (Fin.last n) :=
        Function.update_of_ne (Fin.castSucc_ne_last j).symm _ _
      have hinit : (fun k : Fin n => Function.update qs j.castSucc q k.castSucc) =
          Function.update (fun k => qs k.castSucc) j q := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_inj.1 h)
          simp [hkj, hne]
      rw [hlast, hinit, hσ, hω, mul_assoc]
  parts_suffice ρ ρ' h := by
    refine Q.parts_suffice ρ ρ' fun p r => ?_
    obtain ⟨c, σ, hσ⟩ := Q.left_given ρ r
    obtain ⟨c', σ', hσ'⟩ := Q.left_given ρ' r
    have hjoint : ∀ qs' : Fin n → Question S,
        (Q.both (R.joint qs') r).yes ρ = (Q.both (R.joint qs') r).yes ρ' := fun qs' => by
      let qs : Fin (n + 1) → Question S := Fin.snoc qs' r
      have h1 := h qs
      have hinit : (fun k : Fin n => qs k.castSucc) = qs' := funext fun k => by
        simp [qs]
      have hlast : qs (Fin.last n) = r := by simp [qs]
      rwa [hinit, hlast] at h1
    have hall : R.joint (fun _ => Question.always S) = Question.always P :=
      Question.ext (funext R.joint_always)
    have hc : c = c' := by
      have ha := hjoint (fun _ => Question.always S)
      rw [hall, hσ, hσ'] at ha
      simpa [Question.always] using ha
    subst hc
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [hσ, hσ', zero_mul, zero_mul]
    · have hσeq : σ = σ' := R.parts_suffice σ σ' fun qs' => by
        have h1 := hjoint qs'
        rw [hσ, hσ'] at h1
        exact mul_left_cancel₀ hc0 h1
      rw [hσ, hσ', hσeq]

private noncomputable def levelTheoryReadByZero {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) :
    ReadByNParts 0 (Θ.system 2) (Θ.system 1) where
  joint _ := Question.always (Θ.system 1)
  prod _ := ⟨(Θ.system 1).nonempty.choose, (Θ.system 1).nonempty.choose_spec⟩
  joint_prod _ _ := by simp [Question.always]
  joint_always _ := rfl
  part_given _ i _ := i.elim0
  parts_suffice ρ ρ' _ := (levelTheory_system_one_subsingleton Θ).elim ρ ρ'

private noncomputable def levelTheoryReadByOne {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) :
    ReadByNParts 1 (Θ.system 2) (Θ.system 2) where
  joint qs := qs 0
  prod ωs := ωs 0
  joint_prod qs ωs := by simp
  joint_always _ := rfl
  part_given ρ i qs := ⟨1, ρ, fun q => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp⟩
  parts_suffice ρ ρ' h := levelTheory_questions_separate Θ 2 fun q => h (fun _ => q)

noncomputable def LevelTheory.readByNTwoLevel {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) :
    (n : ℕ) → ReadByNParts n (Θ.system 2) (Θ.system (2 ^ n))
  | 0 => levelTheoryReadByZero Θ
  | 1 => levelTheoryReadByOne Θ
  | m + 2 => (Θ.readByNTwoLevel (m + 1)).snoc (Θ.pair (2 ^ (m + 1)) 2)

noncomputable def LevelTheory.readByNQubits {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (n : ℕ) : ReadByNParts n (ball 3) (Θ.system (2 ^ n)) :=
  (Θ.readByNTwoLevel n).parts (fun _ => e2)

theorem LevelTheory.turnsFirst_of_turns_and_extends {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V)
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hExt : Θ.PairExtendsMotion) : (Θ.pair 2 2).TurnsFirst := by
  sorry

theorem LevelTheory.turnsSecond_of_turns_and_extends {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V)
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hExt : Θ.PairExtendsMotion) : (Θ.pair 2 2).TurnsSecond := by
  sorry

theorem LevelTheory.readByNQubits_turnsPart {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hExt : Θ.PairExtendsMotion) (n : ℕ) (i : Fin n) :
    (Θ.readByNQubits e2 n).TurnsPart i := by
  sorry

theorem LevelTheory.readByNQubits_interactionGraphConnected {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ) :
    InteractionGraphConnected (Θ.readByNQubits e2 n) := by
  sorry

theorem LevelTheory.readByNQubits_isClosed_range_table {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3)) (n : ℕ)
    (hClosed : IsClosed (Θ.system (2 ^ n)).states) :
    IsClosed (Set.range (Θ.readByNQubits e2 n).table) := by
  sorry

end RecursiveFactorization

section MainTheorems

theorem levelTheory_pow_two_mState_equiv_fin_fun_of_isClosed {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ)
    (hcl : IsClosed (Set.range (Θ.readByNQubits e2 n).table)) :
    ∃ (ε : Fin n → Bool) (φ : (Θ.system (2 ^ n)).states ≃ MState (Fin n → Fin 2))
      (ψ : Question (Θ.system (2 ^ n)) ≃ QuantumEffect (Fin n → Fin 2)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((Θ.system (2 ^ n)).mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question (Θ.system (2 ^ n))) (ρ : (Θ.system (2 ^ n)).states),
        q.yes ρ = (φ ρ).exp_val (ψ q).val) ∧
      (∀ (ωs : Fin n → (ball 3).states) (x y : Fin n → Fin 2),
        (φ ((Θ.readByNQubits e2 n).prod ωs)).m x y =
          ∏ i : Fin n,
            (mStateEquivQuantumStates.symm
              (ballIsQubit.toEquiv (if ε i then reflectY.toEquiv (ωs i) else ωs i))).m
                (x i) (y i)) := by
  sorry

theorem levelTheory_pow_two_mState_equiv_fin_fun {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ)
    (hClosed : IsClosed (Θ.system (2 ^ n)).states) :
    ∃ (ε : Fin n → Bool) (φ : (Θ.system (2 ^ n)).states ≃ MState (Fin n → Fin 2))
      (ψ : Question (Θ.system (2 ^ n)) ≃ QuantumEffect (Fin n → Fin 2)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((Θ.system (2 ^ n)).mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question (Θ.system (2 ^ n))) (ρ : (Θ.system (2 ^ n)).states),
        q.yes ρ = (φ ρ).exp_val (ψ q).val) ∧
      (∀ (ωs : Fin n → (ball 3).states) (x y : Fin n → Fin 2),
        (φ ((Θ.readByNQubits e2 n).prod ωs)).m x y =
          ∏ i : Fin n,
            (mStateEquivQuantumStates.symm
              (ballIsQubit.toEquiv (if ε i then reflectY.toEquiv (ωs i) else ωs i))).m
                (x i) (y i)) := by
  sorry

theorem levelTheory_pow_two_sameStates_quantum_of_isClosed {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ)
    (hcl : IsClosed (Set.range (Θ.readByNQubits e2 n).table)) :
    Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n)))) := by
  sorry

theorem levelTheory_pow_two_sameStates_quantum {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ)
    (hClosed : IsClosed (Θ.system (2 ^ n)).states) :
    Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n)))) := by
  sorry

theorem levelTheory_pow_two_mState_equiv_of_isClosed {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ)
    (hcl : IsClosed (Set.range (Θ.readByNQubits e2 n).table)) :
    ∃ (φ : (Θ.system (2 ^ n)).states ≃ MState (Fin (2 ^ n)))
      (ψ : Question (Θ.system (2 ^ n)) ≃ QuantumEffect (Fin (2 ^ n))),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((Θ.system (2 ^ n)).mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question (Θ.system (2 ^ n))) (ρ : (Θ.system (2 ^ n)).states),
        q.yes ρ = (φ ρ).exp_val (ψ q).val) := by
  sorry

theorem levelTheory_pow_two_mState_equiv {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ)
    (hClosed : IsClosed (Θ.system (2 ^ n)).states) :
    ∃ (φ : (Θ.system (2 ^ n)).states ≃ MState (Fin (2 ^ n)))
      (ψ : Question (Θ.system (2 ^ n)) ≃ QuantumEffect (Fin (2 ^ n))),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((Θ.system (2 ^ n)).mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question (Θ.system (2 ^ n))) (ρ : (Θ.system (2 ^ n)).states),
        q.yes ρ = (φ ρ).exp_val (ψ q).val) := by
  sorry

end MainTheorems

section QuantumWitnesses

open scoped Matrix.Norms.Elementwise

noncomputable def hermitianUnitaryFlow {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) (t : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) *
    Matrix.diagonal (fun j => Complex.exp (((t * hH.eigenvalues j : ℝ) : ℂ) * Complex.I)) *
    (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ

theorem quantumTheory_pairAssoc : quantumTheory.PairAssoc := by
  sorry

theorem quantum_motion_is_unitary {M : ℕ} [NeZero M] (φ : Motion (quantum (Fin M))) :
    ∃ (H : Matrix (Fin M) (Fin M) ℂ) (hH : H.IsHermitian),
      ∀ (t : ℝ) (ρ : (quantum (Fin M)).states),
        (φ.flow t ρ : Matrix (Fin M) (Fin M) ℂ) =
          hermitianUnitaryFlow H hH t * (ρ : Matrix (Fin M) (Fin M) ℂ) *
            (hermitianUnitaryFlow H hH t)ᴴ := by
  sorry

theorem quantumTheory_pairExtendsMotion : quantumTheory.PairExtendsMotion := by
  sorry

theorem quantumTheory_turns_two :
    ∀ ω ω' : (quantumTheory.system 2).states,
      (quantumTheory.system 2).Pure ω → (quantumTheory.system 2).Pure ω' →
      ∃ (φ : Motion (quantumTheory.system 2)) (t : ℝ), φ.flow t ω = ω' := by
  sorry

theorem quantumTheory_states_isClosed (N : ℕ) [NeZero N] :
    IsClosed (quantumTheory.system N).states := by
  sorry

theorem quantumTheory_many_qubits_witness (n : ℕ) :
    (∃ (ε : Fin n → Bool) (φ : (quantumTheory.system (2 ^ n)).states ≃ MState (Fin n → Fin 2))
        (ψ : Question (quantumTheory.system (2 ^ n)) ≃ QuantumEffect (Fin n → Fin 2)),
        (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((quantumTheory.system (2 ^ n)).mix ρ σ a b ha hb hab) =
            nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
        (∀ (q : Question (quantumTheory.system (2 ^ n)))
            (ρ : (quantumTheory.system (2 ^ n)).states),
          q.yes ρ = (φ ρ).exp_val (ψ q).val) ∧
        (∀ (ωs : Fin n → (ball 3).states) (x y : Fin n → Fin 2),
          (φ ((quantumTheory.readByNQubits quantumTheory_ball n).prod ωs)).m x y =
            ∏ i : Fin n,
              (mStateEquivQuantumStates.symm
                (ballIsQubit.toEquiv (if ε i then reflectY.toEquiv (ωs i) else ωs i))).m
                  (x i) (y i))) ∧
      Nonempty (SameStates (quantumTheory.system (2 ^ n)) (quantum (Fin (2 ^ n)))) ∧
      (∃ (φ : (quantumTheory.system (2 ^ n)).states ≃ MState (Fin (2 ^ n)))
        (ψ : Question (quantumTheory.system (2 ^ n)) ≃ QuantumEffect (Fin (2 ^ n))),
        (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((quantumTheory.system (2 ^ n)).mix ρ σ a b ha hb hab) =
            nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
        (∀ (q : Question (quantumTheory.system (2 ^ n)))
            (ρ : (quantumTheory.system (2 ^ n)).states),
          q.yes ρ = (φ ρ).exp_val (ψ q).val)) := by
  sorry

end QuantumWitnesses

assert_pure_kernel ReadByNParts.snoc
assert_pure_kernel LevelTheory.readByNTwoLevel
assert_pure_kernel LevelTheory.readByNQubits
assert_pure_kernel hermitianUnitaryFlow

end PhysProof.ItFromBit
