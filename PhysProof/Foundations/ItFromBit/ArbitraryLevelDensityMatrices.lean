import PhysProof.Foundations.ItFromBit.RuleSBall
import PhysProof.Foundations.ItFromBit.ManyQubitsFromLevelTheory

/-! Density matrices for any number of levels — LevelTheory with Rule S, closed states, 2-level turns, one interacting pair, pair associativity, and motion extension matches MState (Fin N); affine questions and rules assumed. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder MatrixOrder

section FaceTransportHelpers

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def SameStates.pullMeasurement {ι : Type*} [Fintype ι] {S : StateSpace V} {T : StateSpace W}
    (e : SameStates S T) (M : Measurement T ι) : Measurement S ι where
  ask i := e.pull (M.ask i)
  total ω := M.total (e.toEquiv ω)

theorem SameStates.pullMeasurement_identifies {ι : Type*} [Fintype ι]
    {S : StateSpace V} {T : StateSpace W} (e : SameStates S T)
    {M : Measurement T ι} {ω : ι → T.states} (hM : M.Identifies ω) :
    (e.pullMeasurement M).Identifies (fun i => e.toEquiv.symm (ω i)) := by
  intro i
  change (M.ask i).yes (e.toEquiv (e.toEquiv.symm (ω i))) = 1
  rw [Equiv.apply_symm_apply]
  exact hM i

theorem SameStates.exists_pull_zero {S : StateSpace V} {T : StateSpace W}
    (e : SameStates S T) {q : Question T} (h0 : ∃ τ : T.states, q.yes τ = 0) :
    ∃ σ : S.states, (e.pull q).yes σ = 0 := by
  obtain ⟨τ, hτ⟩ := h0
  refine ⟨e.toEquiv.symm τ, ?_⟩
  change q.yes (e.toEquiv (e.toEquiv.symm τ)) = 0
  rw [Equiv.apply_symm_apply]
  exact hτ

def SameStates.zeroFaceEquiv {S : StateSpace V} {T : StateSpace W}
    (e : SameStates S T) (q : Question T) (h0 : ∃ τ : T.states, q.yes τ = 0) :
    SameStates (S.zeroFace (e.pull q) (e.exists_pull_zero h0)) (T.zeroFace q h0) where
  toFun σ :=
    ⟨(e.toEquiv ⟨σ.val, σ.property.1⟩).val,
      (e.toEquiv ⟨σ.val, σ.property.1⟩).property, σ.property.2⟩
  invFun τ :=
    ⟨(e.toEquiv.symm ⟨τ.val, τ.property.1⟩).val, (e.toEquiv.symm ⟨τ.val, τ.property.1⟩).property, by
      change q.yes (e.toEquiv (e.toEquiv.symm ⟨τ.val, τ.property.1⟩)) = 0
      rw [Equiv.apply_symm_apply]
      exact τ.property.2⟩
  left_inv σ := by
    apply Subtype.ext
    exact congrArg (fun x : S.states => x.val) (e.toEquiv.symm_apply_apply ⟨σ.val, σ.property.1⟩)
  right_inv τ := by
    apply Subtype.ext
    exact congrArg (fun x : T.states => x.val) (e.toEquiv.apply_symm_apply ⟨τ.val, τ.property.1⟩)
  map_mix σ σ' a b ha hb hab := by
    apply Subtype.ext
    exact congrArg (fun x : T.states => x.val)
      (e.map_mix ⟨σ.val, σ.property.1⟩ ⟨σ'.val, σ'.property.1⟩ a b ha hb hab)

theorem nMStateMix_exp_val {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) (E : HermitianMat d ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (nMStateMix ρ σ a b ha hb hab).exp_val E = a * ρ.exp_val E + b * σ.exp_val E := by
  change (((a • ρ.M + b • σ.M).mat) * E.mat).trace.re =
    a * (ρ.m * E.mat).trace.re + b * (σ.m * E.mat).trace.re
  change (((a : ℂ) • ρ.m + (b : ℂ) • σ.m) * E.mat).trace.re = _
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul]
  simp [Complex.mul_re]

theorem nMStateMix_exp_val_zero {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) (E : HermitianMat d ℂ)
    (hρ : ρ.exp_val E = 0) (hσ : σ.exp_val E = 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (nMStateMix ρ σ a b ha hb hab).exp_val E = 0 := by
  rw [nMStateMix_exp_val, hρ, hσ, mul_zero, mul_zero, add_zero]

end FaceTransportHelpers

section OrthonormalBasisAndQuantumFace

theorem quantum_identifying_measurement_orthonormal {N : ℕ} [NeZero N]
    (M : Measurement (quantum (Fin N)) (Fin N))
    (ω : Fin N → (quantum (Fin N)).states)
    (hM : M.Identifies ω) :
    ∃ u : Fin N → (Fin N → ℂ),
      (∀ i j : Fin N, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i : Fin N, (M.ask i).effect = Matrix.vecMulVec (u i) (star (u i))) ∧
      (∀ i : Fin N, (ω i : Matrix (Fin N) (Fin N) ℂ) = Matrix.vecMulVec (u i) (star (u i))) := by
  sorry

theorem quantum_identifying_measurement_unitary {N : ℕ} [NeZero N]
    (M : Measurement (quantum (Fin N)) (Fin N))
    (ω : Fin N → (quantum (Fin N)).states)
    (hM : M.Identifies ω) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      (∀ i : Fin N, (M.ask i).effect = U.val * Matrix.diagonal (Pi.single i (1 : ℂ)) * U.valᴴ) ∧
      (∀ i : Fin N, (ω i : Matrix (Fin N) (Fin N) ℂ) =
        U.val * Matrix.diagonal (Pi.single i (1 : ℂ)) * U.valᴴ) := by
  sorry

theorem mState_identifying_measurement_orthonormal {N : ℕ} [NeZero N]
    (E : Fin N → QuantumEffect (Fin N))
    (hsum : ∑ i : Fin N, (E i).val = 1)
    (ω : Fin N → MState (Fin N))
    (hM : ∀ i : Fin N, (ω i).exp_val (E i).val = 1) :
    ∃ u : Fin N → Ket (Fin N),
      (∀ i j : Fin N, star (u i).vec ⬝ᵥ (u j).vec = if i = j then 1 else 0) ∧
      (∀ i : Fin N, (E i).val.mat = (MState.pure (u i)).m) ∧
      (∀ i : Fin N, ω i = MState.pure (u i)) := by
  sorry

theorem quantum_zeroFace_sameStates {N : ℕ} [NeZero N]
    (M : Measurement (quantum (Fin (N + 1))) (Fin (N + 1)))
    (ω : Fin (N + 1) → (quantum (Fin (N + 1))).states)
    (hM : M.Identifies ω) :
    Nonempty (SameStates
      ((quantum (Fin (N + 1))).zeroFace (M.ask (Fin.last N)) hM.exists_zero_last)
      (quantum (Fin N))) := by
  sorry

theorem mState_zeroFace_equiv {N : ℕ} [NeZero N]
    (E : Fin (N + 1) → QuantumEffect (Fin (N + 1)))
    (hsum : ∑ i : Fin (N + 1), (E i).val = 1)
    (ω : Fin (N + 1) → MState (Fin (N + 1)))
    (hM : ∀ i : Fin (N + 1), (ω i).exp_val (E i).val = 1) :
    ∃ φ : { ρ : MState (Fin (N + 1)) // ρ.exp_val (E (Fin.last N)).val = 0 } ≃ MState (Fin N),
      ∀ (ρ σ : { ρ : MState (Fin (N + 1)) // ρ.exp_val (E (Fin.last N)).val = 0 })
        (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ⟨nMStateMix ρ.val σ.val a b ha hb hab,
            nMStateMix_exp_val_zero ρ.val σ.val (E (Fin.last N)).val
              ρ.property σ.property a b ha hb hab⟩ =
          nMStateMix (φ ρ) (φ σ) a b ha hb hab := by
  sorry

theorem quantumTheory_ruleS : quantumTheory.RuleS := by
  sorry

end OrthonormalBasisAndQuantumFace

section DownwardInductionAndMStateBridge

theorem sameStates_quantum_pred_of_ruleSAt {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N]
    (hS : Θ.RuleSAt N)
    (e : SameStates (Θ.system (N + 1)) (quantum (Fin (N + 1)))) :
    Nonempty (SameStates (Θ.system N) (quantum (Fin N))) := by
  sorry

theorem sameStates_quantum_of_ruleS_le {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (hS : Θ.RuleS)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ≤ M)
    (e : SameStates (Θ.system M) (quantum (Fin M))) :
    Nonempty (SameStates (Θ.system N) (quantum (Fin N))) := by
  sorry

theorem sameStates_quantum_all_levels_of_pow_two {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (hS : Θ.RuleS)
    (hPow : ∀ n : ℕ, Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n))))) :
    ∀ (N : ℕ) [NeZero N], Nonempty (SameStates (Θ.system N) (quantum (Fin N))) := by
  sorry

theorem sameStates_quantum_mState_equiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : StateSpace V} (N : ℕ) [NeZero N]
    (e : SameStates S (quantum (Fin N))) :
    ∃ (φ : S.states ≃ MState (Fin N))
      (ψ : Question S ≃ QuantumEffect (Fin N)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ (S.mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question S) (ρ : S.states), q.yes ρ = (φ ρ).exp_val (ψ q).val) := by
  sorry

theorem levelTheory_mState_all_levels_of_pow_two {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (hS : Θ.RuleS)
    (hPow : ∀ n : ℕ, Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n))))) :
    ∀ (N : ℕ) [NeZero N],
      ∃ (φ : (Θ.system N).states ≃ MState (Fin N))
        (ψ : Question (Θ.system N) ≃ QuantumEffect (Fin N)),
        (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((Θ.system N).mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
        (∀ (q : Question (Θ.system N)) (ρ : (Θ.system N).states),
          q.yes ρ = (φ ρ).exp_val (ψ q).val) := by
  sorry

end DownwardInductionAndMStateBridge

section ArbitraryLevelHeadline

theorem levelTheory_sameStates_quantum_all_levels {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V)
    (hS : Θ.RuleS)
    (hClosed : ∀ (N : ℕ) [NeZero N], IsClosed (Θ.system N).states)
    (hTurns : (Θ.system 2).Turns)
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc)
    (hExt : Θ.PairExtendsMotion) :
    ∀ (N : ℕ) [NeZero N], Nonempty (SameStates (Θ.system N) (quantum (Fin N))) := by
  sorry

theorem levelTheory_density_matrices_all_levels {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V)
    (hS : Θ.RuleS)
    (hClosed : ∀ (N : ℕ) [NeZero N], IsClosed (Θ.system N).states)
    (hTurns : (Θ.system 2).Turns)
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc)
    (hExt : Θ.PairExtendsMotion) :
    ∀ (N : ℕ) [NeZero N],
      ∃ (φ : (Θ.system N).states ≃ MState (Fin N))
        (ψ : Question (Θ.system N) ≃ QuantumEffect (Fin N)),
        (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((Θ.system N).mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
        (∀ (q : Question (Θ.system N)) (ρ : (Θ.system N).states),
          q.yes ρ = (φ ρ).exp_val (ψ q).val) := by
  sorry

end ArbitraryLevelHeadline

section WitnessesAndContrasts

open scoped Matrix.Norms.Elementwise

theorem quantumTheory_satisfies_all_rules :
    quantumTheory.RuleS ∧
      (∀ (N : ℕ) [NeZero N], IsClosed (quantumTheory.system N).states) ∧
      (∀ (N : ℕ) [NeZero N], Bornology.IsBounded (quantumTheory.system N).states) ∧
      (quantumTheory.system 2).Turns ∧
      (quantumTheory.pair 2 2).Interacts ∧
      quantumTheory.PairAssoc ∧
      quantumTheory.PairExtendsMotion := by
  sorry

theorem levelTheory_density_matrices_all_levels_nonvacuous (N : ℕ) [NeZero N] :
    ∃ (φ : (quantumTheory.system N).states ≃ MState (Fin N))
      (ψ : Question (quantumTheory.system N) ≃ QuantumEffect (Fin N)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((quantumTheory.system N).mix ρ σ a b ha hb hab) =
          nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question (quantumTheory.system N)) (ρ : (quantumTheory.system N).states),
        q.yes ρ = (φ ρ).exp_val (ψ q).val) :=
  levelTheory_density_matrices_all_levels quantumTheory
    quantumTheory_ruleS quantumTheory_isClosed quantumTheory_turns
    quantumTheory_moves.2.2 quantumTheory_pairAssoc quantumTheory_pairExtendsMotion N

theorem qutrit_density_matrices_witness :
    ∃ (φ : (quantumTheory.system 3).states ≃ MState (Fin 3))
      (ψ : Question (quantumTheory.system 3) ≃ QuantumEffect (Fin 3)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((quantumTheory.system 3).mix ρ σ a b ha hb hab) =
          nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question (quantumTheory.system 3)) (ρ : (quantumTheory.system 3).states),
        q.yes ρ = (φ ρ).exp_val (ψ q).val) :=
  levelTheory_density_matrices_all_levels_nonvacuous 3

theorem qutrit_identifying_measurement_witness :
    ∃ (M : Measurement (quantum (Fin 3)) (Fin 3))
      (ω : Fin 3 → (quantum (Fin 3)).states)
      (hM : M.Identifies ω),
      Nonempty (SameStates
        ((quantum (Fin 3)).zeroFace (M.ask (Fin.last 2)) hM.exists_zero_last)
        (quantum (Fin 2))) := by
  obtain ⟨ω, hM⟩ := quantum_identifies (n := Fin 3)
  exact ⟨quantumReading (Fin 3), ω, hM, quantum_zeroFace_sameStates (quantumReading (Fin 3)) ω hM⟩

theorem classicalTheory_pairAssoc : classicalTheory.PairAssoc := by
  sorry

theorem classicalTheory_pairExtendsMotion : classicalTheory.PairExtendsMotion := by
  sorry

theorem classicalTheory_satisfies_nonmotion_rules_and_fails_motions :
    classicalTheory.RuleS ∧
      (∀ (N : ℕ) [NeZero N], IsClosed (classicalTheory.system N).states) ∧
      (∀ (N : ℕ) [NeZero N], Bornology.IsBounded (classicalTheory.system N).states) ∧
      classicalTheory.PairAssoc ∧
      classicalTheory.PairExtendsMotion ∧
      ¬ (classicalTheory.system 2).Turns ∧
      ¬ (classicalTheory.pair 2 2).Interacts ∧
      ¬ Nonempty (SameStates (classicalTheory.system 2) (quantum (Fin 2))) := by
  sorry

end WitnessesAndContrasts

assert_pure_kernel SameStates.pullMeasurement
assert_pure_kernel SameStates.pullMeasurement_identifies
assert_statement_coupled SameStates.pullMeasurement_identifies
  [SameStates.pullMeasurement, Measurement.Identifies]
assert_pure_kernel SameStates.exists_pull_zero
assert_statement_coupled SameStates.exists_pull_zero [SameStates.pull]
assert_pure_kernel SameStates.zeroFaceEquiv
assert_pure_kernel nMStateMix_exp_val
assert_statement_coupled nMStateMix_exp_val [nMStateMix, MState.exp_val]
assert_pure_kernel nMStateMix_exp_val_zero
assert_statement_coupled nMStateMix_exp_val_zero [nMStateMix, MState.exp_val]

end PhysProof.ItFromBit
