import PhysProof.Foundations.ItFromBit.ManyQubitsFromBalls
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Many qubits from a connected interaction graph — n 3-balls read by parts with local turns and a connected interaction graph match relabeled n-qubit states (closure; MState if closed); qubits only, affine questions assumed. -/

namespace PhysProof.ItFromBit

open Finset Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Kronecker

section InteractionGraphs

def UndirectedConnected {n : ℕ} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun u v => E u v ∨ E v u) i j

def InteractingEdge {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {P : StateSpace U}
    (R : ReadByNParts n S P) (i j : Fin n) : Prop :=
  i ≠ j ∧ R.PairInteracts i j

def InteractionGraphConnected {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {P : StateSpace U}
    (R : ReadByNParts n S P) : Prop :=
  UndirectedConnected (InteractingEdge R)

def pathEdge (n : ℕ) (i j : Fin n) : Prop :=
  i.val + 1 = j.val

def HasSignedPairGen {n : ℕ} (K : Set (NTable n)) (i j : Fin n) (s : Bool) : Prop :=
  i ≠ j ∧ ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
    Keeps K (liftPair i j (signedPairGen s H))

def boolXorFin : {m : ℕ} → (Fin m → Bool) → Bool
  | 0, _ => false
  | _ + 1, s => xor (boolXorFin (fun r => s r.castSucc)) (s (Fin.last _))

def PartPermutationSymmetry {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {P : StateSpace U}
    (R : ReadByNParts n S P) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∃ e : SameStates P P,
    ∀ qs ρ, (R.joint qs).yes (e.toEquiv ρ) = (R.joint (qs ∘ σ)).yes ρ

theorem interactingEdge_symm {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {P : StateSpace U}
    {R : ReadByNParts n S P} {i j : Fin n} (h : InteractingEdge R i j) :
    InteractingEdge R j i := by
  rcases h with ⟨hij, Φ, t, ωs, honly, hcorr⟩
  refine ⟨hij.symm, Φ, t, ωs, ?_, ?_⟩
  · intro s νs qs
    have h1 := honly s νs qs
    have hor : (fun k : Fin n => if k = j ∨ k = i then qs k else Question.always S) =
        fun k : Fin n => if k = i ∨ k = j then qs k else Question.always S :=
      funext fun k => by by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp [h1, h2]
    have hfilt : Finset.univ.filter (fun k : Fin n => k ≠ j ∧ k ≠ i) =
        Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j) := by
      ext k; simp [and_comm]
    rw [hor, hfilt]
    exact h1
  · intro hunc
    apply hcorr
    intro q r
    have hpair : ∀ q' r' : Question S, R.pairJoint i j q' r' = R.pairJoint j i r' q' := by
      intro q' r'
      refine congrArg R.joint (funext fun k => ?_)
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij.symm]
        · simp [hki, hkj]
    rw [hpair q r, hpair q (Question.always S), hpair (Question.always S) r, hunc r q, mul_comm]

theorem pathEdge_connected (n : ℕ) : UndirectedConnected (pathEdge n) := by
  have hstep : ∀ (a b : Fin n), a.val ≤ b.val →
      Relation.ReflTransGen (fun u v => pathEdge n u v ∨ pathEdge n v u) a b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have heq : a = b := Fin.ext (by omega)
      subst heq
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      have hb : b.val < n := b.isLt
      let prev : Fin n := ⟨a.val + d, by omega⟩
      have h1 : Relation.ReflTransGen (fun u v => pathEdge n u v ∨ pathEdge n v u) a prev :=
        ih prev (by dsimp only [prev]; omega) rfl
      have h2 : pathEdge n prev b := by
        dsimp only [pathEdge, prev]
        omega
      exact Relation.ReflTransGen.tail h1 (Or.inl h2)
  have hsymm : ∀ {a b : Fin n},
      Relation.ReflTransGen (fun u v => pathEdge n u v ∨ pathEdge n v u) a b →
      Relation.ReflTransGen (fun u v => pathEdge n u v ∨ pathEdge n v u) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      exact Relation.ReflTransGen.head (he.elim Or.inr Or.inl) ih
  intro i j
  rcases le_total i.val j.val with hij | hji
  · exact hstep i j hij
  · exact hsymm (hstep j i hji)

theorem interactionGraphConnected_of_edge_graph {n : ℕ} {V U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {P : StateSpace U} (R : ReadByNParts n S P)
    (E : Fin n → Fin n → Prop) (hConn : UndirectedConnected E)
    (hEdges : ∀ i j : Fin n, E i j → i ≠ j ∧ R.PairInteracts i j) :
    InteractionGraphConnected R := by
  intro i j
  induction hConn i j with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    exact Relation.ReflTransGen.tail ih
      (huv.elim (fun h => Or.inl (hEdges _ _ h)) (fun h => Or.inr (hEdges _ _ h)))

theorem interactionGraphConnected_of_path {n : ℕ} {V U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {P : StateSpace U} (R : ReadByNParts (n + 1) S P)
    (hPath : ∀ k : Fin n, R.PairInteracts k.castSucc k.succ) :
    InteractionGraphConnected R :=
  interactionGraphConnected_of_edge_graph R (pathEdge (n + 1)) (pathEdge_connected (n + 1))
    fun i j hij => by
      dsimp only [pathEdge] at hij
      have hj : j.val < n + 1 := j.isLt
      let k : Fin n := ⟨i.val, by omega⟩
      have hki : k.castSucc = i := Fin.ext rfl
      have hkj : k.succ = j := Fin.ext hij
      refine ⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩
      rw [← hki, ← hkj]
      exact hPath k

end InteractionGraphs

section SignedPairGraphAlgebra

theorem hasSignedPairGen_symm {n : ℕ} {K : Set (NTable n)} {i j : Fin n} {s : Bool}
    (h : HasSignedPairGen K i j s) : HasSignedPairGen K j i s := by
  sorry

theorem hasSignedPairGen_unique {n : ℕ} {K : Set (NTable n)} (hK : NChanceTables n K)
    {i j : Fin n} {s₁ s₂ : Bool}
    (h1 : HasSignedPairGen K i j s₁) (h2 : HasSignedPairGen K i j s₂) :
    s₁ = s₂ := by
  sorry

theorem hasSignedPairGen_trans {n : ℕ} {K : Set (NTable n)} (hKcl : IsClosed K)
    {i j k : Fin n} {sij sjk : Bool}
    (hij : HasSignedPairGen K i j sij) (hjk : HasSignedPairGen K j k sjk) (hik : i ≠ k) :
    HasSignedPairGen K i k (xor sij sjk) := by
  sorry

theorem hasSignedPairGen_walk {n m : ℕ} {K : Set (NTable n)} (hK : NChanceTables n K)
    (v : Fin (m + 1) → Fin n) (s : Fin m → Bool)
    (hsteps : ∀ r : Fin m, HasSignedPairGen K (v r.castSucc) (v r.succ) (s r)) :
    (v 0 = v (Fin.last m) → boolXorFin s = false) ∧
      (v 0 ≠ v (Fin.last m) → HasSignedPairGen K (v 0) (v (Fin.last m)) (boolXorFin s)) := by
  sorry

theorem no_odd_transposed_cycle {n m : ℕ} {K : Set (NTable n)} (hK : NChanceTables n K)
    (v : Fin (m + 1) → Fin n) (s : Fin m → Bool)
    (hclosed : v 0 = v (Fin.last m))
    (hsteps : ∀ r : Fin m, HasSignedPairGen K (v r.castSucc) (v r.succ) (s r)) :
    boolXorFin s = false :=
  (hasSignedPairGen_walk hK v s hsteps).1 hclosed

theorem exists_sign_relabel_of_connected_signed_graph {n : ℕ} {K : Set (NTable n)}
    (hK : NChanceTables n K) {E : Fin n → Fin n → Prop}
    (hConn : UndirectedConnected E)
    (hEdges : ∀ i j : Fin n, E i j → ∃ s : Bool, HasSignedPairGen K i j s) :
    ∃ ε : Fin n → Bool,
      (∀ i j : Fin n, i ≠ j →
        ∀ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H.IsHermitian →
          Keeps (flipYAt ε '' K) (liftPair i j (unitaryGen H))) ∧
      (∀ i j : Fin n, ∀ s : Bool, HasSignedPairGen K i j s → s = xor (ε i) (ε j)) := by
  sorry

end SignedPairGraphAlgebra

section ConnectedGraphClassification

theorem closure_ntable_eq_relabeled_nQubitTables_of_connected
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hConn : InteractionGraphConnected R) :
    ∃ ε : Fin n → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables n := by
  sorry

theorem closure_ntable_eq_relabeled_nQubitTables_of_edge_graph
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (E : Fin n → Fin n → Prop)
    (hConn : UndirectedConnected E)
    (hEdges : ∀ i j : Fin n, E i j → i ≠ j ∧ R.PairInteracts i j) :
    ∃ ε : Fin n → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables n :=
  closure_ntable_eq_relabeled_nQubitTables_of_connected R hTurns
    (interactionGraphConnected_of_edge_graph R E hConn hEdges)

theorem closure_ntable_eq_relabeled_nQubitTables_of_path
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts (n + 1) (ball 3) P)
    (hTurns : ∀ i : Fin (n + 1), R.TurnsPart i)
    (hPath : ∀ k : Fin n, R.PairInteracts k.castSucc k.succ) :
    ∃ ε : Fin (n + 1) → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables (n + 1) :=
  closure_ntable_eq_relabeled_nQubitTables_of_connected R hTurns
    (interactionGraphConnected_of_path R hPath)

theorem range_ntable_and_sameStates_of_connected_isClosed
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hConn : InteractionGraphConnected R)
    (hcl : IsClosed (Set.range R.table)) :
    (∃ ε : Fin n → Bool, Set.range (relabelY ε R).table = nQubitTables n) ∧
      Nonempty (SameStates P (quantum (Fin n → Fin 2))) := by
  sorry

theorem many_qubits_mState_equiv_of_connected_isClosed
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hConn : InteractionGraphConnected R)
    (hcl : IsClosed (Set.range R.table)) :
    ∃ (ε : Fin n → Bool) (φ : P.states ≃ MState (Fin n → Fin 2))
      (ψ : Question P ≃ QuantumEffect (Fin n → Fin 2)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ (P.mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question P) (ρ : P.states), q.yes ρ = (φ ρ).exp_val (ψ q).val) ∧
      (∀ (ωs : Fin n → (ball 3).states) (x y : Fin n → Fin 2),
        (φ (R.prod ωs)).m x y =
          ∏ i : Fin n,
            (mStateEquivQuantumStates.symm
              (ballIsQubit.toEquiv (if ε i then reflectY.toEquiv (ωs i) else ωs i))).m
                (x i) (y i)) := by
  sorry

end ConnectedGraphClassification

section PermutationSymmetryComparison

theorem pairInteracts_all_of_partPermutationSymmetry_and_one
    {n : ℕ} {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {P : StateSpace U} (R : ReadByNParts n S P)
    (hSymm : PartPermutationSymmetry R)
    (hOne : ∃ i j : Fin n, i ≠ j ∧ R.PairInteracts i j) :
    ∀ a b : Fin n, a ≠ b → R.PairInteracts a b := by
  sorry

theorem closure_ntable_eq_relabeled_nQubitTables_of_permutation_and_one
    {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U] {P : StateSpace U}
    (R : ReadByNParts n (ball 3) P)
    (hTurns : ∀ i : Fin n, R.TurnsPart i)
    (hSymm : PartPermutationSymmetry R)
    (hOne : ∃ i j : Fin n, i ≠ j ∧ R.PairInteracts i j) :
    ∃ ε : Fin n → Bool, closure (Set.range (relabelY ε R).table) = nQubitTables n :=
  closure_ntable_eq_relabeled_nQubitTables R hTurns
    (pairInteracts_all_of_partPermutationSymmetry_and_one R hSymm hOne)

end PermutationSymmetryComparison

section WitnessesAndDisconnectedCounterexample

def splitMatrix {n : ℕ} (cut : Fin n → Bool)
    (M₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (M₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => M₀ (fun i => x i.val) (fun i => y i.val) *
    M₁ (fun i => x i.val) (fun i => y i.val)

private def finCutSplitEquiv {n : ℕ} (cut : Fin n → Bool) :
    (Fin n → Fin 2) ≃
      ({i : Fin n // cut i = false} → Fin 2) × ({i : Fin n // cut i = true} → Fin 2) where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun p i := if h : cut i = false then p.1 ⟨i, h⟩
    else p.2 ⟨i, by cases hc : cut i <;> simp_all⟩
  left_inv x := funext fun i => by
    dsimp only
    split_ifs <;> rfl
  right_inv p := Prod.ext
    (funext fun i => by simp [i.property])
    (funext fun i => by
      have hne : ¬cut i.val = false := by rw [i.property]; decide
      simp [hne])

private theorem splitMatrix_eq_submatrix {n : ℕ} (cut : Fin n → Bool)
    (M₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ)
    (M₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ) :
    splitMatrix cut M₀ M₁ =
      (M₀ ⊗ₖ M₁).submatrix (finCutSplitEquiv cut) (finCutSplitEquiv cut) := by
  ext x y
  rfl

private theorem splitMatrix_mem_quantum {n : ℕ} (cut : Fin n → Bool)
    {M₀ : Matrix ({i : Fin n // cut i = false} → Fin 2)
      ({i : Fin n // cut i = false} → Fin 2) ℂ}
    {M₁ : Matrix ({i : Fin n // cut i = true} → Fin 2)
      ({i : Fin n // cut i = true} → Fin 2) ℂ}
    (h₀ : M₀ ∈ (quantum ({i : Fin n // cut i = false} → Fin 2)).states)
    (h₁ : M₁ ∈ (quantum ({i : Fin n // cut i = true} → Fin 2)).states) :
    splitMatrix cut M₀ M₁ ∈ (quantum (Fin n → Fin 2)).states := by
  rw [splitMatrix_eq_submatrix]
  refine ⟨(h₀.1.kronecker h₁.1).submatrix (finCutSplitEquiv cut), ?_⟩
  have htr : ((M₀ ⊗ₖ M₁).submatrix (finCutSplitEquiv cut) (finCutSplitEquiv cut)).trace =
      (M₀ ⊗ₖ M₁).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (finCutSplitEquiv cut).sum_comp fun p => (M₀ ⊗ₖ M₁) p p
  rw [htr, Matrix.trace_kronecker, h₀.2, h₁.2, mul_one]

private theorem isClosed_quantum_states_n_cg (n : ℕ) :
    IsClosed (quantum (Fin n → Fin 2)).states := by
  have heq : (quantum (Fin n → Fin 2)).states =
      ({ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | ρᴴ = ρ} ∩
        ⋂ x : (Fin n → Fin 2) → ℂ, {ρ | 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re}) ∩
      {ρ | ρ.trace = 1} := by
    ext ρ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, quantum]
    constructor
    · rintro ⟨hpsd, htr⟩
      have hH := hpsd.1
      refine ⟨⟨hH.eq, fun x =>
        (Complex.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 hpsd).2 x)).1⟩, htr⟩
    · rintro ⟨⟨hH, hpos⟩, htr⟩
      refine ⟨posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun x => ?_⟩, htr⟩
      exact Complex.nonneg_iff.2 ⟨hpos x, (IsHermitian.im_star_dotProduct_mulVec_self hH x).symm⟩
  rw [heq]
  refine ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const (Complex.continuous_re.comp ?_))).inter
    (isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const)
  have h1 : Continuous fun ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ => star x ⬝ᵥ ρ *ᵥ x := by
    simp only [dotProduct, mulVec]
    refine continuous_finsetSum _ fun a _ =>
      continuous_const.mul (continuous_finsetSum _ fun b _ => ?_)
    have hab : Continuous fun ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ => ρ a b :=
      (continuous_apply b).comp (continuous_apply a)
    exact hab.mul continuous_const
  exact h1

noncomputable def cutSeparableQuantum {n : ℕ} (cut : Fin n → Bool) :
    StateSpace (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) where
  states := closure (convexHull ℝ {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
    ∃ (M₀ : (quantum ({i : Fin n // cut i = false} → Fin 2)).states)
      (M₁ : (quantum ({i : Fin n // cut i = true} → Fin 2)).states),
      splitMatrix cut M₀.val M₁.val = M})
  convex := (convex_convexHull ℝ _).closure
  nonempty := by
    obtain ⟨M₀, hM₀⟩ := (quantum ({i : Fin n // cut i = false} → Fin 2)).nonempty
    obtain ⟨M₁, hM₁⟩ := (quantum ({i : Fin n // cut i = true} → Fin 2)).nonempty
    exact ⟨splitMatrix cut M₀ M₁,
      subset_closure (subset_convexHull ℝ _ ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, rfl⟩)⟩

private theorem cutSeparableQuantum_subset_quantum {n : ℕ} (cut : Fin n → Bool) :
    (cutSeparableQuantum cut).states ⊆ (quantum (Fin n → Fin 2)).states := by
  refine closure_minimal (convexHull_min ?_ (quantum (Fin n → Fin 2)).convex)
    (isClosed_quantum_states_n_cg n)
  rintro M ⟨M₀, M₁, rfl⟩
  exact splitMatrix_mem_quantum cut M₀.property M₁.property

private def subprodMat {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  fun x y => ∏ i : ι, A i (x i) (y i)

private theorem posSemidef_subprod_fin {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ i : ι, (A i).PosSemidef) :
    (subprodMat A).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset ι),
      (subprodMat (fun i : {i : ι // i ∈ s} => A i.val)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : subprodMat (fun i : {i : ι // i ∈ (∅ : Finset ι)} => A i.val) = 1 := by
        ext x y
        simp [subprodMat, Matrix.one_apply, Subsingleton.elim x y]
      rw [h1]
      exact Matrix.PosSemidef.one
    | @insert a s ha ih =>
      let e : ({i : ι // i ∈ insert a s} → Fin 2) ≃ Fin 2 × ({i : ι // i ∈ s} → Fin 2) :=
        { toFun := fun x => (x ⟨a, Finset.mem_insert_self a s⟩,
            fun i => x ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
          invFun := fun p i =>
            if h : i.val = a then p.1
            else p.2 ⟨i.val, (Finset.mem_insert.1 i.property).resolve_left h⟩
          left_inv := fun x => funext fun i => by
            dsimp only
            split_ifs with h
            · have hi : i = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext h
              rw [hi]
            · rfl
          right_inv := fun p => Prod.ext (by simp) (funext fun i => by
            have hne : i.val ≠ a := fun h => ha (h ▸ i.property)
            simp [hne]) }
      have heq : subprodMat (fun i : {i : ι // i ∈ insert a s} => A i.val) =
          ((A a) ⊗ₖ subprodMat (fun i : {i : ι // i ∈ s} => A i.val)).submatrix e e := by
        ext x y
        simp only [subprodMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
          Equiv.coe_fn_mk]
        have ha_mem :
            (⟨a, Finset.mem_insert_self a s⟩ : {i : ι // i ∈ insert a s}) ∈ Finset.univ :=
          Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ _ ha_mem]
        congr 1
        refine (Finset.prod_bij
          (fun (i : {i : ι // i ∈ s}) _ =>
            (⟨i.val, Finset.mem_insert_of_mem i.property⟩ : {i : ι // i ∈ insert a s}))
          (fun i _ => Finset.mem_erase.2
            ⟨fun h => ha (by rw [← Subtype.mk.inj h]; exact i.property), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun j hj => by
            have hne : j.val ≠ a := fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext h)
            exact ⟨⟨j.val, (Finset.mem_insert.1 j.property).resolve_left hne⟩,
              Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ => rfl)).symm
      rw [heq]
      exact ((hA a).kronecker ih).submatrix e
  let e : (ι → Fin 2) ≃ ({i : ι // i ∈ (Finset.univ : Finset ι)} → Fin 2) :=
    { toFun := fun x i => x i.val
      invFun := fun x i => x ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heq : subprodMat A =
      (subprodMat (fun i : {i : ι // i ∈ (Finset.univ : Finset ι)} => A i.val)).submatrix e e := by
    ext x y
    simp only [subprodMat, Matrix.submatrix_apply, e, Equiv.coe_fn_mk]
    exact Finset.prod_subtype Finset.univ (fun _ => Iff.rfl) (fun i => A i (x i) (y i))
  rw [heq]
  exact (hgen Finset.univ).submatrix e

private theorem trace_subprod_fin {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (subprodMat A).trace = ∏ i : ι, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, subprodMat]
  exact (Fintype.prod_sum fun i (a : Fin 2) => A i a a).symm

private theorem prod_bloch_mem_cutSeparable {n : ℕ} (cut : Fin n → Bool)
    (ωs : Fin n → (ball 3).states) :
    tensorMatrix (fun i => bloch (ωs i)) ∈ (cutSeparableQuantum cut).states := by
  let M₀ := subprodMat (fun i : {i : Fin n // cut i = false} => bloch (ωs i.val))
  let M₁ := subprodMat (fun i : {i : Fin n // cut i = true} => bloch (ωs i.val))
  have hM₀ : M₀ ∈ (quantum ({i : Fin n // cut i = false} → Fin 2)).states := by
    refine ⟨posSemidef_subprod_fin _ fun i => (bloch_mem (ball_norm_le (ωs i.val))).1, ?_⟩
    rw [trace_subprod_fin]
    exact Finset.prod_eq_one fun i _ => (bloch_mem (ball_norm_le (ωs i.val))).2
  have hM₁ : M₁ ∈ (quantum ({i : Fin n // cut i = true} → Fin 2)).states := by
    refine ⟨posSemidef_subprod_fin _ fun i => (bloch_mem (ball_norm_le (ωs i.val))).1, ?_⟩
    rw [trace_subprod_fin]
    exact Finset.prod_eq_one fun i _ => (bloch_mem (ball_norm_le (ωs i.val))).2
  have hsplit : splitMatrix cut M₀ M₁ = tensorMatrix (fun i => bloch (ωs i)) := by
    ext x y
    simp only [splitMatrix, M₀, M₁, subprodMat, tensorMatrix]
    have h0 : ∏ i : {i : Fin n // cut i = false}, bloch (ωs i.val) (x i.val) (y i.val) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => cut i = false), bloch (ωs i) (x i) (y i) :=
      (Finset.prod_subtype (Finset.univ.filter fun i : Fin n => cut i = false)
        (fun i => by simp) (fun i => bloch (ωs i) (x i) (y i))).symm
    have h1 : ∏ i : {i : Fin n // cut i = true}, bloch (ωs i.val) (x i.val) (y i.val) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬cut i = false), bloch (ωs i) (x i) (y i) :=
      (Finset.prod_subtype (Finset.univ.filter fun i : Fin n => ¬cut i = false)
        (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases cut i <;> simp)
        (fun i => bloch (ωs i) (x i) (y i))).symm
    rw [h0, h1, Finset.prod_filter_mul_prod_filter_not]
  exact subset_closure (subset_convexHull ℝ _ ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, hsplit⟩)

noncomputable def cutSeparableSystem {n : ℕ} (cut : Fin n → Bool) :
    ReadByNParts n (ball 3) (cutSeparableQuantum cut) where
  joint qs :=
    { yes := fun ρ => ((nQubitSystem n).joint qs).yes
        ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩
      nonneg := fun ρ => ((nQubitSystem n).joint qs).nonneg _
      le_one := fun ρ => ((nQubitSystem n).joint qs).le_one _
      yes_mix := fun ρ σ a b ha hb hab =>
        ((nQubitSystem n).joint qs).yes_mix
          ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩
          ⟨σ.val, cutSeparableQuantum_subset_quantum cut σ.property⟩ a b ha hb hab }
  prod ωs := ⟨tensorMatrix (fun i => bloch (ωs i)), prod_bloch_mem_cutSeparable cut ωs⟩
  joint_prod qs ωs := (nQubitSystem n).joint_prod qs ωs
  joint_always ρ :=
    (nQubitSystem n).joint_always ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩
  part_given ρ i qs :=
    (nQubitSystem n).part_given ⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩ i qs
  parts_suffice ρ ρ' h := by
    have heq : (⟨ρ.val, cutSeparableQuantum_subset_quantum cut ρ.property⟩ :
        (quantum (Fin n → Fin 2)).states) =
        ⟨ρ'.val, cutSeparableQuantum_subset_quantum cut ρ'.property⟩ :=
      (nQubitSystem n).parts_suffice _ _ h
    exact Subtype.ext (Subtype.mk.inj heq)

theorem nQubitSystem_path_witness (n : ℕ) :
    (∀ i : Fin (n + 1), (nQubitSystem (n + 1)).TurnsPart i) ∧
      (∀ k : Fin n, (nQubitSystem (n + 1)).PairInteracts k.castSucc k.succ) ∧
      InteractionGraphConnected (nQubitSystem (n + 1)) ∧
      PartPermutationSymmetry (nQubitSystem (n + 1)) ∧
      IsClosed (Set.range (nQubitSystem (n + 1)).table) ∧
      Set.range (nQubitSystem (n + 1)).table = nQubitTables (n + 1) := by
  have hw := nQubitSystem_witness (n + 1)
  have hpath : ∀ k : Fin n, (nQubitSystem (n + 1)).PairInteracts k.castSucc k.succ := fun k =>
    hw.2.1 k.castSucc k.succ (fun h => by have := congrArg Fin.val h; simp at this)
  have hsymm : PartPermutationSymmetry (nQubitSystem (n + 1)) := by
    intro σ
    let eIdx : (Fin (n + 1) → Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
      { toFun := fun x => x ∘ σ.symm
        invFun := fun x => x ∘ σ
        left_inv := fun x => funext fun i => by simp
        right_inv := fun x => funext fun i => by simp }
    have hperm_mem : ∀ (τ : Equiv.Perm (Fin (n + 1)))
        (ρ : (quantum (Fin (n + 1) → Fin 2)).states),
        ρ.val.submatrix (· ∘ τ) (· ∘ τ) ∈ (quantum (Fin (n + 1) → Fin 2)).states := by
      intro τ ρ
      let eτ : (Fin (n + 1) → Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
        { toFun := fun x => x ∘ τ
          invFun := fun x => x ∘ τ.symm
          left_inv := fun x => funext fun i => by simp
          right_inv := fun x => funext fun i => by simp }
      refine ⟨ρ.property.1.submatrix eτ, ?_⟩
      change (ρ.val.submatrix eτ eτ).trace = 1
      have htr : (ρ.val.submatrix eτ eτ).trace = ρ.val.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact eτ.sum_comp fun x => ρ.val x x
      rw [htr]
      exact ρ.property.2
    let e : SameStates (quantum (Fin (n + 1) → Fin 2)) (quantum (Fin (n + 1) → Fin 2)) :=
      { toFun := fun ρ => ⟨ρ.val.submatrix (· ∘ σ) (· ∘ σ), hperm_mem σ ρ⟩
        invFun := fun ρ => ⟨ρ.val.submatrix (· ∘ σ.symm) (· ∘ σ.symm), hperm_mem σ.symm ρ⟩
        left_inv := fun ρ => Subtype.ext (by ext x y; simp [Function.comp_def])
        right_inv := fun ρ => Subtype.ext (by ext x y; simp [Function.comp_def])
        map_mix := fun ρ₁ ρ₂ a b ha hb hab => Subtype.ext (by ext x y; rfl) }
    refine ⟨e, fun qs ρ => ?_⟩
    simp only [nQubitSystem, effectQuestion]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorMatrix]
    rw [← eIdx.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← eIdx.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmat : ((e.toEquiv ρ : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ))
        (eIdx y) (eIdx x) = ρ.val y x := by
      change ρ.val (y ∘ σ.symm ∘ σ) (x ∘ σ.symm ∘ σ) = ρ.val y x
      have hy : y ∘ σ.symm ∘ σ = y := funext fun i => by simp
      have hx : x ∘ σ.symm ∘ σ = x := funext fun i => by simp
      rw [hy, hx]
    rw [hmat]
    congr 1
    exact (Fintype.prod_equiv σ _ _ fun k => by simp [eIdx, Function.comp_def]).symm
  exact ⟨hw.1, hpath, interactionGraphConnected_of_path (nQubitSystem (n + 1)) hpath,
    hsymm, hw.2.2.1, hw.2.2.2⟩

theorem relabeledThreeQubitSystem_connected_without_partPermutationSymmetry :
    (∀ i : Fin 3, relabeledThreeQubitSystem.TurnsPart i) ∧
      (∀ k : Fin 2, relabeledThreeQubitSystem.PairInteracts k.castSucc k.succ) ∧
      InteractionGraphConnected relabeledThreeQubitSystem ∧
      IsClosed (Set.range relabeledThreeQubitSystem.table) ∧
      ¬PartPermutationSymmetry relabeledThreeQubitSystem := by
  sorry

theorem cutSeparableSystem_disconnected_counterexample {n : ℕ} (cut : Fin n → Bool)
    {i₀ j₀ : Fin n} (hcut : cut i₀ ≠ cut j₀) :
    (∀ i : Fin n, (cutSeparableSystem cut).TurnsPart i) ∧
      (∀ i j : Fin n, i ≠ j → cut i = cut j → (cutSeparableSystem cut).PairInteracts i j) ∧
      (∀ i j : Fin n, cut i ≠ cut j → ¬(cutSeparableSystem cut).PairInteracts i j) ∧
      ¬InteractionGraphConnected (cutSeparableSystem cut) ∧
      IsClosed (Set.range (cutSeparableSystem cut).table) ∧
      (∀ ε : Fin n → Bool,
        closure (Set.range (relabelY ε (cutSeparableSystem cut)).table) ≠ nQubitTables n) := by
  sorry

theorem threePart_singleEdge_disconnected_counterexample :
    let cut : Fin 3 → Bool := ![false, false, true]
    let R := cutSeparableSystem cut
    (∀ i : Fin 3, R.TurnsPart i) ∧
      R.PairInteracts 0 1 ∧
      ¬R.PairInteracts 0 2 ∧
      ¬R.PairInteracts 1 2 ∧
      ¬InteractionGraphConnected R ∧
      IsClosed (Set.range R.table) ∧
      (∃ ρ : (cutSeparableQuantum cut).states, R.table ρ ∉ (nSeparable 3).states) ∧
      (∀ ε : Fin 3 → Bool,
        closure (Set.range (relabelY ε R).table) ≠ nQubitTables 3) := by
  sorry

end WitnessesAndDisconnectedCounterexample

assert_no_sorry interactingEdge_symm
assert_pure_kernel interactingEdge_symm
assert_statement_coupled interactingEdge_symm
  [InteractingEdge, ReadByNParts.PairInteracts]

assert_no_sorry pathEdge_connected
assert_pure_kernel pathEdge_connected

assert_no_sorry interactionGraphConnected_of_edge_graph
assert_pure_kernel interactionGraphConnected_of_edge_graph
assert_statement_coupled interactionGraphConnected_of_edge_graph
  [InteractionGraphConnected, UndirectedConnected, ReadByNParts.PairInteracts]

assert_no_sorry interactionGraphConnected_of_path
assert_pure_kernel interactionGraphConnected_of_path
assert_statement_coupled interactionGraphConnected_of_path
  [InteractionGraphConnected, ReadByNParts.PairInteracts]

assert_no_sorry nQubitSystem_path_witness
assert_pure_kernel nQubitSystem_path_witness
assert_statement_coupled nQubitSystem_path_witness
  [nQubitSystem, ReadByNParts.TurnsPart, ReadByNParts.PairInteracts,
    InteractionGraphConnected, PartPermutationSymmetry, ReadByNParts.table, nQubitTables]

end PhysProof.ItFromBit
