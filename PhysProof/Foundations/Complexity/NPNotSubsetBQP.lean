import PhysProof.Foundations.Complexity.QMAReversible
import PhysProof.Foundations.Complexity.PolyTimeClosure
import PhysProof.Foundations.Complexity.FiniteAlphabet
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! NP Not Subset of BQP — Uniform Clifford+T BQP over QMA verifiers with zero witness qubits, P ⊆ BQP ⊆ QMA, countability, and NP ⊄ BQP → P ≠ NP (no physical postulate in the statement). -/

set_option linter.style.longLine false

namespace PhysProof.Complexity

open PhysProof.Complexity.Quantum

noncomputable def bqpAcceptance (c : QMACircuit) (hc : c.WellFormed) : ℝ :=
  qmaAcceptance c hc (qmaBasisWitness c.witness (fun _ => 0))

def InBQP (L : DecisionProblem) : Prop :=
  ∃ V : QuantumVerifier,
    (∀ x, (V.generate x).witness = 0) ∧
    (∀ x, L x = true → (2 / 3 : ℝ) ≤ bqpAcceptance (V.generate x) (V.wellFormed x)) ∧
    (∀ x, L x = false → bqpAcceptance (V.generate x) (V.wellFormed x) ≤ (1 / 3 : ℝ))

def parityDecision : DecisionProblem :=
  fun x => x.foldl xor false

def rejectZeroWitnessCircuit : QMACircuit := ⟨0, 0, []⟩

def acceptZeroWitnessCircuit : QMACircuit := ⟨0, 0, qmaNotGates 0⟩

def hadamardCircuit : QMACircuit := ⟨0, 0, [.hadamard 0]⟩

private lemma bqpAcceptance_congr {c₁ c₂ : QMACircuit} (h : c₁ = c₂)
    (hc₁ : c₁.WellFormed) (hc₂ : c₂.WellFormed) :
    bqpAcceptance c₁ hc₁ = bqpAcceptance c₂ hc₂ := by
  subst h
  rfl

private lemma hadamardCircuit_acceptance
    (hc : hadamardCircuit.WellFormed) :
    bqpAcceptance hadamardCircuit hc = 1 / 2 := by
  let s₁ : SourceSpinBasis 1 := fun _ => 1
  let t₀ : SourceSpinBasis 1 := fun _ => 0
  change (∑ s : SourceSpinBasis 1,
    if s (Fin.last 0) = 1 then
      Complex.normSq ((qmaCircuitMatrix hadamardCircuit).mulVec
        (qmaInitialState hadamardCircuit hc (qmaBasisWitness 0 (fun _ => 0))) s)
    else 0) = 1 / 2
  rw [Finset.sum_eq_single s₁]
  · simp only [s₁, ↓reduceIte]
    have hmv :
        (qmaCircuitMatrix hadamardCircuit).mulVec
          (qmaInitialState hadamardCircuit hc (qmaBasisWitness 0 (fun _ => 0))) s₁ =
        bellScale := by
      change ∑ t : SourceSpinBasis 1,
        qmaCircuitMatrix hadamardCircuit s₁ t *
          qmaInitialState hadamardCircuit hc (qmaBasisWitness 0 (fun _ => 0)) t = bellScale
      rw [Finset.sum_eq_single t₀]
      · have hinit :
            qmaInitialState hadamardCircuit hc (qmaBasisWitness 0 (fun _ => 0)) t₀ = 1 := by
          simp [qmaInitialState, hadamardCircuit, qmaBasisWitness, t₀]
        have hmat : qmaCircuitMatrix hadamardCircuit s₁ t₀ = bellScale := by
          have hm : qmaCircuitMatrix hadamardCircuit =
              sourceTensor 1 (fun k => if k = 0 then qmaHadamard else 1) := by
            change qmaGateMatrix 0 (.hadamard 0) *
                (1 : Matrix (SourceSpinBasis 1) (SourceSpinBasis 1) ℂ) = _
            rw [mul_one]
            simp [qmaGateMatrix, qmaQubit]
          rw [hm]
          simp [sourceTensor, qmaHadamard, s₁, t₀]
        rw [hinit, hmat, mul_one]
      · intro t _ hne
        have ht0 : t 0 ≠ 0 := by
          intro h0
          apply hne
          funext i
          have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
          simpa [hi, t₀] using h0
        simp [qmaInitialState, hadamardCircuit, ht0]
      · intro h
        exact absurd (Finset.mem_univ t₀) h
    rw [hmv]
    unfold bellScale
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  · intro s _ hne
    have hs : s (Fin.last 0) ≠ 1 := by
      intro h1
      apply hne
      funext i
      have hi : i = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
      simpa [hi, s₁] using h1
    rw [ite_eq_right_iff]
    intro h1
    exact absurd h1 hs
  · intro h
    exact absurd (Finset.mem_univ s₁) h

theorem bqpAcceptance_circuit_witnesses :
    bqpAcceptance rejectZeroWitnessCircuit
      (by simp [rejectZeroWitnessCircuit, QMACircuit.WellFormed]) = 0 ∧
    bqpAcceptance acceptZeroWitnessCircuit
      (not_wellFormed 0 0 (le_refl 0) 0) = 1 ∧
    bqpAcceptance hadamardCircuit
      (by simp [hadamardCircuit, QMACircuit.WellFormed, QMAGate.WellFormed]) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact acceptance_empty rejectZeroWitnessCircuit _ rfl _
  · unfold bqpAcceptance acceptZeroWitnessCircuit
    rw [not_output_acceptance 0 0 (le_refl 0), basisWitness_norm, one_pow]
  · exact hadamardCircuit_acceptance _

private def pushBits (bs : List Bool)
    (cont : Turing.TM2.Stmt (fun _ : Bool => Bool) Unit Bool) :
    Turing.TM2.Stmt (fun _ : Bool => Bool) Unit Bool :=
  match bs with
  | [] => cont
  | b :: rest => pushBits rest (Turing.TM2.Stmt.push true (fun _ => b) cont)

private lemma pushBits_stepAux (bs : List Bool)
    (cont : Turing.TM2.Stmt (fun _ : Bool => Bool) Unit Bool)
    (v : Bool) (S : ∀ _ : Bool, List Bool) :
    Turing.TM2.stepAux (pushBits bs cont) v S =
      Turing.TM2.stepAux cont v (Function.update S true (bs ++ S true)) := by
  induction bs generalizing cont S with
  | nil =>
    simp [pushBits]
  | cons b rest ih =>
    simp only [pushBits, ih, Turing.TM2.stepAux, Function.update_idem, Function.update_self,
      List.cons_append]

private def boolToCircuit (b : Bool) : QMACircuit :=
  if b then acceptZeroWitnessCircuit else rejectZeroWitnessCircuit

private def boolToCircuitMachine : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := fun _ =>
    Turing.TM2.Stmt.pop false (fun _ opt => match opt with | some b => b | none => false)
      (Turing.TM2.Stmt.branch (fun v => v)
        (pushBits (qmaCircuitCodec.encode acceptZeroWitnessCircuit)
          (Turing.TM2.Stmt.load (fun _ => false) Turing.TM2.Stmt.halt))
        (pushBits (qmaCircuitCodec.encode rejectZeroWitnessCircuit)
          (Turing.TM2.Stmt.load (fun _ => false) Turing.TM2.Stmt.halt)))

private lemma boolToCircuit_step (b : Bool) :
    boolToCircuitMachine.step (Turing.initList boolToCircuitMachine [b]) =
      some (Turing.haltList boolToCircuitMachine (qmaCircuitCodec.encode (boolToCircuit b))) := by
  cases b with
  | false =>
    change some (Turing.TM2.stepAux
      (pushBits (qmaCircuitCodec.encode rejectZeroWitnessCircuit)
        (Turing.TM2.Stmt.load (fun _ => false) Turing.TM2.Stmt.halt))
      false (Function.update (Turing.initList boolToCircuitMachine [false]).stk false [])) = _
    rw [pushBits_stepAux]
    change some (Turing.TM2.Cfg.mk none false _) = some (Turing.TM2.Cfg.mk none false _)
    congr 2
    funext k
    cases k
    · simp [boolToCircuitMachine, Turing.initList]
    · simp [boolToCircuitMachine, Turing.initList, boolToCircuit]; rfl
  | true =>
    change some (Turing.TM2.stepAux
      (pushBits (qmaCircuitCodec.encode acceptZeroWitnessCircuit)
        (Turing.TM2.Stmt.load (fun _ => false) Turing.TM2.Stmt.halt))
      true (Function.update (Turing.initList boolToCircuitMachine [true]).stk false [])) = _
    rw [pushBits_stepAux]
    change some (Turing.TM2.Cfg.mk none false _) = some (Turing.TM2.Cfg.mk none false _)
    congr 2
    funext k
    cases k
    · simp [boolToCircuitMachine, Turing.initList]
    · simp [boolToCircuitMachine, Turing.initList, boolToCircuit]; rfl

private noncomputable def boolToCircuitComputable :
    Turing.TM2ComputableInPolyTime (fun b : Bool => [b]) qmaCircuitCodec.encode boolToCircuit where
  tm := boolToCircuitMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b := by
    refine { steps := 1, evals_in_steps := ?_, steps_le_m := by simp }
    have hmap : (List.map (Equiv.refl Bool).invFun (qmaCircuitCodec.encode (boolToCircuit b)) :
        List (boolToCircuitMachine.Γ boolToCircuitMachine.k₁)) =
        qmaCircuitCodec.encode (boolToCircuit b) := List.map_id _
    change boolToCircuitMachine.step (Turing.initList boolToCircuitMachine [b]) =
      some (Turing.haltList boolToCircuitMachine
        (List.map (Equiv.refl Bool).invFun (qmaCircuitCodec.encode (boolToCircuit b))))
    rw [hmap]
    exact boolToCircuit_step b

theorem p_subset_bqp : ∀ L : DecisionProblem, InP L → InBQP L := by
  intro L hL
  obtain ⟨p⟩ := hL
  let V : QuantumVerifier := {
    generate := boolToCircuit ∘ L
    uniform := tm2PolyTimeComp p boolToCircuitComputable
    size := Polynomial.C 6
    size_bound := fun x => by
      cases hx : L x <;>
        simp [boolToCircuit, hx, acceptZeroWitnessCircuit, rejectZeroWitnessCircuit]
    wellFormed := fun x => by
      cases hx : L x
      · simp [boolToCircuit, hx, rejectZeroWitnessCircuit, QMACircuit.WellFormed]
      · simpa [boolToCircuit, hx, acceptZeroWitnessCircuit] using
          not_wellFormed 0 0 (le_refl 0) 0
  }
  refine ⟨V, ?_, ?_, ?_⟩
  · intro x
    cases hx : L x <;> simp [V, boolToCircuit, hx, acceptZeroWitnessCircuit, rejectZeroWitnessCircuit]
  · intro x hx
    have hg : V.generate x = acceptZeroWitnessCircuit := by simp [V, boolToCircuit, hx]
    rw [bqpAcceptance_congr hg (V.wellFormed x) (not_wellFormed 0 0 (le_refl 0) 0),
      bqpAcceptance_circuit_witnesses.2.1]
    norm_num
  · intro x hx
    have hg : V.generate x = rejectZeroWitnessCircuit := by simp [V, boolToCircuit, hx]
    rw [bqpAcceptance_congr hg (V.wellFormed x)
        (by simp [rejectZeroWitnessCircuit, QMACircuit.WellFormed]),
      bqpAcceptance_circuit_witnesses.1]
    norm_num

private lemma qmaAcceptance_zero_witness (c : QMACircuit) (hc : c.WellFormed)
    (hw : c.witness = 0) (ψ : EuclideanSpace ℂ (SourceSpinBasis c.witness)) (hψ : ‖ψ‖ = 1) :
    qmaAcceptance c hc ψ = bqpAcceptance c hc := by
  have hsub : ∀ w : SourceSpinBasis c.witness, w = fun _ => 0 := by
    intro w
    funext i
    exfalso
    have := i.isLt
    omega
  let w₀ : SourceSpinBasis c.witness := fun _ => 0
  let α : ℂ := ψ w₀
  have hα : Complex.normSq α = 1 := by
    have hnorm : (∑ w : SourceSpinBasis c.witness, Complex.normSq (ψ w)) = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Complex.normSq_eq_norm_sq]
    rw [Finset.sum_eq_single w₀ (fun w _ hne => absurd (hsub w) hne)
      (fun h => absurd (Finset.mem_univ w₀) h)] at hnorm
    rw [hψ, one_pow] at hnorm
    exact hnorm
  have hinit : qmaInitialState c hc ψ =
      α • qmaInitialState c hc (qmaBasisWitness c.witness w₀) := by
    funext s
    simp only [qmaInitialState, Pi.smul_apply, smul_eq_mul]
    split_ifs with hs
    · have heq : (fun i : Fin c.witness =>
          s ⟨i.val, lt_of_lt_of_le i.isLt (hc.1.trans (Nat.le_succ _))⟩) = w₀ := hsub _
      rw [heq]
      simp [α, qmaBasisWitness]
    · simp
  unfold bqpAcceptance qmaAcceptance
  rw [hinit, Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, hα, one_mul]
    rfl
  · rfl

theorem bqp_subset_qma : ∀ L : DecisionProblem, InBQP L → InQMA L := by
  intro L hL
  rcases hL with ⟨V, hw, hcomp, hsound⟩
  refine ⟨V, ?_, ?_⟩
  · intro x hx
    exact ⟨qmaBasisWitness (V.generate x).witness (fun _ => 0),
      basisWitness_norm _ _, hcomp x hx⟩
  · intro x hx ψ hψ
    rw [qmaAcceptance_zero_witness (V.generate x) (V.wellFormed x) (hw x) ψ hψ]
    exact hsound x hx

private def parityMachine : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool × Bool
  initialState := (false, false)
  m := fun _ =>
    Turing.TM2.Stmt.pop false
      (fun st opt => match opt with
        | none => (st.1, true)
        | some b => (xor st.1 b, false))
      (Turing.TM2.Stmt.branch (fun st => st.2)
        (Turing.TM2.Stmt.push true (fun st => st.1)
          (Turing.TM2.Stmt.load (fun _ => (false, false)) Turing.TM2.Stmt.halt))
        (Turing.TM2.Stmt.goto (fun _ => ())))

private def parityInStacks (l : List Bool) : ∀ k : Bool, List (parityMachine.Γ k) :=
  fun k => bif k then [] else l

private def parityOutStacks (b : Bool) : ∀ k : Bool, List (parityMachine.Γ k) :=
  fun k => bif k then [b] else []

private lemma parity_step_cons (acc b : Bool) (l : List Bool) :
    parityMachine.step ⟨some (), (acc, false), parityInStacks (b :: l)⟩ =
      some ⟨some (), (xor acc b, false), parityInStacks l⟩ := by
  change some (Turing.TM2.Cfg.mk (some ()) (xor acc b, false) _) =
    some (Turing.TM2.Cfg.mk (some ()) (xor acc b, false) _)
  congr 2
  funext k
  cases k <;> rfl

private lemma parity_step_nil (acc : Bool) :
    parityMachine.step ⟨some (), (acc, false), parityInStacks []⟩ =
      some ⟨none, (false, false), parityOutStacks acc⟩ := by
  change some (Turing.TM2.Cfg.mk none (false, false) _) =
    some (Turing.TM2.Cfg.mk none (false, false) _)
  congr 2
  funext k
  cases k <;> rfl

private lemma parity_iter (l : List Bool) (acc : Bool) :
    (flip bind parityMachine.step)^[l.length + 1]
      (some ⟨some (), (acc, false), parityInStacks l⟩) =
      some ⟨none, (false, false), parityOutStacks (l.foldl xor acc)⟩ := by
  induction l generalizing acc with
  | nil =>
    erw [Function.iterate_succ_apply, flip_bind_some, parity_step_nil]
    rfl
  | cons b tl ih =>
    erw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, parity_step_cons]
    exact ih (xor acc b)

private lemma initList_parity (l : List Bool) :
    Turing.initList parityMachine l = ⟨some (), (false, false), parityInStacks l⟩ := by
  change Turing.TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k <;> rfl

private lemma haltList_parity (b : Bool) :
    Turing.haltList parityMachine [b] = ⟨none, (false, false), parityOutStacks b⟩ := by
  change Turing.TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k <;> rfl

private noncomputable def parityComputable :
    Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun b : Bool => [b])
      parityDecision where
  tm := parityMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun x := by
    refine { steps := x.length + 1, evals_in_steps := ?_, steps_le_m := ?_ }
    · have hmap : (List.map (Equiv.refl Bool).invFun x :
          List (parityMachine.Γ parityMachine.k₀)) = x := List.map_id _
      change (flip bind parityMachine.step)^[x.length + 1]
          (some (Turing.initList parityMachine (List.map (Equiv.refl Bool).invFun x))) =
        some (Turing.haltList parityMachine [parityDecision x])
      rw [hmap, initList_parity, parity_iter, haltList_parity]
      rfl
    · simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private lemma inP_parity : InP parityDecision := ⟨parityComputable⟩

theorem parity_in_p_bqp_np :
    InP parityDecision ∧
    InBQP parityDecision ∧
    InNP parityDecision ∧
    InBQP (fun _ : List Bool => false) ∧
    InBQP (fun _ : List Bool => true) :=
  ⟨inP_parity, p_subset_bqp _ inP_parity, p_subset_np _ inP_parity,
    p_subset_bqp _ inP_const_false, p_subset_bqp _ inP_const_true⟩

private abbrev StmtToken (K : Type) (Γ : K → Type) (Λ σ : Type) :=
  ((Σ k : K, σ → Γ k) ⊕ (Σ k : K, σ → Option (Γ k) → σ)) ⊕
  ((Σ k : K, σ → Option (Γ k) → σ) ⊕ (σ → σ)) ⊕
  ((σ → Bool) ⊕ ((σ → Λ) ⊕ Unit))

private def encodeStmt {K Λ σ : Type} {Γ : K → Type} :
    Turing.TM2.Stmt Γ Λ σ → List (StmtToken K Γ Λ σ)
  | .push k f q => Sum.inl (Sum.inl ⟨k, f⟩) :: encodeStmt q
  | .peek k f q => Sum.inl (Sum.inr ⟨k, f⟩) :: encodeStmt q
  | .pop k f q => Sum.inr (Sum.inl (Sum.inl ⟨k, f⟩)) :: encodeStmt q
  | .load f q => Sum.inr (Sum.inl (Sum.inr f)) :: encodeStmt q
  | .branch f q r => Sum.inr (Sum.inr (Sum.inl f)) :: (encodeStmt q ++ encodeStmt r)
  | .goto f => [Sum.inr (Sum.inr (Sum.inr (Sum.inl f)))]
  | .halt => [Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))]

private lemma encodeStmt_prefix {K Λ σ : Type} {Γ : K → Type}
    (q₁ q₂ : Turing.TM2.Stmt Γ Λ σ) (t₁ t₂ : List (StmtToken K Γ Λ σ))
    (h : encodeStmt q₁ ++ t₁ = encodeStmt q₂ ++ t₂) : q₁ = q₂ ∧ t₁ = t₂ := by
  induction q₁ generalizing q₂ t₁ t₂ with
  | push k f q ih =>
    cases q₂ with
    | push k' f' q' =>
      simp only [encodeStmt, List.cons_append, List.cons.injEq, Sum.inl.injEq,
        Sigma.mk.inj_iff] at h
      rcases h with ⟨⟨rfl, hf⟩, htl⟩
      cases eq_of_heq hf
      obtain ⟨rfl, rfl⟩ := ih q' t₁ t₂ htl
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeStmt] at h
  | peek k f q ih =>
    cases q₂ with
    | peek k' f' q' =>
      simp only [encodeStmt, List.cons_append, List.cons.injEq, Sum.inl.injEq,
        Sum.inr.injEq, Sigma.mk.inj_iff] at h
      rcases h with ⟨⟨rfl, hf⟩, htl⟩
      cases eq_of_heq hf
      obtain ⟨rfl, rfl⟩ := ih q' t₁ t₂ htl
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeStmt] at h
  | pop k f q ih =>
    cases q₂ with
    | pop k' f' q' =>
      simp only [encodeStmt, List.cons_append, List.cons.injEq, Sum.inr.injEq,
        Sum.inl.injEq, Sigma.mk.inj_iff] at h
      rcases h with ⟨⟨rfl, hf⟩, htl⟩
      cases eq_of_heq hf
      obtain ⟨rfl, rfl⟩ := ih q' t₁ t₂ htl
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeStmt] at h
  | load f q ih =>
    cases q₂ with
    | load f' q' =>
      simp only [encodeStmt, List.cons_append, List.cons.injEq, Sum.inr.injEq,
        Sum.inl.injEq] at h
      rcases h with ⟨rfl, htl⟩
      obtain ⟨rfl, rfl⟩ := ih q' t₁ t₂ htl
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeStmt] at h
  | branch f q r ihq ihr =>
    cases q₂ with
    | branch f' q' r' =>
      simp only [encodeStmt, List.cons_append, List.cons.injEq, Sum.inr.injEq,
        Sum.inl.injEq, List.append_assoc] at h
      rcases h with ⟨rfl, htl⟩
      obtain ⟨rfl, htr⟩ := ihq q' (encodeStmt r ++ t₁) (encodeStmt r' ++ t₂) htl
      obtain ⟨rfl, rfl⟩ := ihr r' t₁ t₂ htr
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeStmt] at h
  | goto f =>
    cases q₂ with
    | goto f' =>
      simp only [encodeStmt, List.cons_append, List.nil_append, List.cons.injEq,
        Sum.inr.injEq, Sum.inl.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | _ => simp [encodeStmt] at h
  | halt =>
    cases q₂ with
    | halt =>
      simp only [encodeStmt, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | _ => simp [encodeStmt] at h

private lemma stmt_countable {K Λ σ : Type} {Γ : K → Type}
    [Finite K] [∀ k, Finite (Γ k)] [Finite Λ] [Finite σ] :
    Countable (Turing.TM2.Stmt Γ Λ σ) := by
  have : Countable K := Finite.to_countable
  have : ∀ k, Countable (Γ k) := fun _ => Finite.to_countable
  have : Countable Λ := Finite.to_countable
  have : Countable σ := Finite.to_countable
  have : Countable (StmtToken K Γ Λ σ) := inferInstance
  refine Function.Injective.countable (f := encodeStmt (K := K) (Γ := Γ) (Λ := Λ) (σ := σ)) ?_
  intro q₁ q₂ h
  exact (encodeStmt_prefix q₁ q₂ [] [] (by simpa using h)).1

private abbrev CanonTM2Code :=
  Σ (nK : ℕ) (nΓ : Fin nK → ℕ) (nΛ : ℕ) (nσ : ℕ) (k₀ k₁ : Fin nK),
    (Bool → Fin (nΓ k₀)) × (Fin (nΓ k₁) → Bool) × Fin nΛ × Fin nσ ×
    (Fin nΛ → Turing.TM2.Stmt (fun i => Fin (nΓ i)) (Fin nΛ) (Fin nσ))

private lemma canonTM2Code_countable : Countable CanonTM2Code := by
  have : ∀ (nK : ℕ) (nΓ : Fin nK → ℕ) (nΛ nσ : ℕ),
      Countable (Turing.TM2.Stmt (fun i => Fin (nΓ i)) (Fin nΛ) (Fin nσ)) :=
    fun _ _ _ _ => stmt_countable
  infer_instance

private def mapStmt
    {K K' Λ Λ' σ σ' : Type} {Γ : K → Type} {Γ' : K' → Type}
    (eK : K ≃ K') (eΓ : ∀ k, Γ k ≃ Γ' (eK k)) (eΛ : Λ ≃ Λ') (eσ : σ ≃ σ') :
    Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ' Λ' σ'
  | .push k f q =>
      .push (eK k) (fun v => eΓ k (f (eσ.symm v))) (mapStmt eK eΓ eΛ eσ q)
  | .peek k f q =>
      .peek (eK k) (fun v x => eσ (f (eσ.symm v) (x.map (eΓ k).symm)))
        (mapStmt eK eΓ eΛ eσ q)
  | .pop k f q =>
      .pop (eK k) (fun v x => eσ (f (eσ.symm v) (x.map (eΓ k).symm)))
        (mapStmt eK eΓ eΛ eσ q)
  | .load f q =>
      .load (fun v => eσ (f (eσ.symm v))) (mapStmt eK eΓ eΛ eσ q)
  | .branch f q r =>
      .branch (fun v => f (eσ.symm v))
        (mapStmt eK eΓ eΛ eσ q) (mapStmt eK eΓ eΛ eσ r)
  | .goto f => .goto (fun v => eΛ (f (eσ.symm v)))
  | .halt => .halt

private def mapStacks
    {K K' : Type} {Γ : K → Type} {Γ' : K' → Type}
    (eK : K ≃ K') (eΓ : ∀ k, Γ k ≃ Γ' (eK k))
    (S : ∀ k, List (Γ k)) (k' : K') : List (Γ' k') :=
  (S (eK.symm k')).map (fun a => (eK.apply_symm_apply k') ▸ (eΓ (eK.symm k') a))

private def mapCfg
    {K K' Λ Λ' σ σ' : Type} {Γ : K → Type} {Γ' : K' → Type}
    (eK : K ≃ K') (eΓ : ∀ k, Γ k ≃ Γ' (eK k)) (eΛ : Λ ≃ Λ') (eσ : σ ≃ σ')
    (c : Turing.TM2.Cfg Γ Λ σ) : Turing.TM2.Cfg Γ' Λ' σ' :=
  ⟨c.l.map eΛ, eσ c.var, mapStacks eK eΓ c.stk⟩

private lemma mapStacks_apply
    {K K' : Type} {Γ : K → Type} {Γ' : K' → Type}
    (eK : K ≃ K') (eΓ : ∀ k, Γ k ≃ Γ' (eK k))
    (S : ∀ k, List (Γ k)) (k : K) :
    mapStacks eK eΓ S (eK k) = (S k).map (eΓ k) := by
  unfold mapStacks
  have hj : eK.symm (eK k) = k := eK.symm_apply_apply k
  generalize eK.apply_symm_apply (eK k) = p
  revert p
  rw [hj]
  intro p
  rw [Subsingleton.elim p rfl]

private lemma mapStacks_update
    {K K' : Type} [DecidableEq K] [DecidableEq K'] {Γ : K → Type} {Γ' : K' → Type}
    (eK : K ≃ K') (eΓ : ∀ k, Γ k ≃ Γ' (eK k))
    (S : ∀ k, List (Γ k)) (k : K) (xs : List (Γ k)) :
    mapStacks eK eΓ (Function.update S k xs) =
      Function.update (mapStacks eK eΓ S) (eK k) (xs.map (eΓ k)) := by
  funext k'
  by_cases h : k' = eK k
  · subst h
    rw [mapStacks_apply, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h]
    unfold mapStacks
    have hne : eK.symm k' ≠ k := fun heq => h (by rw [← heq, eK.apply_symm_apply])
    rw [Function.update_of_ne hne]

private lemma mapCfg_stepAux
    {K K' Λ Λ' σ σ' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type}
    (eK : K ≃ K') (eΓ : ∀ k, Γ k ≃ Γ' (eK k)) (eΛ : Λ ≃ Λ') (eσ : σ ≃ σ')
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (mapStmt eK eΓ eΛ eσ q) (eσ v) (mapStacks eK eΓ S) =
      mapCfg eK eΓ eΛ eσ (Turing.TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [mapStmt, Turing.TM2.stepAux, Equiv.symm_apply_apply]
    rw [mapStacks_apply, ← List.map_cons, ← mapStacks_update]
    exact ih v _
  | peek k f q ih =>
    simp only [mapStmt, Turing.TM2.stepAux, Equiv.symm_apply_apply]
    rw [mapStacks_apply, List.head?_map, Option.map_map]
    have hcomp : ((eΓ k).symm ∘ eΓ k) = id := funext (eΓ k).symm_apply_apply
    simp only [hcomp, Option.map_id, id_eq]
    exact ih _ S
  | pop k f q ih =>
    simp only [mapStmt, Turing.TM2.stepAux, Equiv.symm_apply_apply]
    rw [mapStacks_apply, List.head?_map, Option.map_map]
    have hcomp : ((eΓ k).symm ∘ eΓ k) = id := funext (eΓ k).symm_apply_apply
    simp only [hcomp, Option.map_id, id_eq]
    rw [← List.map_tail, ← mapStacks_update]
    exact ih _ _
  | load f q ih =>
    simp only [mapStmt, Turing.TM2.stepAux, Equiv.symm_apply_apply]
    exact ih _ S
  | branch f q r ihq ihr =>
    simp only [mapStmt, Turing.TM2.stepAux, Equiv.symm_apply_apply]
    cases hv : f v
    · simpa only [Bool.cond_false] using ihr v S
    · simpa only [Bool.cond_true] using ihq v S
  | goto f =>
    simp [mapStmt, Turing.TM2.stepAux, mapCfg]
  | halt =>
    simp [mapStmt, Turing.TM2.stepAux, mapCfg]

private lemma mapCfg_step
    {K K' Λ Λ' σ σ' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type}
    (eK : K ≃ K') (eΓ : ∀ k, Γ k ≃ Γ' (eK k)) (eΛ : Λ ≃ Λ') (eσ : σ ≃ σ')
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (c : Turing.TM2.Cfg Γ Λ σ) :
    Turing.TM2.step (fun l' => mapStmt eK eΓ eΛ eσ (M (eΛ.symm l')))
        (mapCfg eK eΓ eΛ eσ c) =
      (Turing.TM2.step M c).map (mapCfg eK eΓ eΛ eσ) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l =>
    simp only [Turing.TM2.step, mapCfg, Option.map_some, Equiv.symm_apply_apply]
    exact congrArg some (mapCfg_stepAux eK eΓ eΛ eσ (M l) v S)

private def evalCanonCode (C : CanonTM2Code) (x y : List Bool) : Prop :=
  let ⟨_, nΓ, nΛ, nσ, k₀, k₁, inEnc, outDec, main, init, prog⟩ := C
  ∃ n : ℕ, ∃ c : Turing.TM2.Cfg (fun i => Fin (nΓ i)) (Fin nΛ) (Fin nσ),
    Binary.Trace (Turing.TM2.step prog) n
      ⟨some main, init, Function.update (fun _ => []) k₀ (x.map inEnc)⟩ c ∧
    c.l = none ∧
    (c.stk k₁).map outDec = y

private lemma trace_halted_unique {α : Type*} {f : α → Option α}
    {n₁ n₂ : ℕ} {a b₁ b₂ : α}
    (h₁ : Binary.Trace f n₁ a b₁) (h₂ : Binary.Trace f n₂ a b₂)
    (hb₁ : f b₁ = none) (hb₂ : f b₂ = none) : b₁ = b₂ := by
  induction h₁ generalizing n₂ with
  | refl =>
    cases h₂ with
    | refl => rfl
    | cons hs _ => exact absurd (hs.symm.trans hb₁) (by simp)
  | cons hs _ ih =>
    cases h₂ with
    | refl => exact absurd (hs.symm.trans hb₂) (by simp)
    | cons hs' ht' =>
      have hnext := Option.some.inj (hs.symm.trans hs')
      subst hnext
      exact ih ht' hb₁

private lemma evalCanonCode_functional (C : CanonTM2Code) (x y₁ y₂ : List Bool)
    (h₁ : evalCanonCode C x y₁) (h₂ : evalCanonCode C x y₂) : y₁ = y₂ := by
  rcases C with ⟨nK, nΓ, nΛ, nσ, k₀, k₁, inEnc, outDec, main, init, prog⟩
  rcases h₁ with ⟨n₁, c₁, ht₁, hl₁, hy₁⟩
  rcases h₂ with ⟨n₂, c₂, ht₂, hl₂, hy₂⟩
  have hstep₁ : Turing.TM2.step prog c₁ = none := by
    cases c₁ with | mk l v S => simp only at hl₁; subst hl₁; rfl
  have hstep₂ : Turing.TM2.step prog c₂ = none := by
    cases c₂ with | mk l v S => simp only at hl₂; subst hl₂; rfl
  have hc := trace_halted_unique ht₁ ht₂ hstep₁ hstep₂
  rw [← hy₁, ← hy₂, hc]

private lemma exists_canonCode_of_polyTime {β : Type} {eb : β → List Bool} {f : List Bool → β}
    (h : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) eb f) :
    ∃ C : CanonTM2Code, ∀ x, evalCanonCode C x (eb (f x)) := by
  let h' := TM2FiniteAlphabet.restrictPolyTime h
  let M := h'.tm
  let _ := M.kDecidableEq
  let _ := M.kFin
  let _ := M.ΛFin
  let _ := M.σFin
  let _ : ∀ k, Fintype (M.Γ k) := fun k =>
    @Fintype.ofFinite _ (TM2FiniteAlphabet.restrictPolyTime_finite h k)
  let nK := Fintype.card M.K
  let eK : M.K ≃ Fin nK := Fintype.equivFin M.K
  let nΓ : Fin nK → ℕ := fun i => Fintype.card (M.Γ (eK.symm i))
  let Γ' : Fin nK → Type := fun i => Fin (nΓ i)
  let eΓ : ∀ k : M.K, M.Γ k ≃ Γ' (eK k) := fun k =>
    (Fintype.equivFin (M.Γ k)).trans
      (Equiv.cast (congrArg Fin (by simp only [nΓ, Equiv.symm_apply_apply])))
  let nΛ := Fintype.card M.Λ
  let eΛ : M.Λ ≃ Fin nΛ := Fintype.equivFin M.Λ
  let nσ := Fintype.card M.σ
  let eσ : M.σ ≃ Fin nσ := Fintype.equivFin M.σ
  let prog : Fin nΛ → Turing.TM2.Stmt Γ' (Fin nΛ) (Fin nσ) :=
    fun l' => mapStmt (Γ' := Γ') eK eΓ eΛ eσ (M.m (eΛ.symm l'))
  refine ⟨⟨nK, nΓ, nΛ, nσ, eK M.k₀, eK M.k₁,
    fun b => eΓ M.k₀ (h'.inputAlphabet.symm b),
    fun a => h'.outputAlphabet ((eΓ M.k₁).symm a),
    eΛ M.main, eσ M.initialState, prog⟩, ?_⟩
  intro x
  have htr : Binary.Trace (Turing.TM2.step M.m) (h'.outputsFun x).steps
      (Turing.initList M (x.map h'.inputAlphabet.symm))
      (Turing.haltList M ((eb (f x)).map h'.outputAlphabet.symm)) :=
    Binary.Trace.of_inTime (h'.outputsFun x)
  have hstep : ∀ a b : Turing.TM2.Cfg M.Γ M.Λ M.σ, Turing.TM2.step M.m a = some b →
      Turing.TM2.step prog (mapCfg (Γ' := Γ') eK eΓ eΛ eσ a) =
        some (mapCfg (Γ' := Γ') eK eΓ eΛ eσ b) := by
    intro a b hab
    change Turing.TM2.step (fun l' => mapStmt (Γ' := Γ') eK eΓ eΛ eσ (M.m (eΛ.symm l')))
        (mapCfg (Γ' := Γ') eK eΓ eΛ eσ a) = _
    rw [mapCfg_step (Γ' := Γ') eK eΓ eΛ eσ M.m a, hab]
    rfl
  have htr' := Binary.Trace.map (mapCfg (Γ' := Γ') eK eΓ eΛ eσ) hstep htr
  have hinit :
      mapCfg (Γ' := Γ') eK eΓ eΛ eσ (Turing.initList M (x.map h'.inputAlphabet.symm)) =
        ⟨some (eΛ M.main), eσ M.initialState,
          Function.update (fun _ => []) (eK M.k₀)
            (x.map (fun b => eΓ M.k₀ (h'.inputAlphabet.symm b)))⟩ := by
    have hstk : (Turing.initList M (x.map h'.inputAlphabet.symm)).stk =
        Function.update (fun _ => []) M.k₀ (x.map h'.inputAlphabet.symm) := by
      funext k
      by_cases hk : k = M.k₀
      · subst hk; simp [Turing.initList]
      · simp [Turing.initList, hk]
    refine FiniteComposition.cfg_ext rfl rfl ?_
    change mapStacks (Γ' := Γ') eK eΓ (Turing.initList M (x.map h'.inputAlphabet.symm)).stk = _
    rw [hstk, mapStacks_update (Γ' := Γ'), List.map_map]
    have hempty : mapStacks (Γ' := Γ') eK eΓ (fun _ => []) = (fun _ => []) := funext fun _ => rfl
    rw [hempty]
    rfl
  refine ⟨(h'.outputsFun x).steps,
    mapCfg (Γ' := Γ') eK eΓ eΛ eσ (Turing.haltList M ((eb (f x)).map h'.outputAlphabet.symm)),
    hinit ▸ htr', rfl, ?_⟩
  change (mapStacks (Γ' := Γ') eK eΓ (Turing.haltList M ((eb (f x)).map h'.outputAlphabet.symm)).stk
      (eK M.k₁)).map (fun a => h'.outputAlphabet ((eΓ M.k₁).symm a)) = eb (f x)
  rw [mapStacks_apply (Γ' := Γ')]
  have hhalt : (Turing.haltList M ((eb (f x)).map h'.outputAlphabet.symm)).stk M.k₁ =
      (eb (f x)).map h'.outputAlphabet.symm := by
    simp [Turing.haltList]
  rw [hhalt, List.map_map, List.map_map]
  have hid : (((fun a => h'.outputAlphabet ((eΓ M.k₁).symm a)) ∘ eΓ M.k₁) ∘
      h'.outputAlphabet.symm) = id := by
    funext b
    simp
  rw [hid, List.map_id]

private def codeDecides (C : CanonTM2Code) (L : DecisionProblem) : Prop :=
  ∃ V : QuantumVerifier,
    (∀ x, evalCanonCode C x (qmaCircuitCodec.encode (V.generate x))) ∧
    (∀ x, (V.generate x).witness = 0) ∧
    (∀ x, L x = true → (2 / 3 : ℝ) ≤ bqpAcceptance (V.generate x) (V.wellFormed x)) ∧
    (∀ x, L x = false → bqpAcceptance (V.generate x) (V.wellFormed x) ≤ (1 / 3 : ℝ))

private lemma inBQP_exists_code {L : DecisionProblem} (hL : InBQP L) :
    ∃ C : CanonTM2Code, codeDecides C L := by
  rcases hL with ⟨V, hw, hcomp, hsound⟩
  obtain ⟨C, hC⟩ := exists_canonCode_of_polyTime V.uniform
  exact ⟨C, V, hC, hw, hcomp, hsound⟩

private lemma codeDecides_unique {C : CanonTM2Code} {L₁ L₂ : DecisionProblem}
    (h₁ : codeDecides C L₁) (h₂ : codeDecides C L₂) : L₁ = L₂ := by
  rcases h₁ with ⟨V₁, he₁, _, hc₁, hs₁⟩
  rcases h₂ with ⟨V₂, he₂, _, hc₂, hs₂⟩
  funext x
  have hgen : V₁.generate x = V₂.generate x :=
    qmaCircuitCodec.encode_injective (evalCanonCode_functional C x _ _ (he₁ x) (he₂ x))
  have hacc : bqpAcceptance (V₁.generate x) (V₁.wellFormed x) =
      bqpAcceptance (V₂.generate x) (V₂.wellFormed x) :=
    bqpAcceptance_congr hgen (V₁.wellFormed x) (V₂.wellFormed x)
  cases hx₁ : L₁ x <;> cases hx₂ : L₂ x
  · rfl
  · exfalso
    have ha := hs₁ x hx₁
    have hb := hc₂ x hx₂
    linarith
  · exfalso
    have ha := hc₁ x hx₁
    have hb := hs₂ x hx₂
    linarith
  · rfl

theorem inBQP_countable_and_proper :
    Set.Countable {L : DecisionProblem | InBQP L} ∧
    ∃ L : DecisionProblem, ¬ InBQP L := by
  have hcount : Set.Countable {L : DecisionProblem | InBQP L} := by
    have : Countable CanonTM2Code := canonTM2Code_countable
    let f : {L : DecisionProblem | InBQP L} → CanonTM2Code :=
      fun L => (inBQP_exists_code L.property).choose
    have hf : Function.Injective f := by
      intro L₁ L₂ h
      apply Subtype.ext
      have h₁ : codeDecides (f L₁) L₁.val := (inBQP_exists_code L₁.property).choose_spec
      have h₂ : codeDecides (f L₂) L₂.val := (inBQP_exists_code L₂.property).choose_spec
      rw [← h] at h₂
      exact codeDecides_unique h₁ h₂
    exact Set.countable_coe_iff.mp (Function.Injective.countable hf)
  refine ⟨hcount, ?_⟩
  by_contra hnot
  have hall : ∀ L : DecisionProblem, InBQP L := fun L => by
    by_contra hL
    exact hnot ⟨L, hL⟩
  have huniv : ({L : DecisionProblem | InBQP L} : Set DecisionProblem) = Set.univ := by
    ext L
    simp [hall L]
  rw [huniv] at hcount
  have : Countable DecisionProblem := Set.countable_univ_iff.mp hcount
  have : Nonempty DecisionProblem := ⟨fun _ => false⟩
  obtain ⟨e, he⟩ := exists_surjective_nat DecisionProblem
  let diag : DecisionProblem := fun x => !(e x.length x)
  obtain ⟨n, hn⟩ := he diag
  have hbad := congrFun hn (List.replicate n true)
  simp only [diag, List.length_replicate] at hbad
  cases hval : e n (List.replicate n true) <;> simp [hval] at hbad

theorem np_not_subset_bqp_implies_p_ne_np
    (h : ∃ L : DecisionProblem, InNP L ∧ ¬ InBQP L) : PNeNP := by
  rcases h with ⟨L, hNP, hBQP⟩
  exact ⟨L, hNP, fun hP => hBQP (p_subset_bqp L hP)⟩

assert_no_sorry bqpAcceptance_circuit_witnesses
assert_no_sorry p_subset_bqp
assert_no_sorry bqp_subset_qma
assert_no_sorry parity_in_p_bqp_np
assert_no_sorry inBQP_countable_and_proper
assert_no_sorry np_not_subset_bqp_implies_p_ne_np

assert_pure_kernel bqpAcceptance_circuit_witnesses
assert_pure_kernel p_subset_bqp
assert_pure_kernel bqp_subset_qma
assert_pure_kernel parity_in_p_bqp_np
assert_pure_kernel inBQP_countable_and_proper
assert_pure_kernel np_not_subset_bqp_implies_p_ne_np

assert_statement_coupled bqpAcceptance_circuit_witnesses
  [bqpAcceptance, rejectZeroWitnessCircuit, acceptZeroWitnessCircuit, hadamardCircuit]
assert_statement_coupled p_subset_bqp [InP, InBQP]
assert_statement_coupled bqp_subset_qma [InBQP, InQMA]
assert_statement_coupled parity_in_p_bqp_np [parityDecision, InP, InBQP, InNP]
assert_statement_coupled inBQP_countable_and_proper [InBQP, DecisionProblem]
assert_statement_coupled np_not_subset_bqp_implies_p_ne_np [InNP, InBQP, PNeNP]

end PhysProof.Complexity
