import PhysProof.Foundations.ItFromBit.ManyQubitsConnectedGraph
import Mathlib.Analysis.Matrix.Normed
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Many qubits from a level theory — Recursive 2^n-level MState equiv from LevelTheory.pair assuming 3-ball at N=2, turns, one interaction, associativity, motion extension, closed states, affine questions; parts may be mirrored. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker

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

private theorem ReadByNParts.turnsPart_parts {n : ℕ} {V V' U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {S' : StateSpace V'}
    {P : StateSpace U} {R : ReadByNParts n S P} {i : Fin n} (h : R.TurnsPart i)
    (e : Fin n → SameStates S S') : (R.parts e).TurnsPart i := by
  intro ω ω' hω hω'
  obtain ⟨φ, Φ, t, ht, hm⟩ := h _ _ ((e i).symm.pure hω) ((e i).symm.pure hω')
  refine ⟨(e i).move φ, Φ, t, ?_, fun s ρ qs => ?_⟩
  · change (e i).toEquiv (φ.flow t ((e i).toEquiv.symm ω)) = ω'
    change φ.flow t ((e i).toEquiv.symm ω) = (e i).toEquiv.symm ω' at ht
    rw [ht, Equiv.apply_symm_apply]
  · refine (hm s ρ (fun k => (e k).pull (qs k))).trans ?_
    refine congrArg (fun f => (R.joint f).yes ρ) (funext fun k => ?_)
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
      ext τ
      simp [SameStates.pull, Motion.pull, SameStates.move]
    · simp [hki]

private theorem ReadByNParts.pairInteracts_parts {n : ℕ} {V V' U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup U] [Module ℝ U] {S : StateSpace V} {S' : StateSpace V'}
    {P : StateSpace U} {R : ReadByNParts n S P} {i j : Fin n} (h : R.PairInteracts i j)
    (e : Fin n → SameStates S S') : (R.parts e).PairInteracts i j := by
  obtain ⟨Φ, t, ωs, honly, hcorr⟩ := h
  refine ⟨Φ, t, fun k => (e k).toEquiv (ωs k), ?_, ?_⟩
  · intro s νs qs
    have h1 := honly s (fun k => (e k).toEquiv.symm (νs k)) (fun k => (e k).pull (qs k))
    have hmask : (fun k => if k = i ∨ k = j then (e k).pull (qs k) else Question.always S) =
        fun k => (e k).pull (if k = i ∨ k = j then qs k else Question.always S') :=
      funext fun k => by
        by_cases hk : k = i ∨ k = j
        · simp [hk]
        · simp only [hk, ite_false]
          ext τ
          rfl
    rw [hmask] at h1
    refine h1.trans (congrArg _ (Finset.prod_congr rfl fun k _ => ?_))
    change (qs k).yes ((e k).toEquiv ((e k).toEquiv.symm (νs k))) = (qs k).yes (νs k)
    rw [Equiv.apply_symm_apply]
  · intro hunc
    apply hcorr
    intro q r
    have hback : (fun k => (e k).toEquiv.symm ((e k).toEquiv (ωs k))) = ωs :=
      funext fun k => Equiv.symm_apply_apply (e k).toEquiv (ωs k)
    have hpj : ∀ (q' r' : Question S),
        ((R.parts e).pairJoint i j ((e i).symm.pull q') ((e j).symm.pull r')).yes
          (Φ.flow t ((R.parts e).prod (fun k => (e k).toEquiv (ωs k)))) =
        (R.pairJoint i j q' r').yes (Φ.flow t (R.prod ωs)) := fun q' r' => by
      change (R.joint (fun k => (e k).pull
        (if k = i then (e i).symm.pull q' else if k = j then (e j).symm.pull r'
          else Question.always S'))).yes
          (Φ.flow t (R.prod (fun k => (e k).toEquiv.symm ((e k).toEquiv (ωs k))))) = _
      rw [hback]
      refine congrArg (fun f => (R.joint f).yes (Φ.flow t (R.prod ωs))) (funext fun k => ?_)
      by_cases hki : k = i
      · subst hki
        simp only [ite_true]
        ext τ
        exact congrArg q'.yes ((e k).toEquiv.symm_apply_apply τ)
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ite_false, ite_true]
          ext τ
          exact congrArg r'.yes ((e k).toEquiv.symm_apply_apply τ)
        · simp only [hki, hkj, ite_false]
          ext τ
          rfl
    have h2 := hunc ((e i).symm.pull q) ((e j).symm.pull r)
    change ((R.parts e).pairJoint i j ((e i).symm.pull q) ((e j).symm.pull r)).yes _ =
      ((R.parts e).pairJoint i j ((e i).symm.pull q) ((e j).symm.pull (Question.always S))).yes _ *
      ((R.parts e).pairJoint i j ((e i).symm.pull (Question.always S)) ((e j).symm.pull r)).yes _
      at h2
    rwa [hpj q r, hpj q (Question.always S), hpj (Question.always S) r] at h2

private theorem readByNTwoLevel_movesPart {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) (hExt : Θ.PairExtendsMotion) :
    ∀ (n : ℕ) (i : Fin n) (φ : Motion (Θ.system 2)),
      ∃ Φ : Motion (Θ.system (2 ^ n)), (Θ.readByNTwoLevel n).MovesPart i φ Φ
  | 0, i, _ => i.elim0
  | 1, i, φ => by
    refine ⟨φ, fun t ρ qs => ?_⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    change (qs 0).yes (φ.flow t ρ) = (Function.update qs 0 (φ.pull t (qs 0)) 0).yes ρ
    simp [Motion.pull]
  | m + 2, i, φ => by
    refine Fin.lastCases ?_ ?_ i
    · obtain ⟨Φ, hΦ⟩ := hExt.2 (2 ^ (m + 1)) 2 φ
      refine ⟨Φ, fun t ρ qs => ?_⟩
      refine (hΦ t ρ ((Θ.readByNTwoLevel (m + 1)).joint (fun k => qs k.castSucc))
        (qs (Fin.last (m + 1)))).trans ?_
      have hinit : (fun k : Fin (m + 1) =>
          Function.update qs (Fin.last (m + 1)) (φ.pull t (qs (Fin.last (m + 1)))) k.castSucc) =
          fun k => qs k.castSucc :=
        funext fun k => Function.update_of_ne (Fin.castSucc_ne_last k) _ _
      change ((Θ.pair (2 ^ (m + 1)) 2).both
          ((Θ.readByNTwoLevel (m + 1)).joint (fun k => qs k.castSucc))
          (φ.pull t (qs (Fin.last (m + 1))))).yes ρ =
        ((Θ.pair (2 ^ (m + 1)) 2).both
          ((Θ.readByNTwoLevel (m + 1)).joint (fun k =>
            Function.update qs (Fin.last (m + 1)) (φ.pull t (qs (Fin.last (m + 1)))) k.castSucc))
          (Function.update qs (Fin.last (m + 1))
            (φ.pull t (qs (Fin.last (m + 1)))) (Fin.last (m + 1)))).yes ρ
      rw [hinit, Function.update_self]
    · intro j
      obtain ⟨Φ', hΦ'⟩ := readByNTwoLevel_movesPart Θ hExt (m + 1) j φ
      obtain ⟨Φ, hΦ⟩ := hExt.1 (2 ^ (m + 1)) 2 Φ'
      refine ⟨Φ, fun t ρ qs => ?_⟩
      refine (hΦ t ρ ((Θ.readByNTwoLevel (m + 1)).joint (fun k => qs k.castSucc))
        (qs (Fin.last (m + 1)))).trans ?_
      have hpull : Φ'.pull t ((Θ.readByNTwoLevel (m + 1)).joint (fun k => qs k.castSucc)) =
          (Θ.readByNTwoLevel (m + 1)).joint
            (Function.update (fun k => qs k.castSucc) j (φ.pull t (qs j.castSucc))) := by
        ext σ
        exact hΦ' t σ (fun k => qs k.castSucc)
      have hinit : (fun k : Fin (m + 1) =>
          Function.update qs j.castSucc (φ.pull t (qs j.castSucc)) k.castSucc) =
          Function.update (fun k => qs k.castSucc) j (φ.pull t (qs j.castSucc)) := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_inj.1 h)
          simp [hkj, hne]
      have hlast : Function.update qs j.castSucc (φ.pull t (qs j.castSucc)) (Fin.last (m + 1)) =
          qs (Fin.last (m + 1)) :=
        Function.update_of_ne (Fin.castSucc_ne_last j).symm _ _
      rw [hpull, ← hinit, ← hlast]
      rfl

private theorem pairAssoc_prod {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) {A B C : ℕ} [NeZero A] [NeZero B] [NeZero C]
    {e : SameStates (Θ.system ((A * B) * C)) (Θ.system (A * (B * C)))}
    (he : ∀ (qA : Question (Θ.system A)) (qB : Question (Θ.system B)) (qC : Question (Θ.system C))
      (ρ : (Θ.system ((A * B) * C)).states),
      ((Θ.pair A (B * C)).both qA ((Θ.pair B C).both qB qC)).yes (e.toEquiv ρ) =
        ((Θ.pair (A * B) C).both ((Θ.pair A B).both qA qB) qC).yes ρ)
    (ωA : (Θ.system A).states) (ωB : (Θ.system B).states) (ωC : (Θ.system C).states) :
    e.toEquiv ((Θ.pair (A * B) C).prod ((Θ.pair A B).prod ωA ωB) ωC) =
      (Θ.pair A (B * C)).prod ωA ((Θ.pair B C).prod ωB ωC) := by
  let lhs := e.toEquiv ((Θ.pair (A * B) C).prod ((Θ.pair A B).prod ωA ωB) ωC)
  let rhs := (Θ.pair A (B * C)).prod ωA ((Θ.pair B C).prod ωB ωC)
  refine (Θ.pair A (B * C)).parts_suffice lhs rhs fun qA pBC => ?_
  have htriple : ∀ (qB : Question (Θ.system B)) (qC : Question (Θ.system C)),
      ((Θ.pair A (B * C)).both qA ((Θ.pair B C).both qB qC)).yes lhs =
      ((Θ.pair A (B * C)).both qA ((Θ.pair B C).both qB qC)).yes rhs := fun qB qC => by
    change ((Θ.pair A (B * C)).both qA ((Θ.pair B C).both qB qC)).yes
        (e.toEquiv ((Θ.pair (A * B) C).prod ((Θ.pair A B).prod ωA ωB) ωC)) =
      ((Θ.pair A (B * C)).both qA ((Θ.pair B C).both qB qC)).yes
        ((Θ.pair A (B * C)).prod ωA ((Θ.pair B C).prod ωB ωC))
    rw [he, (Θ.pair (A * B) C).both_prod, (Θ.pair A B).both_prod,
      (Θ.pair A (B * C)).both_prod, (Θ.pair B C).both_prod, mul_assoc]
  obtain ⟨c₁, σ₁, hσ₁⟩ := (Θ.pair A (B * C)).right_given lhs qA
  obtain ⟨c₂, σ₂, hσ₂⟩ := (Θ.pair A (B * C)).right_given rhs qA
  have hall : (Θ.pair B C).both (Question.always (Θ.system B)) (Question.always (Θ.system C)) =
      Question.always (Θ.system (B * C)) :=
    Question.ext (funext (Θ.pair B C).both_always)
  have hc : c₁ = c₂ := by
    have ha := htriple (Question.always (Θ.system B)) (Question.always (Θ.system C))
    rw [hall, hσ₁, hσ₂] at ha
    simpa [Question.always] using ha
  subst hc
  rcases eq_or_ne c₁ 0 with rfl | hc0
  · rw [hσ₁, hσ₂, zero_mul, zero_mul]
  · have hσeq : σ₁ = σ₂ := (Θ.pair B C).parts_suffice σ₁ σ₂ fun qB qC => by
      have h1 := htriple qB qC
      rw [hσ₁, hσ₂] at h1
      exact mul_left_cancel₀ hc0 h1
    rw [hσ₁, hσ₂, hσeq]

private theorem readByNTwoLevel_pairInteracts_last {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (r : ℕ) :
    (Θ.readByNTwoLevel (r + 3)).PairInteracts
      (Fin.last (r + 1) : Fin (r + 2)).castSucc (Fin.last (r + 1) : Fin (r + 2)).succ := by
  let A := 2 ^ (r + 1)
  have : NeZero A := inferInstance
  obtain ⟨e, he⟩ := hAssoc A 2 2
  obtain ⟨Φ₀, t, ω₀, ω₁, hnc⟩ := hInt
  obtain ⟨Ψ, hΨ⟩ := hExt.2 A (2 * 2) Φ₀
  let Φ : Motion (Θ.system (2 ^ (r + 3))) := e.symm.move Ψ
  let ω_def : (Θ.system 2).states :=
    ⟨(Θ.system 2).nonempty.choose, (Θ.system 2).nonempty.choose_spec⟩
  let ωs : Fin (r + 3) → (Θ.system 2).states :=
    Fin.snoc (Fin.snoc (fun _ : Fin (r + 1) => ω_def) ω₀) ω₁
  have heval : ∀ (s : ℝ) (νs : Fin (r + 3) → (Θ.system 2).states)
      (qs : Fin (r + 3) → Question (Θ.system 2)),
      ((Θ.readByNTwoLevel (r + 3)).joint qs).yes
          (Φ.flow s ((Θ.readByNTwoLevel (r + 3)).prod νs)) =
        (∏ a : Fin (r + 1), (qs a.castSucc.castSucc).yes (νs a.castSucc.castSucc)) *
        ((Θ.pair 2 2).both (qs (Fin.last (r + 1)).castSucc) (qs (Fin.last (r + 2)))).yes
          (Φ₀.flow s ((Θ.pair 2 2).prod
            (νs (Fin.last (r + 1)).castSucc) (νs (Fin.last (r + 2))))) := by
    intro s νs qs
    let R'' := Θ.readByNTwoLevel (r + 1)
    let qs'' : Fin (r + 1) → Question (Θ.system 2) := fun a => qs a.castSucc.castSucc
    let νs'' : Fin (r + 1) → (Θ.system 2).states := fun a => νs a.castSucc.castSucc
    let q₁ := qs (Fin.last (r + 1)).castSucc
    let q₂ := qs (Fin.last (r + 2))
    let ν₁ := νs (Fin.last (r + 1)).castSucc
    let ν₂ := νs (Fin.last (r + 2))
    change ((Θ.pair (A * 2) 2).both ((Θ.pair A 2).both (R''.joint qs'') q₁) q₂).yes
      (e.toEquiv.symm (Ψ.flow s (e.toEquiv
        ((Θ.pair (A * 2) 2).prod ((Θ.pair A 2).prod (R''.prod νs'') ν₁) ν₂)))) = _
    have hstep1 := he (R''.joint qs'') q₁ q₂
      (e.toEquiv.symm (Ψ.flow s (e.toEquiv
        ((Θ.pair (A * 2) 2).prod ((Θ.pair A 2).prod (R''.prod νs'') ν₁) ν₂))))
    rw [Equiv.apply_symm_apply] at hstep1
    rw [← hstep1, pairAssoc_prod Θ he (R''.prod νs'') ν₁ ν₂, hΨ,
      (Θ.pair A (2 * 2)).both_prod, R''.joint_prod]
    rfl
  have hsucc_last : (Fin.last (r + 1) : Fin (r + 2)).succ = Fin.last (r + 2) := rfl
  refine ⟨Φ, t, ωs, ?_, ?_⟩
  · intro s νs qs
    rw [heval s νs qs]
    have hmask := heval s νs (fun a : Fin (r + 3) =>
      if a = (Fin.last (r + 1)).castSucc ∨ a = Fin.last (r + 2) then qs a
      else Question.always (Θ.system 2))
    have hprod1 : (∏ a : Fin (r + 1),
        (if a.castSucc.castSucc = (Fin.last (r + 1)).castSucc ∨
            a.castSucc.castSucc = Fin.last (r + 2) then qs a.castSucc.castSucc
          else Question.always (Θ.system 2)).yes (νs a.castSucc.castSucc)) = 1 := by
      refine Finset.prod_eq_one fun a _ => ?_
      have h1 : a.castSucc.castSucc ≠ (Fin.last (r + 1)).castSucc := fun h =>
        Fin.castSucc_ne_last a (Fin.castSucc_inj.1 h)
      have h2 : a.castSucc.castSucc ≠ Fin.last (r + 2) :=
        Fin.castSucc_ne_last a.castSucc
      simp [h1, h2, Question.always]
    rw [hprod1, one_mul] at hmask
    have hq1 : (if (Fin.last (r + 1)).castSucc = (Fin.last (r + 1)).castSucc ∨
        (Fin.last (r + 1)).castSucc = Fin.last (r + 2) then qs (Fin.last (r + 1)).castSucc
        else Question.always (Θ.system 2)) = qs (Fin.last (r + 1)).castSucc := by simp
    have hq2 : (if Fin.last (r + 2) = (Fin.last (r + 1)).castSucc ∨
        Fin.last (r + 2) = Fin.last (r + 2) then qs (Fin.last (r + 2))
        else Question.always (Θ.system 2)) = qs (Fin.last (r + 2)) := by simp
    rw [hq1, hq2] at hmask
    rw [hsucc_last, hmask, mul_comm]
    congr 1
    refine Finset.prod_bij (fun (a : Fin (r + 1)) _ => a.castSucc.castSucc)
      (fun a _ => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun h => Fin.castSucc_ne_last a (Fin.castSucc_inj.1 h),
        Fin.castSucc_ne_last a.castSucc⟩)
      (fun a₁ _ a₂ _ h => Fin.castSucc_inj.1 (Fin.castSucc_inj.1 h))
      (fun b hb => by
        have hne := (Finset.mem_filter.1 hb).2
        have hb_lt : b.val < r + 1 := by
          have hlt := b.isLt
          have hne1 : b.val ≠ r + 1 := fun hv => hne.1 (Fin.ext hv)
          have hne2 : b.val ≠ r + 2 := fun hv => hne.2 (Fin.ext hv)
          omega
        exact ⟨⟨b.val, hb_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · intro hunc
    apply hnc
    intro q r'
    have hω0 : ωs (Fin.last (r + 1)).castSucc = ω₀ := by
      simp only [ωs, Fin.snoc_castSucc, Fin.snoc_last]
    have hω1 : ωs (Fin.last (r + 2)) = ω₁ := by
      simp only [ωs, Fin.snoc_last]
    have hpj : ∀ (q₁ q₂ : Question (Θ.system 2)),
        ((Θ.readByNTwoLevel (r + 3)).pairJoint
          (Fin.last (r + 1)).castSucc (Fin.last (r + 2)) q₁ q₂).yes
          (Φ.flow t ((Θ.readByNTwoLevel (r + 3)).prod ωs)) =
        ((Θ.pair 2 2).both q₁ q₂).yes (Φ₀.flow t ((Θ.pair 2 2).prod ω₀ ω₁)) := by
      intro q₁ q₂
      rw [ReadByNParts.pairJoint, heval t ωs, hω0, hω1]
      have hprod1 : (∏ a : Fin (r + 1),
          (if a.castSucc.castSucc = (Fin.last (r + 1)).castSucc then q₁
            else if a.castSucc.castSucc = Fin.last (r + 2) then q₂
            else Question.always (Θ.system 2)).yes (ωs a.castSucc.castSucc)) = 1 := by
        refine Finset.prod_eq_one fun a _ => ?_
        have h1 : a.castSucc.castSucc ≠ (Fin.last (r + 1)).castSucc := fun h =>
          Fin.castSucc_ne_last a (Fin.castSucc_inj.1 h)
        have h2 : a.castSucc.castSucc ≠ Fin.last (r + 2) := Fin.castSucc_ne_last a.castSucc
        simp [h1, h2, Question.always]
      have hne_last : (Fin.last (r + 2) : Fin (r + 3)) ≠ (Fin.last (r + 1)).castSucc :=
        (Fin.castSucc_ne_last (Fin.last (r + 1))).symm
      rw [hprod1, one_mul]
      simp [hne_last]
    have h1 := hunc q r'
    rw [hsucc_last, hpj q r', hpj q (Question.always _), hpj (Question.always _) r'] at h1
    exact h1

private theorem readByNTwoLevel_pairInteracts_lift {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) (hExt : Θ.PairExtendsMotion) (r : ℕ)
    (j : Fin (r + 1))
    (hprev : (Θ.readByNTwoLevel (r + 2)).PairInteracts j.castSucc j.succ) :
    (Θ.readByNTwoLevel (r + 3)).PairInteracts j.castSucc.castSucc j.castSucc.succ := by
  obtain ⟨Φ', t, ωs', honly', hcorr'⟩ := hprev
  obtain ⟨Φ, hΦ⟩ := hExt.1 (2 ^ (r + 2)) 2 Φ'
  let ω_last : (Θ.system 2).states :=
    ⟨(Θ.system 2).nonempty.choose, (Θ.system 2).nonempty.choose_spec⟩
  let ωs : Fin (r + 3) → (Θ.system 2).states := Fin.snoc ωs' ω_last
  have hsucc_eq : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
  have heval : ∀ (s : ℝ) (νs : Fin (r + 3) → (Θ.system 2).states)
      (qs : Fin (r + 3) → Question (Θ.system 2)),
      ((Θ.readByNTwoLevel (r + 3)).joint qs).yes
          (Φ.flow s ((Θ.readByNTwoLevel (r + 3)).prod νs)) =
        ((Θ.readByNTwoLevel (r + 2)).joint (fun a => qs a.castSucc)).yes
          (Φ'.flow s ((Θ.readByNTwoLevel (r + 2)).prod (fun a => νs a.castSucc))) *
        (qs (Fin.last (r + 2))).yes (νs (Fin.last (r + 2))) := by
    intro s νs qs
    change ((Θ.pair (2 ^ (r + 2)) 2).both
      ((Θ.readByNTwoLevel (r + 2)).joint (fun a => qs a.castSucc))
      (qs (Fin.last (r + 2)))).yes
      (Φ.flow s ((Θ.pair (2 ^ (r + 2)) 2).prod
        ((Θ.readByNTwoLevel (r + 2)).prod (fun a => νs a.castSucc))
        (νs (Fin.last (r + 2))))) = _
    rw [hΦ, (Θ.pair (2 ^ (r + 2)) 2).both_prod]
    rfl
  refine ⟨Φ, t, ωs, ?_, ?_⟩
  · intro s νs qs
    rw [hsucc_eq, heval s νs qs, honly' s (fun a => νs a.castSucc) (fun a => qs a.castSucc)]
    have hmask := heval s νs (fun a : Fin (r + 3) =>
      if a = j.castSucc.castSucc ∨ a = j.succ.castSucc then qs a
      else Question.always (Θ.system 2))
    have hlast_ne1 : (Fin.last (r + 2) : Fin (r + 3)) ≠ j.castSucc.castSucc :=
      (Fin.castSucc_ne_last j.castSucc).symm
    have hlast_ne2 : (Fin.last (r + 2) : Fin (r + 3)) ≠ j.succ.castSucc :=
      (Fin.castSucc_ne_last j.succ).symm
    have hmask_init : (fun a : Fin (r + 2) =>
        if a.castSucc = j.castSucc.castSucc ∨ a.castSucc = j.succ.castSucc then qs a.castSucc
        else Question.always (Θ.system 2)) =
        fun a : Fin (r + 2) =>
          if a = j.castSucc ∨ a = j.succ then qs a.castSucc
          else Question.always (Θ.system 2) := funext fun a => by
      simp only [Fin.castSucc_inj]
    have hmask_last : (if (Fin.last (r + 2) : Fin (r + 3)) = j.castSucc.castSucc ∨
        (Fin.last (r + 2) : Fin (r + 3)) = j.succ.castSucc then qs (Fin.last (r + 2))
        else Question.always (Θ.system 2)).yes (νs (Fin.last (r + 2))) = 1 := by
      rw [ite_eq_right (not_or.2 ⟨hlast_ne1, hlast_ne2⟩)]
      rfl
    rw [hmask_init, hmask_last, mul_one] at hmask
    rw [hmask, mul_assoc]
    congr 1
    have hfilt_eq : Finset.univ.filter
        (fun a : Fin (r + 3) => a ≠ j.castSucc.castSucc ∧ a ≠ j.succ.castSucc) =
        insert (Fin.last (r + 2))
          ((Finset.univ.filter (fun a : Fin (r + 2) => a ≠ j.castSucc ∧ a ≠ j.succ)).image
            Fin.castSucc) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · refine Fin.lastCases (fun _ => Or.inl rfl) (fun b hb => Or.inr ⟨b, ?_, rfl⟩) a
        exact ⟨fun h => hb.1 (congrArg Fin.castSucc h),
          fun h => hb.2 (congrArg Fin.castSucc h)⟩
      · rintro (rfl | ⟨b, hb, rfl⟩)
        · exact ⟨hlast_ne1, hlast_ne2⟩
        · exact ⟨fun h => hb.1 (Fin.castSucc_inj.1 h),
            fun h => hb.2 (Fin.castSucc_inj.1 h)⟩
    have hnotmem : Fin.last (r + 2) ∉
        (Finset.univ.filter (fun a : Fin (r + 2) => a ≠ j.castSucc ∧ a ≠ j.succ)).image
          Fin.castSucc := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro b _ h
      exact Fin.castSucc_ne_last b h
    rw [hfilt_eq, Finset.prod_insert hnotmem,
      Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.1 h), mul_comm]
  · intro hunc
    apply hcorr'
    intro q q'
    have hinit_ωs : (fun a : Fin (r + 2) => ωs a.castSucc) = ωs' :=
      funext fun a => by simp only [ωs, Fin.snoc_castSucc]
    have hpj : ∀ (q₁ q₂ : Question (Θ.system 2)),
        ((Θ.readByNTwoLevel (r + 3)).pairJoint j.castSucc.castSucc j.succ.castSucc q₁ q₂).yes
          (Φ.flow t ((Θ.readByNTwoLevel (r + 3)).prod ωs)) =
        ((Θ.readByNTwoLevel (r + 2)).pairJoint j.castSucc j.succ q₁ q₂).yes
          (Φ'.flow t ((Θ.readByNTwoLevel (r + 2)).prod ωs')) := by
      intro q₁ q₂
      rw [ReadByNParts.pairJoint, heval t ωs, hinit_ωs]
      have hlast_ne1 : (Fin.last (r + 2) : Fin (r + 3)) ≠ j.castSucc.castSucc :=
        (Fin.castSucc_ne_last j.castSucc).symm
      have hlast_ne2 : (Fin.last (r + 2) : Fin (r + 3)) ≠ j.succ.castSucc :=
        (Fin.castSucc_ne_last j.succ).symm
      have hinit_q : (fun a : Fin (r + 2) =>
          if a.castSucc = j.castSucc.castSucc then q₁
          else if a.castSucc = j.succ.castSucc then q₂
          else Question.always (Θ.system 2)) =
          fun a : Fin (r + 2) =>
            if a = j.castSucc then q₁
            else if a = j.succ then q₂
            else Question.always (Θ.system 2) := funext fun a => by
        simp only [Fin.castSucc_inj]
      have hlast_q : (if (Fin.last (r + 2) : Fin (r + 3)) = j.castSucc.castSucc then q₁
          else if (Fin.last (r + 2) : Fin (r + 3)) = j.succ.castSucc then q₂
          else Question.always (Θ.system 2)).yes (ωs (Fin.last (r + 2))) = 1 := by
        rw [ite_eq_right hlast_ne1, ite_eq_right hlast_ne2]
        rfl
      rw [hinit_q, hlast_q, mul_one]
      rfl
    have h1 := hunc q q'
    rw [hsucc_eq, hpj q q', hpj q (Question.always _), hpj (Question.always _) q'] at h1
    exact h1

private theorem readByNTwoLevel_pairInteracts_adj {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) :
    ∀ (m : ℕ) (k : Fin m), (Θ.readByNTwoLevel (m + 1)).PairInteracts k.castSucc k.succ
  | 0, k => k.elim0
  | 1, k => by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    obtain ⟨Φ₀, t, ω₀, ω₁, hnc⟩ := hInt
    refine ⟨Φ₀, t, ![ω₀, ω₁], ?_, ?_⟩
    · intro s νs qs
      have hmask : (fun a : Fin 2 =>
          if a = (0 : Fin 1).castSucc ∨ a = (0 : Fin 1).succ then qs a
          else Question.always (Θ.system 2)) = qs := by
        funext a
        fin_cases a <;> simp
      have hfilt : Finset.univ.filter
          (fun a : Fin 2 => a ≠ (0 : Fin 1).castSucc ∧ a ≠ (0 : Fin 1).succ) = ∅ := by
        ext a
        fin_cases a <;> simp
      rw [hmask, hfilt, Finset.prod_empty, mul_one]
    · intro hunc
      apply hnc
      intro q r
      have hpj : ∀ (q' r' : Question (Θ.system 2)),
          ((Θ.readByNTwoLevel 2).pairJoint (0 : Fin 1).castSucc (0 : Fin 1).succ q' r').yes
            (Φ₀.flow t ((Θ.readByNTwoLevel 2).prod ![ω₀, ω₁])) =
          ((Θ.pair 2 2).both q' r').yes (Φ₀.flow t ((Θ.pair 2 2).prod ω₀ ω₁)) := fun q' r' => rfl
      have h1 := hunc q r
      rwa [hpj q r, hpj q (Question.always _), hpj (Question.always _) r] at h1
  | r + 2, k =>
    Fin.lastCases
      (readByNTwoLevel_pairInteracts_last Θ hInt hAssoc hExt r)
      (fun j => readByNTwoLevel_pairInteracts_lift Θ hExt r j
        (readByNTwoLevel_pairInteracts_adj Θ hInt hAssoc hExt (r + 1) j))
      k

theorem LevelTheory.turnsFirst_of_turns_and_extends {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V)
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hExt : Θ.PairExtendsMotion) : (Θ.pair 2 2).TurnsFirst := by
  intro ω ω' hω hω'
  obtain ⟨φ, t, ht⟩ := hTurns ω ω' hω hω'
  obtain ⟨Φ, hΦ⟩ := hExt.1 2 2 φ
  exact ⟨φ, Φ, t, ht, hΦ⟩

theorem LevelTheory.turnsSecond_of_turns_and_extends {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V)
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hExt : Θ.PairExtendsMotion) : (Θ.pair 2 2).TurnsSecond := by
  intro ω ω' hω hω'
  obtain ⟨φ, t, ht⟩ := hTurns ω ω' hω hω'
  obtain ⟨Φ, hΦ⟩ := hExt.2 2 2 φ
  exact ⟨φ, Φ, t, ht, hΦ⟩

theorem LevelTheory.readByNQubits_turnsPart {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hExt : Θ.PairExtendsMotion) (n : ℕ) (i : Fin n) :
    (Θ.readByNQubits e2 n).TurnsPart i := by
  refine ReadByNParts.turnsPart_parts ?_ (fun _ => e2)
  intro ω ω' hω hω'
  obtain ⟨φ, t, ht⟩ := hTurns ω ω' hω hω'
  obtain ⟨Φ, hΦ⟩ := readByNTwoLevel_movesPart Θ hExt n i φ
  exact ⟨φ, Φ, t, ht, hΦ⟩

theorem LevelTheory.readByNQubits_interactionGraphConnected {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ) :
    InteractionGraphConnected (Θ.readByNQubits e2 n) := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ m =>
    exact interactionGraphConnected_of_path (Θ.readByNQubits e2 (m + 1)) fun k =>
      ReadByNParts.pairInteracts_parts
        (readByNTwoLevel_pairInteracts_adj Θ hInt hAssoc hExt m k) (fun _ => e2)

private theorem mem_span_diff_exists_scale {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : StateSpace V) (o : S.states) {w : V}
    (hw : w ∈ Submodule.span ℝ { v : V | ∃ ω : S.states, v = (ω : V) - o }) :
    ∃ (r : ℝ) (ρ ρ' : S.states), 0 ≤ r ∧ w = r • ((ρ : V) - (ρ' : V)) := by
  refine Submodule.span_induction
    (p := fun v _ => ∃ (r : ℝ) (ρ ρ' : S.states), 0 ≤ r ∧ v = r • ((ρ : V) - (ρ' : V)))
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨ω, rfl⟩
    exact ⟨1, ω, o, zero_le_one, (one_smul ℝ _).symm⟩
  · exact ⟨0, o, o, le_rfl, (zero_smul ℝ _).symm⟩
  · rintro x y _ _ ⟨r₁, ρ₁, ρ₁', hr₁, rfl⟩ ⟨r₂, ρ₂, ρ₂', hr₂, rfl⟩
    rcases (add_nonneg hr₁ hr₂).eq_or_lt with h0 | hpos
    · have hr10 : r₁ = 0 := by linarith
      have hr20 : r₂ = 0 := by linarith
      exact ⟨0, o, o, le_rfl, by simp [hr10, hr20]⟩
    · let s := r₁ + r₂
      have hsne : s ≠ 0 := hpos.ne'
      have ha : 0 ≤ r₁ / s := div_nonneg hr₁ hpos.le
      have hb : 0 ≤ r₂ / s := div_nonneg hr₂ hpos.le
      have hab : r₁ / s + r₂ / s = 1 := by
        rw [← add_div]
        exact div_self hsne
      refine ⟨s, S.mix ρ₁ ρ₂ (r₁ / s) (r₂ / s) ha hb hab,
        S.mix ρ₁' ρ₂' (r₁ / s) (r₂ / s) ha hb hab, hpos.le, ?_⟩
      simp only [StateSpace.mix, smul_sub, smul_add, smul_smul,
        mul_div_cancel₀ _ hsne]
      abel
  · rintro c x _ ⟨r, ρ, ρ', hr, rfl⟩
    rcases le_total 0 c with hc | hc
    · exact ⟨c * r, ρ, ρ', mul_nonneg hc hr, smul_smul c r _⟩
    · refine ⟨(-c) * r, ρ', ρ, mul_nonneg (neg_nonneg.2 hc) hr, ?_⟩
      rw [smul_smul, neg_mul, neg_smul, ← smul_neg, neg_sub]

theorem LevelTheory.readByNQubits_isClosed_range_table {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3)) (n : ℕ)
    (hClosed : IsClosed (Θ.system (2 ^ n)).states) :
    IsClosed (Set.range (Θ.readByNQubits e2 n).table) := by
  let S := Θ.system (2 ^ n)
  let R := Θ.readByNQubits e2 n
  have : FiniteDimensional ℝ S.readings := Θ.finite (2 ^ n)
  let o : S.states := ⟨S.nonempty.choose, S.nonempty.choose_spec⟩
  let W : Submodule ℝ (V (2 ^ n)) :=
    Submodule.span ℝ { v : V (2 ^ n) | ∃ ω : S.states, v = (ω : V (2 ^ n)) - o }
  obtain ⟨q, -, hqspan⟩ := S.exists_basis
  choose A hA using fun i : Fin S.count => (q i).exists_affineMap
  let L : W →ₗ[ℝ] (Fin S.count → ℝ) :=
    { toFun := fun w i => (A i).linear w.val
      map_add' := fun w₁ w₂ => funext fun i => (A i).linear.map_add w₁.val w₂.val
      map_smul' := fun c w => funext fun i => (A i).linear.map_smul c w.val }
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨r, ρ, ρ', hr, hreq⟩ := mem_span_diff_exists_scale S o w.property
    rcases hr.eq_or_lt with rfl | hrpos
    · exact Subtype.ext (by simpa using hreq)
    · have hqeq : ∀ i : Fin S.count, (q i).yes ρ = (q i).yes ρ' := fun i => by
        have hli : (A i).linear w.val = 0 := congrFun hw i
        rw [hreq, map_smul, smul_eq_mul] at hli
        have hdiff : (A i).linear ((ρ : V (2 ^ n)) - (ρ' : V (2 ^ n))) = 0 :=
          (mul_eq_zero.1 hli).resolve_left hrpos.ne'
        have hsub : A i (ρ : V (2 ^ n)) - A i (ρ' : V (2 ^ n)) = 0 := by
          have hv := AffineMap.linear_apply_vsub (A i) (ρ : V (2 ^ n)) (ρ' : V (2 ^ n))
          simpa [vsub_eq_sub] using hv.symm.trans hdiff
        rw [hA i ρ, hA i ρ']
        linarith
      have halleq : ∀ p : Question S, p.yes ρ = p.yes ρ' := fun p => by
        have hp : p.yes ∈ Submodule.span ℝ (Set.range fun i => (q i).yes) := by
          rw [hqspan]
          exact Submodule.subset_span ⟨p, rfl⟩
        refine Submodule.span_induction (p := fun f _ => f ρ = f ρ') ?_ rfl
          (fun _ _ _ _ hx hy => by simp [hx, hy])
          (fun _ _ _ hx => by simp [hx]) hp
        rintro _ ⟨i, rfl⟩
        exact hqeq i
      have hρeq : ρ = ρ' := levelTheory_questions_separate Θ (2 ^ n) halleq
      exact Subtype.ext (by simp [hreq, hρeq])
  have : FiniteDimensional ℝ W := FiniteDimensional.of_injective L hLinj
  let eL : W ≃ₗ[ℝ] LinearMap.range L := LinearEquiv.ofInjective L hLinj
  let L_inv : LinearMap.range L →L[ℝ] W := eL.symm.toLinearMap.toContinuousLinearMap
  let K : Set W := { w : W | (o : V (2 ^ n)) + w.val ∈ S.states }
  have hK_closed : IsClosed K :=
    hClosed.preimage (continuous_const.add continuous_subtypeVal)
  have hK_bdd : Bornology.IsBounded K := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨‖L_inv‖, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    let ω : S.states := ⟨(o : V (2 ^ n)) + w.val, hw⟩
    have hLw_le : ‖(⟨L w, ⟨w, rfl⟩⟩ : LinearMap.range L)‖ ≤ 1 := by
      change ‖L w‖ ≤ 1
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hdiff : (L w) i = (q i).yes ω - (q i).yes o := by
        rw [hA i ω, hA i o]
        have hv := AffineMap.linear_apply_vsub (A i) (ω : V (2 ^ n)) (o : V (2 ^ n))
        simp only [vsub_eq_sub] at hv
        rw [← hv]
        change (A i).linear w.val = (A i).linear (((o : V (2 ^ n)) + w.val) - (o : V (2 ^ n)))
        rw [add_sub_cancel_left]
      rw [hdiff, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(q i).nonneg ω, (q i).le_one o],
        by linarith [(q i).le_one ω, (q i).nonneg o]⟩
    have hinv_eq : L_inv ⟨L w, ⟨w, rfl⟩⟩ = w := eL.symm_apply_apply w
    calc ‖w‖ = ‖L_inv ⟨L w, ⟨w, rfl⟩⟩‖ := by rw [hinv_eq]
      _ ≤ ‖L_inv‖ * ‖(⟨L w, ⟨w, rfl⟩⟩ : LinearMap.range L)‖ := L_inv.le_opNorm _
      _ ≤ ‖L_inv‖ * 1 := mul_le_mul_of_nonneg_left hLw_le (norm_nonneg _)
      _ = ‖L_inv‖ := mul_one _
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  choose B hB using fun (α : Fin n → Option (Fin 3)) (b : Fin n → Bool) =>
    (R.joint (fun i => choiceQ (α i) (b i))).exists_affineMap
  let f : W → NTable n := fun w α =>
    ∑ b : Fin n → Bool, (∏ i : Fin n, choiceCoeff (α i) (b i)) *
      (B α b ((o : V (2 ^ n)) + w.val))
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine continuous_pi fun α => continuous_finsetSum Finset.univ fun b _ =>
      continuous_const.mul ?_
    have haff : ∀ w : W, B α b ((o : V (2 ^ n)) + w.val) =
        B α b (o : V (2 ^ n)) + ((B α b).linear.comp W.subtype) w := fun w => by
      have h1 := AffineMap.linear_apply_vsub (B α b) ((o : V (2 ^ n)) + w.val) (o : V (2 ^ n))
      simp only [vsub_eq_sub, add_sub_cancel_left] at h1
      change B α b ((o : V (2 ^ n)) + w.val) = B α b (o : V (2 ^ n)) + (B α b).linear w.val
      linarith
    exact (continuous_const.add
      ((B α b).linear.comp W.subtype).continuous_of_finiteDimensional).congr fun w =>
        (haff w).symm
  have himg : f '' K = Set.range R.table := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨(o : V (2 ^ n)) + w.val, hw⟩, funext fun α => ?_⟩
      simp only [ReadByNParts.table, f]
      exact Finset.sum_congr rfl fun b _ => by rw [hB α b ⟨(o : V (2 ^ n)) + w.val, hw⟩]
    · rintro ⟨ρ, rfl⟩
      let w : W := ⟨(ρ : V (2 ^ n)) - o, Submodule.subset_span ⟨ρ, rfl⟩⟩
      have hw : w ∈ K := by
        change (o : V (2 ^ n)) + ((ρ : V (2 ^ n)) - o) ∈ S.states
        rw [add_sub_cancel]
        exact ρ.property
      refine ⟨w, hw, funext fun α => ?_⟩
      simp only [ReadByNParts.table, f, w]
      exact Finset.sum_congr rfl fun b _ => by
        rw [add_sub_cancel, ← hB α b ρ]
  rw [← himg]
  exact (hK_compact.image hf_cont).isClosed

end RecursiveFactorization

section MainTheorems

private def sameStatesTrans {V W U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    {S : StateSpace V} {T : StateSpace W} {P : StateSpace U}
    (e₁ : SameStates S T) (e₂ : SameStates T P) : SameStates S P where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mix ω ω' a b ha hb hab := by
    change e₂.toEquiv (e₁.toEquiv (S.mix ω ω' a b ha hb hab)) =
      P.mix (e₂.toEquiv (e₁.toEquiv ω)) (e₂.toEquiv (e₁.toEquiv ω')) a b ha hb hab
    have h1 := e₁.map_mix ω ω' a b ha hb hab
    simp only [Equiv.toFun_as_coe] at h1
    rw [h1]
    exact e₂.map_mix (e₁.toEquiv ω) (e₁.toEquiv ω') a b ha hb hab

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
                (x i) (y i)) :=
  many_qubits_mState_equiv_of_connected_isClosed
    (Θ.readByNQubits e2 n)
    (Θ.readByNQubits_turnsPart e2 hTurns hExt n)
    (Θ.readByNQubits_interactionGraphConnected e2 hInt hAssoc hExt n)
    hcl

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
                (x i) (y i)) :=
  levelTheory_pow_two_mState_equiv_fin_fun_of_isClosed Θ e2 hTurns hInt hAssoc hExt n
    (Θ.readByNQubits_isClosed_range_table e2 n hClosed)

theorem levelTheory_pow_two_sameStates_quantum_of_isClosed {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ)
    (hcl : IsClosed (Set.range (Θ.readByNQubits e2 n).table)) :
    Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n)))) := by
  obtain ⟨-, ⟨e1⟩⟩ := range_ntable_and_sameStates_of_connected_isClosed
    (Θ.readByNQubits e2 n)
    (Θ.readByNQubits_turnsPart e2 hTurns hExt n)
    (Θ.readByNQubits_interactionGraphConnected e2 hInt hAssoc hExt n)
    hcl
  let eIdx : (Fin n → Fin 2) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨sameStatesTrans e1 (quantumReindex eIdx)⟩

theorem levelTheory_pow_two_sameStates_quantum {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (e2 : SameStates (Θ.system 2) (ball 3))
    (hTurns : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω')
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc) (hExt : Θ.PairExtendsMotion) (n : ℕ)
    (hClosed : IsClosed (Θ.system (2 ^ n)).states) :
    Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n)))) :=
  levelTheory_pow_two_sameStates_quantum_of_isClosed Θ e2 hTurns hInt hAssoc hExt n
    (Θ.readByNQubits_isClosed_range_table e2 n hClosed)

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
  obtain ⟨e⟩ :=
    levelTheory_pow_two_sameStates_quantum_of_isClosed Θ e2 hTurns hInt hAssoc hExt n hcl
  let φ : (Θ.system (2 ^ n)).states ≃ MState (Fin (2 ^ n)) :=
    e.toEquiv.trans (mStateEquivQuantumStatesOf (Fin (2 ^ n))).symm
  have heff_iff : ∀ E : HermitianMat (Fin (2 ^ n)) ℂ, (0 ≤ E ∧ E ≤ 1) ↔ IsEffect E.mat :=
    fun E => by
      rw [HermitianMat.zero_le_iff, HermitianMat.le_iff, HermitianMat.mat_one]
      rfl
  let ψ : Question (Θ.system (2 ^ n)) ≃ QuantumEffect (Fin (2 ^ n)) :=
    { toFun := fun q =>
        let qQ : Question (quantum (Fin (2 ^ n))) := e.symm.pull q
        ⟨⟨qQ.effect, qQ.effect_isEffect.1.1⟩,
          (heff_iff ⟨qQ.effect, qQ.effect_isEffect.1.1⟩).2 qQ.effect_isEffect⟩
      invFun := fun E =>
        e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property))
      left_inv := fun q => by
        ext ρ
        change (effectQuestion (e.symm.pull q).effect
          (e.symm.pull q).effect_isEffect).yes (e.toEquiv ρ) = q.yes ρ
        have hspec := (question_exists_effect (e.symm.pull q)).choose_spec.choose_spec
        have h1 := congrFun (congrArg Question.yes hspec) (e.toEquiv ρ)
        exact h1.trans (congrArg q.yes (e.toEquiv.symm_apply_apply ρ))
      right_inv := fun E => by
        apply Subtype.ext
        apply HermitianMat.ext
        have hpull : e.symm.pull
            (e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property))) =
            effectQuestion E.val.mat ((heff_iff E.val).1 E.property) := by
          ext ρ
          exact congrArg (effectQuestion E.val.mat _).yes (e.toEquiv.apply_symm_apply ρ)
        change (e.symm.pull
          (e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property)))).effect = E.val.mat
        rw [hpull]
        exact effect_effectQuestion ((heff_iff E.val).1 E.property) }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro ρ σ a b ha hb hab
    apply (mStateEquivQuantumStatesOf (Fin (2 ^ n))).injective
    rw [mStateEquivQuantumStatesOf_mix]
    simp only [φ, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact e.map_mix ρ σ a b ha hb hab
  · intro q ρ
    have h1 := (e.symm.pull q).yes_eq_trace (e.toEquiv ρ)
    have h2 : (e.symm.pull q).yes (e.toEquiv ρ) = q.yes ρ :=
      congrArg q.yes (e.toEquiv.symm_apply_apply ρ)
    rw [h2] at h1
    have hφm : (φ ρ).m = (e.toEquiv ρ).val :=
      congrArg Subtype.val
        ((mStateEquivQuantumStatesOf (Fin (2 ^ n))).apply_symm_apply (e.toEquiv ρ))
    rw [h1]
    change ((ψ q).val.mat * (e.toEquiv ρ).val).trace.re = ((φ ρ).m * (ψ q).val.mat).trace.re
    rw [hφm, Matrix.trace_mul_comm]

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
        q.yes ρ = (φ ρ).exp_val (ψ q).val) :=
  levelTheory_pow_two_mState_equiv_of_isClosed Θ e2 hTurns hInt hAssoc hExt n
    (Θ.readByNQubits_isClosed_range_table e2 n hClosed)

end MainTheorems

section QuantumWitnesses

open scoped Matrix.Norms.Elementwise

noncomputable def hermitianUnitaryFlow {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) (t : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) *
    Matrix.diagonal (fun j => Complex.exp (((t * hH.eigenvalues j : ℝ) : ℂ) * Complex.I)) *
    (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ

private theorem quantumTheory_pair_both_effect {M N : ℕ} [NeZero M] [NeZero N]
    (q : Question (quantum (Fin M))) (r : Question (quantum (Fin N))) :
    (((quantumTheory.pair M N).both q r : Question (quantum (Fin (M * N))))).effect =
      (q.effect ⊗ₖ r.effect).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  let E : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
    (q.effect ⊗ₖ r.effect).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hE : IsEffect E := by
    have hK := isEffect_kronecker q.effect_isEffect r.effect_isEffect
    refine ⟨hK.1.submatrix _, ?_⟩
    have hsub : (1 : Matrix (Fin (M * N)) (Fin (M * N)) ℂ) - E =
        (1 - q.effect ⊗ₖ r.effect).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
      ext i j
      have hiff : i = j ↔ finProdFinEquiv.symm i = finProdFinEquiv.symm j :=
        finProdFinEquiv.symm.injective.eq_iff.symm
      simp only [E, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, hiff]
    rw [hsub]
    exact hK.2.submatrix _
  have hqeq : ((quantumTheory.pair M N).both q r : Question (quantum (Fin (M * N)))) =
      effectQuestion E hE := by
    ext ρ
    change ((q.effect ⊗ₖ r.effect) *
        (ρ.val.submatrix finProdFinEquiv finProdFinEquiv)).trace.re =
      (E * ρ.val).trace.re
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p' => ?_
    dsimp only [E]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [hqeq, effect_effectQuestion hE]

theorem quantumTheory_pairAssoc : quantumTheory.PairAssoc := by
  intro A B C _ _ _
  refine ⟨quantumReindex (finCongr (Nat.mul_assoc A B C)), fun qA qB qC ρ => ?_⟩
  let f3 : (Fin A × Fin B) × Fin C ≃ Fin ((A * B) * C) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin C))).trans finProdFinEquiv
  let g3 : Fin A × (Fin B × Fin C) ≃ Fin (A * (B * C)) :=
    (Equiv.prodCongr (Equiv.refl (Fin A)) finProdFinEquiv).trans finProdFinEquiv
  have hidx : ∀ (a : Fin A) (b : Fin B) (c : Fin C),
      finCongr (Nat.mul_assoc A B C) (f3 ((a, b), c)) = g3 (a, (b, c)) := fun a b c => by
    apply Fin.ext
    change (c.val + C * (b.val + B * a.val)) = (c.val + C * b.val) + (B * C) * a.val
    ring
  let qA' : Question (quantum (Fin A)) := qA
  let qB' : Question (quantum (Fin B)) := qB
  let qC' : Question (quantum (Fin C)) := qC
  let ρ' : (quantum (Fin ((A * B) * C))).states := ρ
  let qBC : Question (quantum (Fin (B * C))) := (quantumTheory.pair B C).both qB' qC'
  let qAB : Question (quantum (Fin (A * B))) := (quantumTheory.pair A B).both qA' qB'
  let qL : Question (quantum (Fin (A * (B * C)))) := (quantumTheory.pair A (B * C)).both qA' qBC
  let qR : Question (quantum (Fin ((A * B) * C))) := (quantumTheory.pair (A * B) C).both qAB qC'
  change qL.yes ((quantumReindex (finCongr (Nat.mul_assoc A B C))).toEquiv ρ') = qR.yes ρ'
  rw [qL.yes_eq_trace, qR.yes_eq_trace]
  have hqL : qL.effect =
      (qA'.effect ⊗ₖ qBC.effect).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
    quantumTheory_pair_both_effect qA' qBC
  have hqBC : qBC.effect =
      (qB'.effect ⊗ₖ qC'.effect).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
    quantumTheory_pair_both_effect qB' qC'
  have hqR : qR.effect =
      (qAB.effect ⊗ₖ qC'.effect).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
    quantumTheory_pair_both_effect qAB qC'
  have hqAB : qAB.effect =
      (qA'.effect ⊗ₖ qB'.effect).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
    quantumTheory_pair_both_effect qA' qB'
  rw [hqL, hqBC, hqR, hqAB]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    quantumReindex, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply]
  have hlhs : ∑ x : Fin (A * (B * C)), ∑ y : Fin (A * (B * C)),
      (qA'.effect (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
        (qB'.effect (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1
            (finProdFinEquiv.symm (finProdFinEquiv.symm y).2).1 *
          qC'.effect (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2
            (finProdFinEquiv.symm (finProdFinEquiv.symm y).2).2)) *
      ρ'.val ((finCongr (Nat.mul_assoc A B C)).symm y)
        ((finCongr (Nat.mul_assoc A B C)).symm x) =
      ∑ p : Fin A × (Fin B × Fin C), ∑ p' : Fin A × (Fin B × Fin C),
        (qA'.effect p.1 p'.1 * (qB'.effect p.2.1 p'.2.1 * qC'.effect p.2.2 p'.2.2)) *
        ρ'.val (f3 ((p'.1, p'.2.1), p'.2.2)) (f3 ((p.1, p.2.1), p.2.2)) := by
    refine (Fintype.sum_equiv g3 _ _ fun p => ?_).symm
    refine Fintype.sum_equiv g3 _ _ fun p' => ?_
    have hg1 : ∀ u : Fin A × (Fin B × Fin C),
        finProdFinEquiv.symm (g3 u) = (u.1, finProdFinEquiv u.2) := fun u =>
      finProdFinEquiv.symm_apply_apply (u.1, finProdFinEquiv u.2)
    have hg2 : ∀ u : Fin A × (Fin B × Fin C),
        (finCongr (Nat.mul_assoc A B C)).symm (g3 u) = f3 ((u.1, u.2.1), u.2.2) := fun u => by
      rw [← hidx u.1 u.2.1 u.2.2, Equiv.symm_apply_apply]
    simp only [hg1, hg2, Equiv.symm_apply_apply]
  have hrhs : ∑ x : Fin ((A * B) * C), ∑ y : Fin ((A * B) * C),
      ((qA'.effect (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1
            (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 *
          qB'.effect (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2
            (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2) *
        qC'.effect (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2) *
      ρ'.val y x =
      ∑ p : (Fin A × Fin B) × Fin C, ∑ p' : (Fin A × Fin B) × Fin C,
        ((qA'.effect p.1.1 p'.1.1 * qB'.effect p.1.2 p'.1.2) * qC'.effect p.2 p'.2) *
        ρ'.val (f3 p') (f3 p) := by
    refine (Fintype.sum_equiv f3 _ _ fun p => ?_).symm
    refine Fintype.sum_equiv f3 _ _ fun p' => ?_
    have hf1 : ∀ u : (Fin A × Fin B) × Fin C,
        finProdFinEquiv.symm (f3 u) = (finProdFinEquiv u.1, u.2) := fun u =>
      finProdFinEquiv.symm_apply_apply (finProdFinEquiv u.1, u.2)
    simp only [hf1, Equiv.symm_apply_apply]
  rw [hlhs, hrhs]
  let assoc : Fin A × (Fin B × Fin C) ≃ (Fin A × Fin B) × Fin C :=
    (Equiv.prodAssoc (Fin A) (Fin B) (Fin C)).symm
  refine Fintype.sum_equiv assoc _ _ fun p => ?_
  refine Fintype.sum_equiv assoc _ _ fun p' => ?_
  simp only [assoc, Equiv.prodAssoc_symm_apply, mul_assoc]

private theorem hermitianUnitaryFlow_zero {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) : hermitianUnitaryFlow H hH 0 = 1 := by
  unfold hermitianUnitaryFlow
  have hd : Matrix.diagonal
      (fun j : Fin M => Complex.exp ((((0 : ℝ) * hH.eigenvalues j : ℝ) : ℂ) * Complex.I)) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hd, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hH.eigenvectorUnitary

private theorem hermitianUnitaryFlow_add {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) (s t : ℝ) :
    hermitianUnitaryFlow H hH (s + t) =
      hermitianUnitaryFlow H hH s * hermitianUnitaryFlow H hH t := by
  unfold hermitianUnitaryFlow
  set V : Matrix (Fin M) (Fin M) ℂ := (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  set Ds : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun j : Fin M => Complex.exp (((s * hH.eigenvalues j : ℝ) : ℂ) * Complex.I))
  set Dt : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun j : Fin M => Complex.exp (((t * hH.eigenvalues j : ℝ) : ℂ) * Complex.I))
  have hVV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hD : Matrix.diagonal
      (fun j : Fin M => Complex.exp ((((s + t) * hH.eigenvalues j : ℝ) : ℂ) * Complex.I)) =
      Ds * Dt := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hD]
  calc V * (Ds * Dt) * Vᴴ
      = V * Ds * (1 * Dt) * Vᴴ := by simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = V * Ds * ((Vᴴ * V) * Dt) * Vᴴ := by rw [hVV]
    _ = V * Ds * Vᴴ * (V * Dt * Vᴴ) := by simp only [Matrix.mul_assoc]

private theorem hermitianUnitaryFlow_conjTranspose {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    (hermitianUnitaryFlow H hH t)ᴴ = hermitianUnitaryFlow H hH (-t) := by
  unfold hermitianUnitaryFlow
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]

private theorem hermitianUnitaryFlow_conjTranspose_mul {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    (hermitianUnitaryFlow H hH t)ᴴ * hermitianUnitaryFlow H hH t = 1 := by
  rw [hermitianUnitaryFlow_conjTranspose, ← hermitianUnitaryFlow_add, neg_add_cancel,
    hermitianUnitaryFlow_zero]

private theorem hermitianUnitaryFlow_mul_conjTranspose {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    hermitianUnitaryFlow H hH t * (hermitianUnitaryFlow H hH t)ᴴ = 1 := by
  rw [hermitianUnitaryFlow_conjTranspose, ← hermitianUnitaryFlow_add, add_neg_cancel,
    hermitianUnitaryFlow_zero]

private theorem continuous_hermitianUnitaryFlow {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) : Continuous (hermitianUnitaryFlow H hH) := by
  unfold hermitianUnitaryFlow
  refine (continuous_const.matrix_mul ?_).matrix_mul continuous_const
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

section UnitaryFlowProof

private theorem hasDerivAt_hermitianUnitaryFlow_entry {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (hH : H.IsHermitian) (t : ℝ) (i j : Fin M) :
    HasDerivAt (fun s : ℝ => hermitianUnitaryFlow H hH s i j)
      ((Complex.I • (H * hermitianUnitaryFlow H hH t)) i j) t := by
  set V : Matrix (Fin M) (Fin M) ℂ := (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  have hVV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ := by
    have h := hH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  have hU : ∀ s : ℝ, hermitianUnitaryFlow H hH s i j =
      ∑ k : Fin M, (V i k * Vᴴ k j) *
        Complex.exp (((s * hH.eigenvalues k : ℝ) : ℂ) * Complex.I) := fun s => by
    simp only [hermitianUnitaryFlow, Matrix.mul_apply, Matrix.diagonal_apply]
    have hinner : ∀ x : Fin M,
        (∑ y : Fin M, V i y * (if y = x then
          Complex.exp (((s * hH.eigenvalues y : ℝ) : ℂ) * Complex.I) else 0)) * Vᴴ x j =
        (V i x * Vᴴ x j) *
          Complex.exp (((s * hH.eigenvalues x : ℝ) : ℂ) * Complex.I) := fun x => by
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hyx; simp [hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    exact Finset.sum_congr rfl fun x _ => hinner x
  have hderiv_val : (Complex.I • (H * hermitianUnitaryFlow H hH t)) i j =
      ∑ k : Fin M, (V i k * Vᴴ k j) *
        (Complex.exp (((t * hH.eigenvalues k : ℝ) : ℂ) * Complex.I) *
          (((hH.eigenvalues k : ℝ) : ℂ) * Complex.I)) := by
    set D1 : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    set D2 : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.diagonal (fun k : Fin M =>
        Complex.exp (((t * hH.eigenvalues k : ℝ) : ℂ) * Complex.I))
    set D3 : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.diagonal (fun k : Fin M => ((hH.eigenvalues k : ℝ) : ℂ) *
        Complex.exp (((t * hH.eigenvalues k : ℝ) : ℂ) * Complex.I))
    have hmul : H * hermitianUnitaryFlow H hH t = V * D3 * Vᴴ := by
      nth_rw 1 [hspec]
      unfold hermitianUnitaryFlow
      calc V * D1 * Vᴴ * (V * D2 * Vᴴ)
          = V * (D1 * (Vᴴ * V) * D2) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (D1 * D2) * Vᴴ := by rw [hVV, Matrix.mul_one]
        _ = V * D3 * Vᴴ := by rw [Matrix.diagonal_mul_diagonal]; rfl
    rw [hmul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [D3, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro y _ hyk; simp [hyk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hU]
  rw [hderiv_val]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hlin : HasDerivAt (fun s : ℝ => (((s * hH.eigenvalues k : ℝ) : ℂ) * Complex.I))
      (((hH.eigenvalues k : ℝ) : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ => s * hH.eigenvalues k) (hH.eigenvalues k) t := by
      simpa using (hasDerivAt_id t).mul_const (hH.eigenvalues k)
    have h2 : HasDerivAt (fun s : ℝ => ((s * hH.eigenvalues k : ℝ) : ℂ))
        ((hH.eigenvalues k : ℝ) : ℂ) t := h1.ofReal_comp
    exact h2.mul_const Complex.I
  have hexp : HasDerivAt
      (fun s : ℝ => Complex.exp (((s * hH.eigenvalues k : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((t * hH.eigenvalues k : ℝ) : ℂ) * Complex.I) *
        (((hH.eigenvalues k : ℝ) : ℂ) * Complex.I)) t :=
    (Complex.hasDerivAt_exp _).comp t hlin
  exact hexp.const_mul (V i k * Vᴴ k j)

private theorem span_quantum_states_eq_top {M : ℕ} [NeZero M] :
    Submodule.span ℝ (Set.range fun ρ : (quantum (Fin M)).states =>
      (⟨ρ.val, ρ.property.1.1⟩ : selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ))) = ⊤ := by
  refine eq_top_iff.2 fun A _ => ?_
  have hA : (A : Matrix (Fin M) (Fin M) ℂ).IsHermitian := A.property
  set u : Matrix (Fin M) (Fin M) ℂ := (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hmem : ∀ i : Fin M,
      (u * Matrix.diagonal (Pi.single i (1 : ℂ)) * uᴴ) ∈ (quantum (Fin M)).states := fun i => by
    refine ⟨(isEffect_diagonal_single i).1.mul_mul_conjTranspose_same u, ?_⟩
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  have hsum : A = ∑ i : Fin M, hA.eigenvalues i •
      (⟨u * Matrix.diagonal (Pi.single i (1 : ℂ)) * uᴴ, (hmem i).1.1⟩ :
        selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul]
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hd : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        ∑ i : Fin M, hA.eigenvalues i • Matrix.diagonal (Pi.single i (1 : ℂ)) := by
      ext j k
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
      by_cases hjk : j = k
      · subst hjk; simp [Pi.single_apply]
      · simp [hjk]
    refine h.trans ?_
    rw [hd, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hmem i⟩, rfl⟩)

private theorem traceForm_injective_fin (M : ℕ) :
    Function.Injective (traceForm (Fin M)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  have h1 : ((A : Matrix (Fin M) (Fin M) ℂ) * (A : Matrix (Fin M) (Fin M) ℂ)).trace.re = 0 :=
    LinearMap.congr_fun hA A
  have h2 : (A : Matrix (Fin M) (Fin M) ℂ)ᴴ = A := A.property
  have h3 : ((A : Matrix (Fin M) (Fin M) ℂ)ᴴ * (A : Matrix (Fin M) (Fin M) ℂ)).trace = 0 := by
    have h4 := (Matrix.posSemidef_conjTranspose_mul_self
      (A : Matrix (Fin M) (Fin M) ℂ)).trace_nonneg
    rw [h2] at h4 ⊢
    exact Complex.ext h1 (Complex.nonneg_iff.1 h4).2.symm
  exact Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h3)

private theorem motion_quantum_exists_generator {M : ℕ} [NeZero M]
    (φ : Motion (quantum (Fin M))) :
    let W := selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)
    let E := Fin (Module.finrank ℝ W) → ℝ
    ∃ (eW : W ≃ₗ[ℝ] E) (X : E →L[ℝ] E),
      ∀ (t : ℝ) (ρ : (quantum (Fin M)).states),
        eW ⟨(φ.flow t ρ).val, (φ.flow t ρ).property.1.1⟩ =
          NormedSpace.exp (t • X) (eW ⟨ρ.val, ρ.property.1.1⟩) := by
  dsimp only
  let W := selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)
  let E := Fin (Module.finrank ℝ W) → ℝ
  let c : (quantum (Fin M)).states → W := fun ρ => ⟨ρ.val, ρ.property.1.1⟩
  let eTF : W ≃ₗ[ℝ] Module.Dual ℝ W :=
    LinearEquiv.ofBijective (traceForm (Fin M)) ⟨traceForm_injective_fin M, traceForm_surjective⟩
  let eRead : W ≃ₗ[ℝ] (quantum (Fin M)).readings :=
    (LinearEquiv.ofInjective (hermitianReading (Fin M)) hermitianReading_injective).trans
      (LinearEquiv.ofEq _ _ hermitianReading_range)
  let B := Module.finBasis ℝ W
  let eW : W ≃ₗ[ℝ] E := B.equivFun
  let cE : (quantum (Fin M)).states → E := fun ρ => eW (c ρ)
  have hspanE : Submodule.span ℝ (Set.range cE) = ⊤ := by
    have hr : Set.range cE = (eW.toLinearMap : W → E) '' Set.range c := by
      ext v
      constructor
      · rintro ⟨ρ, rfl⟩; exact ⟨c ρ, ⟨ρ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩; exact ⟨ρ, rfl⟩
    rw [hr, ← Submodule.map_span, span_quantum_states_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 eW.surjective
  have hlinE : ∀ t : ℝ, ∃ T : E →ₗ[ℝ] E, ∀ ρ, cE (φ.flow t ρ) = T (cE ρ) := by
    intro t
    have hpull_mem : ∀ f ∈ (quantum (Fin M)).readings,
        (fun ρ => f (φ.flow t ρ)) ∈ (quantum (Fin M)).readings := by
      intro f hf
      refine Submodule.span_induction
        (p := fun g _ => (fun ρ => g (φ.flow t ρ)) ∈ (quantum (Fin M)).readings) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨q, rfl⟩
        exact Submodule.subset_span ⟨φ.pull t q, rfl⟩
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; exact Submodule.smul_mem _ a hx
    let pullL : (quantum (Fin M)).readings →ₗ[ℝ] (quantum (Fin M)).readings :=
      { toFun := fun f => ⟨fun ρ => f.val (φ.flow t ρ), hpull_mem f.val f.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Ψ : W →ₗ[ℝ] W := eRead.symm.toLinearMap ∘ₗ pullL ∘ₗ eRead.toLinearMap
    have hΨ : ∀ (A : W) (ρ : (quantum (Fin M)).states),
        ((Ψ A : Matrix (Fin M) (Fin M) ℂ) * ρ.val).trace.re =
        ((A : Matrix (Fin M) (Fin M) ℂ) * (φ.flow t ρ).val).trace.re := fun A ρ =>
      congrFun (congrArg Subtype.val (eRead.apply_symm_apply (pullL (eRead A)))) ρ
    let TW : W →ₗ[ℝ] W := eTF.symm.toLinearMap ∘ₗ Ψ.dualMap ∘ₗ eTF.toLinearMap
    have hTW : ∀ ρ, c (φ.flow t ρ) = TW (c ρ) := fun ρ => by
      apply eTF.injective
      ext A
      have h1 : eTF (TW (c ρ)) A = (Ψ.dualMap (eTF (c ρ))) A := by simp [TW]
      rw [h1]
      change ((c (φ.flow t ρ) : Matrix (Fin M) (Fin M) ℂ) *
          (A : Matrix (Fin M) (Fin M) ℂ)).trace.re =
        ((c ρ : Matrix (Fin M) (Fin M) ℂ) * (Ψ A : Matrix (Fin M) (Fin M) ℂ)).trace.re
      rw [Matrix.trace_mul_comm (c (φ.flow t ρ) : Matrix (Fin M) (Fin M) ℂ),
        Matrix.trace_mul_comm (c ρ : Matrix (Fin M) (Fin M) ℂ), hΨ A ρ]
    refine ⟨eW.toLinearMap ∘ₗ TW ∘ₗ eW.symm.toLinearMap, fun ρ => ?_⟩
    simp [cE, hTW ρ]
  have hcontE : ∀ ρ : (quantum (Fin M)).states, Continuous fun t : ℝ => cE (φ.flow t ρ) := by
    intro ρ
    let coord : W →ₗ[ℝ] E :=
      { toFun := fun w i => eTF w (B i)
        map_add' := fun w₁ w₂ => funext fun i => by
          change (eTF (w₁ + w₂)) (B i) = (eTF w₁) (B i) + (eTF w₂) (B i)
          simp
        map_smul' := fun r w => funext fun i => by
          change (eTF (r • w)) (B i) = r * (eTF w) (B i)
          simp }
    have hcoord_inj : Function.Injective coord := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      apply eTF.injective
      apply B.ext
      intro i
      have hi : (eTF w) (B i) = 0 := congrFun hw i
      simpa using hi
    let eC : W ≃ₗ[ℝ] LinearMap.range coord := LinearEquiv.ofInjective coord hcoord_inj
    have hcoord_cont : Continuous fun t : ℝ => coord (c (φ.flow t ρ)) := by
      refine continuous_pi fun i => ?_
      have hmem : (eRead (B i) : (quantum (Fin M)).states → ℝ) ∈ (quantum (Fin M)).readings :=
        (eRead (B i)).property
      have hcont_f : ∀ f ∈ (quantum (Fin M)).readings, Continuous fun t : ℝ => f (φ.flow t ρ) := by
        intro f hf
        refine Submodule.span_induction
          (p := fun g _ => Continuous fun t : ℝ => g (φ.flow t ρ)) ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨q, rfl⟩; exact φ.continuous_yes q ρ
        · exact continuous_const
        · intro _ _ _ _ hx hy; exact hx.add hy
        · intro a _ _ hx; exact continuous_const.mul hx
      have heq : (fun t : ℝ => coord (c (φ.flow t ρ)) i) =
          fun t : ℝ => (eRead (B i) : (quantum (Fin M)).states → ℝ) (φ.flow t ρ) := by
        funext t
        change (((φ.flow t ρ).val) * (B i : Matrix (Fin M) (Fin M) ℂ)).trace.re =
          ((B i : Matrix (Fin M) (Fin M) ℂ) * (φ.flow t ρ).val).trace.re
        rw [Matrix.trace_mul_comm]
      rw [heq]
      exact hcont_f _ hmem
    have hsub_cont : Continuous fun t : ℝ =>
        (⟨coord (c (φ.flow t ρ)), ⟨c (φ.flow t ρ), rfl⟩⟩ : LinearMap.range coord) :=
      hcoord_cont.subtype_mk _
    have hmap_cont := (eW.toLinearMap.comp eC.symm.toLinearMap).continuous_of_finiteDimensional
    exact (hmap_cont.comp hsub_cont).congr fun t =>
      congrArg eW (eC.symm_apply_apply (c (φ.flow t ρ)))
  obtain ⟨X, hX⟩ := exists_generator_of_chart cE hspanE φ.flow φ.flow_zero φ.flow_add hlinE hcontE
  exact ⟨eW, X, hX⟩

private noncomputable def matRe {M : ℕ} (X : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (1 / 2 : ℂ) • (X + Xᴴ)

private noncomputable def matIm {M : ℕ} (X : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (-(1 / 2 : ℂ) * Complex.I) • (X - Xᴴ)

private theorem matRe_isHermitian {M : ℕ} (X : Matrix (Fin M) (Fin M) ℂ) :
    (matRe X).IsHermitian := by
  rw [Matrix.IsHermitian, matRe, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]
  simp

private theorem matIm_isHermitian {M : ℕ} (X : Matrix (Fin M) (Fin M) ℂ) :
    (matIm X).IsHermitian := by
  rw [Matrix.IsHermitian, matIm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul', star_neg,
    Complex.star_def, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring

private noncomputable def complexifySelfAdjoint {M : ℕ}
    (L : selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ) →ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) :
    Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ where
  toFun X :=
    (L ⟨matRe X, matRe_isHermitian X⟩).val +
      Complex.I • (L ⟨matIm X, matIm_isHermitian X⟩).val
  map_add' X Y := by
    have hr : (⟨matRe (X + Y), matRe_isHermitian (X + Y)⟩ :
        selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) =
        ⟨matRe X, matRe_isHermitian X⟩ + ⟨matRe Y, matRe_isHermitian Y⟩ := by
      apply Subtype.ext; ext i j
      simp [matRe, Matrix.conjTranspose_add]; ring
    have hi : (⟨matIm (X + Y), matIm_isHermitian (X + Y)⟩ :
        selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) =
        ⟨matIm X, matIm_isHermitian X⟩ + ⟨matIm Y, matIm_isHermitian Y⟩ := by
      apply Subtype.ext; ext i j
      simp [matIm, Matrix.conjTranspose_add]; ring
    rw [hr, hi, map_add, map_add]
    ext i j
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' c X := by
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, c = (a : ℂ) + (b : ℂ) * Complex.I :=
      ⟨c.re, c.im, (Complex.re_add_im c).symm⟩
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hr : (⟨matRe (((a : ℂ) + (b : ℂ) * Complex.I) • X),
        matRe_isHermitian (((a : ℂ) + (b : ℂ) * Complex.I) • X)⟩ :
        selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) =
        a • ⟨matRe X, matRe_isHermitian X⟩ - b • ⟨matIm X, matIm_isHermitian X⟩ := by
      apply Subtype.ext; ext i j
      simp only [matRe, matIm, Matrix.conjTranspose_smul, Submodule.coe_sub, Submodule.coe_smul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
        star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hi : (⟨matIm (((a : ℂ) + (b : ℂ) * Complex.I) • X),
        matIm_isHermitian (((a : ℂ) + (b : ℂ) * Complex.I) • X)⟩ :
        selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) =
        b • ⟨matRe X, matRe_isHermitian X⟩ + a • ⟨matIm X, matIm_isHermitian X⟩ := by
      apply Subtype.ext; ext i j
      simp only [matRe, matIm, Matrix.conjTranspose_smul, Submodule.coe_add, Submodule.coe_smul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
        star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (-(1 / 2 : ℂ) * (b : ℂ) * (X i j + Xᴴ i j)) * hI
    rw [hr, hi, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    ext i j
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
    linear_combination (-((b : ℂ) * (L ⟨matIm X, matIm_isHermitian X⟩).val i j)) * hI

private theorem complexifySelfAdjoint_herm {M : ℕ}
    (L : selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ) →ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ))
    {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.IsHermitian) :
    complexifySelfAdjoint L X = (L ⟨X, hX⟩).val := by
  have hr : (⟨matRe X, matRe_isHermitian X⟩ :
      selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) = ⟨X, hX⟩ := by
    apply Subtype.ext; ext i j
    simp only [matRe, Matrix.smul_apply, Matrix.add_apply, hX.eq, smul_eq_mul]
    ring
  have hi : (⟨matIm X, matIm_isHermitian X⟩ :
      selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) = 0 := by
    apply Subtype.ext; ext i j
    simp [matIm, hX.eq]
  change (L ⟨matRe X, matRe_isHermitian X⟩).val +
    Complex.I • (L ⟨matIm X, matIm_isHermitian X⟩).val = (L ⟨X, hX⟩).val
  rw [hr, hi, map_zero, Submodule.coe_zero, smul_zero, add_zero]

private theorem complexifySelfAdjoint_conjTranspose {M : ℕ}
    (L : selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ) →ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ))
    (X : Matrix (Fin M) (Fin M) ℂ) :
    complexifySelfAdjoint L Xᴴ = (complexifySelfAdjoint L X)ᴴ := by
  have hr : (⟨matRe Xᴴ, matRe_isHermitian Xᴴ⟩ :
      selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) = ⟨matRe X, matRe_isHermitian X⟩ := by
    apply Subtype.ext; ext i j
    simp [matRe, Matrix.conjTranspose_conjTranspose, add_comm]
  have hi : (⟨matIm Xᴴ, matIm_isHermitian Xᴴ⟩ :
      selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)) = -⟨matIm X, matIm_isHermitian X⟩ := by
    apply Subtype.ext; ext i j
    simp [matIm, Matrix.conjTranspose_conjTranspose]; ring
  have h1 : (L ⟨matRe X, matRe_isHermitian X⟩).valᴴ = (L ⟨matRe X, matRe_isHermitian X⟩).val :=
    (L ⟨matRe X, matRe_isHermitian X⟩).property
  have h2 : (L ⟨matIm X, matIm_isHermitian X⟩).valᴴ = (L ⟨matIm X, matIm_isHermitian X⟩).val :=
    (L ⟨matIm X, matIm_isHermitian X⟩).property
  change (L ⟨matRe Xᴴ, matRe_isHermitian Xᴴ⟩).val +
    Complex.I • (L ⟨matIm Xᴴ, matIm_isHermitian Xᴴ⟩).val =
    ((L ⟨matRe X, matRe_isHermitian X⟩).val +
      Complex.I • (L ⟨matIm X, matIm_isHermitian X⟩).val)ᴴ
  rw [hr, hi, map_neg, Submodule.coe_neg, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    h1, h2]
  simp [Complex.conj_I]

private theorem vecMulVec_add_left {M : ℕ} (u v w : Fin M → ℂ) :
    Matrix.vecMulVec (u + v) w = Matrix.vecMulVec u w + Matrix.vecMulVec v w := by
  ext a b; simp [Matrix.vecMulVec_apply, add_mul]

private theorem vecMulVec_add_right {M : ℕ} (u v w : Fin M → ℂ) :
    Matrix.vecMulVec u (v + w) = Matrix.vecMulVec u v + Matrix.vecMulVec u w := by
  ext a b; simp [Matrix.vecMulVec_apply, mul_add]

private theorem vecMulVec_smul_left {M : ℕ} (c : ℂ) (u w : Fin M → ℂ) :
    Matrix.vecMulVec (c • u) w = c • Matrix.vecMulVec u w := by
  ext a b; simp [Matrix.vecMulVec_apply, mul_assoc]

private theorem vecMulVec_smul_right {M : ℕ} (c : ℂ) (u w : Fin M → ℂ) :
    Matrix.vecMulVec u (c • w) = c • Matrix.vecMulVec u w := by
  ext a b; simp [Matrix.vecMulVec_apply]; ring

private theorem vecMulVec_mulVec {M : ℕ} (u v w : Fin M → ℂ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext a
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem complexifySelfAdjoint_props {M : ℕ} [NeZero M]
    (φ : Motion (quantum (Fin M)))
    (eW : selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ) ≃ₗ[ℝ]
      (Fin (Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ))) → ℝ))
    (X : (Fin (Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ))) → ℝ) →L[ℝ]
      (Fin (Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ))) → ℝ))
    (hX : ∀ (t : ℝ) (ρ : (quantum (Fin M)).states),
      eW ⟨(φ.flow t ρ).val, (φ.flow t ρ).property.1.1⟩ =
        NormedSpace.exp (t • X) (eW ⟨ρ.val, ρ.property.1.1⟩)) :
    let L := eW.symm.toLinearMap ∘ₗ X.toLinearMap ∘ₗ eW.toLinearMap
    (∀ Z, (complexifySelfAdjoint L Z).trace = 0) ∧
    (∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (complexifySelfAdjoint L (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0) := by
  dsimp only
  let W := selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)
  let E := Fin (Module.finrank ℝ W) → ℝ
  let L : W →ₗ[ℝ] W := eW.symm.toLinearMap ∘ₗ X.toLinearMap ∘ₗ eW.toLinearMap
  have htrW : ∀ w : W, (L w).val.trace = 0 := by
    have htr_state : ∀ ρ : (quantum (Fin M)).states,
        (L ⟨ρ.val, ρ.property.1.1⟩).val.trace = 0 := fun ρ => by
      let trCLM : E →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v => (eW.symm v).val.trace
            map_add' := fun v₁ v₂ => by
              rw [map_add, Submodule.coe_add, Matrix.trace_add]
            map_smul' := fun c v => by
              rw [map_smul, Submodule.coe_smul, Matrix.trace_smul]; rfl }
      have hd1 :
          HasDerivAt (fun t : ℝ => trCLM (NormedSpace.exp (t • X) (eW ⟨ρ.val, ρ.property.1.1⟩)))
            (trCLM (X (eW ⟨ρ.val, ρ.property.1.1⟩))) 0 := by
        have h1 := hasDerivAt_exp_apply X (eW ⟨ρ.val, ρ.property.1.1⟩) 0
        rw [zero_smul, NormedSpace.exp_zero] at h1
        exact trCLM.hasFDerivAt.comp_hasDerivAt 0 h1
      have hconst : (fun t : ℝ => trCLM (NormedSpace.exp (t • X) (eW ⟨ρ.val, ρ.property.1.1⟩))) =
          fun _ => (1 : ℂ) := funext fun t => by
        change (eW.symm (NormedSpace.exp (t • X) (eW ⟨ρ.val, ρ.property.1.1⟩))).val.trace = 1
        rw [← hX t ρ, eW.symm_apply_apply]
        exact (φ.flow t ρ).property.2
      rw [hconst] at hd1
      exact hd1.unique (hasDerivAt_const 0 (1 : ℂ))
    intro w
    have hw : w ∈ Submodule.span ℝ (Set.range fun ρ : (quantum (Fin M)).states =>
        (⟨ρ.val, ρ.property.1.1⟩ : W)) := by
      rw [span_quantum_states_eq_top]; trivial
    refine Submodule.span_induction (p := fun u _ => (L u).val.trace = 0) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨ρ, rfl⟩; exact htr_state ρ
    · simp
    · intro x y _ _ hx hy; rw [map_add, Submodule.coe_add, Matrix.trace_add, hx, hy, add_zero]
    · intro a x _ hx; rw [map_smul, Submodule.coe_smul, Matrix.trace_smul, hx, smul_zero]
  refine ⟨fun Z => ?_, fun ψ χ hψχ => ?_⟩
  · change ((L ⟨matRe Z, matRe_isHermitian Z⟩).val +
      Complex.I • (L ⟨matIm Z, matIm_isHermitian Z⟩).val).trace = 0
    rw [Matrix.trace_add, Matrix.trace_smul, htrW, htrW, smul_zero, add_zero]
  · rcases eq_or_ne ψ 0 with rfl | hψ
    · have hz : Matrix.vecMulVec (0 : Fin M → ℂ) (star (0 : Fin M → ℂ)) = 0 := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [hz, map_zero, Matrix.zero_mulVec, dotProduct_zero]
    · obtain ⟨r, u, hr0, hu, rfl⟩ := exists_unit_scale ψ hψ
      have hrne : r ≠ 0 := hr0.ne'
      have huχ : star χ ⬝ᵥ u = 0 := by
        rw [dotProduct_smul] at hψχ
        exact (smul_eq_zero.1 hψχ).resolve_left (Complex.ofReal_ne_zero.2 hrne)
      let ρ : (quantum (Fin M)).states := pureState u hu
      have hvec_eq : Matrix.vecMulVec ((r : ℂ) • u) (star ((r : ℂ) • u)) =
          (((r * r : ℝ) : ℂ)) • ρ.val := by
        ext i j
        simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
          Complex.star_def, map_mul, Complex.conj_ofReal, ρ, pureState, Matrix.smul_apply,
          Complex.ofReal_mul]
        ring
      rw [hvec_eq, map_smul, Matrix.smul_mulVec, dotProduct_smul]
      have hzero : star χ ⬝ᵥ (complexifySelfAdjoint L ρ.val) *ᵥ χ = 0 := by
        rw [complexifySelfAdjoint_herm L ρ.property.1.1]
        let evCLM : E →L[ℝ] ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun v => (star χ ⬝ᵥ (eW.symm v).val *ᵥ χ).re
              map_add' := fun v₁ v₂ => by
                rw [map_add, Submodule.coe_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
              map_smul' := fun c v => by
                rw [map_smul, Submodule.coe_smul, Matrix.smul_mulVec, dotProduct_smul]
                simp [Complex.real_smul] }
        let f : ℝ → ℝ := fun t => evCLM (NormedSpace.exp (t • X) (eW ⟨ρ.val, ρ.property.1.1⟩))
        have hf0 : f 0 = 0 := by
          change (star χ ⬝ᵥ
            (eW.symm (NormedSpace.exp ((0 : ℝ) • X) (eW ⟨ρ.val, ρ.property.1.1⟩))).val *ᵥ χ).re = 0
          rw [zero_smul, NormedSpace.exp_zero]
          change (star χ ⬝ᵥ (eW.symm (eW ⟨ρ.val, ρ.property.1.1⟩)).val *ᵥ χ).re = 0
          rw [eW.symm_apply_apply]
          change (star χ ⬝ᵥ Matrix.vecMulVec u (star u) *ᵥ χ).re = 0
          rw [vecMulVec_mulVec, dotProduct_smul, huχ, smul_zero, Complex.zero_re]
        have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t => by
          change 0 ≤ (star χ ⬝ᵥ
            (eW.symm (NormedSpace.exp (t • X) (eW ⟨ρ.val, ρ.property.1.1⟩))).val *ᵥ χ).re
          rw [← hX t ρ, eW.symm_apply_apply]
          exact (Complex.nonneg_iff.1
            ((Matrix.posSemidef_iff_dotProduct_mulVec.1 (φ.flow t ρ).property.1).2 χ)).1
        have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall fun t => hf0.trans_le (hf_nn t)
        have hderiv : HasDerivAt f (evCLM (X (eW ⟨ρ.val, ρ.property.1.1⟩))) 0 := by
          have h1 := hasDerivAt_exp_apply X (eW ⟨ρ.val, ρ.property.1.1⟩) 0
          rw [zero_smul, NormedSpace.exp_zero] at h1
          exact evCLM.hasFDerivAt.comp_hasDerivAt 0 h1
        have hre : (star χ ⬝ᵥ (L ⟨ρ.val, ρ.property.1.1⟩).val *ᵥ χ).re = 0 :=
          hmin.hasDerivAt_eq_zero hderiv
        have him : (star χ ⬝ᵥ (L ⟨ρ.val, ρ.property.1.1⟩).val *ᵥ χ).im = 0 :=
          Matrix.IsHermitian.im_star_dotProduct_mulVec_self (L ⟨ρ.val, ρ.property.1.1⟩).property χ
        exact Complex.ext hre him
      rw [hzero, smul_zero]

private def matUnit {M : ℕ} (j k : Fin M) : Matrix (Fin M) (Fin M) ℂ :=
  fun a b => if a = j ∧ b = k then 1 else 0

private theorem matUnit_eq_vecMulVec {M : ℕ} (j k : Fin M) :
    matUnit j k = Matrix.vecMulVec (Pi.single j (1 : ℂ)) (star (Pi.single k (1 : ℂ))) := by
  ext a b
  by_cases ha : a = j <;> by_cases hb : b = k <;>
    simp [matUnit, Matrix.vecMulVec_apply, ha, hb]

private theorem matUnit_conjTranspose {M : ℕ} (j k : Fin M) :
    (matUnit j k)ᴴ = matUnit k j := by
  ext a b
  by_cases ha : a = k <;> by_cases hb : b = j <;>
    simp [matUnit, Matrix.conjTranspose_apply, ha, hb]

private theorem matrix_eq_sum_matUnit {M : ℕ} (X : Matrix (Fin M) (Fin M) ℂ) :
    X = ∑ j : Fin M, ∑ k : Fin M, X j k • matUnit j k := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [Ne.symm hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro j _ hja
    exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hja]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem star_single_dotProduct {M : ℕ} (a : Fin M) (v : Fin M → ℂ) :
    star (Pi.single a (1 : ℂ)) ⬝ᵥ v = v a := by
  simp [dotProduct, Pi.single_apply]

private theorem star_single_dotProduct_single {M : ℕ} (a b : Fin M) :
    star (Pi.single a (1 : ℂ)) ⬝ᵥ Pi.single b (1 : ℂ) = if a = b then 1 else 0 := by
  rw [star_single_dotProduct, Pi.single_apply]

private theorem dotProduct_mulVec_single_add {M : ℕ} (Y : Matrix (Fin M) (Fin M) ℂ)
    (a b : Fin M) (c d : ℂ) :
    star (c • Pi.single a (1 : ℂ) + d • Pi.single b (1 : ℂ)) ⬝ᵥ
      Y *ᵥ (c • Pi.single a (1 : ℂ) + d • Pi.single b (1 : ℂ)) =
    star c * c * Y a a + star c * d * Y a b + star d * c * Y b a + star d * d * Y b b := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, star_add, star_ite, star_zero, mul_ite, mul_one, mul_zero]
  have hrow : ∀ x : Fin M,
      ∑ y : Fin M, Y x y * ((if y = a then c else 0) + (if y = b then d else 0)) =
      c * Y x a + d * Y x b := fun x => by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  simp_rw [hrow, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

private theorem orth_diag_off_zero {M : ℕ}
    (F : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hTr : ∀ X, (F X).trace = 0)
    (hOrth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (F (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0)
    (j : Fin M) :
    (F (matUnit j j)) j j = 0 ∧
    ∀ k l : Fin M, k ≠ j → l ≠ j → (F (matUnit j j)) k l = 0 := by
  have hdiag : ∀ k : Fin M, k ≠ j → (F (matUnit j j)) k k = 0 := fun k hkj => by
    have h0 : star (Pi.single k (1 : ℂ)) ⬝ᵥ (Pi.single j (1 : ℂ)) = 0 := by
      rw [star_single_dotProduct_single, ite_eq_right hkj]
    have h1 := hOrth (Pi.single j 1) (Pi.single k 1) h0
    rw [← matUnit_eq_vecMulVec] at h1
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h1
  have hjj : (F (matUnit j j)) j j = 0 := by
    have ht := hTr (matUnit j j)
    simp only [Matrix.trace, Matrix.diag_apply] at ht
    rw [Finset.sum_eq_single j] at ht
    · exact ht
    · intro k _ hkj; exact hdiag k hkj
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine ⟨hjj, fun k l hkj hlj => ?_⟩
  by_cases hkl : k = l
  · subst hkl; exact hdiag k hkj
  · have horth1 : star ((1 : ℂ) • Pi.single k (1 : ℂ) + (1 : ℂ) • Pi.single l (1 : ℂ)) ⬝ᵥ
        Pi.single j (1 : ℂ) = 0 := by
      simp only [star_add, star_smul, add_dotProduct, smul_dotProduct,
        star_single_dotProduct_single, ite_eq_right hkj, ite_eq_right hlj, smul_zero, add_zero]
    have horth2 : star ((1 : ℂ) • Pi.single k (1 : ℂ) + Complex.I • Pi.single l (1 : ℂ)) ⬝ᵥ
        Pi.single j (1 : ℂ) = 0 := by
      simp only [star_add, star_smul, add_dotProduct, smul_dotProduct,
        star_single_dotProduct_single, ite_eq_right hkj, ite_eq_right hlj, smul_zero, add_zero]
    have h1 := hOrth _ _ horth1
    have h2 := hOrth _ _ horth2
    rw [← matUnit_eq_vecMulVec, dotProduct_mulVec_single_add, hdiag k hkj, hdiag l hlj] at h1 h2
    simp only [star_one, Complex.star_def, Complex.conj_I, one_mul, mul_one, mul_zero,
      zero_add, add_zero] at h1 h2
    have h3 : (F (matUnit j j)) k l + (F (matUnit j j)) l k = 0 := h1
    have h4 : Complex.I * (F (matUnit j j)) k l + (-Complex.I) * (F (matUnit j j)) l k = 0 := by
      linear_combination h2
    have h5 : (2 : ℂ) * Complex.I * (F (matUnit j j)) k l = 0 := by
      linear_combination Complex.I * h3 + h4
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

private theorem orth_two_level_identities {M : ℕ}
    (F : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hTr : ∀ X, (F X).trace = 0)
    (hOrth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (F (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0)
    {j k : Fin M} (hjk : j ≠ k) {ζ : ℂ} (hζ : star ζ * ζ = 1) :
    let H := star ζ • matUnit j k + ζ • matUnit k j
    (F H) k k = ζ * (F (matUnit j j)) j k + star ζ * (F (matUnit j j)) k j ∧
    (F H) j j = ζ * (F (matUnit k k)) j k + star ζ * (F (matUnit k k)) k j ∧
    ζ * (F H) j k + star ζ * (F H) k j = 0 ∧
    (∀ m : Fin M, m ≠ j → m ≠ k → (F H) m m = 0) := by
  dsimp only
  let H : Matrix (Fin M) (Fin M) ℂ := star ζ • matUnit j k + ζ • matUnit k j
  have hY0 := orth_diag_off_zero F hTr hOrth j
  have hZ0 := orth_diag_off_zero F hTr hOrth k
  have hpoly : ∀ c s : ℂ, star c = c → star s = s →
      c ^ 3 * s * ((F H) k k - (ζ * (F (matUnit j j)) j k + star ζ * (F (matUnit j j)) k j)) +
      c * s ^ 3 * ((F H) j j - (ζ * (F (matUnit k k)) j k + star ζ * (F (matUnit k k)) k j)) +
      c ^ 2 * s ^ 2 * (-(ζ * (F H) j k + star ζ * (F H) k j)) = 0 := by
    intro c s hc hs
    let ψ : Fin M → ℂ := c • Pi.single j 1 + (s * ζ) • Pi.single k 1
    let χ : Fin M → ℂ := (-s) • Pi.single j 1 + (c * ζ) • Pi.single k 1
    have horth : star χ ⬝ᵥ ψ = 0 := by
      simp only [χ, ψ, star_add, star_smul, star_neg, star_mul', hc, hs,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        star_single_dotProduct_single, ite_true, hjk, hjk.symm, ite_false, smul_eq_mul]
      linear_combination (c * s) * hζ
    have hvec : Matrix.vecMulVec ψ (star ψ) =
        (c ^ 2) • matUnit j j + (s ^ 2) • matUnit k k + (c * s) • H := by
      have h1 : Matrix.vecMulVec ψ (star ψ) =
          (c * star c) • matUnit j j + (c * star (s * ζ)) • matUnit j k +
          ((s * ζ) * star c) • matUnit k j + ((s * ζ) * star (s * ζ)) • matUnit k k := by
        simp only [ψ, star_add, star_smul, vecMulVec_add_left, vecMulVec_add_right,
          vecMulVec_smul_left, vecMulVec_smul_right, ← matUnit_eq_vecMulVec, smul_add, smul_smul]
        module
      rw [h1, hc, star_mul, hs]
      have hs2 : s * ζ * (star ζ * s) = s ^ 2 := by linear_combination s ^ 2 * hζ
      have hc2 : c * c = c ^ 2 := by ring
      have hcs1 : c * (star ζ * s) = (c * s) * star ζ := by ring
      have hcs2 : s * ζ * c = (c * s) * ζ := by ring
      rw [hc2, hs2, hcs1, hcs2]
      simp only [H, smul_add, smul_smul]
      abel
    have h0 := hOrth ψ χ horth
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_mulVec_single_add, dotProduct_mulVec_single_add,
      dotProduct_mulVec_single_add] at h0
    simp only [smul_eq_mul, star_neg, star_mul', hc, hs, hY0.1, hY0.2 k k hjk.symm hjk.symm,
      hZ0.1, hZ0.2 j j hjk hjk] at h0
    linear_combination h0 - (c ^ 3 * s * (F H) k k) * hζ
  have h11 := hpoly 1 1 (by simp) (by simp)
  have h1n := hpoly 1 (-1) (by simp) (by simp)
  have h21 := hpoly 2 1 (by simp) (by simp)
  set P := (F H) k k - (ζ * (F (matUnit j j)) j k + star ζ * (F (matUnit j j)) k j)
  set Q := (F H) j j - (ζ * (F (matUnit k k)) j k + star ζ * (F (matUnit k k)) k j)
  set R := -(ζ * (F H) j k + star ζ * (F H) k j)
  have hR : R = 0 := by linear_combination (1 / 2 : ℂ) * (h11 + h1n)
  have hPQ : P + Q = 0 := by linear_combination h11 - hR
  have hP : P = 0 := by linear_combination (1 / 6 : ℂ) * (h21 - 2 * hPQ - 4 * hR)
  have hQ : Q = 0 := by linear_combination hPQ - hP
  refine ⟨sub_eq_zero.1 hP, sub_eq_zero.1 hQ, neg_eq_zero.1 hR, fun m hmj hmk => ?_⟩
  let vp : Fin M → ℂ := (1 : ℂ) • Pi.single j 1 + ζ • Pi.single k 1
  let vm : Fin M → ℂ := (1 : ℂ) • Pi.single j 1 + (-ζ) • Pi.single k 1
  have hvp_exp : Matrix.vecMulVec vp (star vp) =
      matUnit j j + star ζ • matUnit j k + ζ • matUnit k j + (ζ * star ζ) • matUnit k k := by
    simp only [vp, star_add, star_smul, one_smul, vecMulVec_add_left, vecMulVec_add_right,
      vecMulVec_smul_left, vecMulVec_smul_right, ← matUnit_eq_vecMulVec, smul_add, smul_smul]
    module
  have hvm_exp : Matrix.vecMulVec vm (star vm) =
      matUnit j j + (-star ζ) • matUnit j k + (-ζ) • matUnit k j + (ζ * star ζ) • matUnit k k := by
    simp only [vm, star_add, star_smul, star_neg, one_smul, vecMulVec_add_left,
      vecMulVec_add_right, vecMulVec_smul_left, vecMulVec_smul_right, ← matUnit_eq_vecMulVec,
      smul_add, smul_smul]
    module
  have hv_sub : Matrix.vecMulVec vp (star vp) - Matrix.vecMulVec vm (star vm) = (2 : ℂ) • H := by
    rw [hvp_exp, hvm_exp]
    simp only [H, neg_smul, smul_add]
    module
  have hop : star (Pi.single m (1 : ℂ)) ⬝ᵥ vp = 0 := by
    simp only [vp, dotProduct_add, dotProduct_smul, star_single_dotProduct_single,
      ite_eq_right hmj, ite_eq_right hmk, smul_zero, add_zero]
  have hom : star (Pi.single m (1 : ℂ)) ⬝ᵥ vm = 0 := by
    simp only [vm, dotProduct_add, dotProduct_smul, star_single_dotProduct_single,
      ite_eq_right hmj, ite_eq_right hmk, smul_zero, add_zero]
  have h1 : (F (Matrix.vecMulVec vp (star vp))) m m = 0 := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hOrth vp (Pi.single m 1) hop
  have h2 : (F (Matrix.vecMulVec vm (star vm))) m m = 0 := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hOrth vm (Pi.single m 1) hom
  have h3 := congrFun (congrFun (congrArg F hv_sub) m) m
  rw [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1, h2, sub_self] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left two_ne_zero

private theorem orth_diag_skew {M : ℕ}
    (F : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hTr : ∀ X, (F X).trace = 0)
    (hOrth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (F (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0)
    {j k : Fin M} (hjk : j ≠ k) :
    (F (matUnit j j)) j k + (F (matUnit k k)) j k = 0 := by
  have hsum_tr : ∀ ζ : ℂ, star ζ * ζ = 1 →
      ζ * ((F (matUnit j j)) j k + (F (matUnit k k)) j k) +
        star ζ * ((F (matUnit j j)) k j + (F (matUnit k k)) k j) = 0 := fun ζ hζ => by
    obtain ⟨hkk, hjj, -, hmm⟩ := orth_two_level_identities F hTr hOrth hjk hζ
    let H := star ζ • matUnit j k + ζ • matUnit k j
    have ht := hTr H
    simp only [Matrix.trace, Matrix.diag_apply] at ht
    have hsplit : ∑ m : Fin M, (F H) m m = (F H) j j + (F H) k k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) _
          (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]
      have hrest : ∑ m ∈ (Finset.univ.erase j).erase k, (F H) m m = 0 :=
        Finset.sum_eq_zero fun m hm =>
          hmm m (Finset.mem_erase.1 (Finset.mem_erase.1 hm).2).1 (Finset.mem_erase.1 hm).1
      rw [hrest, add_zero]
    rw [hsplit, hjj, hkk] at ht
    linear_combination ht
  have h1 := hsum_tr 1 (by simp)
  have hI := hsum_tr Complex.I (by simp [Complex.conj_I])
  simp only [star_one, Complex.star_def, Complex.conj_I, one_mul] at h1 hI
  have h2 : (2 : ℂ) * Complex.I * ((F (matUnit j j)) j k + (F (matUnit k k)) j k) = 0 := by
    linear_combination Complex.I * h1 + hI
  exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

private theorem orth_zero_diag_two_level_vanish {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hHerm : ∀ X, G Xᴴ = (G X)ᴴ)
    (hTr : ∀ X, (G X).trace = 0)
    (hOrth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (G (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0)
    (hDiag : ∀ j : Fin M, G (matUnit j j) = 0)
    {j k : Fin M} (hjk : j ≠ k) {ζ : ℂ} (hζ : star ζ * ζ = 1) :
    let H := star ζ • matUnit j k + ζ • matUnit k j
    (∀ a b : Fin M, ¬(a = j ∧ b = k) → ¬(a = k ∧ b = j) → (G H) a b = 0) ∧
    ζ * (G H) j k + star ζ * (G H) k j = 0 ∧
    (G H) k j = star ((G H) j k) := by
  dsimp only
  let H : Matrix (Fin M) (Fin M) ℂ := star ζ • matUnit j k + ζ • matUnit k j
  obtain ⟨hkk, hjj, hjk0, hmm⟩ := orth_two_level_identities G hTr hOrth hjk hζ
  rw [hDiag j] at hkk
  rw [hDiag k] at hjj
  simp only [Matrix.zero_apply, mul_zero, add_zero] at hkk hjj
  have hHherm : Hᴴ = H := by
    simp only [H, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, matUnit_conjTranspose,
      star_star, add_comm]
  have hGH_herm : (G H)ᴴ = G H := by rw [← hHerm H, hHherm]
  have hkj_star : (G H) k j = star ((G H) j k) :=
    (congrFun (congrFun hGH_herm k) j).symm
  let vp : Fin M → ℂ := (1 : ℂ) • Pi.single j 1 + ζ • Pi.single k 1
  let vm : Fin M → ℂ := (1 : ℂ) • Pi.single j 1 + (-ζ) • Pi.single k 1
  have hvp_exp : Matrix.vecMulVec vp (star vp) =
      matUnit j j + star ζ • matUnit j k + ζ • matUnit k j + (ζ * star ζ) • matUnit k k := by
    simp only [vp, star_add, star_smul, one_smul, vecMulVec_add_left, vecMulVec_add_right,
      vecMulVec_smul_left, vecMulVec_smul_right, ← matUnit_eq_vecMulVec, smul_add, smul_smul]
    module
  have hvm_exp : Matrix.vecMulVec vm (star vm) =
      matUnit j j + (-star ζ) • matUnit j k + (-ζ) • matUnit k j + (ζ * star ζ) • matUnit k k := by
    simp only [vm, star_add, star_smul, star_neg, one_smul, vecMulVec_add_left,
      vecMulVec_add_right, vecMulVec_smul_left, vecMulVec_smul_right, ← matUnit_eq_vecMulVec,
      smul_add, smul_smul]
    module
  have hvp_vm_add : Matrix.vecMulVec vp (star vp) + Matrix.vecMulVec vm (star vm) =
      (2 : ℂ) • (matUnit j j + matUnit k k) := by
    rw [hvp_exp, hvm_exp, show ζ * star ζ = 1 by linear_combination hζ, one_smul]
    simp only [neg_smul, smul_add]
    module
  have hvp_vm_sub : Matrix.vecMulVec vp (star vp) - Matrix.vecMulVec vm (star vm) =
      (2 : ℂ) • H := by
    rw [hvp_exp, hvm_exp]
    simp only [H, neg_smul, smul_add]
    module
  have hG_add : G (Matrix.vecMulVec vp (star vp)) + G (Matrix.vecMulVec vm (star vm)) = 0 := by
    rw [← map_add, hvp_vm_add, map_smul, map_add, hDiag j, hDiag k, add_zero, smul_zero]
  have hG_vp : G (Matrix.vecMulVec vp (star vp)) = G H := by
    have hsub := congrArg G hvp_vm_sub
    rw [map_sub, map_smul] at hsub
    have h2 : (2 : ℂ) • G (Matrix.vecMulVec vp (star vp)) = (2 : ℂ) • G H := by
      linear_combination (norm := module) hG_add + hsub
    exact smul_right_injective _ two_ne_zero h2
  have hG_vm : G (Matrix.vecMulVec vm (star vm)) = -G H := by
    linear_combination (norm := module) hG_add - hG_vp
  have hvm_vp : star vm ⬝ᵥ vp = 0 := by
    simp only [vm, vp, star_add, star_smul, star_neg, star_one, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, star_single_dotProduct_single, ite_true, hjk, hjk.symm,
      ite_false, smul_eq_mul]
    linear_combination -hζ
  have hvp_vm : star vp ⬝ᵥ vm = 0 := by
    have h := congrArg star hvm_vp
    simpa [dotProduct, star_sum, star_mul', mul_comm] using h
  have hform : ∀ (m : Fin M) (v w : Fin M → ℂ),
      star (Pi.single m (1 : ℂ)) ⬝ᵥ v = 0 → star w ⬝ᵥ v = 0 →
      (G (Matrix.vecMulVec v (star v)) = G H ∨ G (Matrix.vecMulVec v (star v)) = -G H) →
      star (Pi.single m (1 : ℂ)) ⬝ᵥ (G H) *ᵥ w = 0 := fun m v w hmv hwv hGv => by
    have hquad : ∀ lam : ℂ,
        lam * (star (Pi.single m (1 : ℂ)) ⬝ᵥ (G H) *ᵥ w) +
          star lam * (star w ⬝ᵥ (G H) *ᵥ (Pi.single m (1 : ℂ))) = 0 := fun lam => by
      have ho : star (Pi.single m (1 : ℂ) + lam • w) ⬝ᵥ v = 0 := by
        rw [star_add, star_smul, add_dotProduct, smul_dotProduct, hmv, hwv, smul_zero, add_zero]
      have h0 := hOrth v (Pi.single m 1 + lam • w) ho
      have h1 := hOrth v (Pi.single m 1) hmv
      have h2 := hOrth v w hwv
      have h0' :
          star (Pi.single m (1 : ℂ) + lam • w) ⬝ᵥ (G H) *ᵥ (Pi.single m 1 + lam • w) = 0 := by
        rcases hGv with hEq | hEq <;> rw [hEq] at h0
        · exact h0
        · rw [Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero] at h0; exact h0
      have h1' : star (Pi.single m (1 : ℂ)) ⬝ᵥ (G H) *ᵥ (Pi.single m 1) = 0 := by
        rcases hGv with hEq | hEq <;> rw [hEq] at h1
        · exact h1
        · rw [Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero] at h1; exact h1
      have h2' : star w ⬝ᵥ (G H) *ᵥ w = 0 := by
        rcases hGv with hEq | hEq <;> rw [hEq] at h2
        · exact h2
        · rw [Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero] at h2; exact h2
      rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, h1', h2'] at h0'
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at h0'
      linear_combination h0'
    have hq1 := hquad 1
    have hqI := hquad Complex.I
    simp only [star_one, Complex.star_def, Complex.conj_I, one_mul] at hq1 hqI
    have hcomb : (2 : ℂ) * Complex.I * (star (Pi.single m (1 : ℂ)) ⬝ᵥ (G H) *ᵥ w) = 0 := by
      linear_combination Complex.I * hq1 + hqI
    exact (mul_eq_zero.1 hcomb).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hmj_mk : ∀ m : Fin M, m ≠ j → m ≠ k → (G H) m j = 0 ∧ (G H) m k = 0 := fun m hmj hmk => by
    have hm_vp : star (Pi.single m (1 : ℂ)) ⬝ᵥ vp = 0 := by
      simp only [vp, dotProduct_add, dotProduct_smul, star_single_dotProduct_single,
        ite_eq_right hmj, ite_eq_right hmk, smul_zero, add_zero]
    have hm_vm : star (Pi.single m (1 : ℂ)) ⬝ᵥ vm = 0 := by
      simp only [vm, dotProduct_add, dotProduct_smul, star_single_dotProduct_single,
        ite_eq_right hmj, ite_eq_right hmk, smul_zero, add_zero]
    have hv1 := hform m vp vm hm_vp hvm_vp (Or.inl hG_vp)
    have hv2 := hform m vm vp hm_vm hvp_vm (Or.inr hG_vm)
    have hexp : ∀ (c : ℂ),
        star (Pi.single m (1 : ℂ)) ⬝ᵥ (G H) *ᵥ ((1 : ℂ) • Pi.single j 1 + c • Pi.single k 1) =
        (G H) m j + c * (G H) m k := fun c => by
      rw [star_single_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, one_mul]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hexp (-ζ)] at hv1
    rw [hexp ζ] at hv2
    have hmj0 : (G H) m j = 0 := by
      have h2 : (2 : ℂ) * (G H) m j = 0 := by linear_combination hv1 + hv2
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    have hmk0 : (G H) m k = 0 := by
      have hζne : ζ ≠ 0 := by intro h0; rw [h0, mul_zero] at hζ; exact zero_ne_one hζ
      have h2 : ζ * (G H) m k = 0 := by linear_combination hv2 - hmj0
      exact (mul_eq_zero.1 h2).resolve_left hζne
    exact ⟨hmj0, hmk0⟩
  have hmn0 : ∀ m n : Fin M, m ≠ j → m ≠ k → n ≠ j → n ≠ k → (G H) m n = 0 :=
    fun m n hmj hmk hnj hnk => by
      by_cases hmn : m = n
      · subst hmn; exact hmm m hmj hmk
      · have ho1 : star ((1 : ℂ) • Pi.single m 1 + (1 : ℂ) • Pi.single n 1) ⬝ᵥ vp = 0 := by
          simp only [vp, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, star_single_dotProduct_single, ite_eq_right hmj, ite_eq_right hmk,
            ite_eq_right hnj, ite_eq_right hnk, smul_zero, add_zero]
        have ho2 : star ((1 : ℂ) • Pi.single m 1 + Complex.I • Pi.single n 1) ⬝ᵥ vp = 0 := by
          simp only [vp, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, star_single_dotProduct_single, ite_eq_right hmj, ite_eq_right hmk,
            ite_eq_right hnj, ite_eq_right hnk, smul_zero, add_zero]
        have h1 := hOrth vp _ ho1
        have h2 := hOrth vp _ ho2
        rw [hG_vp, dotProduct_mulVec_single_add, hmm m hmj hmk, hmm n hnj hnk] at h1 h2
        simp only [star_one, Complex.star_def, Complex.conj_I, one_mul, mul_one, mul_zero,
          zero_add, add_zero] at h1 h2
        have h3 : (2 : ℂ) * Complex.I * (G H) m n = 0 := by
          linear_combination Complex.I * h1 + h2
        exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  refine ⟨fun a b hab1 hab2 => ?_, hjk0, hkj_star⟩
  rcases eq_or_ne j a with rfl | hja
  · rcases eq_or_ne j b with rfl | hjb
    · exact hjj
    · rcases eq_or_ne k b with rfl | hkb
      · exact absurd ⟨rfl, rfl⟩ hab1
      · have h := (hmj_mk b hjb.symm hkb.symm).1
        have hst : (G H) j b = star ((G H) b j) := (congrFun (congrFun hGH_herm j) b).symm
        rw [hst, h, star_zero]
  · rcases eq_or_ne k a with rfl | hka
    · rcases eq_or_ne j b with rfl | hjb
      · exact absurd ⟨rfl, rfl⟩ hab2
      · rcases eq_or_ne k b with rfl | hkb
        · exact hkk
        · have h := (hmj_mk b hjb.symm hkb.symm).2
          have hst : (G H) k b = star ((G H) b k) := (congrFun (congrFun hGH_herm k) b).symm
          rw [hst, h, star_zero]
    · rcases eq_or_ne j b with rfl | hjb
      · exact (hmj_mk a hja.symm hka.symm).1
      · rcases eq_or_ne k b with rfl | hkb
        · exact (hmj_mk a hja.symm hka.symm).2
        · exact hmn0 a b hja.symm hka.symm hjb.symm hkb.symm

private theorem orth_zero_diag_unit_entry {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hHerm : ∀ X, G Xᴴ = (G X)ᴴ)
    (hTr : ∀ X, (G X).trace = 0)
    (hOrth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (G (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0)
    (hDiag : ∀ j : Fin M, G (matUnit j j) = 0)
    {j k : Fin M} (hjk : j ≠ k) :
    ∃ α : ℝ, G (matUnit j k) = ((α : ℂ) * Complex.I) • matUnit j k := by
  let H1 : Matrix (Fin M) (Fin M) ℂ := star (1 : ℂ) • matUnit j k + (1 : ℂ) • matUnit k j
  let HI : Matrix (Fin M) (Fin M) ℂ := star Complex.I • matUnit j k + Complex.I • matUnit k j
  let s2 : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  let ζ3 : ℂ := s2 * (1 + Complex.I)
  have hζ3 : star ζ3 * ζ3 = 1 := by
    have hs2 : s2 * s2 = (1 / 2 : ℂ) := by
      have hr : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hc : s2 * s2 = ((1 / 2 : ℝ) : ℂ) := by
        simp only [s2, ← Complex.ofReal_mul, hr]
      simpa using hc
    simp only [ζ3, star_mul', star_add, star_one, Complex.star_def, Complex.conj_I, s2,
      Complex.conj_ofReal]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    change s2 * (1 + -Complex.I) * (s2 * (1 + Complex.I)) = 1
    linear_combination (2 : ℂ) * hs2 - (s2 * s2) * hI
  obtain ⟨h1_off, h1_jk, h1_star⟩ :=
    orth_zero_diag_two_level_vanish G hHerm hTr hOrth hDiag hjk (ζ := 1) (by simp)
  obtain ⟨hI_off, hI_jk, hI_star⟩ :=
    orth_zero_diag_two_level_vanish G hHerm hTr hOrth hDiag hjk (ζ := Complex.I)
      (by simp [Complex.conj_I])
  obtain ⟨-, h3_jk, -⟩ :=
    orth_zero_diag_two_level_vanish G hHerm hTr hOrth hDiag hjk hζ3
  have hH3_eq : star ζ3 • matUnit j k + ζ3 • matUnit k j = s2 • (H1 + HI) := by
    ext a b
    simp only [ζ3, H1, HI, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_add,
      star_one, Complex.star_def, Complex.conj_I, s2, Complex.conj_ofReal]
    ring
  rw [hH3_eq, map_smul, map_add] at h3_jk
  have h1_re : ((G H1) j k).re = 0 := by
    have h1_jk' : (1 : ℂ) * (G H1) j k + star (1 : ℂ) * (G H1) k j = 0 := h1_jk
    have h1_star' : (G H1) k j = star ((G H1) j k) := h1_star
    have h := congrArg Complex.re h1_jk'
    rw [h1_star'] at h
    simp only [star_one, one_mul, Complex.add_re, Complex.star_def, Complex.conj_re,
      Complex.zero_re] at h
    linarith
  have hI_im : ((G HI) j k).im = 0 := by
    have hI_jk' : Complex.I * (G HI) j k + star Complex.I * (G HI) k j = 0 := hI_jk
    have hI_star' : (G HI) k j = star ((G HI) j k) := hI_star
    have h := congrArg Complex.re hI_jk'
    rw [hI_star'] at h
    simp only [Complex.star_def, Complex.conj_I, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at h
    linarith
  let α : ℝ := ((G H1) j k).im
  let β : ℝ := ((G HI) j k).re
  have hG1_jk : (G H1) j k = (α : ℂ) * Complex.I := Complex.ext (by simp [h1_re]) (by simp [α])
  have hGI_jk : (G HI) j k = (β : ℂ) := Complex.ext (by simp [β]) (by simp [hI_im])
  have hαβ : β = α := by
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply,
      smul_eq_mul, smul_eq_mul, h1_star, hI_star, hG1_jk, hGI_jk] at h3_jk
    have hs2_ne : s2 ≠ 0 := by
      simp only [s2, ne_eq, Complex.ofReal_eq_zero]
      positivity
    have hmul : (s2 * s2) * ((1 + Complex.I) * ((α : ℂ) * Complex.I + (β : ℂ)) +
        (1 - Complex.I) * (star ((α : ℂ) * Complex.I) + star (β : ℂ))) = 0 := by
      have hsub : star ζ3 = s2 * (1 - Complex.I) := by
        simp only [ζ3, star_mul', star_add, star_one, Complex.star_def, Complex.conj_I, s2,
          Complex.conj_ofReal, sub_eq_add_neg]
      rw [hsub] at h3_jk
      dsimp only [ζ3] at h3_jk
      linear_combination h3_jk
    have hfac := (mul_eq_zero.1 hmul).resolve_left (mul_ne_zero hs2_ne hs2_ne)
    have hre := congrArg Complex.re hfac
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.zero_re] at hre
    linarith
  refine ⟨α, ?_⟩
  have hE_eq : matUnit j k = (1 / 2 : ℂ) • (H1 + Complex.I • HI) := by
    ext a b
    simp only [H1, HI, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_one,
      Complex.star_def, Complex.conj_I]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 2 : ℂ) * (matUnit j k a b - matUnit k j a b)) * hI
  nth_rw 1 [hE_eq]
  rw [map_smul, map_add, map_smul]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  by_cases hab1 : a = j ∧ b = k
  · rcases hab1 with ⟨rfl, rfl⟩
    rw [hG1_jk, hGI_jk, hαβ]
    simp only [matUnit, and_self, ite_true]
    ring
  · by_cases hab2 : a = k ∧ b = j
    · rcases hab2 with ⟨rfl, rfl⟩
      rw [h1_star, hI_star, hG1_jk, hGI_jk, hαβ]
      simp only [matUnit, hjk.symm, false_and, ite_false, Complex.star_def, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · rw [h1_off a b hab1 hab2, hI_off a b hab1 hab2]
      simp [matUnit, hab1]

private def offDiagGen {M : ℕ}
    (F : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  fun r c => if r = c then 0 else (F (matUnit c c)) r c

private theorem orth_cocycle_offdiag_part {M : ℕ}
    (F : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hHerm : ∀ X, F Xᴴ = (F X)ᴴ)
    (hTr : ∀ X, (F X).trace = 0)
    (hOrth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (F (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0) :
    (offDiagGen F)ᴴ = -(offDiagGen F) ∧
    (∀ j : Fin M, F (matUnit j j) = offDiagGen F * matUnit j j - matUnit j j * offDiagGen F) ∧
    (∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (offDiagGen F * Matrix.vecMulVec ψ (star ψ) -
        Matrix.vecMulVec ψ (star ψ) * offDiagGen F) *ᵥ χ = 0) := by
  have hA_skew : (offDiagGen F)ᴴ = -(offDiagGen F) := by
    ext r c
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
    simp only [offDiagGen]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp only [ite_eq_right hrc, ite_eq_right (Ne.symm hrc)]
      have hFr_herm : (F (matUnit r r))ᴴ = F (matUnit r r) := by
        rw [← hHerm (matUnit r r), matUnit_conjTranspose]
      have hst : star ((F (matUnit r r)) c r) = (F (matUnit r r)) r c :=
        congrFun (congrFun hFr_herm r) c
      rw [hst]
      have hsk := orth_diag_skew F hTr hOrth hrc
      linear_combination hsk
  have hA_diag : ∀ j : Fin M,
      F (matUnit j j) = offDiagGen F * matUnit j j - matUnit j j * offDiagGen F := by
    intro j
    obtain ⟨hjj, hoff⟩ := orth_diag_off_zero F hTr hOrth j
    ext r c
    have hmulL : (offDiagGen F * matUnit j j) r c = if c = j then offDiagGen F r j else 0 := by
      simp only [Matrix.mul_apply, matUnit]
      by_cases hcj : c = j
      · subst hcj
        rw [Finset.sum_eq_single c]
        · simp
        · intro k _ hkc; simp [hkc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · rw [ite_eq_right hcj]
        exact Finset.sum_eq_zero fun k _ => by simp [hcj]
    have hmulR : (matUnit j j * offDiagGen F) r c = if r = j then offDiagGen F j c else 0 := by
      simp only [Matrix.mul_apply, matUnit]
      by_cases hrj : r = j
      · subst hrj
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [hkr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · rw [ite_eq_right hrj]
        exact Finset.sum_eq_zero fun k _ => by simp [hrj]
    rw [Matrix.sub_apply, hmulL, hmulR]
    by_cases hrj : r = j <;> by_cases hcj : c = j
    · subst hrj; subst hcj; simp [offDiagGen, hjj]
    · subst hrj
      simp only [ite_true, ite_eq_right hcj, zero_sub, offDiagGen, ite_eq_right (Ne.symm hcj)]
      have hsk := orth_diag_skew F hTr hOrth (Ne.symm hcj)
      linear_combination hsk
    · subst hcj
      simp [offDiagGen, hrj]
    · simp [hrj, hcj, hoff r c hrj hcj]
  refine ⟨hA_skew, hA_diag, fun ψ χ hψχ => ?_⟩
  have hψχ' : star ψ ⬝ᵥ χ = 0 := by
    have h := congrArg star hψχ
    simpa [dotProduct, star_sum, star_mul', mul_comm] using h
  rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, hψχ', zero_smul, Matrix.mulVec_zero, dotProduct_zero,
    dotProduct_smul, hψχ, smul_zero, sub_self]

private theorem orth_cocycle_phase_add {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hOrth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (G (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0)
    (hDiag : ∀ j : Fin M, G (matUnit j j) = 0)
    (α : Fin M → Fin M → ℝ)
    (hDiagα : ∀ j : Fin M, α j j = 0)
    (hSkew : ∀ j k : Fin M, α k j = -α j k)
    (hUnit : ∀ j k : Fin M, G (matUnit j k) = ((α j k : ℂ) * Complex.I) • matUnit j k)
    (j k l : Fin M) : α j k + α k l = α j l := by
  by_cases hjk : j = k
  · subst hjk; rw [hDiagα, zero_add]
  · by_cases hkl : k = l
    · subst hkl; rw [hDiagα, add_zero]
    · by_cases hjl : j = l
      · subst hjl; rw [hSkew k j, hDiagα]; ring
      · let ψ : Fin M → ℂ := Pi.single j 1 + Pi.single k 1 + Pi.single l 1
        let χ : Fin M → ℂ :=
          Pi.single j 1 + (-Complex.I) • Pi.single k 1 + (Complex.I - 1) • Pi.single l 1
        have horth : star χ ⬝ᵥ ψ = 0 := by
          simp only [χ, ψ, star_add, star_smul, star_sub, star_neg, star_one, Complex.star_def,
            Complex.conj_I, add_dotProduct, dotProduct_add, smul_dotProduct,
            star_single_dotProduct_single, ite_true, hjk, Ne.symm hjk, hkl, Ne.symm hkl, hjl,
            Ne.symm hjl, ite_false, smul_eq_mul]
          ring
        have hvec : Matrix.vecMulVec ψ (star ψ) =
            matUnit j j + matUnit k k + matUnit l l +
            matUnit j k + matUnit k j + matUnit j l + matUnit l j +
            matUnit k l + matUnit l k := by
          simp only [ψ, star_add, vecMulVec_add_left, vecMulVec_add_right, ← matUnit_eq_vecMulVec]
          abel
        have h0 := hOrth ψ χ horth
        rw [hvec, map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
          hDiag j, hDiag k, hDiag l, zero_add, zero_add, zero_add,
          hUnit j k, hUnit k j, hUnit j l, hUnit l j, hUnit k l, hUnit l k] at h0
        have heval : ∀ (a b : Fin M),
            star χ ⬝ᵥ (matUnit a b) *ᵥ χ = star (χ a) * χ b := fun a b => by
          rw [matUnit_eq_vecMulVec, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
            star_single_dotProduct]
          have hst : star χ ⬝ᵥ Pi.single a (1 : ℂ) = star (χ a) := by
            simp [dotProduct, Pi.single_apply]
          rw [hst, mul_comm]
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, heval] at h0
        have hχj : χ j = 1 := by simp [χ, hjk, hjl]
        have hχk : χ k = -Complex.I := by simp [χ, Ne.symm hjk, hkl]
        have hχl : χ l = Complex.I - 1 := by simp [χ, Ne.symm hjl, Ne.symm hkl]
        rw [hχj, hχk, hχl, hSkew j k, hSkew j l, hSkew k l] at h0
        have hre := congrArg Complex.re h0
        simp only [Complex.star_def, map_neg, map_sub, map_one, Complex.conj_I,
          Complex.ofReal_neg, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
        linarith

private theorem orth_cocycle_commutator {M : ℕ} [NeZero M]
    (F : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hHerm : ∀ X, F Xᴴ = (F X)ᴴ)
    (hTr : ∀ X, (F X).trace = 0)
    (hOrth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (F (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0) :
    ∃ (H : Matrix (Fin M) (Fin M) ℂ), H.IsHermitian ∧
      ∀ X : Matrix (Fin M) (Fin M) ℂ, F X = Complex.I • (H * X - X * H) := by
  let A : Matrix (Fin M) (Fin M) ℂ := offDiagGen F
  obtain ⟨hA_skew, hA_diag, hA_orth⟩ := orth_cocycle_offdiag_part F hHerm hTr hOrth
  let G : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ :=
    { toFun := fun X => F X - (A * X - X * A)
      map_add' := fun X Y => by rw [map_add, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X => by
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub] }
  have hG_herm : ∀ X, G Xᴴ = (G X)ᴴ := fun X => by
    change F Xᴴ - (A * Xᴴ - Xᴴ * A) = (F X - (A * X - X * A))ᴴ
    rw [hHerm X, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA_skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg]
    abel
  have hG_tr : ∀ X, (G X).trace = 0 := fun X => by
    change (F X - (A * X - X * A)).trace = 0
    rw [Matrix.trace_sub, hTr X, Matrix.trace_sub, Matrix.trace_mul_comm A X, sub_self, sub_zero]
  have hG_orth : ∀ (ψ χ : Fin M → ℂ), star χ ⬝ᵥ ψ = 0 →
      star χ ⬝ᵥ (G (Matrix.vecMulVec ψ (star ψ))) *ᵥ χ = 0 := fun ψ χ hψχ => by
    change star χ ⬝ᵥ (F (Matrix.vecMulVec ψ (star ψ)) -
      (A * Matrix.vecMulVec ψ (star ψ) - Matrix.vecMulVec ψ (star ψ) * A)) *ᵥ χ = 0
    rw [Matrix.sub_mulVec, dotProduct_sub, hOrth ψ χ hψχ, hA_orth ψ χ hψχ, sub_self]
  have hG_diag : ∀ j : Fin M, G (matUnit j j) = 0 := fun j => by
    change F (matUnit j j) - (A * matUnit j j - matUnit j j * A) = 0
    rw [hA_diag j, sub_self]
  let α : Fin M → Fin M → ℝ := fun j k => if j = k then 0 else ((G (matUnit j k)) j k).im
  have hG_unit : ∀ j k : Fin M, G (matUnit j k) = ((α j k : ℂ) * Complex.I) • matUnit j k := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; simp [α, hG_diag]
    · obtain ⟨a, ha⟩ := orth_zero_diag_unit_entry G hG_herm hG_tr hG_orth hG_diag hjk
      have hαa : α j k = a := by
        simp only [α, ite_eq_right hjk, ha, Matrix.smul_apply, matUnit, and_self, ite_true,
          smul_eq_mul, mul_one, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      rw [hαa, ha]
  have hα_skew : ∀ j k : Fin M, α k j = -α j k := fun j k => by
    have h1 := congrFun (congrFun (hG_herm (matUnit j k)) k) j
    rw [matUnit_conjTranspose, hG_unit k j, hG_unit j k] at h1
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, matUnit, and_self, ite_true,
      smul_eq_mul, mul_one, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I] at h1
    have him := congrArg Complex.im h1
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      Complex.neg_im, Complex.neg_re, mul_one, mul_zero, add_zero, neg_zero] at him
    linarith
  have hα_cocycle : ∀ j k l : Fin M, α j k + α k l = α j l :=
    orth_cocycle_phase_add G hG_orth hG_diag α (fun j => by simp [α]) hα_skew hG_unit
  let i0 : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
  let d : Fin M → ℝ := fun j => α j i0
  let H : Matrix (Fin M) (Fin M) ℂ := (-Complex.I) • A + Matrix.diagonal (fun j => (d j : ℂ))
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.diagonal_conjTranspose, hA_skew]
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg, smul_neg]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, A]
  refine ⟨H, hH_herm, fun X => ?_⟩
  rw [matrix_eq_sum_matUnit X, map_sum, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm Complex.I (X j k)]
  congr 1
  have hcomm : Complex.I • (H * matUnit j k - matUnit j k * H) =
      (A * matUnit j k - matUnit j k * A) + ((α j k : ℂ) * Complex.I) • matUnit j k := by
    have hIH : Complex.I • H = A + Matrix.diagonal (fun m => (d m : ℂ) * Complex.I) := by
      ext a b
      simp only [H, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      by_cases hab : a = b
      · subst hab; simp; linear_combination (-A a a) * hI
      · simp [hab]; linear_combination (-A a b) * hI
    have hd_comm : Matrix.diagonal (fun m => (d m : ℂ) * Complex.I) * matUnit j k -
        matUnit j k * Matrix.diagonal (fun m => (d m : ℂ) * Complex.I) =
        ((α j k : ℂ) * Complex.I) • matUnit j k := by
      have hαd : α j k = d j - d k := by
        have h1 := hα_cocycle j k i0
        linarith
      ext a b
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        matUnit, smul_eq_mul]
      by_cases hab : a = j ∧ b = k
      · rcases hab with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, mul_one, hαd, Complex.ofReal_sub]
        ring
      · simp [hab]
    rw [smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, hIH, Matrix.add_mul, Matrix.mul_add]
    calc A * matUnit j k + Matrix.diagonal (fun m => (d m : ℂ) * Complex.I) * matUnit j k -
          (matUnit j k * A + matUnit j k * Matrix.diagonal (fun m => (d m : ℂ) * Complex.I))
        = (A * matUnit j k - matUnit j k * A) +
            (Matrix.diagonal (fun m => (d m : ℂ) * Complex.I) * matUnit j k -
              matUnit j k * Matrix.diagonal (fun m => (d m : ℂ) * Complex.I)) := by abel
      _ = (A * matUnit j k - matUnit j k * A) + ((α j k : ℂ) * Complex.I) • matUnit j k := by
            rw [hd_comm]
  rw [hcomm, ← hG_unit j k]
  change F (matUnit j k) = (A * matUnit j k - matUnit j k * A) +
    (F (matUnit j k) - (A * matUnit j k - matUnit j k * A))
  abel

theorem quantum_motion_is_unitary {M : ℕ} [NeZero M] (φ : Motion (quantum (Fin M))) :
    ∃ (H : Matrix (Fin M) (Fin M) ℂ) (hH : H.IsHermitian),
      ∀ (t : ℝ) (ρ : (quantum (Fin M)).states),
        (φ.flow t ρ : Matrix (Fin M) (Fin M) ℂ) =
          hermitianUnitaryFlow H hH t * (ρ : Matrix (Fin M) (Fin M) ℂ) *
            (hermitianUnitaryFlow H hH t)ᴴ := by
  let W := selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)
  let E := Fin (Module.finrank ℝ W) → ℝ
  obtain ⟨eW, X, hX⟩ := motion_quantum_exists_generator φ
  let L : W →ₗ[ℝ] W := eW.symm.toLinearMap ∘ₗ X.toLinearMap ∘ₗ eW.toLinearMap
  obtain ⟨hTr, hOrth⟩ := complexifySelfAdjoint_props φ eW X hX
  obtain ⟨H, hH, hFH⟩ :=
    orth_cocycle_commutator (complexifySelfAdjoint L)
      (complexifySelfAdjoint_conjTranspose L) hTr hOrth
  refine ⟨H, hH, fun t ρ => ?_⟩
  let projE : Matrix (Fin M) (Fin M) ℂ →ₗ[ℝ] E :=
    { toFun := fun Z => eW ⟨matRe Z, matRe_isHermitian Z⟩
      map_add' := fun Z₁ Z₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext; ext a b
        simp [matRe, Matrix.conjTranspose_add]; ring
      map_smul' := fun r Z => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; ext a b
        simp only [matRe, Matrix.conjTranspose_smul, Submodule.coe_smul, Matrix.smul_apply,
          Matrix.add_apply, Complex.real_smul, smul_eq_mul, star_trivial]
        ring }
  have hprojE_herm : ∀ {Z : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.IsHermitian),
      projE Z = eW ⟨Z, hZ⟩ := fun {Z} hZ => by
    change eW ⟨matRe Z, matRe_isHermitian Z⟩ = eW ⟨Z, hZ⟩
    congr 1; apply Subtype.ext; ext a b
    simp only [matRe, Matrix.smul_apply, Matrix.add_apply, hZ.eq, smul_eq_mul]
    ring
  have hprojE_decomp : ∀ Z : Matrix (Fin M) (Fin M) ℂ,
      projE Z = ∑ a : Fin M, ∑ b : Fin M,
        ((Z a b).re • projE (matUnit a b) + (Z a b).im • projE (Complex.I • matUnit a b)) := by
    intro Z
    have hZ : Z = ∑ a : Fin M, ∑ b : Fin M,
        ((Z a b).re • matUnit a b + (Z a b).im • (Complex.I • matUnit a b)) := by
      nth_rw 1 [matrix_eq_sum_matUnit Z]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
      nth_rw 1 [← Complex.re_add_im (Z a b)]
      ring
    conv_lhs => rw [hZ]
    simp only [map_sum, map_add, map_smul]
  let gMat : ℝ → Matrix (Fin M) (Fin M) ℂ := fun s =>
    hermitianUnitaryFlow H hH s * ρ.val * (hermitianUnitaryFlow H hH s)ᴴ
  have hg_herm : ∀ s : ℝ, (gMat s).IsHermitian := fun s =>
    (ρ.property.1.mul_mul_conjTranspose_same (hermitianUnitaryFlow H hH s)).1
  let g : ℝ → E := fun s => projE (gMat s)
  have hg_eq : ∀ s : ℝ, g s = eW ⟨gMat s, hg_herm s⟩ := fun s => hprojE_herm (hg_herm s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (X (g s)) s := fun s => by
    have hUconj : ∀ i j : Fin M,
        HasDerivAt (fun u : ℝ => (hermitianUnitaryFlow H hH u)ᴴ i j)
          ((-(Complex.I • ((hermitianUnitaryFlow H hH s)ᴴ * H))) i j) s := fun i j => by
      have h1 : (fun u : ℝ => (hermitianUnitaryFlow H hH u)ᴴ i j) =
          fun u : ℝ => hermitianUnitaryFlow H hH (-u) i j :=
        funext fun u => congrFun (congrFun (hermitianUnitaryFlow_conjTranspose H hH u) i) j
      rw [h1]
      have h2 := (hasDerivAt_hermitianUnitaryFlow_entry H hH (-s) i j).scomp s (hasDerivAt_neg s)
      have hcomm : H * hermitianUnitaryFlow H hH (-s) =
          (hermitianUnitaryFlow H hH s)ᴴ * H := by
        rw [hermitianUnitaryFlow_conjTranspose]
        set V := (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
        set D1 : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
        set D2 : Matrix (Fin M) (Fin M) ℂ :=
          Matrix.diagonal (fun j : Fin M =>
            Complex.exp (((-s * hH.eigenvalues j : ℝ) : ℂ) * Complex.I))
        have hspec : H = V * D1 * Vᴴ := by
          have h := hH.spectral_theorem
          rwa [Unitary.conjStarAlgAut_apply] at h
        have hVV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
        calc H * hermitianUnitaryFlow H hH (-s)
            = (V * D1 * Vᴴ) * (V * D2 * Vᴴ) := congrArg₂ (· * ·) hspec rfl
          _ = V * (D1 * (Vᴴ * V) * D2) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (D1 * D2) * Vᴴ := by rw [hVV, Matrix.mul_one]
          _ = V * (D2 * D1) * Vᴴ := by
                rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                congr 2; congr 1; funext k; exact mul_comm _ _
          _ = V * (D2 * (Vᴴ * V) * D1) * Vᴴ := by rw [hVV, Matrix.mul_one]
          _ = (V * D2 * Vᴴ) * (V * D1 * Vᴴ) := by simp only [Matrix.mul_assoc]
          _ = hermitianUnitaryFlow H hH (-s) * H := congrArg₂ (· * ·) rfl hspec.symm
      rw [hcomm] at h2
      refine h2.congr_deriv ?_
      simp [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    have hmul : ∀ i j : Fin M,
        HasDerivAt (fun u : ℝ => gMat u i j)
          ((Complex.I • (H * gMat s - gMat s * H)) i j) s := fun i j => by
      have hg_entry : ∀ u : ℝ, gMat u i j =
          ∑ a : Fin M, ∑ b : Fin M,
            hermitianUnitaryFlow H hH u i a * (ρ.val a b * (hermitianUnitaryFlow H hH u)ᴴ b j) :=
        fun u => by
          simp only [gMat, Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hd_entry : (Complex.I • (H * gMat s - gMat s * H)) i j =
          ∑ a : Fin M, ∑ b : Fin M,
            ((Complex.I • (H * hermitianUnitaryFlow H hH s)) i a *
                (ρ.val a b * (hermitianUnitaryFlow H hH s)ᴴ b j) +
              hermitianUnitaryFlow H hH s i a *
                (ρ.val a b * (-(Complex.I • ((hermitianUnitaryFlow H hH s)ᴴ * H))) b j)) := by
        have h1 : Complex.I • (H * gMat s - gMat s * H) =
            (Complex.I • (H * hermitianUnitaryFlow H hH s)) * ρ.val *
                (hermitianUnitaryFlow H hH s)ᴴ +
            hermitianUnitaryFlow H hH s * ρ.val *
                (-(Complex.I • ((hermitianUnitaryFlow H hH s)ᴴ * H))) := by
          simp only [gMat, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_neg,
            Matrix.mul_assoc, sub_eq_add_neg]
        rw [h1, Matrix.add_apply]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        conv_lhs => arg 1; rw [Finset.sum_comm]
        conv_lhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hg_entry]
      rw [hd_entry]
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
      exact (hasDerivAt_hermitianUnitaryFlow_entry H hH s i a).mul
        ((hUconj b j).const_mul (ρ.val a b))
    let dMat : Matrix (Fin M) (Fin M) ℂ := Complex.I • (H * gMat s - gMat s * H)
    have hLg : (L ⟨gMat s, hg_herm s⟩).val = dMat := by
      rw [← complexifySelfAdjoint_herm L (hg_herm s), hFH (gMat s)]
    have hproj_dMat : projE dMat = X (g s) := by
      rw [← hLg, hprojE_herm (L ⟨gMat s, hg_herm s⟩).property, hg_eq s]
      change eW (eW.symm (X (eW ⟨gMat s, hg_herm s⟩))) = X (eW ⟨gMat s, hg_herm s⟩)
      exact eW.apply_symm_apply _
    rw [← hproj_dMat]
    have hg_sum : g = fun u => ∑ a : Fin M, ∑ b : Fin M,
        ((gMat u a b).re • projE (matUnit a b) +
          (gMat u a b).im • projE (Complex.I • matUnit a b)) :=
      funext fun u => hprojE_decomp (gMat u)
    rw [hg_sum, hprojE_decomp dMat]
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hmul a b)
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hmul a b)
    exact (hre.smul_const (projE (matUnit a b))).add
      (him.smul_const (projE (Complex.I • matUnit a b)))
  let h : ℝ → E := fun s => NormedSpace.exp ((-s) • X) (g s)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h 0 s := fun s => by
    have he1 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • X))
        (-(NormedSpace.exp ((-s) • X) * X)) s := by
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (-s)).scomp s (hasDerivAt_neg s)
      refine h1.congr_deriv ?_
      simp
    have h2 := he1.clm_apply (hg_deriv s)
    refine h2.congr_deriv ?_
    change -(NormedSpace.exp ((-s) • X) (X (g s))) + NormedSpace.exp ((-s) • X) (X (g s)) = 0
    exact neg_add_cancel _
  have hconst := is_const_of_deriv_eq_zero (fun s => (hh_deriv s).differentiableAt)
    (fun s => (hh_deriv s).deriv) t 0
  have hh0 : h 0 = eW ⟨ρ.val, ρ.property.1.1⟩ := by
    simp only [h, neg_zero, zero_smul, NormedSpace.exp_zero, hg_eq]
    change eW ⟨gMat 0, hg_herm 0⟩ = eW ⟨ρ.val, ρ.property.1.1⟩
    congr 1; apply Subtype.ext
    simp [gMat, hermitianUnitaryFlow_zero]
  rw [hh0] at hconst
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hinv : NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (by
      rw [neg_smul]; exact (Commute.refl _).neg_right), ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hfinalE : eW ⟨(φ.flow t ρ).val, (φ.flow t ρ).property.1.1⟩ = eW ⟨gMat t, hg_herm t⟩ := by
    rw [hX t ρ, ← hconst, ← hg_eq t]
    change (NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X)) (g t) = g t
    rw [hinv]
    rfl
  exact congrArg Subtype.val (eW.injective hfinalE)

end UnitaryFlowProof

private noncomputable def unitaryPairMotionFirst {M N : ℕ} [NeZero M] [NeZero N]
    (H : Matrix (Fin M) (Fin M) ℂ) (hH : H.IsHermitian) :
    Motion (quantum (Fin M × Fin N)) where
  flow t ρ :=
    let U := hermitianUnitaryFlow H hH t ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)
    ⟨U * ρ.val * Uᴴ, ρ.property.1.mul_mul_conjTranspose_same U, by
      have hU : Uᴴ * U = 1 := by
        simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, hermitianUnitaryFlow_conjTranspose_mul, Matrix.one_mul,
          Matrix.one_kronecker_one]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, ρ.property.2]⟩
  flow_zero ρ := Subtype.ext (by simp [hermitianUnitaryFlow_zero])
  flow_add s t ρ := Subtype.ext (by
    have hmul : (hermitianUnitaryFlow H hH (s + t) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) =
        (hermitianUnitaryFlow H hH s ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
        (hermitianUnitaryFlow H hH t ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [hermitianUnitaryFlow_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [hmul, Matrix.conjTranspose_mul, Matrix.mul_assoc])
  flow_mix t ρ σ a b ha hb hab := Subtype.ext (by
    simp only [StateSpace.mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul])
  continuous_yes q ρ := by
    simp only [q.yes_eq_trace]
    have hU : Continuous (fun t : ℝ =>
        hermitianUnitaryFlow H hH t ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.kroneckerMap_apply]
      have h1 : Continuous fun t : ℝ => hermitianUnitaryFlow H hH t i.1 j.1 :=
        continuous_pi_iff.1 (continuous_pi_iff.1 (continuous_hermitianUnitaryFlow H hH) i.1) j.1
      exact h1.mul continuous_const
    exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul
      ((hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose)))

private noncomputable def unitaryPairMotionSecond {M N : ℕ} [NeZero M] [NeZero N]
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) :
    Motion (quantum (Fin M × Fin N)) where
  flow t ρ :=
    let U := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ hermitianUnitaryFlow H hH t
    ⟨U * ρ.val * Uᴴ, ρ.property.1.mul_mul_conjTranspose_same U, by
      have hU : Uᴴ * U = 1 := by
        simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, hermitianUnitaryFlow_conjTranspose_mul, Matrix.one_mul,
          Matrix.one_kronecker_one]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, ρ.property.2]⟩
  flow_zero ρ := Subtype.ext (by simp [hermitianUnitaryFlow_zero])
  flow_add s t ρ := Subtype.ext (by
    have hmul : ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ hermitianUnitaryFlow H hH (s + t)) =
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ hermitianUnitaryFlow H hH s) *
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ hermitianUnitaryFlow H hH t) := by
      rw [hermitianUnitaryFlow_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [hmul, Matrix.conjTranspose_mul, Matrix.mul_assoc])
  flow_mix t ρ σ a b ha hb hab := Subtype.ext (by
    simp only [StateSpace.mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul])
  continuous_yes q ρ := by
    simp only [q.yes_eq_trace]
    have hU : Continuous (fun t : ℝ =>
        (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ hermitianUnitaryFlow H hH t) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.kroneckerMap_apply]
      have h1 : Continuous fun t : ℝ => hermitianUnitaryFlow H hH t i.2 j.2 :=
        continuous_pi_iff.1 (continuous_pi_iff.1 (continuous_hermitianUnitaryFlow H hH) i.2) j.2
      exact continuous_const.mul h1
    exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul
      ((hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose)))

theorem quantumTheory_pairExtendsMotion : quantumTheory.PairExtendsMotion := by
  constructor
  · intro M N _ _ φ
    let φ' : Motion (quantum (Fin M)) := φ
    obtain ⟨H, hH, hφ⟩ := quantum_motion_is_unitary φ'
    let e : SameStates (quantum (Fin M × Fin N)) (quantum (Fin (M * N))) :=
      quantumReindex finProdFinEquiv
    let Φpair := unitaryPairMotionFirst (N := N) H hH
    refine ⟨e.move Φpair, fun t ρ q r => ?_⟩
    let q' : Question (quantum (Fin M)) := q
    let r' : Question (quantum (Fin N)) := r
    let ρ' : (quantum (Fin (M * N))).states := ρ
    have hpull : (φ'.pull t q').effect =
        (hermitianUnitaryFlow H hH t)ᴴ * q'.effect * hermitianUnitaryFlow H hH t := by
      have hEff : IsEffect ((hermitianUnitaryFlow H hH t)ᴴ * q'.effect *
          hermitianUnitaryFlow H hH t) := by
        refine ⟨q'.effect_isEffect.1.conjTranspose_mul_mul_same _, ?_⟩
        have h2 := q'.effect_isEffect.2.conjTranspose_mul_mul_same (hermitianUnitaryFlow H hH t)
        rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          hermitianUnitaryFlow_conjTranspose_mul] at h2
      rw [← effect_effectQuestion hEff]
      congr 1
      ext σ
      simp only [Motion.pull, q'.yes_eq_trace, effectQuestion, hφ t σ]
      rw [← Matrix.mul_assoc q'.effect, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h1 : ((quantumPair (Fin M) (Fin N)).both q' r').yes
        (Φpair.flow t (e.toEquiv.symm ρ')) =
        ((quantumPair (Fin M) (Fin N)).both (φ'.pull t q') r').yes (e.toEquiv.symm ρ') := by
      change (((q'.effect ⊗ₖ r'.effect) *
          ((hermitianUnitaryFlow H hH t ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
            (e.toEquiv.symm ρ').val *
            (hermitianUnitaryFlow H hH t ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ)).trace).re =
        ((((φ'.pull t q').effect ⊗ₖ r'.effect) * (e.toEquiv.symm ρ').val).trace).re
      rw [hpull, ← Matrix.mul_assoc (q'.effect ⊗ₖ r'.effect), Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact (congrArg ((quantumPair (Fin M) (Fin N)).both q' r').yes
      (e.toEquiv.symm_apply_apply _)).trans h1
  · intro M N _ _ ψ
    let ψ' : Motion (quantum (Fin N)) := ψ
    obtain ⟨H, hH, hψ⟩ := quantum_motion_is_unitary ψ'
    let e : SameStates (quantum (Fin M × Fin N)) (quantum (Fin (M * N))) :=
      quantumReindex finProdFinEquiv
    let Ψpair := unitaryPairMotionSecond (M := M) H hH
    refine ⟨e.move Ψpair, fun t ρ q r => ?_⟩
    let q' : Question (quantum (Fin M)) := q
    let r' : Question (quantum (Fin N)) := r
    let ρ' : (quantum (Fin (M * N))).states := ρ
    have hpull : (ψ'.pull t r').effect =
        (hermitianUnitaryFlow H hH t)ᴴ * r'.effect * hermitianUnitaryFlow H hH t := by
      have hEff : IsEffect ((hermitianUnitaryFlow H hH t)ᴴ * r'.effect *
          hermitianUnitaryFlow H hH t) := by
        refine ⟨r'.effect_isEffect.1.conjTranspose_mul_mul_same _, ?_⟩
        have h2 := r'.effect_isEffect.2.conjTranspose_mul_mul_same (hermitianUnitaryFlow H hH t)
        rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          hermitianUnitaryFlow_conjTranspose_mul] at h2
      rw [← effect_effectQuestion hEff]
      congr 1
      ext σ
      simp only [Motion.pull, r'.yes_eq_trace, effectQuestion, hψ t σ]
      rw [← Matrix.mul_assoc r'.effect, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h1 : ((quantumPair (Fin M) (Fin N)).both q' r').yes
        (Ψpair.flow t (e.toEquiv.symm ρ')) =
        ((quantumPair (Fin M) (Fin N)).both q' (ψ'.pull t r')).yes (e.toEquiv.symm ρ') := by
      change (((q'.effect ⊗ₖ r'.effect) *
          (((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ hermitianUnitaryFlow H hH t) *
            (e.toEquiv.symm ρ').val *
            ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ hermitianUnitaryFlow H hH t)ᴴ)).trace).re =
        (((q'.effect ⊗ₖ (ψ'.pull t r').effect) * (e.toEquiv.symm ρ').val).trace).re
      rw [hpull, ← Matrix.mul_assoc (q'.effect ⊗ₖ r'.effect), Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact (congrArg ((quantumPair (Fin M) (Fin N)).both q' r').yes
      (e.toEquiv.symm_apply_apply _)).trans h1

theorem quantumTheory_turns_two :
    ∀ ω ω' : (quantumTheory.system 2).states,
      (quantumTheory.system 2).Pure ω → (quantumTheory.system 2).Pure ω' →
      ∃ (φ : Motion (quantumTheory.system 2)) (t : ℝ), φ.flow t ω = ω' := by
  intro ω ω' hω hω'
  obtain ⟨φ, _, t, ht, _⟩ := quantumTheory_moves.1 ω ω' hω hω'
  exact ⟨φ, t, ht⟩

theorem quantumTheory_states_isClosed (N : ℕ) [NeZero N] :
    IsClosed (quantumTheory.system N).states := by
  have heq : (quantum (Fin N)).states =
      {ρ : Matrix (Fin N) (Fin N) ℂ | ρᴴ = ρ} ∩
        (⋂ x : Fin N → ℂ, {ρ : Matrix (Fin N) (Fin N) ℂ | 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re}) ∩
        {ρ : Matrix (Fin N) (Fin N) ℂ | ρ.trace = 1} := by
    ext ρ
    simp only [quantum, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hP, htr⟩
      refine ⟨⟨hP.1.eq, fun x => ?_⟩, htr⟩
      exact (Complex.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 hP).2 x)).1
    · rintro ⟨⟨hH, hpos⟩, htr⟩
      refine ⟨posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun x => ?_⟩, htr⟩
      exact Complex.nonneg_iff.2 ⟨hpos x, (IsHermitian.im_star_dotProduct_mulVec_self hH x).symm⟩
  change IsClosed (quantum (Fin N)).states
  rw [heq]
  refine ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const (Complex.continuous_re.comp ?_))).inter
    (isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const)
  simp only [dotProduct, mulVec]
  refine continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  have hij : Continuous fun ρ : Matrix (Fin N) (Fin N) ℂ => ρ i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact hij.mul continuous_const

section QuantumWitnessInstantiation

open scoped Matrix.Norms.Elementwise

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
  have hcl : IsClosed (quantumTheory.system (2 ^ n)).states :=
    quantumTheory_states_isClosed (2 ^ n)
  exact ⟨levelTheory_pow_two_mState_equiv_fin_fun quantumTheory quantumTheory_ball
      quantumTheory_turns_two quantumTheory_moves.2.2 quantumTheory_pairAssoc
      quantumTheory_pairExtendsMotion n hcl,
    levelTheory_pow_two_sameStates_quantum quantumTheory quantumTheory_ball
      quantumTheory_turns_two quantumTheory_moves.2.2 quantumTheory_pairAssoc
      quantumTheory_pairExtendsMotion n hcl,
    levelTheory_pow_two_mState_equiv quantumTheory quantumTheory_ball
      quantumTheory_turns_two quantumTheory_moves.2.2 quantumTheory_pairAssoc
      quantumTheory_pairExtendsMotion n hcl⟩

end QuantumWitnessInstantiation

end QuantumWitnesses

assert_pure_kernel LevelTheory.PairAssoc
assert_pure_kernel LevelTheory.PairExtendsMotion
assert_pure_kernel ReadByNParts.snoc
assert_pure_kernel LevelTheory.readByNTwoLevel
assert_pure_kernel LevelTheory.readByNQubits
assert_pure_kernel hermitianUnitaryFlow

assert_pure_kernel LevelTheory.turnsFirst_of_turns_and_extends
assert_pure_kernel LevelTheory.turnsSecond_of_turns_and_extends
assert_pure_kernel LevelTheory.readByNQubits_turnsPart
assert_pure_kernel LevelTheory.readByNQubits_interactionGraphConnected
assert_pure_kernel LevelTheory.readByNQubits_isClosed_range_table
assert_pure_kernel levelTheory_pow_two_mState_equiv_fin_fun_of_isClosed
assert_pure_kernel levelTheory_pow_two_mState_equiv_fin_fun
assert_pure_kernel levelTheory_pow_two_sameStates_quantum_of_isClosed
assert_pure_kernel levelTheory_pow_two_sameStates_quantum
assert_pure_kernel levelTheory_pow_two_mState_equiv_of_isClosed
assert_pure_kernel levelTheory_pow_two_mState_equiv
assert_pure_kernel quantumTheory_pairAssoc
assert_pure_kernel quantum_motion_is_unitary
assert_pure_kernel quantumTheory_pairExtendsMotion
assert_pure_kernel quantumTheory_turns_two
assert_pure_kernel quantumTheory_states_isClosed
assert_pure_kernel quantumTheory_many_qubits_witness

assert_statement_coupled LevelTheory.turnsFirst_of_turns_and_extends
  [LevelTheory, LevelTheory.PairExtendsMotion, ReadByParts.TurnsFirst]
assert_statement_coupled LevelTheory.turnsSecond_of_turns_and_extends
  [LevelTheory, LevelTheory.PairExtendsMotion, ReadByParts.TurnsSecond]
assert_statement_coupled LevelTheory.readByNQubits_turnsPart
  [LevelTheory, LevelTheory.PairExtendsMotion, LevelTheory.readByNQubits,
    ReadByNParts.TurnsPart, ball]
assert_statement_coupled LevelTheory.readByNQubits_interactionGraphConnected
  [LevelTheory, LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, LevelTheory.readByNQubits,
    InteractionGraphConnected, ball]
assert_statement_coupled LevelTheory.readByNQubits_isClosed_range_table
  [LevelTheory, LevelTheory.readByNQubits, ReadByNParts.table, ball]
assert_statement_coupled levelTheory_pow_two_mState_equiv_fin_fun_of_isClosed
  [LevelTheory, LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, LevelTheory.readByNQubits,
    SameStates, ball, MState, QuantumEffect, nMStateMix, ballIsQubit, reflectY]
assert_statement_coupled levelTheory_pow_two_mState_equiv_fin_fun
  [LevelTheory, LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, LevelTheory.readByNQubits,
    SameStates, ball, MState, QuantumEffect, nMStateMix, ballIsQubit, reflectY]
assert_statement_coupled levelTheory_pow_two_sameStates_quantum_of_isClosed
  [LevelTheory, LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, LevelTheory.readByNQubits,
    SameStates, ball, quantum]
assert_statement_coupled levelTheory_pow_two_sameStates_quantum
  [LevelTheory, LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, SameStates, ball, quantum]
assert_statement_coupled levelTheory_pow_two_mState_equiv_of_isClosed
  [LevelTheory, LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, LevelTheory.readByNQubits,
    SameStates, ball, MState, QuantumEffect, nMStateMix]
assert_statement_coupled levelTheory_pow_two_mState_equiv
  [LevelTheory, LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, SameStates, ball, MState,
    QuantumEffect, nMStateMix]
assert_statement_coupled quantumTheory_pairAssoc
  [quantumTheory, LevelTheory.PairAssoc]
assert_statement_coupled quantum_motion_is_unitary
  [quantum, Motion, hermitianUnitaryFlow]
assert_statement_coupled quantumTheory_pairExtendsMotion
  [quantumTheory, LevelTheory.PairExtendsMotion]
assert_statement_coupled quantumTheory_turns_two
  [quantumTheory, StateSpace.Pure, Motion]
assert_statement_coupled quantumTheory_states_isClosed
  [quantumTheory, StateSpace.states]
assert_statement_coupled quantumTheory_many_qubits_witness
  [quantumTheory, quantumTheory_ball, LevelTheory.readByNQubits, SameStates, quantum, ball,
    MState, QuantumEffect, nMStateMix, ballIsQubit, reflectY]

end PhysProof.ItFromBit
