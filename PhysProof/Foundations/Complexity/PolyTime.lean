import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! P and NP over Mathlib's TM2 (P ⊆ NP) — `P` and `NP` over Mathlib's multi-stack Turing-machine model, the inclusion `P ⊆ NP`, the equivalence `NP ⊆ P ↔ P = NP`. -/

set_option linter.style.longLine false

namespace PhysProof.Complexity

abbrev DecisionProblem := List Bool → Bool

def InP (L : DecisionProblem) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun b : Bool => [b]) L)

def InNP (L : DecisionProblem) : Prop :=
  ∃ (p : Polynomial ℕ) (V : DecisionProblem), InP V ∧
    ∀ x, L x = true ↔ ∃ u : List Bool, u.length = p.eval x.length ∧ V (x ++ u) = true

theorem InP.toInNP {L : DecisionProblem} (h : InP L) : InNP L := by
  refine ⟨0, L, h, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, by simpa using hx⟩
  · rintro ⟨u, hu, hV⟩
    simp only [Polynomial.eval_zero, List.length_eq_zero_iff] at hu
    subst hu
    simpa using hV

theorem p_subset_np : ∀ L : DecisionProblem, InP L → InNP L := fun _ h => h.toInNP

theorem p_eq_np_iff :
    (∀ L : DecisionProblem, InNP L → InP L) ↔ (∀ L : DecisionProblem, InP L ↔ InNP L) :=
  ⟨fun h L => ⟨p_subset_np L, h L⟩, fun h L hL => (h L).2 hL⟩

def PNeNP : Prop := ∃ L : DecisionProblem, InNP L ∧ ¬ InP L

theorem pNeNP_iff : PNeNP ↔ ¬ (∀ L : DecisionProblem, InNP L → InP L) := by
  constructor
  · rintro ⟨L, hNP, hP⟩ h
    exact hP (h L hNP)
  · intro h
    by_contra hne
    apply h
    intro L hL
    by_contra hP
    exact hne ⟨L, hL, hP⟩

def constTrueMachine : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := fun _ =>
    Turing.TM2.Stmt.peek false (fun _ h => h.isNone)
      (Turing.TM2.Stmt.branch (fun v => v)
        (Turing.TM2.Stmt.push true (fun _ => true)
          (Turing.TM2.Stmt.load (fun _ => false) Turing.TM2.Stmt.halt))
        (Turing.TM2.Stmt.pop false (fun v _ => v) (Turing.TM2.Stmt.goto (fun _ => ()))))

def inStacks (l : List Bool) : ∀ k : Bool, List (constTrueMachine.Γ k) :=
  fun k => bif k then [] else l

def outStacks : ∀ k : Bool, List (constTrueMachine.Γ k) :=
  fun k => bif k then [true] else []

theorem flip_bind_some {σ : Type} (f : σ → Option σ) (c : σ) :
    flip bind f (some c) = f c := rfl

theorem constTrue_step_cons (b : Bool) (l : List Bool) :
    constTrueMachine.step ⟨some (), false, inStacks (b :: l)⟩ =
      some ⟨some (), false, inStacks l⟩ := by
  change some (Turing.TM2.Cfg.mk (some ()) false _) = some (Turing.TM2.Cfg.mk (some ()) false _)
  congr 2
  funext k
  cases k <;> rfl

theorem constTrue_step_nil :
    constTrueMachine.step ⟨some (), false, inStacks []⟩ =
      some ⟨none, false, outStacks⟩ := by
  change some (Turing.TM2.Cfg.mk none false _) = some (Turing.TM2.Cfg.mk none false _)
  congr 2
  funext k
  cases k <;> rfl

theorem constTrue_iter (l : List Bool) :
    (flip bind constTrueMachine.step)^[l.length + 1]
      (some ⟨some (), false, inStacks l⟩) = some ⟨none, false, outStacks⟩ := by
  induction l with
  | nil =>
    erw [Function.iterate_succ_apply, flip_bind_some, constTrue_step_nil]
    rfl
  | cons b l ih =>
    erw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, constTrue_step_cons]
    exact ih

theorem initList_constTrue (l : List Bool) :
    Turing.initList constTrueMachine l = ⟨some (), false, inStacks l⟩ := by
  change Turing.TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k <;> rfl

theorem haltList_constTrue :
    Turing.haltList constTrueMachine [true] = ⟨none, false, outStacks⟩ := by
  change Turing.TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k <;> rfl

theorem map_refl_invFun_in (x : List Bool) :
    (List.map (Equiv.refl Bool).invFun x :
      List (constTrueMachine.Γ constTrueMachine.k₀)) = x := by
  change (List.map (id : Bool → Bool) x : List Bool) = x
  exact List.map_id x

theorem map_refl_invFun_out :
    (List.map (Equiv.refl Bool).invFun [true] :
      List (constTrueMachine.Γ constTrueMachine.k₁)) = [true] := rfl

noncomputable def constTrueComputable :
    Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun b : Bool => [b])
      (fun _ : List Bool => true) where
  tm := constTrueMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun x := by
    refine
      { steps := x.length + 1
        evals_in_steps := ?_
        steps_le_m := ?_ }
    · change (flip bind constTrueMachine.step)^[x.length + 1]
          (some (Turing.initList constTrueMachine (List.map (Equiv.refl Bool).invFun x))) =
        some (Turing.haltList constTrueMachine (List.map (Equiv.refl Bool).invFun [true]))
      rw [map_refl_invFun_in, map_refl_invFun_out, initList_constTrue, constTrue_iter]
      exact (congrArg some haltList_constTrue).symm
    · simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

theorem inP_const_true : InP (fun _ : List Bool => true) := ⟨constTrueComputable⟩

theorem inNP_const_true : InNP (fun _ : List Bool => true) := inP_const_true.toInNP

example : InP (fun _ => true) := inP_const_true

example : InNP (fun _ => true) := inNP_const_true

example : PNeNP ↔ ¬ (∀ L : DecisionProblem, InNP L → InP L) := pNeNP_iff

example : (Polynomial.X + 1 : Polynomial ℕ).eval 5 = 6 := by simp

example : (0 : Polynomial ℕ).eval 7 = 0 := by simp

example : constTrueMachine.step ⟨some (), false, inStacks [true, false]⟩ =
    some ⟨some (), false, inStacks [false]⟩ := constTrue_step_cons true [false]

example : constTrueMachine.step ⟨some (), false, inStacks []⟩ =
    some ⟨none, false, outStacks⟩ := constTrue_step_nil

example : (flip bind constTrueMachine.step)^[3]
    (some ⟨some (), false, inStacks [true, false]⟩) = some ⟨none, false, outStacks⟩ :=
  constTrue_iter [true, false]

example (p : Polynomial ℕ) (x u : List Bool) (hu : u.length = p.eval x.length) :
    (x ++ u).length = x.length + p.eval x.length := by
  simp [hu]

example (p : Polynomial ℕ) (x : List Bool) :
    ¬ ∃ u : List Bool, u.length = p.eval x.length ∧ (fun _ : List Bool => false) (x ++ u) = true := by
  rintro ⟨u, _, hV⟩
  simp at hV

end PhysProof.Complexity

namespace PhysProof.Complexity
assert_no_sorry DecisionProblem
assert_no_sorry InP
assert_no_sorry InNP
assert_no_sorry InP.toInNP
assert_no_sorry p_subset_np
assert_no_sorry p_eq_np_iff
assert_no_sorry PNeNP
assert_no_sorry pNeNP_iff
assert_no_sorry constTrueMachine
assert_no_sorry inStacks
assert_no_sorry outStacks
assert_no_sorry flip_bind_some
assert_no_sorry constTrue_step_cons
assert_no_sorry constTrue_step_nil
assert_no_sorry constTrue_iter
assert_no_sorry initList_constTrue
assert_no_sorry haltList_constTrue
assert_no_sorry map_refl_invFun_in
assert_no_sorry map_refl_invFun_out
assert_no_sorry constTrueComputable
assert_no_sorry inP_const_true
assert_no_sorry inNP_const_true
assert_pure_kernel DecisionProblem
assert_pure_kernel InP
assert_pure_kernel InNP
assert_pure_kernel InP.toInNP
assert_pure_kernel p_subset_np
assert_pure_kernel p_eq_np_iff
assert_pure_kernel PNeNP
assert_pure_kernel pNeNP_iff
assert_pure_kernel constTrueMachine
assert_pure_kernel inStacks
assert_pure_kernel outStacks
assert_pure_kernel flip_bind_some
assert_pure_kernel constTrue_step_cons
assert_pure_kernel constTrue_step_nil
assert_pure_kernel constTrue_iter
assert_pure_kernel initList_constTrue
assert_pure_kernel haltList_constTrue
assert_pure_kernel map_refl_invFun_in
assert_pure_kernel map_refl_invFun_out
assert_pure_kernel constTrueComputable
assert_pure_kernel inP_const_true
assert_pure_kernel inNP_const_true
end PhysProof.Complexity
