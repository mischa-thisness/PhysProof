import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Living Network (add, retract, no circular support) — Slide 24 of Tao's Math 2.0 lecture: a network of results that can be updated by adding or removing results. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

variable {R : Type*}

inductive Supported (deps : R → Set R) (A : Set R) : R → Prop
  | intro {r : R} : r ∈ A → (∀ d ∈ deps r, Supported deps A d) → Supported deps A r

def DependsOn (deps : R → Set R) (r d : R) : Prop := d ∈ deps r

theorem Supported.mono {deps : R → Set R} {A A' : Set R} (h : A ⊆ A') {r : R}
    (hs : Supported deps A r) : Supported deps A' r := by
  induction hs with
  | intro hr _ ih => exact .intro (h hr) ih

theorem retraction_local {deps : R → Set R} {A : Set R} {x r : R}
    (hs : Supported deps A r) :
    ¬ Supported deps (A \ {x}) r → Relation.ReflTransGen (DependsOn deps) r x := by
  induction hs with
  | @intro r hr _ ih =>
    intro hn
    by_cases hrx : r = x
    · rw [hrx]
    · have hbad : ∃ d ∈ deps r, ¬ Supported deps (A \ {x}) d := by
        by_contra hall
        apply hn
        refine .intro ⟨hr, hrx⟩ ?_
        intro d hd
        by_contra hnd
        exact hall ⟨d, hd, hnd⟩
      obtain ⟨d, hd, hnd⟩ := hbad
      exact Relation.ReflTransGen.head hd (ih d hd hnd)

theorem supported_after_retraction {deps : R → Set R} {A : Set R} {x r : R}
    (hs : Supported deps A r) (hind : ¬ Relation.ReflTransGen (DependsOn deps) r x) :
    Supported deps (A \ {x}) r := by
  by_contra hn
  exact hind (retraction_local hs hn)

theorem retraction_kills_dependents {deps : R → Set R} {A : Set R} {x r : R}
    (hdep : Relation.ReflTransGen (DependsOn deps) r x) :
    ¬ Supported deps (A \ {x}) r := by
  induction hdep using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hs
    cases hs with
    | intro hx _ => exact hx.2 (Set.mem_singleton x)
  | head hrd _ ih =>
    intro hs
    cases hs with
    | intro _ hall => exact ih (hall _ hrd)

theorem retraction_iff {deps : R → Set R} {A : Set R} {x r : R}
    (hs : Supported deps A r) :
    ¬ Supported deps (A \ {x}) r ↔ Relation.ReflTransGen (DependsOn deps) r x :=
  ⟨retraction_local hs, retraction_kills_dependents⟩

theorem supported_diff_iff {deps : R → Set R} {A : Set R} {x r : R} :
    Supported deps (A \ {x}) r ↔
      Supported deps A r ∧ ¬ Relation.ReflTransGen (DependsOn deps) r x :=
  ⟨fun h => ⟨h.mono (fun y (hy : y ∈ A \ {x}) => hy.1),
      fun hdep => retraction_kills_dependents hdep h⟩,
   fun h => supported_after_retraction h.1 h.2⟩

theorem Supported.acc {deps : R → Set R} {A : Set R} {r : R} (hs : Supported deps A r) :
    Acc (fun d r => DependsOn deps r d) r := by
  induction hs with
  | intro _ _ ih => exact Acc.intro _ (fun d hd => ih d hd)

theorem acc_not_self {β : Type*} {rel : β → β → Prop} {a : β} (h : Acc rel a) : ¬ rel a a := by
  induction h with
  | intro x _ ih => exact fun hxx => ih x hxx hxx

theorem no_circular_support {deps : R → Set R} {A : Set R} {r : R}
    (hcyc : Relation.TransGen (fun d r => DependsOn deps r d) r r) : ¬ Supported deps A r :=
  fun hs => acc_not_self hs.acc.transGen hcyc

def loopDeps : Bool → Set Bool := fun b => {!b}

example : ∀ b, ¬ Supported loopDeps Set.univ b := by
  intro b
  apply no_circular_support
  exact Relation.TransGen.tail
    (Relation.TransGen.single (show DependsOn loopDeps (!b) b by simp [DependsOn, loopDeps]))
    (show DependsOn loopDeps b (!b) by simp [DependsOn, loopDeps])

def groundedLoopDeps : Fin 3 → Set (Fin 3) := fun i =>
  if i = 0 then {1, 2} else if i = 1 then {0, 2} else ∅

example : Supported groundedLoopDeps Set.univ 2 ∧
    ¬ Supported groundedLoopDeps Set.univ 0 ∧ ¬ Supported groundedLoopDeps Set.univ 1 := by
  have h01 : DependsOn groundedLoopDeps 0 1 := by simp [DependsOn, groundedLoopDeps]
  have h10 : DependsOn groundedLoopDeps 1 0 := by simp [DependsOn, groundedLoopDeps]
  refine ⟨.intro trivial (fun d hd => by simp [groundedLoopDeps] at hd), ?_, ?_⟩
  · exact no_circular_support (Relation.TransGen.tail (Relation.TransGen.single h10) h01)
  · exact no_circular_support (Relation.TransGen.tail (Relation.TransGen.single h01) h10)

def chainDeps : Bool → Set Bool := fun b => if b then {false} else ∅

example : Supported chainDeps Set.univ true := by
  refine .intro trivial (fun d hd => ?_)
  have hd' : d = false := by simpa [chainDeps] using hd
  rw [hd']
  exact .intro trivial (fun e he => by simp [chainDeps] at he)

example : ¬ Supported chainDeps (Set.univ \ {false}) true :=
  retraction_kills_dependents
    (Relation.ReflTransGen.single (show DependsOn chainDeps true false by simp [DependsOn, chainDeps]))

example : Supported chainDeps (Set.univ \ {true}) false := by
  refine supported_diff_iff.2 ⟨.intro trivial (fun e he => by simp [chainDeps] at he), ?_⟩
  intro hdep
  rcases Relation.ReflTransGen.cases_head hdep with h | ⟨c, hc, _⟩
  · exact Bool.false_ne_true h
  · simp [DependsOn, chainDeps] at hc

end PhysProof.ProofEconomy

namespace PhysProof.ProofEconomy
assert_no_sorry Supported.mono
assert_no_sorry retraction_local
assert_no_sorry supported_after_retraction
assert_no_sorry retraction_kills_dependents
assert_no_sorry retraction_iff
assert_no_sorry supported_diff_iff
assert_no_sorry Supported.acc
assert_no_sorry acc_not_self
assert_no_sorry no_circular_support
assert_pure_kernel Supported.mono
assert_pure_kernel retraction_local
assert_pure_kernel supported_after_retraction
assert_pure_kernel retraction_kills_dependents
assert_pure_kernel retraction_iff
assert_pure_kernel supported_diff_iff
assert_pure_kernel Supported.acc
assert_pure_kernel acc_not_self
assert_pure_kernel no_circular_support
end PhysProof.ProofEconomy
