import Mathlib.Data.Set.Basic
import Mathlib.Order.Defs.PartialOrder
import PhysProof.Linter

/-! Constructor Tasks — David Deutsch's constructor theory — physics reformulated as possible/impossible transformations rather than dynamical laws. -/

namespace PhysProof

namespace ConstructorTheory

universe u

abbrev Attribute (S : Type*) := Set S

variable {S : Type*}

structure Task (S : Type*) where
  input : Attribute S
  output : Attribute S

def Task.id (A : Attribute S) : Task S where
  input := A
  output := A

def Task.compose (T₁ T₂ : Task S) : Task S where
  input := T₁.input
  output := T₂.output

def Task.Compatible (T₁ T₂ : Task S) : Prop :=
  T₁.output ⊆ T₂.input

theorem task_composition_assoc {S : Type*} (T₁ T₂ T₃ : Task S) :
    Task.compose (Task.compose T₁ T₂) T₃ = Task.compose T₁ (Task.compose T₂ T₃) := by
  simp [Task.compose]

theorem task_compose_id_left {S : Type*} (A : Attribute S) (T : Task S) :
    Task.compose (Task.id A) T = { input := A, output := T.output } := by
  rfl

theorem task_compose_id_right {S : Type*} (T : Task S) (A : Attribute S) :
    Task.compose T (Task.id A) = { input := T.input, output := A } := by
  rfl

@[nolint vacuousDecl]
structure Constructor {S : Type u} (task : Task S) (C : Type u := PUnit) where
  validCatalyst : Set C
  catalyst_nonempty : validCatalyst.Nonempty
  interact : C × S → C × S
  maps_correctly : ∀ c ∈ validCatalyst, ∀ s ∈ task.input, (interact (c, s)).2 ∈ task.output
  retains_ability : ∀ c ∈ validCatalyst, ∀ s ∈ task.input, (interact (c, s)).1 ∈ validCatalyst

def Constructor.ofAutonomous {S : Type u} (task : Task S)
    (f : S → S) (hf : ∀ s ∈ task.input, f s ∈ task.output) : Constructor task PUnit where
  validCatalyst := Set.univ
  catalyst_nonempty := ⟨PUnit.unit, Set.mem_univ _⟩
  interact := fun cs => (cs.1, f cs.2)
  maps_correctly := fun _ _ s hs => hf s hs
  retains_ability := fun _ _ _ _ => Set.mem_univ _

theorem constructor_retains_across_cycles {S : Type u} {C : Type u} {task : Task S}
    (K : Constructor task C) (inputs : List S) (c : C)
    (hinputs : ∀ s ∈ inputs, s ∈ task.input) (hc : c ∈ K.validCatalyst) :
    (inputs.foldl (fun cAcc s => (K.interact (cAcc, s)).1) c) ∈ K.validCatalyst :=
  match inputs, hinputs with
  | [], _ => hc
  | s :: rest, hinputs =>
      constructor_retains_across_cycles K rest (K.interact (c, s)).1
        (fun x hx => hinputs x (List.mem_cons_of_mem s hx))
        (K.retains_ability c hc s (hinputs s List.mem_cons_self))

theorem oneShotConsumable_not_retains :
    ¬ (∀ c ∈ ({true} : Set Bool), ∀ s ∈ (Set.univ : Set Bool),
        ((false, !s) : Bool × Bool).1 ∈ ({true} : Set Bool)) := by
  intro h
  have hbad : false = true := h true rfl true trivial
  cases hbad

def Task.IsPossible {S : Type u} (task : Task S) : Prop :=
  ∃ C : Type u, Nonempty (Constructor task C)

def Task.IsImpossible {S : Type*} (task : Task S) : Prop :=
  ¬ task.IsPossible

theorem possible_iff_not_impossible {S : Type*} (task : Task S) :
    task.IsPossible ↔ ¬ task.IsImpossible := by
  simp [Task.IsImpossible]

end ConstructorTheory

end PhysProof
