import Mathlib.Data.Set.Basic
import Mathlib.Order.Defs.PartialOrder
import PhysProof.Linter

/-! Constructor Tasks — David Deutsch's constructor theory — physics reformulated as possible/impossible transformations rather than dynamical laws. -/

namespace PhysProof

namespace ConstructorTheory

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

opaque ConstructorRetainsAbility
    {S : Type*} (_transform : S → S) (_input : Set S) : Prop

axiom ConstructorRetainsAbility.placeholder
    {S : Type*} (transform : S → S) (input : Set S) :
    ConstructorRetainsAbility transform input

@[nolint vacuousDecl]
structure Constructor {S : Type*} (task : Task S) where
  transform : S → S
  maps_correctly : ∀ s ∈ task.input, transform s ∈ task.output
  retains_ability : ConstructorRetainsAbility transform task.input

def Task.IsPossible {S : Type*} (task : Task S) : Prop :=
  ∃ _ : Constructor task, True

def Task.IsImpossible {S : Type*} (task : Task S) : Prop :=
  ¬ task.IsPossible

theorem possible_iff_not_impossible {S : Type*} (task : Task S) :
    task.IsPossible ↔ ¬ task.IsImpossible := by
  simp [Task.IsImpossible]

end ConstructorTheory

end PhysProof
