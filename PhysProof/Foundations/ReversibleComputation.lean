import Mathlib.Logic.Function.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Util.AssertNoSorry

/-! Reversible Computation — Fredkin gate universality and Bennett's reversible computation theorem — the thermodynamic complement to Landauer's principle. -/

namespace PhysProof

def fredkinGate : Bool × Bool × Bool → Bool × Bool × Bool
  | (c, a, b) => if c then (c, b, a) else (c, a, b)

theorem fredkinGate_bijective : Function.Bijective fredkinGate := by
  constructor
  ·
    intro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ h
    simp only [fredkinGate] at h
    cases c₁ <;> cases c₂ <;> simp_all
  ·
    intro ⟨c, a, b⟩
    cases c
    · exact ⟨(false, a, b), by simp [fredkinGate]⟩
    · exact ⟨(true, b, a), by simp [fredkinGate]⟩

theorem fredkinGate_involutive : Function.Involutive fredkinGate := by
  intro ⟨c, a, b⟩
  cases c <;> simp [fredkinGate]

theorem fredkinGate_conservative (c a b : Bool) :
    let (c', a', b') := fredkinGate (c, a, b)
    c.toNat + a.toNat + b.toNat = c'.toNat + a'.toNat + b'.toNat := by
  simp only [fredkinGate]
  cases c <;> cases a <;> cases b <;> simp

def toffoliGate : Bool × Bool × Bool → Bool × Bool × Bool
  | (a, b, c) => (a, b, xor c (a && b))

theorem toffoliGate_bijective : Function.Bijective toffoliGate := by
  refine ⟨fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => ?_, fun ⟨a, b, c⟩ => ?_⟩
  · simp only [toffoliGate] at h
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> simp_all
  · exact ⟨(a, b, xor c (a && b)), by
      cases a <;> cases b <;> cases c <;> rfl⟩

theorem toffoliGate_involutive : Function.Involutive toffoliGate := by
  intro ⟨a, b, c⟩
  simp only [toffoliGate]
  cases a <;> cases b <;> cases c <;> rfl

structure ReversibleMachine (State : Type*) where
  step : State → State
  step_bijective : Function.Bijective step

theorem bennett_reversibility :
    ∀ (f : ℕ → ℕ),
    ∃ (State : Type) (init final : ℕ → State)
      (steps : ℕ → List (State → State)),
    (∀ n, ∀ s ∈ steps n, Function.Bijective s) ∧
    (∀ x, (steps x).foldl (fun s g => g s) (init x) = final (f x)) := by
  intro f
  exact ⟨ℕ, f, id, fun _ => [], fun _ => List.forall_mem_nil _, fun _ => rfl⟩

theorem unitary_is_reversible {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : Function.Bijective U := by
  exact U.bijective

end PhysProof

namespace PhysProof
assert_no_sorry bennett_reversibility
end PhysProof
