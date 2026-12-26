import Mathlib.Logic.Function.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic
import PhysProof.Util.AssertPureKernel

/-! Reversible Gates — Fredkin and Toffoli gates are bijective and self-inverse, and Fredkin keeps the number of ones; universality is not proved, and compute-copy-uncompute is in BennettReversibility. -/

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

theorem unitary_is_reversible {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : Function.Bijective U := by
  exact U.bijective

assert_pure_kernel fredkinGate_bijective
assert_pure_kernel fredkinGate_involutive
assert_pure_kernel fredkinGate_conservative
assert_pure_kernel toffoliGate_bijective
assert_pure_kernel toffoliGate_involutive
assert_pure_kernel unitary_is_reversible

end PhysProof
