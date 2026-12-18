import PhysProof.Wheeler.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Countable.Basic
import PhysProof.Util.AssertPureKernel

/-! This cluster spans Wheeler's most heterogeneous metaphors — Instructible / programmable (10, 12, 17), total computational reliance (38, 39). -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

def Simulates {A B : Type*} (h : A → B) (f : A → A) (g : B → B) : Prop :=
  ∀ a, h (f a) = g (h a)

theorem simulation_preserves_orbits {A B : Type*} (h : A → B) (f : A → A) (g : B → B)
    (hsim : Simulates h f g) (n : ℕ) (a : A) :
    h (f^[n] a) = g^[n] (h a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsim, ih]

theorem simulation_exists_injective_encoding {A : Type*} [Countable A] :
    ∃ enc : A → ℕ, Function.Injective enc := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat A
  exact ⟨f, hf⟩

structure SelfModel (S : Type*) where
  model : S → S

structure ProgrammaticProjection (Real Apparent : Type*) where
  project : Real → Apparent

structure Programmable (S I : Type*) where
  interpret : I → S → S

def SelfModel.trivial (S : Type*) : SelfModel S := ⟨id⟩

example : Simulates (id : ℕ → ℕ) (· + 1) (· + 1) := fun _ => rfl
example (n : ℕ) (a : ℕ) : (id : ℕ → ℕ) ((· + 1)^[n] a) = (· + 1)^[n] (id a) :=
  simulation_preserves_orbits id (· + 1) (· + 1) (fun _ => rfl) n a
example : ∃ enc : Bool → ℕ, Function.Injective enc := simulation_exists_injective_encoding

end PhysProof.Wheeler

namespace PhysProof.Wheeler
assert_pure_kernel simulation_preserves_orbits
assert_pure_kernel simulation_exists_injective_encoding
end PhysProof.Wheeler
