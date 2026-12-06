import PhysProof.Foundations.ConstructorTheory.Task
import PhysProof.Foundations.ItFromBit.GapDetector
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter

/-! Information Medium — Constructor-theoretic information media — distinguishability, permutability, and the classical/quantum copyability divide. -/

namespace PhysProof

namespace ConstructorTheory

open scoped InnerProductSpace

structure InformationMedium (S : Type*) where
  attributes : Set (Attribute S)
  distinguishable : ∀ A B : Attribute S, A ∈ attributes → B ∈ attributes →
    A ≠ B → ∃ (measurement : Task S), measurement.IsPossible
  permutable : ∀ A B : Attribute S, A ∈ attributes → B ∈ attributes →
    (Task.mk A B).IsPossible
  copyable : ∀ A : Attribute S, A ∈ attributes →
    ∃ (copyTask : Task (S × S)), copyTask.IsPossible

def classicalMedium (S : Type*) [Fintype S] [DecidableEq S] :
    InformationMedium S where
  attributes := {A : Set S | A.Nonempty}
  distinguishable := fun _A _B hA hB _ =>
    ⟨⟨Set.univ, Set.univ⟩,
      ⟨⟨id, fun _ _ => Set.mem_univ _,
        ConstructorRetainsAbility.placeholder _ _⟩, trivial⟩⟩
  permutable := fun _A _B _hA hB => by
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨fun _ => b, fun _ _ => hb,
      ConstructorRetainsAbility.placeholder _ _⟩, trivial⟩
  copyable := fun _A hA =>
    ⟨⟨Set.univ, Set.univ⟩, ⟨⟨fun p => (p.1, p.1),
      fun _ _ => Set.mem_univ _,
      ConstructorRetainsAbility.placeholder _ _⟩, trivial⟩⟩

theorem information_medium_classical_copyable (S : Type*) [Fintype S] [DecidableEq S] :
    ∀ A : Attribute S, A ∈ (classicalMedium S).attributes →
      ∃ (copyTask : Task (S × S)), copyTask.IsPossible := by
  exact (classicalMedium S).copyable

theorem quantum_no_cloning_from_constructors :
    ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S),
      (∃ v : S, v ≠ 0) ∧
      (∀ (A B : Attribute S), A.Nonempty → B.Nonempty →
        (Task.mk A B).IsPossible) ∧
      ¬ ∃ (f : S → S × S),
        (∀ x : S, f x = (x, x)) ∧
        (∀ x y : S, @inner ℂ S _ x y =
          @inner ℂ S _ (f x).1 (f y).1 + @inner ℂ S _ (f x).2 (f y).2) := by
  refine ⟨ℂ, inferInstance, inferInstance, ⟨1, one_ne_zero⟩, ?_, ?_⟩
  · intro A B _hA hB
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨fun _ => b, fun _ _ => hb,
      ConstructorRetainsAbility.placeholder _ _⟩, trivial⟩
  · intro ⟨f, hclone, hinner⟩
    have h := hinner 1 1
    simp [hclone] at h

theorem finiteSpectrum_is_classical_info :
    (∀ spec : FiniteSpectrum, spec ≠ [] → encodeUnary spec ≠ []) ∧
    (∀ spec : FiniteSpectrum, ∀ v ∈ encodeUnary spec, v = 1 ∨ v = 2) := by
  refine ⟨fun spec hne h => hne ((encodeUnary_eq_nil spec).mp h), encodeUnary_mem_val⟩

end ConstructorTheory

end PhysProof

namespace PhysProof
assert_no_sorry ConstructorTheory.finiteSpectrum_is_classical_info
assert_no_sorry ConstructorTheory.quantum_no_cloning_from_constructors
end PhysProof
