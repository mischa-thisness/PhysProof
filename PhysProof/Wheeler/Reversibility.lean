import PhysProof.Wheeler.Basic
import PhysProof.Foundations.ReversibleComputation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Basic
import PhysProof.Util.AssertPureKernel

/-! Wheeler's mechanism metaphors — The universe may be "mechanical … deterministic, knowable, predictable, … reversible" (16). -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

theorem finite_reversible_trichotomy {S : Type*} [Finite S] (f : S → S) :
    (Function.Injective f ↔ Function.Bijective f) ∧
    (Function.Surjective f ↔ Function.Bijective f) :=
  ⟨⟨fun h => ⟨h, (Finite.injective_iff_surjective).mp h⟩, fun h => h.injective⟩,
   ⟨fun h => ⟨(Finite.injective_iff_surjective).mpr h, h⟩, fun h => h.surjective⟩⟩

theorem fredkin_reversible : Function.Bijective fredkinGate := fredkinGate_bijective

theorem toffoli_reversible : Function.Bijective toffoliGate := toffoliGate_bijective

theorem fredkin_surjective_via_trichotomy : Function.Surjective fredkinGate :=
  (finite_reversible_trichotomy fredkinGate).2.mpr fredkin_reversible

def asyncStep {ι : Type*} [DecidableEq ι] {S : Type*}
    (f : ι → S → S) (i : ι) (s : ι → S) : ι → S :=
  fun j => if j = i then f i (s i) else s j

theorem asyncStep_eq_of_ne {ι : Type*} [DecidableEq ι] {S : Type*}
    (f : ι → S → S) (i j : ι) (s : ι → S) (h : j ≠ i) :
    asyncStep f i s j = s j := by
  simp [asyncStep, h]

def NondetStep (S : Type*) : Type _ := S → S → Prop

def Deterministic {S : Type*} (R : NondetStep S) : Prop :=
  ∀ a b c, R a b → R a c → b = c

def funRel {S : Type*} (f : S → S) : NondetStep S := fun a b => f a = b

theorem funRel_deterministic {S : Type*} (f : S → S) : Deterministic (funRel f) := by
  intro a b c hb hc
  exact hb.symm.trans hc

example : Function.Surjective toffoliGate :=
  (finite_reversible_trichotomy toffoliGate).2.mpr toffoli_reversible
example : Deterministic (funRel (fun b : Bool => !b)) := funRel_deterministic _

end PhysProof.Wheeler

namespace PhysProof.Wheeler
assert_pure_kernel finite_reversible_trichotomy
assert_pure_kernel fredkin_surjective_via_trichotomy
assert_pure_kernel asyncStep_eq_of_ne
assert_pure_kernel funRel_deterministic
end PhysProof.Wheeler
