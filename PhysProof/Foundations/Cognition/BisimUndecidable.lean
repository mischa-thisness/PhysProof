import Mathlib.Computability.Halting
import Mathlib.Util.AssertNoSorry

/-! The side-by-side claim, kernel-checked — Behavioral equivalence of architecture programs to any fixed target is not a computable predicate. -/

namespace PhysProof

namespace Cognition

abbrev ADLProgram : Type := Nat.Partrec.Code

def Bisimilar (a b : ADLProgram) : Prop :=
  a.eval = b.eval

theorem bisimilar_refl (a : ADLProgram) : Bisimilar a a := rfl

theorem bisimilar_symm {a b : ADLProgram} (h : Bisimilar a b) :
    Bisimilar b a := h.symm

theorem bisimilar_trans {a b c : ADLProgram} (hab : Bisimilar a b)
    (hbc : Bisimilar b c) : Bisimilar a c := hab.trans hbc

theorem cogarch_bisim_undecidable (a₀ : ADLProgram) :
    ¬ComputablePred fun a : ADLProgram => Bisimilar a a₀ := by
  intro h
  have hext : ∀ cf cg : Nat.Partrec.Code, cf.eval = cg.eval →
      (cf ∈ {c : Nat.Partrec.Code | c.eval = a₀.eval}
        ↔ cg ∈ {c : Nat.Partrec.Code | c.eval = a₀.eval}) := by
    intro cf cg hfg
    simp only [Set.mem_setOf_eq, hfg]
  have hdis := (ComputablePred.rice₂ {c : Nat.Partrec.Code | c.eval = a₀.eval}
    hext).mp h
  rcases hdis with h0 | hu
  · have : a₀ ∈ ({c : Nat.Partrec.Code | c.eval = a₀.eval} : Set _) := rfl
    rw [h0] at this
    exact this
  · have h1 : (Nat.Partrec.Code.const 0).eval = a₀.eval := by
      have := Set.eq_univ_iff_forall.mp hu (Nat.Partrec.Code.const 0)
      simpa using this
    have h2 : (Nat.Partrec.Code.const 1).eval = a₀.eval := by
      have := Set.eq_univ_iff_forall.mp hu (Nat.Partrec.Code.const 1)
      simpa using this
    have heq : (Nat.Partrec.Code.const 0).eval 0
        = (Nat.Partrec.Code.const 1).eval 0 := by
      rw [h1, h2]
    rw [Nat.Partrec.Code.eval_const, Nat.Partrec.Code.eval_const] at heq
    have : (0 : ℕ) = 1 := by
      have := Part.mem_some_iff.mp (heq ▸ Part.mem_some (0 : ℕ))
      simpa using this.symm
    exact Nat.zero_ne_one this

theorem architectural_reduction_no_general_test (a₀ : ADLProgram) :
    ¬∃ f : ADLProgram → Bool, Computable f ∧
      ∀ a : ADLProgram, Bisimilar a a₀ ↔ f a = true := by
  rintro ⟨f, hf, hiff⟩
  exact cogarch_bisim_undecidable a₀
    (ComputablePred.computable_iff.mpr ⟨f, hf, funext fun a => by
      by_cases hfa : f a = true
      · simp [hfa, (hiff a).mpr hfa]
      · have : ¬Bisimilar a a₀ := fun hb => hfa ((hiff a).mp hb)
        simp [hfa, this]⟩)

section Probes

example : Bisimilar (Nat.Partrec.Code.const 5) (Nat.Partrec.Code.const 5) :=
  bisimilar_refl _
example : ¬ComputablePred
    fun a : ADLProgram => Bisimilar a (Nat.Partrec.Code.const 0) :=
  cogarch_bisim_undecidable _

end Probes

end Cognition

end PhysProof

assert_no_sorry PhysProof.Cognition.Bisimilar
assert_no_sorry PhysProof.Cognition.cogarch_bisim_undecidable
assert_no_sorry PhysProof.Cognition.architectural_reduction_no_general_test
