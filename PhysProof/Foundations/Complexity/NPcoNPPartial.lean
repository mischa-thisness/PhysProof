import PhysProof.Foundations.Complexity.PolyTime
import PhysProof.Foundations.Complexity.PolyTimeClosure
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! NP versus coNP implication — Textbook fact: if NP is not closed under complement then P ≠ NP. The hypothesis NP ≠ coNP is itself open, so this is no progress on P versus NP, which stays open. -/

set_option linter.style.longLine false

namespace PhysProof.Complexity

def InCoNP (L : DecisionProblem) : Prop := InNP (fun x => !(L x))

theorem np_eq_coNP_of_np_subset_p (h : ∀ L : DecisionProblem, InNP L → InP L)
    (L : DecisionProblem) : InNP L ↔ InCoNP L := by
  constructor
  · intro hL
    exact (h L hL).complement.toInNP
  · intro hL
    have hc : InP (fun x => !((fun y => !(L y)) x)) := (h _ hL).complement
    have hfun : (fun x => !((fun y => !(L y)) x)) = L := by
      funext x
      simp
    rw [hfun] at hc
    exact hc.toInNP

theorem p_ne_np_of_np_ne_coNP_partial
    (h : ∃ L : DecisionProblem, ¬ (InNP L ↔ InCoNP L)) : PNeNP := by
  rw [pNeNP_iff]
  intro hsub
  obtain ⟨L, hL⟩ := h
  exact hL (np_eq_coNP_of_np_subset_p hsub L)

end PhysProof.Complexity

namespace PhysProof.Complexity
assert_no_sorry np_eq_coNP_of_np_subset_p
assert_no_sorry p_ne_np_of_np_ne_coNP_partial
assert_pure_kernel np_eq_coNP_of_np_subset_p
assert_pure_kernel p_ne_np_of_np_ne_coNP_partial
end PhysProof.Complexity
