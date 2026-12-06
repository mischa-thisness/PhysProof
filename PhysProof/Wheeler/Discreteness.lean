import PhysProof.Wheeler.Basic
import PhysProof.Foundations.CellularAutomata
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Real.Archimedean
import PhysProof.Util.AssertPureKernel

/-! Wheeler's discreteness metaphors: the universe may be "a digital or binary computer" (14), "an analogue computer of. -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

theorem finitism_eventual_periodicity {S : Type*} [Finite S] (g : S → S) (x : S) :
    ∃ m p : ℕ, 0 < p ∧ g^[m + p] x = g^[m] x := by
  obtain ⟨a, b, hab, hfx⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] x)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b - a, Nat.sub_pos_of_lt h, by
      rw [Nat.add_sub_cancel' h.le]; exact hfx.symm⟩
  · exact ⟨b, a - b, Nat.sub_pos_of_lt h, by
      rw [Nat.add_sub_cancel' h.le]; exact hfx⟩

theorem finitism_periodic_of_bijective {S : Type*} [Finite S] (g : S → S)
    (hg : Function.Injective g) (x : S) : ∃ p : ℕ, 0 < p ∧ g^[p] x = x := by
  obtain ⟨m, p, hp, hmp⟩ := finitism_eventual_periodicity g x
  refine ⟨p, hp, ?_⟩
  have hinj : Function.Injective (g^[m]) := hg.iterate m
  apply hinj
  rw [← Function.iterate_add_apply]
  exact hmp

theorem digital_approximates_analogue (x : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ, |x - (q : ℝ)| < ε :=
  exists_rat_near x hε

theorem ca_reversible_conserves_information {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (hrev : ca.IsReversible) (n : ℕ) :
    Function.Injective (ca.evolve · n) :=
  reversible_CA_information_conservation ca hrev n

theorem ca_evolve_globalRule_comm {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (config : Configuration S) (n : ℕ) :
    ca.evolve config (n + 1) = ca.globalRule (ca.evolve config n) := by
  induction n generalizing config with
  | zero => rfl
  | succ n ih =>
      show ca.evolve (ca.globalRule config) (n + 1)
          = ca.globalRule (ca.evolve config (n + 1))
      rw [ih (ca.globalRule config)]
      rfl

example : ∃ m p : ℕ, 0 < p ∧ (fun b : Bool => !b)^[m + p] true = (fun b : Bool => !b)^[m] true :=
  finitism_eventual_periodicity (fun b => !b) true
example : ∃ p : ℕ, 0 < p ∧ (fun b : Bool => !b)^[p] true = true :=
  finitism_periodic_of_bijective (fun b => !b) (by decide) true

end PhysProof.Wheeler

namespace PhysProof.Wheeler
assert_pure_kernel finitism_eventual_periodicity
assert_pure_kernel finitism_periodic_of_bijective
assert_pure_kernel digital_approximates_analogue
assert_pure_kernel ca_evolve_globalRule_comm
end PhysProof.Wheeler
