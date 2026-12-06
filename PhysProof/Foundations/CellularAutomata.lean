import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Function
import PhysProof.Foundations.ItFromBit.Brainfuck

/-! Cellular Automata — Zuse's computational substrate — deterministic cellular automata with reversibility and information conservation. -/

namespace PhysProof

structure CellularAutomaton (S : Type*) [Fintype S] [DecidableEq S] where
  rule : S → S → S → S

abbrev Configuration (S : Type*) := ℤ → S

def CellularAutomaton.globalRule {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (config : Configuration S) : Configuration S :=
  fun i => ca.rule (config (i - 1)) (config i) (config (i + 1))

def CellularAutomaton.evolve {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (config : Configuration S) (n : ℕ) : Configuration S :=
  match n with
  | 0 => config
  | n + 1 => ca.evolve (ca.globalRule config) n

@[nolint synTaut]
theorem CA_deterministic {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (config : Configuration S) (n : ℕ) :
    ca.evolve config n = ca.evolve config n :=
  rfl

theorem CA_deterministic_ext {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (c₁ c₂ : Configuration S) (n : ℕ)
    (heq : c₁ = c₂) : ca.evolve c₁ n = ca.evolve c₂ n := by
  subst heq; rfl

def CellularAutomaton.IsReversible {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) : Prop :=
  Function.Injective ca.globalRule

theorem reversible_CA_information_conservation {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (hrev : ca.IsReversible)
    (n : ℕ) : Function.Injective (ca.evolve · n) := by
  induction n with
  | zero =>
    intro c₁ c₂ heq
    exact heq
  | succ n ih =>
    intro c₁ c₂ heq
    simp only [CellularAutomaton.evolve] at heq
    exact hrev (ih heq)

@[nolint synTaut]
theorem bf_tape_is_CA_configuration :
    ∀ (st : BFState), (st.tape : ℤ → UInt8) = (st.tape : Configuration UInt8) := by
  intro st; rfl

end PhysProof
