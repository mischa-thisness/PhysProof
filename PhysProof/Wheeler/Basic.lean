import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-! Wheeler's "Universe as a Computer" — scaffolding — John Archibald Wheeler's c.1980 list "The Universe as a Computer: Possible Meanings of the Metaphor" enumerates 48 distinct. -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

inductive FormalStatus
  | hasKernel
  | reuseCited
  | structuralOnly
  | philosophical
  deriving DecidableEq, Repr, Inhabited

inductive Cluster
  | architecture
  | infoLogicMath
  | discreteness
  | mechanism
  | thermoHolography
  | simulationMind
  | memoryProcessLife
  deriving DecidableEq, Repr, Inhabited

abbrev MetaphorId := Fin 48

structure MetaphorEntry where
  id : MetaphorId
  cluster : Cluster
  status : FormalStatus
  deriving DecidableEq, Repr

def entry (k : MetaphorId) (c : Cluster) (s : FormalStatus) : MetaphorEntry :=
  ⟨k, c, s⟩

theorem card_metaphorId : Fintype.card MetaphorId = 48 := by
  simp [MetaphorId]

end PhysProof.Wheeler
