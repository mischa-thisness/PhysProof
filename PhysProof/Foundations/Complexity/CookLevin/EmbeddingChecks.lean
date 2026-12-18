import PhysProof.Foundations.Complexity.CookLevin.MachineEmbedding
import PhysProof.Foundations.Complexity.CookLevin.WordLengthMachine

/-! Embedding Checks — A concrete embedded computation with nonempty extra storage and an actual continuation. -/

namespace PhysProof.CookLevin.Machines.EmbeddingChecks
open Turing
open Complexity.Binary (Trace)

abbrev Alphabet := MachineEmbedding.Alphabet (fun _ : Bool => Bool) (fun _ : Unit => Bool)
abbrev SourceCfg := TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet (Bool ⊕ Unit) (Option Bool × Bool)

def source : Bool → TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  WordLengthMachine.machine.m

def continuation (_ : Unit) : TM2.Stmt Alphabet (Bool ⊕ Unit) (Option Bool × Bool) :=
  .push (.inr ()) (fun _ => false) .halt

def program := MachineEmbedding.program (some (.inr ())) source continuation

def placed (c : SourceCfg) (marker : List Bool) : Cfg :=
  MachineEmbedding.configuration (some (.inr ())) true (fun _ : Unit => marker) c

def finished (c : SourceCfg) (marker : List Bool) : Cfg :=
  MachineEmbedding.configuration none true (fun _ : Unit => marker) c

theorem lengthTrace (bits marker : List Bool) :
    Trace (TM2.step program) (bits.length + 2)
      (placed (initList WordLengthMachine.machine bits) marker)
      (placed (haltList WordLengthMachine.machine (natBits bits.length)) marker) := by
  exact (WordLengthMachine.lengthTrace bits).map (fun c => placed c marker)
    (MachineEmbedding.step_simulation (some (.inr ())) true (fun _ : Unit => marker)
      source continuation)

theorem continuationStep (n : ℕ) (marker : List Bool) :
    TM2.step program (placed (haltList WordLengthMachine.machine (natBits n)) marker) =
      some (finished (haltList WordLengthMachine.machine (natBits n)) (false :: marker)) := by
  change some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
  congr 2
  funext k
  cases k with
  | inl b => cases b <;> rfl
  | inr e => cases e; rfl

theorem continuedLengthTrace (bits marker : List Bool) :
    Trace (TM2.step program) (bits.length + 3)
      (placed (initList WordLengthMachine.machine bits) marker)
      (finished (haltList WordLengthMachine.machine (natBits bits.length)) (false :: marker)) := by
  exact (lengthTrace bits marker).trans (.cons (continuationStep bits.length marker) (.refl _))

example : Trace (TM2.step program) 5
    (placed (initList WordLengthMachine.machine [false, true, false]) [true, false, true])
    (placed (haltList WordLengthMachine.machine [true, true, true, false]) [true, false, true]) :=
  lengthTrace [false, true, false] [true, false, true]

example : Trace (TM2.step program) 6
    (placed (initList WordLengthMachine.machine [false, true, false]) [true, false, true])
    (finished (haltList WordLengthMachine.machine [true, true, true, false])
      [false, true, false, true]) :=
  continuedLengthTrace [false, true, false] [true, false, true]

assert_pure_kernel lengthTrace
assert_pure_kernel continuedLengthTrace
end PhysProof.CookLevin.Machines.EmbeddingChecks
