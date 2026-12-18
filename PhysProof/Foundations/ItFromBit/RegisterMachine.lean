import PhysProof.Foundations.ItFromBit.Brainfuck
import PhysProof.Foundations.ItFromBit.Interpreter
import Mathlib.Util.AssertNoSorry

/-! Register Machine — Register machine model (Minsky machine) with fuel-bounded execution, the standard model of computation used to establish BF Turing completeness. -/

namespace PhysProof

inductive RMInstruction where
  | inc (r : Nat) : RMInstruction
  | decBranch (r : Nat) (target : Nat) : RMInstruction
  | halt : RMInstruction
  deriving Repr, DecidableEq

structure RegisterMachine where
  instructions : List RMInstruction
  numRegisters : Nat
  deriving Repr

structure RMState (numRegs : Nat) where
  pc : Nat
  regs : Fin numRegs → Nat

def rmStep (rm : RegisterMachine) (s : RMState rm.numRegisters) :
    Option (RMState rm.numRegisters) :=
  match rm.instructions[s.pc]? with
  | none => none
  | some RMInstruction.halt => none
  | some (RMInstruction.inc r) =>
    some {
      pc := s.pc + 1
      regs := fun i =>
        if i.val = r then s.regs i + 1 else s.regs i
    }
  | some (RMInstruction.decBranch r target) =>
    if h : r < rm.numRegisters then
      if s.regs ⟨r, h⟩ > 0 then
        some {
          pc := s.pc + 1
          regs := fun i =>
            if i.val = r then s.regs i - 1 else s.regs i
        }
      else
        some { s with pc := target }
    else
      none

def rmRun (rm : RegisterMachine) (s : RMState rm.numRegisters) :
    Nat → Option (RMState rm.numRegisters)
  | 0 => none
  | fuel + 1 =>
    match rmStep rm s with
    | none => some s
    | some s' => rmRun rm s' fuel

def rmTraceSmall (rm : RegisterMachine) (s : RMState rm.numRegisters) : Nat → Prop
  | 0 => ∀ i, s.regs i < 256
  | fuel + 1 => (∀ i, s.regs i < 256) ∧
    match rmStep rm s with
    | none => True
    | some s' => rmTraceSmall rm s' fuel

theorem rmTraceSmall_head (rm : RegisterMachine) (s : RMState rm.numRegisters)
    (fuel : Nat) (h : rmTraceSmall rm s fuel) : ∀ i, s.regs i < 256 := by
  cases fuel with
  | zero => exact h
  | succ n => exact h.1

theorem rmTraceSmall_tail (rm : RegisterMachine) (s s' : RMState rm.numRegisters)
    (fuel : Nat) (hts : rmTraceSmall rm s (fuel + 1))
    (hstep : rmStep rm s = some s') : rmTraceSmall rm s' fuel := by
  have := hts.2
  simp only [rmTraceSmall, hstep] at this
  exact this

end PhysProof
