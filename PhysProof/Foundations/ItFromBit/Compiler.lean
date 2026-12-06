import PhysProof.Foundations.ItFromBit.RegisterMachine

/-! BF Compiler — Compilation of register machine instructions to Brainfuck, including BF code generation primitives, the main compiler, and sanity checks. -/

set_option maxRecDepth 100000

namespace PhysProof

def bfRight (n : Nat) : List BFInstruction :=
  List.replicate n .moveRight

def bfLeft (n : Nat) : List BFInstruction :=
  List.replicate n .moveLeft

def bfClear : List BFInstruction :=
  [.loop [.decrement]]

def bfSet (v : Nat) : List BFInstruction :=
  List.replicate v .increment

def bfDec (n : Nat) : List BFInstruction :=
  List.replicate n .decrement

def bfMoveR (d : Nat) : List BFInstruction :=
  if d = 0 then []
  else [.loop (bfRight d ++ [.increment] ++ bfLeft d ++ [.decrement])]

def bfMoveL (d : Nat) : List BFInstruction :=
  if d = 0 then []
  else [.loop (bfLeft d ++ [.increment] ++ bfRight d ++ [.decrement])]

def bfSplitR (d1 d2 : Nat) : List BFInstruction :=
  if d1 = 0 ∨ d2 = 0 then []
  else [.loop (bfRight d1 ++ [.increment] ++
               bfRight (d2 - d1) ++ [.increment] ++
               bfLeft d2 ++ [.decrement])]

def bfCopyR (dst tmp : Nat) : List BFInstruction :=
  bfSplitR dst tmp ++
  bfRight tmp ++ bfMoveL tmp ++ bfLeft tmp

def compileDispatchPrefix (idx : Nat) : List BFInstruction :=
  bfRight 2 ++ bfClear ++
  bfRight 1 ++ bfClear ++
  bfLeft 2 ++
  bfCopyR 1 2 ++
  bfRight 1 ++
  bfDec idx ++
  bfRight 1 ++ bfClear ++ bfLeft 1 ++
  [.loop (bfRight 1 ++ [.increment] ++
          bfLeft 1 ++ bfClear)] ++
  [.increment] ++
  bfRight 1 ++
  [.loop (bfLeft 1 ++ [.decrement] ++
          bfRight 1 ++ bfClear)] ++
  bfLeft 1

def compileHalt : List BFInstruction :=
  bfLeft 2 ++ bfClear ++
  bfRight 1 ++ bfClear ++
  bfRight 1

def compileInc (idx r : Nat) : List BFInstruction :=
  bfRight (3 + r) ++
  [.increment] ++
  bfLeft (3 + r) ++
  bfRight 2 ++ bfClear ++ bfSet (idx + 1) ++
  bfLeft 2

def compileDecBranch (idx r target : Nat) : List BFInstruction :=
  bfRight 1 ++ bfClear ++
  bfLeft 1 ++
  bfRight 2 ++ bfClear ++ bfSet target ++
  bfLeft 2 ++
  bfRight 1 ++
  bfRight 1 ++
  bfRight (1 + r) ++
  bfMoveL (2 + r) ++
  bfLeft (2 + r) ++
  [.loop (
    [.decrement] ++
    bfMoveR (2 + r) ++
    bfRight 1 ++ bfClear ++
    bfSet (idx + 1) ++
    bfLeft 1
  )] ++
  bfLeft 1

def compileInstruction (idx : Nat)
    (instr : RMInstruction) : List BFInstruction :=
  compileDispatchPrefix idx ++
  [.loop (
    bfClear ++
    (match instr with
    | .halt => compileHalt
    | .inc r => compileInc idx r
    | .decBranch r target =>
        compileDecBranch idx r target) ++
    []
  )] ++
  bfLeft 2

def compile (rm : RegisterMachine) : List BFInstruction :=
  [.increment] ++
  [.loop (
    (rm.instructions.mapIdx fun idx instr =>
      compileInstruction idx instr).flatten ++
    bfRight 1 ++ bfClear ++
    bfRight 3 ++
    bfMoveL 3 ++
    bfLeft 4
  )]

private def trivialRM : RegisterMachine :=
  { instructions := [.halt], numRegisters := 0 }

example : (compile trivialRM).length > 0 := by decide +kernel

private def incThenHalt : RegisterMachine :=
  { instructions := [.inc 0, .halt], numRegisters := 1 }

example : (compile incThenHalt).length > 0 := by decide +kernel

example : (bfRun (compile trivialRM) (BFState.initial []) 500).isSome = true := by
  decide +kernel

example : (bfRun (compile incThenHalt) (BFState.initial []) 5000).isSome = true := by
  decide +kernel

end PhysProof
