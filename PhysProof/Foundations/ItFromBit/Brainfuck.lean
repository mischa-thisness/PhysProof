import PhysProof.Util.AssertPureKernel

/-! BF Syntax & Semantics — Brainfuck instruction set, machine state, small-step operational semantics, and a total recursive-descent parser with well-founded recursion. -/

set_option maxRecDepth 100000

namespace PhysProof

inductive BFInstruction where
  | moveRight : BFInstruction
  | moveLeft  : BFInstruction
  | increment : BFInstruction
  | decrement : BFInstruction
  | output    : BFInstruction
  | input     : BFInstruction
  | loop      : List BFInstruction → BFInstruction
  deriving Repr, Inhabited

mutual
  private def BFInstruction.decEq : (a b : BFInstruction) → Decidable (a = b)
    | .moveRight, .moveRight => isTrue rfl
    | .moveLeft,  .moveLeft  => isTrue rfl
    | .increment, .increment => isTrue rfl
    | .decrement, .decrement => isTrue rfl
    | .output,    .output    => isTrue rfl
    | .input,     .input     => isTrue rfl
    | .loop as,   .loop bs   =>
      match bfInstrListDecEq as bs with
      | isTrue h  => isTrue (congrArg BFInstruction.loop h)
      | isFalse h => isFalse (fun heq => h (BFInstruction.loop.inj heq))
    | .moveRight, .moveLeft  => isFalse nofun
    | .moveRight, .increment => isFalse nofun
    | .moveRight, .decrement => isFalse nofun
    | .moveRight, .output    => isFalse nofun
    | .moveRight, .input     => isFalse nofun
    | .moveRight, .loop _    => isFalse nofun
    | .moveLeft,  .moveRight => isFalse nofun
    | .moveLeft,  .increment => isFalse nofun
    | .moveLeft,  .decrement => isFalse nofun
    | .moveLeft,  .output    => isFalse nofun
    | .moveLeft,  .input     => isFalse nofun
    | .moveLeft,  .loop _    => isFalse nofun
    | .increment, .moveRight => isFalse nofun
    | .increment, .moveLeft  => isFalse nofun
    | .increment, .decrement => isFalse nofun
    | .increment, .output    => isFalse nofun
    | .increment, .input     => isFalse nofun
    | .increment, .loop _    => isFalse nofun
    | .decrement, .moveRight => isFalse nofun
    | .decrement, .moveLeft  => isFalse nofun
    | .decrement, .increment => isFalse nofun
    | .decrement, .output    => isFalse nofun
    | .decrement, .input     => isFalse nofun
    | .decrement, .loop _    => isFalse nofun
    | .output,    .moveRight => isFalse nofun
    | .output,    .moveLeft  => isFalse nofun
    | .output,    .increment => isFalse nofun
    | .output,    .decrement => isFalse nofun
    | .output,    .input     => isFalse nofun
    | .output,    .loop _    => isFalse nofun
    | .input,     .moveRight => isFalse nofun
    | .input,     .moveLeft  => isFalse nofun
    | .input,     .increment => isFalse nofun
    | .input,     .decrement => isFalse nofun
    | .input,     .output    => isFalse nofun
    | .input,     .loop _    => isFalse nofun
    | .loop _,    .moveRight => isFalse nofun
    | .loop _,    .moveLeft  => isFalse nofun
    | .loop _,    .increment => isFalse nofun
    | .loop _,    .decrement => isFalse nofun
    | .loop _,    .output    => isFalse nofun
    | .loop _,    .input     => isFalse nofun

  private def bfInstrListDecEq : (as bs : List BFInstruction) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse nofun
    | _ :: _, [] => isFalse nofun
    | a :: as, b :: bs =>
      match BFInstruction.decEq a b, bfInstrListDecEq as bs with
      | isTrue ha, isTrue hbs => isTrue (by rw [ha, hbs])
      | isFalse ha, _ => isFalse (fun h => ha (List.cons.inj h).1)
      | _, isFalse hbs => isFalse (fun h => hbs (List.cons.inj h).2)
end

instance : DecidableEq BFInstruction := BFInstruction.decEq

structure BFState where
  tape      : Int → UInt8
  pointer   : Int
  inputBuf  : List UInt8
  outputBuf : List UInt8

instance : Inhabited BFState where
  default := { tape := fun _ => 0, pointer := 0, inputBuf := [], outputBuf := [] }

def BFState.initial (inp : List UInt8) : BFState :=
  { tape := fun _ => 0, pointer := 0, inputBuf := inp, outputBuf := [] }

def BFState.current (s : BFState) : UInt8 :=
  s.tape s.pointer

def BFState.write (s : BFState) (v : UInt8) : BFState :=
  { s with tape := fun i => if i == s.pointer then v else s.tape i }

abbrev BFConfig := List BFInstruction × BFState

inductive BFStep : BFConfig → BFConfig → Prop where
  | moveRight (rest : List BFInstruction) (s : BFState) :
      BFStep (BFInstruction.moveRight :: rest, s)
             (rest, { s with pointer := s.pointer + 1 })
  | moveLeft (rest : List BFInstruction) (s : BFState) :
      BFStep (BFInstruction.moveLeft :: rest, s)
             (rest, { s with pointer := s.pointer - 1 })
  | increment (rest : List BFInstruction) (s : BFState) :
      BFStep (BFInstruction.increment :: rest, s)
             (rest, s.write (s.current + 1))
  | decrement (rest : List BFInstruction) (s : BFState) :
      BFStep (BFInstruction.decrement :: rest, s)
             (rest, s.write (s.current - 1))
  | output (rest : List BFInstruction) (s : BFState) :
      BFStep (BFInstruction.output :: rest, s)
             (rest, { s with outputBuf := s.outputBuf ++ [s.current] })
  | input_nonempty (rest : List BFInstruction) (s : BFState)
      (b : UInt8) (bs : List UInt8) (h : s.inputBuf = b :: bs) :
      BFStep (BFInstruction.input :: rest, s)
             (rest, { (s.write b) with inputBuf := bs })
  | input_empty (rest : List BFInstruction) (s : BFState)
      (h : s.inputBuf = []) :
      BFStep (BFInstruction.input :: rest, s)
             (rest, s.write 0)
  | loop_zero (body rest : List BFInstruction) (s : BFState)
      (h : s.current = 0) :
      BFStep (BFInstruction.loop body :: rest, s)
             (rest, s)
  | loop_nonzero (body rest : List BFInstruction) (s : BFState)
      (h : s.current ≠ 0) :
      BFStep (BFInstruction.loop body :: rest, s)
             (body ++ [BFInstruction.loop body] ++ rest, s)

inductive BFMultiStep : Nat → BFConfig → BFConfig → Prop where
  | refl (c : BFConfig) : BFMultiStep 0 c c
  | step (n : Nat) (c₁ c₂ c₃ : BFConfig) :
      BFStep c₁ c₂ → BFMultiStep n c₂ c₃ → BFMultiStep (n + 1) c₁ c₃

theorem bfStep_deterministic {c c₁ c₂ : BFConfig}
    (h1 : BFStep c c₁) (h2 : BFStep c c₂) : c₁ = c₂ := by
  cases h1 with
  | moveRight rest s => cases h2; rfl
  | moveLeft rest s => cases h2; rfl
  | increment rest s => cases h2; rfl
  | decrement rest s => cases h2; rfl
  | output rest s => cases h2; rfl
  | input_nonempty rest s b bs h =>
    cases h2 with
    | input_nonempty rest' s' b' bs' h' =>
      simp [h] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl
    | input_empty rest' s' h' =>
      simp [h] at h'
  | input_empty rest s h =>
    cases h2 with
    | input_nonempty rest' s' b' bs' h' =>
      simp [h] at h'
    | input_empty rest' s' h' => rfl
  | loop_zero body rest s h =>
    cases h2 with
    | loop_zero _ _ _ h' => rfl
    | loop_nonzero _ _ _ h' => exact absurd h h'
  | loop_nonzero body rest s h =>
    cases h2 with
    | loop_zero _ _ _ h' => exact absurd h' h
    | loop_nonzero _ _ _ h' => rfl

mutual
  def BFInstruction.toStr : BFInstruction → String
    | .moveRight  => ">"
    | .moveLeft   => "<"
    | .increment  => "+"
    | .decrement  => "-"
    | .output     => "."
    | .input      => ","
    | .loop body  => "[" ++ bfInstrListToString body ++ "]"

  def bfInstrListToString : List BFInstruction → String
    | []      => ""
    | i :: is => i.toStr ++ bfInstrListToString is
end

def instrListToString (prog : List BFInstruction) : String :=
  bfInstrListToString prog

def parseLoop : (cs : List Char) →
    Option (List BFInstruction × { rest : List Char // rest.length ≤ cs.length })
  | [] => some ([], ⟨[], Nat.le_refl _⟩)
  | ']' :: rest => some ([], ⟨rest, Nat.le_succ _⟩)
  | '>' :: rest => do
    let (instrs, ⟨rest', hle⟩) ← parseLoop rest
    return (BFInstruction.moveRight :: instrs, ⟨rest', Nat.le_succ_of_le hle⟩)
  | '<' :: rest => do
    let (instrs, ⟨rest', hle⟩) ← parseLoop rest
    return (BFInstruction.moveLeft :: instrs, ⟨rest', Nat.le_succ_of_le hle⟩)
  | '+' :: rest => do
    let (instrs, ⟨rest', hle⟩) ← parseLoop rest
    return (BFInstruction.increment :: instrs, ⟨rest', Nat.le_succ_of_le hle⟩)
  | '-' :: rest => do
    let (instrs, ⟨rest', hle⟩) ← parseLoop rest
    return (BFInstruction.decrement :: instrs, ⟨rest', Nat.le_succ_of_le hle⟩)
  | '.' :: rest => do
    let (instrs, ⟨rest', hle⟩) ← parseLoop rest
    return (BFInstruction.output :: instrs, ⟨rest', Nat.le_succ_of_le hle⟩)
  | ',' :: rest => do
    let (instrs, ⟨rest', hle⟩) ← parseLoop rest
    return (BFInstruction.input :: instrs, ⟨rest', Nat.le_succ_of_le hle⟩)
  | '[' :: rest => do
    let (body, ⟨rest', hle₁⟩) ← parseLoop rest
    let (instrs, ⟨rest'', hle₂⟩) ← parseLoop rest'
    return (BFInstruction.loop body :: instrs,
            ⟨rest'', Nat.le_succ_of_le (Nat.le_trans hle₂ hle₁)⟩)
  | _ :: rest => do
    let (instrs, ⟨rest', hle⟩) ← parseLoop rest
    return (instrs, ⟨rest', Nat.le_succ_of_le hle⟩)
termination_by cs => cs.length
decreasing_by all_goals (simp_all [List.length_cons]; try omega)

def bracketsBalanced : Nat → List Char → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | d, '[' :: cs => bracketsBalanced (d + 1) cs
  | 0, ']' :: _ => false
  | d + 1, ']' :: cs => bracketsBalanced d cs
  | d, _ :: cs => bracketsBalanced d cs

def bfParse (s : String) : Option (List BFInstruction) :=
  if bracketsBalanced 0 s.toList then do
    let (instrs, ⟨rest, _⟩) ← parseLoop s.toList
    if rest.isEmpty then some instrs else none
  else none

theorem bfParse_eq_none_of_unbalanced {s : String} (h : bracketsBalanced 0 s.toList = false) :
    bfParse s = none := by
  simp [bfParse, h]

example : bfParse "]" = none := by decide +kernel
example : bfParse "[+" = none := by decide +kernel
example : bfParse "+[-]" = some [.increment, .loop [.decrement]] := by decide +kernel

private theorem bracketsBalanced_append :
    ∀ (prog : List BFInstruction) (d : Nat) (suffix : List Char),
    bracketsBalanced d ((bfInstrListToString prog).toList ++ suffix) = bracketsBalanced d suffix
  | [], d, suffix => by
    rw [show (bfInstrListToString []).toList = [] from by decide +kernel, List.nil_append]
  | .moveRight :: is, d, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.moveRight.toStr.toList = ['>'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [bracketsBalanced, bracketsBalanced_append is d suffix] <;> simp
  | .moveLeft :: is, d, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.moveLeft.toStr.toList = ['<'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [bracketsBalanced, bracketsBalanced_append is d suffix] <;> simp
  | .increment :: is, d, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.increment.toStr.toList = ['+'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [bracketsBalanced, bracketsBalanced_append is d suffix] <;> simp
  | .decrement :: is, d, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.decrement.toStr.toList = ['-'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [bracketsBalanced, bracketsBalanced_append is d suffix] <;> simp
  | .output :: is, d, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.output.toStr.toList = ['.'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [bracketsBalanced, bracketsBalanced_append is d suffix] <;> simp
  | .input :: is, d, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.input.toStr.toList = [','] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [bracketsBalanced, bracketsBalanced_append is d suffix] <;> simp
  | .loop body :: is, d, suffix => by
    simp only [bfInstrListToString, BFInstruction.toStr, String.toList_append,
      show "[".toList = ['['] from by decide +kernel,
      show "]".toList = [']'] from by decide +kernel,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [bracketsBalanced, bracketsBalanced_append body, bracketsBalanced,
      bracketsBalanced_append is d suffix]

private def plv (cs : List Char) : Option (List BFInstruction × List Char) :=
  (parseLoop cs).map fun ⟨instrs, ⟨rest, _⟩⟩ => (instrs, rest)

private theorem plv_char (c : Char) (mk : BFInstruction) (s : List Char)
    (h : ∀ rest, parseLoop (c :: rest) = (parseLoop rest).bind fun ⟨is, ⟨r, hle⟩⟩ =>
      some (mk :: is, ⟨r, Nat.le_succ_of_le hle⟩)) :
    plv (c :: s) = (plv s).bind fun ⟨i,r⟩ => some (mk :: i, r) := by
  unfold plv; rw [h]; cases parseLoop s with
  | none => rfl | some v => obtain ⟨i,r,h⟩ := v; simp [Option.map, Option.bind]

private theorem plv_close (s : List Char) : plv (']' :: s) = some ([], s) := by
  unfold plv; simp only [parseLoop, Option.map]

private theorem plv_open (s : List Char) : plv ('[' :: s) =
    (plv s).bind fun ⟨body, r₁⟩ => (plv r₁).bind fun ⟨is, r₂⟩ =>
      some (.loop body :: is, r₂) := by
  unfold plv; simp only [parseLoop]; cases parseLoop s with
  | none => rfl
  | some v => obtain ⟨body, r₁, hle₁⟩ := v; simp only [Option.bind, Option.map]
              cases h2 : parseLoop r₁ with
              | none => simp [h2]
              | some v2 => obtain ⟨is, r₂, hle₂⟩ := v2; simp [h2]

private theorem bind_map_cons {α : Type} (mk : BFInstruction)
    (prog : List BFInstruction) (x : Option (List BFInstruction × α)) :
    (x.map fun ⟨is, r⟩ => (prog ++ is, r)).bind
      (fun ⟨i,r⟩ => some (mk :: i, r)) =
    x.map fun ⟨is, r⟩ => ((mk :: prog) ++ is, r) := by
  cases x with
  | none => rfl
  | some v => obtain ⟨a,b⟩ := v; simp [Option.map, Option.bind, List.cons_append]

private theorem plv_prepend :
    ∀ (prog : List BFInstruction) (suffix : List Char),
    plv ((bfInstrListToString prog).toList ++ suffix) =
    (plv suffix).map fun ⟨is, r⟩ => (prog ++ is, r)
  | [], suffix => by
    have : (bfInstrListToString []).toList = [] := by decide +kernel
    rw [this, List.nil_append]
    cases plv suffix with | none => rfl | some v => simp [Option.map]
  | .moveRight :: is, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.moveRight.toStr.toList = ['>'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [plv_char '>' .moveRight _ (fun r => by simp [parseLoop]),
        plv_prepend is suffix, bind_map_cons]; simp only [List.cons_append]
  | .moveLeft :: is, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.moveLeft.toStr.toList = ['<'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [plv_char '<' .moveLeft _ (fun r => by simp [parseLoop]),
        plv_prepend is suffix, bind_map_cons]; simp only [List.cons_append]
  | .increment :: is, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.increment.toStr.toList = ['+'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [plv_char '+' .increment _ (fun r => by simp [parseLoop]),
        plv_prepend is suffix, bind_map_cons]; simp only [List.cons_append]
  | .decrement :: is, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.decrement.toStr.toList = ['-'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [plv_char '-' .decrement _ (fun r => by simp [parseLoop]),
        plv_prepend is suffix, bind_map_cons]; simp only [List.cons_append]
  | .output :: is, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.output.toStr.toList = ['.'] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [plv_char '.' .output _ (fun r => by simp [parseLoop]),
        plv_prepend is suffix, bind_map_cons]; simp only [List.cons_append]
  | .input :: is, suffix => by
    simp only [bfInstrListToString, String.toList_append,
      show BFInstruction.input.toStr.toList = [','] from by decide +kernel,
      List.cons_append, List.nil_append]
    rw [plv_char ',' .input _ (fun r => by simp [parseLoop]),
        plv_prepend is suffix, bind_map_cons]; simp only [List.cons_append]
  | .loop body :: is, suffix => by
    simp only [bfInstrListToString, BFInstruction.toStr, String.toList_append,
      show "[".toList = ['['] from by decide +kernel,
      show "]".toList = [']'] from by decide +kernel,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [plv_open, plv_prepend body, plv_close]
    simp only [Option.map, Option.bind, List.append_nil]
    rw [plv_prepend is suffix]
    cases plv suffix with
    | none => rfl
    | some v => obtain ⟨a, b⟩ := v; simp [Option.map]

theorem parse_instrListToString (prog : List BFInstruction) :
    bfParse (instrListToString prog) = some prog := by
  have hbal : bracketsBalanced 0 (bfInstrListToString prog).toList = true := by
    have h := bracketsBalanced_append prog 0 []
    rw [List.append_nil] at h
    rw [h, bracketsBalanced]
  simp only [bfParse, instrListToString, hbal, ite_true]
  have key := plv_prepend prog []
  simp only [List.append_nil] at key
  have h0 : plv [] = some ([], []) := by decide +kernel
  rw [h0] at key; simp only [Option.map, List.append_nil] at key
  simp only [plv, Option.map] at key
  split at key <;> simp_all [List.isEmpty]

end PhysProof

namespace PhysProof
assert_pure_kernel parse_instrListToString
assert_pure_kernel bfParse_eq_none_of_unbalanced
end PhysProof
