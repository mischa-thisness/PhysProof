import PhysProof.Foundations.ItFromBit.Compiler

/-! BF Compiler Is I/O-Free — Kernel certificate that the in-tree register-machine to Brainfuck compiler emits no input and no output instruction. -/

universe u

namespace PhysProof

inductive NoIO : BFInstruction → Prop
  | moveRight : NoIO .moveRight
  | moveLeft : NoIO .moveLeft
  | increment : NoIO .increment
  | decrement : NoIO .decrement
  | loop (body : List BFInstruction) : (∀ i ∈ body, NoIO i) → NoIO (.loop body)

def NoIOL (p : List BFInstruction) : Prop := ∀ i ∈ p, NoIO i

@[simp] theorem noIOL_nil : NoIOL [] := by simp [NoIOL]

@[simp] theorem noIOL_cons (i : BFInstruction) (p : List BFInstruction) :
    NoIOL (i :: p) ↔ NoIO i ∧ NoIOL p := by
  simp [NoIOL]

@[simp] theorem noIOL_append (p q : List BFInstruction) :
    NoIOL (p ++ q) ↔ NoIOL p ∧ NoIOL q := by
  simp only [NoIOL, List.mem_append]
  constructor
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h₁, h₂⟩ i (hi | hi)
    · exact h₁ i hi
    · exact h₂ i hi

theorem noIOL_replicate (n : Nat) (i : BFInstruction) (h : NoIO i) :
    NoIOL (List.replicate n i) := by
  intro j hj
  rw [List.eq_of_mem_replicate hj]; exact h

@[simp] theorem noIO_loop_iff (body : List BFInstruction) :
    NoIO (.loop body) ↔ NoIOL body := by
  constructor
  · intro h; cases h with
    | loop _ hb => exact hb
  · intro h; exact NoIO.loop body h

theorem not_noIO_output : ¬ NoIO .output := by intro h; cases h

theorem not_noIO_input : ¬ NoIO .input := by intro h; cases h

theorem step_noIO (p : List BFInstruction) (s : BFState)
    (p' : List BFInstruction) (s' : BFState)
    (h : bfExecOne p s = some (p', s')) (hp : NoIOL p) :
    NoIOL p' ∧ s'.outputBuf = s.outputBuf := by
  match p, hp, h with
  | [], _, h => simp [bfExecOne] at h
  | .moveRight :: rest, hp, h =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨((noIOL_cons _ _).mp hp).2, rfl⟩
  | .moveLeft :: rest, hp, h =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨((noIOL_cons _ _).mp hp).2, rfl⟩
  | .increment :: rest, hp, h =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨((noIOL_cons _ _).mp hp).2, rfl⟩
  | .decrement :: rest, hp, h =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨((noIOL_cons _ _).mp hp).2, rfl⟩
  | .output :: rest, hp, _ =>
      exact absurd ((noIOL_cons _ _).mp hp).1 not_noIO_output
  | .input :: rest, hp, _ =>
      exact absurd ((noIOL_cons _ _).mp hp).1 not_noIO_input
  | .loop body :: rest, hp, h =>
      have hb : NoIOL body := (noIO_loop_iff body).mp ((noIOL_cons _ _).mp hp).1
      have hr : NoIOL rest := ((noIOL_cons _ _).mp hp).2
      simp only [bfExecOne] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hr, rfl⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, rfl⟩
        simp only [noIOL_append, noIOL_cons, noIOL_nil, and_true]
        exact ⟨⟨hb, (noIO_loop_iff body).mpr hb⟩, hr⟩

theorem run_noIO (k : Nat) : ∀ (p : List BFInstruction) (s s' : BFState),
    bfRun p s k = some s' → NoIOL p → s'.outputBuf = s.outputBuf := by
  induction k with
  | zero =>
      intro p s s' h _
      simp only [bfRun] at h
      split at h
      · simp only [Option.some.injEq] at h; rw [h]
      · exact absurd h (by simp)
  | succ k ih =>
      intro p s s' h hp
      simp only [bfRun] at h
      split at h
      · simp only [Option.some.injEq] at h; rw [h]
      · rename_i p₁ s₁ hstep
        obtain ⟨hp₁, hout⟩ := step_noIO p s p₁ s₁ hstep hp
        rw [ih p₁ s₁ s' h hp₁, hout]

theorem noIOL_output_free (p : List BFInstruction) (hp : NoIOL p)
    (inp : List UInt8) (k : Nat) :
    bfRunOnInput p inp k = none ∨ bfRunOnInput p inp k = some [] := by
  unfold bfRunOnInput
  cases h : bfRun p (BFState.initial inp) k with
  | none => exact Or.inl rfl
  | some s' =>
      right
      have := run_noIO k p _ s' h hp
      simp [this, BFState.initial]

@[simp] theorem noIO_moveRight : NoIO .moveRight := .moveRight
@[simp] theorem noIO_moveLeft : NoIO .moveLeft := .moveLeft
@[simp] theorem noIO_increment : NoIO .increment := .increment
@[simp] theorem noIO_decrement : NoIO .decrement := .decrement

@[simp] theorem noIOL_bfRight (n : Nat) : NoIOL (bfRight n) :=
  noIOL_replicate _ _ .moveRight
@[simp] theorem noIOL_bfLeft (n : Nat) : NoIOL (bfLeft n) :=
  noIOL_replicate _ _ .moveLeft
@[simp] theorem noIOL_bfSet (n : Nat) : NoIOL (bfSet n) :=
  noIOL_replicate _ _ .increment
@[simp] theorem noIOL_bfDec (n : Nat) : NoIOL (bfDec n) :=
  noIOL_replicate _ _ .decrement
@[simp] theorem noIOL_bfClear : NoIOL bfClear := by simp [bfClear]
@[simp] theorem noIOL_bfMoveR (d : Nat) : NoIOL (bfMoveR d) := by
  unfold bfMoveR; split <;> simp
@[simp] theorem noIOL_bfMoveL (d : Nat) : NoIOL (bfMoveL d) := by
  unfold bfMoveL; split <;> simp
@[simp] theorem noIOL_bfSplitR (d1 d2 : Nat) : NoIOL (bfSplitR d1 d2) := by
  unfold bfSplitR; split <;> simp
@[simp] theorem noIOL_bfCopyR (dst tmp : Nat) : NoIOL (bfCopyR dst tmp) := by
  simp [bfCopyR]
@[simp] theorem noIOL_compileDispatchPrefix (idx : Nat) :
    NoIOL (compileDispatchPrefix idx) := by simp [compileDispatchPrefix]
@[simp] theorem noIOL_compileHalt : NoIOL compileHalt := by simp [compileHalt]
@[simp] theorem noIOL_compileInc (idx r : Nat) : NoIOL (compileInc idx r) := by
  simp [compileInc]
@[simp] theorem noIOL_compileDecBranch (idx r t : Nat) :
    NoIOL (compileDecBranch idx r t) := by simp [compileDecBranch]
@[simp] theorem noIOL_compileInstruction (idx : Nat) (instr : RMInstruction) :
    NoIOL (compileInstruction idx instr) := by
  cases instr <;> simp [compileInstruction]

theorem noIOL_compile (rm : RegisterMachine) : NoIOL (compile rm) := by
  simp only [compile, noIOL_append, noIOL_cons, noIOL_nil, and_true, noIO_loop_iff,
    noIO_increment, true_and, noIOL_bfRight, noIOL_bfLeft, noIOL_bfClear, noIOL_bfMoveL]
  intro i hi
  obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, he⟩ := List.mem_mapIdx.mp hl
  subst he
  exact noIOL_compileInstruction _ _ i hil

theorem compile_output_free (rm : RegisterMachine) (inp : List UInt8) (k : Nat) :
    bfRunOnInput (compile rm) inp k = none ∨ bfRunOnInput (compile rm) inp k = some [] :=
  noIOL_output_free (compile rm) (noIOL_compile rm) inp k

theorem compile_never_emits_a_byte (rm : RegisterMachine) (inp : List UInt8) (k : Nat)
    (b : UInt8) : bfRunOnInput (compile rm) inp k ≠ some [b] := by
  rcases compile_output_free rm inp k with h | h <;> rw [h] <;> simp

theorem no_compiled_machine_witnesses_byte_family {α : Type u} [Nonempty α]
    (v : α → UInt8) :
    ¬ ∃ rm : RegisterMachine, ∀ a : α, ∃ (inp : List UInt8) (k : Nat),
        bfRunOnInput (compile rm) inp k = some [v a] := by
  rintro ⟨rm, h⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨inp, k, hk⟩ := h a₀
  exact compile_never_emits_a_byte rm inp k _ hk

def ioShim (rm : RegisterMachine) : List BFInstruction :=
  bfRight 5 ++ [.input] ++ bfLeft 5 ++ compile rm ++ bfRight 5 ++ [.output]

def haltRM : RegisterMachine := { instructions := [.halt], numRegisters := 1 }

def incHaltRM : RegisterMachine :=
  { instructions := [.inc 0, .halt], numRegisters := 1 }

theorem not_noIOL_ioShim (rm : RegisterMachine) : ¬ NoIOL (ioShim rm) := by
  intro h
  have h' : NoIO BFInstruction.input :=
    h .input (by simp [ioShim])
  exact not_noIO_input h'

set_option maxRecDepth 100000 in
theorem ioShim_halt_echoes (b : UInt8) :
    bfRunOnInput (ioShim haltRM) [b] 2000 = some [b] := by
  with_unfolding_all rfl

theorem ioShim_witnesses_byte_family {α : Type u} (v : α → UInt8) :
    ∀ a : α, ∃ (inp : List UInt8) (k : Nat),
      bfRunOnInput (ioShim haltRM) inp k = some [v a] :=
  fun a => ⟨[v a], 2000, ioShim_halt_echoes (v a)⟩

set_option maxRecDepth 100000 in
theorem ioShim_inc_example : bfRunOnInput (ioShim incHaltRM) [41] 5000 = some [42] := by
  decide +kernel

example : bfRunOnInput (compile incHaltRM) [7] 5000 = none ∨
    bfRunOnInput (compile incHaltRM) [7] 5000 = some [] :=
  compile_output_free incHaltRM [7] 5000

set_option maxRecDepth 100000 in
example : bfRunOnInput (compile incHaltRM) [7] 5000 = some [] := by
  decide +kernel

example : ¬ ∃ rm : RegisterMachine, ∀ _a : Unit, ∃ (inp : List UInt8) (k : Nat),
    bfRunOnInput (compile rm) inp k = some [0] :=
  no_compiled_machine_witnesses_byte_family (fun _ => 0)

example : ∀ _a : Unit, ∃ (inp : List UInt8) (k : Nat),
    bfRunOnInput (ioShim haltRM) inp k = some [0] :=
  ioShim_witnesses_byte_family (fun _ => 0)

assert_pure_kernel run_noIO
assert_pure_kernel noIOL_compile
assert_pure_kernel compile_output_free
assert_pure_kernel compile_never_emits_a_byte
assert_pure_kernel no_compiled_machine_witnesses_byte_family
assert_pure_kernel ioShim_halt_echoes
assert_pure_kernel ioShim_witnesses_byte_family
assert_pure_kernel ioShim_inc_example

end PhysProof
