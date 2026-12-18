import PhysProof.Foundations.ItFromBit.Brainfuck
import PhysProof.Util.AssertPureKernel

/-! Fuel-bounded BF interpreter with soundness proof — Every interpreter step corresponds to a formal BFStep derivation. -/

namespace PhysProof

def bfExecOne (prog : List BFInstruction) (s : BFState) :
    Option (List BFInstruction × BFState) :=
  match prog with
  | [] => none
  | BFInstruction.moveRight :: rest =>
    some (rest, { s with pointer := s.pointer + 1 })
  | BFInstruction.moveLeft :: rest =>
    some (rest, { s with pointer := s.pointer - 1 })
  | BFInstruction.increment :: rest =>
    some (rest, s.write (s.current + 1))
  | BFInstruction.decrement :: rest =>
    some (rest, s.write (s.current - 1))
  | BFInstruction.output :: rest =>
    some (rest, { s with outputBuf := s.outputBuf ++ [s.current] })
  | BFInstruction.input :: rest =>
    match s.inputBuf with
    | b :: bs => some (rest, { (s.write b) with inputBuf := bs })
    | [] => some (rest, s.write 0)
  | BFInstruction.loop body :: rest =>
    if s.current == 0 then
      some (rest, s)
    else
      some (body ++ [BFInstruction.loop body] ++ rest, s)

def bfRun (prog : List BFInstruction) (s : BFState) : Nat → Option BFState
  | 0 => if prog.isEmpty then some s else none
  | fuel + 1 =>
    match bfExecOne prog s with
    | none => some s
    | some (prog', s') => bfRun prog' s' fuel

def bfRunOnInput (prog : List BFInstruction) (inp : List UInt8) (fuel : Nat) :
    Option (List UInt8) :=
  (bfRun prog (BFState.initial inp) fuel).map BFState.outputBuf

private theorem bfExecOne_cons_isSome (i : BFInstruction) (rest : List BFInstruction)
    (s : BFState) : (bfExecOne (i :: rest) s).isSome = true := by
  cases i with
  | moveRight => simp [bfExecOne]
  | moveLeft => simp [bfExecOne]
  | increment => simp [bfExecOne]
  | decrement => simp [bfExecOne]
  | output => simp [bfExecOne]
  | input => simp [bfExecOne]; split <;> simp
  | loop body => simp [bfExecOne]; split <;> simp

private theorem append_singleton_append (body : List BFInstruction)
    (x : BFInstruction) (rest : List BFInstruction) :
    body ++ [x] ++ rest = body ++ (x :: rest) := by
  simp [List.append_assoc]

theorem bfExecOne_implies_step (prog : List BFInstruction) (s : BFState)
    (prog' : List BFInstruction) (s' : BFState)
    (h : bfExecOne prog s = some (prog', s')) :
    BFStep (prog, s) (prog', s') := by
  match prog with
  | [] => simp [bfExecOne] at h
  | BFInstruction.moveRight :: rest =>
    simp [bfExecOne] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact BFStep.moveRight rest s
  | BFInstruction.moveLeft :: rest =>
    simp [bfExecOne] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact BFStep.moveLeft rest s
  | BFInstruction.increment :: rest =>
    simp [bfExecOne] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact BFStep.increment rest s
  | BFInstruction.decrement :: rest =>
    simp [bfExecOne] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact BFStep.decrement rest s
  | BFInstruction.output :: rest =>
    simp [bfExecOne] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact BFStep.output rest s
  | BFInstruction.input :: rest =>
    simp [bfExecOne] at h
    match hib : s.inputBuf with
    | b :: bs =>
      rw [hib] at h
      simp at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      exact BFStep.input_nonempty rest s b bs hib
    | [] =>
      rw [hib] at h
      simp at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      exact BFStep.input_empty rest s hib
  | BFInstruction.loop body :: rest =>
    simp only [bfExecOne] at h
    by_cases hcurr : s.current == 0
    · rw [if_pos hcurr] at h
      simp at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      have hcurr_prop : s.current = 0 := by
        exact (beq_iff_eq (α := UInt8)).mp hcurr
      exact BFStep.loop_zero body rest s hcurr_prop
    · rw [if_neg hcurr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h2; subst h1
      have hcurr_prop : s.current ≠ 0 := by
        intro heq
        apply hcurr
        exact (beq_iff_eq (α := UInt8)).mpr heq
      show BFStep (BFInstruction.loop body :: rest, s)
                  (body ++ [BFInstruction.loop body] ++ rest, s)
      exact BFStep.loop_nonzero body rest s hcurr_prop

theorem bfRun_agrees_with_step (prog : List BFInstruction) (s : BFState)
    (fuel : Nat) (finalState : BFState)
    (h : bfRun prog s fuel = some finalState) :
    ∃ n : Nat, n ≤ fuel ∧ BFMultiStep n (prog, s) ([], finalState) := by
  induction fuel generalizing prog s with
  | zero =>
    simp only [bfRun] at h
    by_cases hempty : prog.isEmpty
    · rw [if_pos hempty] at h
      have hprog : prog = [] := by
        cases prog with
        | nil => rfl
        | cons _ _ => simp [List.isEmpty] at hempty
      subst hprog
      have heq : s = finalState := by simpa using h
      subst heq
      exact ⟨0, Nat.le_refl 0, BFMultiStep.refl ([], s)⟩
    · rw [if_neg hempty] at h
      exact absurd h (by simp)
  | succ n ih =>
    unfold bfRun at h
    match hexec : bfExecOne prog s with
    | none =>
      rw [hexec] at h
      have hprog : prog = [] := by
        cases prog with
        | nil => rfl
        | cons i rest =>
          have := bfExecOne_cons_isSome i rest s
          rw [hexec] at this
          simp at this
      subst hprog
      have heq : s = finalState := by simpa using h
      subst heq
      exact ⟨0, Nat.zero_le _, BFMultiStep.refl ([], s)⟩
    | some (prog'', s'') =>
      rw [hexec] at h
      have hrun : bfRun prog'' s'' n = some finalState := by simpa using h
      have hstep := bfExecOne_implies_step prog s prog'' s'' hexec
      obtain ⟨m, hle, hmulti⟩ := ih prog'' s'' hrun
      exact ⟨m + 1, by omega,
             BFMultiStep.step m (prog, s) (prog'', s'') ([], finalState) hstep hmulti⟩

private structure BFStateFast where
  cells     : ByteArray
  pointer   : Int
  inputBuf  : List UInt8
  outputBuf : List UInt8

private def BFStateFast.tapeSize : Nat := 4096

private def BFStateFast.getCurrent (sf : BFStateFast) : UInt8 :=
  let idx := sf.pointer.toNat
  if sf.pointer ≥ 0 && idx < sf.cells.size then sf.cells.get! idx else 0

private def BFStateFast.writeCurrent (sf : BFStateFast) (v : UInt8) : BFStateFast :=
  if h : sf.pointer ≥ 0 ∧ sf.pointer.toNat < sf.cells.size then
    { sf with cells := sf.cells.set sf.pointer.toNat v h.2 }
  else sf

private def BFStateFast.initial (inp : List UInt8) : BFStateFast :=
  { cells := ByteArray.mk (Array.replicate BFStateFast.tapeSize 0)
    pointer := 0
    inputBuf := inp
    outputBuf := [] }

private def BFStateFast.ofBFState (s : BFState) : BFStateFast :=
  { cells := ByteArray.mk (Array.ofFn (n := BFStateFast.tapeSize) (fun i => s.tape i.val))
    pointer := s.pointer
    inputBuf := s.inputBuf
    outputBuf := s.outputBuf }

private def BFStateFast.toBFState (sf : BFStateFast) : BFState :=
  { tape := fun i =>
      let idx := i.toNat
      if i ≥ 0 && idx < sf.cells.size then sf.cells.get! idx else 0
    pointer := sf.pointer
    inputBuf := sf.inputBuf
    outputBuf := sf.outputBuf }

private def bfExecOneFast (prog : List BFInstruction) (sf : BFStateFast) :
    Option (List BFInstruction × BFStateFast) :=
  match prog with
  | [] => none
  | BFInstruction.moveRight :: rest =>
    some (rest, { sf with pointer := sf.pointer + 1 })
  | BFInstruction.moveLeft :: rest =>
    some (rest, { sf with pointer := sf.pointer - 1 })
  | BFInstruction.increment :: rest =>
    some (rest, sf.writeCurrent (sf.getCurrent + 1))
  | BFInstruction.decrement :: rest =>
    some (rest, sf.writeCurrent (sf.getCurrent - 1))
  | BFInstruction.output :: rest =>
    some (rest, { sf with outputBuf := sf.outputBuf ++ [sf.getCurrent] })
  | BFInstruction.input :: rest =>
    match sf.inputBuf with
    | b :: bs => some (rest, { (sf.writeCurrent b) with inputBuf := bs })
    | [] => some (rest, sf.writeCurrent 0)
  | BFInstruction.loop body :: rest =>
    if sf.getCurrent == 0 then
      some (rest, sf)
    else
      some (body ++ [BFInstruction.loop body] ++ rest, sf)

private def bfRunFast (prog : List BFInstruction) (sf : BFStateFast) :
    Nat → Option BFStateFast
  | 0 => if prog.isEmpty then some sf else none
  | fuel + 1 =>
    match bfExecOneFast prog sf with
    | none => some sf
    | some (prog', sf') => bfRunFast prog' sf' fuel

private def bfRunImplFast (prog : List BFInstruction) (s : BFState) (fuel : Nat) :
    Option BFState :=
  (bfRunFast prog (BFStateFast.ofBFState s) fuel).map BFStateFast.toBFState

private def bfRunOnInputImplFast (prog : List BFInstruction) (inp : List UInt8)
    (fuel : Nat) : Option (List UInt8) :=
  (bfRunFast prog (BFStateFast.initial inp) fuel).map BFStateFast.outputBuf

def bfNegCellWitness : List BFInstruction :=
  [BFInstruction.moveLeft, BFInstruction.increment, BFInstruction.output]

theorem bfRunOnInput_bfNegCellWitness :
    bfRunOnInput bfNegCellWitness [] 10 = some [1] := by
  decide +kernel

private theorem bfRunOnInputImplFast_bfNegCellWitness :
    bfRunOnInputImplFast bfNegCellWitness [] 10 = some [0] := by
  decide +kernel

theorem bfRunOnInputImplFast_ne_bfRunOnInput :
    bfRunOnInputImplFast ≠ bfRunOnInput := by
  intro h
  have hc := congrFun (congrFun (congrFun h bfNegCellWitness) []) 10
  rw [bfRunOnInputImplFast_bfNegCellWitness, bfRunOnInput_bfNegCellWitness] at hc
  exact absurd hc (by decide)

theorem nonneg_window_impl_agreement_yields_false
    (impl : List BFInstruction → List UInt8 → Nat → Option (List UInt8))
    (hagree : ∀ prog inp fuel, impl prog inp fuel = bfRunOnInput prog inp fuel)
    (hwindow : impl bfNegCellWitness [] 10 = some [0]) : False := by
  rw [hagree, bfRunOnInput_bfNegCellWitness] at hwindow
  exact absurd hwindow (by decide)

assert_pure_kernel bfRunOnInput_bfNegCellWitness
assert_pure_kernel bfRunOnInputImplFast_ne_bfRunOnInput
assert_pure_kernel nonneg_window_impl_agreement_yields_false

private def runBF (src : String) (inp : List UInt8 := []) (fuel : Nat := 1000) :
    Option (List UInt8) :=
  match bfParse src with
  | some prog => bfRunOnInput prog inp fuel
  | none => none

private def runBFState (src : String) (inp : List UInt8 := []) (fuel : Nat := 1000) :
    Option BFState :=
  match bfParse src with
  | some prog => bfRun prog (BFState.initial inp) fuel
  | none => none

#eval do
  let s ← runBFState "+++"
  return s.tape 0

#eval runBF ",." [42]

#eval runBF "+++[.-]"

end PhysProof
