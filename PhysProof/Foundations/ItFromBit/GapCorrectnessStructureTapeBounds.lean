import PhysProof.Foundations.ItFromBit.GapCorrectnessStructureNative
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Pure-Kernel BF Tape Bounds — Dynamic `bfRunWithBounds` and static balanced-loop `bfProgBounds` pointer-excursion theorems plus loop/state lemmas. -/

namespace PhysProof

theorem BFState.eq_of_all_eq (s1 s2 : BFState)
    (htape : s1.tape = s2.tape) (hptr : s1.pointer = s2.pointer)
    (hinp : s1.inputBuf = s2.inputBuf) (hout : s1.outputBuf = s2.outputBuf) :
    s1 = s2 := by
  cases s1; cases s2; simp at *; exact ⟨htape, hptr, hinp, hout⟩

def mkBitmapScanState (c8 c9 c10 : UInt8) (counter : UInt8)
    (inp : List UInt8) : BFState :=
  { tape := fun j =>
      if j == 8 then c8 else if j == 9 then c9
      else if j == 10 then c10 else if j == 11 then (0 : UInt8)
      else if j == 12 then (0 : UInt8) else if j == 13 then counter
      else 0,
    pointer := 13,
    inputBuf := inp,
    outputBuf := [] }

theorem bfRun_loop_step (body : List BFInstruction) (s : BFState) (fuel : Nat)
    (hcur : s.tape s.pointer ≠ 0) :
    bfRun [.loop body] s (fuel + 1) = bfRun (body ++ [.loop body]) s fuel := by
  simp only [bfRun, bfExecOne, BFState.current]
  have hne : (s.tape s.pointer == 0) = false := by
    simp [beq_iff_eq]; exact hcur
  simp [hne]

theorem bfRun_loop_exit (body : List BFInstruction) (s : BFState) (fuel : Nat)
    (hcur : s.tape s.pointer = 0) :
    bfRun [.loop body] s (fuel + 1) = some s := by
  have hexec : bfExecOne [.loop body] s = some ([], s) := by
    simp only [bfExecOne, BFState.current, hcur, beq_self_eq_true, ite_true]
  rw [bfRun_succ_exec [.loop body] s fuel [] s hexec]
  cases fuel with
  | zero => simp [bfRun]
  | succ n => exact bfRun_succ_nil s n

private theorem bfExecOne_noInput_preserves_inputBuf
    (prog : List BFInstruction) (s : BFState)
    (hnoInput : BFProg.noInput prog) (hne : prog ≠ [])
    (p' : List BFInstruction) (s' : BFState)
    (hexec : bfExecOne prog s = some (p', s')) :
    s'.inputBuf = s.inputBuf := by
  obtain ⟨instr, rest, rfl⟩ : ∃ i is, prog = i :: is := by
    cases prog with | nil => exact absurd rfl hne | cons i is => exact ⟨i, is, rfl⟩
  have hInstr := hnoInput instr (List.mem_cons_self ..)
  cases instr with
  | moveRight => simp [bfExecOne] at hexec; rw [← hexec.2]
  | moveLeft => simp [bfExecOne] at hexec; rw [← hexec.2]
  | increment => simp [bfExecOne] at hexec; rw [← hexec.2]; simp [BFState.write]
  | decrement => simp [bfExecOne] at hexec; rw [← hexec.2]; simp [BFState.write]
  | output => simp [bfExecOne] at hexec; rw [← hexec.2]
  | input => exact absurd hInstr (by simp [BFInstruction.noInput])
  | loop body =>
    cases hzero : s.current == 0 <;>
      simp [bfExecOne, hzero] at hexec <;> rw [← hexec.2]

theorem bfRun_noInput_preserves_inputBuf
    (prog : List BFInstruction) (s : BFState) (fuel : Nat)
    (hnoInput : BFProg.noInput prog) (r : BFState)
    (hrun : bfRun prog s fuel = some r) :
    r.inputBuf = s.inputBuf := by
  induction fuel generalizing prog s with
  | zero =>
    match hprog : prog with
    | [] => simp [bfRun] at hrun; subst hrun; rfl
    | _ :: _ => simp [bfRun, List.isEmpty] at hrun
  | succ n ih =>
    match hprog : prog with
    | [] =>
      rw [bfRun_succ_nil] at hrun
      simp at hrun; subst hrun; rfl
    | instr :: rest =>
      have hnoInput' : BFProg.noInput (instr :: rest) := hprog ▸ hnoInput
      have hne := List.cons_ne_nil instr rest
      simp only [bfRun] at hrun
      match hexec : bfExecOne (instr :: rest) s with
      | none =>
        rw [hexec] at hrun
        simp only [Option.some.injEq] at hrun; subst hrun; rfl
      | some (p', s') =>
        rw [hexec] at hrun
        have hinp := bfExecOne_noInput_preserves_inputBuf
          (instr :: rest) s hnoInput' hne p' s' hexec
        have hnoInputP := bfExecOne_preserves_noInput
          (instr :: rest) s hnoInput' p' s' hexec
        have hrec : r.inputBuf = s'.inputBuf := ih p' s' hnoInputP hrun
        rw [hrec, hinp]

private theorem bfExecOne_pointer_shift {prog : List BFInstruction} {s : BFState}
    {p : List BFInstruction} {s' : BFState}
    (h : bfExecOne prog s = some (p, s')) :
    (s'.pointer - s.pointer).natAbs ≤ 1 := by
  cases prog with
  | nil => simp [bfExecOne] at h
  | cons instr rest =>
    cases instr with
    | moveRight =>
      simp [bfExecOne] at h; obtain ⟨_, rfl⟩ := h; simp [Int.natAbs]
    | moveLeft =>
      simp [bfExecOne] at h; obtain ⟨_, rfl⟩ := h
      have h : s.pointer - 1 - s.pointer = -1 := by omega
      rw [h]; decide
    | increment =>
      simp [bfExecOne] at h; obtain ⟨_, rfl⟩ := h
      simp [BFState.write, Int.natAbs]
    | decrement =>
      simp [bfExecOne] at h; obtain ⟨_, rfl⟩ := h
      simp [BFState.write, Int.natAbs]
    | output =>
      simp [bfExecOne] at h; obtain ⟨_, rfl⟩ := h; simp [Int.natAbs]
    | input =>
      simp only [bfExecOne] at h
      cases hs : s.inputBuf with
      | nil => rw [hs] at h; simp at h; obtain ⟨_, rfl⟩ := h
               simp [BFState.write, Int.natAbs]
      | cons b bs => rw [hs] at h; simp at h; obtain ⟨_, rfl⟩ := h
                     simp [BFState.write, Int.natAbs]
    | loop body =>
      simp only [bfExecOne] at h
      split at h
      · simp at h; obtain ⟨_, rfl⟩ := h; simp [Int.natAbs]
      · simp at h; obtain ⟨_, rfl⟩ := h; simp [Int.natAbs]

theorem bfRun_tape_far (prog : List BFInstruction) (s : BFState) (fuel : Nat)
    (r : BFState) (hr : bfRun prog s fuel = some r)
    (i : Int) (hi : (i - s.pointer).natAbs > fuel) :
    r.tape i = s.tape i := by
  induction fuel generalizing prog s with
  | zero =>
    simp only [bfRun] at hr
    by_cases hempty : prog.isEmpty
    · rw [if_pos hempty] at hr; simp only [Option.some.injEq] at hr; subst hr; rfl
    · rw [if_neg hempty] at hr; simp at hr
  | succ n ih =>
    simp only [bfRun] at hr
    match hexec : bfExecOne prog s with
    | none =>
      rw [hexec] at hr; simp only [Option.some.injEq] at hr; subst hr; rfl
    | some (prog', s') =>
      rw [hexec] at hr
      have hi_ne : i ≠ s.pointer := by
        intro heq; rw [heq] at hi; simp at hi
      have htape_step : s'.tape i = s.tape i := bfExecOne_tape_away hexec hi_ne
      have hshift := bfExecOne_pointer_shift hexec
      have hi' : (i - s'.pointer).natAbs > n := by
        have h1 : (i - s.pointer).natAbs ≤
            (i - s'.pointer).natAbs + (s'.pointer - s.pointer).natAbs := by
          have : i - s.pointer = (i - s'.pointer) + (s'.pointer - s.pointer) := by omega
          rw [this]; exact Int.natAbs_add_le _ _
        omega
      have hhr : bfRun prog' s' n = some r := by simpa using hr
      have := ih prog' s' hhr hi'
      rw [this, htape_step]

def bfRunWithBounds (prog : List BFInstruction) (s : BFState) :
    Nat → Int → Int → Option (BFState × Int × Int)
  | 0, lo, hi => if prog.isEmpty then some (s, lo, hi) else none
  | fuel + 1, lo, hi =>
    match bfExecOne prog s with
    | none => some (s, lo, hi)
    | some (prog', s') =>
      bfRunWithBounds prog' s' fuel (min lo s.pointer) (max hi s.pointer)

theorem bfRunWithBounds_fst (prog : List BFInstruction) (s : BFState) (fuel : Nat) (lo hi : Int) :
    (bfRunWithBounds prog s fuel lo hi).map Prod.fst = bfRun prog s fuel := by
  induction fuel generalizing prog s lo hi with
  | zero =>
    by_cases hempty : prog.isEmpty <;> simp [bfRunWithBounds, bfRun, hempty]
  | succ n ih =>
    simp only [bfRunWithBounds, bfRun]
    cases hexec : bfExecOne prog s with
    | none => rfl
    | some ps => exact ih ps.1 ps.2 (min lo s.pointer) (max hi s.pointer)

theorem bfRunWithBounds_bounds_mono (prog : List BFInstruction) (s : BFState) (fuel : Nat)
    (lo hi : Int) (r : BFState) (lo' hi' : Int)
    (h : bfRunWithBounds prog s fuel lo hi = some (r, lo', hi')) :
    lo' ≤ lo ∧ hi ≤ hi' := by
  induction fuel generalizing prog s lo hi with
  | zero =>
    simp only [bfRunWithBounds] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      exact ⟨le_rfl, le_rfl⟩
    · simp at h
  | succ n ih =>
    simp only [bfRunWithBounds] at h
    cases hexec : bfExecOne prog s with
    | none =>
      rw [hexec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      exact ⟨le_rfl, le_rfl⟩
    | some ps =>
      rw [hexec] at h
      obtain ⟨hlo, hhi⟩ := ih ps.1 ps.2 (min lo s.pointer) (max hi s.pointer) h
      exact ⟨le_trans hlo (min_le_left _ _), le_trans (le_max_left _ _) hhi⟩

theorem bfRunWithBounds_tape_outside (prog : List BFInstruction) (s : BFState) (fuel : Nat)
    (lo hi : Int) (r : BFState) (lo' hi' : Int)
    (h : bfRunWithBounds prog s fuel lo hi = some (r, lo', hi'))
    (i : Int) (hi_out : i < lo' ∨ hi' < i) :
    r.tape i = s.tape i := by
  induction fuel generalizing prog s lo hi with
  | zero =>
    simp only [bfRunWithBounds] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; rfl
    · simp at h
  | succ n ih =>
    simp only [bfRunWithBounds] at h
    cases hexec : bfExecOne prog s with
    | none =>
      rw [hexec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; rfl
    | some ps =>
      rw [hexec] at h
      obtain ⟨hlo, hhi⟩ := bfRunWithBounds_bounds_mono ps.1 ps.2 n
        (min lo s.pointer) (max hi s.pointer) r lo' hi' h
      have hlo_ptr : lo' ≤ s.pointer := le_trans hlo (min_le_right _ _)
      have hhi_ptr : s.pointer ≤ hi' := le_trans (le_max_right _ _) hhi
      have hi_ne : i ≠ s.pointer := by rcases hi_out with hlt | hgt <;> omega
      have hstep : ps.2.tape i = s.tape i := bfExecOne_tape_away hexec hi_ne
      have hrec : r.tape i = ps.2.tape i := ih ps.1 ps.2 (min lo s.pointer) (max hi s.pointer) h
      rw [hrec, hstep]

def bfProgBounds (prog : List BFInstruction) (p : Int) : Option (Int × Int × Int) :=
  match prog with
  | [] => some (p, p, p)
  | .moveRight :: rest =>
    match bfProgBounds rest (p + 1) with
    | some (lo, hi, pend) => some (min p lo, max p hi, pend)
    | none => none
  | .moveLeft :: rest =>
    match bfProgBounds rest (p - 1) with
    | some (lo, hi, pend) => some (min p lo, max p hi, pend)
    | none => none
  | .increment :: rest =>
    match bfProgBounds rest p with
    | some (lo, hi, pend) => some (min p lo, max p hi, pend)
    | none => none
  | .decrement :: rest =>
    match bfProgBounds rest p with
    | some (lo, hi, pend) => some (min p lo, max p hi, pend)
    | none => none
  | .output :: rest =>
    match bfProgBounds rest p with
    | some (lo, hi, pend) => some (min p lo, max p hi, pend)
    | none => none
  | .input :: rest =>
    match bfProgBounds rest p with
    | some (lo, hi, pend) => some (min p lo, max p hi, pend)
    | none => none
  | .loop body :: rest =>
    match bfProgBounds body p with
    | some (blo, bhi, bp) =>
      if bp == p then
        match bfProgBounds rest p with
        | some (rlo, rhi, pend) => some (min p (min blo rlo), max p (max bhi rhi), pend)
        | none => none
      else none
    | none => none
termination_by sizeOf prog

theorem bfProgBounds_contains_start (prog : List BFInstruction) (p lo hi pend : Int)
    (h : bfProgBounds prog p = some (lo, hi, pend)) :
    lo ≤ p ∧ p ≤ hi := by
  cases prog with
  | nil =>
    simp only [bfProgBounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨le_rfl, le_rfl⟩
  | cons instr rest =>
    cases instr with
    | moveRight | moveLeft | increment | decrement | output | input =>
      simp only [bfProgBounds] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      · simp at h
    | loop body =>
      simp only [bfProgBounds] at h
      split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨min_le_left _ _, le_max_left _ _⟩
          · simp at h
        · simp at h
      · simp at h

theorem bfProgBounds_append (p1 p2 : List BFInstruction) (p lo1 hi1 pmid lo2 hi2 pend : Int)
    (h1 : bfProgBounds p1 p = some (lo1, hi1, pmid))
    (h2 : bfProgBounds p2 pmid = some (lo2, hi2, pend)) :
    bfProgBounds (p1 ++ p2) p = some (min lo1 lo2, max hi1 hi2, pend) := by
  induction p1 generalizing p lo1 hi1 with
  | nil =>
    simp only [bfProgBounds, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    obtain ⟨hlo2, hhi2⟩ := bfProgBounds_contains_start p2 p lo2 hi2 pend h2
    simp only [List.nil_append, h2, Option.some.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_⟩ <;> omega
  | cons instr rest ih =>
    cases instr with
    | moveRight =>
      simp only [bfProgBounds] at h1
      cases hrest : bfProgBounds rest (p + 1) with
      | none => simp [hrest] at h1
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        have hrec := ih (p + 1) rlo rhi hrest
        simp only [List.cons_append, bfProgBounds, hrec, Option.some.injEq, Prod.mk.injEq, and_true]
        refine ⟨?_, ?_⟩ <;> omega
    | moveLeft =>
      simp only [bfProgBounds] at h1
      cases hrest : bfProgBounds rest (p - 1) with
      | none => simp [hrest] at h1
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        have hrec := ih (p - 1) rlo rhi hrest
        simp only [List.cons_append, bfProgBounds, hrec, Option.some.injEq, Prod.mk.injEq, and_true]
        refine ⟨?_, ?_⟩ <;> omega
    | increment | decrement | output | input =>
      simp only [bfProgBounds] at h1
      cases hrest : bfProgBounds rest p with
      | none => simp [hrest] at h1
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        have hrec := ih p rlo rhi hrest
        simp only [List.cons_append, bfProgBounds, hrec, Option.some.injEq, Prod.mk.injEq, and_true]
        refine ⟨?_, ?_⟩ <;> omega
    | loop body =>
      simp only [bfProgBounds] at h1
      cases hbody : bfProgBounds body p with
      | none => simp [hbody] at h1
      | some vb =>
        rcases vb with ⟨blo, bhi, bp⟩
        simp only [hbody] at h1
        by_cases hbp : (bp == p) = true
        · simp only [hbp, ite_true] at h1
          cases hrest : bfProgBounds rest p with
          | none => simp [hrest] at h1
          | some vr =>
            rcases vr with ⟨rlo, rhi, rpend⟩
            simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl, rfl⟩ := h1
            have hrec := ih p rlo rhi hrest
            simp only [List.cons_append, bfProgBounds, hbody, hbp, ite_true, hrec,
              Option.some.injEq, Prod.mk.injEq, and_true]
            refine ⟨?_, ?_⟩ <;> omega
        · simp only [hbp] at h1
          exact absurd h1 (by simp)

theorem bfProgBounds_execOne_step {prog : List BFInstruction} {s : BFState}
    {prog' : List BFInstruction} {s' : BFState} {lo hi pend : Int}
    (hb : bfProgBounds prog s.pointer = some (lo, hi, pend))
    (hexec : bfExecOne prog s = some (prog', s')) :
    ∃ lo' hi', bfProgBounds prog' s'.pointer = some (lo', hi', pend) ∧ lo ≤ lo' ∧ hi' ≤ hi := by
  cases prog with
  | nil => simp [bfExecOne] at hexec
  | cons instr rest =>
    cases instr with
    | moveRight =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      simp only [bfProgBounds] at hb
      cases hrest : bfProgBounds rest (s.pointer + 1) with
      | none => simp [hrest] at hb
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨rlo, rhi, rfl, by omega, by omega⟩
    | moveLeft =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      simp only [bfProgBounds] at hb
      cases hrest : bfProgBounds rest (s.pointer - 1) with
      | none => simp [hrest] at hb
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨rlo, rhi, rfl, by omega, by omega⟩
    | increment =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      simp only [bfProgBounds] at hb
      cases hrest : bfProgBounds rest s.pointer with
      | none => simp [hrest] at hb
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨rlo, rhi, by simpa [BFState.write] using hrest, by omega, by omega⟩
    | decrement =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      simp only [bfProgBounds] at hb
      cases hrest : bfProgBounds rest s.pointer with
      | none => simp [hrest] at hb
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨rlo, rhi, by simpa [BFState.write] using hrest, by omega, by omega⟩
    | output =>
      simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      simp only [bfProgBounds] at hb
      cases hrest : bfProgBounds rest s.pointer with
      | none => simp [hrest] at hb
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨rlo, rhi, rfl, by omega, by omega⟩
    | input =>
      simp only [bfExecOne] at hexec
      simp only [bfProgBounds] at hb
      cases hrest : bfProgBounds rest s.pointer with
      | none => simp [hrest] at hb
      | some v =>
        rcases v with ⟨rlo, rhi, rpend⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        cases hbuf : s.inputBuf with
        | nil =>
          simp only [hbuf, Option.some.injEq, Prod.mk.injEq] at hexec
          obtain ⟨rfl, rfl⟩ := hexec
          exact ⟨rlo, rhi, by simpa [BFState.write] using hrest, by omega, by omega⟩
        | cons b bs =>
          simp only [hbuf, Option.some.injEq, Prod.mk.injEq] at hexec
          obtain ⟨rfl, rfl⟩ := hexec
          exact ⟨rlo, rhi, by simpa [BFState.write] using hrest, by omega, by omega⟩
    | loop body =>
      have hb_orig := hb
      simp only [bfProgBounds] at hb
      cases hbody : bfProgBounds body s.pointer with
      | none => simp [hbody] at hb
      | some vb =>
        rcases vb with ⟨blo, bhi, bp⟩
        simp only [hbody] at hb
        by_cases hbp : (bp == s.pointer) = true
        · simp only [hbp, ite_true] at hb
          cases hrest : bfProgBounds rest s.pointer with
          | none => simp [hrest] at hb
          | some vr =>
            rcases vr with ⟨rlo, rhi, rpend⟩
            simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl, rfl⟩ := hb
            simp only [bfExecOne] at hexec
            split at hexec
            · simp only [Option.some.injEq, Prod.mk.injEq] at hexec
              obtain ⟨rfl, rfl⟩ := hexec
              exact ⟨rlo, rhi, hrest, by omega, by omega⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at hexec
              obtain ⟨rfl, rfl⟩ := hexec
              have hbp_eq : bp = s.pointer := beq_iff_eq.mp hbp
              rw [hbp_eq] at hbody
              have happ := bfProgBounds_append body (.loop body :: rest) s.pointer
                blo bhi s.pointer
                (min s.pointer (min blo rlo)) (max s.pointer (max bhi rhi)) rpend
                hbody hb_orig
              have heq_prog : body ++ [.loop body] ++ rest = body ++ (.loop body :: rest) := by
                simp [List.append_assoc]
              rw [heq_prog]
              exact ⟨min blo (min s.pointer (min blo rlo)),
                max bhi (max s.pointer (max bhi rhi)), happ, by omega, by omega⟩
        · simp only [hbp] at hb
          exact absurd hb (by simp)

theorem bfRun_tape_outside_of_bfProgBounds
    (prog : List BFInstruction) (s : BFState) (fuel : Nat)
    (lo hi pend : Int)
    (hb : bfProgBounds prog s.pointer = some (lo, hi, pend))
    (r : BFState) (hr : bfRun prog s fuel = some r)
    (i : Int) (hi_out : i < lo ∨ hi < i) :
    r.tape i = s.tape i := by
  induction fuel generalizing prog s lo hi with
  | zero =>
    simp only [bfRun] at hr
    by_cases hempty : prog.isEmpty
    · rw [if_pos hempty] at hr; simp only [Option.some.injEq] at hr; subst hr; rfl
    · rw [if_neg hempty] at hr; simp at hr
  | succ n ih =>
    simp only [bfRun] at hr
    match hexec : bfExecOne prog s with
    | none =>
      rw [hexec] at hr; simp only [Option.some.injEq] at hr; subst hr; rfl
    | some (prog', s') =>
      rw [hexec] at hr
      obtain ⟨hlo_p, hhi_p⟩ := bfProgBounds_contains_start prog s.pointer lo hi pend hb
      have hi_ne : i ≠ s.pointer := by rcases hi_out with hlt | hgt <;> omega
      have hstep : s'.tape i = s.tape i := bfExecOne_tape_away hexec hi_ne
      obtain ⟨lo', hi', hb', hlo_le, hhi_le⟩ := bfProgBounds_execOne_step hb hexec
      have hi_out' : i < lo' ∨ hi' < i := by rcases hi_out with hlt | hgt <;> omega
      have hrec : r.tape i = s'.tape i := ih prog' s' lo' hi' hb' hr hi_out'
      rw [hrec, hstep]

assert_pure_kernel bfRunWithBounds_fst
assert_pure_kernel bfRunWithBounds_bounds_mono
assert_pure_kernel bfRunWithBounds_tape_outside
assert_pure_kernel bfRun_tape_outside_of_bfProgBounds

end PhysProof
