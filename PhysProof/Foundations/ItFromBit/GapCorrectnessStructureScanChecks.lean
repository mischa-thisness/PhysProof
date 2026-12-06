import PhysProof.Foundations.ItFromBit.GapCorrectnessStructureNative
import Mathlib.Util.AssertNoSorry

/-! The computationally-verified scan body properties. -/

set_option maxRecDepth 100000

namespace PhysProof

def scanBody : List BFInstruction :=
  [.decrement, .moveLeft, .input,
   .loop [.loop [.decrement], .moveLeft, .moveLeft,
          .loop [.decrement], .increment, .moveRight, .moveRight],
   .moveRight]

private def scanBody_cell10_check (c8 c9 c11 : UInt8) : Bool :=
  ([0, 1] : List Nat).all (fun c10 =>
    (List.range 31).all (fun cIdx =>
      (List.range 256).all (fun v =>
        let counter := (cIdx + 1).toUInt8
        let s : BFState :=
          { tape := fun j =>
              if j == 8 then c8 else if j == 9 then c9
              else if j == 10 then c10.toUInt8 else if j == 11 then c11
              else if j == 12 then 0 else if j == 13 then counter
              else 0,
            pointer := 13,
            inputBuf := [v.toUInt8],
            outputBuf := [] }
        match bfRun scanBody s 600 with
        | some s' => s'.tape 10 == cell10Update c10.toUInt8 v.toUInt8
        | none => false)))

private theorem scanBody_cell10_check_00 : scanBody_cell10_check 0 0 0 = true := by
  native_decide

private theorem scanBody_cell10_check_01 : scanBody_cell10_check 0 1 0 = true := by
  native_decide

private theorem scanBody_cell10_check_10 : scanBody_cell10_check 1 0 0 = true := by
  native_decide

private theorem scanBody_cell10_check_11 : scanBody_cell10_check 1 1 0 = true := by
  native_decide

private theorem scanBody_cell10_correct (c8 c9 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) :
    scanBody_cell10_check c8 c9 0 = true := by
  rcases hc8 with rfl | rfl <;> rcases hc9 with rfl | rfl
  · exact scanBody_cell10_check_00
  · exact scanBody_cell10_check_01
  · exact scanBody_cell10_check_10
  · exact scanBody_cell10_check_11

private def scanBody_fullCheck (c8 c9 : UInt8) : Bool :=
  ([0, 1] : List Nat).all (fun c10 =>
    (List.range 31).all (fun cIdx =>
      (List.range 256).all (fun v =>
        let counter := (cIdx + 1).toUInt8
        let s : BFState :=
          { tape := fun j =>
              if j == 8 then c8 else if j == 9 then c9
              else if j == 10 then c10.toUInt8 else if j == 11 then (0 : UInt8)
              else if j == 12 then 0 else if j == 13 then counter
              else 0,
            pointer := 13,
            inputBuf := [v.toUInt8],
            outputBuf := [] }
        match bfRun scanBody s 600 with
        | some s' =>
          s'.tape 8 == c8 && s'.tape 9 == c9 &&
          s'.tape 10 == cell10Update c10.toUInt8 v.toUInt8 &&
          s'.tape 12 == (0 : UInt8) &&
          s'.tape 13 == (counter - 1) &&
          s'.pointer == (13 : Int) &&
          s'.outputBuf == ([] : List UInt8)
        | none => false)))

private theorem scanBody_fullCheck_00 : scanBody_fullCheck 0 0 = true := by native_decide
private theorem scanBody_fullCheck_01 : scanBody_fullCheck 0 1 = true := by native_decide
private theorem scanBody_fullCheck_10 : scanBody_fullCheck 1 0 = true := by native_decide
private theorem scanBody_fullCheck_11 : scanBody_fullCheck 1 1 = true := by native_decide

private theorem scanBody_fullCheck_correct (c8 c9 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) :
    scanBody_fullCheck c8 c9 = true := by
  rcases hc8 with rfl | rfl <;> rcases hc9 with rfl | rfl
  · exact scanBody_fullCheck_00
  · exact scanBody_fullCheck_01
  · exact scanBody_fullCheck_10
  · exact scanBody_fullCheck_11

def scanBody_tapeCheck (c8 c9 : UInt8) : Bool :=
  ([0, 1] : List Nat).all (fun c10 =>
    (List.range 31).all (fun cIdx =>
      (List.range 256).all (fun v =>
        let counter := (cIdx + 1).toUInt8
        let s : BFState :=
          { tape := fun j =>
              if j == 8 then c8 else if j == 9 then c9
              else if j == 10 then c10.toUInt8 else if j == 11 then (0 : UInt8)
              else if j == 12 then 0 else if j == 13 then counter
              else 0,
            pointer := 13,
            inputBuf := [v.toUInt8],
            outputBuf := [] }
        let expectedTape : Int → UInt8 := fun j =>
          if j == 8 then c8 else if j == 9 then c9
          else if j == 10 then cell10Update c10.toUInt8 v.toUInt8
          else if j == 11 then (0 : UInt8)
          else if j == 12 then 0 else if j == 13 then (counter - 1)
          else 0
        match bfRun scanBody s 600 with
        | some s' =>
          (List.range 21).all (fun j => s'.tape j == expectedTape j) &&
          s'.tape (-1) == (0 : UInt8) && s'.tape 21 == (0 : UInt8) &&
          s'.inputBuf == ([] : List UInt8)
        | none => false)))

private theorem scanBody_tapeCheck_00 : scanBody_tapeCheck 0 0 = true := by native_decide
private theorem scanBody_tapeCheck_01 : scanBody_tapeCheck 0 1 = true := by native_decide
private theorem scanBody_tapeCheck_10 : scanBody_tapeCheck 1 0 = true := by native_decide
private theorem scanBody_tapeCheck_11 : scanBody_tapeCheck 1 1 = true := by native_decide

theorem scanBody_tapeCheck_correct (c8 c9 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) :
    scanBody_tapeCheck c8 c9 = true := by
  rcases hc8 with rfl | rfl <;> rcases hc9 with rfl | rfl
  · exact scanBody_tapeCheck_00
  · exact scanBody_tapeCheck_01
  · exact scanBody_tapeCheck_10
  · exact scanBody_tapeCheck_11

private def scanBody_wideTapeCheck (c8 c9 : UInt8) : Bool :=
  ([0, 1] : List Nat).all (fun c10 =>
    (List.range 31).all (fun cIdx =>
      (List.range 256).all (fun v =>
        let counter := (cIdx + 1).toUInt8
        let s : BFState :=
          { tape := fun j =>
              if j == 8 then c8 else if j == 9 then c9
              else if j == 10 then c10.toUInt8 else if j == 11 then (0 : UInt8)
              else if j == 12 then 0 else if j == 13 then counter
              else 0,
            pointer := 13,
            inputBuf := [v.toUInt8],
            outputBuf := [] }
        match bfRun scanBody s 600 with
        | some s' =>
          (List.range 600).all (fun j => s'.tape (-(j : Int) - 2) == (0 : UInt8)) &&
          (List.range 593).all (fun j => s'.tape ((j : Int) + 22) == (0 : UInt8))
        | none => false)))

private theorem scanBody_wideTapeCheck_00 : scanBody_wideTapeCheck 0 0 = true := by
  native_decide
private theorem scanBody_wideTapeCheck_01 : scanBody_wideTapeCheck 0 1 = true := by
  native_decide
private theorem scanBody_wideTapeCheck_10 : scanBody_wideTapeCheck 1 0 = true := by
  native_decide
private theorem scanBody_wideTapeCheck_11 : scanBody_wideTapeCheck 1 1 = true := by
  native_decide

private theorem scanBody_wideTapeCheck_correct (c8 c9 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) :
    scanBody_wideTapeCheck c8 c9 = true := by
  rcases hc8 with rfl | rfl <;> rcases hc9 with rfl | rfl
  · exact scanBody_wideTapeCheck_00
  · exact scanBody_wideTapeCheck_01
  · exact scanBody_wideTapeCheck_10
  · exact scanBody_wideTapeCheck_11

theorem scanBody_postState_single (c8 c9 : UInt8) (c10 : UInt8)
    (counter : UInt8) (v : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1)
    (hc10 : c10 = 0 ∨ c10 = 1)
    (hctr : 1 ≤ counter.toNat ∧ counter.toNat ≤ 31) :
    ∃ r, bfRun scanBody
        { tape := fun j =>
            if j == 8 then c8 else if j == 9 then c9
            else if j == 10 then c10 else if j == 11 then (0 : UInt8)
            else if j == 12 then 0 else if j == 13 then counter
            else 0,
          pointer := 13,
          inputBuf := [v],
          outputBuf := [] } 600 = some r ∧
      r.tape 8 = c8 ∧ r.tape 9 = c9 ∧
      r.tape 10 = cell10Update c10 v ∧
      r.tape 12 = 0 ∧ r.tape 13 = counter - 1 ∧
      r.pointer = 13 ∧ r.outputBuf = [] := by
  have hcheck := scanBody_fullCheck_correct c8 c9 hc8 hc9
  unfold scanBody_fullCheck at hcheck
  rw [List.all_eq_true] at hcheck
  have hc10_mem : c10.toNat ∈ ([0, 1] : List Nat) := by
    rcases hc10 with rfl | rfl <;> simp
  have hc10_check := hcheck c10.toNat hc10_mem
  rw [List.all_eq_true] at hc10_check
  have hcIdx_mem : counter.toNat - 1 ∈ List.range 31 := by
    rw [List.mem_range]; omega
  have hcIdx_check := hc10_check (counter.toNat - 1) hcIdx_mem
  rw [List.all_eq_true] at hcIdx_check
  have hv_mem : v.toNat ∈ List.range 256 := by
    rw [List.mem_range]; exact Nat.lt_of_lt_of_le v.toNat_lt (by omega)
  have hv_check := hcIdx_check v.toNat hv_mem
  have hctr_roundtrip : (counter.toNat - 1 + 1).toUInt8 = counter := by
    have h1 : counter.toNat - 1 + 1 = counter.toNat := Nat.sub_add_cancel hctr.1
    simp only [h1]
    exact show counter.toNat.toUInt8 = counter from by
      rw [Nat.toUInt8, UInt8.ofNat_toNat]
  have hc10_roundtrip : c10.toNat.toUInt8 = c10 := by
    rw [Nat.toUInt8, UInt8.ofNat_toNat]
  have hv_roundtrip : v.toNat.toUInt8 = v := by
    rw [Nat.toUInt8, UInt8.ofNat_toNat]
  simp (config := { zeta := true }) only [] at hv_check
  have hctr_eq : (counter.toNat - 1 + 1).toUInt8 = counter := by
    have : counter.toNat - 1 + 1 = counter.toNat := Nat.sub_add_cancel hctr.1
    rw [this, Nat.toUInt8, UInt8.ofNat_toNat]
  have hc10_eq : c10.toNat.toUInt8 = c10 := by
    rw [Nat.toUInt8, UInt8.ofNat_toNat]
  have hv_eq : v.toNat.toUInt8 = v := by
    rw [Nat.toUInt8, UInt8.ofNat_toNat]
  simp only [hctr_eq, hc10_eq, hv_eq] at hv_check
  generalize hrun : bfRun scanBody
      { tape := fun j =>
          if j == 8 then c8 else if j == 9 then c9
          else if j == 10 then c10 else if j == 11 then (0 : UInt8)
          else if j == 12 then 0 else if j == 13 then counter
          else 0,
        pointer := 13,
        inputBuf := [v],
        outputBuf := [] } 600 = result at hv_check ⊢
  cases result with
  | none => simp at hv_check
  | some s' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hv_check
    obtain ⟨⟨⟨⟨⟨⟨h8, h9⟩, h10⟩, h12⟩, h13⟩, hptr⟩, hout⟩ := hv_check
    exact ⟨s', rfl, h8, h9, h10, h12, h13, hptr, hout⟩

private theorem scanBody_suffix_noInput :
    BFProg.noInput [.loop [.loop [.decrement], .moveLeft, .moveLeft,
      .loop [.decrement], .increment, .moveRight, .moveRight], .moveRight] := by
  apply BFProg.noInputBool_imp; decide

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

theorem bitmapScanLoop_eq_loop_scanBody :
    bitmapScanLoop = [.loop scanBody] := by
  decide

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

def scanBodyPrefix : List BFInstruction :=
  [.decrement, .moveLeft, .input]

def scanBodySuffix : List BFInstruction :=
  [.loop [.loop [.decrement], .moveLeft, .moveLeft,
          .loop [.decrement], .increment, .moveRight, .moveRight],
   .moveRight]

theorem scanBody_eq_prefix_suffix :
    scanBody = scanBodyPrefix ++ scanBodySuffix := by
  decide

theorem scanBodySuffix_noInput : BFProg.noInput scanBodySuffix := by
  apply BFProg.noInputBool_imp; decide

theorem scanBodyPrefix_run (c8 c9 c10 counter : UInt8) (v : UInt8)
    (rest : List UInt8) (hctr : counter ≠ 0) :
    bfRun scanBodyPrefix (mkBitmapScanState c8 c9 c10 counter (v :: rest)) 3 =
      some { tape := fun j =>
               if j == 8 then c8 else if j == 9 then c9
               else if j == 10 then c10 else if j == 11 then (0 : UInt8)
               else if j == 12 then v else if j == 13 then (counter - 1)
               else 0,
             pointer := 12,
             inputBuf := rest,
             outputBuf := [] } := by
  unfold scanBodyPrefix
  rw [show (3 : Nat) = 2 + 1 from rfl,
      bfRun_succ_exec _ _ 2 _ _ rfl]
  rw [show (2 : Nat) = 1 + 1 from rfl,
      bfRun_succ_exec _ _ 1 _ _ rfl]
  rw [show (1 : Nat) = 0 + 1 from rfl,
      bfRun_succ_exec _ _ 0 _ _ rfl]
  simp only [bfRun, List.isEmpty, ite_true, Option.some.injEq]
  apply BFState.eq_of_all_eq
  ·
    funext j
    simp only [BFState.write, BFState.current, mkBitmapScanState, beq_iff_eq]
    split_ifs <;> simp_all
  ·
    simp [BFState.write, mkBitmapScanState]
  ·
    simp [BFState.write, mkBitmapScanState]
  ·
    simp [BFState.write, mkBitmapScanState]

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

theorem scanBody_wideTape_extract (c8 c9 c10 counter v : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1)
    (hc10 : c10 = 0 ∨ c10 = 1) (hctr : 1 ≤ counter.toNat ∧ counter.toNat ≤ 31)
    (r : BFState) (hr : bfRun scanBody
      { tape := fun j =>
          if j == 8 then c8 else if j == 9 then c9
          else if j == 10 then c10 else if j == 11 then (0 : UInt8)
          else if j == 12 then 0 else if j == 13 then counter
          else 0,
        pointer := 13, inputBuf := [v], outputBuf := [] } 600 = some r) :
    (∀ k : Nat, k < 600 → r.tape (-(k : Int) - 2) = 0) ∧
    (∀ k : Nat, k < 593 → r.tape ((k : Int) + 22) = 0) := by
  have hwide := scanBody_wideTapeCheck_correct c8 c9 hc8 hc9
  unfold scanBody_wideTapeCheck at hwide
  rw [List.all_eq_true] at hwide
  have hc10_mem : c10.toNat ∈ ([0, 1] : List Nat) := by
    rcases hc10 with rfl | rfl <;> simp
  have h1 := hwide c10.toNat hc10_mem
  rw [List.all_eq_true] at h1
  have hcIdx_mem : counter.toNat - 1 ∈ List.range 31 := by
    rw [List.mem_range]; omega
  have h2 := h1 (counter.toNat - 1) hcIdx_mem
  rw [List.all_eq_true] at h2
  have hv_mem : v.toNat ∈ List.range 256 := by
    rw [List.mem_range]; exact Nat.lt_of_lt_of_le v.toNat_lt (by omega)
  have h3 := h2 v.toNat hv_mem
  have hctr_eq : (counter.toNat - 1 + 1).toUInt8 = counter := by
    have : counter.toNat - 1 + 1 = counter.toNat := Nat.sub_add_cancel hctr.1
    rw [this, Nat.toUInt8, UInt8.ofNat_toNat]
  have hc10_eq : c10.toNat.toUInt8 = c10 := by rw [Nat.toUInt8, UInt8.ofNat_toNat]
  have hv_eq : v.toNat.toUInt8 = v := by rw [Nat.toUInt8, UInt8.ofNat_toNat]
  simp (config := { zeta := true }) only [] at h3
  simp only [hctr_eq, hc10_eq, hv_eq] at h3
  rw [hr] at h3
  simp only [Bool.and_eq_true] at h3
  obtain ⟨hneg, hpos⟩ := h3
  rw [List.all_eq_true] at hneg hpos
  constructor
  · intro k hk
    have := hneg k (List.mem_range.mpr hk)
    simp only [beq_iff_eq] at this
    exact this
  · intro k hk
    have := hpos k (List.mem_range.mpr hk)
    simp only [beq_iff_eq] at this
    exact this

def phases14_fullTape_check : Bool :=
  (List.range 256).all (fun n =>
    let byte0 := n.toUInt8
    let initial := BFState.initial (byte0 :: List.replicate 31 0)
    match bfRun bitmapPhases14 initial 21000 with
    | some s =>
      let c8 := s.tape 8
      let c9 := s.tape 9
      let c10 := s.tape 10
      s.outputBuf == ([] : List UInt8) &&
      s.inputBuf == (List.replicate 31 (0 : UInt8)) &&
      (List.range 21002).all (fun j =>
        s.tape j == (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)).tape j) &&
      (List.range 21001).all (fun j =>
        s.tape (-(j : Int) - 1) == (0 : UInt8))
    | none => false)

theorem phases14_fullTape_verified : phases14_fullTape_check = true := by
  native_decide

theorem phases14_canonical_state (byte0 : UInt8) :
    ∃ s, bfRun bitmapPhases14 (BFState.initial (byte0 :: List.replicate 31 0)) 21000 = some s ∧
    s.pointer = 13 ∧
    (s.tape 8 = 0 ∨ s.tape 8 = 1) ∧
    (s.tape 9 = 0 ∨ s.tape 9 = 1) ∧
    (s.tape 10 = 0 ∨ s.tape 10 = 1) ∧
    s.tape 11 = 0 ∧ s.tape 12 = 0 ∧ s.tape 13 = 31 ∧
    s.outputBuf = [] ∧
    s.inputBuf = List.replicate 31 0 ∧
    (∀ j : Nat, j < 21002 → s.tape j = (mkBitmapScanState (s.tape 8) (s.tape 9) (s.tape 10)
        31 (List.replicate 31 0)).tape j) ∧
    (∀ k : Nat, k < 21001 → s.tape (-(k : Int) - 1) = 0) := by
  have hcheck_scan := phases14_scanState_verified
  unfold phases14_scanState_check at hcheck_scan
  rw [List.all_eq_true] at hcheck_scan
  have hbyte0_mem : byte0.toNat ∈ List.range 256 := by
    rw [List.mem_range]; exact byte0.toNat_lt
  have h_scan := hcheck_scan byte0.toNat hbyte0_mem
  simp (config := { zeta := true }) only [] at h_scan
  rw [show byte0.toNat.toUInt8 = byte0 from by rw [Nat.toUInt8, UInt8.ofNat_toNat]] at h_scan
  have hcheck_full := phases14_fullTape_verified
  unfold phases14_fullTape_check at hcheck_full
  rw [List.all_eq_true] at hcheck_full
  have h_full := hcheck_full byte0.toNat hbyte0_mem
  simp (config := { zeta := true }) only [] at h_full
  rw [show byte0.toNat.toUInt8 = byte0 from by rw [Nat.toUInt8, UInt8.ofNat_toNat]] at h_full
  generalize hrun : bfRun bitmapPhases14
    (BFState.initial (byte0 :: List.replicate 31 0)) 21000 = result
    at h_scan h_full
  cases result with
  | none => simp at h_scan
  | some s =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h_scan
    obtain ⟨⟨⟨⟨⟨⟨hptr, hc8⟩, hc9⟩, hc10⟩, h11⟩, h12⟩, h13⟩ := h_scan
    simp (config := { zeta := true }) only [Bool.and_eq_true, beq_iff_eq] at h_full
    obtain ⟨⟨⟨hout, hinp⟩, hcells_pos⟩, hcells_neg⟩ := h_full
    rw [List.all_eq_true] at hcells_pos hcells_neg
    refine ⟨s, rfl, hptr, ?_, ?_, ?_, h11, h12, h13, hout, hinp, ?_, ?_⟩
    · rcases hc8 with h | h <;> [exact Or.inl h; exact Or.inr h]
    · rcases hc9 with h | h <;> [exact Or.inl h; exact Or.inr h]
    · rcases hc10 with h | h <;> [exact Or.inl h; exact Or.inr h]
    · intro j hj
      have := hcells_pos j (List.mem_range.mpr hj)
      simp only [beq_iff_eq] at this
      exact this
    · intro k hk
      have := hcells_neg k (List.mem_range.mpr hk)
      simp only [beq_iff_eq] at this
      exact this

theorem phases14_eq_mkBitmapScanState_canonical (byte0 : UInt8) :
    ∃ c8 c9 c10, (c8 = 0 ∨ c8 = 1) ∧ (c9 = 0 ∨ c9 = 1) ∧ (c10 = 0 ∨ c10 = 1) ∧
    bfRun bitmapPhases14 (BFState.initial (byte0 :: List.replicate 31 0)) 21000 =
      some (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)) := by
  obtain ⟨s, hrun, hptr, hc8, hc9, hc10, h11, h12, h13, hout, hinp,
    hcells_pos, hcells_neg⟩ := phases14_canonical_state byte0
  refine ⟨s.tape 8, s.tape 9, s.tape 10, hc8, hc9, hc10, ?_⟩
  rw [hrun]
  congr 1
  apply BFState.eq_of_all_eq
  ·
    funext j
    by_cases hj_nat : 0 ≤ j ∧ j < 21002
    ·
      have hj_toNat : j.toNat < 21002 := by omega
      have := hcells_pos j.toNat hj_toNat
      have hcast : (j.toNat : Int) = j := by omega
      rw [← hcast] at this ⊢
      exact this
    · push_neg at hj_nat
      by_cases hj_neg : j < 0
      ·
        by_cases hj_neg_range : -21001 ≤ j
        ·
          have hk : (-j - 1).toNat < 21001 := by omega
          have htape_zero := hcells_neg (-j - 1).toNat hk
          have hcast : (-((-j - 1).toNat : Int) - 1) = j := by omega
          rw [hcast] at htape_zero
          rw [htape_zero]
          simp only [mkBitmapScanState, beq_iff_eq]
          split_ifs <;> first | rfl | omega
        ·
          push_neg at hj_neg_range
          have hfar : (j - (BFState.initial (byte0 :: List.replicate 31 0)).pointer).natAbs > 21000 := by
            simp [BFState.initial]; omega
          have := bfRun_tape_far bitmapPhases14
            (BFState.initial (byte0 :: List.replicate 31 0)) 21000 s hrun j hfar
          rw [this]
          simp only [BFState.initial, mkBitmapScanState, beq_iff_eq]
          split_ifs <;> first | rfl | omega
      ·
        push_neg at hj_neg
        have hj_ge : j ≥ 21002 := by
          rcases hj_nat (by omega : 0 ≤ j) with h
          omega
        have hfar : (j - (BFState.initial (byte0 :: List.replicate 31 0)).pointer).natAbs > 21000 := by
          simp [BFState.initial]; omega
        have := bfRun_tape_far bitmapPhases14
          (BFState.initial (byte0 :: List.replicate 31 0)) 21000 s hrun j hfar
        rw [this]
        simp only [BFState.initial, mkBitmapScanState, beq_iff_eq]
        split_ifs <;> first | rfl | omega
  · exact hptr
  · exact hinp
  · exact hout

theorem phases14_eq_mkBitmapScanState (byte0 : UInt8) (tail : List UInt8) :
    ∃ c8 c9 c10, (c8 = 0 ∨ c8 = 1) ∧ (c9 = 0 ∨ c9 = 1) ∧ (c10 = 0 ∨ c10 = 1) ∧
    bfRun bitmapPhases14 (BFState.initial (byte0 :: tail)) 21000 =
      some (mkBitmapScanState c8 c9 c10 31 tail) := by
  obtain ⟨c8, c9, c10, hc8, hc9, hc10, hcan⟩ :=
    phases14_eq_mkBitmapScanState_canonical byte0
  refine ⟨c8, c9, c10, hc8, hc9, hc10, ?_⟩
  rw [bitmapPhases14_split] at hcan ⊢
  have hexec_tail : bfExecOne ([BFInstruction.input] ++ bitmapPhases24)
      (BFState.initial (byte0 :: tail)) =
      some (bitmapPhases24,
        { tape := fun j => if j == (0 : Int) then byte0 else 0,
          pointer := 0, inputBuf := tail, outputBuf := [] }) := by
    simp [bfExecOne, BFState.initial, BFState.write, BFState.current]
  have hexec_can : bfExecOne ([BFInstruction.input] ++ bitmapPhases24)
      (BFState.initial (byte0 :: List.replicate 31 0)) =
      some (bitmapPhases24,
        { tape := fun j => if j == (0 : Int) then byte0 else 0,
          pointer := 0, inputBuf := List.replicate 31 0, outputBuf := [] }) := by
    simp [bfExecOne, BFState.initial, BFState.write, BFState.current]
  rw [show (21000 : Nat) = 20999 + 1 from by omega,
      bfRun_succ_exec _ _ 20999 _ _ hexec_tail]
  rw [show (21000 : Nat) = 20999 + 1 from by omega,
      bfRun_succ_exec _ _ 20999 _ _ hexec_can] at hcan
  let post_tail : BFState :=
    { tape := fun i => if i == (0 : Int) then byte0 else 0,
      pointer := 0, inputBuf := tail, outputBuf := [] }
  let post_can : BFState :=
    { tape := fun i => if i == (0 : Int) then byte0 else 0,
      pointer := 0, inputBuf := List.replicate 31 0, outputBuf := [] }
  have hagree : BFState.agreeModInput post_can post_tail := ⟨rfl, rfl, rfl⟩
  have ⟨r2, hr2_run, hr2_agree⟩ := bfRun_agreeModInput_noInput bitmapPhases24
    post_can post_tail 20999 bitmapPhases24_noInput hagree
    (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)) hcan
  have hr2_inp : r2.inputBuf = tail :=
    bfRun_noInput_preserves_inputBuf bitmapPhases24 post_tail 20999
      bitmapPhases24_noInput r2 hr2_run
  have hr2_eq : r2 = mkBitmapScanState c8 c9 c10 31 tail := by
    obtain ⟨htape, hptr, hout⟩ := hr2_agree
    apply BFState.eq_of_all_eq
    ·
      trans (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)).tape
      · exact htape.symm
      · funext j; simp [mkBitmapScanState]
    ·
      trans (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)).pointer
      · exact hptr.symm
      · simp [mkBitmapScanState]
    · exact hr2_inp
    ·
      trans (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)).outputBuf
      · exact hout.symm
      · simp [mkBitmapScanState]
  rw [hr2_eq] at hr2_run
  exact hr2_run

def phase6_on_scanResult_check : Bool :=
  [0, 1].all (fun c8n =>
    [0, 1].all (fun c9n =>
      let c8 := (c8n : Nat).toUInt8
      let c9 := (c9n : Nat).toUInt8
      match bfRun bitmapPhase6 (mkBitmapScanState c8 c9 1 0 []) 100 with
      | some r =>
        r.outputBuf == [if c8 != 0 && c9 != 0 && (1 : UInt8) != 0 then 1 else 0]
      | none => false))

theorem phase6_on_scanResult_verified : phase6_on_scanResult_check = true := by
  decide +kernel

theorem phase6_output_on_scanResult (c8 c9 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) :
    ∃ r, bfRun bitmapPhase6 (mkBitmapScanState c8 c9 1 0 []) 100 = some r ∧
    r.outputBuf = [if c8 != 0 && c9 != 0 && (1 : UInt8) != 0 then 1 else 0] := by
  have hcheck := phase6_on_scanResult_verified
  unfold phase6_on_scanResult_check at hcheck
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hcheck
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ := hcheck
  rcases hc8 with rfl | rfl <;> rcases hc9 with rfl | rfl
  · generalize hrun : bfRun bitmapPhase6 (mkBitmapScanState 0 0 1 0 []) 100 = result at h00
    cases result with
    | none => simp at h00
    | some r =>
      simp only [beq_iff_eq] at h00
      exact ⟨r, rfl, h00⟩
  · generalize hrun : bfRun bitmapPhase6 (mkBitmapScanState 0 1 1 0 []) 100 = result at h01
    cases result with
    | none => simp at h01
    | some r =>
      simp only [beq_iff_eq] at h01
      exact ⟨r, rfl, h01⟩
  · generalize hrun : bfRun bitmapPhase6 (mkBitmapScanState 1 0 1 0 []) 100 = result at h10
    cases result with
    | none => simp at h10
    | some r =>
      simp only [beq_iff_eq] at h10
      exact ⟨r, rfl, h10⟩
  · generalize hrun : bfRun bitmapPhase6 (mkBitmapScanState 1 1 1 0 []) 100 = result at h11
    cases result with
    | none => simp at h11
    | some r =>
      simp only [beq_iff_eq] at h11
      exact ⟨r, rfl, h11⟩

def phases14_c8c9_expected_check : Bool :=
  (List.range 256).all (fun n =>
    let byte0 := n.toUInt8
    let initial := BFState.initial (byte0 :: List.replicate 31 0)
    match bfRun bitmapPhases14 initial 21000 with
    | some s =>
      [if s.tape 8 != 0 && s.tape 9 != 0 && (1 : UInt8) != 0 then (1 : UInt8) else 0] ==
        bitmapExpected byte0 true
    | none => false)

theorem phases14_c8c9_expected_verified :
    phases14_c8c9_expected_check = true := by
  native_decide

theorem phases14_phase6_gives_expected (byte0 : UInt8) (c8 c9 c10 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) (hc10 : c10 = 0 ∨ c10 = 1)
    (hphases14 : bfRun bitmapPhases14 (BFState.initial (byte0 :: List.replicate 31 0)) 21000 =
      some (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0))) :
    [if c8 != 0 && c9 != 0 && (1 : UInt8) != 0 then (1 : UInt8) else 0] =
      bitmapExpected byte0 true := by
  have hcheck := phases14_c8c9_expected_verified
  unfold phases14_c8c9_expected_check at hcheck
  rw [List.all_eq_true] at hcheck
  have hbyte0_mem : byte0.toNat ∈ List.range 256 := by
    rw [List.mem_range]; exact byte0.toNat_lt
  have h := hcheck byte0.toNat hbyte0_mem
  simp (config := { zeta := true }) only [] at h
  rw [show byte0.toNat.toUInt8 = byte0 from by rw [Nat.toUInt8, UInt8.ofNat_toNat]] at h
  rw [hphases14] at h
  simp only [mkBitmapScanState] at h
  simp only [show ((8 : Int) == 8) = true from by decide,
    show ((8 : Int) == 9) = false from by decide,
    show ((9 : Int) == 8) = false from by decide,
    show ((9 : Int) == 9) = true from by decide,
    ite_true, beq_iff_eq] at h
  exact h

end PhysProof

namespace PhysProof
assert_no_sorry scanBodyPrefix_run
assert_no_sorry scanBody_postState_single
end PhysProof
