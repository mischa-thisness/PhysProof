import PhysProof.Foundations.ItFromBit.GapCorrectnessComputation

/-! GapCorrectnessFrames: Scan Loop Frame Condition Checks — Split from `GapCorrectnessComputation.lean` to reduce compiled native_decide code size per module. -/

set_option maxRecDepth 100000

namespace PhysProof

theorem bfExecOne_tape_away {prog : List BFInstruction} {s : BFState}
    {p : List BFInstruction} {s' : BFState}
    (h : bfExecOne prog s = some (p, s'))
    {i : Int} (hi : i ≠ s.pointer) : s'.tape i = s.tape i := by
  cases prog with
  | nil => simp [bfExecOne] at h
  | cons instr rest =>
    cases instr with
    | moveRight =>
      simp [bfExecOne] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | moveLeft =>
      simp [bfExecOne] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | increment =>
      simp [bfExecOne] at h; obtain ⟨rfl, rfl⟩ := h
      simp [BFState.write]; intro heq; exact absurd heq hi
    | decrement =>
      simp [bfExecOne] at h; obtain ⟨rfl, rfl⟩ := h
      simp [BFState.write]; intro heq; exact absurd heq hi
    | output =>
      simp [bfExecOne] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | input =>
      simp only [bfExecOne] at h
      cases hs : s.inputBuf with
      | nil =>
        rw [hs] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
        simp [BFState.write]; intro heq; exact absurd heq hi
      | cons b bs =>
        rw [hs] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
        simp [BFState.write]; intro heq; exact absurd heq hi
    | loop body =>
      simp only [bfExecOne] at h
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
      · simp at h; obtain ⟨rfl, rfl⟩ := h; rfl

private def bitmapScanBody' : List BFInstruction :=
  [.decrement, .moveLeft, .input,
   .loop [.loop [.decrement], .moveLeft, .moveLeft,
          .loop [.decrement], .increment, .moveRight, .moveRight],
   .moveRight]

private def mkBitmapScanState (c8 c9 c10 c11 counter v : UInt8)
    (moreInput : List UInt8) : BFState :=
  { tape := fun j =>
      if j == 8 then c8 else if j == 9 then c9
      else if j == 10 then c10 else if j == 11 then c11
      else if j == 12 then 0 else if j == 13 then counter
      else 0,
    pointer := 13,
    inputBuf := v :: moreInput,
    outputBuf := [] }

private def scanIterFrameCheck (c8 c9 c11 : UInt8) : Bool :=
  ([0, 1] : List Nat).all (fun c10 =>
    (List.range 31).all (fun cIdx =>
      (List.range 256).all (fun v =>
        let s := mkBitmapScanState c8 c9 c10.toUInt8 c11 (cIdx + 1).toUInt8 v.toUInt8 []
        match bfRun bitmapScanBody' s 600 with
        | some s' =>
          s'.tape 8 == c8 && s'.tape 9 == c9 && s'.tape 11 == c11 &&
          s'.tape 12 == 0 && s'.tape 13 == cIdx.toUInt8 &&
          s'.pointer == 13 && s'.outputBuf == [] &&
          (if v.toUInt8 == (0 : UInt8) then s'.tape 10 == c10.toUInt8
           else s'.tape 10 == 1)
        | none => false)))

theorem scan_iter_frame_0 : scanIterFrameCheck 0 0 0 = true := by native_decide

theorem scan_iter_frame_255 : scanIterFrameCheck 255 255 255 = true := by native_decide

theorem scan_iter_frame_010 : scanIterFrameCheck 0 1 0 = true := by native_decide

theorem scan_iter_frame_100 : scanIterFrameCheck 1 0 0 = true := by native_decide

theorem scan_iter_frame_110 : scanIterFrameCheck 1 1 0 = true := by native_decide

theorem scan_iter_frame_phase14 (c8 c9 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) :
    scanIterFrameCheck c8 c9 0 = true := by
  rcases hc8 with rfl | rfl <;> rcases hc9 with rfl | rfl
  · exact scan_iter_frame_0
  · exact scan_iter_frame_010
  · exact scan_iter_frame_100
  · exact scan_iter_frame_110

end PhysProof
