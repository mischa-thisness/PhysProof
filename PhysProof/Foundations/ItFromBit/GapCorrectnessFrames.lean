import PhysProof.Foundations.ItFromBit.GapCorrectnessComputation

/-! GapCorrectnessFrames — Kernel-verified scan-loop frame condition checks for the bitmap gap detector. -/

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

private theorem scanIterFrameCheck_eq_true (c8 c9 c11 : UInt8) :
    scanIterFrameCheck c8 c9 c11 = true := by
  unfold scanIterFrameCheck
  rw [List.all_eq_true]; intro c10 hc10
  rw [List.all_eq_true]; intro cIdx hcIdx
  rw [List.all_eq_true]; intro v hv
  have hc10_val : c10 = 0 ∨ c10 = 1 := by simp at hc10; exact hc10
  have hcIdx_lt : cIdx < 31 := List.mem_range.mp hcIdx
  have hc10_le : c10.toUInt8.toNat ≤ 1 := by
    rcases hc10_val with rfl | rfl <;> decide +kernel
  have hv_le : v.toUInt8.toNat ≤ 255 := Nat.lt_succ_iff.mp v.toUInt8.toNat_lt
  set s := mkBitmapScanState c8 c9 c10.toUInt8 c11 (cIdx + 1).toUInt8 v.toUInt8 []
  have ht10 : s.tape 10 = c10.toUInt8 := by simp [s, mkBitmapScanState]
  have hfuel : (if v.toUInt8 == 0 then 5 else
      13 + 2 * v.toUInt8.toNat + 2 * (s.tape 10).toNat) ≤ 600 := by
    rw [ht10]; split_ifs <;> omega
  have hrun := bfRun_bitmapScanBodyProg s v.toUInt8 [] rfl rfl 600 hfuel
  have hbody : bitmapScanBody' = bitmapScanBodyProg := rfl
  simp only [hbody, hrun]
  have hdec : (cIdx + 1).toUInt8 - 1 = cIdx.toUInt8 := by
    apply UInt8.toNat_inj.mp
    have h1 : (1 : UInt8).toNat = 1 := rfl
    have hlo : (cIdx + 1).toUInt8.toNat = cIdx + 1 := by
      change (BitVec.ofNat 8 (cIdx + 1)).toNat = cIdx + 1
      simp only [BitVec.toNat_ofNat]; omega
    have hhi : cIdx.toUInt8.toNat = cIdx := by
      change (BitVec.ofNat 8 cIdx).toNat = cIdx
      simp only [BitVec.toNat_ofNat]; omega
    rw [UInt8.toNat_sub, h1, hlo, hhi]; omega
  have ht8 : s.tape 8 = c8 := by simp [s, mkBitmapScanState]
  have ht9 : s.tape 9 = c9 := by simp [s, mkBitmapScanState]
  have ht11 : s.tape 11 = c11 := by simp [s, mkBitmapScanState]
  have ht13 : s.tape 13 = (cIdx + 1).toUInt8 := by simp [s, mkBitmapScanState]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa using ht8
  · simpa using ht9
  · simpa using ht11
  · rfl
  · simp [ht13, hdec]
  · trivial
  · trivial
  · by_cases hv0 : v.toUInt8 = 0
    · simp [hv0, ht10]
    · simp [hv0]

theorem scan_iter_frame_0 : scanIterFrameCheck 0 0 0 = true :=
  scanIterFrameCheck_eq_true 0 0 0

theorem scan_iter_frame_255 : scanIterFrameCheck 255 255 255 = true :=
  scanIterFrameCheck_eq_true 255 255 255

theorem scan_iter_frame_010 : scanIterFrameCheck 0 1 0 = true :=
  scanIterFrameCheck_eq_true 0 1 0

theorem scan_iter_frame_100 : scanIterFrameCheck 1 0 0 = true :=
  scanIterFrameCheck_eq_true 1 0 0

theorem scan_iter_frame_110 : scanIterFrameCheck 1 1 0 = true :=
  scanIterFrameCheck_eq_true 1 1 0

theorem scan_iter_frame_phase14 (c8 c9 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) :
    scanIterFrameCheck c8 c9 0 = true := by
  rcases hc8 with rfl | rfl <;> rcases hc9 with rfl | rfl
  · exact scan_iter_frame_0
  · exact scan_iter_frame_010
  · exact scan_iter_frame_100
  · exact scan_iter_frame_110

end PhysProof
