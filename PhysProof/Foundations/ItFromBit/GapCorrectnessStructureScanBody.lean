import PhysProof.Foundations.ItFromBit.GapCorrectnessStructureTapeBounds

/-! Scan-Body Verification — Scan-body execution checks, prefix/suffix decomposition, and pure-kernel wide-tape excursion extraction. -/

set_option maxRecDepth 100000

namespace PhysProof

def scanBody : List BFInstruction :=
  [.decrement, .moveLeft, .input,
   .loop [.loop [.decrement], .moveLeft, .moveLeft,
          .loop [.decrement], .increment, .moveRight, .moveRight],
   .moveRight]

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

private theorem scanBody_fullCheck_all (c8 c9 : UInt8) : scanBody_fullCheck c8 c9 = true := by
  unfold scanBody_fullCheck
  rw [List.all_eq_true]; intro c10 hc10
  rw [List.all_eq_true]; intro cIdx _
  rw [List.all_eq_true]; intro v _
  have hc10_val : c10 = 0 ∨ c10 = 1 := by simp at hc10; exact hc10
  have hc10_le : c10.toUInt8.toNat ≤ 1 := by
    rcases hc10_val with rfl | rfl <;> decide +kernel
  have hv_le : v.toUInt8.toNat ≤ 255 := Nat.lt_succ_iff.mp v.toUInt8.toNat_lt
  set counter := (cIdx + 1).toUInt8
  let s : BFState :=
    { tape := fun j =>
        if j == 8 then c8 else if j == 9 then c9
        else if j == 10 then c10.toUInt8 else if j == 11 then (0 : UInt8)
        else if j == 12 then 0 else if j == 13 then counter
        else 0,
      pointer := 13, inputBuf := [v.toUInt8], outputBuf := [] }
  have ht10 : s.tape 10 = c10.toUInt8 := by simp [s]
  have hfuel : (if v.toUInt8 == 0 then 5 else
      13 + 2 * v.toUInt8.toNat + 2 * (s.tape 10).toNat) ≤ 600 := by
    rw [ht10]; split_ifs <;> omega
  have hrun := bfRun_bitmapScanBodyProg s v.toUInt8 [] rfl rfl 600 hfuel
  have hbody : scanBody = bitmapScanBodyProg := rfl
  dsimp only
  rw [hbody, hrun]
  have ht8 : s.tape 8 = c8 := by simp [s]
  have ht9 : s.tape 9 = c9 := by simp [s]
  have ht13 : s.tape 13 = counter := by simp [s]
  simp only [Bool.and_eq_true, beq_iff_eq, cell10Update]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, rfl⟩, ?_⟩, trivial⟩, rfl⟩
  · simpa using ht8
  · simpa using ht9
  · simp [ht10]
  · simpa using ht13

private theorem scanBody_fullCheck_00 : scanBody_fullCheck 0 0 = true :=
  scanBody_fullCheck_all 0 0
private theorem scanBody_fullCheck_01 : scanBody_fullCheck 0 1 = true :=
  scanBody_fullCheck_all 0 1
private theorem scanBody_fullCheck_10 : scanBody_fullCheck 1 0 = true :=
  scanBody_fullCheck_all 1 0
private theorem scanBody_fullCheck_11 : scanBody_fullCheck 1 1 = true :=
  scanBody_fullCheck_all 1 1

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

private theorem scanBody_tapeCheck_all (c8 c9 : UInt8) : scanBody_tapeCheck c8 c9 = true := by
  unfold scanBody_tapeCheck
  rw [List.all_eq_true]; intro c10 hc10
  rw [List.all_eq_true]; intro cIdx _
  rw [List.all_eq_true]; intro v _
  have hc10_val : c10 = 0 ∨ c10 = 1 := by simp at hc10; exact hc10
  have hc10_le : c10.toUInt8.toNat ≤ 1 := by
    rcases hc10_val with rfl | rfl <;> decide +kernel
  have hv_le : v.toUInt8.toNat ≤ 255 := Nat.lt_succ_iff.mp v.toUInt8.toNat_lt
  set counter := (cIdx + 1).toUInt8
  let s : BFState :=
    { tape := fun j =>
        if j == 8 then c8 else if j == 9 then c9
        else if j == 10 then c10.toUInt8 else if j == 11 then (0 : UInt8)
        else if j == 12 then 0 else if j == 13 then counter
        else 0,
      pointer := 13, inputBuf := [v.toUInt8], outputBuf := [] }
  let expectedTape : Int → UInt8 := fun j =>
    if j == 8 then c8 else if j == 9 then c9
    else if j == 10 then cell10Update c10.toUInt8 v.toUInt8
    else if j == 11 then (0 : UInt8)
    else if j == 12 then 0 else if j == 13 then (counter - 1)
    else 0
  have ht10 : s.tape 10 = c10.toUInt8 := by simp [s]
  have hfuel : (if v.toUInt8 == 0 then 5 else
      13 + 2 * v.toUInt8.toNat + 2 * (s.tape 10).toNat) ≤ 600 := by
    rw [ht10]; split_ifs <;> omega
  have hrun := bfRun_bitmapScanBodyProg s v.toUInt8 [] rfl rfl 600 hfuel
  have hbody : scanBody = bitmapScanBodyProg := rfl
  dsimp only
  rw [hbody, hrun]
  have ht13 : s.tape 13 = counter := by simp [s]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, trivial⟩
  · intro j _
    simp only [s, cell10Update, beq_iff_eq]
    by_cases h10 : (j : Int) = 10
    · simp [h10]
    · by_cases h12 : (j : Int) = 12
      · simp [h12]
      · by_cases h13 : (j : Int) = 13
        · simp [h13]
        · simp [h10, h12, h13]
  · simp [s]
  · simp [s]

private theorem scanBody_tapeCheck_00 : scanBody_tapeCheck 0 0 = true :=
  scanBody_tapeCheck_all 0 0
private theorem scanBody_tapeCheck_01 : scanBody_tapeCheck 0 1 = true :=
  scanBody_tapeCheck_all 0 1
private theorem scanBody_tapeCheck_10 : scanBody_tapeCheck 1 0 = true :=
  scanBody_tapeCheck_all 1 0
private theorem scanBody_tapeCheck_11 : scanBody_tapeCheck 1 1 = true :=
  scanBody_tapeCheck_all 1 1

theorem scanBody_tapeCheck_correct (c8 c9 : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1) :
    scanBody_tapeCheck c8 c9 = true := by
  rcases hc8 with rfl | rfl <;> rcases hc9 with rfl | rfl
  · exact scanBody_tapeCheck_00
  · exact scanBody_tapeCheck_01
  · exact scanBody_tapeCheck_10
  · exact scanBody_tapeCheck_11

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

theorem bitmapScanLoop_eq_loop_scanBody :
    bitmapScanLoop = [.loop scanBody] := by
  decide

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
    (rest : List UInt8) :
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
  · funext j
    simp only [BFState.write, BFState.current, mkBitmapScanState, beq_iff_eq]
    split_ifs <;> simp_all
  · simp [BFState.write, mkBitmapScanState]
  · simp [BFState.write, mkBitmapScanState]
  · simp [BFState.write, mkBitmapScanState]

theorem scanBody_bfProgBounds : bfProgBounds scanBody 13 = some (10, 13, 13) := by
  decide +kernel

theorem scanBody_tape_outside (s : BFState) (fuel : Nat) (r : BFState)
    (hptr : s.pointer = 13) (hr : bfRun scanBody s fuel = some r)
    (i : Int) (hi : i < 10 ∨ 13 < i) :
    r.tape i = s.tape i :=
  bfRun_tape_outside_of_bfProgBounds scanBody s fuel 10 13 13
    (hptr ▸ scanBody_bfProgBounds) r hr i hi

theorem scanBody_wideTape_extract (c8 c9 c10 counter v : UInt8)
    (_hc8 : c8 = 0 ∨ c8 = 1) (_hc9 : c9 = 0 ∨ c9 = 1)
    (_hc10 : c10 = 0 ∨ c10 = 1) (_hctr : 1 ≤ counter.toNat ∧ counter.toNat ≤ 31)
    (r : BFState) (hr : bfRun scanBody
      { tape := fun j =>
          if j == 8 then c8 else if j == 9 then c9
          else if j == 10 then c10 else if j == 11 then (0 : UInt8)
          else if j == 12 then 0 else if j == 13 then counter
          else 0,
        pointer := 13, inputBuf := [v], outputBuf := [] } 600 = some r) :
    (∀ k : Nat, k < 600 → r.tape (-(k : Int) - 2) = 0) ∧
    (∀ k : Nat, k < 593 → r.tape ((k : Int) + 22) = 0) := by
  constructor
  · intro k _hk
    have h := scanBody_tape_outside _ 600 r rfl hr (-(k : Int) - 2) (Or.inl (by omega))
    rw [h]
    simp only [beq_iff_eq]
    split_ifs <;> first | rfl | omega
  · intro k _hk
    have h := scanBody_tape_outside _ 600 r rfl hr ((k : Int) + 22) (Or.inr (by omega))
    rw [h]
    simp only [beq_iff_eq]
    split_ifs <;> first | rfl | omega

assert_pure_kernel scanBody_bfProgBounds
assert_pure_kernel scanBody_tape_outside
assert_pure_kernel scanBody_wideTape_extract
assert_no_sorry scanBodyPrefix_run
assert_no_sorry scanBody_postState_single

end PhysProof
