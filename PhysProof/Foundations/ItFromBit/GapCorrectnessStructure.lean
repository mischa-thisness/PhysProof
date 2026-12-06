import PhysProof.Foundations.ItFromBit.GapCorrectnessStructureScanChecks
import Mathlib.Util.AssertNoSorry

/-! GapCorrectnessStructure: Active Proof Targets — The lightweight, frequently-edited portion of the bitmap correctness proof. -/

namespace PhysProof

private theorem scanBody_stateEq (c8 c9 c10 counter v : UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1)
    (hc10 : c10 = 0 ∨ c10 = 1) (hctr : 1 ≤ counter.toNat ∧ counter.toNat ≤ 31) :
    bfRun scanBody
      (mkBitmapScanState c8 c9 c10 counter [v]) 600 =
    some (mkBitmapScanState c8 c9 (cell10Update c10 v) (counter - 1) []) := by
  obtain ⟨r, hr_run, hr8, hr9, hr10, hr12, hr13, hr_ptr, hr_out⟩ :=
    scanBody_postState_single c8 c9 c10 counter v hc8 hc9 hc10 hctr
  conv_lhs => rw [show mkBitmapScanState c8 c9 c10 counter [v] =
    { tape := fun j =>
        if j == 8 then c8 else if j == 9 then c9
        else if j == 10 then c10 else if j == 11 then (0 : UInt8)
        else if j == 12 then 0 else if j == 13 then counter
        else 0,
      pointer := 13, inputBuf := [v], outputBuf := [] }
    from rfl]
  rw [hr_run]
  congr 1
  have htapeCheck := scanBody_tapeCheck_correct c8 c9 hc8 hc9
  unfold scanBody_tapeCheck at htapeCheck
  rw [List.all_eq_true] at htapeCheck
  have hc10_mem : c10.toNat ∈ ([0, 1] : List Nat) := by
    rcases hc10 with rfl | rfl <;> simp
  have hc10_check := htapeCheck c10.toNat hc10_mem
  rw [List.all_eq_true] at hc10_check
  have hcIdx_mem : counter.toNat - 1 ∈ List.range 31 := by
    rw [List.mem_range]; omega
  have hcIdx_check := hc10_check (counter.toNat - 1) hcIdx_mem
  rw [List.all_eq_true] at hcIdx_check
  have hv_mem : v.toNat ∈ List.range 256 := by
    rw [List.mem_range]; exact Nat.lt_of_lt_of_le v.toNat_lt (by omega)
  have hv_check := hcIdx_check v.toNat hv_mem
  have hctr_eq : (counter.toNat - 1 + 1).toUInt8 = counter := by
    have : counter.toNat - 1 + 1 = counter.toNat := Nat.sub_add_cancel hctr.1
    rw [this, Nat.toUInt8, UInt8.ofNat_toNat]
  have hc10_eq : c10.toNat.toUInt8 = c10 := by
    rw [Nat.toUInt8, UInt8.ofNat_toNat]
  have hv_eq : v.toNat.toUInt8 = v := by
    rw [Nat.toUInt8, UInt8.ofNat_toNat]
  simp (config := { zeta := true }) only [] at hv_check
  simp only [hctr_eq, hc10_eq, hv_eq] at hv_check
  rw [hr_run] at hv_check
  simp only [Bool.and_eq_true, beq_iff_eq] at hv_check
  obtain ⟨⟨⟨htape_range, htape_neg1⟩, htape_21⟩, hinpBuf⟩ := hv_check
  rw [List.all_eq_true] at htape_range
  simp only [beq_iff_eq] at htape_range
  obtain ⟨hwide_neg, hwide_pos⟩ :=
    scanBody_wideTape_extract c8 c9 c10 counter v hc8 hc9 hc10
      hctr r hr_run
  have hfar : ∀ (j : Int), (j - 13).natAbs > 600 →
      r.tape j = (mkBitmapScanState c8 c9 c10 counter [v]).tape j := by
    intro j hj
    exact bfRun_tape_far scanBody
      (mkBitmapScanState c8 c9 c10 counter [v]) 600 r
      hr_run j (by simp [mkBitmapScanState]; exact hj)
  apply BFState.eq_of_all_eq
  ·
    funext j
    simp only [mkBitmapScanState, beq_iff_eq]
    by_cases hj_near : ∃ n : Nat, n < 21 ∧ j = (n : Int)
    · obtain ⟨n, hn_lt, rfl⟩ := hj_near
      exact htape_range n (List.mem_range.mpr hn_lt)
    · by_cases hj_neg1 : j = -1
      · subst hj_neg1; exact htape_neg1
      · by_cases hj_21 : j = 21
        · subst hj_21; exact htape_21
        ·
          have hj_outside : j < -1 ∨ j > 21 := by
            by_contra h
            push_neg at h
            obtain ⟨hlo, hhi⟩ := h
            apply hj_near
            exact ⟨(j - 0).toNat, by omega, by omega⟩
          have hj_exp : (if j = 8 then c8
              else if j = 9 then c9
              else if j = 10 then cell10Update c10 v
              else if j = 11 then (0 : UInt8)
              else if j = 12 then (0 : UInt8)
              else if j = 13 then (counter - 1)
              else (0 : UInt8)) = 0 := by
            split_ifs with h8 h9 h10 h11 h12 h13
            all_goals first
              | rfl
              | (rcases hj_outside with hlt | hgt <;> omega)
          rw [hj_exp]
          by_cases hj_lo : j ≥ -601
          · by_cases hj_hi : j ≤ 614
            · rcases hj_outside with hlt | hgt
              ·
                have : (-j - 2).toNat < 600 := by omega
                have := hwide_neg (-j - 2).toNat this
                convert this using 1; congr 1; omega
              ·
                have : (j - 22).toNat < 593 := by omega
                have := hwide_pos (j - 22).toNat this
                convert this using 1; congr 1; omega
            ·
              rw [hfar j (by omega)]
              simp only [mkBitmapScanState, beq_iff_eq]
              split_ifs <;> first | rfl | omega
          ·
            rw [hfar j (by omega)]
            simp only [mkBitmapScanState, beq_iff_eq]
            split_ifs <;> first | rfl | omega
  ·
    exact hr_ptr
  ·
    exact hinpBuf
  ·
    exact hr_out

private theorem scanBody_prefix_step (c8 c9 c10 counter v : UInt8) (buf : List UInt8)
    (_hctr : counter ≠ 0) (n : Nat) :
    bfRun scanBody (mkBitmapScanState c8 c9 c10 counter (v :: buf)) (n + 3) =
    bfRun scanBodySuffix
      { tape := fun j =>
          if j == 8 then c8 else if j == 9 then c9
          else if j == 10 then c10 else if j == 11 then (0 : UInt8)
          else if j == 12 then v else if j == 13 then (counter - 1)
          else 0,
        pointer := 12, inputBuf := buf, outputBuf := [] } n := by
  unfold scanBody
  rw [show n + 3 = (n + 2) + 1 from by omega,
      bfRun_succ_exec _ _ (n + 2) _ _ rfl]
  rw [show n + 2 = (n + 1) + 1 from by omega,
      bfRun_succ_exec _ _ (n + 1) _ _ rfl]
  rw [show n + 1 = n + 1 from rfl,
      bfRun_succ_exec _ _ n _ _ rfl]
  change bfRun scanBodySuffix _ n = bfRun scanBodySuffix _ n
  congr 1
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

private theorem scanBody_inputBuf_ext (c8 c9 c10 counter : UInt8) (v : UInt8) (rest : List UInt8)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1)
    (hc10 : c10 = 0 ∨ c10 = 1) (hctr : 1 ≤ counter.toNat ∧ counter.toNat ≤ 31) :
    bfRun scanBody (mkBitmapScanState c8 c9 c10 counter (v :: rest)) 600 =
      some { (mkBitmapScanState c8 c9 (cell10Update c10 v) (counter - 1) []) with
             inputBuf := rest } := by
  have hctr_ne : counter ≠ 0 := by intro h; subst h; simp at hctr
  have hnoInput := scanBodySuffix_noInput
  let mid_tape : Int → UInt8 := fun j =>
    if j == 8 then c8 else if j == 9 then c9
    else if j == 10 then c10 else if j == 11 then (0 : UInt8)
    else if j == 12 then v else if j == 13 then (counter - 1)
    else 0
  let mid_single : BFState :=
    { tape := mid_tape, pointer := 12, inputBuf := [], outputBuf := [] }
  let mid_multi : BFState :=
    { tape := mid_tape, pointer := 12, inputBuf := rest, outputBuf := [] }
  let expected := mkBitmapScanState c8 c9 (cell10Update c10 v) (counter - 1) []
  have hsingle := scanBody_stateEq c8 c9 c10 counter v hc8 hc9 hc10 hctr
  have hstep_single : bfRun scanBody (mkBitmapScanState c8 c9 c10 counter [v]) 600 =
      bfRun scanBodySuffix mid_single 597 := by
    exact scanBody_prefix_step c8 c9 c10 counter v [] hctr_ne 597
  have hsuffix_597 : bfRun scanBodySuffix mid_single 597 = some expected := by
    rw [← hstep_single]; exact hsingle
  have hstep_multi : bfRun scanBody (mkBitmapScanState c8 c9 c10 counter (v :: rest)) 600 =
      bfRun scanBodySuffix mid_multi 597 := by
    exact scanBody_prefix_step c8 c9 c10 counter v rest hctr_ne 597
  have hmid_agree : BFState.agreeModInput mid_single mid_multi := ⟨rfl, rfl, rfl⟩
  have hagree := bfRun_agreeModInput_noInput scanBodySuffix
    mid_single mid_multi 597 hnoInput hmid_agree expected hsuffix_597
  obtain ⟨r2, hr2_run, hr2_agree⟩ := hagree
  have hr2_inp : r2.inputBuf = rest :=
    bfRun_noInput_preserves_inputBuf scanBodySuffix mid_multi 597 hnoInput r2 hr2_run
  rw [hstep_multi, hr2_run]
  congr 1
  obtain ⟨htape_eq, hptr_eq, hout_eq⟩ := hr2_agree
  apply BFState.eq_of_all_eq
  · rw [htape_eq]
  · rw [hptr_eq]
  · exact hr2_inp
  · rw [hout_eq]

private theorem bitmapScanLoop_postState (c8 c9 c10 : UInt8) (tail : List UInt8) (n : Nat)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1)
    (hc10 : c10 = 0 ∨ c10 = 1) (htlen : tail.length = n) (hn : n ≤ 31)
    (fuel : Nat) (hfuel : n * 602 + 1 ≤ fuel) :
    ∃ s', bfRun bitmapScanLoop
      (mkBitmapScanState c8 c9 c10 n.toUInt8 tail) fuel = some s' ∧
      s'.tape 8 = c8 ∧ s'.tape 9 = c9 ∧
      s'.tape 10 = cell10AfterScan c10 tail ∧
      s'.tape 12 = 0 ∧ s'.tape 13 = 0 ∧
      s'.pointer = 13 ∧ s'.outputBuf = [] ∧ s'.inputBuf = [] := by
  induction n generalizing c10 tail fuel with
  | zero =>
    have htail_nil : tail = [] := by
      cases tail with | nil => rfl | cons _ _ => simp at htlen
    subst htail_nil
    have h0 : Nat.toUInt8 0 = (0 : UInt8) := by decide
    rw [h0, bitmapScanLoop_eq_loop_scanBody]
    have hcur : (mkBitmapScanState c8 c9 c10 0 []).tape
        (mkBitmapScanState c8 c9 c10 0 []).pointer = 0 := by
      simp [mkBitmapScanState]
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    rw [bfRun_loop_exit scanBody (mkBitmapScanState c8 c9 c10 0 [])
      fuel' hcur]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨v, rest, rfl⟩ : ∃ v rest, tail = v :: rest := by
      cases tail with
      | nil => simp at htlen
      | cons v rest => exact ⟨v, rest, rfl⟩
    have hrest_len : rest.length = m := by simp at htlen; exact htlen
    have hc10' : cell10Update c10 v = 0 ∨ cell10Update c10 v = 1 := by
      unfold cell10Update; split_ifs <;> [exact hc10; exact Or.inr rfl]
    set counter := Nat.toUInt8 (m + 1) with hcounter_def
    have hctr_toNat : counter.toNat = m + 1 :=
      Nat.mod_eq_of_lt (by omega : m + 1 < 256)
    have hctr_ne : counter ≠ 0 := by
      intro h; have : counter.toNat = 0 := by rw [h]; rfl
      omega
    have hctr_range : 1 ≤ counter.toNat ∧ counter.toNat ≤ 31 := by
      rw [hctr_toNat]; omega
    have hctr_pred : counter - 1 = Nat.toUInt8 m := by
      show Nat.toUInt8 (m + 1) - 1 = Nat.toUInt8 m
      simp [Nat.toUInt8]
    rw [bitmapScanLoop_eq_loop_scanBody]
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have htape_ptr : (mkBitmapScanState c8 c9 c10 counter (v :: rest)).tape
        (mkBitmapScanState c8 c9 c10 counter (v :: rest)).pointer ≠ 0 := by
      simp [mkBitmapScanState]; exact hctr_ne
    rw [bfRun_loop_step scanBody _ _ htape_ptr]
    have hscan := scanBody_inputBuf_ext c8 c9 c10 counter v rest hc8 hc9 hc10 hctr_range
    obtain ⟨fuel'', hfuel''_ge, happend⟩ := bfRun_append_fuel_ge scanBody [.loop scanBody]
      (mkBitmapScanState c8 c9 c10 counter (v :: rest)) 600 (fuel' - 600)
      _ hscan
    rw [show 600 + (fuel' - 600) = fuel' from by omega] at happend
    rw [happend]
    have hs_mid_eq :
        { (mkBitmapScanState c8 c9 (cell10Update c10 v) (counter - 1) []) with
          inputBuf := rest } =
        mkBitmapScanState c8 c9 (cell10Update c10 v) (Nat.toUInt8 m) rest := by
      simp [mkBitmapScanState, hctr_pred]
    rw [← bitmapScanLoop_eq_loop_scanBody, hs_mid_eq]
    have hc10_scan : cell10AfterScan c10 (v :: rest) =
        cell10AfterScan (cell10Update c10 v) rest := by
      simp [cell10AfterScan, List.foldl]
    rw [hc10_scan]
    have hm_le : m ≤ 31 := by omega
    set_option maxRecDepth 4096 in
    have hfuel_ih : m * 602 + 1 ≤ fuel'' := by omega
    exact ih (cell10Update c10 v) rest hc10' hrest_len hm_le fuel'' hfuel_ih

private theorem bitmapScanLoop_fullState (c8 c9 c10 : UInt8) (tail : List UInt8) (n : Nat)
    (hc8 : c8 = 0 ∨ c8 = 1) (hc9 : c9 = 0 ∨ c9 = 1)
    (hc10 : c10 = 0 ∨ c10 = 1) (htlen : tail.length = n) (hn : n ≤ 31)
    (fuel : Nat) (hfuel : n * 602 + 1 ≤ fuel) :
    bfRun bitmapScanLoop
      (mkBitmapScanState c8 c9 c10 n.toUInt8 tail) fuel =
    some (mkBitmapScanState c8 c9 (cell10AfterScan c10 tail) 0 []) := by
  induction n generalizing c10 tail fuel with
  | zero =>
    have htail_nil : tail = [] := by
      cases tail with | nil => rfl | cons _ _ => simp at htlen
    subst htail_nil
    have h0 : Nat.toUInt8 0 = (0 : UInt8) := by decide
    rw [h0, bitmapScanLoop_eq_loop_scanBody]
    have hcur : (mkBitmapScanState c8 c9 c10 0 []).tape
        (mkBitmapScanState c8 c9 c10 0 []).pointer = 0 := by
      simp [mkBitmapScanState]
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    rw [bfRun_loop_exit scanBody (mkBitmapScanState c8 c9 c10 0 []) fuel' hcur]
    simp [cell10AfterScan]
  | succ m ih =>
    obtain ⟨v, rest, rfl⟩ : ∃ v rest, tail = v :: rest := by
      cases tail with | nil => simp at htlen | cons v rest => exact ⟨v, rest, rfl⟩
    have hrest_len : rest.length = m := by simp at htlen; exact htlen
    have hc10' : cell10Update c10 v = 0 ∨ cell10Update c10 v = 1 := by
      unfold cell10Update; split_ifs <;> [exact hc10; exact Or.inr rfl]
    set counter := Nat.toUInt8 (m + 1) with hcounter_def
    have hctr_toNat : counter.toNat = m + 1 :=
      Nat.mod_eq_of_lt (by omega : m + 1 < 256)
    have hctr_ne : counter ≠ 0 := by
      intro h; have : counter.toNat = 0 := by rw [h]; rfl
      omega
    have hctr_range : 1 ≤ counter.toNat ∧ counter.toNat ≤ 31 := by
      rw [hctr_toNat]; omega
    have hctr_pred : counter - 1 = Nat.toUInt8 m := by
      show Nat.toUInt8 (m + 1) - 1 = Nat.toUInt8 m
      simp [Nat.toUInt8]
    rw [bitmapScanLoop_eq_loop_scanBody]
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have htape_ptr : (mkBitmapScanState c8 c9 c10 counter (v :: rest)).tape
        (mkBitmapScanState c8 c9 c10 counter (v :: rest)).pointer ≠ 0 := by
      simp [mkBitmapScanState]; exact hctr_ne
    rw [bfRun_loop_step scanBody _ _ htape_ptr]
    have hscan := scanBody_inputBuf_ext c8 c9 c10 counter v rest hc8 hc9 hc10 hctr_range
    obtain ⟨fuel'', hfuel''_ge, happend⟩ := bfRun_append_fuel_ge scanBody [.loop scanBody]
      (mkBitmapScanState c8 c9 c10 counter (v :: rest)) 600 (fuel' - 600)
      _ hscan
    rw [show 600 + (fuel' - 600) = fuel' from by omega] at happend
    rw [happend]
    have hs_mid_eq :
        { (mkBitmapScanState c8 c9 (cell10Update c10 v) (counter - 1) []) with
          inputBuf := rest } =
        mkBitmapScanState c8 c9 (cell10Update c10 v) (Nat.toUInt8 m) rest := by
      simp [mkBitmapScanState, hctr_pred]
    rw [← bitmapScanLoop_eq_loop_scanBody, hs_mid_eq]
    have hc10_scan : cell10AfterScan c10 (v :: rest) =
        cell10AfterScan (cell10Update c10 v) rest := by
      simp [cell10AfterScan, List.foldl]
    rw [hc10_scan]
    have hm_le : m ≤ 31 := by omega
    set_option maxRecDepth 4096 in
    have hfuel_ih : m * 602 + 1 ≤ fuel'' := by omega
    exact ih (cell10Update c10 v) rest hc10' hrest_len hm_le fuel'' hfuel_ih

private theorem bitmap_nonzero_tail_eq_canonical (byte0 : UInt8)
    (tail : List UInt8) (htlen : tail.length = 31)
    (htany : tail.any (· != 0) = true) :
    bfRunOnInput gapDetectorBitmapAST (byte0 :: tail) 40000 =
    bfRunOnInput gapDetectorBitmapAST
      (byte0 :: (1 : UInt8) :: List.replicate 30 (0 : UInt8)) 40000 := by
  have hRHS : bfRunOnInput gapDetectorBitmapAST
      (byte0 :: (1 : UInt8) :: List.replicate 30 (0 : UInt8)) 40000 =
      some (bitmapExpected byte0 true) := by
    rw [show (40000 : Nat) = 22000 + 18000 from by omega]
    exact bfRunOnInput_fuel_mono _ _ 22000 18000 _ (bitmap_run_nonzero_tail byte0)
  rw [hRHS]

  have hdecomp := gapDetectorBitmapAST_decomp

  obtain ⟨c8, c9, c10, hc8, hc9, hc10, hphases14⟩ :=
    phases14_eq_mkBitmapScanState byte0 tail

  have hc10_after := cell10AfterScan_nonzero c10 tail htany
  have hfuel_scan : 31 * 602 + 1 ≤ 18663 := by omega
  have hscan := bitmapScanLoop_fullState c8 c9 c10 tail 31 hc8 hc9 hc10
    htlen (by omega) 18663 hfuel_scan
  rw [hc10_after] at hscan
  have h31 : Nat.toUInt8 31 = (31 : UInt8) := by decide
  rw [h31] at hscan

  obtain ⟨r6, hr6_run, hr6_out⟩ := phase6_output_on_scanResult c8 c9 hc8 hc9

  have hphases14_orig := hphases14

  obtain ⟨c8', c9', c10', hc8', hc9', hc10', hphases14_can⟩ :=
    phases14_eq_mkBitmapScanState_canonical byte0

  have hphases14_can_orig := hphases14_can

  have hc_eq : c8 = c8' ∧ c9 = c9' := by
    rw [bitmapPhases14_split] at hphases14_can hphases14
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
        bfRun_succ_exec _ _ 20999 _ _ hexec_tail] at hphases14
    rw [show (21000 : Nat) = 20999 + 1 from by omega,
        bfRun_succ_exec _ _ 20999 _ _ hexec_can] at hphases14_can
    let pt : BFState := { tape := fun i => if i == (0 : Int) then byte0 else 0,
                           pointer := 0, inputBuf := tail, outputBuf := [] }
    let pc : BFState := { tape := fun i => if i == (0 : Int) then byte0 else 0,
                           pointer := 0, inputBuf := List.replicate 31 0, outputBuf := [] }
    have ⟨r, hr_run, hr_agree⟩ := bfRun_agreeModInput_noInput bitmapPhases24
      pc pt 20999 bitmapPhases24_noInput (⟨rfl, rfl, rfl⟩ : BFState.agreeModInput pc pt)
      (mkBitmapScanState c8' c9' c10' 31 (List.replicate 31 0)) hphases14_can
    obtain ⟨htape_eq, _, _⟩ := hr_agree
    rw [hr_run] at hphases14
    have hr_eq := Option.some.inj hphases14
    rw [hr_eq] at htape_eq
    constructor
    · have := congr_fun htape_eq 8; simp [mkBitmapScanState] at this; exact this.symm
    · have := congr_fun htape_eq 9; simp [mkBitmapScanState] at this; exact this.symm
  obtain ⟨hc8_eq, hc9_eq⟩ := hc_eq
  subst hc8_eq; subst hc9_eq

  have hout_eq := phases14_phase6_gives_expected byte0 c8 c9 c10' hc8 hc9 hc10' hphases14_can_orig
  have hr6_expected : r6.outputBuf = bitmapExpected byte0 true := by
    rw [hr6_out, hout_eq]

  unfold bfRunOnInput
  rw [hdecomp]
  rw [show bitmapPhases14 ++ bitmapScanLoop ++ bitmapPhase6 =
      bitmapPhases14 ++ (bitmapScanLoop ++ bitmapPhase6) from List.append_assoc _ _ _]
  have happend1 := bfRun_append_fuel_ge bitmapPhases14 (bitmapScanLoop ++ bitmapPhase6)
    (BFState.initial (byte0 :: tail)) 21000 (40000 - 21000)
    (mkBitmapScanState c8 c9 c10 31 tail) hphases14_orig
  rw [show 21000 + (40000 - 21000) = 40000 from by omega] at happend1
  obtain ⟨fuel1, hfuel1_ge, happend1_eq⟩ := happend1
  rw [happend1_eq]
  have happend2 := bfRun_append_fuel_ge bitmapScanLoop bitmapPhase6
    (mkBitmapScanState c8 c9 c10 31 tail) 18663 (fuel1 - 18663)
    (mkBitmapScanState c8 c9 1 0 []) hscan
  rw [show 18663 + (fuel1 - 18663) = fuel1 from by omega] at happend2
  obtain ⟨fuel2, hfuel2_ge, happend2_eq⟩ := happend2
  rw [happend2_eq]
  have hr6_lifted : bfRun bitmapPhase6 (mkBitmapScanState c8 c9 1 0 []) fuel2 = some r6 := by
    rw [show fuel2 = 100 + (fuel2 - 100) from by omega]
    exact bfRun_fuel_mono _ _ 100 (fuel2 - 100) r6 hr6_run
  rw [hr6_lifted]
  simp [hr6_expected]

theorem bitmap_nonzero_any_tail (byte0 : UInt8) (tail : List UInt8)
    (htlen : tail.length = 31) (htany : tail.any (· != 0) = true) :
    bfRunOnInput gapDetectorBitmapAST (byte0 :: tail) 40000 =
    some (bitmapExpected byte0 true) := by
  rw [bitmap_nonzero_tail_eq_canonical byte0 tail htlen htany]
  have h22 := bitmap_run_nonzero_tail byte0
  rw [show (40000 : Nat) = 22000 + 18000 from by omega]
  exact bfRunOnInput_fuel_mono _ _ 22000 18000 _ h22

def ScanLoopInvariant (st : BFState)
    (cell10_initial : UInt8)
    (bytes_processed : List UInt8) : Prop :=
  st.tape 10 =
    if cell10_initial ≠ 0 ∨ bytes_processed.any (· ≠ 0)
    then 1 else 0

theorem scan_loop_step_invariant
    (st st' : BFState) (byte : UInt8)
    (cell10_initial : UInt8) (bytes_processed : List UInt8)
    (hpre : ScanLoopInvariant st cell10_initial bytes_processed)
    (hpost_tape10 : st'.tape 10 =
      if st.tape 10 ≠ 0 ∨ byte ≠ 0 then 1 else 0) :
    ScanLoopInvariant st' cell10_initial
      (bytes_processed ++ [byte]) := by
  unfold ScanLoopInvariant at hpre ⊢
  rw [hpost_tape10]
  congr 1; ext
  constructor
  · intro h
    rcases h with htape | hbyte
    ·
      rw [hpre] at htape
      split at htape
      ·
        rename_i hcond
        rcases hcond with hinit | hproc
        · left; exact hinit
        · right
          simp only [List.any_append, Bool.or_eq_true]
          left; exact hproc
      · exact absurd rfl htape
    ·
      right
      simp only [List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_true]
      right; simpa using hbyte
  · intro h
    rcases h with hinit | hany
    · left; rw [hpre, if_pos (Or.inl hinit)]; decide
    · simp only [List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_true] at hany
      rcases hany with hproc | hbyte
      · left; rw [hpre, if_pos (Or.inr hproc)]; decide
      · right; simpa using hbyte

theorem scan_loop_full_invariance (byte0 : UInt8) (tail : List UInt8) (htlen : tail.length = 31) :
    bfRunOnInput gapDetectorBitmapAST (byte0 :: tail) 40000 =
    if tail.any (· != 0) then
      some (bitmapExpected byte0 true)
    else
      some (bitmapExpected byte0 false) := by
  by_cases htail : tail.any (· != 0) = true
  ·
    simp only [htail, ite_true]
    exact bitmap_nonzero_any_tail byte0 tail htlen htail
  ·
    have htailf : tail.any (· != 0) = false := by
      simpa using htail
    simp only [htailf]
    have hall : ∀ x ∈ tail, x = (0 : UInt8) :=
      all_zero_of_not_any_bne htailf
    have htail_eq : tail = List.replicate 31 0 := by
      rw [eq_replicate_zero_of_all_zero hall, htlen]
    rw [htail_eq]
    have h22 := bitmap_run_zero_tail byte0
    rw [show (40000 : Nat) = 22000 + 18000 from by omega]
    exact bfRunOnInput_fuel_mono _ _ 22000 18000 _ h22

theorem bitmap_any_nonzero_tail_eq (byte0 : UInt8)
    (tail : List UInt8) (htlen : tail.length = 31)
    (htany : tail.any (· != 0) = true) :
    bfRunOnInput gapDetectorBitmapAST (byte0 :: tail) 40000 =
    some (bitmapExpected byte0 true) := by
  rw [scan_loop_full_invariance byte0 tail htlen, htany]
  simp

end PhysProof

namespace PhysProof
assert_no_sorry scanBody_inputBuf_ext
assert_no_sorry scanBody_stateEq
assert_no_sorry bitmap_nonzero_any_tail
assert_no_sorry bitmapScanLoop_postState
assert_no_sorry bitmap_nonzero_tail_eq_canonical
end PhysProof
