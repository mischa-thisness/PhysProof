import PhysProof.Foundations.ItFromBit.GapCorrectnessStructureTapeBounds

/-! Phase 6 Output Verification — Kernel-checked Phase 6 scan-result output and `bitmapPhases14` expected-output bridge. -/

set_option maxRecDepth 100000

namespace PhysProof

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
  unfold phases14_c8c9_expected_check
  rw [List.all_eq_true]; intro n _
  dsimp only
  rw [bitmapPhases14_eq_prog,
    bfRun_bitmapPhases14Prog n.toUInt8 (List.replicate 31 0) 21000 (by omega)]
  simp [bitmapPostPhases14State, bitmapExpected]

theorem phases14_phase6_gives_expected (byte0 : UInt8) (c8 c9 c10 : UInt8)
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
