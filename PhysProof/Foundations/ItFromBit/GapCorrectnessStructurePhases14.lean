import PhysProof.Foundations.ItFromBit.GapCorrectnessStructureTapeBounds

/-! Phases 1–4 Canonical State — Bounded-excursion verification of `bitmapPhases14` via `bfRunWithBounds` eliminating brute-force far-tape checks. -/

set_option maxRecDepth 100000

namespace PhysProof

def phases14_window_check : Bool :=
  (List.range 256).all (fun n =>
    let byte0 := n.toUInt8
    let initial := BFState.initial (byte0 :: List.replicate 31 0)
    match bfRunWithBounds bitmapPhases14 initial 21000 0 0 with
    | some (s, lo, hi) =>
      let c8 := s.tape 8
      let c9 := s.tape 9
      let c10 := s.tape 10
      decide (0 ≤ lo) && decide (hi ≤ 13) &&
      s.outputBuf == ([] : List UInt8) &&
      s.inputBuf == (List.replicate 31 (0 : UInt8)) &&
      (List.range 14).all (fun j =>
        s.tape j == (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)).tape j)
    | none => false)

private theorem bitmapPhases14_bfProgBounds :
    bfProgBounds bitmapPhases14 0 = some (0, 13, 13) := by
  decide +kernel

private theorem bfRunWithBounds_bounds_of_bfProgBounds
    (prog : List BFInstruction) (s : BFState) (fuel : Nat)
    (lo hi plo phi pend : Int)
    (hb : bfProgBounds prog s.pointer = some (plo, phi, pend))
    (r : BFState) (lo' hi' : Int)
    (hrun : bfRunWithBounds prog s fuel lo hi = some (r, lo', hi')) :
    min lo plo ≤ lo' ∧ hi' ≤ max hi phi := by
  induction fuel generalizing prog s lo hi plo phi with
  | zero =>
    simp only [bfRunWithBounds] at hrun
    split at hrun
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨_, rfl, rfl⟩ := hrun
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · simp at hrun
  | succ n ih =>
    simp only [bfRunWithBounds] at hrun
    cases hexec : bfExecOne prog s with
    | none =>
      rw [hexec] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨_, rfl, rfl⟩ := hrun
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    | some ps =>
      rw [hexec] at hrun
      obtain ⟨hlo_p, hhi_p⟩ := bfProgBounds_contains_start prog s.pointer plo phi pend hb
      obtain ⟨plo', phi', hb', hlo_le, hhi_le⟩ := bfProgBounds_execOne_step hb hexec
      obtain ⟨h1, h2⟩ := ih ps.1 ps.2 (min lo s.pointer) (max hi s.pointer) plo' phi' hb' hrun
      exact ⟨by omega, by omega⟩

theorem phases14_window_verified : phases14_window_check = true := by
  unfold phases14_window_check
  rw [List.all_eq_true]; intro n _
  let byte0 := n.toUInt8
  let initial := BFState.initial (byte0 :: List.replicate 31 0)
  have hrun : bfRun bitmapPhases14 initial 21000 =
      some (bitmapPostPhases14State byte0 (List.replicate 31 0)) := by
    rw [bitmapPhases14_eq_prog]
    exact bfRun_bitmapPhases14Prog byte0 (List.replicate 31 0) 21000 (by omega)
  have hfst := bfRunWithBounds_fst bitmapPhases14 initial 21000 0 0
  rw [hrun] at hfst
  cases hwb : bfRunWithBounds bitmapPhases14 initial 21000 0 0 with
  | none => rw [hwb] at hfst; simp at hfst
  | some v =>
    rcases v with ⟨s, lo, hi⟩
    rw [hwb] at hfst
    simp only [Option.map_some, Option.some.injEq] at hfst
    subst hfst
    obtain ⟨hlo, hhi⟩ := bfRunWithBounds_bounds_of_bfProgBounds bitmapPhases14 initial 21000
      0 0 0 13 13 bitmapPhases14_bfProgBounds
      (bitmapPostPhases14State byte0 (List.replicate 31 0)) lo hi hwb
    have hlo' : 0 ≤ lo := by omega
    have hhi' : hi ≤ 13 := by omega
    dsimp only
    rw [show bfRunWithBounds bitmapPhases14
        (BFState.initial (n.toUInt8 :: List.replicate 31 0)) 21000 0 0 =
        some (bitmapPostPhases14State byte0 (List.replicate 31 0), lo, hi) from hwb]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨hlo', hhi'⟩, rfl⟩, rfl⟩, ?_⟩
    intro j _
    simp only [bitmapPostPhases14State, mkBitmapScanState, beq_iff_eq]
    by_cases h8 : (j : Int) = 8
    · simp [h8]
    · by_cases h9 : (j : Int) = 9
      · simp [h9]
      · by_cases h10 : (j : Int) = 10
        · simp [h10]
        · by_cases h11 : (j : Int) = 11
          · simp [h11]
          · by_cases h12 : (j : Int) = 12
            · simp [h12]
            · by_cases h13 : (j : Int) = 13
              · simp [h13]
              · simp [h8, h9, h10, h11, h12, h13]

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
  have hcheck_win := phases14_window_verified
  unfold phases14_window_check at hcheck_win
  rw [List.all_eq_true] at hcheck_win
  have h_win := hcheck_win byte0.toNat hbyte0_mem
  simp (config := { zeta := true }) only [] at h_win
  rw [show byte0.toNat.toUInt8 = byte0 from by rw [Nat.toUInt8, UInt8.ofNat_toNat]] at h_win
  cases hwb : bfRunWithBounds bitmapPhases14
      (BFState.initial (byte0 :: List.replicate 31 0)) 21000 0 0 with
  | none =>
    rw [hwb] at h_win
    simp at h_win
  | some v =>
    rcases v with ⟨s, lo, hi⟩
    rw [hwb] at h_win
    have hrun : bfRun bitmapPhases14 (BFState.initial (byte0 :: List.replicate 31 0)) 21000 =
        some s := by
      rw [← bfRunWithBounds_fst bitmapPhases14
        (BFState.initial (byte0 :: List.replicate 31 0)) 21000 0 0, hwb]
      rfl
    rw [hrun] at h_scan
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h_scan
    obtain ⟨⟨⟨⟨⟨⟨hptr, hc8⟩, hc9⟩, hc10⟩, h11⟩, h12⟩, h13⟩ := h_scan
    simp (config := { zeta := true }) only [Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h_win
    obtain ⟨⟨⟨⟨hlo, hhi⟩, hout⟩, hinp⟩, hcells_win⟩ := h_win
    rw [List.all_eq_true] at hcells_win
    refine ⟨s, hrun, hptr, ?_, ?_, ?_, h11, h12, h13, hout, hinp, ?_, ?_⟩
    · rcases hc8 with h | h <;> [exact Or.inl h; exact Or.inr h]
    · rcases hc9 with h | h <;> [exact Or.inl h; exact Or.inr h]
    · rcases hc10 with h | h <;> [exact Or.inl h; exact Or.inr h]
    · intro j _hj
      by_cases hj14 : j < 14
      · have := hcells_win j (List.mem_range.mpr hj14)
        simp only [beq_iff_eq] at this
        exact this
      · have hout_j : (j : Int) < lo ∨ hi < (j : Int) := Or.inr (by omega)
        have hstay := bfRunWithBounds_tape_outside bitmapPhases14
          (BFState.initial (byte0 :: List.replicate 31 0)) 21000 0 0 s lo hi hwb (j : Int) hout_j
        rw [hstay]
        simp only [BFState.initial, mkBitmapScanState, beq_iff_eq]
        split_ifs <;> first | rfl | omega
    · intro k _hk
      have hout_k : (-(k : Int) - 1) < lo ∨ hi < (-(k : Int) - 1) := Or.inl (by omega)
      have hstay := bfRunWithBounds_tape_outside bitmapPhases14
        (BFState.initial (byte0 :: List.replicate 31 0)) 21000 0 0 s lo hi hwb
        (-(k : Int) - 1) hout_k
      rw [hstay]
      rfl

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
  · funext j
    by_cases hj_nat : 0 ≤ j ∧ j < 21002
    · have hj_toNat : j.toNat < 21002 := by omega
      have := hcells_pos j.toNat hj_toNat
      have hcast : (j.toNat : Int) = j := by omega
      rw [← hcast] at this ⊢
      exact this
    · push_neg at hj_nat
      by_cases hj_neg : j < 0
      · by_cases hj_neg_range : -21001 ≤ j
        · have hk : (-j - 1).toNat < 21001 := by omega
          have htape_zero := hcells_neg (-j - 1).toNat hk
          have hcast : (-((-j - 1).toNat : Int) - 1) = j := by omega
          rw [hcast] at htape_zero
          rw [htape_zero]
          simp only [mkBitmapScanState, beq_iff_eq]
          split_ifs <;> first | rfl | omega
        · push_neg at hj_neg_range
          have hfar : (j - (BFState.initial (byte0 :: List.replicate 31 0)).pointer).natAbs > 21000 := by
            simp [BFState.initial]; omega
          have := bfRun_tape_far bitmapPhases14
            (BFState.initial (byte0 :: List.replicate 31 0)) 21000 s hrun j hfar
          rw [this]
          simp only [BFState.initial, mkBitmapScanState, beq_iff_eq]
          split_ifs <;> first | rfl | omega
      · push_neg at hj_neg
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
    · trans (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)).tape
      · exact htape.symm
      · funext j; simp [mkBitmapScanState]
    · trans (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)).pointer
      · exact hptr.symm
      · simp [mkBitmapScanState]
    · exact hr2_inp
    · trans (mkBitmapScanState c8 c9 c10 31 (List.replicate 31 0)).outputBuf
      · exact hout.symm
      · simp [mkBitmapScanState]
  rw [hr2_eq] at hr2_run
  exact hr2_run

end PhysProof
