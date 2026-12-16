import Mathlib.Data.Fintype.Basic
import PhysProof.Foundations.ItFromBit.GapDetector
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Util.AssertNoSorry

/-! GapCorrectnessComputation — Symbolic Brainfuck execution and verification backbone supporting `GapCorrectness.lean`. -/

set_option maxRecDepth 100000

namespace PhysProof

def bfSteps (prog : List BFInstruction) (s : BFState) : Nat →
    Option (List BFInstruction × BFState)
  | 0 => some (prog, s)
  | n + 1 => match bfExecOne prog s with
    | none => none
    | some (prog', s') => bfSteps prog' s' n

theorem bfRun_of_bfSteps {prog prog' : List BFInstruction} {s s' : BFState} {n fuel : Nat}
    (h : bfSteps prog s n = some (prog', s')) :
    bfRun prog s (n + fuel) = bfRun prog' s' fuel := by
  induction n generalizing prog s with
  | zero =>
    simp only [bfSteps, Option.some.injEq, Prod.mk.injEq] at h
    rw [Nat.zero_add, h.1, h.2]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [bfSteps] at h
    simp only [bfRun]
    cases hexec : bfExecOne prog s with
    | none => simp [hexec] at h
    | some val =>
      obtain ⟨p', s''⟩ := val
      simp only [hexec, Option.some.injEq, Prod.mk.injEq] at h
      simp only [hexec]
      exact ih h

theorem bfRun_fuel_mono (prog : List BFInstruction) (s : BFState) (fuel k : Nat)
    (result : BFState) (h : bfRun prog s fuel = some result) :
    bfRun prog s (fuel + k) = some result := by
  induction fuel generalizing prog s with
  | zero =>
    simp only [bfRun] at h
    by_cases hempty : prog.isEmpty
    · rw [if_pos hempty] at h
      have hprog : prog = [] := by cases prog <;> simp_all [List.isEmpty]
      subst hprog; simp only [Option.some.injEq] at h; subst h
      cases k with
      | zero => simp [bfRun, List.isEmpty]
      | succ k' => simp [bfRun, bfExecOne]
    · rw [if_neg hempty] at h; exact absurd h (by simp)
  | succ n ih =>
    have hfuel_eq : n + 1 + k = (n + k) + 1 := by omega
    rw [hfuel_eq]
    simp only [bfRun] at h ⊢
    cases hexec : bfExecOne prog s with
    | none =>
      simp only [hexec] at h ⊢; exact h
    | some val =>
      obtain ⟨prog', s'⟩ := val
      simp only [hexec] at h ⊢
      exact ih prog' s' h

theorem bfRunOnInput_fuel_mono (prog : List BFInstruction) (inp : List UInt8)
    (fuel k : Nat) (result : List UInt8)
    (h : bfRunOnInput prog inp fuel = some result) :
    bfRunOnInput prog inp (fuel + k) = some result := by
  simp only [bfRunOnInput, Option.map_eq_some_iff] at h ⊢
  obtain ⟨st, hrun, hout⟩ := h
  exact ⟨st, bfRun_fuel_mono prog (BFState.initial inp) fuel k st hrun, hout⟩

theorem bfRunOnInput_fuel_ge (prog : List BFInstruction) (inp : List UInt8)
    (f fuel : Nat) (result : List UInt8) (hf : f ≤ fuel)
    (h : bfRunOnInput prog inp f = some result) :
    bfRunOnInput prog inp fuel = some result := by
  have : fuel = f + (fuel - f) := by omega
  rw [this]; exact bfRunOnInput_fuel_mono prog inp f (fuel - f) result h

private theorem bfRun_map_output_fuel_ge' (prog : List BFInstruction) (s : BFState)
    (f fuel : Nat) (result : List UInt8) (hf : f ≤ fuel)
    (h : (bfRun prog s f).map BFState.outputBuf = some result) :
    (bfRun prog s fuel).map BFState.outputBuf = some result := by
  obtain ⟨st, hst, hout⟩ := Option.map_eq_some_iff.mp h
  rw [show fuel = f + (fuel - f) from by omega]
  simp [bfRun_fuel_mono prog s f (fuel - f) st hst, hout]

theorem bfExecOne_append (i : BFInstruction) (is rest : List BFInstruction)
    (s : BFState) :
    bfExecOne ((i :: is) ++ rest) s =
    (bfExecOne (i :: is) s).map (fun ⟨prog', s'⟩ => (prog' ++ rest, s')) := by
  cases i with
  | moveRight => simp [bfExecOne]
  | moveLeft => simp [bfExecOne]
  | increment => simp [bfExecOne]
  | decrement => simp [bfExecOne]
  | output => simp [bfExecOne]
  | input =>
    simp only [List.cons_append, bfExecOne]
    cases s.inputBuf with
    | nil => simp
    | cons b bs => simp
  | loop body =>
    simp only [List.cons_append, bfExecOne]
    split
    · simp
    · simp [List.cons_append, List.append_assoc]

theorem bfRun_append (prog rest : List BFInstruction) (s : BFState)
    (fuel : Nat) (s' : BFState)
    (h : bfRun prog s fuel = some s') :
    ∃ fuel', fuel' ≤ fuel ∧ bfRun (prog ++ rest) s fuel = bfRun rest s' fuel' := by
  induction fuel generalizing prog s with
  | zero =>
    simp only [bfRun] at h
    by_cases hempty : prog.isEmpty
    · rw [if_pos hempty] at h
      have hprog : prog = [] := by cases prog <;> simp_all [List.isEmpty]
      subst hprog
      simp only [Option.some.injEq] at h; subst h
      simp only [List.nil_append]
      exact ⟨0, Nat.le_refl _, rfl⟩
    · rw [if_neg hempty] at h; simp at h
  | succ n ih =>
    simp only [bfRun] at h
    match hexec : bfExecOne prog s with
    | none =>
      rw [hexec] at h
      have hprog : prog = [] := by
        cases prog with
        | nil => rfl
        | cons i is =>
          cases i <;> simp [bfExecOne] at hexec
          · split at hexec <;> simp at hexec
          · split at hexec <;> simp at hexec
      subst hprog
      simp only [Option.some.injEq] at h; subst h
      simp only [List.nil_append]
      exact ⟨n + 1, Nat.le_refl _, rfl⟩
    | some (prog'', s'') =>
      rw [hexec] at h
      have hprog_ne : prog ≠ [] := by
        intro heq; subst heq; simp [bfExecOne] at hexec
      obtain ⟨i, is, rfl⟩ : ∃ i is, prog = i :: is := by
        cases prog with | nil => simp at hprog_ne | cons i is => exact ⟨i, is, rfl⟩
      have hexec_app := bfExecOne_append i is rest s
      rw [hexec] at hexec_app
      simp at hexec_app
      simp only [bfRun, List.cons_append, hexec_app]
      have hrun' : bfRun prog'' s'' n = some s' := by simpa using h
      obtain ⟨fuel', hle, hrec⟩ := ih prog'' s'' hrun'
      exact ⟨fuel', Nat.le_succ_of_le hle, hrec⟩

theorem bfRun_append_fuel_ge (prog rest : List BFInstruction) (s : BFState)
    (k extra : Nat) (s' : BFState)
    (h : bfRun prog s k = some s') :
    ∃ fuel', extra ≤ fuel' ∧
      bfRun (prog ++ rest) s (k + extra) = bfRun rest s' fuel' := by
  induction k generalizing prog s with
  | zero =>
    simp only [bfRun] at h
    by_cases hempty : prog.isEmpty
    · rw [if_pos hempty] at h
      have hprog : prog = [] := by cases prog <;> simp_all [List.isEmpty]
      subst hprog
      simp only [Option.some.injEq] at h; subst h
      simp only [List.nil_append, Nat.zero_add]
      exact ⟨extra, le_refl _, rfl⟩
    · rw [if_neg hempty] at h; simp at h
  | succ n ih =>
    simp only [bfRun] at h
    match hexec : bfExecOne prog s with
    | none =>
      rw [hexec] at h
      have hprog : prog = [] := by
        cases prog with
        | nil => rfl
        | cons i is =>
          cases i <;> simp [bfExecOne] at hexec
          · split at hexec <;> simp at hexec
          · split at hexec <;> simp at hexec
      subst hprog
      simp only [Option.some.injEq] at h; subst h
      simp only [List.nil_append]
      exact ⟨n + 1 + extra, by omega, rfl⟩
    | some (prog'', s'') =>
      rw [hexec] at h
      have hprog_ne : prog ≠ [] := by
        intro heq; subst heq; simp [bfExecOne] at hexec
      obtain ⟨i, is, rfl⟩ : ∃ i is, prog = i :: is := by
        cases prog with | nil => simp at hprog_ne | cons i is => exact ⟨i, is, rfl⟩
      have hexec_app := bfExecOne_append i is rest s
      rw [hexec] at hexec_app
      simp at hexec_app
      simp only [bfRun, List.cons_append, hexec_app,
        show n + 1 + extra = (n + extra) + 1 from by omega]
      have hrun' : bfRun prog'' s'' n = some s' := by simpa using h
      exact ih prog'' s'' hrun'

private def scanBody : List BFInstruction :=
  [.decrement,
   .loop [.loop [.decrement],
          .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
          .loop [.decrement], .increment,
          .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft],
   .input]

private def phase4 : List BFInstruction :=
  [.moveRight, .moveRight, .moveRight,
   .loop [.moveRight,
          .loop [.moveRight,
                 .loop [.moveRight, .increment, .moveLeft, .loop [.decrement]],
                 .moveLeft, .loop [.decrement]],
          .moveLeft, .loop [.decrement]],
   .moveRight, .moveRight, .moveRight, .output]

private def mkScanBFState (flagA flagB flagC currentByte : UInt8)
    (remaining : List UInt8) : BFState :=
  { tape := fun i =>
      if i == 2 then currentByte
      else if i == 5 then flagA
      else if i == 6 then flagB
      else if i == 7 then flagC
      else 0
    pointer := 2
    inputBuf := remaining
    outputBuf := [] }

set_option maxHeartbeats 800000000 in
private theorem scan_iteration_cur1 (fA fB fC b : UInt8) (bs : List UInt8) (fuel : Nat) :
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState fA fB fC 1 (b :: bs)) (fuel + 4) =
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState fA fB fC b bs) fuel := by
  simp [bfRun, bfExecOne, BFState.current, BFState.write, mkScanBFState, scanBody, phase4]
  congr 1; congr 1; funext i; by_cases h : (i == 2) = true <;> simp_all

set_option maxHeartbeats 800000000 in
private theorem scan_iteration_cur2_fC0 (fA fB b : UInt8) (bs : List UInt8) (fuel : Nat) :
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState fA fB 0 2 (b :: bs)) (fuel + 20) =
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState fA fB 1 b bs) fuel := by
  simp [bfRun, bfExecOne, BFState.current, BFState.write, mkScanBFState, scanBody, phase4]
  congr 1; congr 1; funext i
  by_cases h2 : i = 2 <;> by_cases h7 : i = 7 <;> simp [h2, h7]
  all_goals (by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;> simp [h5, h6])

set_option maxHeartbeats 800000000 in
private theorem scan_iteration_cur2_fC1 (fA fB b : UInt8) (bs : List UInt8) (fuel : Nat) :
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState fA fB 1 2 (b :: bs)) (fuel + 22) =
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState fA fB 1 b bs) fuel := by
  simp [bfRun, bfExecOne, BFState.current, BFState.write, mkScanBFState, scanBody, phase4]
  congr 1; congr 1; funext i
  by_cases h2 : i = 2 <;> by_cases h7 : i = 7 <;> simp [h2, h7]
  all_goals (by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;> simp [h5, h6])

set_option maxHeartbeats 1600000 in
theorem scanAndOutput_output
    (flagA flagB flagC currentByte : UInt8)
    (remaining : List UInt8)
    (hcur : currentByte = 1 ∨ currentByte = 2)
    (hrem : ∀ v ∈ remaining, v = 1 ∨ v = 2)
    (hfA : flagA = 0 ∨ flagA = 1) (hfB : flagB = 0 ∨ flagB = 1)
    (hfC : flagC = 0 ∨ flagC = 1)
    (fuel : Nat) (hfuel : (remaining.length + 1) * 25 + 35 ≤ fuel) :
    (bfRun ([BFInstruction.loop scanBody] ++ phase4)
      (mkScanBFState flagA flagB flagC currentByte remaining)
      fuel).map BFState.outputBuf =
    some [if flagA != 0 && flagB != 0 &&
        (flagC != 0 || currentByte == 2 ||
         remaining.any (· == 2)) then 1 else 0] := by
  induction remaining generalizing currentByte flagC fuel with
  | nil =>
    simp only [List.any]
    have hmin : 60 ≤ fuel := by omega
    rcases hcur with rfl | rfl <;> rcases hfA with rfl | rfl <;>
      rcases hfB with rfl | rfl <;> rcases hfC with rfl | rfl <;>
      exact bfRun_map_output_fuel_ge' _ _ 60 fuel _ hmin (by decide)
  | cons b bs ih_rem =>
    have hb : b = 1 ∨ b = 2 := hrem b (List.Mem.head _)
    have hbs : ∀ v ∈ bs, v = 1 ∨ v = 2 := fun v hv => hrem v (List.Mem.tail _ hv)
    have hfl : (bs.length + 2) * 25 + 35 ≤ fuel := by
      have : (b :: bs).length = bs.length + 1 := List.length_cons; omega
    obtain rfl | rfl := hcur
    ·
      rw [show fuel = (fuel - 4) + 4 from by omega, scan_iteration_cur1]
      have hIH := ih_rem flagC b hb hbs hfC (fuel - 4) (by omega)
      simp only [show ((1 : UInt8) == 2) = false from by decide,
        show ((b :: bs).any fun x => x == 2) = ((b == 2) || (bs.any fun x => x == 2)) from rfl,
        Bool.false_or, Bool.or_assoc] at *
      exact hIH
    ·
      obtain rfl | rfl := hfC
      ·
        rw [show fuel = (fuel - 20) + 20 from by omega, scan_iteration_cur2_fC0,
          show ((2 : UInt8) == 2) = true from by decide]
        have hIH := ih_rem 1 b hb hbs (Or.inr rfl) (fuel - 20) (by omega)
        simp only [show ((0 : UInt8) != 0) = false from by decide,
          show ((1 : UInt8) != 0) = true from by decide,
          Bool.false_or, Bool.true_or, Bool.or_true, Bool.and_true] at hIH ⊢
        exact hIH
      ·
        rw [show fuel = (fuel - 22) + 22 from by omega, scan_iteration_cur2_fC1,
          show ((2 : UInt8) == 2) = true from by decide]
        have hIH := ih_rem 1 b hb hbs (Or.inr rfl) (fuel - 22) (by omega)
        simp only [show ((1 : UInt8) != 0) = true from by decide,
          Bool.true_or, Bool.or_true, Bool.and_true] at hIH ⊢
        exact hIH

private example : (bfRun ([BFInstruction.loop scanBody] ++ phase4)
    (mkScanBFState 1 1 0 2 []) 50).map BFState.outputBuf = some [1] := by decide +kernel
private example : (bfRun ([BFInstruction.loop scanBody] ++ phase4)
    (mkScanBFState 1 1 1 2 []) 60).map BFState.outputBuf = some [1] := by decide +kernel
private example : (bfRun ([BFInstruction.loop scanBody] ++ phase4)
    (mkScanBFState 1 1 0 1 [2]) 70).map BFState.outputBuf = some [1] := by decide +kernel
private example : (bfRun ([BFInstruction.loop scanBody] ++ phase4)
    (mkScanBFState 1 1 0 1 [1, 2]) 90).map BFState.outputBuf = some [1] := by decide +kernel

private def phase12 : List BFInstruction :=
  [ .input, .decrement,
    .loop [.loop [.decrement],
           .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
           .increment,
           .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft]
  ] ++
  [ .moveRight, .input,
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .increment,
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .decrement,
    .loop [.loop [.decrement],
           .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
           .decrement,
           .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft]
  ]

private def phase34 : List BFInstruction :=
  [ .moveRight, .input,
    .loop [.decrement,
           .loop [.loop [.decrement],
                  .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
                  .loop [.decrement], .increment,
                  .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft],
           .input]
  ] ++
  [ .moveRight, .moveRight, .moveRight,
    .loop [.moveRight,
           .loop [.moveRight,
                  .loop [.moveRight, .increment, .moveLeft, .loop [.decrement]],
                  .moveLeft, .loop [.decrement]],
           .moveLeft, .loop [.decrement]],
    .moveRight, .moveRight, .moveRight, .output]

private theorem gapDetectorUnaryAST_eq_phases :
    gapDetectorUnaryAST = phase12 ++ phase34 := by decide +kernel

private theorem uint8_1_beq_0 : ((1 : UInt8) == 0) = false := by decide
private theorem uint8_2_beq_0 : ((2 : UInt8) == 0) = false := by decide
private theorem uint8_0_beq_0 : ((0 : UInt8) == 0) = true := by decide
private theorem uint8_1_sub_1 : (1 : UInt8) - 1 = 0 := by decide
private theorem uint8_2_sub_1 : (2 : UInt8) - 1 = 1 := by decide
private theorem uint8_0_add_1 : (0 : UInt8) + 1 = 1 := by decide
private theorem uint8_1_add_1 : (1 : UInt8) + 1 = 2 := by decide

set_option maxHeartbeats 800000000 in
private theorem phase12_enters_scan_b1_b1 (b : UInt8) (bs : List UInt8) (fuel : Nat) :
    bfRun gapDetectorUnaryAST (BFState.initial (1 :: 1 :: b :: bs)) (fuel + 20) =
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState 0 1 0 b bs) fuel := by
  simp [gapDetectorUnaryAST, BFState.initial, bfRun, bfExecOne, BFState.current,
    BFState.write, scanBody, phase4, mkScanBFState]
  <;> (congr 1; congr 1; funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
       by_cases h2 : i = 2 <;> simp_all [beq_iff_eq] <;>
       (by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;> by_cases h7 : i = 7 <;>
        simp_all [beq_iff_eq]))

set_option maxHeartbeats 800000000 in
private theorem phase12_enters_scan_b1_b2 (b : UInt8) (bs : List UInt8) (fuel : Nat) :
    bfRun gapDetectorUnaryAST (BFState.initial (1 :: 2 :: b :: bs)) (fuel + 35) =
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState 0 0 0 b bs) fuel := by
  simp [gapDetectorUnaryAST, BFState.initial, bfRun, bfExecOne, BFState.current,
    BFState.write, scanBody, phase4, mkScanBFState]
  <;> (congr 1; congr 1; funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
       by_cases h2 : i = 2 <;> simp_all [beq_iff_eq] <;>
       (by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;> by_cases h7 : i = 7 <;>
        simp_all [beq_iff_eq]))

set_option maxHeartbeats 800000000 in
private theorem phase12_enters_scan_b2_b1 (b : UInt8) (bs : List UInt8) (fuel : Nat) :
    bfRun gapDetectorUnaryAST (BFState.initial (2 :: 1 :: b :: bs)) (fuel + 35) =
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState 1 1 0 b bs) fuel := by
  simp [gapDetectorUnaryAST, BFState.initial, bfRun, bfExecOne, BFState.current,
    BFState.write, scanBody, phase4, mkScanBFState]
  <;> (congr 1; congr 1; funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
       by_cases h2 : i = 2 <;> simp_all [beq_iff_eq] <;>
       (by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;> by_cases h7 : i = 7 <;>
        simp_all [beq_iff_eq]))

set_option maxHeartbeats 800000000 in
private theorem phase12_enters_scan_b2_b2 (b : UInt8) (bs : List UInt8) (fuel : Nat) :
    bfRun gapDetectorUnaryAST (BFState.initial (2 :: 2 :: b :: bs)) (fuel + 50) =
    bfRun ([BFInstruction.loop scanBody] ++ phase4) (mkScanBFState 1 0 0 b bs) fuel := by
  simp [gapDetectorUnaryAST, BFState.initial, bfRun, bfExecOne, BFState.current,
    BFState.write, scanBody, phase4, mkScanBFState]
  <;> (congr 1; congr 1; funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
       by_cases h2 : i = 2 <;> simp_all [beq_iff_eq] <;>
       (by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;> by_cases h7 : i = 7 <;>
        simp_all [beq_iff_eq]))

theorem bfGap_on_bytes (b0 b1 : UInt8) (rest : List UInt8)
    (hb0 : b0 = 1 ∨ b0 = 2) (hb1 : b1 = 1 ∨ b1 = 2)
    (hrest : ∀ v ∈ rest, v = 1 ∨ v = 2)
    (fuel : Nat) (hfuel : (rest.length + 2) * 25 + 1200 ≤ fuel) :
    bfRunOnInput gapDetectorUnaryAST (b0 :: b1 :: rest) fuel =
    some [if (b0 == 2) && !(b1 == 2) && rest.any (· == 2) then 1 else 0] := by
  cases rest with
  | nil =>
    simp
    have hmin : 1250 ≤ fuel := by omega
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    exact bfRunOnInput_fuel_ge _ _ 1250 fuel _ hmin (by decide)
  | cons b bs =>
    have hb : b = 1 ∨ b = 2 := hrest b (List.Mem.head _)
    have hbs : ∀ v ∈ bs, v = 1 ∨ v = 2 := fun v hv => hrest v (List.Mem.tail _ hv)
    simp only [bfRunOnInput, Option.map_eq_some_iff]
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl
    ·
      have hfuel_scan : (bs.length + 1) * 25 + 35 ≤ fuel - 20 := by
        have : (b :: bs).length = bs.length + 1 := List.length_cons; omega
      rw [show fuel = (fuel - 20) + 20 from by omega]
      rw [phase12_enters_scan_b1_b1]
      have hscan := scanAndOutput_output 0 1 0 b bs hb hbs (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
        (fuel - 20) hfuel_scan
      obtain ⟨st, hst, hout⟩ := Option.map_eq_some_iff.mp hscan
      exact ⟨st, hst, by rw [hout]; simp⟩
    ·
      have hfuel_scan : (bs.length + 1) * 25 + 35 ≤ fuel - 35 := by
        have : (b :: bs).length = bs.length + 1 := List.length_cons; omega
      rw [show fuel = (fuel - 35) + 35 from by omega]
      rw [phase12_enters_scan_b1_b2]
      have hscan := scanAndOutput_output 0 0 0 b bs hb hbs (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (fuel - 35) hfuel_scan
      obtain ⟨st, hst, hout⟩ := Option.map_eq_some_iff.mp hscan
      exact ⟨st, hst, by rw [hout]; simp⟩
    ·
      have hfuel_scan : (bs.length + 1) * 25 + 35 ≤ fuel - 35 := by
        have : (b :: bs).length = bs.length + 1 := List.length_cons; omega
      rw [show fuel = (fuel - 35) + 35 from by omega]
      rw [phase12_enters_scan_b2_b1]
      have hscan := scanAndOutput_output 1 1 0 b bs hb hbs (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
        (fuel - 35) hfuel_scan
      obtain ⟨st, hst, hout⟩ := Option.map_eq_some_iff.mp hscan
      exact ⟨st, hst, by rw [hout]; simp⟩
    ·
      have hfuel_scan : (bs.length + 1) * 25 + 35 ≤ fuel - 50 := by
        have : (b :: bs).length = bs.length + 1 := List.length_cons; omega
      rw [show fuel = (fuel - 50) + 50 from by omega]
      rw [phase12_enters_scan_b2_b2]
      have hscan := scanAndOutput_output 1 0 0 b bs hb hbs (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        (fuel - 50) hfuel_scan
      obtain ⟨st, hst, hout⟩ := Option.map_eq_some_iff.mp hscan
      exact ⟨st, hst, by rw [hout]; simp⟩

theorem bfGap_empty (fuel : Nat) (hfuel : 1200 ≤ fuel) :
    bfRunOnInput gapDetectorUnaryAST [] fuel = some [0] :=
  bfRunOnInput_fuel_ge _ _ 1200 fuel _ hfuel (by decide)

theorem bfGap_single (b : UInt8) (hb : b = 1 ∨ b = 2)
    (fuel : Nat) (hfuel : 1220 ≤ fuel) :
    bfRunOnInput gapDetectorUnaryAST [b] fuel = some [0] := by
  rcases hb with rfl | rfl <;>
  exact bfRunOnInput_fuel_ge _ _ 1220 fuel _ hfuel (by decide)

private def bitmapDm2Body : List BFInstruction :=
  [.decrement,
   .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
   .loop [.decrement], .increment,
   .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
   .loop [
     .moveRight, .increment,
     .moveLeft, .loop [.decrement],
     .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
     .decrement,
     .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
   ],
   .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
   .loop [
     .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
     .increment,
     .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
     .decrement
   ],
   .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft]

private def mkDm2St (val toggle quot : UInt8) (rest : Int → UInt8)
    (inp : List UInt8) (outp : List UInt8) : BFState :=
  { tape := fun i =>
      if i == 0 then val
      else if i == 1 then toggle
      else if i == 2 then quot
      else if i == 7 then 0
      else rest i
    pointer := 0
    inputBuf := inp
    outputBuf := outp }

private theorem dm2_loop_exit (rest : Int → UInt8) (inp : List UInt8)
    (outp : List UInt8) (t q : UInt8) (prog : List BFInstruction) (fuel : Nat) :
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St 0 t q rest inp outp) (fuel + 1) =
    bfRun prog (mkDm2St 0 t q rest inp outp) fuel := by
  simp [bfRun, bfExecOne, BFState.current, mkDm2St, List.cons_append]

private theorem dm2_loop_enter (v t q : UInt8) (hv : v ≠ 0) (rest : Int → UInt8)
    (inp : List UInt8) (outp : List UInt8)
    (prog : List BFInstruction) (fuel : Nat) :
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St v t q rest inp outp) (fuel + 1) =
    bfRun (bitmapDm2Body ++ [BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St v t q rest inp outp) fuel := by
  have : (v == 0) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hv (by simpa using h)
  simp [bfRun, bfExecOne, BFState.current, mkDm2St, this, List.cons_append]

set_option maxHeartbeats 800000000 in
private theorem dm2_body_toggle0 (v q : UInt8) (rest : Int → UInt8)
    (inp : List UInt8) (outp : List UInt8)
    (prog : List BFInstruction) (fuel : Nat) :
    bfRun (bitmapDm2Body ++ [BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St v 0 q rest inp outp) (fuel + 46) =
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St (v - 1) 1 q rest inp outp) fuel := by
  simp [bitmapDm2Body, bfRun, bfExecOne, BFState.current, BFState.write, mkDm2St]
  <;> (congr 1; congr 1; funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
       by_cases h7 : i = 7 <;> simp_all [beq_iff_eq] <;>
       (by_cases h2 : i = 2 <;> simp_all [beq_iff_eq]))

set_option maxHeartbeats 800000000 in
private theorem dm2_body_toggle1 (v q : UInt8) (rest : Int → UInt8)
    (inp : List UInt8) (outp : List UInt8)
    (prog : List BFInstruction) (fuel : Nat) :
    bfRun (bitmapDm2Body ++ [BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St v 1 q rest inp outp) (fuel + 51) =
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St (v - 1) 0 (q + 1) rest inp outp) fuel := by
  simp [bitmapDm2Body, bfRun, bfExecOne, BFState.current, BFState.write, mkDm2St]
  <;> (congr 1; congr 1; funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
       by_cases h7 : i = 7 <;> simp_all [beq_iff_eq] <;>
       (by_cases h2 : i = 2 <;> simp_all [beq_iff_eq]))

private theorem dm2_step0 (v q : UInt8) (hv : v ≠ 0) (rest : Int → UInt8)
    (inp : List UInt8) (outp : List UInt8)
    (prog : List BFInstruction) (fuel : Nat) :
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St v 0 q rest inp outp) (fuel + 47) =
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St (v - 1) 1 q rest inp outp) fuel := by
  rw [show fuel + 47 = (fuel + 46) + 1 from by omega]
  rw [dm2_loop_enter v 0 q hv]
  exact dm2_body_toggle0 v q rest inp outp prog fuel

private theorem dm2_step1 (v q : UInt8) (hv : v ≠ 0) (rest : Int → UInt8)
    (inp : List UInt8) (outp : List UInt8)
    (prog : List BFInstruction) (fuel : Nat) :
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St v 1 q rest inp outp) (fuel + 52) =
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St (v - 1) 0 (q + 1) rest inp outp) fuel := by
  rw [show fuel + 52 = (fuel + 51) + 1 from by omega]
  rw [dm2_loop_enter v 1 q hv]
  exact dm2_body_toggle1 v q rest inp outp prog fuel

private theorem dm2_loop_tight (n : Nat) (hn : n ≤ 255) (q : UInt8)
    (rest : Int → UInt8) (inp : List UInt8) (outp : List UInt8)
    (prog : List BFInstruction) (fuel : Nat) (hfuel : 50 * n + 1 ≤ fuel) :
    ∃ fuel_rem, fuel_rem ≤ fuel ∧
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St n.toUInt8 0 q rest inp outp) fuel =
    bfRun prog
      (mkDm2St 0 (n % 2).toUInt8 (q + (n / 2).toUInt8) rest inp outp)
      fuel_rem := by
  suffices ∀ (k : Nat), k ≤ 255 → ∀ (q : UInt8) (fuel : Nat),
      50 * k + 1 ≤ fuel →
      ∃ fuel_rem, fuel_rem ≤ fuel ∧
      bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
        (mkDm2St k.toUInt8 0 q rest inp outp) fuel =
      bfRun prog
        (mkDm2St 0 (k % 2).toUInt8 (q + (k / 2).toUInt8) rest inp outp)
        fuel_rem from this n hn q fuel hfuel
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro hk q fuel hfuel
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : (0 : Nat).toUInt8 = 0 := by decide +kernel
    refine ⟨fuel - 1, by omega, ?_⟩
    rw [h0, show fuel = (fuel - 1) + 1 from by omega,
      dm2_loop_exit rest inp outp 0 q prog (fuel - 1)]
    simp [h0]
  · by_cases hk1 : k = 1
    · subst hk1
      have h1eq : (1 : Nat).toUInt8 = 1 := by decide +kernel
      refine ⟨fuel - 48, by omega, ?_⟩
      rw [h1eq, show fuel = (fuel - 47) + 47 from by omega,
        dm2_step0 1 q (by decide) rest inp outp prog (fuel - 47)]
      rw [show (1 : UInt8) - 1 = 0 from by decide,
        show fuel - 47 = (fuel - 48) + 1 from by omega,
        dm2_loop_exit rest inp outp 1 q prog (fuel - 48)]
      simp only [show 1 % 2 = 1 from by omega, show 1 / 2 = 0 from by omega]
      simp [show (0 : Nat).toUInt8 = 0 from by decide +kernel]
    · have hk_ge2 : k ≥ 2 := by omega
      have hne : k.toUInt8 ≠ 0 := by
        intro h; have := UInt8.toNat_inj.mpr h
        simp [UInt8.toNat_ofNat] at this; omega
      have hne_sub1 : k.toUInt8 - 1 ≠ 0 := by
        intro h; have := UInt8.toNat_inj.mpr h
        simp [UInt8.toNat_sub, UInt8.toNat_ofNat] at this; omega
      have hsub2 : k.toUInt8 - 1 - 1 = (k - 2).toUInt8 := by
        apply UInt8.toNat_inj.mp
        simp [UInt8.toNat_sub, UInt8.toNat_ofNat]; omega
      have hk2 : k - 2 ≤ 255 := by omega
      have hfuel_k2 : 50 * (k - 2) + 1 ≤ fuel - 99 := by omega
      obtain ⟨fuel_rem, hfr_le, hfr_eq⟩ :=
        ih (k - 2) (by omega) hk2 (q + 1) (fuel - 99) hfuel_k2
      refine ⟨fuel_rem, by omega, ?_⟩
      rw [show fuel = (fuel - 47) + 47 from by omega,
        dm2_step0 k.toUInt8 q hne rest inp outp prog (fuel - 47)]
      rw [show fuel - 47 = (fuel - 99) + 52 from by omega,
        dm2_step1 (k.toUInt8 - 1) q hne_sub1 rest inp outp prog (fuel - 99)]
      rw [hsub2, hfr_eq]
      have hmod : k % 2 = (k - 2) % 2 := by omega
      have hadd : (q + 1) + ((k - 2) / 2).toUInt8 = q + (k / 2).toUInt8 := by
        apply UInt8.toNat_inj.mp
        simp [UInt8.toNat_add, UInt8.toNat_ofNat]; omega
      rw [hmod, hadd]

theorem dm2_loop_correct (n : Nat) (hn : n ≤ 255) (q : UInt8)
    (rest : Int → UInt8) (inp : List UInt8) (outp : List UInt8)
    (prog : List BFInstruction) (fuel : Nat) (hfuel : 52 * n + 1 ≤ fuel) :
    ∃ fuel_rem, fuel_rem ≤ fuel ∧
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St n.toUInt8 0 q rest inp outp) fuel =
    bfRun prog
      (mkDm2St 0 (n % 2).toUInt8 (q + (n / 2).toUInt8) rest inp outp)
      fuel_rem :=
  dm2_loop_tight n hn q rest inp outp prog fuel (by omega)

private theorem uint8_and_or_distrib (x y z : UInt8) :
    (x ||| y) &&& z = (x &&& z) ||| (y &&& z) := by
  apply UInt8.eq_of_toBitVec_eq
  rw [UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_or,
      UInt8.toBitVec_and, UInt8.toBitVec_and]
  exact BitVec.and_or_distrib_right

private theorem uint8_shr_or (x y n : UInt8) :
    (x ||| y) >>> n = (x >>> n) ||| (y >>> n) := by
  apply UInt8.eq_of_toBitVec_eq
  rw [UInt8.toBitVec_shiftRight, UInt8.toBitVec_or, UInt8.toBitVec_or,
      UInt8.toBitVec_shiftRight, UInt8.toBitVec_shiftRight]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]

private theorem uint8_or_zero' (x : UInt8) : x ||| 0 = x := by
  apply UInt8.eq_of_toBitVec_eq; rw [UInt8.toBitVec_or]; exact BitVec.or_zero

private theorem uint8_or_one_and_one (x : UInt8) : (x ||| 1) &&& 1 = 1 := by
  apply UInt8.eq_of_toBitVec_eq
  rw [UInt8.toBitVec_and, UInt8.toBitVec_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases (UInt8.toBitVec 1).getLsbD i <;> simp

private theorem uint8_and1_or_one (x : UInt8) : (x &&& 1) ||| 1 = 1 := by
  apply UInt8.eq_of_toBitVec_eq
  rw [UInt8.toBitVec_or, UInt8.toBitVec_and]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, BitVec.getLsbD_and]

private theorem uint8_or_ne_zero_right (x y : UInt8) (hy : y ≠ 0) : x ||| y ≠ 0 := by
  intro h; apply hy; apply UInt8.eq_of_toBitVec_eq
  exact (BitVec.or_eq_zero_iff.mp (by rw [← UInt8.toBitVec_or]; exact congrArg _ h)).2

private theorem shift_one_and_one_zero' (n : Nat) (hn : 0 < n) (hn8 : n < 8) :
    ((1 : UInt8) <<< n.toUInt8) &&& 1 = 0 := by
  interval_cases n <;> decide +kernel

private theorem shift_shr1_and1_zero' (n : Nat) (hn : n < 8) (hn1 : n ≠ 1) :
    (((1 : UInt8) <<< n.toUInt8) >>> (1 : UInt8)) &&& 1 = 0 := by
  interval_cases n <;> simp_all <;> decide +kernel

private theorem shift_shr2_zero' (n : Nat) (hn : n < 2) :
    ((1 : UInt8) <<< n.toUInt8) >>> (2 : UInt8) = 0 := by
  interval_cases n <;> decide +kernel

private theorem shift_shr2_ne_zero' (n : Nat) (hn2 : 2 ≤ n) (hn8 : n < 8) :
    ((1 : UInt8) <<< n.toUInt8) >>> (2 : UInt8) ≠ 0 := by
  interval_cases n <;> decide +kernel

private theorem shift_one_ne_zero' (n : Nat) (hn : n < 8) :
    ((1 : UInt8) <<< n.toUInt8) ≠ 0 := by
  interval_cases n <;> decide +kernel

private theorem bitmap_foldl_and1 (spec : List Nat) (acc : UInt8) :
    (spec.foldl (fun (a : UInt8) (level : Nat) =>
      if level / 8 == 0 then a ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else a) acc) &&& 1 =
    if spec.contains 0 then 1 else acc &&& 1 := by
  induction spec generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl]; rw [ih]
    by_cases hd0 : hd = 0
    · subst hd0
      rw [show (0 / 8 == 0) = true from by decide, if_pos rfl,
          show ((0 : Nat) % 8).toUInt8 = (0 : UInt8) from by decide,
          show (1 : UInt8) <<< (0 : UInt8) = 1 from by decide,
          show ((0 : Nat) :: tl).contains 0 = true from by
            rw [List.contains_cons]; simp [BEq.beq],
          if_pos rfl]
      split <;> first | rfl | exact uint8_or_one_and_one acc
    · rw [show (hd :: tl).contains 0 = tl.contains 0 from by
        rw [List.contains_cons]; simp [BEq.beq, decide_eq_true_eq]; omega]
      congr 1
      by_cases hdiv : (hd / 8 == 0) = true
      · rw [if_pos hdiv]
        have hlt8 : hd < 8 := by rw [beq_iff_eq] at hdiv; omega
        rw [uint8_and_or_distrib,
            show hd % 8 = hd from Nat.mod_eq_of_lt hlt8,
            shift_one_and_one_zero' hd (by omega) hlt8,
            uint8_or_zero']
      · rw [if_neg hdiv]

private theorem bitmap_foldl_shr1_and1 (spec : List Nat) (acc : UInt8) :
    ((spec.foldl (fun (a : UInt8) (level : Nat) =>
      if level / 8 == 0 then a ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else a) acc) >>> (1 : UInt8)) &&& 1 =
    if spec.contains 1 then 1 else (acc >>> (1 : UInt8)) &&& 1 := by
  induction spec generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl]; rw [ih]
    by_cases hd1 : hd = 1
    · subst hd1
      rw [show (1 / 8 == 0) = true from by decide, if_pos rfl,
          show ((1 : Nat) % 8).toUInt8 = (1 : UInt8) from by decide,
          show ((1 : Nat) :: tl).contains 1 = true from by
            rw [List.contains_cons]; simp [BEq.beq],
          if_pos rfl]
      split
      · rfl
      · rw [uint8_shr_or, uint8_and_or_distrib,
            show (((1 : UInt8) <<< (1 : UInt8)) >>> (1 : UInt8)) &&& 1 = 1 from by decide +kernel]
        exact uint8_and1_or_one (acc >>> 1)
    · rw [show (hd :: tl).contains 1 = tl.contains 1 from by
        rw [List.contains_cons]; simp [BEq.beq, decide_eq_true_eq]; omega]
      congr 1
      by_cases hdiv : (hd / 8 == 0) = true
      · rw [if_pos hdiv]
        have hlt8 : hd < 8 := by rw [beq_iff_eq] at hdiv; omega
        rw [uint8_shr_or, uint8_and_or_distrib,
            show hd % 8 = hd from Nat.mod_eq_of_lt hlt8,
            shift_shr1_and1_zero' hd hlt8 (by omega),
            uint8_or_zero']
      · rw [if_neg hdiv]

private theorem bitmap_foldl_shr2_ne_zero (spec : List Nat) (acc : UInt8) :
    ((spec.foldl (fun (a : UInt8) (level : Nat) =>
      if level / 8 == 0 then a ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else a) acc) >>> (2 : UInt8) ≠ 0) ↔
    (acc >>> (2 : UInt8) ≠ 0 ∨ ∃ e ∈ spec, 2 ≤ e ∧ e < 8) := by
  induction spec generalizing acc with
  | nil => simp only [List.foldl, List.not_mem_nil, false_and, exists_false, or_false]
  | cons hd tl ih =>
    simp only [List.foldl]; rw [ih]
    by_cases hdiv : (hd / 8 == 0) = true
    · rw [if_pos hdiv]
      have hlt8 : hd < 8 := by rw [beq_iff_eq] at hdiv; omega
      rw [uint8_shr_or, show hd % 8 = hd from Nat.mod_eq_of_lt hlt8]
      by_cases h2 : 2 ≤ hd
      · constructor
        · intro _; right; exact ⟨hd, List.mem_cons_self, h2, hlt8⟩
        · intro _; left; exact uint8_or_ne_zero_right _ _ (shift_shr2_ne_zero' hd h2 hlt8)
      · rw [shift_shr2_zero' hd (by omega), uint8_or_zero']
        constructor
        · intro h; rcases h with h | ⟨e, he, h2e, h8e⟩
          · left; exact h
          · right; exact ⟨e, List.mem_cons_of_mem _ he, h2e, h8e⟩
        · intro h; rcases h with h | ⟨e, he, h2e, h8e⟩
          · left; exact h
          · rcases List.mem_cons.mp he with rfl | hmem
            · omega
            · right; exact ⟨e, hmem, h2e, h8e⟩
    · rw [if_neg hdiv]
      constructor
      · intro h; rcases h with h | ⟨e, he, h2e, h8e⟩
        · left; exact h
        · right; exact ⟨e, List.mem_cons_of_mem _ he, h2e, h8e⟩
      · intro h; rcases h with h | ⟨e, he, h2e, h8e⟩
        · left; exact h
        · rcases List.mem_cons.mp he with rfl | hmem
          · rw [beq_iff_eq] at hdiv; omega
          · right; exact ⟨e, hmem, h2e, h8e⟩

private theorem bitmap_byte_foldl_ne_zero (j : Nat) (spec : List Nat) (acc : UInt8) :
    (spec.foldl (fun (a : UInt8) (level : Nat) =>
      if level / 8 == j then a ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else a) acc ≠ 0) ↔
    (acc ≠ 0 ∨ ∃ e ∈ spec, e / 8 = j) := by
  induction spec generalizing acc with
  | nil => simp only [List.foldl, List.not_mem_nil, false_and, exists_false, or_false]
  | cons hd tl ih =>
    simp only [List.foldl]; rw [ih]
    by_cases hdiv : (hd / 8 == j) = true
    · rw [if_pos hdiv]
      constructor
      · intro _; right; exact ⟨hd, List.mem_cons_self, beq_iff_eq.mp hdiv⟩
      · intro _
        left; exact uint8_or_ne_zero_right acc _
          (shift_one_ne_zero' (hd % 8) (Nat.mod_lt hd (by omega)))
    · rw [if_neg hdiv]
      constructor
      · intro h; rcases h with h | ⟨e, he, hej⟩
        · left; exact h
        · right; exact ⟨e, List.mem_cons_of_mem _ he, hej⟩
      · intro h; rcases h with h | ⟨e, he, hej⟩
        · left; exact h
        · rcases List.mem_cons.mp he with rfl | hmem
          · rw [beq_iff_eq] at hdiv; exact absurd hej hdiv
          · right; exact ⟨e, hmem, hej⟩

private theorem encodeBitmap_getElem (spec : FiniteSpectrum) (j : Nat) (hj : j < 32) :
    (encodeBitmap spec)[j]'(by rw [show (encodeBitmap spec).length = 32 from by
        simp [encodeBitmap, List.length_map, List.length_range]]; exact hj) =
    spec.foldl (fun (a : UInt8) (level : Nat) =>
      if level / 8 == j then a ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else a) 0 := by simp [encodeBitmap]

theorem encodeBitmap_byte_ne_zero (spec : FiniteSpectrum) (j : Nat) (hj : j < 32) :
    (encodeBitmap spec)[j]'(by rw [show (encodeBitmap spec).length = 32 from by
        simp [encodeBitmap, List.length_map, List.length_range]]; exact hj) ≠ 0 ↔
    ∃ e ∈ spec, e / 8 = j := by
  rw [encodeBitmap_getElem spec j hj, bitmap_byte_foldl_ne_zero]; simp

theorem encodeBitmap_length (spec : FiniteSpectrum) :
    (encodeBitmap spec).length = 32 := by
  simp [encodeBitmap, List.length_map, List.length_range]

theorem encodeBitmap_byte0_bit0 (spec : FiniteSpectrum) :
    (encodeBitmap spec)[0]'(by simp [encodeBitmap_length]) &&& 1 =
    if spec.contains 0 then 1 else 0 := by
  have h : (encodeBitmap spec)[0]'(by simp [encodeBitmap_length]) =
    spec.foldl (fun (a : UInt8) (level : Nat) =>
      if level / 8 == 0 then a ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else a) 0 := by simp [encodeBitmap]
  rw [h, bitmap_foldl_and1, show (0 : UInt8) &&& 1 = 0 from by decide +kernel]

theorem encodeBitmap_byte0_bit1 (spec : FiniteSpectrum) :
    ((encodeBitmap spec)[0]'(by simp [encodeBitmap_length]) >>> 1) &&& 1 =
    if spec.contains 1 then 1 else 0 := by
  have h : (encodeBitmap spec)[0]'(by simp [encodeBitmap_length]) =
    spec.foldl (fun (a : UInt8) (level : Nat) =>
      if level / 8 == 0 then a ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else a) 0 := by simp [encodeBitmap]
  rw [h, bitmap_foldl_shr1_and1,
      show ((0 : UInt8) >>> (1 : UInt8)) &&& 1 = 0 from by decide +kernel]

theorem encodeBitmap_byte0_div4_pos (spec : FiniteSpectrum)
    (_hbound : ∀ e ∈ spec, e < 256) :
    ((encodeBitmap spec)[0]'(by simp [encodeBitmap_length]) >>> 2 ≠ 0) ↔
    (∃ e ∈ spec, 2 ≤ e ∧ e < 8) := by
  have h : (encodeBitmap spec)[0]'(by simp [encodeBitmap_length]) =
    spec.foldl (fun (a : UInt8) (level : Nat) =>
      if level / 8 == 0 then a ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else a) 0 := by simp [encodeBitmap]
  rw [h, bitmap_foldl_shr2_ne_zero]
  constructor
  · intro h; rcases h with h | ⟨e, he, h2e, h8e⟩
    · exact absurd rfl h
    · exact ⟨e, he, h2e, h8e⟩
  · intro ⟨e, he, h2e, h8e⟩; right; exact ⟨e, he, h2e, h8e⟩

theorem encodeBitmap_tail_nonzero (spec : FiniteSpectrum)
    (hbound : ∀ e ∈ spec, e < 256) :
    ((encodeBitmap spec).drop 1).any (· != 0) = true ↔
    (∃ e ∈ spec, 8 ≤ e) := by
  have hlen : (encodeBitmap spec).length = 32 := by
    simp [encodeBitmap, List.length_map, List.length_range]
  rw [List.any_eq_true]
  constructor
  ·
    intro ⟨b, hb_mem, hb_ne⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb_mem
    have hi31 : i < 31 := by rw [List.length_drop, hlen] at hi; exact hi
    rw [List.getElem_drop] at hb_ne
    have hne : (encodeBitmap spec)[1 + i]'(by rw [hlen]; omega) ≠ 0 := by
      intro h; simp [h] at hb_ne
    rw [encodeBitmap_byte_ne_zero spec (1 + i) (by omega)] at hne
    obtain ⟨e, he_mem, he_div⟩ := hne
    exact ⟨e, he_mem, by omega⟩
  ·
    intro ⟨e, he_mem, he_ge8⟩
    have he_lt256 := hbound e he_mem
    have hj : e / 8 < 32 := by omega
    have hj1 : 1 ≤ e / 8 := by omega
    have hne : (encodeBitmap spec)[e / 8]'(by rw [hlen]; exact hj) ≠ 0 := by
      rw [encodeBitmap_byte_ne_zero spec (e / 8) hj]; exact ⟨e, he_mem, rfl⟩
    set idx := e / 8 - 1 with hidx
    have hidx_lt : idx < ((encodeBitmap spec).drop 1).length := by
      rw [List.length_drop, hlen]; omega
    refine ⟨((encodeBitmap spec).drop 1)[idx]'hidx_lt, List.getElem_mem _, ?_⟩
    rw [List.getElem_drop]
    have h1idx : 1 + idx = e / 8 := by omega
    simp only [h1idx, bne_iff_ne]
    exact hne

private theorem bfRun_step (prog : List BFInstruction) (s : BFState)
    (n : Nat) (p : List BFInstruction) (s' : BFState)
    (h : bfExecOne prog s = some (p, s')) :
    bfRun prog s (n + 1) = bfRun p s' n := by
  simp [bfRun, h]

private theorem bfRun_nil_all (s : BFState) (fuel : Nat) :
    bfRun [] s fuel = some s := by
  cases fuel with
  | zero => simp [bfRun]
  | succ n => simp [bfRun, bfExecOne]

theorem bfRun_append_exact {p1 p2 : List BFInstruction} {s s1 s2 : BFState} {f1 f2 : Nat}
    (h1 : bfRun p1 s f1 = some s1) (h2 : bfRun p2 s1 f2 = some s2) :
    bfRun (p1 ++ p2) s (f1 + f2) = some s2 := by
  obtain ⟨fuel', hge, heq⟩ := bfRun_append_fuel_ge p1 p2 s f1 f2 s1 h1
  rw [heq, show fuel' = f2 + (fuel' - f2) from by omega]
  exact bfRun_fuel_mono p2 s1 f2 (fuel' - f2) s2 h2

theorem bfRun_fuel_ge {prog : List BFInstruction} {s r : BFState} {f fuel : Nat}
    (hf : f ≤ fuel) (h : bfRun prog s f = some r) :
    bfRun prog s fuel = some r := by
  rw [show fuel = f + (fuel - f) from by omega]
  exact bfRun_fuel_mono prog s f (fuel - f) r h

private theorem bfState_ext {s1 s2 : BFState}
    (htape : ∀ i, s1.tape i = s2.tape i) (hptr : s1.pointer = s2.pointer)
    (hinp : s1.inputBuf = s2.inputBuf) (hout : s1.outputBuf = s2.outputBuf) :
    s1 = s2 := by
  cases s1; cases s2; simp only at htape hptr hinp hout
  congr 1; exact funext htape

private theorem toUInt8_toNat_eq (n : Nat) : n.toUInt8.toNat = n % 256 := by
  change (BitVec.ofNat 8 n).toNat = n % 256
  simp [BitVec.toNat_ofNat]

private theorem bfRun_one_moveRight (s : BFState) :
    bfRun [.moveRight] s 1 = some { s with pointer := s.pointer + 1 } := by
  simp [bfRun, bfExecOne]

private theorem bfRun_one_moveLeft (s : BFState) :
    bfRun [.moveLeft] s 1 = some { s with pointer := s.pointer - 1 } := by
  simp [bfRun, bfExecOne]

private theorem bfRun_one_increment (s : BFState) :
    bfRun [.increment] s 1 = some (s.write (s.current + 1)) := by
  simp [bfRun, bfExecOne]

private theorem bfRun_one_decrement (s : BFState) :
    bfRun [.decrement] s 1 = some (s.write (s.current - 1)) := by
  simp [bfRun, bfExecOne]

private theorem bfRun_one_output (s : BFState) :
    bfRun [.output] s 1 = some { s with outputBuf := s.outputBuf ++ [s.current] } := by
  simp [bfRun, bfExecOne]

private theorem bfRun_one_input_cons (s : BFState) (b : UInt8) (bs : List UInt8)
    (h : s.inputBuf = b :: bs) :
    bfRun [.input] s 1 = some { (s.write b) with inputBuf := bs } := by
  simp [bfRun, bfExecOne, h]

private theorem bfRun_moveRight_rep (k : Nat) (s : BFState) :
    bfRun (List.replicate k .moveRight) s k =
      some { s with pointer := s.pointer + (k : Int) } := by
  induction k generalizing s with
  | zero => simp [bfRun]
  | succ m ih =>
    have hrep : List.replicate (m + 1) BFInstruction.moveRight =
        [BFInstruction.moveRight] ++ List.replicate m BFInstruction.moveRight := rfl
    rw [hrep, show m + 1 = 1 + m from by omega]
    have h1 := bfRun_one_moveRight s
    have h2 := ih { s with pointer := s.pointer + 1 }
    rw [bfRun_append_exact h1 h2]; congr 1
    apply bfState_ext
    · intro _; rfl
    · simp; omega
    · rfl
    · rfl

private theorem bfRun_moveLeft_rep (k : Nat) (s : BFState) :
    bfRun (List.replicate k .moveLeft) s k =
      some { s with pointer := s.pointer - (k : Int) } := by
  induction k generalizing s with
  | zero => simp [bfRun]
  | succ m ih =>
    have hrep : List.replicate (m + 1) BFInstruction.moveLeft =
        [BFInstruction.moveLeft] ++ List.replicate m BFInstruction.moveLeft := rfl
    rw [hrep, show m + 1 = 1 + m from by omega]
    have h1 := bfRun_one_moveLeft s
    have h2 := ih { s with pointer := s.pointer - 1 }
    rw [bfRun_append_exact h1 h2]; congr 1
    apply bfState_ext
    · intro _; rfl
    · simp; omega
    · rfl
    · rfl

private theorem bfRun_increment_rep (k : Nat) (s : BFState) :
    bfRun (List.replicate k .increment) s k =
      some { s with tape := (fun i =>
        if i == s.pointer then s.tape s.pointer + k.toUInt8 else s.tape i) } := by
  induction k generalizing s with
  | zero =>
    simp only [List.replicate_zero, bfRun, List.isEmpty, ite_true, Option.some.injEq]
    apply bfState_ext
    · intro i
      simp only [show (0 : Nat).toUInt8 = (0 : UInt8) from by decide +kernel, beq_iff_eq]
      split_ifs with h <;> simp [h]
    · rfl
    · rfl
    · rfl
  | succ m ih =>
    have hrep : List.replicate (m + 1) BFInstruction.increment =
        [BFInstruction.increment] ++ List.replicate m BFInstruction.increment := rfl
    rw [hrep, show m + 1 = 1 + m from by omega]
    have h1 := bfRun_one_increment s
    have h2 := ih (s.write (s.current + 1))
    rw [bfRun_append_exact h1 h2]; congr 1
    apply bfState_ext
    · intro i
      simp only [BFState.write, BFState.current, beq_iff_eq]
      split_ifs with h
      · apply UInt8.toNat_inj.mp
        simp only [UInt8.toNat_add, toUInt8_toNat_eq]
        have h1' : (1 : UInt8).toNat = 1 := rfl
        rw [h1']
        omega
      · rfl
    · simp [BFState.write]
    · simp [BFState.write]
    · simp [BFState.write]

private theorem bfRun_clear_loop_aux : ∀ (n : Nat) (s : BFState),
    (s.tape s.pointer).toNat = n →
    bfRun [.loop [.decrement]] s (2 * n + 1) =
      some { s with tape := (fun i => if i == s.pointer then 0 else s.tape i) }
  | 0, s, hn => by
    have hzero : s.tape s.pointer = 0 := UInt8.toNat_inj.mp hn
    have hexec : bfExecOne [.loop [.decrement]] s = some ([], s) := by
      simp [bfExecOne, BFState.current, hzero]
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexec, bfRun_nil_all]
    congr 1
    apply bfState_ext
    · intro i
      simp only [beq_iff_eq]; split_ifs with h
      · rw [h, hzero]
      · rfl
    · rfl
    · rfl
    · rfl
  | k + 1, s, hn => by
    have hne : s.tape s.pointer ≠ 0 := by
      intro h; rw [h] at hn; simp at hn
    have hbeq : (s.tape s.pointer == 0) = false := by simp [hne]
    have hexec : bfExecOne [.loop [.decrement]] s =
        some ([.decrement, .loop [.decrement]], s) := by
      simp [bfExecOne, BFState.current, hbeq]
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 from by omega,
      bfRun_step _ _ (2 * k + 2) _ _ hexec,
      show ([.decrement, .loop [.decrement]] : List BFInstruction) =
        [.decrement] ++ [.loop [.decrement]] from rfl,
      show 2 * k + 2 = 1 + (2 * k + 1) from by omega]
    have hdec := bfRun_one_decrement s
    have hnext_val : ((s.write (s.current - 1)).tape (s.write (s.current - 1)).pointer).toNat = k := by
      simp only [BFState.write, BFState.current, beq_self_eq_true, ite_true, UInt8.toNat_sub]
      have h1 : (1 : UInt8).toNat = 1 := rfl
      have hlt := (s.tape s.pointer).toNat_lt
      rw [h1, hn]
      omega
    have hih := bfRun_clear_loop_aux k (s.write (s.current - 1)) hnext_val
    rw [bfRun_append_exact hdec hih]
    congr 1
    apply bfState_ext
    · intro i; simp only [BFState.write, beq_iff_eq]; split_ifs <;> rfl
    · simp [BFState.write]
    · simp [BFState.write]
    · simp [BFState.write]

private theorem bfRun_clear_loop (s : BFState) :
    bfRun [.loop [.decrement]] s (2 * (s.tape s.pointer).toNat + 1) =
      some { s with tape := (fun i => if i == s.pointer then 0 else s.tape i) } :=
  bfRun_clear_loop_aux (s.tape s.pointer).toNat s rfl

private theorem bfRun_transfer_right_aux (d : Nat) (hd : 0 < d) :
    ∀ (n : Nat) (s : BFState),
    (s.tape s.pointer).toNat = n →
    bfRun [.loop ([.decrement] ++ List.replicate d .moveRight ++ [.increment] ++
        List.replicate d .moveLeft)] s ((2 * d + 3) * n + 1) =
      some { s with tape := (fun i =>
        if i == s.pointer then 0
        else if i == s.pointer + (d : Int) then
          s.tape (s.pointer + (d : Int)) + s.tape s.pointer
        else s.tape i) }
  | 0, s, hn => by
    have hzero : s.tape s.pointer = 0 := UInt8.toNat_inj.mp hn
    have hexec : bfExecOne [.loop ([.decrement] ++ List.replicate d .moveRight ++ [.increment] ++
        List.replicate d .moveLeft)] s = some ([], s) := by
      simp [bfExecOne, BFState.current, hzero]
    rw [show (2 * d + 3) * 0 + 1 = 0 + 1 from by omega,
      bfRun_step _ _ 0 _ _ hexec, bfRun_nil_all]
    congr 1
    apply bfState_ext
    · intro i
      simp only [beq_iff_eq]; split_ifs with h1 h2
      · rw [h1, hzero]
      · rw [h2, hzero]; simp
      · rfl
    · rfl
    · rfl
    · rfl
  | k + 1, s, hn => by
    set body : List BFInstruction := [.decrement] ++ List.replicate d .moveRight ++ [.increment] ++
      List.replicate d .moveLeft
    have hne : s.tape s.pointer ≠ 0 := by
      intro h; rw [h] at hn; simp at hn
    have hbeq : (s.tape s.pointer == 0) = false := by simp [hne]
    have hexec : bfExecOne [.loop body] s = some (body ++ [.loop body], s) := by
      simp [bfExecOne, BFState.current, hbeq]
    have hfuel_eq : (2 * d + 3) * (k + 1) + 1 = ((2 * d + 2) + ((2 * d + 3) * k + 1)) + 1 := by
      rw [Nat.mul_succ]; omega
    rw [hfuel_eq, bfRun_step _ _ _ _ _ hexec]
    have hstep1 := bfRun_one_decrement s
    let t1 := s.write (s.current - 1)
    have hstep2 := bfRun_moveRight_rep d t1
    let t2 := { t1 with pointer := t1.pointer + (d : Int) }
    have hstep3 := bfRun_one_increment t2
    let t3 := t2.write (t2.current + 1)
    have hstep4 := bfRun_moveLeft_rep d t3
    have hbody := bfRun_append_exact
      (bfRun_append_exact (bfRun_append_exact hstep1 hstep2) hstep3) hstep4
    rw [show 1 + d + 1 + d = 2 * d + 2 from by omega] at hbody
    let s1 : BFState := { s with tape := (fun i =>
      if i == s.pointer then s.tape s.pointer - 1
      else if i == s.pointer + (d : Int) then s.tape (s.pointer + (d : Int)) + 1
      else s.tape i) }
    have hbody_eq : bfRun body s (2 * d + 2) = some s1 := by
      rw [hbody]; congr 1
      apply bfState_ext
      · intro i
        simp only [s1, t3, t2, t1, BFState.write, BFState.current, beq_iff_eq]
        have hpd_ne : s.pointer + (d : Int) ≠ s.pointer := by omega
        split_ifs <;> first | rfl | omega
      · simp [s1, t3, t2, t1, BFState.write]
      · simp [s1, t3, t2, t1, BFState.write]
      · simp [s1, t3, t2, t1, BFState.write]
    have hs1_val : (s1.tape s1.pointer).toNat = k := by
      simp only [s1, beq_self_eq_true, ite_true, UInt8.toNat_sub]
      have h1 : (1 : UInt8).toNat = 1 := rfl
      have hlt := (s.tape s.pointer).toNat_lt
      rw [h1, hn]
      omega
    have hih := bfRun_transfer_right_aux d hd k s1 hs1_val
    rw [bfRun_append_exact hbody_eq hih]
    congr 1
    apply bfState_ext
    · intro i
      have hpd_ne : s.pointer + (d : Int) ≠ s.pointer := by omega
      simp only [s1, beq_iff_eq]
      by_cases h1 : i = s.pointer
      · simp [h1]
      · by_cases h2 : i = s.pointer + (d : Int)
        · simp only [h1, h2, hpd_ne, ite_false, ite_true]
          apply UInt8.toNat_inj.mp
          simp only [UInt8.toNat_add, UInt8.toNat_sub]
          have h1' : (1 : UInt8).toNat = 1 := rfl
          have hlt := (s.tape s.pointer).toNat_lt
          rw [h1', hn]
          omega
        · simp [h1, h2]
    · rfl
    · rfl
    · rfl

private theorem bfRun_transfer_right (d : Nat) (hd : 0 < d) (s : BFState) :
    bfRun [.loop ([.decrement] ++ List.replicate d .moveRight ++ [.increment] ++
        List.replicate d .moveLeft)] s ((2 * d + 3) * (s.tape s.pointer).toNat + 1) =
      some { s with tape := (fun i =>
        if i == s.pointer then 0
        else if i == s.pointer + (d : Int) then
          s.tape (s.pointer + (d : Int)) + s.tape s.pointer
        else s.tape i) } :=
  bfRun_transfer_right_aux d hd (s.tape s.pointer).toNat s rfl

private theorem bfRun_transfer_left_aux (d : Nat) (hd : 0 < d) :
    ∀ (n : Nat) (s : BFState),
    (s.tape s.pointer).toNat = n →
    bfRun [.loop ([.decrement] ++ List.replicate d .moveLeft ++ [.increment] ++
        List.replicate d .moveRight)] s ((2 * d + 3) * n + 1) =
      some { s with tape := (fun i =>
        if i == s.pointer then 0
        else if i == s.pointer - (d : Int) then
          s.tape (s.pointer - (d : Int)) + s.tape s.pointer
        else s.tape i) }
  | 0, s, hn => by
    have hzero : s.tape s.pointer = 0 := UInt8.toNat_inj.mp hn
    have hexec : bfExecOne [.loop ([.decrement] ++ List.replicate d .moveLeft ++ [.increment] ++
        List.replicate d .moveRight)] s = some ([], s) := by
      simp [bfExecOne, BFState.current, hzero]
    rw [show (2 * d + 3) * 0 + 1 = 0 + 1 from by omega,
      bfRun_step _ _ 0 _ _ hexec, bfRun_nil_all]
    congr 1
    apply bfState_ext
    · intro i
      simp only [beq_iff_eq]; split_ifs with h1 h2
      · rw [h1, hzero]
      · rw [h2, hzero]; simp
      · rfl
    · rfl
    · rfl
    · rfl
  | k + 1, s, hn => by
    set body : List BFInstruction := [.decrement] ++ List.replicate d .moveLeft ++ [.increment] ++
      List.replicate d .moveRight
    have hne : s.tape s.pointer ≠ 0 := by
      intro h; rw [h] at hn; simp at hn
    have hbeq : (s.tape s.pointer == 0) = false := by simp [hne]
    have hexec : bfExecOne [.loop body] s = some (body ++ [.loop body], s) := by
      simp [bfExecOne, BFState.current, hbeq]
    have hfuel_eq : (2 * d + 3) * (k + 1) + 1 = ((2 * d + 2) + ((2 * d + 3) * k + 1)) + 1 := by
      rw [Nat.mul_succ]; omega
    rw [hfuel_eq, bfRun_step _ _ _ _ _ hexec]
    have hstep1 := bfRun_one_decrement s
    let t1 := s.write (s.current - 1)
    have hstep2 := bfRun_moveLeft_rep d t1
    let t2 := { t1 with pointer := t1.pointer - (d : Int) }
    have hstep3 := bfRun_one_increment t2
    let t3 := t2.write (t2.current + 1)
    have hstep4 := bfRun_moveRight_rep d t3
    have hbody := bfRun_append_exact
      (bfRun_append_exact (bfRun_append_exact hstep1 hstep2) hstep3) hstep4
    rw [show 1 + d + 1 + d = 2 * d + 2 from by omega] at hbody
    let s1 : BFState := { s with tape := (fun i =>
      if i == s.pointer then s.tape s.pointer - 1
      else if i == s.pointer - (d : Int) then s.tape (s.pointer - (d : Int)) + 1
      else s.tape i) }
    have hbody_eq : bfRun body s (2 * d + 2) = some s1 := by
      rw [hbody]; congr 1
      apply bfState_ext
      · intro i
        simp only [s1, t3, t2, t1, BFState.write, BFState.current, beq_iff_eq]
        have hpd_ne : s.pointer - (d : Int) ≠ s.pointer := by omega
        split_ifs <;> first | rfl | omega
      · simp [s1, t3, t2, t1, BFState.write]
      · simp [s1, t3, t2, t1, BFState.write]
      · simp [s1, t3, t2, t1, BFState.write]
    have hs1_val : (s1.tape s1.pointer).toNat = k := by
      simp only [s1, beq_self_eq_true, ite_true, UInt8.toNat_sub]
      have h1 : (1 : UInt8).toNat = 1 := rfl
      have hlt := (s.tape s.pointer).toNat_lt
      rw [h1, hn]
      omega
    have hih := bfRun_transfer_left_aux d hd k s1 hs1_val
    rw [bfRun_append_exact hbody_eq hih]
    congr 1
    apply bfState_ext
    · intro i
      have hpd_ne : s.pointer - (d : Int) ≠ s.pointer := by omega
      simp only [s1, beq_iff_eq]
      by_cases h1 : i = s.pointer
      · simp [h1]
      · by_cases h2 : i = s.pointer - (d : Int)
        · simp only [h1, h2, hpd_ne, ite_false, ite_true]
          apply UInt8.toNat_inj.mp
          simp only [UInt8.toNat_add, UInt8.toNat_sub]
          have h1' : (1 : UInt8).toNat = 1 := rfl
          have hlt := (s.tape s.pointer).toNat_lt
          rw [h1', hn]
          omega
        · simp [h1, h2]
    · rfl
    · rfl
    · rfl

private theorem bfRun_transfer_left (d : Nat) (hd : 0 < d) (s : BFState) :
    bfRun [.loop ([.decrement] ++ List.replicate d .moveLeft ++ [.increment] ++
        List.replicate d .moveRight)] s ((2 * d + 3) * (s.tape s.pointer).toNat + 1) =
      some { s with tape := (fun i =>
        if i == s.pointer then 0
        else if i == s.pointer - (d : Int) then
          s.tape (s.pointer - (d : Int)) + s.tape s.pointer
        else s.tape i) } :=
  bfRun_transfer_left_aux d hd (s.tape s.pointer).toNat s rfl

private theorem uint8_and1_eq_mod2 (b : UInt8) :
    (b.toNat % 2).toUInt8 = b &&& 1 := by
  apply UInt8.toNat_inj.mp
  rw [toUInt8_toNat_eq, UInt8.toNat_and]
  have h1 : (1 : UInt8).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  omega

private theorem uint8_shr1_toNat (b : UInt8) :
    (b >>> 1).toNat = b.toNat / 2 := by
  simp only [UInt8.toNat_shiftRight]
  have h1 : (1 : UInt8).toNat % 8 = 1 := by decide +kernel
  rw [h1, Nat.shiftRight_eq_div_pow]

private theorem uint8_shr2_toNat (b : UInt8) :
    (b >>> 2).toNat = b.toNat / 4 := by
  simp only [UInt8.toNat_shiftRight]
  have h2 : (2 : UInt8).toNat % 8 = 2 := by decide +kernel
  rw [h2, Nat.shiftRight_eq_div_pow]

private theorem uint8_shr1_and1_eq_div2_mod2 (b : UInt8) :
    ((b.toNat / 2) % 2).toUInt8 = (b >>> 1) &&& 1 := by
  rw [← uint8_shr1_toNat b]
  exact uint8_and1_eq_mod2 (b >>> 1)

private theorem uint8_shr2_eq_div4 (b : UInt8) :
    (b.toNat / 4).toUInt8 = b >>> 2 := by
  apply UInt8.toNat_inj.mp
  have hlt := b.toNat_lt
  rw [uint8_shr2_toNat, toUInt8_toNat_eq]
  omega

private def bitmapP1 : List BFInstruction := [.input]
private def bitmapP2 : List BFInstruction := [.loop bitmapDm2Body]
private def bitmapP3 : List BFInstruction :=
  [.moveRight,
   .loop ([.decrement] ++ List.replicate 7 .moveRight ++ [.increment] ++
     List.replicate 7 .moveLeft)]
private def bitmapP4 : List BFInstruction :=
  [.moveRight,
   .loop ([.decrement] ++ List.replicate 2 .moveLeft ++ [.increment] ++
     List.replicate 2 .moveRight),
   .moveLeft, .moveLeft]
private def bitmapP6 : List BFInstruction :=
  List.replicate 9 .moveRight ++ [.loop [.decrement], .increment] ++
  List.replicate 8 .moveLeft ++
  [.loop (List.replicate 8 .moveRight ++ [.decrement] ++
          List.replicate 8 .moveLeft ++ [.loop [.decrement]])]
private def bitmapP7 : List BFInstruction :=
  [.moveRight,
   .loop ([.decrement] ++ List.replicate 3 .moveRight ++ [.increment] ++
     List.replicate 3 .moveLeft)]
private def bitmapP8 : List BFInstruction :=
  List.replicate 3 .moveRight ++
  [.loop ([.loop [.decrement]] ++ List.replicate 5 .moveRight ++
          [.loop [.decrement], .increment] ++ List.replicate 5 .moveLeft)]
private def bitmapP9 : List BFInstruction :=
  List.replicate 8 .moveRight ++ List.replicate 31 .increment

def bitmapPhases14Prog : List BFInstruction :=
  bitmapP1 ++ bitmapP2 ++ bitmapP3 ++ bitmapP4 ++ bitmapP2 ++
  bitmapP6 ++ bitmapP7 ++ bitmapP8 ++ bitmapP9

def bitmapScanBodyProg : List BFInstruction :=
  [.decrement, .moveLeft, .input,
   .loop [.loop [.decrement], .moveLeft, .moveLeft,
          .loop [.decrement], .increment, .moveRight, .moveRight],
   .moveRight]

def bitmapScanLoopProg : List BFInstruction :=
  [.loop bitmapScanBodyProg]

def bitmapPhase6Prog : List BFInstruction :=
  [.moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
   .loop [
     .loop [.decrement],
     .moveRight,
     .loop [
       .loop [.decrement],
       .moveRight,
       .loop [
         .loop [.decrement],
         .moveRight, .increment,
         .moveLeft
       ],
       .moveLeft
     ],
     .moveLeft
   ],
   .moveRight, .moveRight, .moveRight,
   .output]

theorem gapDetectorBitmapAST_eq_progs :
    gapDetectorBitmapAST = bitmapPhases14Prog ++ bitmapScanLoopProg ++ bitmapPhase6Prog := by
  decide +kernel

def bitmapPostPhases14State (byte0 : UInt8) (tail : List UInt8) : BFState :=
  { tape := fun j =>
      if j == 8 then byte0 &&& 1
      else if j == 9 then (if ((byte0 >>> 1) &&& 1) == 0 then 1 else 0)
      else if j == 10 then (if (byte0 >>> 2) == 0 then 0 else 1)
      else if j == 11 then (0 : UInt8)
      else if j == 12 then (0 : UInt8)
      else if j == 13 then (31 : UInt8)
      else 0,
    pointer := 13,
    inputBuf := tail,
    outputBuf := [] }

theorem bfRun_bitmapPhases14Prog (byte0 : UInt8) (tail : List UInt8)
    (fuel : Nat) (hfuel : 20808 ≤ fuel) :
    bfRun bitmapPhases14Prog (BFState.initial (byte0 :: tail)) fuel =
      some (bitmapPostPhases14State byte0 tail) := by
  set b := byte0.toNat with hb_def
  have hb_lt : b < 256 := byte0.toNat_lt
  have hb_eq : b.toUInt8 = byte0 := by rw [hb_def, Nat.toUInt8, UInt8.ofNat_toNat]
  let s1 : BFState := mkDm2St b.toUInt8 0 0 (fun _ => 0) tail []
  have h1 : bfRun bitmapP1 (BFState.initial (byte0 :: tail)) 1 = some s1 := by
    have hr := bfRun_one_input_cons (BFState.initial (byte0 :: tail)) byte0 tail rfl
    rw [bitmapP1, hr]; congr 1
    apply bfState_ext
    · intro i
      simp only [s1, mkDm2St, BFState.write, BFState.initial, beq_iff_eq]
      split_ifs <;> first | exact hb_eq.symm | rfl | omega
    · rfl
    · rfl
    · rfl
  let s2 : BFState := mkDm2St 0 (b % 2).toUInt8 (b / 2).toUInt8 (fun _ => 0) tail []
  have h2 : bfRun bitmapP2 s1 12751 = some s2 := by
    obtain ⟨frem, _, hdm⟩ := dm2_loop_tight b (by omega) 0 (fun _ => 0) tail [] [] 12751 (by omega)
    simp only [List.append_nil] at hdm
    rw [bitmapP2, hdm, bfRun_nil_all]
    congr 1
    apply bfState_ext
    · intro i; simp only [s2, mkDm2St]; split_ifs <;> simp
    · rfl
    · rfl
    · rfl
  let s3 : BFState :=
    { tape := fun j =>
        if j == 2 then (b / 2).toUInt8
        else if j == 8 then (b % 2).toUInt8
        else 0,
      pointer := 1, inputBuf := tail, outputBuf := [] }
  have h3 : bfRun bitmapP3 s2 19 = some s3 := by
    have h3a := bfRun_one_moveRight s2
    let s2a : BFState := { s2 with pointer := s2.pointer + 1 }
    have h3b := bfRun_transfer_right 7 (by omega) s2a
    have h3b_val : (s2a.tape s2a.pointer).toNat ≤ 1 := by
      have ht : s2a.tape s2a.pointer = (b % 2).toUInt8 := by simp [s2a, s2, mkDm2St]
      rw [ht, toUInt8_toNat_eq]; omega
    have h3b' := bfRun_fuel_ge (f := 17 * (s2a.tape s2a.pointer).toNat + 1)
      (fuel := 18) (by omega) h3b
    have hcomb := bfRun_append_exact h3a h3b'
    rw [show bitmapP3 = [.moveRight] ++ [.loop ([.decrement] ++ List.replicate 7 .moveRight ++
        [.increment] ++ List.replicate 7 .moveLeft)] from rfl,
      show (19 : Nat) = 1 + 18 from rfl, hcomb]
    congr 1
    apply bfState_ext
    · intro i
      simp only [s3, s2a, s2, mkDm2St, beq_iff_eq]
      split_ifs <;> first | rfl | omega | simp
    · simp [s3, s2a, s2, mkDm2St]
    · rfl
    · rfl
  let s4 : BFState :=
    mkDm2St (b / 2).toUInt8 0 0 (fun j => if j == 8 then (b % 2).toUInt8 else 0) tail []
  have h4 : bfRun bitmapP4 s3 893 = some s4 := by
    have h4a := bfRun_one_moveRight s3
    let s3a : BFState := { s3 with pointer := s3.pointer + 1 }
    have h4b := bfRun_transfer_left 2 (by omega) s3a
    have h4b_val : (s3a.tape s3a.pointer).toNat ≤ 127 := by
      have ht : s3a.tape s3a.pointer = (b / 2).toUInt8 := by simp [s3a, s3]
      rw [ht, toUInt8_toNat_eq]; omega
    have h4b' := bfRun_fuel_ge (f := 7 * (s3a.tape s3a.pointer).toNat + 1)
      (fuel := 890) (by omega) h4b
    let s3b : BFState := { s3a with tape := (fun i =>
      if i == s3a.pointer then 0
      else if i == s3a.pointer - (2 : Int) then
        s3a.tape (s3a.pointer - (2 : Int)) + s3a.tape s3a.pointer
      else s3a.tape i) }
    have h4c := bfRun_moveLeft_rep 2 s3b
    have hcomb := bfRun_append_exact (bfRun_append_exact h4a h4b') h4c
    rw [show bitmapP4 = ([.moveRight] ++ [.loop ([.decrement] ++ List.replicate 2 .moveLeft ++
        [.increment] ++ List.replicate 2 .moveRight)]) ++ List.replicate 2 .moveLeft from rfl,
      show (893 : Nat) = 1 + 890 + 2 from rfl, hcomb]
    congr 1
    apply bfState_ext
    · intro i
      simp only [s4, s3b, s3a, s3, mkDm2St, beq_iff_eq]
      split_ifs <;> first | rfl | omega | simp
    · simp [s4, s3b, s3a, s3, mkDm2St]
    · rfl
    · rfl
  let s5 : BFState :=
    mkDm2St 0 ((b / 2) % 2).toUInt8 (b / 4).toUInt8
      (fun j => if j == 8 then (b % 2).toUInt8 else 0) tail []
  have h5 : bfRun bitmapP2 s4 6351 = some s5 := by
    obtain ⟨frem, _, hdm⟩ := dm2_loop_tight (b / 2) (by omega) 0
      (fun j => if j == 8 then (b % 2).toUInt8 else 0) tail [] [] 6351 (by omega)
    simp only [List.append_nil] at hdm
    rw [bitmapP2, hdm, bfRun_nil_all]
    congr 1
    apply bfState_ext
    · intro i
      simp only [s5, mkDm2St, show (b / 2) / 2 = b / 4 from by omega]
      split_ifs <;> simp
    · rfl
    · rfl
    · rfl
  let flagB : UInt8 := if ((b / 2) % 2) == 0 then 1 else 0
  let s6 : BFState :=
    { tape := fun j =>
        if j == 2 then (b / 4).toUInt8
        else if j == 8 then (b % 2).toUInt8
        else if j == 9 then flagB
        else 0,
      pointer := 1, inputBuf := tail, outputBuf := [] }
  have h6 : bfRun bitmapP6 s5 41 = some s6 := by
    have h6_1 := bfRun_moveRight_rep 9 s5
    let s5a : BFState := { s5 with pointer := s5.pointer + 9 }
    have h6_2 := bfRun_clear_loop s5a
    have h6_2_val : (s5a.tape s5a.pointer).toNat = 0 := by
      simp [s5a, s5, mkDm2St]
    rw [h6_2_val] at h6_2
    let s5b : BFState := { s5a with tape := (fun i => if i == s5a.pointer then 0 else s5a.tape i) }
    have h6_3 := bfRun_one_increment s5b
    let s5c : BFState := s5b.write (s5b.current + 1)
    have h6_4 := bfRun_moveLeft_rep 8 s5c
    let s5d : BFState := { s5c with pointer := s5c.pointer - 8 }
    have h6_pre := bfRun_append_exact (bfRun_append_exact (bfRun_append_exact h6_1 h6_2) h6_3) h6_4
    set negBody : List BFInstruction := List.replicate 8 .moveRight ++ [.decrement] ++
      List.replicate 8 .moveLeft ++ [.loop [.decrement]]
    have h6_loop : bfRun [.loop negBody] s5d 22 = some s6 := by
      have hbit1 : (b / 2) % 2 = 0 ∨ (b / 2) % 2 = 1 := by omega
      rcases hbit1 with h0 | h1b
      · have hcur : s5d.tape s5d.pointer = 0 := by
          simp [s5d, s5c, s5b, s5a, s5, mkDm2St, BFState.write, h0]
        have hexec : bfExecOne [.loop negBody] s5d = some ([], s5d) := by
          simp [bfExecOne, BFState.current, hcur]
        have hstep : bfRun [.loop negBody] s5d 1 = some s5d := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexec, bfRun_nil_all]
        rw [bfRun_fuel_ge (f := 1) (fuel := 22) (by omega) hstep]
        congr 1
        apply bfState_ext
        · intro i
          simp only [s5d, s5c, s5b, s5a, s5, s6, flagB, mkDm2St, BFState.write, BFState.current,
            h0, beq_iff_eq]
          split_ifs <;> first | rfl | omega | (decide +kernel)
        · simp [s5d, s5c, s5b, s5a, s5, s6, mkDm2St, BFState.write]
        · rfl
        · rfl
      · have hcur : s5d.tape s5d.pointer = 1 := by
          simp [s5d, s5c, s5b, s5a, s5, mkDm2St, BFState.write, h1b]
        have hbeq : (s5d.tape s5d.pointer == 0) = false := by rw [hcur]; decide +kernel
        have hexec : bfExecOne [.loop negBody] s5d = some (negBody ++ [.loop negBody], s5d) := by
          simp [bfExecOne, BFState.current, hbeq]
        rw [show (22 : Nat) = 21 + 1 from rfl, bfRun_step _ _ 21 _ _ hexec]
        have ha := bfRun_moveRight_rep 8 s5d
        let t1 : BFState := { s5d with pointer := s5d.pointer + 8 }
        have hb := bfRun_one_decrement t1
        let t2 : BFState := t1.write (t1.current - 1)
        have hc := bfRun_moveLeft_rep 8 t2
        let t3 : BFState := { t2 with pointer := t2.pointer - 8 }
        have hd := bfRun_clear_loop t3
        have ht3_val : (t3.tape t3.pointer).toNat = 1 := by
          simp [t3, t2, t1, s5d, s5c, s5b, s5a, s5, mkDm2St, BFState.write, h1b]
        rw [ht3_val] at hd
        let t4 : BFState := { t3 with tape := (fun i => if i == t3.pointer then 0 else t3.tape i) }
        have hbody := bfRun_append_exact (bfRun_append_exact (bfRun_append_exact ha hb) hc) hd
        have ht4_cur : t4.tape t4.pointer = 0 := by simp [t4]
        have hexit : bfExecOne [.loop negBody] t4 = some ([], t4) := by
          simp [bfExecOne, BFState.current, ht4_cur]
        have he : bfRun [.loop negBody] t4 1 = some t4 := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit, bfRun_nil_all]
        have hall := bfRun_append_exact hbody he
        rw [show 8 + 1 + 8 + (2 * 1 + 1) + 1 = 21 from rfl] at hall
        rw [hall]; congr 1
        apply bfState_ext
        · intro i
          have hflag0 : flagB = 0 := by simp [flagB, h1b]
          simp only [t4, t3, t2, t1, s5d, s5c, s5b, s5a, s5, s6, hflag0, mkDm2St,
            BFState.write, BFState.current, h1b, beq_iff_eq]
          split_ifs <;> first | rfl | omega | (decide +kernel)
        · simp [t4, t3, t2, t1, s5d, s5c, s5b, s5a, s5, s6, mkDm2St, BFState.write]
        · rfl
        · rfl
    have h6_all := bfRun_append_exact h6_pre h6_loop
    rw [show bitmapP6 = ((List.replicate 9 .moveRight ++ [.loop [.decrement]]) ++ [.increment] ++
        List.replicate 8 .moveLeft) ++ [.loop negBody] from by simp [bitmapP6, negBody],
      show (41 : Nat) = 9 + (2 * 0 + 1) + 1 + 8 + 22 from rfl]
    exact h6_all
  let s7 : BFState :=
    { tape := fun j =>
        if j == 5 then (b / 4).toUInt8
        else if j == 8 then (b % 2).toUInt8
        else if j == 9 then flagB
        else 0,
      pointer := 2, inputBuf := tail, outputBuf := [] }
  have h7 : bfRun bitmapP7 s6 569 = some s7 := by
    have h7a := bfRun_one_moveRight s6
    let s6a : BFState := { s6 with pointer := s6.pointer + 1 }
    have h7b := bfRun_transfer_right 3 (by omega) s6a
    have h7b_val : (s6a.tape s6a.pointer).toNat ≤ 63 := by
      have ht : s6a.tape s6a.pointer = (b / 4).toUInt8 := by simp [s6a, s6]
      rw [ht, toUInt8_toNat_eq]; omega
    have h7b' := bfRun_fuel_ge (f := 9 * (s6a.tape s6a.pointer).toNat + 1)
      (fuel := 568) (by omega) h7b
    have hcomb := bfRun_append_exact h7a h7b'
    rw [show bitmapP7 = [.moveRight] ++ [.loop ([.decrement] ++ List.replicate 3 .moveRight ++
        [.increment] ++ List.replicate 3 .moveLeft)] from rfl,
      show (569 : Nat) = 1 + 568 from rfl, hcomb]
    congr 1
    apply bfState_ext
    · intro i
      simp only [s7, s6a, s6, beq_iff_eq]
      split_ifs <;> first | rfl | omega | simp
    · simp [s7, s6a, s6]
    · rfl
    · rfl
  let flagC0 : UInt8 := if (b / 4).toUInt8 == 0 then 0 else 1
  let s8 : BFState :=
    { tape := fun j =>
        if j == 8 then (b % 2).toUInt8
        else if j == 9 then flagB
        else if j == 10 then flagC0
        else 0,
      pointer := 5, inputBuf := tail, outputBuf := [] }
  have h8 : bfRun bitmapP8 s7 144 = some s8 := by
    have h8a := bfRun_moveRight_rep 3 s7
    let s7a : BFState := { s7 with pointer := s7.pointer + 3 }
    set nzBody : List BFInstruction := [.loop [.decrement]] ++ List.replicate 5 .moveRight ++
      [.loop [.decrement], .increment] ++ List.replicate 5 .moveLeft
    have h8b : bfRun [.loop nzBody] s7a 141 = some s8 := by
      by_cases hq : (b / 4).toUInt8 = 0
      · have hcur : s7a.tape s7a.pointer = 0 := by simp [s7a, s7, hq]
        have hexec : bfExecOne [.loop nzBody] s7a = some ([], s7a) := by
          simp [bfExecOne, BFState.current, hcur]
        have hstep : bfRun [.loop nzBody] s7a 1 = some s7a := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexec, bfRun_nil_all]
        rw [bfRun_fuel_ge (f := 1) (fuel := 141) (by omega) hstep]
        congr 1
        apply bfState_ext
        · intro i
          simp only [s7a, s7, s8, flagC0, hq, beq_iff_eq]
          split_ifs <;> first | rfl | omega
        · simp [s7a, s7, s8]
        · rfl
        · rfl
      · have hcur : s7a.tape s7a.pointer = (b / 4).toUInt8 := by simp [s7a, s7]
        have hbeq : (s7a.tape s7a.pointer == 0) = false := by rw [hcur]; simp [hq]
        have hexec : bfExecOne [.loop nzBody] s7a = some (nzBody ++ [.loop nzBody], s7a) := by
          simp [bfExecOne, BFState.current, hbeq]
        have ha := bfRun_clear_loop s7a
        have hval_le : (s7a.tape s7a.pointer).toNat ≤ 63 := by
          rw [hcur, toUInt8_toNat_eq]; omega
        let t1 : BFState :=
          { s7a with tape := (fun i => if i == s7a.pointer then 0 else s7a.tape i) }
        have hb := bfRun_moveRight_rep 5 t1
        let t2 : BFState := { t1 with pointer := t1.pointer + 5 }
        have hc := bfRun_clear_loop t2
        have ht2_val : (t2.tape t2.pointer).toNat = 0 := by simp [t2, t1, s7a, s7]
        rw [ht2_val] at hc
        let t3 : BFState :=
          { t2 with tape := (fun i => if i == t2.pointer then 0 else t2.tape i) }
        have hd := bfRun_one_increment t3
        let t4 : BFState := t3.write (t3.current + 1)
        have he := bfRun_moveLeft_rep 5 t4
        let t5 : BFState := { t4 with pointer := t4.pointer - 5 }
        have hbody := bfRun_append_exact
          (bfRun_append_exact (bfRun_append_exact (bfRun_append_exact ha hb) hc) hd) he
        have ht5_cur : t5.tape t5.pointer = 0 := by
          simp [t5, t4, t3, t2, t1, s7a, s7, BFState.write]
        have hexit : bfExecOne [.loop nzBody] t5 = some ([], t5) := by
          simp [bfExecOne, BFState.current, ht5_cur]
        have hf : bfRun [.loop nzBody] t5 1 = some t5 := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit, bfRun_nil_all]
        have hloop := bfRun_append_exact hbody hf
        have hnz : nzBody = ((([.loop [.decrement]] ++ List.replicate 5 .moveRight) ++
            [.loop [.decrement]]) ++ [.increment]) ++ List.replicate 5 .moveLeft := by
          simp [nzBody]
        rw [← hnz] at hloop
        have htot : bfRun [.loop nzBody] s7a
            ((2 * (s7a.tape s7a.pointer).toNat + 1 + 5 + (2 * 0 + 1) + 1 + 5 + 1) + 1) =
            some t5 := by
          rw [bfRun_step _ _ _ _ _ hexec]
          exact hloop
        rw [bfRun_fuel_ge
          (f := (2 * (s7a.tape s7a.pointer).toNat + 1 + 5 + (2 * 0 + 1) + 1 + 5 + 1) + 1)
          (fuel := 141) (by omega) htot]
        congr 1
        apply bfState_ext
        · intro i
          simp only [t5, t4, t3, t2, t1, s7a, s7, s8, flagC0, BFState.write, BFState.current,
            beq_iff_eq]
          split_ifs <;> first | rfl | omega | simp [hq]
        · simp [t5, t4, t3, t2, t1, s7a, s7, s8, BFState.write]
        · rfl
        · rfl
    have h8_all := bfRun_append_exact h8a h8b
    rw [show bitmapP8 = List.replicate 3 .moveRight ++ [.loop nzBody] from rfl,
      show (144 : Nat) = 3 + 141 from rfl]
    exact h8_all
  have h9 : bfRun bitmapP9 s8 39 = some (bitmapPostPhases14State byte0 tail) := by
    have h9a := bfRun_moveRight_rep 8 s8
    have h9b := bfRun_increment_rep 31 { s8 with pointer := s8.pointer + 8 }
    have hcomb := bfRun_append_exact h9a h9b
    rw [show bitmapP9 = List.replicate 8 .moveRight ++ List.replicate 31 .increment from rfl,
      show (39 : Nat) = 8 + 31 from rfl, hcomb]
    congr 1
    have hA : (b % 2).toUInt8 = byte0 &&& 1 := uint8_and1_eq_mod2 byte0
    have hB : flagB = if ((byte0 >>> 1) &&& 1) == 0 then 1 else 0 := by
      simp only [flagB]
      rw [← uint8_shr1_and1_eq_div2_mod2 byte0, ← hb_def]
      have hmod : (b / 2) % 2 = 0 ∨ (b / 2) % 2 = 1 := by omega
      rcases hmod with h0 | h1b
      · simp [h0]
      · simp [h1b]
    have hC : flagC0 = if (byte0 >>> 2) == 0 then 0 else 1 := by
      simp only [flagC0, hb_def, uint8_shr2_eq_div4 byte0]
    have h31 : (0 : UInt8) + (31 : Nat).toUInt8 = (31 : UInt8) := by decide +kernel
    apply bfState_ext
    · intro i
      simp only [s8, bitmapPostPhases14State, beq_iff_eq]
      by_cases hi8 : i = 8
      · simp [hi8, hA]
      · by_cases hi9 : i = 9
        · simp [hi9, hB]
        · by_cases hi10 : i = 10
          · simp [hi10, hC]
          · by_cases hi13 : i = 13
            · simp [hi13, h31]
            · simp [hi8, hi9, hi10, hi13]
    · simp [s8, bitmapPostPhases14State]
    · rfl
    · rfl
  have hall := bfRun_append_exact
    (bfRun_append_exact
      (bfRun_append_exact
        (bfRun_append_exact
          (bfRun_append_exact
            (bfRun_append_exact
              (bfRun_append_exact (bfRun_append_exact h1 h2) h3) h4) h5) h6) h7) h8) h9
  exact bfRun_fuel_ge (f := 1 + 12751 + 19 + 893 + 6351 + 41 + 569 + 144 + 39) (fuel := fuel)
    (by omega) hall

theorem bfRun_bitmapScanBodyProg (s : BFState) (v : UInt8) (moreInput : List UInt8)
    (hptr : s.pointer = 13) (hinp : s.inputBuf = v :: moreInput)
    (fuel : Nat)
    (hfuel : (if v == 0 then 5 else 13 + 2 * v.toNat + 2 * (s.tape 10).toNat) ≤ fuel) :
    bfRun bitmapScanBodyProg s fuel =
      some { tape := fun j =>
               if j == 10 then (if v == 0 then s.tape 10 else 1)
               else if j == 12 then 0
               else if j == 13 then s.tape 13 - 1
               else s.tape j,
             pointer := 13,
             inputBuf := moreInput,
             outputBuf := s.outputBuf } := by
  have h1 := bfRun_one_decrement s
  let s1 := s.write (s.current - 1)
  have h2 := bfRun_one_moveLeft s1
  let s2 := { s1 with pointer := s1.pointer - 1 }
  have h3 := bfRun_one_input_cons s2 v moreInput (by simp [s2, s1, BFState.write, hinp])
  let s3 := { (s2.write v) with inputBuf := moreInput }
  have hpre := bfRun_append_exact (bfRun_append_exact h1 h2) h3
  set innerBody : List BFInstruction :=
    [.loop [.decrement], .moveLeft, .moveLeft,
     .loop [.decrement], .increment, .moveRight, .moveRight]
  have hs3_ptr : s3.pointer = 12 := by simp [s3, s2, s1, BFState.write, hptr]
  have hs3_t12 : s3.tape 12 = v := by simp [s3, s2, s1, BFState.write, hptr]
  have hs3_t10 : s3.tape 10 = s.tape 10 := by simp [s3, s2, s1, BFState.write, hptr]
  have hprog : bitmapScanBodyProg =
      (([.decrement] ++ [.moveLeft]) ++ [.input]) ++ ([.loop innerBody] ++ [.moveRight]) := rfl
  rw [hprog]
  by_cases hv : v = 0
  · subst hv
    simp only [beq_self_eq_true, ite_true] at hfuel ⊢
    have hexec : bfExecOne [.loop innerBody] s3 = some ([], s3) := by
      simp [bfExecOne, BFState.current, hs3_ptr, hs3_t12]
    have h4 : bfRun [.loop innerBody] s3 1 = some s3 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexec, bfRun_nil_all]
    have h5 := bfRun_one_moveRight s3
    have hall := bfRun_append_exact hpre (bfRun_append_exact h4 h5)
    rw [bfRun_fuel_ge (f := 1 + 1 + 1 + (1 + 1)) (fuel := fuel) (by omega) hall]
    congr 1
    apply bfState_ext
    · intro i
      simp only [s3, s2, s1, BFState.write, BFState.current, hptr, beq_iff_eq]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    · simp [hs3_ptr]
    · rfl
    · rfl
  · have hbeq : (v == 0) = false := by simp [hv]
    simp only [hbeq, Bool.false_eq_true, ite_false] at hfuel ⊢
    have hexec : bfExecOne [.loop innerBody] s3 = some (innerBody ++ [.loop innerBody], s3) := by
      simp [bfExecOne, BFState.current, hs3_ptr, hs3_t12, hbeq]
    have ha := bfRun_clear_loop s3
    let t1 := { s3 with tape := (fun i => if i == s3.pointer then 0 else s3.tape i) }
    have hb := bfRun_moveLeft_rep 2 t1
    let t2 := { t1 with pointer := t1.pointer - 2 }
    have hc := bfRun_clear_loop t2
    let t3 := { t2 with tape := (fun i => if i == t2.pointer then 0 else t2.tape i) }
    have hd := bfRun_one_increment t3
    let t4 := t3.write (t3.current + 1)
    have he := bfRun_moveRight_rep 2 t4
    let t5 := { t4 with pointer := t4.pointer + 2 }
    have hbody := bfRun_append_exact
      (bfRun_append_exact (bfRun_append_exact (bfRun_append_exact ha hb) hc) hd) he
    have ht5_ptr : t5.pointer = 12 := by simp [t5, t4, t3, t2, t1, BFState.write, hs3_ptr]
    have ht5_t12 : t5.tape 12 = 0 := by simp [t5, t4, t3, t2, t1, BFState.write, hs3_ptr]
    have hexit : bfExecOne [.loop innerBody] t5 = some ([], t5) := by
      simp [bfExecOne, BFState.current, ht5_ptr, ht5_t12]
    have hf : bfRun [.loop innerBody] t5 1 = some t5 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit, bfRun_nil_all]
    have hloop := bfRun_append_exact hbody hf
    have hinner : innerBody = ((([.loop [.decrement]] ++ List.replicate 2 .moveLeft) ++
        [.loop [.decrement]]) ++ [.increment]) ++ List.replicate 2 .moveRight := rfl
    rw [← hinner] at hloop
    have h4 : bfRun [.loop innerBody] s3
        ((2 * (s3.tape s3.pointer).toNat + 1 + 2 +
          (2 * (t2.tape t2.pointer).toNat + 1) + 1 + 2 + 1) + 1) = some t5 := by
      rw [bfRun_step _ _ _ _ _ hexec]; exact hloop
    have h5 := bfRun_one_moveRight t5
    have hall := bfRun_append_exact hpre (bfRun_append_exact h4 h5)
    have ht2_val : t2.tape t2.pointer = s.tape 10 := by
      simp [t2, t1, hs3_ptr, hs3_t10]
    have hs3_val : s3.tape s3.pointer = v := by rw [hs3_ptr, hs3_t12]
    rw [bfRun_fuel_ge
      (f := 1 + 1 + 1 + (((2 * (s3.tape s3.pointer).toNat + 1 + 2 +
        (2 * (t2.tape t2.pointer).toNat + 1) + 1 + 2 + 1) + 1) + 1))
      (fuel := fuel) (by rw [hs3_val, ht2_val]; omega) hall]
    congr 1
    apply bfState_ext
    · intro i
      simp only [t5, t4, t3, t2, t1, s3, s2, s1, BFState.write, BFState.current, hptr, beq_iff_eq]
      split_ifs <;> first | rfl | omega
    · simp [ht5_ptr]
    · simp [t5, t4, t3, t2, t1, s3, BFState.write]
    · simp [t5, t4, t3, t2, t1, s3, s2, s1, BFState.write]

theorem bfRun_bitmapScanLoopProg (n M : Nat) (hn : n ≤ 31)
    (tail : List UInt8) (htlen : tail.length = n) (hbound : ∀ v ∈ tail, v.toNat ≤ M)
    (s : BFState) (hptr : s.pointer = 13)
    (h10 : s.tape 10 = 0 ∨ s.tape 10 = 1) (h12 : s.tape 12 = 0)
    (h13 : s.tape 13 = n.toUInt8) (hinp : s.inputBuf = tail)
    (fuel : Nat) (hfuel : n * (16 + 2 * M) + 1 ≤ fuel) :
    bfRun bitmapScanLoopProg s fuel =
      some { tape := fun j =>
               if j == 10 then tail.foldl (fun acc v => if v == 0 then acc else 1) (s.tape 10)
               else if j == 12 then 0
               else if j == 13 then 0
               else s.tape j,
             pointer := 13,
             inputBuf := [],
             outputBuf := s.outputBuf } := by
  induction n generalizing tail s fuel with
  | zero =>
    cases tail with
    | cons _ _ => simp at htlen
    | nil =>
      have hcur : s.tape s.pointer = 0 := by rw [hptr, h13]; decide +kernel
      have hexec : bfExecOne bitmapScanLoopProg s = some ([], s) := by
        simp [bitmapScanLoopProg, bfExecOne, BFState.current, hcur]
      have h1 : bfRun bitmapScanLoopProg s 1 = some s := by
        rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexec, bfRun_nil_all]
      rw [bfRun_fuel_ge (f := 1) (fuel := fuel) (by omega) h1]
      congr 1
      apply bfState_ext
      · intro i
        simp only [List.foldl, beq_iff_eq]
        split_ifs with ha hb hc
        · rw [ha]
        · rw [hb, h12]
        · rw [hc, h13]; decide +kernel
        · rfl
      · exact hptr
      · exact hinp
      · rfl
  | succ m ih =>
    cases tail with
    | nil => simp at htlen
    | cons v rest =>
      have hrest_len : rest.length = m := by simp at htlen; exact htlen
      have hv_le : v.toNat ≤ M := hbound v (List.mem_cons_self ..)
      have hrest_bound : ∀ w ∈ rest, w.toNat ≤ M :=
        fun w hw => hbound w (List.mem_cons_of_mem v hw)
      have hctr_ne : s.tape s.pointer ≠ 0 := by
        rw [hptr, h13]
        intro h
        have := UInt8.toNat_inj.mpr h
        rw [toUInt8_toNat_eq] at this
        have h0 : (0 : UInt8).toNat = 0 := rfl
        omega
      have hbeq : (s.tape s.pointer == 0) = false := by simp [hctr_ne]
      have hexec : bfExecOne bitmapScanLoopProg s =
          some (bitmapScanBodyProg ++ bitmapScanLoopProg, s) := by
        simp [bitmapScanLoopProg, bfExecOne, BFState.current, hbeq]
      have h10_le : (s.tape 10).toNat ≤ 1 := by rcases h10 with h | h <;> simp [h]
      have hbody_fuel : (if v == 0 then 5 else 13 + 2 * v.toNat + 2 * (s.tape 10).toNat) ≤
          15 + 2 * M := by split_ifs <;> omega
      have hbody := bfRun_bitmapScanBodyProg s v rest hptr hinp (15 + 2 * M) hbody_fuel
      let s1 : BFState :=
        { tape := fun j =>
            if j == 10 then (if v == 0 then s.tape 10 else 1)
            else if j == 12 then 0
            else if j == 13 then s.tape 13 - 1
            else s.tape j,
          pointer := 13, inputBuf := rest, outputBuf := s.outputBuf }
      have hs1_10 : s1.tape 10 = 0 ∨ s1.tape 10 = 1 := by
        simp only [s1, beq_self_eq_true, ite_true]
        split_ifs
        · exact h10
        · exact Or.inr rfl
      have hs1_13 : s1.tape 13 = m.toUInt8 := by
        have h13_eq : s1.tape 13 = s.tape 13 - 1 := by simp [s1]
        rw [h13_eq, h13]
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_sub, toUInt8_toNat_eq, toUInt8_toNat_eq]
        have h1' : (1 : UInt8).toNat = 1 := rfl
        omega
      have hih := ih (by omega) rest hrest_len hrest_bound s1 rfl hs1_10 rfl hs1_13 rfl
        (m * (16 + 2 * M) + 1) le_rfl
      have hcomb := bfRun_append_exact hbody hih
      have htot : bfRun bitmapScanLoopProg s (((15 + 2 * M) + (m * (16 + 2 * M) + 1)) + 1) =
          some { tape := fun j =>
                   if j == 10 then rest.foldl (fun acc w => if w == 0 then acc else 1) (s1.tape 10)
                   else if j == 12 then 0
                   else if j == 13 then 0
                   else s1.tape j,
                 pointer := 13, inputBuf := [], outputBuf := s1.outputBuf } := by
        rw [bfRun_step _ _ _ _ _ hexec]
        exact hcomb
      have hfuel_step : ((15 + 2 * M) + (m * (16 + 2 * M) + 1)) + 1 ≤ fuel := by
        rw [Nat.succ_mul] at hfuel; omega
      rw [bfRun_fuel_ge
        (f := ((15 + 2 * M) + (m * (16 + 2 * M) + 1)) + 1) (fuel := fuel) hfuel_step htot]
      congr 1
      apply bfState_ext
      · intro i
        simp only [s1, List.foldl, beq_iff_eq]
        split_ifs <;> first | rfl | omega
      · rfl
      · rfl
      · rfl

theorem bfRun_bitmapPhase6Prog (s : BFState) (hptr : s.pointer = 13)
    (hc8 : s.tape 8 = 0 ∨ s.tape 8 = 1) (hc9 : s.tape 9 = 0 ∨ s.tape 9 = 1)
    (hc10 : s.tape 10 = 0 ∨ s.tape 10 = 1) (h11 : s.tape 11 = 0)
    (hout : s.outputBuf = []) (fuel : Nat) (hfuel : 31 ≤ fuel) :
    ∃ r, bfRun bitmapPhase6Prog s fuel = some r ∧
      r.outputBuf = [if s.tape 8 != 0 && s.tape 9 != 0 && s.tape 10 != 0 then 1 else 0] := by
  set L10 : List BFInstruction := [.loop [.decrement], .moveRight, .increment, .moveLeft]
  set L9 : List BFInstruction := [.loop [.decrement], .moveRight, .loop L10, .moveLeft]
  set L8 : List BFInstruction := [.loop [.decrement], .moveRight, .loop L9, .moveLeft]
  have hprog : bitmapPhase6Prog =
      (List.replicate 5 .moveLeft ++ [.loop L8]) ++ (List.replicate 3 .moveRight ++ [.output]) := rfl
  have h1 := bfRun_moveLeft_rep 5 s
  let s1 := { s with pointer := s.pointer - 5 }
  have hs1_ptr : s1.pointer = 8 := by simp [s1, hptr]
  rcases hc8 with h8 | h8
  · have hs1_t8 : s1.tape s1.pointer = 0 := by simp [s1, hptr, h8]
    have hexec : bfExecOne [.loop L8] s1 = some ([], s1) := by
      simp [bfExecOne, BFState.current, hs1_t8]
    have h2 : bfRun [.loop L8] s1 1 = some s1 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexec, bfRun_nil_all]
    have h3 := bfRun_moveRight_rep 3 s1
    have h4 := bfRun_one_output { s1 with pointer := s1.pointer + 3 }
    have hall := bfRun_append_exact (bfRun_append_exact h1 h2) (bfRun_append_exact h3 h4)
    rw [← hprog] at hall
    refine ⟨_, bfRun_fuel_ge (f := 5 + 1 + (3 + 1)) (fuel := fuel) (by omega) hall, ?_⟩
    simp [BFState.current, s1, hptr, h11, hout, h8]
  · have hbeq8 : (s1.tape s1.pointer == 0) = false := by
      rw [hs1_ptr]; change (s.tape 8 == 0) = false; rw [h8]; rfl
    have hexec8 : bfExecOne [.loop L8] s1 = some (L8 ++ [.loop L8], s1) := by
      simp [bfExecOne, BFState.current, hbeq8]
    have ha8 := bfRun_clear_loop s1
    have ha8_val : (s1.tape s1.pointer).toNat = 1 := by
      rw [hs1_ptr]; change (s.tape 8).toNat = 1; rw [h8]; rfl
    rw [ha8_val] at ha8
    let u1 := { s1 with tape := (fun i => if i == s1.pointer then 0 else s1.tape i) }
    have hb8 := bfRun_one_moveRight u1
    let u2 := { u1 with pointer := u1.pointer + 1 }
    have hu2_ptr : u2.pointer = 9 := by simp [u2, u1, hs1_ptr]
    rcases hc9 with h9 | h9
    · have hu2_t9 : u2.tape u2.pointer = 0 := by
        simp [u2, u1, s1, hptr, h9]
      have hexec9 : bfExecOne [.loop L9] u2 = some ([], u2) := by
        simp [bfExecOne, BFState.current, hu2_t9]
      have hc8_step : bfRun [.loop L9] u2 1 = some u2 := by
        rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexec9, bfRun_nil_all]
      have hd8 := bfRun_one_moveLeft u2
      let u3 := { u2 with pointer := u2.pointer - 1 }
      have hu3_t8 : u3.tape u3.pointer = 0 := by simp [u3, u2, u1, hs1_ptr]
      have hexit8 : bfExecOne [.loop L8] u3 = some ([], u3) := by
        simp [bfExecOne, BFState.current, hu3_t8]
      have he8 : bfRun [.loop L8] u3 1 = some u3 := by
        rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit8, bfRun_nil_all]
      have hL8_body := bfRun_append_exact
        (bfRun_append_exact (bfRun_append_exact ha8 hb8) hc8_step) hd8
      have hL8_comb := bfRun_append_exact hL8_body he8
      have hL8 : bfRun [.loop L8] s1 8 = some u3 := by
        rw [show (8 : Nat) = 7 + 1 from rfl, bfRun_step _ _ 7 _ _ hexec8]
        exact hL8_comb
      have h3 := bfRun_moveRight_rep 3 u3
      have h4 := bfRun_one_output { u3 with pointer := u3.pointer + 3 }
      have hall := bfRun_append_exact (bfRun_append_exact h1 hL8) (bfRun_append_exact h3 h4)
      rw [← hprog] at hall
      refine ⟨_, bfRun_fuel_ge (f := 5 + 8 + (3 + 1)) (fuel := fuel) (by omega) hall, ?_⟩
      simp [BFState.current, u3, u2, u1, s1, hptr, h11, hout, h8, h9]
    · have hu2_t9 : u2.tape u2.pointer = 1 := by
        simp [u2, u1, s1, hptr, h9]
      have hbeq9 : (u2.tape u2.pointer == 0) = false := by rw [hu2_t9]; rfl
      have hexec9 : bfExecOne [.loop L9] u2 = some (L9 ++ [.loop L9], u2) := by
        simp [bfExecOne, BFState.current, hbeq9]
      have ha9 := bfRun_clear_loop u2
      have ha9_val : (u2.tape u2.pointer).toNat = 1 := by rw [hu2_t9]; rfl
      rw [ha9_val] at ha9
      let v1 := { u2 with tape := (fun i => if i == u2.pointer then 0 else u2.tape i) }
      have hb9 := bfRun_one_moveRight v1
      let v2 := { v1 with pointer := v1.pointer + 1 }
      have hv2_ptr : v2.pointer = 10 := by simp [v2, v1, hu2_ptr]
      rcases hc10 with h10 | h10
      · have hv2_t10 : v2.tape v2.pointer = 0 := by
          simp [v2, v1, u2, u1, s1, hptr, h10]
        have hexec10 : bfExecOne [.loop L10] v2 = some ([], v2) := by
          simp [bfExecOne, BFState.current, hv2_t10]
        have hc9_step : bfRun [.loop L10] v2 1 = some v2 := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexec10, bfRun_nil_all]
        have hd9 := bfRun_one_moveLeft v2
        let v3 := { v2 with pointer := v2.pointer - 1 }
        have hv3_t9 : v3.tape v3.pointer = 0 := by simp [v3, v2, v1, hu2_ptr]
        have hexit9 : bfExecOne [.loop L9] v3 = some ([], v3) := by
          simp [bfExecOne, BFState.current, hv3_t9]
        have he9 : bfRun [.loop L9] v3 1 = some v3 := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit9, bfRun_nil_all]
        have hL9_body := bfRun_append_exact
          (bfRun_append_exact (bfRun_append_exact ha9 hb9) hc9_step) hd9
        have hL9_comb := bfRun_append_exact hL9_body he9
        have hL9 : bfRun [.loop L9] u2 8 = some v3 := by
          rw [show (8 : Nat) = 7 + 1 from rfl, bfRun_step _ _ 7 _ _ hexec9]
          exact hL9_comb
        have hd8 := bfRun_one_moveLeft v3
        let u3 := { v3 with pointer := v3.pointer - 1 }
        have hu3_t8 : u3.tape u3.pointer = 0 := by
          simp [u3, v3, v2, v1, u2, u1, hs1_ptr]
        have hexit8 : bfExecOne [.loop L8] u3 = some ([], u3) := by
          simp [bfExecOne, BFState.current, hu3_t8]
        have he8 : bfRun [.loop L8] u3 1 = some u3 := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit8, bfRun_nil_all]
        have hL8_body := bfRun_append_exact
          (bfRun_append_exact (bfRun_append_exact ha8 hb8) hL9) hd8
        have hL8_comb := bfRun_append_exact hL8_body he8
        have hL8 : bfRun [.loop L8] s1 15 = some u3 := by
          rw [show (15 : Nat) = 14 + 1 from rfl, bfRun_step _ _ 14 _ _ hexec8]
          exact hL8_comb
        have h3 := bfRun_moveRight_rep 3 u3
        have h4 := bfRun_one_output { u3 with pointer := u3.pointer + 3 }
        have hall := bfRun_append_exact (bfRun_append_exact h1 hL8) (bfRun_append_exact h3 h4)
        rw [← hprog] at hall
        refine ⟨_, bfRun_fuel_ge (f := 5 + 15 + (3 + 1)) (fuel := fuel) (by omega) hall, ?_⟩
        simp [BFState.current, u3, v3, v2, v1, u2, u1, s1, hptr, h11, hout, h8, h9, h10]
      · have hv2_t10 : v2.tape v2.pointer = 1 := by
          simp [v2, v1, u2, u1, s1, hptr, h10]
        have hbeq10 : (v2.tape v2.pointer == 0) = false := by rw [hv2_t10]; rfl
        have hexec10 : bfExecOne [.loop L10] v2 = some (L10 ++ [.loop L10], v2) := by
          simp [bfExecOne, BFState.current, hbeq10]
        have ha10 := bfRun_clear_loop v2
        have ha10_val : (v2.tape v2.pointer).toNat = 1 := by rw [hv2_t10]; rfl
        rw [ha10_val] at ha10
        let w1 := { v2 with tape := (fun i => if i == v2.pointer then 0 else v2.tape i) }
        have hb10 := bfRun_one_moveRight w1
        let w2 := { w1 with pointer := w1.pointer + 1 }
        have hc10_inc := bfRun_one_increment w2
        let w3 := w2.write (w2.current + 1)
        have hd10 := bfRun_one_moveLeft w3
        let w4 := { w3 with pointer := w3.pointer - 1 }
        have hw4_t10 : w4.tape w4.pointer = 0 := by
          simp [w4, w3, w2, w1, BFState.write, hv2_ptr]
        have hexit10 : bfExecOne [.loop L10] w4 = some ([], w4) := by
          simp [bfExecOne, BFState.current, hw4_t10]
        have he10 : bfRun [.loop L10] w4 1 = some w4 := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit10, bfRun_nil_all]
        have hL10_body := bfRun_append_exact
          (bfRun_append_exact (bfRun_append_exact ha10 hb10) hc10_inc) hd10
        have hL10_comb := bfRun_append_exact hL10_body he10
        have hL10 : bfRun [.loop L10] v2 8 = some w4 := by
          rw [show (8 : Nat) = 7 + 1 from rfl, bfRun_step _ _ 7 _ _ hexec10]
          exact hL10_comb
        have hd9 := bfRun_one_moveLeft w4
        let v3 := { w4 with pointer := w4.pointer - 1 }
        have hv3_t9 : v3.tape v3.pointer = 0 := by
          simp [v3, w4, w3, w2, w1, v2, v1, BFState.write, hu2_ptr]
        have hexit9 : bfExecOne [.loop L9] v3 = some ([], v3) := by
          simp [bfExecOne, BFState.current, hv3_t9]
        have he9 : bfRun [.loop L9] v3 1 = some v3 := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit9, bfRun_nil_all]
        have hL9_body := bfRun_append_exact
          (bfRun_append_exact (bfRun_append_exact ha9 hb9) hL10) hd9
        have hL9_comb := bfRun_append_exact hL9_body he9
        have hL9 : bfRun [.loop L9] u2 15 = some v3 := by
          rw [show (15 : Nat) = 14 + 1 from rfl, bfRun_step _ _ 14 _ _ hexec9]
          exact hL9_comb
        have hd8 := bfRun_one_moveLeft v3
        let u3 := { v3 with pointer := v3.pointer - 1 }
        have hu3_t8 : u3.tape u3.pointer = 0 := by
          simp [u3, v3, w4, w3, w2, w1, v2, v1, u2, u1, BFState.write, hs1_ptr]
        have hexit8 : bfExecOne [.loop L8] u3 = some ([], u3) := by
          simp [bfExecOne, BFState.current, hu3_t8]
        have he8 : bfRun [.loop L8] u3 1 = some u3 := by
          rw [show (1 : Nat) = 0 + 1 from rfl, bfRun_step _ _ 0 _ _ hexit8, bfRun_nil_all]
        have hL8_body := bfRun_append_exact
          (bfRun_append_exact (bfRun_append_exact ha8 hb8) hL9) hd8
        have hL8_comb := bfRun_append_exact hL8_body he8
        have hL8 : bfRun [.loop L8] s1 22 = some u3 := by
          rw [show (22 : Nat) = 21 + 1 from rfl, bfRun_step _ _ 21 _ _ hexec8]
          exact hL8_comb
        have h3 := bfRun_moveRight_rep 3 u3
        have h4 := bfRun_one_output { u3 with pointer := u3.pointer + 3 }
        have hall := bfRun_append_exact (bfRun_append_exact h1 hL8) (bfRun_append_exact h3 h4)
        rw [← hprog] at hall
        refine ⟨_, bfRun_fuel_ge (f := 5 + 22 + (3 + 1)) (fuel := fuel) (by omega) hall, ?_⟩
        simp [BFState.current, u3, v3, w4, w3, w2, w1, v2, v1, u2, u1, s1,
          BFState.write, hptr, h11, hout, h8, h9, h10]

def bitmapExpected (byte0 : UInt8) (anyTailNonzero : Bool) :
    List UInt8 :=
  let flagA := byte0 &&& 1
  let bit1 := (byte0 >>> 1) &&& 1
  let flagB : UInt8 := if bit1 == 0 then 1 else 0
  let byte0div4 := byte0 >>> 2
  let flagC : UInt8 :=
    if byte0div4 != 0 || anyTailNonzero then 1 else 0
  [if flagA != 0 && flagB != 0 && flagC != 0 then 1 else 0]

private theorem foldl_cell10_eq (c10 : UInt8) (hc10 : c10 = 0 ∨ c10 = 1) (tail : List UInt8) :
    tail.foldl (fun acc v => if v == 0 then acc else 1) c10 =
      if c10 != 0 || tail.any (· != 0) then 1 else 0 := by
  induction tail generalizing c10 with
  | nil =>
    simp only [List.foldl, List.any, Bool.or_false]
    rcases hc10 with rfl | rfl <;> decide +kernel
  | cons v rest ih =>
    simp only [List.foldl, List.any_cons]
    by_cases hv : v = 0
    · subst hv
      simp only [beq_self_eq_true, ite_true, show ((0 : UInt8) != 0) = false from rfl,
        Bool.false_or]
      exact ih c10 hc10
    · have hbeq : (v == 0) = false := by simp [hv]
      have hbne : (v != 0) = true := by simp [hv]
      have hih := ih 1 (Or.inr rfl)
      simp only [hbeq, Bool.false_eq_true, ite_false, hbne, Bool.true_or, Bool.or_true]
      rw [hih]
      simp

theorem bfRunOnInput_gapDetectorBitmapAST_of_bound (byte0 : UInt8) (tail : List UInt8)
    (M : Nat) (htlen : tail.length = 31) (hbound : ∀ v ∈ tail, v.toNat ≤ M)
    (fuel : Nat) (hfuel : 20840 + 31 * (16 + 2 * M) ≤ fuel) :
    bfRunOnInput gapDetectorBitmapAST (byte0 :: tail) fuel =
      some (bitmapExpected byte0 (tail.any (· != 0))) := by
  have h1 := bfRun_bitmapPhases14Prog byte0 tail 20808 le_rfl
  let s14 := bitmapPostPhases14State byte0 tail
  have hA : s14.tape 8 = 0 ∨ s14.tape 8 = 1 := by
    simp only [s14, bitmapPostPhases14State, beq_self_eq_true, ite_true]
    rw [← uint8_and1_eq_mod2 byte0]
    have hmod : byte0.toNat % 2 = 0 ∨ byte0.toNat % 2 = 1 := by omega
    rcases hmod with h | h <;> [exact Or.inl (by simp [h]); exact Or.inr (by simp [h])]
  have hB : s14.tape 9 = 0 ∨ s14.tape 9 = 1 := by
    have ht : s14.tape 9 = (if ((byte0 >>> 1) &&& 1) == 0 then 1 else 0) := by
      simp [s14, bitmapPostPhases14State]
    rw [ht]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hC0 : s14.tape 10 = 0 ∨ s14.tape 10 = 1 := by
    have ht : s14.tape 10 = (if (byte0 >>> 2) == 0 then 0 else 1) := by
      simp [s14, bitmapPostPhases14State]
    rw [ht]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have h2 := bfRun_bitmapScanLoopProg 31 M le_rfl tail htlen hbound s14 rfl hC0 rfl
    (by simp [s14, bitmapPostPhases14State]) rfl (31 * (16 + 2 * M) + 1) le_rfl
  let sScan : BFState :=
    { tape := fun j =>
        if j == 10 then tail.foldl (fun acc v => if v == 0 then acc else 1) (s14.tape 10)
        else if j == 12 then 0
        else if j == 13 then 0
        else s14.tape j,
      pointer := 13, inputBuf := [], outputBuf := s14.outputBuf }
  have hsScan_c8 : sScan.tape 8 = byte0 &&& 1 := by simp [sScan, s14, bitmapPostPhases14State]
  have hsScan_c9 : sScan.tape 9 = if ((byte0 >>> 1) &&& 1) == 0 then 1 else 0 := by
    simp [sScan, s14, bitmapPostPhases14State]
  have hsScan_c10_eq : sScan.tape 10 =
      if (byte0 >>> 2) != 0 || tail.any (· != 0) then 1 else 0 := by
    simp only [sScan, beq_self_eq_true, ite_true]
    rw [foldl_cell10_eq (s14.tape 10) hC0 tail]
    have ht : s14.tape 10 = (if (byte0 >>> 2) == 0 then 0 else 1) := by
      simp [s14, bitmapPostPhases14State]
    rw [ht]
    cases hdiv : (byte0 >>> 2 == 0) <;> simp [bne, hdiv]
  have hsScan_c10 : sScan.tape 10 = 0 ∨ sScan.tape 10 = 1 := by
    rw [hsScan_c10_eq]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  obtain ⟨r6, hr6_run, hr6_out⟩ := bfRun_bitmapPhase6Prog sScan rfl
    (by simpa [sScan] using hA) (by simpa [sScan] using hB) hsScan_c10
    (by simp [sScan, s14, bitmapPostPhases14State]) rfl 31 le_rfl
  have hall := bfRun_append_exact (bfRun_append_exact h1 h2) hr6_run
  rw [← gapDetectorBitmapAST_eq_progs] at hall
  have hrun := bfRun_fuel_ge
    (f := 20808 + (31 * (16 + 2 * M) + 1) + 31) (fuel := fuel) (by omega) hall
  simp only [bfRunOnInput, hrun, Option.map_some, Option.some.injEq]
  rw [hr6_out, hsScan_c8, hsScan_c9, hsScan_c10_eq]
  rfl

private def bitmapCheckByte0 (byte0 : UInt8) (tail : List UInt8) (fuel : Nat) : Bool :=
  let flagA := byte0 &&& 1
  let bit1 := (byte0 >>> 1) &&& 1
  let flagB : UInt8 := if bit1 == 0 then 1 else 0
  let byte0div4 := byte0 >>> 2
  let flagC : UInt8 := if byte0div4 != 0 || tail.any (· != 0) then 1 else 0
  let expected : List UInt8 := [if flagA != 0 && flagB != 0 && flagC != 0 then 1 else 0]
  match bfRunOnInput gapDetectorBitmapAST (byte0 :: tail) fuel with
  | some output => output == expected
  | none => false

private theorem bitmap_correct_zero_tail :
    (List.range 256).all (fun n => bitmapCheckByte0 n.toUInt8
      (List.replicate 31 0) 22000) = true := by
  rw [List.all_eq_true]
  intro n _
  have hrun := bfRunOnInput_gapDetectorBitmapAST_of_bound n.toUInt8 (List.replicate 31 0) 1
    (by simp) (fun v hv => by rw [List.mem_replicate] at hv; rw [hv.2]; decide +kernel)
    22000 (by omega)
  simp only [bitmapCheckByte0, hrun, bitmapExpected, beq_self_eq_true]

private theorem bitmap_correct_nonzero_tail :
    (List.range 256).all (fun n => bitmapCheckByte0 n.toUInt8
      (1 :: List.replicate 30 0) 22000) = true := by
  rw [List.all_eq_true]
  intro n _
  have hrun := bfRunOnInput_gapDetectorBitmapAST_of_bound n.toUInt8 (1 :: List.replicate 30 0) 1
    (by simp) (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hmem
      · decide +kernel
      · rw [List.mem_replicate] at hmem; rw [hmem.2]; decide +kernel)
    22000 (by omega)
  simp only [bitmapCheckByte0, hrun, bitmapExpected, beq_self_eq_true]

theorem all_zero_of_not_any_bne {l : List UInt8}
    (h : l.any (· != 0) = false) :
    ∀ x ∈ l, x = 0 := by
  intro x hx
  by_contra hne
  have : l.any (· != 0) = true := by
    rw [List.any_eq_true]; exact ⟨x, hx, by simp [bne_iff_ne, hne]⟩
  rw [this] at h; exact absurd h (by decide)

theorem eq_replicate_zero_of_all_zero {l : List UInt8}
    (h : ∀ x ∈ l, x = (0 : UInt8)) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (List.mem_cons_self ..)
    have has := fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [ha]; rw [List.length_cons, List.replicate_succ]
    congr 1; exact ih has

theorem bitmap_check_zero_at (n : Nat) (hn : n < 256) :
    bitmapCheckByte0 n.toUInt8 (List.replicate 31 0) 22000 = true := by
  have h := bitmap_correct_zero_tail
  rw [List.all_eq_true] at h
  exact h n (List.mem_range.mpr hn)

theorem bitmap_check_nonzero_at (n : Nat) (hn : n < 256) :
    bitmapCheckByte0 n.toUInt8 (1 :: List.replicate 30 0) 22000 = true := by
  have h := bitmap_correct_nonzero_tail
  rw [List.all_eq_true] at h
  exact h n (List.mem_range.mpr hn)

theorem bitmap_run_zero_tail (byte0 : UInt8) :
    bfRunOnInput gapDetectorBitmapAST
      (byte0 :: List.replicate 31 0) 22000 =
    some (bitmapExpected byte0 false) := by
  have hlt : byte0.toNat < 256 :=
    Nat.lt_of_lt_of_le byte0.toNat_lt (by omega)
  have hcheck := bitmap_check_zero_at byte0.toNat hlt
  rw [show byte0.toNat.toUInt8 = byte0 from by
    rw [Nat.toUInt8, UInt8.ofNat_toNat]] at hcheck
  simp only [bitmapCheckByte0, bitmapExpected] at hcheck ⊢
  simp only [show (List.replicate 31 (0 : UInt8)).any
    (fun x => x != 0) = false from by decide +kernel] at hcheck ⊢
  revert hcheck
  match bfRunOnInput gapDetectorBitmapAST
    (byte0 :: List.replicate 31 (0 : UInt8)) 22000 with
  | some output =>
    simp only [beq_iff_eq, decide_eq_true_eq]; intro heq; rw [heq]
  | none => simp

theorem bitmap_run_nonzero_tail (byte0 : UInt8) :
    bfRunOnInput gapDetectorBitmapAST
      (byte0 :: (1 :: List.replicate 30 0)) 22000 =
    some (bitmapExpected byte0 true) := by
  have hlt : byte0.toNat < 256 :=
    Nat.lt_of_lt_of_le byte0.toNat_lt (by omega)
  have hcheck := bitmap_check_nonzero_at byte0.toNat hlt
  rw [show byte0.toNat.toUInt8 = byte0 from by
    rw [Nat.toUInt8, UInt8.ofNat_toNat]] at hcheck
  simp only [bitmapCheckByte0, bitmapExpected] at hcheck ⊢
  simp only [show ((1 : UInt8) :: List.replicate 30 (0 : UInt8)).any
    (fun x => x != 0) = true from by decide +kernel,
    Bool.true_or, Bool.or_true] at hcheck ⊢
  revert hcheck
  match bfRunOnInput gapDetectorBitmapAST
    (byte0 :: ((1 : UInt8) :: List.replicate 30 (0 : UInt8))) 22000 with
  | some output =>
    simp only [beq_iff_eq, decide_eq_true_eq]; intro heq; rw [heq]
  | none => simp

end PhysProof

namespace PhysProof
assert_no_sorry bitmap_correct_nonzero_tail
assert_no_sorry bitmap_correct_zero_tail
assert_no_sorry dm2_body_toggle0
assert_no_sorry dm2_body_toggle1
assert_no_sorry phase12_enters_scan_b1_b1
assert_no_sorry phase12_enters_scan_b1_b2
assert_no_sorry phase12_enters_scan_b2_b1
assert_no_sorry phase12_enters_scan_b2_b2
end PhysProof
