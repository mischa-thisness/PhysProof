import Mathlib.Data.Fintype.Basic
import PhysProof.Foundations.ItFromBit.GapDetector
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Util.AssertNoSorry

/-! GapCorrectnessComputation: Computational Verification Backbone — This file contains the computationally expensive declarations that support `GapCorrectness.lean`: `native_decide. -/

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

theorem dm2_loop_correct (n : Nat) (hn : n ≤ 255) (q : UInt8)
    (rest : Int → UInt8) (inp : List UInt8) (outp : List UInt8)
    (prog : List BFInstruction) (fuel : Nat) (hfuel : 52 * n + 1 ≤ fuel) :
    ∃ fuel_rem, fuel_rem ≤ fuel ∧
    bfRun ([BFInstruction.loop bitmapDm2Body] ++ prog)
      (mkDm2St n.toUInt8 0 q rest inp outp) fuel =
    bfRun prog
      (mkDm2St 0 (n % 2).toUInt8 (q + (n / 2).toUInt8) rest inp outp)
      fuel_rem := by
  suffices ∀ (k : Nat), k ≤ 255 → ∀ (q : UInt8) (fuel : Nat),
      52 * k + 1 ≤ fuel →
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
  ·
    subst hk0
    have h0 : (0 : Nat).toUInt8 = 0 := by decide +kernel
    refine ⟨fuel - 1, by omega, ?_⟩
    rw [h0, show fuel = (fuel - 1) + 1 from by omega,
      dm2_loop_exit rest inp outp 0 q prog (fuel - 1)]
    simp [h0]
  · by_cases hk1 : k = 1
    ·
      subst hk1
      have h1eq : (1 : Nat).toUInt8 = 1 := by decide +kernel
      refine ⟨fuel - 48, by omega, ?_⟩
      rw [h1eq, show fuel = (fuel - 47) + 47 from by omega,
        dm2_step0 1 q (by decide) rest inp outp prog (fuel - 47)]
      rw [show (1 : UInt8) - 1 = 0 from by decide,
        show fuel - 47 = (fuel - 48) + 1 from by omega,
        dm2_loop_exit rest inp outp 1 q prog (fuel - 48)]
      simp only [show 1 % 2 = 1 from by omega, show 1 / 2 = 0 from by omega]
      simp [show (0 : Nat).toUInt8 = 0 from by decide +kernel]
    ·
      have hk_ge2 : k ≥ 2 := by omega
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
      have hfuel_k2 : 52 * (k - 2) + 1 ≤ fuel - 99 := by omega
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
  native_decide

private theorem bitmap_correct_nonzero_tail :
    (List.range 256).all (fun n => bitmapCheckByte0 n.toUInt8
      (1 :: List.replicate 30 0) 22000) = true := by
  native_decide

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

def bitmapExpected (byte0 : UInt8) (anyTailNonzero : Bool) :
    List UInt8 :=
  let flagA := byte0 &&& 1
  let bit1 := (byte0 >>> 1) &&& 1
  let flagB : UInt8 := if bit1 == 0 then 1 else 0
  let byte0div4 := byte0 >>> 2
  let flagC : UInt8 :=
    if byte0div4 != 0 || anyTailNonzero then 1 else 0
  [if flagA != 0 && flagB != 0 && flagC != 0 then 1 else 0]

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
