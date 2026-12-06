import PhysProof.Foundations.ItFromBit.ItFromBit
import PhysProof.Foundations.Interpretability.FuelBoundedAgreeBF
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Short Gap Detector (the encoding does the work) — Schmidhuber's "find a program that compresses the observed data better than the best previously known program" (2009, Section 1). -/

set_option linter.style.longLine false

namespace PhysProof.ItFromBit.ShortGapDetector

def addTail (s : BFState) (t : List UInt8) : BFState :=
  { s with inputBuf := s.inputBuf ++ t }

theorem bfExecOne_inputBuf_nil {prog p' : List BFInstruction} {s s1 : BFState}
    (h : bfExecOne prog s = some (p', s1)) (hs : s.inputBuf = []) : s1.inputBuf = [] := by
  match prog with
  | [] => simp [bfExecOne] at h
  | .moveRight :: rest | .moveLeft :: rest | .increment :: rest
  | .decrement :: rest | .output :: rest =>
    simp only [bfExecOne, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; simpa [BFState.write] using hs
  | .input :: rest =>
    simp only [bfExecOne, hs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; simpa [BFState.write] using hs
  | .loop body :: rest =>
    simp only [bfExecOne] at h
    split at h <;>
      (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hs)

theorem bfRun_inputBuf_nil (n : Nat) : ∀ (prog : List BFInstruction) (s s' : BFState),
    bfRun prog s n = some s' → s.inputBuf = [] → s'.inputBuf = [] := by
  induction n with
  | zero =>
    intro prog s s' h hs
    simp only [bfRun] at h
    split at h
    · cases h; exact hs
    · cases h
  | succ n ih =>
    intro prog s s' h hs
    unfold bfRun at h
    match hx : bfExecOne prog s with
    | none => rw [hx] at h; cases h; exact hs
    | some (p', s1) =>
      rw [hx] at h
      exact ih p' s1 s' h (bfExecOne_inputBuf_nil hx hs)

theorem bfExecOne_addTail (prog : List BFInstruction) (s : BFState) (t : List UInt8)
    (hs : s.inputBuf ≠ []) :
    bfExecOne prog (addTail s t)
      = (bfExecOne prog s).map (fun ps => (ps.1, addTail ps.2 t)) := by
  match prog with
  | [] => rfl
  | .moveRight :: rest | .moveLeft :: rest | .increment :: rest
  | .decrement :: rest | .output :: rest => rfl
  | .input :: rest =>
    match hb : s.inputBuf with
    | [] => exact absurd hb hs
    | b :: bs =>
      simp [bfExecOne, addTail, hb, BFState.write]
  | .loop body :: rest =>
    simp only [bfExecOne]
    have hc : (addTail s t).current = s.current := rfl
    rw [hc]
    split <;> rfl

theorem bfRun_addTail (t : List UInt8) (n : Nat) :
    ∀ (prog : List BFInstruction) (s s' : BFState),
      bfRun prog s n = some s' → s'.inputBuf ≠ [] →
      bfRun prog (addTail s t) n = some (addTail s' t) := by
  induction n with
  | zero =>
    intro prog s s' h _
    simp only [bfRun] at h ⊢
    split at h
    · rename_i hp; cases h; rw [if_pos hp]
    · cases h
  | succ n ih =>
    intro prog s s' h hne
    have hs : s.inputBuf ≠ [] := fun h0 => hne (bfRun_inputBuf_nil (n + 1) prog s s' h h0)
    unfold bfRun at h ⊢
    rw [bfExecOne_addTail prog s t hs]
    match hx : bfExecOne prog s with
    | none => rw [hx] at h; cases h; rfl
    | some (p', s1) =>
      rw [hx] at h
      exact ih p' s1 s' h hne

def gapFromPrefix2 (enc : List UInt8) : Bool :=
  match enc with
  | a :: b :: _ => a == 2 && b == 1
  | _ => false

theorem gapDetectorDirect_iff (spec : FiniteSpectrum) :
    gapDetectorDirect spec = true ↔ (0 ∈ spec ∧ 1 ∉ spec ∧ ∃ e ∈ spec, 2 ≤ e) := by
  simp only [gapDetectorDirect, List.contains_eq_mem, ge_iff_le, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    List.any_eq_true, and_assoc]

private theorem foldl_max_eq_or_mem (x : Nat) (xs : List Nat) :
    xs.foldl Nat.max x = x ∨ xs.foldl Nat.max x ∈ xs := by
  induction xs generalizing x with
  | nil => left; rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (Nat.max x y) with h | h
    · rw [h]
      rcases Nat.le_total x y with hxy | hxy
      · right
        have h' : Nat.max x y = y := Nat.max_eq_right hxy
        rw [h']; exact List.mem_cons_self
      · left
        exact (Nat.max_eq_left hxy : Nat.max x y = x)
    · right; exact List.mem_cons_of_mem _ h

theorem encodeUnary_length_cons (a : Nat) (as : List Nat) :
    (encodeUnary (a :: as)).length = as.foldl Nat.max a + 1 := by
  change (List.range (List.foldl Nat.max a as + 1) |>.map fun i =>
    if (a :: as).contains i then (2 : UInt8) else 1).length = _
  simp [List.length_map, List.length_range]

theorem exists_ge_two_of_three_le_length (spec : FiniteSpectrum)
    (h : 3 ≤ (encodeUnary spec).length) : ∃ e ∈ spec, 2 ≤ e := by
  cases spec with
  | nil => simp [encodeUnary_nil] at h
  | cons a as =>
    rw [encodeUnary_length_cons] at h
    rcases foldl_max_eq_or_mem a as with hm | hm
    · exact ⟨a, List.mem_cons_self, by omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ hm, by omega⟩

theorem one_mem_of_length_two (spec : FiniteSpectrum)
    (h : (encodeUnary spec).length = 2) : 1 ∈ spec := by
  cases spec with
  | nil => simp [encodeUnary_nil] at h
  | cons a as =>
    rw [encodeUnary_length_cons] at h
    rcases foldl_max_eq_or_mem a as with hm | hm
    · have : a = 1 := by omega
      subst this; exact List.mem_cons_self
    · have h1 : List.foldl Nat.max a as = 1 := by omega
      rw [h1] at hm; exact List.mem_cons_of_mem _ hm

theorem hasGap_eq_gapFromPrefix2 (spec : FiniteSpectrum) :
    hasGap spec = gapFromPrefix2 (encodeUnary spec) := by
  rw [← gapDetectorDirect_eq_hasGap, Bool.eq_iff_iff, gapDetectorDirect_iff]
  have hlt : ∀ x ∈ spec, x < (encodeUnary spec).length := spec_elem_lt_encodeLen spec
  have hget := encodeUnary_getElem spec
  have h3 := exists_ge_two_of_three_le_length spec
  have h2 := one_mem_of_length_two spec
  generalize encodeUnary spec = enc at hlt hget h3 h2
  match enc, hlt, hget, h3, h2 with
  | [], hlt, _, _, _ =>
    simp only [gapFromPrefix2]
    constructor
    · rintro ⟨h0, _, _⟩; exact absurd (hlt 0 h0) (by simp)
    · intro h; exact absurd h (by simp)
  | [_], hlt, _, _, _ =>
    simp only [gapFromPrefix2]
    constructor
    · rintro ⟨_, _, e, he, hle⟩
      have : e < 1 := hlt e he
      omega
    · intro h; exact absurd h (by simp)
  | [a, b], _, hget, _, h2 =>
    have h1 : 1 ∈ spec := h2 rfl
    have hb : b = if spec.contains 1 then (2 : UInt8) else 1 := hget 1 (by simp)
    rw [if_pos (List.contains_iff_mem.mpr h1)] at hb
    subst hb
    simp only [gapFromPrefix2, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, h1', _⟩; exact absurd h1 h1'
    · rintro ⟨_, hc⟩; exact absurd hc (by decide)
  | a :: b :: c :: t, _, hget, h3, _ =>
    have ha : a = if spec.contains 0 then (2 : UInt8) else 1 := hget 0 (by simp)
    have hb : b = if spec.contains 1 then (2 : UInt8) else 1 := hget 1 (by simp)
    have h3' := h3 (by simp)
    simp only [gapFromPrefix2, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h0, h1, _⟩
      refine ⟨?_, ?_⟩
      · rw [ha, if_pos (List.contains_iff_mem.mpr h0)]
      · rw [hb, if_neg (fun hc => h1 (List.contains_iff_mem.mp hc))]
    · rintro ⟨h2', h1⟩
      refine ⟨?_, ?_, h3'⟩
      · by_contra hc
        rw [ha, if_neg (fun h => hc (List.contains_iff_mem.mp h))] at h2'
        exact absurd h2' (by decide)
      · intro hc
        rw [hb, if_pos (List.contains_iff_mem.mpr hc)] at h1
        exact absurd h1 (by decide)

theorem two_one_not_encoding (spec : FiniteSpectrum) : encodeUnary spec ≠ [2, 1] := by
  intro h
  have h1 : 1 ∈ spec := one_mem_of_length_two spec (by rw [h]; rfl)
  have hget := encodeUnary_getElem spec
  generalize encodeUnary spec = enc at h hget
  subst h
  have hb := hget 1 (by simp)
  rw [if_pos (List.contains_iff_mem.mpr h1)] at hb
  exact absurd hb (by decide)

def tinyGapDetector : List BFInstruction :=
  [ .input,
    .loop [ .decrement,
      .loop [ .input,
        .loop [ .decrement, .decrement,
          .loop [ .increment, .moveRight, .increment, .moveLeft ] ] ] ],
    .moveRight, .output ]

def tapesUpToTwo : List (List UInt8) :=
  let xs : List UInt8 := [1, 2]
  [[]] ++ xs.map (fun a => [a]) ++ (xs.flatMap fun a => xs.map fun b => [a, b])

def tapesOfThree : List (List UInt8) :=
  let xs : List UInt8 := [1, 2]
  xs.flatMap fun a => xs.flatMap fun b => xs.map fun c => [a, b, c]

theorem tinyGapDetector_on_tapesUpToTwo : tapesUpToTwo.all (fun enc =>
    bfRunOnInput tinyGapDetector enc 19 == some [if gapFromPrefix2 enc then 1 else 0]) = true := by
  decide +kernel

theorem tinyGapDetector_on_tapesOfThree : tapesOfThree.all (fun enc =>
    (bfRun tinyGapDetector (BFState.initial enc) 19).map (fun s => (s.outputBuf, s.inputBuf.isEmpty))
      == some ([if gapFromPrefix2 enc then 1 else 0], false)) = true := by
  decide +kernel

theorem tinyGapDetector_correct_of_vals_fuel (enc : List UInt8) (hv : ∀ v ∈ enc, v = 1 ∨ v = 2)
    (fuel : Nat) (hfuel : 19 ≤ fuel) :
    bfRunOnInput tinyGapDetector enc fuel = some [if gapFromPrefix2 enc then 1 else 0] := by
  refine PhysProof.Interpretability.bfRunOnInput_of_eq_some_of_le (k := 19) ?_ hfuel
  have short : ∀ e ∈ tapesUpToTwo,
      bfRunOnInput tinyGapDetector e 19 = some [if gapFromPrefix2 e then 1 else 0] := by
    intro e he
    simpa using List.all_eq_true.mp tinyGapDetector_on_tapesUpToTwo e he
  have long : ∀ (a b c : UInt8) (t : List UInt8), [a, b, c] ∈ tapesOfThree →
      bfRunOnInput tinyGapDetector (a :: b :: c :: t) 19
        = some [if gapFromPrefix2 (a :: b :: c :: t) then 1 else 0] := by
    intro a b c t h
    have h4 := List.all_eq_true.mp tinyGapDetector_on_tapesOfThree _ h
    have hg : gapFromPrefix2 (a :: b :: c :: t) = gapFromPrefix2 [a, b, c] := rfl
    rw [hg]
    match hrun : bfRun tinyGapDetector (BFState.initial [a, b, c]) 19 with
    | none => rw [hrun] at h4; simp at h4
    | some s' =>
      rw [hrun] at h4
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at h4
      have hne : s'.inputBuf ≠ [] := by
        intro h0; rw [h0] at h4; simp at h4
      have := bfRun_addTail t 19 _ _ _ hrun hne
      have hinit : addTail (BFState.initial [a, b, c]) t = BFState.initial (a :: b :: c :: t) := rfl
      rw [hinit] at this
      unfold bfRunOnInput
      rw [this]
      change some ((addTail s' t).outputBuf) = _
      have ho : (addTail s' t).outputBuf = s'.outputBuf := rfl
      rw [ho, h4.1]
  match enc, hv with
  | [], _ => exact short _ (by decide)
  | [a], hv =>
    rcases hv a (by simp) with rfl | rfl <;> exact short _ (by decide)
  | [a, b], hv =>
    rcases hv a (by simp) with rfl | rfl <;> rcases hv b (by simp) with rfl | rfl <;>
      exact short _ (by decide)
  | a :: b :: c :: t, hv =>
    rcases hv a (by simp) with rfl | rfl <;> rcases hv b (by simp) with rfl | rfl <;>
      rcases hv c (by simp) with rfl | rfl <;> exact long _ _ _ t (by decide)

theorem tinyGapDetector_correct_of_vals (enc : List UInt8) (hv : ∀ v ∈ enc, v = 1 ∨ v = 2) :
    bfRunOnInput tinyGapDetector enc 100 = some [if gapFromPrefix2 enc then 1 else 0] :=
  tinyGapDetector_correct_of_vals_fuel enc hv 100 (by decide)

theorem tinyGapDetector_correct_on_encodings (spec : FiniteSpectrum) (fuel : Nat)
    (hfuel : 19 ≤ fuel) :
    bfRunOnInput tinyGapDetector (encodeUnary spec) fuel = some [if hasGap spec then 1 else 0] := by
  rw [hasGap_eq_gapFromPrefix2]
  exact tinyGapDetector_correct_of_vals_fuel _ (encodeUnary_mem_val spec) fuel hfuel

theorem it_from_bit_tiny (spec : FiniteSpectrum) :
    (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput tinyGapDetector (encodeUnary spec) 100 = some [1] := by
  rw [← hasGap_iff_finiteSpectrumHasGap,
    tinyGapDetector_correct_on_encodings spec 100 (by decide)]
  cases hasGap spec <;> simp

theorem it_from_bit_tiny_fuel (spec : FiniteSpectrum) (fuel : Nat) (hfuel : 19 ≤ fuel) :
    (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput tinyGapDetector (encodeUnary spec) fuel = some [1] := by
  rw [← hasGap_iff_finiteSpectrumHasGap, tinyGapDetector_correct_on_encodings spec fuel hfuel]
  cases hasGap spec <;> simp

theorem tinyGapDetector_agrees_on_encodings (spec : FiniteSpectrum) (fuel : Nat)
    (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    bfRunOnInput tinyGapDetector (encodeUnary spec) fuel
      = bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel := by
  rw [tinyGapDetector_correct_on_encodings spec fuel (by omega),
    gapDetectorUnary_correct spec fuel hfuel]

theorem tinyGapDetector_differs_off_image :
    bfRunOnInput tinyGapDetector [2, 1] 100 = some [1] ∧
    bfRunOnInput gapDetectorUnaryAST [2, 1] 1250 = some [0] := by
  decide +kernel

theorem tinyGapDetector_differs_off_image_fuel (fuel : Nat) (hfuel : 1250 ≤ fuel) :
    bfRunOnInput tinyGapDetector [2, 1] fuel ≠ bfRunOnInput gapDetectorUnaryAST [2, 1] fuel := by
  have h1 := PhysProof.Interpretability.bfRunOnInput_of_eq_some_of_le
    tinyGapDetector_differs_off_image.1 (show 100 ≤ fuel by omega)
  have h2 := PhysProof.Interpretability.bfRunOnInput_of_eq_some_of_le
    tinyGapDetector_differs_off_image.2 hfuel
  rw [h1, h2]
  decide

theorem tinyGapDetector_wrong_off_alphabet :
    bfRunOnInput tinyGapDetector [3, 1] 100 = some [1] ∧ gapFromPrefix2 [3, 1] = false := by
  decide +kernel

theorem tinyGapDetector_both_verdicts :
    bfRunOnInput tinyGapDetector (encodeUnary [0, 2]) 100 = some [1] ∧
    bfRunOnInput tinyGapDetector (encodeUnary [0, 1, 2]) 100 = some [0] := by
  decide +kernel

theorem tinyGapDetector_fuel_eighteen_insufficient :
    bfRunOnInput tinyGapDetector (encodeUnary [0, 2]) 18 = none := by
  decide +kernel

theorem it_from_bit_tiny_fuel_sharp (fuel : Nat) :
    (∀ spec : FiniteSpectrum, (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput tinyGapDetector (encodeUnary spec) fuel = some [1]) ↔ 19 ≤ fuel := by
  constructor
  · intro h
    by_contra hlt
    have hgap : ∃ Δ : Nat, FiniteSpectrumHasGap [0, 2] Δ :=
      (hasGap_iff_finiteSpectrumHasGap [0, 2]).mp (by decide)
    have h18 := PhysProof.Interpretability.bfRunOnInput_of_eq_some_of_le
      ((h [0, 2]).mp hgap) (show fuel ≤ 18 by omega)
    rw [tinyGapDetector_fuel_eighteen_insufficient] at h18
    exact absurd h18 (by decide)
  · exact fun hfuel spec => it_from_bit_tiny_fuel spec fuel hfuel

mutual
def instrCount : BFInstruction → Nat
  | .loop body => 2 + flatCount body
  | _ => 1
def flatCount : List BFInstruction → Nat
  | [] => 0
  | i :: rest => instrCount i + flatCount rest
end

theorem flatCount_tinyGapDetector : flatCount tinyGapDetector = 19 := by
  decide

theorem flatCount_gapDetectorUnaryAST : flatCount gapDetectorUnaryAST = 102 := by
  decide

theorem tinyGapDetector_rendered_length : (instrListToString tinyGapDetector).length = 19 := by
  decide

theorem gapDetectorUnaryAST_rendered_length :
    (instrListToString gapDetectorUnaryAST).length = 102 := by
  decide

example : instrListToString tinyGapDetector = ",[-[,[--[+>+<]]]]>." := by decide

example : tapesUpToTwo.length = 7 ∧ tapesOfThree.length = 8 := by decide

example : encodeUnary [5, 0, 5] = [2, 1, 1, 1, 1, 2] := by decide
example : hasGap [5, 0, 5] = true := by decide
example : gapFromPrefix2 (encodeUnary [5, 0, 5]) = true := by
  rw [← hasGap_eq_gapFromPrefix2]; decide
example : hasGap [] = false ∧ hasGap [0] = false ∧ hasGap [0, 1, 2] = false := by decide

example : bfRunOnInput tinyGapDetector (encodeUnary [0, 3, 7]) 100 = some [1] :=
  (it_from_bit_tiny [0, 3, 7]).mp
    ((hasGap_iff_finiteSpectrumHasGap [0, 3, 7]).mp (by decide))
example : bfRunOnInput tinyGapDetector (encodeUnary [0, 3, 7]) 19 = some [1] :=
  (it_from_bit_tiny_fuel [0, 3, 7] 19 (Nat.le_refl 19)).mp
    ((hasGap_iff_finiteSpectrumHasGap [0, 3, 7]).mp (by decide))
example : bfRunOnInput tinyGapDetector (encodeUnary [0, 3, 7]) 5000 = some [1] :=
  (it_from_bit_tiny_fuel [0, 3, 7] 5000 (by decide)).mp
    ((hasGap_iff_finiteSpectrumHasGap [0, 3, 7]).mp (by decide))

example : ¬ ∀ spec : FiniteSpectrum, (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
    bfRunOnInput tinyGapDetector (encodeUnary spec) 18 = some [1] :=
  fun h => absurd ((it_from_bit_tiny_fuel_sharp 18).mp h) (by decide)

example : bfRunOnInput tinyGapDetector [2, 1, 1, 1] 100 = some [1] :=
  tinyGapDetector_correct_of_vals [2, 1, 1, 1] (by decide)

example : ∃ s', bfRun tinyGapDetector (BFState.initial [2, 1, 2]) 19 = some s' ∧
    s'.inputBuf = [2] ∧
    bfRun tinyGapDetector (BFState.initial [2, 1, 2, 7, 7]) 19 = some (addTail s' [7, 7]) := by
  have hk : (bfRun tinyGapDetector (BFState.initial [2, 1, 2]) 19).map (·.inputBuf)
      = some [2] := by decide +kernel
  match h : bfRun tinyGapDetector (BFState.initial [2, 1, 2]) 19 with
  | none => rw [h] at hk; exact absurd hk (by decide)
  | some s' =>
    rw [h] at hk
    have hb : s'.inputBuf = [2] := Option.some.inj hk
    exact ⟨s', rfl, hb,
      bfRun_addTail [7, 7] 19 _ _ _ h (by rw [hb]; exact List.cons_ne_nil _ _)⟩

example :
    (bfRun [.input, .output] (BFState.initial []) 10).map
        (fun s => (s.outputBuf, s.inputBuf)) = some ([0], []) ∧
    (bfRun [.input, .output] (addTail (BFState.initial []) [5]) 10).map
        (fun s => s.outputBuf) = some [5] := by
  decide +kernel

example : gapFromPrefix2 [2, 1] = true := by decide

example : tinyGapDetector.length = 4 ∧ gapDetectorUnaryAST.length = 29 := by decide

example (spec : FiniteSpectrum) :
    (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔ FiniteSpectrumHasGap spec 2 := by
  constructor
  · rintro ⟨Δ, h0, hΔ, hall, e, he, hle⟩
    exact ⟨h0, Nat.le_refl 2, fun x hx => (hall x hx).imp id (Nat.le_trans hΔ),
      e, he, Nat.le_trans hΔ hle⟩
  · exact fun h => ⟨2, h⟩

end PhysProof.ItFromBit.ShortGapDetector

namespace PhysProof.ItFromBit.ShortGapDetector
assert_no_sorry bfExecOne_inputBuf_nil
assert_no_sorry bfRun_inputBuf_nil
assert_no_sorry bfExecOne_addTail
assert_no_sorry bfRun_addTail
assert_no_sorry gapDetectorDirect_iff
assert_no_sorry foldl_max_eq_or_mem
assert_no_sorry encodeUnary_length_cons
assert_no_sorry exists_ge_two_of_three_le_length
assert_no_sorry one_mem_of_length_two
assert_no_sorry hasGap_eq_gapFromPrefix2
assert_no_sorry two_one_not_encoding
assert_no_sorry tinyGapDetector_on_tapesUpToTwo
assert_no_sorry tinyGapDetector_on_tapesOfThree
assert_no_sorry tinyGapDetector_correct_of_vals_fuel
assert_no_sorry tinyGapDetector_correct_of_vals
assert_no_sorry tinyGapDetector_correct_on_encodings
assert_no_sorry it_from_bit_tiny
assert_no_sorry it_from_bit_tiny_fuel
assert_no_sorry tinyGapDetector_agrees_on_encodings
assert_no_sorry tinyGapDetector_differs_off_image
assert_no_sorry tinyGapDetector_differs_off_image_fuel
assert_no_sorry tinyGapDetector_wrong_off_alphabet
assert_no_sorry tinyGapDetector_both_verdicts
assert_no_sorry tinyGapDetector_fuel_eighteen_insufficient
assert_no_sorry it_from_bit_tiny_fuel_sharp
assert_no_sorry flatCount_tinyGapDetector
assert_no_sorry flatCount_gapDetectorUnaryAST
assert_no_sorry tinyGapDetector_rendered_length
assert_no_sorry gapDetectorUnaryAST_rendered_length
assert_pure_kernel bfExecOne_inputBuf_nil
assert_pure_kernel bfRun_inputBuf_nil
assert_pure_kernel bfExecOne_addTail
assert_pure_kernel bfRun_addTail
assert_pure_kernel gapDetectorDirect_iff
assert_pure_kernel foldl_max_eq_or_mem
assert_pure_kernel encodeUnary_length_cons
assert_pure_kernel exists_ge_two_of_three_le_length
assert_pure_kernel one_mem_of_length_two
assert_pure_kernel hasGap_eq_gapFromPrefix2
assert_pure_kernel two_one_not_encoding
assert_pure_kernel tinyGapDetector_on_tapesUpToTwo
assert_pure_kernel tinyGapDetector_on_tapesOfThree
assert_pure_kernel tinyGapDetector_correct_of_vals_fuel
assert_pure_kernel tinyGapDetector_correct_of_vals
assert_pure_kernel tinyGapDetector_correct_on_encodings
assert_pure_kernel it_from_bit_tiny
assert_pure_kernel it_from_bit_tiny_fuel
assert_pure_kernel tinyGapDetector_agrees_on_encodings
assert_pure_kernel tinyGapDetector_differs_off_image
assert_pure_kernel tinyGapDetector_differs_off_image_fuel
assert_pure_kernel tinyGapDetector_wrong_off_alphabet
assert_pure_kernel tinyGapDetector_both_verdicts
assert_pure_kernel tinyGapDetector_fuel_eighteen_insufficient
assert_pure_kernel it_from_bit_tiny_fuel_sharp
assert_pure_kernel flatCount_tinyGapDetector
assert_pure_kernel flatCount_gapDetectorUnaryAST
assert_pure_kernel tinyGapDetector_rendered_length
assert_pure_kernel gapDetectorUnaryAST_rendered_length
end PhysProof.ItFromBit.ShortGapDetector
