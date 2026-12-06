import PhysProof.Foundations.ItFromBit.GapCorrectnessComputation
import PhysProof.Foundations.ItFromBit.GapCorrectnessFrames
import PhysProof.Foundations.ItFromBit.GapCorrectnessStructure
import Mathlib.Util.AssertNoSorry

/-! Gap Correctness — theorems that the BF programs correctly compute hasGap: the formal connection between executable BF code and boolean specification. -/

set_option maxRecDepth 100000

namespace PhysProof

private theorem foldl_min_le_init (x : Nat) (xs : List Nat) :
    xs.foldl Nat.min x ≤ x := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih => exact Nat.le_trans (ih _) (Nat.min_le_left x y)

private theorem foldl_min_le_of_mem (x : Nat) {y : Nat} {xs : List Nat}
    (hy : y ∈ xs) : xs.foldl Nat.min x ≤ y := by
  induction xs generalizing x with
  | nil => exact absurd hy List.not_mem_nil
  | cons z zs ih =>
    simp only [List.foldl]
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init _ _) (Nat.min_le_right x y)
    · exact @ih (Nat.min x z) hmem

private theorem foldl_min_mem_or_eq (x : Nat) (xs : List Nat) :
    xs.foldl Nat.min x = x ∨ xs.foldl Nat.min x ∈ xs := by
  induction xs generalizing x with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    simp only [List.foldl]
    rcases @ih (Nat.min x y) with heq | hmem
    · rw [heq]; simp only [Nat.min_def]; split
      · exact Or.inl rfl
      · exact Or.inr (List.Mem.head _)
    · exact Or.inr (List.Mem.tail _ hmem)

def gapDetectorDirect (spec : FiniteSpectrum) : Bool :=
  spec.contains 0 && !(spec.contains 1) && spec.any (· ≥ 2)

theorem gapDetectorDirect_eq_hasGap (spec : FiniteSpectrum) :
    gapDetectorDirect spec = hasGap spec := by
  simp only [gapDetectorDirect, hasGap]
  cases hc0 : spec.contains 0 with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    cases hfilt : spec.filter (fun x => decide (x > 0)) with
    | nil =>
      have hany_false : (spec.any fun x => decide (x ≥ 2)) = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [List.any_eq_true] at h
        obtain ⟨x, hx_spec, hx_ge2⟩ := h
        simp only [decide_eq_true_eq] at hx_ge2
        have hmem : x ∈ spec.filter (fun x => decide (x > 0)) :=
          List.mem_filter.mpr ⟨hx_spec, by simp; omega⟩
        rw [hfilt] at hmem; exact absurd hmem List.not_mem_nil
      simp [hany_false, List.isEmpty, listMinNat]
    | cons p ps =>
      simp only [List.isEmpty, Bool.not_false, listMinNat]
      have hp_filt : p ∈ spec.filter (fun x => decide (x > 0)) := by
        rw [hfilt]; exact List.Mem.head _
      have hp_spec : p ∈ spec := (List.mem_filter.mp hp_filt).1
      have hp_pos : p > 0 := by
        have := (List.mem_filter.mp hp_filt).2; simp at this; exact this
      cases hdec : decide (ps.foldl Nat.min p > 1) with
      | false =>
        simp only [decide_eq_false_iff_not, not_lt] at hdec
        have hc : spec.contains 1 = true := by
          rw [List.contains_iff_mem]
          rcases foldl_min_mem_or_eq p ps with h | h
          ·
            have hle : p ≤ 1 := by rw [h] at hdec; exact hdec
            have : p = 1 := by omega
            rw [← this]; exact hp_spec
          ·
            have hmem := (List.mem_filter.mp (by rw [hfilt]; exact List.Mem.tail _ h)).1
            have hmin_pos : ps.foldl Nat.min p > 0 := by
              have := (List.mem_filter.mp (by rw [hfilt]; exact List.Mem.tail _ h)).2
              simp only [decide_eq_true_eq] at this; exact this
            have : ps.foldl Nat.min p = 1 := by omega
            rw [← this]; exact hmem
        rw [hc]; simp
      | true =>
        simp only [decide_eq_true_eq] at hdec
        have hno1 : spec.contains 1 = false := by
          rw [Bool.eq_false_iff]; intro h
          have h1 := List.contains_iff_mem.mp h
          have h1_filt : (1 : Nat) ∈ spec.filter (fun x => decide (x > 0)) :=
            List.mem_filter.mpr ⟨h1, by simp only [decide_eq_true_eq]; omega⟩
          rw [hfilt] at h1_filt
          rcases List.mem_cons.mp h1_filt with rfl | hmem
          · have := foldl_min_le_init 1 ps; omega
          · have := @foldl_min_le_of_mem p 1 ps hmem; omega
        rw [hno1]; simp
        refine ⟨p, hp_spec, ?_⟩
        have := foldl_min_le_init p ps; omega

private theorem foldl_max_ge_init (x : Nat) (xs : List Nat) :
    x ≤ xs.foldl Nat.max x := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih => exact Nat.le_trans (Nat.le_max_left x y) (ih _)

private theorem foldl_max_ge_mem (x : Nat) {y : Nat} {xs : List Nat}
    (hy : y ∈ xs) : y ≤ xs.foldl Nat.max x := by
  induction xs generalizing x with
  | nil => simp at hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right x y) (foldl_max_ge_init _ _)
    · exact @ih (Nat.max x z) hmem

private theorem encodeUnary_length' (a : Nat) (as : List Nat) :
    (encodeUnary (a :: as)).length = as.foldl Nat.max a + 1 := by
  change (List.range (List.foldl Nat.max a as + 1) |>.map fun i =>
    if (a :: as).contains i then (2 : UInt8) else 1).length = _
  simp [List.length_map, List.length_range]

theorem spec_elem_lt_encodeLen (spec : FiniteSpectrum) (x : Nat)
    (hx : x ∈ spec) : x < (encodeUnary spec).length := by
  cases spec with
  | nil => simp at hx
  | cons a as =>
    rw [encodeUnary_length']
    rcases List.mem_cons.mp hx with rfl | hmem
    · have := foldl_max_ge_init x as; omega
    · have := foldl_max_ge_mem a hmem; omega

theorem gapDetectorUnary_correct (spec : FiniteSpectrum) (fuel : Nat)
    (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel =
    some [if hasGap spec then 1 else 0] := by
  rw [← gapDetectorDirect_eq_hasGap]
  cases henc : encodeUnary spec with
  | nil =>
    have := (encodeUnary_eq_nil spec).mp henc
    subst this; simp [gapDetectorDirect]; simp [henc] at hfuel ⊢
    exact bfGap_empty fuel (by omega)
  | cons b0 rest0 =>
    cases rest0 with
    | nil =>
      have hb0 := encodeUnary_mem_val spec b0 (by rw [henc]; exact List.Mem.head _)
      have hany_false : gapDetectorDirect spec = false := by
        simp only [gapDetectorDirect]
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨_, _⟩, x, hx, hx2⟩ := h
        have hlt := spec_elem_lt_encodeLen spec x hx
        rw [henc] at hlt; simp at hlt; omega
      rw [hany_false]; simp
      rw [henc] at hfuel; simp at hfuel
      exact bfGap_single b0 hb0 fuel (by omega)
    | cons b1 rest1 =>
      have hb0 := encodeUnary_mem_val spec b0 (by rw [henc]; exact List.Mem.head _)
      have hb1 := encodeUnary_mem_val spec b1 (by rw [henc]; exact List.Mem.tail _ (List.Mem.head _))
      have hrest := fun v hv => encodeUnary_mem_val spec v
        (by rw [henc]; exact List.Mem.tail _ (List.Mem.tail _ hv))
      have hfuel' : (rest1.length + 2) * 25 + 1200 ≤ fuel := by
        have : (b0 :: b1 :: rest1).length = rest1.length + 2 := by simp
        rw [henc] at hfuel; simp at hfuel; omega
      have hb0_enc := encodeUnary_getElem spec 0 (by rw [henc]; simp)
      have hb1_enc := encodeUnary_getElem spec 1 (by rw [henc]; simp)
      simp [henc] at hb0_enc hb1_enc
      have hflag_b0 : (b0 == 2) = spec.contains 0 := by
        rw [hb0_enc]
        rcases Decidable.em (0 ∈ spec) with hmem | hmem
        · simp only [hmem, ite_true]
          exact (List.contains_iff_mem.mpr hmem).symm
        · simp only [hmem, ite_false]
          have : spec.contains 0 = false := by
            rw [Bool.eq_false_iff]; intro h; exact hmem (List.contains_iff_mem.mp h)
          rw [this]; decide
      have hflag_b1 : (b1 == 2) = spec.contains 1 := by
        rw [hb1_enc]
        rcases Decidable.em (1 ∈ spec) with hmem | hmem
        · simp only [hmem, ite_true]
          exact (List.contains_iff_mem.mpr hmem).symm
        · simp only [hmem, ite_false]
          have : spec.contains 1 = false := by
            rw [Bool.eq_false_iff]; intro h; exact hmem (List.contains_iff_mem.mp h)
          rw [this]; decide
      have hrest_any : rest1.any (· == 2) = spec.any (· ≥ 2) := by
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true]
        constructor
        · intro ⟨v, hv, hv_eq⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
          have hj' : j + 2 < (encodeUnary spec).length := by rw [henc]; simp; omega
          have henc_j := encodeUnary_getElem spec (j + 2) hj'
          simp [henc] at henc_j
          have hval : rest1[j] = 2 := (beq_iff_eq (α := UInt8)).mp hv_eq
          rw [hval] at henc_j
          rcases Decidable.em ((j + 2) ∈ spec) with hmem | hmem
          · exact ⟨j + 2, hmem, by simp only [decide_eq_true_eq]; omega⟩
          · simp [hmem] at henc_j
        · intro ⟨x, hx, hx_ge2⟩
          simp only [decide_eq_true_eq] at hx_ge2
          have hx_lt := spec_elem_lt_encodeLen spec x hx
          rw [henc] at hx_lt; simp at hx_lt
          have hx_in : x - 2 < rest1.length := by omega
          have henc_x := encodeUnary_getElem spec x (by rw [henc]; simp; omega)
          simp [henc] at henc_x
          simp [show x ∈ spec from hx] at henc_x
          have hget : rest1[x - 2] = 2 := by
            have key : (b0 :: b1 :: rest1)[x]'(by simp; omega) = rest1[x - 2] := by
              match x, hx_ge2 with
              | x + 2, _ => simp only [Nat.add_sub_cancel, List.getElem_cons_succ]
            rw [key] at henc_x; exact henc_x
          exact ⟨rest1[x - 2], List.getElem_mem hx_in, by rw [hget]; decide⟩
      have hflag_eq : gapDetectorDirect spec = ((b0 == 2) && !(b1 == 2) && rest1.any (· == 2)) := by
        simp only [gapDetectorDirect, hflag_b0, hflag_b1, hrest_any]
      have hbf := bfGap_on_bytes b0 b1 rest1 hb0 hb1 hrest fuel hfuel'
      simp only [henc] at *
      rw [hbf, hflag_eq]

private example : bfRunOnInput gapDetectorUnaryAST (encodeUnary []) 1200
    = some [if hasGap [] then 1 else 0] := by decide +kernel
private example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [0]) 1220
    = some [if hasGap [0] then 1 else 0] := by decide +kernel
private example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [1]) 1220
    = some [if hasGap [1] then 1 else 0] := by decide +kernel
private example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 1]) 1240
    = some [if hasGap [0, 1] then 1 else 0] := by decide +kernel
private example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 1, 2]) 1260
    = some [if hasGap [0, 1, 2] then 1 else 0] := by decide +kernel
private example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 5, 6]) 1340
    = some [if hasGap [0, 5, 6] then 1 else 0] := by decide +kernel
private example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 2]) 1260
    = some [if hasGap [0, 2] then 1 else 0] := by decide +kernel
private example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 3, 5, 7]) 1360
    = some [if hasGap [0, 3, 5, 7] then 1 else 0] := by decide +kernel

theorem gapDetectorBitmap_correct (spec : FiniteSpectrum)
    (hbound : ∀ e ∈ spec, e < 256) (fuel : Nat)
    (hfuel : 40000 ≤ fuel) :
    bfRunOnInput gapDetectorBitmapAST (encodeBitmap spec) fuel =
    some [if hasGap spec then 1 else 0] := by
  rw [← gapDetectorDirect_eq_hasGap]
  have hlen := encodeBitmap_length spec
  have hne : encodeBitmap spec ≠ [] := by
    intro h; simp [h] at hlen
  set byte0 := (encodeBitmap spec).head hne with hbyte0_def
  set tail := (encodeBitmap spec).tail with htail_def
  have henc_eq : encodeBitmap spec = byte0 :: tail := by
    exact (List.cons_head_tail hne).symm
  have htail_len : tail.length = 31 := by
    have : (encodeBitmap spec).tail.length =
        (encodeBitmap spec).length - 1 := List.length_tail
    rw [hlen] at this; exact this
  have hbyte0_eq : byte0 =
      (encodeBitmap spec)[0]'(by rw [hlen]; omega) := by
    simp [hbyte0_def, List.head_eq_getElem]
  have hbit0 := encodeBitmap_byte0_bit0 spec
  have hbit1 := encodeBitmap_byte0_bit1 spec
  rw [← hbyte0_eq] at hbit0 hbit1
  have htail_iff := encodeBitmap_tail_nonzero spec hbound
  rw [henc_eq] at htail_iff
  have hbyte0_div4 := encodeBitmap_byte0_div4_pos spec hbound
  rw [← hbyte0_eq] at hbyte0_div4
  have htail_drop : (byte0 :: tail).drop 1 = tail := by simp
  rw [htail_drop] at htail_iff
  rw [henc_eq]
  cases htany : tail.any (· != 0)
  case false =>
    have hall := all_zero_of_not_any_bne htany
    have htail_eq := eq_replicate_zero_of_all_zero hall
    rw [htail_len] at htail_eq; rw [htail_eq]
    have hrun := bitmap_run_zero_tail byte0
    have hno_ge8 : ¬(∃ e ∈ spec, 8 ≤ e) := by
      rw [← htail_iff]; simp [htany]
    have hany_ge2_iff : (spec.any fun x => decide (x ≥ 2)) = true ↔
        (∃ e ∈ spec, 2 ≤ e ∧ e < 8) := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, hge⟩
        refine ⟨x, hx, hge, ?_⟩
        by_contra h; push_neg at h
        exact hno_ge8 ⟨x, hx, h⟩
      · rintro ⟨x, hx, hge, -⟩
        exact ⟨x, hx, hge⟩
    conv_lhs => rw [show fuel = 22000 + (fuel - 22000) from by omega]
    rw [bfRunOnInput_fuel_mono _ _ 22000 (fuel - 22000) _ hrun]
    congr 1
    have hdiv4_eq : (byte0 >>> 2 ≠ 0) ↔
        (spec.any fun x => decide (x ≥ 2)) = true := by
      rw [hany_ge2_iff]; exact hbyte0_div4
    simp only [bitmapExpected, gapDetectorDirect, Bool.false_or]
    have hfA : (byte0 &&& 1 != 0) = spec.contains 0 := by
      rw [hbit0]; cases spec.contains 0 <;> decide
    have hfB_eq : ((byte0 >>> 1) &&& 1 == 0) = !(spec.contains 1) := by
      rw [hbit1]; cases spec.contains 1 <;> decide
    have hfC_eq : ((byte0 >>> 2 != 0) || false) =
        (spec.any fun x => decide (x ≥ 2)) := by
      simp only [Bool.or_false]
      cases hany : (spec.any fun x => decide (x ≥ 2))
      · have h : ¬(byte0 >>> 2 ≠ 0) := by rw [hdiv4_eq]; simp [hany]
        push_neg at h; simp [h]
      · have h : byte0 >>> 2 ≠ 0 := by rw [hdiv4_eq]; simp [hany]
        simp [bne_iff_ne, h]
    rw [hfA, hfB_eq, hfC_eq]
    set c0 := spec.contains 0
    set c1 := spec.contains 1
    set anyGe2 := spec.any fun x => decide (x ≥ 2)
    cases c0 <;> cases c1 <;> cases anyGe2 <;> simp
  case true =>
    have hrun := bitmap_any_nonzero_tail_eq byte0 tail htail_len htany
    have hge8 : ∃ e ∈ spec, 8 ≤ e := htail_iff.mp htany
    have hany_ge2 : (spec.any fun x => decide (x ≥ 2)) = true := by
      rw [List.any_eq_true]
      obtain ⟨e, he, hge⟩ := hge8
      exact ⟨e, he, by simp; omega⟩
    conv_lhs => rw [show fuel = 40000 + (fuel - 40000) from by omega]
    rw [bfRunOnInput_fuel_mono _ _ 40000 (fuel - 40000) _ hrun]
    congr 1
    simp only [bitmapExpected, gapDetectorDirect, Bool.true_or,
      Bool.or_true, hany_ge2]
    have hfA : (byte0 &&& 1 != 0) = spec.contains 0 := by
      rw [hbit0]; cases spec.contains 0 <;> decide
    have hfB_eq : ((byte0 >>> 1) &&& 1 == 0) = !(spec.contains 1) := by
      rw [hbit1]; cases spec.contains 1 <;> decide
    rw [hfA, hfB_eq]
    cases spec.contains 0 <;> cases spec.contains 1 <;> decide

theorem unary_bitmap_agree (spec : FiniteSpectrum)
    (hbound : ∀ e ∈ spec, e < 256)
    (fuel_u fuel_b : Nat)
    (hfu : (encodeUnary spec).length * 25 + 1200 ≤ fuel_u)
    (hfb : 40000 ≤ fuel_b) :
    (bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel_u).map decodeUnary =
    (bfRunOnInput gapDetectorBitmapAST (encodeBitmap spec) fuel_b).map decodeBitmap := by
  rw [gapDetectorUnary_correct spec fuel_u hfu,
      gapDetectorBitmap_correct spec hbound fuel_b hfb]
  simp only [Option.map_some]
  unfold decodeUnary decodeBitmap
  cases hasGap spec <;> simp

end PhysProof

namespace PhysProof
assert_no_sorry gapDetectorDirect_eq_hasGap
assert_no_sorry scanAndOutput_output
assert_no_sorry bfGap_on_bytes
assert_no_sorry gapDetectorUnary_correct
assert_no_sorry unary_bitmap_agree
assert_no_sorry dm2_loop_correct
assert_no_sorry encodeBitmap_byte0_bit0
assert_no_sorry encodeBitmap_byte0_bit1
assert_no_sorry encodeBitmap_byte0_div4_pos
assert_no_sorry encodeBitmap_tail_nonzero
assert_no_sorry gapDetectorBitmap_correct
end PhysProof
