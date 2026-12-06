import PhysProof.Foundations.ItFromBit.GapCorrectness
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! It from Bit — The philosophical capstone: FiniteSpectrumHasGap <-> hasGap, and the meta-theorem connecting physics to BF computation. -/

namespace PhysProof

def FiniteSpectrumHasGap (spec : FiniteSpectrum) (Δ : Nat) : Prop :=
    0 ∈ spec ∧ Δ ≥ 2 ∧ (∀ e ∈ spec, e = 0 ∨ Δ ≤ e) ∧ (∃ e ∈ spec, Δ ≤ e)

private theorem foldl_min_le_init (x : Nat) (xs : List Nat) :
    xs.foldl Nat.min x ≤ x := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih => exact Nat.le_trans (ih _) (Nat.min_le_left x y)

private theorem foldl_min_le_of_mem (x : Nat) {y : Nat} {xs : List Nat}
    (hy : y ∈ xs) : xs.foldl Nat.min x ≤ y := by
  induction xs generalizing x with
  | nil => simp at hy
  | cons z zs ih =>
    simp only [List.foldl]
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init _ _) (Nat.min_le_right x y)
    · exact ih (x := Nat.min x z) hmem

private theorem foldl_min_mem_or_eq (x : Nat) (xs : List Nat) :
    xs.foldl Nat.min x = x ∨ xs.foldl Nat.min x ∈ xs := by
  induction xs generalizing x with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    simp only [List.foldl]
    rcases ih (Nat.min x y) with heq | hmem
    · rw [heq]; simp only [Nat.min_def]; split
      · exact Or.inl rfl
      · exact Or.inr (List.Mem.head _)
    · exact Or.inr (List.Mem.tail _ hmem)

private theorem le_foldl_min (x : Nat) (xs : List Nat) (lb : Nat)
    (hx : lb ≤ x) (hxs : ∀ y ∈ xs, lb ≤ y) :
    lb ≤ xs.foldl Nat.min x := by
  rcases foldl_min_mem_or_eq x xs with heq | hmem
  · rw [heq]; exact hx
  · exact hxs _ hmem

private theorem hasGap_extract (spec : FiniteSpectrum) (hgap : hasGap spec = true) :
    ∃ p ps,
      0 ∈ spec ∧
      spec.filter (· > 0) = p :: ps ∧
      ps.foldl Nat.min p > 1 := by
  unfold hasGap at hgap; dsimp only at hgap
  split at hgap
  · rename_i m heq1 heq2 heq3
    simp only [decide_eq_true_eq] at hgap
    have h0 : 0 ∈ spec := by simp at heq1; exact heq1
    change listMinNat (spec.filter fun x => decide (x > 0)) = some m at heq3
    match hf : spec.filter (· > 0) with
    | p :: ps =>
      rw [hf] at heq3; simp [listMinNat] at heq3; subst heq3
      exact ⟨p, ps, h0, hf, hgap⟩
    | [] =>
      rw [hf] at heq3; simp [listMinNat] at heq3
  · simp at hgap

theorem hasGap_iff_finiteSpectrumHasGap (spec : FiniteSpectrum) :
    hasGap spec = true ↔ ∃ Δ : Nat, FiniteSpectrumHasGap spec Δ := by
  constructor
  ·
    intro hgap
    obtain ⟨p, ps, h0, hf, hmin⟩ := hasGap_extract spec hgap
    refine ⟨2, h0, Nat.le_refl 2, ?_, ?_⟩
    ·
      intro e he
      by_cases he0 : e = 0
      · exact Or.inl he0
      · right
        have epos : e > 0 := Nat.pos_of_ne_zero he0
        have emem : e ∈ spec.filter (· > 0) :=
          List.mem_filter.mpr ⟨he, by simp; omega⟩
        rw [hf] at emem
        rcases List.mem_cons.mp emem with rfl | hmem
        ·
          have := foldl_min_le_init e ps; omega
        ·
          have := foldl_min_le_of_mem p hmem; omega
    ·
      have hp_mem : p ∈ spec :=
        (List.mem_filter.mp (by rw [hf]; exact List.Mem.head _)).1
      exact ⟨p, hp_mem, by have := foldl_min_le_init p ps; omega⟩
  ·
    rintro ⟨Δ, h0, hge2, hall, ⟨e, hemem, hle⟩⟩
    unfold hasGap; dsimp only
    have hc0 : spec.contains 0 = true := by simp; exact h0
    have emem_filt : e ∈ spec.filter (· > 0) :=
      List.mem_filter.mpr ⟨hemem, by simp; omega⟩
    match hf : spec.filter (· > 0) with
    | [] => simp [hf] at emem_filt
    | q :: qs =>
      rw [hc0]
      simp only [List.isEmpty, Bool.not_false, listMinNat, hf, decide_eq_true_eq]
      have hall_filt : ∀ x ∈ q :: qs, x ≥ 2 := by
        intro x hx
        rw [← hf] at hx
        have ⟨hxspec, hxpos⟩ := List.mem_filter.mp hx
        simp at hxpos
        rcases hall x hxspec with rfl | hge
        · omega
        · omega
      have hq_ge2 : q ≥ 2 := hall_filt q (List.Mem.head _)
      have hqs_ge2 : ∀ y ∈ qs, y ≥ 2 := fun y hy => hall_filt y (List.Mem.tail _ hy)
      have := le_foldl_min q qs 2 hq_ge2 hqs_ge2
      omega

theorem it_from_bit (spec : FiniteSpectrum) (fuel : Nat)
    (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
    bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel =
      some [1] := by
  rw [← hasGap_iff_finiteSpectrumHasGap]
  rw [gapDetectorUnary_correct spec fuel hfuel]
  cases h : hasGap spec with
  | false =>
    simp
  | true =>
    simp

end PhysProof

namespace PhysProof
assert_no_sorry it_from_bit
end PhysProof

namespace PhysProof
assert_pure_kernel it_from_bit
assert_pure_kernel hasGap_iff_finiteSpectrumHasGap
end PhysProof
