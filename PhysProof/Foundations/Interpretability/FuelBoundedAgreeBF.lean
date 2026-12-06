import PhysProof.Foundations.ItFromBit.ItFromBit
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.AssertNativeCount

/-! Fuel-bounded agreement stated directly on PhysProof's Brainfuck interpreter (`bfRun` / `bfRunOnInput`, `Foundations/ItFromBit/Interpreter.lean`). -/

set_option linter.style.longLine false

namespace PhysProof.Interpretability

open PhysProof

def BFFuelBoundedAgree (S : Finset (List UInt8)) (fuel : ℕ) (p p' : List BFInstruction) : Prop :=
  ∀ inp ∈ S, bfRunOnInput p inp fuel = bfRunOnInput p' inp fuel

instance instDecidableBFFuelBoundedAgree (S : Finset (List UInt8)) (fuel : ℕ)
    (p p' : List BFInstruction) : Decidable (BFFuelBoundedAgree S fuel p p') := by
  unfold BFFuelBoundedAgree; infer_instance

theorem bfFuelBoundedAgree_refl (S : Finset (List UInt8)) (fuel : ℕ) (p : List BFInstruction) :
    BFFuelBoundedAgree S fuel p p :=
  fun _ _ => rfl

theorem bfFuelBoundedAgree_symm {S : Finset (List UInt8)} {fuel : ℕ} {p p' : List BFInstruction}
    (h : BFFuelBoundedAgree S fuel p p') : BFFuelBoundedAgree S fuel p' p :=
  fun inp hinp => (h inp hinp).symm

theorem bfFuelBoundedAgree_trans {S : Finset (List UInt8)} {fuel : ℕ}
    {p p' p'' : List BFInstruction}
    (h : BFFuelBoundedAgree S fuel p p') (h' : BFFuelBoundedAgree S fuel p' p'') :
    BFFuelBoundedAgree S fuel p p'' :=
  fun inp hinp => (h inp hinp).trans (h' inp hinp)

theorem bfFuelBoundedAgree_mono {S S' : Finset (List UInt8)} (hS : S ⊆ S') {fuel : ℕ}
    {p p' : List BFInstruction} (h : BFFuelBoundedAgree S' fuel p p') :
    BFFuelBoundedAgree S fuel p p' :=
  fun inp hinp => h inp (hS hinp)

theorem bfRun_zero_of_ne_nil (p : List BFInstruction) (hp : p ≠ []) (s : BFState) :
    bfRun p s 0 = none := by
  simp [bfRun, hp]

theorem bfRunOnInput_zero_of_ne_nil (p : List BFInstruction) (hp : p ≠ []) (inp : List UInt8) :
    bfRunOnInput p inp 0 = none := by
  simp [bfRunOnInput, bfRun_zero_of_ne_nil p hp]

theorem bfFuelBoundedAgree_zero_of_ne_nil (S : Finset (List UInt8)) {p p' : List BFInstruction}
    (hp : p ≠ []) (hp' : p' ≠ []) : BFFuelBoundedAgree S 0 p p' := by
  intro inp _
  rw [bfRunOnInput_zero_of_ne_nil p hp, bfRunOnInput_zero_of_ne_nil p' hp']

theorem bfRunOnInput_nil_zero (inp : List UInt8) : bfRunOnInput [] inp 0 = some [] := by
  simp [bfRunOnInput, bfRun, BFState.initial]

theorem bfRun_nil (s : BFState) : ∀ n : ℕ, bfRun [] s n = some s
  | 0 => by simp [bfRun]
  | _ + 1 => by simp [bfRun, bfExecOne]

theorem bfRun_add_of_eq_some :
    ∀ (k : ℕ) (p : List BFInstruction) (s t : BFState),
      bfRun p s k = some t → ∀ n : ℕ, bfRun p s (k + n) = some t
  | 0, p, s, t, h, n => by
    simp only [bfRun] at h
    split at h
    · rename_i hp
      have hp' : p = [] := List.isEmpty_iff.mp hp
      subst hp'
      cases h
      rw [Nat.zero_add]
      exact bfRun_nil s n
    · exact absurd h (by simp)
  | k + 1, p, s, t, h, n => by
    simp only [bfRun] at h
    rw [show k + 1 + n = (k + n) + 1 by omega]
    simp only [bfRun]
    cases hx : bfExecOne p s with
    | none => rw [hx] at h; exact h
    | some ps => rw [hx] at h; exact bfRun_add_of_eq_some k ps.1 ps.2 t h n

theorem bfRun_of_eq_some_of_le {p : List BFInstruction} {s t : BFState} {k : ℕ}
    (h : bfRun p s k = some t) {k' : ℕ} (hk : k ≤ k') : bfRun p s k' = some t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact bfRun_add_of_eq_some k p s t h n

theorem bfRunOnInput_of_eq_some_of_le {p : List BFInstruction} {inp out : List UInt8} {k : ℕ}
    (h : bfRunOnInput p inp k = some out) {k' : ℕ} (hk : k ≤ k') :
    bfRunOnInput p inp k' = some out := by
  unfold bfRunOnInput at h ⊢
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [bfRun_of_eq_some_of_le ht hk]
  rfl

theorem bfFuelBoundedAgree_of_le {S : Finset (List UInt8)} {fuel : ℕ} {p p' : List BFInstruction}
    (h : BFFuelBoundedAgree S fuel p p') (hhalt : ∀ inp ∈ S, (bfRunOnInput p inp fuel).isSome)
    {fuel' : ℕ} (hk : fuel ≤ fuel') : BFFuelBoundedAgree S fuel' p p' := by
  intro inp hinp
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp (hhalt inp hinp)
  have hout' : bfRunOnInput p' inp fuel = some out := by rw [← h inp hinp, hout]
  rw [bfRunOnInput_of_eq_some_of_le hout hk, bfRunOnInput_of_eq_some_of_le hout' hk]

def BFFuelBoundedMeets {α : Type} (S : Finset α) (enc : α → List UInt8) (fuel : ℕ)
    (p : List BFInstruction) (oracle : α → Option (List UInt8)) : Prop :=
  ∀ a ∈ S, bfRunOnInput p (enc a) fuel = oracle a

instance instDecidableBFFuelBoundedMeets {α : Type} (S : Finset α) (enc : α → List UInt8)
    (fuel : ℕ) (p : List BFInstruction) (oracle : α → Option (List UInt8)) :
    Decidable (BFFuelBoundedMeets S enc fuel p oracle) := by
  unfold BFFuelBoundedMeets; infer_instance

theorem bfFuelBoundedAgree_of_meets {α : Type} {S : Finset α} {enc : α → List UInt8} {fuel : ℕ}
    {p p' : List BFInstruction} {oracle : α → Option (List UInt8)}
    (h : BFFuelBoundedMeets S enc fuel p oracle) (h' : BFFuelBoundedMeets S enc fuel p' oracle) :
    BFFuelBoundedAgree (S.image enc) fuel p p' := by
  intro inp hinp
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hinp
  rw [h a ha, h' a ha]

theorem bfFuelBoundedMeets_of_le {α : Type} {S : Finset α} {enc : α → List UInt8} {fuel : ℕ}
    {p : List BFInstruction} {oracle : α → Option (List UInt8)}
    (h : BFFuelBoundedMeets S enc fuel p oracle) (hsome : ∀ a ∈ S, (oracle a).isSome)
    {fuel' : ℕ} (hk : fuel ≤ fuel') : BFFuelBoundedMeets S enc fuel' p oracle := by
  intro a ha
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp (hsome a ha)
  rw [hout]
  exact bfRunOnInput_of_eq_some_of_le (by rw [h a ha, hout]) hk

def gapOracle (spec : FiniteSpectrum) : Option (List UInt8) :=
  some [if hasGap spec then 1 else 0]

theorem gapOracle_isSome (spec : FiniteSpectrum) : (gapOracle spec).isSome := rfl

theorem gapDetector_meets_gapOracle (T : Finset FiniteSpectrum) (fuel : ℕ)
    (hfuel : ∀ spec ∈ T, (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    BFFuelBoundedMeets T encodeUnary fuel gapDetectorUnaryAST gapOracle :=
  fun spec hs => gapDetectorUnary_correct spec fuel (hfuel spec hs)

theorem it_from_bit_of_meets' {T : Finset FiniteSpectrum} {enc : FiniteSpectrum → List UInt8}
    {fuel : ℕ} {p : List BFInstruction}
    (h : BFFuelBoundedMeets T enc fuel p gapOracle) :
    ∀ spec ∈ T, (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput p (enc spec) fuel = some [1] := by
  intro spec hs
  rw [← hasGap_iff_finiteSpectrumHasGap, h spec hs]
  unfold gapOracle
  cases hasGap spec <;> simp

theorem it_from_bit_of_meets {T : Finset FiniteSpectrum} {fuel : ℕ} {p : List BFInstruction}
    (h : BFFuelBoundedMeets T encodeUnary fuel p gapOracle) :
    ∀ spec ∈ T, (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput p (encodeUnary spec) fuel = some [1] :=
  it_from_bit_of_meets' h

theorem it_from_bit_on_finset (T : Finset FiniteSpectrum) (fuel : ℕ)
    (hfuel : ∀ spec ∈ T, (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    ∀ spec ∈ T, (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel = some [1] :=
  it_from_bit_of_meets (gapDetector_meets_gapOracle T fuel hfuel)

theorem it_from_bit_via_meets (spec : FiniteSpectrum) (fuel : Nat)
    (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel = some [1] :=
  it_from_bit_on_finset {spec} fuel
    (fun s hs => by rw [Finset.mem_singleton] at hs; subst hs; exact hfuel)
    spec (Finset.mem_singleton_self spec)

theorem gapDetector_meets_gapOracle_of_le (T : Finset FiniteSpectrum) {fuel fuel' : ℕ}
    (h : BFFuelBoundedMeets T encodeUnary fuel gapDetectorUnaryAST gapOracle)
    (hk : fuel ≤ fuel') : BFFuelBoundedMeets T encodeUnary fuel' gapDetectorUnaryAST gapOracle :=
  bfFuelBoundedMeets_of_le h (fun spec _ => gapOracle_isSome spec) hk

theorem gapDetectorBitmap_meets_gapOracle (T : Finset FiniteSpectrum)
    (hbound : ∀ spec ∈ T, ∀ e ∈ spec, e < 256) (fuel : ℕ) (hfuel : 40000 ≤ fuel) :
    BFFuelBoundedMeets T encodeBitmap fuel gapDetectorBitmapAST gapOracle :=
  fun spec hs => gapDetectorBitmap_correct spec (hbound spec hs) fuel hfuel

theorem it_from_bit_bitmap_on_finset (T : Finset FiniteSpectrum)
    (hbound : ∀ spec ∈ T, ∀ e ∈ spec, e < 256) (fuel : ℕ) (hfuel : 40000 ≤ fuel) :
    ∀ spec ∈ T, (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput gapDetectorBitmapAST (encodeBitmap spec) fuel = some [1] :=
  it_from_bit_of_meets' (gapDetectorBitmap_meets_gapOracle T hbound fuel hfuel)

theorem it_from_bit_via_meets_bitmap (spec : FiniteSpectrum) (hbound : ∀ e ∈ spec, e < 256)
    (fuel : Nat) (hfuel : 40000 ≤ fuel) :
    (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput gapDetectorBitmapAST (encodeBitmap spec) fuel = some [1] :=
  it_from_bit_bitmap_on_finset {spec}
    (fun s hs => by rw [Finset.mem_singleton] at hs; subst hs; exact hbound)
    fuel hfuel spec (Finset.mem_singleton_self spec)

theorem gapDetectorBitmap_meets_gapOracle_of_le (T : Finset FiniteSpectrum) {fuel fuel' : ℕ}
    (h : BFFuelBoundedMeets T encodeBitmap fuel gapDetectorBitmapAST gapOracle)
    (hk : fuel ≤ fuel') : BFFuelBoundedMeets T encodeBitmap fuel' gapDetectorBitmapAST gapOracle :=
  bfFuelBoundedMeets_of_le h (fun spec _ => gapOracle_isSome spec) hk

theorem gapDetector_meets_gapOracle_three_spectra :
    BFFuelBoundedMeets ({[0, 2], [0, 1, 2], [0, 3, 5, 7]} : Finset FiniteSpectrum)
      encodeUnary 1400 gapDetectorUnaryAST gapOracle := by
  decide +kernel

theorem bfRunOnInput_eq_iff_forall_bfFuelBoundedAgree (p p' : List BFInstruction) :
    (∀ (S : Finset (List UInt8)) (fuel : ℕ), BFFuelBoundedAgree S fuel p p') ↔
      bfRunOnInput p = bfRunOnInput p' := by
  constructor
  · intro h
    funext inp fuel
    exact h {inp} fuel inp (Finset.mem_singleton_self inp)
  · intro h S fuel inp _
    rw [h]

private theorem gapDetectorUnaryAST_ne_nil : gapDetectorUnaryAST ≠ [] := by decide

example : BFFuelBoundedAgree {encodeUnary [0, 2]} 1400 gapDetectorUnaryAST gapDetectorUnaryAST :=
  bfFuelBoundedAgree_refl _ _ _

example : ¬ BFFuelBoundedAgree {encodeUnary [0, 2]} 1400 gapDetectorUnaryAST [] := by
  decide +kernel

example : BFFuelBoundedAgree {encodeUnary [0, 2]} 0 gapDetectorUnaryAST [BFInstruction.increment] :=
  bfFuelBoundedAgree_zero_of_ne_nil _ gapDetectorUnaryAST_ne_nil (List.cons_ne_nil _ _)

example : bfRunOnInput [] (encodeUnary [0, 2]) 0 = some [] :=
  bfRunOnInput_nil_zero _

example : ¬ BFFuelBoundedAgree {encodeUnary [0, 2]} 0 [] gapDetectorUnaryAST := by
  intro h
  have h0 := h (encodeUnary [0, 2]) (Finset.mem_singleton_self _)
  rw [bfRunOnInput_nil_zero, bfRunOnInput_zero_of_ne_nil _ gapDetectorUnaryAST_ne_nil] at h0
  exact Option.some_ne_none _ h0

example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 2]) 5000 = some [1] :=
  bfRunOnInput_of_eq_some_of_le (k := 1400) (by decide +kernel) (by norm_num)

example : ∀ spec ∈ ({[0, 2], [0, 1, 2], [0, 3, 5, 7]} : Finset FiniteSpectrum),
    (encodeUnary spec).length * 25 + 1200 ≤ 1400 := by decide

example : BFFuelBoundedMeets ({[0, 2], [0, 1, 2], [0, 3, 5, 7]} : Finset FiniteSpectrum)
    encodeUnary 1400 gapDetectorUnaryAST gapOracle :=
  gapDetector_meets_gapOracle _ 1400 (by decide)

example : BFFuelBoundedMeets ({[0, 2]} : Finset FiniteSpectrum)
    encodeUnary 1400 gapDetectorUnaryAST gapOracle := by decide

example : ¬ BFFuelBoundedMeets ({[0, 2]} : Finset FiniteSpectrum)
    encodeUnary 1400 [] gapOracle := by decide +kernel

example : ∃ Δ : Nat, FiniteSpectrumHasGap [0, 2] Δ :=
  (it_from_bit_via_meets [0, 2] 1275 (by decide)).mpr (by decide +kernel)

example : ¬ ∃ Δ : Nat, FiniteSpectrumHasGap [0, 1, 2] Δ := by
  rw [it_from_bit_via_meets [0, 1, 2] 1275 (by decide)]
  decide +kernel

example : BFFuelBoundedMeets ({[0, 2]} : Finset FiniteSpectrum)
    encodeBitmap 40000 gapDetectorBitmapAST gapOracle := by decide +kernel

example : BFFuelBoundedMeets ({[0, 2]} : Finset FiniteSpectrum)
    encodeBitmap 40000 gapDetectorBitmapAST gapOracle :=
  gapDetectorBitmap_meets_gapOracle _ (by decide) 40000 le_rfl

example : ¬ BFFuelBoundedMeets ({[0, 2]} : Finset FiniteSpectrum)
    encodeBitmap 40000 [] gapOracle := by decide +kernel

example : ¬ ∃ Δ : Nat, FiniteSpectrumHasGap [0, 1, 2] Δ := by
  rw [it_from_bit_via_meets_bitmap [0, 1, 2] (by decide) 40000 le_rfl]
  decide +kernel

end PhysProof.Interpretability

namespace PhysProof.Interpretability
assert_no_sorry bfFuelBoundedAgree_refl
assert_no_sorry bfFuelBoundedAgree_symm
assert_no_sorry bfFuelBoundedAgree_trans
assert_no_sorry bfFuelBoundedAgree_mono
assert_no_sorry bfRun_zero_of_ne_nil
assert_no_sorry bfRunOnInput_zero_of_ne_nil
assert_no_sorry bfFuelBoundedAgree_zero_of_ne_nil
assert_no_sorry bfRunOnInput_nil_zero
assert_no_sorry bfRun_nil
assert_no_sorry bfRun_add_of_eq_some
assert_no_sorry bfRun_of_eq_some_of_le
assert_no_sorry bfRunOnInput_of_eq_some_of_le
assert_no_sorry bfFuelBoundedAgree_of_le
assert_no_sorry bfFuelBoundedAgree_of_meets
assert_no_sorry bfFuelBoundedMeets_of_le
assert_no_sorry gapOracle_isSome
assert_no_sorry gapDetector_meets_gapOracle
assert_no_sorry it_from_bit_of_meets
assert_no_sorry it_from_bit_on_finset
assert_no_sorry it_from_bit_via_meets
assert_no_sorry gapDetector_meets_gapOracle_of_le
assert_no_sorry gapDetector_meets_gapOracle_three_spectra
assert_no_sorry bfRunOnInput_eq_iff_forall_bfFuelBoundedAgree
assert_no_sorry it_from_bit_of_meets'
assert_no_sorry gapDetectorBitmap_meets_gapOracle
assert_no_sorry it_from_bit_bitmap_on_finset
assert_no_sorry it_from_bit_via_meets_bitmap
assert_no_sorry gapDetectorBitmap_meets_gapOracle_of_le
assert_pure_kernel bfFuelBoundedAgree_refl
assert_pure_kernel bfFuelBoundedAgree_symm
assert_pure_kernel bfFuelBoundedAgree_trans
assert_pure_kernel bfFuelBoundedAgree_mono
assert_pure_kernel bfRun_zero_of_ne_nil
assert_pure_kernel bfRunOnInput_zero_of_ne_nil
assert_pure_kernel bfFuelBoundedAgree_zero_of_ne_nil
assert_pure_kernel bfRunOnInput_nil_zero
assert_pure_kernel bfRun_nil
assert_pure_kernel bfRun_add_of_eq_some
assert_pure_kernel bfRun_of_eq_some_of_le
assert_pure_kernel bfRunOnInput_of_eq_some_of_le
assert_pure_kernel bfFuelBoundedAgree_of_le
assert_pure_kernel bfFuelBoundedAgree_of_meets
assert_pure_kernel bfFuelBoundedMeets_of_le
assert_pure_kernel gapOracle_isSome
assert_pure_kernel gapDetector_meets_gapOracle
assert_pure_kernel it_from_bit_of_meets
assert_pure_kernel it_from_bit_on_finset
assert_pure_kernel it_from_bit_via_meets
assert_pure_kernel gapDetector_meets_gapOracle_of_le
assert_pure_kernel gapDetector_meets_gapOracle_three_spectra
assert_pure_kernel bfRunOnInput_eq_iff_forall_bfFuelBoundedAgree
assert_pure_kernel it_from_bit_of_meets'
assert_pure_kernel gapDetectorBitmap_meets_gapOracle_of_le
assert_native_axiom_count gapDetectorBitmap_correct = 13
assert_native_axiom_count gapDetectorBitmap_meets_gapOracle = 13
assert_native_axiom_count it_from_bit_bitmap_on_finset = 13
assert_native_axiom_count it_from_bit_via_meets_bitmap = 13
end PhysProof.Interpretability
