import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.PhysProof
import PhysProof.Foundations.ItFromBit.GapCorrectness
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS · rich A1 witness (real BF gap detector wired in) — `Alphabetizer`, plus the `NonDegenerate`/`A1Rich` predicates that make the stub/intended witness distinction. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem

def byteToChar (b : UInt8) : Char := Char.ofNat b.toNat

def charToByte (c : Char) : UInt8 := UInt8.ofNat c.toNat

def decodeProgram (code : List UInt8) : Option (List BFInstruction) :=
  bfParse (String.ofList (code.map byteToChar))

def bfFuelPolicy (input : List UInt8) : Nat := input.length * 25 + 1200

def bfInterp (code input : List UInt8) : List UInt8 :=
  ((decodeProgram code).bind fun prog =>
    bfRunOnInput prog input (bfFuelPolicy input)).getD []

def gapCode : List UInt8 := gapDetectorUnaryStr.toList.map charToByte

def gapOutput (spec : FiniteSpectrum) : List UInt8 :=
  [if hasGap spec then 1 else 0]

theorem decodeProgram_gapCode :
    decodeProgram gapCode = some gapDetectorUnaryAST := by
  decide +kernel

theorem bfInterp_gapCode_closure (spec : FiniteSpectrum) :
    bfInterp gapCode (encodeUnary spec) = gapOutput spec := by
  have hrun := gapDetectorUnary_correct spec (bfFuelPolicy (encodeUnary spec))
    (by unfold bfFuelPolicy; exact le_rfl)
  unfold bfInterp
  rw [decodeProgram_gapCode]
  show (bfRunOnInput gapDetectorUnaryAST (encodeUnary spec)
    (bfFuelPolicy (encodeUnary spec))).getD [] = gapOutput spec
  rw [hrun]
  rfl

def NonDegenerate (S : PhysicalAwareSystem) : Prop :=
  (∃ p q : S.P.state, S.f.f p ≠ S.f.f q) ∧
  (∃ c₀ c₁ x : List S.A.sym, S.f.interp c₀ x ≠ S.f.interp c₁ x)

def A1Rich (S : PhysicalAwareSystem) : Prop :=
  PhysicalAwareSystem.AlphabetizationClosure S ∧ NonDegenerate S

theorem A1Rich.toClosure {S : PhysicalAwareSystem} (h : A1Rich S) :
    PhysicalAwareSystem.AlphabetizationClosure S := h.1

theorem not_nonDegenerate_of_constant_f (S : PhysicalAwareSystem)
    (hf : ∀ p q : S.P.state, S.f.f p = S.f.f q) : ¬ NonDegenerate S := by
  rintro ⟨⟨p, q, hpq⟩, -⟩
  exact hpq (hf p q)

theorem stub_not_nonDegenerate : ¬ NonDegenerate physproofSystem :=
  not_nonDegenerate_of_constant_f _ (fun _ _ => rfl)

theorem stub_fails_A1Rich : ¬ A1Rich physproofSystem :=
  fun h => stub_not_nonDegenerate h.2

def probeInput : List UInt8 := encodeUnary [0, 2]

theorem gapOutput_nonconstant : gapOutput [0, 2] ≠ gapOutput [0] := by
  decide

theorem bfInterp_empty_probe : bfInterp [] probeInput = [] := by
  decide +kernel

theorem bfInterp_gapCode_probe : bfInterp gapCode probeInput = [1] := by
  have h := bfInterp_gapCode_closure [0, 2]
  rw [show gapOutput [0, 2] = [1] from by decide] at h
  exact h

theorem bfInterp_two_distinct_codes :
    bfInterp gapCode probeInput ≠ bfInterp [] probeInput := by
  rw [bfInterp_gapCode_probe, bfInterp_empty_probe]
  decide

def bfSubstrate : PhysicalSystem where
  state := FiniteSpectrum
  evolution := id
  temperature := 295

def bfAlphabet : DiscreteAlphabet where
  sym := UInt8
  decEq := inferInstance

def bfAlphabetizer : Alphabetizer bfSubstrate bfAlphabet where
  interp := bfInterp
  enc := encodeUnary
  f := gapOutput

theorem bfAlphabetizer_closure :
    ∃ code : List UInt8, ∀ spec : FiniteSpectrum,
      bfAlphabetizer.interp code (bfAlphabetizer.enc spec) =
        bfAlphabetizer.f spec :=
  ⟨gapCode, bfInterp_gapCode_closure⟩

def srtDiagonal (c : List UInt8) : List UInt8 :=
  if bfInterp c probeInput = [] then gapCode else []

theorem bf_unrestrictedSRT_false :
    ¬ ∀ F : List UInt8 → List UInt8,
        ∃ c : List UInt8, ∀ input : List UInt8,
          bfInterp c input = bfInterp (F c) input := by
  intro hall
  obtain ⟨c, hc⟩ := hall srtDiagonal
  have h := hc probeInput
  by_cases hce : bfInterp c probeInput = []
  · have hFc : srtDiagonal c = gapCode := by unfold srtDiagonal; rw [if_pos hce]
    rw [hFc, bfInterp_gapCode_probe, hce] at h
    exact absurd h (by decide)
  · have hFc : srtDiagonal c = [] := by unfold srtDiagonal; rw [if_neg hce]
    rw [hFc, bfInterp_empty_probe] at h
    exact hce h

example : hasGap [0, 2] = true := by decide
example : hasGap [0] = false := by decide
example : gapCode.length = 102 := by decide
example : bfInterp gapCode (encodeUnary [0, 5, 7]) = [1] := by
  rw [bfInterp_gapCode_closure [0, 5, 7]]
  decide

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry decodeProgram_gapCode
assert_no_sorry bfInterp_gapCode_closure
assert_no_sorry stub_not_nonDegenerate
assert_no_sorry stub_fails_A1Rich
assert_no_sorry gapOutput_nonconstant
assert_no_sorry bfInterp_empty_probe
assert_no_sorry bfInterp_gapCode_probe
assert_no_sorry bfInterp_two_distinct_codes
assert_no_sorry bfAlphabetizer_closure
assert_no_sorry bf_unrestrictedSRT_false
assert_no_sorry not_nonDegenerate_of_constant_f
assert_pure_kernel stub_not_nonDegenerate
assert_pure_kernel stub_fails_A1Rich
assert_pure_kernel not_nonDegenerate_of_constant_f
assert_pure_kernel gapOutput_nonconstant
assert_pure_kernel decodeProgram_gapCode
assert_pure_kernel bfInterp_empty_probe
end PhysProof.Awareness
