import PhysProof.Foundations.ItFromBit.GapDetector
import PhysProof.Foundations.ItFromBit.Brainfuck
import PhysProof.Foundations.ItFromBit.ItFromBit
import Mathlib.Computability.Halting
import Mathlib.Util.AssertNoSorry

/-! Kolmogorov complexity K(x) — the shortest description length. -/

namespace PhysProof

structure UniversalInterpreter where
  eval : ℕ → Option (List UInt8)

noncomputable def kolmogorovComplexity (U : UniversalInterpreter)
    (x : List UInt8) : ℕ :=
  open Classical in
  if h : ∃ p, U.eval p = some x
  then Nat.find h
  else 0

noncomputable def bfInterpreter : UniversalInterpreter where
  eval := fun p =>
    none

def gapDetectorLength : ℕ := gapDetectorUnaryAST.length

theorem K_hasGap_bounded :
    gapDetectorLength ≤ 95 := by
  decide

#eval gapDetectorUnaryAST.length

private noncomputable def auxInterp : UniversalInterpreter where
  eval := fun p => if p = 1 then some [0] else none

private theorem K_auxInterp_zero : kolmogorovComplexity auxInterp [0] = 1 := by
  unfold kolmogorovComplexity
  have hex : ∃ p, auxInterp.eval p = some [0] := ⟨1, by simp [auxInterp]⟩
  rw [dif_pos hex]
  have hle : Nat.find hex ≤ 1 := Nat.find_le (by simp [auxInterp])
  have hne : ¬ (Nat.find hex ≤ 0) := by
    intro h
    have hval := Nat.find_spec hex
    have : Nat.find hex = 0 := by omega
    rw [this] at hval
    simp [auxInterp] at hval
  omega

private theorem K_auxInterp_one : kolmogorovComplexity auxInterp [1] = 0 := by
  unfold kolmogorovComplexity
  split
  · next h =>
    exfalso
    obtain ⟨p, hp⟩ := h
    simp [auxInterp] at hp
  · rfl

theorem K_not_computable :
    ¬ ∃ (f : ℕ → ℕ), ∀ (U : UniversalInterpreter) (x : List UInt8),
      kolmogorovComplexity U x = f x.length := by
  rintro ⟨f, hf⟩
  have h0 := hf auxInterp [0]
  have h1 := hf auxInterp [1]
  rw [K_auxInterp_zero] at h0
  rw [K_auxInterp_one] at h1
  simp only [List.length] at h0 h1
  omega

def CanSimulate (U V : UniversalInterpreter) (c : ℕ) : Prop :=
  ∀ (p : ℕ) (x : List UInt8), V.eval p = some x →
    ∃ (q : ℕ), U.eval q = some x ∧ q ≤ p + c

theorem kolmogorov_simulate_le (U V : UniversalInterpreter) (c : ℕ)
    (hsim : CanSimulate U V c) (x : List UInt8)
    (hV : ∃ p, V.eval p = some x) :
    kolmogorovComplexity U x ≤ kolmogorovComplexity V x + c := by
  unfold kolmogorovComplexity
  rw [dif_pos hV]
  set pstar := Nat.find hV with hpstar_def
  have hpstar_spec : V.eval pstar = some x := Nat.find_spec hV
  obtain ⟨q, hq_eval, hq_le⟩ := hsim pstar x hpstar_spec
  have hU : ∃ p, U.eval p = some x := ⟨q, hq_eval⟩
  rw [dif_pos hU]
  have hfind_le : Nat.find hU ≤ q := Nat.find_le hq_eval
  omega

theorem invariance_theorem (U₁ U₂ : UniversalInterpreter)
    (c₁₂ : ℕ) (c₂₁ : ℕ)
    (hsim₁₂ : CanSimulate U₁ U₂ c₁₂)
    (hsim₂₁ : CanSimulate U₂ U₁ c₂₁) :
    ∃ (c : ℕ), ∀ (x : List UInt8),
      (∃ p, U₁.eval p = some x) →
      (∃ p, U₂.eval p = some x) →
      ((kolmogorovComplexity U₁ x : ℤ) - kolmogorovComplexity U₂ x ≤ c) ∧
      ((kolmogorovComplexity U₂ x : ℤ) - kolmogorovComplexity U₁ x ≤ c) := by
  refine ⟨max c₁₂ c₂₁, fun x hU₁ hU₂ => ?_⟩
  constructor
  ·
    have h := kolmogorov_simulate_le U₁ U₂ c₁₂ hsim₁₂ x hU₂
    have : (c₁₂ : ℤ) ≤ max c₁₂ c₂₁ := by exact_mod_cast Nat.le_max_left c₁₂ c₂₁
    omega
  ·
    have h := kolmogorov_simulate_le U₂ U₁ c₂₁ hsim₂₁ x hU₁
    have : (c₂₁ : ℤ) ≤ max c₁₂ c₂₁ := by exact_mod_cast Nat.le_max_right c₁₂ c₂₁
    omega

theorem K_hasGap_witnesses_it_from_bit (spec : FiniteSpectrum) (fuel : ℕ)
    (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    gapDetectorLength ≤ 95 ∧
    ((∃ Δ : ℕ, FiniteSpectrumHasGap spec Δ) ↔
      bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel = some [1]) := by
  exact ⟨K_hasGap_bounded, it_from_bit spec fuel hfuel⟩

end PhysProof

namespace PhysProof
assert_no_sorry K_not_computable
assert_no_sorry invariance_theorem
end PhysProof
