import PhysProof.Foundations.AlgorithmicInfo.KolmogorovUncomputable
import Mathlib.Data.Fintype.Pigeonhole
import PhysProof.Util.AssertPureKernel

/-! Canonical Bit-Length Kolmogorov Complexity — Promotes `Nat.Partrec.Code` bit-length `K_plain` over unary-index `CanSimulate` via explicit pigeonhole refutation. -/

namespace PhysProof.AlgorithmicInfo

open PhysProof.KolmogorovUncomputable

noncomputable def K_plain (x : ℕ) : ℕ :=
  bitLen (Kc x)

theorem K_plain_zero : K_plain 0 = 0 := by
  simp [K_plain, Kc_zero, bitLen]

theorem K_plain_unbounded (b : ℕ) : ∃ x : ℕ, b < K_plain x :=
  exists_bitLen_Kc_gt b

theorem K_plain_optimal_bitLen (x : ℕ) :
    (∃ e : ℕ, x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0 ∧
      bitLen e = K_plain x) ∧
    (∀ e : ℕ, x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0 →
      K_plain x ≤ bitLen e) :=
  bitLen_Kc_is_min x

def CanSimulateBitLen (U V : UniversalInterpreter) (c : ℕ) : Prop :=
  ∀ (p : ℕ) (x : List UInt8), V.eval p = some x →
    ∃ (q : ℕ), U.eval q = some x ∧ bitLen q ≤ bitLen p + c

def denseByteInterpreter : UniversalInterpreter where
  eval p := some (List.replicate p 0)

def twoWayTaggedInterpreter (V W : UniversalInterpreter) : UniversalInterpreter where
  eval q := if q % 2 = 0 then V.eval (q / 2) else W.eval (q / 2)

theorem tagged_interpreter_simulates_bitLen (V W : UniversalInterpreter) :
    CanSimulateBitLen (twoWayTaggedInterpreter V W) V 1 := by
  intro p x hp
  refine ⟨2 * p, ?_, ?_⟩
  · simp [twoWayTaggedInterpreter, hp]
  · unfold bitLen
    have hle : 2 * p + 1 ≤ 2 * (p + 1) := by omega
    have hmono : Nat.log 2 (2 * p + 1) ≤ Nat.log 2 (2 * (p + 1)) :=
      Nat.log_mono_right hle
    have hmul : Nat.log 2 (2 * (p + 1)) = Nat.log 2 (p + 1) + 1 := by
      rw [mul_comm 2 (p + 1)]
      exact Nat.log_mul_base (by omega) (by omega)
    omega

def distinctHighByteInterpreter : UniversalInterpreter where
  eval _ := none

theorem unary_canSimulate_refuted_on_multiplexed_universal_pair :
    ¬ CanSimulate
        (twoWayTaggedInterpreter denseByteInterpreter distinctHighByteInterpreter)
        denseByteInterpreter
        100 := by
  intro hsim
  have hmem : ∀ i : Fin 256,
      ∃ q : Fin 356,
        (twoWayTaggedInterpreter denseByteInterpreter distinctHighByteInterpreter).eval q.1 =
          some (List.replicate i.1 0) := by
    intro i
    obtain ⟨q, hq, hq_le⟩ := hsim i.1 (List.replicate i.1 0) rfl
    exact ⟨⟨q, by omega⟩, hq⟩
  choose f hf using hmem
  have heven : ∀ i : Fin 256, (f i).1 = 2 * i.1 := by
    intro i
    have hq := hf i
    unfold twoWayTaggedInterpreter at hq
    by_cases hmod : (f i).1 % 2 = 0
    · simp only [hmod, ↓reduceIte, denseByteInterpreter, Option.some.injEq] at hq
      have hlen := congrArg List.length hq
      simp only [List.length_replicate] at hlen
      omega
    · simp only [hmod, ↓reduceIte, distinctHighByteInterpreter] at hq
      nomatch hq
  let i0 : Fin 256 := ⟨200, by omega⟩
  have hbad : (f i0).1 < 356 := (f i0).2
  have hval : (f i0).1 = 2 * 200 := heven i0
  omega

assert_pure_kernel K_plain_zero
assert_pure_kernel K_plain_unbounded
assert_pure_kernel K_plain_optimal_bitLen
assert_pure_kernel tagged_interpreter_simulates_bitLen
assert_pure_kernel unary_canSimulate_refuted_on_multiplexed_universal_pair

end PhysProof.AlgorithmicInfo
