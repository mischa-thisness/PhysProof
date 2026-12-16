import PhysProof.Foundations.Complexity.CellProbeCleanRoom0
import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge
import PhysProof.Wheeler.Reversibility
import PhysProof.Wheeler.InformationReduction
import PhysProof.Foundations.QuantumCrypto.TwoUniversalHash
import PhysProof.Foundations.QuantumCrypto.ClassicalLHL
import PhysProof.Foundations.Complexity.PhysicalSearchBudget
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Util.AssertNoSorry

/-! Space-Bounded Cell-Probe Thermodynamics — Landauer telescoping & cosmic headroom. -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo

open Finset InformationTheory PhysProof.CanonicalFeedback PhysProof.LandauerErasure
open PhysProof.LandauerSiliconBridge PhysProof.Foundations.QuantumCrypto PhysProof.Complexity
open PhysProof.Complexity.CellProbeCleanRoom0 PhysProof.ZeroAxiomKit
open PhysProof.Wheeler PhysProofSoC.LandauerTile PhysProofISA.ItsCrypto
open PhysProof.InformationTheory.ItsCryptoBridge
open scoped BigOperators

abbrev BitMem (S w : ℕ) : Type := Fin S → BitReg w

def bitWeight (b : Bool) : ℕ := if b then 1 else 0

def bitToggleNat (old new : Bool) : ℕ := if old ≠ new then 1 else 0

def bitEraseNat (old new : Bool) : ℕ := if old = true ∧ new = false then 1 else 0

theorem bitToggleNat_add_weight (old new : Bool) :
    bitToggleNat old new + bitWeight old = 2 * bitEraseNat old new + bitWeight new := by
  cases old <;> cases new <;> decide

def regWeight {w : ℕ} (r : BitReg w) : ℕ :=
  ∑ j : Fin w, bitWeight (r j)

def regBitToggles {w : ℕ} (r₁ r₂ : BitReg w) : ℕ :=
  ∑ j : Fin w, bitToggleNat (r₁ j) (r₂ j)

def regBitErasures {w : ℕ} (r₁ r₂ : BitReg w) : ℕ :=
  ∑ j : Fin w, bitEraseNat (r₁ j) (r₂ j)

theorem regWeight_le {w : ℕ} (r : BitReg w) : regWeight r ≤ w := by
  unfold regWeight
  calc ∑ j : Fin w, bitWeight (r j)
      ≤ ∑ _j : Fin w, 1 := Finset.sum_le_sum fun j _ => by cases r j <;> decide
    _ = w := by simp

theorem regBitToggles_add_weight {w : ℕ} (r₁ r₂ : BitReg w) :
    regBitToggles r₁ r₂ + regWeight r₁ = 2 * regBitErasures r₁ r₂ + regWeight r₂ := by
  unfold regBitToggles regWeight regBitErasures
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => bitToggleNat_add_weight (r₁ j) (r₂ j)

theorem one_le_regBitToggles_of_ne {w : ℕ} {r₁ r₂ : BitReg w} (hne : r₁ ≠ r₂) :
    1 ≤ regBitToggles r₁ r₂ := by
  have hex : ∃ j : Fin w, r₁ j ≠ r₂ j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hex
  have hmem : j ∈ (Finset.univ : Finset (Fin w)) := Finset.mem_univ j
  have hle := Finset.single_le_sum (f := fun i : Fin w => bitToggleNat (r₁ i) (r₂ i))
    (fun _ _ => Nat.zero_le _) hmem
  have h1 : bitToggleNat (r₁ j) (r₂ j) = 1 := by simp [bitToggleNat, hj]
  unfold regBitToggles
  omega

def wordChanges {S w : ℕ} (m₁ m₂ : BitMem S w) : ℕ :=
  (Finset.univ.filter fun i : Fin S => m₁ i ≠ m₂ i).card

def memWeight {S w : ℕ} (m : BitMem S w) : ℕ :=
  ∑ i : Fin S, regWeight (m i)

def memBitToggles {S w : ℕ} (m₁ m₂ : BitMem S w) : ℕ :=
  ∑ i : Fin S, regBitToggles (m₁ i) (m₂ i)

def memBitErasures {S w : ℕ} (m₁ m₂ : BitMem S w) : ℕ :=
  ∑ i : Fin S, regBitErasures (m₁ i) (m₂ i)

theorem memWeight_le {S w : ℕ} (m : BitMem S w) : memWeight m ≤ S * w := by
  unfold memWeight
  calc ∑ i : Fin S, regWeight (m i)
      ≤ ∑ _i : Fin S, w := Finset.sum_le_sum fun i _ => regWeight_le (m i)
    _ = S * w := by simp

theorem wordChanges_le_bitToggles {S w : ℕ} (m₁ m₂ : BitMem S w) :
    wordChanges m₁ m₂ ≤ memBitToggles m₁ m₂ := by
  unfold wordChanges memBitToggles
  calc (Finset.univ.filter fun i : Fin S => m₁ i ≠ m₂ i).card
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin S => m₁ i ≠ m₂ i), 1 := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin S => m₁ i ≠ m₂ i), regBitToggles (m₁ i) (m₂ i) :=
        Finset.sum_le_sum fun i hi => one_le_regBitToggles_of_ne (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin S, regBitToggles (m₁ i) (m₂ i) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem memBitToggles_add_weight {S w : ℕ} (m₁ m₂ : BitMem S w) :
    memBitToggles m₁ m₂ + memWeight m₁ = 2 * memBitErasures m₁ m₂ + memWeight m₂ := by
  unfold memBitToggles memWeight memBitErasures
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => regBitToggles_add_weight (m₁ i) (m₂ i)

def traceWordChanges {S w : ℕ} : BitMem S w → List (BitMem S w) → ℕ
  | _, [] => 0
  | m₀, m₁ :: rest => wordChanges m₀ m₁ + traceWordChanges m₁ rest

def traceBitToggles {S w : ℕ} : BitMem S w → List (BitMem S w) → ℕ
  | _, [] => 0
  | m₀, m₁ :: rest => memBitToggles m₀ m₁ + traceBitToggles m₁ rest

def traceBitErasures {S w : ℕ} : BitMem S w → List (BitMem S w) → ℕ
  | _, [] => 0
  | m₀, m₁ :: rest => memBitErasures m₀ m₁ + traceBitErasures m₁ rest

def traceLast {α : Type} : α → List α → α
  | x, [] => x
  | _, y :: rest => traceLast y rest

theorem traceWordChanges_le_traceBitToggles {S w : ℕ} :
    ∀ (m₀ : BitMem S w) (rest : List (BitMem S w)),
      traceWordChanges m₀ rest ≤ traceBitToggles m₀ rest
  | _, [] => le_rfl
  | m₀, m₁ :: rest =>
    Nat.add_le_add (wordChanges_le_bitToggles m₀ m₁) (traceWordChanges_le_traceBitToggles m₁ rest)

theorem traceBitToggles_add_weight {S w : ℕ} :
    ∀ (m₀ : BitMem S w) (rest : List (BitMem S w)),
      traceBitToggles m₀ rest + memWeight m₀ =
        2 * traceBitErasures m₀ rest + memWeight (traceLast m₀ rest)
  | _, [] => by simp [traceBitToggles, traceBitErasures, traceLast]
  | m₀, m₁ :: rest => by
    simp only [traceBitToggles, traceBitErasures, traceLast]
    have hstep := memBitToggles_add_weight m₀ m₁
    have hrest := traceBitToggles_add_weight m₁ rest
    omega

theorem traceWordChanges_telescoping {S w : ℕ} (m₀ : BitMem S w) (rest : List (BitMem S w)) :
    traceWordChanges m₀ rest ≤ traceBitToggles m₀ rest ∧
    traceBitToggles m₀ rest ≤ 2 * traceBitErasures m₀ rest + S * w := by
  refine ⟨traceWordChanges_le_traceBitToggles m₀ rest, ?_⟩
  have htel := traceBitToggles_add_weight m₀ rest
  have hcap := memWeight_le (traceLast m₀ rest)
  omega

abbrev WordMem64 (S : ℕ) : Type := Fin S → BitVec 64

def bvToReg (x : BitVec 64) : BitReg 64 := fun i => x.getLsbD i.val

theorem popcount64_eq_regWeight (x : BitVec 64) :
    popcount64 x = regWeight (bvToReg x) := by
  rw [popcount64_eq_card_lsb]
  unfold regWeight bvToReg bitWeight
  rw [← Finset.sum_filter (p := fun i : Fin 64 => x.getLsbD i.val = true) (f := fun _ => 1)]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]

theorem bitToggles_eq_regBitToggles (old new : BitVec 64) :
    bitToggles old new = regBitToggles (bvToReg old) (bvToReg new) := by
  rw [bitToggles_eq_card_toggledLanes]
  unfold toggledLanes regBitToggles bvToReg bitToggleNat
  rw [← Finset.sum_filter (p := fun i : Fin 64 => old.getLsbD i.val ≠ new.getLsbD i.val)
    (f := fun _ => 1)]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor]
  cases old.getLsbD i.val <;> cases new.getLsbD i.val <;> simp

theorem bitErasures_eq_regBitErasures (old new : BitVec 64) :
    bitErasures old new = regBitErasures (bvToReg old) (bvToReg new) := by
  rw [bitErasures_eq_card_erasedLanes]
  unfold erasedLanes regBitErasures bvToReg bitEraseNat
  rw [← Finset.sum_filter (p := fun i : Fin 64 => old.getLsbD i.val = true ∧ new.getLsbD i.val = false)
    (f := fun _ => 1)]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
    i.isLt, decide_true, Bool.true_and]
  cases old.getLsbD i.val <;> cases new.getLsbD i.val <;> simp

theorem bvToReg_injective : Function.Injective bvToReg := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact congrFun h ⟨i, hi⟩

def mem64WordChanges {S : ℕ} (m₁ m₂ : WordMem64 S) : ℕ :=
  (Finset.univ.filter fun i : Fin S => m₁ i ≠ m₂ i).card

def mem64BitToggles {S : ℕ} (m₁ m₂ : WordMem64 S) : ℕ :=
  ∑ i : Fin S, bitToggles (m₁ i) (m₂ i)

def mem64BitErasures {S : ℕ} (m₁ m₂ : WordMem64 S) : ℕ :=
  ∑ i : Fin S, bitErasures (m₁ i) (m₂ i)

def trace64WordChanges {S : ℕ} : WordMem64 S → List (WordMem64 S) → ℕ
  | _, [] => 0
  | m₀, m₁ :: rest => mem64WordChanges m₀ m₁ + trace64WordChanges m₁ rest

def trace64BitToggles {S : ℕ} : WordMem64 S → List (WordMem64 S) → ℕ
  | _, [] => 0
  | m₀, m₁ :: rest => mem64BitToggles m₀ m₁ + trace64BitToggles m₁ rest

def trace64BitErasures {S : ℕ} : WordMem64 S → List (WordMem64 S) → ℕ
  | _, [] => 0
  | m₀, m₁ :: rest => mem64BitErasures m₀ m₁ + trace64BitErasures m₁ rest

def mem64ToBitMem {S : ℕ} (m : WordMem64 S) : BitMem S 64 := fun i => bvToReg (m i)

theorem mem64WordChanges_eq_wordChanges {S : ℕ} (m₁ m₂ : WordMem64 S) :
    mem64WordChanges m₁ m₂ = wordChanges (mem64ToBitMem m₁) (mem64ToBitMem m₂) := by
  unfold mem64WordChanges wordChanges mem64ToBitMem
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h heq => h (bvToReg_injective heq), fun h heq => h (congrArg bvToReg heq)⟩

theorem mem64BitToggles_eq_memBitToggles {S : ℕ} (m₁ m₂ : WordMem64 S) :
    mem64BitToggles m₁ m₂ = memBitToggles (mem64ToBitMem m₁) (mem64ToBitMem m₂) := by
  unfold mem64BitToggles memBitToggles mem64ToBitMem
  refine Finset.sum_congr rfl fun i _ => bitToggles_eq_regBitToggles (m₁ i) (m₂ i)

theorem mem64BitErasures_eq_memBitErasures {S : ℕ} (m₁ m₂ : WordMem64 S) :
    mem64BitErasures m₁ m₂ = memBitErasures (mem64ToBitMem m₁) (mem64ToBitMem m₂) := by
  unfold mem64BitErasures memBitErasures mem64ToBitMem
  refine Finset.sum_congr rfl fun i _ => bitErasures_eq_regBitErasures (m₁ i) (m₂ i)

theorem trace64WordChanges_eq {S : ℕ} :
    ∀ (m₀ : WordMem64 S) (rest : List (WordMem64 S)),
      trace64WordChanges m₀ rest = traceWordChanges (mem64ToBitMem m₀) (rest.map mem64ToBitMem)
  | _, [] => rfl
  | m₀, m₁ :: rest => by
    simp only [trace64WordChanges, traceWordChanges, List.map_cons]
    rw [mem64WordChanges_eq_wordChanges, trace64WordChanges_eq m₁ rest]

theorem trace64BitToggles_eq {S : ℕ} :
    ∀ (m₀ : WordMem64 S) (rest : List (WordMem64 S)),
      trace64BitToggles m₀ rest = traceBitToggles (mem64ToBitMem m₀) (rest.map mem64ToBitMem)
  | _, [] => rfl
  | m₀, m₁ :: rest => by
    simp only [trace64BitToggles, traceBitToggles, List.map_cons]
    rw [mem64BitToggles_eq_memBitToggles, trace64BitToggles_eq m₁ rest]

theorem trace64BitErasures_eq {S : ℕ} :
    ∀ (m₀ : WordMem64 S) (rest : List (WordMem64 S)),
      trace64BitErasures m₀ rest = traceBitErasures (mem64ToBitMem m₀) (rest.map mem64ToBitMem)
  | _, [] => rfl
  | m₀, m₁ :: rest => by
    simp only [trace64BitErasures, traceBitErasures, List.map_cons]
    rw [mem64BitErasures_eq_memBitErasures, trace64BitErasures_eq m₁ rest]

theorem trace64WordChanges_telescoping {S : ℕ} (m₀ : WordMem64 S) (rest : List (WordMem64 S)) :
    trace64WordChanges m₀ rest ≤ trace64BitToggles m₀ rest ∧
    trace64BitToggles m₀ rest ≤ 2 * trace64BitErasures m₀ rest + 64 * S := by
  rw [trace64WordChanges_eq, trace64BitToggles_eq, trace64BitErasures_eq]
  have h := traceWordChanges_telescoping (mem64ToBitMem m₀) (rest.map mem64ToBitMem)
  simpa [Nat.mul_comm] using h

def stepBankBathHeat {S : ℕ} {B : Type} [Fintype B]
    (E : B → ℝ) (U : Fin S → Fin 64 → (Bool × B) ≃ (Bool × B))
    (m₁ m₂ : WordMem64 S) (q : FinDist B) : ℝ :=
  ∑ i : Fin S, registerBathHeat E (U i) (m₁ i) (m₂ i) q

def traceBankBathHeat {S : ℕ} {B : Type} [Fintype B]
    (E : B → ℝ) :
    List (Fin S → Fin 64 → (Bool × B) ≃ (Bool × B)) →
      WordMem64 S → List (WordMem64 S) → FinDist B → ℝ
  | [], _, _, _ => 0
  | _, _, [], _ => 0
  | U :: Us, m₀, m₁ :: rest, q =>
      stepBankBathHeat E U m₀ m₁ q + traceBankBathHeat E Us m₁ rest q

private theorem binEntropy_half_eq_log_two : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

theorem stepBank_landauer_erasure_bound {S : ℕ} {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ) (m₁ m₂ : WordMem64 S)
    (U : Fin S → Fin 64 → (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hIdle : ∀ i : Fin S, ∀ lane : Fin 64,
      lane ∉ erasedLanes (m₁ i) (m₂ i) → U i lane = Equiv.refl (Bool × B))
    (hErr : ∀ i : Fin S, ∀ lane ∈ erasedLanes (m₁ i) (m₂ i),
      erasureError (U i lane) fairCoin (gibbs β E) ≤ ε) :
    stepBankBathHeat E U m₁ m₂ (gibbs β E) ≥
      (mem64BitErasures m₁ m₂ : ℝ) * ((Real.log 2 - Real.binEntropy ε) / β) := by
  unfold stepBankBathHeat mem64BitErasures
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := register_landauer_erasure_bound β E (m₁ i) (m₂ i) (U i) ε hε (hIdle i) (hErr i)
  rw [mul_div_assoc', div_le_iff₀ hβ]
  linarith

theorem traceBank_landauer_erasure_bound {S : ℕ} {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ) (ε : ℝ) (hε : ε ≤ 1 / 2) :
    ∀ (Us : List (Fin S → Fin 64 → (Bool × B) ≃ (Bool × B)))
      (m₀ : WordMem64 S) (rest : List (WordMem64 S)),
      Us.length = rest.length →
      (∀ (k : ℕ) (hUs : k < Us.length) (hR : k < rest.length),
        let prev := if k = 0 then m₀ else rest[k - 1]'(by omega)
        let curr := rest[k]'hR
        (∀ i : Fin S, ∀ lane : Fin 64,
          lane ∉ erasedLanes (prev i) (curr i) → (Us[k]'hUs) i lane = Equiv.refl (Bool × B)) ∧
        (∀ i : Fin S, ∀ lane ∈ erasedLanes (prev i) (curr i),
          erasureError ((Us[k]'hUs) i lane) fairCoin (gibbs β E) ≤ ε)) →
      traceBankBathHeat E Us m₀ rest (gibbs β E) ≥
        (trace64BitErasures m₀ rest : ℝ) * ((Real.log 2 - Real.binEntropy ε) / β)
  | [], _, [], _, _ => by simp [traceBankBathHeat, trace64BitErasures]
  | [], _, _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _, [], hlen, _ => by simp at hlen
  | U :: Us, m₀, m₁ :: rest, hlen, hsteps => by
    simp only [traceBankBathHeat, trace64BitErasures, Nat.cast_add, add_mul]
    have h0 := hsteps 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [↓reduceIte, List.getElem_cons_zero] at h0
    have hstep0 := stepBank_landauer_erasure_bound β hβ E m₀ m₁ U ε hε h0.1 h0.2
    have hlen' : Us.length = rest.length := Nat.succ.inj hlen
    have hsteps' : ∀ (k : ℕ) (hUs : k < Us.length) (hR : k < rest.length),
        let prev := if k = 0 then m₁ else rest[k - 1]'(by omega)
        let curr := rest[k]'hR
        (∀ i : Fin S, ∀ lane : Fin 64,
          lane ∉ erasedLanes (prev i) (curr i) → (Us[k]'hUs) i lane = Equiv.refl (Bool × B)) ∧
        (∀ i : Fin S, ∀ lane ∈ erasedLanes (prev i) (curr i),
          erasureError ((Us[k]'hUs) i lane) fairCoin (gibbs β E) ≤ ε) := by
      intro k hUs hR
      have hk := hsteps (k + 1) (Nat.succ_lt_succ hUs) (Nat.succ_lt_succ hR)
      dsimp only at hk ⊢
      have hprev : (if k + 1 = 0 then m₀ else (m₁ :: rest)[k + 1 - 1]'(by simp only [List.length_cons]; omega)) =
          (if k = 0 then m₁ else rest[k - 1]'(by omega)) := by
        cases k <;> rfl
      rw [hprev] at hk
      exact hk
    have htail := traceBank_landauer_erasure_bound β hβ E ε hε Us m₁ rest hlen' hsteps'
    linarith

theorem traceBank_wordChanges_landauer_floor {S : ℕ} {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (Us : List (Fin S → Fin 64 → (Bool × B) ≃ (Bool × B)))
    (m₀ : WordMem64 S) (rest : List (WordMem64 S))
    (hlen : Us.length = rest.length)
    (hsteps : ∀ (k : ℕ) (hUs : k < Us.length) (hR : k < rest.length),
      let prev := if k = 0 then m₀ else rest[k - 1]'(by omega)
      let curr := rest[k]'hR
      (∀ i : Fin S, ∀ lane : Fin 64,
        lane ∉ erasedLanes (prev i) (curr i) → (Us[k]'hUs) i lane = Equiv.refl (Bool × B)) ∧
      (∀ i : Fin S, ∀ lane ∈ erasedLanes (prev i) (curr i),
        erasureError ((Us[k]'hUs) i lane) fairCoin (gibbs β E) ≤ ε)) :
    traceBankBathHeat E Us m₀ rest (gibbs β E) ≥
      (((trace64WordChanges m₀ rest : ℝ) - (64 * S : ℝ)) / 2) *
        ((Real.log 2 - Real.binEntropy ε) / β) := by
  have hheat := traceBank_landauer_erasure_bound β hβ E ε hε Us m₀ rest hlen hsteps
  have htel := trace64WordChanges_telescoping m₀ rest
  have hcomb : trace64WordChanges m₀ rest ≤ 2 * trace64BitErasures m₀ rest + 64 * S :=
    le_trans htel.1 htel.2
  have hcombR : ((trace64WordChanges m₀ rest : ℝ) - (64 * S : ℝ)) / 2 ≤
      (trace64BitErasures m₀ rest : ℝ) := by
    have hnat : (trace64WordChanges m₀ rest : ℝ) ≤
        2 * (trace64BitErasures m₀ rest : ℝ) + (64 * S : ℝ) := by
      exact_mod_cast hcomb
    linarith
  have hbin : Real.binEntropy ε ≤ Real.log 2 := by
    rw [← binEntropy_half_eq_log_two]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hε0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hε
  have hcoeff : 0 ≤ (Real.log 2 - Real.binEntropy ε) / β :=
    div_nonneg (by linarith) hβ.le
  have hmul := mul_le_mul_of_nonneg_right hcombR hcoeff
  linarith

def mem64ToMem0 {S : ℕ} (m : WordMem64 S) : Mem0 S (2 ^ 64) :=
  fun i => ⟨(m i).toNat, (m i).isLt⟩

theorem mem64ToMem0_eq_iff {S : ℕ} (m₁ m₂ : WordMem64 S) (i : Fin S) :
    mem64ToMem0 m₁ i = mem64ToMem0 m₂ i ↔ m₁ i = m₂ i := by
  constructor
  · intro h
    exact BitVec.eq_of_toNat_eq (congrArg Fin.val h)
  · intro h
    exact Fin.ext (congrArg BitVec.toNat h)

private theorem cellChangesGo0_mem64_eq {S : ℕ} (m₁ m₂ : WordMem64 S) :
    ∀ (k : ℕ) (hk : k ≤ S),
      cellChangesGo0 (mem64ToMem0 m₁) (mem64ToMem0 m₂) k hk =
        (Finset.univ.filter fun i : Fin S => i.val < k ∧ m₁ i ≠ m₂ i).card
  | 0, _ => by
    simp [cellChangesGo0]
  | k' + 1, hk => by
    have ih := cellChangesGo0_mem64_eq m₁ m₂ k' (Nat.le_of_succ_le hk)
    have hsplit :
        (Finset.univ.filter fun i : Fin S => i.val < k' + 1 ∧ m₁ i ≠ m₂ i) =
          (if m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩ then {⟨k', hk⟩} else ∅) ∪
            (Finset.univ.filter fun i : Fin S => i.val < k' ∧ m₁ i ≠ m₂ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hne : m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩
      · rw [show (if m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩ then ({⟨k', hk⟩} : Finset (Fin S)) else ∅) =
            {⟨k', hk⟩} from ite_eq_left_of_eq_true _ _ (eq_true hne)]
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr ⟨hlt', hi⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt', hi⟩)
          · exact ⟨Nat.lt_succ_self k', hne⟩
          · exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
      · rw [show (if m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩ then ({⟨k', hk⟩} : Finset (Fin S)) else ∅) =
            ∅ from ite_eq_right_of_eq_false _ _ (eq_false hne)]
        simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨hlt', hi⟩
          · exfalso
            have hfin : i = ⟨k', hk⟩ := Fin.ext heq
            exact hne (hfin ▸ hi)
        · rintro ⟨hlt', hi⟩
          exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
    have hdisj : Disjoint
        (if m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩ then ({⟨k', hk⟩} : Finset (Fin S)) else ∅)
        (Finset.univ.filter fun i : Fin S => i.val < k' ∧ m₁ i ≠ m₂ i) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      by_cases hne : m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩
      · rw [show (if m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩ then ({⟨k', hk⟩} : Finset (Fin S)) else ∅) =
            {⟨k', hk⟩} from ite_eq_left_of_eq_true _ _ (eq_true hne)] at hi1
        simp only [Finset.mem_singleton] at hi1
        subst hi1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi2
        exact Nat.lt_irrefl k' hi2.1
      · rw [show (if m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩ then ({⟨k', hk⟩} : Finset (Fin S)) else ∅) =
            ∅ from ite_eq_right_of_eq_false _ _ (eq_false hne)] at hi1
        exact Finset.notMem_empty i hi1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    unfold cellChangesGo0
    rw [ih]
    cases hfe : finEq (mem64ToMem0 m₁ ⟨k', hk⟩) (mem64ToMem0 m₂ ⟨k', hk⟩) with
    | true =>
      have heq : m₁ ⟨k', hk⟩ = m₂ ⟨k', hk⟩ :=
        (mem64ToMem0_eq_iff m₁ m₂ ⟨k', hk⟩).mp ((finEq_iff_eq _ _).mp hfe)
      simp [heq]
    | false =>
      have hne : m₁ ⟨k', hk⟩ ≠ m₂ ⟨k', hk⟩ := by
        intro heq
        have ht := (finEq_iff_eq _ _).mpr ((mem64ToMem0_eq_iff m₁ m₂ ⟨k', hk⟩).mpr heq)
        rw [hfe] at ht
        cases ht
      simp [hne]

theorem cellChanges0_mem64_eq {S : ℕ} (m₁ m₂ : WordMem64 S) :
    cellChanges0 (mem64ToMem0 m₁) (mem64ToMem0 m₂) = mem64WordChanges m₁ m₂ := by
  unfold cellChanges0 mem64WordChanges
  rw [cellChangesGo0_mem64_eq m₁ m₂ S (Nat.le_refl S)]
  congr 1
  ext i
  simp

theorem traceCellChangesFrom0_mem64_eq {S : ℕ} :
    ∀ (m₀ : WordMem64 S) (rest : List (WordMem64 S)),
      traceCellChangesFrom0 (mem64ToMem0 m₀) (rest.map mem64ToMem0) =
        trace64WordChanges m₀ rest
  | _, [] => rfl
  | m₀, m₁ :: rest => by
    simp only [List.map_cons, traceCellChangesFrom0, trace64WordChanges]
    rw [cellChanges0_mem64_eq, traceCellChangesFrom0_mem64_eq m₁ rest]

theorem cellProbe_epoch_flips_force_wordChanges {U S : ℕ}
    (q : OneProbeScheme0 U S (2 ^ 64))
    (m₀ : WordMem64 S) (rest : List (WordMem64 S))
    (hflips : EpochFlipsFrom0 q (mem64ToMem0 m₀) (rest.map mem64ToMem0)) :
    rest.length ≤ trace64WordChanges m₀ rest ∧
    trace64WordChanges m₀ rest ≤ trace64BitToggles m₀ rest ∧
    trace64BitToggles m₀ rest ≤ 2 * trace64BitErasures m₀ rest + 64 * S := by
  have hep := oneProbe_trace_cellChanges_ge_epochs q (rest.map mem64ToMem0) (mem64ToMem0 m₀) hflips
  rw [List.length_map, traceCellChangesFrom0_mem64_eq] at hep
  have htel := trace64WordChanges_telescoping m₀ rest
  exact ⟨hep, htel.1, htel.2⟩

theorem cellProbe_epoch_flips_force_landauer_floor {U S : ℕ} {B : Type}
    [Fintype B] [Nonempty B]
    (q : OneProbeScheme0 U S (2 ^ 64))
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (Us : List (Fin S → Fin 64 → (Bool × B) ≃ (Bool × B)))
    (m₀ : WordMem64 S) (rest : List (WordMem64 S))
    (hflips : EpochFlipsFrom0 q (mem64ToMem0 m₀) (rest.map mem64ToMem0))
    (hlen : Us.length = rest.length)
    (hsteps : ∀ (k : ℕ) (hUs : k < Us.length) (hR : k < rest.length),
      let prev := if k = 0 then m₀ else rest[k - 1]'(by omega)
      let curr := rest[k]'hR
      (∀ i : Fin S, ∀ lane : Fin 64,
        lane ∉ erasedLanes (prev i) (curr i) → (Us[k]'hUs) i lane = Equiv.refl (Bool × B)) ∧
      (∀ i : Fin S, ∀ lane ∈ erasedLanes (prev i) (curr i),
        erasureError ((Us[k]'hUs) i lane) fairCoin (gibbs β E) ≤ ε)) :
    rest.length ≤ trace64WordChanges m₀ rest ∧
    traceBankBathHeat E Us m₀ rest (gibbs β E) ≥
      (((rest.length : ℝ) - (64 * S : ℝ)) / 2) * ((Real.log 2 - Real.binEntropy ε) / β) := by
  have hwc := (cellProbe_epoch_flips_force_wordChanges q m₀ rest hflips).1
  have hfl := traceBank_wordChanges_landauer_floor β hβ E ε hε0 hε Us m₀ rest hlen hsteps
  have hbin : Real.binEntropy ε ≤ Real.log 2 := by
    rw [← binEntropy_half_eq_log_two]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hε0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hε
  have hcoeff : 0 ≤ (Real.log 2 - Real.binEntropy ε) / β :=
    div_nonneg (by linarith) hβ.le
  have hwcR : ((rest.length : ℝ) - (64 * S : ℝ)) / 2 ≤
      ((trace64WordChanges m₀ rest : ℝ) - (64 * S : ℝ)) / 2 := by
    have hnat : (rest.length : ℝ) ≤ (trace64WordChanges m₀ rest : ℝ) := by exact_mod_cast hwc
    linarith
  have hmul := mul_le_mul_of_nonneg_right hwcR hcoeff
  exact ⟨hwc, le_trans hmul hfl⟩

theorem bathHeat_system_bijection {Hist B : Type} [Fintype Hist] [Fintype B]
    (E : B → ℝ) (V : Hist ≃ Hist) (p_hist : FinDist Hist) (b : FinDist B) :
    bathHeat E (V.prodCongr (Equiv.refl B)) p_hist b = 0 := by
  have hsnd : (finalJoint (V.prodCongr (Equiv.refl B)) p_hist b).snd = b := by
    refine FinDist.ext fun y => ?_
    change ∑ x : Hist,
        (evolve (V.prodCongr (Equiv.refl B)) (p_hist.prod b)).prob (x, y) = b.prob y
    have hev : ∀ x : Hist,
        (evolve (V.prodCongr (Equiv.refl B)) (p_hist.prod b)).prob (x, y) =
          p_hist.prob (V.symm x) * b.prob y := fun _ => rfl
    simp only [hev, ← Finset.sum_mul]
    have hsum : ∑ x : Hist, p_hist.prob (V.symm x) = ∑ x : Hist, p_hist.prob x :=
      Fintype.sum_equiv V.symm _ _ fun _ => rfl
    rw [hsum, p_hist.sum_one, one_mul]
  unfold bathHeat
  rw [hsnd, sub_self]

def wordSwapEquiv : WordMem64 2 ≃ WordMem64 2 where
  toFun m i := m (Fin.rev i)
  invFun m i := m (Fin.rev i)
  left_inv m := by
    funext i
    simp [Fin.rev_rev]
  right_inv m := by
    funext i
    simp [Fin.rev_rev]

def swapWitnessMem : WordMem64 2 := fun i => if i.val = 0 then 0#64 else 1#64

def swapTraceFrom (m : WordMem64 2) : ℕ → List (WordMem64 2)
  | 0 => []
  | k + 1 => wordSwapEquiv m :: swapTraceFrom (wordSwapEquiv m) k

private theorem mem64WordChanges_symm {S : ℕ} (m₁ m₂ : WordMem64 S) :
    mem64WordChanges m₁ m₂ = mem64WordChanges m₂ m₁ := by
  unfold mem64WordChanges
  congr 1
  ext i
  simp [ne_comm]

theorem trace64WordChanges_swapTraceFrom :
    ∀ (k : ℕ) (m : WordMem64 2), mem64WordChanges m (wordSwapEquiv m) = 2 →
      trace64WordChanges m (swapTraceFrom m k) = 2 * k
  | 0, _, _ => rfl
  | k + 1, m, hm => by
    have hinv : wordSwapEquiv (wordSwapEquiv m) = m := wordSwapEquiv.left_inv m
    have hnext : mem64WordChanges (wordSwapEquiv m) (wordSwapEquiv (wordSwapEquiv m)) = 2 := by
      rw [hinv, mem64WordChanges_symm, hm]
    simp only [swapTraceFrom, trace64WordChanges, hm,
      trace64WordChanges_swapTraceFrom k (wordSwapEquiv m) hnext]
    omega

theorem reversible_word_swap_separation (d : FinDist (WordMem64 2)) :
    (∀ k : ℕ, trace64WordChanges swapWitnessMem (swapTraceFrom swapWitnessMem k) = 2 * k) ∧
    H (evolve wordSwapEquiv d) - H d = 0 ∧
    (∀ {B : Type} [Fintype B] (E : B → ℝ) (b : FinDist B),
      bathHeat E (wordSwapEquiv.prodCongr (Equiv.refl B)) d b = 0) := by
  have h1 : mem64WordChanges swapWitnessMem (wordSwapEquiv swapWitnessMem) = 2 := by
    have h0 : swapWitnessMem 0 ≠ wordSwapEquiv swapWitnessMem 0 := by decide
    have h1' : swapWitnessMem 1 ≠ wordSwapEquiv swapWitnessMem 1 := by decide
    have hfilt : (Finset.univ.filter fun i : Fin 2 =>
        swapWitnessMem i ≠ wordSwapEquiv swapWitnessMem i) = Finset.univ := by
      ext i
      fin_cases i
      · simp [h0]
      · simp [h1']
    unfold mem64WordChanges
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  exact ⟨fun k => trace64WordChanges_swapTraceFrom k swapWitnessMem h1,
    by rw [H_evolve, sub_self],
    fun E b => bathHeat_system_bijection E wordSwapEquiv d b⟩

theorem H_le_log_support_card {α : Type} [Fintype α]
    (d : FinDist α) (A : Finset α) (hsupp : ∀ x : α, x ∉ A → d.prob x = 0) :
    H d ≤ Real.log (A.card : ℝ) := by
  classical
  let dA : FinDist { x : α // x ∈ A } := {
    prob := fun x => d.prob x.1
    nonneg := fun x => d.nonneg x.1
    sum_one := by
      have h1 : (∑ x : { x : α // x ∈ A }, d.prob x.1) = ∑ x ∈ A, d.prob x := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach A (fun x => d.prob x)
      rw [h1]
      have h2 : ∑ x ∈ A, d.prob x = ∑ x : α, d.prob x := by
        refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => hsupp x hx
      rw [h2, d.sum_one]
  }
  have hH : H d = H dA := by
    unfold H
    have h1 : (∑ x : { x : α // x ∈ A }, Real.negMulLog (d.prob x.1)) =
        ∑ x ∈ A, Real.negMulLog (d.prob x) := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach A (fun x => Real.negMulLog (d.prob x))
    change ∑ x : α, Real.negMulLog (d.prob x) =
      ∑ x : { x : α // x ∈ A }, Real.negMulLog (d.prob x.1)
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_
    rw [hsupp x hx, Real.negMulLog_zero]
  rw [hH]
  have hle := H_le_log_card dA
  rwa [Fintype.card_coe] at hle

theorem space_capped_history_not_injective {Hist : Type} [Fintype Hist]
    (S w : ℕ) (p_hist : FinDist Hist)
    (hent : (S * w : ℝ) * Real.log 2 < H p_hist)
    (encode : Hist → BitReg (S * w)) :
    ¬ Function.Injective encode := by
  intro hinj
  have hcard : Fintype.card Hist ≤ Fintype.card (BitReg (S * w)) :=
    Fintype.card_le_of_injective encode hinj
  rw [info_computation_card (S * w)] at hcard
  have hHle := H_le_log_card p_hist
  have hpos : (0 : ℝ) < (Fintype.card Hist : ℝ) := by exact_mod_cast p_hist.card_pos
  have hlog_le : Real.log (Fintype.card Hist : ℝ) ≤ Real.log ((2 ^ (S * w) : ℕ) : ℝ) :=
    Real.log_le_log hpos (by exact_mod_cast hcard)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul] at hlog_le
  linarith

theorem space_capped_exact_confinement_impossible_finite_bath {Hist B : Type}
    [Fintype Hist] [DecidableEq Hist] [Fintype B] [Nonempty B]
    (S w : ℕ) (β : ℝ) (E : B → ℝ) (p_hist : FinDist Hist)
    (U : (Hist × B) ≃ (Hist × B)) (embed : BitReg (S * w) → Hist)
    (hent : (S * w : ℝ) * Real.log 2 < H p_hist) :
    ¬ (∀ x : Hist, x ∉ Finset.univ.image embed →
      (finalJoint U p_hist (gibbs β E)).fst.prob x = 0) := by
  intro hcap
  classical
  let S0 : Finset Hist := Finset.univ.filter fun y => 0 < p_hist.prob y
  let A : Finset Hist := Finset.univ.image embed
  have hAcard : A.card ≤ 2 ^ (S * w) := by
    calc A.card ≤ (Finset.univ : Finset (BitReg (S * w))).card := Finset.card_image_le
      _ = Fintype.card (BitReg (S * w)) := Finset.card_univ
      _ = 2 ^ (S * w) := info_computation_card (S * w)
  have hS0_supp : ∀ y : Hist, y ∉ S0 → p_hist.prob y = 0 := by
    intro y hy
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
    exact le_antisymm hy (p_hist.nonneg y)
  have hS0_pos : 0 < S0.card := by
    obtain ⟨y0, hy0⟩ := p_hist.exists_pos
    exact Finset.card_pos.mpr ⟨y0, by simp [S0, hy0]⟩
  have hsub : (S0 ×ˢ (Finset.univ : Finset B)).image U ⊆ A ×ˢ (Finset.univ : Finset B) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨y, b⟩, hyb, rfl⟩
    have hy : 0 < p_hist.prob y := by
      have hmem := (Finset.mem_product.mp hyb).1
      simpa [S0] using hmem
    have hpos_j : 0 < (finalJoint U p_hist (gibbs β E)).prob (U (y, b)) := by
      change 0 < p_hist.prob (U.symm (U (y, b))).1 * (gibbs β E).prob (U.symm (U (y, b))).2
      rw [U.symm_apply_apply]
      exact mul_pos hy (gibbs_pos β E b)
    have hpos_fst : 0 < (finalJoint U p_hist (gibbs β E)).fst.prob (U (y, b)).1 :=
      lt_of_lt_of_le hpos_j ((finalJoint U p_hist (gibbs β E)).prob_le_fst (U (y, b)).1 (U (y, b)).2)
    have hmemA : (U (y, b)).1 ∈ A := by
      by_contra hnot
      have h0 := hcap (U (y, b)).1 hnot
      linarith
    exact Finset.mem_product.mpr ⟨hmemA, Finset.mem_univ _⟩
  have hcard_mul : S0.card * Fintype.card B ≤ A.card * Fintype.card B := by
    calc S0.card * Fintype.card B
        = (S0 ×ˢ (Finset.univ : Finset B)).card := by rw [Finset.card_product, Finset.card_univ]
      _ = ((S0 ×ˢ (Finset.univ : Finset B)).image U).card :=
          (Finset.card_image_of_injective _ U.injective).symm
      _ ≤ (A ×ˢ (Finset.univ : Finset B)).card := Finset.card_le_card hsub
      _ = A.card * Fintype.card B := by rw [Finset.card_product, Finset.card_univ]
  have hS0_le_A : S0.card ≤ A.card := Nat.le_of_mul_le_mul_right hcard_mul Fintype.card_pos
  have hS0_le_pow : S0.card ≤ 2 ^ (S * w) := le_trans hS0_le_A hAcard
  have hH_le : H p_hist ≤ (S * w : ℝ) * Real.log 2 := by
    calc H p_hist ≤ Real.log (S0.card : ℝ) := H_le_log_support_card p_hist S0 hS0_supp
      _ ≤ Real.log ((2 ^ (S * w) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hS0_pos) (by exact_mod_cast hS0_le_pow)
      _ = (S * w : ℝ) * Real.log 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  linarith

theorem negMulLog_sum_le_subset {α : Type} [Fintype α]
    (q : FinDist α) (T : Finset α) (hT : T.Nonempty) :
    ∑ x ∈ T, Real.negMulLog (q.prob x) ≤
      Real.negMulLog (∑ x ∈ T, q.prob x) +
        (∑ x ∈ T, q.prob x) * Real.log (T.card : ℝ) := by
  set M : ℝ := ∑ x ∈ T, q.prob x
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hTne : (T.card : ℝ) ≠ 0 := hTpos.ne'
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := T)
    (w := fun _ => (1 : ℝ) / (T.card : ℝ))
    (p := fun x => q.prob x)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun x _ => Set.mem_Ici.mpr (q.nonneg x))
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  have hmul : ∑ x ∈ T, Real.negMulLog (q.prob x) ≤
      (T.card : ℝ) * Real.negMulLog ((1 / (T.card : ℝ)) * M) := by
    have h1 := mul_le_mul_of_nonneg_left hj hTpos.le
    rw [← mul_assoc, mul_one_div_cancel hTne, one_mul] at h1
    exact h1
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun x _ => q.nonneg x
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
  · rw [← hM0] at hmul ⊢
    simp only [mul_zero, Real.negMulLog_zero, zero_mul, add_zero] at hmul ⊢
    exact hmul
  · have hrhs : (T.card : ℝ) * Real.negMulLog ((1 / (T.card : ℝ)) * M) =
        Real.negMulLog M + M * Real.log (T.card : ℝ) := by
      have hdiv : (1 / (T.card : ℝ)) * M = M / (T.card : ℝ) := by ring
      rw [hdiv, Real.negMulLog, Real.negMulLog, Real.log_div hMpos.ne' hTne]
      field_simp [hTne]
      ring
    rwa [hrhs] at hmul

theorem H_le_binEntropy_add_subset_log {α : Type} [Fintype α] [DecidableEq α]
    (q : FinDist α) (A : Finset α) (hA : A.Nonempty) :
    H q ≤ Real.binEntropy (∑ x ∈ Aᶜ, q.prob x) +
      (1 - ∑ x ∈ Aᶜ, q.prob x) * Real.log (A.card : ℝ) +
      (∑ x ∈ Aᶜ, q.prob x) * Real.log (Fintype.card α : ℝ) := by
  set ε_out : ℝ := ∑ x ∈ Aᶜ, q.prob x
  have hsum_A : ∑ x ∈ A, q.prob x = 1 - ε_out := by
    have htot := Finset.sum_add_sum_compl A q.prob
    rw [q.sum_one] at htot
    linarith
  have hH_split : H q = ∑ x ∈ A, Real.negMulLog (q.prob x) +
      ∑ x ∈ Aᶜ, Real.negMulLog (q.prob x) := by
    unfold H
    exact (Finset.sum_add_sum_compl A (fun x => Real.negMulLog (q.prob x))).symm
  have hA_bound := negMulLog_sum_le_subset q A hA
  rw [hsum_A] at hA_bound
  have hAc_bound : ∑ x ∈ Aᶜ, Real.negMulLog (q.prob x) ≤
      Real.negMulLog ε_out + ε_out * Real.log (Fintype.card α : ℝ) := by
    rcases Aᶜ.eq_empty_or_nonempty with hemp | hne
    · have h0 : ε_out = 0 := by simp [ε_out, hemp]
      rw [hemp, Finset.sum_empty, h0, Real.negMulLog_zero, zero_mul, add_zero]
    · have hb := negMulLog_sum_le_subset q Aᶜ hne
      have hlog_le : Real.log (Aᶜ.card : ℝ) ≤ Real.log (Fintype.card α : ℝ) :=
        Real.log_le_log (by exact_mod_cast hne.card_pos) (by exact_mod_cast Finset.card_le_univ Aᶜ)
      have hε_nonneg : 0 ≤ ε_out := Finset.sum_nonneg fun x _ => q.nonneg x
      have hmul := mul_le_mul_of_nonneg_left hlog_le hε_nonneg
      linarith
  rw [hH_split, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

theorem space_capped_online_landauer_floor {Hist B : Type} [Fintype Hist] [DecidableEq Hist]
    [Fintype B] [Nonempty B] (S w : ℕ) (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (p_hist : FinDist Hist) (U : (Hist × B) ≃ (Hist × B))
    (embed : BitReg (S * w) → Hist) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (h_leak : ∑ x ∈ (Finset.univ.image embed)ᶜ,
      (finalJoint U p_hist (gibbs β E)).fst.prob x ≤ ε)
    (h_margin : (S * w : ℝ) * Real.log 2 + Real.binEntropy ε +
      ε * Real.log (Fintype.card Hist : ℝ) < H p_hist) :
    (∀ encode : Hist → BitReg (S * w), ¬ Function.Injective encode) ∧
    (∀ step : BitReg (S * w) → BitReg (S * w),
      Function.Injective step ↔ Function.Bijective step) ∧
    bathHeat E U p_hist (gibbs β E) ≥
      (H p_hist - (S * w : ℝ) * Real.log 2 - Real.binEntropy ε -
        ε * Real.log (Fintype.card Hist : ℝ)) / β ∧
    0 < bathHeat E U p_hist (gibbs β E) := by
  let A : Finset Hist := Finset.univ.image embed
  let q_fst : FinDist Hist := (finalJoint U p_hist (gibbs β E)).fst
  set ε_out : ℝ := ∑ x ∈ Aᶜ, q_fst.prob x
  have hA_ne : A.Nonempty := ⟨embed (fun _ => false), Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩
  have hA_card : A.card ≤ 2 ^ (S * w) := by
    calc A.card ≤ (Finset.univ : Finset (BitReg (S * w))).card := Finset.card_image_le
      _ = Fintype.card (BitReg (S * w)) := Finset.card_univ
      _ = 2 ^ (S * w) := info_computation_card (S * w)
  have hε_out_nonneg : 0 ≤ ε_out := Finset.sum_nonneg fun x _ => q_fst.nonneg x
  have hbin_le : Real.binEntropy ε_out ≤ Real.binEntropy ε :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hε_out_nonneg, by linarith⟩ ⟨hε0.le, by linarith⟩ h_leak
  have hlogA_nonneg : 0 ≤ Real.log (A.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hA_ne.card_pos)
  have hlogA_le : Real.log (A.card : ℝ) ≤ (S * w : ℝ) * Real.log 2 := by
    calc Real.log (A.card : ℝ)
        ≤ Real.log ((2 ^ (S * w) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hA_ne.card_pos) (by exact_mod_cast hA_card)
      _ = (S * w : ℝ) * Real.log 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  have hterm1 : (1 - ε_out) * Real.log (A.card : ℝ) ≤ (S * w : ℝ) * Real.log 2 := by
    calc (1 - ε_out) * Real.log (A.card : ℝ)
        ≤ 1 * Real.log (A.card : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hlogA_nonneg
      _ = Real.log (A.card : ℝ) := one_mul _
      _ ≤ (S * w : ℝ) * Real.log 2 := hlogA_le
  have hlogH_nonneg : 0 ≤ Real.log (Fintype.card Hist : ℝ) :=
    Real.log_nonneg (by exact_mod_cast p_hist.card_pos)
  have hterm2 : ε_out * Real.log (Fintype.card Hist : ℝ) ≤ ε * Real.log (Fintype.card Hist : ℝ) :=
    mul_le_mul_of_nonneg_right h_leak hlogH_nonneg
  have hH_final : H q_fst ≤ (S * w : ℝ) * Real.log 2 + Real.binEntropy ε +
      ε * Real.log (Fintype.card Hist : ℝ) := by
    have hgrp := H_le_binEntropy_add_subset_log q_fst A hA_ne
    linarith
  have hbin_nonneg : 0 ≤ Real.binEntropy ε := Real.binEntropy_nonneg hε0.le (by linarith)
  have hent : (S * w : ℝ) * Real.log 2 < H p_hist := by
    have hmul0 : 0 ≤ ε * Real.log (Fintype.card Hist : ℝ) := mul_nonneg hε0.le hlogH_nonneg
    linarith
  have hland := landauer_heat_bound β hβ E U p_hist
  have hge : (H p_hist - (S * w : ℝ) * Real.log 2 - Real.binEntropy ε -
      ε * Real.log (Fintype.card Hist : ℝ)) / β ≤ bathHeat E U p_hist (gibbs β E) := by
    calc (H p_hist - (S * w : ℝ) * Real.log 2 - Real.binEntropy ε -
          ε * Real.log (Fintype.card Hist : ℝ)) / β
        ≤ (H p_hist - H q_fst) / β := div_le_div_of_nonneg_right (by linarith) hβ.le
      _ ≤ bathHeat E U p_hist (gibbs β E) := hland
  have hpos : 0 < (H p_hist - (S * w : ℝ) * Real.log 2 - Real.binEntropy ε -
      ε * Real.log (Fintype.card Hist : ℝ)) / β := div_pos (by linarith) hβ
  refine ⟨fun encode => space_capped_history_not_injective S w p_hist hent encode,
    fun step => (finite_reversible_trichotomy step).1, hge, lt_of_lt_of_le hpos hge⟩

def witnessBathEnergy : Bool × Bool → ℝ :=
  fun b => if b.2 = false then 0 else Real.log 31

def witnessEmbed1 : BitReg (1 * 1) → Bool × Bool :=
  fun r => (r ⟨0, by decide⟩, false)

theorem space_capped_online_landauer_witness :
    let U : ((Bool × Bool) × (Bool × Bool)) ≃ ((Bool × Bool) × (Bool × Bool)) :=
      Equiv.prodComm (Bool × Bool) (Bool × Bool)
    let p_hist := uniformDist (Bool × Bool)
    (∑ x ∈ (Finset.univ.image witnessEmbed1)ᶜ,
      (finalJoint U p_hist (gibbs 1 witnessBathEnergy)).fst.prob x ≤ (1 / 32 : ℝ)) ∧
    ((1 * 1 : ℝ) * Real.log 2 + Real.binEntropy (1 / 32 : ℝ) +
      (1 / 32 : ℝ) * Real.log (Fintype.card (Bool × Bool) : ℝ) < H p_hist) ∧
    0 < bathHeat witnessBathEnergy U p_hist (gibbs 1 witnessBathEnergy) := by
  dsimp only
  let U : ((Bool × Bool) × (Bool × Bool)) ≃ ((Bool × Bool) × (Bool × Bool)) :=
    Equiv.prodComm (Bool × Bool) (Bool × Bool)
  let p_hist := uniformDist (Bool × Bool)
  let q := gibbs 1 witnessBathEnergy
  have hfst : (finalJoint U p_hist q).fst = q := by
    ext s
    change ∑ b : Bool × Bool, p_hist.prob b * q.prob s = q.prob s
    rw [← Finset.sum_mul, p_hist.sum_one, one_mul]
  have hexp31 : Real.exp (-Real.log 31) = 1 / 31 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 31), one_div]
  have hZ : partition 1 witnessBathEnergy = 64 / 31 := by
    unfold partition witnessBathEnergy
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, neg_zero, Real.exp_zero,
      neg_mul, one_mul, hexp31]
    norm_num
  have hq_true : ∀ b1 : Bool, q.prob (b1, true) = 1 / 64 := by
    intro b1
    unfold q gibbs
    change Real.exp (-1 * witnessBathEnergy (b1, true)) / partition 1 witnessBathEnergy = 1 / 64
    rw [hZ]
    simp only [witnessBathEnergy, Bool.true_eq_false, ↓reduceIte, neg_mul, one_mul, hexp31]
    norm_num
  have hcompl : (Finset.univ.image witnessEmbed1)ᶜ = {(false, true), (true, true)} := by
    ext ⟨b1, b2⟩
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    cases b2
    · simp only [Bool.false_eq_true, and_false, or_self, iff_false, not_not, witnessEmbed1]
      exact ⟨fun _ => b1, rfl⟩
    · cases b1 <;> simp [witnessEmbed1]
  have h_leak : ∑ x ∈ (Finset.univ.image witnessEmbed1)ᶜ,
      (finalJoint U p_hist q).fst.prob x ≤ (1 / 32 : ℝ) := by
    rw [hfst, hcompl, Finset.sum_pair (by decide : (false, true) ≠ (true, true)),
      hq_true false, hq_true true]
    norm_num
  have hcard4 : (Fintype.card (Bool × Bool) : ℝ) = 4 := by
    simp only [Fintype.card_prod, Fintype.card_bool]
    norm_num
  have hlog4 : Real.log (Fintype.card (Bool × Bool) : ℝ) = 2 * Real.log 2 := by
    rw [hcard4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hH : H p_hist = 2 * Real.log 2 := by
    rw [H_uniform_eq_log_card, hlog4]
  have hbin32 : Real.binEntropy (1 / 32 : ℝ) ≤ (5 / 32 : ℝ) * Real.log 2 + 1 / 32 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have hlog32 : Real.log (1 / 32 : ℝ) = -(5 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      norm_num
    have hsub31 : (1 : ℝ) - 1 / 32 = 31 / 32 := by norm_num
    have hlog31 : -Real.log (31 / 32 : ℝ) ≤ 1 / 31 := by
      have hinv : -Real.log (31 / 32 : ℝ) = Real.log (32 / 31 : ℝ) := by
        rw [← Real.log_inv]
        norm_num
      rw [hinv]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 31)
      linarith
    rw [hlog32, hsub31]
    nlinarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h_margin : (1 * 1 : ℝ) * Real.log 2 + Real.binEntropy (1 / 32 : ℝ) +
      (1 / 32 : ℝ) * Real.log (Fintype.card (Bool × Bool) : ℝ) < H p_hist := by
    rw [hH, hlog4]
    linarith
  have hres := space_capped_online_landauer_floor 1 1 1 zero_lt_one witnessBathEnergy
    p_hist U witnessEmbed1 (1 / 32) (by norm_num) (by norm_num) h_leak
    (by simpa only [Nat.cast_one] using h_margin)
  exact ⟨h_leak, h_margin, hres.2.2.2⟩

def bennettTapeBijection {α : Type} {T m : ℕ} (f : Fin T → α → BitReg m) :
    (α × (Fin T → BitReg m)) ≃ (α × (Fin T → BitReg m)) where
  toFun p := (p.1, fun t b => xor (p.2 t b) (f t p.1 b))
  invFun p := (p.1, fun t b => xor (p.2 t b) (f t p.1 b))
  left_inv p := by
    rcases p with ⟨x, h⟩
    refine Prod.ext rfl ?_
    funext t b
    simp
  right_inv p := by
    rcases p with ⟨x, h⟩
    refine Prod.ext rfl ?_
    funext t b
    simp

theorem bennettTapeBijection_computes {α : Type} {T m : ℕ} (f : Fin T → α → BitReg m) (x : α) :
    bennettTapeBijection f (x, fun _ _ => false) = (x, fun t => f t x) := by
  refine Prod.ext rfl ?_
  funext t b
  simp [bennettTapeBijection]

theorem bennettTapeBijection_involutive {α : Type} {T m : ℕ} (f : Fin T → α → BitReg m)
    (p : α × (Fin T → BitReg m)) :
    bennettTapeBijection f (bennettTapeBijection f p) = p :=
  (bennettTapeBijection f).left_inv p

theorem space_capped_vs_bennett_contrast {α B : Type} [Fintype α] [DecidableEq α]
    [Fintype B] [Nonempty B]
    (T m S w : ℕ) (f : Fin T → α → BitReg m) (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (p_hist : FinDist (α × (Fin T → BitReg m)))
    (U : ((α × (Fin T → BitReg m)) × B) ≃ ((α × (Fin T → BitReg m)) × B))
    (embed : BitReg (S * w) → α × (Fin T → BitReg m)) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (h_leak : ∑ x ∈ (Finset.univ.image embed)ᶜ,
      (finalJoint U p_hist (gibbs β E)).fst.prob x ≤ ε)
    (h_margin : (S * w : ℝ) * Real.log 2 + Real.binEntropy ε +
      ε * Real.log (Fintype.card (α × (Fin T → BitReg m)) : ℝ) < H p_hist) :
    (∀ x : α, bennettTapeBijection f (x, fun _ _ => false) = (x, fun t => f t x)) ∧
    (∀ p, bennettTapeBijection f (bennettTapeBijection f p) = p) ∧
    bathHeat E ((bennettTapeBijection f).prodCongr (Equiv.refl B)) p_hist (gibbs β E) = 0 ∧
    bathHeat E ((bennettTapeBijection f).prodCongr (Equiv.refl B)) p_hist (gibbs β E) <
      bathHeat E U p_hist (gibbs β E) ∧
    (∀ encode : (α × (Fin T → BitReg m)) → BitReg (S * w), ¬ Function.Injective encode) := by
  have hben := bathHeat_system_bijection E (bennettTapeBijection f) p_hist (gibbs β E)
  have hfloor := space_capped_online_landauer_floor S w β hβ E p_hist U embed ε hε0 hε
    h_leak h_margin
  exact ⟨bennettTapeBijection_computes f, bennettTapeBijection_involutive f, hben,
    by linarith [hfloor.2.2.2], hfloor.1⟩

theorem seeded_oneProbe_fixed_seed_bounds {Seed : Type} {U S V : ℕ}
    (family : Seed → OneProbeScheme0 U S V) (k₀ : Seed) :
    (S < U → ∃ x₁ x₂ : Fin U, x₁ ≠ x₂ ∧ (family k₀).probeAddr x₁ = (family k₀).probeAddr x₂) ∧
    (V ≤ 3 → S < U → ¬ (∀ P : Fin U → Bool, ∃ m : Mem0 S V,
      ∀ x : Fin U, evalOneProbe0 (family k₀) x m = P x)) ∧
    (∀ (m₀ : Mem0 S V) (rest : List (Mem0 S V)),
      EpochFlipsFrom0 (family k₀) m₀ rest → rest.length ≤ traceCellChangesFrom0 m₀ rest) :=
  ⟨fun hlt => oneProbe_shared_cell_of_lt hlt (family k₀),
    fun hV hlt => oneProbe_word_lt_four_incomplete_of_lt hV hlt (family k₀),
    fun m₀ rest hf => oneProbe_trace_cellChanges_ge_epochs (family k₀) rest m₀ hf⟩

private theorem fp_fpAdd_comm (p : ℕ) [NeZero p] (a b : Fin p) : fpAdd p a b = fpAdd p b a :=
  Fin.ext (by simp [fpAdd, Nat.add_comm])

private theorem fp_fpAdd_assoc (p : ℕ) [NeZero p] (a b c : Fin p) :
    fpAdd p (fpAdd p a b) c = fpAdd p a (fpAdd p b c) := by
  apply Fin.ext
  simp only [fpAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem fp_fpAdd_zero (p : ℕ) [NeZero p] (a : Fin p) : fpAdd p a 0 = a := by
  apply Fin.ext
  simp [fpAdd, Nat.mod_eq_of_lt a.isLt]

private theorem fp_fpAdd_sub_cancel (p : ℕ) [NeZero p] (a b : Fin p) :
    fpAdd p (fpSub p a b) b = a := by
  apply Fin.ext
  simp only [fpAdd, fpSub]
  have ha := a.isLt
  have hb := b.isLt
  rw [Nat.mod_add_mod]
  have h : a.val + (p - b.val) + b.val = a.val + p := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem fp_fpSub_add_cancel (p : ℕ) [NeZero p] (a b : Fin p) :
    fpSub p (fpAdd p a b) b = a := by
  apply Fin.ext
  simp only [fpAdd, fpSub]
  have ha := a.isLt
  have hb := b.isLt
  rw [Nat.mod_add_mod]
  have h : a.val + b.val + (p - b.val) = a.val + p := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem fp_fpSub_self (p : ℕ) [NeZero p] (a : Fin p) : fpSub p a a = 0 := by
  apply Fin.ext
  simp only [fpSub, Fin.val_zero]
  have ha := a.isLt
  have h : a.val + (p - a.val) = p := by omega
  rw [h, Nat.mod_self]

private theorem fp_fpSub_eq_zero_iff (p : ℕ) [NeZero p] (a b : Fin p) :
    fpSub p a b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fpAdd p · b) h
    rw [fp_fpAdd_sub_cancel, fp_fpAdd_comm, fp_fpAdd_zero] at h1
    exact h1
  · rintro rfl
    exact fp_fpSub_self p a

private theorem fp_fpSub_add_both_right (p : ℕ) [NeZero p] (x y z : Fin p) :
    fpSub p (fpAdd p x z) (fpAdd p y z) = fpSub p x y := by
  have h : fpAdd p (fpSub p x y) (fpAdd p y z) = fpAdd p x z := by
    rw [← fp_fpAdd_assoc, fp_fpAdd_sub_cancel]
  rw [← h, fp_fpSub_add_cancel]

private theorem fp_add_eq_add_iff (p : ℕ) [NeZero p] (a b c d : Fin p) :
    fpAdd p a b = fpAdd p c d ↔ fpSub p a c = fpSub p d b := by
  constructor
  · intro h
    have h1 : fpAdd p (fpSub p a c) (fpAdd p c b) =
        fpAdd p (fpSub p d b) (fpAdd p c b) := by
      calc fpAdd p (fpSub p a c) (fpAdd p c b)
          = fpAdd p (fpAdd p (fpSub p a c) c) b := (fp_fpAdd_assoc p _ _ _).symm
        _ = fpAdd p a b := by rw [fp_fpAdd_sub_cancel]
        _ = fpAdd p c d := h
        _ = fpAdd p c (fpAdd p (fpSub p d b) b) := by rw [fp_fpAdd_sub_cancel]
        _ = fpAdd p (fpSub p d b) (fpAdd p c b) := by
              rw [← fp_fpAdd_assoc, fp_fpAdd_comm p c, fp_fpAdd_assoc]
    have h2 := congrArg (fpSub p · (fpAdd p c b)) h1
    simpa only [fp_fpSub_add_cancel] using h2
  · intro h
    calc fpAdd p a b
        = fpAdd p (fpAdd p (fpSub p a c) c) b := by rw [fp_fpAdd_sub_cancel]
      _ = fpAdd p c (fpAdd p (fpSub p d b) b) := by
            rw [h, fp_fpAdd_comm p (fpSub p d b) c, fp_fpAdd_assoc]
      _ = fpAdd p c d := by rw [fp_fpAdd_sub_cancel]

private theorem fp_fpMul_comm (p : ℕ) [NeZero p] (a b : Fin p) : fpMul p a b = fpMul p b a :=
  Fin.ext (by simp [fpMul, Nat.mul_comm])

private theorem fp_fpMul_assoc (p : ℕ) [NeZero p] (a b c : Fin p) :
    fpMul p (fpMul p a b) c = fpMul p a (fpMul p b c) := by
  apply Fin.ext
  simp only [fpMul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem fp_fpMul_zero (p : ℕ) [NeZero p] (a : Fin p) : fpMul p a 0 = 0 :=
  Fin.ext (by simp [fpMul])

private theorem fp_fpMul_one {p : ℕ} [NeZero p] (hp : IsPrime p) (a : Fin p) :
    fpMul p a ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hp.1⟩ = a :=
  Fin.ext (by simp [fpMul, Nat.mod_eq_of_lt a.isLt])

private theorem fp_fpMul_add (p : ℕ) [NeZero p] (a b c : Fin p) :
    fpMul p a (fpAdd p b c) = fpAdd p (fpMul p a b) (fpMul p a c) := by
  apply Fin.ext
  simp only [fpMul, fpAdd]
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

private theorem fp_fpMul_sub (p : ℕ) [NeZero p] (a b c : Fin p) :
    fpMul p a (fpSub p b c) = fpSub p (fpMul p a b) (fpMul p a c) := by
  have h : fpAdd p (fpMul p a (fpSub p b c)) (fpMul p a c) = fpMul p a b := by
    rw [← fp_fpMul_add, fp_fpAdd_sub_cancel]
  rw [← h, fp_fpSub_add_cancel]

private theorem fp_fpMul_inv_right {p : ℕ} [NeZero p] (hp : IsPrime p) (a : Fin p) (ha : a ≠ 0) :
    fpMul p a (fpInv p a) = ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hp.1⟩ := by
  apply Fin.ext
  simp only [fpMul, fpInv]
  rw [Nat.mul_mod_mod]
  have ha0 : 0 < a.val := Nat.pos_of_ne_zero fun h => ha (Fin.ext h)
  have hnd : ¬ (p ∣ a.val) := fun hd => by
    have := Nat.le_of_dvd ha0 hd
    have := a.isLt
    omega
  have hpow : a.val * a.val ^ (p - 2) = a.val ^ (p - 1) := by
    have hP : p - 1 = (p - 2) + 1 := by have := hp.1; omega
    rw [hP, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact fermat_little_theorem hp hnd

def recoverWcMac61Key (m₁ m₂ t₁ t₂ : Fin P61) : KeyPair61 :=
  let k₁ := fpMul P61 (fpSub P61 t₁ t₂) (fpInv P61 (fpSub P61 m₁ m₂))
  (k₁, fpSub P61 t₁ (fpMul P61 k₁ m₁))

theorem recoverWcMac61Key_correct (k : KeyPair61) (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) :
    recoverWcMac61Key m₁ m₂ (wcMacHash P61 k m₁) (wcMacHash P61 k m₂) = k := by
  unfold recoverWcMac61Key wcMacHash wcMac
  have hdm : fpSub P61 m₁ m₂ ≠ 0 := fun h0 => hne ((fp_fpSub_eq_zero_iff P61 m₁ m₂).mp h0)
  have hdt : fpSub P61 (fpAdd P61 (fpMul P61 k.1 m₁) k.2) (fpAdd P61 (fpMul P61 k.1 m₂) k.2) =
      fpMul P61 k.1 (fpSub P61 m₁ m₂) := by
    rw [fp_fpSub_add_both_right, fp_fpMul_sub]
  have hk1 : fpMul P61 (fpSub P61 (fpAdd P61 (fpMul P61 k.1 m₁) k.2)
      (fpAdd P61 (fpMul P61 k.1 m₂) k.2)) (fpInv P61 (fpSub P61 m₁ m₂)) = k.1 := by
    rw [hdt, fp_fpMul_assoc, fp_fpMul_inv_right p61_prime _ hdm, fp_fpMul_one p61_prime]
  refine Prod.ext hk1 ?_
  dsimp only
  rw [hk1, fp_fpAdd_comm, fp_fpSub_add_cancel]

theorem wcMac61_two_sample_constructive_key_recovery
    (k : KeyPair61) (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) :
    recoverWcMac61Key m₁ m₂ (wcMacHash P61 k m₁) (wcMacHash P61 k m₂) = k ∧
    (∀ k' : KeyPair61, wcMacHash P61 k' m₁ = wcMacHash P61 k m₁ →
      wcMacHash P61 k' m₂ = wcMacHash P61 k m₂ → k' = k) ∧
    (∀ m : Fin P61,
      wcMacHash P61 (recoverWcMac61Key m₁ m₂ (wcMacHash P61 k m₁) (wcMacHash P61 k m₂)) m =
        wcMacHash P61 k m) := by
  have hrec := recoverWcMac61Key_correct k m₁ m₂ hne
  exact ⟨hrec,
    fun k' h1 h2 => wcMac61_two_message_key_reuse_unique_key m₁ m₂ hne k' k h1 h2,
    fun m => congrArg (fun k' => wcMacHash P61 k' m) hrec⟩

def wcCompress (p : ℕ) [NeZero p] (k : Fin p × Fin p) (x : Fin p × Fin p) : Fin p :=
  fpAdd p (fpMul p k.1 x.1) (fpMul p k.2 x.2)

theorem wcCompress_isTwoUniversal (p : ℕ) [NeZero p] (hp : IsPrime p) :
    IsTwoUniversal (wcCompress p) := by
  intro x y hne
  have hcard :
      (Finset.univ.filter (fun k : Fin p × Fin p => wcCompress p k x = wcCompress p k y)).card =
        p := by
    by_cases hx1 : x.1 = y.1
    · have hx2 : y.2 ≠ x.2 := fun h => hne (Prod.ext hx1 h.symm)
      have hd2 : fpSub p y.2 x.2 ≠ 0 := fun h0 => hx2 ((fp_fpSub_eq_zero_iff p y.2 x.2).mp h0)
      have hset :
          Finset.univ.filter (fun k : Fin p × Fin p => wcCompress p k x = wcCompress p k y) =
            Finset.univ.image (fun k1 : Fin p => (k1, (0 : Fin p))) := by
        ext k
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and]
        unfold wcCompress
        rw [fp_add_eq_add_iff, ← fp_fpMul_sub, ← fp_fpMul_sub, hx1, fp_fpSub_self,
          fp_fpMul_zero]
        constructor
        · intro heq
          have hz : fpMul p k.2 (fpSub p y.2 x.2) = 0 := heq.symm
          rcases (fpMul_eq_zero_iff hp k.2 (fpSub p y.2 x.2)).mp hz with hk2 | h0
          · exact ⟨k.1, Prod.ext rfl hk2.symm⟩
          · exact absurd h0 hd2
        · rintro ⟨k1, hk⟩
          rw [← hk]
          dsimp only
          rw [fp_fpMul_comm, fp_fpMul_zero]
      rw [hset, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    · have hd1 : fpSub p x.1 y.1 ≠ 0 := fun h0 => hx1 ((fp_fpSub_eq_zero_iff p x.1 y.1).mp h0)
      let f : Fin p → Fin p × Fin p := fun k2 =>
        (fpMul p (fpMul p k2 (fpSub p y.2 x.2)) (fpInv p (fpSub p x.1 y.1)), k2)
      have hset :
          Finset.univ.filter (fun k : Fin p × Fin p => wcCompress p k x = wcCompress p k y) =
            Finset.univ.image f := by
        ext k
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and]
        unfold wcCompress
        rw [fp_add_eq_add_iff, ← fp_fpMul_sub, ← fp_fpMul_sub]
        constructor
        · intro heq
          refine ⟨k.2, Prod.ext ?_ rfl⟩
          dsimp only [f]
          rw [← heq, fp_fpMul_assoc, fp_fpMul_inv_right hp _ hd1, fp_fpMul_one hp]
        · rintro ⟨k2, hk⟩
          rw [← hk]
          dsimp only [f]
          rw [fp_fpMul_assoc, fp_fpMul_comm p (fpInv p (fpSub p x.1 y.1)),
            fp_fpMul_inv_right hp _ hd1, fp_fpMul_one hp]
      rw [hset, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
        Finset.card_univ, Fintype.card_fin]
  rw [hcard, Fintype.card_prod, Fintype.card_fin]

theorem wcCompress_uniform_extraction (p : ℕ) [NeZero p] [Nonempty (Fin p)] (hp : IsPrime p) :
    tvDist (hashJoint (wcCompress p) (uniformDist (Fin p × Fin p)))
      (uniformDist ((Fin p × Fin p) × Fin p)) ≤ (1 / 2 : ℝ) * Real.sqrt (1 / (p : ℝ)) := by
  have hlhl := classical_leftover_hash_lemma (wcCompress_isTwoUniversal p hp)
    (uniformDist (Fin p × Fin p))
  rw [Fintype.card_fin] at hlhl
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
    exact_mod_cast this
  have hcoll : collisionProb (uniformDist (Fin p × Fin p)) = 1 / ((p : ℝ) ^ 2) := by
    unfold collisionProb uniformDist
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hppos.ne']
  have hprod : (p : ℝ) * collisionProb (uniformDist (Fin p × Fin p)) = 1 / (p : ℝ) := by
    rw [hcoll]
    field_simp [hppos.ne']
  rwa [hprod] at hlhl

def wcCompress61 (k : KeyPair61) (x : Fin P61 × Fin P61) : Fin P61 :=
  wcCompress P61 k x

theorem wcCompress61_isTwoUniversal : IsTwoUniversal wcCompress61 :=
  wcCompress_isTwoUniversal P61 p61_prime

private theorem p61Nonempty : Nonempty (Fin P61) := ⟨⟨0, by decide⟩⟩

def wcCompress61UniformDist : FinDist (KeyPair61 × Fin P61) :=
  have : Nonempty (Fin P61) := p61Nonempty
  uniformDist (KeyPair61 × Fin P61)

def wcCompress61Joint (pX : FinDist (Fin P61 × Fin P61)) : FinDist (KeyPair61 × Fin P61) :=
  have : Nonempty (Fin P61) := p61Nonempty
  hashJoint wcCompress61 pX

def wcCompress61SourceUniform : FinDist (Fin P61 × Fin P61) :=
  have : Nonempty (Fin P61) := p61Nonempty
  uniformDist (Fin P61 × Fin P61)

theorem p61_sqrt_extraction_bound :
    (1 / 2 : ℝ) * Real.sqrt (1 / (P61 : ℝ)) < 1 / (2 : ℝ) ^ 31 := by
  have hPpos : (0 : ℝ) < (P61 : ℝ) := by norm_num [P61]
  have hsq : (1 / (P61 : ℝ)) < (1 / (2 : ℝ) ^ 30) ^ 2 := by
    have hPgt : ((2 : ℝ) ^ 30) ^ 2 < (P61 : ℝ) := by norm_num [P61]
    have hpow : (0 : ℝ) < ((2 : ℝ) ^ 30) ^ 2 := by positivity
    rw [one_div_pow, one_div_lt_one_div hPpos hpow]
    exact hPgt
  have hrt : Real.sqrt (1 / (P61 : ℝ)) < 1 / (2 : ℝ) ^ 30 := by
    calc Real.sqrt (1 / (P61 : ℝ))
        < Real.sqrt ((1 / (2 : ℝ) ^ 30) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 1 / (2 : ℝ) ^ 30 := Real.sqrt_sq (by positivity)
  linarith

theorem wcCompress61_uniform_extraction_witness :
    tvDist (wcCompress61Joint wcCompress61SourceUniform) wcCompress61UniformDist ≤
      (1 / 2 : ℝ) * Real.sqrt (1 / (P61 : ℝ)) ∧
    (1 / 2 : ℝ) * Real.sqrt (1 / (P61 : ℝ)) < 1 / (2 : ℝ) ^ 31 := by
  have : Nonempty (Fin P61) := p61Nonempty
  exact ⟨wcCompress_uniform_extraction P61 p61_prime, p61_sqrt_extraction_bound⟩

def keyPairWords64 (k : KeyPair61) : WordMem64 2
  | ⟨0, _⟩ => BitVec.ofNat 64 k.1.val
  | ⟨1, _⟩ => BitVec.ofNat 64 k.2.val

theorem bitErasures_zero_eq_popcount64 (x : BitVec 64) :
    bitErasures x 0#64 = popcount64 x := by
  rw [bitErasures_eq_regBitErasures, popcount64_eq_regWeight]
  unfold regBitErasures regWeight
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bvToReg, BitVec.getLsbD_zero]
  cases x.getLsbD j.val <;> rfl

theorem keyPairWords64_erasures_eq (k : KeyPair61) :
    mem64BitErasures (keyPairWords64 k) (fun _ => 0#64) =
      popcount64 (BitVec.ofNat 64 k.1.val) + popcount64 (BitVec.ofNat 64 k.2.val) := by
  unfold mem64BitErasures
  rw [Fin.sum_univ_two]
  simp only [keyPairWords64, bitErasures_zero_eq_popcount64]

theorem wcCompress_seed_zeroize_landauer_floor {B : Type} [Fintype B] [Nonempty B]
    (p : ℕ) [NeZero p] [Nonempty (Fin p)] (hp : IsPrime p)
    (pX : FinDist (Fin p × Fin p))
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (U : ((Fin p × Fin p) × B) ≃ ((Fin p × Fin p) × B))
    (k₀ : Fin p × Fin p) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (h_leak : ∑ k ∈ ({k₀} : Finset (Fin p × Fin p))ᶜ,
      (finalJoint U (uniformDist (Fin p × Fin p)) (gibbs β E)).fst.prob k ≤ ε)
    (h_margin : Real.binEntropy ε + ε * (2 * Real.log (p : ℝ)) < 2 * Real.log (p : ℝ)) :
    tvDist (hashJoint (wcCompress p) pX) (uniformDist ((Fin p × Fin p) × Fin p)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((p : ℝ) * collisionProb pX) ∧
    bathHeat E U (uniformDist (Fin p × Fin p)) (gibbs β E) ≥
      ((1 - ε) * (2 * Real.log (p : ℝ)) - Real.binEntropy ε) / β ∧
    0 < bathHeat E U (uniformDist (Fin p × Fin p)) (gibbs β E) := by
  have hlhl := classical_leftover_hash_lemma (wcCompress_isTwoUniversal p hp) pX
  rw [Fintype.card_fin] at hlhl
  let embed : BitReg (0 * 0) → Fin p × Fin p := fun _ => k₀
  have himg : Finset.univ.image embed = ({k₀} : Finset (Fin p × Fin p)) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, embed]
    exact ⟨fun ⟨_, hk⟩ => hk.symm, fun hk => ⟨Fin.elim0, hk.symm⟩⟩
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
    exact_mod_cast this
  have hlogcard : Real.log (Fintype.card (Fin p × Fin p) : ℝ) = 2 * Real.log (p : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Real.log_mul hppos.ne' hppos.ne']
    ring
  have hH : H (uniformDist (Fin p × Fin p)) = 2 * Real.log (p : ℝ) := by
    rw [H_uniform_eq_log_card, hlogcard]
  have hleak' : ∑ k ∈ (Finset.univ.image embed)ᶜ,
      (finalJoint U (uniformDist (Fin p × Fin p)) (gibbs β E)).fst.prob k ≤ ε := by
    rwa [himg]
  have hmarg' : ((0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) * Real.log 2 + Real.binEntropy ε +
      ε * Real.log (Fintype.card (Fin p × Fin p) : ℝ) < H (uniformDist (Fin p × Fin p)) := by
    rw [hlogcard, hH]
    simpa only [Nat.cast_zero, zero_mul, zero_add] using h_margin
  have hfloor := space_capped_online_landauer_floor 0 0 β hβ E
    (uniformDist (Fin p × Fin p)) U embed ε hε0 hε hleak' hmarg'
  have hrew : (H (uniformDist (Fin p × Fin p)) - (0 * 0 : ℝ) * Real.log 2 - Real.binEntropy ε -
      ε * Real.log (Fintype.card (Fin p × Fin p) : ℝ)) / β =
      ((1 - ε) * (2 * Real.log (p : ℝ)) - Real.binEntropy ε) / β := by
    rw [hlogcard, hH]
    ring
  have hge := hfloor.2.2.1
  rw [show ((0 : ℕ) : ℝ) = 0 from rfl, hrew] at hge
  exact ⟨hlhl, hge, hfloor.2.2.2⟩

theorem wcCompress61_private_entropy_reservoir {B : Type} [Fintype B] [Nonempty B]
    (pX : FinDist (Fin P61 × Fin P61)) (k : KeyPair61)
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (U : Fin 2 → Fin 64 → (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hIdle : ∀ i : Fin 2, ∀ lane : Fin 64,
      lane ∉ erasedLanes (keyPairWords64 k i) 0#64 → U i lane = Equiv.refl (Bool × B))
    (hErr : ∀ i : Fin 2, ∀ lane ∈ erasedLanes (keyPairWords64 k i) 0#64,
      erasureError (U i lane) fairCoin (gibbs β E) ≤ ε) :
    tvDist (wcCompress61Joint pX) wcCompress61UniformDist ≤
      (1 / 2 : ℝ) * Real.sqrt ((P61 : ℝ) * collisionProb pX) ∧
    stepBankBathHeat E U (keyPairWords64 k) (fun _ => 0#64) (gibbs β E) ≥
      ((popcount64 (BitVec.ofNat 64 k.1.val) + popcount64 (BitVec.ofNat 64 k.2.val) : ℕ) : ℝ) *
        ((Real.log 2 - Real.binEntropy ε) / β) ∧
    0 < (Real.log 2 - Real.binEntropy ε) / β := by
  have : Nonempty (Fin P61) := p61Nonempty
  have hlhl : tvDist (wcCompress61Joint pX) wcCompress61UniformDist ≤
      (1 / 2 : ℝ) * Real.sqrt ((P61 : ℝ) * collisionProb pX) := by
    have h := classical_leftover_hash_lemma wcCompress61_isTwoUniversal pX
    rw [Fintype.card_fin] at h
    exact h
  have hzero := stepBank_landauer_erasure_bound β hβ E (keyPairWords64 k) (fun _ => 0#64)
    U ε hε.le hIdle hErr
  rw [keyPairWords64_erasures_eq] at hzero
  have hstrict : Real.binEntropy ε < Real.log 2 := by
    rw [← binEntropy_half_eq_log_two]
    exact Real.binEntropy_strictMonoOn ⟨hε0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hε
  exact ⟨hlhl, hzero, div_pos (by linarith) hβ⟩

def keyHeadroom (N w : ℕ) : ℝ :=
  min (Real.logb 2 (N : ℝ)) ((w : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w : ℝ)

theorem headroom_lt_of_lt_pow (N w k : ℕ) (hN1 : 1 ≤ N) (hN : N < 2 ^ k) (hw : 2 ≤ w) :
    keyHeadroom N w < (k : ℝ) := by
  unfold keyHeadroom
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hNlt : (N : ℝ) < (2 : ℝ) ^ k := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hN
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one h1lt2
  have hlogN : Real.logb 2 (N : ℝ) < (k : ℝ) := by
    have h := Real.logb_lt_logb h1lt2 hNpos hNlt
    rwa [Real.logb_pow, hlog2, mul_one] at h
  have hmin : min (Real.logb 2 (N : ℝ)) ((w : ℝ) - Real.logb 2 (N : ℝ)) < (k : ℝ) :=
    lt_of_le_of_lt (min_le_left _ _) hlogN
  have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hlogw : (1 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
    have h := Real.logb_le_logb_of_le h1lt2 (by norm_num : (0 : ℝ) < 2) hw2
    rwa [hlog2] at h
  have hlogw_pos : (0 : ℝ) < Real.logb 2 (w : ℝ) := lt_of_lt_of_le zero_lt_one hlogw
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [div_lt_iff₀ hlogw_pos]
  calc min (Real.logb 2 (N : ℝ)) ((w : ℝ) - Real.logb 2 (N : ℝ))
      < (k : ℝ) := hmin
    _ = (k : ℝ) * 1 := (mul_one _).symm
    _ ≤ (k : ℝ) * Real.logb 2 (w : ℝ) := mul_le_mul_of_nonneg_left hlogw hk_nonneg

theorem cosmic_headroom_lt_399 (N w : ℕ) (hN1 : 1 ≤ N) (hN : N < 2 ^ 399) (hw : 2 ≤ w) :
    keyHeadroom N w < 399 := by
  simpa using headroom_lt_of_lt_pow N w 399 hN1 hN hw

theorem lloyd_universe_ops_headroom_lt_399 (N w : ℕ) (hN1 : 1 ≤ N)
    (hlloyd : (N : ℚ) ≤ universeOps_lloyd2002) (hw : 2 ≤ w) :
    N < 2 ^ 399 ∧ keyHeadroom N w < 399 := by
  have hq : (N : ℚ) < (2 : ℚ) ^ 399 := lt_of_le_of_lt hlloyd two_pow_crossover_universe.2
  have hN : N < 2 ^ 399 := by
    rw [← Nat.cast_lt (α := ℚ), Nat.cast_pow, Nat.cast_ofNat]
    exact hq
  exact ⟨hN, cosmic_headroom_lt_399 N w hN1 hN hw⟩

theorem rv64_headroom_le_sixteen_thirds (N : ℕ) :
    keyHeadroom N 64 ≤ 16 / 3 ∧ keyHeadroom N 64 < 6 := by
  unfold keyHeadroom
  have h64 : ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
  have hlog64 : Real.logb 2 ((64 : ℕ) : ℝ) = 6 := by
    rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  rw [hlog64]
  have hmin : min (Real.logb 2 (N : ℝ)) (((64 : ℕ) : ℝ) - Real.logb 2 (N : ℝ)) ≤ 32 := by
    rcases le_or_gt (Real.logb 2 (N : ℝ)) 32 with hle | hgt
    · exact le_trans (min_le_left _ _) hle
    · refine le_trans (min_le_right _ _) ?_
      push_cast
      linarith
  have hle : min (Real.logb 2 (N : ℝ)) (((64 : ℕ) : ℝ) - Real.logb 2 (N : ℝ)) / 6 ≤ 16 / 3 := by
    calc min (Real.logb 2 (N : ℝ)) (((64 : ℕ) : ℝ) - Real.logb 2 (N : ℝ)) / 6
        ≤ 32 / 6 := div_le_div_of_nonneg_right hmin (by norm_num)
      _ = 16 / 3 := by norm_num
  exact ⟨hle, by linarith⟩

theorem rv64_headroom_sharp_witness :
    keyHeadroom (2 ^ 32) 64 = 16 / 3 := by
  unfold keyHeadroom
  have h32 : (((2 ^ 32 : ℕ) : ℝ)) = (2 : ℝ) ^ (32 : ℕ) := by norm_num
  have h64 : ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
  have hlog32 : Real.logb 2 (((2 ^ 32 : ℕ) : ℝ)) = 32 := by
    rw [h32, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  have hlog64 : Real.logb 2 ((64 : ℕ) : ℝ) = 6 := by
    rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  rw [hlog32, hlog64]
  norm_num

theorem space_bounded_cell_probe_thermo_synthesis :
    (∀ {U S : ℕ} {B : Type} [Fintype B] [Nonempty B]
      (q : OneProbeScheme0 U S (2 ^ 64))
      (β : ℝ), 0 < β → ∀ (E : B → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (Us : List (Fin S → Fin 64 → (Bool × B) ≃ (Bool × B)))
        (m₀ : WordMem64 S) (rest : List (WordMem64 S)),
        EpochFlipsFrom0 q (mem64ToMem0 m₀) (rest.map mem64ToMem0) →
        Us.length = rest.length →
        (∀ (k : ℕ) (hUs : k < Us.length) (hR : k < rest.length),
          let prev := if k = 0 then m₀ else rest[k - 1]'(by omega)
          let curr := rest[k]'hR
          (∀ i : Fin S, ∀ lane : Fin 64,
            lane ∉ erasedLanes (prev i) (curr i) → (Us[k]'hUs) i lane = Equiv.refl (Bool × B)) ∧
          (∀ i : Fin S, ∀ lane ∈ erasedLanes (prev i) (curr i),
            erasureError ((Us[k]'hUs) i lane) fairCoin (gibbs β E) ≤ ε)) →
        rest.length ≤ trace64WordChanges m₀ rest ∧
        traceBankBathHeat E Us m₀ rest (gibbs β E) ≥
          (((rest.length : ℝ) - (64 * S : ℝ)) / 2) * ((Real.log 2 - Real.binEntropy ε) / β)) ∧
    (∀ d : FinDist (WordMem64 2),
      (∀ k : ℕ, trace64WordChanges swapWitnessMem (swapTraceFrom swapWitnessMem k) = 2 * k) ∧
      H (evolve wordSwapEquiv d) - H d = 0 ∧
      (∀ {B : Type} [Fintype B] (E : B → ℝ) (b : FinDist B),
        bathHeat E (wordSwapEquiv.prodCongr (Equiv.refl B)) d b = 0)) ∧
    (∀ {Hist B : Type} [Fintype Hist] [DecidableEq Hist] [Fintype B] [Nonempty B]
      (S w : ℕ) (β : ℝ) (E : B → ℝ) (p_hist : FinDist Hist)
      (U : (Hist × B) ≃ (Hist × B)) (embed : BitReg (S * w) → Hist),
      (S * w : ℝ) * Real.log 2 < H p_hist →
      ¬ ∀ x : Hist, x ∉ Finset.univ.image embed →
        (finalJoint U p_hist (gibbs β E)).fst.prob x = 0) ∧
    (∀ {α B : Type} [Fintype α] [DecidableEq α] [Fintype B] [Nonempty B]
      (T m S w : ℕ) (f : Fin T → α → BitReg m) (β : ℝ), 0 < β → ∀ (E : B → ℝ)
      (p_hist : FinDist (α × (Fin T → BitReg m)))
      (U : ((α × (Fin T → BitReg m)) × B) ≃ ((α × (Fin T → BitReg m)) × B))
      (embed : BitReg (S * w) → α × (Fin T → BitReg m)) (ε : ℝ),
      0 < ε → ε ≤ 1 / 2 →
      (∑ x ∈ (Finset.univ.image embed)ᶜ,
        (finalJoint U p_hist (gibbs β E)).fst.prob x ≤ ε) →
      (S * w : ℝ) * Real.log 2 + Real.binEntropy ε +
        ε * Real.log (Fintype.card (α × (Fin T → BitReg m)) : ℝ) < H p_hist →
      (∀ x : α, bennettTapeBijection f (x, fun _ _ => false) = (x, fun t => f t x)) ∧
      bathHeat E ((bennettTapeBijection f).prodCongr (Equiv.refl B)) p_hist (gibbs β E) = 0 ∧
      bathHeat E U p_hist (gibbs β E) ≥
        (H p_hist - (S * w : ℝ) * Real.log 2 - Real.binEntropy ε -
          ε * Real.log (Fintype.card (α × (Fin T → BitReg m)) : ℝ)) / β ∧
      0 < bathHeat E U p_hist (gibbs β E)) ∧
    (∑ x ∈ (Finset.univ.image witnessEmbed1)ᶜ,
      (finalJoint (Equiv.prodComm (Bool × Bool) (Bool × Bool))
        (uniformDist (Bool × Bool)) (gibbs 1 witnessBathEnergy)).fst.prob x ≤ (1 / 32 : ℝ) ∧
      0 < bathHeat witnessBathEnergy (Equiv.prodComm (Bool × Bool) (Bool × Bool))
        (uniformDist (Bool × Bool)) (gibbs 1 witnessBathEnergy)) ∧
    (∀ (k : KeyPair61) (m₁ m₂ : Fin P61), m₁ ≠ m₂ →
      recoverWcMac61Key m₁ m₂ (wcMacHash P61 k m₁) (wcMacHash P61 k m₂) = k) ∧
    (∀ {B : Type} [Fintype B] [Nonempty B]
      (p : ℕ) [NeZero p] [Nonempty (Fin p)], IsPrime p →
      ∀ (pX : FinDist (Fin p × Fin p)) (β : ℝ), 0 < β → ∀ (E : B → ℝ)
      (U : ((Fin p × Fin p) × B) ≃ ((Fin p × Fin p) × B))
      (k₀ : Fin p × Fin p) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      (∑ k ∈ ({k₀} : Finset (Fin p × Fin p))ᶜ,
        (finalJoint U (uniformDist (Fin p × Fin p)) (gibbs β E)).fst.prob k ≤ ε) →
      Real.binEntropy ε + ε * (2 * Real.log (p : ℝ)) < 2 * Real.log (p : ℝ) →
      tvDist (hashJoint (wcCompress p) pX) (uniformDist ((Fin p × Fin p) × Fin p)) ≤
        (1 / 2 : ℝ) * Real.sqrt ((p : ℝ) * collisionProb pX) ∧
      tvDist (hashJoint (wcCompress p) (uniformDist (Fin p × Fin p)))
        (uniformDist ((Fin p × Fin p) × Fin p)) ≤ (1 / 2 : ℝ) * Real.sqrt (1 / (p : ℝ)) ∧
      bathHeat E U (uniformDist (Fin p × Fin p)) (gibbs β E) ≥
        ((1 - ε) * (2 * Real.log (p : ℝ)) - Real.binEntropy ε) / β ∧
      0 < bathHeat E U (uniformDist (Fin p × Fin p)) (gibbs β E)) ∧
    (IsPrime P61 ∧ (1 / 2 : ℝ) * Real.sqrt (1 / (P61 : ℝ)) < 1 / (2 : ℝ) ^ 31) ∧
    (∀ {B : Type} [Fintype B] [Nonempty B] (k : KeyPair61)
      (β : ℝ), 0 < β → ∀ (E : B → ℝ)
      (U : Fin 2 → Fin 64 → (Bool × B) ≃ (Bool × B)) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∀ i : Fin 2, ∀ lane : Fin 64,
        lane ∉ erasedLanes (keyPairWords64 k i) 0#64 → U i lane = Equiv.refl (Bool × B)) →
      (∀ i : Fin 2, ∀ lane ∈ erasedLanes (keyPairWords64 k i) 0#64,
        erasureError (U i lane) fairCoin (gibbs β E) ≤ ε) →
      stepBankBathHeat E U (keyPairWords64 k) (fun _ => 0#64) (gibbs β E) ≥
        ((popcount64 (BitVec.ofNat 64 k.1.val) + popcount64 (BitVec.ofNat 64 k.2.val) : ℕ) : ℝ) *
          ((Real.log 2 - Real.binEntropy ε) / β) ∧
      0 < (Real.log 2 - Real.binEntropy ε) / β) ∧
    (∀ N w : ℕ, 1 ≤ N → (N : ℚ) ≤ universeOps_lloyd2002 → 2 ≤ w →
      keyHeadroom N w < 399) ∧
    (∀ N : ℕ, keyHeadroom N 64 ≤ 16 / 3) ∧
    keyHeadroom (2 ^ 32) 64 = 16 / 3 := by
  have hwit := space_capped_online_landauer_witness
  refine ⟨fun q β hβ E ε hε0 hε Us m₀ rest hflips hlen hsteps =>
      cellProbe_epoch_flips_force_landauer_floor q β hβ E ε hε0 hε Us m₀ rest hflips hlen hsteps,
    fun d => reversible_word_swap_separation d,
    fun S w β E p_hist U embed hent =>
      space_capped_exact_confinement_impossible_finite_bath S w β E p_hist U embed hent,
    fun T m S w f β hβ E p_hist U embed ε hε0 hε hleak hmarg => ?_,
    ⟨hwit.1, hwit.2.2⟩,
    fun k m₁ m₂ hne => recoverWcMac61Key_correct k m₁ m₂ hne,
    fun p _ _ hp pX β hβ E U k₀ ε hε0 hε hleak hmarg => ?_,
    ⟨p61_prime, p61_sqrt_extraction_bound⟩,
    fun k β hβ E U ε hε0 hε hIdle hErr => ?_,
    fun N w hN1 hlloyd hw => (lloyd_universe_ops_headroom_lt_399 N w hN1 hlloyd hw).2,
    fun N => (rv64_headroom_le_sixteen_thirds N).1,
    rv64_headroom_sharp_witness⟩
  · have hcon := space_capped_vs_bennett_contrast T m S w f β hβ E p_hist U embed ε hε0 hε hleak hmarg
    have hfloor := space_capped_online_landauer_floor S w β hβ E p_hist U embed ε hε0 hε hleak hmarg
    exact ⟨hcon.1, hcon.2.2.1, hfloor.2.2.1, hfloor.2.2.2⟩
  · have hres := wcCompress_seed_zeroize_landauer_floor p hp pX β hβ E U k₀ ε hε0 hε hleak hmarg
    exact ⟨hres.1, wcCompress_uniform_extraction p hp, hres.2.1, hres.2.2⟩
  · have hzero := stepBank_landauer_erasure_bound β hβ E (keyPairWords64 k) (fun _ => 0#64)
      U ε hε.le hIdle hErr
    rw [keyPairWords64_erasures_eq] at hzero
    have hstrict : Real.binEntropy ε < Real.log 2 := by
      rw [← binEntropy_half_eq_log_two]
      exact Real.binEntropy_strictMonoOn ⟨hε0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hε
    exact ⟨hzero, div_pos (by linarith) hβ⟩

assert_no_sorry bitToggleNat_add_weight
assert_no_sorry regBitToggles_add_weight
assert_no_sorry one_le_regBitToggles_of_ne
assert_no_sorry wordChanges_le_bitToggles
assert_no_sorry memBitToggles_add_weight
assert_no_sorry traceWordChanges_le_traceBitToggles
assert_no_sorry traceBitToggles_add_weight
assert_no_sorry traceWordChanges_telescoping
assert_no_sorry popcount64_eq_regWeight
assert_no_sorry bitToggles_eq_regBitToggles
assert_no_sorry bitErasures_eq_regBitErasures
assert_no_sorry trace64WordChanges_telescoping
assert_no_sorry stepBank_landauer_erasure_bound
assert_no_sorry traceBank_landauer_erasure_bound
assert_no_sorry traceBank_wordChanges_landauer_floor
assert_no_sorry cellProbe_epoch_flips_force_wordChanges
assert_no_sorry cellProbe_epoch_flips_force_landauer_floor
assert_no_sorry bathHeat_system_bijection
assert_no_sorry trace64WordChanges_swapTraceFrom
assert_no_sorry reversible_word_swap_separation
assert_no_sorry H_le_log_support_card
assert_no_sorry space_capped_history_not_injective
assert_no_sorry space_capped_exact_confinement_impossible_finite_bath
assert_no_sorry negMulLog_sum_le_subset
assert_no_sorry H_le_binEntropy_add_subset_log
assert_no_sorry space_capped_online_landauer_floor
assert_no_sorry space_capped_online_landauer_witness
assert_no_sorry bennettTapeBijection_computes
assert_no_sorry bennettTapeBijection_involutive
assert_no_sorry space_capped_vs_bennett_contrast
assert_no_sorry seeded_oneProbe_fixed_seed_bounds
assert_no_sorry recoverWcMac61Key_correct
assert_no_sorry wcMac61_two_sample_constructive_key_recovery
assert_no_sorry wcCompress_isTwoUniversal
assert_no_sorry wcCompress_uniform_extraction
assert_no_sorry p61_sqrt_extraction_bound
assert_no_sorry wcCompress61_isTwoUniversal
assert_no_sorry wcCompress61_uniform_extraction_witness
assert_no_sorry wcCompress_seed_zeroize_landauer_floor
assert_no_sorry wcCompress61_private_entropy_reservoir
assert_no_sorry cosmic_headroom_lt_399
assert_no_sorry lloyd_universe_ops_headroom_lt_399
assert_no_sorry rv64_headroom_le_sixteen_thirds
assert_no_sorry rv64_headroom_sharp_witness
assert_no_sorry space_bounded_cell_probe_thermo_synthesis

assert_pure_kernel wordChanges_le_bitToggles
assert_pure_kernel traceWordChanges_telescoping
assert_pure_kernel trace64WordChanges_telescoping
assert_pure_kernel traceBank_wordChanges_landauer_floor
assert_pure_kernel cellProbe_epoch_flips_force_wordChanges
assert_pure_kernel cellProbe_epoch_flips_force_landauer_floor
assert_pure_kernel bathHeat_system_bijection
assert_pure_kernel reversible_word_swap_separation
assert_pure_kernel space_capped_history_not_injective
assert_pure_kernel space_capped_exact_confinement_impossible_finite_bath
assert_pure_kernel space_capped_online_landauer_floor
assert_pure_kernel space_capped_online_landauer_witness
assert_pure_kernel bennettTapeBijection_computes
assert_pure_kernel bennettTapeBijection_involutive
assert_pure_kernel space_capped_vs_bennett_contrast
assert_pure_kernel seeded_oneProbe_fixed_seed_bounds
assert_pure_kernel recoverWcMac61Key_correct
assert_pure_kernel wcMac61_two_sample_constructive_key_recovery
assert_pure_kernel wcCompress_isTwoUniversal
assert_pure_kernel wcCompress_uniform_extraction
assert_pure_kernel p61_sqrt_extraction_bound
assert_pure_kernel wcCompress61_isTwoUniversal
assert_pure_kernel wcCompress61_uniform_extraction_witness
assert_pure_kernel wcCompress_seed_zeroize_landauer_floor
assert_pure_kernel wcCompress61_private_entropy_reservoir
assert_pure_kernel cosmic_headroom_lt_399
assert_pure_kernel lloyd_universe_ops_headroom_lt_399
assert_pure_kernel rv64_headroom_le_sixteen_thirds
assert_pure_kernel rv64_headroom_sharp_witness
assert_pure_kernel space_bounded_cell_probe_thermo_synthesis

end PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo
